import CollatzResearch.SRSCore
import CollatzResearch.MatrixInterpretation

namespace CollatzResearch

/-!
# Stage 13 New Certificate Classes (`Stage13NewCerts.lean`)

Pure-`Init` Lean 4 (`leanprover/lean4:v4.14.0`) implementations and soundness proofs for:
1. General `ℤ`-Arctic (`AZ := Option Int`) interpretations for `RelSN` and `SN`
   (`arcticIntExtendedMonotone`, `checkArcticIntRel`, `checkArcticIntFull`,
    `arctic_int_rel_sound`, `arctic_int_full_sound`).
2. `Fin K` completeness helpers for SAT-discovered finite `SemanticModel`s
   (`finStates`, `finStates_complete`, `finStates_ne_nil`, `allLabSyms`, `allLabSyms_complete`).
3. Sparse / Block-Triangular `d ≥ 8` matrix certificates for Natural (`BlockTriNatCert`),
   Arctic-Nat (`BlockTriArcticCert`), and Arctic-Int (`BlockTriArcticIntCert`),
   with fast sparse kernel `decide` checkers and soundness via equivalence with
   `NatRuleCert`, `ArcticRuleCert`, and `ArcticIntCert`.
-/

/-! ## 1. General `ℤ`-Arctic (`AZ`) for `RelSN` and `SN` -/

def arcticIntExtendedMonotone {Sym : Type} (cert : ArcticIntCert Sym) (syms : List Sym) : Bool :=
  decide (1 ≤ cert.dim) &&
    syms.all (fun σ =>
      let (m, v) := cert.interp σ
      checkShapeArcticInt cert.dim m v && v.all Option.isNone && arcticIntTopLeftNonneg m)

def checkArcticIntRel {Sym : Type} (cert : ArcticIntCert Sym) (syms : List Sym)
    (R1 R2 : SRS Sym) : Bool :=
  arcticIntExtendedMonotone cert syms &&
    R1.all (checkArcticIntRuleStrict cert) &&
    R2.all (checkArcticIntRuleWeak cert)

def checkArcticIntFull {Sym : Type} (cert : ArcticIntCert Sym) (syms : List Sym)
    (R : SRS Sym) : Bool :=
  checkArcticIntRel cert syms R []

/-! ### Helper Lemmas for General `AZ` (`RelSN` / `SN`) -/

private theorem azAdd_assoc' (a b c : AZ) : azAdd (azAdd a b) c = azAdd a (azAdd b c) := by
  cases a <;> cases b <;> cases c <;> simp [azAdd]
  omega

private theorem azAdd_comm' (a b : AZ) : azAdd a b = azAdd b a := by
  cases a <;> cases b <;> simp [azAdd]
  omega

private theorem azMul_add_distrib_left' (a b c : AZ) :
    azMul a (azAdd b c) = azAdd (azMul a b) (azMul a c) := by
  cases a <;> cases b <;> cases c <;> simp [azMul, azAdd]
  omega

private theorem azMul_add_distrib_right' (a b c : AZ) :
    azMul (azAdd a b) c = azAdd (azMul a c) (azMul b c) := by
  cases a <;> cases b <;> cases c <;> simp [azMul, azAdd]
  omega

private theorem azMul_assoc' (a b c : AZ) : azMul (azMul a b) c = azMul a (azMul b c) := by
  cases a <;> cases b <;> cases c <;> simp [azMul, Int.add_assoc]

private def ShapeAZ (d : Nat) (M : List (List AZ)) (v : List AZ) : Prop :=
  M.length = d ∧ (∀ r ∈ M, r.length = d) ∧ v.length = d

private theorem shapeAZ_of_check {d : Nat} {M : List (List AZ)} {v : List AZ}
    (h : checkShapeArcticInt d M v = true) : ShapeAZ d M v := by
  unfold checkShapeArcticInt at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1.1, fun r hr => h.1.2 r hr, h.2⟩

private theorem azVecAdd_length' {u v : List AZ} {d : Nat}
    (hu : u.length = d) (hv : v.length = d) : (azVecAdd u v).length = d := by
  induction u generalizing v d with
  | nil =>
    cases v with
    | nil => simpa [azVecAdd] using hu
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
        simp [azVecAdd, ih hu' hv']

private theorem azZeroVec_length' (d : Nat) : (azZeroVec d).length = d := by
  simp [azZeroVec]

private theorem azZeroVec_succ' (d : Nat) : azZeroVec (d + 1) = none :: azZeroVec d := rfl

private theorem azStartVec_length' {d : Nat} (hd : 1 ≤ d) : (arcticIntStartVec d).length = d := by
  simp only [arcticIntStartVec, List.length_cons, azZeroVec_length']
  omega

private theorem azRowMatMul_length' (d : Nat) (r : List AZ) (B : List (List AZ))
    (hB : ∀ row ∈ B, row.length = d) : (azRowMatMul d r B).length = d := by
  induction r generalizing B with
  | nil => simp [azRowMatMul, azZeroVec_length']
  | cons c cs ih =>
    cases B with
    | nil => simp [azRowMatMul, azZeroVec_length']
    | cons row rows =>
      simp only [azRowMatMul]
      apply azVecAdd_length'
      · simp [azScaleVec]; exact hB row (by simp)
      · exact ih rows (fun r' hr' => hB r' (by simp [hr']))

private theorem shapeAZ_idMat (d : Nat) : ShapeAZ d (azIdMat d) (azZeroVec d) := by
  refine ⟨?_, ?_, azZeroVec_length' d⟩
  · induction d with
    | zero => simp [azIdMat]
    | succ d ih => simp [azIdMat, ih]
  · induction d with
    | zero => simp [azIdMat]
    | succ d ih =>
      intro r hr
      simp only [azIdMat, List.mem_cons, List.mem_map] at hr
      rcases hr with rfl | ⟨r', hr', rfl⟩
      · simp [azZeroVec_length']
      · simp [ih r' hr']

private theorem shapeAZ_compose {d : Nat} {M1 M2 : List (List AZ)} {v1 v2 : List AZ}
    (h1 : ShapeAZ d M1 v1) (h2 : ShapeAZ d M2 v2) :
    ShapeAZ d (composeArcticIntAffine d (M1, v1) (M2, v2)).1
              (composeArcticIntAffine d (M1, v1) (M2, v2)).2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [composeArcticIntAffine, azMatMul, h1.1]
  · intro r hr
    simp only [composeArcticIntAffine, azMatMul, List.mem_map] at hr
    rcases hr with ⟨row, _, rfl⟩
    exact azRowMatMul_length' d row M2 h2.2.1
  · simp only [composeArcticIntAffine]
    apply azVecAdd_length'
    · simp [azMatVecMul]; exact h1.1
    · exact h1.2.2

private theorem shapeAZ_eval {Sym : Type} (cert : ArcticIntCert Sym)
    (hall : ∀ σ : Sym, ShapeAZ cert.dim (cert.interp σ).1 (cert.interp σ).2)
    (s : List Sym) :
    ShapeAZ cert.dim (evalArcticIntAffine cert s).1 (evalArcticIntAffine cert s).2 := by
  match s with
  | [] => exact shapeAZ_idMat cert.dim
  | [σ] => exact hall σ
  | σ :: τ :: rest =>
    exact shapeAZ_compose (hall σ) (shapeAZ_eval cert hall (τ :: rest))

private theorem azDotProd_zeroVec' (d : Nat) (x : List AZ) : azDotProd (azZeroVec d) x = none := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    cases x with
    | nil => rfl
    | cons a as =>
      rw [azZeroVec_succ', azDotProd, ih as]
      simp [azMul, azAdd]

private theorem azVecAdd_zeroVec_right' (u : List AZ) : azVecAdd u (azZeroVec u.length) = u := by
  induction u with
  | nil => rfl
  | cons a as ih =>
    change azVecAdd (a :: as) (azZeroVec (as.length + 1)) = a :: as
    rw [azZeroVec_succ', azVecAdd, ih]
    cases a <;> simp [azAdd]

private theorem azDotProd_azVecAdd_left' {u w x : List AZ} (huw : u.length = w.length) :
    azDotProd (azVecAdd u w) x = azAdd (azDotProd u x) (azDotProd w x) := by
  induction u generalizing w x with
  | nil =>
    cases w with
    | nil => simp [azVecAdd, azDotProd, azAdd]
    | cons _ _ => simp at huw
  | cons a as ih =>
    cases w with
    | nil => simp at huw
    | cons b bs =>
      cases x with
      | nil => simp [azVecAdd, azDotProd, azAdd]
      | cons c cs =>
        have huw' : as.length = bs.length := by simp at huw; omega
        simp only [azVecAdd, azDotProd, ih huw', azMul_add_distrib_right']
        rw [azAdd_assoc', azAdd_assoc']
        congr 1
        rw [← azAdd_assoc', azAdd_comm' (azMul b c), azAdd_assoc']

private theorem azDotProd_azVecAdd_right' {r u w : List AZ} (huw : u.length = w.length) :
    azDotProd r (azVecAdd u w) = azAdd (azDotProd r u) (azDotProd r w) := by
  induction r generalizing u w with
  | nil => simp [azDotProd, azAdd]
  | cons a as ih =>
    cases u with
    | nil =>
      cases w with
      | nil => simp [azVecAdd, azDotProd, azAdd]
      | cons _ _ => simp at huw
    | cons b bs =>
      cases w with
      | nil => simp at huw
      | cons c cs =>
        have huw' : bs.length = cs.length := by simp at huw; omega
        simp only [azVecAdd, azDotProd, ih huw', azMul_add_distrib_left']
        rw [azAdd_assoc', azAdd_assoc']
        congr 1
        rw [← azAdd_assoc', azAdd_comm' (azMul a c), azAdd_assoc']

private theorem azDotProd_azScaleVec' (c : AZ) (r x : List AZ) :
    azDotProd (azScaleVec c r) x = azMul c (azDotProd r x) := by
  induction r generalizing x with
  | nil => simp [azScaleVec, azDotProd, azMul]
  | cons a as ih =>
    cases x with
    | nil => simp [azScaleVec, azDotProd, azMul]
    | cons b bs =>
      simp only [azScaleVec, List.map_cons, azDotProd]
      rw [← azScaleVec, ih bs, azMul_add_distrib_left', azMul_assoc']

private theorem azVecAdd_assoc' (u v w : List AZ) :
    azVecAdd (azVecAdd u v) w = azVecAdd u (azVecAdd v w) := by
  induction u generalizing v w with
  | nil => simp [azVecAdd]
  | cons a as ih =>
    cases v with
    | nil => simp [azVecAdd]
    | cons b bs =>
      cases w with
      | nil => simp [azVecAdd]
      | cons c cs => simp [azVecAdd, azAdd_assoc', ih bs cs]

private theorem azMatVecMul_idMat' (d : Nat) (x : List AZ) (hx : x.length = d) :
    azMatVecMul (azIdMat d) x = x := by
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
      simp only [azIdMat, azMatVecMul, List.map_cons, List.map_map, Function.comp_def]
      congr 1
      · simp only [azDotProd, azDotProd_zeroVec']
        cases a <;> simp [azMul, azAdd]
      · have : (List.map (fun x => azDotProd (none :: x) (a :: as)) (azIdMat d)) =
            azMatVecMul (azIdMat d) as := by
          simp [azMatVecMul, azDotProd, azMul, azAdd]
        rw [this]
        exact ih as hx'

private theorem azMatVecMul_vecAdd' {M : List (List AZ)} {u w : List AZ}
    (huw : u.length = w.length) :
    azMatVecMul M (azVecAdd u w) = azVecAdd (azMatVecMul M u) (azMatVecMul M w) := by
  induction M with
  | nil => simp [azMatVecMul, azVecAdd]
  | cons row rows ih =>
    change azDotProd row (azVecAdd u w) :: azMatVecMul rows (azVecAdd u w) =
      azAdd (azDotProd row u) (azDotProd row w) :: azVecAdd (azMatVecMul rows u) (azMatVecMul rows w)
    rw [azDotProd_azVecAdd_right' huw, ih]

private theorem azDotProd_rowMatMul' (d : Nat) (r : List AZ) (B : List (List AZ))
    (x : List AZ) (hB : ∀ row ∈ B, row.length = d) :
    azDotProd (azRowMatMul d r B) x = azDotProd r (azMatVecMul B x) := by
  induction r generalizing B with
  | nil => simp [azRowMatMul, azDotProd_zeroVec', azDotProd]
  | cons c cs ih =>
    cases B with
    | nil => simp [azRowMatMul, azDotProd_zeroVec', azMatVecMul, azDotProd]
    | cons row rows =>
      simp only [azRowMatMul, azMatVecMul, List.map_cons, azDotProd]
      have hlen : (azScaleVec c row).length = (azRowMatMul d cs rows).length := by
        simp [azScaleVec, hB row (by simp), azRowMatMul_length' d cs rows (fun r' hr' => hB r' (by simp [hr']))]
      rw [azDotProd_azVecAdd_left' hlen, azDotProd_azScaleVec', ih rows (fun r' hr' => hB r' (by simp [hr']))]
      rfl

private theorem azMatVecMul_matMul' (d : Nat) (A B : List (List AZ)) (x : List AZ)
    (hB : ∀ row ∈ B, row.length = d) :
    azMatVecMul (azMatMul d A B) x = azMatVecMul A (azMatVecMul B x) := by
  induction A with
  | nil => simp [azMatMul, azMatVecMul]
  | cons row rows ih =>
    change azDotProd (azRowMatMul d row B) x :: azMatVecMul (azMatMul d rows B) x =
      azDotProd row (azMatVecMul B x) :: azMatVecMul rows (azMatVecMul B x)
    rw [azDotProd_rowMatMul' d row B x hB, ih]

private theorem applyArcticIntAffine_compose' {d : Nat} {M1 M2 : List (List AZ)} {v1 v2 x : List AZ}
    (h2 : ShapeAZ d M2 v2) :
    applyArcticIntAffine (composeArcticIntAffine d (M1, v1) (M2, v2)) x =
      applyArcticIntAffine (M1, v1) (applyArcticIntAffine (M2, v2) x) := by
  simp only [applyArcticIntAffine, composeArcticIntAffine]
  rw [azMatVecMul_matMul' d M1 M2 x h2.2.1]
  have hlen : (azMatVecMul M2 x).length = v2.length := by
    simp [azMatVecMul, h2.1, h2.2.2]
  rw [azMatVecMul_vecAdd' hlen, azVecAdd_assoc']

private theorem evalArcticIntStr_length' {Sym : Type} (cert : ArcticIntCert Sym)
    (hall : ∀ σ : Sym, ShapeAZ cert.dim (cert.interp σ).1 (cert.interp σ).2)
    (s : List Sym) {x : List AZ} (hx : x.length = cert.dim) :
    (evalArcticIntStr cert s x).length = cert.dim := by
  induction s with
  | nil => simpa [evalArcticIntStr] using hx
  | cons σ rest _ =>
    simp only [evalArcticIntStr, List.foldr_cons]
    apply azVecAdd_length'
    · simp [azMatVecMul]; exact (hall σ).1
    · exact (hall σ).2.2

private theorem applyArcticIntAffine_eval' {Sym : Type} (cert : ArcticIntCert Sym)
    (hall : ∀ σ : Sym, ShapeAZ cert.dim (cert.interp σ).1 (cert.interp σ).2)
    (s : List Sym) {x : List AZ} (hx : x.length = cert.dim) :
    applyArcticIntAffine (evalArcticIntAffine cert s) x = evalArcticIntStr cert s x := by
  match s with
  | [] =>
    simp only [evalArcticIntAffine, applyArcticIntAffine, evalArcticIntStr, List.foldr_nil]
    rw [azMatVecMul_idMat' cert.dim x hx, ← hx, azVecAdd_zeroVec_right']
  | [σ] => rfl
  | σ :: τ :: rest =>
    have h2 : ShapeAZ cert.dim (evalArcticIntAffine cert (τ :: rest)).1
        (evalArcticIntAffine cert (τ :: rest)).2 :=
      shapeAZ_eval cert hall (τ :: rest)
    have ih := applyArcticIntAffine_eval' cert hall (τ :: rest) hx
    simp only [evalArcticIntAffine]
    rw [applyArcticIntAffine_compose' h2, ih]
    rfl

private theorem evalArcticIntStr_append' {Sym : Type} (cert : ArcticIntCert Sym)
    (p q : List Sym) (x : List AZ) :
    evalArcticIntStr cert (p ++ q) x = evalArcticIntStr cert p (evalArcticIntStr cert q x) := by
  simp [evalArcticIntStr, List.foldr_append]

private theorem evalArcticIntStr_cons' {Sym : Type} (cert : ArcticIntCert Sym)
    (σ : Sym) (rest : List Sym) (x : List AZ) :
    evalArcticIntStr cert (σ :: rest) x =
      applyArcticIntAffine (cert.interp σ) (evalArcticIntStr cert rest x) := rfl

private theorem azLe_refl' (a : AZ) : azLe a a = true := by
  cases a <;> simp [azLe]

private theorem azAdd_mono_le' {a1 a2 b1 b2 : AZ}
    (ha : azLe a1 a2 = true) (hb : azLe b1 b2 = true) :
    azLe (azAdd a1 b1) (azAdd a2 b2) = true := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp [azLe, azAdd] at ha hb ⊢ <;> omega

private theorem azMul_mono_le_left' {a1 a2 c : AZ} (ha : azLe a1 a2 = true) :
    azLe (azMul a1 c) (azMul a2 c) = true := by
  cases a1 <;> cases a2 <;> cases c <;> simp [azLe, azMul] at ha ⊢ <;> omega

private theorem azMul_mono_le_right' {a c1 c2 : AZ} (hc : azLe c1 c2 = true) :
    azLe (azMul a c1) (azMul a c2) = true := by
  cases a <;> cases c1 <;> cases c2 <;> simp [azLe, azMul] at hc ⊢ <;> omega

private theorem azAdd_mono_gtgt' {a1 a2 b1 b2 : AZ}
    (ha : azGtGt a1 a2 = true) (hb : azGtGt b1 b2 = true) :
    azGtGt (azAdd a1 b1) (azAdd a2 b2) = true := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp [azGtGt, azAdd] at ha hb ⊢ <;> omega

private theorem azMul_mono_gtgt_left' {a1 a2 c : AZ} (ha : azGtGt a1 a2 = true) :
    azGtGt (azMul a1 c) (azMul a2 c) = true := by
  cases a1 <;> cases a2 <;> cases c <;> simp [azGtGt, azMul] at ha ⊢ <;> omega

private theorem azMul_mono_gtgt_right' {c a1 a2 : AZ} (ha : azGtGt a1 a2 = true) :
    azGtGt (azMul c a1) (azMul c a2) = true := by
  cases c <;> cases a1 <;> cases a2 <;> simp [azGtGt, azMul] at ha ⊢ <;> omega

private theorem azVecLe_refl' (u : List AZ) : azVecLe u u = true := by
  induction u with
  | nil => rfl
  | cons a as ih => simp [azVecLe, azLe_refl', ih]

private theorem azDotProd_mono_le_left' {r1 r2 : List AZ} (x : List AZ)
    (h : azVecLe r1 r2 = true) :
    azLe (azDotProd r1 x) (azDotProd r2 x) = true := by
  induction r1 generalizing r2 x with
  | nil =>
    cases r2 with
    | nil => simp [azDotProd, azLe]
    | cons _ _ => simp [azVecLe] at h
  | cons a as ih =>
    cases r2 with
    | nil => simp [azVecLe] at h
    | cons b bs =>
      simp only [azVecLe, Bool.and_eq_true] at h
      cases x with
      | nil => simp [azDotProd, azLe]
      | cons c cs =>
        simp only [azDotProd]
        exact azAdd_mono_le' (azMul_mono_le_left' h.1) (ih cs h.2)

private theorem azDotProd_mono_le_right' {r u v : List AZ} (h : azVecLe u v = true) :
    azLe (azDotProd r u) (azDotProd r v) = true := by
  induction r generalizing u v with
  | nil => simp [azDotProd, azLe]
  | cons a as ih =>
    cases u with
    | nil =>
      cases v with
      | nil => simp [azDotProd, azLe]
      | cons _ _ => simp [azVecLe] at h
    | cons b bs =>
      cases v with
      | nil => simp [azVecLe] at h
      | cons c cs =>
        simp only [azVecLe, Bool.and_eq_true] at h
        simp only [azDotProd]
        exact azAdd_mono_le' (azMul_mono_le_right' h.1) (ih h.2)

private theorem azDotProd_mono_gtgt_left' {r1 r2 : List AZ} (x : List AZ)
    (h : azVecGtGt r1 r2 = true) :
    azGtGt (azDotProd r1 x) (azDotProd r2 x) = true := by
  induction r1 generalizing r2 x with
  | nil =>
    cases r2 with
    | nil => simp [azDotProd, azGtGt]
    | cons _ _ => simp [azVecGtGt] at h
  | cons a as ih =>
    cases r2 with
    | nil => simp [azVecGtGt] at h
    | cons b bs =>
      simp only [azVecGtGt, Bool.and_eq_true] at h
      cases x with
      | nil => simp [azDotProd, azGtGt]
      | cons c cs =>
        simp only [azDotProd]
        exact azAdd_mono_gtgt' (azMul_mono_gtgt_left' h.1) (ih cs h.2)

private theorem azDotProd_mono_gtgt_right' {r u v : List AZ} (h : azVecGtGt u v = true) :
    azGtGt (azDotProd r u) (azDotProd r v) = true := by
  induction r generalizing u v with
  | nil => simp [azDotProd, azGtGt]
  | cons a as ih =>
    cases u with
    | nil =>
      cases v with
      | nil => simp [azDotProd, azGtGt]
      | cons _ _ => simp [azVecGtGt] at h
    | cons b bs =>
      cases v with
      | nil => simp [azVecGtGt] at h
      | cons c cs =>
        simp only [azVecGtGt, Bool.and_eq_true] at h
        simp only [azDotProd]
        exact azAdd_mono_gtgt' (azMul_mono_gtgt_right' h.1) (ih h.2)

private theorem azVecLe_vecAdd' {u1 u2 v1 v2 : List AZ}
    (hu : azVecLe u1 u2 = true) (hv : azVecLe v1 v2 = true) :
    azVecLe (azVecAdd u1 v1) (azVecAdd u2 v2) = true := by
  induction u1 generalizing u2 v1 v2 with
  | nil =>
    cases u2 with
    | nil => simp [azVecAdd, azVecLe]
    | cons _ _ => simp [azVecLe] at hu
  | cons a as ih =>
    cases u2 with
    | nil => simp [azVecLe] at hu
    | cons b bs =>
      cases v1 with
      | nil =>
        cases v2 with
        | nil => simp [azVecAdd, azVecLe]
        | cons _ _ => simp [azVecLe] at hv
      | cons c cs =>
        cases v2 with
        | nil => simp [azVecLe] at hv
        | cons d ds =>
          simp only [azVecLe, Bool.and_eq_true] at hu hv ⊢
          exact ⟨azAdd_mono_le' hu.1 hv.1, ih hu.2 hv.2⟩

private theorem azVecGtGt_vecAdd' {u1 u2 v1 v2 : List AZ}
    (hu : azVecGtGt u1 u2 = true) (hv : azVecGtGt v1 v2 = true) :
    azVecGtGt (azVecAdd u1 v1) (azVecAdd u2 v2) = true := by
  induction u1 generalizing u2 v1 v2 with
  | nil =>
    cases u2 with
    | nil => simp [azVecAdd, azVecGtGt]
    | cons _ _ => simp [azVecGtGt] at hu
  | cons a as ih =>
    cases u2 with
    | nil => simp [azVecGtGt] at hu
    | cons b bs =>
      cases v1 with
      | nil =>
        cases v2 with
        | nil => simp [azVecAdd, azVecGtGt]
        | cons _ _ => simp [azVecGtGt] at hv
      | cons c cs =>
        cases v2 with
        | nil => simp [azVecGtGt] at hv
        | cons d ds =>
          simp only [azVecGtGt, Bool.and_eq_true] at hu hv ⊢
          exact ⟨azAdd_mono_gtgt' hu.1 hv.1, ih hu.2 hv.2⟩

private theorem azVecLe_matVecMul_left' {M1 M2 : List (List AZ)} {x : List AZ}
    (hM : azMatLe M1 M2 = true) :
    azVecLe (azMatVecMul M1 x) (azMatVecMul M2 x) = true := by
  induction M1 generalizing M2 with
  | nil =>
    cases M2 with
    | nil => simp [azMatVecMul, azVecLe]
    | cons _ _ => simp [azMatLe] at hM
  | cons r1 rs1 ih =>
    cases M2 with
    | nil => simp [azMatLe] at hM
    | cons r2 rs2 =>
      simp only [azMatLe, Bool.and_eq_true] at hM
      simp only [azMatVecMul, List.map_cons, azVecLe, Bool.and_eq_true]
      exact ⟨azDotProd_mono_le_left' x hM.1, ih hM.2⟩

private theorem azVecLe_matVecMul_right' {M : List (List AZ)} {u v : List AZ}
    (huv : azVecLe u v = true) :
    azVecLe (azMatVecMul M u) (azMatVecMul M v) = true := by
  induction M with
  | nil => simp [azMatVecMul, azVecLe]
  | cons row rows ih =>
    simp only [azMatVecMul, List.map_cons, azVecLe, Bool.and_eq_true]
    exact ⟨azDotProd_mono_le_right' huv, ih⟩

private theorem azVecGtGt_matVecMul_left' {M1 M2 : List (List AZ)} {x : List AZ}
    (hM : azMatGtGt M1 M2 = true) :
    azVecGtGt (azMatVecMul M1 x) (azMatVecMul M2 x) = true := by
  induction M1 generalizing M2 with
  | nil =>
    cases M2 with
    | nil => simp [azMatVecMul, azVecGtGt]
    | cons _ _ => simp [azMatGtGt] at hM
  | cons r1 rs1 ih =>
    cases M2 with
    | nil => simp [azMatGtGt] at hM
    | cons r2 rs2 =>
      simp only [azMatGtGt, Bool.and_eq_true] at hM
      simp only [azMatVecMul, List.map_cons, azVecGtGt, Bool.and_eq_true]
      exact ⟨azDotProd_mono_gtgt_left' x hM.1, ih hM.2⟩

private theorem azVecGtGt_matVecMul_right' {M : List (List AZ)} {u v : List AZ}
    (huv : azVecGtGt u v = true) :
    azVecGtGt (azMatVecMul M u) (azMatVecMul M v) = true := by
  induction M with
  | nil => simp [azMatVecMul, azVecGtGt]
  | cons row rows ih =>
    simp only [azMatVecMul, List.map_cons, azVecGtGt, Bool.and_eq_true]
    exact ⟨azDotProd_mono_gtgt_right' huv, ih⟩

private theorem azVecAdd_all_none_right' {u v : List AZ}
    (hv : ∀ x ∈ v, x.isNone = true) (huv : u.length = v.length) :
    azVecAdd u v = u := by
  induction u generalizing v with
  | nil => rfl
  | cons a as ih =>
    cases v with
    | nil => simp at huv
    | cons b bs =>
      have hb : b = none := by
        cases b with
        | none => rfl
        | some k =>
          have hfalse := hv (some k) (by simp)
          simp at hfalse
      subst hb
      have huv' : as.length = bs.length := by simp at huv; omega
      have hsub : ∀ x ∈ bs, x.isNone = true := fun x hx => hv x (by simp [hx])
      cases a <;> simp [azVecAdd, azAdd, ih hsub huv']

private theorem evalArcticIntStr_mono_weak' {Sym : Type} (cert : ArcticIntCert Sym)
    (p : List Sym) {u v : List AZ} (huv : azVecLe u v = true) :
    azVecLe (evalArcticIntStr cert p u) (evalArcticIntStr cert p v) = true := by
  induction p with
  | nil => exact huv
  | cons σ rest ih =>
    simp only [evalArcticIntStr, List.foldr_cons]
    exact azVecLe_vecAdd' (azVecLe_matVecMul_right' ih) (azVecLe_refl' _)

private theorem evalArcticIntStr_mono_strict' {Sym : Type} (cert : ArcticIntCert Sym)
    (hall : ∀ σ : Sym, ShapeAZ cert.dim (cert.interp σ).1 (cert.interp σ).2)
    (hnone : ∀ σ : Sym, ∀ x ∈ (cert.interp σ).2, x.isNone = true)
    (p : List Sym) {u v : List AZ} (huv : azVecGtGt u v = true) :
    azVecGtGt (evalArcticIntStr cert p u) (evalArcticIntStr cert p v) = true := by
  induction p with
  | nil => exact huv
  | cons σ rest ih =>
    rw [evalArcticIntStr_cons', evalArcticIntStr_cons']
    simp only [applyArcticIntAffine]
    have hlen1 : (azMatVecMul (cert.interp σ).1 (evalArcticIntStr cert rest u)).length =
        (cert.interp σ).2.length := by
      simp [azMatVecMul, (hall σ).1, (hall σ).2.2]
    have hlen2 : (azMatVecMul (cert.interp σ).1 (evalArcticIntStr cert rest v)).length =
        (cert.interp σ).2.length := by
      simp [azMatVecMul, (hall σ).1, (hall σ).2.2]
    rw [azVecAdd_all_none_right' (hnone σ) hlen1, azVecAdd_all_none_right' (hnone σ) hlen2]
    exact azVecGtGt_matVecMul_right' ih

private theorem evalArcticIntStr_rule_weak' {Sym : Type} (cert : ArcticIntCert Sym)
    (hall : ∀ σ : Sym, ShapeAZ cert.dim (cert.interp σ).1 (cert.interp σ).2)
    {r : Rule Sym} (hr : checkArcticIntRuleWeak cert r = true)
    {x : List AZ} (hx : x.length = cert.dim) :
    azVecLe (evalArcticIntStr cert r.rhs x) (evalArcticIntStr cert r.lhs x) = true := by
  unfold checkArcticIntRuleWeak at hr
  simp only [Bool.and_eq_true] at hr
  rw [← applyArcticIntAffine_eval' cert hall r.rhs hx,
      ← applyArcticIntAffine_eval' cert hall r.lhs hx]
  exact azVecLe_vecAdd' (azVecLe_matVecMul_left' hr.1) hr.2

private theorem evalArcticIntStr_rule_strict' {Sym : Type} (cert : ArcticIntCert Sym)
    (hall : ∀ σ : Sym, ShapeAZ cert.dim (cert.interp σ).1 (cert.interp σ).2)
    {r : Rule Sym} (hr : checkArcticIntRuleStrict cert r = true)
    {x : List AZ} (hx : x.length = cert.dim) :
    azVecGtGt (evalArcticIntStr cert r.lhs x) (evalArcticIntStr cert r.rhs x) = true := by
  unfold checkArcticIntRuleStrict at hr
  simp only [Bool.and_eq_true] at hr
  rw [← applyArcticIntAffine_eval' cert hall r.lhs hx,
      ← applyArcticIntAffine_eval' cert hall r.rhs hx]
  exact azVecGtGt_vecAdd' (azVecGtGt_matVecMul_left' hr.1) hr.2

private theorem azAdd_nonneg_left' {a b : AZ} (ha : azNonneg a = true) :
    azNonneg (azAdd a b) = true := by
  cases a <;> cases b <;> simp [azNonneg, azAdd] at ha ⊢ <;> omega

private theorem azAdd_nonneg_right' {a b : AZ} (hb : azNonneg b = true) :
    azNonneg (azAdd a b) = true := by
  cases a <;> cases b <;> simp [azNonneg, azAdd] at hb ⊢ <;> omega

private theorem azMul_nonneg' {a b : AZ} (ha : azNonneg a = true) (hb : azNonneg b = true) :
    azNonneg (azMul a b) = true := by
  cases a <;> cases b <;> simp [azNonneg, azMul] at ha hb ⊢ <;> omega

private theorem evalArcticIntStr_head_nonneg' {Sym : Type} (cert : ArcticIntCert Sym)
    (hdim : 1 ≤ cert.dim)
    (hall : ∀ σ : Sym, ShapeAZ cert.dim (cert.interp σ).1 (cert.interp σ).2)
    (hpos : ∀ σ : Sym, arcticIntTopLeftNonneg (cert.interp σ).1 = true ∨
      arcticIntHeadNonneg (cert.interp σ).2 = true)
    (s : List Sym) {x : List AZ} (hx : arcticIntHeadNonneg x = true) :
    arcticIntHeadNonneg (evalArcticIntStr cert s x) = true := by
  induction s with
  | nil => simpa [evalArcticIntStr] using hx
  | cons σ rest ih =>
    rw [evalArcticIntStr_cons']
    simp only [applyArcticIntAffine]
    have hMlen : (cert.interp σ).1.length = cert.dim := (hall σ).1
    have hvlen : (cert.interp σ).2.length = cert.dim := (hall σ).2.2
    cases hv_eq : (cert.interp σ).2 with
    | nil =>
      rw [hv_eq] at hvlen
      simp at hvlen
      omega
    | cons v0 vs =>
      cases hm_eq : (cert.interp σ).1 with
      | nil =>
        rw [hm_eq] at hMlen
        simp at hMlen
        omega
      | cons r0 rs =>
        simp only [azMatVecMul, List.map_cons, azVecAdd, arcticIntHeadNonneg]
        rcases hpos σ with hm | hv
        · rw [hm_eq] at hm
          cases r0 with
          | nil => simp [arcticIntTopLeftNonneg] at hm
          | cons m00 m0s =>
            simp only [arcticIntTopLeftNonneg] at hm
            cases hy_eq : evalArcticIntStr cert rest x with
            | nil =>
              rw [hy_eq] at ih
              simp [arcticIntHeadNonneg] at ih
            | cons y0 ys =>
              rw [hy_eq] at ih
              simp only [arcticIntHeadNonneg] at ih
              apply azAdd_nonneg_left'
              simp only [azDotProd]
              exact azAdd_nonneg_left' (azMul_nonneg' hm ih)
        · rw [hv_eq] at hv
          simp only [arcticIntHeadNonneg] at hv
          exact azAdd_nonneg_right' hv

private theorem azVecLe_head_rank' {u v : List AZ} (h : azVecLe u v = true) :
    azHeadRank u ≤ azHeadRank v := by
  cases u with
  | nil => simp [azHeadRank]
  | cons a _ =>
    cases v with
    | nil => simp [azVecLe] at h
    | cons b _ =>
      simp only [azVecLe, Bool.and_eq_true] at h
      cases a <;> cases b <;> simp [azLe, azHeadRank, azRank] at h ⊢
      split <;> split <;> omega

private theorem azVecGtGt_head_rank' {u v : List AZ}
    (hu : arcticIntHeadNonneg u = true) (h : azVecGtGt u v = true) :
    azHeadRank v < azHeadRank u := by
  cases u with
  | nil => simp [arcticIntHeadNonneg] at hu
  | cons a _ =>
    cases v with
    | nil => simp [azVecGtGt] at h
    | cons b _ =>
      simp only [arcticIntHeadNonneg] at hu
      simp only [azVecGtGt, Bool.and_eq_true] at h
      cases a with
      | none => simp [azNonneg] at hu
      | some x =>
        simp only [azNonneg, decide_eq_true_eq] at hu
        cases b with
        | none =>
          simp [azHeadRank, azRank, hu]
        | some y =>
          simp only [azGtGt, decide_eq_true_eq] at h
          simp [azHeadRank, azRank, hu]
          split <;> omega

theorem arctic_int_rel_sound {Sym : Type} (cert : ArcticIntCert Sym) (syms : List Sym)
    (R1 R2 : SRS Sym) (h_all : ∀ σ : Sym, σ ∈ syms)
    (h : checkArcticIntRel cert syms R1 R2 = true) : RelSN R1 R2 := by
  unfold checkArcticIntRel arcticIntExtendedMonotone at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hdim, hsyms⟩, hR1⟩, hR2⟩ := h
  have hshape : ∀ σ : Sym, ShapeAZ cert.dim (cert.interp σ).1 (cert.interp σ).2 := by
    intro σ
    exact shapeAZ_of_check ((hsyms σ (h_all σ)).1.1)
  have hnone : ∀ σ : Sym, ∀ x ∈ (cert.interp σ).2, x.isNone = true := by
    intro σ
    exact (hsyms σ (h_all σ)).1.2
  have hpos : ∀ σ : Sym, arcticIntTopLeftNonneg (cert.interp σ).1 = true ∨
      arcticIntHeadNonneg (cert.interp σ).2 = true := by
    intro σ
    exact Or.inl (hsyms σ (h_all σ)).2
  intro f hstep hinf
  let x0 := arcticIntStartVec cert.dim
  have hx0 : x0.length = cert.dim := azStartVec_length' hdim
  have hx0_nn : arcticIntHeadNonneg x0 = true := by
    simp [x0, arcticIntStartVec, arcticIntHeadNonneg, azNonneg]
  let φ : Nat → Nat := fun i => azHeadRank (evalArcticIntStr cert (f i) x0)
  apply no_inf_dec_nat φ
  · intro i
    rcases hstep i with h1 | h2
    · rcases step_iff.mp h1 with ⟨p, q, r, hr, hfi, hfi1⟩
      have hy : (evalArcticIntStr cert q x0).length = cert.dim :=
        evalArcticIntStr_length' cert hshape q hx0
      have hgt := evalArcticIntStr_rule_strict' cert hshape (hR1 r hr) hy
      have hgt' := evalArcticIntStr_mono_strict' cert hshape hnone p hgt
      have hnn : arcticIntHeadNonneg (evalArcticIntStr cert (f i) x0) = true :=
        evalArcticIntStr_head_nonneg' cert hdim hshape hpos (f i) hx0_nn
      change azHeadRank (evalArcticIntStr cert (f (i + 1)) x0) ≤
        azHeadRank (evalArcticIntStr cert (f i) x0)
      rw [hfi] at hnn ⊢
      rw [hfi1]
      simp only [List.append_assoc, evalArcticIntStr_append'] at hnn ⊢
      exact Nat.le_of_lt (azVecGtGt_head_rank' hnn hgt')
    · rcases step_iff.mp h2 with ⟨p, q, r, hr, hfi, hfi1⟩
      have hy : (evalArcticIntStr cert q x0).length = cert.dim :=
        evalArcticIntStr_length' cert hshape q hx0
      have hle := evalArcticIntStr_rule_weak' cert hshape (hR2 r hr) hy
      have hle' := evalArcticIntStr_mono_weak' cert p hle
      change azHeadRank (evalArcticIntStr cert (f (i + 1)) x0) ≤
        azHeadRank (evalArcticIntStr cert (f i) x0)
      rw [hfi, hfi1]
      simp only [List.append_assoc, evalArcticIntStr_append']
      exact azVecLe_head_rank' hle'
  · intro k
    obtain ⟨i, hki, h1⟩ := hinf k
    refine ⟨i, hki, ?_⟩
    rcases step_iff.mp h1 with ⟨p, q, r, hr, hfi, hfi1⟩
    have hy : (evalArcticIntStr cert q x0).length = cert.dim :=
      evalArcticIntStr_length' cert hshape q hx0
    have hgt := evalArcticIntStr_rule_strict' cert hshape (hR1 r hr) hy
    have hgt' := evalArcticIntStr_mono_strict' cert hshape hnone p hgt
    have hnn : arcticIntHeadNonneg (evalArcticIntStr cert (f i) x0) = true :=
      evalArcticIntStr_head_nonneg' cert hdim hshape hpos (f i) hx0_nn
    change azHeadRank (evalArcticIntStr cert (f (i + 1)) x0) <
      azHeadRank (evalArcticIntStr cert (f i) x0)
    rw [hfi] at hnn ⊢
    rw [hfi1]
    simp only [List.append_assoc, evalArcticIntStr_append'] at hnn ⊢
    exact azVecGtGt_head_rank' hnn hgt'

theorem arctic_int_full_sound {Sym : Type} (cert : ArcticIntCert Sym) (syms : List Sym)
    (R : SRS Sym) (h_all : ∀ σ : Sym, σ ∈ syms)
    (h : checkArcticIntFull cert syms R = true) : SN R := by
  have hrel : RelSN R [] := arctic_int_rel_sound cert syms R [] h_all h
  intro s0 _ ⟨f, _, hstep⟩
  exact hrel f (fun i => Or.inl (hstep i)) (fun k => ⟨k, Nat.le_refl k, hstep k⟩)

/-! ## 2. `Fin K` Completeness Helpers for R3-A SAT-Discovered `SemanticModel` -/

def finStatesAux (K : Nat) : (k : Nat) → k ≤ K → List (Fin K)
  | 0, _ => []
  | k + 1, hk => finStatesAux K k (Nat.le_trans (Nat.le_succ k) hk) ++ [⟨k, hk⟩]

def finStates (K : Nat) : List (Fin K) :=
  finStatesAux K K (Nat.le_refl K)

private theorem mem_finStatesAux (K : Nat) (k : Nat) (hk : k ≤ K) (q : Fin K)
    (hq : q.val < k) : q ∈ finStatesAux K k hk := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [finStatesAux, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    by_cases hlt : q.val < k
    · exact Or.inl (ih (Nat.le_trans (Nat.le_succ k) hk) hlt)
    · have heq : q.val = k := by omega
      exact Or.inr (Fin.ext heq)

theorem finStates_complete (K : Nat) (q : Fin K) : q ∈ finStates K :=
  mem_finStatesAux K K (Nat.le_refl K) q q.isLt

theorem finStates_ne_nil {K : Nat} (hK : 0 < K) : finStates K ≠ [] := by
  intro h
  have hmem : (⟨0, hK⟩ : Fin K) ∈ finStates K := finStates_complete K ⟨0, hK⟩
  rw [h] at hmem
  cases hmem

def allLabSyms {Sym : Type} (syms : List Sym) (K : Nat) : List (Sym × Fin K) :=
  syms.flatMap (fun σ => (finStates K).map (fun q => (σ, q)))

theorem allLabSyms_complete {Sym : Type} {syms : List Sym}
    (h_all : ∀ σ : Sym, σ ∈ syms) (K : Nat) :
    ∀ x : Sym × Fin K, x ∈ allLabSyms syms K := by
  intro ⟨σ, q⟩
  simp only [allLabSyms, List.mem_flatMap, List.mem_map]
  exact ⟨σ, h_all σ, q, finStates_complete K q, rfl⟩

/-! ## 3. Sparse / Block-Triangular Matrix Infrastructure -/

/-- Pure structural lookup returning `Option α` for fast kernel `decide`. -/
def listGetOpt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGetOpt xs n

/-- Check that a sparse row has strictly increasing column indices `j` in `[minCol, d)`. -/
def checkSortedSparseRow {α : Type} (d : Nat) : Nat → List (Nat × α) → Bool
  | _, [] => true
  | minCol, (j, _) :: rest =>
    decide (minCol ≤ j) && decide (j < d) && checkSortedSparseRow d (j + 1) rest

/-- Check that a sparse `d × d` matrix has `d` strictly sorted sparse rows with columns `< d`. -/
def checkShapeSparseMat {α : Type} (d : Nat) (M : List (List (Nat × α))) : Bool :=
  M.length == d && M.all (checkSortedSparseRow d 0)

/-- Expand a sorted sparse row (with indices `≥ k`) into a dense segment of length `n`. -/
def sortedSparseToDenseAux {α : Type} (zero : α) :
    Nat → Nat → List (Nat × α) → List α
  | _, 0, _ => []
  | k, n + 1, [] => zero :: sortedSparseToDenseAux zero (k + 1) n []
  | k, n + 1, (j, v) :: rest =>
    if j == k then v :: sortedSparseToDenseAux zero (k + 1) n rest
    else zero :: sortedSparseToDenseAux zero (k + 1) n ((j, v) :: rest)

def sortedSparseToDense {α : Type} (zero : α) (d : Nat) (row : List (Nat × α)) : List α :=
  sortedSparseToDenseAux zero 0 d row

def sparseMatToDense {α : Type} (zero : α) (d : Nat)
    (M : List (List (Nat × α))) : List (List α) :=
  M.map (sortedSparseToDense zero d)

def sparseIdMat {α : Type} (one : α) : Nat → List (List (Nat × α))
  | 0 => []
  | d + 1 => [(0, one)] :: (sparseIdMat one d).map (fun row => row.map (fun (j, v) => (j + 1, v)))

def sparseDotProd {α : Type} (zero : α) (add mul : α → α → α)
    (row : List (Nat × α)) (v : List α) : α :=
  match row with
  | [] => zero
  | (j, c) :: rest =>
    let vj := match listGetOpt v j with | some x => x | none => zero
    add (mul c vj) (sparseDotProd zero add mul rest v)

def sparseMatVecMul {α : Type} (zero : α) (add mul : α → α → α)
    (M : List (List (Nat × α))) (v : List α) : List α :=
  M.map (fun row => sparseDotProd zero add mul row v)

def sparseScaleRow {α : Type} (isZero : α → Bool) (mul : α → α → α)
    (c : α) (row : List (Nat × α)) : List (Nat × α) :=
  if isZero c then [] else row.map (fun (j, v) => (j, mul c v))

def sparseMergeAux {α : Type} (add : α → α → α)
    (t1 : List (Nat × α)) (rec : List (Nat × α) → List (Nat × α))
    (j1 : Nat) (a : α) : List (Nat × α) → List (Nat × α)
  | [] => (j1, a) :: t1
  | (j2, b) :: t2 =>
    if j1 < j2 then (j1, a) :: rec ((j2, b) :: t2)
    else if j2 < j1 then (j2, b) :: sparseMergeAux add t1 rec j1 a t2
    else (j1, add a b) :: rec t2

def sparseMergeRow {α : Type} (add : α → α → α) :
    List (Nat × α) → List (Nat × α) → List (Nat × α)
  | [], r2 => r2
  | (j1, a) :: t1, r2 => sparseMergeAux add t1 (sparseMergeRow add t1) j1 a r2

def sparseRowMatMul {α : Type} (isZero : α → Bool) (add mul : α → α → α)
    (r : List (Nat × α)) (B : List (List (Nat × α))) : List (Nat × α) :=
  match r with
  | [] => []
  | (j, c) :: rest =>
    let tail := sparseRowMatMul isZero add mul rest B
    if isZero c then tail
    else match listGetOpt B j with
      | some rowB => sparseMergeRow add (sparseScaleRow isZero mul c rowB) tail
      | none => tail

def sparseMatMul {α : Type} (isZero : α → Bool) (add mul : α → α → α)
    (A B : List (List (Nat × α))) : List (List (Nat × α)) :=
  A.map (fun row => sparseRowMatMul isZero add mul row B)

def sparseVecRelNil {α : Type} (zero : α) (rel : α → α → Bool) : List (Nat × α) → Bool
  | [] => true
  | (_, b) :: t2 => rel zero b && sparseVecRelNil zero rel t2

def sparseVecRelAux {α : Type} (zero : α) (rel : α → α → Bool)
    (t1 : List (Nat × α)) (rec : List (Nat × α) → Bool)
    (j1 : Nat) (a : α) : List (Nat × α) → Bool
  | [] => rel a zero && rec []
  | (j2, b) :: t2 =>
    if j1 < j2 then rel a zero && rec ((j2, b) :: t2)
    else if j2 < j1 then rel zero b && sparseVecRelAux zero rel t1 rec j1 a t2
    else rel a b && rec t2

def sparseVecRel {α : Type} (zero : α) (rel : α → α → Bool) :
    List (Nat × α) → List (Nat × α) → Bool
  | [], r2 => sparseVecRelNil zero rel r2
  | (j1, a) :: t1, r2 => sparseVecRelAux zero rel t1 (sparseVecRel zero rel t1) j1 a r2

def sparseMatRel {α : Type} (zero : α) (rel : α → α → Bool) :
    List (List (Nat × α)) → List (List (Nat × α)) → Bool
  | [], [] => true
  | r1 :: rs1, r2 :: rs2 => sparseVecRel zero rel r1 r2 && sparseMatRel zero rel rs1 rs2
  | _, _ => false

/-! ### Generic Sparse-to-Dense Equivalence Lemmas -/

private theorem listGetOpt_mem {α : Type} {xs : List α} {j : Nat} {x : α}
    (h : listGetOpt xs j = some x) : x ∈ xs := by
  induction xs generalizing j with
  | nil => simp [listGetOpt] at h
  | cons y ys ih =>
    cases j with
    | zero =>
      simp [listGetOpt] at h
      subst h
      exact List.mem_cons_self _ _
    | succ j =>
      exact List.mem_cons_of_mem y (ih h)

private theorem listGetOpt_eq_getElem {α : Type} (xs : List α) (k : Nat) (h : k < xs.length) :
    listGetOpt xs k = some xs[k] := by
  induction xs generalizing k with
  | nil => simp at h
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k (by simp at h; omega)

private theorem checkSortedSparseRow_mono {α : Type} (d : Nat) {m1 m2 : Nat}
    (hm : m1 ≤ m2) {r : List (Nat × α)} (hr : checkSortedSparseRow d m2 r = true) :
    checkSortedSparseRow d m1 r = true := by
  cases r with
  | nil => rfl
  | cons p rest =>
    simp only [checkSortedSparseRow, Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    exact ⟨⟨Nat.le_trans hm hr.1.1, hr.1.2⟩, hr.2⟩

private theorem checkSortedSparseRow_nil_of_ge {α : Type} {d m : Nat} (h : d ≤ m)
    {r : List (Nat × α)} (hr : checkSortedSparseRow d m r = true) : r = [] := by
  cases r with
  | nil => rfl
  | cons p rest =>
    simp only [checkSortedSparseRow, Bool.and_eq_true, decide_eq_true_eq] at hr
    omega

private theorem sortedSparseToDenseAux_length {α : Type} (zero : α) (k n : Nat)
    (r : List (Nat × α)) : (sortedSparseToDenseAux zero k n r).length = n := by
  induction n generalizing k r with
  | zero => simp [sortedSparseToDenseAux]
  | succ n ih =>
    cases r with
    | nil => simp [sortedSparseToDenseAux, ih]
    | cons p rest =>
      simp only [sortedSparseToDenseAux]
      split <;> simp [ih]

private theorem sortedSparseToDenseAux_nil_eq_replicate {α : Type} (zero : α) (k n : Nat) :
    sortedSparseToDenseAux zero k n [] = List.replicate n zero := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [sortedSparseToDenseAux, List.replicate_succ, ih]

private theorem sortedSparseToDenseAux_shift_map {α : Type} (zero : α) (k n : Nat)
    (r : List (Nat × α)) :
    sortedSparseToDenseAux zero (k + 1) n (r.map (fun (j, v) => (j + 1, v))) =
      sortedSparseToDenseAux zero k n r := by
  induction n generalizing k r with
  | zero => rfl
  | succ n ih =>
    cases r with
    | nil =>
      simp only [List.map_nil, sortedSparseToDenseAux_nil_eq_replicate]
    | cons p rest =>
      rcases p with ⟨j, v⟩
      simp only [List.map_cons, sortedSparseToDenseAux]
      have hbeq : ((j + 1) == (k + 1)) = (j == k) := by
        cases h : (j == k) <;> simp at h ⊢ <;> omega
      rw [hbeq]
      split
      · simp [ih (k + 1) rest]
      · have ih' := ih (k + 1) ((j, v) :: rest)
        simpa [List.map_cons] using ih'

private theorem sortedSparseToDenseAux_zero_shift {α : Type} (zero : α) (n : Nat)
    (r : List (Nat × α)) :
    sortedSparseToDenseAux zero 0 (n + 1) (r.map (fun (j, v) => (j + 1, v))) =
      zero :: sortedSparseToDenseAux zero 0 n r := by
  cases r with
  | nil =>
    simp only [List.map_nil, sortedSparseToDenseAux, sortedSparseToDenseAux_nil_eq_replicate]
  | cons p rest =>
    rcases p with ⟨j, v⟩
    simp only [List.map_cons, sortedSparseToDenseAux]
    have hbeq : ((j + 1) == 0) = false := by simp
    rw [hbeq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    congr 1
    simpa [List.map_cons] using sortedSparseToDenseAux_shift_map zero 0 n ((j, v) :: rest)

private theorem checkSortedSparseRow_shift_map {α : Type} (d m : Nat)
    (r : List (Nat × α)) (hr : checkSortedSparseRow d m r = true) :
    checkSortedSparseRow (d + 1) (m + 1) (r.map (fun (j, v) => (j + 1, v))) = true := by
  induction r generalizing m with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨j, v⟩
    simp only [checkSortedSparseRow, List.map_cons, Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    exact ⟨⟨by omega, by omega⟩, ih (j + 1) hr.2⟩

private theorem checkShapeSparseMat_sparseIdMat {α : Type} (one : α) (d : Nat) :
    checkShapeSparseMat d (sparseIdMat one d) = true := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [checkShapeSparseMat, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ih
    simp only [checkShapeSparseMat, sparseIdMat, List.length_cons, List.length_map,
      List.all_cons, List.all_map, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
    refine ⟨congrArg Nat.succ ih.1, ?_, ?_⟩
    · simp [checkSortedSparseRow]
    · intro row hrow
      exact checkSortedSparseRow_mono (d + 1) (Nat.zero_le 1)
        (checkSortedSparseRow_shift_map d 0 row (ih.2 row hrow))

private theorem checkSortedSparseRow_scale {α : Type} (d k : Nat) (isZero : α → Bool)
    (mul : α → α → α) (c : α) {row : List (Nat × α)}
    (hr : checkSortedSparseRow d k row = true) :
    checkSortedSparseRow d k (sparseScaleRow isZero mul c row) = true := by
  unfold sparseScaleRow
  split
  · rfl
  · induction row generalizing k with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.map_cons, checkSortedSparseRow, Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
      exact ⟨hr.1, ih (p.1 + 1) hr.2⟩

private theorem checkSortedSparseRow_merge_aux {α : Type} (d : Nat) (add : α → α → α)
    (t1 : List (Nat × α)) (rec : List (Nat × α) → List (Nat × α))
    (hrec : ∀ m r2, checkSortedSparseRow d m t1 = true → checkSortedSparseRow d m r2 = true →
      checkSortedSparseRow d m (rec r2) = true)
    (k j1 : Nat) (a : α) (r2 : List (Nat × α))
    (hk : k ≤ j1) (hj1 : j1 < d) (ht1 : checkSortedSparseRow d (j1 + 1) t1 = true)
    (hr2 : checkSortedSparseRow d k r2 = true) :
    checkSortedSparseRow d k (sparseMergeAux add t1 rec j1 a r2) = true := by
  induction r2 generalizing k with
  | nil =>
    simp only [sparseMergeAux, checkSortedSparseRow, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hk, hj1⟩, ht1⟩
  | cons p2 t2 ih2 =>
    rcases p2 with ⟨j2, b⟩
    simp only [checkSortedSparseRow, Bool.and_eq_true, decide_eq_true_eq] at hr2
    simp only [sparseMergeAux]
    split
    · next hlt =>
      simp only [checkSortedSparseRow, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨hk, hj1⟩, hrec (j1 + 1) ((j2, b) :: t2) ht1 ?_⟩
      simp only [checkSortedSparseRow, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hlt, hr2.1.2⟩, hr2.2⟩
    · next hnot1 =>
      split
      · next hlt2 =>
        simp only [checkSortedSparseRow, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hr2.1, ih2 (j2 + 1) hlt2 hr2.2⟩
      · next hnot2 =>
        have heq : j1 = j2 := by omega
        subst heq
        simp only [checkSortedSparseRow, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hk, hj1⟩, hrec (j1 + 1) t2 ht1 hr2.2⟩

private theorem checkSortedSparseRow_merge {α : Type} (d k : Nat) (add : α → α → α)
    {r1 r2 : List (Nat × α)}
    (h1 : checkSortedSparseRow d k r1 = true)
    (h2 : checkSortedSparseRow d k r2 = true) :
    checkSortedSparseRow d k (sparseMergeRow add r1 r2) = true := by
  induction r1 generalizing k r2 with
  | nil => exact h2
  | cons p1 t1 ih1 =>
    rcases p1 with ⟨j1, a⟩
    simp only [checkSortedSparseRow, Bool.and_eq_true, decide_eq_true_eq] at h1
    exact checkSortedSparseRow_merge_aux d add t1 (sparseMergeRow add t1)
      (fun m r2' ht1 hr2' => ih1 m ht1 hr2') k j1 a r2 h1.1.1 h1.1.2 h1.2 h2

private theorem checkSortedSparseRow_rowMatMul {α : Type} (d : Nat) (isZero : α → Bool)
    (add mul : α → α → α) (r : List (Nat × α)) (B : List (List (Nat × α)))
    (hB : ∀ row ∈ B, checkSortedSparseRow d 0 row = true) :
    checkSortedSparseRow d 0 (sparseRowMatMul isZero add mul r B) = true := by
  induction r with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨j, c⟩
    simp only [sparseRowMatMul]
    split
    · exact ih
    · cases hget : listGetOpt B j with
      | none => exact ih
      | some rowB =>
        have hmem : rowB ∈ B := listGetOpt_mem hget
        exact checkSortedSparseRow_merge d 0 add
          (checkSortedSparseRow_scale d 0 isZero mul c (hB rowB hmem)) ih

private theorem checkShapeSparseMat_matMul {α : Type} (d : Nat) (isZero : α → Bool)
    (add mul : α → α → α) (A B : List (List (Nat × α)))
    (hA : A.length = d) (hB : ∀ row ∈ B, checkSortedSparseRow d 0 row = true) :
    checkShapeSparseMat d (sparseMatMul isZero add mul A B) = true := by
  simp only [checkShapeSparseMat, sparseMatMul, List.length_map, List.all_map,
    Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  refine ⟨hA, fun row _ => checkSortedSparseRow_rowMatMul d isZero add mul row B hB⟩

private def vecAddGen {α : Type} (add : α → α → α) : List α → List α → List α
  | a :: as, b :: bs => add a b :: vecAddGen add as bs
  | _, _ => []

private def dotProdGen {α : Type} (zero : α) (add mul : α → α → α) : List α → List α → α
  | a :: as, b :: bs => add (mul a b) (dotProdGen zero add mul as bs)
  | _, _ => zero

private def rowMatMulGen {α : Type} (zero : α) (add mul : α → α → α) (d : Nat) :
    List α → List (List α) → List α
  | c :: cs, row :: rows =>
    vecAddGen add (row.map (mul c)) (rowMatMulGen zero add mul d cs rows)
  | _, _ => List.replicate d zero

private def vecRelGen {α : Type} (rel : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: as, b :: bs => rel a b && vecRelGen rel as bs
  | _, _ => false

private theorem map_mul_zero_eq_replicate {α : Type} (zero : α) (mul : α → α → α)
    (hmul_zero_l : ∀ x, mul zero x = zero) (u : List α) :
    u.map (mul zero) = List.replicate u.length zero := by
  induction u with
  | nil => rfl
  | cons x xs ih => simp [List.replicate_succ, hmul_zero_l, ih]

private theorem sortedSparseToDenseAux_scale {α : Type} (zero : α) (isZero : α → Bool)
    (mul : α → α → α) (hisZero : ∀ x, isZero x = true → x = zero)
    (hmul_zero_l : ∀ x, mul zero x = zero) (hmul_zero_r : ∀ x, mul x zero = zero)
    (c : α) (k n : Nat) (row : List (Nat × α)) :
    sortedSparseToDenseAux zero k n (sparseScaleRow isZero mul c row) =
      (sortedSparseToDenseAux zero k n row).map (mul c) := by
  unfold sparseScaleRow
  split
  · next hc =>
    have hc0 : c = zero := hisZero c hc
    rw [hc0, sortedSparseToDenseAux_nil_eq_replicate, map_mul_zero_eq_replicate zero mul hmul_zero_l,
      sortedSparseToDenseAux_length]
  · induction n generalizing k row with
    | zero => rfl
    | succ n ih =>
      cases row with
      | nil =>
        simp only [List.map_nil, sortedSparseToDenseAux, List.map_cons, hmul_zero_r]
        congr 1
        exact ih (k + 1) []
      | cons p rest =>
        rcases p with ⟨j, v⟩
        simp only [List.map_cons, sortedSparseToDenseAux]
        split
        · simp [ih (k + 1) rest]
        · congr 1
          · exact (hmul_zero_r c).symm
          · have ih' := ih (k + 1) ((j, v) :: rest)
            simpa [List.map_cons] using ih'

private theorem sparseMergeRow_nil_right {α : Type} (add : α → α → α) (r : List (Nat × α)) :
    sparseMergeRow add r [] = r := by
  cases r <;> rfl

private theorem sortedSparseToDenseAux_merge {α : Type} (zero : α) (add : α → α → α)
    (hadd_l : ∀ x, add zero x = x) (hadd_r : ∀ x, add x zero = x)
    (d k n : Nat) {r1 r2 : List (Nat × α)}
    (h1 : checkSortedSparseRow d k r1 = true)
    (h2 : checkSortedSparseRow d k r2 = true) :
    sortedSparseToDenseAux zero k n (sparseMergeRow add r1 r2) =
      vecAddGen add (sortedSparseToDenseAux zero k n r1) (sortedSparseToDenseAux zero k n r2) := by
  induction n generalizing k r1 r2 with
  | zero => rfl
  | succ n ih =>
    cases r1 with
    | nil =>
      cases r2 with
      | nil =>
        simp only [sparseMergeRow, sortedSparseToDenseAux, vecAddGen, hadd_l]
        congr 1
        exact ih (k + 1) (rfl : checkSortedSparseRow d (k + 1) [] = true)
          (rfl : checkSortedSparseRow d (k + 1) [] = true)
      | cons p2 t2 =>
        rcases p2 with ⟨j2, b⟩
        simp only [checkSortedSparseRow, Bool.and_eq_true, decide_eq_true_eq] at h2
        simp only [sparseMergeRow, sortedSparseToDenseAux]
        split
        · next hjk =>
          have hjk' : j2 = k := beq_iff_eq.mp hjk
          subst hjk'
          simp only [vecAddGen, hadd_l]
          congr 1
          exact ih (j2 + 1) (rfl : checkSortedSparseRow d (j2 + 1) [] = true) h2.2
        · next hjk_ne =>
          have hne : j2 ≠ k := by intro he; apply hjk_ne; simp [he]
          simp only [vecAddGen, hadd_l]
          congr 1
          refine ih (k + 1) (rfl : checkSortedSparseRow d (k + 1) [] = true) ?_
          simp only [checkSortedSparseRow, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨by omega, h2.1.2⟩, h2.2⟩
    | cons p1 t1 =>
      cases r2 with
      | nil =>
        rcases p1 with ⟨j1, a⟩
        simp only [checkSortedSparseRow, Bool.and_eq_true, decide_eq_true_eq] at h1
        simp only [sparseMergeRow, sparseMergeAux, sortedSparseToDenseAux]
        split
        · next hjk =>
          have hjk' : j1 = k := beq_iff_eq.mp hjk
          subst hjk'
          simp only [vecAddGen, hadd_r]
          congr 1
          have hih := ih (j1 + 1) h1.2 (rfl : checkSortedSparseRow d (j1 + 1) [] = true)
          simpa [sparseMergeRow_nil_right] using hih
        · next hjk_ne =>
          have hne : j1 ≠ k := by intro he; apply hjk_ne; simp [he]
          simp only [vecAddGen, hadd_r]
          congr 1
          have hm1 : checkSortedSparseRow d (k + 1) ((j1, a) :: t1) = true := by
            simp only [checkSortedSparseRow, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨by omega, h1.1.2⟩, h1.2⟩
          have hih := ih (k + 1) hm1 (rfl : checkSortedSparseRow d (k + 1) [] = true)
          simpa [sparseMergeRow_nil_right] using hih
      | cons p2 t2 =>
        rcases p1 with ⟨j1, a⟩
        rcases p2 with ⟨j2, b⟩
        simp only [checkSortedSparseRow, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
        simp only [sparseMergeRow, sparseMergeAux]
        split
        · next hlt1 =>
          simp only [sortedSparseToDenseAux]
          by_cases hjk1 : j1 = k
          · subst hjk1
            have hjk2 : (j2 == j1) = false := by
              cases h : (j2 == j1) <;> simp at h ⊢ <;> omega
            simp only [beq_self_eq_true, ↓reduceIte, hjk2, vecAddGen, hadd_r]
            congr 1
            refine ih (j1 + 1) h1.2 ?_
            simp only [checkSortedSparseRow, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨by omega, h2.1.2⟩, h2.2⟩
          · have hjk1' : (j1 == k) = false := by
              cases h : (j1 == k) <;> simp at h ⊢ <;> omega
            have hjk2 : (j2 == k) = false := by
              cases h : (j2 == k) <;> simp at h ⊢ <;> omega
            simp only [hjk1', hjk2, Bool.false_eq_true, ↓reduceIte, vecAddGen, hadd_l]
            congr 1
            have hm1 : checkSortedSparseRow d (k + 1) ((j1, a) :: t1) = true := by
              simp only [checkSortedSparseRow, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨by omega, h1.1.2⟩, h1.2⟩
            have hm2 : checkSortedSparseRow d (k + 1) ((j2, b) :: t2) = true := by
              simp only [checkSortedSparseRow, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨by omega, h2.1.2⟩, h2.2⟩
            have hih := ih (k + 1) hm1 hm2
            simpa [sparseMergeRow, sparseMergeAux, hlt1] using hih
        · next hnot1 =>
          split
          · next hlt2 =>
            simp only [sortedSparseToDenseAux]
            by_cases hjk2 : j2 = k
            · subst hjk2
              have hjk1 : (j1 == j2) = false := by
                cases h : (j1 == j2) <;> simp at h ⊢ <;> omega
              simp only [beq_self_eq_true, ↓reduceIte, hjk1, vecAddGen, hadd_l]
              congr 1
              change sortedSparseToDenseAux zero (j2 + 1) n (sparseMergeRow add ((j1, a) :: t1) t2) =
                vecAddGen add (sortedSparseToDenseAux zero (j2 + 1) n ((j1, a) :: t1))
                  (sortedSparseToDenseAux zero (j2 + 1) n t2)
              refine ih (j2 + 1) ?_ h2.2
              simp only [checkSortedSparseRow, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨by omega, h1.1.2⟩, h1.2⟩
            · have hjk1 : (j1 == k) = false := by
                cases h : (j1 == k) <;> simp at h ⊢ <;> omega
              have hjk2' : (j2 == k) = false := by
                cases h : (j2 == k) <;> simp at h ⊢ <;> omega
              simp only [hjk1, hjk2', Bool.false_eq_true, ↓reduceIte, vecAddGen, hadd_l]
              congr 1
              have hm1 : checkSortedSparseRow d (k + 1) ((j1, a) :: t1) = true := by
                simp only [checkSortedSparseRow, Bool.and_eq_true, decide_eq_true_eq]
                exact ⟨⟨by omega, h1.1.2⟩, h1.2⟩
              have hm2 : checkSortedSparseRow d (k + 1) ((j2, b) :: t2) = true := by
                simp only [checkSortedSparseRow, Bool.and_eq_true, decide_eq_true_eq]
                exact ⟨⟨by omega, h2.1.2⟩, h2.2⟩
              have hih := ih (k + 1) hm1 hm2
              simpa [sparseMergeRow, sparseMergeAux, hnot1, hlt2] using hih
          · next hnot2 =>
            have heq : j1 = j2 := by omega
            subst heq
            simp only [sortedSparseToDenseAux]
            by_cases hjk : j1 = k
            · subst hjk
              simp only [beq_self_eq_true, ↓reduceIte, vecAddGen]
              congr 1
              exact ih (j1 + 1) h1.2 h2.2
            · have hjk' : (j1 == k) = false := by
                cases h : (j1 == k) <;> simp at h ⊢ <;> omega
              simp only [hjk', Bool.false_eq_true, ↓reduceIte, vecAddGen, hadd_l]
              congr 1
              have hm1 : checkSortedSparseRow d (k + 1) ((j1, a) :: t1) = true := by
                simp only [checkSortedSparseRow, Bool.and_eq_true, decide_eq_true_eq]
                exact ⟨⟨by omega, h1.1.2⟩, h1.2⟩
              have hm2 : checkSortedSparseRow d (k + 1) ((j1, b) :: t2) = true := by
                simp only [checkSortedSparseRow, Bool.and_eq_true, decide_eq_true_eq]
                exact ⟨⟨by omega, h2.1.2⟩, h2.2⟩
              have hih := ih (k + 1) hm1 hm2
              simpa [sparseMergeRow, sparseMergeAux, hnot1, hnot2] using hih

private theorem sparseDotProd_eq_dense_aux {α : Type} (zero : α) (add mul : α → α → α)
    (hadd_l : ∀ x, add zero x = x) (hmul_zero_l : ∀ x, mul zero x = zero)
    (k n : Nat) (r : List (Nat × α)) (v : List α)
    (hr : checkSortedSparseRow (k + n) k r = true)
    (hv : v.length = k + n) :
    dotProdGen zero add mul (sortedSparseToDenseAux zero k n r) (v.drop k) =
      sparseDotProd zero add mul r v := by
  induction n generalizing k r with
  | zero =>
    have hr0 : r = [] := checkSortedSparseRow_nil_of_ge (Nat.le_refl k) hr
    subst hr0
    simp [sortedSparseToDenseAux, dotProdGen, sparseDotProd]
  | succ n ih =>
    have hlt_v : k < v.length := by omega
    have hdrop : v.drop k = v[k] :: v.drop (k + 1) := List.drop_eq_getElem_cons hlt_v
    rw [hdrop]
    cases r with
    | nil =>
      simp only [sortedSparseToDenseAux, dotProdGen, sparseDotProd, hmul_zero_l, hadd_l]
      have hnil := ih (k + 1) [] (by rfl) (by omega)
      simpa [sparseDotProd] using hnil
    | cons p rest =>
      rcases p with ⟨j, c⟩
      simp only [checkSortedSparseRow, Bool.and_eq_true, decide_eq_true_eq] at hr
      simp only [sortedSparseToDenseAux]
      by_cases hjk : j = k
      · subst hjk
        simp only [beq_self_eq_true, ↓reduceIte, dotProdGen, sparseDotProd]
        rw [listGetOpt_eq_getElem v j hlt_v]
        congr 1
        have hr' : checkSortedSparseRow (j + 1 + n) (j + 1) rest = true := by
          rw [Nat.add_right_comm]; exact hr.2
        exact ih (j + 1) rest hr' (by omega)
      · have hjk' : (j == k) = false := by
          cases h : (j == k) <;> simp at h ⊢ <;> omega
        simp only [hjk', Bool.false_eq_true, ↓reduceIte, dotProdGen, hmul_zero_l, hadd_l]
        have hr' : checkSortedSparseRow ((k + 1) + n) (k + 1) ((j, c) :: rest) = true := by
          simp only [checkSortedSparseRow, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          rw [Nat.add_right_comm]; exact hr.2
        exact ih (k + 1) ((j, c) :: rest) hr' (by omega)

private theorem sparseDotProd_eq_dense {α : Type} (zero : α) (add mul : α → α → α)
    (hadd_l : ∀ x, add zero x = x) (hmul_zero_l : ∀ x, mul zero x = zero)
    (d : Nat) (r : List (Nat × α)) (v : List α)
    (hr : checkSortedSparseRow d 0 r = true) (hv : v.length = d) :
    sparseDotProd zero add mul r v =
      dotProdGen zero add mul (sortedSparseToDense zero d r) v := by
  have h := sparseDotProd_eq_dense_aux zero add mul hadd_l hmul_zero_l 0 d r v
    (by simpa using hr) (by simpa using hv)
  simpa [sortedSparseToDense] using h.symm

private theorem vecAddGen_zero_left {α : Type} (zero : α) (add : α → α → α)
    (hadd_l : ∀ x, add zero x = x) (d : Nat) (u : List α) (hu : u.length = d) :
    vecAddGen add (List.replicate d zero) u = u := by
  induction d generalizing u with
  | zero =>
    cases u with
    | nil => rfl
    | cons _ _ => simp at hu
  | succ d ih =>
    cases u with
    | nil => simp at hu
    | cons x xs =>
      simp only [List.replicate_succ, vecAddGen, hadd_l]
      congr 1
      exact ih xs (by simp at hu; omega)

private theorem sortedSparseToDense_rowMatMul_aux {α : Type} (zero : α) (isZero : α → Bool)
    (add mul : α → α → α)
    (hadd_l : ∀ x, add zero x = x) (hadd_r : ∀ x, add x zero = x)
    (hisZero : ∀ x, isZero x = true → x = zero)
    (hmul_zero_l : ∀ x, mul zero x = zero) (hmul_zero_r : ∀ x, mul x zero = zero)
    (d k n : Nat) (r : List (Nat × α)) (B : List (List (Nat × α)))
    (hr : checkSortedSparseRow (k + n) k r = true)
    (hBlen : B.length = k + n)
    (hB : ∀ row ∈ B, checkSortedSparseRow d 0 row = true) :
    sortedSparseToDense zero d (sparseRowMatMul isZero add mul r B) =
      rowMatMulGen zero add mul d
        (sortedSparseToDenseAux zero k n r)
        ((B.map (sortedSparseToDense zero d)).drop k) := by
  induction n generalizing k r with
  | zero =>
    have hr0 : r = [] := checkSortedSparseRow_nil_of_ge (Nat.le_refl k) hr
    subst hr0
    simp [sparseRowMatMul, sortedSparseToDense, sortedSparseToDenseAux, rowMatMulGen,
      sortedSparseToDenseAux_nil_eq_replicate]
  | succ n ih =>
    have hlt_B : k < B.length := by omega
    have hB_mem : B[k] ∈ B := List.getElem_mem hlt_B
    have hdrop : (B.map (sortedSparseToDense zero d)).drop k =
        sortedSparseToDense zero d B[k] :: (B.map (sortedSparseToDense zero d)).drop (k + 1) := by
      rw [← List.map_drop, List.drop_eq_getElem_cons hlt_B, List.map_cons, List.map_drop]
    rw [hdrop]
    cases r with
    | nil =>
      simp only [sparseRowMatMul, sortedSparseToDenseAux, rowMatMulGen]
      have hih := ih (k + 1) [] (by rfl) (by omega)
      simp only [sparseRowMatMul] at hih
      rw [← hih]
      have hmap_zero : (sortedSparseToDense zero d B[k]).map (mul zero) = List.replicate d zero := by
        rw [map_mul_zero_eq_replicate zero mul hmul_zero_l, sortedSparseToDense,
          sortedSparseToDenseAux_length]
      rw [hmap_zero]
      simp only [sortedSparseToDense, sortedSparseToDenseAux_nil_eq_replicate]
      exact (vecAddGen_zero_left zero add hadd_l d _ (List.length_replicate d zero)).symm
    | cons p rest =>
      rcases p with ⟨j, c⟩
      simp only [checkSortedSparseRow, Bool.and_eq_true, decide_eq_true_eq] at hr
      by_cases hjk : j = k
      · subst hjk
        simp only [sortedSparseToDenseAux, beq_self_eq_true, ↓reduceIte, rowMatMulGen,
          sparseRowMatMul]
        have hr' : checkSortedSparseRow (j + 1 + n) (j + 1) rest = true := by
          rw [Nat.add_right_comm]; exact hr.2
        have hih := ih (j + 1) rest hr' (by omega)
        rw [← hih]
        by_cases hc : isZero c = true
        · simp only [hc, ↓reduceIte]
          have hc0 : c = zero := hisZero c hc
          have hmap_zero : (sortedSparseToDense zero d B[j]).map (mul c) =
              List.replicate d zero := by
            rw [hc0, map_mul_zero_eq_replicate zero mul hmul_zero_l, sortedSparseToDense,
              sortedSparseToDenseAux_length]
          rw [hmap_zero]
          have htail_len : (sortedSparseToDense zero d (sparseRowMatMul isZero add mul rest B)).length = d :=
            sortedSparseToDenseAux_length zero 0 d _
          exact (vecAddGen_zero_left zero add hadd_l d _ htail_len).symm
        · have hc_f : isZero c = false := by cases h : isZero c <;> simp_all
          simp only [hc_f, Bool.false_eq_true, ↓reduceIte]
          rw [listGetOpt_eq_getElem B j hlt_B]
          have hs1 : checkSortedSparseRow d 0 (sparseScaleRow isZero mul c B[j]) = true :=
            checkSortedSparseRow_scale d 0 isZero mul c (hB B[j] hB_mem)
          have hs2 : checkSortedSparseRow d 0 (sparseRowMatMul isZero add mul rest B) = true :=
            checkSortedSparseRow_rowMatMul d isZero add mul rest B hB
          unfold sortedSparseToDense
          rw [sortedSparseToDenseAux_merge zero add hadd_l hadd_r d 0 d hs1 hs2]
          congr 1
          exact sortedSparseToDenseAux_scale zero isZero mul hisZero hmul_zero_l hmul_zero_r c 0 d B[j]
      · have hjk' : (j == k) = false := by
          cases h : (j == k) <;> simp at h ⊢ <;> omega
        simp only [sortedSparseToDenseAux, hjk', Bool.false_eq_true, ↓reduceIte, rowMatMulGen]
        have hr' : checkSortedSparseRow ((k + 1) + n) (k + 1) ((j, c) :: rest) = true := by
          simp only [checkSortedSparseRow, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          rw [Nat.add_right_comm]; exact hr.2
        have hih := ih (k + 1) ((j, c) :: rest) hr' (by omega)
        rw [← hih]
        have hmap_zero : (sortedSparseToDense zero d B[k]).map (mul zero) = List.replicate d zero := by
          rw [map_mul_zero_eq_replicate zero mul hmul_zero_l, sortedSparseToDense,
            sortedSparseToDenseAux_length]
        rw [hmap_zero]
        have htail_len : (sortedSparseToDense zero d
            (sparseRowMatMul isZero add mul ((j, c) :: rest) B)).length = d :=
          sortedSparseToDenseAux_length zero 0 d _
        exact (vecAddGen_zero_left zero add hadd_l d _ htail_len).symm

private theorem sortedSparseToDense_rowMatMul {α : Type} (zero : α) (isZero : α → Bool)
    (add mul : α → α → α)
    (hadd_l : ∀ x, add zero x = x) (hadd_r : ∀ x, add x zero = x)
    (hisZero : ∀ x, isZero x = true → x = zero)
    (hmul_zero_l : ∀ x, mul zero x = zero) (hmul_zero_r : ∀ x, mul x zero = zero)
    (d : Nat) (r : List (Nat × α)) (B : List (List (Nat × α)))
    (hr : checkSortedSparseRow d 0 r = true)
    (hBlen : B.length = d)
    (hB : ∀ row ∈ B, checkSortedSparseRow d 0 row = true) :
    sortedSparseToDense zero d (sparseRowMatMul isZero add mul r B) =
      rowMatMulGen zero add mul d (sortedSparseToDense zero d r) (sparseMatToDense zero d B) := by
  have h := sortedSparseToDense_rowMatMul_aux zero isZero add mul hadd_l hadd_r hisZero
    hmul_zero_l hmul_zero_r d 0 d r B (by simpa using hr) (by simpa using hBlen) hB
  simpa [sortedSparseToDense, sparseMatToDense] using h

private theorem sparseVecRel_eq_dense_aux {α : Type} (zero : α) (rel : α → α → Bool)
    (hrel_zz : rel zero zero = true) (k n : Nat) (r1 r2 : List (Nat × α))
    (h1 : checkSortedSparseRow (k + n) k r1 = true)
    (h2 : checkSortedSparseRow (k + n) k r2 = true) :
    sparseVecRel zero rel r1 r2 =
      vecRelGen rel (sortedSparseToDenseAux zero k n r1) (sortedSparseToDenseAux zero k n r2) := by
  induction n generalizing k r1 r2 with
  | zero =>
    have hr1 : r1 = [] := checkSortedSparseRow_nil_of_ge (Nat.le_refl k) h1
    have hr2 : r2 = [] := checkSortedSparseRow_nil_of_ge (Nat.le_refl k) h2
    subst hr1; subst hr2
    simp [sparseVecRel, sparseVecRelNil, sortedSparseToDenseAux, vecRelGen]
  | succ n ih =>
    cases r1 with
    | nil =>
      cases r2 with
      | nil =>
        have hih := ih (k + 1) [] [] (by rfl) (by rfl)
        simp only [sparseVecRel, sparseVecRelNil] at hih ⊢
        simp [sortedSparseToDenseAux, vecRelGen, hrel_zz]
        simpa [sortedSparseToDenseAux, vecRelGen] using hih
      | cons p2 t2 =>
        rcases p2 with ⟨j2, b⟩
        simp only [checkSortedSparseRow, Bool.and_eq_true, decide_eq_true_eq] at h2
        simp only [sortedSparseToDenseAux]
        by_cases hjk : j2 = k
        · subst hjk
          simp only [beq_self_eq_true, ↓reduceIte, vecRelGen, sparseVecRel, sparseVecRelNil]
          congr 1
          have h2' : checkSortedSparseRow (j2 + 1 + n) (j2 + 1) t2 = true := by
            rw [Nat.add_right_comm]; exact h2.2
          exact ih (j2 + 1) [] t2 (by rfl) h2'
        · have hjk' : (j2 == k) = false := by
            cases h : (j2 == k) <;> simp at h ⊢ <;> omega
          simp only [hjk', Bool.false_eq_true, ↓reduceIte, vecRelGen, hrel_zz, Bool.true_and]
          have h2' : checkSortedSparseRow ((k + 1) + n) (k + 1) ((j2, b) :: t2) = true := by
            simp only [checkSortedSparseRow, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨⟨by omega, by omega⟩, ?_⟩
            rw [Nat.add_right_comm]; exact h2.2
          exact (ih (k + 1) [] ((j2, b) :: t2) (by rfl) h2')
    | cons p1 t1 =>
      rcases p1 with ⟨j1, a⟩
      simp only [checkSortedSparseRow, Bool.and_eq_true, decide_eq_true_eq] at h1
      cases r2 with
      | nil =>
        simp only [sortedSparseToDenseAux]
        by_cases hjk : j1 = k
        · subst hjk
          simp only [beq_self_eq_true, ↓reduceIte, vecRelGen, sparseVecRel, sparseVecRelAux]
          congr 1
          have h1' : checkSortedSparseRow (j1 + 1 + n) (j1 + 1) t1 = true := by
            rw [Nat.add_right_comm]; exact h1.2
          exact ih (j1 + 1) t1 [] h1' (by rfl)
        · have hjk' : (j1 == k) = false := by
            cases h : (j1 == k) <;> simp at h ⊢ <;> omega
          simp only [hjk', Bool.false_eq_true, ↓reduceIte, vecRelGen, hrel_zz, Bool.true_and]
          have h1' : checkSortedSparseRow ((k + 1) + n) (k + 1) ((j1, a) :: t1) = true := by
            simp only [checkSortedSparseRow, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨⟨by omega, by omega⟩, ?_⟩
            rw [Nat.add_right_comm]; exact h1.2
          exact (ih (k + 1) ((j1, a) :: t1) [] h1' (by rfl))
      | cons p2 t2 =>
        rcases p2 with ⟨j2, b⟩
        simp only [checkSortedSparseRow, Bool.and_eq_true, decide_eq_true_eq] at h2
        simp only [sortedSparseToDenseAux, sparseVecRel, sparseVecRelAux]
        split
        · next hlt1 =>
          by_cases hjk1 : j1 = k
          · subst hjk1
            have hjk2 : (j2 == j1) = false := by
              cases h : (j2 == j1) <;> simp at h ⊢ <;> omega
            simp only [beq_self_eq_true, ↓reduceIte, hjk2, vecRelGen]
            congr 1
            have h1' : checkSortedSparseRow (j1 + 1 + n) (j1 + 1) t1 = true := by
              rw [Nat.add_right_comm]; exact h1.2
            refine ih (j1 + 1) t1 ((j2, b) :: t2) h1' ?_
            simp only [checkSortedSparseRow, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨⟨by omega, by omega⟩, ?_⟩
            rw [Nat.add_right_comm]; exact h2.2
          · have hjk1' : (j1 == k) = false := by
              cases h : (j1 == k) <;> simp at h ⊢ <;> omega
            have hjk2' : (j2 == k) = false := by
              cases h : (j2 == k) <;> simp at h ⊢ <;> omega
            simp only [hjk1', hjk2', Bool.false_eq_true, ↓reduceIte, vecRelGen, hrel_zz,
              Bool.true_and]
            have h1' : checkSortedSparseRow ((k + 1) + n) (k + 1) ((j1, a) :: t1) = true := by
              simp only [checkSortedSparseRow, Bool.and_eq_true, decide_eq_true_eq]
              refine ⟨⟨by omega, by omega⟩, ?_⟩
              rw [Nat.add_right_comm]; exact h1.2
            have h2' : checkSortedSparseRow ((k + 1) + n) (k + 1) ((j2, b) :: t2) = true := by
              simp only [checkSortedSparseRow, Bool.and_eq_true, decide_eq_true_eq]
              refine ⟨⟨by omega, by omega⟩, ?_⟩
              rw [Nat.add_right_comm]; exact h2.2
            have hih := ih (k + 1) ((j1, a) :: t1) ((j2, b) :: t2) h1' h2'
            simpa [sparseVecRel, sparseVecRelAux, hlt1] using hih
        · next hnot1 =>
          split
          · next hlt2 =>
            by_cases hjk2 : j2 = k
            · subst hjk2
              have hjk1 : (j1 == j2) = false := by
                cases h : (j1 == j2) <;> simp at h ⊢ <;> omega
              simp only [beq_self_eq_true, ↓reduceIte, hjk1, vecRelGen]
              congr 1
              have h2' : checkSortedSparseRow (j2 + 1 + n) (j2 + 1) t2 = true := by
                rw [Nat.add_right_comm]; exact h2.2
              refine ih (j2 + 1) ((j1, a) :: t1) t2 ?_ h2'
              simp only [checkSortedSparseRow, Bool.and_eq_true, decide_eq_true_eq]
              refine ⟨⟨by omega, by omega⟩, ?_⟩
              rw [Nat.add_right_comm]; exact h1.2
            · have hjk1' : (j1 == k) = false := by
                cases h : (j1 == k) <;> simp at h ⊢ <;> omega
              have hjk2' : (j2 == k) = false := by
                cases h : (j2 == k) <;> simp at h ⊢ <;> omega
              simp only [hjk1', hjk2', Bool.false_eq_true, ↓reduceIte, vecRelGen, hrel_zz,
                Bool.true_and]
              have h1' : checkSortedSparseRow ((k + 1) + n) (k + 1) ((j1, a) :: t1) = true := by
                simp only [checkSortedSparseRow, Bool.and_eq_true, decide_eq_true_eq]
                refine ⟨⟨by omega, by omega⟩, ?_⟩
                rw [Nat.add_right_comm]; exact h1.2
              have h2' : checkSortedSparseRow ((k + 1) + n) (k + 1) ((j2, b) :: t2) = true := by
                simp only [checkSortedSparseRow, Bool.and_eq_true, decide_eq_true_eq]
                refine ⟨⟨by omega, by omega⟩, ?_⟩
                rw [Nat.add_right_comm]; exact h2.2
              have hih := ih (k + 1) ((j1, a) :: t1) ((j2, b) :: t2) h1' h2'
              simpa [sparseVecRel, sparseVecRelAux, hnot1, hlt2] using hih
          · next hnot2 =>
            have heq : j1 = j2 := by omega
            subst heq
            by_cases hjk : j1 = k
            · subst hjk
              simp only [beq_self_eq_true, ↓reduceIte, vecRelGen]
              congr 1
              have h1' : checkSortedSparseRow (j1 + 1 + n) (j1 + 1) t1 = true := by
                rw [Nat.add_right_comm]; exact h1.2
              have h2' : checkSortedSparseRow (j1 + 1 + n) (j1 + 1) t2 = true := by
                rw [Nat.add_right_comm]; exact h2.2
              exact ih (j1 + 1) t1 t2 h1' h2'
            · have hjk' : (j1 == k) = false := by
                cases h : (j1 == k) <;> simp at h ⊢ <;> omega
              simp only [hjk', Bool.false_eq_true, ↓reduceIte, vecRelGen, hrel_zz, Bool.true_and]
              have h1' : checkSortedSparseRow ((k + 1) + n) (k + 1) ((j1, a) :: t1) = true := by
                simp only [checkSortedSparseRow, Bool.and_eq_true, decide_eq_true_eq]
                refine ⟨⟨by omega, by omega⟩, ?_⟩
                rw [Nat.add_right_comm]; exact h1.2
              have h2' : checkSortedSparseRow ((k + 1) + n) (k + 1) ((j1, b) :: t2) = true := by
                simp only [checkSortedSparseRow, Bool.and_eq_true, decide_eq_true_eq]
                refine ⟨⟨by omega, by omega⟩, ?_⟩
                rw [Nat.add_right_comm]; exact h2.2
              have hih := ih (k + 1) ((j1, a) :: t1) ((j1, b) :: t2) h1' h2'
              simpa [sparseVecRel, sparseVecRelAux, hnot1, hnot2] using hih

private theorem sparseVecRel_eq_dense {α : Type} (zero : α) (rel : α → α → Bool)
    (hrel_zz : rel zero zero = true) (d : Nat) (r1 r2 : List (Nat × α))
    (h1 : checkSortedSparseRow d 0 r1 = true)
    (h2 : checkSortedSparseRow d 0 r2 = true) :
    sparseVecRel zero rel r1 r2 =
      vecRelGen rel (sortedSparseToDense zero d r1) (sortedSparseToDense zero d r2) := by
  exact sparseVecRel_eq_dense_aux zero rel hrel_zz 0 d r1 r2 (by simpa using h1) (by simpa using h2)

/-! ### 3a. Sparse / Block-Triangular Natural Matrix Certificates (`BlockTriNatCert`) -/

structure BlockTriNatCert (Sym : Type) where
  dim : Nat
  interp : Sym → List (List (Nat × Nat)) × List Nat

def blockTriNatTopLeftGeOne : List (List (Nat × Nat)) → Bool
  | ((0, x) :: _) :: _ => decide (1 ≤ x)
  | _ => false

def blockTriNatExtendedMonotone {Sym : Type} (cert : BlockTriNatCert Sym)
    (syms : List Sym) : Bool :=
  decide (1 ≤ cert.dim) &&
    syms.all (fun σ =>
      let (m, v) := cert.interp σ
      checkShapeSparseMat cert.dim m && v.length == cert.dim && blockTriNatTopLeftGeOne m)

def blockTriNatWeaklyMonotone {Sym : Type} (cert : BlockTriNatCert Sym)
    (syms : List Sym) : Bool :=
  decide (1 ≤ cert.dim) &&
    syms.all (fun σ =>
      let (m, v) := cert.interp σ
      checkShapeSparseMat cert.dim m && v.length == cert.dim)

def natIsZero (x : Nat) : Bool := x == 0
def natLeBool (a b : Nat) : Bool := decide (a ≤ b)

def composeBlockTriNatAffine (_d : Nat)
    (a1 a2 : List (List (Nat × Nat)) × List Nat) : List (List (Nat × Nat)) × List Nat :=
  (sparseMatMul natIsZero Nat.add Nat.mul a1.1 a2.1,
   vecAdd (sparseMatVecMul 0 Nat.add Nat.mul a1.1 a2.2) a1.2)

def evalBlockTriNatAffine {Sym : Type} (cert : BlockTriNatCert Sym) :
    List Sym → List (List (Nat × Nat)) × List Nat
  | [] => (sparseIdMat 1 cert.dim, zeroVec cert.dim)
  | [σ] => cert.interp σ
  | σ :: rest => composeBlockTriNatAffine cert.dim (cert.interp σ) (evalBlockTriNatAffine cert rest)

def checkBlockTriNatRuleStrict {Sym : Type} (cert : BlockTriNatCert Sym) (r : Rule Sym) : Bool :=
  let (ml, vl) := evalBlockTriNatAffine cert r.lhs
  let (mr, vr) := evalBlockTriNatAffine cert r.rhs
  sparseMatRel 0 natLeBool mr ml && natVecStrictGt vl vr

def checkBlockTriNatRuleWeak {Sym : Type} (cert : BlockTriNatCert Sym) (r : Rule Sym) : Bool :=
  let (ml, vl) := evalBlockTriNatAffine cert r.lhs
  let (mr, vr) := evalBlockTriNatAffine cert r.rhs
  sparseMatRel 0 natLeBool mr ml && natVecLe vr vl

def checkBlockTriNatRel {Sym : Type} (cert : BlockTriNatCert Sym) (syms : List Sym)
    (R1 R2 : SRS Sym) : Bool :=
  blockTriNatExtendedMonotone cert syms &&
    R1.all (checkBlockTriNatRuleStrict cert) &&
    R2.all (checkBlockTriNatRuleWeak cert)

def checkBlockTriNatRelTop {Sym : Type} (cert : BlockTriNatCert Sym) (syms : List Sym)
    (R1 R2 : SRS Sym) : Bool :=
  blockTriNatWeaklyMonotone cert syms &&
    R1.all (checkBlockTriNatRuleStrict cert) &&
    R2.all (checkBlockTriNatRuleWeak cert)

def checkBlockTriNatFull {Sym : Type} (cert : BlockTriNatCert Sym) (syms : List Sym)
    (R : SRS Sym) : Bool :=
  checkBlockTriNatRel cert syms R []

def toNatRuleCert {Sym : Type} (cert : BlockTriNatCert Sym) : NatRuleCert Sym where
  dim := cert.dim
  interp σ := (sparseMatToDense 0 cert.dim (cert.interp σ).1, (cert.interp σ).2)

private theorem nat_dotProdGen_eq (r v : List Nat) :
    dotProdGen 0 Nat.add Nat.mul r v = dotProd r v := by
  induction r generalizing v with
  | nil => simp [dotProdGen, dotProd]
  | cons a as ih =>
    cases v with
    | nil => simp [dotProdGen, dotProd]
    | cons b bs => simp [dotProdGen, dotProd, ih bs]

private theorem nat_vecAddGen_eq (u v : List Nat) :
    vecAddGen Nat.add u v = vecAdd u v := by
  induction u generalizing v with
  | nil => simp [vecAddGen, vecAdd]
  | cons a as ih =>
    cases v with
    | nil => simp [vecAddGen, vecAdd]
    | cons b bs => simp [vecAddGen, vecAdd, ih bs]

private theorem nat_rowMatMulGen_eq (d : Nat) (r : List Nat) (B : List (List Nat)) :
    rowMatMulGen 0 Nat.add Nat.mul d r B = rowMatMul d r B := by
  induction r generalizing B with
  | nil => rfl
  | cons c cs ih =>
    cases B with
    | nil => rfl
    | cons row rows =>
      simp only [rowMatMulGen, rowMatMul, nat_vecAddGen_eq]
      congr 1
      exact ih rows

private theorem nat_vecRelGen_eq (u v : List Nat) :
    vecRelGen natLeBool u v = natVecLe u v := by
  induction u generalizing v with
  | nil => cases v <;> rfl
  | cons a as ih =>
    cases v with
    | nil => rfl
    | cons b bs => simp [vecRelGen, natVecLe, natLeBool, ih]

private theorem sparseMatToDense_natIdMat (d : Nat) :
    sparseMatToDense 0 d (sparseIdMat 1 d) = idMat d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [sparseMatToDense, sparseIdMat, List.map_cons, List.map_map, idMat]
    congr 1
    · simp only [sortedSparseToDense, sortedSparseToDenseAux, beq_self_eq_true, ↓reduceIte,
        sortedSparseToDenseAux_nil_eq_replicate]
      rfl
    · rw [← ih]
      simp only [sparseMatToDense, List.map_map]
      apply List.map_congr_left
      intro row _
      exact sortedSparseToDenseAux_zero_shift 0 d row

private theorem checkShapeSparseMat_toNat {d : Nat} {M : List (List (Nat × Nat))} {v : List Nat}
    (hm : checkShapeSparseMat d M = true) (hv : v.length == d) :
    checkShapeNat d (sparseMatToDense 0 d M) v = true := by
  simp only [checkShapeSparseMat, Bool.and_eq_true, beq_iff_eq] at hm
  simp only [checkShapeNat, sparseMatToDense, List.length_map, Bool.and_eq_true,
    beq_iff_eq, List.all_eq_true]
  refine ⟨⟨hm.1, fun r hr => ?_⟩, ?_⟩
  · simp only [List.mem_map] at hr
    rcases hr with ⟨row, _, rfl⟩
    exact sortedSparseToDenseAux_length 0 0 d row
  · simpa using hv

private theorem blockTriNatTopLeft_toNat {d : Nat} {M : List (List (Nat × Nat))}
    (hd : 1 ≤ d) (htl : blockTriNatTopLeftGeOne M = true) :
    natTopLeftGeOne (sparseMatToDense 0 d M) = true := by
  cases M with
  | nil => simp [blockTriNatTopLeftGeOne] at htl
  | cons r0 rs =>
    cases r0 with
    | nil => simp [blockTriNatTopLeftGeOne] at htl
    | cons p rest =>
      rcases p with ⟨j, x⟩
      cases j with
      | zero =>
        cases d with
        | zero => omega
        | succ d' =>
          simp only [blockTriNatTopLeftGeOne, decide_eq_true_eq] at htl
          simp [sparseMatToDense, sortedSparseToDense, sortedSparseToDenseAux, natTopLeftGeOne, htl]
      | succ j' => simp [blockTriNatTopLeftGeOne] at htl

private theorem nat_vecAdd_length' {u v : List Nat} {d : Nat}
    (hu : u.length = d) (hv : v.length = d) : (vecAdd u v).length = d := by
  induction u generalizing v d with
  | nil => cases v <;> simp_all [vecAdd]
  | cons _ _ ih =>
    cases v with
    | nil => simp at hu hv; omega
    | cons _ _ =>
      cases d with
      | zero => simp at hu
      | succ d' => simp at hu hv; simp [vecAdd, ih hu hv]

private theorem evalBlockTriNatAffine_vec_length {Sym : Type} (cert : BlockTriNatCert Sym)
    (hshape : ∀ σ : Sym, checkShapeSparseMat cert.dim (cert.interp σ).1 = true ∧
      (cert.interp σ).2.length = cert.dim)
    (s : List Sym) :
    (evalBlockTriNatAffine cert s).2.length = cert.dim := by
  match s with
  | [] => simp [evalBlockTriNatAffine, zeroVec]
  | [σ] => exact (hshape σ).2
  | σ :: τ :: rest =>
    simp only [evalBlockTriNatAffine, composeBlockTriNatAffine]
    have hσ := (hshape σ).1
    simp only [checkShapeSparseMat, Bool.and_eq_true, beq_iff_eq] at hσ
    apply nat_vecAdd_length'
    · simp [sparseMatVecMul, hσ.1]
    · exact (hshape σ).2

private theorem evalBlockTriNatAffine_eq {Sym : Type} (cert : BlockTriNatCert Sym)
    (hshape : ∀ σ : Sym, checkShapeSparseMat cert.dim (cert.interp σ).1 = true ∧
      (cert.interp σ).2.length = cert.dim)
    (s : List Sym) :
    checkShapeSparseMat cert.dim (evalBlockTriNatAffine cert s).1 = true ∧
    (sparseMatToDense 0 cert.dim (evalBlockTriNatAffine cert s).1,
     (evalBlockTriNatAffine cert s).2) = evalNatAffine (toNatRuleCert cert) s := by
  match s with
  | [] =>
    refine ⟨checkShapeSparseMat_sparseIdMat 1 cert.dim, ?_⟩
    simp [evalBlockTriNatAffine, evalNatAffine, toNatRuleCert, sparseMatToDense_natIdMat]
  | [σ] =>
    refine ⟨(hshape σ).1, ?_⟩
    rfl
  | σ :: τ :: rest =>
    have ih := evalBlockTriNatAffine_eq cert hshape (τ :: rest)
    have hσ := (hshape σ).1
    have hσ_len : (cert.interp σ).1.length = cert.dim := by
      simp only [checkShapeSparseMat, Bool.and_eq_true, beq_iff_eq] at hσ
      exact hσ.1
    have hrest_shape := ih.1
    simp only [checkShapeSparseMat, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hrest_shape
    refine ⟨checkShapeSparseMat_matMul cert.dim natIsZero Nat.add Nat.mul
      (cert.interp σ).1 (evalBlockTriNatAffine cert (τ :: rest)).1 hσ_len hrest_shape.2, ?_⟩
    simp only [evalBlockTriNatAffine, composeBlockTriNatAffine, evalNatAffine, composeNatAffine]
    have hmat : sparseMatToDense 0 cert.dim (sparseMatMul natIsZero Nat.add Nat.mul
        (cert.interp σ).1 (evalBlockTriNatAffine cert (τ :: rest)).1) =
        matMul cert.dim (sparseMatToDense 0 cert.dim (cert.interp σ).1)
          (sparseMatToDense 0 cert.dim (evalBlockTriNatAffine cert (τ :: rest)).1) := by
      simp only [sparseMatToDense, sparseMatMul, matMul, List.map_map]
      apply List.map_congr_left
      intro row hrow
      have hrow_s : checkSortedSparseRow cert.dim 0 row = true := by
        simp only [checkShapeSparseMat, Bool.and_eq_true, List.all_eq_true] at hσ
        exact hσ.2 row hrow
      simp only [Function.comp_def]
      rw [sortedSparseToDense_rowMatMul 0 natIsZero Nat.add Nat.mul
        Nat.zero_add Nat.add_zero (fun _ h => beq_iff_eq.mp h) Nat.zero_mul Nat.mul_zero
        cert.dim row _ hrow_s hrest_shape.1 hrest_shape.2, nat_rowMatMulGen_eq]
      rfl
    have hv_len : (evalBlockTriNatAffine cert (τ :: rest)).2.length = cert.dim :=
      evalBlockTriNatAffine_vec_length cert hshape (τ :: rest)
    have hvec : sparseMatVecMul 0 Nat.add Nat.mul (cert.interp σ).1
        (evalBlockTriNatAffine cert (τ :: rest)).2 =
        matVecMul (sparseMatToDense 0 cert.dim (cert.interp σ).1)
          (evalBlockTriNatAffine cert (τ :: rest)).2 := by
      simp only [sparseMatVecMul, matVecMul, sparseMatToDense, List.map_map]
      apply List.map_congr_left
      intro row hrow
      have hrow_s : checkSortedSparseRow cert.dim 0 row = true := by
        simp only [checkShapeSparseMat, Bool.and_eq_true, List.all_eq_true] at hσ
        exact hσ.2 row hrow
      simp only [Function.comp_def]
      rw [sparseDotProd_eq_dense 0 Nat.add Nat.mul Nat.zero_add Nat.zero_mul
        cert.dim row _ hrow_s hv_len, nat_dotProdGen_eq]
    have hrest_eq : (evalBlockTriNatAffine cert (τ :: rest)).2 =
        (evalNatAffine (toNatRuleCert cert) (τ :: rest)).2 :=
      congrArg Prod.snd ih.2
    have hrest_mat : sparseMatToDense 0 cert.dim (evalBlockTriNatAffine cert (τ :: rest)).1 =
        (evalNatAffine (toNatRuleCert cert) (τ :: rest)).1 :=
      congrArg Prod.fst ih.2
    rw [hmat, hvec, hrest_mat, hrest_eq]
    rfl

private theorem sparseMatRel_nat_eq_dense (d : Nat) (M1 M2 : List (List (Nat × Nat)))
    (h1 : ∀ r ∈ M1, checkSortedSparseRow d 0 r = true)
    (h2 : ∀ r ∈ M2, checkSortedSparseRow d 0 r = true) :
    sparseMatRel 0 natLeBool M1 M2 =
      natMatLe (sparseMatToDense 0 d M1) (sparseMatToDense 0 d M2) := by
  induction M1 generalizing M2 with
  | nil => cases M2 <;> rfl
  | cons r1 rs1 ih =>
    cases M2 with
    | nil => rfl
    | cons r2 rs2 =>
      simp only [sparseMatRel, sparseMatToDense, List.map_cons, natMatLe]
      congr 1
      · rw [sparseVecRel_eq_dense 0 natLeBool (by decide) d r1 r2
          (h1 r1 (by simp)) (h2 r2 (by simp)), nat_vecRelGen_eq]
      · exact ih rs2 (fun r hr => h1 r (by simp [hr])) (fun r hr => h2 r (by simp [hr]))

theorem blockTriNat_rel_sound {Sym : Type} (cert : BlockTriNatCert Sym) (syms : List Sym)
    (R1 R2 : SRS Sym) (h_all : ∀ σ : Sym, σ ∈ syms)
    (h : checkBlockTriNatRel cert syms R1 R2 = true) : RelSN R1 R2 := by
  unfold checkBlockTriNatRel blockTriNatExtendedMonotone at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hdim, hsyms⟩, hR1⟩, hR2⟩ := h
  have hshape : ∀ σ : Sym, checkShapeSparseMat cert.dim (cert.interp σ).1 = true ∧
      (cert.interp σ).2.length = cert.dim := by
    intro σ
    have hσ := hsyms σ (h_all σ)
    exact ⟨hσ.1.1, beq_iff_eq.mp hσ.1.2⟩
  refine natural_matrix_rel_sound (toNatRuleCert cert) syms R1 R2 h_all ?_
  unfold checkNatRel natExtendedMonotone
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨hdim, fun σ hσ => ?_⟩, fun r hr => ?_⟩, fun r hr => ?_⟩
  · have hs := hsyms σ hσ
    exact ⟨checkShapeSparseMat_toNat hs.1.1 hs.1.2,
      blockTriNatTopLeft_toNat hdim hs.2⟩
  · have hr' := hR1 r hr
    unfold checkBlockTriNatRuleStrict at hr'
    simp only [Bool.and_eq_true] at hr'
    have hl := evalBlockTriNatAffine_eq cert hshape r.lhs
    have hr_ev := evalBlockTriNatAffine_eq cert hshape r.rhs
    unfold checkNatRuleStrict
    rw [← hl.2, ← hr_ev.2]
    simp only [Bool.and_eq_true]
    refine ⟨?_, hr'.2⟩
    have hml := hl.1
    have hmr := hr_ev.1
    simp only [checkShapeSparseMat, Bool.and_eq_true, List.all_eq_true] at hml hmr
    rw [← sparseMatRel_nat_eq_dense cert.dim _ _ hmr.2 hml.2]
    exact hr'.1
  · have hr' := hR2 r hr
    unfold checkBlockTriNatRuleWeak at hr'
    simp only [Bool.and_eq_true] at hr'
    have hl := evalBlockTriNatAffine_eq cert hshape r.lhs
    have hr_ev := evalBlockTriNatAffine_eq cert hshape r.rhs
    unfold checkNatRuleWeak
    rw [← hl.2, ← hr_ev.2]
    simp only [Bool.and_eq_true]
    refine ⟨?_, hr'.2⟩
    have hml := hl.1
    have hmr := hr_ev.1
    simp only [checkShapeSparseMat, Bool.and_eq_true, List.all_eq_true] at hml hmr
    rw [← sparseMatRel_nat_eq_dense cert.dim _ _ hmr.2 hml.2]
    exact hr'.1

theorem blockTriNat_rel_top_sound {Sym : Type} (cert : BlockTriNatCert Sym) (syms : List Sym)
    (R1 R2 : SRS Sym) (h_all : ∀ σ : Sym, σ ∈ syms)
    (h : checkBlockTriNatRelTop cert syms R1 R2 = true) : RelTopSN R1 R2 := by
  unfold checkBlockTriNatRelTop blockTriNatWeaklyMonotone at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hdim, hsyms⟩, hR1⟩, hR2⟩ := h
  have hshape : ∀ σ : Sym, checkShapeSparseMat cert.dim (cert.interp σ).1 = true ∧
      (cert.interp σ).2.length = cert.dim := by
    intro σ
    have hσ := hsyms σ (h_all σ)
    exact ⟨hσ.1, beq_iff_eq.mp hσ.2⟩
  refine natural_matrix_rel_top_sound (toNatRuleCert cert) syms R1 R2 h_all ?_
  unfold checkNatRelTop natWeaklyMonotone
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨hdim, fun σ hσ => ?_⟩, fun r hr => ?_⟩, fun r hr => ?_⟩
  · have hs := hsyms σ hσ
    exact checkShapeSparseMat_toNat hs.1 hs.2
  · have hr' := hR1 r hr
    unfold checkBlockTriNatRuleStrict at hr'
    simp only [Bool.and_eq_true] at hr'
    have hl := evalBlockTriNatAffine_eq cert hshape r.lhs
    have hr_ev := evalBlockTriNatAffine_eq cert hshape r.rhs
    unfold checkNatRuleStrict
    rw [← hl.2, ← hr_ev.2]
    simp only [Bool.and_eq_true]
    refine ⟨?_, hr'.2⟩
    have hml := hl.1
    have hmr := hr_ev.1
    simp only [checkShapeSparseMat, Bool.and_eq_true, List.all_eq_true] at hml hmr
    rw [← sparseMatRel_nat_eq_dense cert.dim _ _ hmr.2 hml.2]
    exact hr'.1
  · have hr' := hR2 r hr
    unfold checkBlockTriNatRuleWeak at hr'
    simp only [Bool.and_eq_true] at hr'
    have hl := evalBlockTriNatAffine_eq cert hshape r.lhs
    have hr_ev := evalBlockTriNatAffine_eq cert hshape r.rhs
    unfold checkNatRuleWeak
    rw [← hl.2, ← hr_ev.2]
    simp only [Bool.and_eq_true]
    refine ⟨?_, hr'.2⟩
    have hml := hl.1
    have hmr := hr_ev.1
    simp only [checkShapeSparseMat, Bool.and_eq_true, List.all_eq_true] at hml hmr
    rw [← sparseMatRel_nat_eq_dense cert.dim _ _ hmr.2 hml.2]
    exact hr'.1

theorem blockTriNat_sound {Sym : Type} (cert : BlockTriNatCert Sym) (syms : List Sym)
    (R : SRS Sym) (h_all : ∀ σ : Sym, σ ∈ syms)
    (h : checkBlockTriNatFull cert syms R = true) : SN R := by
  have hrel : RelSN R [] := blockTriNat_rel_sound cert syms R [] h_all h
  intro s0 _ ⟨f, _, hstep⟩
  exact hrel f (fun i => Or.inl (hstep i)) (fun k => ⟨k, Nat.le_refl k, hstep k⟩)

/-! ### 3b. Sparse / Block-Triangular Arctic-Nat Certificates (`BlockTriArcticCert`) -/

structure BlockTriArcticCert (Sym : Type) where
  dim : Nat
  interp : Sym → List (List (Nat × AN)) × List AN

def blockTriArcticTopLeftIsSome : List (List (Nat × AN)) → Bool
  | ((0, x) :: _) :: _ => x.isSome
  | _ => false

def blockTriArcticExtendedMonotone {Sym : Type} (cert : BlockTriArcticCert Sym)
    (syms : List Sym) : Bool :=
  decide (1 ≤ cert.dim) &&
    syms.all (fun σ =>
      let (m, v) := cert.interp σ
      checkShapeSparseMat cert.dim m && v.length == cert.dim &&
        v.all Option.isNone && blockTriArcticTopLeftIsSome m)

def blockTriArcticWeaklyMonotone {Sym : Type} (cert : BlockTriArcticCert Sym)
    (syms : List Sym) : Bool :=
  decide (1 ≤ cert.dim) &&
    syms.all (fun σ =>
      let (m, v) := cert.interp σ
      checkShapeSparseMat cert.dim m && v.length == cert.dim &&
        (blockTriArcticTopLeftIsSome m || arcticHeadIsSome v))

def anIsNone (x : AN) : Bool := x.isNone

def composeBlockTriArcticAffine (_d : Nat)
    (a1 a2 : List (List (Nat × AN)) × List AN) : List (List (Nat × AN)) × List AN :=
  (sparseMatMul anIsNone aAdd aMul a1.1 a2.1,
   aVecAdd (sparseMatVecMul none aAdd aMul a1.1 a2.2) a1.2)

def evalBlockTriArcticAffine {Sym : Type} (cert : BlockTriArcticCert Sym) :
    List Sym → List (List (Nat × AN)) × List AN
  | [] => (sparseIdMat (some 0) cert.dim, aZeroVec cert.dim)
  | [σ] => cert.interp σ
  | σ :: rest =>
    composeBlockTriArcticAffine cert.dim (cert.interp σ) (evalBlockTriArcticAffine cert rest)

def checkBlockTriArcticRuleStrict {Sym : Type} (cert : BlockTriArcticCert Sym)
    (r : Rule Sym) : Bool :=
  let (ml, vl) := evalBlockTriArcticAffine cert r.lhs
  let (mr, vr) := evalBlockTriArcticAffine cert r.rhs
  sparseMatRel none aGtGt ml mr && aVecGtGt vl vr

def checkBlockTriArcticRuleWeak {Sym : Type} (cert : BlockTriArcticCert Sym)
    (r : Rule Sym) : Bool :=
  let (ml, vl) := evalBlockTriArcticAffine cert r.lhs
  let (mr, vr) := evalBlockTriArcticAffine cert r.rhs
  sparseMatRel none aLe mr ml && aVecLe vr vl

def checkBlockTriArcticRel {Sym : Type} (cert : BlockTriArcticCert Sym) (syms : List Sym)
    (R1 R2 : SRS Sym) : Bool :=
  blockTriArcticExtendedMonotone cert syms &&
    R1.all (checkBlockTriArcticRuleStrict cert) &&
    R2.all (checkBlockTriArcticRuleWeak cert)

def checkBlockTriArcticRelTop {Sym : Type} (cert : BlockTriArcticCert Sym) (syms : List Sym)
    (R1 R2 : SRS Sym) : Bool :=
  blockTriArcticWeaklyMonotone cert syms &&
    R1.all (checkBlockTriArcticRuleStrict cert) &&
    R2.all (checkBlockTriArcticRuleWeak cert)

def checkBlockTriArcticFull {Sym : Type} (cert : BlockTriArcticCert Sym) (syms : List Sym)
    (R : SRS Sym) : Bool :=
  checkBlockTriArcticRel cert syms R []

def toArcticRuleCert {Sym : Type} (cert : BlockTriArcticCert Sym) : ArcticRuleCert Sym where
  dim := cert.dim
  interp σ := (sparseMatToDense none cert.dim (cert.interp σ).1, (cert.interp σ).2)

private theorem an_add_none_l (x : AN) : aAdd none x = x := by cases x <;> rfl
private theorem an_add_none_r (x : AN) : aAdd x none = x := by cases x <;> rfl
private theorem an_mul_none_l (x : AN) : aMul none x = none := by cases x <;> rfl
private theorem an_mul_none_r (x : AN) : aMul x none = none := by cases x <;> rfl
private theorem an_isNone_eq (x : AN) : anIsNone x = true → x = none := by
  cases x <;> simp [anIsNone]

private theorem an_dotProdGen_eq (r v : List AN) :
    dotProdGen none aAdd aMul r v = aDotProd r v := by
  induction r generalizing v with
  | nil => simp [dotProdGen, aDotProd]
  | cons a as ih =>
    cases v with
    | nil => simp [dotProdGen, aDotProd]
    | cons b bs => simp [dotProdGen, aDotProd, ih bs]

private theorem an_vecAddGen_eq (u v : List AN) :
    vecAddGen aAdd u v = aVecAdd u v := by
  induction u generalizing v with
  | nil => simp [vecAddGen, aVecAdd]
  | cons a as ih =>
    cases v with
    | nil => simp [vecAddGen, aVecAdd]
    | cons b bs => simp [vecAddGen, aVecAdd, ih bs]

private theorem an_rowMatMulGen_eq (d : Nat) (r : List AN) (B : List (List AN)) :
    rowMatMulGen none aAdd aMul d r B = aRowMatMul d r B := by
  induction r generalizing B with
  | nil => rfl
  | cons c cs ih =>
    cases B with
    | nil => rfl
    | cons row rows =>
      simp only [rowMatMulGen, aRowMatMul, an_vecAddGen_eq]
      congr 1
      exact ih rows

private theorem an_vecRelGen_le_eq (u v : List AN) :
    vecRelGen aLe u v = aVecLe u v := by
  induction u generalizing v with
  | nil => cases v <;> rfl
  | cons a as ih =>
    cases v with
    | nil => rfl
    | cons b bs => simp [vecRelGen, aVecLe, ih]

private theorem an_vecRelGen_gtgt_eq (u v : List AN) :
    vecRelGen aGtGt u v = aVecGtGt u v := by
  induction u generalizing v with
  | nil => cases v <;> rfl
  | cons a as ih =>
    cases v with
    | nil => rfl
    | cons b bs => simp [vecRelGen, aVecGtGt, ih]

private theorem sparseMatToDense_aIdMat (d : Nat) :
    sparseMatToDense none d (sparseIdMat (some 0) d) = aIdMat d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [sparseMatToDense, sparseIdMat, List.map_cons, List.map_map, aIdMat]
    congr 1
    · simp only [sortedSparseToDense, sortedSparseToDenseAux, beq_self_eq_true, ↓reduceIte,
        sortedSparseToDenseAux_nil_eq_replicate]
      rfl
    · rw [← ih]
      simp only [sparseMatToDense, List.map_map]
      apply List.map_congr_left
      intro row _
      exact sortedSparseToDenseAux_zero_shift none d row

private theorem checkShapeSparseMat_toArctic {d : Nat} {M : List (List (Nat × AN))} {v : List AN}
    (hm : checkShapeSparseMat d M = true) (hv : v.length == d) :
    checkShapeArctic d (sparseMatToDense none d M) v = true := by
  simp only [checkShapeSparseMat, Bool.and_eq_true, beq_iff_eq] at hm
  simp only [checkShapeArctic, sparseMatToDense, List.length_map, Bool.and_eq_true,
    beq_iff_eq, List.all_eq_true]
  refine ⟨⟨hm.1, fun r hr => ?_⟩, ?_⟩
  · simp only [List.mem_map] at hr
    rcases hr with ⟨row, _, rfl⟩
    exact sortedSparseToDenseAux_length none 0 d row
  · simpa using hv

private theorem blockTriArcticTopLeft_toArctic {d : Nat} {M : List (List (Nat × AN))}
    (hd : 1 ≤ d) (htl : blockTriArcticTopLeftIsSome M = true) :
    arcticTopLeftIsSome (sparseMatToDense none d M) = true := by
  cases M with
  | nil => simp [blockTriArcticTopLeftIsSome] at htl
  | cons r0 rs =>
    cases r0 with
    | nil => simp [blockTriArcticTopLeftIsSome] at htl
    | cons p rest =>
      rcases p with ⟨j, x⟩
      cases j with
      | zero =>
        cases d with
        | zero => omega
        | succ d' =>
          simp [sparseMatToDense, sortedSparseToDense, sortedSparseToDenseAux,
            arcticTopLeftIsSome]
          simpa [blockTriArcticTopLeftIsSome] using htl
      | succ j' => simp [blockTriArcticTopLeftIsSome] at htl

private theorem an_vecAdd_length' {u v : List AN} {d : Nat}
    (hu : u.length = d) (hv : v.length = d) : (aVecAdd u v).length = d := by
  induction u generalizing v d with
  | nil => cases v <;> simp_all [aVecAdd]
  | cons _ _ ih =>
    cases v with
    | nil => simp at hu hv; omega
    | cons _ _ =>
      cases d with
      | zero => simp at hu
      | succ d' => simp at hu hv; simp [aVecAdd, ih hu hv]

private theorem evalBlockTriArcticAffine_vec_length {Sym : Type} (cert : BlockTriArcticCert Sym)
    (hshape : ∀ σ : Sym, checkShapeSparseMat cert.dim (cert.interp σ).1 = true ∧
      (cert.interp σ).2.length = cert.dim)
    (s : List Sym) :
    (evalBlockTriArcticAffine cert s).2.length = cert.dim := by
  match s with
  | [] => simp [evalBlockTriArcticAffine, aZeroVec]
  | [σ] => exact (hshape σ).2
  | σ :: τ :: rest =>
    simp only [evalBlockTriArcticAffine, composeBlockTriArcticAffine]
    have hσ := (hshape σ).1
    simp only [checkShapeSparseMat, Bool.and_eq_true, beq_iff_eq] at hσ
    apply an_vecAdd_length'
    · simp [sparseMatVecMul, hσ.1]
    · exact (hshape σ).2

private theorem evalBlockTriArcticAffine_eq {Sym : Type} (cert : BlockTriArcticCert Sym)
    (hshape : ∀ σ : Sym, checkShapeSparseMat cert.dim (cert.interp σ).1 = true ∧
      (cert.interp σ).2.length = cert.dim)
    (s : List Sym) :
    checkShapeSparseMat cert.dim (evalBlockTriArcticAffine cert s).1 = true ∧
    (sparseMatToDense none cert.dim (evalBlockTriArcticAffine cert s).1,
     (evalBlockTriArcticAffine cert s).2) = evalArcticAffine (toArcticRuleCert cert) s := by
  match s with
  | [] =>
    refine ⟨checkShapeSparseMat_sparseIdMat (some 0) cert.dim, ?_⟩
    simp [evalBlockTriArcticAffine, evalArcticAffine, toArcticRuleCert, sparseMatToDense_aIdMat]
  | [σ] =>
    refine ⟨(hshape σ).1, ?_⟩
    rfl
  | σ :: τ :: rest =>
    have ih := evalBlockTriArcticAffine_eq cert hshape (τ :: rest)
    have hσ := (hshape σ).1
    have hσ_len : (cert.interp σ).1.length = cert.dim := by
      simp only [checkShapeSparseMat, Bool.and_eq_true, beq_iff_eq] at hσ
      exact hσ.1
    have hrest_shape := ih.1
    simp only [checkShapeSparseMat, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hrest_shape
    refine ⟨checkShapeSparseMat_matMul cert.dim anIsNone aAdd aMul
      (cert.interp σ).1 (evalBlockTriArcticAffine cert (τ :: rest)).1 hσ_len hrest_shape.2, ?_⟩
    simp only [evalBlockTriArcticAffine, composeBlockTriArcticAffine, evalArcticAffine,
      composeArcticAffine]
    have hmat : sparseMatToDense none cert.dim (sparseMatMul anIsNone aAdd aMul
        (cert.interp σ).1 (evalBlockTriArcticAffine cert (τ :: rest)).1) =
        aMatMul cert.dim (sparseMatToDense none cert.dim (cert.interp σ).1)
          (sparseMatToDense none cert.dim (evalBlockTriArcticAffine cert (τ :: rest)).1) := by
      simp only [sparseMatToDense, sparseMatMul, aMatMul, List.map_map]
      apply List.map_congr_left
      intro row hrow
      have hrow_s : checkSortedSparseRow cert.dim 0 row = true := by
        simp only [checkShapeSparseMat, Bool.and_eq_true, List.all_eq_true] at hσ
        exact hσ.2 row hrow
      simp only [Function.comp_def]
      rw [sortedSparseToDense_rowMatMul none anIsNone aAdd aMul
        an_add_none_l an_add_none_r an_isNone_eq an_mul_none_l an_mul_none_r
        cert.dim row _ hrow_s hrest_shape.1 hrest_shape.2, an_rowMatMulGen_eq]
      rfl
    have hv_len : (evalBlockTriArcticAffine cert (τ :: rest)).2.length = cert.dim :=
      evalBlockTriArcticAffine_vec_length cert hshape (τ :: rest)
    have hvec : sparseMatVecMul none aAdd aMul (cert.interp σ).1
        (evalBlockTriArcticAffine cert (τ :: rest)).2 =
        aMatVecMul (sparseMatToDense none cert.dim (cert.interp σ).1)
          (evalBlockTriArcticAffine cert (τ :: rest)).2 := by
      simp only [sparseMatVecMul, aMatVecMul, sparseMatToDense, List.map_map]
      apply List.map_congr_left
      intro row hrow
      have hrow_s : checkSortedSparseRow cert.dim 0 row = true := by
        simp only [checkShapeSparseMat, Bool.and_eq_true, List.all_eq_true] at hσ
        exact hσ.2 row hrow
      simp only [Function.comp_def]
      rw [sparseDotProd_eq_dense none aAdd aMul an_add_none_l an_mul_none_l
        cert.dim row _ hrow_s hv_len, an_dotProdGen_eq]
    have hrest_eq : (evalBlockTriArcticAffine cert (τ :: rest)).2 =
        (evalArcticAffine (toArcticRuleCert cert) (τ :: rest)).2 :=
      congrArg Prod.snd ih.2
    have hrest_mat : sparseMatToDense none cert.dim (evalBlockTriArcticAffine cert (τ :: rest)).1 =
        (evalArcticAffine (toArcticRuleCert cert) (τ :: rest)).1 :=
      congrArg Prod.fst ih.2
    rw [hmat, hvec, hrest_mat, hrest_eq]
    rfl

private theorem sparseMatRel_an_le_eq_dense (d : Nat) (M1 M2 : List (List (Nat × AN)))
    (h1 : ∀ r ∈ M1, checkSortedSparseRow d 0 r = true)
    (h2 : ∀ r ∈ M2, checkSortedSparseRow d 0 r = true) :
    sparseMatRel none aLe M1 M2 =
      aMatLe (sparseMatToDense none d M1) (sparseMatToDense none d M2) := by
  induction M1 generalizing M2 with
  | nil => cases M2 <;> rfl
  | cons r1 rs1 ih =>
    cases M2 with
    | nil => rfl
    | cons r2 rs2 =>
      simp only [sparseMatRel, sparseMatToDense, List.map_cons, aMatLe]
      congr 1
      · rw [sparseVecRel_eq_dense none aLe rfl d r1 r2
          (h1 r1 (by simp)) (h2 r2 (by simp)), an_vecRelGen_le_eq]
      · exact ih rs2 (fun r hr => h1 r (by simp [hr])) (fun r hr => h2 r (by simp [hr]))

private theorem sparseMatRel_an_gtgt_eq_dense (d : Nat) (M1 M2 : List (List (Nat × AN)))
    (h1 : ∀ r ∈ M1, checkSortedSparseRow d 0 r = true)
    (h2 : ∀ r ∈ M2, checkSortedSparseRow d 0 r = true) :
    sparseMatRel none aGtGt M1 M2 =
      aMatGtGt (sparseMatToDense none d M1) (sparseMatToDense none d M2) := by
  induction M1 generalizing M2 with
  | nil => cases M2 <;> rfl
  | cons r1 rs1 ih =>
    cases M2 with
    | nil => rfl
    | cons r2 rs2 =>
      simp only [sparseMatRel, sparseMatToDense, List.map_cons, aMatGtGt]
      congr 1
      · rw [sparseVecRel_eq_dense none aGtGt rfl d r1 r2
          (h1 r1 (by simp)) (h2 r2 (by simp)), an_vecRelGen_gtgt_eq]
      · exact ih rs2 (fun r hr => h1 r (by simp [hr])) (fun r hr => h2 r (by simp [hr]))

theorem blockTriArctic_rel_sound {Sym : Type} (cert : BlockTriArcticCert Sym) (syms : List Sym)
    (R1 R2 : SRS Sym) (h_all : ∀ σ : Sym, σ ∈ syms)
    (h : checkBlockTriArcticRel cert syms R1 R2 = true) : RelSN R1 R2 := by
  unfold checkBlockTriArcticRel blockTriArcticExtendedMonotone at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hdim, hsyms⟩, hR1⟩, hR2⟩ := h
  have hshape : ∀ σ : Sym, checkShapeSparseMat cert.dim (cert.interp σ).1 = true ∧
      (cert.interp σ).2.length = cert.dim := by
    intro σ
    have hσ := hsyms σ (h_all σ)
    exact ⟨hσ.1.1.1, beq_iff_eq.mp hσ.1.1.2⟩
  refine arctic_matrix_rel_sound (toArcticRuleCert cert) syms R1 R2 h_all ?_
  unfold checkArcticRel arcticExtendedMonotone
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨hdim, fun σ hσ => ?_⟩, fun r hr => ?_⟩, fun r hr => ?_⟩
  · have hs := hsyms σ hσ
    exact ⟨⟨checkShapeSparseMat_toArctic hs.1.1.1 hs.1.1.2, hs.1.2⟩,
      blockTriArcticTopLeft_toArctic hdim hs.2⟩
  · have hr' := hR1 r hr
    unfold checkBlockTriArcticRuleStrict at hr'
    simp only [Bool.and_eq_true] at hr'
    have hl := evalBlockTriArcticAffine_eq cert hshape r.lhs
    have hr_ev := evalBlockTriArcticAffine_eq cert hshape r.rhs
    unfold checkArcticRuleStrict
    rw [← hl.2, ← hr_ev.2]
    simp only [Bool.and_eq_true]
    refine ⟨?_, hr'.2⟩
    have hml := hl.1
    have hmr := hr_ev.1
    simp only [checkShapeSparseMat, Bool.and_eq_true, List.all_eq_true] at hml hmr
    rw [← sparseMatRel_an_gtgt_eq_dense cert.dim _ _ hml.2 hmr.2]
    exact hr'.1
  · have hr' := hR2 r hr
    unfold checkBlockTriArcticRuleWeak at hr'
    simp only [Bool.and_eq_true] at hr'
    have hl := evalBlockTriArcticAffine_eq cert hshape r.lhs
    have hr_ev := evalBlockTriArcticAffine_eq cert hshape r.rhs
    unfold checkArcticRuleWeak
    rw [← hl.2, ← hr_ev.2]
    simp only [Bool.and_eq_true]
    refine ⟨?_, hr'.2⟩
    have hml := hl.1
    have hmr := hr_ev.1
    simp only [checkShapeSparseMat, Bool.and_eq_true, List.all_eq_true] at hml hmr
    rw [← sparseMatRel_an_le_eq_dense cert.dim _ _ hmr.2 hml.2]
    exact hr'.1

theorem blockTriArctic_rel_top_sound {Sym : Type} (cert : BlockTriArcticCert Sym)
    (syms : List Sym) (R1 R2 : SRS Sym) (h_all : ∀ σ : Sym, σ ∈ syms)
    (h : checkBlockTriArcticRelTop cert syms R1 R2 = true) : RelTopSN R1 R2 := by
  unfold checkBlockTriArcticRelTop blockTriArcticWeaklyMonotone at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hdim, hsyms⟩, hR1⟩, hR2⟩ := h
  have hshape : ∀ σ : Sym, checkShapeSparseMat cert.dim (cert.interp σ).1 = true ∧
      (cert.interp σ).2.length = cert.dim := by
    intro σ
    have hσ := hsyms σ (h_all σ)
    exact ⟨hσ.1.1, beq_iff_eq.mp hσ.1.2⟩
  refine arctic_matrix_rel_top_sound (toArcticRuleCert cert) syms R1 R2 h_all ?_
  unfold checkArcticRelTop arcticWeaklyMonotone
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨hdim, fun σ hσ => ?_⟩, fun r hr => ?_⟩, fun r hr => ?_⟩
  · have hs := hsyms σ hσ
    refine ⟨checkShapeSparseMat_toArctic hs.1.1 hs.1.2, ?_⟩
    simp only [Bool.or_eq_true] at hs ⊢
    rcases hs.2 with hm | hv
    · exact Or.inl (blockTriArcticTopLeft_toArctic hdim hm)
    · exact Or.inr hv
  · have hr' := hR1 r hr
    unfold checkBlockTriArcticRuleStrict at hr'
    simp only [Bool.and_eq_true] at hr'
    have hl := evalBlockTriArcticAffine_eq cert hshape r.lhs
    have hr_ev := evalBlockTriArcticAffine_eq cert hshape r.rhs
    unfold checkArcticRuleStrict
    rw [← hl.2, ← hr_ev.2]
    simp only [Bool.and_eq_true]
    refine ⟨?_, hr'.2⟩
    have hml := hl.1
    have hmr := hr_ev.1
    simp only [checkShapeSparseMat, Bool.and_eq_true, List.all_eq_true] at hml hmr
    rw [← sparseMatRel_an_gtgt_eq_dense cert.dim _ _ hml.2 hmr.2]
    exact hr'.1
  · have hr' := hR2 r hr
    unfold checkBlockTriArcticRuleWeak at hr'
    simp only [Bool.and_eq_true] at hr'
    have hl := evalBlockTriArcticAffine_eq cert hshape r.lhs
    have hr_ev := evalBlockTriArcticAffine_eq cert hshape r.rhs
    unfold checkArcticRuleWeak
    rw [← hl.2, ← hr_ev.2]
    simp only [Bool.and_eq_true]
    refine ⟨?_, hr'.2⟩
    have hml := hl.1
    have hmr := hr_ev.1
    simp only [checkShapeSparseMat, Bool.and_eq_true, List.all_eq_true] at hml hmr
    rw [← sparseMatRel_an_le_eq_dense cert.dim _ _ hmr.2 hml.2]
    exact hr'.1

theorem blockTriArctic_sound {Sym : Type} (cert : BlockTriArcticCert Sym) (syms : List Sym)
    (R : SRS Sym) (h_all : ∀ σ : Sym, σ ∈ syms)
    (h : checkBlockTriArcticFull cert syms R = true) : SN R := by
  have hrel : RelSN R [] := blockTriArctic_rel_sound cert syms R [] h_all h
  intro s0 _ ⟨f, _, hstep⟩
  exact hrel f (fun i => Or.inl (hstep i)) (fun k => ⟨k, Nat.le_refl k, hstep k⟩)

/-! ### 3c. Sparse / Block-Triangular Arctic-Int Certificates (`BlockTriArcticIntCert`) -/

structure BlockTriArcticIntCert (Sym : Type) where
  dim : Nat
  interp : Sym → List (List (Nat × AZ)) × List AZ

def blockTriArcticIntTopLeftNonneg : List (List (Nat × AZ)) → Bool
  | ((0, x) :: _) :: _ => azNonneg x
  | _ => false

def blockTriArcticIntExtendedMonotone {Sym : Type} (cert : BlockTriArcticIntCert Sym)
    (syms : List Sym) : Bool :=
  decide (1 ≤ cert.dim) &&
    syms.all (fun σ =>
      let (m, v) := cert.interp σ
      checkShapeSparseMat cert.dim m && v.length == cert.dim &&
        v.all Option.isNone && blockTriArcticIntTopLeftNonneg m)

def blockTriArcticIntWeaklyMonotone {Sym : Type} (cert : BlockTriArcticIntCert Sym)
    (syms : List Sym) : Bool :=
  decide (1 ≤ cert.dim) &&
    syms.all (fun σ =>
      let (m, v) := cert.interp σ
      checkShapeSparseMat cert.dim m && v.length == cert.dim &&
        (blockTriArcticIntTopLeftNonneg m || arcticIntHeadNonneg v))

def azIsNone (x : AZ) : Bool := x.isNone

def composeBlockTriArcticIntAffine (_d : Nat)
    (a1 a2 : List (List (Nat × AZ)) × List AZ) : List (List (Nat × AZ)) × List AZ :=
  (sparseMatMul azIsNone azAdd azMul a1.1 a2.1,
   azVecAdd (sparseMatVecMul none azAdd azMul a1.1 a2.2) a1.2)

def evalBlockTriArcticIntAffine {Sym : Type} (cert : BlockTriArcticIntCert Sym) :
    List Sym → List (List (Nat × AZ)) × List AZ
  | [] => (sparseIdMat (some 0) cert.dim, azZeroVec cert.dim)
  | [σ] => cert.interp σ
  | σ :: rest =>
    composeBlockTriArcticIntAffine cert.dim (cert.interp σ) (evalBlockTriArcticIntAffine cert rest)

def checkBlockTriArcticIntRuleStrict {Sym : Type} (cert : BlockTriArcticIntCert Sym)
    (r : Rule Sym) : Bool :=
  let (ml, vl) := evalBlockTriArcticIntAffine cert r.lhs
  let (mr, vr) := evalBlockTriArcticIntAffine cert r.rhs
  sparseMatRel none azGtGt ml mr && azVecGtGt vl vr

def checkBlockTriArcticIntRuleWeak {Sym : Type} (cert : BlockTriArcticIntCert Sym)
    (r : Rule Sym) : Bool :=
  let (ml, vl) := evalBlockTriArcticIntAffine cert r.lhs
  let (mr, vr) := evalBlockTriArcticIntAffine cert r.rhs
  sparseMatRel none azLe mr ml && azVecLe vr vl

def checkBlockTriArcticIntRel {Sym : Type} (cert : BlockTriArcticIntCert Sym) (syms : List Sym)
    (R1 R2 : SRS Sym) : Bool :=
  blockTriArcticIntExtendedMonotone cert syms &&
    R1.all (checkBlockTriArcticIntRuleStrict cert) &&
    R2.all (checkBlockTriArcticIntRuleWeak cert)

def checkBlockTriArcticIntRelTop {Sym : Type} (cert : BlockTriArcticIntCert Sym) (syms : List Sym)
    (R1 R2 : SRS Sym) : Bool :=
  blockTriArcticIntWeaklyMonotone cert syms &&
    R1.all (checkBlockTriArcticIntRuleStrict cert) &&
    R2.all (checkBlockTriArcticIntRuleWeak cert)

def checkBlockTriArcticIntFull {Sym : Type} (cert : BlockTriArcticIntCert Sym) (syms : List Sym)
    (R : SRS Sym) : Bool :=
  checkBlockTriArcticIntRel cert syms R []

def toArcticIntCert {Sym : Type} (cert : BlockTriArcticIntCert Sym) : ArcticIntCert Sym where
  dim := cert.dim
  interp σ := (sparseMatToDense none cert.dim (cert.interp σ).1, (cert.interp σ).2)

private theorem az_add_none_l (x : AZ) : azAdd none x = x := by cases x <;> rfl
private theorem az_add_none_r (x : AZ) : azAdd x none = x := by cases x <;> rfl
private theorem az_mul_none_l (x : AZ) : azMul none x = none := by cases x <;> rfl
private theorem az_mul_none_r (x : AZ) : azMul x none = none := by cases x <;> rfl
private theorem az_isNone_eq (x : AZ) : azIsNone x = true → x = none := by
  cases x <;> simp [azIsNone]

private theorem az_dotProdGen_eq (r v : List AZ) :
    dotProdGen none azAdd azMul r v = azDotProd r v := by
  induction r generalizing v with
  | nil => simp [dotProdGen, azDotProd]
  | cons a as ih =>
    cases v with
    | nil => simp [dotProdGen, azDotProd]
    | cons b bs => simp [dotProdGen, azDotProd, ih bs]

private theorem az_vecAddGen_eq (u v : List AZ) :
    vecAddGen azAdd u v = azVecAdd u v := by
  induction u generalizing v with
  | nil => simp [vecAddGen, azVecAdd]
  | cons a as ih =>
    cases v with
    | nil => simp [vecAddGen, azVecAdd]
    | cons b bs => simp [vecAddGen, azVecAdd, ih bs]

private theorem az_rowMatMulGen_eq (d : Nat) (r : List AZ) (B : List (List AZ)) :
    rowMatMulGen none azAdd azMul d r B = azRowMatMul d r B := by
  induction r generalizing B with
  | nil => rfl
  | cons c cs ih =>
    cases B with
    | nil => rfl
    | cons row rows =>
      simp only [rowMatMulGen, azRowMatMul, az_vecAddGen_eq]
      congr 1
      exact ih rows

private theorem az_vecRelGen_le_eq (u v : List AZ) :
    vecRelGen azLe u v = azVecLe u v := by
  induction u generalizing v with
  | nil => cases v <;> rfl
  | cons a as ih =>
    cases v with
    | nil => rfl
    | cons b bs => simp [vecRelGen, azVecLe, ih]

private theorem az_vecRelGen_gtgt_eq (u v : List AZ) :
    vecRelGen azGtGt u v = azVecGtGt u v := by
  induction u generalizing v with
  | nil => cases v <;> rfl
  | cons a as ih =>
    cases v with
    | nil => rfl
    | cons b bs => simp [vecRelGen, azVecGtGt, ih]

private theorem sparseMatToDense_azIdMat (d : Nat) :
    sparseMatToDense none d (sparseIdMat (some 0) d) = azIdMat d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [sparseMatToDense, sparseIdMat, List.map_cons, List.map_map, azIdMat]
    congr 1
    · simp only [sortedSparseToDense, sortedSparseToDenseAux, beq_self_eq_true, ↓reduceIte,
        sortedSparseToDenseAux_nil_eq_replicate]
      rfl
    · rw [← ih]
      simp only [sparseMatToDense, List.map_map]
      apply List.map_congr_left
      intro row _
      exact sortedSparseToDenseAux_zero_shift none d row

private theorem checkShapeSparseMat_toArcticInt {d : Nat} {M : List (List (Nat × AZ))}
    {v : List AZ} (hm : checkShapeSparseMat d M = true) (hv : v.length == d) :
    checkShapeArcticInt d (sparseMatToDense none d M) v = true := by
  simp only [checkShapeSparseMat, Bool.and_eq_true, beq_iff_eq] at hm
  simp only [checkShapeArcticInt, sparseMatToDense, List.length_map,
    Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  refine ⟨⟨hm.1, fun r hr => ?_⟩, ?_⟩
  · simp only [List.mem_map] at hr
    rcases hr with ⟨row, _, rfl⟩
    exact sortedSparseToDenseAux_length none 0 d row
  · simpa using hv

private theorem blockTriArcticIntTopLeft_toArcticInt {d : Nat} {M : List (List (Nat × AZ))}
    (hd : 1 ≤ d) (htl : blockTriArcticIntTopLeftNonneg M = true) :
    arcticIntTopLeftNonneg (sparseMatToDense none d M) = true := by
  cases M with
  | nil => simp [blockTriArcticIntTopLeftNonneg] at htl
  | cons r0 rs =>
    cases r0 with
    | nil => simp [blockTriArcticIntTopLeftNonneg] at htl
    | cons p rest =>
      rcases p with ⟨j, x⟩
      cases j with
      | zero =>
        cases d with
        | zero => omega
        | succ d' =>
          simp [sparseMatToDense, sortedSparseToDense, sortedSparseToDenseAux,
            arcticIntTopLeftNonneg]
          simpa [blockTriArcticIntTopLeftNonneg] using htl
      | succ j' => simp [blockTriArcticIntTopLeftNonneg] at htl

private theorem az_vecAdd_length_local {u v : List AZ} {d : Nat}
    (hu : u.length = d) (hv : v.length = d) : (azVecAdd u v).length = d := by
  induction u generalizing v d with
  | nil => cases v <;> simp_all [azVecAdd]
  | cons _ _ ih =>
    cases v with
    | nil => simp at hu hv; omega
    | cons _ _ =>
      cases d with
      | zero => simp at hu
      | succ d' => simp at hu hv; simp [azVecAdd, ih hu hv]

private theorem evalBlockTriArcticIntAffine_vec_length {Sym : Type}
    (cert : BlockTriArcticIntCert Sym)
    (hshape : ∀ σ : Sym, checkShapeSparseMat cert.dim (cert.interp σ).1 = true ∧
      (cert.interp σ).2.length = cert.dim)
    (s : List Sym) :
    (evalBlockTriArcticIntAffine cert s).2.length = cert.dim := by
  match s with
  | [] => simp [evalBlockTriArcticIntAffine, azZeroVec]
  | [σ] => exact (hshape σ).2
  | σ :: τ :: rest =>
    simp only [evalBlockTriArcticIntAffine, composeBlockTriArcticIntAffine]
    have hσ := (hshape σ).1
    simp only [checkShapeSparseMat, Bool.and_eq_true, beq_iff_eq] at hσ
    apply az_vecAdd_length_local
    · simp [sparseMatVecMul, hσ.1]
    · exact (hshape σ).2

private theorem evalBlockTriArcticIntAffine_eq {Sym : Type} (cert : BlockTriArcticIntCert Sym)
    (hshape : ∀ σ : Sym, checkShapeSparseMat cert.dim (cert.interp σ).1 = true ∧
      (cert.interp σ).2.length = cert.dim)
    (s : List Sym) :
    checkShapeSparseMat cert.dim (evalBlockTriArcticIntAffine cert s).1 = true ∧
    (sparseMatToDense none cert.dim (evalBlockTriArcticIntAffine cert s).1,
     (evalBlockTriArcticIntAffine cert s).2) = evalArcticIntAffine (toArcticIntCert cert) s := by
  match s with
  | [] =>
    refine ⟨checkShapeSparseMat_sparseIdMat (some 0) cert.dim, ?_⟩
    simp [evalBlockTriArcticIntAffine, evalArcticIntAffine, toArcticIntCert,
      sparseMatToDense_azIdMat]
  | [σ] =>
    refine ⟨(hshape σ).1, ?_⟩
    rfl
  | σ :: τ :: rest =>
    have ih := evalBlockTriArcticIntAffine_eq cert hshape (τ :: rest)
    have hσ := (hshape σ).1
    have hσ_len : (cert.interp σ).1.length = cert.dim := by
      simp only [checkShapeSparseMat, Bool.and_eq_true, beq_iff_eq] at hσ
      exact hσ.1
    have hrest_shape := ih.1
    simp only [checkShapeSparseMat, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hrest_shape
    refine ⟨checkShapeSparseMat_matMul cert.dim azIsNone azAdd azMul
      (cert.interp σ).1 (evalBlockTriArcticIntAffine cert (τ :: rest)).1 hσ_len hrest_shape.2, ?_⟩
    simp only [evalBlockTriArcticIntAffine, composeBlockTriArcticIntAffine, evalArcticIntAffine,
      composeArcticIntAffine]
    have hmat : sparseMatToDense none cert.dim (sparseMatMul azIsNone azAdd azMul
        (cert.interp σ).1 (evalBlockTriArcticIntAffine cert (τ :: rest)).1) =
        azMatMul cert.dim (sparseMatToDense none cert.dim (cert.interp σ).1)
          (sparseMatToDense none cert.dim (evalBlockTriArcticIntAffine cert (τ :: rest)).1) := by
      simp only [sparseMatToDense, sparseMatMul, azMatMul, List.map_map]
      apply List.map_congr_left
      intro row hrow
      have hrow_s : checkSortedSparseRow cert.dim 0 row = true := by
        simp only [checkShapeSparseMat, Bool.and_eq_true, List.all_eq_true] at hσ
        exact hσ.2 row hrow
      simp only [Function.comp_def]
      rw [sortedSparseToDense_rowMatMul none azIsNone azAdd azMul
        az_add_none_l az_add_none_r az_isNone_eq az_mul_none_l az_mul_none_r
        cert.dim row _ hrow_s hrest_shape.1 hrest_shape.2, az_rowMatMulGen_eq]
      rfl
    have hv_len : (evalBlockTriArcticIntAffine cert (τ :: rest)).2.length = cert.dim :=
      evalBlockTriArcticIntAffine_vec_length cert hshape (τ :: rest)
    have hvec : sparseMatVecMul none azAdd azMul (cert.interp σ).1
        (evalBlockTriArcticIntAffine cert (τ :: rest)).2 =
        azMatVecMul (sparseMatToDense none cert.dim (cert.interp σ).1)
          (evalBlockTriArcticIntAffine cert (τ :: rest)).2 := by
      simp only [sparseMatVecMul, azMatVecMul, sparseMatToDense, List.map_map]
      apply List.map_congr_left
      intro row hrow
      have hrow_s : checkSortedSparseRow cert.dim 0 row = true := by
        simp only [checkShapeSparseMat, Bool.and_eq_true, List.all_eq_true] at hσ
        exact hσ.2 row hrow
      simp only [Function.comp_def]
      rw [sparseDotProd_eq_dense none azAdd azMul az_add_none_l az_mul_none_l
        cert.dim row _ hrow_s hv_len, az_dotProdGen_eq]
    have hrest_eq : (evalBlockTriArcticIntAffine cert (τ :: rest)).2 =
        (evalArcticIntAffine (toArcticIntCert cert) (τ :: rest)).2 :=
      congrArg Prod.snd ih.2
    have hrest_mat : sparseMatToDense none cert.dim (evalBlockTriArcticIntAffine cert (τ :: rest)).1 =
        (evalArcticIntAffine (toArcticIntCert cert) (τ :: rest)).1 :=
      congrArg Prod.fst ih.2
    rw [hmat, hvec, hrest_mat, hrest_eq]
    rfl

private theorem sparseMatRel_az_le_eq_dense (d : Nat) (M1 M2 : List (List (Nat × AZ)))
    (h1 : ∀ r ∈ M1, checkSortedSparseRow d 0 r = true)
    (h2 : ∀ r ∈ M2, checkSortedSparseRow d 0 r = true) :
    sparseMatRel none azLe M1 M2 =
      azMatLe (sparseMatToDense none d M1) (sparseMatToDense none d M2) := by
  induction M1 generalizing M2 with
  | nil => cases M2 <;> rfl
  | cons r1 rs1 ih =>
    cases M2 with
    | nil => rfl
    | cons r2 rs2 =>
      simp only [sparseMatRel, sparseMatToDense, List.map_cons, azMatLe]
      congr 1
      · rw [sparseVecRel_eq_dense none azLe rfl d r1 r2
          (h1 r1 (by simp)) (h2 r2 (by simp)), az_vecRelGen_le_eq]
      · exact ih rs2 (fun r hr => h1 r (by simp [hr])) (fun r hr => h2 r (by simp [hr]))

private theorem sparseMatRel_az_gtgt_eq_dense (d : Nat) (M1 M2 : List (List (Nat × AZ)))
    (h1 : ∀ r ∈ M1, checkSortedSparseRow d 0 r = true)
    (h2 : ∀ r ∈ M2, checkSortedSparseRow d 0 r = true) :
    sparseMatRel none azGtGt M1 M2 =
      azMatGtGt (sparseMatToDense none d M1) (sparseMatToDense none d M2) := by
  induction M1 generalizing M2 with
  | nil => cases M2 <;> rfl
  | cons r1 rs1 ih =>
    cases M2 with
    | nil => rfl
    | cons r2 rs2 =>
      simp only [sparseMatRel, sparseMatToDense, List.map_cons, azMatGtGt]
      congr 1
      · rw [sparseVecRel_eq_dense none azGtGt rfl d r1 r2
          (h1 r1 (by simp)) (h2 r2 (by simp)), az_vecRelGen_gtgt_eq]
      · exact ih rs2 (fun r hr => h1 r (by simp [hr])) (fun r hr => h2 r (by simp [hr]))

theorem blockTriArcticInt_rel_sound {Sym : Type} (cert : BlockTriArcticIntCert Sym)
    (syms : List Sym) (R1 R2 : SRS Sym) (h_all : ∀ σ : Sym, σ ∈ syms)
    (h : checkBlockTriArcticIntRel cert syms R1 R2 = true) : RelSN R1 R2 := by
  unfold checkBlockTriArcticIntRel blockTriArcticIntExtendedMonotone at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hdim, hsyms⟩, hR1⟩, hR2⟩ := h
  have hshape : ∀ σ : Sym, checkShapeSparseMat cert.dim (cert.interp σ).1 = true ∧
      (cert.interp σ).2.length = cert.dim := by
    intro σ
    have hσ := hsyms σ (h_all σ)
    exact ⟨hσ.1.1.1, beq_iff_eq.mp hσ.1.1.2⟩
  refine arctic_int_rel_sound (toArcticIntCert cert) syms R1 R2 h_all ?_
  unfold checkArcticIntRel arcticIntExtendedMonotone
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨hdim, fun σ hσ => ?_⟩, fun r hr => ?_⟩, fun r hr => ?_⟩
  · have hs := hsyms σ hσ
    exact ⟨⟨checkShapeSparseMat_toArcticInt hs.1.1.1 hs.1.1.2, hs.1.2⟩,
      blockTriArcticIntTopLeft_toArcticInt hdim hs.2⟩
  · have hr' := hR1 r hr
    unfold checkBlockTriArcticIntRuleStrict at hr'
    simp only [Bool.and_eq_true] at hr'
    have hl := evalBlockTriArcticIntAffine_eq cert hshape r.lhs
    have hr_ev := evalBlockTriArcticIntAffine_eq cert hshape r.rhs
    unfold checkArcticIntRuleStrict
    rw [← hl.2, ← hr_ev.2]
    simp only [Bool.and_eq_true]
    refine ⟨?_, hr'.2⟩
    have hml := hl.1
    have hmr := hr_ev.1
    simp only [checkShapeSparseMat, Bool.and_eq_true, List.all_eq_true] at hml hmr
    rw [← sparseMatRel_az_gtgt_eq_dense cert.dim _ _ hml.2 hmr.2]
    exact hr'.1
  · have hr' := hR2 r hr
    unfold checkBlockTriArcticIntRuleWeak at hr'
    simp only [Bool.and_eq_true] at hr'
    have hl := evalBlockTriArcticIntAffine_eq cert hshape r.lhs
    have hr_ev := evalBlockTriArcticIntAffine_eq cert hshape r.rhs
    unfold checkArcticIntRuleWeak
    rw [← hl.2, ← hr_ev.2]
    simp only [Bool.and_eq_true]
    refine ⟨?_, hr'.2⟩
    have hml := hl.1
    have hmr := hr_ev.1
    simp only [checkShapeSparseMat, Bool.and_eq_true, List.all_eq_true] at hml hmr
    rw [← sparseMatRel_az_le_eq_dense cert.dim _ _ hmr.2 hml.2]
    exact hr'.1

theorem blockTriArcticInt_rel_top_sound {Sym : Type} (cert : BlockTriArcticIntCert Sym)
    (syms : List Sym) (R1 R2 : SRS Sym) (h_all : ∀ σ : Sym, σ ∈ syms)
    (h : checkBlockTriArcticIntRelTop cert syms R1 R2 = true) : RelTopSN R1 R2 := by
  unfold checkBlockTriArcticIntRelTop blockTriArcticIntWeaklyMonotone at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hdim, hsyms⟩, hR1⟩, hR2⟩ := h
  have hshape : ∀ σ : Sym, checkShapeSparseMat cert.dim (cert.interp σ).1 = true ∧
      (cert.interp σ).2.length = cert.dim := by
    intro σ
    have hσ := hsyms σ (h_all σ)
    exact ⟨hσ.1.1, beq_iff_eq.mp hσ.1.2⟩
  refine arctic_int_rel_top_sound (toArcticIntCert cert) syms R1 R2 h_all ?_
  unfold checkArcticIntRelTop arcticIntWeaklyMonotone
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨hdim, fun σ hσ => ?_⟩, fun r hr => ?_⟩, fun r hr => ?_⟩
  · have hs := hsyms σ hσ
    refine ⟨checkShapeSparseMat_toArcticInt hs.1.1 hs.1.2, ?_⟩
    simp only [Bool.or_eq_true] at hs ⊢
    rcases hs.2 with hm | hv
    · exact Or.inl (blockTriArcticIntTopLeft_toArcticInt hdim hm)
    · exact Or.inr hv
  · have hr' := hR1 r hr
    unfold checkBlockTriArcticIntRuleStrict at hr'
    simp only [Bool.and_eq_true] at hr'
    have hl := evalBlockTriArcticIntAffine_eq cert hshape r.lhs
    have hr_ev := evalBlockTriArcticIntAffine_eq cert hshape r.rhs
    unfold checkArcticIntRuleStrict
    rw [← hl.2, ← hr_ev.2]
    simp only [Bool.and_eq_true]
    refine ⟨?_, hr'.2⟩
    have hml := hl.1
    have hmr := hr_ev.1
    simp only [checkShapeSparseMat, Bool.and_eq_true, List.all_eq_true] at hml hmr
    rw [← sparseMatRel_az_gtgt_eq_dense cert.dim _ _ hml.2 hmr.2]
    exact hr'.1
  · have hr' := hR2 r hr
    unfold checkBlockTriArcticIntRuleWeak at hr'
    simp only [Bool.and_eq_true] at hr'
    have hl := evalBlockTriArcticIntAffine_eq cert hshape r.lhs
    have hr_ev := evalBlockTriArcticIntAffine_eq cert hshape r.rhs
    unfold checkArcticIntRuleWeak
    rw [← hl.2, ← hr_ev.2]
    simp only [Bool.and_eq_true]
    refine ⟨?_, hr'.2⟩
    have hml := hl.1
    have hmr := hr_ev.1
    simp only [checkShapeSparseMat, Bool.and_eq_true, List.all_eq_true] at hml hmr
    rw [← sparseMatRel_az_le_eq_dense cert.dim _ _ hmr.2 hml.2]
    exact hr'.1

theorem blockTriArcticInt_sound {Sym : Type} (cert : BlockTriArcticIntCert Sym)
    (syms : List Sym) (R : SRS Sym) (h_all : ∀ σ : Sym, σ ∈ syms)
    (h : checkBlockTriArcticIntFull cert syms R = true) : SN R := by
  have hrel : RelSN R [] := blockTriArcticInt_rel_sound cert syms R [] h_all h
  intro s0 _ ⟨f, _, hstep⟩
  exact hrel f (fun i => Or.inl (hstep i)) (fun k => ⟨k, Nat.le_refl k, hstep k⟩)

/-! ## 4. `d = 8` Smoke Tests (Fast Kernel `decide`) -/

private inductive SmokeSym : Type
  | a | b
  deriving DecidableEq, Repr

private def smokeSyms : List SmokeSym := [.a, .b]

private theorem smokeSyms_complete : ∀ σ : SmokeSym, σ ∈ smokeSyms := by
  intro σ
  cases σ <;> decide

private def smokeSRS : SRS SmokeSym :=
  [ { lhs := [.a, .b], rhs := [.b, .a] }
  , { lhs := [.a, .a], rhs := [.a] }
  ]

private def smokeBlockTriNatCert : BlockTriNatCert SmokeSym where
  dim := 8
  interp
    | .a =>
      ( [ [(0, 1), (1, 1)], [(1, 1)], [(2, 1)], [(3, 1)]
        , [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)] ]
      , [1, 1, 0, 0, 0, 0, 0, 0] )
    | .b =>
      ( [ [(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)]
        , [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)] ]
      , [0, 1, 0, 0, 0, 0, 0, 0] )

private theorem smoke_d8_blockTriNat_sn : SN smokeSRS :=
  blockTriNat_sound smokeBlockTriNatCert smokeSyms smokeSRS smokeSyms_complete (by decide)

private def smokeArcticIntCert : ArcticIntCert SmokeSym where
  dim := 2
  interp
    | .a => ([ [some 1, some (-1)], [none, some 0] ], [none, none])
    | .b => ([ [some 0, some (-2)], [none, none] ], [none, none])

private def smokeAzSRS : SRS SmokeSym :=
  [ { lhs := [.a, .b], rhs := [.b] } ]

private theorem smoke_az_rel_sn : RelSN smokeAzSRS [] :=
  arctic_int_rel_sound smokeArcticIntCert smokeSyms smokeAzSRS [] smokeSyms_complete (by decide)

private def smokeBlockTriArcticCert : BlockTriArcticCert SmokeSym where
  dim := 8
  interp
    | .a =>
      ( [ [(0, some 1), (1, some 0)], [(1, some 0)], [(2, some 0)], [(3, some 0)]
        , [(4, some 0)], [(5, some 0)], [(6, some 0)], [(7, some 0)] ]
      , [none, none, none, none, none, none, none, none] )
    | .b =>
      ( [ [(0, some 0)], [], [], []
        , [], [], [], [] ]
      , [none, none, none, none, none, none, none, none] )

private theorem smoke_d8_blockTriArctic_rel_sn : RelSN smokeAzSRS [] :=
  blockTriArctic_rel_sound smokeBlockTriArcticCert smokeSyms smokeAzSRS [] smokeSyms_complete (by decide)

private def smokeBlockTriArcticIntCert : BlockTriArcticIntCert SmokeSym where
  dim := 8
  interp
    | .a =>
      ( [ [(0, some 1), (1, some (-1))], [(1, some 0)], [(2, some 0)], [(3, some 0)]
        , [(4, some 0)], [(5, some 0)], [(6, some 0)], [(7, some 0)] ]
      , [none, none, none, none, none, none, none, none] )
    | .b =>
      ( [ [(0, some 0), (1, some (-2))], [], [], []
        , [], [], [], [] ]
      , [none, none, none, none, none, none, none, none] )

private theorem smoke_d8_blockTriArcticInt_rel_sn : RelSN smokeAzSRS [] :=
  blockTriArcticInt_rel_sound smokeBlockTriArcticIntCert smokeSyms smokeAzSRS [] smokeSyms_complete (by decide)

end CollatzResearch
