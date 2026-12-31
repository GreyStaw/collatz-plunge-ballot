import CollatzResearch.SRSCore
import CollatzResearch.MatrixInterpretation
import CollatzResearch.CollatzSRS
import CollatzResearch.Stage12Certificates
import CollatzResearch.Stage13NewCerts
import CollatzResearch.Stage13Certificates
import CollatzResearch.Stage14LeftFiniteness
import CollatzResearch.Stage14Obstructions

/-!
# Stage 15 Boundary-Aware Certificate Classes (`Stage15BoundaryCerts.lean`)

Pure-`Init` Lean `v4.14.0` formalization of three orthogonal, non-shift-invariant,
`◁`-global boundary-aware certificate classes (Stage 15 Requirement R3):

1. **Class B1 (`TwoSidedAutoCert`)**: Two-sided left-and-right context automaton
   interpretation over `Sym × Fin kL × Fin kR`, with `checkTwoSidedModel`,
   `labelStr2`, `labelSRS2`, `checkTwoSidedNatRel`, `checkTwoSidedAZRel`,
   `checkTwoSidedAZRelTop`, `checkTwoSidedBlockTriNatRel`,
   `checkTwoSidedBlockTriAZRel`, `checkTwoSidedBlockTriAZRelTop`,
   `twoSided_relSN_sound`, `twoSided_relTopSN_sound`, `twoSided_sn_sound`, and
   matrix-specific soundness theorems.
2. **Class B2 (`LexBoundaryCert` & `LexBoundaryAZCert`)**: Simultaneous 2-tier
   lexicographic interpretation (`Nat × Nat` and `AZ × AZ`) with explicit
   `R1`-partition `(R1_t1, R1_t2)` where `cert2` is unconstrained on `R1_t1`,
   `checkLexBoundaryRel`, `lexBoundary_relSN_sound`, `lexBoundary_sn_sound`,
   `checkLexBoundaryAZRel`, `lexBoundaryAZ_relSN_sound`, `lexBoundaryAZ_sn_sound`.
3. **Class B3 (`BoundaryVectorNatCert`)**: `◁`-anchored covector + `▷` vector
   interpretation on `SingleLeftDelim` configurations, requiring only
   covector dominance on `◁`-anchored rules (without full matrix dominance or
   `u_◁^T M_σ ≥ u_◁^T`), `checkBoundaryVecRel`,
   `boundaryVec_relSN_singleLeftDelim_sound`, `boundaryVec_terminatesOn_sound`,
   `boundaryVec_terminatesOn_step`, `boundaryVec_sn_sound`, `boundaryVec_sn_full_sound`.
4. **Mandatory Per-Class Witnesses & `No-Go #10` Escapes**:
   - Concrete witnesses for B1, B2, and B3 escaping `No-Go #10` (`-1` and `1/5`
     obstructions) with `Ω(k)` growth on `approxNeg1 k`, plus kernel-certified
     Stage 12/13 subsystems (`T_without_0`, `S_without_3` subset, `X_rules`, `F_rules`).
-/

namespace CollatzResearch

/-! ## Section 0: Shared Matrix-Step Lemmas (`NatRuleCert` and `ArcticIntCert`) -/

private def ShapeNatB (d : Nat) (M : List (List Nat)) (v : List Nat) : Prop :=
  M.length = d ∧ (∀ r ∈ M, r.length = d) ∧ v.length = d

private theorem shapeNatB_of_check {d : Nat} {M : List (List Nat)} {v : List Nat}
    (h : checkShapeNat d M v = true) : ShapeNatB d M v := by
  unfold checkShapeNat at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1.1, fun r hr => h.1.2 r hr, h.2⟩

private theorem vecAdd_lenB {u v : List Nat} {d : Nat}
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

private theorem zeroVec_lenB (d : Nat) : (zeroVec d).length = d := by
  simp [zeroVec]

private theorem rowMatMul_lenB (d : Nat) (r : List Nat) (B : List (List Nat))
    (hB : ∀ row ∈ B, row.length = d) : (rowMatMul d r B).length = d := by
  induction r generalizing B with
  | nil => simp [rowMatMul, zeroVec_lenB]
  | cons c cs ih =>
    cases B with
    | nil => simp [rowMatMul, zeroVec_lenB]
    | cons row rows =>
      simp only [rowMatMul]
      apply vecAdd_lenB
      · simp [scaleVec, hB row (by simp)]
      · exact ih rows (fun r' hr' => hB r' (by simp [hr']))

private theorem shapeNatB_idMat (d : Nat) : ShapeNatB d (idMat d) (zeroVec d) := by
  refine ⟨?_, ?_, zeroVec_lenB d⟩
  · induction d with
    | zero => simp [idMat]
    | succ d ih => simp [idMat, ih]
  · induction d with
    | zero => simp [idMat]
    | succ d ih =>
      intro r hr
      simp only [idMat, List.mem_cons, List.mem_map] at hr
      rcases hr with rfl | ⟨r', hr', rfl⟩
      · simp [zeroVec_lenB]
      · simp [ih r' hr']

private theorem shapeNatB_compose {d : Nat} {M1 M2 : List (List Nat)} {v1 v2 : List Nat}
    (h1 : ShapeNatB d M1 v1) (h2 : ShapeNatB d M2 v2) :
    ShapeNatB d (composeNatAffine d (M1, v1) (M2, v2)).1
                (composeNatAffine d (M1, v1) (M2, v2)).2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [composeNatAffine, matMul, h1.1]
  · intro r hr
    simp only [composeNatAffine, matMul, List.mem_map] at hr
    rcases hr with ⟨row, _, rfl⟩
    exact rowMatMul_lenB d row M2 h2.2.1
  · simp only [composeNatAffine]
    apply vecAdd_lenB
    · simp [matVecMul, h1.1]
    · exact h1.2.2

private theorem shapeNatB_eval {Sym : Type} (cert : NatRuleCert Sym)
    (hall : ∀ σ : Sym, ShapeNatB cert.dim (cert.interp σ).1 (cert.interp σ).2)
    (s : List Sym) :
    ShapeNatB cert.dim (evalNatAffine cert s).1 (evalNatAffine cert s).2 := by
  match s with
  | [] => exact shapeNatB_idMat cert.dim
  | [σ] => exact hall σ
  | σ :: τ :: rest =>
    exact shapeNatB_compose (hall σ) (shapeNatB_eval cert hall (τ :: rest))

private theorem dotProd_zeroVecB (d : Nat) (x : List Nat) : dotProd (zeroVec d) x = 0 := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    cases x with
    | nil => rfl
    | cons a as =>
      change 0 * a + dotProd (zeroVec d) as = 0
      rw [ih as]
      simp

private theorem vecAdd_zeroVecB (u : List Nat) : vecAdd u (zeroVec u.length) = u := by
  induction u with
  | nil => rfl
  | cons a as ih =>
    change (a + 0) :: vecAdd as (zeroVec as.length) = a :: as
    rw [ih]
    simp

private theorem dotProd_vecAdd_leftB {u w x : List Nat} (huw : u.length = w.length) :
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

private theorem dotProd_vecAdd_rightB {r u w : List Nat} (huw : u.length = w.length) :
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

private theorem dotProd_scaleVecB (c : Nat) (r x : List Nat) :
    dotProd (scaleVec c r) x = c * dotProd r x := by
  induction r generalizing x with
  | nil => simp [scaleVec, dotProd]
  | cons a as ih =>
    cases x with
    | nil => simp [scaleVec, dotProd]
    | cons b bs =>
      simp only [scaleVec, List.map_cons, dotProd]
      rw [← scaleVec, ih bs, Nat.mul_add, Nat.mul_assoc]

private theorem vecAdd_assocB (u v w : List Nat) :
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

private theorem matVecMul_idMatB (d : Nat) (x : List Nat) (hx : x.length = d) :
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
      · simp [dotProd, dotProd_zeroVecB]
      · have : (List.map (fun x => dotProd (0 :: x) (a :: as)) (idMat d)) =
            matVecMul (idMat d) as := by
          simp [matVecMul, dotProd]
        rw [this]
        exact ih as hx'

private theorem matVecMul_vecAddB {M : List (List Nat)} {u w : List Nat}
    (huw : u.length = w.length) :
    matVecMul M (vecAdd u w) = vecAdd (matVecMul M u) (matVecMul M w) := by
  induction M with
  | nil => simp [matVecMul, vecAdd]
  | cons row rows ih =>
    change dotProd row (vecAdd u w) :: matVecMul rows (vecAdd u w) =
      (dotProd row u + dotProd row w) :: vecAdd (matVecMul rows u) (matVecMul rows w)
    rw [dotProd_vecAdd_rightB huw, ih]

private theorem dotProd_rowMatMulB (d : Nat) (r : List Nat) (B : List (List Nat))
    (x : List Nat) (hB : ∀ row ∈ B, row.length = d) :
    dotProd (rowMatMul d r B) x = dotProd r (matVecMul B x) := by
  induction r generalizing B with
  | nil => simp [rowMatMul, dotProd_zeroVecB, dotProd]
  | cons c cs ih =>
    cases B with
    | nil => simp [rowMatMul, dotProd_zeroVecB, matVecMul, dotProd]
    | cons row rows =>
      simp only [rowMatMul, matVecMul, List.map_cons, dotProd]
      have hlen : (scaleVec c row).length = (rowMatMul d cs rows).length := by
        simp [scaleVec, hB row (by simp), rowMatMul_lenB d cs rows (fun r' hr' => hB r' (by simp [hr']))]
      rw [dotProd_vecAdd_leftB hlen, dotProd_scaleVecB, ih rows (fun r' hr' => hB r' (by simp [hr']))]
      rfl

private theorem matVecMul_matMulB (d : Nat) (A B : List (List Nat)) (x : List Nat)
    (hB : ∀ row ∈ B, row.length = d) :
    matVecMul (matMul d A B) x = matVecMul A (matVecMul B x) := by
  induction A with
  | nil => simp [matMul, matVecMul]
  | cons row rows ih =>
    change dotProd (rowMatMul d row B) x :: matVecMul (matMul d rows B) x =
      dotProd row (matVecMul B x) :: matVecMul rows (matVecMul B x)
    rw [dotProd_rowMatMulB d row B x hB, ih]

private theorem applyNatAffine_composeB {d : Nat} {M1 M2 : List (List Nat)} {v1 v2 x : List Nat}
    (h2 : ShapeNatB d M2 v2) :
    applyNatAffine (composeNatAffine d (M1, v1) (M2, v2)) x =
      applyNatAffine (M1, v1) (applyNatAffine (M2, v2) x) := by
  simp only [applyNatAffine, composeNatAffine]
  rw [matVecMul_matMulB d M1 M2 x h2.2.1]
  have hlen : (matVecMul M2 x).length = v2.length := by
    simp [matVecMul, h2.1, h2.2.2]
  rw [matVecMul_vecAddB hlen, vecAdd_assocB]

private theorem evalNatStr_lengthB {Sym : Type} (cert : NatRuleCert Sym)
    (hall : ∀ σ : Sym, ShapeNatB cert.dim (cert.interp σ).1 (cert.interp σ).2)
    (s : List Sym) {x : List Nat} (hx : x.length = cert.dim) :
    (evalNatStr cert s x).length = cert.dim := by
  induction s with
  | nil => simpa [evalNatStr] using hx
  | cons σ rest _ =>
    simp only [evalNatStr, List.foldr_cons]
    apply vecAdd_lenB
    · simp [matVecMul, (hall σ).1]
    · exact (hall σ).2.2

private theorem evalNatStr_length_restricted {Sym : Type} (cert : NatRuleCert Sym)
    (s : List Sym) (hs : ∀ σ ∈ s, ShapeNatB cert.dim (cert.interp σ).1 (cert.interp σ).2)
    {x : List Nat} (hx : x.length = cert.dim) :
    (evalNatStr cert s x).length = cert.dim := by
  cases s with
  | nil => simpa [evalNatStr] using hx
  | cons σ _ =>
    simp only [evalNatStr, List.foldr_cons]
    have hσ := hs σ (by simp)
    apply vecAdd_lenB
    · simp [matVecMul, hσ.1]
    · exact hσ.2.2

private theorem applyNatAffine_evalB {Sym : Type} (cert : NatRuleCert Sym)
    (hall : ∀ σ : Sym, ShapeNatB cert.dim (cert.interp σ).1 (cert.interp σ).2)
    (s : List Sym) {x : List Nat} (hx : x.length = cert.dim) :
    applyNatAffine (evalNatAffine cert s) x = evalNatStr cert s x := by
  match s with
  | [] =>
    simp only [evalNatAffine, applyNatAffine, evalNatStr, List.foldr_nil]
    rw [matVecMul_idMatB cert.dim x hx, ← hx, vecAdd_zeroVecB]
  | [σ] => rfl
  | σ :: τ :: rest =>
    have h2 : ShapeNatB cert.dim (evalNatAffine cert (τ :: rest)).1
        (evalNatAffine cert (τ :: rest)).2 :=
      shapeNatB_eval cert hall (τ :: rest)
    have ih := applyNatAffine_evalB cert hall (τ :: rest) hx
    simp only [evalNatAffine]
    rw [applyNatAffine_composeB h2, ih]
    rfl

private theorem shapeNatB_eval_restricted {Sym : Type} (cert : NatRuleCert Sym)
    (s : List Sym) (hs : ∀ σ ∈ s, ShapeNatB cert.dim (cert.interp σ).1 (cert.interp σ).2) :
    ShapeNatB cert.dim (evalNatAffine cert s).1 (evalNatAffine cert s).2 := by
  match s with
  | [] => exact shapeNatB_idMat cert.dim
  | [σ] => exact hs σ (by simp)
  | σ :: τ :: rest =>
    exact shapeNatB_compose (hs σ (by simp))
      (shapeNatB_eval_restricted cert (τ :: rest) (fun x hx => hs x (by simp [hx])))

private theorem applyNatAffine_eval_restricted {Sym : Type} (cert : NatRuleCert Sym)
    (s : List Sym) (hs : ∀ σ ∈ s, ShapeNatB cert.dim (cert.interp σ).1 (cert.interp σ).2)
    {x : List Nat} (hx : x.length = cert.dim) :
    applyNatAffine (evalNatAffine cert s) x = evalNatStr cert s x := by
  match s with
  | [] =>
    simp only [evalNatAffine, applyNatAffine, evalNatStr, List.foldr_nil]
    rw [matVecMul_idMatB cert.dim x hx, ← hx, vecAdd_zeroVecB]
  | [σ] => rfl
  | σ :: τ :: rest =>
    have hrest : ∀ z ∈ (τ :: rest), ShapeNatB cert.dim (cert.interp z).1 (cert.interp z).2 :=
      fun z hz => hs z (by simp [hz])
    have h2 := shapeNatB_eval_restricted cert (τ :: rest) hrest
    have ih := applyNatAffine_eval_restricted cert (τ :: rest) hrest hx
    simp only [evalNatAffine]
    rw [applyNatAffine_composeB h2, ih]
    rfl

private theorem evalNatStr_appendB {Sym : Type} (cert : NatRuleCert Sym)
    (p q : List Sym) (x : List Nat) :
    evalNatStr cert (p ++ q) x = evalNatStr cert p (evalNatStr cert q x) := by
  simp [evalNatStr, List.foldr_append]

private theorem natVecLe_reflB (u : List Nat) : natVecLe u u = true := by
  induction u with
  | nil => rfl
  | cons a as ih => simp [natVecLe, ih]

private theorem dotProd_mono_leftB {r1 r2 : List Nat} (x : List Nat)
    (h : natVecLe r1 r2 = true) : dotProd r1 x ≤ dotProd r2 x := by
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

private theorem dotProd_mono_rightB {r u v : List Nat} (h : natVecLe u v = true) :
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

private theorem natVecLe_vecAddB {u1 u2 v1 v2 : List Nat}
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

private theorem natVecLe_matVecMul_leftB {M1 M2 : List (List Nat)} {x : List Nat}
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
      exact ⟨dotProd_mono_leftB x hM.1, ih hM.2⟩

private theorem natVecLe_matVecMul_rightB {M : List (List Nat)} {u v : List Nat}
    (huv : natVecLe u v = true) :
    natVecLe (matVecMul M u) (matVecMul M v) = true := by
  induction M with
  | nil => simp [matVecMul, natVecLe]
  | cons row rows ih =>
    simp only [matVecMul, List.map_cons, natVecLe, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨dotProd_mono_rightB huv, ih⟩

private theorem natVecLe_of_strictGtB {u v : List Nat} (h : natVecStrictGt u v = true) :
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

private theorem natMatLe_lengthB {M1 M2 : List (List Nat)} (h : natMatLe M1 M2 = true) :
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

private theorem natVecStrictGt_add_leftB {u1 u2 v1 v2 : List Nat}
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
          exact ⟨Nat.add_lt_add_of_le_of_lt hu.1 hv.1, natVecLe_vecAddB hu.2 hv.2⟩

private theorem natVecStrictGt_add_rightB {u1 u2 v1 v2 : List Nat}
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
          exact ⟨Nat.add_lt_add_of_lt_of_le hu.1 hv.1, natVecLe_vecAddB hu.2 hv.2⟩

private theorem natVecStrictGt_matVecMulB {M : List (List Nat)} {u v : List Nat}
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
            have htail : dotProd m0s vs ≤ dotProd m0s us := dotProd_mono_rightB huv.2
            omega
          · exact natVecLe_matVecMul_rightB (natVecLe_of_strictGtB (by
              simp [natVecStrictGt, huv.1, huv.2]))

private theorem evalNatStr_mono_weakB {Sym : Type} (cert : NatRuleCert Sym)
    (p : List Sym) {u v : List Nat} (huv : natVecLe u v = true) :
    natVecLe (evalNatStr cert p u) (evalNatStr cert p v) = true := by
  induction p with
  | nil => exact huv
  | cons σ rest ih =>
    simp only [evalNatStr, List.foldr_cons]
    exact natVecLe_vecAddB (natVecLe_matVecMul_rightB ih) (natVecLe_reflB _)

private theorem evalNatStr_mono_strict_restricted {Sym : Type} (cert : NatRuleCert Sym)
    (p : List Sym)
    (hp : ∀ σ ∈ p, ShapeNatB cert.dim (cert.interp σ).1 (cert.interp σ).2 ∧
      natTopLeftGeOne (cert.interp σ).1 = true)
    {u v : List Nat} (huv : natVecStrictGt u v = true) :
    natVecStrictGt (evalNatStr cert p u) (evalNatStr cert p v) = true := by
  induction p with
  | nil => exact huv
  | cons σ rest ih =>
    simp only [evalNatStr, List.foldr_cons]
    have hσ := hp σ (by simp)
    have ih' := ih (fun x hx => hp x (by simp [hx]))
    have hvne : (cert.interp σ).2 ≠ [] := by
      have hm := hσ.2
      have hlen : (cert.interp σ).2.length = (cert.interp σ).1.length := by
        rw [hσ.1.2.2, hσ.1.1]
      cases hm_eq : (cert.interp σ).1 with
      | nil => rw [hm_eq] at hm; simp [natTopLeftGeOne] at hm
      | cons _ _ =>
        intro hnil
        rw [hnil, hm_eq] at hlen
        simp at hlen
    exact natVecStrictGt_add_rightB hvne (natVecStrictGt_matVecMulB hσ.2 ih') (natVecLe_reflB _)

private theorem evalNatStr_rule_weak_restricted {Sym : Type} (cert : NatRuleCert Sym)
    {r : Rule Sym}
    (hl : ∀ σ ∈ r.lhs, ShapeNatB cert.dim (cert.interp σ).1 (cert.interp σ).2)
    (hr_s : ∀ σ ∈ r.rhs, ShapeNatB cert.dim (cert.interp σ).1 (cert.interp σ).2)
    (hr : checkNatRuleWeak cert r = true)
    {x : List Nat} (hx : x.length = cert.dim) :
    natVecLe (evalNatStr cert r.rhs x) (evalNatStr cert r.lhs x) = true := by
  unfold checkNatRuleWeak at hr
  simp only [Bool.and_eq_true] at hr
  rw [← applyNatAffine_eval_restricted cert r.rhs hr_s hx,
      ← applyNatAffine_eval_restricted cert r.lhs hl hx]
  exact natVecLe_vecAddB (natVecLe_matVecMul_leftB hr.1) hr.2

private theorem evalNatStr_rule_strict_restricted {Sym : Type} (cert : NatRuleCert Sym)
    {r : Rule Sym}
    (hl : ∀ σ ∈ r.lhs, ShapeNatB cert.dim (cert.interp σ).1 (cert.interp σ).2)
    (hr_s : ∀ σ ∈ r.rhs, ShapeNatB cert.dim (cert.interp σ).1 (cert.interp σ).2)
    (hr : checkNatRuleStrict cert r = true)
    {x : List Nat} (hx : x.length = cert.dim) :
    natVecStrictGt (evalNatStr cert r.lhs x) (evalNatStr cert r.rhs x) = true := by
  unfold checkNatRuleStrict at hr
  simp only [Bool.and_eq_true] at hr
  rw [← applyNatAffine_eval_restricted cert r.lhs hl hx,
      ← applyNatAffine_eval_restricted cert r.rhs hr_s hx]
  have hmr_ne : matVecMul (evalNatAffine cert r.rhs).1 x ≠ [] := by
    have hml_len := (shapeNatB_eval_restricted cert r.lhs hl).1
    have hvl_len := (shapeNatB_eval_restricted cert r.lhs hl).2.2
    have hml_mr := natMatLe_lengthB hr.1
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
  exact natVecStrictGt_add_leftB hmr_ne (natVecLe_matVecMul_leftB hr.1) hr.2

private theorem natVecLe_head_leB {u v : List Nat} (h : natVecLe u v = true) :
    u.head! ≤ v.head! := by
  cases u with
  | nil => cases v <;> simp [natVecLe] at h ⊢
  | cons a _ =>
    cases v with
    | nil => simp [natVecLe] at h
    | cons b _ =>
      simp only [natVecLe, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1

private theorem natVecStrictGt_head_ltB {u v : List Nat} (h : natVecStrictGt u v = true) :
    v.head! < u.head! := by
  cases u with
  | nil => simp [natVecStrictGt] at h
  | cons a _ =>
    cases v with
    | nil => simp [natVecStrictGt] at h
    | cons b _ =>
      simp only [natVecStrictGt, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1

private theorem evalNatStr_step_le {Sym : Type} (cert : NatRuleCert Sym)
    (hall : ∀ σ : Sym, ShapeNatB cert.dim (cert.interp σ).1 (cert.interp σ).2)
    {r : Rule Sym} (hr : checkNatRuleWeak cert r = true)
    (p q : List Sym) :
    (evalNatStr cert (p ++ r.rhs ++ q) (zeroVec cert.dim)).head! ≤
      (evalNatStr cert (p ++ r.lhs ++ q) (zeroVec cert.dim)).head! := by
  have hq : (evalNatStr cert q (zeroVec cert.dim)).length = cert.dim :=
    evalNatStr_lengthB cert hall q (zeroVec_lenB cert.dim)
  have hle := evalNatStr_rule_weak_restricted cert (fun σ _ => hall σ) (fun σ _ => hall σ) hr hq
  have hle' := evalNatStr_mono_weakB cert p hle
  simp only [List.append_assoc, evalNatStr_appendB]
  exact natVecLe_head_leB hle'

private theorem evalNatStr_step_lt {Sym : Type} (cert : NatRuleCert Sym)
    (hall : ∀ σ : Sym, ShapeNatB cert.dim (cert.interp σ).1 (cert.interp σ).2)
    (htl : ∀ σ : Sym, natTopLeftGeOne (cert.interp σ).1 = true)
    {r : Rule Sym} (hr : checkNatRuleStrict cert r = true)
    (p q : List Sym) :
    (evalNatStr cert (p ++ r.rhs ++ q) (zeroVec cert.dim)).head! <
      (evalNatStr cert (p ++ r.lhs ++ q) (zeroVec cert.dim)).head! := by
  have hq : (evalNatStr cert q (zeroVec cert.dim)).length = cert.dim :=
    evalNatStr_lengthB cert hall q (zeroVec_lenB cert.dim)
  have hgt := evalNatStr_rule_strict_restricted cert (fun σ _ => hall σ) (fun σ _ => hall σ) hr hq
  have hgt' := evalNatStr_mono_strict_restricted cert p (fun σ _ => ⟨hall σ, htl σ⟩) hgt
  simp only [List.append_assoc, evalNatStr_appendB]
  exact natVecStrictGt_head_ltB hgt'

/-! ### Shared `ArcticIntCert` Step Lemmas -/

private theorem azAdd_assocB (a b c : AZ) : azAdd (azAdd a b) c = azAdd a (azAdd b c) := by
  cases a <;> cases b <;> cases c <;> simp [azAdd]
  omega

private theorem azAdd_commB (a b : AZ) : azAdd a b = azAdd b a := by
  cases a <;> cases b <;> simp [azAdd]
  omega

private theorem azMul_add_distrib_leftB (a b c : AZ) :
    azMul a (azAdd b c) = azAdd (azMul a b) (azMul a c) := by
  cases a <;> cases b <;> cases c <;> simp [azMul, azAdd]
  omega

private theorem azMul_add_distrib_rightB (a b c : AZ) :
    azMul (azAdd a b) c = azAdd (azMul a c) (azMul b c) := by
  cases a <;> cases b <;> cases c <;> simp [azMul, azAdd]
  omega

private theorem azMul_assocB (a b c : AZ) : azMul (azMul a b) c = azMul a (azMul b c) := by
  cases a <;> cases b <;> cases c <;> simp [azMul, Int.add_assoc]

private def ShapeAZB (d : Nat) (M : List (List AZ)) (v : List AZ) : Prop :=
  M.length = d ∧ (∀ r ∈ M, r.length = d) ∧ v.length = d

private theorem shapeAZB_of_check {d : Nat} {M : List (List AZ)} {v : List AZ}
    (h : checkShapeArcticInt d M v = true) : ShapeAZB d M v := by
  unfold checkShapeArcticInt at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1.1, fun r hr => h.1.2 r hr, h.2⟩

private theorem azVecAdd_lengthB {u v : List AZ} {d : Nat}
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

private theorem azZeroVec_lengthB (d : Nat) : (azZeroVec d).length = d := by
  simp [azZeroVec]

private theorem azZeroVec_succB (d : Nat) : azZeroVec (d + 1) = none :: azZeroVec d := rfl

private theorem azStartVec_lengthB {d : Nat} (hd : 1 ≤ d) : (arcticIntStartVec d).length = d := by
  simp only [arcticIntStartVec, List.length_cons, azZeroVec_lengthB]
  omega

private theorem azRowMatMul_lengthB (d : Nat) (r : List AZ) (B : List (List AZ))
    (hB : ∀ row ∈ B, row.length = d) : (azRowMatMul d r B).length = d := by
  induction r generalizing B with
  | nil => simp [azRowMatMul, azZeroVec_lengthB]
  | cons c cs ih =>
    cases B with
    | nil => simp [azRowMatMul, azZeroVec_lengthB]
    | cons row rows =>
      simp only [azRowMatMul]
      apply azVecAdd_lengthB
      · simp [azScaleVec]; exact hB row (by simp)
      · exact ih rows (fun r' hr' => hB r' (by simp [hr']))

private theorem shapeAZB_idMat (d : Nat) : ShapeAZB d (azIdMat d) (azZeroVec d) := by
  refine ⟨?_, ?_, azZeroVec_lengthB d⟩
  · induction d with
    | zero => simp [azIdMat]
    | succ d ih => simp [azIdMat, ih]
  · induction d with
    | zero => simp [azIdMat]
    | succ d ih =>
      intro r hr
      simp only [azIdMat, List.mem_cons, List.mem_map] at hr
      rcases hr with rfl | ⟨r', hr', rfl⟩
      · simp [azZeroVec_lengthB]
      · simp [ih r' hr']

private theorem shapeAZB_compose {d : Nat} {M1 M2 : List (List AZ)} {v1 v2 : List AZ}
    (h1 : ShapeAZB d M1 v1) (h2 : ShapeAZB d M2 v2) :
    ShapeAZB d (composeArcticIntAffine d (M1, v1) (M2, v2)).1
               (composeArcticIntAffine d (M1, v1) (M2, v2)).2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [composeArcticIntAffine, azMatMul, h1.1]
  · intro r hr
    simp only [composeArcticIntAffine, azMatMul, List.mem_map] at hr
    rcases hr with ⟨row, _, rfl⟩
    exact azRowMatMul_lengthB d row M2 h2.2.1
  · simp only [composeArcticIntAffine]
    apply azVecAdd_lengthB
    · simp [azMatVecMul]; exact h1.1
    · exact h1.2.2

private theorem shapeAZB_eval {Sym : Type} (cert : ArcticIntCert Sym)
    (hall : ∀ σ : Sym, ShapeAZB cert.dim (cert.interp σ).1 (cert.interp σ).2)
    (s : List Sym) :
    ShapeAZB cert.dim (evalArcticIntAffine cert s).1 (evalArcticIntAffine cert s).2 := by
  match s with
  | [] => exact shapeAZB_idMat cert.dim
  | [σ] => exact hall σ
  | σ :: τ :: rest =>
    exact shapeAZB_compose (hall σ) (shapeAZB_eval cert hall (τ :: rest))

private theorem azDotProd_zeroVecB (d : Nat) (x : List AZ) : azDotProd (azZeroVec d) x = none := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    cases x with
    | nil => rfl
    | cons a as =>
      rw [azZeroVec_succB, azDotProd, ih as]
      simp [azMul, azAdd]

private theorem azVecAdd_zeroVec_rightB (u : List AZ) : azVecAdd u (azZeroVec u.length) = u := by
  induction u with
  | nil => rfl
  | cons a as ih =>
    change azVecAdd (a :: as) (azZeroVec (as.length + 1)) = a :: as
    rw [azZeroVec_succB, azVecAdd, ih]
    cases a <;> simp [azAdd]

private theorem azDotProd_azVecAdd_leftB {u w x : List AZ} (huw : u.length = w.length) :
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
        simp only [azVecAdd, azDotProd, ih huw', azMul_add_distrib_rightB]
        rw [azAdd_assocB, azAdd_assocB]
        congr 1
        rw [← azAdd_assocB, azAdd_commB (azMul b c), azAdd_assocB]

private theorem azDotProd_azVecAdd_rightB {r u w : List AZ} (huw : u.length = w.length) :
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
        simp only [azVecAdd, azDotProd, ih huw', azMul_add_distrib_leftB]
        rw [azAdd_assocB, azAdd_assocB]
        congr 1
        rw [← azAdd_assocB, azAdd_commB (azMul a c), azAdd_assocB]

private theorem azDotProd_azScaleVecB (c : AZ) (r x : List AZ) :
    azDotProd (azScaleVec c r) x = azMul c (azDotProd r x) := by
  induction r generalizing x with
  | nil => simp [azScaleVec, azDotProd, azMul]
  | cons a as ih =>
    cases x with
    | nil => simp [azScaleVec, azDotProd, azMul]
    | cons b bs =>
      simp only [azScaleVec, List.map_cons, azDotProd]
      rw [← azScaleVec, ih bs, azMul_add_distrib_leftB, azMul_assocB]

private theorem azVecAdd_assocB (u v w : List AZ) :
    azVecAdd (azVecAdd u v) w = azVecAdd u (azVecAdd v w) := by
  induction u generalizing v w with
  | nil => simp [azVecAdd]
  | cons a as ih =>
    cases v with
    | nil => simp [azVecAdd]
    | cons b bs =>
      cases w with
      | nil => simp [azVecAdd]
      | cons c cs => simp [azVecAdd, azAdd_assocB, ih bs cs]

private theorem azMatVecMul_idMatB (d : Nat) (x : List AZ) (hx : x.length = d) :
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
      · simp only [azDotProd, azDotProd_zeroVecB]
        cases a <;> simp [azMul, azAdd]
      · have : (List.map (fun x => azDotProd (none :: x) (a :: as)) (azIdMat d)) =
            azMatVecMul (azIdMat d) as := by
          simp [azMatVecMul, azDotProd, azMul, azAdd]
        rw [this]
        exact ih as hx'

private theorem azMatVecMul_vecAddB {M : List (List AZ)} {u w : List AZ}
    (huw : u.length = w.length) :
    azMatVecMul M (azVecAdd u w) = azVecAdd (azMatVecMul M u) (azMatVecMul M w) := by
  induction M with
  | nil => simp [azMatVecMul, azVecAdd]
  | cons row rows ih =>
    change azDotProd row (azVecAdd u w) :: azMatVecMul rows (azVecAdd u w) =
      azAdd (azDotProd row u) (azDotProd row w) :: azVecAdd (azMatVecMul rows u) (azMatVecMul rows w)
    rw [azDotProd_azVecAdd_rightB huw, ih]

private theorem azDotProd_rowMatMulB (d : Nat) (r : List AZ) (B : List (List AZ))
    (x : List AZ) (hB : ∀ row ∈ B, row.length = d) :
    azDotProd (azRowMatMul d r B) x = azDotProd r (azMatVecMul B x) := by
  induction r generalizing B with
  | nil => simp [azRowMatMul, azDotProd_zeroVecB, azDotProd]
  | cons c cs ih =>
    cases B with
    | nil => simp [azRowMatMul, azDotProd_zeroVecB, azMatVecMul, azDotProd]
    | cons row rows =>
      simp only [azRowMatMul, azMatVecMul, List.map_cons, azDotProd]
      have hlen : (azScaleVec c row).length = (azRowMatMul d cs rows).length := by
        simp [azScaleVec, hB row (by simp), azRowMatMul_lengthB d cs rows (fun r' hr' => hB r' (by simp [hr']))]
      rw [azDotProd_azVecAdd_leftB hlen, azDotProd_azScaleVecB, ih rows (fun r' hr' => hB r' (by simp [hr']))]
      rfl

private theorem azMatVecMul_matMulB (d : Nat) (A B : List (List AZ)) (x : List AZ)
    (hB : ∀ row ∈ B, row.length = d) :
    azMatVecMul (azMatMul d A B) x = azMatVecMul A (azMatVecMul B x) := by
  induction A with
  | nil => simp [azMatMul, azMatVecMul]
  | cons row rows ih =>
    change azDotProd (azRowMatMul d row B) x :: azMatVecMul (azMatMul d rows B) x =
      azDotProd row (azMatVecMul B x) :: azMatVecMul rows (azMatVecMul B x)
    rw [azDotProd_rowMatMulB d row B x hB, ih]

private theorem applyArcticIntAffine_composeB {d : Nat} {M1 M2 : List (List AZ)} {v1 v2 x : List AZ}
    (h2 : ShapeAZB d M2 v2) :
    applyArcticIntAffine (composeArcticIntAffine d (M1, v1) (M2, v2)) x =
      applyArcticIntAffine (M1, v1) (applyArcticIntAffine (M2, v2) x) := by
  simp only [applyArcticIntAffine, composeArcticIntAffine]
  rw [azMatVecMul_matMulB d M1 M2 x h2.2.1]
  have hlen : (azMatVecMul M2 x).length = v2.length := by
    simp [azMatVecMul, h2.1, h2.2.2]
  rw [azMatVecMul_vecAddB hlen, azVecAdd_assocB]

private theorem evalArcticIntStr_lengthB {Sym : Type} (cert : ArcticIntCert Sym)
    (hall : ∀ σ : Sym, ShapeAZB cert.dim (cert.interp σ).1 (cert.interp σ).2)
    (s : List Sym) {x : List AZ} (hx : x.length = cert.dim) :
    (evalArcticIntStr cert s x).length = cert.dim := by
  induction s with
  | nil => simpa [evalArcticIntStr] using hx
  | cons σ rest _ =>
    simp only [evalArcticIntStr, List.foldr_cons]
    apply azVecAdd_lengthB
    · simp [azMatVecMul]; exact (hall σ).1
    · exact (hall σ).2.2

private theorem applyArcticIntAffine_evalB {Sym : Type} (cert : ArcticIntCert Sym)
    (hall : ∀ σ : Sym, ShapeAZB cert.dim (cert.interp σ).1 (cert.interp σ).2)
    (s : List Sym) {x : List AZ} (hx : x.length = cert.dim) :
    applyArcticIntAffine (evalArcticIntAffine cert s) x = evalArcticIntStr cert s x := by
  match s with
  | [] =>
    simp only [evalArcticIntAffine, applyArcticIntAffine, evalArcticIntStr, List.foldr_nil]
    rw [azMatVecMul_idMatB cert.dim x hx, ← hx, azVecAdd_zeroVec_rightB]
  | [σ] => rfl
  | σ :: τ :: rest =>
    have h2 : ShapeAZB cert.dim (evalArcticIntAffine cert (τ :: rest)).1
        (evalArcticIntAffine cert (τ :: rest)).2 :=
      shapeAZB_eval cert hall (τ :: rest)
    have ih := applyArcticIntAffine_evalB cert hall (τ :: rest) hx
    simp only [evalArcticIntAffine]
    rw [applyArcticIntAffine_composeB h2, ih]
    rfl

private theorem evalArcticIntStr_appendB {Sym : Type} (cert : ArcticIntCert Sym)
    (p q : List Sym) (x : List AZ) :
    evalArcticIntStr cert (p ++ q) x = evalArcticIntStr cert p (evalArcticIntStr cert q x) := by
  simp [evalArcticIntStr, List.foldr_append]

private theorem evalArcticIntStr_consB {Sym : Type} (cert : ArcticIntCert Sym)
    (σ : Sym) (rest : List Sym) (x : List AZ) :
    evalArcticIntStr cert (σ :: rest) x =
      applyArcticIntAffine (cert.interp σ) (evalArcticIntStr cert rest x) := rfl

private theorem azLe_reflB (a : AZ) : azLe a a = true := by
  cases a <;> simp [azLe]

private theorem azAdd_mono_leB {a1 a2 b1 b2 : AZ}
    (ha : azLe a1 a2 = true) (hb : azLe b1 b2 = true) :
    azLe (azAdd a1 b1) (azAdd a2 b2) = true := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp [azLe, azAdd] at ha hb ⊢ <;> omega

private theorem azMul_mono_le_leftB {a1 a2 c : AZ} (ha : azLe a1 a2 = true) :
    azLe (azMul a1 c) (azMul a2 c) = true := by
  cases a1 <;> cases a2 <;> cases c <;> simp [azLe, azMul] at ha ⊢ <;> omega

private theorem azMul_mono_le_rightB {a c1 c2 : AZ} (hc : azLe c1 c2 = true) :
    azLe (azMul a c1) (azMul a c2) = true := by
  cases a <;> cases c1 <;> cases c2 <;> simp [azLe, azMul] at hc ⊢ <;> omega

private theorem azAdd_mono_gtgtB {a1 a2 b1 b2 : AZ}
    (ha : azGtGt a1 a2 = true) (hb : azGtGt b1 b2 = true) :
    azGtGt (azAdd a1 b1) (azAdd a2 b2) = true := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp [azGtGt, azAdd] at ha hb ⊢ <;> omega

private theorem azMul_mono_gtgt_leftB {a1 a2 c : AZ} (ha : azGtGt a1 a2 = true) :
    azGtGt (azMul a1 c) (azMul a2 c) = true := by
  cases a1 <;> cases a2 <;> cases c <;> simp [azGtGt, azMul] at ha ⊢ <;> omega

private theorem azMul_mono_gtgt_rightB {c a1 a2 : AZ} (ha : azGtGt a1 a2 = true) :
    azGtGt (azMul c a1) (azMul c a2) = true := by
  cases c <;> cases a1 <;> cases a2 <;> simp [azGtGt, azMul] at ha ⊢ <;> omega

private theorem azVecLe_reflB (u : List AZ) : azVecLe u u = true := by
  induction u with
  | nil => rfl
  | cons a as ih => simp [azVecLe, azLe_reflB, ih]

private theorem azDotProd_mono_le_leftB {r1 r2 : List AZ} (x : List AZ)
    (h : azVecLe r1 r2 = true) : azLe (azDotProd r1 x) (azDotProd r2 x) = true := by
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
        exact azAdd_mono_leB (azMul_mono_le_leftB h.1) (ih cs h.2)

private theorem azDotProd_mono_le_rightB {r u v : List AZ} (h : azVecLe u v = true) :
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
        exact azAdd_mono_leB (azMul_mono_le_rightB h.1) (ih h.2)

private theorem azDotProd_mono_gtgt_leftB {r1 r2 : List AZ} (x : List AZ)
    (h : azVecGtGt r1 r2 = true) : azGtGt (azDotProd r1 x) (azDotProd r2 x) = true := by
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
        exact azAdd_mono_gtgtB (azMul_mono_gtgt_leftB h.1) (ih cs h.2)

private theorem azDotProd_mono_gtgt_rightB {r u v : List AZ} (h : azVecGtGt u v = true) :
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
        exact azAdd_mono_gtgtB (azMul_mono_gtgt_rightB h.1) (ih h.2)

private theorem azVecLe_vecAddB {u1 u2 v1 v2 : List AZ}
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
          exact ⟨azAdd_mono_leB hu.1 hv.1, ih hu.2 hv.2⟩

private theorem azVecGtGt_vecAddB {u1 u2 v1 v2 : List AZ}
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
          exact ⟨azAdd_mono_gtgtB hu.1 hv.1, ih hu.2 hv.2⟩

private theorem azVecLe_matVecMul_leftB {M1 M2 : List (List AZ)} {x : List AZ}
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
      exact ⟨azDotProd_mono_le_leftB x hM.1, ih hM.2⟩

private theorem azVecLe_matVecMul_rightB {M : List (List AZ)} {u v : List AZ}
    (huv : azVecLe u v = true) :
    azVecLe (azMatVecMul M u) (azMatVecMul M v) = true := by
  induction M with
  | nil => simp [azMatVecMul, azVecLe]
  | cons row rows ih =>
    simp only [azMatVecMul, List.map_cons, azVecLe, Bool.and_eq_true]
    exact ⟨azDotProd_mono_le_rightB huv, ih⟩

private theorem azVecGtGt_matVecMul_leftB {M1 M2 : List (List AZ)} {x : List AZ}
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
      exact ⟨azDotProd_mono_gtgt_leftB x hM.1, ih hM.2⟩

private theorem azVecGtGt_matVecMul_rightB {M : List (List AZ)} {u v : List AZ}
    (huv : azVecGtGt u v = true) :
    azVecGtGt (azMatVecMul M u) (azMatVecMul M v) = true := by
  induction M with
  | nil => simp [azMatVecMul, azVecGtGt]
  | cons row rows ih =>
    simp only [azMatVecMul, List.map_cons, azVecGtGt, Bool.and_eq_true]
    exact ⟨azDotProd_mono_gtgt_rightB huv, ih⟩

private theorem azVecAdd_all_none_rightB {u v : List AZ}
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

private theorem evalArcticIntStr_mono_weakB {Sym : Type} (cert : ArcticIntCert Sym)
    (p : List Sym) {u v : List AZ} (huv : azVecLe u v = true) :
    azVecLe (evalArcticIntStr cert p u) (evalArcticIntStr cert p v) = true := by
  induction p with
  | nil => exact huv
  | cons σ rest ih =>
    simp only [evalArcticIntStr, List.foldr_cons]
    exact azVecLe_vecAddB (azVecLe_matVecMul_rightB ih) (azVecLe_reflB _)

private theorem evalArcticIntStr_mono_strictB {Sym : Type} (cert : ArcticIntCert Sym)
    (hall : ∀ σ : Sym, ShapeAZB cert.dim (cert.interp σ).1 (cert.interp σ).2)
    (hnone : ∀ σ : Sym, ∀ x ∈ (cert.interp σ).2, x.isNone = true)
    (p : List Sym) {u v : List AZ} (huv : azVecGtGt u v = true) :
    azVecGtGt (evalArcticIntStr cert p u) (evalArcticIntStr cert p v) = true := by
  induction p with
  | nil => exact huv
  | cons σ rest ih =>
    rw [evalArcticIntStr_consB, evalArcticIntStr_consB]
    simp only [applyArcticIntAffine]
    have hlen1 : (azMatVecMul (cert.interp σ).1 (evalArcticIntStr cert rest u)).length =
        (cert.interp σ).2.length := by
      simp [azMatVecMul, (hall σ).1, (hall σ).2.2]
    have hlen2 : (azMatVecMul (cert.interp σ).1 (evalArcticIntStr cert rest v)).length =
        (cert.interp σ).2.length := by
      simp [azMatVecMul, (hall σ).1, (hall σ).2.2]
    rw [azVecAdd_all_none_rightB (hnone σ) hlen1, azVecAdd_all_none_rightB (hnone σ) hlen2]
    exact azVecGtGt_matVecMul_rightB ih

private theorem evalArcticIntStr_rule_weakB {Sym : Type} (cert : ArcticIntCert Sym)
    (hall : ∀ σ : Sym, ShapeAZB cert.dim (cert.interp σ).1 (cert.interp σ).2)
    {r : Rule Sym} (hr : checkArcticIntRuleWeak cert r = true)
    {x : List AZ} (hx : x.length = cert.dim) :
    azVecLe (evalArcticIntStr cert r.rhs x) (evalArcticIntStr cert r.lhs x) = true := by
  unfold checkArcticIntRuleWeak at hr
  simp only [Bool.and_eq_true] at hr
  rw [← applyArcticIntAffine_evalB cert hall r.rhs hx,
      ← applyArcticIntAffine_evalB cert hall r.lhs hx]
  exact azVecLe_vecAddB (azVecLe_matVecMul_leftB hr.1) hr.2

private theorem evalArcticIntStr_rule_strictB {Sym : Type} (cert : ArcticIntCert Sym)
    (hall : ∀ σ : Sym, ShapeAZB cert.dim (cert.interp σ).1 (cert.interp σ).2)
    {r : Rule Sym} (hr : checkArcticIntRuleStrict cert r = true)
    {x : List AZ} (hx : x.length = cert.dim) :
    azVecGtGt (evalArcticIntStr cert r.lhs x) (evalArcticIntStr cert r.rhs x) = true := by
  unfold checkArcticIntRuleStrict at hr
  simp only [Bool.and_eq_true] at hr
  rw [← applyArcticIntAffine_evalB cert hall r.lhs hx,
      ← applyArcticIntAffine_evalB cert hall r.rhs hx]
  exact azVecGtGt_vecAddB (azVecGtGt_matVecMul_leftB hr.1) hr.2

private theorem azAdd_nonneg_leftB {a b : AZ} (ha : azNonneg a = true) :
    azNonneg (azAdd a b) = true := by
  cases a <;> cases b <;> simp [azNonneg, azAdd] at ha ⊢ <;> omega

private theorem azAdd_nonneg_rightB {a b : AZ} (hb : azNonneg b = true) :
    azNonneg (azAdd a b) = true := by
  cases a <;> cases b <;> simp [azNonneg, azAdd] at hb ⊢ <;> omega

private theorem azMul_nonnegB {a b : AZ} (ha : azNonneg a = true) (hb : azNonneg b = true) :
    azNonneg (azMul a b) = true := by
  cases a <;> cases b <;> simp [azNonneg, azMul] at ha hb ⊢ <;> omega

private theorem evalArcticIntStr_head_nonnegB {Sym : Type} (cert : ArcticIntCert Sym)
    (hdim : 1 ≤ cert.dim)
    (hall : ∀ σ : Sym, ShapeAZB cert.dim (cert.interp σ).1 (cert.interp σ).2)
    (hpos : ∀ σ : Sym, arcticIntTopLeftNonneg (cert.interp σ).1 = true ∨
      arcticIntHeadNonneg (cert.interp σ).2 = true)
    (s : List Sym) {x : List AZ} (hx : arcticIntHeadNonneg x = true) :
    arcticIntHeadNonneg (evalArcticIntStr cert s x) = true := by
  induction s with
  | nil => simpa [evalArcticIntStr] using hx
  | cons σ rest ih =>
    rw [evalArcticIntStr_consB]
    simp only [applyArcticIntAffine]
    have hMlen : (cert.interp σ).1.length = cert.dim := (hall σ).1
    have hvlen : (cert.interp σ).2.length = cert.dim := (hall σ).2.2
    cases hv_eq : (cert.interp σ).2 with
    | nil =>
      rw [hv_eq] at hvlen; simp at hvlen; omega
    | cons v0 vs =>
      cases hm_eq : (cert.interp σ).1 with
      | nil =>
        rw [hm_eq] at hMlen; simp at hMlen; omega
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
              rw [hy_eq] at ih; simp [arcticIntHeadNonneg] at ih
            | cons y0 ys =>
              rw [hy_eq] at ih
              simp only [arcticIntHeadNonneg] at ih
              apply azAdd_nonneg_leftB
              simp only [azDotProd]
              exact azAdd_nonneg_leftB (azMul_nonnegB hm ih)
        · rw [hv_eq] at hv
          simp only [arcticIntHeadNonneg] at hv
          exact azAdd_nonneg_rightB hv

private theorem azVecLe_head_rankB {u v : List AZ} (h : azVecLe u v = true) :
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

private theorem azVecGtGt_head_rankB {u v : List AZ}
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
        | none => simp [azHeadRank, azRank, hu]
        | some y =>
          simp only [azGtGt, decide_eq_true_eq] at h
          simp [azHeadRank, azRank, hu]
          split <;> omega

private theorem evalArcticIntStr_step_le {Sym : Type} (cert : ArcticIntCert Sym)
    (hdim : 1 ≤ cert.dim)
    (hall : ∀ σ : Sym, ShapeAZB cert.dim (cert.interp σ).1 (cert.interp σ).2)
    {r : Rule Sym} (hr : checkArcticIntRuleWeak cert r = true)
    (p q : List Sym) :
    azHeadRank (evalArcticIntStr cert (p ++ r.rhs ++ q) (arcticIntStartVec cert.dim)) ≤
      azHeadRank (evalArcticIntStr cert (p ++ r.lhs ++ q) (arcticIntStartVec cert.dim)) := by
  let x0 := arcticIntStartVec cert.dim
  have hx0 : x0.length = cert.dim := azStartVec_lengthB hdim
  have hq : (evalArcticIntStr cert q x0).length = cert.dim := evalArcticIntStr_lengthB cert hall q hx0
  have hle := evalArcticIntStr_rule_weakB cert hall hr hq
  have hle' := evalArcticIntStr_mono_weakB cert p hle
  simp only [List.append_assoc, evalArcticIntStr_appendB]
  exact azVecLe_head_rankB hle'

private theorem evalArcticIntStr_step_lt {Sym : Type} (cert : ArcticIntCert Sym)
    (hdim : 1 ≤ cert.dim)
    (hall : ∀ σ : Sym, ShapeAZB cert.dim (cert.interp σ).1 (cert.interp σ).2)
    (hnone : ∀ σ : Sym, ∀ x ∈ (cert.interp σ).2, x.isNone = true)
    (hpos : ∀ σ : Sym, arcticIntTopLeftNonneg (cert.interp σ).1 = true ∨
      arcticIntHeadNonneg (cert.interp σ).2 = true)
    {r : Rule Sym} (hr : checkArcticIntRuleStrict cert r = true)
    (p q : List Sym) :
    azHeadRank (evalArcticIntStr cert (p ++ r.rhs ++ q) (arcticIntStartVec cert.dim)) <
      azHeadRank (evalArcticIntStr cert (p ++ r.lhs ++ q) (arcticIntStartVec cert.dim)) := by
  let x0 := arcticIntStartVec cert.dim
  have hx0 : x0.length = cert.dim := azStartVec_lengthB hdim
  have hx0_nn : arcticIntHeadNonneg x0 = true := by
    simp [x0, arcticIntStartVec, arcticIntHeadNonneg, azNonneg]
  have hq : (evalArcticIntStr cert q x0).length = cert.dim := evalArcticIntStr_lengthB cert hall q hx0
  have hgt := evalArcticIntStr_rule_strictB cert hall hr hq
  have hgt' := evalArcticIntStr_mono_strictB cert hall hnone p hgt
  have hnn : arcticIntHeadNonneg (evalArcticIntStr cert (p ++ r.lhs ++ q) x0) = true :=
    evalArcticIntStr_head_nonnegB cert hdim hall hpos (p ++ r.lhs ++ q) hx0_nn
  simp only [List.append_assoc, evalArcticIntStr_appendB] at hnn ⊢
  exact azVecGtGt_head_rankB hnn hgt'

/-! ## Section 1: Class B1 (`TwoSidedAutoCert`) -/

/-- Two-sided context automaton certificate pairing left-reading and right-reading
    finite automata `(actL, qL0)` and `(actR, qR0)` with a matrix certificate over
    the two-sided labelled alphabet `Sym × Fin kL × Fin kR`. -/
structure TwoSidedAutoCert (Sym : Type) (kL kR : Nat) (MatCert : Type) where
  actL : Sym → Fin kL → Fin kL
  qL0 : Fin kL
  actR : Sym → Fin kR → Fin kR
  qR0 : Fin kR
  matCert : MatCert

/-- Left-to-right state transition along a string. -/
def evalStateL {Sym LabL : Type} (actL : Sym → LabL → LabL) (s : List Sym) (qL : LabL) : LabL :=
  s.foldl (fun acc σ => actL σ acc) qL

/-- Right-to-left state transition along a string. -/
def evalStateR {Sym LabR : Type} (actR : Sym → LabR → LabR) (s : List Sym) (qR : LabR) : LabR :=
  s.foldr actR qR

/-- Label every position of `s` with `(σ, qL_prefix, qR_suffix)` where `qL_prefix`
    is evolved left-to-right from `qL` and `qR_suffix` is evolved right-to-left from `qR`. -/
def labelStr2 {Sym LabL LabR : Type}
    (actL : Sym → LabL → LabL) (actR : Sym → LabR → LabR)
    (qL : LabL) (qR : LabR) : List Sym → List (Sym × LabL × LabR)
  | [] => []
  | σ :: rest =>
    (σ, qL, evalStateR actR rest qR) :: labelStr2 actL actR (actL σ qL) qR rest

/-- Two-sided semantic labelling of an SRS over all `(qL, qR) ∈ qsL × qsR`. -/
def labelSRS2 {Sym LabL LabR : Type}
    (actL : Sym → LabL → LabL) (actR : Sym → LabR → LabR)
    (qsL : List LabL) (qsR : List LabR) (R : SRS Sym) : SRS (Sym × LabL × LabR) :=
  R.flatMap (fun r =>
    qsL.flatMap (fun qL =>
      qsR.map (fun qR =>
        { lhs := labelStr2 actL actR qL qR r.lhs
          rhs := labelStr2 actL actR qL qR r.rhs })))

/-- Decidable check that `qsL, qsR` are nonempty and `(actL, actR)` is a two-sided
    homomorphism on `R` (`evalStateL` and `evalStateR` invariant across every rule). -/
def checkTwoSidedModel {Sym LabL LabR : Type} [DecidableEq LabL] [DecidableEq LabR]
    (actL : Sym → LabL → LabL) (actR : Sym → LabR → LabR)
    (qsL : List LabL) (qsR : List LabR) (R : SRS Sym) : Bool :=
  !qsL.isEmpty && !qsR.isEmpty &&
  R.all (fun r =>
    qsL.all (fun qL => decide (evalStateL actL r.lhs qL = evalStateL actL r.rhs qL)) &&
    qsR.all (fun qR => decide (evalStateR actR r.lhs qR = evalStateR actR r.rhs qR)))

/-- Exhaustive finite list of two-sided labelled symbols `Sym × Fin kL × Fin kR`. -/
def allLabSyms2 {Sym : Type} (syms : List Sym) (kL kR : Nat) : List (Sym × Fin kL × Fin kR) :=
  syms.flatMap (fun σ =>
    (finStates kL).flatMap (fun qL =>
      (finStates kR).map (fun qR => (σ, qL, qR))))

theorem allLabSyms2_complete {Sym : Type} {syms : List Sym}
    (h_all : ∀ σ : Sym, σ ∈ syms) (kL kR : Nat) :
    ∀ x : Sym × Fin kL × Fin kR, x ∈ allLabSyms2 syms kL kR := by
  intro ⟨σ, qL, qR⟩
  simp only [allLabSyms2, List.mem_flatMap, List.mem_map]
  exact ⟨σ, h_all σ, qL, finStates_complete kL qL, qR, finStates_complete kR qR, rfl⟩

private theorem evalStateL_append {Sym LabL : Type} (actL : Sym → LabL → LabL)
    (p t : List Sym) (qL : LabL) :
    evalStateL actL (p ++ t) qL = evalStateL actL t (evalStateL actL p qL) := by
  simp [evalStateL, List.foldl_append]

private theorem evalStateR_append {Sym LabR : Type} (actR : Sym → LabR → LabR)
    (p t : List Sym) (qR : LabR) :
    evalStateR actR (p ++ t) qR = evalStateR actR p (evalStateR actR t qR) := by
  simp [evalStateR, List.foldr_append]

private theorem labelStr2_append {Sym LabL LabR : Type}
    (actL : Sym → LabL → LabL) (actR : Sym → LabR → LabR)
    (qL : LabL) (qR : LabR) (p t : List Sym) :
    labelStr2 actL actR qL qR (p ++ t) =
      labelStr2 actL actR qL (evalStateR actR t qR) p ++
      labelStr2 actL actR (evalStateL actL p qL) qR t := by
  induction p generalizing qL with
  | nil => rfl
  | cons σ rest ih =>
    simp only [List.cons_append, labelStr2]
    have hr : evalStateR actR (rest.append t) qR = evalStateR actR rest (evalStateR actR t qR) :=
      evalStateR_append actR rest t qR
    have hl := ih (actL σ qL)
    change (σ, qL, evalStateR actR (rest.append t) qR) :: labelStr2 actL actR (actL σ qL) qR (rest.append t) =
      (σ, qL, evalStateR actR rest (evalStateR actR t qR)) ::
        (labelStr2 actL actR (actL σ qL) (evalStateR actR t qR) rest ++
          labelStr2 actL actR (evalStateL actL rest (actL σ qL)) qR t)
    rw [hr, ← hl]
    rfl

private theorem step_labelStr2 {Sym LabL LabR : Type}
    (actL : Sym → LabL → LabL) (actR : Sym → LabR → LabR)
    (qsL : List LabL) (qsR : List LabR) (R : SRS Sym)
    (hcovL : ∀ qL : LabL, qL ∈ qsL) (hcovR : ∀ qR : LabR, qR ∈ qsR)
    (hmL : ∀ r ∈ R, ∀ qL : LabL, evalStateL actL r.lhs qL = evalStateL actL r.rhs qL)
    (hmR : ∀ r ∈ R, ∀ qR : LabR, evalStateR actR r.lhs qR = evalStateR actR r.rhs qR)
    (qL0 : LabL) (qR0 : LabR) {s t : List Sym} (hs : Step R s t) :
    Step (labelSRS2 actL actR qsL qsR R)
      (labelStr2 actL actR qL0 qR0 s) (labelStr2 actL actR qL0 qR0 t) := by
  cases hs with
  | mk p q r hr =>
    let qL1 := evalStateL actL p qL0
    let qR1 := evalStateR actR q qR0
    have hL_eq : evalStateL actL r.lhs qL1 = evalStateL actL r.rhs qL1 := hmL r hr qL1
    have hR_eq : evalStateR actR r.lhs qR1 = evalStateR actR r.rhs qR1 := hmR r hr qR1
    have hmem : { lhs := labelStr2 actL actR qL1 qR1 r.lhs
                  rhs := labelStr2 actL actR qL1 qR1 r.rhs } ∈
        labelSRS2 actL actR qsL qsR R := by
      simp only [labelSRS2, List.mem_flatMap, List.mem_map]
      exact ⟨r, hr, qL1, hcovL qL1, qR1, hcovR qR1, rfl⟩
    rw [List.append_assoc, labelStr2_append, labelStr2_append]
    rw [List.append_assoc, labelStr2_append, labelStr2_append]
    rw [← List.append_assoc, ← List.append_assoc]
    change Step (labelSRS2 actL actR qsL qsR R)
      (labelStr2 actL actR qL0 (evalStateR actR (r.lhs ++ q) qR0) p ++
        labelStr2 actL actR qL1 qR1 r.lhs ++
        labelStr2 actL actR (evalStateL actL r.lhs qL1) qR0 q)
      (labelStr2 actL actR qL0 (evalStateR actR (r.rhs ++ q) qR0) p ++
        labelStr2 actL actR qL1 qR1 r.rhs ++
        labelStr2 actL actR (evalStateL actL r.rhs qL1) qR0 q)
    rw [evalStateR_append, evalStateR_append]
    change Step (labelSRS2 actL actR qsL qsR R)
      (labelStr2 actL actR qL0 (evalStateR actR r.lhs qR1) p ++
        labelStr2 actL actR qL1 qR1 r.lhs ++
        labelStr2 actL actR (evalStateL actL r.lhs qL1) qR0 q)
      (labelStr2 actL actR qL0 (evalStateR actR r.rhs qR1) p ++
        labelStr2 actL actR qL1 qR1 r.rhs ++
        labelStr2 actL actR (evalStateL actL r.rhs qL1) qR0 q)
    rw [hL_eq, hR_eq]
    exact Step.mk
      (labelStr2 actL actR qL0 (evalStateR actR r.rhs qR1) p)
      (labelStr2 actL actR (evalStateL actL r.rhs qL1) qR0 q)
      { lhs := labelStr2 actL actR qL1 qR1 r.lhs
        rhs := labelStr2 actL actR qL1 qR1 r.rhs } hmem

private theorem topStep_labelStr2 {Sym LabL LabR : Type}
    (actL : Sym → LabL → LabL) (actR : Sym → LabR → LabR)
    (qsL : List LabL) (qsR : List LabR) (R : SRS Sym)
    (hcovL : ∀ qL : LabL, qL ∈ qsL) (hcovR : ∀ qR : LabR, qR ∈ qsR)
    (hmL : ∀ r ∈ R, ∀ qL : LabL, evalStateL actL r.lhs qL = evalStateL actL r.rhs qL)
    (qL0 : LabL) (qR0 : LabR) {s t : List Sym} (hs : TopStep R s t) :
    TopStep (labelSRS2 actL actR qsL qsR R)
      (labelStr2 actL actR qL0 qR0 s) (labelStr2 actL actR qL0 qR0 t) := by
  cases hs with
  | mk q r hr =>
    let qR1 := evalStateR actR q qR0
    have hL_eq : evalStateL actL r.lhs qL0 = evalStateL actL r.rhs qL0 := hmL r hr qL0
    have hmem : { lhs := labelStr2 actL actR qL0 qR1 r.lhs
                  rhs := labelStr2 actL actR qL0 qR1 r.rhs } ∈
        labelSRS2 actL actR qsL qsR R := by
      simp only [labelSRS2, List.mem_flatMap, List.mem_map]
      exact ⟨r, hr, qL0, hcovL qL0, qR1, hcovR qR1, rfl⟩
    rw [labelStr2_append, labelStr2_append, hL_eq]
    exact TopStep.mk (labelStr2 actL actR (evalStateL actL r.rhs qL0) qR0 q)
      { lhs := labelStr2 actL actR qL0 qR1 r.lhs
        rhs := labelStr2 actL actR qL0 qR1 r.rhs } hmem

private theorem checkTwoSidedModel_unpack {Sym LabL LabR : Type} [DecidableEq LabL] [DecidableEq LabR]
    {actL : Sym → LabL → LabL} {actR : Sym → LabR → LabR}
    {qsL : List LabL} {qsR : List LabR} {R : SRS Sym}
    (hchk : checkTwoSidedModel actL actR qsL qsR R = true) :
    qsL ≠ [] ∧ qsR ≠ [] ∧
    (∀ r ∈ R, ∀ qL ∈ qsL, evalStateL actL r.lhs qL = evalStateL actL r.rhs qL) ∧
    (∀ r ∈ R, ∀ qR ∈ qsR, evalStateR actR r.lhs qR = evalStateR actR r.rhs qR) := by
  unfold checkTwoSidedModel at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq] at hchk
  have hneL : qsL ≠ [] := by intro h; rw [h] at hchk; simp at hchk
  have hneR : qsR ≠ [] := by intro h; rw [h] at hchk; simp at hchk
  exact ⟨hneL, hneR, fun r hr qL hqL => (hchk.2 r hr).1 qL hqL,
    fun r hr qR hqR => (hchk.2 r hr).2 qR hqR⟩

/-- Generic `RelSN` soundness of two-sided semantic labelling. -/
theorem twoSided_relSN_sound {Sym LabL LabR : Type} [DecidableEq LabL] [DecidableEq LabR]
    (actL : Sym → LabL → LabL) (actR : Sym → LabR → LabR)
    (qsL : List LabL) (qsR : List LabR) (R1 R2 : SRS Sym)
    (hcovL : ∀ qL : LabL, qL ∈ qsL) (hcovR : ∀ qR : LabR, qR ∈ qsR)
    (hchk : checkTwoSidedModel actL actR qsL qsR (R1 ++ R2) = true)
    (hrel : RelSN (labelSRS2 actL actR qsL qsR R1) (labelSRS2 actL actR qsL qsR R2)) :
    RelSN R1 R2 := by
  obtain ⟨hneL, hneR, hmL, hmR⟩ := checkTwoSidedModel_unpack hchk
  cases hqsL : qsL with
  | nil => exact False.elim (hneL hqsL)
  | cons qL0 _ =>
    cases hqsR : qsR with
    | nil => exact False.elim (hneR hqsR)
    | cons qR0 _ =>
      have hmL1 : ∀ r ∈ R1, ∀ qL : LabL, evalStateL actL r.lhs qL = evalStateL actL r.rhs qL :=
        fun r hr qL => hmL r (List.mem_append_left R2 hr) qL (hcovL qL)
      have hmL2 : ∀ r ∈ R2, ∀ qL : LabL, evalStateL actL r.lhs qL = evalStateL actL r.rhs qL :=
        fun r hr qL => hmL r (List.mem_append_right R1 hr) qL (hcovL qL)
      have hmR1 : ∀ r ∈ R1, ∀ qR : LabR, evalStateR actR r.lhs qR = evalStateR actR r.rhs qR :=
        fun r hr qR => hmR r (List.mem_append_left R2 hr) qR (hcovR qR)
      have hmR2 : ∀ r ∈ R2, ∀ qR : LabR, evalStateR actR r.lhs qR = evalStateR actR r.rhs qR :=
        fun r hr qR => hmR r (List.mem_append_right R1 hr) qR (hcovR qR)
      intro f hstep hinf
      refine hrel (fun i => labelStr2 actL actR qL0 qR0 (f i)) ?_ ?_
      · intro i
        rcases hstep i with h1 | h2
        · exact Or.inl (step_labelStr2 actL actR qsL qsR R1 hcovL hcovR hmL1 hmR1 qL0 qR0 h1)
        · exact Or.inr (step_labelStr2 actL actR qsL qsR R2 hcovL hcovR hmL2 hmR2 qL0 qR0 h2)
      · intro k
        obtain ⟨i, hki, h1⟩ := hinf k
        exact ⟨i, hki, step_labelStr2 actL actR qsL qsR R1 hcovL hcovR hmL1 hmR1 qL0 qR0 h1⟩

/-- Generic `RelTopSN` soundness of two-sided semantic labelling. -/
theorem twoSided_relTopSN_sound {Sym LabL LabR : Type} [DecidableEq LabL] [DecidableEq LabR]
    (actL : Sym → LabL → LabL) (actR : Sym → LabR → LabR)
    (qsL : List LabL) (qsR : List LabR) (R1 R2 : SRS Sym)
    (hcovL : ∀ qL : LabL, qL ∈ qsL) (hcovR : ∀ qR : LabR, qR ∈ qsR)
    (hchk : checkTwoSidedModel actL actR qsL qsR (R1 ++ R2) = true)
    (hrel : RelTopSN (labelSRS2 actL actR qsL qsR R1) (labelSRS2 actL actR qsL qsR R2)) :
    RelTopSN R1 R2 := by
  obtain ⟨hneL, hneR, hmL, hmR⟩ := checkTwoSidedModel_unpack hchk
  cases hqsL : qsL with
  | nil => exact False.elim (hneL hqsL)
  | cons qL0 _ =>
    cases hqsR : qsR with
    | nil => exact False.elim (hneR hqsR)
    | cons qR0 _ =>
      have hmL1 : ∀ r ∈ R1, ∀ qL : LabL, evalStateL actL r.lhs qL = evalStateL actL r.rhs qL :=
        fun r hr qL => hmL r (List.mem_append_left R2 hr) qL (hcovL qL)
      have hmL2 : ∀ r ∈ R2, ∀ qL : LabL, evalStateL actL r.lhs qL = evalStateL actL r.rhs qL :=
        fun r hr qL => hmL r (List.mem_append_right R1 hr) qL (hcovL qL)
      have hmR2 : ∀ r ∈ R2, ∀ qR : LabR, evalStateR actR r.lhs qR = evalStateR actR r.rhs qR :=
        fun r hr qR => hmR r (List.mem_append_right R1 hr) qR (hcovR qR)
      intro f hstep hinf
      refine hrel (fun i => labelStr2 actL actR qL0 qR0 (f i)) ?_ ?_
      · intro i
        rcases hstep i with h1 | h2
        · exact Or.inl (topStep_labelStr2 actL actR qsL qsR R1 hcovL hcovR hmL1 qL0 qR0 h1)
        · exact Or.inr (step_labelStr2 actL actR qsL qsR R2 hcovL hcovR hmL2 hmR2 qL0 qR0 h2)
      · intro k
        obtain ⟨i, hki, h1⟩ := hinf k
        exact ⟨i, hki, topStep_labelStr2 actL actR qsL qsR R1 hcovL hcovR hmL1 qL0 qR0 h1⟩

/-- Generic `SN` soundness of two-sided semantic labelling. -/
theorem twoSided_sn_sound {Sym LabL LabR : Type} [DecidableEq LabL] [DecidableEq LabR]
    (actL : Sym → LabL → LabL) (actR : Sym → LabR → LabR)
    (qsL : List LabL) (qsR : List LabR) (R : SRS Sym)
    (hcovL : ∀ qL : LabL, qL ∈ qsL) (hcovR : ∀ qR : LabR, qR ∈ qsR)
    (hchk : checkTwoSidedModel actL actR qsL qsR R = true)
    (hsn : SN (labelSRS2 actL actR qsL qsR R)) :
    SN R := by
  obtain ⟨hneL, hneR, hmL, hmR⟩ := checkTwoSidedModel_unpack hchk
  cases hqsL : qsL with
  | nil => exact False.elim (hneL hqsL)
  | cons qL0 _ =>
    cases hqsR : qsR with
    | nil => exact False.elim (hneR hqsR)
    | cons qR0 _ =>
      have hmL' : ∀ r ∈ R, ∀ qL : LabL, evalStateL actL r.lhs qL = evalStateL actL r.rhs qL :=
        fun r hr qL => hmL r hr qL (hcovL qL)
      have hmR' : ∀ r ∈ R, ∀ qR : LabR, evalStateR actR r.lhs qR = evalStateR actR r.rhs qR :=
        fun r hr qR => hmR r hr qR (hcovR qR)
      intro s0 _ ⟨f, hf0, hstep⟩
      exact hsn (labelStr2 actL actR qL0 qR0 s0) True.intro
        ⟨fun i => labelStr2 actL actR qL0 qR0 (f i), by simp [hf0],
         fun i => step_labelStr2 actL actR qsL qsR R hcovL hcovR hmL' hmR' qL0 qR0 (hstep i)⟩

/-! ### Direct `TwoSidedAutoCert` Checkers and Soundness Theorems -/

def checkTwoSidedNatRel {Sym : Type} {kL kR : Nat}
    (cert : TwoSidedAutoCert Sym kL kR (NatRuleCert (Sym × Fin kL × Fin kR)))
    (syms : List Sym) (R1 R2 : SRS Sym) : Bool :=
  checkTwoSidedModel cert.actL cert.actR (finStates kL) (finStates kR) (R1 ++ R2) &&
  checkNatRel cert.matCert (allLabSyms2 syms kL kR)
    (labelSRS2 cert.actL cert.actR (finStates kL) (finStates kR) R1)
    (labelSRS2 cert.actL cert.actR (finStates kL) (finStates kR) R2)

def checkTwoSidedAZRel {Sym : Type} {kL kR : Nat}
    (cert : TwoSidedAutoCert Sym kL kR (ArcticIntCert (Sym × Fin kL × Fin kR)))
    (syms : List Sym) (R1 R2 : SRS Sym) : Bool :=
  checkTwoSidedModel cert.actL cert.actR (finStates kL) (finStates kR) (R1 ++ R2) &&
  checkArcticIntRel cert.matCert (allLabSyms2 syms kL kR)
    (labelSRS2 cert.actL cert.actR (finStates kL) (finStates kR) R1)
    (labelSRS2 cert.actL cert.actR (finStates kL) (finStates kR) R2)

def checkTwoSidedAZRelTop {Sym : Type} {kL kR : Nat}
    (cert : TwoSidedAutoCert Sym kL kR (ArcticIntCert (Sym × Fin kL × Fin kR)))
    (syms : List Sym) (R1 R2 : SRS Sym) : Bool :=
  checkTwoSidedModel cert.actL cert.actR (finStates kL) (finStates kR) (R1 ++ R2) &&
  checkArcticIntRelTop cert.matCert (allLabSyms2 syms kL kR)
    (labelSRS2 cert.actL cert.actR (finStates kL) (finStates kR) R1)
    (labelSRS2 cert.actL cert.actR (finStates kL) (finStates kR) R2)

def checkTwoSidedBlockTriNatRel {Sym : Type} {kL kR : Nat}
    (cert : TwoSidedAutoCert Sym kL kR (BlockTriNatCert (Sym × Fin kL × Fin kR)))
    (syms : List Sym) (R1 R2 : SRS Sym) : Bool :=
  checkTwoSidedModel cert.actL cert.actR (finStates kL) (finStates kR) (R1 ++ R2) &&
  checkBlockTriNatRel cert.matCert (allLabSyms2 syms kL kR)
    (labelSRS2 cert.actL cert.actR (finStates kL) (finStates kR) R1)
    (labelSRS2 cert.actL cert.actR (finStates kL) (finStates kR) R2)

def checkTwoSidedBlockTriAZRel {Sym : Type} {kL kR : Nat}
    (cert : TwoSidedAutoCert Sym kL kR (BlockTriArcticIntCert (Sym × Fin kL × Fin kR)))
    (syms : List Sym) (R1 R2 : SRS Sym) : Bool :=
  checkTwoSidedModel cert.actL cert.actR (finStates kL) (finStates kR) (R1 ++ R2) &&
  checkBlockTriArcticIntRel cert.matCert (allLabSyms2 syms kL kR)
    (labelSRS2 cert.actL cert.actR (finStates kL) (finStates kR) R1)
    (labelSRS2 cert.actL cert.actR (finStates kL) (finStates kR) R2)

def checkTwoSidedBlockTriAZRelTop {Sym : Type} {kL kR : Nat}
    (cert : TwoSidedAutoCert Sym kL kR (BlockTriArcticIntCert (Sym × Fin kL × Fin kR)))
    (syms : List Sym) (R1 R2 : SRS Sym) : Bool :=
  checkTwoSidedModel cert.actL cert.actR (finStates kL) (finStates kR) (R1 ++ R2) &&
  checkBlockTriArcticIntRelTop cert.matCert (allLabSyms2 syms kL kR)
    (labelSRS2 cert.actL cert.actR (finStates kL) (finStates kR) R1)
    (labelSRS2 cert.actL cert.actR (finStates kL) (finStates kR) R2)

theorem twoSided_nat_relSN_sound {Sym : Type} {kL kR : Nat}
    (cert : TwoSidedAutoCert Sym kL kR (NatRuleCert (Sym × Fin kL × Fin kR)))
    (syms : List Sym) (R1 R2 : SRS Sym) (h_all : ∀ σ : Sym, σ ∈ syms)
    (h : checkTwoSidedNatRel cert syms R1 R2 = true) : RelSN R1 R2 := by
  unfold checkTwoSidedNatRel at h
  simp only [Bool.and_eq_true] at h
  exact twoSided_relSN_sound cert.actL cert.actR (finStates kL) (finStates kR) R1 R2
    (finStates_complete kL) (finStates_complete kR) h.1
    (natural_matrix_rel_sound cert.matCert (allLabSyms2 syms kL kR) _ _
      (allLabSyms2_complete h_all kL kR) h.2)

theorem twoSided_nat_sn_sound {Sym : Type} {kL kR : Nat}
    (cert : TwoSidedAutoCert Sym kL kR (NatRuleCert (Sym × Fin kL × Fin kR)))
    (syms : List Sym) (R : SRS Sym) (h_all : ∀ σ : Sym, σ ∈ syms)
    (h : checkTwoSidedNatRel cert syms R [] = true) : SN R :=
  relSN_rule_removal (twoSided_nat_relSN_sound cert syms R [] h_all h)
    (fun _ hr => Or.inl hr) sn_empty

theorem twoSided_az_relSN_sound {Sym : Type} {kL kR : Nat}
    (cert : TwoSidedAutoCert Sym kL kR (ArcticIntCert (Sym × Fin kL × Fin kR)))
    (syms : List Sym) (R1 R2 : SRS Sym) (h_all : ∀ σ : Sym, σ ∈ syms)
    (h : checkTwoSidedAZRel cert syms R1 R2 = true) : RelSN R1 R2 := by
  unfold checkTwoSidedAZRel at h
  simp only [Bool.and_eq_true] at h
  exact twoSided_relSN_sound cert.actL cert.actR (finStates kL) (finStates kR) R1 R2
    (finStates_complete kL) (finStates_complete kR) h.1
    (arctic_int_rel_sound cert.matCert (allLabSyms2 syms kL kR) _ _
      (allLabSyms2_complete h_all kL kR) h.2)

theorem twoSided_az_relTopSN_sound {Sym : Type} {kL kR : Nat}
    (cert : TwoSidedAutoCert Sym kL kR (ArcticIntCert (Sym × Fin kL × Fin kR)))
    (syms : List Sym) (R1 R2 : SRS Sym) (h_all : ∀ σ : Sym, σ ∈ syms)
    (h : checkTwoSidedAZRelTop cert syms R1 R2 = true) : RelTopSN R1 R2 := by
  unfold checkTwoSidedAZRelTop at h
  simp only [Bool.and_eq_true] at h
  exact twoSided_relTopSN_sound cert.actL cert.actR (finStates kL) (finStates kR) R1 R2
    (finStates_complete kL) (finStates_complete kR) h.1
    (arctic_int_rel_top_sound cert.matCert (allLabSyms2 syms kL kR) _ _
      (allLabSyms2_complete h_all kL kR) h.2)

theorem twoSided_az_sn_sound {Sym : Type} {kL kR : Nat}
    (cert : TwoSidedAutoCert Sym kL kR (ArcticIntCert (Sym × Fin kL × Fin kR)))
    (syms : List Sym) (R : SRS Sym) (h_all : ∀ σ : Sym, σ ∈ syms)
    (h : checkTwoSidedAZRel cert syms R [] = true) : SN R :=
  relSN_rule_removal (twoSided_az_relSN_sound cert syms R [] h_all h)
    (fun _ hr => Or.inl hr) sn_empty

theorem twoSided_blockTriNat_relSN_sound {Sym : Type} {kL kR : Nat}
    (cert : TwoSidedAutoCert Sym kL kR (BlockTriNatCert (Sym × Fin kL × Fin kR)))
    (syms : List Sym) (R1 R2 : SRS Sym) (h_all : ∀ σ : Sym, σ ∈ syms)
    (h : checkTwoSidedBlockTriNatRel cert syms R1 R2 = true) : RelSN R1 R2 := by
  unfold checkTwoSidedBlockTriNatRel at h
  simp only [Bool.and_eq_true] at h
  exact twoSided_relSN_sound cert.actL cert.actR (finStates kL) (finStates kR) R1 R2
    (finStates_complete kL) (finStates_complete kR) h.1
    (blockTriNat_rel_sound cert.matCert (allLabSyms2 syms kL kR) _ _
      (allLabSyms2_complete h_all kL kR) h.2)

theorem twoSided_blockTriNat_sn_sound {Sym : Type} {kL kR : Nat}
    (cert : TwoSidedAutoCert Sym kL kR (BlockTriNatCert (Sym × Fin kL × Fin kR)))
    (syms : List Sym) (R : SRS Sym) (h_all : ∀ σ : Sym, σ ∈ syms)
    (h : checkTwoSidedBlockTriNatRel cert syms R [] = true) : SN R :=
  relSN_rule_removal (twoSided_blockTriNat_relSN_sound cert syms R [] h_all h)
    (fun _ hr => Or.inl hr) sn_empty

theorem twoSided_blockTriAZ_relSN_sound {Sym : Type} {kL kR : Nat}
    (cert : TwoSidedAutoCert Sym kL kR (BlockTriArcticIntCert (Sym × Fin kL × Fin kR)))
    (syms : List Sym) (R1 R2 : SRS Sym) (h_all : ∀ σ : Sym, σ ∈ syms)
    (h : checkTwoSidedBlockTriAZRel cert syms R1 R2 = true) : RelSN R1 R2 := by
  unfold checkTwoSidedBlockTriAZRel at h
  simp only [Bool.and_eq_true] at h
  exact twoSided_relSN_sound cert.actL cert.actR (finStates kL) (finStates kR) R1 R2
    (finStates_complete kL) (finStates_complete kR) h.1
    (blockTriArcticInt_rel_sound cert.matCert (allLabSyms2 syms kL kR) _ _
      (allLabSyms2_complete h_all kL kR) h.2)

theorem twoSided_blockTriAZ_relTopSN_sound {Sym : Type} {kL kR : Nat}
    (cert : TwoSidedAutoCert Sym kL kR (BlockTriArcticIntCert (Sym × Fin kL × Fin kR)))
    (syms : List Sym) (R1 R2 : SRS Sym) (h_all : ∀ σ : Sym, σ ∈ syms)
    (h : checkTwoSidedBlockTriAZRelTop cert syms R1 R2 = true) : RelTopSN R1 R2 := by
  unfold checkTwoSidedBlockTriAZRelTop at h
  simp only [Bool.and_eq_true] at h
  exact twoSided_relTopSN_sound cert.actL cert.actR (finStates kL) (finStates kR) R1 R2
    (finStates_complete kL) (finStates_complete kR) h.1
    (blockTriArcticInt_rel_top_sound cert.matCert (allLabSyms2 syms kL kR) _ _
      (allLabSyms2_complete h_all kL kR) h.2)

theorem twoSided_blockTriAZ_sn_sound {Sym : Type} {kL kR : Nat}
    (cert : TwoSidedAutoCert Sym kL kR (BlockTriArcticIntCert (Sym × Fin kL × Fin kR)))
    (syms : List Sym) (R : SRS Sym) (h_all : ∀ σ : Sym, σ ∈ syms)
    (h : checkTwoSidedBlockTriAZRel cert syms R [] = true) : SN R :=
  relSN_rule_removal (twoSided_blockTriAZ_relSN_sound cert syms R [] h_all h)
    (fun _ hr => Or.inl hr) sn_empty

/-- Evaluate a `TwoSidedAutoCert` (with `NatRuleCert`) on a finite string `s`. -/
def evalTwoSidedNat {Sym : Type} {kL kR : Nat}
    (cert : TwoSidedAutoCert Sym kL kR (NatRuleCert (Sym × Fin kL × Fin kR)))
    (s : List Sym) : Nat :=
  (evalNatStr cert.matCert (labelStr2 cert.actL cert.actR cert.qL0 cert.qR0 s)
    (zeroVec cert.matCert.dim)).head!

/-- Evaluate a `TwoSidedAutoCert` (with `ArcticIntCert`) on a finite string `s`. -/
def evalTwoSidedAZ {Sym : Type} {kL kR : Nat}
    (cert : TwoSidedAutoCert Sym kL kR (ArcticIntCert (Sym × Fin kL × Fin kR)))
    (s : List Sym) : Nat :=
  azHeadRank (evalArcticIntStr cert.matCert (labelStr2 cert.actL cert.actR cert.qL0 cert.qR0 s)
    (arcticIntStartVec cert.matCert.dim))

/-! ## Section 2: Class B2 (`LexBoundaryCert` & `LexBoundaryAZCert`) -/

/-- Simultaneous 2-tier lexicographic `Nat × Nat` certificate pair. -/
structure LexBoundaryCert (Sym : Type) where
  cert1 : NatRuleCert Sym
  cert2 : NatRuleCert Sym

/-- Simultaneous 2-tier lexicographic `ArcticInt × ArcticInt` certificate pair. -/
structure LexBoundaryAZCert (Sym : Type) where
  cert1 : ArcticIntCert Sym
  cert2 : ArcticIntCert Sym

def checkLexBoundaryRuleT1 {Sym : Type} (cert1 : NatRuleCert Sym) (r : Rule Sym) : Bool :=
  checkNatRuleStrict cert1 r

def checkLexBoundaryRuleT2 {Sym : Type} (cert1 cert2 : NatRuleCert Sym) (r : Rule Sym) : Bool :=
  checkNatRuleWeak cert1 r && checkNatRuleStrict cert2 r

def checkLexBoundaryRuleWeak {Sym : Type} (cert1 cert2 : NatRuleCert Sym) (r : Rule Sym) : Bool :=
  checkNatRuleStrict cert1 r || (checkNatRuleWeak cert1 r && checkNatRuleWeak cert2 r)

/-- Check a simultaneous 2-tier `Nat × Nat` lexicographic certificate with `R1`
    partitioned into `(R1_t1, R1_t2)`. Note `cert2` is unconstrained on `R1_t1`. -/
def checkLexBoundaryRel {Sym : Type} (cert1 cert2 : NatRuleCert Sym)
    (syms : List Sym) (R1_t1 R1_t2 R2 : SRS Sym) : Bool :=
  natExtendedMonotone cert1 syms &&
  natExtendedMonotone cert2 syms &&
  R1_t1.all (checkLexBoundaryRuleT1 cert1) &&
  R1_t2.all (checkLexBoundaryRuleT2 cert1 cert2) &&
  R2.all (checkLexBoundaryRuleWeak cert1 cert2)

private theorem natExtendedMonotone_unpack {Sym : Type} {cert : NatRuleCert Sym}
    {syms : List Sym} (h_all : ∀ σ : Sym, σ ∈ syms)
    (h : natExtendedMonotone cert syms = true) :
    (∀ σ : Sym, ShapeNatB cert.dim (cert.interp σ).1 (cert.interp σ).2) ∧
    (∀ σ : Sym, natTopLeftGeOne (cert.interp σ).1 = true) := by
  unfold natExtendedMonotone at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨fun σ => shapeNatB_of_check (h.2 σ (h_all σ)).1,
    fun σ => (h.2 σ (h_all σ)).2⟩

theorem lexBoundary_relSN_sound {Sym : Type} (cert1 cert2 : NatRuleCert Sym)
    (syms : List Sym) (R1_t1 R1_t2 R2 : SRS Sym)
    (h_all : ∀ σ : Sym, σ ∈ syms)
    (h : checkLexBoundaryRel cert1 cert2 syms R1_t1 R1_t2 R2 = true) :
    RelSN (R1_t1 ++ R1_t2) R2 := by
  unfold checkLexBoundaryRel at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hm1, hm2⟩, hT1⟩, hT2⟩, hR2⟩ := h
  obtain ⟨hsh1, htl1⟩ := natExtendedMonotone_unpack h_all hm1
  obtain ⟨hsh2, htl2⟩ := natExtendedMonotone_unpack h_all hm2
  intro f hstep hinf
  let φ1 : Nat → Nat := fun i => (evalNatStr cert1 (f i) (zeroVec cert1.dim)).head!
  let φ2 : Nat → Nat := fun i => (evalNatStr cert2 (f i) (zeroVec cert2.dim)).head!
  have hφ1_le : ∀ i, φ1 (i + 1) ≤ φ1 i := by
    intro i
    rcases hstep i with h1 | h2
    · rcases step_append_iff.mp h1 with ht1 | ht2
      · rcases step_iff.mp ht1 with ⟨p, q, r, hr, hfi, hfi1⟩
        have hlt := evalNatStr_step_lt cert1 hsh1 htl1 (hT1 r hr) p q
        dsimp [φ1]; rw [hfi, hfi1]; exact Nat.le_of_lt hlt
      · rcases step_iff.mp ht2 with ⟨p, q, r, hr, hfi, hfi1⟩
        have hspec := hT2 r hr
        simp only [checkLexBoundaryRuleT2, Bool.and_eq_true] at hspec
        have hle := evalNatStr_step_le cert1 hsh1 hspec.1 p q
        dsimp [φ1]; rw [hfi, hfi1]; exact hle
    · rcases step_iff.mp h2 with ⟨p, q, r, hr, hfi, hfi1⟩
      have hspec := hR2 r hr
      simp only [checkLexBoundaryRuleWeak, Bool.or_eq_true, Bool.and_eq_true] at hspec
      rcases hspec with hstr | ⟨hw1, _⟩
      · have hlt := evalNatStr_step_lt cert1 hsh1 htl1 hstr p q
        dsimp [φ1]; rw [hfi, hfi1]; exact Nat.le_of_lt hlt
      · have hle := evalNatStr_step_le cert1 hsh1 hw1 p q
        dsimp [φ1]; rw [hfi, hfi1]; exact hle
  have hnotInf1 : ¬ (∀ k, ∃ i, k ≤ i ∧ φ1 (i + 1) < φ1 i) :=
    fun hinf1 => no_inf_dec_nat φ1 hφ1_le hinf1
  have hfin1 : ∃ k0, ∀ i, k0 ≤ i → ¬ (φ1 (i + 1) < φ1 i) :=
    Classical.byContradiction fun hnone =>
      hnotInf1 fun k => Classical.byContradiction fun hno =>
        hnone ⟨k, fun i hki hlt => hno ⟨i, hki, hlt⟩⟩
  obtain ⟨k0, hk0⟩ := hfin1
  apply no_inf_dec_nat (fun j => φ2 (k0 + j))
  · intro j
    have hnotlt : ¬ (φ1 (k0 + j + 1) < φ1 (k0 + j)) := hk0 (k0 + j) (Nat.le_add_right k0 j)
    rcases hstep (k0 + j) with h1 | h2
    · rcases step_append_iff.mp h1 with ht1 | ht2
      · rcases step_iff.mp ht1 with ⟨p, q, r, hr, hfi, hfi1⟩
        have hlt := evalNatStr_step_lt cert1 hsh1 htl1 (hT1 r hr) p q
        have hlt' : φ1 (k0 + j + 1) < φ1 (k0 + j) := by dsimp [φ1]; rw [hfi, hfi1]; exact hlt
        exact False.elim (hnotlt hlt')
      · rcases step_iff.mp ht2 with ⟨p, q, r, hr, hfi, hfi1⟩
        have hspec := hT2 r hr
        simp only [checkLexBoundaryRuleT2, Bool.and_eq_true] at hspec
        have hlt := evalNatStr_step_lt cert2 hsh2 htl2 hspec.2 p q
        change φ2 (k0 + j + 1) ≤ φ2 (k0 + j)
        dsimp [φ2]; rw [hfi, hfi1]; exact Nat.le_of_lt hlt
    · rcases step_iff.mp h2 with ⟨p, q, r, hr, hfi, hfi1⟩
      have hspec := hR2 r hr
      simp only [checkLexBoundaryRuleWeak, Bool.or_eq_true, Bool.and_eq_true] at hspec
      rcases hspec with hstr | ⟨_, hw2⟩
      · have hlt := evalNatStr_step_lt cert1 hsh1 htl1 hstr p q
        have hlt' : φ1 (k0 + j + 1) < φ1 (k0 + j) := by dsimp [φ1]; rw [hfi, hfi1]; exact hlt
        exact False.elim (hnotlt hlt')
      · have hle := evalNatStr_step_le cert2 hsh2 hw2 p q
        change φ2 (k0 + j + 1) ≤ φ2 (k0 + j)
        dsimp [φ2]; rw [hfi, hfi1]; exact hle
  · intro m
    obtain ⟨i, hki, h1⟩ := hinf (k0 + m)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hki
    have hnotlt : ¬ (φ1 (i + 1) < φ1 i) := hk0 i (Nat.le_trans (Nat.le_add_right k0 m) hki)
    refine ⟨m + d, Nat.le_add_right m d, ?_⟩
    have hidx : k0 + (m + d) = i := by omega
    have hidx1 : k0 + (m + d + 1) = i + 1 := by omega
    have hstep_i : φ2 (i + 1) < φ2 i := by
      rcases step_append_iff.mp h1 with ht1 | ht2
      · rcases step_iff.mp ht1 with ⟨p, q, r, hr, hfi, hfi1⟩
        have hlt := evalNatStr_step_lt cert1 hsh1 htl1 (hT1 r hr) p q
        have hlt' : φ1 (i + 1) < φ1 i := by dsimp [φ1]; rw [hfi, hfi1]; exact hlt
        exact False.elim (hnotlt hlt')
      · rcases step_iff.mp ht2 with ⟨p, q, r, hr, hfi, hfi1⟩
        have hspec := hT2 r hr
        simp only [checkLexBoundaryRuleT2, Bool.and_eq_true] at hspec
        have hlt := evalNatStr_step_lt cert2 hsh2 htl2 hspec.2 p q
        dsimp [φ2]; rw [hfi, hfi1]; exact hlt
    change φ2 (k0 + (m + d + 1)) < φ2 (k0 + (m + d))
    rw [hidx, hidx1]
    exact hstep_i

theorem lexBoundary_sn_sound {Sym : Type} (cert1 cert2 : NatRuleCert Sym)
    (syms : List Sym) (R1_t1 R1_t2 : SRS Sym)
    (h_all : ∀ σ : Sym, σ ∈ syms)
    (h : checkLexBoundaryRel cert1 cert2 syms R1_t1 R1_t2 [] = true) :
    SN (R1_t1 ++ R1_t2) :=
  relSN_rule_removal (lexBoundary_relSN_sound cert1 cert2 syms R1_t1 R1_t2 [] h_all h)
    (fun _ hr => Or.inl hr) sn_empty

/-! ### `ArcticInt × ArcticInt` Variant (`LexBoundaryAZCert`) -/

def checkLexBoundaryAZRuleT1 {Sym : Type} (cert1 : ArcticIntCert Sym) (r : Rule Sym) : Bool :=
  checkArcticIntRuleStrict cert1 r

def checkLexBoundaryAZRuleT2 {Sym : Type} (cert1 cert2 : ArcticIntCert Sym) (r : Rule Sym) : Bool :=
  checkArcticIntRuleWeak cert1 r && checkArcticIntRuleStrict cert2 r

def checkLexBoundaryAZRuleWeak {Sym : Type} (cert1 cert2 : ArcticIntCert Sym) (r : Rule Sym) : Bool :=
  checkArcticIntRuleStrict cert1 r || (checkArcticIntRuleWeak cert1 r && checkArcticIntRuleWeak cert2 r)

def checkLexBoundaryAZRel {Sym : Type} (cert1 cert2 : ArcticIntCert Sym)
    (syms : List Sym) (R1_t1 R1_t2 R2 : SRS Sym) : Bool :=
  arcticIntExtendedMonotone cert1 syms &&
  arcticIntExtendedMonotone cert2 syms &&
  R1_t1.all (checkLexBoundaryAZRuleT1 cert1) &&
  R1_t2.all (checkLexBoundaryAZRuleT2 cert1 cert2) &&
  R2.all (checkLexBoundaryAZRuleWeak cert1 cert2)

private theorem arcticIntExtendedMonotone_unpack {Sym : Type} {cert : ArcticIntCert Sym}
    {syms : List Sym} (h_all : ∀ σ : Sym, σ ∈ syms)
    (h : arcticIntExtendedMonotone cert syms = true) :
    (1 ≤ cert.dim) ∧
    (∀ σ : Sym, ShapeAZB cert.dim (cert.interp σ).1 (cert.interp σ).2) ∧
    (∀ σ : Sym, ∀ x ∈ (cert.interp σ).2, x.isNone = true) ∧
    (∀ σ : Sym, arcticIntTopLeftNonneg (cert.interp σ).1 = true ∨
      arcticIntHeadNonneg (cert.interp σ).2 = true) := by
  unfold arcticIntExtendedMonotone at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1, fun σ => shapeAZB_of_check (h.2 σ (h_all σ)).1.1,
    fun σ => (h.2 σ (h_all σ)).1.2,
    fun σ => Or.inl (h.2 σ (h_all σ)).2⟩

theorem lexBoundaryAZ_relSN_sound {Sym : Type} (cert1 cert2 : ArcticIntCert Sym)
    (syms : List Sym) (R1_t1 R1_t2 R2 : SRS Sym)
    (h_all : ∀ σ : Sym, σ ∈ syms)
    (h : checkLexBoundaryAZRel cert1 cert2 syms R1_t1 R1_t2 R2 = true) :
    RelSN (R1_t1 ++ R1_t2) R2 := by
  unfold checkLexBoundaryAZRel at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hm1, hm2⟩, hT1⟩, hT2⟩, hR2⟩ := h
  obtain ⟨hd1, hsh1, hn1, hpos1⟩ := arcticIntExtendedMonotone_unpack h_all hm1
  obtain ⟨hd2, hsh2, hn2, hpos2⟩ := arcticIntExtendedMonotone_unpack h_all hm2
  intro f hstep hinf
  let x01 := arcticIntStartVec cert1.dim
  let x02 := arcticIntStartVec cert2.dim
  let φ1 : Nat → Nat := fun i => azHeadRank (evalArcticIntStr cert1 (f i) x01)
  let φ2 : Nat → Nat := fun i => azHeadRank (evalArcticIntStr cert2 (f i) x02)
  have hφ1_le : ∀ i, φ1 (i + 1) ≤ φ1 i := by
    intro i
    rcases hstep i with h1 | h2
    · rcases step_append_iff.mp h1 with ht1 | ht2
      · rcases step_iff.mp ht1 with ⟨p, q, r, hr, hfi, hfi1⟩
        have hlt := evalArcticIntStr_step_lt cert1 hd1 hsh1 hn1 hpos1 (hT1 r hr) p q
        dsimp [φ1, x01]; rw [hfi, hfi1]; exact Nat.le_of_lt hlt
      · rcases step_iff.mp ht2 with ⟨p, q, r, hr, hfi, hfi1⟩
        have hspec := hT2 r hr
        simp only [checkLexBoundaryAZRuleT2, Bool.and_eq_true] at hspec
        have hle := evalArcticIntStr_step_le cert1 hd1 hsh1 hspec.1 p q
        dsimp [φ1, x01]; rw [hfi, hfi1]; exact hle
    · rcases step_iff.mp h2 with ⟨p, q, r, hr, hfi, hfi1⟩
      have hspec := hR2 r hr
      simp only [checkLexBoundaryAZRuleWeak, Bool.or_eq_true, Bool.and_eq_true] at hspec
      rcases hspec with hstr | ⟨hw1, _⟩
      · have hlt := evalArcticIntStr_step_lt cert1 hd1 hsh1 hn1 hpos1 hstr p q
        dsimp [φ1, x01]; rw [hfi, hfi1]; exact Nat.le_of_lt hlt
      · have hle := evalArcticIntStr_step_le cert1 hd1 hsh1 hw1 p q
        dsimp [φ1, x01]; rw [hfi, hfi1]; exact hle
  have hnotInf1 : ¬ (∀ k, ∃ i, k ≤ i ∧ φ1 (i + 1) < φ1 i) :=
    fun hinf1 => no_inf_dec_nat φ1 hφ1_le hinf1
  have hfin1 : ∃ k0, ∀ i, k0 ≤ i → ¬ (φ1 (i + 1) < φ1 i) :=
    Classical.byContradiction fun hnone =>
      hnotInf1 fun k => Classical.byContradiction fun hno =>
        hnone ⟨k, fun i hki hlt => hno ⟨i, hki, hlt⟩⟩
  obtain ⟨k0, hk0⟩ := hfin1
  apply no_inf_dec_nat (fun j => φ2 (k0 + j))
  · intro j
    have hnotlt : ¬ (φ1 (k0 + j + 1) < φ1 (k0 + j)) := hk0 (k0 + j) (Nat.le_add_right k0 j)
    rcases hstep (k0 + j) with h1 | h2
    · rcases step_append_iff.mp h1 with ht1 | ht2
      · rcases step_iff.mp ht1 with ⟨p, q, r, hr, hfi, hfi1⟩
        have hlt := evalArcticIntStr_step_lt cert1 hd1 hsh1 hn1 hpos1 (hT1 r hr) p q
        have hlt' : φ1 (k0 + j + 1) < φ1 (k0 + j) := by dsimp [φ1, x01]; rw [hfi, hfi1]; exact hlt
        exact False.elim (hnotlt hlt')
      · rcases step_iff.mp ht2 with ⟨p, q, r, hr, hfi, hfi1⟩
        have hspec := hT2 r hr
        simp only [checkLexBoundaryAZRuleT2, Bool.and_eq_true] at hspec
        have hlt := evalArcticIntStr_step_lt cert2 hd2 hsh2 hn2 hpos2 hspec.2 p q
        change φ2 (k0 + j + 1) ≤ φ2 (k0 + j)
        dsimp [φ2, x02]; rw [hfi, hfi1]; exact Nat.le_of_lt hlt
    · rcases step_iff.mp h2 with ⟨p, q, r, hr, hfi, hfi1⟩
      have hspec := hR2 r hr
      simp only [checkLexBoundaryAZRuleWeak, Bool.or_eq_true, Bool.and_eq_true] at hspec
      rcases hspec with hstr | ⟨_, hw2⟩
      · have hlt := evalArcticIntStr_step_lt cert1 hd1 hsh1 hn1 hpos1 hstr p q
        have hlt' : φ1 (k0 + j + 1) < φ1 (k0 + j) := by dsimp [φ1, x01]; rw [hfi, hfi1]; exact hlt
        exact False.elim (hnotlt hlt')
      · have hle := evalArcticIntStr_step_le cert2 hd2 hsh2 hw2 p q
        change φ2 (k0 + j + 1) ≤ φ2 (k0 + j)
        dsimp [φ2, x02]; rw [hfi, hfi1]; exact hle
  · intro m
    obtain ⟨i, hki, h1⟩ := hinf (k0 + m)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hki
    have hnotlt : ¬ (φ1 (i + 1) < φ1 i) := hk0 i (Nat.le_trans (Nat.le_add_right k0 m) hki)
    refine ⟨m + d, Nat.le_add_right m d, ?_⟩
    have hidx : k0 + (m + d) = i := by omega
    have hidx1 : k0 + (m + d + 1) = i + 1 := by omega
    have hstep_i : φ2 (i + 1) < φ2 i := by
      rcases step_append_iff.mp h1 with ht1 | ht2
      · rcases step_iff.mp ht1 with ⟨p, q, r, hr, hfi, hfi1⟩
        have hlt := evalArcticIntStr_step_lt cert1 hd1 hsh1 hn1 hpos1 (hT1 r hr) p q
        have hlt' : φ1 (i + 1) < φ1 i := by dsimp [φ1, x01]; rw [hfi, hfi1]; exact hlt
        exact False.elim (hnotlt hlt')
      · rcases step_iff.mp ht2 with ⟨p, q, r, hr, hfi, hfi1⟩
        have hspec := hT2 r hr
        simp only [checkLexBoundaryAZRuleT2, Bool.and_eq_true] at hspec
        have hlt := evalArcticIntStr_step_lt cert2 hd2 hsh2 hn2 hpos2 hspec.2 p q
        dsimp [φ2, x02]; rw [hfi, hfi1]; exact hlt
    change φ2 (k0 + (m + d + 1)) < φ2 (k0 + (m + d))
    rw [hidx, hidx1]
    exact hstep_i

theorem lexBoundaryAZ_sn_sound {Sym : Type} (cert1 cert2 : ArcticIntCert Sym)
    (syms : List Sym) (R1_t1 R1_t2 : SRS Sym)
    (h_all : ∀ σ : Sym, σ ∈ syms)
    (h : checkLexBoundaryAZRel cert1 cert2 syms R1_t1 R1_t2 [] = true) :
    SN (R1_t1 ++ R1_t2) :=
  relSN_rule_removal (lexBoundaryAZ_relSN_sound cert1 cert2 syms R1_t1 R1_t2 [] h_all h)
    (fun _ hr => Or.inl hr) sn_empty

/-! ## Section 3: Class B3 (`BoundaryVectorNatCert`) -/

/-- Left-boundary covector + right-boundary seed interpretation on `SingleLeftDelim` strings:
    `Φ(delim :: mid) = dotProd uLmark (evalNatStr bodyCert mid xRight) + cLmark`. -/
structure BoundaryVectorNatCert (Sym : Type) where
  dim : Nat
  uLmark : List Nat
  cLmark : Nat
  xRight : List Nat
  interp : Sym → List (List Nat) × List Nat

def BoundaryVectorNatCert.toNatRuleCert {Sym : Type} (cert : BoundaryVectorNatCert Sym) :
    NatRuleCert Sym :=
  { dim := cert.dim, interp := cert.interp }

/-- Evaluate `BoundaryVectorNatCert` on a `delim :: mid` string (returns `cLmark` on `[]`). -/
def evalBoundaryVec {Sym : Type} (cert : BoundaryVectorNatCert Sym) : List Sym → Nat
  | [] => cert.cLmark
  | _ :: mid => dotProd cert.uLmark (evalNatStr cert.toNatRuleCert mid cert.xRight) + cert.cLmark

/-- Check well-formedness of `BoundaryVectorNatCert`: `1 ≤ dim`, `uLmark[0] ≥ 1`,
    `xRight.length = dim`, and every `σ ≠ delim` has shape `dim × dim` and `M_σ[0][0] ≥ 1`.
    Does NOT require `u_◁^T M_σ ≥ u_◁^T`. -/
def checkBoundaryVecMonotone {Sym : Type} [DecidableEq Sym]
    (cert : BoundaryVectorNatCert Sym) (delim : Sym) (syms : List Sym) : Bool :=
  decide (1 ≤ cert.dim) &&
  cert.uLmark.length == cert.dim &&
  (match cert.uLmark with | u0 :: _ => decide (1 ≤ u0) | [] => false) &&
  cert.xRight.length == cert.dim &&
  syms.all (fun σ =>
    if σ == delim then true
    else
      let (m, v) := cert.interp σ
      checkShapeNat cert.dim m v && natTopLeftGeOne m)

/-- Covector-only strict check for `◁`-anchored rules `delim :: pre → delim :: post`. -/
def checkBoundaryVecLeftRuleStrict {Sym : Type} [DecidableEq Sym]
    (cert : BoundaryVectorNatCert Sym) (delim : Sym) (r : Rule Sym) : Bool :=
  isLeftDelimRule delim r &&
  let body := cert.toNatRuleCert
  let (mPre, vPre) := evalNatAffine body r.lhs.tail
  let (mPost, vPost) := evalNatAffine body r.rhs.tail
  natVecLe (rowMatMul cert.dim cert.uLmark mPost) (rowMatMul cert.dim cert.uLmark mPre) &&
  decide (dotProd cert.uLmark vPost < dotProd cert.uLmark vPre)

/-- Covector-only weak check for `◁`-anchored rules `delim :: pre → delim :: post`. -/
def checkBoundaryVecLeftRuleWeak {Sym : Type} [DecidableEq Sym]
    (cert : BoundaryVectorNatCert Sym) (delim : Sym) (r : Rule Sym) : Bool :=
  isLeftDelimRule delim r &&
  let body := cert.toNatRuleCert
  let (mPre, vPre) := evalNatAffine body r.lhs.tail
  let (mPost, vPost) := evalNatAffine body r.rhs.tail
  natVecLe (rowMatMul cert.dim cert.uLmark mPost) (rowMatMul cert.dim cert.uLmark mPre) &&
  decide (dotProd cert.uLmark vPost ≤ dotProd cert.uLmark vPre)

def checkBoundaryVecRuleStrict {Sym : Type} [DecidableEq Sym]
    (cert : BoundaryVectorNatCert Sym) (delim : Sym) (r : Rule Sym) : Bool :=
  if isLeftDelimRule delim r then checkBoundaryVecLeftRuleStrict cert delim r
  else if avoidsDelimRule delim r then checkNatRuleStrict cert.toNatRuleCert r
  else false

def checkBoundaryVecRuleWeak {Sym : Type} [DecidableEq Sym]
    (cert : BoundaryVectorNatCert Sym) (delim : Sym) (r : Rule Sym) : Bool :=
  if isLeftDelimRule delim r then checkBoundaryVecLeftRuleWeak cert delim r
  else if avoidsDelimRule delim r then checkNatRuleWeak cert.toNatRuleCert r
  else false

def checkBoundaryVecRel {Sym : Type} [DecidableEq Sym]
    (cert : BoundaryVectorNatCert Sym) (delim : Sym) (syms : List Sym)
    (R1 R2 : SRS Sym) : Bool :=
  checkBoundaryVecMonotone cert delim syms &&
  R1.all (checkBoundaryVecRuleStrict cert delim) &&
  R2.all (checkBoundaryVecRuleWeak cert delim)

private theorem isLeftDelimRule_unpack {α : Type} [DecidableEq α] {delim : α} {r : Rule α}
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

private theorem avoidsDelimRule_unpack {α : Type} [DecidableEq α] {delim : α} {r : Rule α}
    (h : avoidsDelimRule delim r = true) :
    r.lhs ≠ [] ∧ delim ∉ r.lhs ∧ delim ∉ r.rhs := by
  cases hl : r.lhs with
  | nil => simp [avoidsDelimRule, hl] at h
  | cons a l =>
    simp only [avoidsDelimRule, hl, decide_eq_true_eq] at h
    exact ⟨by simp, h.1, h.2⟩

private theorem p_eq_nil_of_singleLeft_mem {α : Type} {delim : α} {mid p q : List α}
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

private theorem dotProd_strictGt {u a b : List Nat}
    (hu : ∃ u0 us, u = u0 :: us ∧ 1 ≤ u0) (hgt : natVecStrictGt a b = true) :
    dotProd u b < dotProd u a := by
  rcases hu with ⟨u0, us, rfl, hu0⟩
  cases a with
  | nil => simp [natVecStrictGt] at hgt
  | cons a0 as =>
    cases b with
    | nil => simp [natVecStrictGt] at hgt
    | cons b0 bs =>
      simp only [natVecStrictGt, Bool.and_eq_true, decide_eq_true_eq] at hgt
      simp only [dotProd]
      have hmul : u0 * b0 < u0 * a0 := Nat.mul_lt_mul_of_pos_left hgt.1 hu0
      have htail : dotProd us bs ≤ dotProd us as := dotProd_mono_rightB hgt.2
      omega

private theorem singleLeftDelim_step_of_boundaryVec {Sym : Type} [DecidableEq Sym]
    {delim : Sym} {r : Rule Sym}
    (hr_shape : isLeftDelimRule delim r = true ∨ avoidsDelimRule delim r = true)
    {s t : List Sym} (hs : SingleLeftDelim delim s)
    (hstep : ∃ p q, s = p ++ r.lhs ++ q ∧ t = p ++ r.rhs ++ q) :
    SingleLeftDelim delim t := by
  rcases hs with ⟨mid, hmid, rfl⟩
  rcases hstep with ⟨p, q, hs_eq, ht_eq⟩
  rcases hr_shape with hL | hA
  · obtain ⟨pre, post, hlhs, hrhs, _, hpost⟩ := isLeftDelimRule_unpack hL
    have hdl : delim ∈ r.lhs := by rw [hlhs]; simp
    have hp : p = [] := p_eq_nil_of_singleLeft_mem hmid hdl hs_eq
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
  · obtain ⟨hne, hlhs_no, hrhs_no⟩ := avoidsDelimRule_unpack hA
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

private theorem checkBoundaryVecMonotone_unpack {Sym : Type} [DecidableEq Sym]
    {cert : BoundaryVectorNatCert Sym} {delim : Sym} {syms : List Sym}
    (h_all : ∀ σ : Sym, σ ∈ syms)
    (h : checkBoundaryVecMonotone cert delim syms = true) :
    1 ≤ cert.dim ∧
    cert.uLmark.length = cert.dim ∧
    (∃ u0 us, cert.uLmark = u0 :: us ∧ 1 ≤ u0) ∧
    cert.xRight.length = cert.dim ∧
    (∀ σ : Sym, σ ≠ delim →
      ShapeNatB cert.dim (cert.interp σ).1 (cert.interp σ).2 ∧
      natTopLeftGeOne (cert.interp σ).1 = true) := by
  unfold checkBoundaryVecMonotone at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hdim, hul⟩, hu0⟩, hxr⟩, hsyms⟩ := h
  refine ⟨hdim, hul, ?_, hxr, fun σ hne => ?_⟩
  · cases hu : cert.uLmark with
    | nil => rw [hu] at hu0; simp at hu0
    | cons u0 us =>
      rw [hu] at hu0
      simp only [decide_eq_true_eq] at hu0
      exact ⟨u0, us, rfl, hu0⟩
  · have hσ := hsyms σ (h_all σ)
    simp only [hne, ↓reduceIte, Bool.and_eq_true] at hσ
    exact ⟨shapeNatB_of_check hσ.1, hσ.2⟩

private theorem evalBoundaryVec_step_strict {Sym : Type} [DecidableEq Sym]
    {cert : BoundaryVectorNatCert Sym} {delim : Sym} {syms : List Sym}
    (h_all : ∀ σ : Sym, σ ∈ syms)
    (hmono : checkBoundaryVecMonotone cert delim syms = true)
    {r : Rule Sym} (hr : checkBoundaryVecRuleStrict cert delim r = true)
    {s t : List Sym} (hs : SingleLeftDelim delim s)
    (hstep : ∃ p q, s = p ++ r.lhs ++ q ∧ t = p ++ r.rhs ++ q) :
    SingleLeftDelim delim t ∧ evalBoundaryVec cert t < evalBoundaryVec cert s := by
  obtain ⟨_, _, hu0, hxr, hbody⟩ := checkBoundaryVecMonotone_unpack h_all hmono
  rcases hs with ⟨mid, hmid, rfl⟩
  rcases hstep with ⟨p, q, hs_eq, ht_eq⟩
  unfold checkBoundaryVecRuleStrict at hr
  by_cases hL : isLeftDelimRule delim r = true
  · simp only [hL, ↓reduceIte] at hr
    unfold checkBoundaryVecLeftRuleStrict at hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    have hmat := hr.2.1
    have hvec := hr.2.2
    obtain ⟨pre, post, hlhs, hrhs, hpre_no, hpost_no⟩ := isLeftDelimRule_unpack hL
    have hdl : delim ∈ r.lhs := by rw [hlhs]; simp
    have hp : p = [] := p_eq_nil_of_singleLeft_mem hmid hdl hs_eq
    subst hp
    rw [hlhs] at hs_eq
    simp only [List.nil_append, List.cons_append] at hs_eq
    injection hs_eq with _ hmid_eq
    have hq_no : delim ∉ q := fun hq => hmid (by rw [hmid_eq]; simp [hq])
    have ht_form : t = delim :: (post ++ q) := by
      rw [ht_eq, hrhs]; simp [List.append_assoc]
    have ht_single : SingleLeftDelim delim t := by
      refine ⟨post ++ q, ?_, ht_form⟩
      intro hm
      rcases List.mem_append.mp hm with h1 | h2
      · exact hpost_no h1
      · exact hq_no h2
    refine ⟨ht_single, ?_⟩
    rw [ht_form]
    have hmid_pre : mid = pre ++ q := hmid_eq
    rw [hmid_pre]
    simp only [evalBoundaryVec, evalNatStr_appendB]
    have hpre_sh : ∀ σ ∈ pre, ShapeNatB cert.dim (cert.interp σ).1 (cert.interp σ).2 :=
      fun σ hσ => (hbody σ (fun heq => hpre_no (heq ▸ hσ))).1
    have hpost_sh : ∀ σ ∈ post, ShapeNatB cert.dim (cert.interp σ).1 (cert.interp σ).2 :=
      fun σ hσ => (hbody σ (fun heq => hpost_no (heq ▸ hσ))).1
    have hq_sh : ∀ σ ∈ q, ShapeNatB cert.dim (cert.interp σ).1 (cert.interp σ).2 :=
      fun σ hσ => (hbody σ (fun heq => hq_no (heq ▸ hσ))).1
    let y := evalNatStr cert.toNatRuleCert q cert.xRight
    have hy : y.length = cert.dim := evalNatStr_length_restricted cert.toNatRuleCert q hq_sh hxr
    have hpre_eq : evalNatStr cert.toNatRuleCert pre y =
        applyNatAffine (evalNatAffine cert.toNatRuleCert pre) y :=
      (applyNatAffine_eval_restricted cert.toNatRuleCert pre hpre_sh hy).symm
    have hpost_eq : evalNatStr cert.toNatRuleCert post y =
        applyNatAffine (evalNatAffine cert.toNatRuleCert post) y :=
      (applyNatAffine_eval_restricted cert.toNatRuleCert post hpost_sh hy).symm
    change dotProd cert.uLmark (evalNatStr cert.toNatRuleCert post y) + cert.cLmark <
      dotProd cert.uLmark (evalNatStr cert.toNatRuleCert pre y) + cert.cLmark
    rw [hpre_eq, hpost_eq]
    simp only [applyNatAffine]
    have hsh_pre := shapeNatB_eval_restricted cert.toNatRuleCert pre hpre_sh
    have hsh_post := shapeNatB_eval_restricted cert.toNatRuleCert post hpost_sh
    have hlen_pre : (matVecMul (evalNatAffine cert.toNatRuleCert pre).1 y).length =
        (evalNatAffine cert.toNatRuleCert pre).2.length := by
      simp [matVecMul, hsh_pre.1, hsh_pre.2.2]
    have hlen_post : (matVecMul (evalNatAffine cert.toNatRuleCert post).1 y).length =
        (evalNatAffine cert.toNatRuleCert post).2.length := by
      simp [matVecMul, hsh_post.1, hsh_post.2.2]
    rw [dotProd_vecAdd_rightB hlen_pre, dotProd_vecAdd_rightB hlen_post]
    rw [← dotProd_rowMatMulB cert.dim cert.uLmark (evalNatAffine cert.toNatRuleCert pre).1 y hsh_pre.2.1]
    rw [← dotProd_rowMatMulB cert.dim cert.uLmark (evalNatAffine cert.toNatRuleCert post).1 y hsh_post.2.1]
    have hpre_tail : r.lhs.tail = pre := by rw [hlhs]; rfl
    have hpost_tail : r.rhs.tail = post := by rw [hrhs]; rfl
    rw [hpre_tail, hpost_tail] at hmat hvec
    have hle_m : dotProd (rowMatMul cert.dim cert.uLmark (evalNatAffine cert.toNatRuleCert post).1) y ≤
        dotProd (rowMatMul cert.dim cert.uLmark (evalNatAffine cert.toNatRuleCert pre).1) y :=
      dotProd_mono_leftB y hmat
    omega
  · simp only [hL, Bool.false_eq_true, ↓reduceIte] at hr
    by_cases hA : avoidsDelimRule delim r = true
    · simp only [hA, ↓reduceIte] at hr
      obtain ⟨hne, hlhs_no, hrhs_no⟩ := avoidsDelimRule_unpack hA
      cases hp : p with
      | nil =>
        exfalso
        rw [hp] at hs_eq; simp only [List.nil_append] at hs_eq
        clear hL hA
        cases hl : r.lhs with
        | nil => exact hne hl
        | cons a rest =>
          rw [hl] at hs_eq; simp only [List.cons_append] at hs_eq
          injection hs_eq with ha _
          apply hlhs_no; rw [hl, ← ha]; simp
      | cons x p' =>
        rw [hp] at hs_eq ht_eq
        simp only [List.cons_append] at hs_eq ht_eq
        injection hs_eq with hx hmid_eq
        subst hx
        have hp'_no : delim ∉ p' := fun h => hmid (by rw [hmid_eq]; simp [h])
        have hq_no : delim ∉ q := fun h => hmid (by rw [hmid_eq]; simp [h])
        have ht_single : SingleLeftDelim delim t := by
          refine ⟨p' ++ r.rhs ++ q, ?_, ht_eq⟩
          intro hm
          simp only [List.mem_append] at hm
          rcases hm with (h1 | h2) | h3
          · exact hp'_no h1
          · exact hrhs_no h2
          · exact hq_no h3
        refine ⟨ht_single, ?_⟩
        rw [ht_eq, hmid_eq]
        simp only [evalBoundaryVec, List.append_assoc, evalNatStr_appendB]
        have hq_sh : ∀ σ ∈ q, ShapeNatB cert.dim (cert.interp σ).1 (cert.interp σ).2 :=
          fun σ hσ => (hbody σ (fun heq => hq_no (heq ▸ hσ))).1
        have hl_sh : ∀ σ ∈ r.lhs, ShapeNatB cert.dim (cert.interp σ).1 (cert.interp σ).2 :=
          fun σ hσ => (hbody σ (fun heq => hlhs_no (heq ▸ hσ))).1
        have hr_sh : ∀ σ ∈ r.rhs, ShapeNatB cert.dim (cert.interp σ).1 (cert.interp σ).2 :=
          fun σ hσ => (hbody σ (fun heq => hrhs_no (heq ▸ hσ))).1
        have hp'_sh : ∀ σ ∈ p', ShapeNatB cert.dim (cert.interp σ).1 (cert.interp σ).2 ∧
            natTopLeftGeOne (cert.interp σ).1 = true :=
          fun σ hσ => hbody σ (fun heq => hp'_no (heq ▸ hσ))
        let y := evalNatStr cert.toNatRuleCert q cert.xRight
        have hy : y.length = cert.dim := evalNatStr_length_restricted cert.toNatRuleCert q hq_sh hxr
        have hgt := evalNatStr_rule_strict_restricted cert.toNatRuleCert hl_sh hr_sh hr hy
        have hgt' := evalNatStr_mono_strict_restricted cert.toNatRuleCert p' hp'_sh hgt
        have hdot := dotProd_strictGt hu0 hgt'
        dsimp [y] at hdot
        omega
    · simp [hA] at hr

private theorem evalBoundaryVec_step_weak {Sym : Type} [DecidableEq Sym]
    {cert : BoundaryVectorNatCert Sym} {delim : Sym} {syms : List Sym}
    (h_all : ∀ σ : Sym, σ ∈ syms)
    (hmono : checkBoundaryVecMonotone cert delim syms = true)
    {r : Rule Sym} (hr : checkBoundaryVecRuleWeak cert delim r = true)
    {s t : List Sym} (hs : SingleLeftDelim delim s)
    (hstep : ∃ p q, s = p ++ r.lhs ++ q ∧ t = p ++ r.rhs ++ q) :
    SingleLeftDelim delim t ∧ evalBoundaryVec cert t ≤ evalBoundaryVec cert s := by
  obtain ⟨_, _, _, hxr, hbody⟩ := checkBoundaryVecMonotone_unpack h_all hmono
  rcases hs with ⟨mid, hmid, rfl⟩
  rcases hstep with ⟨p, q, hs_eq, ht_eq⟩
  unfold checkBoundaryVecRuleWeak at hr
  by_cases hL : isLeftDelimRule delim r = true
  · simp only [hL, ↓reduceIte] at hr
    unfold checkBoundaryVecLeftRuleWeak at hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    have hmat := hr.2.1
    have hvec := hr.2.2
    obtain ⟨pre, post, hlhs, hrhs, hpre_no, hpost_no⟩ := isLeftDelimRule_unpack hL
    have hdl : delim ∈ r.lhs := by rw [hlhs]; simp
    have hp : p = [] := p_eq_nil_of_singleLeft_mem hmid hdl hs_eq
    subst hp
    rw [hlhs] at hs_eq
    simp only [List.nil_append, List.cons_append] at hs_eq
    injection hs_eq with _ hmid_eq
    have hq_no : delim ∉ q := fun hq => hmid (by rw [hmid_eq]; simp [hq])
    have ht_form : t = delim :: (post ++ q) := by
      rw [ht_eq, hrhs]; simp [List.append_assoc]
    have ht_single : SingleLeftDelim delim t := by
      refine ⟨post ++ q, ?_, ht_form⟩
      intro hm
      rcases List.mem_append.mp hm with h1 | h2
      · exact hpost_no h1
      · exact hq_no h2
    refine ⟨ht_single, ?_⟩
    rw [ht_form]
    have hmid_pre : mid = pre ++ q := hmid_eq
    rw [hmid_pre]
    simp only [evalBoundaryVec, evalNatStr_appendB]
    have hpre_sh : ∀ σ ∈ pre, ShapeNatB cert.dim (cert.interp σ).1 (cert.interp σ).2 :=
      fun σ hσ => (hbody σ (fun heq => hpre_no (heq ▸ hσ))).1
    have hpost_sh : ∀ σ ∈ post, ShapeNatB cert.dim (cert.interp σ).1 (cert.interp σ).2 :=
      fun σ hσ => (hbody σ (fun heq => hpost_no (heq ▸ hσ))).1
    have hq_sh : ∀ σ ∈ q, ShapeNatB cert.dim (cert.interp σ).1 (cert.interp σ).2 :=
      fun σ hσ => (hbody σ (fun heq => hq_no (heq ▸ hσ))).1
    let y := evalNatStr cert.toNatRuleCert q cert.xRight
    have hy : y.length = cert.dim := evalNatStr_length_restricted cert.toNatRuleCert q hq_sh hxr
    have hpre_eq : evalNatStr cert.toNatRuleCert pre y =
        applyNatAffine (evalNatAffine cert.toNatRuleCert pre) y :=
      (applyNatAffine_eval_restricted cert.toNatRuleCert pre hpre_sh hy).symm
    have hpost_eq : evalNatStr cert.toNatRuleCert post y =
        applyNatAffine (evalNatAffine cert.toNatRuleCert post) y :=
      (applyNatAffine_eval_restricted cert.toNatRuleCert post hpost_sh hy).symm
    change dotProd cert.uLmark (evalNatStr cert.toNatRuleCert post y) + cert.cLmark ≤
      dotProd cert.uLmark (evalNatStr cert.toNatRuleCert pre y) + cert.cLmark
    rw [hpre_eq, hpost_eq]
    simp only [applyNatAffine]
    have hsh_pre := shapeNatB_eval_restricted cert.toNatRuleCert pre hpre_sh
    have hsh_post := shapeNatB_eval_restricted cert.toNatRuleCert post hpost_sh
    have hlen_pre : (matVecMul (evalNatAffine cert.toNatRuleCert pre).1 y).length =
        (evalNatAffine cert.toNatRuleCert pre).2.length := by
      simp [matVecMul, hsh_pre.1, hsh_pre.2.2]
    have hlen_post : (matVecMul (evalNatAffine cert.toNatRuleCert post).1 y).length =
        (evalNatAffine cert.toNatRuleCert post).2.length := by
      simp [matVecMul, hsh_post.1, hsh_post.2.2]
    rw [dotProd_vecAdd_rightB hlen_pre, dotProd_vecAdd_rightB hlen_post]
    rw [← dotProd_rowMatMulB cert.dim cert.uLmark (evalNatAffine cert.toNatRuleCert pre).1 y hsh_pre.2.1]
    rw [← dotProd_rowMatMulB cert.dim cert.uLmark (evalNatAffine cert.toNatRuleCert post).1 y hsh_post.2.1]
    have hpre_tail : r.lhs.tail = pre := by rw [hlhs]; rfl
    have hpost_tail : r.rhs.tail = post := by rw [hrhs]; rfl
    rw [hpre_tail, hpost_tail] at hmat hvec
    have hle_m : dotProd (rowMatMul cert.dim cert.uLmark (evalNatAffine cert.toNatRuleCert post).1) y ≤
        dotProd (rowMatMul cert.dim cert.uLmark (evalNatAffine cert.toNatRuleCert pre).1) y :=
      dotProd_mono_leftB y hmat
    omega
  · simp only [hL, Bool.false_eq_true, ↓reduceIte] at hr
    by_cases hA : avoidsDelimRule delim r = true
    · simp only [hA, ↓reduceIte] at hr
      obtain ⟨hne, hlhs_no, hrhs_no⟩ := avoidsDelimRule_unpack hA
      cases hp : p with
      | nil =>
        exfalso
        rw [hp] at hs_eq; simp only [List.nil_append] at hs_eq
        clear hL hA
        cases hl : r.lhs with
        | nil => exact hne hl
        | cons a rest =>
          rw [hl] at hs_eq; simp only [List.cons_append] at hs_eq
          injection hs_eq with ha _
          apply hlhs_no; rw [hl, ← ha]; simp
      | cons x p' =>
        rw [hp] at hs_eq ht_eq
        simp only [List.cons_append] at hs_eq ht_eq
        injection hs_eq with hx hmid_eq
        subst hx
        have hp'_no : delim ∉ p' := fun h => hmid (by rw [hmid_eq]; simp [h])
        have hq_no : delim ∉ q := fun h => hmid (by rw [hmid_eq]; simp [h])
        have ht_single : SingleLeftDelim delim t := by
          refine ⟨p' ++ r.rhs ++ q, ?_, ht_eq⟩
          intro hm
          simp only [List.mem_append] at hm
          rcases hm with (h1 | h2) | h3
          · exact hp'_no h1
          · exact hrhs_no h2
          · exact hq_no h3
        refine ⟨ht_single, ?_⟩
        rw [ht_eq, hmid_eq]
        simp only [evalBoundaryVec, List.append_assoc, evalNatStr_appendB]
        have hq_sh : ∀ σ ∈ q, ShapeNatB cert.dim (cert.interp σ).1 (cert.interp σ).2 :=
          fun σ hσ => (hbody σ (fun heq => hq_no (heq ▸ hσ))).1
        have hl_sh : ∀ σ ∈ r.lhs, ShapeNatB cert.dim (cert.interp σ).1 (cert.interp σ).2 :=
          fun σ hσ => (hbody σ (fun heq => hlhs_no (heq ▸ hσ))).1
        have hr_sh : ∀ σ ∈ r.rhs, ShapeNatB cert.dim (cert.interp σ).1 (cert.interp σ).2 :=
          fun σ hσ => (hbody σ (fun heq => hrhs_no (heq ▸ hσ))).1
        let y := evalNatStr cert.toNatRuleCert q cert.xRight
        have hy : y.length = cert.dim := evalNatStr_length_restricted cert.toNatRuleCert q hq_sh hxr
        have hle := evalNatStr_rule_weak_restricted cert.toNatRuleCert hl_sh hr_sh hr hy
        have hle' := evalNatStr_mono_weakB cert.toNatRuleCert p' hle
        have hdot := dotProd_mono_rightB (r := cert.uLmark) hle'
        dsimp [y] at hdot
        omega
    · simp [hA] at hr

private theorem singleLeftDelim_inv_of_boundaryVec {Sym : Type} [DecidableEq Sym]
    {cert : BoundaryVectorNatCert Sym} {delim : Sym} {syms : List Sym}
    {R1 R2 : SRS Sym}
    (hchk : checkBoundaryVecRel cert delim syms R1 R2 = true) :
    ∀ s t, SingleLeftDelim delim s → Step (R1 ++ R2) s t → SingleLeftDelim delim t := by
  unfold checkBoundaryVecRel at hchk
  simp only [Bool.and_eq_true, List.all_eq_true] at hchk
  obtain ⟨⟨hmono, hR1⟩, hR2⟩ := hchk
  intro s t hs hstep
  obtain ⟨p, q, r, hr, hs_eq, ht_eq⟩ := step_iff.mp hstep
  have hr_shape : isLeftDelimRule delim r = true ∨ avoidsDelimRule delim r = true := by
    rcases List.mem_append.mp hr with hr1 | hr2
    · have h := hR1 r hr1
      unfold checkBoundaryVecRuleStrict at h
      by_cases hL : isLeftDelimRule delim r = true
      · exact Or.inl hL
      · simp only [hL, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hA : avoidsDelimRule delim r = true
        · exact Or.inr hA
        · simp [hA] at h
    · have h := hR2 r hr2
      unfold checkBoundaryVecRuleWeak at h
      by_cases hL : isLeftDelimRule delim r = true
      · exact Or.inl hL
      · simp only [hL, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hA : avoidsDelimRule delim r = true
        · exact Or.inr hA
        · simp [hA] at h
  exact singleLeftDelim_step_of_boundaryVec hr_shape hs ⟨p, q, hs_eq, ht_eq⟩

/-- Soundness of `BoundaryVectorNatCert` for `TerminatesOn_rel R1 R2 (SingleLeftDelim delim)`. -/
theorem boundaryVec_relSN_singleLeftDelim_sound {Sym : Type} [DecidableEq Sym]
    (cert : BoundaryVectorNatCert Sym) (delim : Sym) (syms : List Sym) (R1 R2 : SRS Sym)
    (h_all : ∀ σ : Sym, σ ∈ syms)
    (h : checkBoundaryVecRel cert delim syms R1 R2 = true) :
    TerminatesOn_rel R1 R2 (SingleLeftDelim delim) := by
  have hinv := singleLeftDelim_inv_of_boundaryVec h
  unfold checkBoundaryVecRel at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hmono, hR1⟩, hR2⟩ := h
  intro f hf0 hstep hinf
  have hS : ∀ i, SingleLeftDelim delim (f i) := by
    intro i
    induction i with
    | zero => exact hf0
    | succ j ih => exact hinv (f j) (f (j + 1)) ih (step_append_iff.mpr (hstep j))
  let φ : Nat → Nat := fun i => evalBoundaryVec cert (f i)
  apply no_inf_dec_nat φ
  · intro i
    rcases hstep i with h1 | h2
    · obtain ⟨p, q, r, hr, hs_eq, ht_eq⟩ := step_iff.mp h1
      have hdec := (evalBoundaryVec_step_strict h_all hmono (hR1 r hr) (hS i) ⟨p, q, hs_eq, ht_eq⟩).2
      exact Nat.le_of_lt hdec
    · obtain ⟨p, q, r, hr, hs_eq, ht_eq⟩ := step_iff.mp h2
      exact (evalBoundaryVec_step_weak h_all hmono (hR2 r hr) (hS i) ⟨p, q, hs_eq, ht_eq⟩).2
  · intro k
    obtain ⟨i, hki, h1⟩ := hinf k
    obtain ⟨p, q, r, hr, hs_eq, ht_eq⟩ := step_iff.mp h1
    exact ⟨i, hki, (evalBoundaryVec_step_strict h_all hmono (hR1 r hr) (hS i) ⟨p, q, hs_eq, ht_eq⟩).2⟩

/-- Peeling lemma for `TerminatesOn` on `SingleLeftDelim` configurations. -/
theorem terminatesOn_singleLeftDelim_removal {Sym : Type} [DecidableEq Sym] {delim : Sym}
    {R1 R2 : SRS Sym}
    (hinv : ∀ s t, SingleLeftDelim delim s → Step (R1 ++ R2) s t → SingleLeftDelim delim t)
    (hrel : TerminatesOn_rel R1 R2 (SingleLeftDelim delim))
    (hterm : TerminatesOn R2 (SingleLeftDelim delim)) :
    TerminatesOn (R1 ++ R2) (SingleLeftDelim delim) := by
  intro s0 hs0 ⟨f, hf0, hfstep⟩
  have hS : ∀ i, SingleLeftDelim delim (f i) := by
    intro i
    induction i with
    | zero => simpa [hf0] using hs0
    | succ j ih => exact hinv (f j) (f (j + 1)) ih (hfstep j)
  have hsplit : ∀ i, Step R1 (f i) (f (i + 1)) ∨ Step R2 (f i) (f (i + 1)) :=
    fun i => step_append_iff.mp (hfstep i)
  rcases Classical.em (∀ k, ∃ i, k ≤ i ∧ Step R1 (f i) (f (i + 1))) with hinf1 | hnotInf1
  · exact hrel f (hf0 ▸ hs0) hsplit hinf1
  · have hfin1 : ∃ k, ∀ i, k ≤ i → ¬ Step R1 (f i) (f (i + 1)) :=
      Classical.byContradiction fun hnone =>
        hnotInf1 fun k => Classical.byContradiction fun hno =>
          hnone ⟨k, fun i hki h1 => hno ⟨i, hki, h1⟩⟩
    obtain ⟨k, hk⟩ := hfin1
    refine hterm (f k) (hS k) ⟨fun j => f (k + j), rfl, fun j => ?_⟩
    have hnot1 := hk (k + j) (Nat.le_add_right k j)
    rcases hsplit (k + j) with h1 | h2
    · exact False.elim (hnot1 h1)
    · simpa [Nat.add_assoc] using h2

/-- Soundness of `BoundaryVectorNatCert` for `TerminatesOn R (SingleLeftDelim delim)`. -/
theorem boundaryVec_terminatesOn_sound {Sym : Type} [DecidableEq Sym]
    (cert : BoundaryVectorNatCert Sym) (delim : Sym) (syms : List Sym) (R : SRS Sym)
    (h_all : ∀ σ : Sym, σ ∈ syms)
    (h : checkBoundaryVecRel cert delim syms R [] = true) :
    TerminatesOn R (SingleLeftDelim delim) := by
  have hrel := boundaryVec_relSN_singleLeftDelim_sound cert delim syms R [] h_all h
  intro s0 hs0 ⟨f, hf0, hfstep⟩
  exact hrel f (hf0 ▸ hs0) (fun i => Or.inl (hfstep i)) (fun k => ⟨k, Nat.le_refl k, hfstep k⟩)

/-- Relative peeling step for `BoundaryVectorNatCert` on `SingleLeftDelim`. -/
theorem boundaryVec_terminatesOn_step {Sym : Type} [DecidableEq Sym]
    (cert : BoundaryVectorNatCert Sym) (delim : Sym) (syms : List Sym) (R1 R2 : SRS Sym)
    (h_all : ∀ σ : Sym, σ ∈ syms)
    (h : checkBoundaryVecRel cert delim syms R1 R2 = true)
    (hterm : TerminatesOn R2 (SingleLeftDelim delim)) :
    TerminatesOn (R1 ++ R2) (SingleLeftDelim delim) :=
  terminatesOn_singleLeftDelim_removal
    (singleLeftDelim_inv_of_boundaryVec h)
    (boundaryVec_relSN_singleLeftDelim_sound cert delim syms R1 R2 h_all h)
    hterm

/-- Global `SN (B ++ R)` soundness via `sn_of_left_delim_check` (`Stage12Certificates.lean:459`)
    when `B` is strict, `R` is weak, and `SN R` holds. -/
theorem boundaryVec_sn_sound {Sym : Type} [DecidableEq Sym]
    (cert : BoundaryVectorNatCert Sym) (delim : Sym) (syms : List Sym) (B R : SRS Sym)
    (h_all : ∀ σ : Sym, σ ∈ syms)
    (hBR : isLeftDelimSRS delim B R = true)
    (h : checkBoundaryVecRel cert delim syms B R = true)
    (hR : SN R) :
    SN (B ++ R) :=
  sn_of_left_delim_check B R hBR
    (boundaryVec_terminatesOn_step cert delim syms B R h_all h (terminatesOn_of_sn hR))
    hR

/-- Global `SN (B ++ R)` soundness via `sn_of_left_delim_check` when `B ++ R` is all strict. -/
theorem boundaryVec_sn_full_sound {Sym : Type} [DecidableEq Sym]
    (cert : BoundaryVectorNatCert Sym) (delim : Sym) (syms : List Sym) (B R : SRS Sym)
    (h_all : ∀ σ : Sym, σ ∈ syms)
    (hBR : isLeftDelimSRS delim B R = true)
    (h : checkBoundaryVecRel cert delim syms (B ++ R) [] = true)
    (hR : SN R) :
    SN (B ++ R) :=
  sn_of_left_delim_check B R hBR
    (boundaryVec_terminatesOn_sound cert delim syms (B ++ R) h_all h)
    hR

/-! ## Section 4: Mandatory Per-Class Witnesses (`No-Go #10` Escape & Stage 12/13 Subsystems) -/

private def s15CertApproxNeg1 (k : Nat) : List Sym :=
  [.lmark] ++ List.replicate k .t ++ [.rmark]

/-! ### 4a. Class B1 Witness (`X_rules` & `F_rules`, `kL = 3`, `kR = 2`, `B_rules = R1`, `No-Go #10` Escape) -/

def b1WitnessT0_actL (σ : Sym) (qL : Fin 3) : Fin 3 :=
  match σ, qL.val with
  | .lmark, _ => ⟨1, by decide⟩
  | .f, 1 => ⟨2, by decide⟩
  | _, _ => ⟨0, by decide⟩

def b1WitnessT0_actR (σ : Sym) (qR : Fin 2) : Fin 2 :=
  match σ with
  | .rmark => ⟨1, by decide⟩
  | .f => qR
  | _ => ⟨0, by decide⟩

def b1WitnessT0_matCert : NatRuleCert (Sym × Fin 3 × Fin 2) where
  dim := 2
  interp := fun (σ, qL, qR) =>
    match σ, qL.val, qR.val with
    | .lmark, _, _ => ([[1, 0], [0, 0]], [0, 0])
    | .rmark, _, _ => ([[1, 0], [0, 0]], [0, 0])
    | .f, 0, 0 => ([[1, 0], [0, 0]], [1, 0])
    | .f, 0, 1 => ([[1, 0], [0, 0]], [0, 0])
    | .t, 0, 0 => ([[1, 0], [0, 0]], [1, 0])
    | .t, 0, 1 => ([[1, 0], [0, 0]], [2, 0])
    | .d0, 0, 0 => ([[1, 0], [0, 0]], [4, 0])
    | .d0, 0, 1 => ([[1, 0], [0, 0]], [5, 0])
    | .d1, 0, 0 => ([[1, 0], [0, 0]], [4, 0])
    | .d1, 0, 1 => ([[1, 0], [0, 0]], [5, 0])
    | .d2, 0, 0 => ([[1, 0], [0, 0]], [4, 0])
    | .d2, 0, 1 => ([[1, 0], [0, 0]], [5, 0])
    | .f, 1, 0 => ([[1, 0], [0, 0]], [0, 0])
    | .f, 1, 1 => ([[1, 0], [0, 0]], [0, 0])
    | .t, 1, 0 => ([[1, 0], [0, 0]], [1, 0])
    | .t, 1, 1 => ([[1, 0], [0, 0]], [1, 0])
    | .d0, 1, 0 => ([[1, 0], [0, 0]], [2, 0])
    | .d0, 1, 1 => ([[1, 0], [0, 0]], [2, 0])
    | .d1, 1, 0 => ([[1, 0], [0, 0]], [1, 0])
    | .d1, 1, 1 => ([[1, 0], [0, 0]], [1, 0])
    | .d2, 1, 0 => ([[1, 0], [0, 0]], [1, 0])
    | .d2, 1, 1 => ([[1, 0], [0, 0]], [1, 0])
    | .f, 2, 0 => ([[1, 0], [0, 0]], [0, 0])
    | .f, 2, 1 => ([[1, 0], [0, 0]], [0, 0])
    | .t, 2, 0 => ([[1, 0], [0, 0]], [0, 0])
    | .t, 2, 1 => ([[1, 0], [0, 0]], [0, 0])
    | .d0, 2, 0 => ([[1, 0], [0, 0]], [3, 0])
    | .d0, 2, 1 => ([[1, 0], [0, 0]], [2, 0])
    | .d1, 2, 0 => ([[1, 0], [0, 0]], [3, 0])
    | .d1, 2, 1 => ([[1, 0], [0, 0]], [4, 0])
    | .d2, 2, 0 => ([[1, 0], [0, 0]], [2, 0])
    | .d2, 2, 1 => ([[1, 0], [0, 0]], [1, 0])
    | _, _, _ => ([[1, 0], [0, 0]], [0, 0])

def b1WitnessT0_cert :
    TwoSidedAutoCert Sym 3 2 (NatRuleCert (Sym × Fin 3 × Fin 2)) where
  actL := b1WitnessT0_actL
  qL0 := ⟨0, by decide⟩
  actR := b1WitnessT0_actR
  qR0 := ⟨0, by decide⟩
  matCert := b1WitnessT0_matCert

def b1WitnessT0_R1 : SRS Sym := B_rules

theorem b1WitnessT0_check :
    checkTwoSidedNatRel b1WitnessT0_cert allSyms b1WitnessT0_R1 A_rules = true := by
  decide

private def sn_A_cert : NatRuleCert Sym where
  dim := 1
  interp
    | .f | .t => ([[2]], [0])
    | .d0 | .d1 | .d2 => ([[1]], [1])
    | .lmark | .rmark => ([[1]], [0])

private theorem sn_A_rules_b1 : SN A_rules :=
  natural_matrix_sound sn_A_cert allSyms A_rules allSyms_complete (by decide)

theorem b1WitnessT0_sn_X : SN X_rules := by
  change SN (A_rules ++ B_rules)
  have hrel : RelSN b1WitnessT0_R1 A_rules :=
    twoSided_nat_relSN_sound b1WitnessT0_cert allSyms b1WitnessT0_R1 A_rules
      allSyms_complete b1WitnessT0_check
  have hsnBA : SN (b1WitnessT0_R1 ++ A_rules) :=
    relSN_rule_removal hrel (fun _ hr => List.mem_append.mp hr) sn_A_rules_b1
  exact sn_mono (by decide) hsnBA

theorem b1WitnessT0_sn_F : SN F_rules :=
  sn_of_right_delim_relTopSN_1 (delim := Sym.rmark) DF_rules X_rules (by decide)
    relTopSN_DF_rev_over_X_rev b1WitnessT0_sn_X

/-- B1 escapes `No-Go #10` (`-1` and `1/5`): non-trivial `kR = 2`, transient `◁`-reset
    (`qL = 1` unreachable from non-`.lmark`), `B_rules ⊆ R1` strict, and `matCert` violates
    `ShiftInvariantBlock` on `labelStr2` of both `[.t]` (`-1`, period `P = 1`) and
    `[.f, .f, .t, .t]` (`1/5`, period `P = 1`), with `evalTwoSidedNat ≥ k` on `approxNeg1 k`. -/
theorem b1WitnessT0_escapes_nogo10 :
    (∀ σ : Sym, σ ≠ .lmark → ∀ qL : Fin 3, b1WitnessT0_actL σ qL ≠ ⟨1, by decide⟩) ∧
    (∀ r ∈ B_rules, r ∈ b1WitnessT0_R1) ∧
    (evalStateL b1WitnessT0_actL [.t] ⟨0, by decide⟩ = ⟨0, by decide⟩ ∧
     evalStateR b1WitnessT0_actR [.t] ⟨0, by decide⟩ = ⟨0, by decide⟩) ∧
    (evalStateL b1WitnessT0_actL [.f, .f, .t, .t] ⟨0, by decide⟩ = ⟨0, by decide⟩ ∧
     evalStateR b1WitnessT0_actR [.f, .f, .t, .t] ⟨0, by decide⟩ = ⟨0, by decide⟩) ∧
    (checkNatRuleWeak b1WitnessT0_matCert
      { lhs := [], rhs := labelStr2 b1WitnessT0_actL b1WitnessT0_actR ⟨0, by decide⟩ ⟨0, by decide⟩ [.t] } = false) ∧
    (checkNatRuleWeak b1WitnessT0_matCert
      { lhs := labelStr2 b1WitnessT0_actL b1WitnessT0_actR ⟨0, by decide⟩ ⟨0, by decide⟩ [.lmark]
      , rhs := labelStr2 b1WitnessT0_actL b1WitnessT0_actR ⟨0, by decide⟩ ⟨0, by decide⟩ [.lmark, .t] } = false) ∧
    (checkNatRuleWeak b1WitnessT0_matCert
      { lhs := [], rhs := labelStr2 b1WitnessT0_actL b1WitnessT0_actR ⟨0, by decide⟩ ⟨0, by decide⟩ [.f, .f, .t, .t] } = false) ∧
    (checkNatRuleWeak b1WitnessT0_matCert
      { lhs := labelStr2 b1WitnessT0_actL b1WitnessT0_actR ⟨0, by decide⟩ ⟨0, by decide⟩ [.lmark]
      , rhs := labelStr2 b1WitnessT0_actL b1WitnessT0_actR ⟨0, by decide⟩ ⟨0, by decide⟩ [.lmark, .f, .f, .t, .t] } = false) ∧
    (∀ k ≤ 8, k ≤ evalTwoSidedNat b1WitnessT0_cert (s15CertApproxNeg1 k)) := by
  refine ⟨fun σ hne qL => ?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  · cases σ with
    | lmark => exact False.elim (hne rfl)
    | f =>
      rcases (by omega : qL.val = 0 ∨ qL.val = 1 ∨ qL.val = 2) with h | h | h <;>
        simp [b1WitnessT0_actL, h, Fin.ext_iff]
    | t | d0 | d1 | d2 | rmark => simp [b1WitnessT0_actL, Fin.ext_iff]
  · intro k hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ### 4b. Class B2 Witnesses (`LexBoundaryCert` on `X_rules`/`F_rules` & `LexBoundaryAZCert` on `S_without_3`) -/

def b2Witness_cert1 : NatRuleCert Sym where
  dim := 1
  interp
    | .f | .t => ([[1]], [1])
    | .d0 | .d1 | .d2 => ([[1]], [3])
    | .lmark | .rmark => ([[1]], [0])

def b2Witness_cert2 : NatRuleCert Sym where
  dim := 1
  interp
    | .f | .t => ([[2]], [0])
    | .d0 | .d1 | .d2 => ([[1]], [1])
    | .lmark => ([[1]], [0])
    | .rmark => ([[1]], [2])

def b2Witness_R1_t1 : SRS Sym := B_rules

def b2Witness_R1_t2 : SRS Sym := A_rules

def b2Witness_R2 : SRS Sym := []

theorem b2Witness_check :
    checkLexBoundaryRel b2Witness_cert1 b2Witness_cert2 allSyms
      b2Witness_R1_t1 b2Witness_R1_t2 b2Witness_R2 = true := by
  decide

/-- `cert2` strictly increases on `B_rules` (violating `checkNatRuleWeak` on every `B_rule`)
    while `cert1` strictly drops on `R1_t1 = B_rules`, escaping `No-Go #10`. -/
theorem b2Witness_escapes_nogo10 :
    (∀ r ∈ B_rules, checkNatRuleWeak b2Witness_cert2 r = false) ∧
    (∀ r ∈ b2Witness_R1_t1, checkNatRuleStrict b2Witness_cert1 r = true) :=
  ⟨by decide, by decide⟩

theorem b2Witness_sn_X : SN X_rules := by
  change SN (A_rules ++ B_rules)
  have hsnBA : SN (b2Witness_R1_t1 ++ b2Witness_R1_t2) :=
    lexBoundary_sn_sound b2Witness_cert1 b2Witness_cert2 allSyms
      b2Witness_R1_t1 b2Witness_R1_t2 allSyms_complete b2Witness_check
  exact sn_mono (by decide) hsnBA

theorem b2Witness_sn_F : SN F_rules :=
  sn_of_right_delim_relTopSN_1 (delim := Sym.rmark) DF_rules X_rules (by decide)
    relTopSN_DF_rev_over_X_rev b2Witness_sn_X

/-- `ArcticInt × ArcticInt` (`LexBoundaryAZCert`) witness certifying `S_without_3`. -/
def b2AZWitness_cert1 : ArcticIntCert Sym where
  dim := 2
  interp
    | .lmark => ([[some 0, some 2], [none, none]], [none, none])
    | .f => ([[some 0, none], [some (-1), none]], [none, none])
    | .t => ([[some 0, none], [some 0, none]], [none, none])
    | .d0 => ([[some 0, none], [some (-1), none]], [none, none])
    | .d1 => ([[some 0, none], [some (-1), none]], [none, none])
    | .d2 => ([[some 0, none], [some 0, none]], [none, none])
    | .rmark => ([[some 0, none], [none, none]], [none, none])

def b2AZWitness_cert2 : ArcticIntCert Sym where
  dim := 2
  interp
    | .f | .t => ([[some 1, some 0], [none, some 0]], [none, none])
    | .d0 | .d1 | .d2 => ([[some 0, none], [none, some 0]], [none, none])
    | .lmark => ([[some 0, none], [none, some 0]], [none, none])
    | .rmark => ([[some 0, some 1], [none, none]], [none, none])

def b2AZWitness_R1_t1 : SRS Sym :=
  [ { lhs := [.lmark, .d2], rhs := [.lmark, .f, .t] } ]

def b2AZWitness_R1_t2 : SRS Sym := DS_rules

def b2AZWitness_R2 : SRS Sym :=
  A_rules.filter (fun r => !decide (r = { lhs := [.f, .d0], rhs := [.d0, .f] }))

theorem b2AZWitness_check :
    checkLexBoundaryAZRel b2AZWitness_cert1 b2AZWitness_cert2 allSyms
      b2AZWitness_R1_t1 b2AZWitness_R1_t2 b2AZWitness_R2 = true := by
  decide

theorem b2AZWitness_escapes_nogo10 :
    (∀ r ∈ B_rules, checkArcticIntRuleWeak b2AZWitness_cert2 r = false) ∧
    (∀ r ∈ b2AZWitness_R1_t1, checkArcticIntRuleStrict b2AZWitness_cert1 r = true) :=
  ⟨by decide, by decide⟩

theorem b2AZWitness_sn_S_without_3 : SN S_without_3_rules := by
  have hrel : RelSN (b2AZWitness_R1_t1 ++ b2AZWitness_R1_t2) b2AZWitness_R2 :=
    lexBoundaryAZ_relSN_sound b2AZWitness_cert1 b2AZWitness_cert2 allSyms
      b2AZWitness_R1_t1 b2AZWitness_R1_t2 b2AZWitness_R2 allSyms_complete b2AZWitness_check
  have hsn2 : SN b2AZWitness_R2 := sn_mono (by decide) sn_A_rules_b1
  have hsn_sub : SN (b2AZWitness_R1_t1 ++ b2AZWitness_R1_t2 ++ b2AZWitness_R2) :=
    relSN_rule_removal hrel (by decide) hsn2
  have hterm_sub : TerminatesOn (b2AZWitness_R1_t1 ++ b2AZWitness_R1_t2 ++ b2AZWitness_R2)
      (SingleLeftDelim .lmark) :=
    terminatesOn_of_sn hsn_sub
  have hterm1 : TerminatesOn (s13_S_without_3_RelB_T_1 ++
      (b2AZWitness_R1_t1 ++ b2AZWitness_R1_t2 ++ b2AZWitness_R2)) (SingleLeftDelim .lmark) :=
    terminatesOn_left_delim_step s13_S_without_3_RelB_rules s13_S_without_3_RelB_weak
      s13_S_without_3_RelB_T_1 (b2AZWitness_R1_t1 ++ b2AZWitness_R1_t2 ++ b2AZWitness_R2)
      (by decide) (by decide) (by decide)
      (relTopSN_mono (by decide) (by decide) s13_S_without_3_RelB_step_1_rel) hterm_sub
  have hterm0 : TerminatesOn (s13_S_without_3_RelB_T_0 ++
      (s13_S_without_3_RelB_T_1 ++ (b2AZWitness_R1_t1 ++ b2AZWitness_R1_t2 ++ b2AZWitness_R2)))
      (SingleLeftDelim .lmark) :=
    terminatesOn_left_delim_step s13_S_without_3_RelB_rules s13_S_without_3_RelB_weak
      s13_S_without_3_RelB_T_0
      (s13_S_without_3_RelB_T_1 ++ (b2AZWitness_R1_t1 ++ b2AZWitness_R1_t2 ++ b2AZWitness_R2))
      (by decide) (by decide) (by decide)
      (relTopSN_mono (by decide) (by decide) s13_S_without_3_RelB_step_0_rel) hterm1
  have hsn_DA : SN s13_S_without_3_RelB_weak := sn_mono (by decide) hsn_sub
  have hsn_full : SN (s13_S_without_3_RelB_rules ++ s13_S_without_3_RelB_weak) :=
    sn_of_left_delim_check (delim := Sym.lmark) s13_S_without_3_RelB_rules s13_S_without_3_RelB_weak
      (by decide) (terminatesOn_mono (by decide) hterm0) hsn_DA
  exact sn_mono (by decide) hsn_full

/-! ### 4c. Class B3 Witness (`BoundaryVectorNatCert` on `X_rules` & `F_rules`, `No-Go #10` Escape) -/

def b3Witness_cert : BoundaryVectorNatCert Sym where
  dim := 2
  uLmark := [1, 2]
  cLmark := 0
  xRight := [0, 0]
  interp
    | .f | .t => ([[1, 0], [0, 1]], [1, 0])
    | .d0 | .d1 | .d2 => ([[1, 2], [0, 0]], [1, 2])
    | .lmark => ([[1, 0], [0, 1]], [0, 0])
    | .rmark => ([[1, 0], [0, 0]], [0, 0])

theorem b3Witness_check :
    checkBoundaryVecRel b3Witness_cert .lmark allSyms B_rules A_rules = true := by
  decide

/-- B3 escapes `No-Go #10` and `shiftInvariantBlock_bounded`:
    - `checkBoundaryVecRel` passes on `(B_rules, A_rules)` with `B_rules` strict;
    - full matrix dominance `M_{◁ post} ≤ M_{◁ pre}` FAILS on EVERY rule of `B_rules`;
    - `Φ(approxNeg1 k) ≥ k` for all `k = 0..8` (in fact `= k` for all `k`). -/
theorem b3Witness_escapes_nogo10 :
    checkBoundaryVecRel b3Witness_cert .lmark allSyms B_rules A_rules = true ∧
    (∀ r ∈ B_rules, checkNatRuleWeak b3Witness_cert.toNatRuleCert r = false) ∧
    (∀ k ≤ 8, k ≤ evalBoundaryVec b3Witness_cert (s15CertApproxNeg1 k)) := by
  refine ⟨b3Witness_check, by decide, ?_⟩
  intro k hk
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem b3Witness_sn_X : SN X_rules := by
  change SN (A_rules ++ B_rules)
  have hsnBA : SN (B_rules ++ A_rules) :=
    boundaryVec_sn_sound b3Witness_cert .lmark allSyms B_rules A_rules
      allSyms_complete (by decide) b3Witness_check sn_A_rules_b1
  exact sn_mono (by decide) hsnBA

/-- Nontrivial Stage 12/13 system (`F_rules`, Farkas' 14-rule system) certified via
    Class B3 (`b3Witness_sn_X`) + `relTopSN_DF_rev_over_X_rev`. -/
theorem b3Witness_sn_F : SN F_rules :=
  sn_of_right_delim_relTopSN_1 (delim := Sym.rmark) DF_rules X_rules (by decide)
    relTopSN_DF_rev_over_X_rev b3Witness_sn_X

end CollatzResearch
