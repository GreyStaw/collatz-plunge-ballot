import CollatzResearch.SRSCore

namespace CollatzResearch

/-!
# Matrix Interpretations and Semantic Labelling

Pure-`Init` Lean 4 implementation of:
1. Natural matrix interpretations (`NatRuleCert`, `RelSN`, `RelTopSN`, `SN`).
2. Arctic natural matrix interpretations (`AN := Option Nat`, `ArcticRuleCert`).
3. Arctic integer matrix interpretations (`AZ := Option Int`, `ArcticIntCert`, `RelTopSN`).
4. Semantic labelling (`SemanticModel`, `labelSRS`, `checkSemanticModel`).

All vectors/matrices are represented as `List`s so that kernel `decide`
reduces certificates without dependent-type overhead.
-/

/-! ## 1. Well-Founded Descent Helper -/

private theorem mon_le_of_step {φ : Nat → Nat} (hle : ∀ i, φ (i + 1) ≤ φ i) :
    ∀ a b, a ≤ b → φ b ≤ φ a := by
  intro a b hab
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans (hle (a + k)) ih

private theorem no_inf_dec_aux (φ : Nat → Nat) (hle : ∀ i, φ (i + 1) ≤ φ i)
    (hlt : ∀ k, ∃ i, k ≤ i ∧ φ (i + 1) < φ i) :
    ∀ m i, φ i = m → False := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro i hi
    obtain ⟨j, hij, hltj⟩ := hlt i
    have hjle : φ j ≤ φ i := mon_le_of_step hle i j hij
    have hm' : φ (j + 1) < m := by
      rw [← hi]
      exact Nat.lt_of_lt_of_le hltj hjle
    exact ih (φ (j + 1)) hm' (j + 1) rfl

theorem no_inf_dec_nat (φ : Nat → Nat) (hle : ∀ i, φ (i + 1) ≤ φ i)
    (hlt : ∀ k, ∃ i, k ≤ i ∧ φ (i + 1) < φ i) : False :=
  no_inf_dec_aux φ hle hlt (φ 0) 0 rfl

/-! ## 2. Natural Matrix Interpretations -/

def vecAdd : List Nat → List Nat → List Nat
  | a :: as, b :: bs => (a + b) :: vecAdd as bs
  | _, _ => []

def scaleVec (c : Nat) (v : List Nat) : List Nat :=
  v.map (c * ·)

def dotProd : List Nat → List Nat → Nat
  | a :: as, b :: bs => a * b + dotProd as bs
  | _, _ => 0

def zeroVec (d : Nat) : List Nat :=
  List.replicate d 0

def idMat : Nat → List (List Nat)
  | 0 => []
  | d + 1 => (1 :: zeroVec d) :: (idMat d).map (0 :: ·)

def matVecMul (M : List (List Nat)) (v : List Nat) : List Nat :=
  M.map (fun row => dotProd row v)

def rowMatMul (d : Nat) : List Nat → List (List Nat) → List Nat
  | c :: cs, row :: rows => vecAdd (scaleVec c row) (rowMatMul d cs rows)
  | _, _ => zeroVec d

def matMul (d : Nat) (A B : List (List Nat)) : List (List Nat) :=
  A.map (fun row => rowMatMul d row B)

def natVecLe : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => decide (a ≤ b) && natVecLe as bs
  | _, _ => false

def natMatLe : List (List Nat) → List (List Nat) → Bool
  | [], [] => true
  | r1 :: rs1, r2 :: rs2 => natVecLe r1 r2 && natMatLe rs1 rs2
  | _, _ => false

def natVecStrictGt : List Nat → List Nat → Bool
  | a :: as, b :: bs => decide (b < a) && natVecLe bs as
  | _, _ => false

structure NatRuleCert (Sym : Type) where
  dim : Nat
  interp : Sym → List (List Nat) × List Nat

def checkShapeNat (d : Nat) (M : List (List Nat)) (v : List Nat) : Bool :=
  M.length == d && M.all (fun row => row.length == d) && v.length == d

def natTopLeftGeOne : List (List Nat) → Bool
  | (x :: _) :: _ => decide (1 ≤ x)
  | _ => false

def natExtendedMonotone {Sym : Type} (cert : NatRuleCert Sym) (syms : List Sym) : Bool :=
  decide (1 ≤ cert.dim) &&
    syms.all (fun σ =>
      let (m, v) := cert.interp σ
      checkShapeNat cert.dim m v && natTopLeftGeOne m)

def natWeaklyMonotone {Sym : Type} (cert : NatRuleCert Sym) (syms : List Sym) : Bool :=
  decide (1 ≤ cert.dim) &&
    syms.all (fun σ =>
      let (m, v) := cert.interp σ
      checkShapeNat cert.dim m v)

def composeNatAffine (d : Nat)
    (a1 a2 : List (List Nat) × List Nat) : List (List Nat) × List Nat :=
  (matMul d a1.1 a2.1, vecAdd (matVecMul a1.1 a2.2) a1.2)

def evalNatAffine {Sym : Type} (cert : NatRuleCert Sym) :
    List Sym → List (List Nat) × List Nat
  | [] => (idMat cert.dim, zeroVec cert.dim)
  | [σ] => cert.interp σ
  | σ :: rest => composeNatAffine cert.dim (cert.interp σ) (evalNatAffine cert rest)

def applyNatAffine (a : List (List Nat) × List Nat) (x : List Nat) : List Nat :=
  vecAdd (matVecMul a.1 x) a.2

def evalNatStr {Sym : Type} (cert : NatRuleCert Sym) (s : List Sym) (x : List Nat) : List Nat :=
  s.foldr (fun σ acc => applyNatAffine (cert.interp σ) acc) x

def checkNatRuleStrict {Sym : Type} (cert : NatRuleCert Sym) (r : Rule Sym) : Bool :=
  let (ml, vl) := evalNatAffine cert r.lhs
  let (mr, vr) := evalNatAffine cert r.rhs
  natMatLe mr ml && natVecStrictGt vl vr

def checkNatRuleWeak {Sym : Type} (cert : NatRuleCert Sym) (r : Rule Sym) : Bool :=
  let (ml, vl) := evalNatAffine cert r.lhs
  let (mr, vr) := evalNatAffine cert r.rhs
  natMatLe mr ml && natVecLe vr vl

def checkNatRel {Sym : Type} (cert : NatRuleCert Sym) (syms : List Sym)
    (R1 R2 : SRS Sym) : Bool :=
  natExtendedMonotone cert syms &&
    R1.all (checkNatRuleStrict cert) &&
    R2.all (checkNatRuleWeak cert)

def checkNatRelTop {Sym : Type} (cert : NatRuleCert Sym) (syms : List Sym)
    (R1 R2 : SRS Sym) : Bool :=
  natWeaklyMonotone cert syms &&
    R1.all (checkNatRuleStrict cert) &&
    R2.all (checkNatRuleWeak cert)

def checkNatFull {Sym : Type} (cert : NatRuleCert Sym) (syms : List Sym)
    (R : SRS Sym) : Bool :=
  checkNatRel cert syms R []

/-! ### Natural Matrix Lemmas & Soundness -/

private def ShapeNat (d : Nat) (M : List (List Nat)) (v : List Nat) : Prop :=
  M.length = d ∧ (∀ r ∈ M, r.length = d) ∧ v.length = d

private theorem shapeNat_of_check {d : Nat} {M : List (List Nat)} {v : List Nat}
    (h : checkShapeNat d M v = true) : ShapeNat d M v := by
  unfold checkShapeNat at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1.1, fun r hr => h.1.2 r hr, h.2⟩

private theorem vecAdd_length {u v : List Nat} {d : Nat}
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

private theorem scaleVec_length (c : Nat) {v : List Nat} : (scaleVec c v).length = v.length := by
  simp [scaleVec]

private theorem zeroVec_length (d : Nat) : (zeroVec d).length = d := by
  simp [zeroVec]

private theorem zeroVec_succ (d : Nat) : zeroVec (d + 1) = 0 :: zeroVec d := rfl

private theorem rowMatMul_length (d : Nat) (r : List Nat) (B : List (List Nat))
    (hB : ∀ row ∈ B, row.length = d) : (rowMatMul d r B).length = d := by
  induction r generalizing B with
  | nil => simp [rowMatMul, zeroVec_length]
  | cons c cs ih =>
    cases B with
    | nil => simp [rowMatMul, zeroVec_length]
    | cons row rows =>
      simp only [rowMatMul]
      apply vecAdd_length
      · rw [scaleVec_length]; exact hB row (by simp)
      · exact ih rows (fun r' hr' => hB r' (by simp [hr']))

private theorem matVecMul_length (M : List (List Nat)) (v : List Nat) :
    (matVecMul M v).length = M.length := by
  simp [matVecMul]

private theorem shapeNat_idMat (d : Nat) : ShapeNat d (idMat d) (zeroVec d) := by
  refine ⟨?_, ?_, zeroVec_length d⟩
  · induction d with
    | zero => simp [idMat]
    | succ d ih => simp [idMat, ih]
  · induction d with
    | zero => simp [idMat]
    | succ d ih =>
      intro r hr
      simp only [idMat, List.mem_cons, List.mem_map] at hr
      rcases hr with rfl | ⟨r', hr', rfl⟩
      · simp [zeroVec_length]
      · simp [ih r' hr']

private theorem shapeNat_compose {d : Nat} {M1 M2 : List (List Nat)} {v1 v2 : List Nat}
    (h1 : ShapeNat d M1 v1) (h2 : ShapeNat d M2 v2) :
    ShapeNat d (composeNatAffine d (M1, v1) (M2, v2)).1
               (composeNatAffine d (M1, v1) (M2, v2)).2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [composeNatAffine, matMul, h1.1]
  · intro r hr
    simp only [composeNatAffine, matMul, List.mem_map] at hr
    rcases hr with ⟨row, _, rfl⟩
    exact rowMatMul_length d row M2 h2.2.1
  · simp only [composeNatAffine]
    apply vecAdd_length
    · rw [matVecMul_length]; exact h1.1
    · exact h1.2.2

private theorem shapeNat_evalNatAffine {Sym : Type} (cert : NatRuleCert Sym)
    (hall : ∀ σ : Sym, ShapeNat cert.dim (cert.interp σ).1 (cert.interp σ).2)
    (s : List Sym) :
    ShapeNat cert.dim (evalNatAffine cert s).1 (evalNatAffine cert s).2 := by
  match s with
  | [] => exact shapeNat_idMat cert.dim
  | [σ] => exact hall σ
  | σ :: τ :: rest =>
    exact shapeNat_compose (hall σ) (shapeNat_evalNatAffine cert hall (τ :: rest))

private theorem dotProd_zeroVec (d : Nat) (x : List Nat) : dotProd (zeroVec d) x = 0 := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    cases x with
    | nil => rfl
    | cons a as =>
      rw [zeroVec_succ, dotProd, ih as]
      simp

private theorem vecAdd_zeroVec_right (u : List Nat) : vecAdd u (zeroVec u.length) = u := by
  induction u with
  | nil => rfl
  | cons a as ih =>
    change vecAdd (a :: as) (zeroVec (as.length + 1)) = a :: as
    rw [zeroVec_succ, vecAdd, ih]
    simp

private theorem dotProd_vecAdd_left {u w x : List Nat} (huw : u.length = w.length) :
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

private theorem dotProd_vecAdd_right {r u w : List Nat} (huw : u.length = w.length) :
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

private theorem dotProd_scaleVec (c : Nat) (r x : List Nat) :
    dotProd (scaleVec c r) x = c * dotProd r x := by
  induction r generalizing x with
  | nil => simp [scaleVec, dotProd]
  | cons a as ih =>
    cases x with
    | nil => simp [scaleVec, dotProd]
    | cons b bs =>
      simp only [scaleVec, List.map_cons, dotProd]
      rw [← scaleVec, ih bs, Nat.mul_add, Nat.mul_assoc]

private theorem vecAdd_assoc (u v w : List Nat) :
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

private theorem matVecMul_idMat (d : Nat) (x : List Nat) (hx : x.length = d) :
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
      · simp [dotProd, dotProd_zeroVec]
      · have : (List.map (fun x => dotProd (0 :: x) (a :: as)) (idMat d)) =
            matVecMul (idMat d) as := by
          simp [matVecMul, dotProd]
        rw [this]
        exact ih as hx'

private theorem matVecMul_vecAdd {M : List (List Nat)} {u w : List Nat}
    (huw : u.length = w.length) :
    matVecMul M (vecAdd u w) = vecAdd (matVecMul M u) (matVecMul M w) := by
  induction M with
  | nil => simp [matVecMul, vecAdd]
  | cons row rows ih =>
    change dotProd row (vecAdd u w) :: matVecMul rows (vecAdd u w) =
      (dotProd row u + dotProd row w) :: vecAdd (matVecMul rows u) (matVecMul rows w)
    rw [dotProd_vecAdd_right huw, ih]

private theorem dotProd_rowMatMul (d : Nat) (r : List Nat) (B : List (List Nat))
    (x : List Nat) (hB : ∀ row ∈ B, row.length = d) :
    dotProd (rowMatMul d r B) x = dotProd r (matVecMul B x) := by
  induction r generalizing B with
  | nil => simp [rowMatMul, dotProd_zeroVec, dotProd]
  | cons c cs ih =>
    cases B with
    | nil => simp [rowMatMul, dotProd_zeroVec, matVecMul, dotProd]
    | cons row rows =>
      simp only [rowMatMul, matVecMul, List.map_cons, dotProd]
      have hlen : (scaleVec c row).length = (rowMatMul d cs rows).length := by
        rw [scaleVec_length, hB row (by simp), rowMatMul_length d cs rows (fun r' hr' => hB r' (by simp [hr']))]
      rw [dotProd_vecAdd_left hlen, dotProd_scaleVec, ih rows (fun r' hr' => hB r' (by simp [hr']))]
      rfl

private theorem matVecMul_matMul (d : Nat) (A B : List (List Nat)) (x : List Nat)
    (hB : ∀ row ∈ B, row.length = d) :
    matVecMul (matMul d A B) x = matVecMul A (matVecMul B x) := by
  induction A with
  | nil => simp [matMul, matVecMul]
  | cons row rows ih =>
    change dotProd (rowMatMul d row B) x :: matVecMul (matMul d rows B) x =
      dotProd row (matVecMul B x) :: matVecMul rows (matVecMul B x)
    rw [dotProd_rowMatMul d row B x hB, ih]

private theorem applyNatAffine_compose {d : Nat} {M1 M2 : List (List Nat)} {v1 v2 x : List Nat}
    (h2 : ShapeNat d M2 v2) :
    applyNatAffine (composeNatAffine d (M1, v1) (M2, v2)) x =
      applyNatAffine (M1, v1) (applyNatAffine (M2, v2) x) := by
  simp only [applyNatAffine, composeNatAffine]
  rw [matVecMul_matMul d M1 M2 x h2.2.1]
  have hlen : (matVecMul M2 x).length = v2.length := by
    rw [matVecMul_length, h2.1, h2.2.2]
  rw [matVecMul_vecAdd hlen, vecAdd_assoc]

private theorem evalNatStr_length {Sym : Type} (cert : NatRuleCert Sym)
    (hall : ∀ σ : Sym, ShapeNat cert.dim (cert.interp σ).1 (cert.interp σ).2)
    (s : List Sym) {x : List Nat} (hx : x.length = cert.dim) :
    (evalNatStr cert s x).length = cert.dim := by
  induction s with
  | nil => simpa [evalNatStr] using hx
  | cons σ rest _ =>
    simp only [evalNatStr, List.foldr_cons]
    apply vecAdd_length
    · rw [matVecMul_length]; exact (hall σ).1
    · exact (hall σ).2.2

private theorem applyNatAffine_evalNatAffine {Sym : Type} (cert : NatRuleCert Sym)
    (hall : ∀ σ : Sym, ShapeNat cert.dim (cert.interp σ).1 (cert.interp σ).2)
    (s : List Sym) {x : List Nat} (hx : x.length = cert.dim) :
    applyNatAffine (evalNatAffine cert s) x = evalNatStr cert s x := by
  match s with
  | [] =>
    simp only [evalNatAffine, applyNatAffine, evalNatStr, List.foldr_nil]
    rw [matVecMul_idMat cert.dim x hx, ← hx, vecAdd_zeroVec_right]
  | [σ] => rfl
  | σ :: τ :: rest =>
    have h2 : ShapeNat cert.dim (evalNatAffine cert (τ :: rest)).1
        (evalNatAffine cert (τ :: rest)).2 :=
      shapeNat_evalNatAffine cert hall (τ :: rest)
    have ih := applyNatAffine_evalNatAffine cert hall (τ :: rest) hx
    simp only [evalNatAffine]
    rw [applyNatAffine_compose h2, ih]
    rfl

private theorem evalNatStr_append {Sym : Type} (cert : NatRuleCert Sym)
    (p q : List Sym) (x : List Nat) :
    evalNatStr cert (p ++ q) x = evalNatStr cert p (evalNatStr cert q x) := by
  simp [evalNatStr, List.foldr_append]

private theorem natVecLe_refl (u : List Nat) : natVecLe u u = true := by
  induction u with
  | nil => rfl
  | cons a as ih => simp [natVecLe, ih]

private theorem dotProd_mono_left {r1 r2 : List Nat} (x : List Nat)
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

private theorem dotProd_mono_right {r u v : List Nat} (h : natVecLe u v = true) :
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

private theorem natVecLe_vecAdd {u1 u2 v1 v2 : List Nat}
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

private theorem natVecLe_matVecMul_left {M1 M2 : List (List Nat)} {x : List Nat}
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
      exact ⟨dotProd_mono_left x hM.1, ih hM.2⟩

private theorem natVecLe_matVecMul_right {M : List (List Nat)} {u v : List Nat}
    (huv : natVecLe u v = true) :
    natVecLe (matVecMul M u) (matVecMul M v) = true := by
  induction M with
  | nil => simp [matVecMul, natVecLe]
  | cons row rows ih =>
    simp only [matVecMul, List.map_cons, natVecLe, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨dotProd_mono_right huv, ih⟩

private theorem natVecLe_of_strictGt {u v : List Nat} (h : natVecStrictGt u v = true) :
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

private theorem natMatLe_length {M1 M2 : List (List Nat)} (h : natMatLe M1 M2 = true) :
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

private theorem natVecStrictGt_add_left {u1 u2 v1 v2 : List Nat}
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
          exact ⟨Nat.add_lt_add_of_le_of_lt hu.1 hv.1, natVecLe_vecAdd hu.2 hv.2⟩

private theorem natVecStrictGt_add_right {u1 u2 v1 v2 : List Nat}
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
          exact ⟨Nat.add_lt_add_of_lt_of_le hu.1 hv.1, natVecLe_vecAdd hu.2 hv.2⟩

private theorem natVecStrictGt_matVecMul {M : List (List Nat)} {u v : List Nat}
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
            have htail : dotProd m0s vs ≤ dotProd m0s us := dotProd_mono_right huv.2
            omega
          · exact natVecLe_matVecMul_right (natVecLe_of_strictGt (by
              simp [natVecStrictGt, huv.1, huv.2]))

private theorem evalNatStr_mono_weak {Sym : Type} (cert : NatRuleCert Sym)
    (p : List Sym) {u v : List Nat} (huv : natVecLe u v = true) :
    natVecLe (evalNatStr cert p u) (evalNatStr cert p v) = true := by
  induction p with
  | nil => exact huv
  | cons σ rest ih =>
    simp only [evalNatStr, List.foldr_cons]
    exact natVecLe_vecAdd (natVecLe_matVecMul_right ih) (natVecLe_refl _)

private theorem evalNatStr_mono_strict {Sym : Type} (cert : NatRuleCert Sym)
    (hall : ∀ σ : Sym, ShapeNat cert.dim (cert.interp σ).1 (cert.interp σ).2)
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
    exact natVecStrictGt_add_right hvne (natVecStrictGt_matVecMul (hmono σ) ih) (natVecLe_refl _)

private theorem evalNatStr_rule_weak {Sym : Type} (cert : NatRuleCert Sym)
    (hall : ∀ σ : Sym, ShapeNat cert.dim (cert.interp σ).1 (cert.interp σ).2)
    {r : Rule Sym} (hr : checkNatRuleWeak cert r = true)
    {x : List Nat} (hx : x.length = cert.dim) :
    natVecLe (evalNatStr cert r.rhs x) (evalNatStr cert r.lhs x) = true := by
  unfold checkNatRuleWeak at hr
  simp only [Bool.and_eq_true] at hr
  rw [← applyNatAffine_evalNatAffine cert hall r.rhs hx,
      ← applyNatAffine_evalNatAffine cert hall r.lhs hx]
  exact natVecLe_vecAdd (natVecLe_matVecMul_left hr.1) hr.2

private theorem evalNatStr_rule_strict {Sym : Type} (cert : NatRuleCert Sym)
    (hall : ∀ σ : Sym, ShapeNat cert.dim (cert.interp σ).1 (cert.interp σ).2)
    {r : Rule Sym} (hr : checkNatRuleStrict cert r = true)
    {x : List Nat} (hx : x.length = cert.dim) :
    natVecStrictGt (evalNatStr cert r.lhs x) (evalNatStr cert r.rhs x) = true := by
  unfold checkNatRuleStrict at hr
  simp only [Bool.and_eq_true] at hr
  rw [← applyNatAffine_evalNatAffine cert hall r.lhs hx,
      ← applyNatAffine_evalNatAffine cert hall r.rhs hx]
  have hmr_ne : matVecMul (evalNatAffine cert r.rhs).1 x ≠ [] := by
    have hml_len := (shapeNat_evalNatAffine cert hall r.lhs).1
    have hvl_len := (shapeNat_evalNatAffine cert hall r.lhs).2.2
    have hml_mr := natMatLe_length hr.1
    have hvl_ne : (evalNatAffine cert r.lhs).2 ≠ [] := by
      cases hv_eq : (evalNatAffine cert r.lhs).2 with
      | nil => have hgt := hr.2; rw [hv_eq] at hgt; simp [natVecStrictGt] at hgt
      | cons _ _ => simp
    intro hnil
    have hmr_len : (evalNatAffine cert r.rhs).1.length = 0 := by
      have := congrArg List.length hnil
      simpa [matVecMul_length] using this
    rw [hml_mr, hml_len, ← hvl_len] at hmr_len
    exact hvl_ne (List.length_eq_zero.mp hmr_len)
  exact natVecStrictGt_add_left hmr_ne (natVecLe_matVecMul_left hr.1) hr.2

private theorem natVecLe_head_le {u v : List Nat} (h : natVecLe u v = true) :
    u.head! ≤ v.head! := by
  cases u with
  | nil => cases v <;> simp [natVecLe] at h ⊢
  | cons a _ =>
    cases v with
    | nil => simp [natVecLe] at h
    | cons b _ =>
      simp only [natVecLe, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1

private theorem natVecStrictGt_head_lt {u v : List Nat} (h : natVecStrictGt u v = true) :
    v.head! < u.head! := by
  cases u with
  | nil => simp [natVecStrictGt] at h
  | cons a _ =>
    cases v with
    | nil => simp [natVecStrictGt] at h
    | cons b _ =>
      simp only [natVecStrictGt, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1

theorem natural_matrix_rel_sound {Sym : Type} (cert : NatRuleCert Sym) (syms : List Sym)
    (R1 R2 : SRS Sym) (h_all : ∀ σ : Sym, σ ∈ syms)
    (h : checkNatRel cert syms R1 R2 = true) : RelSN R1 R2 := by
  unfold checkNatRel natExtendedMonotone at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨_, hsyms⟩, hR1⟩, hR2⟩ := h
  have hshape : ∀ σ : Sym, ShapeNat cert.dim (cert.interp σ).1 (cert.interp σ).2 := by
    intro σ
    exact shapeNat_of_check ((hsyms σ (h_all σ)).1)
  have htl : ∀ σ : Sym, natTopLeftGeOne (cert.interp σ).1 = true := by
    intro σ
    exact (hsyms σ (h_all σ)).2
  intro f hstep hinf
  let x0 := zeroVec cert.dim
  have hx0 : x0.length = cert.dim := zeroVec_length cert.dim
  let φ : Nat → Nat := fun i => (evalNatStr cert (f i) x0).head!
  apply no_inf_dec_nat φ
  · intro i
    rcases hstep i with h1 | h2
    · rcases step_iff.mp h1 with ⟨p, q, r, hr, hfi, hfi1⟩
      have hy : (evalNatStr cert q x0).length = cert.dim := evalNatStr_length cert hshape q hx0
      have hgt := evalNatStr_rule_strict cert hshape (hR1 r hr) hy
      have hgt' := evalNatStr_mono_strict cert hshape htl p hgt
      change (evalNatStr cert (f (i + 1)) x0).head! ≤ (evalNatStr cert (f i) x0).head!
      rw [hfi, hfi1]
      simp only [List.append_assoc, evalNatStr_append]
      exact Nat.le_of_lt (natVecStrictGt_head_lt hgt')
    · rcases step_iff.mp h2 with ⟨p, q, r, hr, hfi, hfi1⟩
      have hy : (evalNatStr cert q x0).length = cert.dim := evalNatStr_length cert hshape q hx0
      have hle := evalNatStr_rule_weak cert hshape (hR2 r hr) hy
      have hle' := evalNatStr_mono_weak cert p hle
      change (evalNatStr cert (f (i + 1)) x0).head! ≤ (evalNatStr cert (f i) x0).head!
      rw [hfi, hfi1]
      simp only [List.append_assoc, evalNatStr_append]
      exact natVecLe_head_le hle'
  · intro k
    obtain ⟨i, hki, h1⟩ := hinf k
    refine ⟨i, hki, ?_⟩
    rcases step_iff.mp h1 with ⟨p, q, r, hr, hfi, hfi1⟩
    have hy : (evalNatStr cert q x0).length = cert.dim := evalNatStr_length cert hshape q hx0
    have hgt := evalNatStr_rule_strict cert hshape (hR1 r hr) hy
    have hgt' := evalNatStr_mono_strict cert hshape htl p hgt
    change (evalNatStr cert (f (i + 1)) x0).head! < (evalNatStr cert (f i) x0).head!
    rw [hfi, hfi1]
    simp only [List.append_assoc, evalNatStr_append]
    exact natVecStrictGt_head_lt hgt'

theorem natural_matrix_rel_top_sound {Sym : Type} (cert : NatRuleCert Sym) (syms : List Sym)
    (R1 R2 : SRS Sym) (h_all : ∀ σ : Sym, σ ∈ syms)
    (h : checkNatRelTop cert syms R1 R2 = true) : RelTopSN R1 R2 := by
  unfold checkNatRelTop natWeaklyMonotone at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨_, hsyms⟩, hR1⟩, hR2⟩ := h
  have hshape : ∀ σ : Sym, ShapeNat cert.dim (cert.interp σ).1 (cert.interp σ).2 := by
    intro σ
    exact shapeNat_of_check (hsyms σ (h_all σ))
  intro f hstep hinf
  let x0 := zeroVec cert.dim
  have hx0 : x0.length = cert.dim := zeroVec_length cert.dim
  let φ : Nat → Nat := fun i => (evalNatStr cert (f i) x0).head!
  apply no_inf_dec_nat φ
  · intro i
    rcases hstep i with h1 | h2
    · rcases topStep_iff.mp h1 with ⟨q, r, hr, hfi, hfi1⟩
      have hy : (evalNatStr cert q x0).length = cert.dim := evalNatStr_length cert hshape q hx0
      have hgt := evalNatStr_rule_strict cert hshape (hR1 r hr) hy
      change (evalNatStr cert (f (i + 1)) x0).head! ≤ (evalNatStr cert (f i) x0).head!
      rw [hfi, hfi1, evalNatStr_append, evalNatStr_append]
      exact Nat.le_of_lt (natVecStrictGt_head_lt hgt)
    · rcases step_iff.mp h2 with ⟨p, q, r, hr, hfi, hfi1⟩
      have hy : (evalNatStr cert q x0).length = cert.dim := evalNatStr_length cert hshape q hx0
      have hle := evalNatStr_rule_weak cert hshape (hR2 r hr) hy
      have hle' := evalNatStr_mono_weak cert p hle
      change (evalNatStr cert (f (i + 1)) x0).head! ≤ (evalNatStr cert (f i) x0).head!
      rw [hfi, hfi1]
      simp only [List.append_assoc, evalNatStr_append]
      exact natVecLe_head_le hle'
  · intro k
    obtain ⟨i, hki, h1⟩ := hinf k
    refine ⟨i, hki, ?_⟩
    rcases topStep_iff.mp h1 with ⟨q, r, hr, hfi, hfi1⟩
    have hy : (evalNatStr cert q x0).length = cert.dim := evalNatStr_length cert hshape q hx0
    have hgt := evalNatStr_rule_strict cert hshape (hR1 r hr) hy
    change (evalNatStr cert (f (i + 1)) x0).head! < (evalNatStr cert (f i) x0).head!
    rw [hfi, hfi1, evalNatStr_append, evalNatStr_append]
    exact natVecStrictGt_head_lt hgt

theorem natural_matrix_sound {Sym : Type} (cert : NatRuleCert Sym) (syms : List Sym)
    (R : SRS Sym) (h_all : ∀ σ : Sym, σ ∈ syms)
    (h : checkNatFull cert syms R = true) : SN R := by
  have hrel : RelSN R [] := natural_matrix_rel_sound cert syms R [] h_all h
  intro s0 _ ⟨f, _, hstep⟩
  exact hrel f (fun i => Or.inl (hstep i)) (fun k => ⟨k, Nat.le_refl k, hstep k⟩)

/-! ## 3. Arctic Natural Matrix Interpretations (`AN := Option Nat`) -/

abbrev AN := Option Nat

def aAdd : AN → AN → AN
  | none, y => y
  | x, none => x
  | some a, some b => some (max a b)

def aMul : AN → AN → AN
  | some a, some b => some (a + b)
  | _, _ => none

def aLe : AN → AN → Bool
  | none, _ => true
  | some _, none => false
  | some a, some b => decide (a ≤ b)

def aGtGt : AN → AN → Bool
  | none, none => true
  | some _, none => true
  | none, some _ => false
  | some a, some b => decide (b < a)

def anRank : AN → Nat
  | none => 0
  | some n => n + 1

def aHeadRank : List AN → Nat
  | [] => 0
  | x :: _ => anRank x

def aVecAdd : List AN → List AN → List AN
  | a :: as, b :: bs => aAdd a b :: aVecAdd as bs
  | _, _ => []

def aScaleVec (c : AN) (v : List AN) : List AN :=
  v.map (aMul c)

def aDotProd : List AN → List AN → AN
  | a :: as, b :: bs => aAdd (aMul a b) (aDotProd as bs)
  | _, _ => none

def aZeroVec (d : Nat) : List AN :=
  List.replicate d none

def aIdMat : Nat → List (List AN)
  | 0 => []
  | d + 1 => (some 0 :: aZeroVec d) :: (aIdMat d).map (none :: ·)

def aMatVecMul (M : List (List AN)) (v : List AN) : List AN :=
  M.map (fun row => aDotProd row v)

def aRowMatMul (d : Nat) : List AN → List (List AN) → List AN
  | c :: cs, row :: rows => aVecAdd (aScaleVec c row) (aRowMatMul d cs rows)
  | _, _ => aZeroVec d

def aMatMul (d : Nat) (A B : List (List AN)) : List (List AN) :=
  A.map (fun row => aRowMatMul d row B)

def aVecLe : List AN → List AN → Bool
  | [], [] => true
  | a :: as, b :: bs => aLe a b && aVecLe as bs
  | _, _ => false

def aMatLe : List (List AN) → List (List AN) → Bool
  | [], [] => true
  | r1 :: rs1, r2 :: rs2 => aVecLe r1 r2 && aMatLe rs1 rs2
  | _, _ => false

def aVecGtGt : List AN → List AN → Bool
  | [], [] => true
  | a :: as, b :: bs => aGtGt a b && aVecGtGt as bs
  | _, _ => false

def aMatGtGt : List (List AN) → List (List AN) → Bool
  | [], [] => true
  | r1 :: rs1, r2 :: rs2 => aVecGtGt r1 r2 && aMatGtGt rs1 rs2
  | _, _ => false

structure ArcticRuleCert (Sym : Type) where
  dim : Nat
  interp : Sym → List (List AN) × List AN

def checkShapeArctic (d : Nat) (M : List (List AN)) (v : List AN) : Bool :=
  M.length == d && M.all (fun row => row.length == d) && v.length == d

def arcticTopLeftIsSome : List (List AN) → Bool
  | (x :: _) :: _ => x.isSome
  | _ => false

def arcticHeadIsSome : List AN → Bool
  | x :: _ => x.isSome
  | _ => false

def arcticExtendedMonotone {Sym : Type} (cert : ArcticRuleCert Sym) (syms : List Sym) : Bool :=
  decide (1 ≤ cert.dim) &&
    syms.all (fun σ =>
      let (m, v) := cert.interp σ
      checkShapeArctic cert.dim m v && v.all Option.isNone && arcticTopLeftIsSome m)

def arcticWeaklyMonotone {Sym : Type} (cert : ArcticRuleCert Sym) (syms : List Sym) : Bool :=
  decide (1 ≤ cert.dim) &&
    syms.all (fun σ =>
      let (m, v) := cert.interp σ
      checkShapeArctic cert.dim m v && (arcticTopLeftIsSome m || arcticHeadIsSome v))

def composeArcticAffine (d : Nat)
    (a1 a2 : List (List AN) × List AN) : List (List AN) × List AN :=
  (aMatMul d a1.1 a2.1, aVecAdd (aMatVecMul a1.1 a2.2) a1.2)

def evalArcticAffine {Sym : Type} (cert : ArcticRuleCert Sym) :
    List Sym → List (List AN) × List AN
  | [] => (aIdMat cert.dim, aZeroVec cert.dim)
  | [σ] => cert.interp σ
  | σ :: rest => composeArcticAffine cert.dim (cert.interp σ) (evalArcticAffine cert rest)

def applyArcticAffine (a : List (List AN) × List AN) (x : List AN) : List AN :=
  aVecAdd (aMatVecMul a.1 x) a.2

def evalArcticStr {Sym : Type} (cert : ArcticRuleCert Sym) (s : List Sym)
    (x : List AN) : List AN :=
  s.foldr (fun σ acc => applyArcticAffine (cert.interp σ) acc) x

def arcticStartVec (d : Nat) : List AN :=
  some 0 :: aZeroVec (d - 1)

def checkArcticRuleStrict {Sym : Type} (cert : ArcticRuleCert Sym) (r : Rule Sym) : Bool :=
  let (ml, vl) := evalArcticAffine cert r.lhs
  let (mr, vr) := evalArcticAffine cert r.rhs
  aMatGtGt ml mr && aVecGtGt vl vr

def checkArcticRuleWeak {Sym : Type} (cert : ArcticRuleCert Sym) (r : Rule Sym) : Bool :=
  let (ml, vl) := evalArcticAffine cert r.lhs
  let (mr, vr) := evalArcticAffine cert r.rhs
  aMatLe mr ml && aVecLe vr vl

def checkArcticRel {Sym : Type} (cert : ArcticRuleCert Sym) (syms : List Sym)
    (R1 R2 : SRS Sym) : Bool :=
  arcticExtendedMonotone cert syms &&
    R1.all (checkArcticRuleStrict cert) &&
    R2.all (checkArcticRuleWeak cert)

def checkArcticRelTop {Sym : Type} (cert : ArcticRuleCert Sym) (syms : List Sym)
    (R1 R2 : SRS Sym) : Bool :=
  arcticWeaklyMonotone cert syms &&
    R1.all (checkArcticRuleStrict cert) &&
    R2.all (checkArcticRuleWeak cert)

def checkArcticFull {Sym : Type} (cert : ArcticRuleCert Sym) (syms : List Sym)
    (R : SRS Sym) : Bool :=
  checkArcticRel cert syms R []

/-! ### Arctic Natural Matrix Lemmas & Soundness -/

private theorem aAdd_assoc (a b c : AN) : aAdd (aAdd a b) c = aAdd a (aAdd b c) := by
  cases a <;> cases b <;> cases c <;> simp [aAdd, Nat.max_assoc]

private theorem aAdd_comm (a b : AN) : aAdd a b = aAdd b a := by
  cases a <;> cases b <;> simp [aAdd, Nat.max_comm]

private theorem aMul_add_distrib_left (a b c : AN) :
    aMul a (aAdd b c) = aAdd (aMul a b) (aMul a c) := by
  cases a <;> cases b <;> cases c <;> simp [aMul, aAdd]
  omega

private theorem aMul_add_distrib_right (a b c : AN) :
    aMul (aAdd a b) c = aAdd (aMul a c) (aMul b c) := by
  cases a <;> cases b <;> cases c <;> simp [aMul, aAdd]
  omega

private theorem aMul_assoc (a b c : AN) : aMul (aMul a b) c = aMul a (aMul b c) := by
  cases a <;> cases b <;> cases c <;> simp [aMul, Nat.add_assoc]

private def ShapeArctic (d : Nat) (M : List (List AN)) (v : List AN) : Prop :=
  M.length = d ∧ (∀ r ∈ M, r.length = d) ∧ v.length = d

private theorem shapeArctic_of_check {d : Nat} {M : List (List AN)} {v : List AN}
    (h : checkShapeArctic d M v = true) : ShapeArctic d M v := by
  unfold checkShapeArctic at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1.1, fun r hr => h.1.2 r hr, h.2⟩

private theorem aVecAdd_length {u v : List AN} {d : Nat}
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

private theorem aZeroVec_length (d : Nat) : (aZeroVec d).length = d := by
  simp [aZeroVec]

private theorem aZeroVec_succ (d : Nat) : aZeroVec (d + 1) = none :: aZeroVec d := rfl

private theorem aStartVec_length {d : Nat} (hd : 1 ≤ d) : (arcticStartVec d).length = d := by
  simp only [arcticStartVec, List.length_cons, aZeroVec_length]
  omega

private theorem aRowMatMul_length (d : Nat) (r : List AN) (B : List (List AN))
    (hB : ∀ row ∈ B, row.length = d) : (aRowMatMul d r B).length = d := by
  induction r generalizing B with
  | nil => simp [aRowMatMul, aZeroVec_length]
  | cons c cs ih =>
    cases B with
    | nil => simp [aRowMatMul, aZeroVec_length]
    | cons row rows =>
      simp only [aRowMatMul]
      apply aVecAdd_length
      · simp [aScaleVec]; exact hB row (by simp)
      · exact ih rows (fun r' hr' => hB r' (by simp [hr']))

private theorem shapeArctic_idMat (d : Nat) : ShapeArctic d (aIdMat d) (aZeroVec d) := by
  refine ⟨?_, ?_, aZeroVec_length d⟩
  · induction d with
    | zero => simp [aIdMat]
    | succ d ih => simp [aIdMat, ih]
  · induction d with
    | zero => simp [aIdMat]
    | succ d ih =>
      intro r hr
      simp only [aIdMat, List.mem_cons, List.mem_map] at hr
      rcases hr with rfl | ⟨r', hr', rfl⟩
      · simp [aZeroVec_length]
      · simp [ih r' hr']

private theorem shapeArctic_compose {d : Nat} {M1 M2 : List (List AN)} {v1 v2 : List AN}
    (h1 : ShapeArctic d M1 v1) (h2 : ShapeArctic d M2 v2) :
    ShapeArctic d (composeArcticAffine d (M1, v1) (M2, v2)).1
                  (composeArcticAffine d (M1, v1) (M2, v2)).2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [composeArcticAffine, aMatMul, h1.1]
  · intro r hr
    simp only [composeArcticAffine, aMatMul, List.mem_map] at hr
    rcases hr with ⟨row, _, rfl⟩
    exact aRowMatMul_length d row M2 h2.2.1
  · simp only [composeArcticAffine]
    apply aVecAdd_length
    · simp [aMatVecMul]; exact h1.1
    · exact h1.2.2

private theorem shapeArctic_eval {Sym : Type} (cert : ArcticRuleCert Sym)
    (hall : ∀ σ : Sym, ShapeArctic cert.dim (cert.interp σ).1 (cert.interp σ).2)
    (s : List Sym) :
    ShapeArctic cert.dim (evalArcticAffine cert s).1 (evalArcticAffine cert s).2 := by
  match s with
  | [] => exact shapeArctic_idMat cert.dim
  | [σ] => exact hall σ
  | σ :: τ :: rest =>
    exact shapeArctic_compose (hall σ) (shapeArctic_eval cert hall (τ :: rest))

private theorem aDotProd_zeroVec (d : Nat) (x : List AN) : aDotProd (aZeroVec d) x = none := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    cases x with
    | nil => rfl
    | cons a as =>
      rw [aZeroVec_succ, aDotProd, ih as]
      simp [aMul, aAdd]

private theorem aVecAdd_zeroVec_right (u : List AN) : aVecAdd u (aZeroVec u.length) = u := by
  induction u with
  | nil => rfl
  | cons a as ih =>
    change aVecAdd (a :: as) (aZeroVec (as.length + 1)) = a :: as
    rw [aZeroVec_succ, aVecAdd, ih]
    cases a <;> simp [aAdd]

private theorem aDotProd_aVecAdd_left {u w x : List AN} (huw : u.length = w.length) :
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
        simp only [aVecAdd, aDotProd, ih huw', aMul_add_distrib_right]
        rw [aAdd_assoc, aAdd_assoc]
        congr 1
        rw [← aAdd_assoc, aAdd_comm (aMul b c), aAdd_assoc]

private theorem aDotProd_aVecAdd_right {r u w : List AN} (huw : u.length = w.length) :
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
        simp only [aVecAdd, aDotProd, ih huw', aMul_add_distrib_left]
        rw [aAdd_assoc, aAdd_assoc]
        congr 1
        rw [← aAdd_assoc, aAdd_comm (aMul a c), aAdd_assoc]

private theorem aDotProd_aScaleVec (c : AN) (r x : List AN) :
    aDotProd (aScaleVec c r) x = aMul c (aDotProd r x) := by
  induction r generalizing x with
  | nil => simp [aScaleVec, aDotProd, aMul]
  | cons a as ih =>
    cases x with
    | nil => simp [aScaleVec, aDotProd, aMul]
    | cons b bs =>
      simp only [aScaleVec, List.map_cons, aDotProd]
      rw [← aScaleVec, ih bs, aMul_add_distrib_left, aMul_assoc]

private theorem aVecAdd_assoc (u v w : List AN) :
    aVecAdd (aVecAdd u v) w = aVecAdd u (aVecAdd v w) := by
  induction u generalizing v w with
  | nil => simp [aVecAdd]
  | cons a as ih =>
    cases v with
    | nil => simp [aVecAdd]
    | cons b bs =>
      cases w with
      | nil => simp [aVecAdd]
      | cons c cs => simp [aVecAdd, aAdd_assoc, ih bs cs]

private theorem aMatVecMul_idMat (d : Nat) (x : List AN) (hx : x.length = d) :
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
      · simp only [aDotProd, aDotProd_zeroVec]
        cases a <;> simp [aMul, aAdd]
      · have : (List.map (fun x => aDotProd (none :: x) (a :: as)) (aIdMat d)) =
            aMatVecMul (aIdMat d) as := by
          simp [aMatVecMul, aDotProd, aMul, aAdd]
        rw [this]
        exact ih as hx'

private theorem aMatVecMul_vecAdd {M : List (List AN)} {u w : List AN}
    (huw : u.length = w.length) :
    aMatVecMul M (aVecAdd u w) = aVecAdd (aMatVecMul M u) (aMatVecMul M w) := by
  induction M with
  | nil => simp [aMatVecMul, aVecAdd]
  | cons row rows ih =>
    change aDotProd row (aVecAdd u w) :: aMatVecMul rows (aVecAdd u w) =
      aAdd (aDotProd row u) (aDotProd row w) :: aVecAdd (aMatVecMul rows u) (aMatVecMul rows w)
    rw [aDotProd_aVecAdd_right huw, ih]

private theorem aDotProd_rowMatMul (d : Nat) (r : List AN) (B : List (List AN))
    (x : List AN) (hB : ∀ row ∈ B, row.length = d) :
    aDotProd (aRowMatMul d r B) x = aDotProd r (aMatVecMul B x) := by
  induction r generalizing B with
  | nil => simp [aRowMatMul, aDotProd_zeroVec, aDotProd]
  | cons c cs ih =>
    cases B with
    | nil => simp [aRowMatMul, aDotProd_zeroVec, aMatVecMul, aDotProd]
    | cons row rows =>
      simp only [aRowMatMul, aMatVecMul, List.map_cons, aDotProd]
      have hlen : (aScaleVec c row).length = (aRowMatMul d cs rows).length := by
        simp [aScaleVec, hB row (by simp), aRowMatMul_length d cs rows (fun r' hr' => hB r' (by simp [hr']))]
      rw [aDotProd_aVecAdd_left hlen, aDotProd_aScaleVec, ih rows (fun r' hr' => hB r' (by simp [hr']))]
      rfl

private theorem aMatVecMul_matMul (d : Nat) (A B : List (List AN)) (x : List AN)
    (hB : ∀ row ∈ B, row.length = d) :
    aMatVecMul (aMatMul d A B) x = aMatVecMul A (aMatVecMul B x) := by
  induction A with
  | nil => simp [aMatMul, aMatVecMul]
  | cons row rows ih =>
    change aDotProd (aRowMatMul d row B) x :: aMatVecMul (aMatMul d rows B) x =
      aDotProd row (aMatVecMul B x) :: aMatVecMul rows (aMatVecMul B x)
    rw [aDotProd_rowMatMul d row B x hB, ih]

private theorem applyArcticAffine_compose {d : Nat} {M1 M2 : List (List AN)} {v1 v2 x : List AN}
    (h2 : ShapeArctic d M2 v2) :
    applyArcticAffine (composeArcticAffine d (M1, v1) (M2, v2)) x =
      applyArcticAffine (M1, v1) (applyArcticAffine (M2, v2) x) := by
  simp only [applyArcticAffine, composeArcticAffine]
  rw [aMatVecMul_matMul d M1 M2 x h2.2.1]
  have hlen : (aMatVecMul M2 x).length = v2.length := by
    simp [aMatVecMul, h2.1, h2.2.2]
  rw [aMatVecMul_vecAdd hlen, aVecAdd_assoc]

private theorem evalArcticStr_length {Sym : Type} (cert : ArcticRuleCert Sym)
    (hall : ∀ σ : Sym, ShapeArctic cert.dim (cert.interp σ).1 (cert.interp σ).2)
    (s : List Sym) {x : List AN} (hx : x.length = cert.dim) :
    (evalArcticStr cert s x).length = cert.dim := by
  induction s with
  | nil => simpa [evalArcticStr] using hx
  | cons σ rest _ =>
    simp only [evalArcticStr, List.foldr_cons]
    apply aVecAdd_length
    · simp [aMatVecMul]; exact (hall σ).1
    · exact (hall σ).2.2

private theorem applyArcticAffine_eval {Sym : Type} (cert : ArcticRuleCert Sym)
    (hall : ∀ σ : Sym, ShapeArctic cert.dim (cert.interp σ).1 (cert.interp σ).2)
    (s : List Sym) {x : List AN} (hx : x.length = cert.dim) :
    applyArcticAffine (evalArcticAffine cert s) x = evalArcticStr cert s x := by
  match s with
  | [] =>
    simp only [evalArcticAffine, applyArcticAffine, evalArcticStr, List.foldr_nil]
    rw [aMatVecMul_idMat cert.dim x hx, ← hx, aVecAdd_zeroVec_right]
  | [σ] => rfl
  | σ :: τ :: rest =>
    have h2 : ShapeArctic cert.dim (evalArcticAffine cert (τ :: rest)).1
        (evalArcticAffine cert (τ :: rest)).2 :=
      shapeArctic_eval cert hall (τ :: rest)
    have ih := applyArcticAffine_eval cert hall (τ :: rest) hx
    simp only [evalArcticAffine]
    rw [applyArcticAffine_compose h2, ih]
    rfl

private theorem evalArcticStr_append {Sym : Type} (cert : ArcticRuleCert Sym)
    (p q : List Sym) (x : List AN) :
    evalArcticStr cert (p ++ q) x = evalArcticStr cert p (evalArcticStr cert q x) := by
  simp [evalArcticStr, List.foldr_append]

private theorem evalArcticStr_cons {Sym : Type} (cert : ArcticRuleCert Sym)
    (σ : Sym) (rest : List Sym) (x : List AN) :
    evalArcticStr cert (σ :: rest) x =
      applyArcticAffine (cert.interp σ) (evalArcticStr cert rest x) := rfl

private theorem aLe_refl (a : AN) : aLe a a = true := by
  cases a <;> simp [aLe]

private theorem aAdd_mono_le {a1 a2 b1 b2 : AN}
    (ha : aLe a1 a2 = true) (hb : aLe b1 b2 = true) :
    aLe (aAdd a1 b1) (aAdd a2 b2) = true := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp [aLe, aAdd] at ha hb ⊢ <;> omega

private theorem aMul_mono_le_left {a1 a2 c : AN} (ha : aLe a1 a2 = true) :
    aLe (aMul a1 c) (aMul a2 c) = true := by
  cases a1 <;> cases a2 <;> cases c <;> simp [aLe, aMul] at ha ⊢ <;> omega

private theorem aMul_mono_le_right {a c1 c2 : AN} (hc : aLe c1 c2 = true) :
    aLe (aMul a c1) (aMul a c2) = true := by
  cases a <;> cases c1 <;> cases c2 <;> simp [aLe, aMul] at hc ⊢ <;> omega

private theorem aAdd_mono_gtgt {a1 a2 b1 b2 : AN}
    (ha : aGtGt a1 a2 = true) (hb : aGtGt b1 b2 = true) :
    aGtGt (aAdd a1 b1) (aAdd a2 b2) = true := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp [aGtGt, aAdd] at ha hb ⊢ <;> omega

private theorem aMul_mono_gtgt_left {a1 a2 c : AN} (ha : aGtGt a1 a2 = true) :
    aGtGt (aMul a1 c) (aMul a2 c) = true := by
  cases a1 <;> cases a2 <;> cases c <;> simp [aGtGt, aMul] at ha ⊢ <;> omega

private theorem aMul_mono_gtgt_right {a c1 c2 : AN} (hc : aGtGt c1 c2 = true) :
    aGtGt (aMul a c1) (aMul a c2) = true := by
  cases a <;> cases c1 <;> cases c2 <;> simp [aGtGt, aMul] at hc ⊢ <;> omega

private theorem aVecLe_refl (u : List AN) : aVecLe u u = true := by
  induction u with
  | nil => rfl
  | cons a as ih => simp [aVecLe, aLe_refl, ih]

private theorem aDotProd_mono_le_left {r1 r2 : List AN} (x : List AN)
    (h : aVecLe r1 r2 = true) :
    aLe (aDotProd r1 x) (aDotProd r2 x) = true := by
  induction r1 generalizing r2 x with
  | nil =>
    cases r2 with
    | nil => simp [aDotProd, aLe]
    | cons _ _ => simp [aVecLe] at h
  | cons a as ih =>
    cases r2 with
    | nil => simp [aVecLe] at h
    | cons b bs =>
      simp only [aVecLe, Bool.and_eq_true] at h
      cases x with
      | nil => simp [aDotProd, aLe]
      | cons c cs =>
        simp only [aDotProd]
        exact aAdd_mono_le (aMul_mono_le_left h.1) (ih cs h.2)

private theorem aDotProd_mono_le_right {r u v : List AN} (h : aVecLe u v = true) :
    aLe (aDotProd r u) (aDotProd r v) = true := by
  induction r generalizing u v with
  | nil => simp [aDotProd, aLe]
  | cons a as ih =>
    cases u with
    | nil =>
      cases v with
      | nil => simp [aDotProd, aLe]
      | cons _ _ => simp [aVecLe] at h
    | cons b bs =>
      cases v with
      | nil => simp [aVecLe] at h
      | cons c cs =>
        simp only [aVecLe, Bool.and_eq_true] at h
        simp only [aDotProd]
        exact aAdd_mono_le (aMul_mono_le_right h.1) (ih h.2)

private theorem aDotProd_mono_gtgt_left {r1 r2 : List AN} (x : List AN)
    (h : aVecGtGt r1 r2 = true) :
    aGtGt (aDotProd r1 x) (aDotProd r2 x) = true := by
  induction r1 generalizing r2 x with
  | nil =>
    cases r2 with
    | nil => simp [aDotProd, aGtGt]
    | cons _ _ => simp [aVecGtGt] at h
  | cons a as ih =>
    cases r2 with
    | nil => simp [aVecGtGt] at h
    | cons b bs =>
      simp only [aVecGtGt, Bool.and_eq_true] at h
      cases x with
      | nil => simp [aDotProd, aGtGt]
      | cons c cs =>
        simp only [aDotProd]
        exact aAdd_mono_gtgt (aMul_mono_gtgt_left h.1) (ih cs h.2)

private theorem aDotProd_mono_gtgt_right {r u v : List AN} (h : aVecGtGt u v = true) :
    aGtGt (aDotProd r u) (aDotProd r v) = true := by
  induction r generalizing u v with
  | nil => simp [aDotProd, aGtGt]
  | cons a as ih =>
    cases u with
    | nil =>
      cases v with
      | nil => simp [aDotProd, aGtGt]
      | cons _ _ => simp [aVecGtGt] at h
    | cons b bs =>
      cases v with
      | nil => simp [aVecGtGt] at h
      | cons c cs =>
        simp only [aVecGtGt, Bool.and_eq_true] at h
        simp only [aDotProd]
        exact aAdd_mono_gtgt (aMul_mono_gtgt_right h.1) (ih h.2)

private theorem aVecLe_vecAdd {u1 u2 v1 v2 : List AN}
    (hu : aVecLe u1 u2 = true) (hv : aVecLe v1 v2 = true) :
    aVecLe (aVecAdd u1 v1) (aVecAdd u2 v2) = true := by
  induction u1 generalizing u2 v1 v2 with
  | nil =>
    cases u2 with
    | nil => simp [aVecAdd, aVecLe]
    | cons _ _ => simp [aVecLe] at hu
  | cons a as ih =>
    cases u2 with
    | nil => simp [aVecLe] at hu
    | cons b bs =>
      cases v1 with
      | nil =>
        cases v2 with
        | nil => simp [aVecAdd, aVecLe]
        | cons _ _ => simp [aVecLe] at hv
      | cons c cs =>
        cases v2 with
        | nil => simp [aVecLe] at hv
        | cons d ds =>
          simp only [aVecLe, Bool.and_eq_true] at hu hv ⊢
          exact ⟨aAdd_mono_le hu.1 hv.1, ih hu.2 hv.2⟩

private theorem aVecGtGt_vecAdd {u1 u2 v1 v2 : List AN}
    (hu : aVecGtGt u1 u2 = true) (hv : aVecGtGt v1 v2 = true) :
    aVecGtGt (aVecAdd u1 v1) (aVecAdd u2 v2) = true := by
  induction u1 generalizing u2 v1 v2 with
  | nil =>
    cases u2 with
    | nil => simp [aVecAdd, aVecGtGt]
    | cons _ _ => simp [aVecGtGt] at hu
  | cons a as ih =>
    cases u2 with
    | nil => simp [aVecGtGt] at hu
    | cons b bs =>
      cases v1 with
      | nil =>
        cases v2 with
        | nil => simp [aVecAdd, aVecGtGt]
        | cons _ _ => simp [aVecGtGt] at hv
      | cons c cs =>
        cases v2 with
        | nil => simp [aVecGtGt] at hv
        | cons d ds =>
          simp only [aVecGtGt, Bool.and_eq_true] at hu hv ⊢
          exact ⟨aAdd_mono_gtgt hu.1 hv.1, ih hu.2 hv.2⟩

private theorem aVecLe_matVecMul_left {M1 M2 : List (List AN)} {x : List AN}
    (hM : aMatLe M1 M2 = true) :
    aVecLe (aMatVecMul M1 x) (aMatVecMul M2 x) = true := by
  induction M1 generalizing M2 with
  | nil =>
    cases M2 with
    | nil => simp [aMatVecMul, aVecLe]
    | cons _ _ => simp [aMatLe] at hM
  | cons r1 rs1 ih =>
    cases M2 with
    | nil => simp [aMatLe] at hM
    | cons r2 rs2 =>
      simp only [aMatLe, Bool.and_eq_true] at hM
      simp only [aMatVecMul, List.map_cons, aVecLe, Bool.and_eq_true]
      exact ⟨aDotProd_mono_le_left x hM.1, ih hM.2⟩

private theorem aVecLe_matVecMul_right {M : List (List AN)} {u v : List AN}
    (huv : aVecLe u v = true) :
    aVecLe (aMatVecMul M u) (aMatVecMul M v) = true := by
  induction M with
  | nil => simp [aMatVecMul, aVecLe]
  | cons row rows ih =>
    simp only [aMatVecMul, List.map_cons, aVecLe, Bool.and_eq_true]
    exact ⟨aDotProd_mono_le_right huv, ih⟩

private theorem aVecGtGt_matVecMul_left {M1 M2 : List (List AN)} {x : List AN}
    (hM : aMatGtGt M1 M2 = true) :
    aVecGtGt (aMatVecMul M1 x) (aMatVecMul M2 x) = true := by
  induction M1 generalizing M2 with
  | nil =>
    cases M2 with
    | nil => simp [aMatVecMul, aVecGtGt]
    | cons _ _ => simp [aMatGtGt] at hM
  | cons r1 rs1 ih =>
    cases M2 with
    | nil => simp [aMatGtGt] at hM
    | cons r2 rs2 =>
      simp only [aMatGtGt, Bool.and_eq_true] at hM
      simp only [aMatVecMul, List.map_cons, aVecGtGt, Bool.and_eq_true]
      exact ⟨aDotProd_mono_gtgt_left x hM.1, ih hM.2⟩

private theorem aVecGtGt_matVecMul_right {M : List (List AN)} {u v : List AN}
    (huv : aVecGtGt u v = true) :
    aVecGtGt (aMatVecMul M u) (aMatVecMul M v) = true := by
  induction M with
  | nil => simp [aMatVecMul, aVecGtGt]
  | cons row rows ih =>
    simp only [aMatVecMul, List.map_cons, aVecGtGt, Bool.and_eq_true]
    exact ⟨aDotProd_mono_gtgt_right huv, ih⟩

private theorem aVecAdd_all_none_right {u v : List AN}
    (hv : ∀ x ∈ v, x.isNone = true) (huv : u.length = v.length) :
    aVecAdd u v = u := by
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
      cases a <;> simp [aVecAdd, aAdd, ih hsub huv']

private theorem evalArcticStr_mono_weak {Sym : Type} (cert : ArcticRuleCert Sym)
    (p : List Sym) {u v : List AN} (huv : aVecLe u v = true) :
    aVecLe (evalArcticStr cert p u) (evalArcticStr cert p v) = true := by
  induction p with
  | nil => exact huv
  | cons σ rest ih =>
    simp only [evalArcticStr, List.foldr_cons]
    exact aVecLe_vecAdd (aVecLe_matVecMul_right ih) (aVecLe_refl _)

private theorem evalArcticStr_mono_strict {Sym : Type} (cert : ArcticRuleCert Sym)
    (hall : ∀ σ : Sym, ShapeArctic cert.dim (cert.interp σ).1 (cert.interp σ).2)
    (hnone : ∀ σ : Sym, ∀ x ∈ (cert.interp σ).2, x.isNone = true)
    (p : List Sym) {u v : List AN} (huv : aVecGtGt u v = true) :
    aVecGtGt (evalArcticStr cert p u) (evalArcticStr cert p v) = true := by
  induction p with
  | nil => exact huv
  | cons σ rest ih =>
    rw [evalArcticStr_cons, evalArcticStr_cons]
    simp only [applyArcticAffine]
    have hlen1 : (aMatVecMul (cert.interp σ).1 (evalArcticStr cert rest u)).length =
        (cert.interp σ).2.length := by
      simp [aMatVecMul, (hall σ).1, (hall σ).2.2]
    have hlen2 : (aMatVecMul (cert.interp σ).1 (evalArcticStr cert rest v)).length =
        (cert.interp σ).2.length := by
      simp [aMatVecMul, (hall σ).1, (hall σ).2.2]
    rw [aVecAdd_all_none_right (hnone σ) hlen1, aVecAdd_all_none_right (hnone σ) hlen2]
    exact aVecGtGt_matVecMul_right ih

private theorem evalArcticStr_rule_weak {Sym : Type} (cert : ArcticRuleCert Sym)
    (hall : ∀ σ : Sym, ShapeArctic cert.dim (cert.interp σ).1 (cert.interp σ).2)
    {r : Rule Sym} (hr : checkArcticRuleWeak cert r = true)
    {x : List AN} (hx : x.length = cert.dim) :
    aVecLe (evalArcticStr cert r.rhs x) (evalArcticStr cert r.lhs x) = true := by
  unfold checkArcticRuleWeak at hr
  simp only [Bool.and_eq_true] at hr
  rw [← applyArcticAffine_eval cert hall r.rhs hx,
      ← applyArcticAffine_eval cert hall r.lhs hx]
  exact aVecLe_vecAdd (aVecLe_matVecMul_left hr.1) hr.2

private theorem evalArcticStr_rule_strict {Sym : Type} (cert : ArcticRuleCert Sym)
    (hall : ∀ σ : Sym, ShapeArctic cert.dim (cert.interp σ).1 (cert.interp σ).2)
    {r : Rule Sym} (hr : checkArcticRuleStrict cert r = true)
    {x : List AN} (hx : x.length = cert.dim) :
    aVecGtGt (evalArcticStr cert r.lhs x) (evalArcticStr cert r.rhs x) = true := by
  unfold checkArcticRuleStrict at hr
  simp only [Bool.and_eq_true] at hr
  rw [← applyArcticAffine_eval cert hall r.lhs hx,
      ← applyArcticAffine_eval cert hall r.rhs hx]
  exact aVecGtGt_vecAdd (aVecGtGt_matVecMul_left hr.1) hr.2

private theorem aAdd_isSome_left {a b : AN} (ha : a.isSome = true) :
    (aAdd a b).isSome = true := by
  cases a <;> cases b <;> simp [aAdd] at ha ⊢

private theorem aAdd_isSome_right {a b : AN} (hb : b.isSome = true) :
    (aAdd a b).isSome = true := by
  cases a <;> cases b <;> simp [aAdd] at hb ⊢

private theorem evalArcticStr_head_isSome {Sym : Type} (cert : ArcticRuleCert Sym)
    (hdim : 1 ≤ cert.dim)
    (hall : ∀ σ : Sym, ShapeArctic cert.dim (cert.interp σ).1 (cert.interp σ).2)
    (hpos : ∀ σ : Sym, arcticTopLeftIsSome (cert.interp σ).1 = true ∨
      arcticHeadIsSome (cert.interp σ).2 = true)
    (s : List Sym) {x : List AN} (hx : arcticHeadIsSome x = true) :
    arcticHeadIsSome (evalArcticStr cert s x) = true := by
  induction s with
  | nil => simpa [evalArcticStr] using hx
  | cons σ rest ih =>
    rw [evalArcticStr_cons]
    simp only [applyArcticAffine]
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
        simp only [aMatVecMul, List.map_cons, aVecAdd, arcticHeadIsSome]
        rcases hpos σ with hm | hv
        · rw [hm_eq] at hm
          cases r0 with
          | nil => simp [arcticTopLeftIsSome] at hm
          | cons m00 m0s =>
            simp only [arcticTopLeftIsSome] at hm
            cases hy_eq : evalArcticStr cert rest x with
            | nil =>
              rw [hy_eq] at ih
              simp [arcticHeadIsSome] at ih
            | cons y0 ys =>
              rw [hy_eq] at ih
              simp only [arcticHeadIsSome] at ih
              apply aAdd_isSome_left
              simp only [aDotProd]
              apply aAdd_isSome_left
              cases m00 <;> cases y0 <;> simp [aMul] at hm ih ⊢
        · rw [hv_eq] at hv
          simp only [arcticHeadIsSome] at hv
          exact aAdd_isSome_right hv

private theorem aVecLe_head_rank {u v : List AN} (h : aVecLe u v = true) :
    aHeadRank u ≤ aHeadRank v := by
  cases u with
  | nil => simp [aHeadRank]
  | cons a _ =>
    cases v with
    | nil => simp [aVecLe] at h
    | cons b _ =>
      simp only [aVecLe, Bool.and_eq_true] at h
      cases a <;> cases b <;> simp [aLe, aHeadRank, anRank] at h ⊢ <;> omega

private theorem aVecGtGt_head_rank {u v : List AN}
    (hu : arcticHeadIsSome u = true) (h : aVecGtGt u v = true) :
    aHeadRank v < aHeadRank u := by
  cases u with
  | nil => simp [arcticHeadIsSome] at hu
  | cons a _ =>
    cases v with
    | nil => simp [aVecGtGt] at h
    | cons b _ =>
      simp only [arcticHeadIsSome] at hu
      simp only [aVecGtGt, Bool.and_eq_true] at h
      cases a <;> cases b <;> simp [aGtGt, aHeadRank, anRank] at hu h ⊢ <;> omega

theorem arctic_matrix_rel_sound {Sym : Type} (cert : ArcticRuleCert Sym) (syms : List Sym)
    (R1 R2 : SRS Sym) (h_all : ∀ σ : Sym, σ ∈ syms)
    (h : checkArcticRel cert syms R1 R2 = true) : RelSN R1 R2 := by
  unfold checkArcticRel arcticExtendedMonotone at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hdim, hsyms⟩, hR1⟩, hR2⟩ := h
  have hshape : ∀ σ : Sym, ShapeArctic cert.dim (cert.interp σ).1 (cert.interp σ).2 := by
    intro σ
    exact shapeArctic_of_check ((hsyms σ (h_all σ)).1.1)
  have hnone : ∀ σ : Sym, ∀ x ∈ (cert.interp σ).2, x.isNone = true := by
    intro σ
    exact (hsyms σ (h_all σ)).1.2
  have hpos : ∀ σ : Sym, arcticTopLeftIsSome (cert.interp σ).1 = true ∨
      arcticHeadIsSome (cert.interp σ).2 = true := by
    intro σ
    exact Or.inl (hsyms σ (h_all σ)).2
  intro f hstep hinf
  let x0 := arcticStartVec cert.dim
  have hx0 : x0.length = cert.dim := aStartVec_length hdim
  have hx0_some : arcticHeadIsSome x0 = true := rfl
  let φ : Nat → Nat := fun i => aHeadRank (evalArcticStr cert (f i) x0)
  apply no_inf_dec_nat φ
  · intro i
    rcases hstep i with h1 | h2
    · rcases step_iff.mp h1 with ⟨p, q, r, hr, hfi, hfi1⟩
      have hy : (evalArcticStr cert q x0).length = cert.dim :=
        evalArcticStr_length cert hshape q hx0
      have hgt := evalArcticStr_rule_strict cert hshape (hR1 r hr) hy
      have hgt' := evalArcticStr_mono_strict cert hshape hnone p hgt
      have hsome : arcticHeadIsSome (evalArcticStr cert (f i) x0) = true :=
        evalArcticStr_head_isSome cert hdim hshape hpos (f i) hx0_some
      change aHeadRank (evalArcticStr cert (f (i + 1)) x0) ≤
        aHeadRank (evalArcticStr cert (f i) x0)
      rw [hfi] at hsome ⊢
      rw [hfi1]
      simp only [List.append_assoc, evalArcticStr_append] at hsome ⊢
      exact Nat.le_of_lt (aVecGtGt_head_rank hsome hgt')
    · rcases step_iff.mp h2 with ⟨p, q, r, hr, hfi, hfi1⟩
      have hy : (evalArcticStr cert q x0).length = cert.dim :=
        evalArcticStr_length cert hshape q hx0
      have hle := evalArcticStr_rule_weak cert hshape (hR2 r hr) hy
      have hle' := evalArcticStr_mono_weak cert p hle
      change aHeadRank (evalArcticStr cert (f (i + 1)) x0) ≤
        aHeadRank (evalArcticStr cert (f i) x0)
      rw [hfi, hfi1]
      simp only [List.append_assoc, evalArcticStr_append]
      exact aVecLe_head_rank hle'
  · intro k
    obtain ⟨i, hki, h1⟩ := hinf k
    refine ⟨i, hki, ?_⟩
    rcases step_iff.mp h1 with ⟨p, q, r, hr, hfi, hfi1⟩
    have hy : (evalArcticStr cert q x0).length = cert.dim :=
      evalArcticStr_length cert hshape q hx0
    have hgt := evalArcticStr_rule_strict cert hshape (hR1 r hr) hy
    have hgt' := evalArcticStr_mono_strict cert hshape hnone p hgt
    have hsome : arcticHeadIsSome (evalArcticStr cert (f i) x0) = true :=
      evalArcticStr_head_isSome cert hdim hshape hpos (f i) hx0_some
    change aHeadRank (evalArcticStr cert (f (i + 1)) x0) <
      aHeadRank (evalArcticStr cert (f i) x0)
    rw [hfi] at hsome ⊢
    rw [hfi1]
    simp only [List.append_assoc, evalArcticStr_append] at hsome ⊢
    exact aVecGtGt_head_rank hsome hgt'

theorem arctic_matrix_rel_top_sound {Sym : Type} (cert : ArcticRuleCert Sym) (syms : List Sym)
    (R1 R2 : SRS Sym) (h_all : ∀ σ : Sym, σ ∈ syms)
    (h : checkArcticRelTop cert syms R1 R2 = true) : RelTopSN R1 R2 := by
  unfold checkArcticRelTop arcticWeaklyMonotone at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hdim, hsyms⟩, hR1⟩, hR2⟩ := h
  have hshape : ∀ σ : Sym, ShapeArctic cert.dim (cert.interp σ).1 (cert.interp σ).2 := by
    intro σ
    exact shapeArctic_of_check ((hsyms σ (h_all σ)).1)
  have hpos : ∀ σ : Sym, arcticTopLeftIsSome (cert.interp σ).1 = true ∨
      arcticHeadIsSome (cert.interp σ).2 = true := by
    intro σ
    simpa [Bool.or_eq_true] using (hsyms σ (h_all σ)).2
  intro f hstep hinf
  let x0 := arcticStartVec cert.dim
  have hx0 : x0.length = cert.dim := aStartVec_length hdim
  have hx0_some : arcticHeadIsSome x0 = true := rfl
  let φ : Nat → Nat := fun i => aHeadRank (evalArcticStr cert (f i) x0)
  apply no_inf_dec_nat φ
  · intro i
    rcases hstep i with h1 | h2
    · rcases topStep_iff.mp h1 with ⟨q, r, hr, hfi, hfi1⟩
      have hy : (evalArcticStr cert q x0).length = cert.dim :=
        evalArcticStr_length cert hshape q hx0
      have hgt := evalArcticStr_rule_strict cert hshape (hR1 r hr) hy
      have hsome : arcticHeadIsSome (evalArcticStr cert (f i) x0) = true :=
        evalArcticStr_head_isSome cert hdim hshape hpos (f i) hx0_some
      change aHeadRank (evalArcticStr cert (f (i + 1)) x0) ≤
        aHeadRank (evalArcticStr cert (f i) x0)
      rw [hfi] at hsome ⊢
      rw [hfi1]
      simp only [evalArcticStr_append] at hsome ⊢
      exact Nat.le_of_lt (aVecGtGt_head_rank hsome hgt)
    · rcases step_iff.mp h2 with ⟨p, q, r, hr, hfi, hfi1⟩
      have hy : (evalArcticStr cert q x0).length = cert.dim :=
        evalArcticStr_length cert hshape q hx0
      have hle := evalArcticStr_rule_weak cert hshape (hR2 r hr) hy
      have hle' := evalArcticStr_mono_weak cert p hle
      change aHeadRank (evalArcticStr cert (f (i + 1)) x0) ≤
        aHeadRank (evalArcticStr cert (f i) x0)
      rw [hfi, hfi1]
      simp only [List.append_assoc, evalArcticStr_append]
      exact aVecLe_head_rank hle'
  · intro k
    obtain ⟨i, hki, h1⟩ := hinf k
    refine ⟨i, hki, ?_⟩
    rcases topStep_iff.mp h1 with ⟨q, r, hr, hfi, hfi1⟩
    have hy : (evalArcticStr cert q x0).length = cert.dim :=
      evalArcticStr_length cert hshape q hx0
    have hgt := evalArcticStr_rule_strict cert hshape (hR1 r hr) hy
    have hsome : arcticHeadIsSome (evalArcticStr cert (f i) x0) = true :=
      evalArcticStr_head_isSome cert hdim hshape hpos (f i) hx0_some
    change aHeadRank (evalArcticStr cert (f (i + 1)) x0) <
      aHeadRank (evalArcticStr cert (f i) x0)
    rw [hfi] at hsome ⊢
    rw [hfi1]
    simp only [evalArcticStr_append] at hsome ⊢
    exact aVecGtGt_head_rank hsome hgt

theorem arctic_matrix_sound {Sym : Type} (cert : ArcticRuleCert Sym) (syms : List Sym)
    (R : SRS Sym) (h_all : ∀ σ : Sym, σ ∈ syms)
    (h : checkArcticFull cert syms R = true) : SN R := by
  have hrel : RelSN R [] := arctic_matrix_rel_sound cert syms R [] h_all h
  intro s0 _ ⟨f, _, hstep⟩
  exact hrel f (fun i => Or.inl (hstep i)) (fun k => ⟨k, Nat.le_refl k, hstep k⟩)

/-! ## 4. Arctic Integer Matrix Interpretations (`AZ := Option Int`, `RelTopSN`) -/

abbrev AZ := Option Int

def azAdd : AZ → AZ → AZ
  | none, y => y
  | x, none => x
  | some a, some b => some (max a b)

def azMul : AZ → AZ → AZ
  | some a, some b => some (a + b)
  | _, _ => none

def azLe : AZ → AZ → Bool
  | none, _ => true
  | some _, none => false
  | some a, some b => decide (a ≤ b)

def azGtGt : AZ → AZ → Bool
  | none, none => true
  | some _, none => true
  | none, some _ => false
  | some a, some b => decide (b < a)

def azNonneg : AZ → Bool
  | none => false
  | some k => decide (0 ≤ k)

def azRank : AZ → Nat
  | none => 0
  | some k => if 0 ≤ k then k.toNat + 1 else 0

def azHeadRank : List AZ → Nat
  | [] => 0
  | x :: _ => azRank x

def azVecAdd : List AZ → List AZ → List AZ
  | a :: as, b :: bs => azAdd a b :: azVecAdd as bs
  | _, _ => []

def azScaleVec (c : AZ) (v : List AZ) : List AZ :=
  v.map (azMul c)

def azDotProd : List AZ → List AZ → AZ
  | a :: as, b :: bs => azAdd (azMul a b) (azDotProd as bs)
  | _, _ => none

def azZeroVec (d : Nat) : List AZ :=
  List.replicate d none

def azIdMat : Nat → List (List AZ)
  | 0 => []
  | d + 1 => (some 0 :: azZeroVec d) :: (azIdMat d).map (none :: ·)

def azMatVecMul (M : List (List AZ)) (v : List AZ) : List AZ :=
  M.map (fun row => azDotProd row v)

def azRowMatMul (d : Nat) : List AZ → List (List AZ) → List AZ
  | c :: cs, row :: rows => azVecAdd (azScaleVec c row) (azRowMatMul d cs rows)
  | _, _ => azZeroVec d

def azMatMul (d : Nat) (A B : List (List AZ)) : List (List AZ) :=
  A.map (fun row => azRowMatMul d row B)

def azVecLe : List AZ → List AZ → Bool
  | [], [] => true
  | a :: as, b :: bs => azLe a b && azVecLe as bs
  | _, _ => false

def azMatLe : List (List AZ) → List (List AZ) → Bool
  | [], [] => true
  | r1 :: rs1, r2 :: rs2 => azVecLe r1 r2 && azMatLe rs1 rs2
  | _, _ => false

def azVecGtGt : List AZ → List AZ → Bool
  | [], [] => true
  | a :: as, b :: bs => azGtGt a b && azVecGtGt as bs
  | _, _ => false

def azMatGtGt : List (List AZ) → List (List AZ) → Bool
  | [], [] => true
  | r1 :: rs1, r2 :: rs2 => azVecGtGt r1 r2 && azMatGtGt rs1 rs2
  | _, _ => false

structure ArcticIntCert (Sym : Type) where
  dim : Nat
  interp : Sym → List (List AZ) × List AZ

def checkShapeArcticInt (d : Nat) (M : List (List AZ)) (v : List AZ) : Bool :=
  M.length == d && M.all (fun row => row.length == d) && v.length == d

def arcticIntTopLeftNonneg : List (List AZ) → Bool
  | (x :: _) :: _ => azNonneg x
  | _ => false

def arcticIntHeadNonneg : List AZ → Bool
  | x :: _ => azNonneg x
  | _ => false

def arcticIntWeaklyMonotone {Sym : Type} (cert : ArcticIntCert Sym) (syms : List Sym) : Bool :=
  decide (1 ≤ cert.dim) &&
    syms.all (fun σ =>
      let (m, v) := cert.interp σ
      checkShapeArcticInt cert.dim m v &&
        (arcticIntTopLeftNonneg m || arcticIntHeadNonneg v))

def composeArcticIntAffine (d : Nat)
    (a1 a2 : List (List AZ) × List AZ) : List (List AZ) × List AZ :=
  (azMatMul d a1.1 a2.1, azVecAdd (azMatVecMul a1.1 a2.2) a1.2)

def evalArcticIntAffine {Sym : Type} (cert : ArcticIntCert Sym) :
    List Sym → List (List AZ) × List AZ
  | [] => (azIdMat cert.dim, azZeroVec cert.dim)
  | [σ] => cert.interp σ
  | σ :: rest => composeArcticIntAffine cert.dim (cert.interp σ) (evalArcticIntAffine cert rest)

def applyArcticIntAffine (a : List (List AZ) × List AZ) (x : List AZ) : List AZ :=
  azVecAdd (azMatVecMul a.1 x) a.2

def evalArcticIntStr {Sym : Type} (cert : ArcticIntCert Sym) (s : List Sym)
    (x : List AZ) : List AZ :=
  s.foldr (fun σ acc => applyArcticIntAffine (cert.interp σ) acc) x

def arcticIntStartVec (d : Nat) : List AZ :=
  some 0 :: azZeroVec (d - 1)

def checkArcticIntRuleStrict {Sym : Type} (cert : ArcticIntCert Sym) (r : Rule Sym) : Bool :=
  let (ml, vl) := evalArcticIntAffine cert r.lhs
  let (mr, vr) := evalArcticIntAffine cert r.rhs
  azMatGtGt ml mr && azVecGtGt vl vr

def checkArcticIntRuleWeak {Sym : Type} (cert : ArcticIntCert Sym) (r : Rule Sym) : Bool :=
  let (ml, vl) := evalArcticIntAffine cert r.lhs
  let (mr, vr) := evalArcticIntAffine cert r.rhs
  azMatLe mr ml && azVecLe vr vl

def checkArcticIntRelTop {Sym : Type} (cert : ArcticIntCert Sym) (syms : List Sym)
    (R1 R2 : SRS Sym) : Bool :=
  arcticIntWeaklyMonotone cert syms &&
    R1.all (checkArcticIntRuleStrict cert) &&
    R2.all (checkArcticIntRuleWeak cert)

/-! ### Arctic Integer Lemmas & Soundness -/

private theorem azAdd_assoc (a b c : AZ) : azAdd (azAdd a b) c = azAdd a (azAdd b c) := by
  cases a <;> cases b <;> cases c <;> simp [azAdd]
  omega

private theorem azAdd_comm (a b : AZ) : azAdd a b = azAdd b a := by
  cases a <;> cases b <;> simp [azAdd]
  omega

private theorem azMul_add_distrib_left (a b c : AZ) :
    azMul a (azAdd b c) = azAdd (azMul a b) (azMul a c) := by
  cases a <;> cases b <;> cases c <;> simp [azMul, azAdd]
  omega

private theorem azMul_add_distrib_right (a b c : AZ) :
    azMul (azAdd a b) c = azAdd (azMul a c) (azMul b c) := by
  cases a <;> cases b <;> cases c <;> simp [azMul, azAdd]
  omega

private theorem azMul_assoc (a b c : AZ) : azMul (azMul a b) c = azMul a (azMul b c) := by
  cases a <;> cases b <;> cases c <;> simp [azMul, Int.add_assoc]

private def ShapeArcticInt (d : Nat) (M : List (List AZ)) (v : List AZ) : Prop :=
  M.length = d ∧ (∀ r ∈ M, r.length = d) ∧ v.length = d

private theorem shapeArcticInt_of_check {d : Nat} {M : List (List AZ)} {v : List AZ}
    (h : checkShapeArcticInt d M v = true) : ShapeArcticInt d M v := by
  unfold checkShapeArcticInt at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1.1, fun r hr => h.1.2 r hr, h.2⟩

private theorem azVecAdd_length {u v : List AZ} {d : Nat}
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

private theorem azZeroVec_length (d : Nat) : (azZeroVec d).length = d := by
  simp [azZeroVec]

private theorem azZeroVec_succ (d : Nat) : azZeroVec (d + 1) = none :: azZeroVec d := rfl

private theorem azStartVec_length {d : Nat} (hd : 1 ≤ d) : (arcticIntStartVec d).length = d := by
  simp only [arcticIntStartVec, List.length_cons, azZeroVec_length]
  omega

private theorem azRowMatMul_length (d : Nat) (r : List AZ) (B : List (List AZ))
    (hB : ∀ row ∈ B, row.length = d) : (azRowMatMul d r B).length = d := by
  induction r generalizing B with
  | nil => simp [azRowMatMul, azZeroVec_length]
  | cons c cs ih =>
    cases B with
    | nil => simp [azRowMatMul, azZeroVec_length]
    | cons row rows =>
      simp only [azRowMatMul]
      apply azVecAdd_length
      · simp [azScaleVec]; exact hB row (by simp)
      · exact ih rows (fun r' hr' => hB r' (by simp [hr']))

private theorem shapeArcticInt_idMat (d : Nat) : ShapeArcticInt d (azIdMat d) (azZeroVec d) := by
  refine ⟨?_, ?_, azZeroVec_length d⟩
  · induction d with
    | zero => simp [azIdMat]
    | succ d ih => simp [azIdMat, ih]
  · induction d with
    | zero => simp [azIdMat]
    | succ d ih =>
      intro r hr
      simp only [azIdMat, List.mem_cons, List.mem_map] at hr
      rcases hr with rfl | ⟨r', hr', rfl⟩
      · simp [azZeroVec_length]
      · simp [ih r' hr']

private theorem shapeArcticInt_compose {d : Nat} {M1 M2 : List (List AZ)} {v1 v2 : List AZ}
    (h1 : ShapeArcticInt d M1 v1) (h2 : ShapeArcticInt d M2 v2) :
    ShapeArcticInt d (composeArcticIntAffine d (M1, v1) (M2, v2)).1
                     (composeArcticIntAffine d (M1, v1) (M2, v2)).2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [composeArcticIntAffine, azMatMul, h1.1]
  · intro r hr
    simp only [composeArcticIntAffine, azMatMul, List.mem_map] at hr
    rcases hr with ⟨row, _, rfl⟩
    exact azRowMatMul_length d row M2 h2.2.1
  · simp only [composeArcticIntAffine]
    apply azVecAdd_length
    · simp [azMatVecMul]; exact h1.1
    · exact h1.2.2

private theorem shapeArcticInt_eval {Sym : Type} (cert : ArcticIntCert Sym)
    (hall : ∀ σ : Sym, ShapeArcticInt cert.dim (cert.interp σ).1 (cert.interp σ).2)
    (s : List Sym) :
    ShapeArcticInt cert.dim (evalArcticIntAffine cert s).1 (evalArcticIntAffine cert s).2 := by
  match s with
  | [] => exact shapeArcticInt_idMat cert.dim
  | [σ] => exact hall σ
  | σ :: τ :: rest =>
    exact shapeArcticInt_compose (hall σ) (shapeArcticInt_eval cert hall (τ :: rest))

private theorem azDotProd_zeroVec (d : Nat) (x : List AZ) : azDotProd (azZeroVec d) x = none := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    cases x with
    | nil => rfl
    | cons a as =>
      rw [azZeroVec_succ, azDotProd, ih as]
      simp [azMul, azAdd]

private theorem azVecAdd_zeroVec_right (u : List AZ) : azVecAdd u (azZeroVec u.length) = u := by
  induction u with
  | nil => rfl
  | cons a as ih =>
    change azVecAdd (a :: as) (azZeroVec (as.length + 1)) = a :: as
    rw [azZeroVec_succ, azVecAdd, ih]
    cases a <;> simp [azAdd]

private theorem azDotProd_azVecAdd_left {u w x : List AZ} (huw : u.length = w.length) :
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
        simp only [azVecAdd, azDotProd, ih huw', azMul_add_distrib_right]
        rw [azAdd_assoc, azAdd_assoc]
        congr 1
        rw [← azAdd_assoc, azAdd_comm (azMul b c), azAdd_assoc]

private theorem azDotProd_azVecAdd_right {r u w : List AZ} (huw : u.length = w.length) :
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
        simp only [azVecAdd, azDotProd, ih huw', azMul_add_distrib_left]
        rw [azAdd_assoc, azAdd_assoc]
        congr 1
        rw [← azAdd_assoc, azAdd_comm (azMul a c), azAdd_assoc]

private theorem azDotProd_azScaleVec (c : AZ) (r x : List AZ) :
    azDotProd (azScaleVec c r) x = azMul c (azDotProd r x) := by
  induction r generalizing x with
  | nil => simp [azScaleVec, azDotProd, azMul]
  | cons a as ih =>
    cases x with
    | nil => simp [azScaleVec, azDotProd, azMul]
    | cons b bs =>
      simp only [azScaleVec, List.map_cons, azDotProd]
      rw [← azScaleVec, ih bs, azMul_add_distrib_left, azMul_assoc]

private theorem azVecAdd_assoc (u v w : List AZ) :
    azVecAdd (azVecAdd u v) w = azVecAdd u (azVecAdd v w) := by
  induction u generalizing v w with
  | nil => simp [azVecAdd]
  | cons a as ih =>
    cases v with
    | nil => simp [azVecAdd]
    | cons b bs =>
      cases w with
      | nil => simp [azVecAdd]
      | cons c cs => simp [azVecAdd, azAdd_assoc, ih bs cs]

private theorem azMatVecMul_idMat (d : Nat) (x : List AZ) (hx : x.length = d) :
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
      · simp only [azDotProd, azDotProd_zeroVec]
        cases a <;> simp [azMul, azAdd]
      · have : (List.map (fun x => azDotProd (none :: x) (a :: as)) (azIdMat d)) =
            azMatVecMul (azIdMat d) as := by
          simp [azMatVecMul, azDotProd, azMul, azAdd]
        rw [this]
        exact ih as hx'

private theorem azMatVecMul_vecAdd {M : List (List AZ)} {u w : List AZ}
    (huw : u.length = w.length) :
    azMatVecMul M (azVecAdd u w) = azVecAdd (azMatVecMul M u) (azMatVecMul M w) := by
  induction M with
  | nil => simp [azMatVecMul, azVecAdd]
  | cons row rows ih =>
    change azDotProd row (azVecAdd u w) :: azMatVecMul rows (azVecAdd u w) =
      azAdd (azDotProd row u) (azDotProd row w) :: azVecAdd (azMatVecMul rows u) (azMatVecMul rows w)
    rw [azDotProd_azVecAdd_right huw, ih]

private theorem azDotProd_rowMatMul (d : Nat) (r : List AZ) (B : List (List AZ))
    (x : List AZ) (hB : ∀ row ∈ B, row.length = d) :
    azDotProd (azRowMatMul d r B) x = azDotProd r (azMatVecMul B x) := by
  induction r generalizing B with
  | nil => simp [azRowMatMul, azDotProd_zeroVec, azDotProd]
  | cons c cs ih =>
    cases B with
    | nil => simp [azRowMatMul, azDotProd_zeroVec, azMatVecMul, azDotProd]
    | cons row rows =>
      simp only [azRowMatMul, azMatVecMul, List.map_cons, azDotProd]
      have hlen : (azScaleVec c row).length = (azRowMatMul d cs rows).length := by
        simp [azScaleVec, hB row (by simp), azRowMatMul_length d cs rows (fun r' hr' => hB r' (by simp [hr']))]
      rw [azDotProd_azVecAdd_left hlen, azDotProd_azScaleVec, ih rows (fun r' hr' => hB r' (by simp [hr']))]
      rfl

private theorem azMatVecMul_matMul (d : Nat) (A B : List (List AZ)) (x : List AZ)
    (hB : ∀ row ∈ B, row.length = d) :
    azMatVecMul (azMatMul d A B) x = azMatVecMul A (azMatVecMul B x) := by
  induction A with
  | nil => simp [azMatMul, azMatVecMul]
  | cons row rows ih =>
    change azDotProd (azRowMatMul d row B) x :: azMatVecMul (azMatMul d rows B) x =
      azDotProd row (azMatVecMul B x) :: azMatVecMul rows (azMatVecMul B x)
    rw [azDotProd_rowMatMul d row B x hB, ih]

private theorem applyArcticIntAffine_compose {d : Nat} {M1 M2 : List (List AZ)} {v1 v2 x : List AZ}
    (h2 : ShapeArcticInt d M2 v2) :
    applyArcticIntAffine (composeArcticIntAffine d (M1, v1) (M2, v2)) x =
      applyArcticIntAffine (M1, v1) (applyArcticIntAffine (M2, v2) x) := by
  simp only [applyArcticIntAffine, composeArcticIntAffine]
  rw [azMatVecMul_matMul d M1 M2 x h2.2.1]
  have hlen : (azMatVecMul M2 x).length = v2.length := by
    simp [azMatVecMul, h2.1, h2.2.2]
  rw [azMatVecMul_vecAdd hlen, azVecAdd_assoc]

private theorem evalArcticIntStr_length {Sym : Type} (cert : ArcticIntCert Sym)
    (hall : ∀ σ : Sym, ShapeArcticInt cert.dim (cert.interp σ).1 (cert.interp σ).2)
    (s : List Sym) {x : List AZ} (hx : x.length = cert.dim) :
    (evalArcticIntStr cert s x).length = cert.dim := by
  induction s with
  | nil => simpa [evalArcticIntStr] using hx
  | cons σ rest _ =>
    simp only [evalArcticIntStr, List.foldr_cons]
    apply azVecAdd_length
    · simp [azMatVecMul]; exact (hall σ).1
    · exact (hall σ).2.2

private theorem applyArcticIntAffine_eval {Sym : Type} (cert : ArcticIntCert Sym)
    (hall : ∀ σ : Sym, ShapeArcticInt cert.dim (cert.interp σ).1 (cert.interp σ).2)
    (s : List Sym) {x : List AZ} (hx : x.length = cert.dim) :
    applyArcticIntAffine (evalArcticIntAffine cert s) x = evalArcticIntStr cert s x := by
  match s with
  | [] =>
    simp only [evalArcticIntAffine, applyArcticIntAffine, evalArcticIntStr, List.foldr_nil]
    rw [azMatVecMul_idMat cert.dim x hx, ← hx, azVecAdd_zeroVec_right]
  | [σ] => rfl
  | σ :: τ :: rest =>
    have h2 : ShapeArcticInt cert.dim (evalArcticIntAffine cert (τ :: rest)).1
        (evalArcticIntAffine cert (τ :: rest)).2 :=
      shapeArcticInt_eval cert hall (τ :: rest)
    have ih := applyArcticIntAffine_eval cert hall (τ :: rest) hx
    simp only [evalArcticIntAffine]
    rw [applyArcticIntAffine_compose h2, ih]
    rfl

private theorem evalArcticIntStr_append {Sym : Type} (cert : ArcticIntCert Sym)
    (p q : List Sym) (x : List AZ) :
    evalArcticIntStr cert (p ++ q) x = evalArcticIntStr cert p (evalArcticIntStr cert q x) := by
  simp [evalArcticIntStr, List.foldr_append]

private theorem evalArcticIntStr_cons {Sym : Type} (cert : ArcticIntCert Sym)
    (σ : Sym) (rest : List Sym) (x : List AZ) :
    evalArcticIntStr cert (σ :: rest) x =
      applyArcticIntAffine (cert.interp σ) (evalArcticIntStr cert rest x) := rfl

private theorem azLe_refl (a : AZ) : azLe a a = true := by
  cases a <;> simp [azLe]

private theorem azAdd_mono_le {a1 a2 b1 b2 : AZ}
    (ha : azLe a1 a2 = true) (hb : azLe b1 b2 = true) :
    azLe (azAdd a1 b1) (azAdd a2 b2) = true := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp [azLe, azAdd] at ha hb ⊢ <;> omega

private theorem azMul_mono_le_left {a1 a2 c : AZ} (ha : azLe a1 a2 = true) :
    azLe (azMul a1 c) (azMul a2 c) = true := by
  cases a1 <;> cases a2 <;> cases c <;> simp [azLe, azMul] at ha ⊢ <;> omega

private theorem azMul_mono_le_right {a c1 c2 : AZ} (hc : azLe c1 c2 = true) :
    azLe (azMul a c1) (azMul a c2) = true := by
  cases a <;> cases c1 <;> cases c2 <;> simp [azLe, azMul] at hc ⊢ <;> omega

private theorem azAdd_mono_gtgt {a1 a2 b1 b2 : AZ}
    (ha : azGtGt a1 a2 = true) (hb : azGtGt b1 b2 = true) :
    azGtGt (azAdd a1 b1) (azAdd a2 b2) = true := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp [azGtGt, azAdd] at ha hb ⊢ <;> omega

private theorem azMul_mono_gtgt_left {a1 a2 c : AZ} (ha : azGtGt a1 a2 = true) :
    azGtGt (azMul a1 c) (azMul a2 c) = true := by
  cases a1 <;> cases a2 <;> cases c <;> simp [azGtGt, azMul] at ha ⊢ <;> omega

private theorem azVecLe_refl (u : List AZ) : azVecLe u u = true := by
  induction u with
  | nil => rfl
  | cons a as ih => simp [azVecLe, azLe_refl, ih]

private theorem azDotProd_mono_le_left {r1 r2 : List AZ} (x : List AZ)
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
        exact azAdd_mono_le (azMul_mono_le_left h.1) (ih cs h.2)

private theorem azDotProd_mono_le_right {r u v : List AZ} (h : azVecLe u v = true) :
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
        exact azAdd_mono_le (azMul_mono_le_right h.1) (ih h.2)

private theorem azDotProd_mono_gtgt_left {r1 r2 : List AZ} (x : List AZ)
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
        exact azAdd_mono_gtgt (azMul_mono_gtgt_left h.1) (ih cs h.2)

private theorem azVecLe_vecAdd {u1 u2 v1 v2 : List AZ}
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
          exact ⟨azAdd_mono_le hu.1 hv.1, ih hu.2 hv.2⟩

private theorem azVecGtGt_vecAdd {u1 u2 v1 v2 : List AZ}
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
          exact ⟨azAdd_mono_gtgt hu.1 hv.1, ih hu.2 hv.2⟩

private theorem azVecLe_matVecMul_left {M1 M2 : List (List AZ)} {x : List AZ}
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
      exact ⟨azDotProd_mono_le_left x hM.1, ih hM.2⟩

private theorem azVecLe_matVecMul_right {M : List (List AZ)} {u v : List AZ}
    (huv : azVecLe u v = true) :
    azVecLe (azMatVecMul M u) (azMatVecMul M v) = true := by
  induction M with
  | nil => simp [azMatVecMul, azVecLe]
  | cons row rows ih =>
    simp only [azMatVecMul, List.map_cons, azVecLe, Bool.and_eq_true]
    exact ⟨azDotProd_mono_le_right huv, ih⟩

private theorem azVecGtGt_matVecMul_left {M1 M2 : List (List AZ)} {x : List AZ}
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
      exact ⟨azDotProd_mono_gtgt_left x hM.1, ih hM.2⟩

private theorem evalArcticIntStr_mono_weak {Sym : Type} (cert : ArcticIntCert Sym)
    (p : List Sym) {u v : List AZ} (huv : azVecLe u v = true) :
    azVecLe (evalArcticIntStr cert p u) (evalArcticIntStr cert p v) = true := by
  induction p with
  | nil => exact huv
  | cons σ rest ih =>
    simp only [evalArcticIntStr, List.foldr_cons]
    exact azVecLe_vecAdd (azVecLe_matVecMul_right ih) (azVecLe_refl _)

private theorem evalArcticIntStr_rule_weak {Sym : Type} (cert : ArcticIntCert Sym)
    (hall : ∀ σ : Sym, ShapeArcticInt cert.dim (cert.interp σ).1 (cert.interp σ).2)
    {r : Rule Sym} (hr : checkArcticIntRuleWeak cert r = true)
    {x : List AZ} (hx : x.length = cert.dim) :
    azVecLe (evalArcticIntStr cert r.rhs x) (evalArcticIntStr cert r.lhs x) = true := by
  unfold checkArcticIntRuleWeak at hr
  simp only [Bool.and_eq_true] at hr
  rw [← applyArcticIntAffine_eval cert hall r.rhs hx,
      ← applyArcticIntAffine_eval cert hall r.lhs hx]
  exact azVecLe_vecAdd (azVecLe_matVecMul_left hr.1) hr.2

private theorem evalArcticIntStr_rule_strict {Sym : Type} (cert : ArcticIntCert Sym)
    (hall : ∀ σ : Sym, ShapeArcticInt cert.dim (cert.interp σ).1 (cert.interp σ).2)
    {r : Rule Sym} (hr : checkArcticIntRuleStrict cert r = true)
    {x : List AZ} (hx : x.length = cert.dim) :
    azVecGtGt (evalArcticIntStr cert r.lhs x) (evalArcticIntStr cert r.rhs x) = true := by
  unfold checkArcticIntRuleStrict at hr
  simp only [Bool.and_eq_true] at hr
  rw [← applyArcticIntAffine_eval cert hall r.lhs hx,
      ← applyArcticIntAffine_eval cert hall r.rhs hx]
  exact azVecGtGt_vecAdd (azVecGtGt_matVecMul_left hr.1) hr.2

private theorem azAdd_nonneg_left {a b : AZ} (ha : azNonneg a = true) :
    azNonneg (azAdd a b) = true := by
  cases a <;> cases b <;> simp [azNonneg, azAdd] at ha ⊢ <;> omega

private theorem azAdd_nonneg_right {a b : AZ} (hb : azNonneg b = true) :
    azNonneg (azAdd a b) = true := by
  cases a <;> cases b <;> simp [azNonneg, azAdd] at hb ⊢ <;> omega

private theorem azMul_nonneg {a b : AZ} (ha : azNonneg a = true) (hb : azNonneg b = true) :
    azNonneg (azMul a b) = true := by
  cases a <;> cases b <;> simp [azNonneg, azMul] at ha hb ⊢ <;> omega

private theorem evalArcticIntStr_head_nonneg {Sym : Type} (cert : ArcticIntCert Sym)
    (hdim : 1 ≤ cert.dim)
    (hall : ∀ σ : Sym, ShapeArcticInt cert.dim (cert.interp σ).1 (cert.interp σ).2)
    (hpos : ∀ σ : Sym, arcticIntTopLeftNonneg (cert.interp σ).1 = true ∨
      arcticIntHeadNonneg (cert.interp σ).2 = true)
    (s : List Sym) {x : List AZ} (hx : arcticIntHeadNonneg x = true) :
    arcticIntHeadNonneg (evalArcticIntStr cert s x) = true := by
  induction s with
  | nil => simpa [evalArcticIntStr] using hx
  | cons σ rest ih =>
    rw [evalArcticIntStr_cons]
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
              apply azAdd_nonneg_left
              simp only [azDotProd]
              exact azAdd_nonneg_left (azMul_nonneg hm ih)
        · rw [hv_eq] at hv
          simp only [arcticIntHeadNonneg] at hv
          exact azAdd_nonneg_right hv

private theorem azVecLe_head_rank {u v : List AZ} (h : azVecLe u v = true) :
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

private theorem azVecGtGt_head_rank {u v : List AZ}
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

theorem arctic_int_rel_top_sound {Sym : Type} (cert : ArcticIntCert Sym) (syms : List Sym)
    (R1 R2 : SRS Sym) (h_all : ∀ σ : Sym, σ ∈ syms)
    (h : checkArcticIntRelTop cert syms R1 R2 = true) : RelTopSN R1 R2 := by
  unfold checkArcticIntRelTop arcticIntWeaklyMonotone at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hdim, hsyms⟩, hR1⟩, hR2⟩ := h
  have hshape : ∀ σ : Sym, ShapeArcticInt cert.dim (cert.interp σ).1 (cert.interp σ).2 := by
    intro σ
    exact shapeArcticInt_of_check ((hsyms σ (h_all σ)).1)
  have hpos : ∀ σ : Sym, arcticIntTopLeftNonneg (cert.interp σ).1 = true ∨
      arcticIntHeadNonneg (cert.interp σ).2 = true := by
    intro σ
    simpa [Bool.or_eq_true] using (hsyms σ (h_all σ)).2
  intro f hstep hinf
  let x0 := arcticIntStartVec cert.dim
  have hx0 : x0.length = cert.dim := azStartVec_length hdim
  have hx0_nn : arcticIntHeadNonneg x0 = true := by
    simp [x0, arcticIntStartVec, arcticIntHeadNonneg, azNonneg]
  let φ : Nat → Nat := fun i => azHeadRank (evalArcticIntStr cert (f i) x0)
  apply no_inf_dec_nat φ
  · intro i
    rcases hstep i with h1 | h2
    · rcases topStep_iff.mp h1 with ⟨q, r, hr, hfi, hfi1⟩
      have hy : (evalArcticIntStr cert q x0).length = cert.dim :=
        evalArcticIntStr_length cert hshape q hx0
      have hgt := evalArcticIntStr_rule_strict cert hshape (hR1 r hr) hy
      have hnn : arcticIntHeadNonneg (evalArcticIntStr cert (f i) x0) = true :=
        evalArcticIntStr_head_nonneg cert hdim hshape hpos (f i) hx0_nn
      change azHeadRank (evalArcticIntStr cert (f (i + 1)) x0) ≤
        azHeadRank (evalArcticIntStr cert (f i) x0)
      rw [hfi] at hnn ⊢
      rw [hfi1]
      simp only [evalArcticIntStr_append] at hnn ⊢
      exact Nat.le_of_lt (azVecGtGt_head_rank hnn hgt)
    · rcases step_iff.mp h2 with ⟨p, q, r, hr, hfi, hfi1⟩
      have hy : (evalArcticIntStr cert q x0).length = cert.dim :=
        evalArcticIntStr_length cert hshape q hx0
      have hle := evalArcticIntStr_rule_weak cert hshape (hR2 r hr) hy
      have hle' := evalArcticIntStr_mono_weak cert p hle
      change azHeadRank (evalArcticIntStr cert (f (i + 1)) x0) ≤
        azHeadRank (evalArcticIntStr cert (f i) x0)
      rw [hfi, hfi1]
      simp only [List.append_assoc, evalArcticIntStr_append]
      exact azVecLe_head_rank hle'
  · intro k
    obtain ⟨i, hki, h1⟩ := hinf k
    refine ⟨i, hki, ?_⟩
    rcases topStep_iff.mp h1 with ⟨q, r, hr, hfi, hfi1⟩
    have hy : (evalArcticIntStr cert q x0).length = cert.dim :=
      evalArcticIntStr_length cert hshape q hx0
    have hgt := evalArcticIntStr_rule_strict cert hshape (hR1 r hr) hy
    have hnn : arcticIntHeadNonneg (evalArcticIntStr cert (f i) x0) = true :=
      evalArcticIntStr_head_nonneg cert hdim hshape hpos (f i) hx0_nn
    change azHeadRank (evalArcticIntStr cert (f (i + 1)) x0) <
      azHeadRank (evalArcticIntStr cert (f i) x0)
    rw [hfi] at hnn ⊢
    rw [hfi1]
    simp only [evalArcticIntStr_append] at hnn ⊢
    exact azVecGtGt_head_rank hnn hgt

/-! ## 5. Semantic Labelling -/

structure SemanticModel (Sym Lab : Type) where
  act : Sym → Lab → Lab

def evalState {Sym Lab : Type} (act : Sym → Lab → Lab) (s : List Sym) (q : Lab) : Lab :=
  s.foldl (fun acc σ => act σ acc) q

def labelStr {Sym Lab : Type} (act : Sym → Lab → Lab) (q : Lab) :
    List Sym → List (Sym × Lab)
  | [] => []
  | σ :: rest => (σ, q) :: labelStr act (act σ q) rest

def labelSRS {Sym Lab : Type} (act : Sym → Lab → Lab) (qs : List Lab)
    (R : SRS Sym) : SRS (Sym × Lab) :=
  R.flatMap (fun r => qs.map (fun q =>
    { lhs := labelStr act q r.lhs, rhs := labelStr act q r.rhs }))

def checkSemanticModel {Sym Lab : Type} [DecidableEq Lab]
    (act : Sym → Lab → Lab) (qs : List Lab) (R : SRS Sym) : Bool :=
  R.all (fun r => qs.all (fun q => decide (evalState act r.lhs q = evalState act r.rhs q)))

private theorem labelStr_append {Sym Lab : Type} (act : Sym → Lab → Lab)
    (q : Lab) (p t : List Sym) :
    labelStr act q (p ++ t) = labelStr act q p ++ labelStr act (evalState act p q) t := by
  induction p generalizing q with
  | nil => rfl
  | cons σ rest ih =>
    simp [labelStr, evalState, ih (act σ q)]

private theorem step_labelStr {Sym Lab : Type} (act : Sym → Lab → Lab) (qs : List Lab)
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

theorem relSN_of_semantic_label {Sym Lab : Type} [DecidableEq Lab]
    (act : Sym → Lab → Lab) (qs : List Lab) (R1 R2 : SRS Sym)
    (hne : qs ≠ []) (hcov : ∀ q : Lab, q ∈ qs)
    (hchk : checkSemanticModel act qs (R1 ++ R2) = true)
    (hrel : RelSN (labelSRS act qs R1) (labelSRS act qs R2)) : RelSN R1 R2 := by
  cases hqs : qs with
  | nil => exact False.elim (hne hqs)
  | cons q0 _ =>
    unfold checkSemanticModel at hchk
    simp only [List.all_append, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
    have hm1 : ∀ r ∈ R1, ∀ q : Lab, evalState act r.lhs q = evalState act r.rhs q :=
      fun r hr q => hchk.1 r hr q (hqs ▸ hcov q)
    have hm2 : ∀ r ∈ R2, ∀ q : Lab, evalState act r.lhs q = evalState act r.rhs q :=
      fun r hr q => hchk.2 r hr q (hqs ▸ hcov q)
    intro f hstep hinf
    refine hrel (fun i => labelStr act q0 (f i)) ?_ ?_
    · intro i
      rcases hstep i with h1 | h2
      · exact Or.inl (step_labelStr act qs R1 (hqs ▸ hcov) hm1 q0 h1)
      · exact Or.inr (step_labelStr act qs R2 (hqs ▸ hcov) hm2 q0 h2)
    · intro k
      obtain ⟨i, hki, h1⟩ := hinf k
      exact ⟨i, hki, step_labelStr act qs R1 (hqs ▸ hcov) hm1 q0 h1⟩

theorem sn_of_semantic_label {Sym Lab : Type} [DecidableEq Lab]
    (act : Sym → Lab → Lab) (qs : List Lab) (R : SRS Sym)
    (hne : qs ≠ []) (hcov : ∀ q : Lab, q ∈ qs)
    (hchk : checkSemanticModel act qs R = true)
    (hsn : SN (labelSRS act qs R)) : SN R := by
  cases hqs : qs with
  | nil => exact False.elim (hne hqs)
  | cons q0 _ =>
    unfold checkSemanticModel at hchk
    simp only [List.all_eq_true, decide_eq_true_eq] at hchk
    have hm : ∀ r ∈ R, ∀ q : Lab, evalState act r.lhs q = evalState act r.rhs q :=
      fun r hr q => hchk r hr q (hqs ▸ hcov q)
    intro s0 _ ⟨f, hf0, hstep⟩
    exact hsn (labelStr act q0 s0) True.intro
      ⟨fun i => labelStr act q0 (f i), by simp [hf0],
       fun i => step_labelStr act qs R (hqs ▸ hcov) hm q0 (hstep i)⟩

end CollatzResearch
