import CollatzResearch.Core
import CollatzResearch.SRSCore
import CollatzResearch.MatrixInterpretation
import CollatzResearch.CollatzSRS
import CollatzResearch.Stage12Certificates
import CollatzResearch.Stage13NewCerts
import CollatzResearch.Stage13Visitation
import CollatzResearch.Stage13HumanProofs

/-!
# Stage 13 Certified Rewriting Proofs (`Stage13Certificates.lean`)

Pure-`Init` Lean `v4.14.0` end-to-end kernel-verified certificates and theorems for Stage 13:
1. **R1 Proved Targets & End-to-End Arithmetic Bridges**:
   - `TOdd8_no1_7` (`sn_TOdd8_no1_7`, 7-step DP arctic cert) +
     `todd8_no1_7_convergent_certified` (proved from `sn_TOdd8_no1_7`).
   - `S_without_3` (`sn_S_without_3`, `B_over_DA` + `DA`) +
     `s_without_3_avoiding_convergent` (proved from `sn_S_without_3`).
   - `S_without_8` (`sn_S_without_8`, `D_over_X` + `X`) +
     `s_without_8_avoiding_convergent` (proved from `sn_S_without_8`).
2. **R2 Visitation-Theorem Frontier (`M ∈ {8, 12, 16, 24, 32, 36, 48, 72, 96}`)**:
   - For all 9 frontier moduli: `vt_M<M>_orbit`, `sn_vt_M<M>`, and control falsity
     (`not_sn_TMinus_vt_M<M>`, `not_sn_FiveNPlus1_vt_M<M>`).
3. **R3 New Certificate Class Showcase Theorems**:
   - SAT-discovered non-congruence `SemanticModel` (`r3_sem_W_prime_sn`,
     `r3_sem_T_without_0_sn` with `break_tminus`),
   - Sparse `BlockTriNatCert` `d = 10` (`r3_bt_T_without_0_relSN`, `sn_T_without_0_of_blockTriNat`),
   - Sparse `BlockTriArcticCert` `d = 8` (`r3_bt_arctic_z086_sn`),
   - Extended `ℤ`-Arctic `ArcticIntCert` (`r3_az_z086_sn`).
-/

namespace CollatzResearch

/-! ## 1. R1 Proved Targets (`TOdd8_no1_7`, `S_without_3`, `S_without_8`) -/

def TOdd8_no1_7_rules : SRS Sym :=
  TOdd8_rules.filter (fun r =>
    !decide (r = { lhs := [.f, .f, .t, .rmark], rhs := [.d0, .t, .f, .rmark] }) &&
    !decide (r = { lhs := [.t, .t, .t, .rmark], rhs := [.d2, .t, .t, .rmark] }))

def DS_rules : SRS Sym :=
  [ { lhs := [.f, .f, .rmark], rhs := [.d0, .rmark] }
  , { lhs := [.t, .f, .rmark], rhs := [.rmark] }
  , { lhs := [.t, .rmark], rhs := [.d2, .rmark] }
  ]

def S_rules : SRS Sym := DS_rules ++ X_rules

def S_without_3_rules : SRS Sym :=
  S_rules.filter (fun r => !decide (r = { lhs := [.f, .d0], rhs := [.d0, .f] }))

def S_without_8_rules : SRS Sym :=
  S_rules.filter (fun r => !decide (r = { lhs := [.t, .d2], rhs := [.d2, .t] }))

/-! ### 1a. `TOdd8_no1_7` Lean Certificate -/

def s13_TOdd8_no1_7_rules : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.f, Sym.t, Sym.t, Sym.rmark], rhs := [Sym.d1, Sym.f, Sym.t, Sym.rmark] },
    { lhs := [Sym.t, Sym.f, Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.f, Sym.f, Sym.rmark] },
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

private theorem s13_TOdd8_no1_7_relTopSN_step {Sym : Type} {T S R W : SRS Sym}
    (hT : RelTopSN T (S ++ W)) (hcov : ∀ r ∈ R, r ∈ T ∨ r ∈ S) (hSW : RelTopSN S W) : RelTopSN R W := by
  intro f hstep hinfR
  have hsplitR : ∀ {a b}, TopStep R a b → TopStep T a b ∨ Step (S ++ W) a b := by
    intro a b hab
    cases hab with
    | mk q r hr =>
      rcases hcov r hr with h1 | h2
      · exact Or.inl (TopStep.mk q r h1)
      · exact Or.inr (Step.mk [] q r (List.mem_append_left W h2))
  have hsplit : ∀ i, TopStep T (f i) (f (i + 1)) ∨ Step (S ++ W) (f i) (f (i + 1)) := by
    intro i
    rcases hstep i with hR | hW
    · exact hsplitR hR
    · exact Or.inr (Step.mono (fun _ hr => List.mem_append_right S hr) hW)
  classical
  by_cases hinfT : ∀ k, ∃ i, k ≤ i ∧ TopStep T (f i) (f (i + 1))
  · exact hT f hsplit hinfT
  · have hfinT : ∃ k, ∀ i, k ≤ i → ¬ TopStep T (f i) (f (i + 1)) :=
      Classical.byContradiction fun hno =>
        hinfT fun k => Classical.byContradiction fun hn => hno ⟨k, fun i hi ht => hn ⟨i, hi, ht⟩⟩
    obtain ⟨k, hk⟩ := hfinT
    have hnot : ∀ {a b}, TopStep R a b → ¬ TopStep T a b → TopStep S a b := by
      intro a b hab hnt
      cases hab with
      | mk q r hr =>
        rcases hcov r hr with h1 | h2
        · exact False.elim (hnt (TopStep.mk q r h1))
        · exact TopStep.mk q r h2
    let g : Nat → List Sym := fun i => f (k + i)
    have hstepSW : ∀ i, TopStep S (g i) (g (i + 1)) ∨ Step W (g i) (g (i + 1)) := by
      intro i
      rcases hstep (k + i) with hRi | hWi
      · exact Or.inl (hnot hRi (hk (k + i) (Nat.le_add_right k i)))
      · exact Or.inr (by simpa [g, Nat.add_assoc] using hWi)
    have hinfS : ∀ m, ∃ i, m ≤ i ∧ TopStep S (g i) (g (i + 1)) := by
      intro m
      obtain ⟨i, hki, hRi⟩ := hinfR (k + m)
      have hnotT := hk i (Nat.le_trans (Nat.le_add_right k m) hki)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hki
      refine ⟨m + d, Nat.le_add_right m d, ?_⟩
      simpa [g, hd, Nat.add_assoc] using hnot hRi hnotT
    exact hSW g hstepSW hinfS

def s13_TOdd8_no1_7_dpSyms : List (DPSym Sym) := allSyms.flatMap (fun s => [(s, false), (s, true)])

theorem s13_TOdd8_no1_7_dpSyms_complete : ∀ σ : DPSym Sym, σ ∈ s13_TOdd8_no1_7_dpSyms := by
  intro ⟨s, b⟩; simp [s13_TOdd8_no1_7_dpSyms, List.mem_flatMap]; refine ⟨s, allSyms_complete s, by cases b <;> simp⟩

def s13_TOdd8_no1_7_dp_weak : SRS (DPSym Sym) := [{ lhs := [(Sym.f, false), (Sym.rmark, false)], rhs := [(Sym.rmark, false)] }, { lhs := [(Sym.f, false), (Sym.t, false), (Sym.t, false), (Sym.rmark, false)], rhs := [(Sym.d1, false), (Sym.f, false), (Sym.t, false), (Sym.rmark, false)] }, { lhs := [(Sym.t, false), (Sym.f, false), (Sym.t, false), (Sym.rmark, false)], rhs := [(Sym.d2, false), (Sym.f, false), (Sym.f, false), (Sym.rmark, false)] }, { lhs := [(Sym.f, false), (Sym.d0, false)], rhs := [(Sym.d0, false), (Sym.f, false)] }, { lhs := [(Sym.f, false), (Sym.d1, false)], rhs := [(Sym.d0, false), (Sym.t, false)] }, { lhs := [(Sym.f, false), (Sym.d2, false)], rhs := [(Sym.d1, false), (Sym.f, false)] }, { lhs := [(Sym.t, false), (Sym.d0, false)], rhs := [(Sym.d1, false), (Sym.t, false)] }, { lhs := [(Sym.t, false), (Sym.d1, false)], rhs := [(Sym.d2, false), (Sym.f, false)] }, { lhs := [(Sym.t, false), (Sym.d2, false)], rhs := [(Sym.d2, false), (Sym.t, false)] }, { lhs := [(Sym.lmark, false), (Sym.d0, false)], rhs := [(Sym.lmark, false), (Sym.t, false)] }, { lhs := [(Sym.lmark, false), (Sym.d1, false)], rhs := [(Sym.lmark, false), (Sym.f, false), (Sym.f, false)] }, { lhs := [(Sym.lmark, false), (Sym.d2, false)], rhs := [(Sym.lmark, false), (Sym.f, false), (Sym.t, false)] }]

def s13_TOdd8_no1_7_dp_R_0 : SRS (DPSym Sym) := [{ lhs := [(Sym.f, true), (Sym.t, false), (Sym.t, false), (Sym.rmark, false)], rhs := [(Sym.f, true), (Sym.t, false), (Sym.rmark, false)] }, { lhs := [(Sym.f, true), (Sym.t, false), (Sym.t, false), (Sym.rmark, false)], rhs := [(Sym.t, true), (Sym.rmark, false)] }, { lhs := [(Sym.t, true), (Sym.f, false), (Sym.t, false), (Sym.rmark, false)], rhs := [(Sym.f, true), (Sym.f, false), (Sym.rmark, false)] }, { lhs := [(Sym.t, true), (Sym.f, false), (Sym.t, false), (Sym.rmark, false)], rhs := [(Sym.f, true), (Sym.rmark, false)] }, { lhs := [(Sym.f, true), (Sym.d0, false)], rhs := [(Sym.f, true)] }, { lhs := [(Sym.f, true), (Sym.d1, false)], rhs := [(Sym.t, true)] }, { lhs := [(Sym.f, true), (Sym.d2, false)], rhs := [(Sym.f, true)] }, { lhs := [(Sym.t, true), (Sym.d0, false)], rhs := [(Sym.t, true)] }, { lhs := [(Sym.t, true), (Sym.d1, false)], rhs := [(Sym.f, true)] }, { lhs := [(Sym.t, true), (Sym.d2, false)], rhs := [(Sym.t, true)] }, { lhs := [(Sym.lmark, true), (Sym.d0, false)], rhs := [(Sym.lmark, true), (Sym.t, false)] }, { lhs := [(Sym.lmark, true), (Sym.d0, false)], rhs := [(Sym.t, true)] }, { lhs := [(Sym.lmark, true), (Sym.d1, false)], rhs := [(Sym.lmark, true), (Sym.f, false), (Sym.f, false)] }, { lhs := [(Sym.lmark, true), (Sym.d1, false)], rhs := [(Sym.f, true), (Sym.f, false)] }, { lhs := [(Sym.lmark, true), (Sym.d1, false)], rhs := [(Sym.f, true)] }, { lhs := [(Sym.lmark, true), (Sym.d2, false)], rhs := [(Sym.lmark, true), (Sym.f, false), (Sym.t, false)] }, { lhs := [(Sym.lmark, true), (Sym.d2, false)], rhs := [(Sym.f, true), (Sym.t, false)] }, { lhs := [(Sym.lmark, true), (Sym.d2, false)], rhs := [(Sym.t, true)] }]

def s13_TOdd8_no1_7_dp_T_0 : SRS (DPSym Sym) := [{ lhs := [(Sym.lmark, true), (Sym.d0, false)], rhs := [(Sym.t, true)] }, { lhs := [(Sym.lmark, true), (Sym.d1, false)], rhs := [(Sym.f, true), (Sym.f, false)] }, { lhs := [(Sym.lmark, true), (Sym.d1, false)], rhs := [(Sym.f, true)] }, { lhs := [(Sym.lmark, true), (Sym.d2, false)], rhs := [(Sym.f, true), (Sym.t, false)] }, { lhs := [(Sym.lmark, true), (Sym.d2, false)], rhs := [(Sym.t, true)] }]
def s13_TOdd8_no1_7_dp_R_1 : SRS (DPSym Sym) := [{ lhs := [(Sym.f, true), (Sym.t, false), (Sym.t, false), (Sym.rmark, false)], rhs := [(Sym.f, true), (Sym.t, false), (Sym.rmark, false)] }, { lhs := [(Sym.f, true), (Sym.t, false), (Sym.t, false), (Sym.rmark, false)], rhs := [(Sym.t, true), (Sym.rmark, false)] }, { lhs := [(Sym.t, true), (Sym.f, false), (Sym.t, false), (Sym.rmark, false)], rhs := [(Sym.f, true), (Sym.f, false), (Sym.rmark, false)] }, { lhs := [(Sym.t, true), (Sym.f, false), (Sym.t, false), (Sym.rmark, false)], rhs := [(Sym.f, true), (Sym.rmark, false)] }, { lhs := [(Sym.f, true), (Sym.d0, false)], rhs := [(Sym.f, true)] }, { lhs := [(Sym.f, true), (Sym.d1, false)], rhs := [(Sym.t, true)] }, { lhs := [(Sym.f, true), (Sym.d2, false)], rhs := [(Sym.f, true)] }, { lhs := [(Sym.t, true), (Sym.d0, false)], rhs := [(Sym.t, true)] }, { lhs := [(Sym.t, true), (Sym.d1, false)], rhs := [(Sym.f, true)] }, { lhs := [(Sym.t, true), (Sym.d2, false)], rhs := [(Sym.t, true)] }, { lhs := [(Sym.lmark, true), (Sym.d0, false)], rhs := [(Sym.lmark, true), (Sym.t, false)] }, { lhs := [(Sym.lmark, true), (Sym.d1, false)], rhs := [(Sym.lmark, true), (Sym.f, false), (Sym.f, false)] }, { lhs := [(Sym.lmark, true), (Sym.d2, false)], rhs := [(Sym.lmark, true), (Sym.f, false), (Sym.t, false)] }]

def s13_TOdd8_no1_7_dp_cert_0 : ArcticRuleCert (DPSym Sym) where
  dim := 2
  interp :=
    fun
      | (Sym.f, false) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.f, true) => ([[none, none], [none, none]], [(some 0), none])
      | (Sym.t, false) => ([[none, none], [none, none]], [(some 0), none])
      | (Sym.t, true) => ([[none, none], [none, none]], [(some 0), none])
      | (Sym.d0, false) => ([[none, none], [none, none]], [(some 0), none])
      | (Sym.d0, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d1, false) => ([[none, none], [none, none]], [(some 0), none])
      | (Sym.d1, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d2, false) => ([[none, none], [none, none]], [(some 0), none])
      | (Sym.d2, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.lmark, false) => ([[none, none], [none, none]], [(some 0), none])
      | (Sym.lmark, true) => ([[none, none], [none, none]], [(some 1), none])
      | (Sym.rmark, false) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.rmark, true) => ([[(some 0), none], [none, (some 0)]], [none, none])

theorem s13_TOdd8_no1_7_dp_step_0_rel : RelTopSN s13_TOdd8_no1_7_dp_T_0 (s13_TOdd8_no1_7_dp_R_1 ++ s13_TOdd8_no1_7_dp_weak) := by
  exact arctic_matrix_rel_top_sound s13_TOdd8_no1_7_dp_cert_0 s13_TOdd8_no1_7_dpSyms s13_TOdd8_no1_7_dp_T_0 (s13_TOdd8_no1_7_dp_R_1 ++ s13_TOdd8_no1_7_dp_weak) s13_TOdd8_no1_7_dpSyms_complete (by decide)

def s13_TOdd8_no1_7_dp_T_1 : SRS (DPSym Sym) := [{ lhs := [(Sym.f, true), (Sym.t, false), (Sym.t, false), (Sym.rmark, false)], rhs := [(Sym.f, true), (Sym.t, false), (Sym.rmark, false)] }, { lhs := [(Sym.f, true), (Sym.t, false), (Sym.t, false), (Sym.rmark, false)], rhs := [(Sym.t, true), (Sym.rmark, false)] }, { lhs := [(Sym.t, true), (Sym.f, false), (Sym.t, false), (Sym.rmark, false)], rhs := [(Sym.f, true), (Sym.f, false), (Sym.rmark, false)] }, { lhs := [(Sym.t, true), (Sym.f, false), (Sym.t, false), (Sym.rmark, false)], rhs := [(Sym.f, true), (Sym.rmark, false)] }]
def s13_TOdd8_no1_7_dp_R_2 : SRS (DPSym Sym) := [{ lhs := [(Sym.f, true), (Sym.d0, false)], rhs := [(Sym.f, true)] }, { lhs := [(Sym.f, true), (Sym.d1, false)], rhs := [(Sym.t, true)] }, { lhs := [(Sym.f, true), (Sym.d2, false)], rhs := [(Sym.f, true)] }, { lhs := [(Sym.t, true), (Sym.d0, false)], rhs := [(Sym.t, true)] }, { lhs := [(Sym.t, true), (Sym.d1, false)], rhs := [(Sym.f, true)] }, { lhs := [(Sym.t, true), (Sym.d2, false)], rhs := [(Sym.t, true)] }, { lhs := [(Sym.lmark, true), (Sym.d0, false)], rhs := [(Sym.lmark, true), (Sym.t, false)] }, { lhs := [(Sym.lmark, true), (Sym.d1, false)], rhs := [(Sym.lmark, true), (Sym.f, false), (Sym.f, false)] }, { lhs := [(Sym.lmark, true), (Sym.d2, false)], rhs := [(Sym.lmark, true), (Sym.f, false), (Sym.t, false)] }]

def s13_TOdd8_no1_7_dp_cert_1 : ArcticRuleCert (DPSym Sym) where
  dim := 2
  interp :=
    fun
      | (Sym.f, false) => ([[(some 0), none], [none, (some 1)]], [none, none])
      | (Sym.f, true) => ([[none, (some 0)], [none, none]], [(some 0), none])
      | (Sym.t, false) => ([[(some 0), none], [none, (some 1)]], [none, none])
      | (Sym.t, true) => ([[none, (some 0)], [none, none]], [(some 0), none])
      | (Sym.d0, false) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d0, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d1, false) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d1, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d2, false) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d2, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.lmark, false) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.lmark, true) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.rmark, false) => ([[none, none], [none, none]], [(some 0), (some 0)])
      | (Sym.rmark, true) => ([[(some 0), none], [none, (some 0)]], [none, none])

theorem s13_TOdd8_no1_7_dp_step_1_rel : RelTopSN s13_TOdd8_no1_7_dp_T_1 (s13_TOdd8_no1_7_dp_R_2 ++ s13_TOdd8_no1_7_dp_weak) := by
  exact arctic_matrix_rel_top_sound s13_TOdd8_no1_7_dp_cert_1 s13_TOdd8_no1_7_dpSyms s13_TOdd8_no1_7_dp_T_1 (s13_TOdd8_no1_7_dp_R_2 ++ s13_TOdd8_no1_7_dp_weak) s13_TOdd8_no1_7_dpSyms_complete (by decide)

def s13_TOdd8_no1_7_dp_T_2 : SRS (DPSym Sym) := [{ lhs := [(Sym.f, true), (Sym.d0, false)], rhs := [(Sym.f, true)] }, { lhs := [(Sym.f, true), (Sym.d1, false)], rhs := [(Sym.t, true)] }, { lhs := [(Sym.f, true), (Sym.d2, false)], rhs := [(Sym.f, true)] }]
def s13_TOdd8_no1_7_dp_R_3 : SRS (DPSym Sym) := [{ lhs := [(Sym.t, true), (Sym.d0, false)], rhs := [(Sym.t, true)] }, { lhs := [(Sym.t, true), (Sym.d1, false)], rhs := [(Sym.f, true)] }, { lhs := [(Sym.t, true), (Sym.d2, false)], rhs := [(Sym.t, true)] }, { lhs := [(Sym.lmark, true), (Sym.d0, false)], rhs := [(Sym.lmark, true), (Sym.t, false)] }, { lhs := [(Sym.lmark, true), (Sym.d1, false)], rhs := [(Sym.lmark, true), (Sym.f, false), (Sym.f, false)] }, { lhs := [(Sym.lmark, true), (Sym.d2, false)], rhs := [(Sym.lmark, true), (Sym.f, false), (Sym.t, false)] }]

def s13_TOdd8_no1_7_dp_cert_2 : ArcticRuleCert (DPSym Sym) where
  dim := 2
  interp :=
    fun
      | (Sym.f, false) => ([[(some 0), none], [none, (some 1)]], [none, none])
      | (Sym.f, true) => ([[(some 0), (some 1)], [none, none]], [none, none])
      | (Sym.t, false) => ([[(some 0), none], [none, (some 1)]], [none, none])
      | (Sym.t, true) => ([[(some 0), (some 0)], [none, none]], [none, none])
      | (Sym.d0, false) => ([[(some 0), none], [(some 0), (some 1)]], [none, none])
      | (Sym.d0, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d1, false) => ([[(some 0), none], [(some 0), (some 1)]], [none, none])
      | (Sym.d1, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d2, false) => ([[(some 0), none], [(some 0), (some 1)]], [none, none])
      | (Sym.d2, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.lmark, false) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.lmark, true) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.rmark, false) => ([[(some 0), none], [(some 0), none]], [none, none])
      | (Sym.rmark, true) => ([[(some 0), none], [none, (some 0)]], [none, none])

theorem s13_TOdd8_no1_7_dp_step_2_rel : RelTopSN s13_TOdd8_no1_7_dp_T_2 (s13_TOdd8_no1_7_dp_R_3 ++ s13_TOdd8_no1_7_dp_weak) := by
  exact arctic_matrix_rel_top_sound s13_TOdd8_no1_7_dp_cert_2 s13_TOdd8_no1_7_dpSyms s13_TOdd8_no1_7_dp_T_2 (s13_TOdd8_no1_7_dp_R_3 ++ s13_TOdd8_no1_7_dp_weak) s13_TOdd8_no1_7_dpSyms_complete (by decide)

def s13_TOdd8_no1_7_dp_T_3 : SRS (DPSym Sym) := [{ lhs := [(Sym.t, true), (Sym.d0, false)], rhs := [(Sym.t, true)] }, { lhs := [(Sym.t, true), (Sym.d1, false)], rhs := [(Sym.f, true)] }, { lhs := [(Sym.t, true), (Sym.d2, false)], rhs := [(Sym.t, true)] }]
def s13_TOdd8_no1_7_dp_R_4 : SRS (DPSym Sym) := [{ lhs := [(Sym.lmark, true), (Sym.d0, false)], rhs := [(Sym.lmark, true), (Sym.t, false)] }, { lhs := [(Sym.lmark, true), (Sym.d1, false)], rhs := [(Sym.lmark, true), (Sym.f, false), (Sym.f, false)] }, { lhs := [(Sym.lmark, true), (Sym.d2, false)], rhs := [(Sym.lmark, true), (Sym.f, false), (Sym.t, false)] }]

def s13_TOdd8_no1_7_dp_cert_3 : ArcticRuleCert (DPSym Sym) where
  dim := 2
  interp :=
    fun
      | (Sym.f, false) => ([[(some 0), none], [none, (some 1)]], [none, none])
      | (Sym.f, true) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.t, false) => ([[(some 0), none], [none, (some 1)]], [none, none])
      | (Sym.t, true) => ([[(some 0), (some 1)], [none, none]], [none, none])
      | (Sym.d0, false) => ([[(some 0), none], [(some 0), (some 1)]], [none, none])
      | (Sym.d0, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d1, false) => ([[(some 0), none], [(some 0), (some 1)]], [none, none])
      | (Sym.d1, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d2, false) => ([[(some 0), none], [(some 0), (some 1)]], [none, none])
      | (Sym.d2, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.lmark, false) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.lmark, true) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.rmark, false) => ([[(some 0), none], [(some 0), none]], [none, none])
      | (Sym.rmark, true) => ([[(some 0), none], [none, (some 0)]], [none, none])

theorem s13_TOdd8_no1_7_dp_step_3_rel : RelTopSN s13_TOdd8_no1_7_dp_T_3 (s13_TOdd8_no1_7_dp_R_4 ++ s13_TOdd8_no1_7_dp_weak) := by
  exact arctic_matrix_rel_top_sound s13_TOdd8_no1_7_dp_cert_3 s13_TOdd8_no1_7_dpSyms s13_TOdd8_no1_7_dp_T_3 (s13_TOdd8_no1_7_dp_R_4 ++ s13_TOdd8_no1_7_dp_weak) s13_TOdd8_no1_7_dpSyms_complete (by decide)

def s13_TOdd8_no1_7_dp_T_4 : SRS (DPSym Sym) := [{ lhs := [(Sym.lmark, true), (Sym.d0, false)], rhs := [(Sym.lmark, true), (Sym.t, false)] }]
def s13_TOdd8_no1_7_dp_R_5 : SRS (DPSym Sym) := [{ lhs := [(Sym.lmark, true), (Sym.d1, false)], rhs := [(Sym.lmark, true), (Sym.f, false), (Sym.f, false)] }, { lhs := [(Sym.lmark, true), (Sym.d2, false)], rhs := [(Sym.lmark, true), (Sym.f, false), (Sym.t, false)] }]

def s13_TOdd8_no1_7_dp_cert_4 : ArcticRuleCert (DPSym Sym) where
  dim := 2
  interp :=
    fun
      | (Sym.f, false) => ([[none, none], [none, (some 1)]], [(some 0), none])
      | (Sym.f, true) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.t, false) => ([[none, none], [(some 0), (some 1)]], [(some 2), none])
      | (Sym.t, true) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.d0, false) => ([[none, none], [(some 1), (some 2)]], [(some 0), (some 2)])
      | (Sym.d0, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d1, false) => ([[(some 0), none], [(some 1), (some 2)]], [none, (some 2)])
      | (Sym.d1, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d2, false) => ([[none, none], [(some 1), (some 2)]], [(some 0), (some 2)])
      | (Sym.d2, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.lmark, false) => ([[none, none], [none, none]], [(some 0), none])
      | (Sym.lmark, true) => ([[none, (some 0)], [none, none]], [(some 0), none])
      | (Sym.rmark, false) => ([[none, none], [none, none]], [(some 0), none])
      | (Sym.rmark, true) => ([[(some 0), none], [none, (some 0)]], [none, none])

theorem s13_TOdd8_no1_7_dp_step_4_rel : RelTopSN s13_TOdd8_no1_7_dp_T_4 (s13_TOdd8_no1_7_dp_R_5 ++ s13_TOdd8_no1_7_dp_weak) := by
  exact arctic_matrix_rel_top_sound s13_TOdd8_no1_7_dp_cert_4 s13_TOdd8_no1_7_dpSyms s13_TOdd8_no1_7_dp_T_4 (s13_TOdd8_no1_7_dp_R_5 ++ s13_TOdd8_no1_7_dp_weak) s13_TOdd8_no1_7_dpSyms_complete (by decide)

def s13_TOdd8_no1_7_dp_T_5 : SRS (DPSym Sym) := [{ lhs := [(Sym.lmark, true), (Sym.d2, false)], rhs := [(Sym.lmark, true), (Sym.f, false), (Sym.t, false)] }]
def s13_TOdd8_no1_7_dp_R_6 : SRS (DPSym Sym) := [{ lhs := [(Sym.lmark, true), (Sym.d1, false)], rhs := [(Sym.lmark, true), (Sym.f, false), (Sym.f, false)] }]

def s13_TOdd8_no1_7_dp_cert_5 : ArcticRuleCert (DPSym Sym) where
  dim := 2
  interp :=
    fun
      | (Sym.f, false) => ([[none, none], [none, none]], [(some 0), none])
      | (Sym.f, true) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.t, false) => ([[none, none], [none, none]], [(some 1), none])
      | (Sym.t, true) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.d0, false) => ([[none, none], [none, none]], [(some 0), none])
      | (Sym.d0, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d1, false) => ([[none, none], [none, none]], [(some 0), none])
      | (Sym.d1, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d2, false) => ([[none, none], [none, none]], [(some 1), none])
      | (Sym.d2, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.lmark, false) => ([[none, none], [none, none]], [(some 0), none])
      | (Sym.lmark, true) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.rmark, false) => ([[none, none], [none, none]], [(some 0), none])
      | (Sym.rmark, true) => ([[(some 0), none], [none, (some 0)]], [none, none])

theorem s13_TOdd8_no1_7_dp_step_5_rel : RelTopSN s13_TOdd8_no1_7_dp_T_5 (s13_TOdd8_no1_7_dp_R_6 ++ s13_TOdd8_no1_7_dp_weak) := by
  exact arctic_matrix_rel_top_sound s13_TOdd8_no1_7_dp_cert_5 s13_TOdd8_no1_7_dpSyms s13_TOdd8_no1_7_dp_T_5 (s13_TOdd8_no1_7_dp_R_6 ++ s13_TOdd8_no1_7_dp_weak) s13_TOdd8_no1_7_dpSyms_complete (by decide)

def s13_TOdd8_no1_7_dp_T_6 : SRS (DPSym Sym) := [{ lhs := [(Sym.lmark, true), (Sym.d1, false)], rhs := [(Sym.lmark, true), (Sym.f, false), (Sym.f, false)] }]
def s13_TOdd8_no1_7_dp_R_7 : SRS (DPSym Sym) := []

def s13_TOdd8_no1_7_dp_cert_6 : ArcticRuleCert (DPSym Sym) where
  dim := 2
  interp :=
    fun
      | (Sym.f, false) => ([[none, none], [(some 0), none]], [(some 0), none])
      | (Sym.f, true) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.t, false) => ([[(some 1), none], [none, none]], [none, (some 1)])
      | (Sym.t, true) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.d0, false) => ([[none, none], [none, none]], [(some 0), none])
      | (Sym.d0, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d1, false) => ([[none, none], [none, none]], [(some 0), (some 1)])
      | (Sym.d1, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d2, false) => ([[none, none], [none, none]], [(some 1), none])
      | (Sym.d2, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.lmark, false) => ([[none, none], [none, none]], [(some 0), none])
      | (Sym.lmark, true) => ([[(some 0), (some 0)], [none, none]], [none, none])
      | (Sym.rmark, false) => ([[none, none], [none, none]], [(some 0), none])
      | (Sym.rmark, true) => ([[(some 0), none], [none, (some 0)]], [none, none])

theorem s13_TOdd8_no1_7_dp_step_6_rel : RelTopSN s13_TOdd8_no1_7_dp_T_6 (s13_TOdd8_no1_7_dp_R_7 ++ s13_TOdd8_no1_7_dp_weak) := by
  exact arctic_matrix_rel_top_sound s13_TOdd8_no1_7_dp_cert_6 s13_TOdd8_no1_7_dpSyms s13_TOdd8_no1_7_dp_T_6 (s13_TOdd8_no1_7_dp_R_7 ++ s13_TOdd8_no1_7_dp_weak) s13_TOdd8_no1_7_dpSyms_complete (by decide)

private theorem s13_TOdd8_no1_7_dp_empty_relTop : RelTopSN s13_TOdd8_no1_7_dp_R_7 s13_TOdd8_no1_7_dp_weak := by
  intro f _ hinf; obtain ⟨i, _, hi⟩ := hinf 0
  have hno : ∀ a b, TopStep s13_TOdd8_no1_7_dp_R_7 a b → False := fun _ _ ⟨_, _, hr⟩ => by simp [s13_TOdd8_no1_7_dp_R_7] at hr
  exact hno _ _ hi

theorem s13_TOdd8_no1_7_dp_relTop_6 : RelTopSN s13_TOdd8_no1_7_dp_R_6 s13_TOdd8_no1_7_dp_weak := by
  exact s13_TOdd8_no1_7_relTopSN_step s13_TOdd8_no1_7_dp_step_6_rel (by decide) s13_TOdd8_no1_7_dp_empty_relTop

theorem s13_TOdd8_no1_7_dp_relTop_5 : RelTopSN s13_TOdd8_no1_7_dp_R_5 s13_TOdd8_no1_7_dp_weak := by
  exact s13_TOdd8_no1_7_relTopSN_step s13_TOdd8_no1_7_dp_step_5_rel (by decide) s13_TOdd8_no1_7_dp_relTop_6

theorem s13_TOdd8_no1_7_dp_relTop_4 : RelTopSN s13_TOdd8_no1_7_dp_R_4 s13_TOdd8_no1_7_dp_weak := by
  exact s13_TOdd8_no1_7_relTopSN_step s13_TOdd8_no1_7_dp_step_4_rel (by decide) s13_TOdd8_no1_7_dp_relTop_5

theorem s13_TOdd8_no1_7_dp_relTop_3 : RelTopSN s13_TOdd8_no1_7_dp_R_3 s13_TOdd8_no1_7_dp_weak := by
  exact s13_TOdd8_no1_7_relTopSN_step s13_TOdd8_no1_7_dp_step_3_rel (by decide) s13_TOdd8_no1_7_dp_relTop_4

theorem s13_TOdd8_no1_7_dp_relTop_2 : RelTopSN s13_TOdd8_no1_7_dp_R_2 s13_TOdd8_no1_7_dp_weak := by
  exact s13_TOdd8_no1_7_relTopSN_step s13_TOdd8_no1_7_dp_step_2_rel (by decide) s13_TOdd8_no1_7_dp_relTop_3

theorem s13_TOdd8_no1_7_dp_relTop_1 : RelTopSN s13_TOdd8_no1_7_dp_R_1 s13_TOdd8_no1_7_dp_weak := by
  exact s13_TOdd8_no1_7_relTopSN_step s13_TOdd8_no1_7_dp_step_1_rel (by decide) s13_TOdd8_no1_7_dp_relTop_2

theorem s13_TOdd8_no1_7_dp_relTop_0 : RelTopSN s13_TOdd8_no1_7_dp_R_0 s13_TOdd8_no1_7_dp_weak := by
  exact s13_TOdd8_no1_7_relTopSN_step s13_TOdd8_no1_7_dp_step_0_rel (by decide) s13_TOdd8_no1_7_dp_relTop_1

theorem s13_TOdd8_no1_7_sn : SN s13_TOdd8_no1_7_rules := by
  apply dp_sound (by decide)
  exact relTopSN_mono (by decide) (by decide) s13_TOdd8_no1_7_dp_relTop_0

theorem sn_TOdd8_no1_7 : SN TOdd8_no1_7_rules :=
  sn_mono (by decide) s13_TOdd8_no1_7_sn

/-! ### 1b. `S_without_3` Lean Certificate (`B_over_DA` + `DA`) -/

def s13_S_without_3_RelB_rules : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

def s13_S_without_3_RelB_weak : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] },
    { lhs := [Sym.t, Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

private theorem s13_S_without_3_RelB_rel_step {Sym : Type} {T S R W : SRS Sym}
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

def s13_S_without_3_RelB_cert_0 : ArcticRuleCert (Sym) where
  dim := 4
  interp :=
    fun
      | Sym.f => ([[none, none, (some 1), (some 1)], [none, none, none, none], [none, none, none, none], [none, none, (some 0), none]], [(some 0), (some 0), none, none])
      | Sym.t => ([[none, (some 2), (some 1), (some 1)], [none, none, none, none], [none, none, none, none], [none, none, none, none]], [(some 0), none, (some 0), (some 0)])
      | Sym.d0 => ([[none, (some 2), (some 1), (some 1)], [none, none, none, none], [none, none, none, none], [none, none, none, none]], [(some 0), (some 0), none, none])
      | Sym.d1 => ([[none, none, (some 2), none], [none, none, none, none], [none, none, none, none], [none, none, none, none]], [(some 1), none, none, (some 0)])
      | Sym.d2 => ([[none, none, none, none], [none, none, none, none], [none, none, none, none], [none, none, none, none]], [(some 1), none, (some 0), none])
      | Sym.lmark => ([[(some 0), none, none, none], [none, none, none, none], [none, none, none, none], [none, none, none, none]], [none, none, none, none])
      | Sym.rmark => ([[none, none, none, none], [none, none, none, none], [none, none, none, none], [none, none, none, none]], [(some 0), none, (some 0), none])

def s13_S_without_3_RelB_T_0 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] }
  ]
def s13_S_without_3_RelB_R_1 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

theorem s13_S_without_3_RelB_step_0_rel : RelTopSN s13_S_without_3_RelB_T_0 (s13_S_without_3_RelB_R_1 ++ s13_S_without_3_RelB_weak) := by
  exact arctic_matrix_rel_top_sound s13_S_without_3_RelB_cert_0 allSyms s13_S_without_3_RelB_T_0 (s13_S_without_3_RelB_R_1 ++ s13_S_without_3_RelB_weak) allSyms_complete (by decide)

def s13_S_without_3_RelB_cert_1 : ArcticRuleCert (Sym) where
  dim := 3
  interp :=
    fun
      | Sym.f => ([[none, none, (some 0)], [none, none, none], [none, none, none]], [(some 0), (some 1), (some 2)])
      | Sym.t => ([[none, none, (some 0)], [none, none, none], [none, (some 0), none]], [(some 0), none, none])
      | Sym.d0 => ([[none, none, (some 1)], [none, none, none], [none, none, none]], [(some 1), (some 1), none])
      | Sym.d1 => ([[none, none, none], [none, none, none], [none, (some 1), none]], [(some 0), none, (some 1)])
      | Sym.d2 => ([[none, (some 0), none], [none, none, none], [none, none, none]], [(some 0), none, none])
      | Sym.lmark => ([[(some 0), none, none], [none, none, none], [none, none, none]], [none, none, none])
      | Sym.rmark => ([[none, none, none], [none, none, none], [none, none, none]], [(some 0), none, none])

def s13_S_without_3_RelB_T_1 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] }
  ]
def s13_S_without_3_RelB_R_2 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

theorem s13_S_without_3_RelB_step_1_rel : RelTopSN s13_S_without_3_RelB_T_1 (s13_S_without_3_RelB_R_2 ++ s13_S_without_3_RelB_weak) := by
  exact arctic_matrix_rel_top_sound s13_S_without_3_RelB_cert_1 allSyms s13_S_without_3_RelB_T_1 (s13_S_without_3_RelB_R_2 ++ s13_S_without_3_RelB_weak) allSyms_complete (by decide)

def s13_S_without_3_RelB_cert_2 : ArcticRuleCert (Sym) where
  dim := 3
  interp :=
    fun
      | Sym.f => ([[(some 0), none, none], [none, none, none], [none, none, none]], [none, none, none])
      | Sym.t => ([[none, none, none], [none, none, none], [none, none, none]], [(some 0), none, (some 0)])
      | Sym.d0 => ([[none, none, none], [none, none, none], [none, none, none]], [(some 0), none, none])
      | Sym.d1 => ([[none, none, none], [none, none, none], [none, none, none]], [(some 0), none, none])
      | Sym.d2 => ([[none, none, none], [none, none, none], [none, none, none]], [(some 0), none, (some 0)])
      | Sym.lmark => ([[(some 0), none, (some 1)], [none, none, none], [none, none, none]], [none, none, none])
      | Sym.rmark => ([[none, none, none], [none, none, none], [none, none, none]], [(some 0), none, none])

def s13_S_without_3_RelB_T_2 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]
def s13_S_without_3_RelB_R_3 : SRS Sym := []

theorem s13_S_without_3_RelB_step_2_rel : RelTopSN s13_S_without_3_RelB_T_2 (s13_S_without_3_RelB_R_3 ++ s13_S_without_3_RelB_weak) := by
  exact arctic_matrix_rel_top_sound s13_S_without_3_RelB_cert_2 allSyms s13_S_without_3_RelB_T_2 (s13_S_without_3_RelB_R_3 ++ s13_S_without_3_RelB_weak) allSyms_complete (by decide)

def s13_S_without_3_DA_rules : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] },
    { lhs := [Sym.t, Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

def s13_S_without_3_DA_cert_0 : NatRuleCert (Sym) where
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

def s13_S_without_3_DA_T_0 : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] },
    { lhs := [Sym.t, Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] }
  ]
def s13_S_without_3_DA_R_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

theorem s13_S_without_3_DA_step_0_rel : RelSN s13_S_without_3_DA_T_0 s13_S_without_3_DA_R_1 := by
  exact natural_matrix_rel_sound s13_S_without_3_DA_cert_0 allSyms s13_S_without_3_DA_T_0 s13_S_without_3_DA_R_1 allSyms_complete (by decide)

def s13_S_without_3_DA_cert_1 : NatRuleCert (Sym) where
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

def s13_S_without_3_DA_T_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]
def s13_S_without_3_DA_R_2 : SRS Sym := []

theorem s13_S_without_3_DA_step_1_rel : RelSN s13_S_without_3_DA_T_1 s13_S_without_3_DA_R_2 := by
  exact natural_matrix_rel_sound s13_S_without_3_DA_cert_1 allSyms s13_S_without_3_DA_T_1 s13_S_without_3_DA_R_2 allSyms_complete (by decide)

private theorem s13_S_without_3_DA_empty_sn : SN s13_S_without_3_DA_R_2 := by
  intro s0 _ ⟨f, _, hf⟩
  have hno : ∀ a b, Step s13_S_without_3_DA_R_2 a b → False := fun _ _ ⟨_, _, _, hr⟩ => by simp [s13_S_without_3_DA_R_2] at hr
  exact hno _ _ (hf 0)

theorem s13_S_without_3_DA_sn_stage_1 : SN s13_S_without_3_DA_R_1 := by
  exact relSN_rule_removal s13_S_without_3_DA_step_1_rel (by decide) s13_S_without_3_DA_empty_sn

theorem s13_S_without_3_DA_sn : SN s13_S_without_3_DA_rules := by
  exact relSN_rule_removal s13_S_without_3_DA_step_0_rel (by decide) s13_S_without_3_DA_sn_stage_1

private theorem s13_S_without_3_RelB_terminates_R3 :
    TerminatesOn (s13_S_without_3_RelB_R_3 ++ s13_S_without_3_RelB_weak) (SingleLeftDelim .lmark) :=
  terminatesOn_of_sn (sn_mono (by decide) s13_S_without_3_DA_sn)

private theorem s13_S_without_3_RelB_terminates_stage_2 :
    TerminatesOn (s13_S_without_3_RelB_T_2 ++ (s13_S_without_3_RelB_R_3 ++ s13_S_without_3_RelB_weak))
      (SingleLeftDelim .lmark) :=
  terminatesOn_left_delim_step s13_S_without_3_RelB_rules s13_S_without_3_RelB_weak
    s13_S_without_3_RelB_T_2 (s13_S_without_3_RelB_R_3 ++ s13_S_without_3_RelB_weak)
    (by decide) (by decide) (by decide) s13_S_without_3_RelB_step_2_rel s13_S_without_3_RelB_terminates_R3

private theorem s13_S_without_3_RelB_terminates_R2 :
    TerminatesOn (s13_S_without_3_RelB_R_2 ++ s13_S_without_3_RelB_weak) (SingleLeftDelim .lmark) :=
  terminatesOn_mono (by decide) s13_S_without_3_RelB_terminates_stage_2

private theorem s13_S_without_3_RelB_terminates_stage_1 :
    TerminatesOn (s13_S_without_3_RelB_T_1 ++ (s13_S_without_3_RelB_R_2 ++ s13_S_without_3_RelB_weak))
      (SingleLeftDelim .lmark) :=
  terminatesOn_left_delim_step s13_S_without_3_RelB_rules s13_S_without_3_RelB_weak
    s13_S_without_3_RelB_T_1 (s13_S_without_3_RelB_R_2 ++ s13_S_without_3_RelB_weak)
    (by decide) (by decide) (by decide) s13_S_without_3_RelB_step_1_rel s13_S_without_3_RelB_terminates_R2

private theorem s13_S_without_3_RelB_terminates_R1 :
    TerminatesOn (s13_S_without_3_RelB_R_1 ++ s13_S_without_3_RelB_weak) (SingleLeftDelim .lmark) :=
  terminatesOn_mono (by decide) s13_S_without_3_RelB_terminates_stage_1

private theorem s13_S_without_3_RelB_terminates_stage_0 :
    TerminatesOn (s13_S_without_3_RelB_T_0 ++ (s13_S_without_3_RelB_R_1 ++ s13_S_without_3_RelB_weak))
      (SingleLeftDelim .lmark) :=
  terminatesOn_left_delim_step s13_S_without_3_RelB_rules s13_S_without_3_RelB_weak
    s13_S_without_3_RelB_T_0 (s13_S_without_3_RelB_R_1 ++ s13_S_without_3_RelB_weak)
    (by decide) (by decide) (by decide) s13_S_without_3_RelB_step_0_rel s13_S_without_3_RelB_terminates_R1

theorem s13_S_without_3_RelB_full_sn :
    SN (s13_S_without_3_RelB_rules ++ s13_S_without_3_RelB_weak) :=
  sn_of_left_delim_check (delim := Sym.lmark) s13_S_without_3_RelB_rules s13_S_without_3_RelB_weak
    (by decide) (terminatesOn_mono (by decide) s13_S_without_3_RelB_terminates_stage_0)
    s13_S_without_3_DA_sn

theorem sn_S_without_3 : SN S_without_3_rules :=
  sn_mono (by decide) s13_S_without_3_RelB_full_sn

/-! ### 1c. `S_without_8` Lean Certificate (`D_over_X` + `X`) -/

def s13_S_without_8_RelDX_rules : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] },
    { lhs := [Sym.t, Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] }
  ]

def s13_S_without_8_RelDX_weak : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

private theorem s13_S_without_8_RelDX_rel_step {Sym : Type} {T S R W : SRS Sym}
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

def s13_S_without_8_RelDX_cert_0 : ArcticRuleCert (Sym) where
  dim := 3
  interp :=
    fun
      | Sym.f => ([[none, (some 2), none], [(some 0), (some 0), none], [(some 1), (some 2), none]], [(some 1), none, none])
      | Sym.t => ([[(some 0), none, none], [(some 0), (some 1), (some 0)], [none, none, none]], [none, (some 1), none])
      | Sym.d0 => ([[(some 2), (some 1), none], [none, (some 2), none], [(some 2), (some 3), none]], [none, (some 1), none])
      | Sym.d1 => ([[none, (some 2), none], [(some 1), (some 2), none], [none, (some 3), none]], [(some 1), (some 1), (some 2)])
      | Sym.d2 => ([[(some 2), (some 3), none], [none, none, (some 0)], [none, none, (some 2)]], [(some 1), (some 1), (some 3)])
      | Sym.lmark => ([[(some 0), none, none], [(some 0), none, none], [(some 2), none, none]], [none, none, none])
      | Sym.rmark => ([[none, (some 0), none], [none, none, none], [none, none, none]], [(some 0), none, none])

def s13_S_without_8_RelDX_T_0 : SRS Sym := [
    { lhs := [Sym.t, Sym.f, Sym.rmark], rhs := [Sym.rmark] }
  ]
def s13_S_without_8_RelDX_R_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] }
  ]

theorem s13_S_without_8_RelDX_step_0_rel : RelTopSN (srsRev s13_S_without_8_RelDX_T_0) (srsRev (s13_S_without_8_RelDX_R_1 ++ s13_S_without_8_RelDX_weak)) := by
  exact arctic_matrix_rel_top_sound s13_S_without_8_RelDX_cert_0 allSyms (srsRev s13_S_without_8_RelDX_T_0) (srsRev (s13_S_without_8_RelDX_R_1 ++ s13_S_without_8_RelDX_weak)) allSyms_complete (by decide)

def s13_S_without_8_RelDX_cert_1 : ArcticRuleCert (Sym) where
  dim := 4
  interp :=
    fun
      | Sym.f => ([[none, none, (some 0), none], [none, none, none, none], [(some 0), none, none, none], [none, (some 0), none, none]], [(some 0), none, none, none])
      | Sym.t => ([[none, none, none, (some 2)], [none, none, none, (some 0)], [none, none, none, none], [none, none, none, none]], [(some 1), none, none, none])
      | Sym.d0 => ([[(some 0), none, none, none], [none, none, none, none], [none, none, (some 0), none], [none, none, none, none]], [none, (some 0), none, (some 0)])
      | Sym.d1 => ([[none, none, none, none], [none, none, none, none], [none, (some 1), none, none], [none, none, none, none]], [(some 2), (some 0), (some 0), none])
      | Sym.d2 => ([[none, none, none, (some 1)], [none, none, none, none], [none, none, none, none], [none, none, none, none]], [(some 0), none, (some 2), (some 0)])
      | Sym.lmark => ([[none, none, none, none], [none, none, none, none], [none, none, none, none], [none, none, none, none]], [(some 2), none, none, (some 0)])
      | Sym.rmark => ([[(some 0), none, none, none], [none, none, none, none], [none, none, none, none], [none, none, none, none]], [none, none, none, none])

def s13_S_without_8_RelDX_T_1 : SRS Sym := [
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] }
  ]
def s13_S_without_8_RelDX_R_2 : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] }
  ]

theorem s13_S_without_8_RelDX_step_1_rel : RelTopSN (srsRev s13_S_without_8_RelDX_T_1) (srsRev (s13_S_without_8_RelDX_R_2 ++ s13_S_without_8_RelDX_weak)) := by
  exact arctic_matrix_rel_top_sound s13_S_without_8_RelDX_cert_1 allSyms (srsRev s13_S_without_8_RelDX_T_1) (srsRev (s13_S_without_8_RelDX_R_2 ++ s13_S_without_8_RelDX_weak)) allSyms_complete (by decide)

def s13_S_without_8_RelDX_cert_2 : ArcticRuleCert (Sym) where
  dim := 3
  interp :=
    fun
      | Sym.f => ([[(some 1), none, none], [none, (some 1), none], [none, none, (some 1)]], [none, none, (some 0)])
      | Sym.t => ([[(some 1), (some 2), none], [none, none, (some 2)], [none, none, none]], [none, none, (some 0)])
      | Sym.d0 => ([[(some 2), (some 3), none], [(some 1), none, (some 3)], [none, none, (some 1)]], [none, none, (some 0)])
      | Sym.d1 => ([[(some 2), (some 3), (some 4)], [(some 1), (some 2), (some 3)], [(some 0), (some 1), none]], [none, none, (some 1)])
      | Sym.d2 => ([[(some 2), (some 3), (some 4)], [(some 1), (some 2), (some 3)], [(some 0), (some 1), (some 2)]], [none, (some 2), (some 0)])
      | Sym.lmark => ([[(some 0), none, none], [none, none, none], [none, none, none]], [none, none, none])
      | Sym.rmark => ([[none, none, (some 0)], [none, none, none], [none, none, none]], [(some 0), none, none])

def s13_S_without_8_RelDX_T_2 : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] }
  ]
def s13_S_without_8_RelDX_R_3 : SRS Sym := []

theorem s13_S_without_8_RelDX_step_2_rel : RelTopSN (srsRev s13_S_without_8_RelDX_T_2) (srsRev (s13_S_without_8_RelDX_R_3 ++ s13_S_without_8_RelDX_weak)) := by
  exact arctic_matrix_rel_top_sound s13_S_without_8_RelDX_cert_2 allSyms (srsRev s13_S_without_8_RelDX_T_2) (srsRev (s13_S_without_8_RelDX_R_3 ++ s13_S_without_8_RelDX_weak)) allSyms_complete (by decide)

def s13_S_without_8_X_rules : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

def s13_S_without_8_X_cert_0 : NatRuleCert (Sym) where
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

def s13_S_without_8_X_T_0 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]
def s13_S_without_8_X_R_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] }
  ]

theorem s13_S_without_8_X_step_0_rel : RelSN s13_S_without_8_X_T_0 s13_S_without_8_X_R_1 := by
  exact natural_matrix_rel_sound s13_S_without_8_X_cert_0 allSyms s13_S_without_8_X_T_0 s13_S_without_8_X_R_1 allSyms_complete (by decide)

def s13_S_without_8_X_cert_1 : NatRuleCert (Sym) where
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

def s13_S_without_8_X_T_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] }
  ]
def s13_S_without_8_X_R_2 : SRS Sym := []

theorem s13_S_without_8_X_step_1_rel : RelSN s13_S_without_8_X_T_1 s13_S_without_8_X_R_2 := by
  exact natural_matrix_rel_sound s13_S_without_8_X_cert_1 allSyms s13_S_without_8_X_T_1 s13_S_without_8_X_R_2 allSyms_complete (by decide)

private theorem s13_S_without_8_X_empty_sn : SN s13_S_without_8_X_R_2 := by
  intro s0 _ ⟨f, _, hf⟩
  have hno : ∀ a b, Step s13_S_without_8_X_R_2 a b → False := fun _ _ ⟨_, _, _, hr⟩ => by simp [s13_S_without_8_X_R_2] at hr
  exact hno _ _ (hf 0)

theorem s13_S_without_8_X_sn_stage_1 : SN s13_S_without_8_X_R_1 := by
  exact relSN_rule_removal s13_S_without_8_X_step_1_rel (by decide) s13_S_without_8_X_empty_sn

theorem s13_S_without_8_X_sn : SN s13_S_without_8_X_rules := by
  exact relSN_rule_removal s13_S_without_8_X_step_0_rel (by decide) s13_S_without_8_X_sn_stage_1

private theorem s13_S_without_8_RelDX_terminates_rev_R3 :
    TerminatesOn (srsRev (s13_S_without_8_RelDX_R_3 ++ s13_S_without_8_RelDX_weak))
      (SingleLeftDelim .rmark) :=
  terminatesOn_of_sn (sn_rev_iff.mpr (sn_mono (by decide) s13_S_without_8_X_sn))

private theorem s13_S_without_8_RelDX_terminates_rev_stage_2 :
    TerminatesOn (srsRev s13_S_without_8_RelDX_T_2 ++ srsRev (s13_S_without_8_RelDX_R_3 ++ s13_S_without_8_RelDX_weak))
      (SingleLeftDelim .rmark) :=
  terminatesOn_left_delim_step (srsRev s13_S_without_8_RelDX_rules) (srsRev s13_S_without_8_RelDX_weak)
    (srsRev s13_S_without_8_RelDX_T_2) (srsRev (s13_S_without_8_RelDX_R_3 ++ s13_S_without_8_RelDX_weak))
    (by decide) (by decide) (by decide) s13_S_without_8_RelDX_step_2_rel s13_S_without_8_RelDX_terminates_rev_R3

private theorem s13_S_without_8_RelDX_terminates_rev_R2 :
    TerminatesOn (srsRev (s13_S_without_8_RelDX_R_2 ++ s13_S_without_8_RelDX_weak))
      (SingleLeftDelim .rmark) :=
  terminatesOn_mono (by decide) s13_S_without_8_RelDX_terminates_rev_stage_2

private theorem s13_S_without_8_RelDX_terminates_rev_stage_1 :
    TerminatesOn (srsRev s13_S_without_8_RelDX_T_1 ++ srsRev (s13_S_without_8_RelDX_R_2 ++ s13_S_without_8_RelDX_weak))
      (SingleLeftDelim .rmark) :=
  terminatesOn_left_delim_step (srsRev s13_S_without_8_RelDX_rules) (srsRev s13_S_without_8_RelDX_weak)
    (srsRev s13_S_without_8_RelDX_T_1) (srsRev (s13_S_without_8_RelDX_R_2 ++ s13_S_without_8_RelDX_weak))
    (by decide) (by decide) (by decide) s13_S_without_8_RelDX_step_1_rel s13_S_without_8_RelDX_terminates_rev_R2

private theorem s13_S_without_8_RelDX_terminates_rev_R1 :
    TerminatesOn (srsRev (s13_S_without_8_RelDX_R_1 ++ s13_S_without_8_RelDX_weak))
      (SingleLeftDelim .rmark) :=
  terminatesOn_mono (by decide) s13_S_without_8_RelDX_terminates_rev_stage_1

private theorem s13_S_without_8_RelDX_terminates_rev_stage_0 :
    TerminatesOn (srsRev s13_S_without_8_RelDX_T_0 ++ srsRev (s13_S_without_8_RelDX_R_1 ++ s13_S_without_8_RelDX_weak))
      (SingleLeftDelim .rmark) :=
  terminatesOn_left_delim_step (srsRev s13_S_without_8_RelDX_rules) (srsRev s13_S_without_8_RelDX_weak)
    (srsRev s13_S_without_8_RelDX_T_0) (srsRev (s13_S_without_8_RelDX_R_1 ++ s13_S_without_8_RelDX_weak))
    (by decide) (by decide) (by decide) s13_S_without_8_RelDX_step_0_rel s13_S_without_8_RelDX_terminates_rev_R1

theorem s13_S_without_8_RelDX_full_sn :
    SN (s13_S_without_8_RelDX_rules ++ s13_S_without_8_RelDX_weak) :=
  sn_of_right_delim_check (delim := Sym.rmark) s13_S_without_8_RelDX_rules s13_S_without_8_RelDX_weak
    (by decide) (terminatesOn_mono (by decide) s13_S_without_8_RelDX_terminates_rev_stage_0)
    (sn_mono (by decide) s13_S_without_8_X_sn)

theorem sn_S_without_8 : SN S_without_8_rules :=
  sn_mono (by decide) s13_S_without_8_RelDX_full_sn

/-! ### 1d. End-to-End Arithmetic Bridges for `TOdd8_no1_7`, `S_without_3`, `S_without_8` -/

private theorem val_steps_X13 {s t : List Sym} (h : Steps X_rules s t) : Val t = Val s := by
  induction h with
  | refl => rfl
  | tail _ hst ih => rw [val_step_X hst, ih]

private theorem iterT_add13 (a b n : Nat) : iterT (a + b) n = iterT b (iterT a n) := by
  induction a generalizing n with
  | zero => simp [iterT]
  | succ a ih => rw [Nat.succ_add, iterT, iterT, ih]

private inductive StepsPlusFrom13 {α : Type} (R : SRS α) (s0 : List α) :
    List α → List α → Prop where
  | single {a b : List α} : Steps R s0 a → Step R a b → StepsPlusFrom13 R s0 b a
  | tail {a b c : List α} : StepsPlusFrom13 R s0 b a → Steps R s0 b → Step R b c →
      StepsPlusFrom13 R s0 c a

private theorem stepsPlusFrom13_of_stepsPlus {α : Type} {R : SRS α} {s0 a b : List α}
    (hsteps : Steps R s0 a) (hplus : StepsPlus R a b) : StepsPlusFrom13 R s0 b a := by
  induction hplus with
  | single hst => exact StepsPlusFrom13.single hsteps hst
  | tail h1 hst ih => exact StepsPlusFrom13.tail ih (hsteps.trans h1.toSteps) hst

private theorem steps_of_stepsPlusFrom13 {α : Type} {R : SRS α} {s0 a b : List α}
    (h : StepsPlusFrom13 R s0 b a) : Steps R s0 b := by
  induction h with
  | single hsteps hst => exact Steps.tail hsteps hst
  | tail _ hsb hbc _ => exact Steps.tail hsb hbc

private theorem acc_stepsPlusFrom13_aux {α : Type} {R : SRS α} {P : List α → Prop}
    {s0 x y : List α} (hs0 : P s0)
    (ih : ∀ z, (∃ r0, P r0 ∧ Steps R r0 x ∧ Step R x z) → Acc (StepsPlusFrom13 R s0) z)
    (hy : StepsPlusFrom13 R s0 y x) :
    Acc (StepsPlusFrom13 R s0) y := by
  induction hy with
  | single hsx hxy => exact ih _ ⟨s0, hs0, hsx, hxy⟩
  | tail _ hsb hby ih_b => exact (ih_b ih).inv (StepsPlusFrom13.single hsb hby)

private theorem acc_stepsPlusFrom13 {α : Type} {R : SRS α} {P : List α → Prop}
    {s0 a : List α} (hs0 : P s0)
    (hacc : Acc (fun y x => ∃ r0, P r0 ∧ Steps R r0 x ∧ Step R x y) a) :
    Acc (StepsPlusFrom13 R s0) a := by
  induction hacc with
  | intro x _ ih =>
    exact Acc.intro x (fun y hy => acc_stepsPlusFrom13_aux hs0 ih hy)

private theorem exists_x_nf_of_sn {s : List Sym} :
    ∃ s', Steps X_rules s s' ∧ ∀ t, ¬ Step X_rules s' t := by
  have hwf : WellFounded (fun t u => Step X_rules u t) := by
    refine WellFounded.intro fun a => ?_
    have hacc := (terminatesOn_iff_wf X_rules (fun _ => True)).mp (terminatesOn_of_sn sn_T_minus_DT)
    have h0 := hacc.apply a
    clear hacc
    induction h0 with
    | intro x _ ih =>
      refine Acc.intro x (fun y hy => ih y ⟨x, trivial, Steps.refl x, hy⟩)
  induction hwf.apply s with
  | intro x _ ih =>
    classical
    by_cases hex : ∃ y, Step X_rules x y
    · obtain ⟨y, hy⟩ := hex
      obtain ⟨s', hs', hnf⟩ := ih y hy
      exact ⟨s', Steps.head hy hs', hnf⟩
    · exact ⟨x, Steps.refl x, fun t ht => hex ⟨t, ht⟩⟩

private theorem no_ternary_of_x_nf {mid : List Sym}
    (hmid : ∀ x ∈ mid, x ≠ .lmark ∧ x ≠ .rmark)
    (hnf : ∀ t, ¬ Step X_rules (.lmark :: mid ++ [.rmark]) t) :
    ∀ x ∈ mid, x = .f ∨ x = .t := by
  have hsplit_first_tern : ∀ l : List Sym, (∀ x ∈ l, x ≠ .lmark ∧ x ≠ .rmark) →
      (∀ x ∈ l, x = .f ∨ x = .t) ∨
      ∃ pre d post, (∀ x ∈ pre, x = .f ∨ x = .t) ∧ (d = .d0 ∨ d = .d1 ∨ d = .d2) ∧
        l = pre ++ d :: post := by
    intro l hl
    induction l with
    | nil => exact Or.inl (fun _ h => False.elim (List.not_mem_nil _ h))
    | cons a as ih =>
      have ha := hl a (by simp)
      by_cases habin : a = .f ∨ a = .t
      · rcases ih (fun x hx => hl x (by simp [hx])) with hbin | ⟨pre, d, post, hpre, hd, rfl⟩
        · refine Or.inl (fun x hx => ?_)
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact habin
          · exact hbin x hx'
        · exact Or.inr ⟨a :: pre, d, post, fun x hx => by
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx'
            · exact habin
            · exact hpre x hx', hd, rfl⟩
      · have htern : a = .d0 ∨ a = .d1 ∨ a = .d2 := by cases a <;> simp_all
        exact Or.inr ⟨[], a, as, fun _ h => False.elim (List.not_mem_nil _ h), htern, rfl⟩
  rcases hsplit_first_tern mid hmid with hbin | ⟨pre, d, post, hpre, hd, rfl⟩
  · exact hbin
  · exfalso
    cases hrev : pre.reverse with
    | nil =>
      have hp0 : pre = [] := by
        have := congrArg List.reverse hrev
        simpa using this
      subst hp0
      have hB : ∃ rhs, ({ lhs := [.lmark, d], rhs := rhs } : Rule Sym) ∈ X_rules := by
        rcases hd with rfl | rfl | rfl
        · exact ⟨[.lmark, .t], by decide⟩
        · exact ⟨[.lmark, .f, .f], by decide⟩
        · exact ⟨[.lmark, .f, .t], by decide⟩
      obtain ⟨rhs, hr⟩ := hB
      exact hnf (rhs ++ post ++ [.rmark])
        (by simpa [List.append_assoc] using Step.mk [] (post ++ [.rmark]) { lhs := [.lmark, d], rhs := rhs } hr)
    | cons b prev =>
      have hpre_eq : pre = prev.reverse ++ [b] := by
        have := congrArg List.reverse hrev
        simpa using this
      have hb : b = .f ∨ b = .t := hpre b (by rw [hpre_eq]; simp)
      have hA : ∃ rhs, ({ lhs := [b, d], rhs := rhs } : Rule Sym) ∈ X_rules := by
        rcases hb with rfl | rfl <;> rcases hd with rfl | rfl | rfl
        · exact ⟨[.d0, .f], by decide⟩
        · exact ⟨[.d0, .t], by decide⟩
        · exact ⟨[.d1, .f], by decide⟩
        · exact ⟨[.d1, .t], by decide⟩
        · exact ⟨[.d2, .f], by decide⟩
        · exact ⟨[.d2, .t], by decide⟩
      obtain ⟨rhs, hr⟩ := hA
      have h1 : .lmark :: (prev.reverse ++ [b]) ++ d :: post ++ [.rmark] =
          (.lmark :: prev.reverse) ++ [b, d] ++ (post ++ [.rmark]) := by simp [List.append_assoc]
      rw [hpre_eq] at hnf
      exact hnf ((.lmark :: prev.reverse) ++ rhs ++ (post ++ [.rmark]))
        (h1 ▸ Step.mk (.lmark :: prev.reverse) (post ++ [.rmark]) { lhs := [b, d], rhs := rhs } hr)

private theorem val_binary_le_three_of_len_le_one {mid : List Sym}
    (hbin : ∀ x ∈ mid, x = .f ∨ x = .t) (hlen : mid.length ≤ 1) :
    Val (.lmark :: mid ++ [.rmark]) ≤ 3 := by
  cases mid with
  | nil => decide
  | cons b0 rest =>
    cases rest with
    | nil =>
      rcases hbin b0 (by simp) with rfl | rfl <;> decide
    | cons _ _ => simp at hlen

private theorem val_binary_le_seven_of_len_le_two {mid : List Sym}
    (hbin : ∀ x ∈ mid, x = .f ∨ x = .t) (hlen : mid.length ≤ 2) :
    Val (.lmark :: mid ++ [.rmark]) ≤ 7 := by
  cases mid with
  | nil => decide
  | cons b0 r1 =>
    cases r1 with
    | nil => rcases hbin b0 (by simp) with rfl | rfl <;> decide
    | cons b1 r2 =>
      cases r2 with
      | nil =>
        rcases hbin b0 (by simp) with rfl | rfl <;>
        rcases hbin b1 (by simp) with rfl | rfl <;> decide
      | cons _ _ => simp at hlen

private theorem binary_snoc3_of_len_ge_3 {l : List Sym} (hlen : 3 ≤ l.length) :
    ∃ pre b2 b1 b0, l = pre ++ [b2, b1, b0] := by
  have hrev_len : 3 ≤ l.reverse.length := by simpa using hlen
  cases h0 : l.reverse with
  | nil => rw [h0] at hrev_len; simp at hrev_len
  | cons b0 r1 =>
    cases h1 : r1 with
    | nil => rw [h0, h1] at hrev_len; simp at hrev_len
    | cons b1 r2 =>
      cases h2 : r2 with
      | nil => rw [h0, h1, h2] at hrev_len; simp at hrev_len
      | cons b2 r3 =>
        refine ⟨r3.reverse, b2, b1, b0, ?_⟩
        have := congrArg List.reverse h0
        rw [h1, h2] at this
        simpa [List.append_assoc] using this

private theorem binary_snoc2_of_len_ge_2 {l : List Sym} (hlen : 2 ≤ l.length) :
    ∃ pre b1 b0, l = pre ++ [b1, b0] := by
  have hrev_len : 2 ≤ l.reverse.length := by simpa using hlen
  cases h0 : l.reverse with
  | nil => rw [h0] at hrev_len; simp at hrev_len
  | cons b0 r1 =>
    cases h1 : r1 with
    | nil => rw [h0, h1] at hrev_len; simp at hrev_len
    | cons b1 r2 =>
      refine ⟨r2.reverse, b1, b0, ?_⟩
      have := congrArg List.reverse h0
      rw [h1] at this
      simpa [List.append_assoc] using this

private theorem exists_todd8_no1_7_step_of_avoiding {s : List Sym}
    (hc : Canonical s)
    (hgt : Val s ≠ 1 ∧ Val s ≠ 3 ∧ Val s ≠ 5 ∧ Val s ≠ 7)
    (hno1 : ¬ (9 ≤ Val s ∧ Val s % 8 = 1))
    (hno7 : ¬ (15 ≤ Val s ∧ Val s % 8 = 7)) :
    ∃ s'', StepsPlus TOdd8_no1_7_rules s s'' ∧ Canonical s'' ∧ Val s'' = T (Val s) := by
  have hpos := val_canonical_pos hc
  have hX_sub : ∀ r ∈ X_rules, r ∈ TOdd8_no1_7_rules := by
    intro r hr
    refine List.mem_filter.mpr ⟨List.mem_append_right DOdd8_rules hr, ?_⟩
    simp only [X_rules, A_rules, B_rules, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;> decide
  by_cases hev : Val s % 2 = 0
  · have hgt1 : 1 < Val s := by omega
    obtain ⟨s', s'', hX, hDT, hc'', hv''⟩ := exists_dt_step_of_gt_one hc hgt1
    have hc' : Canonical s' := canonical_steps_X hc hX
    have hv' : Val s' = Val s := val_steps_X13 hX
    rcases hc' with ⟨mid', hmid', hs'_can⟩
    obtain ⟨p, q, r, hr, hs'_eq, ht_eq⟩ := step_iff.mp hDT
    simp only [DT_rules, List.mem_cons, List.not_mem_nil, or_false] at hr
    have hstep : Step TOdd8_no1_7_rules s' s'' := by
      rcases hr with rfl | rfl
      · rw [hs'_eq, ht_eq]
        exact Step.mk (R := TOdd8_no1_7_rules) p q { lhs := [.f, .rmark], rhs := [.rmark] } (by decide)
      · exfalso
        have h_eq : Sym.lmark :: mid' ++ [Sym.rmark] = p ++ [.t, .rmark] ++ q := hs'_can.symm.trans hs'_eq
        have hq : q = [] := by
          cases q with
          | nil => rfl
          | cons a q' =>
            exfalso
            have h1 := congrArg List.reverse h_eq
            cases hrq : (a :: q').reverse with
            | nil => simp at hrq
            | cons c cr =>
              have hmem : Sym.rmark ∈ (Sym.lmark :: mid' ++ [Sym.rmark]).reverse.tail := by
                rw [h1, List.reverse_append, List.reverse_append, hrq]; simp
              simp only [List.append_assoc, List.reverse_append, List.reverse_cons, List.reverse_nil,
                List.nil_append, List.singleton_append, List.tail_cons, List.mem_append,
                List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with h | h
              · exact (hmid' .rmark h).2 rfl
              · cases h
        subst hq
        have hvs' : Val s' = 2 * evalFrom p 1 + 1 := by
          rw [hs'_eq]; simp [Val, evalFrom_append, evalFrom, evalSym]
        omega
    exact ⟨s'', (Steps.mono hX_sub hX).tail_to_stepsPlus hstep, hc'', hv''⟩
  · have hodd : Val s % 2 = 1 := by omega
    have hge9 : 9 ≤ Val s := by omega
    obtain ⟨s', hX, hnf⟩ := exists_x_nf_of_sn (s := s)
    have hc' : Canonical s' := canonical_steps_X hc hX
    have hv' : Val s' = Val s := val_steps_X13 hX
    rcases hc' with ⟨mid', hmid', hs'_can⟩
    have hbin : ∀ x ∈ mid', x = .f ∨ x = .t := no_ternary_of_x_nf hmid' (hs'_can ▸ hnf)
    have hlen3 : 3 ≤ mid'.length := by
      apply Classical.byContradiction
      intro hlt
      have hle2 : mid'.length ≤ 2 := by omega
      have h7 := val_binary_le_seven_of_len_le_two hbin hle2
      rw [← hs'_can, hv'] at h7
      omega
    obtain ⟨pre, b2, b1, b0, hmid_eq⟩ := binary_snoc3_of_len_ge_3 hlen3
    have hb2 : b2 = .f ∨ b2 = .t := hbin b2 (by rw [hmid_eq]; simp)
    have hb1 : b1 = .f ∨ b1 = .t := hbin b1 (by rw [hmid_eq]; simp)
    have hb0 : b0 = .f ∨ b0 = .t := hbin b0 (by rw [hmid_eq]; simp)
    let u := evalFrom (.lmark :: pre) 1
    have hpre_nodelim : ∀ x ∈ pre, x ≠ .lmark ∧ x ≠ .rmark :=
      fun x hx => hmid' x (by rw [hmid_eq]; simp [hx])
    have hs'_form : s' = (.lmark :: pre) ++ [b2, b1, b0, .rmark] := by
      rw [hs'_can, hmid_eq]; simp [List.append_assoc]
    rcases hb2 with rfl | rfl <;> rcases hb1 with rfl | rfl <;> rcases hb0 with rfl | rfl
    · exfalso; have hv8 : Val s' = 8 * u := by rw [hs'_form]; simp [Val, evalFrom_append, evalFrom, evalSym, u]; omega
      omega
    · exfalso; have hv8 : Val s' = 8 * u + 1 := by rw [hs'_form]; simp [Val, evalFrom_append, evalFrom, evalSym, u]; omega
      exact hno1 ⟨hge9, by omega⟩
    · exfalso; have hv8 : Val s' = 8 * u + 2 := by rw [hs'_form]; simp [Val, evalFrom_append, evalFrom, evalSym, u]; omega
      omega
    · let s'' := (.lmark :: pre) ++ [.d1, .f, .t, .rmark]
      have hstep : Step TOdd8_no1_7_rules s' s'' := by
        rw [hs'_form]
        simpa [s''] using Step.mk (R := TOdd8_no1_7_rules) (.lmark :: pre) []
          { lhs := [.f, .t, .t, .rmark], rhs := [.d1, .f, .t, .rmark] } (by decide)
      have hc'' : Canonical s'' := ⟨pre ++ [.d1, .f, .t], fun x hx => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with hp | rfl | rfl | rfl
        · exact hpre_nodelim x hp
        · exact ⟨by decide, by decide⟩
        · exact ⟨by decide, by decide⟩
        · exact ⟨by decide, by decide⟩, by simp [s'', List.append_assoc]⟩
      have hv'' : Val s'' = T (Val s) := by
        have h1 : Val s' = 8 * u + 3 := by rw [hs'_form]; simp [Val, evalFrom_append, evalFrom, evalSym, u]; omega
        have h2 : Val s'' = 12 * u + 5 := by simp [s'', Val, evalFrom_append, evalFrom, evalSym, u]; omega
        rw [← hv', h1, h2, show 8 * u + 3 = 2 * (4 * u + 1) + 1 by omega, T_odd]
        omega
      exact ⟨s'', (Steps.mono hX_sub hX).tail_to_stepsPlus hstep, hc'', hv''⟩
    · exfalso; have hv8 : Val s' = 8 * u + 4 := by rw [hs'_form]; simp [Val, evalFrom_append, evalFrom, evalSym, u]; omega
      omega
    · let s'' := (.lmark :: pre) ++ [.d2, .f, .f, .rmark]
      have hstep : Step TOdd8_no1_7_rules s' s'' := by
        rw [hs'_form]
        simpa [s''] using Step.mk (R := TOdd8_no1_7_rules) (.lmark :: pre) []
          { lhs := [.t, .f, .t, .rmark], rhs := [.d2, .f, .f, .rmark] } (by decide)
      have hc'' : Canonical s'' := ⟨pre ++ [.d2, .f, .f], fun x hx => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with hp | rfl | rfl | rfl
        · exact hpre_nodelim x hp
        · exact ⟨by decide, by decide⟩
        · exact ⟨by decide, by decide⟩
        · exact ⟨by decide, by decide⟩, by simp [s'', List.append_assoc]⟩
      have hv'' : Val s'' = T (Val s) := by
        have h1 : Val s' = 8 * u + 5 := by rw [hs'_form]; simp [Val, evalFrom_append, evalFrom, evalSym, u]; omega
        have h2 : Val s'' = 12 * u + 8 := by simp [s'', Val, evalFrom_append, evalFrom, evalSym, u]; omega
        rw [← hv', h1, h2, show 8 * u + 5 = 2 * (4 * u + 2) + 1 by omega, T_odd]
        omega
      exact ⟨s'', (Steps.mono hX_sub hX).tail_to_stepsPlus hstep, hc'', hv''⟩
    · exfalso; have hv8 : Val s' = 8 * u + 6 := by rw [hs'_form]; simp [Val, evalFrom_append, evalFrom, evalSym, u]; omega
      omega
    · exfalso; have hv8 : Val s' = 8 * u + 7 := by rw [hs'_form]; simp [Val, evalFrom_append, evalFrom, evalSym, u]; omega
      exact hno7 ⟨by omega, by omega⟩

/-- **R1 End-to-End Arithmetic Translation for `TOdd8_no1_7` (proved FROM `sn_TOdd8_no1_7`)**:
    Every `n ≥ 1` whose `T`-orbit avoids `{x : 9 ≤ x ∧ x % 8 = 1}` and `{x : 15 ≤ x ∧ x % 8 = 7}`
    reaches `1` under `iterT`. -/
theorem todd8_no1_7_convergent_certified :
    ∀ n : Nat, 1 ≤ n →
      (∀ k : Nat, (9 ≤ iterT k n → iterT k n % 8 ≠ 1) ∧
                  (15 ≤ iterT k n → iterT k n % 8 ≠ 7)) →
      ∃ k : Nat, iterT k n = 1 := by
  have hwf := (terminatesOn_iff_wf TOdd8_no1_7_rules Canonical).mp (terminatesOn_of_sn sn_TOdd8_no1_7)
  intro n hn havoid
  let s0 := toCanonical n
  have hc0 : Canonical s0 := canonical_toCanonical n
  have hacc0 : Acc (StepsPlusFrom13 TOdd8_no1_7_rules s0) s0 := acc_stepsPlusFrom13 hc0 (hwf.apply s0)
  have hrec : ∀ s, Acc (StepsPlusFrom13 TOdd8_no1_7_rules s0) s →
      Canonical s → Steps TOdd8_no1_7_rules s0 s →
      (∀ k : Nat, (9 ≤ iterT k (Val s) → iterT k (Val s) % 8 ≠ 1) ∧
                  (15 ≤ iterT k (Val s) → iterT k (Val s) % 8 ≠ 7)) →
      ∃ k : Nat, iterT k (Val s) = 1 := by
    intro s hacc
    induction hacc with
    | intro s _ ih =>
      intro hc hs hav
      by_cases hv1 : Val s = 1
      · exact ⟨0, by simp [iterT, hv1]⟩
      · by_cases hv3 : Val s = 3
        · exact ⟨5, by rw [hv3]; decide⟩
        · by_cases hv5 : Val s = 5
          · exact ⟨4, by rw [hv5]; decide⟩
          · by_cases hv7 : Val s = 7
            · exfalso
              have h17 := (hav 2).1
              rw [hv7] at h17
              exact absurd (h17 (by decide)) (by decide)
            · have hno1 : ¬ (9 ≤ Val s ∧ Val s % 8 = 1) := by
                intro ⟨h9, h1⟩
                exact (hav 0).1 (by simpa [iterT] using h9) (by simpa [iterT] using h1)
              have hno7 : ¬ (15 ≤ Val s ∧ Val s % 8 = 7) := by
                intro ⟨h15, h7⟩
                exact (hav 0).2 (by simpa [iterT] using h15) (by simpa [iterT] using h7)
              obtain ⟨s'', hplus, hc'', hv''⟩ :=
                exists_todd8_no1_7_step_of_avoiding hc ⟨hv1, hv3, hv5, hv7⟩ hno1 hno7
              have hspf := stepsPlusFrom13_of_stepsPlus hs hplus
              have hav' : ∀ k : Nat, (9 ≤ iterT k (Val s'') → iterT k (Val s'') % 8 ≠ 1) ∧
                          (15 ≤ iterT k (Val s'') → iterT k (Val s'') % 8 ≠ 7) := by
                intro k
                rw [hv'']
                exact ⟨fun h9 => (hav (k + 1)).1 (by simpa [iterT] using h9),
                       fun h15 => (hav (k + 1)).2 (by simpa [iterT] using h15)⟩
              obtain ⟨k', hk'⟩ := ih s'' hspf hc'' (steps_of_stepsPlusFrom13 hspf) hav'
              exact ⟨k' + 1, by simp [iterT, ← hv'', hk']⟩
  have hres := hrec s0 hacc0 hc0 (Steps.refl s0) (by rwa [val_toCanonical hn])
  rwa [val_toCanonical hn] at hres

/-! ### `S_rules` Semantics (`ValS`) & Simulation of `SyrStep` -/

def evalSymS : Sym → Nat → Nat
  | .f, x => 2 * x
  | .t, x => 2 * x + 1
  | .d0, x => 3 * x
  | .d1, x => 3 * x + 1
  | .d2, x => 3 * x + 2
  | .lmark, _ => 1
  | .rmark, x => 2 * x + 1

def evalFromS (s : List Sym) (x : Nat) : Nat :=
  s.foldl (fun acc σ => evalSymS σ acc) x

def ValS (s : List Sym) : Nat :=
  evalFromS s 1

def toCanonicalS (n : Nat) : List Sym :=
  toCanonical ((n - 1) / 2)

def iterSyr : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iterSyr k (SyrStep n)

theorem iterSyr_succ_right (k n : Nat) : iterSyr (k + 1) n = SyrStep (iterSyr k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => exact ih (SyrStep n)

theorem evalFromS_append (p q : List Sym) (x : Nat) :
    evalFromS (p ++ q) x = evalFromS q (evalFromS p x) := by
  simp [evalFromS, List.foldl_append]

private theorem evalFromS_eq_evalFrom_of_no_rmark {s : List Sym}
    (hno : .rmark ∉ s) (x : Nat) : evalFromS s x = evalFrom s x := by
  induction s generalizing x with
  | nil => rfl
  | cons σ rest ih =>
    have hσ : σ ≠ .rmark := fun h => hno (by simp [h])
    have hrest : .rmark ∉ rest := fun h => hno (by simp [h])
    simp only [evalFromS, evalFrom, List.foldl_cons]
    have hev : evalSymS σ x = evalSym σ x := by
      cases σ <;> simp_all [evalSymS, evalSym]
    rw [hev]
    exact ih hrest (evalSym σ x)

theorem valS_eq_two_mul_val_add_one {s : List Sym} (hc : Canonical s) :
    ValS s = 2 * Val s + 1 := by
  rcases hc with ⟨mid, hmid, rfl⟩
  have hno : .rmark ∉ Sym.lmark :: mid := by
    intro hm
    simp only [List.mem_cons] at hm
    rcases hm with hc | hm
    · cases hc
    · exact (hmid .rmark hm).2 rfl
  simp only [ValS, Val, evalFromS_append, evalFrom_append, evalFromS_eq_evalFrom_of_no_rmark hno]
  simp [evalFromS, evalFrom, evalSymS, evalSym]

theorem valS_toCanonicalS {n : Nat} (hn : 3 ≤ n) (hodd : n % 2 = 1) :
    Canonical (toCanonicalS n) ∧ ValS (toCanonicalS n) = n := by
  have hm : 1 ≤ (n - 1) / 2 := by omega
  refine ⟨canonical_toCanonical ((n - 1) / 2), ?_⟩
  unfold toCanonicalS
  rw [valS_eq_two_mul_val_add_one (canonical_toCanonical ((n - 1) / 2)), val_toCanonical hm]
  omega

theorem valS_step_X {s t : List Sym} (hc : Canonical s) (h : Step X_rules s t) :
    Canonical t ∧ ValS t = ValS s := by
  have hc' : Canonical t :=
    canonical_step_T hc (Step.mono (fun _ hr => List.mem_append_right DT_rules hr) h)
  refine ⟨hc', ?_⟩
  rw [valS_eq_two_mul_val_add_one hc', valS_eq_two_mul_val_add_one hc, val_step_X h]

private theorem suffix_nil_of_canonical_rmark {mid p pre q : List Sym}
    (hmid : ∀ z ∈ mid, z ≠ .lmark ∧ z ≠ .rmark)
    (heq : Sym.lmark :: mid ++ [Sym.rmark] = p ++ (pre ++ [Sym.rmark]) ++ q) : q = [] := by
  cases q with
  | nil => rfl
  | cons a q' =>
    exfalso
    have hrev := congrArg List.reverse heq
    cases hr : (a :: q').reverse with
    | nil =>
      have := congrArg List.length hr
      simp at this
    | cons c cr =>
      have hmem : Sym.rmark ∈ (Sym.lmark :: mid ++ [Sym.rmark]).reverse.tail := by
        rw [hrev, List.reverse_append, List.reverse_append, hr]
        simp
      simp only [List.append_assoc, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.singleton_append, List.tail_cons, List.mem_append,
        List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h
      · exact (hmid .rmark h).2 rfl
      · cases h

theorem valS_step_DS {s t : List Sym} (hc : Canonical s) (h : Step DS_rules s t) :
    Canonical t ∧ ValS t = SyrStep (ValS s) := by
  rcases hc with ⟨mid, hmid, hs_can⟩
  obtain ⟨p, q, r, hr, hs_eq, ht_eq⟩ := step_iff.mp h
  have h_eq : Sym.lmark :: mid ++ [Sym.rmark] = p ++ r.lhs ++ q := hs_can.symm.trans hs_eq
  simp only [DS_rules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · have hq : q = [] := suffix_nil_of_canonical_rmark (pre := [.f, .f]) hmid h_eq
    subst hq
    have h_eq' : Sym.lmark :: mid ++ [Sym.rmark] = (p ++ [.f, .f]) ++ [.rmark] := by
      simpa [List.append_assoc] using h_eq
    have hfront : Sym.lmark :: mid = p ++ [.f, .f] := by
      have hrev := congrArg List.reverse h_eq'
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append] at hrev
      injection hrev with _ htl
      have := congrArg List.reverse htl
      simpa [List.reverse_append] using this
    cases p with
    | nil => simp at hfront
    | cons x p' =>
      simp only [List.cons_append] at hfront
      injection hfront with hx hmid_eq
      subst hx
      have hp'_nodelim : ∀ z ∈ p', z ≠ .lmark ∧ z ≠ .rmark := fun z hz => hmid z (by rw [hmid_eq]; simp [hz])
      have hc' : Canonical t := ⟨p' ++ [.d0], fun z hz => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with hp | rfl
        · exact hp'_nodelim z hp
        · exact ⟨by decide, by decide⟩, by rw [ht_eq]; simp [List.append_assoc]⟩
      refine ⟨hc', ?_⟩
      let u := evalFrom (.lmark :: p') 1
      have hvs : ValS s = 8 * u + 1 := by
        rw [valS_eq_two_mul_val_add_one ⟨mid, hmid, hs_can⟩, hs_eq]
        simp [Val, evalFrom_append, evalFrom, evalSym, u]; omega
      have hvt : ValS t = 6 * u + 1 := by
        rw [valS_eq_two_mul_val_add_one hc', ht_eq]
        simp [Val, evalFrom_append, evalFrom, evalSym, u]; omega
      have hm8 : (8 * u + 1) % 8 = 1 := by omega
      rw [hvs, hvt]; unfold SyrStep; simp [hm8]; omega
  · have hq : q = [] := suffix_nil_of_canonical_rmark (pre := [.t, .f]) hmid h_eq
    subst hq
    have h_eq' : Sym.lmark :: mid ++ [Sym.rmark] = (p ++ [.t, .f]) ++ [.rmark] := by
      simpa [List.append_assoc] using h_eq
    have hfront : Sym.lmark :: mid = p ++ [.t, .f] := by
      have hrev := congrArg List.reverse h_eq'
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append] at hrev
      injection hrev with _ htl
      have := congrArg List.reverse htl
      simpa [List.reverse_append] using this
    cases p with
    | nil => simp at hfront
    | cons x p' =>
      simp only [List.cons_append] at hfront
      injection hfront with hx hmid_eq
      subst hx
      have hp'_nodelim : ∀ z ∈ p', z ≠ .lmark ∧ z ≠ .rmark := fun z hz => hmid z (by rw [hmid_eq]; simp [hz])
      have hc' : Canonical t := ⟨p', hp'_nodelim, by rw [ht_eq]; simp [List.append_assoc]⟩
      refine ⟨hc', ?_⟩
      let u := evalFrom (.lmark :: p') 1
      have hvs : ValS s = 8 * u + 5 := by
        rw [valS_eq_two_mul_val_add_one ⟨mid, hmid, hs_can⟩, hs_eq]
        simp [Val, evalFrom_append, evalFrom, evalSym, u]; omega
      have hvt : ValS t = 2 * u + 1 := by
        rw [valS_eq_two_mul_val_add_one hc', ht_eq]
        simp [Val, evalFrom_append, evalFrom, evalSym, u]
      have hne1 : (8 * u + 5) % 8 ≠ 1 := by omega
      have hm8 : (8 * u + 5) % 8 = 5 := by omega
      rw [hvs, hvt]; unfold SyrStep; simp [hne1, hm8]; omega
  · have hq : q = [] := suffix_nil_of_canonical_rmark (pre := [.t]) hmid h_eq
    subst hq
    have h_eq' : Sym.lmark :: mid ++ [Sym.rmark] = (p ++ [.t]) ++ [.rmark] := by
      simpa [List.append_assoc] using h_eq
    have hfront : Sym.lmark :: mid = p ++ [.t] := by
      have hrev := congrArg List.reverse h_eq'
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append] at hrev
      injection hrev with _ htl
      have := congrArg List.reverse htl
      simpa [List.reverse_append] using this
    cases p with
    | nil => simp at hfront
    | cons x p' =>
      simp only [List.cons_append] at hfront
      injection hfront with hx hmid_eq
      subst hx
      have hp'_nodelim : ∀ z ∈ p', z ≠ .lmark ∧ z ≠ .rmark := fun z hz => hmid z (by rw [hmid_eq]; simp [hz])
      have hc' : Canonical t := ⟨p' ++ [.d2], fun z hz => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with hp | rfl
        · exact hp'_nodelim z hp
        · exact ⟨by decide, by decide⟩, by rw [ht_eq]; simp [List.append_assoc]⟩
      refine ⟨hc', ?_⟩
      let u := evalFrom (.lmark :: p') 1
      have hvs : ValS s = 4 * u + 3 := by
        rw [valS_eq_two_mul_val_add_one ⟨mid, hmid, hs_can⟩, hs_eq]
        simp [Val, evalFrom_append, evalFrom, evalSym, u]; omega
      have hvt : ValS t = 6 * u + 5 := by
        rw [valS_eq_two_mul_val_add_one hc', ht_eq]
        simp [Val, evalFrom_append, evalFrom, evalSym, u]; omega
      rw [hvs, hvt]; unfold SyrStep
      have hne1 : (4 * u + 3) % 8 ≠ 1 := by omega
      have hne5 : (4 * u + 3) % 8 ≠ 5 := by omega
      have hm4 : (4 * u + 3) % 4 = 3 := by omega
      simp [hne1, hne5, hm4]; omega

theorem canonical_step_S {s t : List Sym} (hc : Canonical s) (h : Step S_rules s t) :
    Canonical t ∧ (ValS t = ValS s ∨ ValS t = SyrStep (ValS s)) := by
  rcases step_append_iff.mp h with hDS | hX
  · obtain ⟨hc', hv'⟩ := valS_step_DS hc hDS
    exact ⟨hc', Or.inr hv'⟩
  · obtain ⟨hc', hv'⟩ := valS_step_X hc hX
    exact ⟨hc', Or.inl hv'⟩

theorem exists_S_step_of_ge_seven {s : List Sym} (hc : Canonical s) (hge : 7 ≤ ValS s) :
    ∃ s', StepsPlus S_rules s s' ∧ Canonical s' ∧ ValS s' = SyrStep (ValS s) := by
  have hX_sub : ∀ r ∈ X_rules, r ∈ S_rules := fun _ hr => List.mem_append_right DS_rules hr
  have hDS_sub : ∀ r ∈ DS_rules, r ∈ S_rules := fun _ hr => List.mem_append_left X_rules hr
  obtain ⟨s', hX, hnf⟩ := exists_x_nf_of_sn (s := s)
  have hc' : Canonical s' := canonical_steps_X hc hX
  have hv_s' : Val s' = Val s := val_steps_X13 hX
  have hvs' : ValS s' = ValS s := by
    rw [valS_eq_two_mul_val_add_one hc', valS_eq_two_mul_val_add_one hc, hv_s']
  rcases hc' with ⟨mid', hmid', hs'_can⟩
  have hbin : ∀ x ∈ mid', x = .f ∨ x = .t := no_ternary_of_x_nf hmid' (hs'_can ▸ hnf)
  have hvs_form : ValS s' = 2 * Val s' + 1 := valS_eq_two_mul_val_add_one ⟨mid', hmid', hs'_can⟩
  have hmid_ne : mid' ≠ [] := by
    intro hnil
    rw [hnil] at hs'_can
    have hval1 : Val s' = 1 := by rw [hs'_can]; decide
    omega
  have hlen1 : 1 ≤ mid'.length := Nat.pos_of_ne_zero (fun h => hmid_ne (List.eq_nil_of_length_eq_zero h))
  have hsnoc1 : ∃ pre b0, mid' = pre ++ [b0] := by
    have hrev : 1 ≤ mid'.reverse.length := by simpa using hlen1
    cases hr : mid'.reverse with
    | nil => rw [hr] at hrev; simp at hrev
    | cons b0 rest =>
      refine ⟨rest.reverse, b0, ?_⟩
      have := congrArg List.reverse hr
      simpa using this
  obtain ⟨pre, b0, hmid_eq⟩ := hsnoc1
  have hb0 : b0 = .f ∨ b0 = .t := hbin b0 (by rw [hmid_eq]; simp)
  have hc'_again : Canonical s' := ⟨mid', hmid', hs'_can⟩
  rcases hb0 with rfl | rfl
  · have hpre_ne : pre ≠ [] := by
      intro hnil
      rw [hnil, List.nil_append] at hmid_eq
      rw [hmid_eq] at hs'_can
      have hval2 : Val s' = 2 := by rw [hs'_can]; decide
      omega
    have hpre_len1 : 1 ≤ pre.length := Nat.pos_of_ne_zero (fun h => hpre_ne (List.eq_nil_of_length_eq_zero h))
    have hpre_snoc : ∃ pre' b1, pre = pre' ++ [b1] := by
      have hrev : 1 ≤ pre.reverse.length := by simpa using hpre_len1
      cases hr : pre.reverse with
      | nil => rw [hr] at hrev; simp at hrev
      | cons b1 rest =>
        refine ⟨rest.reverse, b1, ?_⟩
        have := congrArg List.reverse hr
        simpa using this
    obtain ⟨pre', b1, hpre_eq⟩ := hpre_snoc
    have hb1 : b1 = .f ∨ b1 = .t := hbin b1 (by rw [hmid_eq, hpre_eq]; simp)
    have hs'_form : s' = (.lmark :: pre') ++ [b1, .f, .rmark] := by
      rw [hs'_can, hmid_eq, hpre_eq]; simp [List.append_assoc]
    rcases hb1 with rfl | rfl
    · let s'' := (.lmark :: pre') ++ [.d0, .rmark]
      have hDS : Step DS_rules s' s'' := by
        rw [hs'_form]
        simpa [s''] using Step.mk (R := DS_rules) (.lmark :: pre') []
          { lhs := [.f, .f, .rmark], rhs := [.d0, .rmark] } (by decide)
      obtain ⟨hc'', hv''⟩ := valS_step_DS hc'_again hDS
      exact ⟨s'', (Steps.mono hX_sub hX).tail_to_stepsPlus (hDS.mono hDS_sub), hc'', by rwa [hvs'] at hv''⟩
    · let s'' := (.lmark :: pre') ++ [.rmark]
      have hDS : Step DS_rules s' s'' := by
        rw [hs'_form]
        simpa [s''] using Step.mk (R := DS_rules) (.lmark :: pre') []
          { lhs := [.t, .f, .rmark], rhs := [.rmark] } (by decide)
      obtain ⟨hc'', hv''⟩ := valS_step_DS hc'_again hDS
      exact ⟨s'', (Steps.mono hX_sub hX).tail_to_stepsPlus (hDS.mono hDS_sub), hc'', by rwa [hvs'] at hv''⟩
  · have hs'_form : s' = (.lmark :: pre) ++ [.t, .rmark] := by
      rw [hs'_can, hmid_eq]; simp [List.append_assoc]
    let s'' := (.lmark :: pre) ++ [.d2, .rmark]
    have hDS : Step DS_rules s' s'' := by
      rw [hs'_form]
      simpa [s''] using Step.mk (R := DS_rules) (.lmark :: pre) []
        { lhs := [.t, .rmark], rhs := [.d2, .rmark] } (by decide)
    obtain ⟨hc'', hv''⟩ := valS_step_DS hc'_again hDS
    exact ⟨s'', (Steps.mono hX_sub hX).tail_to_stepsPlus (hDS.mono hDS_sub), hc'', by rwa [hvs'] at hv''⟩

private theorem iterT_one_of_syrStep {x : Nat} (hx : 1 ≤ x) (hodd : x % 2 = 1)
    (hreach : ∃ m : Nat, iterT m (SyrStep x) = 1) :
    ∃ m' : Nat, iterT m' x = 1 := by
  obtain ⟨m, hm⟩ := hreach
  have hm8 : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  rcases hm8 with h1 | h3 | h5 | h7
  · rw [syrStep_eq_T2_of_1mod8 h1] at hm
    refine ⟨2 + m, ?_⟩
    rw [iterT_add13 2 m x]
    exact hm
  · rw [syrStep_eq_T_of_3mod4 (by omega)] at hm
    exact ⟨m + 1, hm⟩
  · let q := x / 8
    have hx5 : x = 8 * q + 5 := by omega
    have hSyr : SyrStep x = 2 * q + 1 := by
      have hne1 : x % 8 ≠ 1 := by omega
      unfold SyrStep; rw [if_neg hne1, if_pos h5]
    by_cases hx_eq5 : x = 5
    · subst hx_eq5; exact ⟨4, by decide⟩
    · have hSyr_gt1 : 1 < SyrStep x := by omega
      cases m with
      | zero => simp [iterT] at hm; omega
      | succ m' =>
        have hT3 : iterT 3 x = T (SyrStep x) := by
          rw [hSyr, hx5]
          have hT1 : T (8 * q + 5) = 12 * q + 8 := by
            rw [show 8 * q + 5 = 2 * (4 * q + 2) + 1 by omega, T_odd]; omega
          have hT2 : T (12 * q + 8) = 6 * q + 4 := by
            rw [show 12 * q + 8 = 2 * (6 * q + 4) by omega, T_even]
          have hT3' : T (6 * q + 4) = 3 * q + 2 := by
            rw [show 6 * q + 4 = 2 * (3 * q + 2) by omega, T_even]
          have hTSyr : T (2 * q + 1) = 3 * q + 2 := by
            rw [T_odd]
          show T (T (T (8 * q + 5))) = T (2 * q + 1)
          rw [hT1, hT2, hT3', hTSyr]
        have hm' : iterT m' (iterT 3 x) = 1 := by
          rw [hT3]; exact hm
        refine ⟨3 + m', ?_⟩
        rw [iterT_add13 3 m' x]
        exact hm'
  · rw [syrStep_eq_T_of_3mod4 (by omega)] at hm
    exact ⟨m + 1, hm⟩

private theorem iterT_one_of_iterSyr_35 {n k : Nat} (hn : 3 ≤ n) (hodd : n % 2 = 1)
    (h35 : iterSyr k n = 3 ∨ iterSyr k n = 5) :
    ∃ m : Nat, iterT m n = 1 := by
  induction k generalizing n with
  | zero =>
    rcases h35 with rfl | rfl
    · exact ⟨5, by decide⟩
    · exact ⟨4, by decide⟩
  | succ k ih =>
    by_cases hn3 : n = 3
    · subst hn3; exact ⟨5, by decide⟩
    · by_cases hn5 : n = 5
      · subst hn5; exact ⟨4, by decide⟩
      · have hge7 : 7 ≤ n := by omega
        have hsyr : 3 ≤ SyrStep n ∧ SyrStep n % 2 = 1 := by
          unfold SyrStep
          split
          · omega
          · split
            · omega
            · split
              · omega
              · omega
        exact iterT_one_of_syrStep (by omega) hodd (ih hsyr.1 hsyr.2 h35)

private theorem s_avoiding_convergent_of_sn (R : SRS Sym) (hsn : SN R)
    (n : Nat) (_hn : 3 ≤ n) (_hodd : n % 2 = 1)
    (hsim : ∃ f : Nat → List Sym, Canonical (f 0) ∧ ValS (f 0) = n ∧
      ∀ i, ValS (f i) ≠ 3 → ValS (f i) ≠ 5 →
        StepsPlus R (f i) (f (i + 1)) ∧ ValS (f (i + 1)) = SyrStep (ValS (f i))) :
    ∃ k : Nat, iterSyr k n = 3 ∨ iterSyr k n = 5 := by
  obtain ⟨f, hc0, hf0, hfstep⟩ := hsim
  apply Classical.byContradiction
  intro hnone
  have hval : ∀ i, ValS (f i) = iterSyr i n := by
    intro i
    induction i with
    | zero => exact hf0
    | succ j ih =>
      have hj_ne3 : ValS (f j) ≠ 3 := by
        rw [ih]; intro heq; exact hnone ⟨j, Or.inl heq⟩
      have hj_ne5 : ValS (f j) ≠ 5 := by
        rw [ih]; intro heq; exact hnone ⟨j, Or.inr heq⟩
      rw [(hfstep j hj_ne3 hj_ne5).2, ih]
      exact (iterSyr_succ_right j n).symm
  have hne3 : ∀ i, ValS (f i) ≠ 3 := fun i h => hnone ⟨i, Or.inl (hval i ▸ h)⟩
  have hne5 : ∀ i, ValS (f i) ≠ 5 := fun i h => hnone ⟨i, Or.inr (hval i ▸ h)⟩
  have hwf := (terminatesOn_iff_wf R Canonical).mp (terminatesOn_of_sn hsn)
  have hacc0 : Acc (StepsPlusFrom13 R (f 0)) (f 0) := acc_stepsPlusFrom13 hc0 (hwf.apply (f 0))
  have hno : ∀ s, Acc (StepsPlusFrom13 R (f 0)) s →
      ∀ i, f i = s → Steps R (f 0) s → False := by
    intro s hacc
    induction hacc with
    | intro s _ ih =>
      intro i hi hsteps
      subst hi
      have hplus := (hfstep i (hne3 i) (hne5 i)).1
      have hspf := stepsPlusFrom13_of_stepsPlus hsteps hplus
      exact ih (f (i + 1)) hspf (i + 1) rfl (steps_of_stepsPlusFrom13 hspf)
  exact hno (f 0) hacc0 0 rfl (Steps.refl (f 0))

/-- **R1 End-to-End Arithmetic Bridge for `S_without_3` (proved FROM `sn_S_without_3`)**:
    Any canonical odd `SyrStep` orbit whose `S`-derivation avoids `f0 → 0f` reaches `{3, 5}`
    (and hence `1` under `iterT`). -/
theorem s_without_3_avoiding_convergent (n : Nat) (hn : 3 ≤ n) (hodd : n % 2 = 1)
    (hsim : ∃ f : Nat → List Sym, Canonical (f 0) ∧ ValS (f 0) = n ∧
      ∀ i, ValS (f i) ≠ 3 → ValS (f i) ≠ 5 →
        StepsPlus S_without_3_rules (f i) (f (i + 1)) ∧
        ValS (f (i + 1)) = SyrStep (ValS (f i))) :
    (∃ k : Nat, iterSyr k n = 3 ∨ iterSyr k n = 5) ∧ (∃ k : Nat, iterT k n = 1) := by
  have h35 := s_avoiding_convergent_of_sn S_without_3_rules sn_S_without_3 n hn hodd hsim
  obtain ⟨k, hk⟩ := h35
  exact ⟨⟨k, hk⟩, iterT_one_of_iterSyr_35 hn hodd hk⟩

/-- **R1 End-to-End Arithmetic Bridge for `S_without_8` (proved FROM `sn_S_without_8`)**:
    Any canonical odd `SyrStep` orbit whose `S`-derivation avoids `t2 → 2t` reaches `{3, 5}`
    (and hence `1` under `iterT`). -/
theorem s_without_8_avoiding_convergent (n : Nat) (hn : 3 ≤ n) (hodd : n % 2 = 1)
    (hsim : ∃ f : Nat → List Sym, Canonical (f 0) ∧ ValS (f 0) = n ∧
      ∀ i, ValS (f i) ≠ 3 → ValS (f i) ≠ 5 →
        StepsPlus S_without_8_rules (f i) (f (i + 1)) ∧
        ValS (f (i + 1)) = SyrStep (ValS (f i))) :
    (∃ k : Nat, iterSyr k n = 3 ∨ iterSyr k n = 5) ∧ (∃ k : Nat, iterT k n = 1) := by
  have h35 := s_avoiding_convergent_of_sn S_without_8_rules sn_S_without_8 n hn hodd hsim
  obtain ⟨k, hk⟩ := h35
  exact ⟨⟨k, hk⟩, iterT_one_of_iterSyr_35 hn hodd hk⟩

/-! ## 2. R2 Visitation-Theorem Frontier (`M ∈ {8, 12, 16, 24, 32, 36, 48, 72, 96}`) -/

private def chunkGet {α : Type} (t : List (List α)) (d : α) (i : Nat) : α :=
  (t.getD (i / 16) []).getD (i % 16) d

/-! ### Track B Frontier `M = 8` (`δ_res = 4/16`, residues `[6, 12, 14, 15]`) -/

def resPredTable_8 : List (List Bool) :=
[
    [false, false, false, false, false, false, true, false, false, false, false, false, true, false, true, true]
  ]

def resPred_8 (n : Nat) : Bool :=
  chunkGet resPredTable_8 false (n % 16)

theorem resPred_8_periodic (n : Nat) : resPred_8 (n + 2 * 8) = resPred_8 n := by
  simp [resPred_8]

def m8RankChunks : List (List Nat) :=
[
    [1, 1, 1, 2, 1, 1, 0, 3, 1, 0, 1, 2, 0, 1, 0, 0]
  ]

def m8Rank13 (n : Nat) : Nat :=
  chunkGet m8RankChunks 0 (n % 16)

private theorem m8_check_ok : checkNo3Mod4Rank 8 resPred_8 m8Rank13 = true := by decide

theorem vt_M8_orbit :
    ∀ n : Nat, 1 ≤ n →
      (∃ K : Nat, ∀ k : Nat, K ≤ k → iterT k n ≠ 1 → resPred_8 (iterT k n) = false) →
      ∃ k : Nat, iterT k n = 1 :=
  vt_of_rank_no_3mod4_scc 8 (by decide) (by decide) resPred_8 m8Rank13
    resPred_8_periodic (fun n => by simp [m8Rank13]) m8_check_ok

theorem sn_vt_M8 :
    SN (labelledComplement (labelledT 8 (by decide))
      (dtRulesForResidues 8 (by decide) resPred_8)) :=
  (sn_labelledT_diff_iff_orbit_vt 8 (by decide) resPred_8 resPred_8_periodic).mpr vt_M8_orbit

theorem not_sn_TMinus_vt_M8 :
    ¬ SN (labelledComplement (labelSRS (collatzModAct 8 (by decide)) (finList 8) TMinus_SRS)
      (X_minus 8 (by decide) resPred_8)) :=
  not_sn_TMinus_lab_diff 8 (by decide) resPred_8 (by decide)

theorem not_sn_FiveNPlus1_vt_M8 :
    ¬ SN (labelledComplement (labelSRS (fiveN1ModAct 8 (by decide)) (finList 8) FiveNPlus1_SRS)
      (X_5n1 8 (by decide) resPred_8)) :=
  not_sn_FiveNPlus1_lab_diff 8 (by decide) resPred_8 (by decide)

/-! ### Track B Frontier `M = 12` (`δ_res = 10/24`, residues `[0, 3, 6, 12, 14, 15, 18, 21, 22, 23]`) -/

def resPredTable_12 : List (List Bool) :=
[
    [true, false, false, true, false, false, true, false, false, false, false, false, true, false, true, true],
    [false, false, true, false, false, true, true, true]
  ]

def resPred_12 (n : Nat) : Bool :=
  chunkGet resPredTable_12 false (n % 24)

theorem resPred_12_periodic (n : Nat) : resPred_12 (n + 2 * 12) = resPred_12 n := by
  simp [resPred_12]

def m12RankChunks : List (List Nat) :=
[
    [0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 0, 0, 0]
  ]

def m12Rank13 (n : Nat) : Nat :=
  chunkGet m12RankChunks 0 (n % 24)

private theorem m12_check_ok : checkNo3Mod4Rank 12 resPred_12 m12Rank13 = true := by decide

theorem vt_M12_orbit :
    ∀ n : Nat, 1 ≤ n →
      (∃ K : Nat, ∀ k : Nat, K ≤ k → iterT k n ≠ 1 → resPred_12 (iterT k n) = false) →
      ∃ k : Nat, iterT k n = 1 :=
  vt_of_rank_no_3mod4_scc 12 (by decide) (by decide) resPred_12 m12Rank13
    resPred_12_periodic (fun n => by simp [m12Rank13]) m12_check_ok

theorem sn_vt_M12 :
    SN (labelledComplement (labelledT 12 (by decide))
      (dtRulesForResidues 12 (by decide) resPred_12)) :=
  (sn_labelledT_diff_iff_orbit_vt 12 (by decide) resPred_12 resPred_12_periodic).mpr vt_M12_orbit

theorem not_sn_TMinus_vt_M12 :
    ¬ SN (labelledComplement (labelSRS (collatzModAct 12 (by decide)) (finList 12) TMinus_SRS)
      (X_minus 12 (by decide) resPred_12)) :=
  not_sn_TMinus_lab_diff 12 (by decide) resPred_12 (by decide)

theorem not_sn_FiveNPlus1_vt_M12 :
    ¬ SN (labelledComplement (labelSRS (fiveN1ModAct 12 (by decide)) (finList 12) FiveNPlus1_SRS)
      (X_5n1 12 (by decide) resPred_12)) :=
  not_sn_FiveNPlus1_lab_diff 12 (by decide) resPred_12 (by decide)

/-! ### Track B Frontier `M = 16` (`δ_res = 13/32`, residues `[0, 3, 6, 11, 12, 14, 15, 21, 22, 24, 28, 30, 31]`) -/

def resPredTable_16 : List (List Bool) :=
[
    [true, false, false, true, false, false, true, false, false, false, false, true, true, false, true, true],
    [false, false, false, false, false, true, true, false, true, false, false, false, true, false, true, true]
  ]

def resPred_16 (n : Nat) : Bool :=
  chunkGet resPredTable_16 false (n % 32)

theorem resPred_16_periodic (n : Nat) : resPred_16 (n + 2 * 16) = resPred_16 n := by
  simp [resPred_16]

def m16RankChunks : List (List Nat) :=
[
    [0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 0, 0, 2, 0, 0],
    [3, 2, 1, 3, 2, 0, 0, 4, 0, 0, 2, 1, 0, 0, 0, 0]
  ]

def m16Rank13 (n : Nat) : Nat :=
  chunkGet m16RankChunks 0 (n % 32)

private theorem m16_check_ok : checkNo3Mod4Rank 16 resPred_16 m16Rank13 = true := by decide

theorem vt_M16_orbit :
    ∀ n : Nat, 1 ≤ n →
      (∃ K : Nat, ∀ k : Nat, K ≤ k → iterT k n ≠ 1 → resPred_16 (iterT k n) = false) →
      ∃ k : Nat, iterT k n = 1 :=
  vt_of_rank_no_3mod4_scc 16 (by decide) (by decide) resPred_16 m16Rank13
    resPred_16_periodic (fun n => by simp [m16Rank13]) m16_check_ok

theorem sn_vt_M16 :
    SN (labelledComplement (labelledT 16 (by decide))
      (dtRulesForResidues 16 (by decide) resPred_16)) :=
  (sn_labelledT_diff_iff_orbit_vt 16 (by decide) resPred_16 resPred_16_periodic).mpr vt_M16_orbit

theorem not_sn_TMinus_vt_M16 :
    ¬ SN (labelledComplement (labelSRS (collatzModAct 16 (by decide)) (finList 16) TMinus_SRS)
      (X_minus 16 (by decide) resPred_16)) :=
  not_sn_TMinus_lab_diff 16 (by decide) resPred_16 (by decide)

theorem not_sn_FiveNPlus1_vt_M16 :
    ¬ SN (labelledComplement (labelSRS (fiveN1ModAct 16 (by decide)) (finList 16) FiveNPlus1_SRS)
      (X_5n1 16 (by decide) resPred_16)) :=
  not_sn_FiveNPlus1_lab_diff 16 (by decide) resPred_16 (by decide)

/-! ### Track B Frontier `M = 24` (`δ_res = 6/48`, residues `[2, 14, 38, 42, 44, 47]`) -/

def resPredTable_24 : List (List Bool) :=
[
    [false, false, true, false, false, false, false, false, false, false, false, false, false, false, true, false],
    [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
    [false, false, false, false, false, false, true, false, false, false, true, false, true, false, false, true]
  ]

def resPred_24 (n : Nat) : Bool :=
  chunkGet resPredTable_24 false (n % 48)

theorem resPred_24_periodic (n : Nat) : resPred_24 (n + 2 * 24) = resPred_24 n := by
  simp [resPred_24]

def m24RankChunks : List (List Nat) :=
[
    [8, 2, 0, 2, 1, 1, 3, 3, 1, 0, 1, 2, 6, 1, 0, 4],
    [1, 1, 3, 2, 1, 2, 3, 3, 7, 0, 1, 2, 0, 1, 5, 4],
    [1, 2, 1, 2, 4, 1, 0, 3, 1, 0, 0, 2, 0, 2, 4, 0]
  ]

def m24Rank13 (n : Nat) : Nat :=
  chunkGet m24RankChunks 0 (n % 48)

private theorem m24_check_ok : checkNo3Mod4Rank 24 resPred_24 m24Rank13 = true := by decide

theorem vt_M24_orbit :
    ∀ n : Nat, 1 ≤ n →
      (∃ K : Nat, ∀ k : Nat, K ≤ k → iterT k n ≠ 1 → resPred_24 (iterT k n) = false) →
      ∃ k : Nat, iterT k n = 1 :=
  vt_of_rank_no_3mod4_scc 24 (by decide) (by decide) resPred_24 m24Rank13
    resPred_24_periodic (fun n => by simp [m24Rank13]) m24_check_ok

theorem sn_vt_M24 :
    SN (labelledComplement (labelledT 24 (by decide))
      (dtRulesForResidues 24 (by decide) resPred_24)) :=
  (sn_labelledT_diff_iff_orbit_vt 24 (by decide) resPred_24 resPred_24_periodic).mpr vt_M24_orbit

theorem not_sn_TMinus_vt_M24 :
    ¬ SN (labelledComplement (labelSRS (collatzModAct 24 (by decide)) (finList 24) TMinus_SRS)
      (X_minus 24 (by decide) resPred_24)) :=
  not_sn_TMinus_lab_diff 24 (by decide) resPred_24 (by decide)

theorem not_sn_FiveNPlus1_vt_M24 :
    ¬ SN (labelledComplement (labelSRS (fiveN1ModAct 24 (by decide)) (finList 24) FiveNPlus1_SRS)
      (X_5n1 24 (by decide) resPred_24)) :=
  not_sn_FiveNPlus1_lab_diff 24 (by decide) resPred_24 (by decide)

/-! ### Track B Frontier `M = 32` (`δ_res = 24/64`, residues `[0, 2, 9, 12, 20, 21, 24, 28, 29, 32, 36, 42, 44, 45, 47, 48, 49, 50, 53, 56, 57, 58, 60, 63]`) -/

def resPredTable_32 : List (List Bool) :=
[
    [true, false, true, false, false, false, false, false, false, true, false, false, true, false, false, false],
    [false, false, false, false, true, true, false, false, true, false, false, false, true, true, false, false],
    [true, false, false, false, true, false, false, false, false, false, true, false, true, true, false, true],
    [true, true, true, false, false, true, false, false, true, true, true, false, true, false, false, true]
  ]

def resPred_32 (n : Nat) : Bool :=
  chunkGet resPredTable_32 false (n % 64)

theorem resPred_32_periodic (n : Nat) : resPred_32 (n + 2 * 32) = resPred_32 n := by
  simp [resPred_32]

def m32RankChunks : List (List Nat) :=
[
    [0, 3, 0, 6, 3, 5, 7, 15, 4, 0, 6, 2, 0, 0, 16, 8],
    [5, 1, 12, 1, 0, 0, 15, 7, 0, 8, 0, 12, 0, 0, 9, 9],
    [0, 13, 2, 0, 0, 0, 2, 13, 1, 11, 0, 14, 0, 0, 8, 0],
    [0, 0, 0, 1, 0, 0, 13, 2, 0, 0, 0, 9, 0, 0, 10, 0]
  ]

def m32Rank13 (n : Nat) : Nat :=
  chunkGet m32RankChunks 0 (n % 64)

private theorem m32_check_ok : checkNo3Mod4Rank 32 resPred_32 m32Rank13 = true := by decide

theorem vt_M32_orbit :
    ∀ n : Nat, 1 ≤ n →
      (∃ K : Nat, ∀ k : Nat, K ≤ k → iterT k n ≠ 1 → resPred_32 (iterT k n) = false) →
      ∃ k : Nat, iterT k n = 1 :=
  vt_of_rank_no_3mod4_scc 32 (by decide) (by decide) resPred_32 m32Rank13
    resPred_32_periodic (fun n => by simp [m32Rank13]) m32_check_ok

theorem sn_vt_M32 :
    SN (labelledComplement (labelledT 32 (by decide))
      (dtRulesForResidues 32 (by decide) resPred_32)) :=
  (sn_labelledT_diff_iff_orbit_vt 32 (by decide) resPred_32 resPred_32_periodic).mpr vt_M32_orbit

theorem not_sn_TMinus_vt_M32 :
    ¬ SN (labelledComplement (labelSRS (collatzModAct 32 (by decide)) (finList 32) TMinus_SRS)
      (X_minus 32 (by decide) resPred_32)) :=
  not_sn_TMinus_lab_diff 32 (by decide) resPred_32 (by decide)

theorem not_sn_FiveNPlus1_vt_M32 :
    ¬ SN (labelledComplement (labelSRS (fiveN1ModAct 32 (by decide)) (finList 32) FiveNPlus1_SRS)
      (X_5n1 32 (by decide) resPred_32)) :=
  not_sn_FiveNPlus1_lab_diff 32 (by decide) resPred_32 (by decide)

/-! ### Track B Frontier `M = 36` (`δ_res = 11/72`, residues `[2, 8, 20, 28, 29, 31, 44, 49, 56, 65, 71]`) -/

def resPredTable_36 : List (List Bool) :=
[
    [false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false],
    [false, false, false, false, true, false, false, false, false, false, false, false, true, true, false, true],
    [false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false],
    [false, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false],
    [false, true, false, false, false, false, false, true]
  ]

def resPred_36 (n : Nat) : Bool :=
  chunkGet resPredTable_36 false (n % 72)

theorem resPred_36_periodic (n : Nat) : resPred_36 (n + 2 * 36) = resPred_36 n := by
  simp [resPred_36]

def m36RankChunks : List (List Nat) :=
[
    [12, 7, 0, 3, 7, 0, 6, 5, 0, 9, 3, 3, 11, 0, 6, 5],
    [0, 2, 10, 0, 0, 6, 5, 4, 12, 7, 1, 3, 0, 0, 6, 0],
    [3, 9, 3, 3, 11, 0, 6, 5, 0, 2, 10, 0, 0, 6, 5, 4],
    [12, 0, 8, 3, 2, 0, 6, 5, 0, 9, 0, 3, 11, 0, 1, 5],
    [6, 0, 10, 0, 5, 6, 4, 0]
  ]

def m36Rank13 (n : Nat) : Nat :=
  chunkGet m36RankChunks 0 (n % 72)

private theorem m36_check_ok : checkNo3Mod4Rank 36 resPred_36 m36Rank13 = true := by decide

theorem vt_M36_orbit :
    ∀ n : Nat, 1 ≤ n →
      (∃ K : Nat, ∀ k : Nat, K ≤ k → iterT k n ≠ 1 → resPred_36 (iterT k n) = false) →
      ∃ k : Nat, iterT k n = 1 :=
  vt_of_rank_no_3mod4_scc 36 (by decide) (by decide) resPred_36 m36Rank13
    resPred_36_periodic (fun n => by simp [m36Rank13]) m36_check_ok

theorem sn_vt_M36 :
    SN (labelledComplement (labelledT 36 (by decide))
      (dtRulesForResidues 36 (by decide) resPred_36)) :=
  (sn_labelledT_diff_iff_orbit_vt 36 (by decide) resPred_36 resPred_36_periodic).mpr vt_M36_orbit

theorem not_sn_TMinus_vt_M36 :
    ¬ SN (labelledComplement (labelSRS (collatzModAct 36 (by decide)) (finList 36) TMinus_SRS)
      (X_minus 36 (by decide) resPred_36)) :=
  not_sn_TMinus_lab_diff 36 (by decide) resPred_36 (by decide)

theorem not_sn_FiveNPlus1_vt_M36 :
    ¬ SN (labelledComplement (labelSRS (fiveN1ModAct 36 (by decide)) (finList 36) FiveNPlus1_SRS)
      (X_5n1 36 (by decide) resPred_36)) :=
  not_sn_FiveNPlus1_lab_diff 36 (by decide) resPred_36 (by decide)

/-! ### Track B Frontier `M = 48` (`δ_res = 62/96`, residues `[1, 2, 3, 4, 9, 11, 12, 15, 18, 19, 20, 21, 23, 24, 27, 28, 29, 31, 32, 35, 36, 39, 42, 43, 44, 45, 47, 48, 49, 50, 51, 53, 56, 57, 58, 59, 60, 63, 64, 65, 66, 67, 69, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 84, 85, 87, 88, 89, 90, 92, 93, 95]`) -/

def resPredTable_48 : List (List Bool) :=
[
    [false, true, true, true, true, false, false, false, false, true, false, true, true, false, false, true],
    [false, false, true, true, true, true, false, true, true, false, false, true, true, true, false, true],
    [true, false, false, true, true, false, false, true, false, false, true, true, true, true, false, true],
    [true, true, true, true, false, true, false, false, true, true, true, true, true, false, false, true],
    [true, true, true, true, false, true, false, true, true, true, true, true, true, true, false, true],
    [true, true, false, false, true, true, false, true, true, true, true, false, true, true, false, true]
  ]

def resPred_48 (n : Nat) : Bool :=
  chunkGet resPredTable_48 false (n % 96)

theorem resPred_48_periodic (n : Nat) : resPred_48 (n + 2 * 48) = resPred_48 n := by
  simp [resPred_48]

def m48RankChunks : List (List Nat) :=
[
    [0, 0, 0, 0, 0, 8, 0, 0, 7, 0, 9, 0, 0, 5, 2, 0],
    [8, 5, 0, 0, 0, 0, 0, 0, 0, 6, 5, 0, 0, 0, 0, 0],
    [0, 0, 5, 0, 0, 8, 0, 0, 6, 3, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 6, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 5, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 4, 0, 0, 0, 5, 0, 0, 0, 0, 4, 0, 0, 0, 0]
  ]

def m48Rank13 (n : Nat) : Nat :=
  chunkGet m48RankChunks 0 (n % 96)

private theorem m48_check_ok : checkNo3Mod4Rank 48 resPred_48 m48Rank13 = true := by decide

theorem vt_M48_orbit :
    ∀ n : Nat, 1 ≤ n →
      (∃ K : Nat, ∀ k : Nat, K ≤ k → iterT k n ≠ 1 → resPred_48 (iterT k n) = false) →
      ∃ k : Nat, iterT k n = 1 :=
  vt_of_rank_no_3mod4_scc 48 (by decide) (by decide) resPred_48 m48Rank13
    resPred_48_periodic (fun n => by simp [m48Rank13]) m48_check_ok

theorem sn_vt_M48 :
    SN (labelledComplement (labelledT 48 (by decide))
      (dtRulesForResidues 48 (by decide) resPred_48)) :=
  (sn_labelledT_diff_iff_orbit_vt 48 (by decide) resPred_48 resPred_48_periodic).mpr vt_M48_orbit

theorem not_sn_TMinus_vt_M48 :
    ¬ SN (labelledComplement (labelSRS (collatzModAct 48 (by decide)) (finList 48) TMinus_SRS)
      (X_minus 48 (by decide) resPred_48)) :=
  not_sn_TMinus_lab_diff 48 (by decide) resPred_48 (by decide)

theorem not_sn_FiveNPlus1_vt_M48 :
    ¬ SN (labelledComplement (labelSRS (fiveN1ModAct 48 (by decide)) (finList 48) FiveNPlus1_SRS)
      (X_5n1 48 (by decide) resPred_48)) :=
  not_sn_FiveNPlus1_lab_diff 48 (by decide) resPred_48 (by decide)

/-! ### Track B Frontier `M = 72` (`δ_res = 62/144`, residues `[0, 1, 2, 4, 8, 12, 16, 18, 20, 24, 28, 32, 36, 40, 42, 44, 48, 50, 56, 58, 60, 66, 72, 74, 76, 80, 84, 88, 89, 90, 92, 93, 96, 97, 98, 100, 101, 105, 106, 108, 109, 112, 113, 114, 116, 117, 120, 121, 122, 124, 125, 128, 129, 130, 132, 133, 137, 138, 139, 140, 141, 143]`) -/

def resPredTable_72 : List (List Bool) :=
[
    [true, true, true, false, true, false, false, false, true, false, false, false, true, false, false, false],
    [true, false, true, false, true, false, false, false, true, false, false, false, true, false, false, false],
    [true, false, false, false, true, false, false, false, true, false, true, false, true, false, false, false],
    [true, false, true, false, false, false, false, false, true, false, true, false, true, false, false, false],
    [false, false, true, false, false, false, false, false, true, false, true, false, true, false, false, false],
    [true, false, false, false, true, false, false, false, true, true, true, false, true, true, false, false],
    [true, true, true, false, true, true, false, false, false, true, true, false, true, true, false, false],
    [true, true, true, false, true, true, false, false, true, true, true, false, true, true, false, false],
    [true, true, true, false, true, true, false, false, false, true, true, true, true, true, false, true]
  ]

def resPred_72 (n : Nat) : Bool :=
  chunkGet resPredTable_72 false (n % 144)

theorem resPred_72_periodic (n : Nat) : resPred_72 (n + 2 * 72) = resPred_72 n := by
  simp [resPred_72]

def m72RankChunks : List (List Nat) :=
[
    [0, 0, 0, 1, 0, 0, 10, 4, 0, 8, 1, 3, 0, 0, 7, 6],
    [0, 2, 0, 1, 0, 4, 4, 4, 0, 8, 1, 9, 0, 0, 7, 6],
    [0, 0, 3, 1, 0, 0, 4, 4, 0, 8, 0, 3, 0, 5, 6, 5],
    [0, 0, 0, 1, 2, 0, 10, 4, 0, 8, 0, 3, 0, 0, 7, 6],
    [4, 2, 0, 1, 4, 4, 4, 4, 0, 8, 0, 9, 0, 0, 7, 6],
    [0, 0, 9, 1, 0, 0, 4, 4, 0, 0, 0, 3, 0, 0, 6, 5],
    [0, 0, 0, 1, 0, 0, 10, 4, 3, 0, 0, 3, 0, 0, 7, 6],
    [0, 0, 0, 1, 0, 0, 4, 4, 0, 0, 0, 9, 0, 0, 7, 6],
    [0, 0, 0, 1, 0, 0, 2, 4, 5, 0, 0, 0, 0, 0, 5, 0]
  ]

def m72Rank13 (n : Nat) : Nat :=
  chunkGet m72RankChunks 0 (n % 144)

private theorem m72_check_ok : checkNo3Mod4Rank 72 resPred_72 m72Rank13 = true := by decide

theorem vt_M72_orbit :
    ∀ n : Nat, 1 ≤ n →
      (∃ K : Nat, ∀ k : Nat, K ≤ k → iterT k n ≠ 1 → resPred_72 (iterT k n) = false) →
      ∃ k : Nat, iterT k n = 1 :=
  vt_of_rank_no_3mod4_scc 72 (by decide) (by decide) resPred_72 m72Rank13
    resPred_72_periodic (fun n => by simp [m72Rank13]) m72_check_ok

theorem sn_vt_M72 :
    SN (labelledComplement (labelledT 72 (by decide))
      (dtRulesForResidues 72 (by decide) resPred_72)) :=
  (sn_labelledT_diff_iff_orbit_vt 72 (by decide) resPred_72 resPred_72_periodic).mpr vt_M72_orbit

theorem not_sn_TMinus_vt_M72 :
    ¬ SN (labelledComplement (labelSRS (collatzModAct 72 (by decide)) (finList 72) TMinus_SRS)
      (X_minus 72 (by decide) resPred_72)) :=
  not_sn_TMinus_lab_diff 72 (by decide) resPred_72 (by decide)

theorem not_sn_FiveNPlus1_vt_M72 :
    ¬ SN (labelledComplement (labelSRS (fiveN1ModAct 72 (by decide)) (finList 72) FiveNPlus1_SRS)
      (X_5n1 72 (by decide) resPred_72)) :=
  not_sn_FiveNPlus1_lab_diff 72 (by decide) resPred_72 (by decide)

/-! ### Track B Frontier `M = 96` (`δ_res = 109/192`, residues `[0, 1, 2, 4, 8, 9, 12, 18, 20, 21, 24, 28, 29, 32, 36, 40, 42, 44, 45, 48, 49, 50, 53, 56, 57, 58, 60, 64, 65, 66, 69, 72, 73, 74, 76, 77, 80, 81, 84, 85, 88, 89, 90, 92, 93, 96, 97, 98, 100, 101, 105, 106, 108, 109, 112, 113, 114, 116, 117, 120, 121, 122, 124, 125, 128, 129, 130, 132, 133, 137, 138, 140, 141, 144, 145, 146, 148, 149, 152, 153, 154, 156, 157, 160, 161, 162, 164, 165, 167, 168, 169, 170, 172, 173, 175, 176, 177, 178, 179, 180, 181, 183, 184, 185, 186, 187, 188, 189, 191]`) -/

def resPredTable_96 : List (List Bool) :=
[
    [true, true, true, false, true, false, false, false, true, true, false, false, true, false, false, false],
    [false, false, true, false, true, true, false, false, true, false, false, false, true, true, false, false],
    [true, false, false, false, true, false, false, false, true, false, true, false, true, true, false, false],
    [true, true, true, false, false, true, false, false, true, true, true, false, true, false, false, false],
    [true, true, true, false, false, true, false, false, true, true, true, false, true, true, false, false],
    [true, true, false, false, true, true, false, false, true, true, true, false, true, true, false, false],
    [true, true, true, false, true, true, false, false, false, true, true, false, true, true, false, false],
    [true, true, true, false, true, true, false, false, true, true, true, false, true, true, false, false],
    [true, true, true, false, true, true, false, false, false, true, true, false, true, true, false, false],
    [true, true, true, false, true, true, false, false, true, true, true, false, true, true, false, false],
    [true, true, true, false, true, true, false, true, true, true, true, false, true, true, false, true],
    [true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true]
  ]

def resPred_96 (n : Nat) : Bool :=
  chunkGet resPredTable_96 false (n % 192)

theorem resPred_96_periodic (n : Nat) : resPred_96 (n + 2 * 96) = resPred_96 n := by
  simp [resPred_96]

def m96RankChunks : List (List Nat) :=
[
    [0, 0, 0, 5, 0, 4, 6, 4, 0, 0, 5, 3, 0, 0, 14, 7],
    [4, 2, 0, 0, 0, 0, 4, 6, 0, 7, 1, 12, 0, 0, 8, 8],
    [0, 0, 3, 0, 0, 0, 1, 13, 0, 11, 0, 0, 0, 0, 7, 5],
    [0, 0, 0, 0, 2, 0, 13, 1, 0, 0, 0, 0, 0, 0, 10, 9],
    [0, 0, 0, 5, 4, 0, 6, 4, 0, 0, 0, 3, 0, 0, 14, 7],
    [0, 0, 12, 0, 0, 0, 4, 6, 0, 0, 0, 12, 0, 0, 8, 8],
    [0, 0, 0, 0, 0, 0, 1, 13, 3, 0, 0, 0, 0, 0, 7, 5],
    [0, 0, 0, 0, 0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 10, 9],
    [0, 0, 0, 5, 0, 0, 6, 4, 5, 0, 0, 3, 0, 0, 5, 7],
    [0, 0, 0, 0, 0, 0, 4, 6, 0, 0, 0, 12, 0, 0, 8, 8],
    [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 7, 0],
    [0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 9, 0]
  ]

def m96Rank13 (n : Nat) : Nat :=
  chunkGet m96RankChunks 0 (n % 192)

private theorem m96_check_ok : checkNo3Mod4Rank 96 resPred_96 m96Rank13 = true := by decide

theorem vt_M96_orbit :
    ∀ n : Nat, 1 ≤ n →
      (∃ K : Nat, ∀ k : Nat, K ≤ k → iterT k n ≠ 1 → resPred_96 (iterT k n) = false) →
      ∃ k : Nat, iterT k n = 1 :=
  vt_of_rank_no_3mod4_scc 96 (by decide) (by decide) resPred_96 m96Rank13
    resPred_96_periodic (fun n => by simp [m96Rank13]) m96_check_ok

theorem sn_vt_M96 :
    SN (labelledComplement (labelledT 96 (by decide))
      (dtRulesForResidues 96 (by decide) resPred_96)) :=
  (sn_labelledT_diff_iff_orbit_vt 96 (by decide) resPred_96 resPred_96_periodic).mpr vt_M96_orbit

theorem not_sn_TMinus_vt_M96 :
    ¬ SN (labelledComplement (labelSRS (collatzModAct 96 (by decide)) (finList 96) TMinus_SRS)
      (X_minus 96 (by decide) resPred_96)) :=
  not_sn_TMinus_lab_diff 96 (by decide) resPred_96 (by decide)

theorem not_sn_FiveNPlus1_vt_M96 :
    ¬ SN (labelledComplement (labelSRS (fiveN1ModAct 96 (by decide)) (finList 96) FiveNPlus1_SRS)
      (X_5n1 96 (by decide) resPred_96)) :=
  not_sn_FiveNPlus1_lab_diff 96 (by decide) resPred_96 (by decide)

/-! ## 3. R3 New Certificate Class Showcase Theorems -/

/-! ### 3a. SAT-Discovered Non-Congruence `SemanticModel` (`W_prime` & `T_without_0`, `break_tminus = true`) -/

def r3_sem_W_prime_rules : SRS Sym := [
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

def r3_sem_W_prime_act_0 (σ : Sym) (q : Fin 3) : Fin 3 :=
  match σ, q.val with
  | Sym.f, 0 => ⟨1, by decide⟩
  | Sym.f, 1 => ⟨0, by decide⟩
  | Sym.f, 2 => ⟨2, by decide⟩
  | Sym.t, 0 => ⟨2, by decide⟩
  | Sym.t, 1 => ⟨2, by decide⟩
  | Sym.t, 2 => ⟨2, by decide⟩
  | Sym.d0, 0 => ⟨1, by decide⟩
  | Sym.d0, 1 => ⟨0, by decide⟩
  | Sym.d0, 2 => ⟨2, by decide⟩
  | Sym.d1, 0 => ⟨2, by decide⟩
  | Sym.d1, 1 => ⟨2, by decide⟩
  | Sym.d1, 2 => ⟨2, by decide⟩
  | Sym.d2, 0 => ⟨2, by decide⟩
  | Sym.d2, 1 => ⟨2, by decide⟩
  | Sym.d2, 2 => ⟨2, by decide⟩
  | Sym.lmark, 0 => ⟨0, by decide⟩
  | Sym.lmark, 1 => ⟨0, by decide⟩
  | Sym.lmark, 2 => ⟨0, by decide⟩
  | Sym.rmark, 0 => ⟨0, by decide⟩
  | Sym.rmark, 1 => ⟨0, by decide⟩
  | Sym.rmark, 2 => ⟨0, by decide⟩
  | _, _ => ⟨0, by decide⟩

def r3_sem_W_prime_labSyms_0 : List (Sym × Fin 3) := allLabSyms allSyms 3

theorem r3_sem_W_prime_labSyms_complete_0 : ∀ x : Sym × Fin 3, x ∈ r3_sem_W_prime_labSyms_0 :=
  allLabSyms_complete allSyms_complete 3

def r3_sem_W_prime_cert_0 : NatRuleCert (Sym × Fin 3) where
  dim := 2
  interp := fun (σ, q) =>
    match σ, q.val with
    | Sym.f, 0 => ([[1, 0], [0, 1]], [0, 1])
    | Sym.f, 1 => ([[1, 0], [0, 1]], [0, 1])
    | Sym.f, 2 => ([[1, 0], [0, 1]], [0, 1])
    | Sym.t, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.t, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.t, 2 => ([[1, 0], [0, 1]], [0, 1])
    | Sym.d0, 0 => ([[1, 0], [0, 1]], [0, 0])
    | Sym.d0, 1 => ([[1, 0], [0, 1]], [0, 0])
    | Sym.d0, 2 => ([[1, 0], [2, 1]], [0, 0])
    | Sym.d1, 0 => ([[1, 0], [2, 1]], [0, 0])
    | Sym.d1, 1 => ([[1, 0], [2, 1]], [0, 0])
    | Sym.d1, 2 => ([[1, 0], [2, 1]], [0, 0])
    | Sym.d2, 0 => ([[1, 0], [2, 1]], [0, 0])
    | Sym.d2, 1 => ([[1, 0], [2, 1]], [0, 0])
    | Sym.d2, 2 => ([[1, 0], [2, 1]], [0, 0])
    | Sym.lmark, 0 => ([[1, 0], [0, 0]], [1, 0])
    | Sym.lmark, 1 => ([[1, 0], [0, 0]], [1, 0])
    | Sym.lmark, 2 => ([[1, 0], [0, 0]], [1, 0])
    | Sym.rmark, 0 => ([[1, 1], [0, 0]], [0, 0])
    | Sym.rmark, 1 => ([[1, 1], [0, 0]], [0, 0])
    | Sym.rmark, 2 => ([[1, 1], [0, 0]], [0, 0])
    | _, _ => ([[1, 0], [0, 1]], [0, 1])

def r3_sem_W_prime_T_0 : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] }
  ]
def r3_sem_W_prime_R_1 : SRS Sym := [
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

theorem r3_sem_W_prime_step_0_rel : RelSN r3_sem_W_prime_T_0 r3_sem_W_prime_R_1 := by
  apply relSN_rev_iff.mp
  refine relSN_of_semantic_label r3_sem_W_prime_act_0 (finStates 3) (srsRev r3_sem_W_prime_T_0) (srsRev r3_sem_W_prime_R_1) (finStates_ne_nil (by decide : 0 < 3)) (finStates_complete 3) (by decide) ?_
  exact natural_matrix_rel_sound r3_sem_W_prime_cert_0 r3_sem_W_prime_labSyms_0 (labelSRS r3_sem_W_prime_act_0 (finStates 3) (srsRev r3_sem_W_prime_T_0)) (labelSRS r3_sem_W_prime_act_0 (finStates 3) (srsRev r3_sem_W_prime_R_1)) r3_sem_W_prime_labSyms_complete_0 (by decide)

def r3_sem_W_prime_act_1 (σ : Sym) (q : Fin 2) : Fin 2 :=
  match σ, q.val with
  | Sym.f, 0 => ⟨1, by decide⟩
  | Sym.f, 1 => ⟨1, by decide⟩
  | Sym.t, 0 => ⟨0, by decide⟩
  | Sym.t, 1 => ⟨0, by decide⟩
  | Sym.d0, 0 => ⟨1, by decide⟩
  | Sym.d0, 1 => ⟨1, by decide⟩
  | Sym.d1, 0 => ⟨0, by decide⟩
  | Sym.d1, 1 => ⟨1, by decide⟩
  | Sym.d2, 0 => ⟨0, by decide⟩
  | Sym.d2, 1 => ⟨0, by decide⟩
  | Sym.lmark, 0 => ⟨0, by decide⟩
  | Sym.lmark, 1 => ⟨0, by decide⟩
  | Sym.rmark, 0 => ⟨0, by decide⟩
  | Sym.rmark, 1 => ⟨0, by decide⟩
  | _, _ => ⟨0, by decide⟩

def r3_sem_W_prime_labSyms_1 : List (Sym × Fin 2) := allLabSyms allSyms 2

theorem r3_sem_W_prime_labSyms_complete_1 : ∀ x : Sym × Fin 2, x ∈ r3_sem_W_prime_labSyms_1 :=
  allLabSyms_complete allSyms_complete 2

def r3_sem_W_prime_cert_1 : NatRuleCert (Sym × Fin 2) where
  dim := 2
  interp := fun (σ, q) =>
    match σ, q.val with
    | Sym.f, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.f, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.t, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.t, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.d0, 0 => ([[2, 0], [0, 0]], [0, 0])
    | Sym.d0, 1 => ([[2, 0], [0, 0]], [0, 0])
    | Sym.d1, 0 => ([[2, 0], [0, 0]], [0, 0])
    | Sym.d1, 1 => ([[2, 0], [0, 0]], [0, 0])
    | Sym.d2, 0 => ([[2, 0], [0, 0]], [0, 0])
    | Sym.d2, 1 => ([[2, 0], [0, 0]], [0, 0])
    | Sym.lmark, 0 => ([[1, 0], [0, 0]], [1, 0])
    | Sym.lmark, 1 => ([[1, 0], [0, 0]], [1, 0])
    | Sym.rmark, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.rmark, 1 => ([[1, 0], [0, 0]], [0, 0])
    | _, _ => ([[1, 0], [0, 0]], [0, 0])

def r3_sem_W_prime_T_1 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]
def r3_sem_W_prime_R_2 : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

theorem r3_sem_W_prime_step_1_rel : RelSN r3_sem_W_prime_T_1 r3_sem_W_prime_R_2 := by
  apply relSN_rev_iff.mp
  refine relSN_of_semantic_label r3_sem_W_prime_act_1 (finStates 2) (srsRev r3_sem_W_prime_T_1) (srsRev r3_sem_W_prime_R_2) (finStates_ne_nil (by decide : 0 < 2)) (finStates_complete 2) (by decide) ?_
  exact natural_matrix_rel_sound r3_sem_W_prime_cert_1 r3_sem_W_prime_labSyms_1 (labelSRS r3_sem_W_prime_act_1 (finStates 2) (srsRev r3_sem_W_prime_T_1)) (labelSRS r3_sem_W_prime_act_1 (finStates 2) (srsRev r3_sem_W_prime_R_2)) r3_sem_W_prime_labSyms_complete_1 (by decide)

def r3_sem_W_prime_act_2 (σ : Sym) (q : Fin 2) : Fin 2 :=
  match σ, q.val with
  | Sym.f, 0 => ⟨1, by decide⟩
  | Sym.f, 1 => ⟨0, by decide⟩
  | Sym.t, 0 => ⟨1, by decide⟩
  | Sym.t, 1 => ⟨0, by decide⟩
  | Sym.d0, 0 => ⟨1, by decide⟩
  | Sym.d0, 1 => ⟨0, by decide⟩
  | Sym.d1, 0 => ⟨1, by decide⟩
  | Sym.d1, 1 => ⟨0, by decide⟩
  | Sym.d2, 0 => ⟨1, by decide⟩
  | Sym.d2, 1 => ⟨0, by decide⟩
  | Sym.lmark, 0 => ⟨1, by decide⟩
  | Sym.lmark, 1 => ⟨1, by decide⟩
  | Sym.rmark, 0 => ⟨1, by decide⟩
  | Sym.rmark, 1 => ⟨1, by decide⟩
  | _, _ => ⟨0, by decide⟩

def r3_sem_W_prime_labSyms_2 : List (Sym × Fin 2) := allLabSyms allSyms 2

theorem r3_sem_W_prime_labSyms_complete_2 : ∀ x : Sym × Fin 2, x ∈ r3_sem_W_prime_labSyms_2 :=
  allLabSyms_complete allSyms_complete 2

def r3_sem_W_prime_cert_2 : NatRuleCert (Sym × Fin 2) where
  dim := 2
  interp := fun (σ, q) =>
    match σ, q.val with
    | Sym.f, 0 => ([[1, 1], [0, 0]], [0, 2])
    | Sym.f, 1 => ([[1, 1], [0, 0]], [0, 2])
    | Sym.t, 0 => ([[1, 1], [0, 0]], [0, 2])
    | Sym.t, 1 => ([[1, 1], [0, 0]], [0, 2])
    | Sym.d0, 0 => ([[2, 1], [0, 1]], [0, 0])
    | Sym.d0, 1 => ([[2, 0], [0, 1]], [1, 0])
    | Sym.d1, 0 => ([[2, 1], [0, 1]], [0, 0])
    | Sym.d1, 1 => ([[2, 0], [0, 1]], [0, 0])
    | Sym.d2, 0 => ([[2, 0], [0, 1]], [0, 0])
    | Sym.d2, 1 => ([[2, 0], [0, 1]], [0, 0])
    | Sym.lmark, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.lmark, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.rmark, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.rmark, 1 => ([[1, 0], [0, 0]], [0, 0])
    | _, _ => ([[1, 1], [0, 0]], [0, 2])

def r3_sem_W_prime_T_2 : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] }
  ]
def r3_sem_W_prime_R_3 : SRS Sym := [
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

theorem r3_sem_W_prime_step_2_rel : RelSN r3_sem_W_prime_T_2 r3_sem_W_prime_R_3 := by
  apply relSN_rev_iff.mp
  refine relSN_of_semantic_label r3_sem_W_prime_act_2 (finStates 2) (srsRev r3_sem_W_prime_T_2) (srsRev r3_sem_W_prime_R_3) (finStates_ne_nil (by decide : 0 < 2)) (finStates_complete 2) (by decide) ?_
  exact natural_matrix_rel_sound r3_sem_W_prime_cert_2 r3_sem_W_prime_labSyms_2 (labelSRS r3_sem_W_prime_act_2 (finStates 2) (srsRev r3_sem_W_prime_T_2)) (labelSRS r3_sem_W_prime_act_2 (finStates 2) (srsRev r3_sem_W_prime_R_3)) r3_sem_W_prime_labSyms_complete_2 (by decide)

def r3_sem_W_prime_act_3 (σ : Sym) (q : Fin 2) : Fin 2 :=
  match σ, q.val with
  | Sym.f, 0 => ⟨0, by decide⟩
  | Sym.f, 1 => ⟨1, by decide⟩
  | Sym.t, 0 => ⟨0, by decide⟩
  | Sym.t, 1 => ⟨1, by decide⟩
  | Sym.d0, 0 => ⟨0, by decide⟩
  | Sym.d0, 1 => ⟨0, by decide⟩
  | Sym.d1, 0 => ⟨0, by decide⟩
  | Sym.d1, 1 => ⟨0, by decide⟩
  | Sym.d2, 0 => ⟨0, by decide⟩
  | Sym.d2, 1 => ⟨0, by decide⟩
  | Sym.lmark, 0 => ⟨1, by decide⟩
  | Sym.lmark, 1 => ⟨1, by decide⟩
  | Sym.rmark, 0 => ⟨1, by decide⟩
  | Sym.rmark, 1 => ⟨0, by decide⟩
  | _, _ => ⟨0, by decide⟩

def r3_sem_W_prime_labSyms_3 : List (Sym × Fin 2) := allLabSyms allSyms 2

theorem r3_sem_W_prime_labSyms_complete_3 : ∀ x : Sym × Fin 2, x ∈ r3_sem_W_prime_labSyms_3 :=
  allLabSyms_complete allSyms_complete 2

def r3_sem_W_prime_cert_3 : NatRuleCert (Sym × Fin 2) where
  dim := 2
  interp := fun (σ, q) =>
    match σ, q.val with
    | Sym.f, 0 => ([[1, 0], [0, 0]], [0, 1])
    | Sym.f, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.t, 0 => ([[1, 1], [0, 0]], [0, 0])
    | Sym.t, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.d0, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.d0, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.d1, 0 => ([[2, 0], [0, 0]], [0, 1])
    | Sym.d1, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.d2, 0 => ([[2, 1], [0, 1]], [0, 0])
    | Sym.d2, 1 => ([[1, 1], [0, 0]], [0, 0])
    | Sym.lmark, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.lmark, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.rmark, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.rmark, 1 => ([[1, 0], [0, 0]], [0, 0])
    | _, _ => ([[1, 0], [0, 0]], [0, 1])

def r3_sem_W_prime_T_3 : SRS Sym := [
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] }
  ]
def r3_sem_W_prime_R_4 : SRS Sym := [
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

theorem r3_sem_W_prime_step_3_rel : RelSN r3_sem_W_prime_T_3 r3_sem_W_prime_R_4 := by
  apply relSN_rev_iff.mp
  refine relSN_of_semantic_label r3_sem_W_prime_act_3 (finStates 2) (srsRev r3_sem_W_prime_T_3) (srsRev r3_sem_W_prime_R_4) (finStates_ne_nil (by decide : 0 < 2)) (finStates_complete 2) (by decide) ?_
  exact natural_matrix_rel_sound r3_sem_W_prime_cert_3 r3_sem_W_prime_labSyms_3 (labelSRS r3_sem_W_prime_act_3 (finStates 2) (srsRev r3_sem_W_prime_T_3)) (labelSRS r3_sem_W_prime_act_3 (finStates 2) (srsRev r3_sem_W_prime_R_4)) r3_sem_W_prime_labSyms_complete_3 (by decide)

def r3_sem_W_prime_act_4 (σ : Sym) (q : Fin 2) : Fin 2 :=
  match σ, q.val with
  | Sym.f, 0 => ⟨0, by decide⟩
  | Sym.f, 1 => ⟨0, by decide⟩
  | Sym.t, 0 => ⟨1, by decide⟩
  | Sym.t, 1 => ⟨1, by decide⟩
  | Sym.d0, 0 => ⟨0, by decide⟩
  | Sym.d0, 1 => ⟨0, by decide⟩
  | Sym.d1, 0 => ⟨1, by decide⟩
  | Sym.d1, 1 => ⟨0, by decide⟩
  | Sym.d2, 0 => ⟨1, by decide⟩
  | Sym.d2, 1 => ⟨1, by decide⟩
  | Sym.lmark, 0 => ⟨0, by decide⟩
  | Sym.lmark, 1 => ⟨0, by decide⟩
  | Sym.rmark, 0 => ⟨1, by decide⟩
  | Sym.rmark, 1 => ⟨1, by decide⟩
  | _, _ => ⟨0, by decide⟩

def r3_sem_W_prime_labSyms_4 : List (Sym × Fin 2) := allLabSyms allSyms 2

theorem r3_sem_W_prime_labSyms_complete_4 : ∀ x : Sym × Fin 2, x ∈ r3_sem_W_prime_labSyms_4 :=
  allLabSyms_complete allSyms_complete 2

def r3_sem_W_prime_cert_4 : NatRuleCert (Sym × Fin 2) where
  dim := 2
  interp := fun (σ, q) =>
    match σ, q.val with
    | Sym.f, 0 => ([[1, 0], [0, 0]], [1, 0])
    | Sym.f, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.t, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.t, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.d0, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.d0, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.d1, 0 => ([[1, 0], [0, 0]], [1, 0])
    | Sym.d1, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.d2, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.d2, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.lmark, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.lmark, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.rmark, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.rmark, 1 => ([[1, 0], [0, 0]], [0, 0])
    | _, _ => ([[1, 0], [0, 0]], [1, 0])

def r3_sem_W_prime_T_4 : SRS Sym := [
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] }
  ]
def r3_sem_W_prime_R_5 : SRS Sym := [
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

theorem r3_sem_W_prime_step_4_rel : RelSN r3_sem_W_prime_T_4 r3_sem_W_prime_R_5 := by
  apply relSN_rev_iff.mp
  refine relSN_of_semantic_label r3_sem_W_prime_act_4 (finStates 2) (srsRev r3_sem_W_prime_T_4) (srsRev r3_sem_W_prime_R_5) (finStates_ne_nil (by decide : 0 < 2)) (finStates_complete 2) (by decide) ?_
  exact natural_matrix_rel_sound r3_sem_W_prime_cert_4 r3_sem_W_prime_labSyms_4 (labelSRS r3_sem_W_prime_act_4 (finStates 2) (srsRev r3_sem_W_prime_T_4)) (labelSRS r3_sem_W_prime_act_4 (finStates 2) (srsRev r3_sem_W_prime_R_5)) r3_sem_W_prime_labSyms_complete_4 (by decide)

def r3_sem_W_prime_act_5 (σ : Sym) (q : Fin 2) : Fin 2 :=
  match σ, q.val with
  | Sym.f, 0 => ⟨0, by decide⟩
  | Sym.f, 1 => ⟨0, by decide⟩
  | Sym.t, 0 => ⟨0, by decide⟩
  | Sym.t, 1 => ⟨0, by decide⟩
  | Sym.d0, 0 => ⟨0, by decide⟩
  | Sym.d0, 1 => ⟨0, by decide⟩
  | Sym.d1, 0 => ⟨0, by decide⟩
  | Sym.d1, 1 => ⟨0, by decide⟩
  | Sym.d2, 0 => ⟨0, by decide⟩
  | Sym.d2, 1 => ⟨0, by decide⟩
  | Sym.lmark, 0 => ⟨0, by decide⟩
  | Sym.lmark, 1 => ⟨0, by decide⟩
  | Sym.rmark, 0 => ⟨1, by decide⟩
  | Sym.rmark, 1 => ⟨0, by decide⟩
  | _, _ => ⟨0, by decide⟩

def r3_sem_W_prime_labSyms_5 : List (Sym × Fin 2) := allLabSyms allSyms 2

theorem r3_sem_W_prime_labSyms_complete_5 : ∀ x : Sym × Fin 2, x ∈ r3_sem_W_prime_labSyms_5 :=
  allLabSyms_complete allSyms_complete 2

def r3_sem_W_prime_cert_5 : NatRuleCert (Sym × Fin 2) where
  dim := 2
  interp := fun (σ, q) =>
    match σ, q.val with
    | Sym.f, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.f, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.t, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.t, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.d0, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.d0, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.d1, 0 => ([[1, 0], [0, 0]], [1, 0])
    | Sym.d1, 1 => ([[1, 0], [0, 0]], [1, 0])
    | Sym.d2, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.d2, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.lmark, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.lmark, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.rmark, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.rmark, 1 => ([[1, 0], [0, 0]], [0, 0])
    | _, _ => ([[1, 0], [0, 0]], [0, 0])

def r3_sem_W_prime_T_5 : SRS Sym := [
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] }
  ]
def r3_sem_W_prime_R_6 : SRS Sym := [
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

theorem r3_sem_W_prime_step_5_rel : RelSN r3_sem_W_prime_T_5 r3_sem_W_prime_R_6 := by
  apply relSN_rev_iff.mp
  refine relSN_of_semantic_label r3_sem_W_prime_act_5 (finStates 2) (srsRev r3_sem_W_prime_T_5) (srsRev r3_sem_W_prime_R_6) (finStates_ne_nil (by decide : 0 < 2)) (finStates_complete 2) (by decide) ?_
  exact natural_matrix_rel_sound r3_sem_W_prime_cert_5 r3_sem_W_prime_labSyms_5 (labelSRS r3_sem_W_prime_act_5 (finStates 2) (srsRev r3_sem_W_prime_T_5)) (labelSRS r3_sem_W_prime_act_5 (finStates 2) (srsRev r3_sem_W_prime_R_6)) r3_sem_W_prime_labSyms_complete_5 (by decide)

def r3_sem_W_prime_act_6 (σ : Sym) (q : Fin 2) : Fin 2 :=
  match σ, q.val with
  | Sym.f, 0 => ⟨0, by decide⟩
  | Sym.f, 1 => ⟨0, by decide⟩
  | Sym.t, 0 => ⟨0, by decide⟩
  | Sym.t, 1 => ⟨1, by decide⟩
  | Sym.d0, 0 => ⟨0, by decide⟩
  | Sym.d0, 1 => ⟨0, by decide⟩
  | Sym.d1, 0 => ⟨0, by decide⟩
  | Sym.d1, 1 => ⟨0, by decide⟩
  | Sym.d2, 0 => ⟨0, by decide⟩
  | Sym.d2, 1 => ⟨0, by decide⟩
  | Sym.lmark, 0 => ⟨0, by decide⟩
  | Sym.lmark, 1 => ⟨0, by decide⟩
  | Sym.rmark, 0 => ⟨1, by decide⟩
  | Sym.rmark, 1 => ⟨0, by decide⟩
  | _, _ => ⟨0, by decide⟩

def r3_sem_W_prime_labSyms_6 : List (Sym × Fin 2) := allLabSyms allSyms 2

theorem r3_sem_W_prime_labSyms_complete_6 : ∀ x : Sym × Fin 2, x ∈ r3_sem_W_prime_labSyms_6 :=
  allLabSyms_complete allSyms_complete 2

def r3_sem_W_prime_cert_6 : NatRuleCert (Sym × Fin 2) where
  dim := 2
  interp := fun (σ, q) =>
    match σ, q.val with
    | Sym.f, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.f, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.t, 0 => ([[1, 0], [0, 0]], [1, 0])
    | Sym.t, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.d0, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.d0, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.d1, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.d1, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.d2, 0 => ([[2, 0], [0, 0]], [0, 0])
    | Sym.d2, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.lmark, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.lmark, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.rmark, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.rmark, 1 => ([[1, 0], [0, 0]], [0, 0])
    | _, _ => ([[1, 0], [0, 0]], [0, 0])

def r3_sem_W_prime_T_6 : SRS Sym := [
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]
def r3_sem_W_prime_R_7 : SRS Sym := []

theorem r3_sem_W_prime_step_6_rel : RelSN r3_sem_W_prime_T_6 r3_sem_W_prime_R_7 := by
  apply relSN_rev_iff.mp
  refine relSN_of_semantic_label r3_sem_W_prime_act_6 (finStates 2) (srsRev r3_sem_W_prime_T_6) (srsRev r3_sem_W_prime_R_7) (finStates_ne_nil (by decide : 0 < 2)) (finStates_complete 2) (by decide) ?_
  exact natural_matrix_rel_sound r3_sem_W_prime_cert_6 r3_sem_W_prime_labSyms_6 (labelSRS r3_sem_W_prime_act_6 (finStates 2) (srsRev r3_sem_W_prime_T_6)) (labelSRS r3_sem_W_prime_act_6 (finStates 2) (srsRev r3_sem_W_prime_R_7)) r3_sem_W_prime_labSyms_complete_6 (by decide)

private theorem r3_sem_W_prime_empty_sn : SN r3_sem_W_prime_R_7 := by
  intro s0 _ ⟨f, _, hf⟩
  have hno : ∀ a b, Step r3_sem_W_prime_R_7 a b → False := fun _ _ ⟨_, _, _, hr⟩ => by simp [r3_sem_W_prime_R_7] at hr
  exact hno _ _ (hf 0)

theorem r3_sem_W_prime_sn_stage_6 : SN r3_sem_W_prime_R_6 := by
  exact relSN_rule_removal r3_sem_W_prime_step_6_rel (by decide) r3_sem_W_prime_empty_sn

theorem r3_sem_W_prime_sn_stage_5 : SN r3_sem_W_prime_R_5 := by
  exact relSN_rule_removal r3_sem_W_prime_step_5_rel (by decide) r3_sem_W_prime_sn_stage_6

theorem r3_sem_W_prime_sn_stage_4 : SN r3_sem_W_prime_R_4 := by
  exact relSN_rule_removal r3_sem_W_prime_step_4_rel (by decide) r3_sem_W_prime_sn_stage_5

theorem r3_sem_W_prime_sn_stage_3 : SN r3_sem_W_prime_R_3 := by
  exact relSN_rule_removal r3_sem_W_prime_step_3_rel (by decide) r3_sem_W_prime_sn_stage_4

theorem r3_sem_W_prime_sn_stage_2 : SN r3_sem_W_prime_R_2 := by
  exact relSN_rule_removal r3_sem_W_prime_step_2_rel (by decide) r3_sem_W_prime_sn_stage_3

theorem r3_sem_W_prime_sn_stage_1 : SN r3_sem_W_prime_R_1 := by
  exact relSN_rule_removal r3_sem_W_prime_step_1_rel (by decide) r3_sem_W_prime_sn_stage_2

theorem r3_sem_W_prime_sn : SN r3_sem_W_prime_rules := by
  exact relSN_rule_removal r3_sem_W_prime_step_0_rel (by decide) r3_sem_W_prime_sn_stage_1

theorem sn_W'_of_r3_sem : SN W'_rules :=
  sn_mono (by decide) r3_sem_W_prime_sn

def r3_sem_T_without_0_rules : SRS Sym := [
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

def r3_sem_T_without_0_act_0 (σ : Sym) (q : Fin 2) : Fin 2 :=
  match σ, q.val with
  | Sym.f, 0 => ⟨1, by decide⟩
  | Sym.f, 1 => ⟨1, by decide⟩
  | Sym.t, 0 => ⟨0, by decide⟩
  | Sym.t, 1 => ⟨1, by decide⟩
  | Sym.d0, 0 => ⟨1, by decide⟩
  | Sym.d0, 1 => ⟨1, by decide⟩
  | Sym.d1, 0 => ⟨1, by decide⟩
  | Sym.d1, 1 => ⟨1, by decide⟩
  | Sym.d2, 0 => ⟨0, by decide⟩
  | Sym.d2, 1 => ⟨1, by decide⟩
  | Sym.lmark, 0 => ⟨0, by decide⟩
  | Sym.lmark, 1 => ⟨0, by decide⟩
  | Sym.rmark, 0 => ⟨0, by decide⟩
  | Sym.rmark, 1 => ⟨0, by decide⟩
  | _, _ => ⟨0, by decide⟩

def r3_sem_T_without_0_labSyms_0 : List (Sym × Fin 2) := allLabSyms allSyms 2

theorem r3_sem_T_without_0_labSyms_complete_0 : ∀ x : Sym × Fin 2, x ∈ r3_sem_T_without_0_labSyms_0 :=
  allLabSyms_complete allSyms_complete 2

def r3_sem_T_without_0_cert_0 : NatRuleCert (Sym × Fin 2) where
  dim := 2
  interp := fun (σ, q) =>
    match σ, q.val with
    | Sym.f, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.f, 1 => ([[1, 0], [0, 1]], [0, 1])
    | Sym.t, 0 => ([[1, 0], [0, 1]], [1, 0])
    | Sym.t, 1 => ([[1, 0], [0, 1]], [0, 1])
    | Sym.d0, 0 => ([[1, 1], [0, 1]], [0, 1])
    | Sym.d0, 1 => ([[1, 0], [1, 1]], [0, 1])
    | Sym.d1, 0 => ([[1, 1], [0, 1]], [0, 0])
    | Sym.d1, 1 => ([[1, 0], [1, 1]], [0, 1])
    | Sym.d2, 0 => ([[1, 2], [0, 0]], [0, 0])
    | Sym.d2, 1 => ([[1, 0], [1, 1]], [0, 1])
    | Sym.lmark, 0 => ([[1, 0], [0, 0]], [0, 1])
    | Sym.lmark, 1 => ([[1, 0], [0, 0]], [1, 0])
    | Sym.rmark, 0 => ([[1, 2], [0, 0]], [0, 0])
    | Sym.rmark, 1 => ([[1, 2], [0, 0]], [0, 0])
    | _, _ => ([[1, 0], [0, 0]], [0, 0])

def r3_sem_T_without_0_T_0 : SRS Sym := [
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] }
  ]
def r3_sem_T_without_0_R_1 : SRS Sym := [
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

theorem r3_sem_T_without_0_step_0_rel : RelSN r3_sem_T_without_0_T_0 r3_sem_T_without_0_R_1 := by
  apply relSN_rev_iff.mp
  refine relSN_of_semantic_label r3_sem_T_without_0_act_0 (finStates 2) (srsRev r3_sem_T_without_0_T_0) (srsRev r3_sem_T_without_0_R_1) (finStates_ne_nil (by decide : 0 < 2)) (finStates_complete 2) (by decide) ?_
  exact natural_matrix_rel_sound r3_sem_T_without_0_cert_0 r3_sem_T_without_0_labSyms_0 (labelSRS r3_sem_T_without_0_act_0 (finStates 2) (srsRev r3_sem_T_without_0_T_0)) (labelSRS r3_sem_T_without_0_act_0 (finStates 2) (srsRev r3_sem_T_without_0_R_1)) r3_sem_T_without_0_labSyms_complete_0 (by decide)

def r3_sem_T_without_0_act_1 (σ : Sym) (q : Fin 2) : Fin 2 :=
  match σ, q.val with
  | Sym.f, 0 => ⟨1, by decide⟩
  | Sym.f, 1 => ⟨1, by decide⟩
  | Sym.t, 0 => ⟨0, by decide⟩
  | Sym.t, 1 => ⟨0, by decide⟩
  | Sym.d0, 0 => ⟨1, by decide⟩
  | Sym.d0, 1 => ⟨1, by decide⟩
  | Sym.d1, 0 => ⟨0, by decide⟩
  | Sym.d1, 1 => ⟨1, by decide⟩
  | Sym.d2, 0 => ⟨0, by decide⟩
  | Sym.d2, 1 => ⟨0, by decide⟩
  | Sym.lmark, 0 => ⟨0, by decide⟩
  | Sym.lmark, 1 => ⟨0, by decide⟩
  | Sym.rmark, 0 => ⟨0, by decide⟩
  | Sym.rmark, 1 => ⟨0, by decide⟩
  | _, _ => ⟨0, by decide⟩

def r3_sem_T_without_0_labSyms_1 : List (Sym × Fin 2) := allLabSyms allSyms 2

theorem r3_sem_T_without_0_labSyms_complete_1 : ∀ x : Sym × Fin 2, x ∈ r3_sem_T_without_0_labSyms_1 :=
  allLabSyms_complete allSyms_complete 2

def r3_sem_T_without_0_cert_1 : NatRuleCert (Sym × Fin 2) where
  dim := 2
  interp := fun (σ, q) =>
    match σ, q.val with
    | Sym.f, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.f, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.t, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.t, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.d0, 0 => ([[2, 0], [0, 0]], [0, 0])
    | Sym.d0, 1 => ([[2, 0], [0, 0]], [0, 0])
    | Sym.d1, 0 => ([[2, 0], [0, 0]], [0, 0])
    | Sym.d1, 1 => ([[2, 0], [0, 0]], [0, 0])
    | Sym.d2, 0 => ([[2, 0], [0, 0]], [0, 0])
    | Sym.d2, 1 => ([[2, 0], [0, 0]], [0, 0])
    | Sym.lmark, 0 => ([[1, 0], [0, 0]], [1, 0])
    | Sym.lmark, 1 => ([[1, 0], [0, 0]], [1, 0])
    | Sym.rmark, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.rmark, 1 => ([[1, 0], [0, 0]], [0, 0])
    | _, _ => ([[1, 0], [0, 0]], [0, 0])

def r3_sem_T_without_0_T_1 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]
def r3_sem_T_without_0_R_2 : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

theorem r3_sem_T_without_0_step_1_rel : RelSN r3_sem_T_without_0_T_1 r3_sem_T_without_0_R_2 := by
  apply relSN_rev_iff.mp
  refine relSN_of_semantic_label r3_sem_T_without_0_act_1 (finStates 2) (srsRev r3_sem_T_without_0_T_1) (srsRev r3_sem_T_without_0_R_2) (finStates_ne_nil (by decide : 0 < 2)) (finStates_complete 2) (by decide) ?_
  exact natural_matrix_rel_sound r3_sem_T_without_0_cert_1 r3_sem_T_without_0_labSyms_1 (labelSRS r3_sem_T_without_0_act_1 (finStates 2) (srsRev r3_sem_T_without_0_T_1)) (labelSRS r3_sem_T_without_0_act_1 (finStates 2) (srsRev r3_sem_T_without_0_R_2)) r3_sem_T_without_0_labSyms_complete_1 (by decide)

def r3_sem_T_without_0_act_2 (σ : Sym) (q : Fin 2) : Fin 2 :=
  match σ, q.val with
  | Sym.f, 0 => ⟨1, by decide⟩
  | Sym.f, 1 => ⟨0, by decide⟩
  | Sym.t, 0 => ⟨1, by decide⟩
  | Sym.t, 1 => ⟨0, by decide⟩
  | Sym.d0, 0 => ⟨1, by decide⟩
  | Sym.d0, 1 => ⟨0, by decide⟩
  | Sym.d1, 0 => ⟨1, by decide⟩
  | Sym.d1, 1 => ⟨0, by decide⟩
  | Sym.d2, 0 => ⟨1, by decide⟩
  | Sym.d2, 1 => ⟨0, by decide⟩
  | Sym.lmark, 0 => ⟨1, by decide⟩
  | Sym.lmark, 1 => ⟨1, by decide⟩
  | Sym.rmark, 0 => ⟨1, by decide⟩
  | Sym.rmark, 1 => ⟨1, by decide⟩
  | _, _ => ⟨0, by decide⟩

def r3_sem_T_without_0_labSyms_2 : List (Sym × Fin 2) := allLabSyms allSyms 2

theorem r3_sem_T_without_0_labSyms_complete_2 : ∀ x : Sym × Fin 2, x ∈ r3_sem_T_without_0_labSyms_2 :=
  allLabSyms_complete allSyms_complete 2

def r3_sem_T_without_0_cert_2 : NatRuleCert (Sym × Fin 2) where
  dim := 2
  interp := fun (σ, q) =>
    match σ, q.val with
    | Sym.f, 0 => ([[1, 1], [0, 0]], [0, 2])
    | Sym.f, 1 => ([[1, 1], [0, 0]], [0, 2])
    | Sym.t, 0 => ([[1, 1], [0, 0]], [0, 2])
    | Sym.t, 1 => ([[1, 1], [0, 0]], [0, 2])
    | Sym.d0, 0 => ([[2, 1], [0, 1]], [0, 0])
    | Sym.d0, 1 => ([[2, 0], [0, 1]], [1, 0])
    | Sym.d1, 0 => ([[2, 1], [0, 1]], [0, 0])
    | Sym.d1, 1 => ([[2, 0], [0, 1]], [0, 0])
    | Sym.d2, 0 => ([[2, 0], [0, 1]], [0, 0])
    | Sym.d2, 1 => ([[2, 0], [0, 1]], [0, 0])
    | Sym.lmark, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.lmark, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.rmark, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.rmark, 1 => ([[1, 0], [0, 0]], [0, 0])
    | _, _ => ([[1, 1], [0, 0]], [0, 2])

def r3_sem_T_without_0_T_2 : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] }
  ]
def r3_sem_T_without_0_R_3 : SRS Sym := [
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

theorem r3_sem_T_without_0_step_2_rel : RelSN r3_sem_T_without_0_T_2 r3_sem_T_without_0_R_3 := by
  apply relSN_rev_iff.mp
  refine relSN_of_semantic_label r3_sem_T_without_0_act_2 (finStates 2) (srsRev r3_sem_T_without_0_T_2) (srsRev r3_sem_T_without_0_R_3) (finStates_ne_nil (by decide : 0 < 2)) (finStates_complete 2) (by decide) ?_
  exact natural_matrix_rel_sound r3_sem_T_without_0_cert_2 r3_sem_T_without_0_labSyms_2 (labelSRS r3_sem_T_without_0_act_2 (finStates 2) (srsRev r3_sem_T_without_0_T_2)) (labelSRS r3_sem_T_without_0_act_2 (finStates 2) (srsRev r3_sem_T_without_0_R_3)) r3_sem_T_without_0_labSyms_complete_2 (by decide)

def r3_sem_T_without_0_act_3 (σ : Sym) (q : Fin 2) : Fin 2 :=
  match σ, q.val with
  | Sym.f, 0 => ⟨0, by decide⟩
  | Sym.f, 1 => ⟨1, by decide⟩
  | Sym.t, 0 => ⟨0, by decide⟩
  | Sym.t, 1 => ⟨1, by decide⟩
  | Sym.d0, 0 => ⟨0, by decide⟩
  | Sym.d0, 1 => ⟨0, by decide⟩
  | Sym.d1, 0 => ⟨0, by decide⟩
  | Sym.d1, 1 => ⟨0, by decide⟩
  | Sym.d2, 0 => ⟨0, by decide⟩
  | Sym.d2, 1 => ⟨0, by decide⟩
  | Sym.lmark, 0 => ⟨1, by decide⟩
  | Sym.lmark, 1 => ⟨1, by decide⟩
  | Sym.rmark, 0 => ⟨1, by decide⟩
  | Sym.rmark, 1 => ⟨0, by decide⟩
  | _, _ => ⟨0, by decide⟩

def r3_sem_T_without_0_labSyms_3 : List (Sym × Fin 2) := allLabSyms allSyms 2

theorem r3_sem_T_without_0_labSyms_complete_3 : ∀ x : Sym × Fin 2, x ∈ r3_sem_T_without_0_labSyms_3 :=
  allLabSyms_complete allSyms_complete 2

def r3_sem_T_without_0_cert_3 : NatRuleCert (Sym × Fin 2) where
  dim := 2
  interp := fun (σ, q) =>
    match σ, q.val with
    | Sym.f, 0 => ([[1, 0], [0, 0]], [0, 1])
    | Sym.f, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.t, 0 => ([[1, 1], [0, 0]], [0, 0])
    | Sym.t, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.d0, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.d0, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.d1, 0 => ([[2, 0], [0, 0]], [0, 1])
    | Sym.d1, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.d2, 0 => ([[2, 1], [0, 1]], [0, 0])
    | Sym.d2, 1 => ([[1, 1], [0, 0]], [0, 0])
    | Sym.lmark, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.lmark, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.rmark, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.rmark, 1 => ([[1, 0], [0, 0]], [0, 0])
    | _, _ => ([[1, 0], [0, 0]], [0, 1])

def r3_sem_T_without_0_T_3 : SRS Sym := [
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] }
  ]
def r3_sem_T_without_0_R_4 : SRS Sym := [
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

theorem r3_sem_T_without_0_step_3_rel : RelSN r3_sem_T_without_0_T_3 r3_sem_T_without_0_R_4 := by
  apply relSN_rev_iff.mp
  refine relSN_of_semantic_label r3_sem_T_without_0_act_3 (finStates 2) (srsRev r3_sem_T_without_0_T_3) (srsRev r3_sem_T_without_0_R_4) (finStates_ne_nil (by decide : 0 < 2)) (finStates_complete 2) (by decide) ?_
  exact natural_matrix_rel_sound r3_sem_T_without_0_cert_3 r3_sem_T_without_0_labSyms_3 (labelSRS r3_sem_T_without_0_act_3 (finStates 2) (srsRev r3_sem_T_without_0_T_3)) (labelSRS r3_sem_T_without_0_act_3 (finStates 2) (srsRev r3_sem_T_without_0_R_4)) r3_sem_T_without_0_labSyms_complete_3 (by decide)

def r3_sem_T_without_0_act_4 (σ : Sym) (q : Fin 2) : Fin 2 :=
  match σ, q.val with
  | Sym.f, 0 => ⟨0, by decide⟩
  | Sym.f, 1 => ⟨0, by decide⟩
  | Sym.t, 0 => ⟨1, by decide⟩
  | Sym.t, 1 => ⟨1, by decide⟩
  | Sym.d0, 0 => ⟨0, by decide⟩
  | Sym.d0, 1 => ⟨0, by decide⟩
  | Sym.d1, 0 => ⟨1, by decide⟩
  | Sym.d1, 1 => ⟨0, by decide⟩
  | Sym.d2, 0 => ⟨1, by decide⟩
  | Sym.d2, 1 => ⟨1, by decide⟩
  | Sym.lmark, 0 => ⟨0, by decide⟩
  | Sym.lmark, 1 => ⟨0, by decide⟩
  | Sym.rmark, 0 => ⟨1, by decide⟩
  | Sym.rmark, 1 => ⟨1, by decide⟩
  | _, _ => ⟨0, by decide⟩

def r3_sem_T_without_0_labSyms_4 : List (Sym × Fin 2) := allLabSyms allSyms 2

theorem r3_sem_T_without_0_labSyms_complete_4 : ∀ x : Sym × Fin 2, x ∈ r3_sem_T_without_0_labSyms_4 :=
  allLabSyms_complete allSyms_complete 2

def r3_sem_T_without_0_cert_4 : NatRuleCert (Sym × Fin 2) where
  dim := 2
  interp := fun (σ, q) =>
    match σ, q.val with
    | Sym.f, 0 => ([[1, 0], [0, 0]], [1, 0])
    | Sym.f, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.t, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.t, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.d0, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.d0, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.d1, 0 => ([[1, 0], [0, 0]], [1, 0])
    | Sym.d1, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.d2, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.d2, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.lmark, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.lmark, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.rmark, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.rmark, 1 => ([[1, 0], [0, 0]], [0, 0])
    | _, _ => ([[1, 0], [0, 0]], [1, 0])

def r3_sem_T_without_0_T_4 : SRS Sym := [
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] }
  ]
def r3_sem_T_without_0_R_5 : SRS Sym := [
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

theorem r3_sem_T_without_0_step_4_rel : RelSN r3_sem_T_without_0_T_4 r3_sem_T_without_0_R_5 := by
  apply relSN_rev_iff.mp
  refine relSN_of_semantic_label r3_sem_T_without_0_act_4 (finStates 2) (srsRev r3_sem_T_without_0_T_4) (srsRev r3_sem_T_without_0_R_5) (finStates_ne_nil (by decide : 0 < 2)) (finStates_complete 2) (by decide) ?_
  exact natural_matrix_rel_sound r3_sem_T_without_0_cert_4 r3_sem_T_without_0_labSyms_4 (labelSRS r3_sem_T_without_0_act_4 (finStates 2) (srsRev r3_sem_T_without_0_T_4)) (labelSRS r3_sem_T_without_0_act_4 (finStates 2) (srsRev r3_sem_T_without_0_R_5)) r3_sem_T_without_0_labSyms_complete_4 (by decide)

def r3_sem_T_without_0_act_5 (σ : Sym) (q : Fin 2) : Fin 2 :=
  match σ, q.val with
  | Sym.f, 0 => ⟨0, by decide⟩
  | Sym.f, 1 => ⟨0, by decide⟩
  | Sym.t, 0 => ⟨0, by decide⟩
  | Sym.t, 1 => ⟨0, by decide⟩
  | Sym.d0, 0 => ⟨0, by decide⟩
  | Sym.d0, 1 => ⟨0, by decide⟩
  | Sym.d1, 0 => ⟨0, by decide⟩
  | Sym.d1, 1 => ⟨0, by decide⟩
  | Sym.d2, 0 => ⟨0, by decide⟩
  | Sym.d2, 1 => ⟨0, by decide⟩
  | Sym.lmark, 0 => ⟨0, by decide⟩
  | Sym.lmark, 1 => ⟨0, by decide⟩
  | Sym.rmark, 0 => ⟨1, by decide⟩
  | Sym.rmark, 1 => ⟨0, by decide⟩
  | _, _ => ⟨0, by decide⟩

def r3_sem_T_without_0_labSyms_5 : List (Sym × Fin 2) := allLabSyms allSyms 2

theorem r3_sem_T_without_0_labSyms_complete_5 : ∀ x : Sym × Fin 2, x ∈ r3_sem_T_without_0_labSyms_5 :=
  allLabSyms_complete allSyms_complete 2

def r3_sem_T_without_0_cert_5 : NatRuleCert (Sym × Fin 2) where
  dim := 2
  interp := fun (σ, q) =>
    match σ, q.val with
    | Sym.f, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.f, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.t, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.t, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.d0, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.d0, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.d1, 0 => ([[1, 0], [0, 0]], [1, 0])
    | Sym.d1, 1 => ([[1, 0], [0, 0]], [1, 0])
    | Sym.d2, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.d2, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.lmark, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.lmark, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.rmark, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.rmark, 1 => ([[1, 0], [0, 0]], [0, 0])
    | _, _ => ([[1, 0], [0, 0]], [0, 0])

def r3_sem_T_without_0_T_5 : SRS Sym := [
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] }
  ]
def r3_sem_T_without_0_R_6 : SRS Sym := [
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

theorem r3_sem_T_without_0_step_5_rel : RelSN r3_sem_T_without_0_T_5 r3_sem_T_without_0_R_6 := by
  apply relSN_rev_iff.mp
  refine relSN_of_semantic_label r3_sem_T_without_0_act_5 (finStates 2) (srsRev r3_sem_T_without_0_T_5) (srsRev r3_sem_T_without_0_R_6) (finStates_ne_nil (by decide : 0 < 2)) (finStates_complete 2) (by decide) ?_
  exact natural_matrix_rel_sound r3_sem_T_without_0_cert_5 r3_sem_T_without_0_labSyms_5 (labelSRS r3_sem_T_without_0_act_5 (finStates 2) (srsRev r3_sem_T_without_0_T_5)) (labelSRS r3_sem_T_without_0_act_5 (finStates 2) (srsRev r3_sem_T_without_0_R_6)) r3_sem_T_without_0_labSyms_complete_5 (by decide)

def r3_sem_T_without_0_act_6 (σ : Sym) (q : Fin 2) : Fin 2 :=
  match σ, q.val with
  | Sym.f, 0 => ⟨0, by decide⟩
  | Sym.f, 1 => ⟨0, by decide⟩
  | Sym.t, 0 => ⟨0, by decide⟩
  | Sym.t, 1 => ⟨1, by decide⟩
  | Sym.d0, 0 => ⟨0, by decide⟩
  | Sym.d0, 1 => ⟨0, by decide⟩
  | Sym.d1, 0 => ⟨0, by decide⟩
  | Sym.d1, 1 => ⟨0, by decide⟩
  | Sym.d2, 0 => ⟨0, by decide⟩
  | Sym.d2, 1 => ⟨0, by decide⟩
  | Sym.lmark, 0 => ⟨0, by decide⟩
  | Sym.lmark, 1 => ⟨0, by decide⟩
  | Sym.rmark, 0 => ⟨1, by decide⟩
  | Sym.rmark, 1 => ⟨0, by decide⟩
  | _, _ => ⟨0, by decide⟩

def r3_sem_T_without_0_labSyms_6 : List (Sym × Fin 2) := allLabSyms allSyms 2

theorem r3_sem_T_without_0_labSyms_complete_6 : ∀ x : Sym × Fin 2, x ∈ r3_sem_T_without_0_labSyms_6 :=
  allLabSyms_complete allSyms_complete 2

def r3_sem_T_without_0_cert_6 : NatRuleCert (Sym × Fin 2) where
  dim := 2
  interp := fun (σ, q) =>
    match σ, q.val with
    | Sym.f, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.f, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.t, 0 => ([[1, 0], [0, 0]], [1, 0])
    | Sym.t, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.d0, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.d0, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.d1, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.d1, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.d2, 0 => ([[2, 0], [0, 0]], [0, 0])
    | Sym.d2, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.lmark, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.lmark, 1 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.rmark, 0 => ([[1, 0], [0, 0]], [0, 0])
    | Sym.rmark, 1 => ([[1, 0], [0, 0]], [0, 0])
    | _, _ => ([[1, 0], [0, 0]], [0, 0])

def r3_sem_T_without_0_T_6 : SRS Sym := [
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]
def r3_sem_T_without_0_R_7 : SRS Sym := []

theorem r3_sem_T_without_0_step_6_rel : RelSN r3_sem_T_without_0_T_6 r3_sem_T_without_0_R_7 := by
  apply relSN_rev_iff.mp
  refine relSN_of_semantic_label r3_sem_T_without_0_act_6 (finStates 2) (srsRev r3_sem_T_without_0_T_6) (srsRev r3_sem_T_without_0_R_7) (finStates_ne_nil (by decide : 0 < 2)) (finStates_complete 2) (by decide) ?_
  exact natural_matrix_rel_sound r3_sem_T_without_0_cert_6 r3_sem_T_without_0_labSyms_6 (labelSRS r3_sem_T_without_0_act_6 (finStates 2) (srsRev r3_sem_T_without_0_T_6)) (labelSRS r3_sem_T_without_0_act_6 (finStates 2) (srsRev r3_sem_T_without_0_R_7)) r3_sem_T_without_0_labSyms_complete_6 (by decide)

private theorem r3_sem_T_without_0_empty_sn : SN r3_sem_T_without_0_R_7 := by
  intro s0 _ ⟨f, _, hf⟩
  have hno : ∀ a b, Step r3_sem_T_without_0_R_7 a b → False := fun _ _ ⟨_, _, _, hr⟩ => by simp [r3_sem_T_without_0_R_7] at hr
  exact hno _ _ (hf 0)

theorem r3_sem_T_without_0_sn_stage_6 : SN r3_sem_T_without_0_R_6 := by
  exact relSN_rule_removal r3_sem_T_without_0_step_6_rel (by decide) r3_sem_T_without_0_empty_sn

theorem r3_sem_T_without_0_sn_stage_5 : SN r3_sem_T_without_0_R_5 := by
  exact relSN_rule_removal r3_sem_T_without_0_step_5_rel (by decide) r3_sem_T_without_0_sn_stage_6

theorem r3_sem_T_without_0_sn_stage_4 : SN r3_sem_T_without_0_R_4 := by
  exact relSN_rule_removal r3_sem_T_without_0_step_4_rel (by decide) r3_sem_T_without_0_sn_stage_5

theorem r3_sem_T_without_0_sn_stage_3 : SN r3_sem_T_without_0_R_3 := by
  exact relSN_rule_removal r3_sem_T_without_0_step_3_rel (by decide) r3_sem_T_without_0_sn_stage_4

theorem r3_sem_T_without_0_sn_stage_2 : SN r3_sem_T_without_0_R_2 := by
  exact relSN_rule_removal r3_sem_T_without_0_step_2_rel (by decide) r3_sem_T_without_0_sn_stage_3

theorem r3_sem_T_without_0_sn_stage_1 : SN r3_sem_T_without_0_R_1 := by
  exact relSN_rule_removal r3_sem_T_without_0_step_1_rel (by decide) r3_sem_T_without_0_sn_stage_2

theorem r3_sem_T_without_0_sn : SN r3_sem_T_without_0_rules := by
  exact relSN_rule_removal r3_sem_T_without_0_step_0_rel (by decide) r3_sem_T_without_0_sn_stage_1

theorem r3_sem_T_without_0_breaks_tminus :
    checkSemanticModel r3_sem_T_without_0_act_0 (finStates 2) (srsRev TMinus_SRS) = false := by
  decide

theorem sn_T_without_0_of_r3_sem :
    SN (TWithout { lhs := [.f, .rmark], rhs := [.rmark] }) :=
  sn_mono (by decide) r3_sem_T_without_0_sn

/-! ### 3b. Sparse `BlockTriNatCert` `d = 10` (`T_without_0` relative to `X_rules`) -/

def r3_bt_T_without_0_rules : SRS Sym := [
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] }
  ]

def r3_bt_T_without_0_weak : SRS Sym := [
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

private theorem r3_bt_T_without_0_rel_step {Sym : Type} {T S R W : SRS Sym}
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

def r3_bt_T_without_0_cert_0 : BlockTriNatCert (Sym) where
  dim := 10
  interp :=
    fun
      | Sym.f => ([[(0, 1)], [], [(3, 1)], [(3, 1)], [], [], [], [], [], []], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
      | Sym.t => ([[(0, 1), (2, 1)], [], [(3, 1), (5, 1)], [(3, 1)], [], [(5, 1)], [], [], [], []], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
      | Sym.d0 => ([[(0, 1)], [], [(2, 1), (3, 1), (5, 1)], [(3, 2), (5, 2)], [], [], [], [], [], []], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
      | Sym.d1 => ([[(0, 1), (2, 1)], [], [(3, 1)], [(3, 2), (5, 2)], [], [], [], [], [], []], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
      | Sym.d2 => ([[(0, 1), (3, 1)], [], [(2, 1)], [(3, 2)], [], [(5, 1)], [], [], [], []], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
      | Sym.lmark => ([[(0, 1), (2, 1)], [], [], [], [], [], [], [], [], []], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
      | Sym.rmark => ([[(0, 1)], [], [], [], [], [], [], [], [], []], [0, 0, 1, 0, 0, 1, 0, 0, 0, 0])

def r3_bt_T_without_0_T_0 : SRS Sym := [
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] }
  ]
def r3_bt_T_without_0_R_1 : SRS Sym := []

theorem r3_bt_T_without_0_step_0_rel : RelSN r3_bt_T_without_0_T_0 (r3_bt_T_without_0_R_1 ++ r3_bt_T_without_0_weak) := by
  exact blockTriNat_rel_sound r3_bt_T_without_0_cert_0 allSyms r3_bt_T_without_0_T_0 (r3_bt_T_without_0_R_1 ++ r3_bt_T_without_0_weak) allSyms_complete (by decide)

private theorem r3_bt_T_without_0_empty_rel : RelSN r3_bt_T_without_0_R_1 r3_bt_T_without_0_weak := by
  intro f _ hinf
  obtain ⟨i, _, hi⟩ := hinf 0
  have hno : ∀ a b, Step r3_bt_T_without_0_R_1 a b → False := fun _ _ ⟨_, _, _, hr⟩ => by simp [r3_bt_T_without_0_R_1] at hr
  exact hno _ _ hi

theorem r3_bt_T_without_0_relSN : RelSN r3_bt_T_without_0_rules r3_bt_T_without_0_weak := by
  exact r3_bt_T_without_0_rel_step r3_bt_T_without_0_step_0_rel (by decide) r3_bt_T_without_0_empty_rel

theorem sn_T_without_0_of_blockTriNat :
    SN (TWithout { lhs := [.f, .rmark], rhs := [.rmark] }) := by
  have hsn_rel : SN (r3_bt_T_without_0_rules ++ r3_bt_T_without_0_weak) := by
    intro s0 _ ⟨f, _, hf⟩
    have hsplit : ∀ i, Step r3_bt_T_without_0_rules (f i) (f (i + 1)) ∨
        Step r3_bt_T_without_0_weak (f i) (f (i + 1)) := fun i => step_append_iff.mp (hf i)
    by_cases hinf : ∀ k, ∃ i, k ≤ i ∧ Step r3_bt_T_without_0_rules (f i) (f (i + 1))
    · exact r3_bt_T_without_0_relSN f hsplit hinf
    · have hfin : ∃ k, ∀ i, k ≤ i → ¬ Step r3_bt_T_without_0_rules (f i) (f (i + 1)) :=
        Classical.byContradiction fun hnone =>
          hinf fun k => Classical.byContradiction fun hno => hnone ⟨k, fun i hki hti => hno ⟨i, hki, hti⟩⟩
      obtain ⟨k, hk⟩ := hfin
      have hX_sn : SN r3_bt_T_without_0_weak := sn_mono (by decide) sn_T_minus_DT
      refine hX_sn (f k) trivial ⟨fun j => f (k + j), rfl, fun j => ?_⟩
      rcases hsplit (k + j) with h1 | h2
      · exact False.elim (hk (k + j) (Nat.le_add_right k j) h1)
      · simpa [Nat.add_assoc] using h2
  exact sn_mono (by decide) hsn_rel

/-! ### 3c. Sparse `BlockTriArcticCert` `d = 8` (`z086`) -/

inductive r3_bt_arctic_z086Sym : Type where
  | sym_a
  | sym_b
  | sym_c
  deriving DecidableEq, Repr

def r3_bt_arctic_z086_allSyms : List r3_bt_arctic_z086Sym := [r3_bt_arctic_z086Sym.sym_a, r3_bt_arctic_z086Sym.sym_b, r3_bt_arctic_z086Sym.sym_c]

theorem r3_bt_arctic_z086_allSyms_complete : ∀ σ : r3_bt_arctic_z086Sym, σ ∈ r3_bt_arctic_z086_allSyms := by
  intro σ
  cases σ <;> simp [r3_bt_arctic_z086_allSyms]

def r3_bt_arctic_z086_rules : SRS r3_bt_arctic_z086Sym := [
    { lhs := [r3_bt_arctic_z086Sym.sym_a, r3_bt_arctic_z086Sym.sym_a], rhs := [r3_bt_arctic_z086Sym.sym_b, r3_bt_arctic_z086Sym.sym_c] },
    { lhs := [r3_bt_arctic_z086Sym.sym_b, r3_bt_arctic_z086Sym.sym_b], rhs := [r3_bt_arctic_z086Sym.sym_a, r3_bt_arctic_z086Sym.sym_c] },
    { lhs := [r3_bt_arctic_z086Sym.sym_c, r3_bt_arctic_z086Sym.sym_c], rhs := [r3_bt_arctic_z086Sym.sym_a, r3_bt_arctic_z086Sym.sym_b] }
  ]

def r3_bt_arctic_z086_dpSyms_0 : List (DPSym r3_bt_arctic_z086Sym) := r3_bt_arctic_z086_allSyms.flatMap (fun s => [(s, false), (s, true)])

theorem r3_bt_arctic_z086_dpSyms_complete_0 : ∀ σ : DPSym r3_bt_arctic_z086Sym, σ ∈ r3_bt_arctic_z086_dpSyms_0 := by
  intro ⟨s, b⟩
  simp [r3_bt_arctic_z086_dpSyms_0, List.mem_flatMap]
  refine ⟨s, r3_bt_arctic_z086_allSyms_complete s, by cases b <;> simp⟩

def r3_bt_arctic_z086_cert_0 : BlockTriArcticCert (DPSym r3_bt_arctic_z086Sym) where
  dim := 8
  interp :=
    fun
      | (r3_bt_arctic_z086Sym.sym_a, false) => ([[(0, (some 0)), (1, (some 2))], [(0, (some 1))], [], [], [], [], [], []], [(some 2), (some 1), none, none, none, none, none, none])
      | (r3_bt_arctic_z086Sym.sym_a, true) => ([[(0, (some 0))], [], [], [], [], [], [], []], [none, none, none, none, none, none, none, none])
      | (r3_bt_arctic_z086Sym.sym_b, false) => ([[(0, (some 2)), (1, (some 1))], [(0, (some 0))], [], [], [], [], [], []], [(some 2), none, none, none, none, none, none, none])
      | (r3_bt_arctic_z086Sym.sym_b, true) => ([[(0, (some 1))], [], [], [], [], [], [], []], [none, none, none, none, none, none, none, none])
      | (r3_bt_arctic_z086Sym.sym_c, false) => ([[(1, (some 0))], [(0, (some 2)), (1, (some 1))], [], [], [], [], [], []], [(some 0), (some 2), none, none, none, none, none, none])
      | (r3_bt_arctic_z086Sym.sym_c, true) => ([[(1, (some 1))], [], [], [], [], [], [], []], [(some 0), none, none, none, none, none, none, none])

theorem r3_bt_arctic_z086_step_0_sn : SN r3_bt_arctic_z086_rules := by
  apply dp_sound (by decide)
  exact blockTriArctic_rel_top_sound r3_bt_arctic_z086_cert_0 r3_bt_arctic_z086_dpSyms_0 (dpSRS r3_bt_arctic_z086_rules) (mapUnmarked r3_bt_arctic_z086_rules) r3_bt_arctic_z086_dpSyms_complete_0 (by decide)

theorem r3_bt_arctic_z086_sn : SN r3_bt_arctic_z086_rules := r3_bt_arctic_z086_step_0_sn

/-! ### 3d. Extended `ℤ`-Arctic `ArcticIntCert` (`z086`) -/

inductive r3_az_z086Sym : Type where
  | sym_a
  | sym_b
  | sym_c
  deriving DecidableEq, Repr

def r3_az_z086_allSyms : List r3_az_z086Sym := [r3_az_z086Sym.sym_a, r3_az_z086Sym.sym_b, r3_az_z086Sym.sym_c]

theorem r3_az_z086_allSyms_complete : ∀ σ : r3_az_z086Sym, σ ∈ r3_az_z086_allSyms := by
  intro σ
  cases σ <;> simp [r3_az_z086_allSyms]

def r3_az_z086_rules : SRS r3_az_z086Sym := [
    { lhs := [r3_az_z086Sym.sym_a, r3_az_z086Sym.sym_a], rhs := [r3_az_z086Sym.sym_b, r3_az_z086Sym.sym_c] },
    { lhs := [r3_az_z086Sym.sym_b, r3_az_z086Sym.sym_b], rhs := [r3_az_z086Sym.sym_a, r3_az_z086Sym.sym_c] },
    { lhs := [r3_az_z086Sym.sym_c, r3_az_z086Sym.sym_c], rhs := [r3_az_z086Sym.sym_a, r3_az_z086Sym.sym_b] }
  ]

def r3_az_z086_dpSyms_0 : List (DPSym r3_az_z086Sym) := r3_az_z086_allSyms.flatMap (fun s => [(s, false), (s, true)])

theorem r3_az_z086_dpSyms_complete_0 : ∀ σ : DPSym r3_az_z086Sym, σ ∈ r3_az_z086_dpSyms_0 := by
  intro ⟨s, b⟩
  simp [r3_az_z086_dpSyms_0, List.mem_flatMap]
  refine ⟨s, r3_az_z086_allSyms_complete s, by cases b <;> simp⟩

def r3_az_z086_cert_0 : ArcticIntCert (DPSym r3_az_z086Sym) where
  dim := 2
  interp :=
    fun
      | (r3_az_z086Sym.sym_a, false) => ([[none, (some 1)], [(some 2), (some 0)]], [(some 2), (some 2)])
      | (r3_az_z086Sym.sym_a, true) => ([[(some (-1 : Int)), none], [none, none]], [(some 0), none])
      | (r3_az_z086Sym.sym_b, false) => ([[(some 2), (some 0)], [(some 1), none]], [(some 2), none])
      | (r3_az_z086Sym.sym_b, true) => ([[(some 0), none], [none, none]], [none, none])
      | (r3_az_z086Sym.sym_c, false) => ([[none, (some (-1 : Int))], [(some 3), (some 1)]], [(some 0), (some 3)])
      | (r3_az_z086Sym.sym_c, true) => ([[none, (some (-1 : Int))], [none, none]], [(some 0), none])

theorem r3_az_z086_step_0_sn : SN r3_az_z086_rules := by
  apply dp_sound (by decide)
  exact arctic_int_rel_top_sound r3_az_z086_cert_0 r3_az_z086_dpSyms_0 (dpSRS r3_az_z086_rules) (mapUnmarked r3_az_z086_rules) r3_az_z086_dpSyms_complete_0 (by decide)

theorem r3_az_z086_sn : SN r3_az_z086_rules := r3_az_z086_step_0_sn

end CollatzResearch
