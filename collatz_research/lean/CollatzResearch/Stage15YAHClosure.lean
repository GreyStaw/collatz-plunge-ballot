import CollatzResearch.SRSCore
import CollatzResearch.MatrixInterpretation
import CollatzResearch.CollatzSRS
import CollatzResearch.Stage12Certificates
import CollatzResearch.Stage13Certificates
import CollatzResearch.Stage15BoundaryTheory
import CollatzResearch.Stage15BoundaryCerts

/-!
# YAH23 34/34 Lean Kernel Closure & Universal B1/B3 Escape Bounds (`Stage15YAHClosure.lean`)

Pure-`Init` Lean `v4.14.0` closure module (standard `Init` library only, kernel-checked):
1. Certifies the remaining `8` YAH23 `S \ {r}` targets (`r ∈ {2, 4, 5, 6, 7, 9, 10, 11}`),
   completing **34/34** full Lean 4 kernel certification of all YAH23-proved subsystems
   (together with `Stage12Certificates.lean` and `Stage13Certificates.lean`).
2. Upgrades the Class B1 (`b1WitnessT0_cert`) and Class B3 (`b3Witness_cert`)
   `approxNeg1 k` escape lower bounds from finite `k ≤ 8` to universal `∀ k : Nat`.
-/

namespace CollatzResearch

/-! ## 1. Remaining 8 YAH23 `S \ {r}` Targets (`r ∈ {2, 4, 5, 6, 7, 9, 10, 11}`) -/

def S_without_2_rules : SRS Sym :=
  S_rules.filter (fun r => !decide (r = { lhs := [.t, .rmark], rhs := [.d2, .rmark] }))
def S_without_4_rules : SRS Sym :=
  S_rules.filter (fun r => !decide (r = { lhs := [.f, .d1], rhs := [.d0, .t] }))
def S_without_5_rules : SRS Sym :=
  S_rules.filter (fun r => !decide (r = { lhs := [.f, .d2], rhs := [.d1, .f] }))
def S_without_6_rules : SRS Sym :=
  S_rules.filter (fun r => !decide (r = { lhs := [.t, .d0], rhs := [.d1, .t] }))
def S_without_7_rules : SRS Sym :=
  S_rules.filter (fun r => !decide (r = { lhs := [.t, .d1], rhs := [.d2, .f] }))
def S_without_9_rules : SRS Sym :=
  S_rules.filter (fun r => !decide (r = { lhs := [.lmark, .d0], rhs := [.lmark, .t] }))
def S_without_10_rules : SRS Sym :=
  S_rules.filter (fun r => !decide (r = { lhs := [.lmark, .d1], rhs := [.lmark, .f, .f] }))
def S_without_11_rules : SRS Sym :=
  S_rules.filter (fun r => !decide (r = { lhs := [.lmark, .d2], rhs := [.lmark, .f, .t] }))

/-! ### `S_without_2` (`S \ {t> -> 2>}`, mode `direct`) -/

def s15_S_without_2_rules : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] },
    { lhs := [Sym.t, Sym.f, Sym.rmark], rhs := [Sym.rmark] },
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

def s15_S_without_2_cert_0 : NatRuleCert (Sym) where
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

def s15_S_without_2_T_0 : SRS Sym := [
    { lhs := [Sym.t, Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] }
  ]
def s15_S_without_2_R_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

theorem s15_S_without_2_step_0_rel : RelSN s15_S_without_2_T_0 s15_S_without_2_R_1 := by
  exact natural_matrix_rel_sound s15_S_without_2_cert_0 allSyms s15_S_without_2_T_0 s15_S_without_2_R_1 allSyms_complete (by decide)

def s15_S_without_2_dpSyms_1 : List (DPSym Sym) := allSyms.flatMap (fun s => [(s, false), (s, true)])

theorem s15_S_without_2_dpSyms_complete_1 : ∀ σ : DPSym Sym, σ ∈ s15_S_without_2_dpSyms_1 := by
  intro ⟨s, b⟩
  simp [s15_S_without_2_dpSyms_1, List.mem_flatMap]
  refine ⟨s, allSyms_complete s, by cases b <;> simp⟩

def s15_S_without_2_cert_1 : ArcticRuleCert (DPSym Sym) where
  dim := 2
  interp :=
    fun
      | (Sym.f, false) => ([[(some 0), none], [(some 1), (some 1)]], [none, none])
      | (Sym.f, true) => ([[(some 0), (some 0)], [none, none]], [none, none])
      | (Sym.t, false) => ([[(some 1), (some 1)], [none, none]], [none, none])
      | (Sym.t, true) => ([[(some 0), (some 0)], [none, none]], [none, none])
      | (Sym.d0, false) => ([[none, none], [(some 2), (some 2)]], [(some 0), none])
      | (Sym.d0, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d1, false) => ([[(some 2), (some 0)], [none, (some 2)]], [(some 0), none])
      | (Sym.d1, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d2, false) => ([[(some 2), (some 2)], [none, none]], [(some 0), none])
      | (Sym.d2, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.lmark, false) => ([[none, none], [none, none]], [(some 0), none])
      | (Sym.lmark, true) => ([[(some 2), none], [none, none]], [none, none])
      | (Sym.rmark, false) => ([[none, none], [none, none]], [(some 0), none])
      | (Sym.rmark, true) => ([[(some 0), none], [none, (some 0)]], [none, none])

theorem s15_S_without_2_step_1_sn : SN s15_S_without_2_R_1 := by
  apply dp_sound (by decide)
  exact arctic_matrix_rel_top_sound s15_S_without_2_cert_1 s15_S_without_2_dpSyms_1 (dpSRS s15_S_without_2_R_1) (mapUnmarked s15_S_without_2_R_1) s15_S_without_2_dpSyms_complete_1 (by decide)

theorem s15_S_without_2_sn_from_s15_S_without_2_rules : SN s15_S_without_2_rules := by
  exact relSN_rule_removal s15_S_without_2_step_0_rel (by decide) s15_S_without_2_step_1_sn

theorem s15_S_without_2_sn : SN s15_S_without_2_rules := s15_S_without_2_sn_from_s15_S_without_2_rules

theorem sn_S_without_2 : SN S_without_2_rules :=
  sn_mono (by decide) s15_S_without_2_sn

/-! ### `S_without_4` (`S \ {f1 -> 0t}`, mode `direct`) -/

def s15_S_without_4_rules : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] },
    { lhs := [Sym.t, Sym.f, Sym.rmark], rhs := [Sym.rmark] },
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

def s15_S_without_4_cert_0 : ArcticRuleCert (Sym) where
  dim := 2
  interp :=
    fun
      | Sym.f => ([[(some 0), (some 1)], [(some 0), (some 0)]], [none, none])
      | Sym.t => ([[(some 0), (some 0)], [none, (some 1)]], [none, none])
      | Sym.d0 => ([[(some 1), none], [(some 0), (some 1)]], [none, none])
      | Sym.d1 => ([[(some 0), none], [(some 0), (some 1)]], [none, none])
      | Sym.d2 => ([[(some 0), none], [(some 1), (some 1)]], [none, none])
      | Sym.lmark => ([[(some 0), (some 1)], [none, none]], [none, none])
      | Sym.rmark => ([[(some 0), none], [(some 0), none]], [none, none])

def s15_S_without_4_T_0 : SRS Sym := [
    { lhs := [Sym.t, Sym.f, Sym.rmark], rhs := [Sym.rmark] }
  ]
def s15_S_without_4_R_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] },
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

theorem s15_S_without_4_step_0_rel : RelSN s15_S_without_4_T_0 s15_S_without_4_R_1 := by
  exact arctic_matrix_rel_sound s15_S_without_4_cert_0 allSyms s15_S_without_4_T_0 s15_S_without_4_R_1 allSyms_complete (by decide)

def s15_S_without_4_cert_1 : NatRuleCert (Sym) where
  dim := 3
  interp :=
    fun
      | Sym.f => ([[1, 0, 0], [0, 0, 0], [0, 1, 0]], [0, 0, 0])
      | Sym.t => ([[1, 0, 1], [0, 0, 0], [0, 0, 0]], [0, 1, 2])
      | Sym.d0 => ([[1, 1, 1], [0, 0, 0], [0, 0, 0]], [0, 0, 0])
      | Sym.d1 => ([[1, 0, 0], [0, 0, 0], [0, 1, 0]], [0, 0, 1])
      | Sym.d2 => ([[1, 0, 1], [0, 0, 0], [0, 0, 0]], [0, 1, 2])
      | Sym.lmark => ([[1, 0, 0], [0, 0, 0], [0, 0, 0]], [0, 0, 0])
      | Sym.rmark => ([[1, 0, 0], [0, 0, 0], [0, 0, 0]], [0, 0, 0])

def s15_S_without_4_T_1 : SRS Sym := [
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] }
  ]
def s15_S_without_4_R_2 : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

theorem s15_S_without_4_step_1_rel : RelSN s15_S_without_4_T_1 s15_S_without_4_R_2 := by
  exact natural_matrix_rel_sound s15_S_without_4_cert_1 allSyms s15_S_without_4_T_1 s15_S_without_4_R_2 allSyms_complete (by decide)

def s15_S_without_4_cert_2 : ArcticRuleCert (Sym) where
  dim := 2
  interp :=
    fun
      | Sym.f => ([[(some 0), none], [none, (some 1)]], [none, none])
      | Sym.t => ([[(some 0), (some 1)], [none, none]], [none, none])
      | Sym.d0 => ([[(some 0), none], [(some 0), (some 2)]], [none, none])
      | Sym.d1 => ([[(some 0), (some 1)], [none, none]], [none, none])
      | Sym.d2 => ([[(some 0), (some 2)], [none, none]], [none, none])
      | Sym.lmark => ([[(some 1), (some 0)], [none, none]], [none, none])
      | Sym.rmark => ([[(some 2), none], [(some 0), none]], [none, none])

def s15_S_without_4_T_2 : SRS Sym := [
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] }
  ]
def s15_S_without_4_R_3 : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

theorem s15_S_without_4_step_2_rel : RelSN s15_S_without_4_T_2 s15_S_without_4_R_3 := by
  exact arctic_matrix_rel_sound s15_S_without_4_cert_2 allSyms s15_S_without_4_T_2 s15_S_without_4_R_3 allSyms_complete (by decide)

def s15_S_without_4_cert_3 : NatRuleCert (Sym) where
  dim := 3
  interp :=
    fun
      | Sym.f => ([[1, 0, 0], [0, 0, 0], [0, 0, 0]], [0, 0, 0])
      | Sym.t => ([[1, 0, 1], [0, 0, 1], [0, 0, 1]], [0, 0, 1])
      | Sym.d0 => ([[1, 0, 2], [0, 0, 0], [0, 0, 0]], [0, 0, 0])
      | Sym.d1 => ([[1, 0, 0], [0, 0, 0], [0, 0, 0]], [0, 0, 0])
      | Sym.d2 => ([[1, 0, 0], [0, 0, 1], [0, 0, 1]], [0, 0, 1])
      | Sym.lmark => ([[1, 1, 0], [0, 0, 0], [0, 0, 0]], [0, 0, 0])
      | Sym.rmark => ([[1, 0, 0], [0, 0, 0], [0, 0, 0]], [0, 0, 0])

def s15_S_without_4_T_3 : SRS Sym := [
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]
def s15_S_without_4_R_4 : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

theorem s15_S_without_4_step_3_rel : RelSN s15_S_without_4_T_3 s15_S_without_4_R_4 := by
  exact natural_matrix_rel_sound s15_S_without_4_cert_3 allSyms s15_S_without_4_T_3 s15_S_without_4_R_4 allSyms_complete (by decide)

def s15_S_without_4_cert_4 : NatRuleCert (Sym) where
  dim := 3
  interp :=
    fun
      | Sym.f => ([[1, 1, 0], [0, 0, 1], [0, 1, 0]], [0, 0, 0])
      | Sym.t => ([[1, 0, 1], [0, 0, 0], [0, 0, 0]], [0, 0, 0])
      | Sym.d0 => ([[1, 0, 0], [0, 1, 0], [0, 0, 1]], [0, 0, 0])
      | Sym.d1 => ([[1, 1, 0], [0, 0, 0], [0, 0, 2]], [0, 0, 0])
      | Sym.d2 => ([[1, 0, 1], [0, 2, 0], [0, 0, 0]], [0, 0, 0])
      | Sym.lmark => ([[1, 0, 1], [0, 0, 0], [0, 0, 0]], [0, 0, 0])
      | Sym.rmark => ([[1, 0, 0], [0, 0, 0], [0, 0, 0]], [0, 0, 1])

def s15_S_without_4_T_4 : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] }
  ]
def s15_S_without_4_R_5 : SRS Sym := [
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

theorem s15_S_without_4_step_4_rel : RelSN s15_S_without_4_T_4 s15_S_without_4_R_5 := by
  exact natural_matrix_rel_sound s15_S_without_4_cert_4 allSyms s15_S_without_4_T_4 s15_S_without_4_R_5 allSyms_complete (by decide)

def s15_S_without_4_cert_5 : NatRuleCert (Sym) where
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

def s15_S_without_4_T_5 : SRS Sym := [
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] }
  ]
def s15_S_without_4_R_6 : SRS Sym := [
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

theorem s15_S_without_4_step_5_rel : RelSN s15_S_without_4_T_5 s15_S_without_4_R_6 := by
  exact natural_matrix_rel_sound s15_S_without_4_cert_5 allSyms s15_S_without_4_T_5 s15_S_without_4_R_6 allSyms_complete (by decide)

def s15_S_without_4_cert_6 : NatRuleCert (Sym) where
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

def s15_S_without_4_T_6 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] }
  ]
def s15_S_without_4_R_7 : SRS Sym := [
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

theorem s15_S_without_4_step_6_rel : RelSN s15_S_without_4_T_6 s15_S_without_4_R_7 := by
  exact natural_matrix_rel_sound s15_S_without_4_cert_6 allSyms s15_S_without_4_T_6 s15_S_without_4_R_7 allSyms_complete (by decide)

def s15_S_without_4_cert_7 : NatRuleCert (Sym) where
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

def s15_S_without_4_T_7 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] }
  ]
def s15_S_without_4_R_8 : SRS Sym := [
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

theorem s15_S_without_4_step_7_rel : RelSN s15_S_without_4_T_7 s15_S_without_4_R_8 := by
  exact natural_matrix_rel_sound s15_S_without_4_cert_7 allSyms s15_S_without_4_T_7 s15_S_without_4_R_8 allSyms_complete (by decide)

def s15_S_without_4_dpSyms_8 : List (DPSym Sym) := allSyms.flatMap (fun s => [(s, false), (s, true)])

theorem s15_S_without_4_dpSyms_complete_8 : ∀ σ : DPSym Sym, σ ∈ s15_S_without_4_dpSyms_8 := by
  intro ⟨s, b⟩
  simp [s15_S_without_4_dpSyms_8, List.mem_flatMap]
  refine ⟨s, allSyms_complete s, by cases b <;> simp⟩

def s15_S_without_4_cert_8 : ArcticRuleCert (DPSym Sym) where
  dim := 2
  interp :=
    fun
      | (Sym.f, false) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.f, true) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.t, false) => ([[(some 0), none], [(some 0), none]], [none, none])
      | (Sym.t, true) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.d0, false) => ([[(some 1), none], [none, none]], [none, none])
      | (Sym.d0, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d1, false) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.d1, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d2, false) => ([[(some 0), none], [(some 0), none]], [none, none])
      | (Sym.d2, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.lmark, false) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.lmark, true) => ([[(some 0), (some 1)], [none, none]], [none, none])
      | (Sym.rmark, false) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.rmark, true) => ([[(some 0), none], [none, (some 0)]], [none, none])

theorem s15_S_without_4_step_8_sn : SN s15_S_without_4_R_8 := by
  apply dp_sound (by decide)
  exact arctic_matrix_rel_top_sound s15_S_without_4_cert_8 s15_S_without_4_dpSyms_8 (dpSRS s15_S_without_4_R_8) (mapUnmarked s15_S_without_4_R_8) s15_S_without_4_dpSyms_complete_8 (by decide)

theorem s15_S_without_4_sn_from_s15_S_without_4_R_7 : SN s15_S_without_4_R_7 := by
  exact relSN_rule_removal s15_S_without_4_step_7_rel (by decide) s15_S_without_4_step_8_sn

theorem s15_S_without_4_sn_from_s15_S_without_4_R_6 : SN s15_S_without_4_R_6 := by
  exact relSN_rule_removal s15_S_without_4_step_6_rel (by decide) s15_S_without_4_sn_from_s15_S_without_4_R_7

theorem s15_S_without_4_sn_from_s15_S_without_4_R_5 : SN s15_S_without_4_R_5 := by
  exact relSN_rule_removal s15_S_without_4_step_5_rel (by decide) s15_S_without_4_sn_from_s15_S_without_4_R_6

theorem s15_S_without_4_sn_from_s15_S_without_4_R_4 : SN s15_S_without_4_R_4 := by
  exact relSN_rule_removal s15_S_without_4_step_4_rel (by decide) s15_S_without_4_sn_from_s15_S_without_4_R_5

theorem s15_S_without_4_sn_from_s15_S_without_4_R_3 : SN s15_S_without_4_R_3 := by
  exact relSN_rule_removal s15_S_without_4_step_3_rel (by decide) s15_S_without_4_sn_from_s15_S_without_4_R_4

theorem s15_S_without_4_sn_from_s15_S_without_4_R_2 : SN s15_S_without_4_R_2 := by
  exact relSN_rule_removal s15_S_without_4_step_2_rel (by decide) s15_S_without_4_sn_from_s15_S_without_4_R_3

theorem s15_S_without_4_sn_from_s15_S_without_4_R_1 : SN s15_S_without_4_R_1 := by
  exact relSN_rule_removal s15_S_without_4_step_1_rel (by decide) s15_S_without_4_sn_from_s15_S_without_4_R_2

theorem s15_S_without_4_sn_from_s15_S_without_4_rules : SN s15_S_without_4_rules := by
  exact relSN_rule_removal s15_S_without_4_step_0_rel (by decide) s15_S_without_4_sn_from_s15_S_without_4_R_1

theorem s15_S_without_4_sn : SN s15_S_without_4_rules := s15_S_without_4_sn_from_s15_S_without_4_rules

theorem sn_S_without_4 : SN S_without_4_rules :=
  sn_mono (by decide) s15_S_without_4_sn

/-! ### `S_without_5` (`S \ {f2 -> 1f}`, mode `direct`) -/

def s15_S_without_5_rules : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] },
    { lhs := [Sym.t, Sym.f, Sym.rmark], rhs := [Sym.rmark] },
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

def s15_S_without_5_cert_0 : NatRuleCert (Sym) where
  dim := 2
  interp :=
    fun
      | Sym.f => ([[1, 1], [1, 1]], [0, 0])
      | Sym.t => ([[1, 1], [0, 0]], [0, 0])
      | Sym.d0 => ([[1, 1], [1, 1]], [0, 0])
      | Sym.d1 => ([[2, 2], [0, 0]], [0, 0])
      | Sym.d2 => ([[1, 1], [0, 0]], [0, 0])
      | Sym.lmark => ([[1, 0], [0, 0]], [0, 0])
      | Sym.rmark => ([[1, 0], [0, 0]], [1, 0])

def s15_S_without_5_T_0 : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] },
    { lhs := [Sym.t, Sym.f, Sym.rmark], rhs := [Sym.rmark] }
  ]
def s15_S_without_5_R_1 : SRS Sym := [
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

theorem s15_S_without_5_step_0_rel : RelSN s15_S_without_5_T_0 s15_S_without_5_R_1 := by
  exact natural_matrix_rel_sound s15_S_without_5_cert_0 allSyms s15_S_without_5_T_0 s15_S_without_5_R_1 allSyms_complete (by decide)

def s15_S_without_5_cert_1 : NatRuleCert (Sym) where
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

def s15_S_without_5_T_1 : SRS Sym := [
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] }
  ]
def s15_S_without_5_R_2 : SRS Sym := [
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

theorem s15_S_without_5_step_1_rel : RelSN s15_S_without_5_T_1 s15_S_without_5_R_2 := by
  exact natural_matrix_rel_sound s15_S_without_5_cert_1 allSyms s15_S_without_5_T_1 s15_S_without_5_R_2 allSyms_complete (by decide)

def s15_S_without_5_cert_2 : NatRuleCert (Sym) where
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

def s15_S_without_5_T_2 : SRS Sym := [
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] }
  ]
def s15_S_without_5_R_3 : SRS Sym := [
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

theorem s15_S_without_5_step_2_rel : RelSN s15_S_without_5_T_2 s15_S_without_5_R_3 := by
  apply relSN_rev_iff.mp
  exact natural_matrix_rel_sound s15_S_without_5_cert_2 allSyms (srsRev s15_S_without_5_T_2) (srsRev s15_S_without_5_R_3) allSyms_complete (by decide)

def s15_S_without_5_cert_3 : NatRuleCert (Sym) where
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

def s15_S_without_5_T_3 : SRS Sym := [
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] }
  ]
def s15_S_without_5_R_4 : SRS Sym := [
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

theorem s15_S_without_5_step_3_rel : RelSN s15_S_without_5_T_3 s15_S_without_5_R_4 := by
  exact natural_matrix_rel_sound s15_S_without_5_cert_3 allSyms s15_S_without_5_T_3 s15_S_without_5_R_4 allSyms_complete (by decide)

def s15_S_without_5_dpSyms_4 : List (DPSym Sym) := allSyms.flatMap (fun s => [(s, false), (s, true)])

theorem s15_S_without_5_dpSyms_complete_4 : ∀ σ : DPSym Sym, σ ∈ s15_S_without_5_dpSyms_4 := by
  intro ⟨s, b⟩
  simp [s15_S_without_5_dpSyms_4, List.mem_flatMap]
  refine ⟨s, allSyms_complete s, by cases b <;> simp⟩

def s15_S_without_5_cert_4 : ArcticRuleCert (DPSym Sym) where
  dim := 2
  interp :=
    fun
      | (Sym.f, false) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.f, true) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.t, false) => ([[(some 0), none], [none, (some 1)]], [none, none])
      | (Sym.t, true) => ([[(some 0), (some 1)], [none, none]], [none, none])
      | (Sym.d0, false) => ([[(some 1), none], [none, none]], [none, none])
      | (Sym.d0, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d1, false) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.d1, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d2, false) => ([[(some 0), none], [(some 0), (some 1)]], [none, none])
      | (Sym.d2, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.lmark, false) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.lmark, true) => ([[(some 0), (some 1)], [none, none]], [none, none])
      | (Sym.rmark, false) => ([[(some 0), none], [(some 0), none]], [none, none])
      | (Sym.rmark, true) => ([[(some 0), none], [none, (some 0)]], [none, none])

theorem s15_S_without_5_step_4_sn : SN s15_S_without_5_R_4 := by
  apply dp_sound (by decide)
  exact arctic_matrix_rel_top_sound s15_S_without_5_cert_4 s15_S_without_5_dpSyms_4 (dpSRS s15_S_without_5_R_4) (mapUnmarked s15_S_without_5_R_4) s15_S_without_5_dpSyms_complete_4 (by decide)

theorem s15_S_without_5_sn_from_s15_S_without_5_R_3 : SN s15_S_without_5_R_3 := by
  exact relSN_rule_removal s15_S_without_5_step_3_rel (by decide) s15_S_without_5_step_4_sn

theorem s15_S_without_5_sn_from_s15_S_without_5_R_2 : SN s15_S_without_5_R_2 := by
  exact relSN_rule_removal s15_S_without_5_step_2_rel (by decide) s15_S_without_5_sn_from_s15_S_without_5_R_3

theorem s15_S_without_5_sn_from_s15_S_without_5_R_1 : SN s15_S_without_5_R_1 := by
  exact relSN_rule_removal s15_S_without_5_step_1_rel (by decide) s15_S_without_5_sn_from_s15_S_without_5_R_2

theorem s15_S_without_5_sn_from_s15_S_without_5_rules : SN s15_S_without_5_rules := by
  exact relSN_rule_removal s15_S_without_5_step_0_rel (by decide) s15_S_without_5_sn_from_s15_S_without_5_R_1

theorem s15_S_without_5_sn : SN s15_S_without_5_rules := s15_S_without_5_sn_from_s15_S_without_5_rules

theorem sn_S_without_5 : SN S_without_5_rules :=
  sn_mono (by decide) s15_S_without_5_sn

/-! ### `S_without_6` (`S \ {t0 -> 1t}`, mode `direct`) -/

def s15_S_without_6_rules : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] },
    { lhs := [Sym.t, Sym.f, Sym.rmark], rhs := [Sym.rmark] },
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

def s15_S_without_6_cert_0 : ArcticRuleCert (Sym) where
  dim := 2
  interp :=
    fun
      | Sym.f => ([[(some 0), (some 0)], [(some 1), none]], [none, none])
      | Sym.t => ([[(some 1), none], [none, none]], [none, none])
      | Sym.d0 => ([[(some 1), none], [none, (some 1)]], [none, none])
      | Sym.d1 => ([[(some 1), (some 0)], [(some 2), none]], [none, none])
      | Sym.d2 => ([[(some 1), (some 1)], [none, none]], [none, none])
      | Sym.lmark => ([[(some 0), none], [none, none]], [none, none])
      | Sym.rmark => ([[(some 0), none], [none, none]], [none, none])

def s15_S_without_6_T_0 : SRS Sym := [
    { lhs := [Sym.t, Sym.f, Sym.rmark], rhs := [Sym.rmark] }
  ]
def s15_S_without_6_R_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] },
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

theorem s15_S_without_6_step_0_rel : RelSN s15_S_without_6_T_0 s15_S_without_6_R_1 := by
  exact arctic_matrix_rel_sound s15_S_without_6_cert_0 allSyms s15_S_without_6_T_0 s15_S_without_6_R_1 allSyms_complete (by decide)

def s15_S_without_6_cert_1 : NatRuleCert (Sym) where
  dim := 3
  interp :=
    fun
      | Sym.f => ([[1, 0, 1], [0, 0, 0], [0, 1, 0]], [0, 0, 0])
      | Sym.t => ([[1, 1, 1], [0, 0, 0], [0, 0, 0]], [0, 1, 0])
      | Sym.d0 => ([[1, 1, 1], [0, 0, 0], [0, 0, 0]], [0, 0, 0])
      | Sym.d1 => ([[1, 1, 1], [0, 0, 0], [0, 0, 0]], [0, 0, 1])
      | Sym.d2 => ([[1, 1, 1], [0, 0, 0], [0, 0, 0]], [0, 1, 0])
      | Sym.lmark => ([[1, 0, 0], [0, 0, 0], [0, 0, 0]], [0, 0, 0])
      | Sym.rmark => ([[1, 0, 0], [0, 0, 0], [0, 0, 0]], [0, 0, 0])

def s15_S_without_6_T_1 : SRS Sym := [
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] }
  ]
def s15_S_without_6_R_2 : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

theorem s15_S_without_6_step_1_rel : RelSN s15_S_without_6_T_1 s15_S_without_6_R_2 := by
  exact natural_matrix_rel_sound s15_S_without_6_cert_1 allSyms s15_S_without_6_T_1 s15_S_without_6_R_2 allSyms_complete (by decide)

def s15_S_without_6_cert_2 : NatRuleCert (Sym) where
  dim := 3
  interp :=
    fun
      | Sym.f => ([[1, 1, 0], [0, 0, 1], [0, 1, 0]], [0, 0, 0])
      | Sym.t => ([[1, 0, 1], [0, 0, 0], [0, 0, 0]], [0, 0, 0])
      | Sym.d0 => ([[1, 0, 0], [0, 1, 0], [0, 0, 1]], [0, 0, 0])
      | Sym.d1 => ([[1, 1, 1], [0, 0, 0], [0, 0, 1]], [0, 0, 0])
      | Sym.d2 => ([[1, 0, 1], [0, 2, 0], [0, 0, 0]], [0, 0, 0])
      | Sym.lmark => ([[1, 0, 1], [0, 0, 0], [0, 0, 0]], [0, 0, 0])
      | Sym.rmark => ([[1, 0, 0], [0, 0, 0], [0, 0, 0]], [0, 0, 1])

def s15_S_without_6_T_2 : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] }
  ]
def s15_S_without_6_R_3 : SRS Sym := [
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

theorem s15_S_without_6_step_2_rel : RelSN s15_S_without_6_T_2 s15_S_without_6_R_3 := by
  exact natural_matrix_rel_sound s15_S_without_6_cert_2 allSyms s15_S_without_6_T_2 s15_S_without_6_R_3 allSyms_complete (by decide)

def s15_S_without_6_dpSyms_3 : List (DPSym Sym) := allSyms.flatMap (fun s => [(s, false), (s, true)])

theorem s15_S_without_6_dpSyms_complete_3 : ∀ σ : DPSym Sym, σ ∈ s15_S_without_6_dpSyms_3 := by
  intro ⟨s, b⟩
  simp [s15_S_without_6_dpSyms_3, List.mem_flatMap]
  refine ⟨s, allSyms_complete s, by cases b <;> simp⟩

def s15_S_without_6_cert_3 : ArcticRuleCert (DPSym Sym) where
  dim := 2
  interp :=
    fun
      | (Sym.f, false) => ([[(some 0), (some 0)], [none, none]], [none, none])
      | (Sym.f, true) => ([[(some 0), (some 0)], [none, none]], [none, none])
      | (Sym.t, false) => ([[(some 0), none], [none, (some 1)]], [none, none])
      | (Sym.t, true) => ([[(some 0), (some 0)], [none, none]], [none, none])
      | (Sym.d0, false) => ([[(some 1), (some 3)], [none, none]], [none, none])
      | (Sym.d0, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d1, false) => ([[(some 1), (some 4)], [none, none]], [none, none])
      | (Sym.d1, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d2, false) => ([[(some 0), none], [(some 1), (some 1)]], [none, none])
      | (Sym.d2, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.lmark, false) => ([[none, none], [none, none]], [(some 0), none])
      | (Sym.lmark, true) => ([[(some 0), (some 1)], [none, none]], [none, none])
      | (Sym.rmark, false) => ([[(some 0), none], [(some 0), none]], [none, none])
      | (Sym.rmark, true) => ([[(some 0), none], [none, (some 0)]], [none, none])

theorem s15_S_without_6_step_3_sn : SN s15_S_without_6_R_3 := by
  apply dp_sound (by decide)
  exact arctic_matrix_rel_top_sound s15_S_without_6_cert_3 s15_S_without_6_dpSyms_3 (dpSRS s15_S_without_6_R_3) (mapUnmarked s15_S_without_6_R_3) s15_S_without_6_dpSyms_complete_3 (by decide)

theorem s15_S_without_6_sn_from_s15_S_without_6_R_2 : SN s15_S_without_6_R_2 := by
  exact relSN_rule_removal s15_S_without_6_step_2_rel (by decide) s15_S_without_6_step_3_sn

theorem s15_S_without_6_sn_from_s15_S_without_6_R_1 : SN s15_S_without_6_R_1 := by
  exact relSN_rule_removal s15_S_without_6_step_1_rel (by decide) s15_S_without_6_sn_from_s15_S_without_6_R_2

theorem s15_S_without_6_sn_from_s15_S_without_6_rules : SN s15_S_without_6_rules := by
  exact relSN_rule_removal s15_S_without_6_step_0_rel (by decide) s15_S_without_6_sn_from_s15_S_without_6_R_1

theorem s15_S_without_6_sn : SN s15_S_without_6_rules := s15_S_without_6_sn_from_s15_S_without_6_rules

theorem sn_S_without_6 : SN S_without_6_rules :=
  sn_mono (by decide) s15_S_without_6_sn

/-! ### `S_without_7` (`S \ {t1 -> 2f}`, mode `direct`) -/

def s15_S_without_7_rules : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] },
    { lhs := [Sym.t, Sym.f, Sym.rmark], rhs := [Sym.rmark] },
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

def s15_S_without_7_cert_0 : NatRuleCert (Sym) where
  dim := 3
  interp :=
    fun
      | Sym.f => ([[1, 0, 0], [0, 0, 1], [0, 1, 0]], [0, 0, 1])
      | Sym.t => ([[1, 1, 0], [0, 0, 0], [0, 1, 0]], [1, 0, 0])
      | Sym.d0 => ([[1, 0, 0], [0, 1, 0], [0, 0, 1]], [0, 1, 1])
      | Sym.d1 => ([[1, 1, 0], [0, 1, 0], [0, 0, 0]], [1, 0, 1])
      | Sym.d2 => ([[1, 0, 1], [0, 2, 0], [0, 0, 1]], [1, 0, 0])
      | Sym.lmark => ([[1, 1, 0], [0, 0, 0], [0, 0, 0]], [0, 0, 0])
      | Sym.rmark => ([[1, 0, 0], [0, 0, 0], [0, 0, 0]], [0, 0, 0])

def s15_S_without_7_T_0 : SRS Sym := [
    { lhs := [Sym.t, Sym.f, Sym.rmark], rhs := [Sym.rmark] }
  ]
def s15_S_without_7_R_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] },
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

theorem s15_S_without_7_step_0_rel : RelSN s15_S_without_7_T_0 s15_S_without_7_R_1 := by
  exact natural_matrix_rel_sound s15_S_without_7_cert_0 allSyms s15_S_without_7_T_0 s15_S_without_7_R_1 allSyms_complete (by decide)

def s15_S_without_7_cert_1 : NatRuleCert (Sym) where
  dim := 3
  interp :=
    fun
      | Sym.f => ([[1, 1, 0], [0, 0, 1], [0, 1, 0]], [0, 0, 0])
      | Sym.t => ([[1, 0, 1], [0, 0, 0], [0, 0, 0]], [0, 0, 0])
      | Sym.d0 => ([[1, 0, 0], [0, 1, 0], [0, 0, 1]], [0, 0, 0])
      | Sym.d1 => ([[1, 1, 0], [0, 0, 1], [0, 0, 2]], [0, 0, 0])
      | Sym.d2 => ([[1, 0, 1], [0, 2, 0], [0, 1, 0]], [0, 0, 0])
      | Sym.lmark => ([[1, 0, 1], [0, 0, 0], [0, 0, 0]], [0, 0, 0])
      | Sym.rmark => ([[1, 0, 0], [0, 0, 0], [0, 0, 0]], [0, 0, 1])

def s15_S_without_7_T_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] }
  ]
def s15_S_without_7_R_2 : SRS Sym := [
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

theorem s15_S_without_7_step_1_rel : RelSN s15_S_without_7_T_1 s15_S_without_7_R_2 := by
  exact natural_matrix_rel_sound s15_S_without_7_cert_1 allSyms s15_S_without_7_T_1 s15_S_without_7_R_2 allSyms_complete (by decide)

def s15_S_without_7_cert_2 : NatRuleCert (Sym) where
  dim := 2
  interp :=
    fun
      | Sym.f => ([[1, 0], [0, 0]], [0, 0])
      | Sym.t => ([[1, 0], [0, 1]], [0, 0])
      | Sym.d0 => ([[1, 1], [0, 0]], [0, 0])
      | Sym.d1 => ([[1, 1], [0, 0]], [0, 0])
      | Sym.d2 => ([[1, 0], [0, 0]], [0, 1])
      | Sym.lmark => ([[1, 1], [0, 0]], [0, 0])
      | Sym.rmark => ([[1, 0], [0, 0]], [0, 1])

def s15_S_without_7_T_2 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]
def s15_S_without_7_R_3 : SRS Sym := [
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] }
  ]

theorem s15_S_without_7_step_2_rel : RelSN s15_S_without_7_T_2 s15_S_without_7_R_3 := by
  exact natural_matrix_rel_sound s15_S_without_7_cert_2 allSyms s15_S_without_7_T_2 s15_S_without_7_R_3 allSyms_complete (by decide)

def s15_S_without_7_cert_3 : NatRuleCert (Sym) where
  dim := 2
  interp :=
    fun
      | Sym.f => ([[1, 0], [0, 0]], [1, 0])
      | Sym.t => ([[1, 0], [0, 1]], [0, 1])
      | Sym.d0 => ([[1, 0], [2, 0]], [2, 1])
      | Sym.d1 => ([[1, 0], [2, 0]], [2, 0])
      | Sym.d2 => ([[1, 0], [0, 1]], [2, 0])
      | Sym.lmark => ([[1, 0], [0, 0]], [0, 0])
      | Sym.rmark => ([[1, 3], [0, 0]], [0, 0])

def s15_S_without_7_T_3 : SRS Sym := [
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] }
  ]
def s15_S_without_7_R_4 : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] }
  ]

theorem s15_S_without_7_step_3_rel : RelSN s15_S_without_7_T_3 s15_S_without_7_R_4 := by
  apply relSN_rev_iff.mp
  exact natural_matrix_rel_sound s15_S_without_7_cert_3 allSyms (srsRev s15_S_without_7_T_3) (srsRev s15_S_without_7_R_4) allSyms_complete (by decide)

def s15_S_without_7_cert_4 : NatRuleCert (Sym) where
  dim := 1
  interp :=
    fun
      | Sym.f => ([[1]], [0])
      | Sym.t => ([[1]], [0])
      | Sym.d0 => ([[1]], [0])
      | Sym.d1 => ([[1]], [0])
      | Sym.d2 => ([[1]], [1])
      | Sym.lmark => ([[1]], [0])
      | Sym.rmark => ([[1]], [0])

def s15_S_without_7_T_4 : SRS Sym := [
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] }
  ]
def s15_S_without_7_R_5 : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] }
  ]

theorem s15_S_without_7_step_4_rel : RelSN s15_S_without_7_T_4 s15_S_without_7_R_5 := by
  exact natural_matrix_rel_sound s15_S_without_7_cert_4 allSyms s15_S_without_7_T_4 s15_S_without_7_R_5 allSyms_complete (by decide)

def s15_S_without_7_cert_5 : NatRuleCert (Sym) where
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

def s15_S_without_7_T_5 : SRS Sym := [
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] }
  ]
def s15_S_without_7_R_6 : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] }
  ]

theorem s15_S_without_7_step_5_rel : RelSN s15_S_without_7_T_5 s15_S_without_7_R_6 := by
  exact natural_matrix_rel_sound s15_S_without_7_cert_5 allSyms s15_S_without_7_T_5 s15_S_without_7_R_6 allSyms_complete (by decide)

def s15_S_without_7_cert_6 : NatRuleCert (Sym) where
  dim := 1
  interp :=
    fun
      | Sym.f => ([[1]], [0])
      | Sym.t => ([[2]], [0])
      | Sym.d0 => ([[1]], [0])
      | Sym.d1 => ([[1]], [0])
      | Sym.d2 => ([[1]], [1])
      | Sym.lmark => ([[1]], [0])
      | Sym.rmark => ([[1]], [0])

def s15_S_without_7_T_6 : SRS Sym := [
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]
def s15_S_without_7_R_7 : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] }
  ]

theorem s15_S_without_7_step_6_rel : RelSN s15_S_without_7_T_6 s15_S_without_7_R_7 := by
  exact natural_matrix_rel_sound s15_S_without_7_cert_6 allSyms s15_S_without_7_T_6 s15_S_without_7_R_7 allSyms_complete (by decide)

def s15_S_without_7_cert_7 : NatRuleCert (Sym) where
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

def s15_S_without_7_T_7 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] }
  ]
def s15_S_without_7_R_8 : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] }
  ]

theorem s15_S_without_7_step_7_rel : RelSN s15_S_without_7_T_7 s15_S_without_7_R_8 := by
  exact natural_matrix_rel_sound s15_S_without_7_cert_7 allSyms s15_S_without_7_T_7 s15_S_without_7_R_8 allSyms_complete (by decide)

def s15_S_without_7_cert_8 : NatRuleCert (Sym) where
  dim := 1
  interp :=
    fun
      | Sym.f => ([[2]], [0])
      | Sym.t => ([[1]], [0])
      | Sym.d0 => ([[1]], [1])
      | Sym.d1 => ([[1]], [0])
      | Sym.d2 => ([[1]], [0])
      | Sym.lmark => ([[1]], [0])
      | Sym.rmark => ([[1]], [0])

def s15_S_without_7_T_8 : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] }
  ]
def s15_S_without_7_R_9 : SRS Sym := []

theorem s15_S_without_7_step_8_rel : RelSN s15_S_without_7_T_8 s15_S_without_7_R_9 := by
  exact natural_matrix_rel_sound s15_S_without_7_cert_8 allSyms s15_S_without_7_T_8 s15_S_without_7_R_9 allSyms_complete (by decide)

private theorem s15_S_without_7_empty_sn : SN s15_S_without_7_R_9 := by
  intro s0 _ ⟨f, _, hf⟩
  have hno : ∀ a b, Step s15_S_without_7_R_9 a b → False := fun _ _ ⟨_, _, _, hr⟩ => by simp [s15_S_without_7_R_9] at hr
  exact hno _ _ (hf 0)

theorem s15_S_without_7_sn_stage_8 : SN s15_S_without_7_R_8 := by
  exact relSN_rule_removal s15_S_without_7_step_8_rel (by decide) s15_S_without_7_empty_sn

theorem s15_S_without_7_sn_stage_7 : SN s15_S_without_7_R_7 := by
  exact relSN_rule_removal s15_S_without_7_step_7_rel (by decide) s15_S_without_7_sn_stage_8

theorem s15_S_without_7_sn_stage_6 : SN s15_S_without_7_R_6 := by
  exact relSN_rule_removal s15_S_without_7_step_6_rel (by decide) s15_S_without_7_sn_stage_7

theorem s15_S_without_7_sn_stage_5 : SN s15_S_without_7_R_5 := by
  exact relSN_rule_removal s15_S_without_7_step_5_rel (by decide) s15_S_without_7_sn_stage_6

theorem s15_S_without_7_sn_stage_4 : SN s15_S_without_7_R_4 := by
  exact relSN_rule_removal s15_S_without_7_step_4_rel (by decide) s15_S_without_7_sn_stage_5

theorem s15_S_without_7_sn_stage_3 : SN s15_S_without_7_R_3 := by
  exact relSN_rule_removal s15_S_without_7_step_3_rel (by decide) s15_S_without_7_sn_stage_4

theorem s15_S_without_7_sn_stage_2 : SN s15_S_without_7_R_2 := by
  exact relSN_rule_removal s15_S_without_7_step_2_rel (by decide) s15_S_without_7_sn_stage_3

theorem s15_S_without_7_sn_stage_1 : SN s15_S_without_7_R_1 := by
  exact relSN_rule_removal s15_S_without_7_step_1_rel (by decide) s15_S_without_7_sn_stage_2

theorem s15_S_without_7_sn : SN s15_S_without_7_rules := by
  exact relSN_rule_removal s15_S_without_7_step_0_rel (by decide) s15_S_without_7_sn_stage_1

theorem sn_S_without_7 : SN S_without_7_rules :=
  sn_mono (by decide) s15_S_without_7_sn

/-! ### `S_without_9` (`S \ {<0 -> <t}`, mode `direct`) -/

def s15_S_without_9_rules : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] },
    { lhs := [Sym.t, Sym.f, Sym.rmark], rhs := [Sym.rmark] },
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

def s15_S_without_9_cert_0 : NatRuleCert (Sym) where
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

def s15_S_without_9_T_0 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]
def s15_S_without_9_R_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] },
    { lhs := [Sym.t, Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] }
  ]

theorem s15_S_without_9_step_0_rel : RelSN s15_S_without_9_T_0 s15_S_without_9_R_1 := by
  exact natural_matrix_rel_sound s15_S_without_9_cert_0 allSyms s15_S_without_9_T_0 s15_S_without_9_R_1 allSyms_complete (by decide)

def s15_S_without_9_dpSyms_1 : List (DPSym Sym) := allSyms.flatMap (fun s => [(s, false), (s, true)])

theorem s15_S_without_9_dpSyms_complete_1 : ∀ σ : DPSym Sym, σ ∈ s15_S_without_9_dpSyms_1 := by
  intro ⟨s, b⟩
  simp [s15_S_without_9_dpSyms_1, List.mem_flatMap]
  refine ⟨s, allSyms_complete s, by cases b <;> simp⟩

def s15_S_without_9_cert_1 : ArcticRuleCert (DPSym Sym) where
  dim := 2
  interp :=
    fun
      | (Sym.f, false) => ([[(some 0), none], [none, (some 1)]], [none, none])
      | (Sym.f, true) => ([[none, (some 0)], [none, none]], [(some 0), none])
      | (Sym.t, false) => ([[none, (some 1)], [none, (some 1)]], [(some 0), none])
      | (Sym.t, true) => ([[none, (some 0)], [none, none]], [(some 0), none])
      | (Sym.d0, false) => ([[none, none], [none, (some 1)]], [(some 0), (some 1)])
      | (Sym.d0, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d1, false) => ([[(some 1), (some 0)], [(some 0), (some 1)]], [(some 0), (some 1)])
      | (Sym.d1, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d2, false) => ([[(some 1), (some 1)], [(some 0), (some 1)]], [(some 0), (some 1)])
      | (Sym.d2, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.lmark, false) => ([[none, none], [none, none]], [(some 0), none])
      | (Sym.lmark, true) => ([[(some 2), none], [none, none]], [none, none])
      | (Sym.rmark, false) => ([[none, none], [none, none]], [(some 0), (some 0)])
      | (Sym.rmark, true) => ([[(some 0), none], [none, (some 0)]], [none, none])

theorem s15_S_without_9_step_1_sn : SN s15_S_without_9_R_1 := by
  apply dp_sound (by decide)
  exact arctic_matrix_rel_top_sound s15_S_without_9_cert_1 s15_S_without_9_dpSyms_1 (dpSRS s15_S_without_9_R_1) (mapUnmarked s15_S_without_9_R_1) s15_S_without_9_dpSyms_complete_1 (by decide)

theorem s15_S_without_9_sn_from_s15_S_without_9_rules : SN s15_S_without_9_rules := by
  exact relSN_rule_removal s15_S_without_9_step_0_rel (by decide) s15_S_without_9_step_1_sn

theorem s15_S_without_9_sn : SN s15_S_without_9_rules := s15_S_without_9_sn_from_s15_S_without_9_rules

theorem sn_S_without_9 : SN S_without_9_rules :=
  sn_mono (by decide) s15_S_without_9_sn

/-! ### `S_without_10` (`S \ {<1 -> <ff}`, mode `decomposed_rel_B_over_DA`) -/

def s15_S_without_10_RelB_rules : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

def s15_S_without_10_RelB_weak : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] },
    { lhs := [Sym.t, Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

private theorem s15_S_without_10_RelB_rel_step {Sym : Type} {T S R W : SRS Sym}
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

def s15_S_without_10_RelB_cert_0 : ArcticRuleCert (Sym) where
  dim := 3
  interp :=
    fun
      | Sym.f => ([[none, none, none], [none, none, none], [(some 1), (some 0), none]], [(some 2), (some 2), none])
      | Sym.t => ([[none, none, none], [(some 0), none, none], [none, (some 1), none]], [(some 0), none, (some 2)])
      | Sym.d0 => ([[none, none, none], [none, none, none], [none, (some 1), none]], [(some 2), none, (some 2)])
      | Sym.d1 => ([[(some 0), none, none], [none, none, none], [none, none, none]], [none, (some 2), none])
      | Sym.d2 => ([[none, none, none], [none, none, none], [(some 1), none, none]], [(some 0), none, (some 2)])
      | Sym.lmark => ([[none, none, (some 0)], [none, none, none], [none, none, none]], [(some 0), none, none])
      | Sym.rmark => ([[none, none, none], [none, none, none], [none, none, none]], [(some 0), none, none])

def s15_S_without_10_RelB_T_0 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]
def s15_S_without_10_RelB_R_1 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] }
  ]

theorem s15_S_without_10_RelB_step_0_rel : RelTopSN s15_S_without_10_RelB_T_0 (s15_S_without_10_RelB_R_1 ++ s15_S_without_10_RelB_weak) := by
  exact arctic_matrix_rel_top_sound s15_S_without_10_RelB_cert_0 allSyms s15_S_without_10_RelB_T_0 (s15_S_without_10_RelB_R_1 ++ s15_S_without_10_RelB_weak) allSyms_complete (by decide)

def s15_S_without_10_RelB_cert_1 : ArcticRuleCert (Sym) where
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

def s15_S_without_10_RelB_T_1 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] }
  ]
def s15_S_without_10_RelB_R_2 : SRS Sym := []

theorem s15_S_without_10_RelB_step_1_rel : RelTopSN s15_S_without_10_RelB_T_1 (s15_S_without_10_RelB_R_2 ++ s15_S_without_10_RelB_weak) := by
  exact arctic_matrix_rel_top_sound s15_S_without_10_RelB_cert_1 allSyms s15_S_without_10_RelB_T_1 (s15_S_without_10_RelB_R_2 ++ s15_S_without_10_RelB_weak) allSyms_complete (by decide)

def s15_S_without_10_DA_rules : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] },
    { lhs := [Sym.t, Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

def s15_S_without_10_DA_cert_0 : NatRuleCert (Sym) where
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

def s15_S_without_10_DA_T_0 : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] },
    { lhs := [Sym.t, Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] }
  ]
def s15_S_without_10_DA_R_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

theorem s15_S_without_10_DA_step_0_rel : RelSN s15_S_without_10_DA_T_0 s15_S_without_10_DA_R_1 := by
  exact natural_matrix_rel_sound s15_S_without_10_DA_cert_0 allSyms s15_S_without_10_DA_T_0 s15_S_without_10_DA_R_1 allSyms_complete (by decide)

def s15_S_without_10_DA_cert_1 : NatRuleCert (Sym) where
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

def s15_S_without_10_DA_T_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]
def s15_S_without_10_DA_R_2 : SRS Sym := []

theorem s15_S_without_10_DA_step_1_rel : RelSN s15_S_without_10_DA_T_1 s15_S_without_10_DA_R_2 := by
  exact natural_matrix_rel_sound s15_S_without_10_DA_cert_1 allSyms s15_S_without_10_DA_T_1 s15_S_without_10_DA_R_2 allSyms_complete (by decide)

private theorem s15_S_without_10_DA_empty_sn : SN s15_S_without_10_DA_R_2 := by
  intro s0 _ ⟨f, _, hf⟩
  have hno : ∀ a b, Step s15_S_without_10_DA_R_2 a b → False := fun _ _ ⟨_, _, _, hr⟩ => by simp [s15_S_without_10_DA_R_2] at hr
  exact hno _ _ (hf 0)

theorem s15_S_without_10_DA_sn_stage_1 : SN s15_S_without_10_DA_R_1 := by
  exact relSN_rule_removal s15_S_without_10_DA_step_1_rel (by decide) s15_S_without_10_DA_empty_sn

theorem s15_S_without_10_DA_sn : SN s15_S_without_10_DA_rules := by
  exact relSN_rule_removal s15_S_without_10_DA_step_0_rel (by decide) s15_S_without_10_DA_sn_stage_1

private theorem s15_S_without_10_RelB_terminates_R2 :
    TerminatesOn (s15_S_without_10_RelB_R_2 ++ s15_S_without_10_RelB_weak) (SingleLeftDelim .lmark) :=
  terminatesOn_of_sn (sn_mono (by decide) s15_S_without_10_DA_sn)

private theorem s15_S_without_10_RelB_terminates_stage_1 :
    TerminatesOn (s15_S_without_10_RelB_T_1 ++ (s15_S_without_10_RelB_R_2 ++ s15_S_without_10_RelB_weak))
      (SingleLeftDelim .lmark) :=
  terminatesOn_left_delim_step s15_S_without_10_RelB_rules s15_S_without_10_RelB_weak
    s15_S_without_10_RelB_T_1 (s15_S_without_10_RelB_R_2 ++ s15_S_without_10_RelB_weak)
    (by decide) (by decide) (by decide) s15_S_without_10_RelB_step_1_rel s15_S_without_10_RelB_terminates_R2

private theorem s15_S_without_10_RelB_terminates_R1 :
    TerminatesOn (s15_S_without_10_RelB_R_1 ++ s15_S_without_10_RelB_weak) (SingleLeftDelim .lmark) :=
  terminatesOn_mono (by decide) s15_S_without_10_RelB_terminates_stage_1

private theorem s15_S_without_10_RelB_terminates_stage_0 :
    TerminatesOn (s15_S_without_10_RelB_T_0 ++ (s15_S_without_10_RelB_R_1 ++ s15_S_without_10_RelB_weak))
      (SingleLeftDelim .lmark) :=
  terminatesOn_left_delim_step s15_S_without_10_RelB_rules s15_S_without_10_RelB_weak
    s15_S_without_10_RelB_T_0 (s15_S_without_10_RelB_R_1 ++ s15_S_without_10_RelB_weak)
    (by decide) (by decide) (by decide) s15_S_without_10_RelB_step_0_rel s15_S_without_10_RelB_terminates_R1

theorem s15_S_without_10_RelB_full_sn :
    SN (s15_S_without_10_RelB_rules ++ s15_S_without_10_RelB_weak) :=
  sn_of_left_delim_check (delim := Sym.lmark) s15_S_without_10_RelB_rules s15_S_without_10_RelB_weak
    (by decide) (terminatesOn_mono (by decide) s15_S_without_10_RelB_terminates_stage_0)
    s15_S_without_10_DA_sn

theorem sn_S_without_10 : SN S_without_10_rules :=
  sn_mono (by decide) s15_S_without_10_RelB_full_sn

/-! ### `S_without_11` (`S \ {<2 -> <ft}`, mode `decomposed_rel_B_over_DA`) -/

def s15_S_without_11_RelB_rules : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] }
  ]

def s15_S_without_11_RelB_weak : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] },
    { lhs := [Sym.t, Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

private theorem s15_S_without_11_RelB_rel_step {Sym : Type} {T S R W : SRS Sym}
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

def s15_S_without_11_RelB_cert_0 : ArcticRuleCert (Sym) where
  dim := 4
  interp :=
    fun
      | Sym.f => ([[(some 0), none, (some 0), (some 0)], [none, none, none, none], [(some 1), (some 1), (some 1), (some 0)], [(some 1), (some 1), none, none]], [(some 0), none, (some 1), (some 1)])
      | Sym.t => ([[none, none, none, none], [(some 1), (some 1), (some 1), (some 1)], [(some 0), none, none, none], [(some 0), none, none, none]], [(some 0), (some 1), (some 0), (some 0)])
      | Sym.d0 => ([[(some 1), none, (some 0), (some 0)], [none, none, none, none], [(some 1), (some 1), (some 1), (some 1)], [(some 1), none, none, none]], [(some 1), none, (some 1), (some 1)])
      | Sym.d1 => ([[none, none, none, none], [none, (some 1), none, none], [(some 1), none, (some 1), (some 1)], [(some 1), none, (some 1), (some 1)]], [(some 0), none, (some 1), (some 1)])
      | Sym.d2 => ([[none, none, none, none], [(some 1), (some 1), (some 1), (some 1)], [none, none, none, none], [none, none, none, none]], [(some 0), (some 1), (some 0), (some 0)])
      | Sym.lmark => ([[none, none, none, (some 1)], [none, none, none, (some 1)], [none, none, none, (some 1)], [none, none, none, (some 1)]], [(some 1), (some 1), (some 1), (some 1)])
      | Sym.rmark => ([[none, none, none, none], [(some 0), (some 0), (some 0), (some 0)], [(some 0), (some 0), (some 0), (some 0)], [(some 1), (some 1), (some 1), (some 1)]], [(some 0), (some 0), (some 0), (some 1)])

def s15_S_without_11_RelB_T_0 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] }
  ]
def s15_S_without_11_RelB_R_1 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] }
  ]

theorem s15_S_without_11_RelB_step_0_rel : RelTopSN s15_S_without_11_RelB_T_0 (s15_S_without_11_RelB_R_1 ++ s15_S_without_11_RelB_weak) := by
  exact arctic_matrix_rel_top_sound s15_S_without_11_RelB_cert_0 allSyms s15_S_without_11_RelB_T_0 (s15_S_without_11_RelB_R_1 ++ s15_S_without_11_RelB_weak) allSyms_complete (by decide)

def s15_S_without_11_RelB_cert_1 : ArcticRuleCert (Sym) where
  dim := 2
  interp :=
    fun
      | Sym.f => ([[none, none], [(some 0), none]], [(some 0), none])
      | Sym.t => ([[none, (some 0)], [none, none]], [(some 0), (some 1)])
      | Sym.d0 => ([[none, none], [none, none]], [(some 0), none])
      | Sym.d1 => ([[none, none], [none, none]], [(some 0), (some 1)])
      | Sym.d2 => ([[none, none], [none, none]], [(some 1), (some 1)])
      | Sym.lmark => ([[none, (some 0)], [none, none]], [(some 0), none])
      | Sym.rmark => ([[(some 0), none], [none, none]], [none, (some 1)])

def s15_S_without_11_RelB_T_1 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] }
  ]
def s15_S_without_11_RelB_R_2 : SRS Sym := []

theorem s15_S_without_11_RelB_step_1_rel : RelTopSN s15_S_without_11_RelB_T_1 (s15_S_without_11_RelB_R_2 ++ s15_S_without_11_RelB_weak) := by
  exact arctic_matrix_rel_top_sound s15_S_without_11_RelB_cert_1 allSyms s15_S_without_11_RelB_T_1 (s15_S_without_11_RelB_R_2 ++ s15_S_without_11_RelB_weak) allSyms_complete (by decide)

def s15_S_without_11_DA_rules : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] },
    { lhs := [Sym.t, Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

def s15_S_without_11_DA_cert_0 : NatRuleCert (Sym) where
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

def s15_S_without_11_DA_T_0 : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] },
    { lhs := [Sym.t, Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] }
  ]
def s15_S_without_11_DA_R_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

theorem s15_S_without_11_DA_step_0_rel : RelSN s15_S_without_11_DA_T_0 s15_S_without_11_DA_R_1 := by
  exact natural_matrix_rel_sound s15_S_without_11_DA_cert_0 allSyms s15_S_without_11_DA_T_0 s15_S_without_11_DA_R_1 allSyms_complete (by decide)

def s15_S_without_11_DA_cert_1 : NatRuleCert (Sym) where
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

def s15_S_without_11_DA_T_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]
def s15_S_without_11_DA_R_2 : SRS Sym := []

theorem s15_S_without_11_DA_step_1_rel : RelSN s15_S_without_11_DA_T_1 s15_S_without_11_DA_R_2 := by
  exact natural_matrix_rel_sound s15_S_without_11_DA_cert_1 allSyms s15_S_without_11_DA_T_1 s15_S_without_11_DA_R_2 allSyms_complete (by decide)

private theorem s15_S_without_11_DA_empty_sn : SN s15_S_without_11_DA_R_2 := by
  intro s0 _ ⟨f, _, hf⟩
  have hno : ∀ a b, Step s15_S_without_11_DA_R_2 a b → False := fun _ _ ⟨_, _, _, hr⟩ => by simp [s15_S_without_11_DA_R_2] at hr
  exact hno _ _ (hf 0)

theorem s15_S_without_11_DA_sn_stage_1 : SN s15_S_without_11_DA_R_1 := by
  exact relSN_rule_removal s15_S_without_11_DA_step_1_rel (by decide) s15_S_without_11_DA_empty_sn

theorem s15_S_without_11_DA_sn : SN s15_S_without_11_DA_rules := by
  exact relSN_rule_removal s15_S_without_11_DA_step_0_rel (by decide) s15_S_without_11_DA_sn_stage_1

private theorem s15_S_without_11_RelB_terminates_R2 :
    TerminatesOn (s15_S_without_11_RelB_R_2 ++ s15_S_without_11_RelB_weak) (SingleLeftDelim .lmark) :=
  terminatesOn_of_sn (sn_mono (by decide) s15_S_without_11_DA_sn)

private theorem s15_S_without_11_RelB_terminates_stage_1 :
    TerminatesOn (s15_S_without_11_RelB_T_1 ++ (s15_S_without_11_RelB_R_2 ++ s15_S_without_11_RelB_weak))
      (SingleLeftDelim .lmark) :=
  terminatesOn_left_delim_step s15_S_without_11_RelB_rules s15_S_without_11_RelB_weak
    s15_S_without_11_RelB_T_1 (s15_S_without_11_RelB_R_2 ++ s15_S_without_11_RelB_weak)
    (by decide) (by decide) (by decide) s15_S_without_11_RelB_step_1_rel s15_S_without_11_RelB_terminates_R2

private theorem s15_S_without_11_RelB_terminates_R1 :
    TerminatesOn (s15_S_without_11_RelB_R_1 ++ s15_S_without_11_RelB_weak) (SingleLeftDelim .lmark) :=
  terminatesOn_mono (by decide) s15_S_without_11_RelB_terminates_stage_1

private theorem s15_S_without_11_RelB_terminates_stage_0 :
    TerminatesOn (s15_S_without_11_RelB_T_0 ++ (s15_S_without_11_RelB_R_1 ++ s15_S_without_11_RelB_weak))
      (SingleLeftDelim .lmark) :=
  terminatesOn_left_delim_step s15_S_without_11_RelB_rules s15_S_without_11_RelB_weak
    s15_S_without_11_RelB_T_0 (s15_S_without_11_RelB_R_1 ++ s15_S_without_11_RelB_weak)
    (by decide) (by decide) (by decide) s15_S_without_11_RelB_step_0_rel s15_S_without_11_RelB_terminates_R1

theorem s15_S_without_11_RelB_full_sn :
    SN (s15_S_without_11_RelB_rules ++ s15_S_without_11_RelB_weak) :=
  sn_of_left_delim_check (delim := Sym.lmark) s15_S_without_11_RelB_rules s15_S_without_11_RelB_weak
    (by decide) (terminatesOn_mono (by decide) s15_S_without_11_RelB_terminates_stage_0)
    s15_S_without_11_DA_sn

theorem sn_S_without_11 : SN S_without_11_rules :=
  sn_mono (by decide) s15_S_without_11_RelB_full_sn

/-- All 10 YAH23-proved `S \ {r}` subsystems (`r ∈ {2, 3, 4, 5, 6, 7, 8, 9, 10, 11}`)
    are certified directly inside the pure-`Init` Lean 4 kernel. -/
theorem yah_all_10_S_without_sn :
    SN S_without_2_rules ∧ SN S_without_3_rules ∧ SN S_without_4_rules ∧
    SN S_without_5_rules ∧ SN S_without_6_rules ∧ SN S_without_7_rules ∧
    SN S_without_8_rules ∧ SN S_without_9_rules ∧ SN S_without_10_rules ∧
    SN S_without_11_rules :=
  ⟨sn_S_without_2, sn_S_without_3, sn_S_without_4, sn_S_without_5, sn_S_without_6,
   sn_S_without_7, sn_S_without_8, sn_S_without_9, sn_S_without_10, sn_S_without_11⟩

/-! ## 2. Universal `∀ k : Nat` Lower Bounds for Class B1 and B3 Escape Witnesses -/

private theorem b3Witness_eval_rep_t (k : Nat) :
    evalNatStr b3Witness_cert.toNatRuleCert (List.replicate k .t ++ [.rmark]) [0, 0] = [k, 0] := by
  induction k with
  | zero => decide
  | succ k ih =>
    change applyNatAffine (b3Witness_cert.toNatRuleCert.interp .t)
      (evalNatStr b3Witness_cert.toNatRuleCert (List.replicate k .t ++ [.rmark]) [0, 0]) = [k + 1, 0]
    rw [ih]
    simp [b3Witness_cert, BoundaryVectorNatCert.toNatRuleCert, applyNatAffine,
      matVecMul, dotProd, vecAdd]

/-- Exact linear potential identity for Class B3 witness `b3Witness_cert` on `approxNeg1 k`
    for ALL `k : Nat`: `Φ(◁ t^k ▷) = k`. -/
theorem b3Witness_approxNeg1_eq (k : Nat) :
    evalBoundaryVec b3Witness_cert (approxNeg1 k) = k := by
  change dotProd [1, 2]
    (evalNatStr b3Witness_cert.toNatRuleCert (List.replicate k .t ++ [.rmark]) [0, 0]) + 0 = k
  rw [b3Witness_eval_rep_t k]
  simp [dotProd]

/-- Universal lower bound (`∀ k : Nat`) for Class B3 witness `b3Witness_cert` on `approxNeg1 k`. -/
theorem b3Witness_approxNeg1_lower_all :
    ∀ k : Nat, k ≤ evalBoundaryVec b3Witness_cert (approxNeg1 k) := by
  intro k
  rw [b3Witness_approxNeg1_eq k]
  exact Nat.le_refl k

/-- Upgraded Class B3 escape witness with universal `∀ k : Nat` growth on `approxNeg1 k`. -/
theorem b3Witness_escapes_nogo10_all :
    checkBoundaryVecRel b3Witness_cert .lmark allSyms B_rules A_rules = true ∧
    (∀ r ∈ B_rules, checkNatRuleWeak b3Witness_cert.toNatRuleCert r = false) ∧
    (∀ k : Nat, k ≤ evalBoundaryVec b3Witness_cert (approxNeg1 k)) :=
  ⟨b3Witness_escapes_nogo10.1, b3Witness_escapes_nogo10.2.1, b3Witness_approxNeg1_lower_all⟩

private theorem b1WitnessT0_apply_rmark (qL : Fin 3) (qR : Fin 2) :
    applyNatAffine (b1WitnessT0_matCert.interp (.rmark, qL, qR)) [0, 0] = [0, 0] := by
  rfl

private theorem b1WitnessT0_apply_lmark (qL : Fin 3) (qR : Fin 2) (a b : Nat) :
    applyNatAffine (b1WitnessT0_matCert.interp (.lmark, qL, qR)) [a, b] = [a, 0] := by
  simp [b1WitnessT0_matCert, applyNatAffine, matVecMul, dotProd, vecAdd]

private theorem b1WitnessT0_apply_t_ge (qL : Fin 3) (hqL : qL.val ≤ 1) (qR : Fin 2) (a b : Nat) :
    ∃ a', applyNatAffine (b1WitnessT0_matCert.interp (.t, qL, qR)) [a, b] = [a', 0] ∧ a + 1 ≤ a' := by
  have hqL' : qL = ⟨0, by decide⟩ ∨ qL = ⟨1, by decide⟩ := by
    cases qL with
    | mk v hv =>
      dsimp at hqL
      have : v = 0 ∨ v = 1 := by omega
      rcases this with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hqR' : qR = ⟨0, by decide⟩ ∨ qR = ⟨1, by decide⟩ := by
    cases qR with
    | mk v hv =>
      have : v = 0 ∨ v = 1 := by omega
      rcases this with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  rcases hqL' with rfl | rfl <;> rcases hqR' with rfl | rfl
  · refine ⟨a + 1, ?_, Nat.le_refl _⟩
    change vecAdd (matVecMul [[1, 0], [0, 0]] [a, b]) [1, 0] = [a + 1, 0]
    simp [matVecMul, dotProd, vecAdd]
  · refine ⟨a + 2, ?_, by omega⟩
    change vecAdd (matVecMul [[1, 0], [0, 0]] [a, b]) [2, 0] = [a + 2, 0]
    simp [matVecMul, dotProd, vecAdd]
  · refine ⟨a + 1, ?_, Nat.le_refl _⟩
    change vecAdd (matVecMul [[1, 0], [0, 0]] [a, b]) [1, 0] = [a + 1, 0]
    simp [matVecMul, dotProd, vecAdd]
  · refine ⟨a + 1, ?_, Nat.le_refl _⟩
    change vecAdd (matVecMul [[1, 0], [0, 0]] [a, b]) [1, 0] = [a + 1, 0]
    simp [matVecMul, dotProd, vecAdd]

private theorem b1WitnessT0_eval_rep_t (k : Nat) :
    ∀ qL : Fin 3, qL.val ≤ 1 →
      ∃ a b,
        evalNatStr b1WitnessT0_matCert
          (labelStr2 b1WitnessT0_actL b1WitnessT0_actR qL ⟨0, by decide⟩
            (List.replicate k .t ++ [.rmark]))
          [0, 0] = [a, b] ∧ k ≤ a := by
  induction k with
  | zero =>
    intro qL _
    refine ⟨0, 0, ?_, Nat.le_refl 0⟩
    change applyNatAffine (b1WitnessT0_matCert.interp (.rmark, qL, ⟨0, by decide⟩)) [0, 0] = [0, 0]
    exact b1WitnessT0_apply_rmark qL ⟨0, by decide⟩
  | succ k ih =>
    intro qL hqL
    have hact : b1WitnessT0_actL .t qL = ⟨0, by decide⟩ := rfl
    obtain ⟨a, b, hev, hka⟩ := ih ⟨0, by decide⟩ (by decide)
    let qR := evalStateR b1WitnessT0_actR (List.replicate k .t ++ [.rmark]) ⟨0, by decide⟩
    obtain ⟨a', ha', ha_ge⟩ := b1WitnessT0_apply_t_ge qL hqL qR a b
    refine ⟨a', 0, ?_, by omega⟩
    change applyNatAffine (b1WitnessT0_matCert.interp (.t, qL, qR))
      (evalNatStr b1WitnessT0_matCert
        (labelStr2 b1WitnessT0_actL b1WitnessT0_actR (b1WitnessT0_actL .t qL) ⟨0, by decide⟩
          (List.replicate k .t ++ [.rmark]))
        [0, 0]) = [a', 0]
    rw [hact, hev, ha']

/-- Universal lower bound (`∀ k : Nat`) for Class B1 witness `b1WitnessT0_cert` on `approxNeg1 k`. -/
theorem b1WitnessT0_approxNeg1_lower_all :
    ∀ k : Nat, k ≤ evalTwoSidedNat b1WitnessT0_cert (approxNeg1 k) := by
  intro k
  have hact : b1WitnessT0_actL .lmark ⟨0, by decide⟩ = ⟨1, by decide⟩ := rfl
  obtain ⟨a, b, hev, hka⟩ := b1WitnessT0_eval_rep_t k ⟨1, by decide⟩ (by decide)
  let qR := evalStateR b1WitnessT0_actR (List.replicate k .t ++ [.rmark]) ⟨0, by decide⟩
  have hfull :
      evalNatStr b1WitnessT0_matCert
        (labelStr2 b1WitnessT0_actL b1WitnessT0_actR ⟨0, by decide⟩ ⟨0, by decide⟩ (approxNeg1 k))
        [0, 0] = [a, 0] := by
    change applyNatAffine (b1WitnessT0_matCert.interp (.lmark, ⟨0, by decide⟩, qR))
      (evalNatStr b1WitnessT0_matCert
        (labelStr2 b1WitnessT0_actL b1WitnessT0_actR (b1WitnessT0_actL .lmark ⟨0, by decide⟩)
          ⟨0, by decide⟩ (List.replicate k .t ++ [.rmark]))
        [0, 0]) = [a, 0]
    rw [hact, hev]
    exact b1WitnessT0_apply_lmark ⟨0, by decide⟩ qR a b
  have hhead : evalTwoSidedNat b1WitnessT0_cert (approxNeg1 k) = a := by
    change (evalNatStr b1WitnessT0_matCert
      (labelStr2 b1WitnessT0_actL b1WitnessT0_actR ⟨0, by decide⟩ ⟨0, by decide⟩ (approxNeg1 k))
      [0, 0]).head! = a
    rw [hfull]
    rfl
  rw [hhead]
  exact hka

/-- Upgraded Class B1 escape witness with universal `∀ k : Nat` growth on `approxNeg1 k`. -/
theorem b1WitnessT0_escapes_nogo10_all :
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
    (∀ k : Nat, k ≤ evalTwoSidedNat b1WitnessT0_cert (approxNeg1 k)) :=
  ⟨b1WitnessT0_escapes_nogo10.1,
   b1WitnessT0_escapes_nogo10.2.1,
   b1WitnessT0_escapes_nogo10.2.2.1,
   b1WitnessT0_escapes_nogo10.2.2.2.1,
   b1WitnessT0_escapes_nogo10.2.2.2.2.1,
   b1WitnessT0_escapes_nogo10.2.2.2.2.2.1,
   b1WitnessT0_escapes_nogo10.2.2.2.2.2.2.1,
   b1WitnessT0_escapes_nogo10.2.2.2.2.2.2.2.1,
   b1WitnessT0_approxNeg1_lower_all⟩

end CollatzResearch
