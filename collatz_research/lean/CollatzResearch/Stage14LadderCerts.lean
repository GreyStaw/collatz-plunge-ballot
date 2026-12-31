import CollatzResearch.Core
import CollatzResearch.SRSCore
import CollatzResearch.MatrixInterpretation
import CollatzResearch.CollatzSRS
import CollatzResearch.Stage12Certificates
import CollatzResearch.Stage13NewCerts
import CollatzResearch.Stage13Certificates

/-!
# Stage 14 R3 Track C Ladder Certificates (`Stage14LadderCerts.lean`)

Pure-`Init` Lean `v4.14.0` certificates and integer-convergence bridges for
Stage 14 Track C ladder rungs (`C1–C7`).
-/

namespace CollatzResearch

/-! ## Shared Stage 14 Integer-Bridge Helpers -/

private theorem s14_val_steps_X {s t : List Sym} (h : Steps X_rules s t) : Val t = Val s := by
  induction h with
  | refl => rfl
  | tail _ hst ih => rw [val_step_X hst, ih]

private theorem s14_iterT_add (a b n : Nat) : iterT (a + b) n = iterT b (iterT a n) := by
  induction a generalizing n with
  | zero => simp [iterT]
  | succ a ih => rw [Nat.succ_add, iterT, iterT, ih]

private inductive s14_StepsPlusFrom {α : Type} (R : SRS α) (s0 : List α) :
    List α → List α → Prop where
  | single {a b : List α} : Steps R s0 a → Step R a b → s14_StepsPlusFrom R s0 b a
  | tail {a b c : List α} : s14_StepsPlusFrom R s0 b a → Steps R s0 b → Step R b c →
      s14_StepsPlusFrom R s0 c a

private theorem s14_stepsPlusFrom_of_stepsPlus {α : Type} {R : SRS α} {s0 a b : List α}
    (hsteps : Steps R s0 a) (hplus : StepsPlus R a b) : s14_StepsPlusFrom R s0 b a := by
  induction hplus with
  | single hst => exact s14_StepsPlusFrom.single hsteps hst
  | tail h1 hst ih => exact s14_StepsPlusFrom.tail ih (hsteps.trans h1.toSteps) hst

private theorem s14_steps_of_stepsPlusFrom {α : Type} {R : SRS α} {s0 a b : List α}
    (h : s14_StepsPlusFrom R s0 b a) : Steps R s0 b := by
  induction h with
  | single hsteps hst => exact Steps.tail hsteps hst
  | tail _ hsb hbc _ => exact Steps.tail hsb hbc

private theorem s14_acc_aux {α : Type} {R : SRS α} {P : List α → Prop}
    {s0 x y : List α} (hs0 : P s0)
    (ih : ∀ z, (∃ r0, P r0 ∧ Steps R r0 x ∧ Step R x z) → Acc (s14_StepsPlusFrom R s0) z)
    (hy : s14_StepsPlusFrom R s0 y x) :
    Acc (s14_StepsPlusFrom R s0) y := by
  induction hy with
  | single hsx hxy => exact ih _ ⟨s0, hs0, hsx, hxy⟩
  | tail _ hsb hby ih_b => exact (ih_b ih).inv (s14_StepsPlusFrom.single hsb hby)

private theorem s14_acc_stepsPlusFrom {α : Type} {R : SRS α} {P : List α → Prop}
    {s0 a : List α} (hs0 : P s0)
    (hacc : Acc (fun y x => ∃ r0, P r0 ∧ Steps R r0 x ∧ Step R x y) a) :
    Acc (s14_StepsPlusFrom R s0) a := by
  induction hacc with
  | intro x _ ih => exact Acc.intro x (fun y hy => s14_acc_aux hs0 ih hy)

private theorem s14_exists_x_nf {s : List Sym} :
    ∃ s', Steps X_rules s s' ∧ ∀ t, ¬ Step X_rules s' t := by
  have hwf : WellFounded (fun t u => Step X_rules u t) := by
    refine WellFounded.intro fun a => ?_
    have hacc := (terminatesOn_iff_wf X_rules (fun _ => True)).mp (terminatesOn_of_sn sn_T_minus_DT)
    have h0 := hacc.apply a
    clear hacc
    induction h0 with
    | intro x _ ih => refine Acc.intro x (fun y hy => ih y ⟨x, trivial, Steps.refl x, hy⟩)
  induction hwf.apply s with
  | intro x _ ih =>
    classical
    by_cases hex : ∃ y, Step X_rules x y
    · obtain ⟨y, hy⟩ := hex
      obtain ⟨s', hs', hnf⟩ := ih y hy
      exact ⟨s', Steps.head hy hs', hnf⟩
    · exact ⟨x, Steps.refl x, fun t ht => hex ⟨t, ht⟩⟩

private theorem s14_no_ternary_of_x_nf {mid : List Sym}
    (hmid : ∀ x ∈ mid, x ≠ .lmark ∧ x ≠ .rmark)
    (hnf : ∀ t, ¬ Step X_rules (.lmark :: mid ++ [.rmark]) t) :
    ∀ x ∈ mid, x = .f ∨ x = .t := by
  have hsplit : ∀ l : List Sym, (∀ x ∈ l, x ≠ .lmark ∧ x ≠ .rmark) →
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
          rcases hx with rfl | hx'; exact habin; exact hbin x hx'
        · exact Or.inr ⟨a :: pre, d, post, fun x hx => by
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx'; exact habin; exact hpre x hx', hd, rfl⟩
      · have htern : a = .d0 ∨ a = .d1 ∨ a = .d2 := by cases a <;> simp_all
        exact Or.inr ⟨[], a, as, fun _ h => False.elim (List.not_mem_nil _ h), htern, rfl⟩
  rcases hsplit mid hmid with hbin | ⟨pre, d, post, hpre, hd, rfl⟩
  · exact hbin
  · exfalso
    cases hrev : pre.reverse with
    | nil =>
      have hp0 : pre = [] := by have := congrArg List.reverse hrev; simpa using this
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
      have hpre_eq : pre = prev.reverse ++ [b] := by have := congrArg List.reverse hrev; simpa using this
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

private theorem s14_evalFrom_bin_lt {l : List Sym} (hbin : ∀ x ∈ l, x = .f ∨ x = .t) (x : Nat) :
    evalFrom l x < (x + 1) * 2 ^ l.length := by
  induction l generalizing x with
  | nil => simp [evalFrom]
  | cons b bs ih =>
    have hb := hbin b (by simp)
    have hbs : ∀ z ∈ bs, z = .f ∨ z = .t := fun z hz => hbin z (by simp [hz])
    simp only [evalFrom_cons, List.length_cons, Nat.pow_succ]
    rcases hb with rfl | rfl
    · have h := ih hbs (2 * x)
      have hmul : (2 * x + 1) * 2 ^ bs.length ≤ (x + 1) * (2 ^ bs.length * 2) := by
        rw [Nat.mul_comm (2 ^ bs.length) 2, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right (2 ^ bs.length) (by omega)
      simp only [evalSym] at h ⊢
      exact Nat.lt_of_lt_of_le h hmul
    · have h := ih hbs (2 * x + 1)
      have hmul : (2 * x + 2) * 2 ^ bs.length = (x + 1) * (2 ^ bs.length * 2) := by
        rw [Nat.mul_comm (2 ^ bs.length) 2, ← Nat.mul_assoc]
        congr 1
        omega
      simp only [evalSym] at h ⊢
      exact hmul ▸ h

private theorem s14_val_bin_lt {mid : List Sym} (hbin : ∀ x ∈ mid, x = .f ∨ x = .t) :
    Val (.lmark :: mid ++ [.rmark]) < 2 ^ (mid.length + 1) := by
  have heq : Val (.lmark :: mid ++ [.rmark]) = evalFrom mid 1 := by
    simp [Val, evalFrom, evalSym, List.foldl_append]
  rw [heq, Nat.pow_succ, Nat.mul_comm (2 ^ mid.length) 2]
  exact s14_evalFrom_bin_lt hbin 1

private theorem s14_snoc_k {α : Type} (k : Nat) {l : List α} (hk : k ≤ l.length) :
    ∃ pre suf : List α, suf.length = k ∧ l = pre ++ suf := by
  induction k generalizing l with
  | zero => exact ⟨l, [], rfl, by simp⟩
  | succ k ih =>
    have hl : 1 ≤ l.length := by omega
    have hrev_ne : l.reverse ≠ [] := fun h => by
      have hlen_r := congrArg List.length h
      rw [List.length_reverse, List.length_nil] at hlen_r
      omega
    cases hrev : l.reverse with
    | nil => exact False.elim (hrev_ne hrev)
    | cons last rest =>
      have hl_eq : l = rest.reverse ++ [last] := by
        have := congrArg List.reverse hrev; simpa using this
      have hk_rest : k ≤ rest.reverse.length := by
        have hlen_r := congrArg List.length hl_eq
        rw [List.length_append, List.length_singleton] at hlen_r
        omega
      obtain ⟨pre, suf, hsuf_len, hrest⟩ := ih hk_rest
      refine ⟨pre, suf ++ [last], by simp [hsuf_len], ?_⟩
      rw [hl_eq, hrest, List.append_assoc]

private theorem s14_iterT_one_of_syrStep {x : Nat} (hx : 1 ≤ x) (hodd : x % 2 = 1)
    (hreach : ∃ m : Nat, iterT m (SyrStep x) = 1) :
    ∃ m' : Nat, iterT m' x = 1 := by
  obtain ⟨m, hm⟩ := hreach
  have hm8 : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  rcases hm8 with h1 | h3 | h5 | h7
  · rw [syrStep_eq_T2_of_1mod8 h1] at hm
    refine ⟨2 + m, ?_⟩
    rw [s14_iterT_add 2 m x]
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
    · cases m with
      | zero => simp [iterT] at hm; omega
      | succ m' =>
        have hT3 : iterT 3 x = T (SyrStep x) := by
          rw [hSyr, hx5]
          have hT1 : T (8 * q + 5) = 12 * q + 8 := by rw [show 8 * q + 5 = 2 * (4 * q + 2) + 1 by omega, T_odd]; omega
          have hT2 : T (12 * q + 8) = 6 * q + 4 := by rw [show 12 * q + 8 = 2 * (6 * q + 4) by omega, T_even]
          have hT3' : T (6 * q + 4) = 3 * q + 2 := by rw [show 6 * q + 4 = 2 * (3 * q + 2) by omega, T_even]
          have hTSyr : T (2 * q + 1) = 3 * q + 2 := by rw [T_odd]
          show T (T (T (8 * q + 5))) = T (2 * q + 1)
          rw [hT1, hT2, hT3', hTSyr]
        have hm' : iterT m' (iterT 3 x) = 1 := by rw [hT3]; exact hm
        refine ⟨3 + m', ?_⟩
        rw [s14_iterT_add 3 m' x]
        exact hm'
  · rw [syrStep_eq_T_of_3mod4 (by omega)] at hm
    exact ⟨m + 1, hm⟩

private theorem s14_iterT_one_of_iterSyr_35 {n k : Nat} (hn : 3 ≤ n) (hodd : n % 2 = 1)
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
            · split <;> omega
        exact s14_iterT_one_of_syrStep (by omega) hodd (ih hsyr.1 hsyr.2 h35)

/-! ## 1. Base Rung Theorems (`TOdd8_no1_5_7`) -/

def TOdd8_no1_5_7_rules : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.f, Sym.t, Sym.t, Sym.rmark], rhs := [Sym.d1, Sym.f, Sym.t, Sym.rmark] },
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

theorem sn_TOdd8_no1_5_7 : SN TOdd8_no1_5_7_rules :=
  sn_mono (by decide) sn_TOdd8_no1_5

theorem todd8_no1_5_7_convergent_certified :
    ∀ n : Nat, 1 ≤ n →
      (∀ k : Nat, (9 ≤ iterT k n → iterT k n % 8 ≠ 1) ∧
                  (13 ≤ iterT k n → iterT k n % 8 ≠ 5) ∧
                  (15 ≤ iterT k n → iterT k n % 8 ≠ 7)) →
      ∃ k : Nat, iterT k n = 1 := by
  intro n hn hav
  exact todd8_no1_7_convergent_certified n hn (fun k => ⟨(hav k).1, (hav k).2.2⟩)

/-! ## 2. Phase 1 Newly Proved & Upgraded Ladder Rungs (`C6_L0..L2`, `C7_L0..L1b`) -/

/-! ### `C6_L0_S_without_0_2` -/

def s14_C6_L0_S_without_0_2_rules : SRS Sym := [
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

def s14_C6_L0_S_without_0_2_rel_top_B_over_DA_rules : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

def s14_C6_L0_S_without_0_2_rel_top_B_over_DA_weak : SRS Sym := [
    { lhs := [Sym.t, Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

private theorem s14_C6_L0_S_without_0_2_rel_top_B_over_DA_rel_step {Sym : Type} {T S R W : SRS Sym}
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

def s14_C6_L0_S_without_0_2_rel_top_B_over_DA_cert_0 : ArcticRuleCert (Sym) where
  dim := 3
  interp :=
    fun
      | Sym.f => ([[(some 0), (some 0), none], [none, (some 0), none], [none, none, none]], [none, none, none])
      | Sym.t => ([[(some 0), none, none], [none, (some 0), none], [none, none, none]], [none, none, none])
      | Sym.d0 => ([[(some 1), (some 0), none], [(some 1), (some 1), none], [none, none, none]], [none, none, none])
      | Sym.d1 => ([[(some 0), (some 0), none], [(some 1), (some 1), none], [none, none, none]], [none, none, none])
      | Sym.d2 => ([[(some 0), (some 0), none], [(some 1), (some 1), none], [none, none, none]], [none, none, none])
      | Sym.lmark => ([[(some 0), none, none], [none, none, none], [none, none, none]], [none, none, none])
      | Sym.rmark => ([[(some 0), none, none], [none, none, none], [none, none, none]], [none, none, none])

def s14_C6_L0_S_without_0_2_rel_top_B_over_DA_T_0 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] }
  ]
def s14_C6_L0_S_without_0_2_rel_top_B_over_DA_R_1 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

theorem s14_C6_L0_S_without_0_2_rel_top_B_over_DA_step_0_rel : RelTopSN s14_C6_L0_S_without_0_2_rel_top_B_over_DA_T_0 (s14_C6_L0_S_without_0_2_rel_top_B_over_DA_R_1 ++ s14_C6_L0_S_without_0_2_rel_top_B_over_DA_weak) := by
  exact arctic_matrix_rel_top_sound s14_C6_L0_S_without_0_2_rel_top_B_over_DA_cert_0 allSyms s14_C6_L0_S_without_0_2_rel_top_B_over_DA_T_0 (s14_C6_L0_S_without_0_2_rel_top_B_over_DA_R_1 ++ s14_C6_L0_S_without_0_2_rel_top_B_over_DA_weak) allSyms_complete (by decide)

def s14_C6_L0_S_without_0_2_rel_top_B_over_DA_cert_1 : NatRuleCert (Sym) where
  dim := 2
  interp :=
    fun
      | Sym.f => ([[1, 0], [0, 0]], [0, 0])
      | Sym.t => ([[1, 0], [0, 0]], [0, 0])
      | Sym.d0 => ([[1, 0], [0, 0]], [1, 0])
      | Sym.d1 => ([[1, 0], [0, 0]], [1, 0])
      | Sym.d2 => ([[1, 0], [0, 0]], [1, 0])
      | Sym.lmark => ([[1, 0], [0, 0]], [0, 0])
      | Sym.rmark => ([[0, 0], [0, 0]], [0, 0])

def s14_C6_L0_S_without_0_2_rel_top_B_over_DA_T_1 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]
def s14_C6_L0_S_without_0_2_rel_top_B_over_DA_R_2 : SRS Sym := []

theorem s14_C6_L0_S_without_0_2_rel_top_B_over_DA_step_1_rel : RelTopSN s14_C6_L0_S_without_0_2_rel_top_B_over_DA_T_1 (s14_C6_L0_S_without_0_2_rel_top_B_over_DA_R_2 ++ s14_C6_L0_S_without_0_2_rel_top_B_over_DA_weak) := by
  exact natural_matrix_rel_top_sound s14_C6_L0_S_without_0_2_rel_top_B_over_DA_cert_1 allSyms s14_C6_L0_S_without_0_2_rel_top_B_over_DA_T_1 (s14_C6_L0_S_without_0_2_rel_top_B_over_DA_R_2 ++ s14_C6_L0_S_without_0_2_rel_top_B_over_DA_weak) allSyms_complete (by decide)

private theorem s14_C6_L0_S_without_0_2_rel_top_B_over_DA_reltop_step {Sym : Type} {T S R W : SRS Sym} (hT : RelTopSN T (S ++ W))
    (hcov : ∀ r ∈ R, r ∈ T ∨ r ∈ S) (hSW : RelTopSN S W) : RelTopSN R W := by
  intro f hstep hinfR
  have hnot : ∀ {a b}, TopStep R a b → ¬ TopStep T a b → TopStep S a b := by
    intro a b hab hnt
    cases hab with | mk q r hr => rcases hcov r hr with h1 | h2; exact False.elim (hnt (TopStep.mk q r h1)); exact TopStep.mk q r h2
  have hsplitR : ∀ {a b}, TopStep R a b → TopStep T a b ∨ Step (S ++ W) a b := by
    intro a b hab
    cases hab with | mk q r hr => rcases hcov r hr with h1 | h2; exact Or.inl (TopStep.mk q r h1); exact Or.inr (Step.mk [] q r (List.mem_append_left W h2))
  have hsplit : ∀ i, TopStep T (f i) (f (i + 1)) ∨ Step (S ++ W) (f i) (f (i + 1)) := fun i => by
    rcases hstep i with hR | hW
    · exact hsplitR hR
    · exact Or.inr (Step.mono (fun _ hr => List.mem_append_right S hr) hW)
  classical
  by_cases hinfT : ∀ k, ∃ i, k ≤ i ∧ TopStep T (f i) (f (i + 1))
  · exact hT f hsplit hinfT
  · have hfin : ∃ k, ∀ i, k ≤ i → ¬ TopStep T (f i) (f (i + 1)) := Classical.byContradiction fun hn => hinfT fun k => Classical.byContradiction fun h0 => hn ⟨k, fun i hki h1 => h0 ⟨i, hki, h1⟩⟩
    obtain ⟨k, hk⟩ := hfin
    refine hSW (fun j => f (k + j)) (fun j => ?_) (fun m => ?_)
    · rcases hstep (k + j) with hR | hW; exact Or.inl (hnot hR (hk (k + j) (Nat.le_add_right k j))); exact Or.inr hW
    · obtain ⟨i, hki, hiR⟩ := hinfR (k + m)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hki
      refine ⟨m + d, Nat.le_add_right m d, ?_⟩; simpa [hd, Nat.add_assoc] using hnot hiR (hk i (Nat.le_trans (Nat.le_add_right k m) hki))
private theorem s14_C6_L0_S_without_0_2_rel_top_B_over_DA_reltop_empty : RelTopSN s14_C6_L0_S_without_0_2_rel_top_B_over_DA_R_2 s14_C6_L0_S_without_0_2_rel_top_B_over_DA_weak := fun _ _ hinf => by
  have hno : ∀ {a b}, TopStep s14_C6_L0_S_without_0_2_rel_top_B_over_DA_R_2 a b → False := fun h => by cases h with | mk _ _ hr => simp [s14_C6_L0_S_without_0_2_rel_top_B_over_DA_R_2] at hr
  obtain ⟨_, _, hi⟩ := hinf 0; exact hno hi
theorem s14_C6_L0_S_without_0_2_rel_top_B_over_DA_relTopSN_stage_1 : RelTopSN s14_C6_L0_S_without_0_2_rel_top_B_over_DA_R_1 s14_C6_L0_S_without_0_2_rel_top_B_over_DA_weak := s14_C6_L0_S_without_0_2_rel_top_B_over_DA_reltop_step s14_C6_L0_S_without_0_2_rel_top_B_over_DA_step_1_rel (by decide) s14_C6_L0_S_without_0_2_rel_top_B_over_DA_reltop_empty
theorem s14_C6_L0_S_without_0_2_rel_top_B_over_DA_relTopSN : RelTopSN s14_C6_L0_S_without_0_2_rel_top_B_over_DA_rules s14_C6_L0_S_without_0_2_rel_top_B_over_DA_weak := s14_C6_L0_S_without_0_2_rel_top_B_over_DA_reltop_step s14_C6_L0_S_without_0_2_rel_top_B_over_DA_step_0_rel (by decide) s14_C6_L0_S_without_0_2_rel_top_B_over_DA_relTopSN_stage_1

def s14_C6_L0_S_without_0_2_aux_rules : SRS Sym := [
    { lhs := [Sym.t, Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

def s14_C6_L0_S_without_0_2_aux_cert_0 : NatRuleCert (Sym) where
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

def s14_C6_L0_S_without_0_2_aux_T_0 : SRS Sym := [
    { lhs := [Sym.t, Sym.f, Sym.rmark], rhs := [Sym.rmark] }
  ]
def s14_C6_L0_S_without_0_2_aux_R_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

theorem s14_C6_L0_S_without_0_2_aux_step_0_rel : RelSN s14_C6_L0_S_without_0_2_aux_T_0 s14_C6_L0_S_without_0_2_aux_R_1 := by
  exact natural_matrix_rel_sound s14_C6_L0_S_without_0_2_aux_cert_0 allSyms s14_C6_L0_S_without_0_2_aux_T_0 s14_C6_L0_S_without_0_2_aux_R_1 allSyms_complete (by decide)

def s14_C6_L0_S_without_0_2_aux_cert_1 : NatRuleCert (Sym) where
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

def s14_C6_L0_S_without_0_2_aux_T_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]
def s14_C6_L0_S_without_0_2_aux_R_2 : SRS Sym := []

theorem s14_C6_L0_S_without_0_2_aux_step_1_rel : RelSN s14_C6_L0_S_without_0_2_aux_T_1 s14_C6_L0_S_without_0_2_aux_R_2 := by
  exact natural_matrix_rel_sound s14_C6_L0_S_without_0_2_aux_cert_1 allSyms s14_C6_L0_S_without_0_2_aux_T_1 s14_C6_L0_S_without_0_2_aux_R_2 allSyms_complete (by decide)

private theorem s14_C6_L0_S_without_0_2_aux_empty_sn : SN s14_C6_L0_S_without_0_2_aux_R_2 := by
  intro s0 _ ⟨f, _, hf⟩
  have hno : ∀ a b, Step s14_C6_L0_S_without_0_2_aux_R_2 a b → False := fun _ _ ⟨_, _, _, hr⟩ => by simp [s14_C6_L0_S_without_0_2_aux_R_2] at hr
  exact hno _ _ (hf 0)

theorem s14_C6_L0_S_without_0_2_aux_sn_stage_1 : SN s14_C6_L0_S_without_0_2_aux_R_1 := by
  exact relSN_rule_removal s14_C6_L0_S_without_0_2_aux_step_1_rel (by decide) s14_C6_L0_S_without_0_2_aux_empty_sn

theorem s14_C6_L0_S_without_0_2_aux_sn : SN s14_C6_L0_S_without_0_2_aux_rules := by
  exact relSN_rule_removal s14_C6_L0_S_without_0_2_aux_step_0_rel (by decide) s14_C6_L0_S_without_0_2_aux_sn_stage_1

theorem s14_C6_L0_S_without_0_2_sn : SN s14_C6_L0_S_without_0_2_rules := by
  have htermR : TerminatesOn s14_C6_L0_S_without_0_2_rel_top_B_over_DA_weak (SingleLeftDelim .lmark) := terminatesOn_of_sn (sn_mono (by decide) s14_C6_L0_S_without_0_2_aux_sn)
  have hterm : TerminatesOn (s14_C6_L0_S_without_0_2_rel_top_B_over_DA_rules ++ s14_C6_L0_S_without_0_2_rel_top_B_over_DA_weak) (SingleLeftDelim .lmark) :=
    terminatesOn_left_delim_step s14_C6_L0_S_without_0_2_rel_top_B_over_DA_rules s14_C6_L0_S_without_0_2_rel_top_B_over_DA_weak s14_C6_L0_S_without_0_2_rel_top_B_over_DA_rules s14_C6_L0_S_without_0_2_rel_top_B_over_DA_weak
      (by decide) (fun _ h => h) (fun _ h => Or.inr h) s14_C6_L0_S_without_0_2_rel_top_B_over_DA_relTopSN htermR
  have hfull := sn_of_left_delim_check (delim := Sym.lmark) s14_C6_L0_S_without_0_2_rel_top_B_over_DA_rules s14_C6_L0_S_without_0_2_rel_top_B_over_DA_weak
    (by decide) hterm (sn_mono (by decide) s14_C6_L0_S_without_0_2_aux_sn)
  exact sn_mono (by decide) hfull

def s14_C6_L0_S_without_0_2_Avoids (n : Nat) : Prop :=
  ∀ k : Nat,
    (iterSyr k n ∉ ([7, 9, 11, 15, 17, 19, 23, 25, 27, 31, 33, 35, 39, 41, 43, 47, 49, 51, 55, 57, 59, 63] : List Nat)) ∧
    (64 ≤ iterSyr k n → (iterSyr k n) % 32 ∉ ([1, 3, 7, 9, 11, 15, 17, 19, 23, 25, 27, 31] : List Nat))

private theorem s14_C6_L0_S_without_0_2_exists_step {s : List Sym}
    (hc : Canonical s) (hgt : ValS s ≠ 3 ∧ ValS s ≠ 5)
    (hno_small : ValS s ∉ ([7, 9, 11, 15, 17, 19, 23, 25, 27, 31, 33, 35, 39, 41, 43, 47, 49, 51, 55, 57, 59, 63] : List Nat))
    (hno_mod : 64 ≤ ValS s → ValS s % 32 ∉ ([1, 3, 7, 9, 11, 15, 17, 19, 23, 25, 27, 31] : List Nat)) :
    ∃ s'', StepsPlus s14_C6_L0_S_without_0_2_rules s s'' ∧ Canonical s'' ∧ ValS s'' = SyrStep (ValS s) := by
  have hX_sub : ∀ r ∈ X_rules, r ∈ s14_C6_L0_S_without_0_2_rules := by
    intro r hr
    simp only [X_rules, A_rules, B_rules, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;> decide
  obtain ⟨s', hX, hnf⟩ := s14_exists_x_nf (s := s)
  have hc' : Canonical s' := canonical_steps_X hc hX
  have hv' : ValS s' = ValS s := by rw [valS_eq_two_mul_val_add_one hc', valS_eq_two_mul_val_add_one hc, s14_val_steps_X hX]
  have hc'_keep := hc'
  rcases hc'_keep with ⟨mid', hmid', hs'_can⟩
  have hbin : ∀ x ∈ mid', x = .f ∨ x = .t := s14_no_ternary_of_x_nf hmid' (hs'_can ▸ hnf)
  by_cases hlen : 2 ≤ mid'.length
  · obtain ⟨pre, suf, hsuf_len, hmid_eq⟩ := s14_snoc_k 2 hlen
    cases suf with
    | nil => simp at hsuf_len
    | cons b0 sr0 =>
    cases sr0 with
    | nil => simp at hsuf_len
    | cons b1 sr1 =>
    cases sr1 with
    | cons _ _ => simp at hsuf_len
    | nil =>
    have hpre_nodelim : ∀ x ∈ pre, x ≠ .lmark ∧ x ≠ .rmark := fun x hx => hmid' x (by rw [hmid_eq]; simp [hx])
    have h_b0 : b0 = .f ∨ b0 = .t := hbin b0 (by rw [hmid_eq]; simp)
    have h_b1 : b1 = .f ∨ b1 = .t := hbin b1 (by rw [hmid_eq]; simp)
    let u := evalFrom (.lmark :: pre) 1
    have hu_pos : 1 ≤ u := by simp only [u, evalFrom_cons, evalSym]; exact evalFrom_ge_one hpre_nodelim (by decide)
    have hs'_form : s' = (.lmark :: pre) ++ [b0, b1, .rmark] := by rw [hs'_can, hmid_eq]; simp [List.append_assoc]
    rcases h_b0 with rfl | rfl <;> rcases h_b1 with rfl | rfl
    · exfalso; have hv_m : ValS s' = 8 * u + 1 := by rw [valS_eq_two_mul_val_add_one hc', hs'_form]; simp [Val, evalFrom_append, evalFrom, evalSym, u]; omega
      by_cases hlt64 : ValS s < 64
      · have hmem_c : ValS s ∈ ([9, 17, 25, 33, 41, 49, 57] : List Nat) := by simp; omega
        have hsub_c : ∀ x ∈ ([9, 17, 25, 33, 41, 49, 57] : List Nat), x ∈ ([7, 9, 11, 15, 17, 19, 23, 25, 27, 31, 33, 35, 39, 41, 43, 47, 49, 51, 55, 57, 59, 63] : List Nat) := by decide
        exact hno_small (hsub_c (ValS s) hmem_c)
      · have hge64 : 64 ≤ ValS s := by omega
        have hmod32 : ValS s % 32 = 1 ∨ ValS s % 32 = 9 ∨ ValS s % 32 = 17 ∨ ValS s % 32 = 25 := by rw [← hv', hv_m]; omega
        rcases hmod32 with hm0 | hm1 | hm2 | hm3
        · exact hno_mod hge64 (by rw [hm0]; decide)
        · exact hno_mod hge64 (by rw [hm1]; decide)
        · exact hno_mod hge64 (by rw [hm2]; decide)
        · exact hno_mod hge64 (by rw [hm3]; decide)
    · exfalso; have hv_m : ValS s' = 8 * u + 3 := by rw [valS_eq_two_mul_val_add_one hc', hs'_form]; simp [Val, evalFrom_append, evalFrom, evalSym, u]; omega
      by_cases hlt64 : ValS s < 64
      · have hmem_c : ValS s ∈ ([11, 19, 27, 35, 43, 51, 59] : List Nat) := by simp; omega
        have hsub_c : ∀ x ∈ ([11, 19, 27, 35, 43, 51, 59] : List Nat), x ∈ ([7, 9, 11, 15, 17, 19, 23, 25, 27, 31, 33, 35, 39, 41, 43, 47, 49, 51, 55, 57, 59, 63] : List Nat) := by decide
        exact hno_small (hsub_c (ValS s) hmem_c)
      · have hge64 : 64 ≤ ValS s := by omega
        have hmod32 : ValS s % 32 = 3 ∨ ValS s % 32 = 11 ∨ ValS s % 32 = 19 ∨ ValS s % 32 = 27 := by rw [← hv', hv_m]; omega
        rcases hmod32 with hm0 | hm1 | hm2 | hm3
        · exact hno_mod hge64 (by rw [hm0]; decide)
        · exact hno_mod hge64 (by rw [hm1]; decide)
        · exact hno_mod hge64 (by rw [hm2]; decide)
        · exact hno_mod hge64 (by rw [hm3]; decide)
    · let s'' := ((.lmark :: pre) ++ [Sym.rmark])
      have hstep : Step s14_C6_L0_S_without_0_2_rules s' s'' := by
        rw [hs'_form]
        simpa [s'', List.append_assoc] using Step.mk (R := s14_C6_L0_S_without_0_2_rules) (.lmark :: pre) [] { lhs := [Sym.t, Sym.f, Sym.rmark], rhs := [Sym.rmark] } (by decide)
      have hc'' : Canonical s'' := ⟨pre ++ ([] ++ []), fun x hx => by
        simp only [List.mem_append, List.nil_append, List.not_mem_nil, or_false] at hx
        exact hpre_nodelim x hx
        , by simp [s'', List.append_assoc]⟩
      have hv'' : ValS s'' = SyrStep (ValS s) := by
        have h1 : ValS s' = 8 * u + 5 := by rw [valS_eq_two_mul_val_add_one hc', hs'_form]; simp [Val, evalFrom_append, evalFrom, evalSym, u]; omega
        have h2 : ValS s'' = 2 * u + 1 := by rw [valS_eq_two_mul_val_add_one hc'']; simp [s'', Val, evalFrom_append, evalFrom, evalSym, u]; try omega
        rw [← hv', h1, h2]; unfold SyrStep; simp [show (8 * u + 5) % 8 ≠ 1 by omega, show (8 * u + 5) % 8 = 5 by omega, u]; try omega
      exact ⟨s'', (Steps.mono hX_sub hX).tail_to_stepsPlus hstep, hc'', hv''⟩
    · exfalso; have hv_m : ValS s' = 8 * u + 7 := by rw [valS_eq_two_mul_val_add_one hc', hs'_form]; simp [Val, evalFrom_append, evalFrom, evalSym, u]; omega
      by_cases hlt64 : ValS s < 64
      · have hmem_c : ValS s ∈ ([15, 23, 31, 39, 47, 55, 63] : List Nat) := by simp; omega
        have hsub_c : ∀ x ∈ ([15, 23, 31, 39, 47, 55, 63] : List Nat), x ∈ ([7, 9, 11, 15, 17, 19, 23, 25, 27, 31, 33, 35, 39, 41, 43, 47, 49, 51, 55, 57, 59, 63] : List Nat) := by decide
        exact hno_small (hsub_c (ValS s) hmem_c)
      · have hge64 : 64 ≤ ValS s := by omega
        have hmod32 : ValS s % 32 = 7 ∨ ValS s % 32 = 15 ∨ ValS s % 32 = 23 ∨ ValS s % 32 = 31 := by rw [← hv', hv_m]; omega
        rcases hmod32 with hm0 | hm1 | hm2 | hm3
        · exact hno_mod hge64 (by rw [hm0]; decide)
        · exact hno_mod hge64 (by rw [hm1]; decide)
        · exact hno_mod hge64 (by rw [hm2]; decide)
        · exact hno_mod hge64 (by rw [hm3]; decide)
  · have hlt : mid'.length < 2 := Nat.lt_of_not_le hlen
    by_cases hlen_eq : mid'.length = 0
    · have hnil : mid' = [] := List.eq_nil_of_length_eq_zero hlen_eq
      rw [hnil] at hs'_can
      have hv3 : ValS s' = 3 := by rw [hs'_can]; decide
      rw [hv'] at hv3; omega
    · have hlen_eq : mid'.length = 1 := by omega
      cases mid' with
      | nil => simp at hlen_eq
      | cons b0 r0 =>
      cases r0 with
      | cons _ _ => simp at hlen_eq
      | nil =>
      have h_b0 : b0 = .f ∨ b0 = .t := hbin b0 (by simp)
      rcases h_b0 with rfl | rfl
      · exfalso; have hvm : ValS s' = 5 := by rw [hs'_can]; decide
        rw [hv'] at hvm; omega
      · exfalso; have hvm : ValS s' = 7 := by rw [hs'_can]; decide
        exact hno_small (by rw [← hv', hvm]; decide)

theorem s14_C6_L0_S_without_0_2_convergent_certified (n : Nat) (hn : 3 ≤ n) (hodd : n % 2 = 1) (havoid : s14_C6_L0_S_without_0_2_Avoids n) :
    (∃ k : Nat, iterSyr k n = 3 ∨ iterSyr k n = 5) ∧ (∃ k : Nat, iterT k n = 1) := by
  have hwf := (terminatesOn_iff_wf s14_C6_L0_S_without_0_2_rules Canonical).mp (terminatesOn_of_sn s14_C6_L0_S_without_0_2_sn)
  obtain ⟨hc0, hv0⟩ := valS_toCanonicalS hn hodd
  have hacc0 : Acc (s14_StepsPlusFrom s14_C6_L0_S_without_0_2_rules (toCanonicalS n)) (toCanonicalS n) := s14_acc_stepsPlusFrom hc0 (hwf.apply (toCanonicalS n))
  have hrec : ∀ s, Acc (s14_StepsPlusFrom s14_C6_L0_S_without_0_2_rules (toCanonicalS n)) s →
      Canonical s → Steps s14_C6_L0_S_without_0_2_rules (toCanonicalS n) s → s14_C6_L0_S_without_0_2_Avoids (ValS s) →
      ∃ k : Nat, iterSyr k (ValS s) = 3 ∨ iterSyr k (ValS s) = 5 := by
    intro s hacc
    induction hacc with
    | intro s _ ih =>
      intro hc hs hav
      by_cases hv3 : ValS s = 3; · exact ⟨0, Or.inl hv3⟩
      by_cases hv5 : ValS s = 5; · exact ⟨0, Or.inr hv5⟩
      have hno_s := (hav 0).1; have hno_m := (hav 0).2
      simp only [iterSyr] at hno_s hno_m
      obtain ⟨s'', hplus, hc'', hv''⟩ := s14_C6_L0_S_without_0_2_exists_step hc ⟨hv3, hv5⟩ hno_s hno_m
      have hspf := s14_stepsPlusFrom_of_stepsPlus hs hplus
      have hav' : s14_C6_L0_S_without_0_2_Avoids (ValS s'') := fun k => by rw [hv'']; simpa [iterSyr] using hav (k + 1)
      obtain ⟨k', hk'⟩ := ih s'' hspf hc'' (s14_steps_of_stepsPlusFrom hspf) hav'
      exact ⟨k' + 1, by simp [iterSyr, ← hv'', hk']⟩
  have h35 := hrec (toCanonicalS n) hacc0 hc0 (Steps.refl _) (by rwa [hv0])
  rw [hv0] at h35
  obtain ⟨k, hk⟩ := h35
  exact ⟨⟨k, hk⟩, s14_iterT_one_of_iterSyr_35 hn hodd hk⟩

/-! ### `C6_L1_S_without_0_and_7m8` -/

def s14_C6_L1_S_without_0_and_7m8_rules : SRS Sym := [
    { lhs := [Sym.t, Sym.f, Sym.rmark], rhs := [Sym.rmark] },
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

def s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_rules : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

def s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_weak : SRS Sym := [
    { lhs := [Sym.t, Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.f, Sym.t, Sym.rmark], rhs := [Sym.d1, Sym.f, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

private theorem s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_rel_step {Sym : Type} {T S R W : SRS Sym}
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

def s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_cert_0 : ArcticRuleCert (Sym) where
  dim := 3
  interp :=
    fun
      | Sym.f => ([[none, none, none], [none, (some 1), none], [none, (some 0), none]], [(some 0), none, none])
      | Sym.t => ([[none, none, none], [none, (some 1), (some 1)], [none, (some 1), none]], [(some 0), none, none])
      | Sym.d0 => ([[none, none, none], [none, (some 3), (some 3)], [none, (some 1), none]], [(some 0), (some 0), none])
      | Sym.d1 => ([[none, none, none], [none, (some 3), (some 3)], [none, (some 2), none]], [(some 0), (some 0), (some 1)])
      | Sym.d2 => ([[none, none, none], [none, (some 3), (some 3)], [none, (some 1), (some 1)]], [(some 0), (some 1), none])
      | Sym.lmark => ([[none, none, (some 0)], [none, none, none], [none, none, none]], [(some 0), none, none])
      | Sym.rmark => ([[none, none, none], [none, none, none], [none, none, none]], [(some 0), (some 0), (some 2)])

def s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_T_0 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] }
  ]
def s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_R_1 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

theorem s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_step_0_rel : RelTopSN s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_T_0 (s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_R_1 ++ s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_weak) := by
  exact arctic_matrix_rel_top_sound s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_cert_0 allSyms s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_T_0 (s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_R_1 ++ s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_weak) allSyms_complete (by decide)

def s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_cert_1 : NatRuleCert (Sym) where
  dim := 2
  interp :=
    fun
      | Sym.f => ([[0, 1], [0, 1]], [1, 1])
      | Sym.t => ([[1, 0], [1, 0]], [1, 1])
      | Sym.d0 => ([[1, 0], [0, 1]], [2, 2])
      | Sym.d1 => ([[0, 1], [1, 0]], [2, 2])
      | Sym.d2 => ([[1, 0], [0, 1]], [2, 2])
      | Sym.lmark => ([[1, 0], [0, 0]], [0, 0])
      | Sym.rmark => ([[0, 0], [0, 0]], [1, 0])

def s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_T_1 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] }
  ]
def s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_R_2 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

theorem s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_step_1_rel : RelTopSN s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_T_1 (s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_R_2 ++ s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_weak) := by
  exact natural_matrix_rel_top_sound s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_cert_1 allSyms s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_T_1 (s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_R_2 ++ s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_weak) allSyms_complete (by decide)

def s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_cert_2 : NatRuleCert (Sym) where
  dim := 2
  interp :=
    fun
      | Sym.f => ([[0, 0], [0, 0]], [0, 0])
      | Sym.t => ([[0, 0], [0, 0]], [1, 0])
      | Sym.d0 => ([[0, 0], [0, 0]], [0, 0])
      | Sym.d1 => ([[0, 0], [0, 0]], [0, 0])
      | Sym.d2 => ([[0, 0], [0, 0]], [1, 0])
      | Sym.lmark => ([[1, 0], [0, 0]], [0, 0])
      | Sym.rmark => ([[0, 0], [0, 0]], [0, 0])

def s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_T_2 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]
def s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_R_3 : SRS Sym := []

theorem s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_step_2_rel : RelTopSN s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_T_2 (s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_R_3 ++ s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_weak) := by
  exact natural_matrix_rel_top_sound s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_cert_2 allSyms s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_T_2 (s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_R_3 ++ s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_weak) allSyms_complete (by decide)

private theorem s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_reltop_step {Sym : Type} {T S R W : SRS Sym} (hT : RelTopSN T (S ++ W))
    (hcov : ∀ r ∈ R, r ∈ T ∨ r ∈ S) (hSW : RelTopSN S W) : RelTopSN R W := by
  intro f hstep hinfR
  have hnot : ∀ {a b}, TopStep R a b → ¬ TopStep T a b → TopStep S a b := by
    intro a b hab hnt
    cases hab with | mk q r hr => rcases hcov r hr with h1 | h2; exact False.elim (hnt (TopStep.mk q r h1)); exact TopStep.mk q r h2
  have hsplitR : ∀ {a b}, TopStep R a b → TopStep T a b ∨ Step (S ++ W) a b := by
    intro a b hab
    cases hab with | mk q r hr => rcases hcov r hr with h1 | h2; exact Or.inl (TopStep.mk q r h1); exact Or.inr (Step.mk [] q r (List.mem_append_left W h2))
  have hsplit : ∀ i, TopStep T (f i) (f (i + 1)) ∨ Step (S ++ W) (f i) (f (i + 1)) := fun i => by
    rcases hstep i with hR | hW
    · exact hsplitR hR
    · exact Or.inr (Step.mono (fun _ hr => List.mem_append_right S hr) hW)
  classical
  by_cases hinfT : ∀ k, ∃ i, k ≤ i ∧ TopStep T (f i) (f (i + 1))
  · exact hT f hsplit hinfT
  · have hfin : ∃ k, ∀ i, k ≤ i → ¬ TopStep T (f i) (f (i + 1)) := Classical.byContradiction fun hn => hinfT fun k => Classical.byContradiction fun h0 => hn ⟨k, fun i hki h1 => h0 ⟨i, hki, h1⟩⟩
    obtain ⟨k, hk⟩ := hfin
    refine hSW (fun j => f (k + j)) (fun j => ?_) (fun m => ?_)
    · rcases hstep (k + j) with hR | hW; exact Or.inl (hnot hR (hk (k + j) (Nat.le_add_right k j))); exact Or.inr hW
    · obtain ⟨i, hki, hiR⟩ := hinfR (k + m)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hki
      refine ⟨m + d, Nat.le_add_right m d, ?_⟩; simpa [hd, Nat.add_assoc] using hnot hiR (hk i (Nat.le_trans (Nat.le_add_right k m) hki))
private theorem s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_reltop_empty : RelTopSN s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_R_3 s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_weak := fun _ _ hinf => by
  have hno : ∀ {a b}, TopStep s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_R_3 a b → False := fun h => by cases h with | mk _ _ hr => simp [s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_R_3] at hr
  obtain ⟨_, _, hi⟩ := hinf 0; exact hno hi
theorem s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_relTopSN_stage_2 : RelTopSN s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_R_2 s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_weak := s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_reltop_step s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_step_2_rel (by decide) s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_reltop_empty
theorem s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_relTopSN_stage_1 : RelTopSN s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_R_1 s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_weak := s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_reltop_step s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_step_1_rel (by decide) s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_relTopSN_stage_2
theorem s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_relTopSN : RelTopSN s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_rules s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_weak := s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_reltop_step s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_step_0_rel (by decide) s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_relTopSN_stage_1

def s14_C6_L1_S_without_0_and_7m8_aux_rules : SRS Sym := [
    { lhs := [Sym.t, Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.f, Sym.t, Sym.rmark], rhs := [Sym.d1, Sym.f, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

def s14_C6_L1_S_without_0_and_7m8_aux_cert_0 : NatRuleCert (Sym) where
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

def s14_C6_L1_S_without_0_and_7m8_aux_T_0 : SRS Sym := [
    { lhs := [Sym.t, Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.f, Sym.t, Sym.rmark], rhs := [Sym.d1, Sym.f, Sym.rmark] }
  ]
def s14_C6_L1_S_without_0_and_7m8_aux_R_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

theorem s14_C6_L1_S_without_0_and_7m8_aux_step_0_rel : RelSN s14_C6_L1_S_without_0_and_7m8_aux_T_0 s14_C6_L1_S_without_0_and_7m8_aux_R_1 := by
  exact natural_matrix_rel_sound s14_C6_L1_S_without_0_and_7m8_aux_cert_0 allSyms s14_C6_L1_S_without_0_and_7m8_aux_T_0 s14_C6_L1_S_without_0_and_7m8_aux_R_1 allSyms_complete (by decide)

def s14_C6_L1_S_without_0_and_7m8_aux_cert_1 : NatRuleCert (Sym) where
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

def s14_C6_L1_S_without_0_and_7m8_aux_T_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]
def s14_C6_L1_S_without_0_and_7m8_aux_R_2 : SRS Sym := []

theorem s14_C6_L1_S_without_0_and_7m8_aux_step_1_rel : RelSN s14_C6_L1_S_without_0_and_7m8_aux_T_1 s14_C6_L1_S_without_0_and_7m8_aux_R_2 := by
  exact natural_matrix_rel_sound s14_C6_L1_S_without_0_and_7m8_aux_cert_1 allSyms s14_C6_L1_S_without_0_and_7m8_aux_T_1 s14_C6_L1_S_without_0_and_7m8_aux_R_2 allSyms_complete (by decide)

private theorem s14_C6_L1_S_without_0_and_7m8_aux_empty_sn : SN s14_C6_L1_S_without_0_and_7m8_aux_R_2 := by
  intro s0 _ ⟨f, _, hf⟩
  have hno : ∀ a b, Step s14_C6_L1_S_without_0_and_7m8_aux_R_2 a b → False := fun _ _ ⟨_, _, _, hr⟩ => by simp [s14_C6_L1_S_without_0_and_7m8_aux_R_2] at hr
  exact hno _ _ (hf 0)

theorem s14_C6_L1_S_without_0_and_7m8_aux_sn_stage_1 : SN s14_C6_L1_S_without_0_and_7m8_aux_R_1 := by
  exact relSN_rule_removal s14_C6_L1_S_without_0_and_7m8_aux_step_1_rel (by decide) s14_C6_L1_S_without_0_and_7m8_aux_empty_sn

theorem s14_C6_L1_S_without_0_and_7m8_aux_sn : SN s14_C6_L1_S_without_0_and_7m8_aux_rules := by
  exact relSN_rule_removal s14_C6_L1_S_without_0_and_7m8_aux_step_0_rel (by decide) s14_C6_L1_S_without_0_and_7m8_aux_sn_stage_1

theorem s14_C6_L1_S_without_0_and_7m8_sn : SN s14_C6_L1_S_without_0_and_7m8_rules := by
  have htermR : TerminatesOn s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_weak (SingleLeftDelim .lmark) := terminatesOn_of_sn (sn_mono (by decide) s14_C6_L1_S_without_0_and_7m8_aux_sn)
  have hterm : TerminatesOn (s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_rules ++ s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_weak) (SingleLeftDelim .lmark) :=
    terminatesOn_left_delim_step s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_rules s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_weak s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_rules s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_weak
      (by decide) (fun _ h => h) (fun _ h => Or.inr h) s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_relTopSN htermR
  have hfull := sn_of_left_delim_check (delim := Sym.lmark) s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_rules s14_C6_L1_S_without_0_and_7m8_rel_top_B_over_DA_weak
    (by decide) hterm (sn_mono (by decide) s14_C6_L1_S_without_0_and_7m8_aux_sn)
  exact sn_mono (by decide) hfull

def s14_C6_L1_S_without_0_and_7m8_Avoids (n : Nat) : Prop :=
  ∀ k : Nat,
    (iterSyr k n ∉ ([7, 9, 15, 17, 23, 25, 31, 33, 39, 41, 47, 49, 55, 57, 63] : List Nat)) ∧
    (64 ≤ iterSyr k n → (iterSyr k n) % 32 ∉ ([1, 7, 9, 15, 17, 23, 25, 31] : List Nat))

private theorem s14_C6_L1_S_without_0_and_7m8_exists_step {s : List Sym}
    (hc : Canonical s) (hgt : ValS s ≠ 3 ∧ ValS s ≠ 5)
    (hno_small : ValS s ∉ ([7, 9, 15, 17, 23, 25, 31, 33, 39, 41, 47, 49, 55, 57, 63] : List Nat))
    (hno_mod : 64 ≤ ValS s → ValS s % 32 ∉ ([1, 7, 9, 15, 17, 23, 25, 31] : List Nat)) :
    ∃ s'', StepsPlus s14_C6_L1_S_without_0_and_7m8_rules s s'' ∧ Canonical s'' ∧ ValS s'' = SyrStep (ValS s) := by
  have hX_sub : ∀ r ∈ X_rules, r ∈ s14_C6_L1_S_without_0_and_7m8_rules := by
    intro r hr
    simp only [X_rules, A_rules, B_rules, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;> decide
  obtain ⟨s', hX, hnf⟩ := s14_exists_x_nf (s := s)
  have hc' : Canonical s' := canonical_steps_X hc hX
  have hv' : ValS s' = ValS s := by rw [valS_eq_two_mul_val_add_one hc', valS_eq_two_mul_val_add_one hc, s14_val_steps_X hX]
  have hc'_keep := hc'
  rcases hc'_keep with ⟨mid', hmid', hs'_can⟩
  have hbin : ∀ x ∈ mid', x = .f ∨ x = .t := s14_no_ternary_of_x_nf hmid' (hs'_can ▸ hnf)
  by_cases hlen : 2 ≤ mid'.length
  · obtain ⟨pre, suf, hsuf_len, hmid_eq⟩ := s14_snoc_k 2 hlen
    cases suf with
    | nil => simp at hsuf_len
    | cons b0 sr0 =>
    cases sr0 with
    | nil => simp at hsuf_len
    | cons b1 sr1 =>
    cases sr1 with
    | cons _ _ => simp at hsuf_len
    | nil =>
    have hpre_nodelim : ∀ x ∈ pre, x ≠ .lmark ∧ x ≠ .rmark := fun x hx => hmid' x (by rw [hmid_eq]; simp [hx])
    have h_b0 : b0 = .f ∨ b0 = .t := hbin b0 (by rw [hmid_eq]; simp)
    have h_b1 : b1 = .f ∨ b1 = .t := hbin b1 (by rw [hmid_eq]; simp)
    let u := evalFrom (.lmark :: pre) 1
    have hu_pos : 1 ≤ u := by simp only [u, evalFrom_cons, evalSym]; exact evalFrom_ge_one hpre_nodelim (by decide)
    have hs'_form : s' = (.lmark :: pre) ++ [b0, b1, .rmark] := by rw [hs'_can, hmid_eq]; simp [List.append_assoc]
    rcases h_b0 with rfl | rfl <;> rcases h_b1 with rfl | rfl
    · exfalso; have hv_m : ValS s' = 8 * u + 1 := by rw [valS_eq_two_mul_val_add_one hc', hs'_form]; simp [Val, evalFrom_append, evalFrom, evalSym, u]; omega
      by_cases hlt64 : ValS s < 64
      · have hmem_c : ValS s ∈ ([9, 17, 25, 33, 41, 49, 57] : List Nat) := by simp; omega
        have hsub_c : ∀ x ∈ ([9, 17, 25, 33, 41, 49, 57] : List Nat), x ∈ ([7, 9, 15, 17, 23, 25, 31, 33, 39, 41, 47, 49, 55, 57, 63] : List Nat) := by decide
        exact hno_small (hsub_c (ValS s) hmem_c)
      · have hge64 : 64 ≤ ValS s := by omega
        have hmod32 : ValS s % 32 = 1 ∨ ValS s % 32 = 9 ∨ ValS s % 32 = 17 ∨ ValS s % 32 = 25 := by rw [← hv', hv_m]; omega
        rcases hmod32 with hm0 | hm1 | hm2 | hm3
        · exact hno_mod hge64 (by rw [hm0]; decide)
        · exact hno_mod hge64 (by rw [hm1]; decide)
        · exact hno_mod hge64 (by rw [hm2]; decide)
        · exact hno_mod hge64 (by rw [hm3]; decide)
    · let s'' := ((.lmark :: pre) ++ [Sym.d1, Sym.f, Sym.rmark])
      have hstep : Step s14_C6_L1_S_without_0_and_7m8_rules s' s'' := by
        rw [hs'_form]
        simpa [s'', List.append_assoc] using Step.mk (R := s14_C6_L1_S_without_0_and_7m8_rules) (.lmark :: pre) [] { lhs := [Sym.f, Sym.t, Sym.rmark], rhs := [Sym.d1, Sym.f, Sym.rmark] } (by decide)
      have hc'' : Canonical s'' := ⟨pre ++ ([] ++ [Sym.d1, Sym.f]), fun x hx => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, List.nil_append, or_false] at hx
        rcases hx with hp | hr
        · exact hpre_nodelim x hp
        · rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩, by simp [s'', List.append_assoc]⟩
      have hv'' : ValS s'' = SyrStep (ValS s) := by
        have h1 : ValS s' = 8 * u + 3 := by rw [valS_eq_two_mul_val_add_one hc', hs'_form]; simp [Val, evalFrom_append, evalFrom, evalSym, u]; omega
        have h2 : ValS s'' = 12 * u + 5 := by rw [valS_eq_two_mul_val_add_one hc'']; simp [s'', Val, evalFrom_append, evalFrom, evalSym, u]; try omega
        rw [← hv', h1, h2]; unfold SyrStep; simp [show (8 * u + 3) % 8 ≠ 1 by omega, show (8 * u + 3) % 8 ≠ 5 by omega, show (8 * u + 3) % 4 = 3 by omega, u]; try omega
      exact ⟨s'', (Steps.mono hX_sub hX).tail_to_stepsPlus hstep, hc'', hv''⟩
    · let s'' := ((.lmark :: pre) ++ [Sym.rmark])
      have hstep : Step s14_C6_L1_S_without_0_and_7m8_rules s' s'' := by
        rw [hs'_form]
        simpa [s'', List.append_assoc] using Step.mk (R := s14_C6_L1_S_without_0_and_7m8_rules) (.lmark :: pre) [] { lhs := [Sym.t, Sym.f, Sym.rmark], rhs := [Sym.rmark] } (by decide)
      have hc'' : Canonical s'' := ⟨pre ++ ([] ++ []), fun x hx => by
        simp only [List.mem_append, List.nil_append, List.not_mem_nil, or_false] at hx
        exact hpre_nodelim x hx
        , by simp [s'', List.append_assoc]⟩
      have hv'' : ValS s'' = SyrStep (ValS s) := by
        have h1 : ValS s' = 8 * u + 5 := by rw [valS_eq_two_mul_val_add_one hc', hs'_form]; simp [Val, evalFrom_append, evalFrom, evalSym, u]; omega
        have h2 : ValS s'' = 2 * u + 1 := by rw [valS_eq_two_mul_val_add_one hc'']; simp [s'', Val, evalFrom_append, evalFrom, evalSym, u]; try omega
        rw [← hv', h1, h2]; unfold SyrStep; simp [show (8 * u + 5) % 8 ≠ 1 by omega, show (8 * u + 5) % 8 = 5 by omega, u]; try omega
      exact ⟨s'', (Steps.mono hX_sub hX).tail_to_stepsPlus hstep, hc'', hv''⟩
    · exfalso; have hv_m : ValS s' = 8 * u + 7 := by rw [valS_eq_two_mul_val_add_one hc', hs'_form]; simp [Val, evalFrom_append, evalFrom, evalSym, u]; omega
      by_cases hlt64 : ValS s < 64
      · have hmem_c : ValS s ∈ ([15, 23, 31, 39, 47, 55, 63] : List Nat) := by simp; omega
        have hsub_c : ∀ x ∈ ([15, 23, 31, 39, 47, 55, 63] : List Nat), x ∈ ([7, 9, 15, 17, 23, 25, 31, 33, 39, 41, 47, 49, 55, 57, 63] : List Nat) := by decide
        exact hno_small (hsub_c (ValS s) hmem_c)
      · have hge64 : 64 ≤ ValS s := by omega
        have hmod32 : ValS s % 32 = 7 ∨ ValS s % 32 = 15 ∨ ValS s % 32 = 23 ∨ ValS s % 32 = 31 := by rw [← hv', hv_m]; omega
        rcases hmod32 with hm0 | hm1 | hm2 | hm3
        · exact hno_mod hge64 (by rw [hm0]; decide)
        · exact hno_mod hge64 (by rw [hm1]; decide)
        · exact hno_mod hge64 (by rw [hm2]; decide)
        · exact hno_mod hge64 (by rw [hm3]; decide)
  · have hlt : mid'.length < 2 := Nat.lt_of_not_le hlen
    by_cases hlen_eq : mid'.length = 0
    · have hnil : mid' = [] := List.eq_nil_of_length_eq_zero hlen_eq
      rw [hnil] at hs'_can
      have hv3 : ValS s' = 3 := by rw [hs'_can]; decide
      rw [hv'] at hv3; omega
    · have hlen_eq : mid'.length = 1 := by omega
      cases mid' with
      | nil => simp at hlen_eq
      | cons b0 r0 =>
      cases r0 with
      | cons _ _ => simp at hlen_eq
      | nil =>
      have h_b0 : b0 = .f ∨ b0 = .t := hbin b0 (by simp)
      rcases h_b0 with rfl | rfl
      · exfalso; have hvm : ValS s' = 5 := by rw [hs'_can]; decide
        rw [hv'] at hvm; omega
      · exfalso; have hvm : ValS s' = 7 := by rw [hs'_can]; decide
        exact hno_small (by rw [← hv', hvm]; decide)

theorem s14_C6_L1_S_without_0_and_7m8_convergent_certified (n : Nat) (hn : 3 ≤ n) (hodd : n % 2 = 1) (havoid : s14_C6_L1_S_without_0_and_7m8_Avoids n) :
    (∃ k : Nat, iterSyr k n = 3 ∨ iterSyr k n = 5) ∧ (∃ k : Nat, iterT k n = 1) := by
  have hwf := (terminatesOn_iff_wf s14_C6_L1_S_without_0_and_7m8_rules Canonical).mp (terminatesOn_of_sn s14_C6_L1_S_without_0_and_7m8_sn)
  obtain ⟨hc0, hv0⟩ := valS_toCanonicalS hn hodd
  have hacc0 : Acc (s14_StepsPlusFrom s14_C6_L1_S_without_0_and_7m8_rules (toCanonicalS n)) (toCanonicalS n) := s14_acc_stepsPlusFrom hc0 (hwf.apply (toCanonicalS n))
  have hrec : ∀ s, Acc (s14_StepsPlusFrom s14_C6_L1_S_without_0_and_7m8_rules (toCanonicalS n)) s →
      Canonical s → Steps s14_C6_L1_S_without_0_and_7m8_rules (toCanonicalS n) s → s14_C6_L1_S_without_0_and_7m8_Avoids (ValS s) →
      ∃ k : Nat, iterSyr k (ValS s) = 3 ∨ iterSyr k (ValS s) = 5 := by
    intro s hacc
    induction hacc with
    | intro s _ ih =>
      intro hc hs hav
      by_cases hv3 : ValS s = 3; · exact ⟨0, Or.inl hv3⟩
      by_cases hv5 : ValS s = 5; · exact ⟨0, Or.inr hv5⟩
      have hno_s := (hav 0).1; have hno_m := (hav 0).2
      simp only [iterSyr] at hno_s hno_m
      obtain ⟨s'', hplus, hc'', hv''⟩ := s14_C6_L1_S_without_0_and_7m8_exists_step hc ⟨hv3, hv5⟩ hno_s hno_m
      have hspf := s14_stepsPlusFrom_of_stepsPlus hs hplus
      have hav' : s14_C6_L1_S_without_0_and_7m8_Avoids (ValS s'') := fun k => by rw [hv'']; simpa [iterSyr] using hav (k + 1)
      obtain ⟨k', hk'⟩ := ih s'' hspf hc'' (s14_steps_of_stepsPlusFrom hspf) hav'
      exact ⟨k' + 1, by simp [iterSyr, ← hv'', hk']⟩
  have h35 := hrec (toCanonicalS n) hacc0 hc0 (Steps.refl _) (by rwa [hv0])
  rw [hv0] at h35
  obtain ⟨k, hk⟩ := h35
  exact ⟨⟨k, hk⟩, s14_iterT_one_of_iterSyr_35 hn hodd hk⟩

/-! ### `C6_L2_S_without_0_and_15m16` -/

def s14_C6_L2_S_without_0_and_15m16_rules : SRS Sym := [
    { lhs := [Sym.t, Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.f, Sym.t, Sym.rmark], rhs := [Sym.d1, Sym.f, Sym.rmark] },
    { lhs := [Sym.f, Sym.t, Sym.t, Sym.rmark], rhs := [Sym.d1, Sym.f, Sym.t, Sym.rmark] },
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

def s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_rules : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

def s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_weak : SRS Sym := [
    { lhs := [Sym.t, Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.f, Sym.t, Sym.rmark], rhs := [Sym.d1, Sym.f, Sym.rmark] },
    { lhs := [Sym.f, Sym.t, Sym.t, Sym.rmark], rhs := [Sym.d1, Sym.f, Sym.t, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

private theorem s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_rel_step {Sym : Type} {T S R W : SRS Sym}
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

def s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_cert_0 : ArcticRuleCert (Sym) where
  dim := 3
  interp :=
    fun
      | Sym.f => ([[(some 0), (some 2), none], [none, (some 1), none], [none, none, none]], [none, none, none])
      | Sym.t => ([[(some 1), none, (some 2)], [(some 0), (some 0), none], [(some 0), none, none]], [none, none, none])
      | Sym.d0 => ([[(some 2), (some 2), (some 3)], [(some 1), (some 2), none], [none, none, none]], [none, (some 1), none])
      | Sym.d1 => ([[(some 1), (some 3), none], [(some 1), (some 2), (some 2)], [none, none, none]], [none, (some 0), none])
      | Sym.d2 => ([[(some 2), none, (some 3)], [(some 1), (some 2), none], [none, none, none]], [none, (some 0), none])
      | Sym.lmark => ([[none, (some 0), none], [none, none, none], [none, none, none]], [(some 0), none, none])
      | Sym.rmark => ([[none, none, none], [none, none, none], [none, none, none]], [(some 0), none, (some 0)])

def s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_T_0 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] }
  ]
def s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_R_1 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

theorem s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_step_0_rel : RelTopSN s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_T_0 (s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_R_1 ++ s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_weak) := by
  exact arctic_matrix_rel_top_sound s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_cert_0 allSyms s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_T_0 (s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_R_1 ++ s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_weak) allSyms_complete (by decide)

def s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_cert_1 : NatRuleCert (Sym) where
  dim := 2
  interp :=
    fun
      | Sym.f => ([[0, 0], [1, 0]], [0, 0])
      | Sym.t => ([[0, 0], [0, 0]], [1, 1])
      | Sym.d0 => ([[0, 0], [0, 0]], [0, 0])
      | Sym.d1 => ([[0, 0], [0, 0]], [0, 1])
      | Sym.d2 => ([[0, 0], [0, 0]], [1, 0])
      | Sym.lmark => ([[1, 1], [0, 0]], [0, 0])
      | Sym.rmark => ([[0, 0], [0, 0]], [0, 0])

def s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_T_1 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] }
  ]
def s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_R_2 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

theorem s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_step_1_rel : RelTopSN s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_T_1 (s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_R_2 ++ s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_weak) := by
  exact natural_matrix_rel_top_sound s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_cert_1 allSyms s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_T_1 (s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_R_2 ++ s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_weak) allSyms_complete (by decide)

def s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_cert_2 : NatRuleCert (Sym) where
  dim := 2
  interp :=
    fun
      | Sym.f => ([[0, 0], [0, 0]], [0, 0])
      | Sym.t => ([[0, 0], [0, 0]], [1, 0])
      | Sym.d0 => ([[0, 0], [0, 0]], [0, 0])
      | Sym.d1 => ([[0, 0], [0, 0]], [0, 0])
      | Sym.d2 => ([[0, 0], [0, 0]], [1, 0])
      | Sym.lmark => ([[1, 0], [0, 0]], [0, 0])
      | Sym.rmark => ([[0, 0], [0, 0]], [0, 0])

def s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_T_2 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]
def s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_R_3 : SRS Sym := []

theorem s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_step_2_rel : RelTopSN s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_T_2 (s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_R_3 ++ s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_weak) := by
  exact natural_matrix_rel_top_sound s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_cert_2 allSyms s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_T_2 (s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_R_3 ++ s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_weak) allSyms_complete (by decide)

private theorem s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_reltop_step {Sym : Type} {T S R W : SRS Sym} (hT : RelTopSN T (S ++ W))
    (hcov : ∀ r ∈ R, r ∈ T ∨ r ∈ S) (hSW : RelTopSN S W) : RelTopSN R W := by
  intro f hstep hinfR
  have hnot : ∀ {a b}, TopStep R a b → ¬ TopStep T a b → TopStep S a b := by
    intro a b hab hnt
    cases hab with | mk q r hr => rcases hcov r hr with h1 | h2; exact False.elim (hnt (TopStep.mk q r h1)); exact TopStep.mk q r h2
  have hsplitR : ∀ {a b}, TopStep R a b → TopStep T a b ∨ Step (S ++ W) a b := by
    intro a b hab
    cases hab with | mk q r hr => rcases hcov r hr with h1 | h2; exact Or.inl (TopStep.mk q r h1); exact Or.inr (Step.mk [] q r (List.mem_append_left W h2))
  have hsplit : ∀ i, TopStep T (f i) (f (i + 1)) ∨ Step (S ++ W) (f i) (f (i + 1)) := fun i => by
    rcases hstep i with hR | hW
    · exact hsplitR hR
    · exact Or.inr (Step.mono (fun _ hr => List.mem_append_right S hr) hW)
  classical
  by_cases hinfT : ∀ k, ∃ i, k ≤ i ∧ TopStep T (f i) (f (i + 1))
  · exact hT f hsplit hinfT
  · have hfin : ∃ k, ∀ i, k ≤ i → ¬ TopStep T (f i) (f (i + 1)) := Classical.byContradiction fun hn => hinfT fun k => Classical.byContradiction fun h0 => hn ⟨k, fun i hki h1 => h0 ⟨i, hki, h1⟩⟩
    obtain ⟨k, hk⟩ := hfin
    refine hSW (fun j => f (k + j)) (fun j => ?_) (fun m => ?_)
    · rcases hstep (k + j) with hR | hW; exact Or.inl (hnot hR (hk (k + j) (Nat.le_add_right k j))); exact Or.inr hW
    · obtain ⟨i, hki, hiR⟩ := hinfR (k + m)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hki
      refine ⟨m + d, Nat.le_add_right m d, ?_⟩; simpa [hd, Nat.add_assoc] using hnot hiR (hk i (Nat.le_trans (Nat.le_add_right k m) hki))
private theorem s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_reltop_empty : RelTopSN s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_R_3 s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_weak := fun _ _ hinf => by
  have hno : ∀ {a b}, TopStep s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_R_3 a b → False := fun h => by cases h with | mk _ _ hr => simp [s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_R_3] at hr
  obtain ⟨_, _, hi⟩ := hinf 0; exact hno hi
theorem s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_relTopSN_stage_2 : RelTopSN s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_R_2 s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_weak := s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_reltop_step s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_step_2_rel (by decide) s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_reltop_empty
theorem s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_relTopSN_stage_1 : RelTopSN s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_R_1 s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_weak := s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_reltop_step s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_step_1_rel (by decide) s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_relTopSN_stage_2
theorem s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_relTopSN : RelTopSN s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_rules s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_weak := s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_reltop_step s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_step_0_rel (by decide) s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_relTopSN_stage_1

def s14_C6_L2_S_without_0_and_15m16_aux_rules : SRS Sym := [
    { lhs := [Sym.t, Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.f, Sym.t, Sym.rmark], rhs := [Sym.d1, Sym.f, Sym.rmark] },
    { lhs := [Sym.f, Sym.t, Sym.t, Sym.rmark], rhs := [Sym.d1, Sym.f, Sym.t, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

def s14_C6_L2_S_without_0_and_15m16_aux_cert_0 : NatRuleCert (Sym) where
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

def s14_C6_L2_S_without_0_and_15m16_aux_T_0 : SRS Sym := [
    { lhs := [Sym.t, Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.f, Sym.t, Sym.rmark], rhs := [Sym.d1, Sym.f, Sym.rmark] },
    { lhs := [Sym.f, Sym.t, Sym.t, Sym.rmark], rhs := [Sym.d1, Sym.f, Sym.t, Sym.rmark] }
  ]
def s14_C6_L2_S_without_0_and_15m16_aux_R_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

theorem s14_C6_L2_S_without_0_and_15m16_aux_step_0_rel : RelSN s14_C6_L2_S_without_0_and_15m16_aux_T_0 s14_C6_L2_S_without_0_and_15m16_aux_R_1 := by
  exact natural_matrix_rel_sound s14_C6_L2_S_without_0_and_15m16_aux_cert_0 allSyms s14_C6_L2_S_without_0_and_15m16_aux_T_0 s14_C6_L2_S_without_0_and_15m16_aux_R_1 allSyms_complete (by decide)

def s14_C6_L2_S_without_0_and_15m16_aux_cert_1 : NatRuleCert (Sym) where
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

def s14_C6_L2_S_without_0_and_15m16_aux_T_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]
def s14_C6_L2_S_without_0_and_15m16_aux_R_2 : SRS Sym := []

theorem s14_C6_L2_S_without_0_and_15m16_aux_step_1_rel : RelSN s14_C6_L2_S_without_0_and_15m16_aux_T_1 s14_C6_L2_S_without_0_and_15m16_aux_R_2 := by
  exact natural_matrix_rel_sound s14_C6_L2_S_without_0_and_15m16_aux_cert_1 allSyms s14_C6_L2_S_without_0_and_15m16_aux_T_1 s14_C6_L2_S_without_0_and_15m16_aux_R_2 allSyms_complete (by decide)

private theorem s14_C6_L2_S_without_0_and_15m16_aux_empty_sn : SN s14_C6_L2_S_without_0_and_15m16_aux_R_2 := by
  intro s0 _ ⟨f, _, hf⟩
  have hno : ∀ a b, Step s14_C6_L2_S_without_0_and_15m16_aux_R_2 a b → False := fun _ _ ⟨_, _, _, hr⟩ => by simp [s14_C6_L2_S_without_0_and_15m16_aux_R_2] at hr
  exact hno _ _ (hf 0)

theorem s14_C6_L2_S_without_0_and_15m16_aux_sn_stage_1 : SN s14_C6_L2_S_without_0_and_15m16_aux_R_1 := by
  exact relSN_rule_removal s14_C6_L2_S_without_0_and_15m16_aux_step_1_rel (by decide) s14_C6_L2_S_without_0_and_15m16_aux_empty_sn

theorem s14_C6_L2_S_without_0_and_15m16_aux_sn : SN s14_C6_L2_S_without_0_and_15m16_aux_rules := by
  exact relSN_rule_removal s14_C6_L2_S_without_0_and_15m16_aux_step_0_rel (by decide) s14_C6_L2_S_without_0_and_15m16_aux_sn_stage_1

theorem s14_C6_L2_S_without_0_and_15m16_sn : SN s14_C6_L2_S_without_0_and_15m16_rules := by
  have htermR : TerminatesOn s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_weak (SingleLeftDelim .lmark) := terminatesOn_of_sn (sn_mono (by decide) s14_C6_L2_S_without_0_and_15m16_aux_sn)
  have hterm : TerminatesOn (s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_rules ++ s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_weak) (SingleLeftDelim .lmark) :=
    terminatesOn_left_delim_step s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_rules s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_weak s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_rules s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_weak
      (by decide) (fun _ h => h) (fun _ h => Or.inr h) s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_relTopSN htermR
  have hfull := sn_of_left_delim_check (delim := Sym.lmark) s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_rules s14_C6_L2_S_without_0_and_15m16_rel_top_B_over_DA_weak
    (by decide) hterm (sn_mono (by decide) s14_C6_L2_S_without_0_and_15m16_aux_sn)
  exact sn_mono (by decide) hfull

def s14_C6_L2_S_without_0_and_15m16_Avoids (n : Nat) : Prop :=
  ∀ k : Nat,
    (iterSyr k n ∉ ([7, 9, 15, 17, 25, 31, 33, 41, 47, 49, 57, 63] : List Nat)) ∧
    (64 ≤ iterSyr k n → (iterSyr k n) % 32 ∉ ([1, 9, 15, 17, 25, 31] : List Nat))

private theorem s14_C6_L2_S_without_0_and_15m16_exists_step {s : List Sym}
    (hc : Canonical s) (hgt : ValS s ≠ 3 ∧ ValS s ≠ 5)
    (hno_small : ValS s ∉ ([7, 9, 15, 17, 25, 31, 33, 41, 47, 49, 57, 63] : List Nat))
    (hno_mod : 64 ≤ ValS s → ValS s % 32 ∉ ([1, 9, 15, 17, 25, 31] : List Nat)) :
    ∃ s'', StepsPlus s14_C6_L2_S_without_0_and_15m16_rules s s'' ∧ Canonical s'' ∧ ValS s'' = SyrStep (ValS s) := by
  have hX_sub : ∀ r ∈ X_rules, r ∈ s14_C6_L2_S_without_0_and_15m16_rules := by
    intro r hr
    simp only [X_rules, A_rules, B_rules, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;> decide
  obtain ⟨s', hX, hnf⟩ := s14_exists_x_nf (s := s)
  have hc' : Canonical s' := canonical_steps_X hc hX
  have hv' : ValS s' = ValS s := by rw [valS_eq_two_mul_val_add_one hc', valS_eq_two_mul_val_add_one hc, s14_val_steps_X hX]
  have hc'_keep := hc'
  rcases hc'_keep with ⟨mid', hmid', hs'_can⟩
  have hbin : ∀ x ∈ mid', x = .f ∨ x = .t := s14_no_ternary_of_x_nf hmid' (hs'_can ▸ hnf)
  by_cases hlen : 3 ≤ mid'.length
  · obtain ⟨pre, suf, hsuf_len, hmid_eq⟩ := s14_snoc_k 3 hlen
    cases suf with
    | nil => simp at hsuf_len
    | cons b0 sr0 =>
    cases sr0 with
    | nil => simp at hsuf_len
    | cons b1 sr1 =>
    cases sr1 with
    | nil => simp at hsuf_len
    | cons b2 sr2 =>
    cases sr2 with
    | cons _ _ => simp at hsuf_len
    | nil =>
    have hpre_nodelim : ∀ x ∈ pre, x ≠ .lmark ∧ x ≠ .rmark := fun x hx => hmid' x (by rw [hmid_eq]; simp [hx])
    have h_b0 : b0 = .f ∨ b0 = .t := hbin b0 (by rw [hmid_eq]; simp)
    have h_b1 : b1 = .f ∨ b1 = .t := hbin b1 (by rw [hmid_eq]; simp)
    have h_b2 : b2 = .f ∨ b2 = .t := hbin b2 (by rw [hmid_eq]; simp)
    let u := evalFrom (.lmark :: pre) 1
    have hu_pos : 1 ≤ u := by simp only [u, evalFrom_cons, evalSym]; exact evalFrom_ge_one hpre_nodelim (by decide)
    have hs'_form : s' = (.lmark :: pre) ++ [b0, b1, b2, .rmark] := by rw [hs'_can, hmid_eq]; simp [List.append_assoc]
    rcases h_b0 with rfl | rfl <;> rcases h_b1 with rfl | rfl <;> rcases h_b2 with rfl | rfl
    · exfalso; have hv_m : ValS s' = 16 * u + 1 := by rw [valS_eq_two_mul_val_add_one hc', hs'_form]; simp [Val, evalFrom_append, evalFrom, evalSym, u]; omega
      by_cases hlt64 : ValS s < 64
      · have hmem_c : ValS s ∈ ([17, 33, 49] : List Nat) := by simp; omega
        have hsub_c : ∀ x ∈ ([17, 33, 49] : List Nat), x ∈ ([7, 9, 15, 17, 25, 31, 33, 41, 47, 49, 57, 63] : List Nat) := by decide
        exact hno_small (hsub_c (ValS s) hmem_c)
      · have hge64 : 64 ≤ ValS s := by omega
        have hmod32 : ValS s % 32 = 1 ∨ ValS s % 32 = 17 := by rw [← hv', hv_m]; omega
        rcases hmod32 with hm0 | hm1
        · exact hno_mod hge64 (by rw [hm0]; decide)
        · exact hno_mod hge64 (by rw [hm1]; decide)
    · let s'' := (((.lmark :: pre) ++ [Sym.f]) ++ [Sym.d1, Sym.f, Sym.rmark])
      have hstep : Step s14_C6_L2_S_without_0_and_15m16_rules s' s'' := by
        rw [hs'_form]
        simpa [s'', List.append_assoc] using Step.mk (R := s14_C6_L2_S_without_0_and_15m16_rules) ((.lmark :: pre) ++ [Sym.f]) [] { lhs := [Sym.f, Sym.t, Sym.rmark], rhs := [Sym.d1, Sym.f, Sym.rmark] } (by decide)
      have hc'' : Canonical s'' := ⟨pre ++ ([Sym.f] ++ [Sym.d1, Sym.f]), fun x hx => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, List.nil_append, or_false] at hx
        rcases hx with hp | hr
        · exact hpre_nodelim x hp
        · rcases hr with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩, by simp [s'', List.append_assoc]⟩
      have hv'' : ValS s'' = SyrStep (ValS s) := by
        have h1 : ValS s' = 16 * u + 3 := by rw [valS_eq_two_mul_val_add_one hc', hs'_form]; simp [Val, evalFrom_append, evalFrom, evalSym, u]; omega
        have h2 : ValS s'' = 24 * u + 5 := by rw [valS_eq_two_mul_val_add_one hc'']; simp [s'', Val, evalFrom_append, evalFrom, evalSym, u]; try omega
        rw [← hv', h1, h2]; unfold SyrStep; simp [show (16 * u + 3) % 8 ≠ 1 by omega, show (16 * u + 3) % 8 ≠ 5 by omega, show (16 * u + 3) % 4 = 3 by omega, u]; try omega
      exact ⟨s'', (Steps.mono hX_sub hX).tail_to_stepsPlus hstep, hc'', hv''⟩
    · let s'' := (((.lmark :: pre) ++ [Sym.f]) ++ [Sym.rmark])
      have hstep : Step s14_C6_L2_S_without_0_and_15m16_rules s' s'' := by
        rw [hs'_form]
        simpa [s'', List.append_assoc] using Step.mk (R := s14_C6_L2_S_without_0_and_15m16_rules) ((.lmark :: pre) ++ [Sym.f]) [] { lhs := [Sym.t, Sym.f, Sym.rmark], rhs := [Sym.rmark] } (by decide)
      have hc'' : Canonical s'' := ⟨pre ++ ([Sym.f] ++ []), fun x hx => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, List.nil_append, or_false] at hx
        rcases hx with hp | hr
        · exact hpre_nodelim x hp
        · rcases hr with rfl <;> exact ⟨by decide, by decide⟩, by simp [s'', List.append_assoc]⟩
      have hv'' : ValS s'' = SyrStep (ValS s) := by
        have h1 : ValS s' = 16 * u + 5 := by rw [valS_eq_two_mul_val_add_one hc', hs'_form]; simp [Val, evalFrom_append, evalFrom, evalSym, u]; omega
        have h2 : ValS s'' = 4 * u + 1 := by rw [valS_eq_two_mul_val_add_one hc'']; simp [s'', Val, evalFrom_append, evalFrom, evalSym, u]; try omega
        rw [← hv', h1, h2]; unfold SyrStep; simp [show (16 * u + 5) % 8 ≠ 1 by omega, show (16 * u + 5) % 8 = 5 by omega, u]; try omega
      exact ⟨s'', (Steps.mono hX_sub hX).tail_to_stepsPlus hstep, hc'', hv''⟩
    · let s'' := ((.lmark :: pre) ++ [Sym.d1, Sym.f, Sym.t, Sym.rmark])
      have hstep : Step s14_C6_L2_S_without_0_and_15m16_rules s' s'' := by
        rw [hs'_form]
        simpa [s'', List.append_assoc] using Step.mk (R := s14_C6_L2_S_without_0_and_15m16_rules) (.lmark :: pre) [] { lhs := [Sym.f, Sym.t, Sym.t, Sym.rmark], rhs := [Sym.d1, Sym.f, Sym.t, Sym.rmark] } (by decide)
      have hc'' : Canonical s'' := ⟨pre ++ ([] ++ [Sym.d1, Sym.f, Sym.t]), fun x hx => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, List.nil_append, or_false] at hx
        rcases hx with hp | hr
        · exact hpre_nodelim x hp
        · rcases hr with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩, by simp [s'', List.append_assoc]⟩
      have hv'' : ValS s'' = SyrStep (ValS s) := by
        have h1 : ValS s' = 16 * u + 7 := by rw [valS_eq_two_mul_val_add_one hc', hs'_form]; simp [Val, evalFrom_append, evalFrom, evalSym, u]; omega
        have h2 : ValS s'' = 24 * u + 11 := by rw [valS_eq_two_mul_val_add_one hc'']; simp [s'', Val, evalFrom_append, evalFrom, evalSym, u]; try omega
        rw [← hv', h1, h2]; unfold SyrStep; simp [show (16 * u + 7) % 8 ≠ 1 by omega, show (16 * u + 7) % 8 ≠ 5 by omega, show (16 * u + 7) % 4 = 3 by omega, u]; try omega
      exact ⟨s'', (Steps.mono hX_sub hX).tail_to_stepsPlus hstep, hc'', hv''⟩
    · exfalso; have hv_m : ValS s' = 16 * u + 9 := by rw [valS_eq_two_mul_val_add_one hc', hs'_form]; simp [Val, evalFrom_append, evalFrom, evalSym, u]; omega
      by_cases hlt64 : ValS s < 64
      · have hmem_c : ValS s ∈ ([25, 41, 57] : List Nat) := by simp; omega
        have hsub_c : ∀ x ∈ ([25, 41, 57] : List Nat), x ∈ ([7, 9, 15, 17, 25, 31, 33, 41, 47, 49, 57, 63] : List Nat) := by decide
        exact hno_small (hsub_c (ValS s) hmem_c)
      · have hge64 : 64 ≤ ValS s := by omega
        have hmod32 : ValS s % 32 = 9 ∨ ValS s % 32 = 25 := by rw [← hv', hv_m]; omega
        rcases hmod32 with hm0 | hm1
        · exact hno_mod hge64 (by rw [hm0]; decide)
        · exact hno_mod hge64 (by rw [hm1]; decide)
    · let s'' := (((.lmark :: pre) ++ [Sym.t]) ++ [Sym.d1, Sym.f, Sym.rmark])
      have hstep : Step s14_C6_L2_S_without_0_and_15m16_rules s' s'' := by
        rw [hs'_form]
        simpa [s'', List.append_assoc] using Step.mk (R := s14_C6_L2_S_without_0_and_15m16_rules) ((.lmark :: pre) ++ [Sym.t]) [] { lhs := [Sym.f, Sym.t, Sym.rmark], rhs := [Sym.d1, Sym.f, Sym.rmark] } (by decide)
      have hc'' : Canonical s'' := ⟨pre ++ ([Sym.t] ++ [Sym.d1, Sym.f]), fun x hx => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, List.nil_append, or_false] at hx
        rcases hx with hp | hr
        · exact hpre_nodelim x hp
        · rcases hr with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩, by simp [s'', List.append_assoc]⟩
      have hv'' : ValS s'' = SyrStep (ValS s) := by
        have h1 : ValS s' = 16 * u + 11 := by rw [valS_eq_two_mul_val_add_one hc', hs'_form]; simp [Val, evalFrom_append, evalFrom, evalSym, u]; omega
        have h2 : ValS s'' = 24 * u + 17 := by rw [valS_eq_two_mul_val_add_one hc'']; simp [s'', Val, evalFrom_append, evalFrom, evalSym, u]; try omega
        rw [← hv', h1, h2]; unfold SyrStep; simp [show (16 * u + 11) % 8 ≠ 1 by omega, show (16 * u + 11) % 8 ≠ 5 by omega, show (16 * u + 11) % 4 = 3 by omega, u]; try omega
      exact ⟨s'', (Steps.mono hX_sub hX).tail_to_stepsPlus hstep, hc'', hv''⟩
    · let s'' := (((.lmark :: pre) ++ [Sym.t]) ++ [Sym.rmark])
      have hstep : Step s14_C6_L2_S_without_0_and_15m16_rules s' s'' := by
        rw [hs'_form]
        simpa [s'', List.append_assoc] using Step.mk (R := s14_C6_L2_S_without_0_and_15m16_rules) ((.lmark :: pre) ++ [Sym.t]) [] { lhs := [Sym.t, Sym.f, Sym.rmark], rhs := [Sym.rmark] } (by decide)
      have hc'' : Canonical s'' := ⟨pre ++ ([Sym.t] ++ []), fun x hx => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, List.nil_append, or_false] at hx
        rcases hx with hp | hr
        · exact hpre_nodelim x hp
        · rcases hr with rfl <;> exact ⟨by decide, by decide⟩, by simp [s'', List.append_assoc]⟩
      have hv'' : ValS s'' = SyrStep (ValS s) := by
        have h1 : ValS s' = 16 * u + 13 := by rw [valS_eq_two_mul_val_add_one hc', hs'_form]; simp [Val, evalFrom_append, evalFrom, evalSym, u]; omega
        have h2 : ValS s'' = 4 * u + 3 := by rw [valS_eq_two_mul_val_add_one hc'']; simp [s'', Val, evalFrom_append, evalFrom, evalSym, u]; try omega
        rw [← hv', h1, h2]; unfold SyrStep; simp [show (16 * u + 13) % 8 ≠ 1 by omega, show (16 * u + 13) % 8 = 5 by omega, u]; try omega
      exact ⟨s'', (Steps.mono hX_sub hX).tail_to_stepsPlus hstep, hc'', hv''⟩
    · exfalso; have hv_m : ValS s' = 16 * u + 15 := by rw [valS_eq_two_mul_val_add_one hc', hs'_form]; simp [Val, evalFrom_append, evalFrom, evalSym, u]; omega
      by_cases hlt64 : ValS s < 64
      · have hmem_c : ValS s ∈ ([31, 47, 63] : List Nat) := by simp; omega
        have hsub_c : ∀ x ∈ ([31, 47, 63] : List Nat), x ∈ ([7, 9, 15, 17, 25, 31, 33, 41, 47, 49, 57, 63] : List Nat) := by decide
        exact hno_small (hsub_c (ValS s) hmem_c)
      · have hge64 : 64 ≤ ValS s := by omega
        have hmod32 : ValS s % 32 = 15 ∨ ValS s % 32 = 31 := by rw [← hv', hv_m]; omega
        rcases hmod32 with hm0 | hm1
        · exact hno_mod hge64 (by rw [hm0]; decide)
        · exact hno_mod hge64 (by rw [hm1]; decide)
  · have hlt : mid'.length < 3 := Nat.lt_of_not_le hlen
    by_cases hlen_eq : mid'.length = 0
    · have hnil : mid' = [] := List.eq_nil_of_length_eq_zero hlen_eq
      rw [hnil] at hs'_can
      have hv3 : ValS s' = 3 := by rw [hs'_can]; decide
      rw [hv'] at hv3; omega
    ·
      by_cases hlen_eq : mid'.length = 1
      · cases mid' with
        | nil => simp at hlen_eq
        | cons b0 r0 =>
        cases r0 with
        | cons _ _ => simp at hlen_eq
        | nil =>
        have h_b0 : b0 = .f ∨ b0 = .t := hbin b0 (by simp)
        rcases h_b0 with rfl | rfl
        · exfalso; have hvm : ValS s' = 5 := by rw [hs'_can]; decide
          rw [hv'] at hvm; omega
        · exfalso; have hvm : ValS s' = 7 := by rw [hs'_can]; decide
          exact hno_small (by rw [← hv', hvm]; decide)
      · have hlen_eq : mid'.length = 2 := by omega
        cases mid' with
        | nil => simp at hlen_eq
        | cons b0 r0 =>
        cases r0 with
        | nil => simp at hlen_eq
        | cons b1 r1 =>
        cases r1 with
        | cons _ _ => simp at hlen_eq
        | nil =>
        have h_b0 : b0 = .f ∨ b0 = .t := hbin b0 (by simp)
        have h_b1 : b1 = .f ∨ b1 = .t := hbin b1 (by simp)
        rcases h_b0 with rfl | rfl <;> rcases h_b1 with rfl | rfl
        · exfalso; have hvm : ValS s' = 9 := by rw [hs'_can]; decide
          exact hno_small (by rw [← hv', hvm]; decide)
        · refine ⟨([.lmark] ++ [Sym.d1, Sym.f, Sym.rmark]), (Steps.mono hX_sub hX).tail_to_stepsPlus ?_, ?_, ?_⟩
          · rw [hs'_can]; exact Step.mk (R := s14_C6_L2_S_without_0_and_15m16_rules) [.lmark] [] { lhs := [Sym.f, Sym.t, Sym.rmark], rhs := [Sym.d1, Sym.f, Sym.rmark] } (by decide)
          · refine ⟨[] ++ [Sym.d1, Sym.f], ?_, by decide⟩
            intro z hz; simp at hz; rcases hz with rfl | rfl <;> decide
          · have hv1 : ValS s' = 11 := by rw [hs'_can]; decide
            have hv2 : ValS ([.lmark] ++ [Sym.d1, Sym.f, Sym.rmark]) = SyrStep 11 := by decide
            rw [← hv', hv1, hv2]
        · refine ⟨([.lmark] ++ [Sym.rmark]), (Steps.mono hX_sub hX).tail_to_stepsPlus ?_, ?_, ?_⟩
          · rw [hs'_can]; exact Step.mk (R := s14_C6_L2_S_without_0_and_15m16_rules) [.lmark] [] { lhs := [Sym.t, Sym.f, Sym.rmark], rhs := [Sym.rmark] } (by decide)
          · refine ⟨[] ++ [], ?_, by decide⟩
            intro z hz; simp at hz
          · have hv1 : ValS s' = 13 := by rw [hs'_can]; decide
            have hv2 : ValS ([.lmark] ++ [Sym.rmark]) = SyrStep 13 := by decide
            rw [← hv', hv1, hv2]
        · exfalso; have hvm : ValS s' = 15 := by rw [hs'_can]; decide
          exact hno_small (by rw [← hv', hvm]; decide)

theorem s14_C6_L2_S_without_0_and_15m16_convergent_certified (n : Nat) (hn : 3 ≤ n) (hodd : n % 2 = 1) (havoid : s14_C6_L2_S_without_0_and_15m16_Avoids n) :
    (∃ k : Nat, iterSyr k n = 3 ∨ iterSyr k n = 5) ∧ (∃ k : Nat, iterT k n = 1) := by
  have hwf := (terminatesOn_iff_wf s14_C6_L2_S_without_0_and_15m16_rules Canonical).mp (terminatesOn_of_sn s14_C6_L2_S_without_0_and_15m16_sn)
  obtain ⟨hc0, hv0⟩ := valS_toCanonicalS hn hodd
  have hacc0 : Acc (s14_StepsPlusFrom s14_C6_L2_S_without_0_and_15m16_rules (toCanonicalS n)) (toCanonicalS n) := s14_acc_stepsPlusFrom hc0 (hwf.apply (toCanonicalS n))
  have hrec : ∀ s, Acc (s14_StepsPlusFrom s14_C6_L2_S_without_0_and_15m16_rules (toCanonicalS n)) s →
      Canonical s → Steps s14_C6_L2_S_without_0_and_15m16_rules (toCanonicalS n) s → s14_C6_L2_S_without_0_and_15m16_Avoids (ValS s) →
      ∃ k : Nat, iterSyr k (ValS s) = 3 ∨ iterSyr k (ValS s) = 5 := by
    intro s hacc
    induction hacc with
    | intro s _ ih =>
      intro hc hs hav
      by_cases hv3 : ValS s = 3; · exact ⟨0, Or.inl hv3⟩
      by_cases hv5 : ValS s = 5; · exact ⟨0, Or.inr hv5⟩
      have hno_s := (hav 0).1; have hno_m := (hav 0).2
      simp only [iterSyr] at hno_s hno_m
      obtain ⟨s'', hplus, hc'', hv''⟩ := s14_C6_L2_S_without_0_and_15m16_exists_step hc ⟨hv3, hv5⟩ hno_s hno_m
      have hspf := s14_stepsPlusFrom_of_stepsPlus hs hplus
      have hav' : s14_C6_L2_S_without_0_and_15m16_Avoids (ValS s'') := fun k => by rw [hv'']; simpa [iterSyr] using hav (k + 1)
      obtain ⟨k', hk'⟩ := ih s'' hspf hc'' (s14_steps_of_stepsPlusFrom hspf) hav'
      exact ⟨k' + 1, by simp [iterSyr, ← hv'', hk']⟩
  have h35 := hrec (toCanonicalS n) hacc0 hc0 (Steps.refl _) (by rwa [hv0])
  rw [hv0] at h35
  obtain ⟨k, hk⟩ := h35
  exact ⟨⟨k, hk⟩, s14_iterT_one_of_iterSyr_35 hn hodd hk⟩

/-! ### `C7_L0_S_without_1_2` -/

def s14_C7_L0_S_without_1_2_rules : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] },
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

def s14_C7_L0_S_without_1_2_rel_top_B_over_DA_rules : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

def s14_C7_L0_S_without_1_2_rel_top_B_over_DA_weak : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

private theorem s14_C7_L0_S_without_1_2_rel_top_B_over_DA_rel_step {Sym : Type} {T S R W : SRS Sym}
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

def s14_C7_L0_S_without_1_2_rel_top_B_over_DA_cert_0 : ArcticRuleCert (Sym) where
  dim := 3
  interp :=
    fun
      | Sym.f => ([[(some 0), (some 0), none], [none, (some 1), (some 1)], [none, (some 0), (some 0)]], [none, none, none])
      | Sym.t => ([[(some 0), none, (some 1)], [none, (some 0), (some 2)], [none, none, (some 1)]], [none, none, none])
      | Sym.d0 => ([[(some 1), none, (some 2)], [(some 1), (some 2), none], [none, (some 0), (some 2)]], [none, none, none])
      | Sym.d1 => ([[(some 0), (some 1), (some 1)], [(some 1), none, (some 3)], [none, (some 1), (some 1)]], [none, none, none])
      | Sym.d2 => ([[(some 0), (some 0), (some 2)], [(some 0), (some 2), none], [none, none, (some 2)]], [none, none, none])
      | Sym.lmark => ([[(some 0), none, none], [none, none, none], [none, none, none]], [none, none, none])
      | Sym.rmark => ([[none, none, none], [none, none, none], [none, none, none]], [(some 0), (some 0), none])

def s14_C7_L0_S_without_1_2_rel_top_B_over_DA_T_0 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] }
  ]
def s14_C7_L0_S_without_1_2_rel_top_B_over_DA_R_1 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

theorem s14_C7_L0_S_without_1_2_rel_top_B_over_DA_step_0_rel : RelTopSN s14_C7_L0_S_without_1_2_rel_top_B_over_DA_T_0 (s14_C7_L0_S_without_1_2_rel_top_B_over_DA_R_1 ++ s14_C7_L0_S_without_1_2_rel_top_B_over_DA_weak) := by
  exact arctic_matrix_rel_top_sound s14_C7_L0_S_without_1_2_rel_top_B_over_DA_cert_0 allSyms s14_C7_L0_S_without_1_2_rel_top_B_over_DA_T_0 (s14_C7_L0_S_without_1_2_rel_top_B_over_DA_R_1 ++ s14_C7_L0_S_without_1_2_rel_top_B_over_DA_weak) allSyms_complete (by decide)

def s14_C7_L0_S_without_1_2_rel_top_B_over_DA_cert_1 : NatRuleCert (Sym) where
  dim := 2
  interp :=
    fun
      | Sym.f => ([[0, 0], [1, 0]], [0, 0])
      | Sym.t => ([[0, 0], [0, 0]], [1, 1])
      | Sym.d0 => ([[0, 0], [0, 0]], [0, 0])
      | Sym.d1 => ([[0, 0], [0, 0]], [0, 1])
      | Sym.d2 => ([[0, 0], [0, 0]], [1, 0])
      | Sym.lmark => ([[1, 1], [0, 0]], [0, 0])
      | Sym.rmark => ([[0, 0], [0, 0]], [0, 0])

def s14_C7_L0_S_without_1_2_rel_top_B_over_DA_T_1 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] }
  ]
def s14_C7_L0_S_without_1_2_rel_top_B_over_DA_R_2 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

theorem s14_C7_L0_S_without_1_2_rel_top_B_over_DA_step_1_rel : RelTopSN s14_C7_L0_S_without_1_2_rel_top_B_over_DA_T_1 (s14_C7_L0_S_without_1_2_rel_top_B_over_DA_R_2 ++ s14_C7_L0_S_without_1_2_rel_top_B_over_DA_weak) := by
  exact natural_matrix_rel_top_sound s14_C7_L0_S_without_1_2_rel_top_B_over_DA_cert_1 allSyms s14_C7_L0_S_without_1_2_rel_top_B_over_DA_T_1 (s14_C7_L0_S_without_1_2_rel_top_B_over_DA_R_2 ++ s14_C7_L0_S_without_1_2_rel_top_B_over_DA_weak) allSyms_complete (by decide)

def s14_C7_L0_S_without_1_2_rel_top_B_over_DA_cert_2 : NatRuleCert (Sym) where
  dim := 2
  interp :=
    fun
      | Sym.f => ([[0, 0], [0, 0]], [0, 0])
      | Sym.t => ([[0, 0], [0, 0]], [1, 0])
      | Sym.d0 => ([[0, 0], [0, 0]], [0, 0])
      | Sym.d1 => ([[0, 0], [0, 0]], [0, 0])
      | Sym.d2 => ([[0, 0], [0, 0]], [1, 0])
      | Sym.lmark => ([[1, 0], [0, 0]], [0, 0])
      | Sym.rmark => ([[0, 0], [0, 0]], [0, 0])

def s14_C7_L0_S_without_1_2_rel_top_B_over_DA_T_2 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]
def s14_C7_L0_S_without_1_2_rel_top_B_over_DA_R_3 : SRS Sym := []

theorem s14_C7_L0_S_without_1_2_rel_top_B_over_DA_step_2_rel : RelTopSN s14_C7_L0_S_without_1_2_rel_top_B_over_DA_T_2 (s14_C7_L0_S_without_1_2_rel_top_B_over_DA_R_3 ++ s14_C7_L0_S_without_1_2_rel_top_B_over_DA_weak) := by
  exact natural_matrix_rel_top_sound s14_C7_L0_S_without_1_2_rel_top_B_over_DA_cert_2 allSyms s14_C7_L0_S_without_1_2_rel_top_B_over_DA_T_2 (s14_C7_L0_S_without_1_2_rel_top_B_over_DA_R_3 ++ s14_C7_L0_S_without_1_2_rel_top_B_over_DA_weak) allSyms_complete (by decide)

private theorem s14_C7_L0_S_without_1_2_rel_top_B_over_DA_reltop_step {Sym : Type} {T S R W : SRS Sym} (hT : RelTopSN T (S ++ W))
    (hcov : ∀ r ∈ R, r ∈ T ∨ r ∈ S) (hSW : RelTopSN S W) : RelTopSN R W := by
  intro f hstep hinfR
  have hnot : ∀ {a b}, TopStep R a b → ¬ TopStep T a b → TopStep S a b := by
    intro a b hab hnt
    cases hab with | mk q r hr => rcases hcov r hr with h1 | h2; exact False.elim (hnt (TopStep.mk q r h1)); exact TopStep.mk q r h2
  have hsplitR : ∀ {a b}, TopStep R a b → TopStep T a b ∨ Step (S ++ W) a b := by
    intro a b hab
    cases hab with | mk q r hr => rcases hcov r hr with h1 | h2; exact Or.inl (TopStep.mk q r h1); exact Or.inr (Step.mk [] q r (List.mem_append_left W h2))
  have hsplit : ∀ i, TopStep T (f i) (f (i + 1)) ∨ Step (S ++ W) (f i) (f (i + 1)) := fun i => by
    rcases hstep i with hR | hW
    · exact hsplitR hR
    · exact Or.inr (Step.mono (fun _ hr => List.mem_append_right S hr) hW)
  classical
  by_cases hinfT : ∀ k, ∃ i, k ≤ i ∧ TopStep T (f i) (f (i + 1))
  · exact hT f hsplit hinfT
  · have hfin : ∃ k, ∀ i, k ≤ i → ¬ TopStep T (f i) (f (i + 1)) := Classical.byContradiction fun hn => hinfT fun k => Classical.byContradiction fun h0 => hn ⟨k, fun i hki h1 => h0 ⟨i, hki, h1⟩⟩
    obtain ⟨k, hk⟩ := hfin
    refine hSW (fun j => f (k + j)) (fun j => ?_) (fun m => ?_)
    · rcases hstep (k + j) with hR | hW; exact Or.inl (hnot hR (hk (k + j) (Nat.le_add_right k j))); exact Or.inr hW
    · obtain ⟨i, hki, hiR⟩ := hinfR (k + m)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hki
      refine ⟨m + d, Nat.le_add_right m d, ?_⟩; simpa [hd, Nat.add_assoc] using hnot hiR (hk i (Nat.le_trans (Nat.le_add_right k m) hki))
private theorem s14_C7_L0_S_without_1_2_rel_top_B_over_DA_reltop_empty : RelTopSN s14_C7_L0_S_without_1_2_rel_top_B_over_DA_R_3 s14_C7_L0_S_without_1_2_rel_top_B_over_DA_weak := fun _ _ hinf => by
  have hno : ∀ {a b}, TopStep s14_C7_L0_S_without_1_2_rel_top_B_over_DA_R_3 a b → False := fun h => by cases h with | mk _ _ hr => simp [s14_C7_L0_S_without_1_2_rel_top_B_over_DA_R_3] at hr
  obtain ⟨_, _, hi⟩ := hinf 0; exact hno hi
theorem s14_C7_L0_S_without_1_2_rel_top_B_over_DA_relTopSN_stage_2 : RelTopSN s14_C7_L0_S_without_1_2_rel_top_B_over_DA_R_2 s14_C7_L0_S_without_1_2_rel_top_B_over_DA_weak := s14_C7_L0_S_without_1_2_rel_top_B_over_DA_reltop_step s14_C7_L0_S_without_1_2_rel_top_B_over_DA_step_2_rel (by decide) s14_C7_L0_S_without_1_2_rel_top_B_over_DA_reltop_empty
theorem s14_C7_L0_S_without_1_2_rel_top_B_over_DA_relTopSN_stage_1 : RelTopSN s14_C7_L0_S_without_1_2_rel_top_B_over_DA_R_1 s14_C7_L0_S_without_1_2_rel_top_B_over_DA_weak := s14_C7_L0_S_without_1_2_rel_top_B_over_DA_reltop_step s14_C7_L0_S_without_1_2_rel_top_B_over_DA_step_1_rel (by decide) s14_C7_L0_S_without_1_2_rel_top_B_over_DA_relTopSN_stage_2
theorem s14_C7_L0_S_without_1_2_rel_top_B_over_DA_relTopSN : RelTopSN s14_C7_L0_S_without_1_2_rel_top_B_over_DA_rules s14_C7_L0_S_without_1_2_rel_top_B_over_DA_weak := s14_C7_L0_S_without_1_2_rel_top_B_over_DA_reltop_step s14_C7_L0_S_without_1_2_rel_top_B_over_DA_step_0_rel (by decide) s14_C7_L0_S_without_1_2_rel_top_B_over_DA_relTopSN_stage_1

def s14_C7_L0_S_without_1_2_aux_rules : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

def s14_C7_L0_S_without_1_2_aux_cert_0 : NatRuleCert (Sym) where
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

def s14_C7_L0_S_without_1_2_aux_T_0 : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] }
  ]
def s14_C7_L0_S_without_1_2_aux_R_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

theorem s14_C7_L0_S_without_1_2_aux_step_0_rel : RelSN s14_C7_L0_S_without_1_2_aux_T_0 s14_C7_L0_S_without_1_2_aux_R_1 := by
  exact natural_matrix_rel_sound s14_C7_L0_S_without_1_2_aux_cert_0 allSyms s14_C7_L0_S_without_1_2_aux_T_0 s14_C7_L0_S_without_1_2_aux_R_1 allSyms_complete (by decide)

def s14_C7_L0_S_without_1_2_aux_cert_1 : NatRuleCert (Sym) where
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

def s14_C7_L0_S_without_1_2_aux_T_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]
def s14_C7_L0_S_without_1_2_aux_R_2 : SRS Sym := []

theorem s14_C7_L0_S_without_1_2_aux_step_1_rel : RelSN s14_C7_L0_S_without_1_2_aux_T_1 s14_C7_L0_S_without_1_2_aux_R_2 := by
  exact natural_matrix_rel_sound s14_C7_L0_S_without_1_2_aux_cert_1 allSyms s14_C7_L0_S_without_1_2_aux_T_1 s14_C7_L0_S_without_1_2_aux_R_2 allSyms_complete (by decide)

private theorem s14_C7_L0_S_without_1_2_aux_empty_sn : SN s14_C7_L0_S_without_1_2_aux_R_2 := by
  intro s0 _ ⟨f, _, hf⟩
  have hno : ∀ a b, Step s14_C7_L0_S_without_1_2_aux_R_2 a b → False := fun _ _ ⟨_, _, _, hr⟩ => by simp [s14_C7_L0_S_without_1_2_aux_R_2] at hr
  exact hno _ _ (hf 0)

theorem s14_C7_L0_S_without_1_2_aux_sn_stage_1 : SN s14_C7_L0_S_without_1_2_aux_R_1 := by
  exact relSN_rule_removal s14_C7_L0_S_without_1_2_aux_step_1_rel (by decide) s14_C7_L0_S_without_1_2_aux_empty_sn

theorem s14_C7_L0_S_without_1_2_aux_sn : SN s14_C7_L0_S_without_1_2_aux_rules := by
  exact relSN_rule_removal s14_C7_L0_S_without_1_2_aux_step_0_rel (by decide) s14_C7_L0_S_without_1_2_aux_sn_stage_1

theorem s14_C7_L0_S_without_1_2_sn : SN s14_C7_L0_S_without_1_2_rules := by
  have htermR : TerminatesOn s14_C7_L0_S_without_1_2_rel_top_B_over_DA_weak (SingleLeftDelim .lmark) := terminatesOn_of_sn (sn_mono (by decide) s14_C7_L0_S_without_1_2_aux_sn)
  have hterm : TerminatesOn (s14_C7_L0_S_without_1_2_rel_top_B_over_DA_rules ++ s14_C7_L0_S_without_1_2_rel_top_B_over_DA_weak) (SingleLeftDelim .lmark) :=
    terminatesOn_left_delim_step s14_C7_L0_S_without_1_2_rel_top_B_over_DA_rules s14_C7_L0_S_without_1_2_rel_top_B_over_DA_weak s14_C7_L0_S_without_1_2_rel_top_B_over_DA_rules s14_C7_L0_S_without_1_2_rel_top_B_over_DA_weak
      (by decide) (fun _ h => h) (fun _ h => Or.inr h) s14_C7_L0_S_without_1_2_rel_top_B_over_DA_relTopSN htermR
  have hfull := sn_of_left_delim_check (delim := Sym.lmark) s14_C7_L0_S_without_1_2_rel_top_B_over_DA_rules s14_C7_L0_S_without_1_2_rel_top_B_over_DA_weak
    (by decide) hterm (sn_mono (by decide) s14_C7_L0_S_without_1_2_aux_sn)
  exact sn_mono (by decide) hfull

def s14_C7_L0_S_without_1_2_Avoids (n : Nat) : Prop :=
  ∀ k : Nat,
    (iterSyr k n ∉ ([7, 11, 13, 15, 19, 21, 23, 27, 29, 31, 35, 37, 39, 43, 45, 47, 51, 53, 55, 59, 61, 63] : List Nat)) ∧
    (64 ≤ iterSyr k n → (iterSyr k n) % 32 ∉ ([3, 5, 7, 11, 13, 15, 19, 21, 23, 27, 29, 31] : List Nat))

private theorem s14_C7_L0_S_without_1_2_exists_step {s : List Sym}
    (hc : Canonical s) (hgt : ValS s ≠ 3 ∧ ValS s ≠ 5)
    (hno_small : ValS s ∉ ([7, 11, 13, 15, 19, 21, 23, 27, 29, 31, 35, 37, 39, 43, 45, 47, 51, 53, 55, 59, 61, 63] : List Nat))
    (hno_mod : 64 ≤ ValS s → ValS s % 32 ∉ ([3, 5, 7, 11, 13, 15, 19, 21, 23, 27, 29, 31] : List Nat)) :
    ∃ s'', StepsPlus s14_C7_L0_S_without_1_2_rules s s'' ∧ Canonical s'' ∧ ValS s'' = SyrStep (ValS s) := by
  have hX_sub : ∀ r ∈ X_rules, r ∈ s14_C7_L0_S_without_1_2_rules := by
    intro r hr
    simp only [X_rules, A_rules, B_rules, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;> decide
  obtain ⟨s', hX, hnf⟩ := s14_exists_x_nf (s := s)
  have hc' : Canonical s' := canonical_steps_X hc hX
  have hv' : ValS s' = ValS s := by rw [valS_eq_two_mul_val_add_one hc', valS_eq_two_mul_val_add_one hc, s14_val_steps_X hX]
  have hc'_keep := hc'
  rcases hc'_keep with ⟨mid', hmid', hs'_can⟩
  have hbin : ∀ x ∈ mid', x = .f ∨ x = .t := s14_no_ternary_of_x_nf hmid' (hs'_can ▸ hnf)
  by_cases hlen : 2 ≤ mid'.length
  · obtain ⟨pre, suf, hsuf_len, hmid_eq⟩ := s14_snoc_k 2 hlen
    cases suf with
    | nil => simp at hsuf_len
    | cons b0 sr0 =>
    cases sr0 with
    | nil => simp at hsuf_len
    | cons b1 sr1 =>
    cases sr1 with
    | cons _ _ => simp at hsuf_len
    | nil =>
    have hpre_nodelim : ∀ x ∈ pre, x ≠ .lmark ∧ x ≠ .rmark := fun x hx => hmid' x (by rw [hmid_eq]; simp [hx])
    have h_b0 : b0 = .f ∨ b0 = .t := hbin b0 (by rw [hmid_eq]; simp)
    have h_b1 : b1 = .f ∨ b1 = .t := hbin b1 (by rw [hmid_eq]; simp)
    let u := evalFrom (.lmark :: pre) 1
    have hu_pos : 1 ≤ u := by simp only [u, evalFrom_cons, evalSym]; exact evalFrom_ge_one hpre_nodelim (by decide)
    have hs'_form : s' = (.lmark :: pre) ++ [b0, b1, .rmark] := by rw [hs'_can, hmid_eq]; simp [List.append_assoc]
    rcases h_b0 with rfl | rfl <;> rcases h_b1 with rfl | rfl
    · let s'' := ((.lmark :: pre) ++ [Sym.d0, Sym.rmark])
      have hstep : Step s14_C7_L0_S_without_1_2_rules s' s'' := by
        rw [hs'_form]
        simpa [s'', List.append_assoc] using Step.mk (R := s14_C7_L0_S_without_1_2_rules) (.lmark :: pre) [] { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] } (by decide)
      have hc'' : Canonical s'' := ⟨pre ++ ([] ++ [Sym.d0]), fun x hx => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, List.nil_append, or_false] at hx
        rcases hx with hp | hr
        · exact hpre_nodelim x hp
        · rcases hr with rfl <;> exact ⟨by decide, by decide⟩, by simp [s'', List.append_assoc]⟩
      have hv'' : ValS s'' = SyrStep (ValS s) := by
        have h1 : ValS s' = 8 * u + 1 := by rw [valS_eq_two_mul_val_add_one hc', hs'_form]; simp [Val, evalFrom_append, evalFrom, evalSym, u]; omega
        have h2 : ValS s'' = 6 * u + 1 := by rw [valS_eq_two_mul_val_add_one hc'']; simp [s'', Val, evalFrom_append, evalFrom, evalSym, u]; try omega
        rw [← hv', h1, h2]; unfold SyrStep; simp [show (8 * u + 1) % 8 = 1 by omega, u]; try omega
      exact ⟨s'', (Steps.mono hX_sub hX).tail_to_stepsPlus hstep, hc'', hv''⟩
    · exfalso; have hv_m : ValS s' = 8 * u + 3 := by rw [valS_eq_two_mul_val_add_one hc', hs'_form]; simp [Val, evalFrom_append, evalFrom, evalSym, u]; omega
      by_cases hlt64 : ValS s < 64
      · have hmem_c : ValS s ∈ ([11, 19, 27, 35, 43, 51, 59] : List Nat) := by simp; omega
        have hsub_c : ∀ x ∈ ([11, 19, 27, 35, 43, 51, 59] : List Nat), x ∈ ([7, 11, 13, 15, 19, 21, 23, 27, 29, 31, 35, 37, 39, 43, 45, 47, 51, 53, 55, 59, 61, 63] : List Nat) := by decide
        exact hno_small (hsub_c (ValS s) hmem_c)
      · have hge64 : 64 ≤ ValS s := by omega
        have hmod32 : ValS s % 32 = 3 ∨ ValS s % 32 = 11 ∨ ValS s % 32 = 19 ∨ ValS s % 32 = 27 := by rw [← hv', hv_m]; omega
        rcases hmod32 with hm0 | hm1 | hm2 | hm3
        · exact hno_mod hge64 (by rw [hm0]; decide)
        · exact hno_mod hge64 (by rw [hm1]; decide)
        · exact hno_mod hge64 (by rw [hm2]; decide)
        · exact hno_mod hge64 (by rw [hm3]; decide)
    · exfalso; have hv_m : ValS s' = 8 * u + 5 := by rw [valS_eq_two_mul_val_add_one hc', hs'_form]; simp [Val, evalFrom_append, evalFrom, evalSym, u]; omega
      by_cases hlt64 : ValS s < 64
      · have hmem_c : ValS s ∈ ([13, 21, 29, 37, 45, 53, 61] : List Nat) := by simp; omega
        have hsub_c : ∀ x ∈ ([13, 21, 29, 37, 45, 53, 61] : List Nat), x ∈ ([7, 11, 13, 15, 19, 21, 23, 27, 29, 31, 35, 37, 39, 43, 45, 47, 51, 53, 55, 59, 61, 63] : List Nat) := by decide
        exact hno_small (hsub_c (ValS s) hmem_c)
      · have hge64 : 64 ≤ ValS s := by omega
        have hmod32 : ValS s % 32 = 5 ∨ ValS s % 32 = 13 ∨ ValS s % 32 = 21 ∨ ValS s % 32 = 29 := by rw [← hv', hv_m]; omega
        rcases hmod32 with hm0 | hm1 | hm2 | hm3
        · exact hno_mod hge64 (by rw [hm0]; decide)
        · exact hno_mod hge64 (by rw [hm1]; decide)
        · exact hno_mod hge64 (by rw [hm2]; decide)
        · exact hno_mod hge64 (by rw [hm3]; decide)
    · exfalso; have hv_m : ValS s' = 8 * u + 7 := by rw [valS_eq_two_mul_val_add_one hc', hs'_form]; simp [Val, evalFrom_append, evalFrom, evalSym, u]; omega
      by_cases hlt64 : ValS s < 64
      · have hmem_c : ValS s ∈ ([15, 23, 31, 39, 47, 55, 63] : List Nat) := by simp; omega
        have hsub_c : ∀ x ∈ ([15, 23, 31, 39, 47, 55, 63] : List Nat), x ∈ ([7, 11, 13, 15, 19, 21, 23, 27, 29, 31, 35, 37, 39, 43, 45, 47, 51, 53, 55, 59, 61, 63] : List Nat) := by decide
        exact hno_small (hsub_c (ValS s) hmem_c)
      · have hge64 : 64 ≤ ValS s := by omega
        have hmod32 : ValS s % 32 = 7 ∨ ValS s % 32 = 15 ∨ ValS s % 32 = 23 ∨ ValS s % 32 = 31 := by rw [← hv', hv_m]; omega
        rcases hmod32 with hm0 | hm1 | hm2 | hm3
        · exact hno_mod hge64 (by rw [hm0]; decide)
        · exact hno_mod hge64 (by rw [hm1]; decide)
        · exact hno_mod hge64 (by rw [hm2]; decide)
        · exact hno_mod hge64 (by rw [hm3]; decide)
  · have hlt : mid'.length < 2 := Nat.lt_of_not_le hlen
    by_cases hlen_eq : mid'.length = 0
    · have hnil : mid' = [] := List.eq_nil_of_length_eq_zero hlen_eq
      rw [hnil] at hs'_can
      have hv3 : ValS s' = 3 := by rw [hs'_can]; decide
      rw [hv'] at hv3; omega
    · have hlen_eq : mid'.length = 1 := by omega
      cases mid' with
      | nil => simp at hlen_eq
      | cons b0 r0 =>
      cases r0 with
      | cons _ _ => simp at hlen_eq
      | nil =>
      have h_b0 : b0 = .f ∨ b0 = .t := hbin b0 (by simp)
      rcases h_b0 with rfl | rfl
      · exfalso; have hvm : ValS s' = 5 := by rw [hs'_can]; decide
        rw [hv'] at hvm; omega
      · exfalso; have hvm : ValS s' = 7 := by rw [hs'_can]; decide
        exact hno_small (by rw [← hv', hvm]; decide)

theorem s14_C7_L0_S_without_1_2_convergent_certified (n : Nat) (hn : 3 ≤ n) (hodd : n % 2 = 1) (havoid : s14_C7_L0_S_without_1_2_Avoids n) :
    (∃ k : Nat, iterSyr k n = 3 ∨ iterSyr k n = 5) ∧ (∃ k : Nat, iterT k n = 1) := by
  have hwf := (terminatesOn_iff_wf s14_C7_L0_S_without_1_2_rules Canonical).mp (terminatesOn_of_sn s14_C7_L0_S_without_1_2_sn)
  obtain ⟨hc0, hv0⟩ := valS_toCanonicalS hn hodd
  have hacc0 : Acc (s14_StepsPlusFrom s14_C7_L0_S_without_1_2_rules (toCanonicalS n)) (toCanonicalS n) := s14_acc_stepsPlusFrom hc0 (hwf.apply (toCanonicalS n))
  have hrec : ∀ s, Acc (s14_StepsPlusFrom s14_C7_L0_S_without_1_2_rules (toCanonicalS n)) s →
      Canonical s → Steps s14_C7_L0_S_without_1_2_rules (toCanonicalS n) s → s14_C7_L0_S_without_1_2_Avoids (ValS s) →
      ∃ k : Nat, iterSyr k (ValS s) = 3 ∨ iterSyr k (ValS s) = 5 := by
    intro s hacc
    induction hacc with
    | intro s _ ih =>
      intro hc hs hav
      by_cases hv3 : ValS s = 3; · exact ⟨0, Or.inl hv3⟩
      by_cases hv5 : ValS s = 5; · exact ⟨0, Or.inr hv5⟩
      have hno_s := (hav 0).1; have hno_m := (hav 0).2
      simp only [iterSyr] at hno_s hno_m
      obtain ⟨s'', hplus, hc'', hv''⟩ := s14_C7_L0_S_without_1_2_exists_step hc ⟨hv3, hv5⟩ hno_s hno_m
      have hspf := s14_stepsPlusFrom_of_stepsPlus hs hplus
      have hav' : s14_C7_L0_S_without_1_2_Avoids (ValS s'') := fun k => by rw [hv'']; simpa [iterSyr] using hav (k + 1)
      obtain ⟨k', hk'⟩ := ih s'' hspf hc'' (s14_steps_of_stepsPlusFrom hspf) hav'
      exact ⟨k' + 1, by simp [iterSyr, ← hv'', hk']⟩
  have h35 := hrec (toCanonicalS n) hacc0 hc0 (Steps.refl _) (by rwa [hv0])
  rw [hv0] at h35
  obtain ⟨k, hk⟩ := h35
  exact ⟨⟨k, hk⟩, s14_iterT_one_of_iterSyr_35 hn hodd hk⟩

/-! ### `C7_L1b_S_without_1_and_3m8_15m16` -/

def s14_C7_L1b_S_without_1_and_3m8_15m16_rules : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] },
    { lhs := [Sym.f, Sym.t, Sym.t, Sym.rmark], rhs := [Sym.d1, Sym.f, Sym.t, Sym.rmark] },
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

def s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_rules : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

def s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_weak : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] },
    { lhs := [Sym.f, Sym.t, Sym.t, Sym.rmark], rhs := [Sym.d1, Sym.f, Sym.t, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

private theorem s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_rel_step {Sym : Type} {T S R W : SRS Sym}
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

def s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_cert_0 : ArcticRuleCert (Sym) where
  dim := 3
  interp :=
    fun
      | Sym.f => ([[(some 1), (some 0), none], [none, (some 1), none], [none, (some 0), none]], [none, none, none])
      | Sym.t => ([[(some 1), none, (some 0)], [(some 0), none, (some 0)], [none, (some 1), none]], [none, none, none])
      | Sym.d0 => ([[(some 2), (some 1), (some 2)], [(some 1), (some 0), (some 1)], [none, none, none]], [none, (some 1), (some 0)])
      | Sym.d1 => ([[(some 2), (some 3), (some 1)], [(some 1), (some 2), (some 0)], [none, none, none]], [none, (some 0), (some 0)])
      | Sym.d2 => ([[(some 2), (some 3), (some 2)], [(some 1), (some 2), (some 1)], [none, none, none]], [none, (some 0), (some 0)])
      | Sym.lmark => ([[none, (some 0), none], [none, none, none], [none, none, none]], [(some 0), none, none])
      | Sym.rmark => ([[(some 0), none, none], [(some 2), none, none], [none, none, none]], [none, (some 0), none])

def s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_T_0 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] }
  ]
def s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_R_1 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

theorem s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_step_0_rel : RelTopSN s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_T_0 (s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_R_1 ++ s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_weak) := by
  exact arctic_matrix_rel_top_sound s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_cert_0 allSyms s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_T_0 (s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_R_1 ++ s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_weak) allSyms_complete (by decide)

def s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_cert_1 : NatRuleCert (Sym) where
  dim := 2
  interp :=
    fun
      | Sym.f => ([[0, 0], [1, 0]], [0, 0])
      | Sym.t => ([[0, 0], [0, 0]], [1, 1])
      | Sym.d0 => ([[0, 0], [0, 0]], [0, 0])
      | Sym.d1 => ([[0, 0], [0, 0]], [0, 1])
      | Sym.d2 => ([[0, 0], [0, 0]], [1, 0])
      | Sym.lmark => ([[1, 1], [0, 0]], [0, 0])
      | Sym.rmark => ([[0, 0], [0, 0]], [0, 0])

def s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_T_1 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] }
  ]
def s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_R_2 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

theorem s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_step_1_rel : RelTopSN s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_T_1 (s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_R_2 ++ s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_weak) := by
  exact natural_matrix_rel_top_sound s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_cert_1 allSyms s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_T_1 (s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_R_2 ++ s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_weak) allSyms_complete (by decide)

def s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_cert_2 : NatRuleCert (Sym) where
  dim := 2
  interp :=
    fun
      | Sym.f => ([[0, 0], [0, 0]], [0, 0])
      | Sym.t => ([[0, 0], [0, 0]], [1, 0])
      | Sym.d0 => ([[0, 0], [0, 0]], [0, 0])
      | Sym.d1 => ([[0, 0], [0, 0]], [0, 0])
      | Sym.d2 => ([[0, 0], [0, 0]], [1, 0])
      | Sym.lmark => ([[1, 0], [0, 0]], [0, 0])
      | Sym.rmark => ([[0, 0], [0, 0]], [0, 0])

def s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_T_2 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]
def s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_R_3 : SRS Sym := []

theorem s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_step_2_rel : RelTopSN s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_T_2 (s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_R_3 ++ s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_weak) := by
  exact natural_matrix_rel_top_sound s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_cert_2 allSyms s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_T_2 (s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_R_3 ++ s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_weak) allSyms_complete (by decide)

private theorem s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_reltop_step {Sym : Type} {T S R W : SRS Sym} (hT : RelTopSN T (S ++ W))
    (hcov : ∀ r ∈ R, r ∈ T ∨ r ∈ S) (hSW : RelTopSN S W) : RelTopSN R W := by
  intro f hstep hinfR
  have hnot : ∀ {a b}, TopStep R a b → ¬ TopStep T a b → TopStep S a b := by
    intro a b hab hnt
    cases hab with | mk q r hr => rcases hcov r hr with h1 | h2; exact False.elim (hnt (TopStep.mk q r h1)); exact TopStep.mk q r h2
  have hsplitR : ∀ {a b}, TopStep R a b → TopStep T a b ∨ Step (S ++ W) a b := by
    intro a b hab
    cases hab with | mk q r hr => rcases hcov r hr with h1 | h2; exact Or.inl (TopStep.mk q r h1); exact Or.inr (Step.mk [] q r (List.mem_append_left W h2))
  have hsplit : ∀ i, TopStep T (f i) (f (i + 1)) ∨ Step (S ++ W) (f i) (f (i + 1)) := fun i => by
    rcases hstep i with hR | hW
    · exact hsplitR hR
    · exact Or.inr (Step.mono (fun _ hr => List.mem_append_right S hr) hW)
  classical
  by_cases hinfT : ∀ k, ∃ i, k ≤ i ∧ TopStep T (f i) (f (i + 1))
  · exact hT f hsplit hinfT
  · have hfin : ∃ k, ∀ i, k ≤ i → ¬ TopStep T (f i) (f (i + 1)) := Classical.byContradiction fun hn => hinfT fun k => Classical.byContradiction fun h0 => hn ⟨k, fun i hki h1 => h0 ⟨i, hki, h1⟩⟩
    obtain ⟨k, hk⟩ := hfin
    refine hSW (fun j => f (k + j)) (fun j => ?_) (fun m => ?_)
    · rcases hstep (k + j) with hR | hW; exact Or.inl (hnot hR (hk (k + j) (Nat.le_add_right k j))); exact Or.inr hW
    · obtain ⟨i, hki, hiR⟩ := hinfR (k + m)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hki
      refine ⟨m + d, Nat.le_add_right m d, ?_⟩; simpa [hd, Nat.add_assoc] using hnot hiR (hk i (Nat.le_trans (Nat.le_add_right k m) hki))
private theorem s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_reltop_empty : RelTopSN s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_R_3 s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_weak := fun _ _ hinf => by
  have hno : ∀ {a b}, TopStep s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_R_3 a b → False := fun h => by cases h with | mk _ _ hr => simp [s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_R_3] at hr
  obtain ⟨_, _, hi⟩ := hinf 0; exact hno hi
theorem s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_relTopSN_stage_2 : RelTopSN s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_R_2 s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_weak := s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_reltop_step s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_step_2_rel (by decide) s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_reltop_empty
theorem s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_relTopSN_stage_1 : RelTopSN s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_R_1 s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_weak := s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_reltop_step s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_step_1_rel (by decide) s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_relTopSN_stage_2
theorem s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_relTopSN : RelTopSN s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_rules s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_weak := s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_reltop_step s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_step_0_rel (by decide) s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_relTopSN_stage_1

def s14_C7_L1b_S_without_1_and_3m8_15m16_aux_rules : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] },
    { lhs := [Sym.f, Sym.t, Sym.t, Sym.rmark], rhs := [Sym.d1, Sym.f, Sym.t, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

def s14_C7_L1b_S_without_1_and_3m8_15m16_aux_cert_0 : NatRuleCert (Sym) where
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

def s14_C7_L1b_S_without_1_and_3m8_15m16_aux_T_0 : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] },
    { lhs := [Sym.f, Sym.t, Sym.t, Sym.rmark], rhs := [Sym.d1, Sym.f, Sym.t, Sym.rmark] }
  ]
def s14_C7_L1b_S_without_1_and_3m8_15m16_aux_R_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

theorem s14_C7_L1b_S_without_1_and_3m8_15m16_aux_step_0_rel : RelSN s14_C7_L1b_S_without_1_and_3m8_15m16_aux_T_0 s14_C7_L1b_S_without_1_and_3m8_15m16_aux_R_1 := by
  exact natural_matrix_rel_sound s14_C7_L1b_S_without_1_and_3m8_15m16_aux_cert_0 allSyms s14_C7_L1b_S_without_1_and_3m8_15m16_aux_T_0 s14_C7_L1b_S_without_1_and_3m8_15m16_aux_R_1 allSyms_complete (by decide)

def s14_C7_L1b_S_without_1_and_3m8_15m16_aux_cert_1 : NatRuleCert (Sym) where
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

def s14_C7_L1b_S_without_1_and_3m8_15m16_aux_T_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]
def s14_C7_L1b_S_without_1_and_3m8_15m16_aux_R_2 : SRS Sym := []

theorem s14_C7_L1b_S_without_1_and_3m8_15m16_aux_step_1_rel : RelSN s14_C7_L1b_S_without_1_and_3m8_15m16_aux_T_1 s14_C7_L1b_S_without_1_and_3m8_15m16_aux_R_2 := by
  exact natural_matrix_rel_sound s14_C7_L1b_S_without_1_and_3m8_15m16_aux_cert_1 allSyms s14_C7_L1b_S_without_1_and_3m8_15m16_aux_T_1 s14_C7_L1b_S_without_1_and_3m8_15m16_aux_R_2 allSyms_complete (by decide)

private theorem s14_C7_L1b_S_without_1_and_3m8_15m16_aux_empty_sn : SN s14_C7_L1b_S_without_1_and_3m8_15m16_aux_R_2 := by
  intro s0 _ ⟨f, _, hf⟩
  have hno : ∀ a b, Step s14_C7_L1b_S_without_1_and_3m8_15m16_aux_R_2 a b → False := fun _ _ ⟨_, _, _, hr⟩ => by simp [s14_C7_L1b_S_without_1_and_3m8_15m16_aux_R_2] at hr
  exact hno _ _ (hf 0)

theorem s14_C7_L1b_S_without_1_and_3m8_15m16_aux_sn_stage_1 : SN s14_C7_L1b_S_without_1_and_3m8_15m16_aux_R_1 := by
  exact relSN_rule_removal s14_C7_L1b_S_without_1_and_3m8_15m16_aux_step_1_rel (by decide) s14_C7_L1b_S_without_1_and_3m8_15m16_aux_empty_sn

theorem s14_C7_L1b_S_without_1_and_3m8_15m16_aux_sn : SN s14_C7_L1b_S_without_1_and_3m8_15m16_aux_rules := by
  exact relSN_rule_removal s14_C7_L1b_S_without_1_and_3m8_15m16_aux_step_0_rel (by decide) s14_C7_L1b_S_without_1_and_3m8_15m16_aux_sn_stage_1

theorem s14_C7_L1b_S_without_1_and_3m8_15m16_sn : SN s14_C7_L1b_S_without_1_and_3m8_15m16_rules := by
  have htermR : TerminatesOn s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_weak (SingleLeftDelim .lmark) := terminatesOn_of_sn (sn_mono (by decide) s14_C7_L1b_S_without_1_and_3m8_15m16_aux_sn)
  have hterm : TerminatesOn (s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_rules ++ s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_weak) (SingleLeftDelim .lmark) :=
    terminatesOn_left_delim_step s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_rules s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_weak s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_rules s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_weak
      (by decide) (fun _ h => h) (fun _ h => Or.inr h) s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_relTopSN htermR
  have hfull := sn_of_left_delim_check (delim := Sym.lmark) s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_rules s14_C7_L1b_S_without_1_and_3m8_15m16_rel_top_B_over_DA_weak
    (by decide) hterm (sn_mono (by decide) s14_C7_L1b_S_without_1_and_3m8_15m16_aux_sn)
  exact sn_mono (by decide) hfull

def s14_C7_L1b_S_without_1_and_3m8_15m16_Avoids (n : Nat) : Prop :=
  ∀ k : Nat,
    (iterSyr k n ∉ ([7, 11, 13, 15, 19, 21, 27, 29, 31, 35, 37, 43, 45, 47, 51, 53, 59, 61, 63] : List Nat)) ∧
    (64 ≤ iterSyr k n → (iterSyr k n) % 32 ∉ ([3, 5, 11, 13, 15, 19, 21, 27, 29, 31] : List Nat))

private theorem s14_C7_L1b_S_without_1_and_3m8_15m16_exists_step {s : List Sym}
    (hc : Canonical s) (hgt : ValS s ≠ 3 ∧ ValS s ≠ 5)
    (hno_small : ValS s ∉ ([7, 11, 13, 15, 19, 21, 27, 29, 31, 35, 37, 43, 45, 47, 51, 53, 59, 61, 63] : List Nat))
    (hno_mod : 64 ≤ ValS s → ValS s % 32 ∉ ([3, 5, 11, 13, 15, 19, 21, 27, 29, 31] : List Nat)) :
    ∃ s'', StepsPlus s14_C7_L1b_S_without_1_and_3m8_15m16_rules s s'' ∧ Canonical s'' ∧ ValS s'' = SyrStep (ValS s) := by
  have hX_sub : ∀ r ∈ X_rules, r ∈ s14_C7_L1b_S_without_1_and_3m8_15m16_rules := by
    intro r hr
    simp only [X_rules, A_rules, B_rules, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;> decide
  obtain ⟨s', hX, hnf⟩ := s14_exists_x_nf (s := s)
  have hc' : Canonical s' := canonical_steps_X hc hX
  have hv' : ValS s' = ValS s := by rw [valS_eq_two_mul_val_add_one hc', valS_eq_two_mul_val_add_one hc, s14_val_steps_X hX]
  have hc'_keep := hc'
  rcases hc'_keep with ⟨mid', hmid', hs'_can⟩
  have hbin : ∀ x ∈ mid', x = .f ∨ x = .t := s14_no_ternary_of_x_nf hmid' (hs'_can ▸ hnf)
  by_cases hlen : 3 ≤ mid'.length
  · obtain ⟨pre, suf, hsuf_len, hmid_eq⟩ := s14_snoc_k 3 hlen
    cases suf with
    | nil => simp at hsuf_len
    | cons b0 sr0 =>
    cases sr0 with
    | nil => simp at hsuf_len
    | cons b1 sr1 =>
    cases sr1 with
    | nil => simp at hsuf_len
    | cons b2 sr2 =>
    cases sr2 with
    | cons _ _ => simp at hsuf_len
    | nil =>
    have hpre_nodelim : ∀ x ∈ pre, x ≠ .lmark ∧ x ≠ .rmark := fun x hx => hmid' x (by rw [hmid_eq]; simp [hx])
    have h_b0 : b0 = .f ∨ b0 = .t := hbin b0 (by rw [hmid_eq]; simp)
    have h_b1 : b1 = .f ∨ b1 = .t := hbin b1 (by rw [hmid_eq]; simp)
    have h_b2 : b2 = .f ∨ b2 = .t := hbin b2 (by rw [hmid_eq]; simp)
    let u := evalFrom (.lmark :: pre) 1
    have hu_pos : 1 ≤ u := by simp only [u, evalFrom_cons, evalSym]; exact evalFrom_ge_one hpre_nodelim (by decide)
    have hs'_form : s' = (.lmark :: pre) ++ [b0, b1, b2, .rmark] := by rw [hs'_can, hmid_eq]; simp [List.append_assoc]
    rcases h_b0 with rfl | rfl <;> rcases h_b1 with rfl | rfl <;> rcases h_b2 with rfl | rfl
    · let s'' := (((.lmark :: pre) ++ [Sym.f]) ++ [Sym.d0, Sym.rmark])
      have hstep : Step s14_C7_L1b_S_without_1_and_3m8_15m16_rules s' s'' := by
        rw [hs'_form]
        simpa [s'', List.append_assoc] using Step.mk (R := s14_C7_L1b_S_without_1_and_3m8_15m16_rules) ((.lmark :: pre) ++ [Sym.f]) [] { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] } (by decide)
      have hc'' : Canonical s'' := ⟨pre ++ ([Sym.f] ++ [Sym.d0]), fun x hx => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, List.nil_append, or_false] at hx
        rcases hx with hp | hr
        · exact hpre_nodelim x hp
        · rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩, by simp [s'', List.append_assoc]⟩
      have hv'' : ValS s'' = SyrStep (ValS s) := by
        have h1 : ValS s' = 16 * u + 1 := by rw [valS_eq_two_mul_val_add_one hc', hs'_form]; simp [Val, evalFrom_append, evalFrom, evalSym, u]; omega
        have h2 : ValS s'' = 12 * u + 1 := by rw [valS_eq_two_mul_val_add_one hc'']; simp [s'', Val, evalFrom_append, evalFrom, evalSym, u]; try omega
        rw [← hv', h1, h2]; unfold SyrStep; simp [show (16 * u + 1) % 8 = 1 by omega, u]; try omega
      exact ⟨s'', (Steps.mono hX_sub hX).tail_to_stepsPlus hstep, hc'', hv''⟩
    · exfalso; have hv_m : ValS s' = 16 * u + 3 := by rw [valS_eq_two_mul_val_add_one hc', hs'_form]; simp [Val, evalFrom_append, evalFrom, evalSym, u]; omega
      by_cases hlt64 : ValS s < 64
      · have hmem_c : ValS s ∈ ([19, 35, 51] : List Nat) := by simp; omega
        have hsub_c : ∀ x ∈ ([19, 35, 51] : List Nat), x ∈ ([7, 11, 13, 15, 19, 21, 27, 29, 31, 35, 37, 43, 45, 47, 51, 53, 59, 61, 63] : List Nat) := by decide
        exact hno_small (hsub_c (ValS s) hmem_c)
      · have hge64 : 64 ≤ ValS s := by omega
        have hmod32 : ValS s % 32 = 3 ∨ ValS s % 32 = 19 := by rw [← hv', hv_m]; omega
        rcases hmod32 with hm0 | hm1
        · exact hno_mod hge64 (by rw [hm0]; decide)
        · exact hno_mod hge64 (by rw [hm1]; decide)
    · exfalso; have hv_m : ValS s' = 16 * u + 5 := by rw [valS_eq_two_mul_val_add_one hc', hs'_form]; simp [Val, evalFrom_append, evalFrom, evalSym, u]; omega
      by_cases hlt64 : ValS s < 64
      · have hmem_c : ValS s ∈ ([21, 37, 53] : List Nat) := by simp; omega
        have hsub_c : ∀ x ∈ ([21, 37, 53] : List Nat), x ∈ ([7, 11, 13, 15, 19, 21, 27, 29, 31, 35, 37, 43, 45, 47, 51, 53, 59, 61, 63] : List Nat) := by decide
        exact hno_small (hsub_c (ValS s) hmem_c)
      · have hge64 : 64 ≤ ValS s := by omega
        have hmod32 : ValS s % 32 = 5 ∨ ValS s % 32 = 21 := by rw [← hv', hv_m]; omega
        rcases hmod32 with hm0 | hm1
        · exact hno_mod hge64 (by rw [hm0]; decide)
        · exact hno_mod hge64 (by rw [hm1]; decide)
    · let s'' := ((.lmark :: pre) ++ [Sym.d1, Sym.f, Sym.t, Sym.rmark])
      have hstep : Step s14_C7_L1b_S_without_1_and_3m8_15m16_rules s' s'' := by
        rw [hs'_form]
        simpa [s'', List.append_assoc] using Step.mk (R := s14_C7_L1b_S_without_1_and_3m8_15m16_rules) (.lmark :: pre) [] { lhs := [Sym.f, Sym.t, Sym.t, Sym.rmark], rhs := [Sym.d1, Sym.f, Sym.t, Sym.rmark] } (by decide)
      have hc'' : Canonical s'' := ⟨pre ++ ([] ++ [Sym.d1, Sym.f, Sym.t]), fun x hx => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, List.nil_append, or_false] at hx
        rcases hx with hp | hr
        · exact hpre_nodelim x hp
        · rcases hr with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩, by simp [s'', List.append_assoc]⟩
      have hv'' : ValS s'' = SyrStep (ValS s) := by
        have h1 : ValS s' = 16 * u + 7 := by rw [valS_eq_two_mul_val_add_one hc', hs'_form]; simp [Val, evalFrom_append, evalFrom, evalSym, u]; omega
        have h2 : ValS s'' = 24 * u + 11 := by rw [valS_eq_two_mul_val_add_one hc'']; simp [s'', Val, evalFrom_append, evalFrom, evalSym, u]; try omega
        rw [← hv', h1, h2]; unfold SyrStep; simp [show (16 * u + 7) % 8 ≠ 1 by omega, show (16 * u + 7) % 8 ≠ 5 by omega, show (16 * u + 7) % 4 = 3 by omega, u]; try omega
      exact ⟨s'', (Steps.mono hX_sub hX).tail_to_stepsPlus hstep, hc'', hv''⟩
    · let s'' := (((.lmark :: pre) ++ [Sym.t]) ++ [Sym.d0, Sym.rmark])
      have hstep : Step s14_C7_L1b_S_without_1_and_3m8_15m16_rules s' s'' := by
        rw [hs'_form]
        simpa [s'', List.append_assoc] using Step.mk (R := s14_C7_L1b_S_without_1_and_3m8_15m16_rules) ((.lmark :: pre) ++ [Sym.t]) [] { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] } (by decide)
      have hc'' : Canonical s'' := ⟨pre ++ ([Sym.t] ++ [Sym.d0]), fun x hx => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, List.nil_append, or_false] at hx
        rcases hx with hp | hr
        · exact hpre_nodelim x hp
        · rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩, by simp [s'', List.append_assoc]⟩
      have hv'' : ValS s'' = SyrStep (ValS s) := by
        have h1 : ValS s' = 16 * u + 9 := by rw [valS_eq_two_mul_val_add_one hc', hs'_form]; simp [Val, evalFrom_append, evalFrom, evalSym, u]; omega
        have h2 : ValS s'' = 12 * u + 7 := by rw [valS_eq_two_mul_val_add_one hc'']; simp [s'', Val, evalFrom_append, evalFrom, evalSym, u]; try omega
        rw [← hv', h1, h2]; unfold SyrStep; simp [show (16 * u + 9) % 8 = 1 by omega, u]; try omega
      exact ⟨s'', (Steps.mono hX_sub hX).tail_to_stepsPlus hstep, hc'', hv''⟩
    · exfalso; have hv_m : ValS s' = 16 * u + 11 := by rw [valS_eq_two_mul_val_add_one hc', hs'_form]; simp [Val, evalFrom_append, evalFrom, evalSym, u]; omega
      by_cases hlt64 : ValS s < 64
      · have hmem_c : ValS s ∈ ([27, 43, 59] : List Nat) := by simp; omega
        have hsub_c : ∀ x ∈ ([27, 43, 59] : List Nat), x ∈ ([7, 11, 13, 15, 19, 21, 27, 29, 31, 35, 37, 43, 45, 47, 51, 53, 59, 61, 63] : List Nat) := by decide
        exact hno_small (hsub_c (ValS s) hmem_c)
      · have hge64 : 64 ≤ ValS s := by omega
        have hmod32 : ValS s % 32 = 11 ∨ ValS s % 32 = 27 := by rw [← hv', hv_m]; omega
        rcases hmod32 with hm0 | hm1
        · exact hno_mod hge64 (by rw [hm0]; decide)
        · exact hno_mod hge64 (by rw [hm1]; decide)
    · exfalso; have hv_m : ValS s' = 16 * u + 13 := by rw [valS_eq_two_mul_val_add_one hc', hs'_form]; simp [Val, evalFrom_append, evalFrom, evalSym, u]; omega
      by_cases hlt64 : ValS s < 64
      · have hmem_c : ValS s ∈ ([29, 45, 61] : List Nat) := by simp; omega
        have hsub_c : ∀ x ∈ ([29, 45, 61] : List Nat), x ∈ ([7, 11, 13, 15, 19, 21, 27, 29, 31, 35, 37, 43, 45, 47, 51, 53, 59, 61, 63] : List Nat) := by decide
        exact hno_small (hsub_c (ValS s) hmem_c)
      · have hge64 : 64 ≤ ValS s := by omega
        have hmod32 : ValS s % 32 = 13 ∨ ValS s % 32 = 29 := by rw [← hv', hv_m]; omega
        rcases hmod32 with hm0 | hm1
        · exact hno_mod hge64 (by rw [hm0]; decide)
        · exact hno_mod hge64 (by rw [hm1]; decide)
    · exfalso; have hv_m : ValS s' = 16 * u + 15 := by rw [valS_eq_two_mul_val_add_one hc', hs'_form]; simp [Val, evalFrom_append, evalFrom, evalSym, u]; omega
      by_cases hlt64 : ValS s < 64
      · have hmem_c : ValS s ∈ ([31, 47, 63] : List Nat) := by simp; omega
        have hsub_c : ∀ x ∈ ([31, 47, 63] : List Nat), x ∈ ([7, 11, 13, 15, 19, 21, 27, 29, 31, 35, 37, 43, 45, 47, 51, 53, 59, 61, 63] : List Nat) := by decide
        exact hno_small (hsub_c (ValS s) hmem_c)
      · have hge64 : 64 ≤ ValS s := by omega
        have hmod32 : ValS s % 32 = 15 ∨ ValS s % 32 = 31 := by rw [← hv', hv_m]; omega
        rcases hmod32 with hm0 | hm1
        · exact hno_mod hge64 (by rw [hm0]; decide)
        · exact hno_mod hge64 (by rw [hm1]; decide)
  · have hlt : mid'.length < 3 := Nat.lt_of_not_le hlen
    by_cases hlen_eq : mid'.length = 0
    · have hnil : mid' = [] := List.eq_nil_of_length_eq_zero hlen_eq
      rw [hnil] at hs'_can
      have hv3 : ValS s' = 3 := by rw [hs'_can]; decide
      rw [hv'] at hv3; omega
    ·
      by_cases hlen_eq : mid'.length = 1
      · cases mid' with
        | nil => simp at hlen_eq
        | cons b0 r0 =>
        cases r0 with
        | cons _ _ => simp at hlen_eq
        | nil =>
        have h_b0 : b0 = .f ∨ b0 = .t := hbin b0 (by simp)
        rcases h_b0 with rfl | rfl
        · exfalso; have hvm : ValS s' = 5 := by rw [hs'_can]; decide
          rw [hv'] at hvm; omega
        · exfalso; have hvm : ValS s' = 7 := by rw [hs'_can]; decide
          exact hno_small (by rw [← hv', hvm]; decide)
      · have hlen_eq : mid'.length = 2 := by omega
        cases mid' with
        | nil => simp at hlen_eq
        | cons b0 r0 =>
        cases r0 with
        | nil => simp at hlen_eq
        | cons b1 r1 =>
        cases r1 with
        | cons _ _ => simp at hlen_eq
        | nil =>
        have h_b0 : b0 = .f ∨ b0 = .t := hbin b0 (by simp)
        have h_b1 : b1 = .f ∨ b1 = .t := hbin b1 (by simp)
        rcases h_b0 with rfl | rfl <;> rcases h_b1 with rfl | rfl
        · refine ⟨([.lmark] ++ [Sym.d0, Sym.rmark]), (Steps.mono hX_sub hX).tail_to_stepsPlus ?_, ?_, ?_⟩
          · rw [hs'_can]; exact Step.mk (R := s14_C7_L1b_S_without_1_and_3m8_15m16_rules) [.lmark] [] { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] } (by decide)
          · refine ⟨[] ++ [Sym.d0], ?_, by decide⟩
            intro z hz; simp at hz; rcases hz with rfl <;> decide
          · have hv1 : ValS s' = 9 := by rw [hs'_can]; decide
            have hv2 : ValS ([.lmark] ++ [Sym.d0, Sym.rmark]) = SyrStep 9 := by decide
            rw [← hv', hv1, hv2]
        · exfalso; have hvm : ValS s' = 11 := by rw [hs'_can]; decide
          exact hno_small (by rw [← hv', hvm]; decide)
        · exfalso; have hvm : ValS s' = 13 := by rw [hs'_can]; decide
          exact hno_small (by rw [← hv', hvm]; decide)
        · exfalso; have hvm : ValS s' = 15 := by rw [hs'_can]; decide
          exact hno_small (by rw [← hv', hvm]; decide)

theorem s14_C7_L1b_S_without_1_and_3m8_15m16_convergent_certified (n : Nat) (hn : 3 ≤ n) (hodd : n % 2 = 1) (havoid : s14_C7_L1b_S_without_1_and_3m8_15m16_Avoids n) :
    (∃ k : Nat, iterSyr k n = 3 ∨ iterSyr k n = 5) ∧ (∃ k : Nat, iterT k n = 1) := by
  have hwf := (terminatesOn_iff_wf s14_C7_L1b_S_without_1_and_3m8_15m16_rules Canonical).mp (terminatesOn_of_sn s14_C7_L1b_S_without_1_and_3m8_15m16_sn)
  obtain ⟨hc0, hv0⟩ := valS_toCanonicalS hn hodd
  have hacc0 : Acc (s14_StepsPlusFrom s14_C7_L1b_S_without_1_and_3m8_15m16_rules (toCanonicalS n)) (toCanonicalS n) := s14_acc_stepsPlusFrom hc0 (hwf.apply (toCanonicalS n))
  have hrec : ∀ s, Acc (s14_StepsPlusFrom s14_C7_L1b_S_without_1_and_3m8_15m16_rules (toCanonicalS n)) s →
      Canonical s → Steps s14_C7_L1b_S_without_1_and_3m8_15m16_rules (toCanonicalS n) s → s14_C7_L1b_S_without_1_and_3m8_15m16_Avoids (ValS s) →
      ∃ k : Nat, iterSyr k (ValS s) = 3 ∨ iterSyr k (ValS s) = 5 := by
    intro s hacc
    induction hacc with
    | intro s _ ih =>
      intro hc hs hav
      by_cases hv3 : ValS s = 3; · exact ⟨0, Or.inl hv3⟩
      by_cases hv5 : ValS s = 5; · exact ⟨0, Or.inr hv5⟩
      have hno_s := (hav 0).1; have hno_m := (hav 0).2
      simp only [iterSyr] at hno_s hno_m
      obtain ⟨s'', hplus, hc'', hv''⟩ := s14_C7_L1b_S_without_1_and_3m8_15m16_exists_step hc ⟨hv3, hv5⟩ hno_s hno_m
      have hspf := s14_stepsPlusFrom_of_stepsPlus hs hplus
      have hav' : s14_C7_L1b_S_without_1_and_3m8_15m16_Avoids (ValS s'') := fun k => by rw [hv'']; simpa [iterSyr] using hav (k + 1)
      obtain ⟨k', hk'⟩ := ih s'' hspf hc'' (s14_steps_of_stepsPlusFrom hspf) hav'
      exact ⟨k' + 1, by simp [iterSyr, ← hv'', hk']⟩
  have h35 := hrec (toCanonicalS n) hacc0 hc0 (Steps.refl _) (by rwa [hv0])
  rw [hv0] at h35
  obtain ⟨k, hk⟩ := h35
  exact ⟨⟨k, hk⟩, s14_iterT_one_of_iterSyr_35 hn hodd hk⟩

end CollatzResearch
