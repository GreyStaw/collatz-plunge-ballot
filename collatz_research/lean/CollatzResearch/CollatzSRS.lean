import CollatzResearch.Core
import CollatzResearch.SRSCore
import CollatzResearch.MatrixInterpretation

/-!
# Mixed Binary–Ternary String Rewriting System for the Collatz Map (`CollatzSRS.lean`)

Pure `Init` Lean `v4.14.0` formalization of Yolcu–Aaronson–Heule (`arXiv:2105.14697v3`,
§3.2, §4.1–§4.5, Appendix A):
1. Alphabet `Sym` (`f, t, d0, d1, d2, lmark, rmark`), `allSyms`, and rule groups
   `DT_rules`, `A_rules`, `B_rules`, `X_rules`, `T_rules`, plus weakened / modular systems
   (`W'_rules`, `F_rules`, `CEven4_rules`, `TOdd4_rules`, `CEven8_rules`, `TOdd8_rules`).
2. Mixed binary–ternary semantics (`evalSym`, `evalFrom`, `Val`, `Canonical`) and
   simulation lemmas (`val_step_X`, `val_step_DT`, `val_eq_one_nf`, `exists_step_of_gt_one`).
3. Termination equivalence:
   - `collatz_of_terminatesOn_canonical` and `collatz_of_sn_T`
   - Lemma 3.15 (`sn_T_minus_B`, `sn_T_minus_DT`) via 1D `NatRuleCert` + `decide`
   - Lemma 3.16 (`sn_T_of_terminatesOn_canonical`) via delimiter block-splitting
   - Theorem 3.17 (`sn_T_iff_collatz : SN T_rules ↔ CollatzConjecture`)
   - Lemma 3.18 (`relSN_B_of_relTopSN`, `relSN_DT_rev_of_relTopSN_rev`).
4. Weakened systems & arithmetic bridges:
   - `w_convergent_of_sn_W' : SN W'_rules → WConvergent`
   - `farkas_convergent_of_sn_F : SN F_rules → FConvergent`
   - `T \ {r}` rule-avoidance bridges and `CEven4` / `TOdd4` bridges.
5. Nonterminating control systems with explicit cycles and no-certificate theorems:
   - `TMinus_SRS` (`3n - 1`) with 7-step cycle `tminus_cycle_5` at `Val = 5`
   - `FiveNPlus1_SRS` (`5n + 1`, `Sym5`, 17 rules) with 21-step cycle `fiveNPlus1_cycle_13` at `Val = 13`.
-/

namespace CollatzResearch

/-! ## 1. Alphabet and Mixed-Base Rewriting Systems -/

/-- Symbols of the mixed binary–ternary Collatz SRS `T`:
    `f, t` = binary `0_2, 1_2`; `d0, d1, d2` = ternary `0_3, 1_3, 2_3`;
    `lmark` = `◁`; `rmark` = `▷`. -/
inductive Sym : Type
  | f | t | d0 | d1 | d2 | lmark | rmark
  deriving DecidableEq, Repr

/-- Exhaustive list of all symbols in `Sym`. -/
def allSyms : List Sym :=
  [.f, .t, .d0, .d1, .d2, .lmark, .rmark]

theorem allSyms_complete (σ : Sym) : σ ∈ allSyms := by
  cases σ <;> decide

/-- Dynamic rules `DT` encoding one step of the compressed Collatz map `T`. -/
def DT_rules : SRS Sym :=
  [ { lhs := [.f, .rmark], rhs := [.rmark] }
  , { lhs := [.t, .rmark], rhs := [.d2, .rmark] }
  ]

/-- Auxiliary swap rules `A` pushing binary digits rightward past ternary digits. -/
def A_rules : SRS Sym :=
  [ { lhs := [.f, .d0], rhs := [.d0, .f] }
  , { lhs := [.f, .d1], rhs := [.d0, .t] }
  , { lhs := [.f, .d2], rhs := [.d1, .f] }
  , { lhs := [.t, .d0], rhs := [.d1, .t] }
  , { lhs := [.t, .d1], rhs := [.d2, .f] }
  , { lhs := [.t, .d2], rhs := [.d2, .t] }
  ]

/-- Left-boundary rules `B` expanding ternary digits immediately after `◁`. -/
def B_rules : SRS Sym :=
  [ { lhs := [.lmark, .d0], rhs := [.lmark, .t] }
  , { lhs := [.lmark, .d1], rhs := [.lmark, .f, .f] }
  , { lhs := [.lmark, .d2], rhs := [.lmark, .f, .t] }
  ]

/-- Value-preserving auxiliary system `X = A ∪ B`. -/
def X_rules : SRS Sym := A_rules ++ B_rules

/-- Full 11-rule mixed-base Collatz SRS `T = DT ∪ X`. -/
def T_rules : SRS Sym := DT_rules ++ X_rules

/-- Weakened system `W' = {f▷ → 0▷} ∪ X` (YAH §4.1). -/
def DW'_rules : SRS Sym :=
  [ { lhs := [.f, .rmark], rhs := [.d0, .rmark] } ]

def W'_rules : SRS Sym := DW'_rules ++ X_rules

/-- Dynamic rules `DF` for Farkas' variant `F` (YAH §4.2). -/
def DF_rules : SRS Sym :=
  [ { lhs := [.d1, .rmark], rhs := [.rmark] }
  , { lhs := [.d0, .f, .rmark], rhs := [.d0, .rmark] }
  , { lhs := [.d1, .f, .rmark], rhs := [.d1, .rmark] }
  , { lhs := [.d1, .t, .rmark], rhs := [.d1, .d2, .rmark] }
  , { lhs := [.d2, .t, .rmark], rhs := [.d2, .d2, .rmark] }
  ]

/-- 14-rule SRS `F = DF ∪ X` for Farkas' variant (YAH §4.2). -/
def F_rules : SRS Sym := DF_rules ++ X_rules

/-- Dynamic rules `DEven/4` for `C` modulo 4 (YAH §4.5). -/
def DEven4_rules : SRS Sym :=
  [ { lhs := [.f, .f, .rmark], rhs := [.f, .rmark] }
  , { lhs := [.t, .f, .rmark], rhs := [.t, .rmark] }
  , { lhs := [.t, .rmark], rhs := [.d2, .f, .rmark] }
  ]

def CEven4_rules : SRS Sym := DEven4_rules ++ X_rules

/-- Dynamic rules `DOdd/4` for `T` modulo 4 (YAH §4.5). -/
def DOdd4_rules : SRS Sym :=
  [ { lhs := [.f, .rmark], rhs := [.rmark] }
  , { lhs := [.f, .t, .rmark], rhs := [.d1, .f, .rmark] }
  , { lhs := [.t, .t, .rmark], rhs := [.d2, .t, .rmark] }
  ]

def TOdd4_rules : SRS Sym := DOdd4_rules ++ X_rules

/-- Dynamic rules `DEven/8` for `C` modulo 8 (YAH §4.5). -/
def DEven8_rules : SRS Sym :=
  [ { lhs := [.f, .f, .f, .rmark], rhs := [.f, .f, .rmark] }
  , { lhs := [.f, .t, .f, .rmark], rhs := [.f, .t, .rmark] }
  , { lhs := [.t, .f, .f, .rmark], rhs := [.t, .f, .rmark] }
  , { lhs := [.t, .t, .f, .rmark], rhs := [.t, .t, .rmark] }
  , { lhs := [.t, .rmark], rhs := [.d2, .f, .rmark] }
  ]

def CEven8_rules : SRS Sym := DEven8_rules ++ X_rules

/-- Dynamic rules `DOdd/8` for `T` modulo 8 (YAH §4.5). -/
def DOdd8_rules : SRS Sym :=
  [ { lhs := [.f, .rmark], rhs := [.rmark] }
  , { lhs := [.f, .f, .t, .rmark], rhs := [.d0, .t, .f, .rmark] }
  , { lhs := [.f, .t, .t, .rmark], rhs := [.d1, .f, .t, .rmark] }
  , { lhs := [.t, .f, .t, .rmark], rhs := [.d2, .f, .f, .rmark] }
  , { lhs := [.t, .t, .t, .rmark], rhs := [.d2, .t, .t, .rmark] }
  ]

def TOdd8_rules : SRS Sym := DOdd8_rules ++ X_rules

/-! ## 2. Basic List Helpers, Semantics, and Canonical Form -/

private theorem step_elim {α : Type} {R : SRS α} {s t : List α} (h : Step R s t) :
    ∃ p q r, r ∈ R ∧ s = p ++ r.lhs ++ q ∧ t = p ++ r.rhs ++ q := by
  cases h with
  | mk p q r hr => exact ⟨p, q, r, hr, rfl, rfl⟩

private theorem append_singleton_inj {α : Type} {xs ys : List α} {a b : α}
    (h : xs ++ [a] = ys ++ [b]) : xs = ys ∧ a = b := by
  have hrev := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append] at hrev
  injection hrev with hab hxy
  exact ⟨List.reverse_inj.mp hxy, hab⟩

private theorem exists_snoc_of_ne_nil {α : Type} {l : List α} (h : l ≠ []) :
    ∃ l' c, l = l' ++ [c] := by
  cases hr : l.reverse with
  | nil =>
    exfalso
    apply h
    have := congrArg List.reverse hr
    simpa using this
  | cons c lr =>
    refine ⟨lr.reverse, c, ?_⟩
    have := congrArg List.reverse hr
    simpa using this

private theorem mem_append_singleton_right {α : Type} {a b : α} {xs : List α}
    (h : xs ++ [a] = [b]) : xs = [] ∧ a = b := by
  have h0 : xs ++ [a] = [] ++ [b] := by simpa using h
  exact append_singleton_inj h0

/-- Functional action of a single symbol on `Nat`. -/
def evalSym : Sym → Nat → Nat
  | .f, x => 2 * x
  | .t, x => 2 * x + 1
  | .d0, x => 3 * x
  | .d1, x => 3 * x + 1
  | .d2, x => 3 * x + 2
  | .lmark, _ => 1
  | .rmark, x => x

/-- Evaluate a string `s` starting from initial accumulator `x`. -/
def evalFrom (s : List Sym) (x : Nat) : Nat :=
  s.foldl (fun acc σ => evalSym σ acc) x

/-- Mixed-base integer value `Val(s)` of a string `s` (YAH (7)–(8)). -/
def Val (s : List Sym) : Nat :=
  evalFrom s 1

/-- Canonical representation `◁ (f|t|0|1|2)* ▷`. -/
def Canonical (s : List Sym) : Prop :=
  ∃ mid : List Sym, (∀ x ∈ mid, x ≠ .lmark ∧ x ≠ .rmark) ∧ s = .lmark :: mid ++ [.rmark]

theorem evalFrom_append (p q : List Sym) (x : Nat) :
    evalFrom (p ++ q) x = evalFrom q (evalFrom p x) := by
  simp [evalFrom, List.foldl_append]

theorem evalFrom_cons (σ : Sym) (s : List Sym) (x : Nat) :
    evalFrom (σ :: s) x = evalFrom s (evalSym σ x) :=
  rfl

theorem evalSym_ge_two {σ : Sym} (h1 : σ ≠ .lmark) (h2 : σ ≠ .rmark) {x : Nat} (hx : 1 ≤ x) :
    2 ≤ evalSym σ x := by
  cases σ <;> simp_all [evalSym] <;> omega

theorem evalFrom_ge_one {s : List Sym} (hs : ∀ σ ∈ s, σ ≠ .lmark ∧ σ ≠ .rmark)
    {x : Nat} (hx : 1 ≤ x) : 1 ≤ evalFrom s x := by
  induction s generalizing x with
  | nil => exact hx
  | cons σ s ih =>
    have hσ := hs σ (by simp)
    have hx' : 1 ≤ evalSym σ x := Nat.le_trans (by decide) (evalSym_ge_two hσ.1 hσ.2 hx)
    exact ih (fun y hy => hs y (by simp [hy])) hx'

theorem evalFrom_ge_two {s : List Sym} (hs : ∀ σ ∈ s, σ ≠ .lmark ∧ σ ≠ .rmark)
    (hne : s ≠ []) {x : Nat} (hx : 1 ≤ x) : 2 ≤ evalFrom s x := by
  cases s with
  | nil => exact False.elim (hne rfl)
  | cons σ s' =>
    have hσ := hs σ (by simp)
    have hge2 : 2 ≤ evalSym σ x := evalSym_ge_two hσ.1 hσ.2 hx
    have hs' : ∀ y ∈ s', y ≠ .lmark ∧ y ≠ .rmark := fun y hy => hs y (by simp [hy])
    clear hne hσ
    have hmono : ∀ (u : List Sym), (∀ y ∈ u, y ≠ .lmark ∧ y ≠ .rmark) →
        ∀ a, 2 ≤ a → 2 ≤ evalFrom u a := by
      intro u hu
      induction u with
      | nil => intro a ha; exact ha
      | cons z zs ihz =>
        intro a ha
        have hz := hu z (by simp)
        have hza : 2 ≤ evalSym z a :=
          evalSym_ge_two hz.1 hz.2 (Nat.le_trans (by decide) ha)
        exact ihz (fun y hy => hu y (by simp [hy])) _ hza
    exact hmono s' hs' _ hge2

theorem val_canonical_pos {s : List Sym} (hc : Canonical s) : 1 ≤ Val s := by
  rcases hc with ⟨mid, hmid, rfl⟩
  simp only [Val, evalFrom_cons, evalSym, evalFrom_append]
  exact evalFrom_ge_one hmid (by decide)

theorem evalFrom_rule_X {r : Rule Sym} (hr : r ∈ X_rules) (x : Nat) :
    evalFrom r.lhs x = evalFrom r.rhs x := by
  simp only [X_rules, A_rules, B_rules, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;>
    simp [evalFrom, evalSym] <;> omega

/-- Auxiliary rules `X = A ∪ B` preserve `Val` on all strings. -/
theorem val_step_X {s t : List Sym} (h : Step X_rules s t) : Val t = Val s := by
  obtain ⟨p, q, r, hr, rfl, rfl⟩ := step_elim h
  simp only [Val, evalFrom_append]
  rw [evalFrom_rule_X hr]

private theorem val_steps_X {s t : List Sym} (h : Steps X_rules s t) : Val t = Val s := by
  induction h with
  | refl => rfl
  | tail _ hst ih => rw [val_step_X hst, ih]

/-- Helper: if `Sym.lmark :: mid ++ [Sym.rmark] = (p ++ pre) ++ [Sym.rmark] ++ q` where
    no element of `mid` is `.rmark`, then `q = []`. -/
private theorem suffix_eq_nil_of_rmark {mid p pre q : List Sym}
    (hmid : ∀ z ∈ mid, z ≠ .lmark ∧ z ≠ .rmark)
    (heq : Sym.lmark :: mid ++ [Sym.rmark] = p ++ (pre ++ [Sym.rmark]) ++ q) : q = [] := by
  cases q with
  | nil => rfl
  | cons a q' =>
    exfalso
    obtain ⟨q'', c, hqc⟩ := exists_snoc_of_ne_nil (List.cons_ne_nil a q')
    have heq' : (Sym.lmark :: mid) ++ [Sym.rmark] =
        (p ++ pre ++ [Sym.rmark] ++ q'') ++ [c] := by
      simpa [List.append_assoc, hqc] using heq
    have hfront := (append_singleton_inj heq').1
    have hmem : Sym.rmark ∈ Sym.lmark :: mid := by
      rw [hfront]
      simp
    simp only [List.mem_cons] at hmem
    rcases hmem with hlm | hrm
    · cases hlm
    · exact (hmid .rmark hrm).2 rfl

/-- Dynamic rules `DT` apply `CollatzResearch.T` on canonical strings. -/
theorem val_step_DT {s t : List Sym} (hc : Canonical s) (h : Step DT_rules s t) :
    Val t = T (Val s) := by
  rcases hc with ⟨mid, hmid, hs⟩
  obtain ⟨p, q, r, hr, hs_eq, ht_eq⟩ := step_elim h
  have h_eq : Sym.lmark :: mid ++ [Sym.rmark] = p ++ r.lhs ++ q := hs.symm.trans hs_eq
  simp only [DT_rules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · have hq : q = [] := suffix_eq_nil_of_rmark (pre := [.f]) hmid h_eq
    subst hq
    rw [ht_eq, hs_eq]
    simp only [List.append_nil, Val, evalFrom_append, evalFrom_cons, evalSym]
    exact (T_even (evalFrom p 1)).symm
  · have hq : q = [] := suffix_eq_nil_of_rmark (pre := [.t]) hmid h_eq
    subst hq
    rw [ht_eq, hs_eq]
    simp only [List.append_nil, Val, evalFrom_append, evalFrom_cons, evalSym]
    exact (T_odd (evalFrom p 1)).symm

private theorem canonical_of_parts {p mid' q : List Sym}
    (h1 : ∀ z ∈ p, z ≠ .lmark ∧ z ≠ .rmark)
    (h2 : ∀ z ∈ mid', z ≠ .lmark ∧ z ≠ .rmark)
    (h3 : ∀ z ∈ q, z ≠ .lmark ∧ z ≠ .rmark) :
    Canonical (.lmark :: (p ++ mid' ++ q) ++ [.rmark]) := by
  refine ⟨p ++ mid' ++ q, ?_, rfl⟩
  intro z hz
  simp only [List.mem_append] at hz
  rcases hz with (hp | hm) | hq
  · exact h1 z hp
  · exact h2 z hm
  · exact h3 z hq

private theorem p_ne_nil_of_head_ne_lmark {mid p q : List Sym} {a : Sym} {rest : List Sym}
    (ha : a ≠ .lmark)
    (h_eq : Sym.lmark :: mid ++ [Sym.rmark] = p ++ (a :: rest) ++ q) :
    ∃ p', p = .lmark :: p' := by
  cases p with
  | nil =>
    simp at h_eq
    exact False.elim (ha h_eq.1.symm)
  | cons x p' =>
    simp at h_eq
    exact ⟨p', by rw [h_eq.1]⟩

private theorem p_eq_nil_of_head_lmark {mid p q : List Sym} {rest : List Sym}
    (hmid : ∀ z ∈ mid, z ≠ .lmark ∧ z ≠ .rmark)
    (h_eq : Sym.lmark :: mid ++ [Sym.rmark] = p ++ (.lmark :: rest) ++ q) : p = [] := by
  cases p with
  | nil => rfl
  | cons x p' =>
    exfalso
    simp only [List.cons_append] at h_eq
    injection h_eq with _ htail
    have hmem : Sym.lmark ∈ mid ++ [Sym.rmark] := by
      rw [htail]
      simp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hm | hrm
    · exact (hmid .lmark hm).1 rfl
    · cases hrm

private theorem mem_A_shape {r : Rule Sym} (hr : r ∈ A_rules) :
    (∃ a b, r.lhs = [a, b] ∧ a ≠ .lmark ∧ b ≠ .rmark) ∧
    (∀ z ∈ r.rhs, z ≠ .lmark ∧ z ≠ .rmark) := by
  simp only [A_rules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨⟨_, _, rfl, by decide, by decide⟩, fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> exact ⟨by decide, by decide⟩⟩

private theorem mem_B_shape {r : Rule Sym} (hr : r ∈ B_rules) :
    (∃ d, r.lhs = [.lmark, d] ∧ d ≠ .rmark) ∧
    (∃ rest, r.rhs = .lmark :: rest ∧ ∀ z ∈ rest, z ≠ .lmark ∧ z ≠ .rmark) := by
  simp only [B_rules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨⟨.d0, rfl, by decide⟩, ⟨[.t], rfl, fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      subst hz; exact ⟨by decide, by decide⟩⟩⟩
  · exact ⟨⟨.d1, rfl, by decide⟩, ⟨[.f, .f], rfl, fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> exact ⟨by decide, by decide⟩⟩⟩
  · exact ⟨⟨.d2, rfl, by decide⟩, ⟨[.f, .t], rfl, fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> exact ⟨by decide, by decide⟩⟩⟩

private theorem canonical_step_A_or_B {s t : List Sym} (hc : Canonical s)
    (h : Step X_rules s t) : Canonical t := by
  rcases hc with ⟨mid, hmid, hs⟩
  obtain ⟨p, q, r, hr, hs_eq, ht_eq⟩ := step_elim h
  have h_eq : Sym.lmark :: mid ++ [Sym.rmark] = p ++ r.lhs ++ q := hs.symm.trans hs_eq
  simp only [X_rules, List.mem_append] at hr
  rcases hr with hrA | hrB
  · obtain ⟨⟨a, b, hlhs, ha, hb⟩, hrhs⟩ := mem_A_shape hrA
    rw [hlhs] at h_eq
    obtain ⟨p', rfl⟩ := p_ne_nil_of_head_ne_lmark ha h_eq
    have hq_ne : q ≠ [] := by
      intro hq0
      subst hq0
      have h_eq' : (Sym.lmark :: mid) ++ [Sym.rmark] = (Sym.lmark :: p' ++ [a]) ++ [b] := by
        simpa [List.append_assoc] using h_eq
      exact hb (append_singleton_inj h_eq').2.symm
    obtain ⟨q', c, hq⟩ := exists_snoc_of_ne_nil hq_ne
    subst hq
    have h_eq' : (Sym.lmark :: mid) ++ [Sym.rmark] =
        (Sym.lmark :: (p' ++ [a, b] ++ q')) ++ [c] := by
      simpa [List.append_assoc] using h_eq
    obtain ⟨hfront, hc_eq⟩ := append_singleton_inj h_eq'
    subst hc_eq
    have hmid_eq : mid = p' ++ [a, b] ++ q' := by
      injection hfront
    have hp' : ∀ z ∈ p', z ≠ .lmark ∧ z ≠ .rmark := fun z hz =>
      hmid z (by rw [hmid_eq]; simp [hz])
    have hq' : ∀ z ∈ q', z ≠ .lmark ∧ z ≠ .rmark := fun z hz =>
      hmid z (by rw [hmid_eq]; simp [hz])
    have ht : t = .lmark :: (p' ++ r.rhs ++ q') ++ [.rmark] := by
      rw [ht_eq]
      simp [List.append_assoc]
    rw [ht]
    exact canonical_of_parts hp' hrhs hq'
  · obtain ⟨⟨d, hlhs, hd⟩, ⟨rest, hrhs, hrest⟩⟩ := mem_B_shape hrB
    rw [hlhs] at h_eq
    have hp0 : p = [] := p_eq_nil_of_head_lmark hmid h_eq
    subst hp0
    simp only [List.nil_append, List.cons_append] at h_eq
    injection h_eq with _ hmid_tail
    have hq_ne : q ≠ [] := by
      intro hq0
      subst hq0
      have h_eq' : mid ++ [Sym.rmark] = [] ++ [d] := by simpa using hmid_tail
      exact hd (append_singleton_inj h_eq').2.symm
    obtain ⟨q', c, hq⟩ := exists_snoc_of_ne_nil hq_ne
    subst hq
    have hmid_tail' : mid ++ [Sym.rmark] = (d :: q') ++ [c] := by
      simpa [List.append_assoc] using hmid_tail
    obtain ⟨hmid_eq, hc_eq⟩ := append_singleton_inj hmid_tail'
    subst hc_eq
    have hq' : ∀ z ∈ q', z ≠ .lmark ∧ z ≠ .rmark := fun z hz =>
      hmid z (by rw [hmid_eq]; simp [hz])
    have ht : t = .lmark :: (rest ++ q') ++ [.rmark] := by
      rw [ht_eq, hrhs]
      simp [List.append_assoc]
    rw [ht]
    exact canonical_of_parts (fun _ h => False.elim (List.not_mem_nil _ h)) hrest hq'

theorem canonical_step_DT {s t : List Sym} (hc : Canonical s) (h : Step DT_rules s t) :
    Canonical t := by
  rcases hc with ⟨mid, hmid, hs⟩
  obtain ⟨p, q, r, hr, hs_eq, ht_eq⟩ := step_elim h
  have h_eq : Sym.lmark :: mid ++ [Sym.rmark] = p ++ r.lhs ++ q := hs.symm.trans hs_eq
  simp only [DT_rules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · have hq : q = [] := suffix_eq_nil_of_rmark (pre := [.f]) hmid h_eq
    subst hq
    obtain ⟨p', rfl⟩ := p_ne_nil_of_head_ne_lmark (by decide : Sym.f ≠ .lmark)
      (by simpa [List.append_assoc] using h_eq :
        Sym.lmark :: mid ++ [Sym.rmark] = p ++ (.f :: [.rmark]) ++ [])
    have h_eq' : (Sym.lmark :: mid) ++ [Sym.rmark] = (Sym.lmark :: (p' ++ [.f])) ++ [Sym.rmark] := by
      simpa [List.append_assoc] using h_eq
    have hfront := (append_singleton_inj h_eq').1
    have hmid_eq : mid = p' ++ [.f] := by injection hfront
    have hp' : ∀ z ∈ p', z ≠ .lmark ∧ z ≠ .rmark := fun z hz =>
      hmid z (by rw [hmid_eq]; simp [hz])
    have ht : t = .lmark :: p' ++ [.rmark] := by
      rw [ht_eq]; simp [List.append_assoc]
    exact ⟨p', hp', ht⟩
  · have hq : q = [] := suffix_eq_nil_of_rmark (pre := [.t]) hmid h_eq
    subst hq
    obtain ⟨p', rfl⟩ := p_ne_nil_of_head_ne_lmark (by decide : Sym.t ≠ .lmark)
      (by simpa [List.append_assoc] using h_eq :
        Sym.lmark :: mid ++ [Sym.rmark] = p ++ (.t :: [.rmark]) ++ [])
    have h_eq' : (Sym.lmark :: mid) ++ [Sym.rmark] = (Sym.lmark :: (p' ++ [.t])) ++ [Sym.rmark] := by
      simpa [List.append_assoc] using h_eq
    have hfront := (append_singleton_inj h_eq').1
    have hmid_eq : mid = p' ++ [.t] := by injection hfront
    have hp' : ∀ z ∈ p', z ≠ .lmark ∧ z ≠ .rmark := fun z hz =>
      hmid z (by rw [hmid_eq]; simp [hz])
    have ht : t = .lmark :: (p' ++ [.d2]) ++ [.rmark] := by
      rw [ht_eq]; simp [List.append_assoc]
    refine ⟨p' ++ [.d2], ?_, ht⟩
    intro z hz
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with hp | rfl
    · exact hp' z hp
    · exact ⟨by decide, by decide⟩

theorem canonical_step_T {s t : List Sym} (hc : Canonical s) (h : Step T_rules s t) :
    Canonical t := by
  rcases step_append_iff.mp h with hDT | hX
  · exact canonical_step_DT hc hDT
  · exact canonical_step_A_or_B hc hX

theorem canonical_steps_X {s t : List Sym} (hc : Canonical s) (h : Steps X_rules s t) :
    Canonical t := by
  induction h with
  | refl => exact hc
  | tail _ hstep ih => exact canonical_step_A_or_B ih hstep

/-- `◁▷` is the unique canonical string of value `1`, and no rule of `T` applies to it. -/
theorem val_eq_one_nf {s : List Sym} (hc : Canonical s) (hv : Val s = 1) :
    s = [.lmark, .rmark] ∧ ∀ t, ¬ Step T_rules s t := by
  rcases hc with ⟨mid, hmid, rfl⟩
  have hmid_nil : mid = [] := by
    apply Classical.byContradiction
    intro hne
    have h2 : 2 ≤ Val (.lmark :: mid ++ [.rmark]) := by
      simp only [Val, evalFrom_cons, evalSym, evalFrom_append]
      exact evalFrom_ge_two hmid hne (by decide)
    omega
  subst hmid_nil
  refine ⟨rfl, fun t ht => ?_⟩
  obtain ⟨p, q, r, hr, hs_eq, _⟩ := step_elim ht
  have hlen := congrArg List.length hs_eq
  have hrlen : r.lhs.length = 2 := by
    simp only [T_rules, DT_rules, X_rules, A_rules, B_rules, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl) | ((rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)) <;> rfl
  simp only [List.length_cons, List.length_nil, List.length_append, hrlen] at hlen
  have hp0 : p = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hq0 : q = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hp0; subst hq0
  simp only [List.nil_append, List.append_nil] at hs_eq
  simp only [T_rules, DT_rules, X_rules, A_rules, B_rules, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl) | ((rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)) <;>
    cases hs_eq

private def IsTernary (x : Sym) : Prop :=
  x = .d0 ∨ x = .d1 ∨ x = .d2

/-- Pushing a binary symbol `b ∈ {.f, .t}` rightward across a ternary list `tern` before `suf`. -/
private theorem push_binary_across_tern_open (pre tern suf : List Sym) (b : Sym)
    (hb : b = .f ∨ b = .t)
    (htern : ∀ x ∈ tern, IsTernary x) :
    ∃ (tern' : List Sym) (b' : Sym),
      (b' = .f ∨ b' = .t) ∧
      (∀ x ∈ tern', IsTernary x) ∧
      Steps A_rules (.lmark :: pre ++ [b] ++ tern ++ suf)
        (.lmark :: pre ++ tern' ++ [b'] ++ suf) := by
  induction tern generalizing pre b with
  | nil =>
    exact ⟨[], b, hb, fun _ h => False.elim (List.not_mem_nil _ h),
      by simpa [List.append_assoc] using Steps.refl (.lmark :: pre ++ [b] ++ suf)⟩
  | cons d ds ih =>
    have hd := htern d (by simp)
    have hds : ∀ x ∈ ds, IsTernary x := fun x hx => htern x (by simp [hx])
    have hswap : ∃ d' b', IsTernary d' ∧ (b' = .f ∨ b' = .t) ∧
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

/-- Split a non-delimiter list either into pure ternary or at its rightmost binary symbol. -/
private theorem split_rightmost_binary (mid : List Sym)
    (hmid : ∀ x ∈ mid, x ≠ .lmark ∧ x ≠ .rmark) :
    (∀ x ∈ mid, IsTernary x) ∨
    ∃ (pre tern : List Sym) (b : Sym),
      (b = .f ∨ b = .t) ∧
      (∀ x ∈ tern, IsTernary x) ∧
      mid = pre ++ [b] ++ tern := by
  induction mid with
  | nil => exact Or.inl (fun _ h => False.elim (List.not_mem_nil _ h))
  | cons a rest ih =>
    have hrest : ∀ x ∈ rest, x ≠ .lmark ∧ x ≠ .rmark := fun x hx => hmid x (by simp [hx])
    rcases ih hrest with htern | ⟨pre, tern, b, hb, htern, rfl⟩
    · by_cases habin : a = .f ∨ a = .t
      · exact Or.inr ⟨[], rest, a, habin, htern, rfl⟩
      · have ha := hmid a (by simp)
        have hatern : IsTernary a := by
          cases a <;> simp_all [IsTernary]
        refine Or.inl (fun x hx => ?_)
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact hatern
        · exact htern x hx'
    · exact Or.inr ⟨a :: pre, tern, b, hb, htern, by simp [List.append_assoc]⟩

/-- From any canonical string `s` with `1 < Val s`, we can reach a `DT`-redex via `X_rules`
    and then fire `DT_rules`, yielding `Val s'' = T (Val s)`. -/
theorem exists_dt_step_of_gt_one {s : List Sym} (hc : Canonical s) (hv : 1 < Val s) :
    ∃ (s' s'' : List Sym), Steps X_rules s s' ∧ Step DT_rules s' s'' ∧
      Canonical s'' ∧ Val s'' = T (Val s) := by
  rcases hc with ⟨mid, hmid, rfl⟩
  have hmid_ne : mid ≠ [] := by
    intro hnil
    subst hnil
    simp [Val, evalFrom, evalSym] at hv
  have step_from_binary : ∀ (s0 : List Sym), Canonical s0 → Val s0 = Val (.lmark :: mid ++ [.rmark]) →
      Steps X_rules (.lmark :: mid ++ [.rmark]) s0 →
      (∃ pre tern b, (b = .f ∨ b = .t) ∧ (∀ x ∈ tern, IsTernary x) ∧
        s0 = .lmark :: pre ++ [b] ++ tern ++ [.rmark]) →
      ∃ s' s'', Steps X_rules (.lmark :: mid ++ [.rmark]) s' ∧ Step DT_rules s' s'' ∧
        Canonical s'' ∧ Val s'' = T (Val (.lmark :: mid ++ [.rmark])) := by
    intro s0 hc0 hv0 hs0 ⟨pre, tern, b, hb, htern, hs0_eq⟩
    rw [hs0_eq] at hs0 hc0 hv0
    obtain ⟨tern', b', hb', _, hpush⟩ := push_binary_across_tern_open pre tern [.rmark] b hb htern
    have hpushX : Steps X_rules (.lmark :: pre ++ [b] ++ tern ++ [.rmark])
        (.lmark :: pre ++ tern' ++ [b'] ++ [.rmark]) :=
      Steps.mono (fun r hr => List.mem_append_left B_rules hr) hpush
    let s' := .lmark :: pre ++ tern' ++ [b'] ++ [.rmark]
    have hs'_steps : Steps X_rules (.lmark :: mid ++ [.rmark]) s' := Steps.trans hs0 hpushX
    have hc' : Canonical s' := canonical_steps_X ⟨mid, hmid, rfl⟩ hs'_steps
    have hv' : Val s' = Val (.lmark :: mid ++ [.rmark]) := val_steps_X hs'_steps
    rcases hb' with rfl | rfl
    · let s'' := .lmark :: (pre ++ tern') ++ [.rmark]
      have hmem : ({ lhs := [.f, .rmark], rhs := [.rmark] } : Rule Sym) ∈ DT_rules := by decide
      have hdt : Step DT_rules s' s'' := by
        have h1 : s' = (.lmark :: (pre ++ tern')) ++ [.f, .rmark] ++ [] := by
          simp [s', List.append_assoc]
        have h2 : s'' = (.lmark :: (pre ++ tern')) ++ [.rmark] ++ [] := by
          simp [s'', List.append_assoc]
        rw [h1, h2]
        exact Step.mk (.lmark :: (pre ++ tern')) [] { lhs := [.f, .rmark], rhs := [.rmark] } hmem
      refine ⟨s', s'', hs'_steps, hdt, canonical_step_DT hc' hdt, ?_⟩
      rw [val_step_DT hc' hdt, hv']
    · let s'' := .lmark :: (pre ++ tern') ++ [.d2, .rmark]
      have hmem : ({ lhs := [.t, .rmark], rhs := [.d2, .rmark] } : Rule Sym) ∈ DT_rules := by decide
      have hdt : Step DT_rules s' s'' := by
        have h1 : s' = (.lmark :: (pre ++ tern')) ++ [.t, .rmark] ++ [] := by
          simp [s', List.append_assoc]
        have h2 : s'' = (.lmark :: (pre ++ tern')) ++ [.d2, .rmark] ++ [] := by
          simp [s'', List.append_assoc]
        rw [h1, h2]
        exact Step.mk (.lmark :: (pre ++ tern')) [] { lhs := [.t, .rmark], rhs := [.d2, .rmark] } hmem
      refine ⟨s', s'', hs'_steps, hdt, canonical_step_DT hc' hdt, ?_⟩
      rw [val_step_DT hc' hdt, hv']
  rcases split_rightmost_binary mid hmid with htern | ⟨pre, tern, b, hb, htern, hmid_eq⟩
  · cases mid with
    | nil => exact False.elim (hmid_ne rfl)
    | cons d ds =>
      have hd := htern d (by simp)
      have hds : ∀ x ∈ ds, IsTernary x := fun x hx => htern x (by simp [hx])
      have hexp : ∃ (pre0 : List Sym) (b0 : Sym), (b0 = .f ∨ b0 = .t) ∧
          Step B_rules (.lmark :: (d :: ds) ++ [.rmark])
            (.lmark :: pre0 ++ [b0] ++ ds ++ [.rmark]) := by
        rcases hd with rfl | rfl | rfl
        · refine ⟨[], .t, Or.inr rfl, ?_⟩
          have hmem : ({ lhs := [.lmark, .d0], rhs := [.lmark, .t] } : Rule Sym) ∈ B_rules := by decide
          have h1 : .lmark :: (.d0 :: ds) ++ [.rmark] = [] ++ [.lmark, .d0] ++ (ds ++ [.rmark]) := rfl
          have h2 : .lmark :: [] ++ [.t] ++ ds ++ [.rmark] = [] ++ [.lmark, .t] ++ (ds ++ [.rmark]) := by
            simp [List.append_assoc]
          rw [h1, h2]
          exact Step.mk [] (ds ++ [.rmark]) { lhs := [.lmark, .d0], rhs := [.lmark, .t] } hmem
        · refine ⟨[.f], .f, Or.inl rfl, ?_⟩
          have hmem : ({ lhs := [.lmark, .d1], rhs := [.lmark, .f, .f] } : Rule Sym) ∈ B_rules := by decide
          have h1 : .lmark :: (.d1 :: ds) ++ [.rmark] = [] ++ [.lmark, .d1] ++ (ds ++ [.rmark]) := rfl
          have h2 : .lmark :: [.f] ++ [.f] ++ ds ++ [.rmark] = [] ++ [.lmark, .f, .f] ++ (ds ++ [.rmark]) := by
            simp [List.append_assoc]
          rw [h1, h2]
          exact Step.mk [] (ds ++ [.rmark]) { lhs := [.lmark, .d1], rhs := [.lmark, .f, .f] } hmem
        · refine ⟨[.f], .t, Or.inr rfl, ?_⟩
          have hmem : ({ lhs := [.lmark, .d2], rhs := [.lmark, .f, .t] } : Rule Sym) ∈ B_rules := by decide
          have h1 : .lmark :: (.d2 :: ds) ++ [.rmark] = [] ++ [.lmark, .d2] ++ (ds ++ [.rmark]) := rfl
          have h2 : .lmark :: [.f] ++ [.t] ++ ds ++ [.rmark] = [] ++ [.lmark, .f, .t] ++ (ds ++ [.rmark]) := by
            simp [List.append_assoc]
          rw [h1, h2]
          exact Step.mk [] (ds ++ [.rmark]) { lhs := [.lmark, .d2], rhs := [.lmark, .f, .t] } hmem
      rcases hexp with ⟨pre0, b0, hb0, hstepB⟩
      have hstepX : Step X_rules (.lmark :: (d :: ds) ++ [.rmark])
          (.lmark :: pre0 ++ [b0] ++ ds ++ [.rmark]) :=
        Step.mono (fun r hr => List.mem_append_right A_rules hr) hstepB
      have hc0 := canonical_step_A_or_B ⟨d :: ds, hmid, rfl⟩ hstepX
      have hv0 := val_step_X hstepX
      exact step_from_binary _ hc0 hv0 hstepX.toSteps ⟨pre0, ds, b0, hb0, hds, rfl⟩
  · have hs_eq : .lmark :: mid ++ [.rmark] = .lmark :: pre ++ [b] ++ tern ++ [.rmark] := by
      rw [hmid_eq]
      simp [List.append_assoc]
    exact step_from_binary _ ⟨mid, hmid, rfl⟩ rfl (Steps.refl _)
      ⟨pre, tern, b, hb, htern, hs_eq⟩

theorem exists_step_of_gt_one {s : List Sym} (hc : Canonical s) (hv : 1 < Val s) :
    ∃ s', StepsPlus T_rules s s' ∧ Canonical s' ∧ Val s' = T (Val s) := by
  obtain ⟨s', s'', hX, hDT, hc'', hv''⟩ := exists_dt_step_of_gt_one hc hv
  have hT_steps : Steps T_rules s s' :=
    Steps.mono (fun r hr => List.mem_append_right DT_rules hr) hX
  have hT_step : Step T_rules s' s'' :=
    Step.mono (fun r hr => List.mem_append_left X_rules hr) hDT
  exact ⟨s'', hT_steps.tail_to_stepsPlus hT_step, hc'', hv''⟩

/-! ## 3. From Termination of `T` to `CollatzConjecture` -/

/-- Binary middle word representing a positive integer `n ≥ 1`. -/
def binMid (n : Nat) : List Sym :=
  if h : n < 2 then []
  else
    have : n / 2 < n := by omega
    binMid (n / 2) ++ [if n % 2 = 0 then .f else .t]
termination_by n

/-- Canonical mixed-base representation of `n : Nat`. -/
def toCanonical (n : Nat) : List Sym :=
  .lmark :: binMid n ++ [.rmark]

theorem binMid_no_delims (n : Nat) : ∀ x ∈ binMid n, x ≠ .lmark ∧ x ≠ .rmark := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold binMid
    split
    · intro x hx
      cases hx
    · intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx' | rfl
      · exact ih (n / 2) (by omega) x hx'
      · split <;> exact ⟨by decide, by decide⟩

theorem canonical_toCanonical (n : Nat) : Canonical (toCanonical n) :=
  ⟨binMid n, binMid_no_delims n, rfl⟩

theorem val_toCanonical {n : Nat} (hn : 1 ≤ n) : Val (toCanonical n) = n := by
  have hbin : ∀ m, 1 ≤ m → evalFrom (binMid m) 1 = m := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      unfold binMid
      split
      · simp [evalFrom]; omega
      · have hm2 : 1 ≤ m / 2 := by omega
        rw [evalFrom_append, ih (m / 2) (by omega) hm2]
        split
        · simp [evalFrom, evalSym]; omega
        · simp [evalFrom, evalSym]; omega
  simp only [toCanonical, Val, evalFrom_cons, evalSym, evalFrom_append]
  exact hbin n hn

/-- Transitive closure of single-step reachability from `s0`, for `Acc`-based simulation proofs. -/
private inductive StepsPlusFrom {α : Type} (R : SRS α) (s0 : List α) :
    List α → List α → Prop where
  | single {a b : List α} : Steps R s0 a → Step R a b → StepsPlusFrom R s0 b a
  | tail {a b c : List α} : StepsPlusFrom R s0 b a → Steps R s0 b → Step R b c →
      StepsPlusFrom R s0 c a

private theorem stepsPlusFrom_of_stepsPlus {α : Type} {R : SRS α} {s0 a b : List α}
    (hsteps : Steps R s0 a) (hplus : StepsPlus R a b) : StepsPlusFrom R s0 b a := by
  induction hplus with
  | single hst => exact StepsPlusFrom.single hsteps hst
  | tail h1 hst ih => exact StepsPlusFrom.tail ih (hsteps.trans h1.toSteps) hst

private theorem acc_stepsPlusFrom_aux {α : Type} {R : SRS α} {P : List α → Prop}
    {s0 x y : List α} (hs0 : P s0)
    (ih : ∀ z, (∃ r0, P r0 ∧ Steps R r0 x ∧ Step R x z) → Acc (StepsPlusFrom R s0) z)
    (hy : StepsPlusFrom R s0 y x) :
    Acc (StepsPlusFrom R s0) y := by
  induction hy with
  | single hsx hxy => exact ih _ ⟨s0, hs0, hsx, hxy⟩
  | tail _ hsb hby ih_b => exact (ih_b ih).inv (StepsPlusFrom.single hsb hby)

private theorem acc_stepsPlusFrom {α : Type} {R : SRS α} {P : List α → Prop}
    {s0 a : List α} (hs0 : P s0)
    (hacc : Acc (fun y x => ∃ r0, P r0 ∧ Steps R r0 x ∧ Step R x y) a) :
    Acc (StepsPlusFrom R s0) a := by
  induction hacc with
  | intro x _ ih =>
    exact Acc.intro x (fun y hy => acc_stepsPlusFrom_aux hs0 ih hy)

private theorem steps_of_stepsPlusFrom {α : Type} {R : SRS α} {s0 a b : List α}
    (h : StepsPlusFrom R s0 b a) : Steps R s0 b := by
  cases h with
  | single hsx hxy => exact Steps.tail hsx hxy
  | tail _ hsb hby => exact Steps.tail hsb hby

/-- Termination of `T` on canonical strings implies `CollatzConjecture`. -/
theorem collatz_of_terminatesOn_canonical (hterm : TerminatesOn T_rules Canonical) :
    CollatzConjecture := by
  have hwf := (terminatesOn_iff_wf T_rules Canonical).mp hterm
  intro n hn
  let s0 := toCanonical n
  have hc0 : Canonical s0 := canonical_toCanonical n
  have hacc0 : Acc (StepsPlusFrom T_rules s0) s0 :=
    acc_stepsPlusFrom hc0 (hwf.apply s0)
  have hrec : ∀ s, Acc (StepsPlusFrom T_rules s0) s →
      Canonical s → Steps T_rules s0 s → ∃ k : Nat, iterT k (Val s) = 1 := by
    intro s hacc
    induction hacc with
    | intro s _ ih =>
      intro hc hs
      have hpos : 1 ≤ Val s := val_canonical_pos hc
      by_cases hv1 : Val s = 1
      · exact ⟨0, by simp [iterT, hv1]⟩
      · have hgt : 1 < Val s := by omega
        obtain ⟨s', hplus, hc', hv'⟩ := exists_step_of_gt_one hc hgt
        have hspf : StepsPlusFrom T_rules s0 s' s := stepsPlusFrom_of_stepsPlus hs hplus
        obtain ⟨k', hk'⟩ := ih s' hspf hc' (steps_of_stepsPlusFrom hspf)
        exact ⟨k' + 1, by simp [iterT, ← hv', hk']⟩
  have hres := hrec s0 hacc0 hc0 (Steps.refl s0)
  rwa [val_toCanonical hn] at hres

/-- Global termination of `T` implies `CollatzConjecture`. -/
theorem collatz_of_sn_T (hsn : SN T_rules) : CollatzConjecture :=
  collatz_of_terminatesOn_canonical (terminatesOn_of_sn hsn)

/-! ## 4. YAH Lemmas 3.15–3.18 & Theorem 3.17 -/

/-- 1D natural matrix certificate for `(T \ B)^rev = (DT ∪ A)^rev` (YAH Lemma 3.15). -/
def cert_T_minus_B : NatRuleCert Sym :=
  { dim := 1
  , interp := fun σ => match σ with
      | .f => ([[2]], [1])
      | .t => ([[2]], [1])
      | .d0 => ([[2]], [0])
      | .d1 => ([[2]], [0])
      | .d2 => ([[2]], [0])
      | .lmark => ([[1]], [0])
      | .rmark => ([[1]], [0]) }

/-- 1D natural matrix certificate for `(T \ DT)^rev = X^rev` (YAH Lemma 3.15). -/
def cert_T_minus_DT : NatRuleCert Sym :=
  { dim := 1
  , interp := fun σ => match σ with
      | .f => ([[1]], [1])
      | .t => ([[1]], [1])
      | .lmark => ([[1]], [1])
      | .rmark => ([[1]], [0])
      | .d0 => ([[4]], [0])
      | .d1 => ([[4]], [0])
      | .d2 => ([[4]], [0]) }

theorem check_cert_T_minus_B :
    checkNatFull cert_T_minus_B allSyms (srsRev (DT_rules ++ A_rules)) = true := by
  decide

theorem check_cert_T_minus_DT :
    checkNatFull cert_T_minus_DT allSyms (srsRev X_rules) = true := by
  decide

/-- YAH Lemma 3.15(1): `SN (T \ B)`. -/
theorem sn_T_minus_B : SN (DT_rules ++ A_rules) :=
  sn_rev_iff.mp (natural_matrix_sound cert_T_minus_B allSyms (srsRev (DT_rules ++ A_rules))
    allSyms_complete check_cert_T_minus_B)

/-- YAH Lemma 3.15(2): `SN (T \ DT) = SN X`. -/
theorem sn_T_minus_DT : SN X_rules :=
  sn_rev_iff.mp (natural_matrix_sound cert_T_minus_DT allSyms (srsRev X_rules)
    allSyms_complete check_cert_T_minus_DT)

private def isDelim (σ : Sym) : Bool :=
  σ == .lmark || σ == .rmark

private def delims (s : List Sym) : List Sym :=
  s.filter isDelim

private theorem delims_append (a b : List Sym) : delims (a ++ b) = delims a ++ delims b := by
  simp [delims, List.filter_append]

private theorem delims_rule_eq {r : Rule Sym} (hr : r ∈ T_rules) :
    delims r.lhs = delims r.rhs := by
  simp only [T_rules, DT_rules, X_rules, A_rules, B_rules, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl) | ((rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)) <;>
    decide

private theorem delims_step_T {s t : List Sym} (h : Step T_rules s t) :
    delims t = delims s := by
  obtain ⟨p, q, r, hr, rfl, rfl⟩ := step_elim h
  simp only [delims_append, delims_rule_eq hr]

private theorem mem_delims_lmark (s : List Sym) : .lmark ∈ delims s ↔ .lmark ∈ s := by
  simp [delims, List.mem_filter, isDelim]

private theorem mem_delims_rmark (s : List Sym) : .rmark ∈ delims s ↔ .rmark ∈ s := by
  simp [delims, List.mem_filter, isDelim]

private theorem no_rmark_step_X {s t : List Sym} (hno : .rmark ∉ s) (h : Step T_rules s t) :
    Step X_rules s t := by
  obtain ⟨p, q, r, hr, hs_eq, ht_eq⟩ := step_elim h
  rcases List.mem_append.mp hr with hrDT | hrX
  · exfalso
    apply hno
    rw [hs_eq]
    simp only [DT_rules, List.mem_cons, List.not_mem_nil, or_false] at hrDT
    rcases hrDT with rfl | rfl <;> simp
  · rw [hs_eq, ht_eq]
    exact Step.mk p q r hrX

private theorem no_lmark_step_DT_A {s t : List Sym} (hno : .lmark ∉ s) (h : Step T_rules s t) :
    Step (DT_rules ++ A_rules) s t := by
  obtain ⟨p, q, r, hr, hs_eq, ht_eq⟩ := step_elim h
  simp only [T_rules, X_rules, List.mem_append] at hr
  rcases hr with hrDT | (hrA | hrB)
  · rw [hs_eq, ht_eq]
    exact Step.mk p q r (List.mem_append_left A_rules hrDT)
  · rw [hs_eq, ht_eq]
    exact Step.mk p q r (List.mem_append_right DT_rules hrA)
  · exfalso
    apply hno
    rw [hs_eq]
    simp only [B_rules, List.mem_cons, List.not_mem_nil, or_false] at hrB
    rcases hrB with rfl | rfl | rfl <;> simp

private theorem no_rmark_terminates {s0 : List Sym} (hno : .rmark ∉ s0) :
    ¬ HasInfiniteSeq (Step T_rules) s0 := by
  rintro ⟨f, hf0, hfstep⟩
  have hno_all : ∀ i, .rmark ∉ f i := by
    intro i
    induction i with
    | zero => simpa [hf0] using hno
    | succ j ih =>
      rw [← mem_delims_rmark, delims_step_T (hfstep j), mem_delims_rmark]
      exact ih
  exact sn_T_minus_DT s0 trivial ⟨f, hf0, fun i => no_rmark_step_X (hno_all i) (hfstep i)⟩

private theorem no_lmark_terminates {s0 : List Sym} (hno : .lmark ∉ s0) :
    ¬ HasInfiniteSeq (Step T_rules) s0 := by
  rintro ⟨f, hf0, hfstep⟩
  have hno_all : ∀ i, .lmark ∉ f i := by
    intro i
    induction i with
    | zero => simpa [hf0] using hno
    | succ j ih =>
      rw [← mem_delims_lmark, delims_step_T (hfstep j), mem_delims_lmark]
      exact ih
  exact sn_T_minus_B s0 trivial ⟨f, hf0, fun i => no_lmark_step_DT_A (hno_all i) (hfstep i)⟩

private theorem T_rules_shape {r : Rule Sym} (hr : r ∈ T_rules) :
    ∃ a b, r.lhs = [a, b] ∧ b ≠ .lmark ∧ a ≠ .rmark ∧ r.lhs ≠ r.rhs := by
  simp only [T_rules, DT_rules, X_rules, A_rules, B_rules, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl) | ((rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)) <;>
    exact ⟨_, _, rfl, by decide, by decide, by decide⟩

private theorem split_pair_avoiding_head {u v p q : List Sym} {a b x : Sym}
    (hb : b ≠ x) (heq : u ++ x :: v = p ++ [a, b] ++ q) :
    (∃ u', p.length + 2 ≤ u.length ∧ u = p ++ [a, b] ++ u' ∧
      q = u' ++ x :: v) ∨
    (∃ p', u.length ≤ p.length ∧ p = u ++ p' ∧
      x :: v = p' ++ [a, b] ++ q) := by
  by_cases hle : u.length ≤ p.length
  · right
    have hsplit : p = u ++ p.drop u.length := by
      have hp := congrArg (List.take u.length) heq
      rw [List.take_left' (by simp)] at hp
      have hpu : (p ++ [a, b] ++ q).take u.length = p.take u.length := by
        rw [List.append_assoc, List.take_append_of_le_length hle]
      rw [hpu] at hp
      calc p = p.take u.length ++ p.drop u.length := (List.take_append_drop u.length p).symm
        _ = u ++ p.drop u.length := by rw [← hp]
    refine ⟨p.drop u.length, hle, hsplit, ?_⟩
    have h1 : u ++ (x :: v) = u ++ (p.drop u.length ++ [a, b] ++ q) := by
      calc u ++ (x :: v) = p ++ [a, b] ++ q := heq
        _ = (u ++ p.drop u.length) ++ [a, b] ++ q := by rw [← hsplit]
        _ = u ++ (p.drop u.length ++ [a, b] ++ q) := by simp [List.append_assoc]
    exact List.append_cancel_left h1
  · have hlt : p.length < u.length := Nat.lt_of_not_le hle
    by_cases h1 : p.length + 1 = u.length
    · exfalso
      have heq_opt := congrArg (fun l : List Sym => l[u.length]?) heq
      have get_l : (u ++ x :: v)[u.length]? = some x := by
        rw [List.getElem?_append_right (Nat.le_refl _)]
        simp
      have get_r : (p ++ [a, b] ++ q)[u.length]? = some b := by
        rw [← h1, List.append_assoc, List.getElem?_append_right (Nat.le_trans (Nat.le_refl _) (Nat.le_succ _))]
        have hsub : p.length + 1 - p.length = 1 := by omega
        rw [hsub]
        simp
      have heq_l : (u ++ x :: v)[u.length]? = (p ++ [a, b] ++ q)[u.length]? := heq_opt
      rw [get_l, get_r] at heq_l
      injection heq_l with hxb
      exact hb hxb.symm
    · have h2 : p.length + 2 ≤ u.length := by omega
      left
      let u' := u.drop (p.length + 2)
      have hdrop : u.drop p.length = [a, b] ++ u' := by
        have htake := congrArg (List.drop p.length) heq
        have hd1 : (u ++ x :: v).drop p.length = u.drop p.length ++ x :: v :=
          List.drop_append_of_le_length (by omega)
        have hd2 : (p ++ [a, b] ++ q).drop p.length = [a, b] ++ q := by
          rw [List.append_assoc, List.drop_append_of_le_length (Nat.le_refl _)]
          simp
        rw [hd1, hd2] at htake
        have hlen_drop : 2 ≤ (u.drop p.length).length := by simp; omega
        have htake2 := congrArg (List.take 2) htake
        rw [List.take_append_of_le_length hlen_drop] at htake2
        have hqtake : ([a, b] ++ q).take 2 = [a, b] := by simp
        rw [hqtake] at htake2
        calc u.drop p.length
            = (u.drop p.length).take 2 ++ (u.drop p.length).drop 2 :=
                (List.take_append_drop 2 (u.drop p.length)).symm
          _ = [a, b] ++ u' := by rw [htake2, List.drop_drop]
      have hu_eq : u = p ++ [a, b] ++ u' := by
        have htp : u.take p.length = p := by
          have ht := congrArg (List.take p.length) heq
          rw [List.take_append_of_le_length (by omega)] at ht
          have htr : (p ++ [a, b] ++ q).take p.length = p := by
            rw [List.append_assoc, List.take_left' rfl]
          rwa [htr] at ht
        calc u = u.take p.length ++ u.drop p.length := (List.take_append_drop p.length u).symm
          _ = p ++ ([a, b] ++ u') := by rw [htp, hdrop]
          _ = p ++ [a, b] ++ u' := by simp [List.append_assoc]
      have hu'q : u' ++ x :: v = q := by
        have hcalc : p ++ [a, b] ++ (u' ++ x :: v) = p ++ [a, b] ++ q := by
          calc p ++ [a, b] ++ (u' ++ x :: v)
              = (p ++ [a, b] ++ u') ++ x :: v := by simp [List.append_assoc]
            _ = u ++ x :: v := by rw [← hu_eq]
            _ = p ++ [a, b] ++ q := heq
        exact List.append_cancel_left
          (by simpa [List.append_assoc] using hcalc : (p ++ [a, b]) ++ (u' ++ x :: v) = (p ++ [a, b]) ++ q)
      exact ⟨u', h2, hu_eq, hu'q.symm⟩

private theorem step_split_lmark_mem {R : SRS Sym} (hR : ∀ r ∈ R, r ∈ T_rules)
    {u v w : List Sym} (h : Step R (u ++ .lmark :: v) w) :
    (∃ u', w = u' ++ .lmark :: v ∧ Step R u u') ∨
    (∃ v', w = u ++ .lmark :: v' ∧ Step R (.lmark :: v) (.lmark :: v')) := by
  obtain ⟨p, q, r, hr, hs_eq, ht_eq⟩ := step_elim h
  obtain ⟨a, b, hlhs, hb, _, _⟩ := T_rules_shape (hR r hr)
  have heq' : u ++ .lmark :: v = p ++ [a, b] ++ q := by rw [← hlhs]; exact hs_eq
  rcases split_pair_avoiding_head hb heq' with ⟨u', _, hu_eq, hq⟩ | ⟨p', _, hp_eq, hv_eq⟩
  · left
    refine ⟨p ++ r.rhs ++ u', ?_, ?_⟩
    · rw [ht_eq, hq]
      simp [List.append_assoc]
    · rw [hu_eq, ← hlhs]
      exact Step.mk p u' r hr
  · have hhead : ∃ v', p' ++ r.rhs ++ q = .lmark :: v' := by
      cases p' with
      | nil =>
        simp only [List.nil_append] at hv_eq ⊢
        have ha : a = .lmark := by
          have := congrArg List.head? hv_eq
          simp only [List.head?_cons, List.cons_append] at this
          injection this with h1
          exact h1.symm
        subst ha
        have hrB : r ∈ B_rules := by
          have hrT := hR r hr
          simp only [T_rules, DT_rules, X_rules, A_rules, B_rules, List.mem_append,
            List.mem_cons, List.not_mem_nil, or_false] at hrT
          rcases hrT with (rfl | rfl) | ((rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl))
          all_goals try cases hlhs
          · exact List.mem_cons_self _ _
          · exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
        obtain ⟨_, ⟨rest, hrhs, _⟩⟩ := mem_B_shape hrB
        rw [hrhs]
        exact ⟨rest ++ q, rfl⟩
      | cons y py =>
        simp only [List.cons_append] at hv_eq ⊢
        injection hv_eq with hy _
        subst hy
        exact ⟨py ++ r.rhs ++ q, rfl⟩
    rcases hhead with ⟨v', hv'⟩
    refine Or.inr ⟨v', ?_, ?_⟩
    · rw [ht_eq, hp_eq]
      simp only [List.append_assoc] at hv' ⊢
      rw [hv']
    · rw [hv_eq, ← hlhs, ← hv']
      exact Step.mk p' q r hr

private theorem split_pair_avoiding_tail {u v p q : List Sym} {a b x : Sym}
    (ha : a ≠ x) (heq : (u ++ [x]) ++ v = p ++ [a, b] ++ q) :
    (∃ u', p.length + 2 ≤ u.length + 1 ∧ u ++ [x] = p ++ [a, b] ++ u' ∧
      q = u' ++ v) ∨
    (∃ p', u.length + 1 ≤ p.length ∧ p = (u ++ [x]) ++ p' ∧
      v = p' ++ [a, b] ++ q) := by
  by_cases hle : u.length + 1 ≤ p.length
  · right
    have hsplit : p = (u ++ [x]) ++ p.drop (u.length + 1) := by
      have hp := congrArg (List.take (u.length + 1)) heq
      have hlen_ux : (u ++ [x]).length = u.length + 1 := by simp
      rw [← hlen_ux, List.take_left' rfl] at hp
      rw [hlen_ux] at hp
      have hpu : (p ++ [a, b] ++ q).take (u.length + 1) = p.take (u.length + 1) := by
        rw [List.append_assoc]
        exact List.take_append_of_le_length hle
      rw [hpu] at hp
      calc p = p.take (u.length + 1) ++ p.drop (u.length + 1) :=
              (List.take_append_drop (u.length + 1) p).symm
        _ = (u ++ [x]) ++ p.drop (u.length + 1) := by rw [← hp]
    refine ⟨p.drop (u.length + 1), hle, hsplit, ?_⟩
    have h1 : (u ++ [x]) ++ v = (u ++ [x]) ++ (p.drop (u.length + 1) ++ [a, b] ++ q) := by
      calc (u ++ [x]) ++ v = p ++ [a, b] ++ q := heq
        _ = ((u ++ [x]) ++ p.drop (u.length + 1)) ++ [a, b] ++ q := by rw [← hsplit]
        _ = (u ++ [x]) ++ (p.drop (u.length + 1) ++ [a, b] ++ q) := by simp [List.append_assoc]
    exact List.append_cancel_left h1
  · have hlt : p.length < u.length + 1 := Nat.lt_of_not_le hle
    by_cases h1 : p.length = u.length
    · exfalso
      have heq_opt := congrArg (fun l : List Sym => l[u.length]?) heq
      have get_l : ((u ++ [x]) ++ v)[u.length]? = some x := by
        rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
        simp
      have get_r : (p ++ [a, b] ++ q)[u.length]? = some a := by
        rw [← h1, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
        simp
      have heq_l : ((u ++ [x]) ++ v)[u.length]? = (p ++ [a, b] ++ q)[u.length]? := heq_opt
      rw [get_l, get_r] at heq_l
      injection heq_l with hxa
      exact ha hxa.symm
    · have h2 : p.length + 2 ≤ u.length + 1 := by omega
      left
      let ux := u ++ [x]
      have hux_len : ux.length = u.length + 1 := by simp [ux]
      let u' := ux.drop (p.length + 2)
      have hdrop : ux.drop p.length = [a, b] ++ u' := by
        have htake := congrArg (List.drop p.length) heq
        have hd1 : (ux ++ v).drop p.length = ux.drop p.length ++ v :=
          List.drop_append_of_le_length (by simp [ux]; omega)
        have hd2 : (p ++ [a, b] ++ q).drop p.length = [a, b] ++ q := by
          rw [List.append_assoc, List.drop_append_of_le_length (Nat.le_refl _)]
          simp
        rw [hd1, hd2] at htake
        have hlen_drop : 2 ≤ (ux.drop p.length).length := by simp [hux_len]; omega
        have htake2 := congrArg (List.take 2) htake
        rw [List.take_append_of_le_length hlen_drop] at htake2
        have hqtake : ([a, b] ++ q).take 2 = [a, b] := by simp
        rw [hqtake] at htake2
        calc ux.drop p.length
            = (ux.drop p.length).take 2 ++ (ux.drop p.length).drop 2 :=
                (List.take_append_drop 2 (ux.drop p.length)).symm
          _ = [a, b] ++ u' := by rw [htake2, List.drop_drop]
      have hux_eq : ux = p ++ [a, b] ++ u' := by
        have htp : ux.take p.length = p := by
          have ht := congrArg (List.take p.length) heq
          rw [List.take_append_of_le_length (by simp [ux]; omega)] at ht
          have htr : (p ++ [a, b] ++ q).take p.length = p := by
            rw [List.append_assoc, List.take_left' rfl]
          rwa [htr] at ht
        calc ux = ux.take p.length ++ ux.drop p.length := (List.take_append_drop p.length ux).symm
          _ = p ++ ([a, b] ++ u') := by rw [htp, hdrop]
          _ = p ++ [a, b] ++ u' := by simp [List.append_assoc]
      have hq : q = u' ++ v := by
        have hcalc : p ++ [a, b] ++ (u' ++ v) = p ++ [a, b] ++ q := by
          calc p ++ [a, b] ++ (u' ++ v)
              = (p ++ [a, b] ++ u') ++ v := by simp [List.append_assoc]
            _ = ux ++ v := by rw [← hux_eq]
            _ = p ++ [a, b] ++ q := heq
        exact (List.append_cancel_left
          (by simpa [List.append_assoc] using hcalc : (p ++ [a, b]) ++ (u' ++ v) = (p ++ [a, b]) ++ q)).symm
      exact ⟨u', h2, hux_eq, hq⟩

private theorem step_split_rmark_mem {R : SRS Sym} (hR : ∀ r ∈ R, r ∈ T_rules)
    {u v w : List Sym} (h : Step R ((u ++ [.rmark]) ++ v) w) :
    (∃ u', w = (u' ++ [.rmark]) ++ v ∧ Step R (u ++ [.rmark]) (u' ++ [.rmark])) ∨
    (∃ v', w = (u ++ [.rmark]) ++ v' ∧ Step R v v') := by
  obtain ⟨p, q, r, hr, hs_eq, ht_eq⟩ := step_elim h
  obtain ⟨a, b, hlhs, _, ha, _⟩ := T_rules_shape (hR r hr)
  have heq' : (u ++ [.rmark]) ++ v = p ++ [a, b] ++ q := by rw [← hlhs]; exact hs_eq
  rcases split_pair_avoiding_tail ha heq' with ⟨u', _, hux_eq, hq_eq⟩ | ⟨p', _, hp_eq, hv_eq⟩
  · left
    have htail : ∃ u'', p ++ r.rhs ++ u' = u'' ++ [.rmark] := by
      cases u' with
      | nil =>
        simp only [List.append_nil] at hux_eq
        have hux_eq' : u ++ [Sym.rmark] = (p ++ [a]) ++ [b] := by
          simpa [List.append_assoc] using hux_eq
        have hb : b = .rmark := (append_singleton_inj hux_eq').2.symm
        subst hb
        have hrDT : r ∈ DT_rules := by
          have hrT := hR r hr
          simp only [T_rules, DT_rules, X_rules, A_rules, B_rules, List.mem_append,
            List.mem_cons, List.not_mem_nil, or_false] at hrT
          rcases hrT with (rfl | rfl) | ((rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl))
          all_goals try cases hlhs
          · exact List.mem_cons_self _ _
          · exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)
        simp only [DT_rules, List.mem_cons, List.not_mem_nil, or_false] at hrDT
        rcases hrDT with rfl | rfl
        · exact ⟨p, by simp⟩
        · exact ⟨p ++ [.d2], by simp [List.append_assoc]⟩
      | cons y u't =>
        obtain ⟨u'front, c, hu'c⟩ := exists_snoc_of_ne_nil (List.cons_ne_nil y u't)
        have hux_eq' : u ++ [Sym.rmark] = (p ++ [a, b] ++ u'front) ++ [c] := by
          simpa [List.append_assoc, hu'c] using hux_eq
        have hc : c = .rmark := (append_singleton_inj hux_eq').2.symm
        subst hc
        refine ⟨p ++ r.rhs ++ u'front, ?_⟩
        rw [hu'c]
        simp [List.append_assoc]
    rcases htail with ⟨u'', hu''⟩
    refine ⟨u'', ?_, ?_⟩
    · calc w = p ++ r.rhs ++ q := ht_eq
        _ = p ++ r.rhs ++ (u' ++ v) := by rw [hq_eq]
        _ = (p ++ r.rhs ++ u') ++ v := by simp [List.append_assoc]
        _ = (u'' ++ [.rmark]) ++ v := by rw [hu'']
    · rw [hux_eq, ← hlhs, ← hu'']
      exact Step.mk p u' r hr
  · right
    refine ⟨p' ++ r.rhs ++ q, ?_, ?_⟩
    · rw [ht_eq, hp_eq]
      simp [List.append_assoc]
    · rw [hv_eq, ← hlhs]
      exact Step.mk p' q r hr

/-- Compress a stuttering `T_rules`-sequence `(a_i = a_{i+1} ∨ Step T_rules (a_i) (a_{i+1}))`
    that has infinitely many `Q`-steps into a strict `Step T_rules`-sequence starting at `a 0`
    with infinitely many `Q`-steps. -/
private theorem compress_stuttering_rel {Q : SRS Sym} (hQ : ∀ r ∈ Q, r ∈ T_rules)
    (a : Nat → List Sym) (Q_hit : Nat → Prop)
    (hstep : ∀ i, a i = a (i + 1) ∨ Step T_rules (a i) (a (i + 1)))
    (hQhit : ∀ i, Q_hit i → Step Q (a i) (a (i + 1)))
    (hinf : ∀ k, ∃ i, k ≤ i ∧ Q_hit i) :
    ∃ g : Nat → List Sym, g 0 = a 0 ∧
      (∀ i, Step T_rules (g i) (g (i + 1))) ∧
      (∀ k, ∃ i, k ≤ i ∧ Step Q (g i) (g (i + 1))) := by
  classical
  have hinfT : ∀ k, ∃ i, k ≤ i ∧ Step T_rules (a i) (a (i + 1)) := by
    intro k
    obtain ⟨i, hki, hqi⟩ := hinf k
    exact ⟨i, hki, (hQhit i hqi).mono hQ⟩
  have hmin : ∀ k, ∃ i, k ≤ i ∧ Step T_rules (a i) (a (i + 1)) ∧
      ∀ m, k ≤ m → m < i → a m = a (m + 1) := by
    intro k
    obtain ⟨i0, hki0, hi0⟩ := hinfT k
    have hex : ∀ m, k ≤ m → Step T_rules (a m) (a (m + 1)) →
        ∃ i, k ≤ i ∧ Step T_rules (a i) (a (i + 1)) ∧
          ∀ j, k ≤ j → j < i → a j = a (j + 1) := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ih =>
        intro hkm hm
        by_cases hlt : ∃ j, k ≤ j ∧ j < m ∧ Step T_rules (a j) (a (j + 1))
        · obtain ⟨j, hkj, hjm, hj⟩ := hlt
          exact ih j hjm hkj hj
        · refine ⟨m, hkm, hm, fun j hkj hjm => ?_⟩
          rcases hstep j with heq | hst
          · exact heq
          · exact False.elim (hlt ⟨j, hkj, hjm, hst⟩)
    exact hex i0 hki0 hi0
  let nextIdx : Nat → Nat := fun k => Classical.choose (hmin k)
  have next_spec : ∀ k, k ≤ nextIdx k ∧ Step T_rules (a (nextIdx k)) (a (nextIdx k + 1)) ∧
      ∀ m, k ≤ m → m < nextIdx k → a m = a (m + 1) :=
    fun k => Classical.choose_spec (hmin k)
  let idx : Nat → Nat := Nat.rec 0 (fun _ k => nextIdx k + 1)
  have hidx_mono : ∀ n, idx n < idx (n + 1) := by
    intro n
    have h1 := (next_spec (idx n)).1
    change idx n < nextIdx (idx n) + 1
    omega
  have hidx_le : ∀ n, n ≤ idx n := by
    intro n
    induction n with
    | zero => exact Nat.le_refl 0
    | succ n ih =>
      have h := hidx_mono n
      omega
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
  let g : Nat → List Sym := fun n => a (idx n)
  refine ⟨g, rfl, ?_, ?_⟩
  · intro n
    dsimp [g]
    have hnext : a (idx n) = a (nextIdx (idx n)) :=
      ha_const (idx n) (nextIdx (idx n)) (next_spec (idx n)).1 (Nat.le_refl _)
    rw [hnext]
    exact (next_spec (idx n)).2.1
  · intro k
    obtain ⟨i, hki, hqi⟩ := hinf (idx k)
    have hex_m : ∀ bound m, idx m ≤ i → i < idx bound →
        ∃ m', m ≤ m' ∧ idx m' ≤ i ∧ i < idx (m' + 1) := by
      intro bound
      induction bound with
      | zero =>
        intro m _ hlt
        change i < 0 at hlt
        omega
      | succ b ih =>
        intro m hle hlt
        rcases Nat.lt_or_ge i (idx b) with hlt_b | hge_b
        · exact ih m hle hlt_b
        · by_cases hm_le_b : m ≤ b
          · exact ⟨b, hm_le_b, hge_b, hlt⟩
          · exfalso
            have hmb : b + 1 ≤ m := by omega
            have hmono_le : ∀ x y, x ≤ y → idx x ≤ idx y := by
              intro x y hxy
              obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
              induction d with
              | zero => exact Nat.le_refl _
              | succ d ihd =>
                exact Nat.le_trans (ihd (Nat.le_add_right x d))
                  (Nat.le_of_lt (hidx_mono (x + d)))
            have := hmono_le (b + 1) m hmb
            omega
    have hilt : i < idx (i + 1) := Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (hidx_le (i + 1))
    obtain ⟨m, hkm, hm_le, hm_lt⟩ := hex_m (i + 1) k hki hilt
    have hi_eq : i = nextIdx (idx m) := by
      have hm_lt' : i < nextIdx (idx m) + 1 := hm_lt
      apply Classical.byContradiction
      intro hne
      have hlt_next : i < nextIdx (idx m) := by omega
      have heq_a : a i = a (i + 1) := (next_spec (idx m)).2.2 i hm_le hlt_next
      have hstT : Step T_rules (a i) (a (i + 1)) := (hQhit i hqi).mono hQ
      rw [← heq_a] at hstT
      obtain ⟨p, q, r, hr, hs_eq, ht_eq⟩ := step_elim hstT
      have hlhs_eq : r.lhs = r.rhs :=
        List.append_cancel_right (List.append_cancel_left
          (by simpa [List.append_assoc] using hs_eq.symm.trans ht_eq :
            p ++ (r.lhs ++ q) = p ++ (r.rhs ++ q)))
      obtain ⟨_, _, _, _, _, hne_lr⟩ := T_rules_shape hr
      exact hne_lr hlhs_eq
    refine ⟨m, hkm, ?_⟩
    dsimp [g]
    have h1 : a (idx m) = a i := by
      rw [hi_eq]
      exact ha_const (idx m) (nextIdx (idx m)) (next_spec (idx m)).1 (Nat.le_refl _)
    have h2 : idx (m + 1) = i + 1 := by
      change nextIdx (idx m) + 1 = i + 1
      rw [← hi_eq]
    rw [h1, h2]
    exact hQhit i hqi

private theorem split_seq_lmark {Q : SRS Sym} (hQ : ∀ r ∈ Q, r ∈ T_rules)
    {u0 v0 : List Sym} (f : Nat → List Sym) (hf0 : f 0 = u0 ++ .lmark :: v0)
    (hfstep : ∀ i, Step T_rules (f i) (f (i + 1)))
    (hfinf : ∀ k, ∃ i, k ≤ i ∧ Step Q (f i) (f (i + 1))) :
    (∃ g : Nat → List Sym, g 0 = u0 ∧
      (∀ i, Step T_rules (g i) (g (i + 1))) ∧
      (∀ k, ∃ i, k ≤ i ∧ Step Q (g i) (g (i + 1)))) ∨
    (∃ g : Nat → List Sym, g 0 = .lmark :: v0 ∧
      (∀ i, Step T_rules (g i) (g (i + 1))) ∧
      (∀ k, ∃ i, k ≤ i ∧ Step Q (g i) (g (i + 1)))) := by
  classical
  let stepInv : ∀ i (p : List Sym × List Sym), f i = p.1 ++ .lmark :: p.2 →
      ∃ p' : List Sym × List Sym, f (i + 1) = p'.1 ++ .lmark :: p'.2 ∧
        ((p'.2 = p.2 ∧ Step T_rules p.1 p'.1 ∧
          (Step Q (f i) (f (i + 1)) → Step Q p.1 p'.1)) ∨
        (p'.1 = p.1 ∧ Step T_rules (.lmark :: p.2) (.lmark :: p'.2) ∧
          (Step Q (f i) (f (i + 1)) → Step Q (.lmark :: p.2) (.lmark :: p'.2)))) := by
    intro i ⟨u, v⟩ hfi
    by_cases hQi : Step Q (f i) (f (i + 1))
    · have hQi' : Step Q (u ++ .lmark :: v) (f (i + 1)) := hfi ▸ hQi
      rcases step_split_lmark_mem hQ hQi' with ⟨u', hw, hst⟩ | ⟨v', hw, hst⟩
      · exact ⟨⟨u', v⟩, hw, Or.inl ⟨rfl, hst.mono hQ, fun _ => hst⟩⟩
      · exact ⟨⟨u, v'⟩, hw, Or.inr ⟨rfl, hst.mono hQ, fun _ => hst⟩⟩
    · have hTi' : Step T_rules (u ++ .lmark :: v) (f (i + 1)) := hfi ▸ hfstep i
      rcases step_split_lmark_mem (fun _ h => h) hTi' with ⟨u', hw, hst⟩ | ⟨v', hw, hst⟩
      · exact ⟨⟨u', v⟩, hw, Or.inl ⟨rfl, hst, fun h => False.elim (hQi h)⟩⟩
      · exact ⟨⟨u, v'⟩, hw, Or.inr ⟨rfl, hst, fun h => False.elim (hQi h)⟩⟩
  let rawSeq : ∀ i, { p : List Sym × List Sym // f i = p.1 ++ .lmark :: p.2 } :=
    Nat.rec ⟨⟨u0, v0⟩, hf0⟩ (fun j st =>
      let ex := stepInv j st.1 st.2
      ⟨Classical.choose ex, (Classical.choose_spec ex).1⟩)
  let uSeq : Nat → List Sym := fun i => (rawSeq i).1.1
  let vSeq : Nat → List Sym := fun i => .lmark :: (rawSeq i).1.2
  let isLeftQ : Nat → Prop := fun i =>
    Step Q (f i) (f (i + 1)) ∧ Step Q (uSeq i) (uSeq (i + 1))
  let isRightQ : Nat → Prop := fun i =>
    Step Q (f i) (f (i + 1)) ∧ Step Q (vSeq i) (vSeq (i + 1))
  have stepSpec : ∀ i,
      ((uSeq (i + 1) = uSeq i ∧ Step T_rules (vSeq i) (vSeq (i + 1)) ∧
          (Step Q (f i) (f (i + 1)) → Step Q (vSeq i) (vSeq (i + 1)))) ∨
       (vSeq (i + 1) = vSeq i ∧ Step T_rules (uSeq i) (uSeq (i + 1)) ∧
          (Step Q (f i) (f (i + 1)) → Step Q (uSeq i) (uSeq (i + 1))))) := by
    intro i
    have hsp := (Classical.choose_spec (stepInv i (rawSeq i).1 (rawSeq i).2)).2
    rcases hsp with ⟨hv, hst, hq⟩ | ⟨hu, hst, hq⟩
    · exact Or.inr ⟨congrArg (.lmark :: ·) hv, hst, hq⟩
    · exact Or.inl ⟨hu, hst, hq⟩
  have hQ_either : ∀ i, Step Q (f i) (f (i + 1)) → isLeftQ i ∨ isRightQ i := by
    intro i hQi
    rcases stepSpec i with ⟨_, _, hq⟩ | ⟨_, _, hq⟩
    · exact Or.inr ⟨hQi, hq hQi⟩
    · exact Or.inl ⟨hQi, hq hQi⟩
  have hu_step : ∀ i, uSeq i = uSeq (i + 1) ∨ Step T_rules (uSeq i) (uSeq (i + 1)) := by
    intro i
    rcases stepSpec i with ⟨heq, _, _⟩ | ⟨_, hst, _⟩
    · exact Or.inl heq.symm
    · exact Or.inr hst
  have hv_step : ∀ i, vSeq i = vSeq (i + 1) ∨ Step T_rules (vSeq i) (vSeq (i + 1)) := by
    intro i
    rcases stepSpec i with ⟨_, hst, _⟩ | ⟨heq, _, _⟩
    · exact Or.inr hst
    · exact Or.inl heq.symm
  by_cases hinfL : ∀ k, ∃ i, k ≤ i ∧ isLeftQ i
  · left
    exact compress_stuttering_rel hQ uSeq isLeftQ hu_step (fun _ h => h.2) hinfL
  · right
    have hfinL : ∃ k0, ∀ i, k0 ≤ i → ¬ isLeftQ i := by
      apply Classical.byContradiction
      intro hnone
      apply hinfL
      intro k
      apply Classical.byContradiction
      intro hno
      exact hnone ⟨k, fun i hki hi => hno ⟨i, hki, hi⟩⟩
    obtain ⟨k0, hk0⟩ := hfinL
    have hinfR : ∀ k, ∃ i, k ≤ i ∧ isRightQ i := by
      intro k
      obtain ⟨i, hki, hqi⟩ := hfinf (max k k0)
      rcases hQ_either i hqi with hL | hR
      · exact False.elim (hk0 i (Nat.le_trans (Nat.le_max_right k k0) hki) hL)
      · exact ⟨i, Nat.le_trans (Nat.le_max_left k k0) hki, hR⟩
    exact compress_stuttering_rel hQ vSeq isRightQ hv_step (fun _ h => h.2) hinfR

private theorem split_seq_rmark {Q : SRS Sym} (hQ : ∀ r ∈ Q, r ∈ T_rules)
    {u0 v0 : List Sym} (f : Nat → List Sym) (hf0 : f 0 = (u0 ++ [.rmark]) ++ v0)
    (hfstep : ∀ i, Step T_rules (f i) (f (i + 1)))
    (hfinf : ∀ k, ∃ i, k ≤ i ∧ Step Q (f i) (f (i + 1))) :
    (∃ g : Nat → List Sym, g 0 = u0 ++ [.rmark] ∧
      (∀ i, Step T_rules (g i) (g (i + 1))) ∧
      (∀ k, ∃ i, k ≤ i ∧ Step Q (g i) (g (i + 1)))) ∨
    (∃ g : Nat → List Sym, g 0 = v0 ∧
      (∀ i, Step T_rules (g i) (g (i + 1))) ∧
      (∀ k, ∃ i, k ≤ i ∧ Step Q (g i) (g (i + 1)))) := by
  classical
  let stepInv : ∀ i (p : List Sym × List Sym), f i = (p.1 ++ [.rmark]) ++ p.2 →
      ∃ p' : List Sym × List Sym, f (i + 1) = (p'.1 ++ [.rmark]) ++ p'.2 ∧
        ((p'.2 = p.2 ∧ Step T_rules (p.1 ++ [.rmark]) (p'.1 ++ [.rmark]) ∧
          (Step Q (f i) (f (i + 1)) → Step Q (p.1 ++ [.rmark]) (p'.1 ++ [.rmark]))) ∨
        (p'.1 = p.1 ∧ Step T_rules p.2 p'.2 ∧
          (Step Q (f i) (f (i + 1)) → Step Q p.2 p'.2))) := by
    intro i ⟨u, v⟩ hfi
    by_cases hQi : Step Q (f i) (f (i + 1))
    · have hQi' : Step Q ((u ++ [.rmark]) ++ v) (f (i + 1)) := hfi ▸ hQi
      rcases step_split_rmark_mem hQ hQi' with ⟨u', hw, hst⟩ | ⟨v', hw, hst⟩
      · exact ⟨⟨u', v⟩, hw, Or.inl ⟨rfl, hst.mono hQ, fun _ => hst⟩⟩
      · exact ⟨⟨u, v'⟩, hw, Or.inr ⟨rfl, hst.mono hQ, fun _ => hst⟩⟩
    · have hTi' : Step T_rules ((u ++ [.rmark]) ++ v) (f (i + 1)) := hfi ▸ hfstep i
      rcases step_split_rmark_mem (fun _ h => h) hTi' with ⟨u', hw, hst⟩ | ⟨v', hw, hst⟩
      · exact ⟨⟨u', v⟩, hw, Or.inl ⟨rfl, hst, fun h => False.elim (hQi h)⟩⟩
      · exact ⟨⟨u, v'⟩, hw, Or.inr ⟨rfl, hst, fun h => False.elim (hQi h)⟩⟩
  let rawSeq : ∀ i, { p : List Sym × List Sym // f i = (p.1 ++ [.rmark]) ++ p.2 } :=
    Nat.rec ⟨⟨u0, v0⟩, hf0⟩ (fun j st =>
      let ex := stepInv j st.1 st.2
      ⟨Classical.choose ex, (Classical.choose_spec ex).1⟩)
  let uSeq : Nat → List Sym := fun i => (rawSeq i).1.1 ++ [.rmark]
  let vSeq : Nat → List Sym := fun i => (rawSeq i).1.2
  let isLeftQ : Nat → Prop := fun i =>
    Step Q (f i) (f (i + 1)) ∧ Step Q (uSeq i) (uSeq (i + 1))
  let isRightQ : Nat → Prop := fun i =>
    Step Q (f i) (f (i + 1)) ∧ Step Q (vSeq i) (vSeq (i + 1))
  have stepSpec : ∀ i,
      ((vSeq (i + 1) = vSeq i ∧ Step T_rules (uSeq i) (uSeq (i + 1)) ∧
          (Step Q (f i) (f (i + 1)) → Step Q (uSeq i) (uSeq (i + 1)))) ∨
       (uSeq (i + 1) = uSeq i ∧ Step T_rules (vSeq i) (vSeq (i + 1)) ∧
          (Step Q (f i) (f (i + 1)) → Step Q (vSeq i) (vSeq (i + 1))))) := by
    intro i
    have hsp := (Classical.choose_spec (stepInv i (rawSeq i).1 (rawSeq i).2)).2
    rcases hsp with ⟨hv, hst, hq⟩ | ⟨hu, hst, hq⟩
    · exact Or.inl ⟨hv, hst, hq⟩
    · exact Or.inr ⟨congrArg (· ++ [.rmark]) hu, hst, hq⟩
  have hQ_either : ∀ i, Step Q (f i) (f (i + 1)) → isLeftQ i ∨ isRightQ i := by
    intro i hQi
    rcases stepSpec i with ⟨_, _, hq⟩ | ⟨_, _, hq⟩
    · exact Or.inl ⟨hQi, hq hQi⟩
    · exact Or.inr ⟨hQi, hq hQi⟩
  have hu_step : ∀ i, uSeq i = uSeq (i + 1) ∨ Step T_rules (uSeq i) (uSeq (i + 1)) := by
    intro i
    rcases stepSpec i with ⟨_, hst, _⟩ | ⟨heq, _, _⟩
    · exact Or.inr hst
    · exact Or.inl heq.symm
  have hv_step : ∀ i, vSeq i = vSeq (i + 1) ∨ Step T_rules (vSeq i) (vSeq (i + 1)) := by
    intro i
    rcases stepSpec i with ⟨heq, _, _⟩ | ⟨_, hst, _⟩
    · exact Or.inl heq.symm
    · exact Or.inr hst
  by_cases hinfL : ∀ k, ∃ i, k ≤ i ∧ isLeftQ i
  · left
    exact compress_stuttering_rel hQ uSeq isLeftQ hu_step (fun _ h => h.2) hinfL
  · right
    have hfinL : ∃ k0, ∀ i, k0 ≤ i → ¬ isLeftQ i := by
      apply Classical.byContradiction
      intro hnone
      apply hinfL
      intro k
      apply Classical.byContradiction
      intro hno
      exact hnone ⟨k, fun i hki hi => hno ⟨i, hki, hi⟩⟩
    obtain ⟨k0, hk0⟩ := hfinL
    have hinfR : ∀ k, ∃ i, k ≤ i ∧ isRightQ i := by
      intro k
      obtain ⟨i, hki, hqi⟩ := hfinf (max k k0)
      rcases hQ_either i hqi with hL | hR
      · exact False.elim (hk0 i (Nat.le_trans (Nat.le_max_right k k0) hki) hL)
      · exact ⟨i, Nat.le_trans (Nat.le_max_left k k0) hki, hR⟩
    exact compress_stuttering_rel hQ vSeq isRightQ hv_step (fun _ h => h.2) hinfR

private theorem split_at_sym (x : Sym) (s : List Sym) (hx : x ∈ s) :
    ∃ u v, x ∉ u ∧ s = u ++ x :: v := by
  induction s with
  | nil => cases hx
  | cons a s ih =>
    by_cases hax : a = x
    · subst hax
      exact ⟨[], s, List.not_mem_nil _, rfl⟩
    · have hxs : x ∈ s := by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hmem
        · exact False.elim (hax rfl)
        · exact hmem
      obtain ⟨u, v, hu, rfl⟩ := ih hxs
      refine ⟨a :: u, v, ?_, rfl⟩
      simp [Ne.symm hax, hu]

/-- Unified block-splitting theorem (YAH Appendix A, Lemmas 3.16 & 3.18):
    Any infinite `T_rules`-derivation using `Q ⊆ T_rules` infinitely often yields an
    infinite `T_rules`-derivation starting at a `Canonical` string and using `Q` infinitely often. -/
theorem block_split_rel {Q : SRS Sym} (hQ : ∀ r ∈ Q, r ∈ T_rules)
    (f : Nat → List Sym)
    (hfstep : ∀ i, Step T_rules (f i) (f (i + 1)))
    (hfinf : ∀ k, ∃ i, k ≤ i ∧ Step Q (f i) (f (i + 1))) :
    ∃ g : Nat → List Sym, Canonical (g 0) ∧
      (∀ i, Step T_rules (g i) (g (i + 1))) ∧
      (∀ k, ∃ i, k ≤ i ∧ Step Q (g i) (g (i + 1))) := by
  have hmain : ∀ n (f : Nat → List Sym), (delims (f 0)).length = n →
      (∀ i, Step T_rules (f i) (f (i + 1))) →
      (∀ k, ∃ i, k ≤ i ∧ Step Q (f i) (f (i + 1))) →
      ∃ g : Nat → List Sym, Canonical (g 0) ∧
        (∀ i, Step T_rules (g i) (g (i + 1))) ∧
        (∀ k, ∃ i, k ≤ i ∧ Step Q (g i) (g (i + 1))) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro f hlen hfstep hfinf
      by_cases hrm : .rmark ∈ f 0
      · by_cases hlm : .lmark ∈ f 0
        · obtain ⟨u, v, hu_no_l, hf0_eq⟩ := split_at_sym .lmark (f 0) hlm
          by_cases hu_rm : .rmark ∈ u
          · have hdu : 1 ≤ (delims u).length :=
              List.length_pos_of_mem ((mem_delims_rmark u).mpr hu_rm)
            have hdlv : 1 ≤ (delims (.lmark :: v)).length :=
              List.length_pos_of_mem ((mem_delims_lmark (.lmark :: v)).mpr (by simp))
            have hsum : (delims u).length + (delims (.lmark :: v)).length = n := by
              rw [← hlen, hf0_eq, delims_append, List.length_append]
            rcases split_seq_lmark hQ f hf0_eq hfstep hfinf with
              ⟨g, hg0, hgstep, hginf⟩ | ⟨g, hg0, hgstep, hginf⟩
            · exact ih (delims u).length (by omega) g (by rw [hg0]) hgstep hginf
            · exact ih (delims (.lmark :: v)).length (by omega) g (by rw [hg0]) hgstep hginf
          · have hpeel_u : ∃ f1 : Nat → List Sym, f1 0 = .lmark :: v ∧
                (∀ i, Step T_rules (f1 i) (f1 (i + 1))) ∧
                (∀ k, ∃ i, k ≤ i ∧ Step Q (f1 i) (f1 (i + 1))) := by
              rcases split_seq_lmark hQ f hf0_eq hfstep hfinf with
                ⟨g, hg0, hgstep, _⟩ | ⟨g, hg0, hgstep, hginf⟩
              · exact False.elim (no_rmark_terminates hu_rm ⟨g, hg0, hgstep⟩)
              · exact ⟨g, hg0, hgstep, hginf⟩
            obtain ⟨f1, hf1_0, hf1_step, hf1_inf⟩ := hpeel_u
            have hn_eq : (delims (.lmark :: v)).length = n := by
              have hdu0 : delims u = [] := by
                rw [List.eq_nil_iff_forall_not_mem]
                intro x hx
                simp only [delims, List.mem_filter, isDelim, Bool.or_eq_true,
                  beq_iff_eq] at hx
                rcases hx.2 with rfl | rfl
                · exact hu_no_l hx.1
                · exact hu_rm hx.1
              rw [← hlen, hf0_eq, delims_append, hdu0, List.nil_append]
            by_cases hlv : .lmark ∈ v
            · obtain ⟨m1, m2, _, hv_eq⟩ := split_at_sym .lmark v hlv
              have h1 : .lmark :: v = (.lmark :: m1) ++ (.lmark :: m2) := by
                rw [hv_eq]; rfl
              have hd1 : 1 ≤ (delims (.lmark :: m1)).length :=
                List.length_pos_of_mem ((mem_delims_lmark _).mpr (by simp))
              have hd2 : 1 ≤ (delims (.lmark :: m2)).length :=
                List.length_pos_of_mem ((mem_delims_lmark _).mpr (by simp))
              have hsum : (delims (.lmark :: m1)).length + (delims (.lmark :: m2)).length = n := by
                rw [← hn_eq, h1, delims_append, List.length_append]
              rcases split_seq_lmark hQ f1 (hf1_0.trans h1) hf1_step hf1_inf with
                ⟨g, hg0, hgstep, hginf⟩ | ⟨g, hg0, hgstep, hginf⟩
              · exact ih (delims (.lmark :: m1)).length (by omega) g (by rw [hg0]) hgstep hginf
              · exact ih (delims (.lmark :: m2)).length (by omega) g (by rw [hg0]) hgstep hginf
            · have hrm_v : .rmark ∈ v := by
                have hmem : .rmark ∈ u ++ .lmark :: v := hf0_eq ▸ hrm
                simp only [List.mem_append] at hmem
                have hmem2 := hmem.resolve_left hu_rm
                simp only [List.mem_cons] at hmem2
                exact hmem2.resolve_left (by decide)
              obtain ⟨mid, w, hmid_no_r, hv_eq⟩ := split_at_sym .rmark v hrm_v
              have h1 : .lmark :: v = ((.lmark :: mid) ++ [.rmark]) ++ w := by
                rw [hv_eq]; simp [List.append_assoc]
              by_cases hwr : .rmark ∈ w
              · have hd1 : 1 ≤ (delims ((.lmark :: mid) ++ [.rmark])).length :=
                  List.length_pos_of_mem ((mem_delims_lmark _).mpr (by simp))
                have hd2 : 1 ≤ (delims w).length :=
                  List.length_pos_of_mem ((mem_delims_rmark _).mpr hwr)
                have hsum : (delims ((.lmark :: mid) ++ [.rmark])).length + (delims w).length = n := by
                  calc (delims ((.lmark :: mid) ++ [.rmark])).length + (delims w).length
                      = (delims (((.lmark :: mid) ++ [.rmark]) ++ w)).length := by
                          simp only [delims_append, List.length_append]
                    _ = (delims (.lmark :: v)).length := by rw [← h1]
                    _ = n := hn_eq
                rcases split_seq_rmark hQ f1 (hf1_0.trans h1) hf1_step hf1_inf with
                  ⟨g, hg0, hgstep, hginf⟩ | ⟨g, hg0, hgstep, hginf⟩
                · exact ih (delims ((.lmark :: mid) ++ [.rmark])).length (by omega) g (by rw [hg0]) hgstep hginf
                · exact ih (delims w).length (by omega) g (by rw [hg0]) hgstep hginf
              · rcases split_seq_rmark hQ f1 (hf1_0.trans h1) hf1_step hf1_inf with
                  ⟨g, hg0, hgstep, hginf⟩ | ⟨g, hg0, hgstep, _⟩
                · refine ⟨g, ?_, hgstep, hginf⟩
                  rw [hg0]
                  refine ⟨mid, fun z hz => ⟨fun hzl => hlv ?_, fun hzr => hmid_no_r ?_⟩, rfl⟩
                  · rw [hv_eq, ← hzl]; simp [hz]
                  · rw [← hzr]; exact hz
                · exact False.elim (no_rmark_terminates hwr ⟨g, hg0, hgstep⟩)
        · exact False.elim (no_lmark_terminates hlm ⟨f, rfl, hfstep⟩)
      · exact False.elim (no_rmark_terminates hrm ⟨f, rfl, hfstep⟩)
  exact hmain (delims (f 0)).length f rfl hfstep hfinf

/-- YAH Lemma 3.16: termination of `T` on canonical strings implies global termination `SN T`. -/
theorem sn_T_of_terminatesOn_canonical (hterm : TerminatesOn T_rules Canonical) : SN T_rules := by
  intro s0 _ ⟨f, hf0, hfstep⟩
  obtain ⟨g, hc0, hgstep, _⟩ :=
    block_split_rel (fun _ h => h) f hfstep (fun k => ⟨k, Nat.le_refl k, hfstep k⟩)
  exact hterm (g 0) hc0 ⟨g, rfl, hgstep⟩

/-- Minimal-index helper: find the least `j ≥ i` satisfying `Step DT_rules (f j) (f (j + 1))`. -/
private theorem exists_first_DT_step (f : Nat → List Sym)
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

/-- YAH Theorem 3.17: `SN T_rules ↔ CollatzConjecture`. -/
theorem sn_T_iff_collatz : SN T_rules ↔ CollatzConjecture := by
  constructor
  · exact collatz_of_sn_T
  · intro hcol
    apply sn_T_of_terminatesOn_canonical
    intro s0 hc0 ⟨f, hf0, hfstep⟩
    have hc_all : ∀ i, Canonical (f i) := by
      intro i
      induction i with
      | zero => simpa [hf0] using hc0
      | succ j ih => exact canonical_step_T ih (hfstep j)
    have hne1 : ∀ i, Val (f i) ≠ 1 := by
      intro i hv1
      have ⟨_, hnf⟩ := val_eq_one_nf (hc_all i) hv1
      exact hnf (f (i + 1)) (hfstep i)
    have hreach : ∀ k i, ∃ j, i ≤ j ∧ Val (f j) = iterT k (Val (f i)) := by
      intro k
      induction k with
      | zero => intro i; exact ⟨i, Nat.le_refl i, rfl⟩
      | succ k ih =>
        intro i
        obtain ⟨j0, hij0, hj0_DT, hj0_X⟩ := exists_first_DT_step f hfstep i
        have hv_j0 : Val (f j0) = Val (f i) := by
          have hwalk : ∀ d, i + d ≤ j0 → Val (f (i + d)) = Val (f i) := by
            intro d
            induction d with
            | zero => intro _; rfl
            | succ d ihd =>
              intro hle
              have hlt : i + d < j0 := by omega
              have hstep := hj0_X (i + d) (Nat.le_add_right i d) hlt
              have hv1 : Val (f (i + d + 1)) = Val (f (i + d)) := val_step_X hstep
              have hv2 : Val (f (i + d)) = Val (f i) := ihd (by omega)
              simpa [Nat.add_assoc] using hv1.trans hv2
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij0
          exact hwalk d (Nat.le_refl _)
        have hv_succ : Val (f (j0 + 1)) = T (Val (f i)) := by
          rw [val_step_DT (hc_all j0) hj0_DT, hv_j0]
        obtain ⟨j1, hj01, hj1⟩ := ih (j0 + 1)
        refine ⟨j1, Nat.le_trans hij0 (Nat.le_trans (Nat.le_succ j0) hj01), ?_⟩
        rw [hj1, hv_succ]
        rfl
    obtain ⟨k, hk⟩ := hcol (Val (f 0)) (val_canonical_pos (hc_all 0))
    obtain ⟨j, _, hj⟩ := hreach k 0
    exact hne1 j (hj.trans hk)

/-- YAH Lemma 3.18(1): for `R ⊆ B_rules`, `RelTopSN R T_rules → RelSN R T_rules`. -/
theorem relSN_B_of_relTopSN (R : SRS Sym) (hR : ∀ r ∈ R, r ∈ B_rules)
    (htop : RelTopSN R T_rules) : RelSN R T_rules := by
  have hRT : ∀ r ∈ R, r ∈ T_rules := fun r hr =>
    List.mem_append_right DT_rules (List.mem_append_right A_rules (hR r hr))
  intro f hstep hinf
  have hfT : ∀ i, Step T_rules (f i) (f (i + 1)) := by
    intro i
    rcases hstep i with hiR | hiT
    · exact hiR.mono hRT
    · exact hiT
  obtain ⟨g, hc0, hgstep, hginf⟩ := block_split_rel hRT f hfT hinf
  have hc_all : ∀ i, Canonical (g i) := by
    intro i
    induction i with
    | zero => exact hc0
    | succ j ih => exact canonical_step_T ih (hgstep j)
  have htop_R : ∀ i, Step R (g i) (g (i + 1)) → TopStep R (g i) (g (i + 1)) := by
    intro i hRi
    obtain ⟨p, q, r, hr, hs_eq, ht_eq⟩ := step_elim hRi
    rcases hc_all i with ⟨mid, hmid, hgi⟩
    obtain ⟨⟨d, hd, _⟩, _⟩ := mem_B_shape (hR r hr)
    have hp0 : p = [] :=
      p_eq_nil_of_head_lmark hmid (hgi.symm.trans (by rw [← hd]; exact hs_eq))
    subst hp0
    rw [hs_eq, ht_eq]
    simpa using TopStep.mk q r hr
  refine htop g ?_ ?_
  · intro i
    classical
    by_cases hRi : Step R (g i) (g (i + 1))
    · exact Or.inl (htop_R i hRi)
    · exact Or.inr (hgstep i)
  · intro k
    obtain ⟨i, hki, hRi⟩ := hginf k
    exact ⟨i, hki, htop_R i hRi⟩

/-- YAH Lemma 3.18(2): for `Q ⊆ DT_rules`, `RelTopSN (srsRev Q) (srsRev T_rules) → RelSN (srsRev Q) (srsRev T_rules)`. -/
theorem relSN_DT_rev_of_relTopSN_rev (Q : SRS Sym) (hQ : ∀ r ∈ Q, r ∈ DT_rules)
    (htop : RelTopSN (srsRev Q) (srsRev T_rules)) : RelSN (srsRev Q) (srsRev T_rules) := by
  apply relSN_rev_iff.mpr
  have hQT : ∀ r ∈ Q, r ∈ T_rules := fun r hr => List.mem_append_left X_rules (hQ r hr)
  intro f hstep hinf
  have hfT : ∀ i, Step T_rules (f i) (f (i + 1)) := by
    intro i
    rcases hstep i with hiQ | hiT
    · exact hiQ.mono hQT
    · exact hiT
  obtain ⟨g, hc0, hgstep, hginf⟩ := block_split_rel hQT f hfT hinf
  have hc_all : ∀ i, Canonical (g i) := by
    intro i
    induction i with
    | zero => exact hc0
    | succ j ih => exact canonical_step_T ih (hgstep j)
  have htop_Qrev : ∀ i, Step Q (g i) (g (i + 1)) →
      TopStep (srsRev Q) (g i).reverse (g (i + 1)).reverse := by
    intro i hQi
    obtain ⟨p, q, r, hr, hs_eq, ht_eq⟩ := step_elim hQi
    rcases hc_all i with ⟨mid, hmid, hgi⟩
    have hDT := hQ r hr
    have hq0 : q = [] := by
      simp only [DT_rules, List.mem_cons, List.not_mem_nil, or_false] at hDT
      rcases hDT with rfl | rfl
      · exact suffix_eq_nil_of_rmark (pre := [.f]) hmid (hgi.symm.trans hs_eq)
      · exact suffix_eq_nil_of_rmark (pre := [.t]) hmid (hgi.symm.trans hs_eq)
    subst hq0
    have h1 : (g i).reverse = (ruleRev r).lhs ++ p.reverse := by
      rw [hs_eq]; simp [ruleRev, List.reverse_append]
    have h2 : (g (i + 1)).reverse = (ruleRev r).rhs ++ p.reverse := by
      rw [ht_eq]; simp [ruleRev, List.reverse_append]
    rw [h1, h2]
    exact TopStep.mk p.reverse (ruleRev r) (List.mem_map.mpr ⟨r, hr, rfl⟩)
  refine htop (fun i => (g i).reverse) ?_ ?_
  · intro i
    classical
    by_cases hQi : Step Q (g i) (g (i + 1))
    · exact Or.inl (htop_Qrev i hQi)
    · exact Or.inr (step_rev_iff.mpr (hgstep i))
  · intro k
    obtain ⟨i, hki, hQi⟩ := hginf k
    exact ⟨i, hki, htop_Qrev i hQi⟩

/-! ## 5. Weakened Systems (`W'`, `F`) and Arithmetic Bridges (`T \ {r}`) -/

/-- Partial weakened Collatz map `W`: `n ↦ 3n/2` on evens, fixed on odds (YAH §4.1). -/
def WMap (n : Nat) : Nat :=
  if n % 2 = 0 then 3 * (n / 2) else n

def iterW : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iterW k (WMap n)

/-- Every positive integer reaches an odd number under `W`. -/
def WConvergent : Prop :=
  ∀ n : Nat, 1 ≤ n → ∃ k : Nat, (iterW k n) % 2 = 1

/-- `SN W'_rules` implies `WConvergent`. -/
theorem w_convergent_of_sn_W' (hsn : SN W'_rules) : WConvergent := by
  have hwf := (terminatesOn_iff_wf W'_rules Canonical).mp (terminatesOn_of_sn hsn)
  intro n hn
  let s0 := toCanonical n
  have hc0 : Canonical s0 := canonical_toCanonical n
  have hacc0 : Acc (StepsPlusFrom W'_rules s0) s0 := acc_stepsPlusFrom hc0 (hwf.apply s0)
  have hrec : ∀ s, Acc (StepsPlusFrom W'_rules s0) s →
      Canonical s → Steps W'_rules s0 s → ∃ k : Nat, (iterW k (Val s)) % 2 = 1 := by
    intro s hacc
    induction hacc with
    | intro s _ ih =>
      intro hc hs
      have hpos : 1 ≤ Val s := val_canonical_pos hc
      by_cases hodd : Val s % 2 = 1
      · exact ⟨0, by simp [iterW, hodd]⟩
      · have heven : Val s % 2 = 0 := by omega
        have hgt : 1 < Val s := by omega
        obtain ⟨s', s'', hX, hDT, _, _⟩ := exists_dt_step_of_gt_one hc hgt
        have hc' : Canonical s' := canonical_steps_X hc hX
        have hv' : Val s' = Val s := val_steps_X hX
        have hW_step : ∃ s''', Step DW'_rules s' s''' ∧ Canonical s''' ∧
            Val s''' = WMap (Val s) := by
          obtain ⟨p, q, r, hr, hs'_eq, _⟩ := step_elim hDT
          rcases hc' with ⟨mid', hmid', hs'_can⟩
          have h_eq : Sym.lmark :: mid' ++ [Sym.rmark] = p ++ r.lhs ++ q := hs'_can.symm.trans hs'_eq
          simp only [DT_rules, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · have hq : q = [] := suffix_eq_nil_of_rmark (pre := [.f]) hmid' h_eq
            subst hq
            obtain ⟨p', rfl⟩ := p_ne_nil_of_head_ne_lmark (by decide : Sym.f ≠ .lmark)
              (by simpa [List.append_assoc] using h_eq :
                Sym.lmark :: mid' ++ [Sym.rmark] = p ++ (.f :: [.rmark]) ++ [])
            have h_eq' : (Sym.lmark :: mid') ++ [Sym.rmark] = (Sym.lmark :: (p' ++ [.f])) ++ [Sym.rmark] := by
              simpa [List.append_assoc] using h_eq
            have hfront := (append_singleton_inj h_eq').1
            have hmid'_eq : mid' = p' ++ [.f] := by injection hfront
            have hp' : ∀ z ∈ p', z ≠ .lmark ∧ z ≠ .rmark := fun z hz =>
              hmid' z (by rw [hmid'_eq]; simp [hz])
            let s''' := (.lmark :: p') ++ [.d0, .rmark]
            have hmem_dw : ({ lhs := [.f, .rmark], rhs := [.d0, .rmark] } : Rule Sym) ∈ DW'_rules := by decide
            have hdw : Step DW'_rules s' s''' := by
              have hs'_f : s' = (.lmark :: p') ++ [.f, .rmark] ++ [] := by
                rw [hs'_eq]
              have hs'''_f : s''' = (.lmark :: p') ++ [.d0, .rmark] ++ [] := by
                simp [s''']
              rw [hs'_f, hs'''_f]
              exact Step.mk (.lmark :: p') [] { lhs := [.f, .rmark], rhs := [.d0, .rmark] } hmem_dw
            refine ⟨s''', hdw, ⟨p' ++ [.d0], fun z hz => ?_, by simp [s''', List.append_assoc]⟩, ?_⟩
            · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
              rcases hz with hp | rfl
              · exact hp' z hp
              · exact ⟨by decide, by decide⟩
            · have hvs' : Val s' = 2 * evalFrom (.lmark :: p') 1 := by
                rw [hs'_eq]
                simp [Val, evalFrom_append, evalFrom, evalSym]
              have hvs''' : Val s''' = 3 * evalFrom (.lmark :: p') 1 := by
                simp [s''', Val, evalFrom_append, evalFrom, evalSym]
              rw [hvs''', ← hv', hvs']
              unfold WMap
              have he2 : (2 * evalFrom (.lmark :: p') 1) % 2 = 0 := by omega
              simp [he2]
          · exfalso
            have hq : q = [] := suffix_eq_nil_of_rmark (pre := [.t]) hmid' h_eq
            subst hq
            have hvs' : Val s' = 2 * evalFrom p 1 + 1 := by
              rw [hs'_eq]
              simp [Val, evalFrom_append, evalFrom, evalSym]
            omega
        obtain ⟨s''', hdw, hc''', hv'''⟩ := hW_step
        have hW_steps : Steps W'_rules s s' :=
          Steps.mono (fun r hr => List.mem_append_right DW'_rules hr) hX
        have hW_step' : Step W'_rules s' s''' :=
          Step.mono (fun r hr => List.mem_append_left X_rules hr) hdw
        have hplus : StepsPlus W'_rules s s''' := hW_steps.tail_to_stepsPlus hW_step'
        have hspf : StepsPlusFrom W'_rules s0 s''' s := stepsPlusFrom_of_stepsPlus hs hplus
        obtain ⟨k', hk'⟩ := ih s''' hspf hc''' (steps_of_stepsPlusFrom hspf)
        exact ⟨k' + 1, by simp [iterW, ← hv''', hk']⟩
  have hres := hrec s0 hacc0 hc0 (Steps.refl s0)
  rwa [val_toCanonical hn] at hres

/-- Farkas' modified Collatz map `F : Nat → Nat` (YAH §4.2). -/
def FarkasF (n : Nat) : Nat :=
  if n % 3 = 1 then (n - 1) / 3
  else if n % 2 = 0 then n / 2
  else (3 * n + 1) / 2

def iterF : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iterF k (FarkasF n)

def FConvergent : Prop :=
  ∀ n : Nat, 1 ≤ n → ∃ k : Nat, iterF k n = 1

/-- Ternary encoding with optional leading `.f` for `F` simulation (YAH §4.2). -/
def toTernaryAux (n : Nat) : List Sym :=
  if h : n < 2 then []
  else if h2 : n = 2 then [.f]
  else
    have : n / 3 < n := by omega
    toTernaryAux (n / 3) ++ [match n % 3 with | 0 => .d0 | 1 => .d1 | _ => .d2]
termination_by n

private def FGood (s : List Sym) : Prop :=
  ∃ (hasF : Bool) (terns : List Sym),
    (∀ x ∈ terns, IsTernary x) ∧
    s = .lmark :: (if hasF then [.f] else []) ++ terns ++ [.rmark]

private theorem fgood_canonical {s : List Sym} (hg : FGood s) : Canonical s := by
  rcases hg with ⟨hasF, terns, hterns, rfl⟩
  refine ⟨(if hasF then [.f] else []) ++ terns, ?_, by simp [List.append_assoc]⟩
  intro x hx
  simp only [List.mem_append] at hx
  rcases hx with hf | ht
  · cases hasF <;> simp at hf
    subst hf; exact ⟨by decide, by decide⟩
  · rcases hterns x ht with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem toTernaryAux_fgood (n : Nat) :
    FGood (.lmark :: toTernaryAux n ++ [.rmark]) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold toTernaryAux
    split
    · exact ⟨false, [], fun _ h => False.elim (List.not_mem_nil _ h), rfl⟩
    · split
      · refine ⟨true, [], fun _ h => False.elim (List.not_mem_nil _ h), rfl⟩
      · obtain ⟨hasF, terns, hterns, h_eq⟩ := ih (n / 3) (by omega)
        have h_eq' : (Sym.lmark :: toTernaryAux (n / 3)) ++ [Sym.rmark] =
            (Sym.lmark :: ((if hasF then [.f] else []) ++ terns)) ++ [Sym.rmark] := by
          simpa [List.append_assoc] using h_eq
        have hfront := (append_singleton_inj h_eq').1
        have h_mid : toTernaryAux (n / 3) = (if hasF then [.f] else []) ++ terns := by
          injection hfront
        let d := match n % 3 with | 0 => Sym.d0 | 1 => Sym.d1 | _ => Sym.d2
        have hd : IsTernary d := by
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

private theorem val_toTernaryAux {n : Nat} (hn : 1 ≤ n) :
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

private theorem iterF_small {n : Nat} (hn1 : 1 ≤ n) (hn5 : n ≤ 5) :
    ∃ k : Nat, iterF k n = 1 := by
  have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨3, by decide⟩

private theorem push_binary_prefix (hasF : Bool) (terns : List Sym)
    (htern : ∀ x ∈ terns, IsTernary x)
    {x : Sym} (hx_tern : IsTernary x)
    (hge : 6 ≤ Val (.lmark :: (if hasF then [.f] else []) ++ terns ++ [x, .rmark])) :
    ∃ (hasF' : Bool) (pre' : List Sym) (b' : Sym),
      (b' = .f ∨ b' = .t) ∧ (∀ z ∈ pre', IsTernary z) ∧
      Steps X_rules (.lmark :: (if hasF then [.f] else []) ++ terns ++ [x, .rmark])
        (.lmark :: (if hasF' then [.f] else []) ++ pre' ++ [b', x, .rmark]) := by
  cases hasF
  · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append] at hge ⊢
    have hne : terns ≠ [] := by
      intro hnil
      subst hnil
      rcases hx_tern with rfl | rfl | rfl <;> simp [Val, evalFrom, evalSym] at hge
    cases terns with
    | nil => exact False.elim (hne rfl)
    | cons d ds =>
      have hd := htern d (by simp)
      have hds : ∀ z ∈ ds, IsTernary z := fun z hz => htern z (by simp [hz])
      have hexp : ∃ (hasF' : Bool) (b0 : Sym), (b0 = .f ∨ b0 = .t) ∧
          Step B_rules (.lmark :: (d :: ds) ++ [x, .rmark])
            (.lmark :: (if hasF' then [.f] else []) ++ [b0] ++ ds ++ [x, .rmark]) := by
        rcases hd with rfl | rfl | rfl
        · refine ⟨false, .t, Or.inr rfl, ?_⟩
          have hmem : ({ lhs := [.lmark, .d0], rhs := [.lmark, .t] } : Rule Sym) ∈ B_rules := by decide
          have h1 : .lmark :: (.d0 :: ds) ++ [x, .rmark] = [] ++ [.lmark, .d0] ++ (ds ++ [x, .rmark]) := rfl
          have h2 : .lmark :: (if false then [.f] else []) ++ [.t] ++ ds ++ [x, .rmark] =
              [] ++ [.lmark, .t] ++ (ds ++ [x, .rmark]) := by simp [List.append_assoc]
          rw [h1, h2]
          exact Step.mk [] (ds ++ [x, .rmark]) { lhs := [.lmark, .d0], rhs := [.lmark, .t] } hmem
        · refine ⟨true, .f, Or.inl rfl, ?_⟩
          have hmem : ({ lhs := [.lmark, .d1], rhs := [.lmark, .f, .f] } : Rule Sym) ∈ B_rules := by decide
          have h1 : .lmark :: (.d1 :: ds) ++ [x, .rmark] = [] ++ [.lmark, .d1] ++ (ds ++ [x, .rmark]) := rfl
          have h2 : .lmark :: (if true then [.f] else []) ++ [.f] ++ ds ++ [x, .rmark] =
              [] ++ [.lmark, .f, .f] ++ (ds ++ [x, .rmark]) := by simp [List.append_assoc]
          rw [h1, h2]
          exact Step.mk [] (ds ++ [x, .rmark]) { lhs := [.lmark, .d1], rhs := [.lmark, .f, .f] } hmem
        · refine ⟨true, .t, Or.inr rfl, ?_⟩
          have hmem : ({ lhs := [.lmark, .d2], rhs := [.lmark, .f, .t] } : Rule Sym) ∈ B_rules := by decide
          have h1 : .lmark :: (.d2 :: ds) ++ [x, .rmark] = [] ++ [.lmark, .d2] ++ (ds ++ [x, .rmark]) := rfl
          have h2 : .lmark :: (if true then [.f] else []) ++ [.t] ++ ds ++ [x, .rmark] =
              [] ++ [.lmark, .f, .t] ++ (ds ++ [x, .rmark]) := by simp [List.append_assoc]
          rw [h1, h2]
          exact Step.mk [] (ds ++ [x, .rmark]) { lhs := [.lmark, .d2], rhs := [.lmark, .f, .t] } hmem
      rcases hexp with ⟨hasF', b0, hb0, hstepB⟩
      have hstepX : Step X_rules (.lmark :: (d :: ds) ++ [x, .rmark])
          (.lmark :: (if hasF' then [.f] else []) ++ [b0] ++ ds ++ [x, .rmark]) :=
        Step.mono (fun r hr => List.mem_append_right A_rules hr) hstepB
      obtain ⟨pre', b', hb', hpre', hpushA⟩ :=
        push_binary_across_tern_open (if hasF' then [.f] else []) ds [x, .rmark] b0 hb0 hds
      have hpushA' : Steps A_rules
          (.lmark :: (if hasF' then [.f] else []) ++ [b0] ++ ds ++ [x, .rmark])
          (.lmark :: (if hasF' then [.f] else []) ++ pre' ++ [b', x, .rmark]) := by
        simpa [List.append_assoc] using hpushA
      exact ⟨hasF', pre', b', hb', hpre', Steps.head hstepX
        (Steps.mono (fun r hr => List.mem_append_left B_rules hr) hpushA')⟩
  · simp only [↓reduceIte] at hge ⊢
    obtain ⟨pre', b', hb', hpre', hpushA⟩ :=
      push_binary_across_tern_open [] terns [x, .rmark] .f (Or.inl rfl) htern
    have hpushA' : Steps A_rules
        (.lmark :: [.f] ++ terns ++ [x, .rmark])
        (.lmark :: (if false then [.f] else []) ++ pre' ++ [b', x, .rmark]) := by
      simpa [List.append_assoc] using hpushA
    exact ⟨false, pre', b', hb', hpre', Steps.mono (fun r hr => List.mem_append_left B_rules hr) hpushA'⟩

private theorem exists_step_F_of_ge_six {s : List Sym} (hg : FGood s) (hv : 6 ≤ Val s) :
    ∃ s', StepsPlus F_rules s s' ∧ FGood s' ∧ Val s' = FarkasF (Val s) := by
  rcases hg with ⟨hasF, terns, hterns, rfl⟩
  have hne : terns ≠ [] := by
    intro hnil
    subst hnil
    cases hasF <;> simp [Val, evalFrom, evalSym] at hv
  obtain ⟨pre, last, hterns_eq⟩ := exists_snoc_of_ne_nil hne
  have hpre : ∀ z ∈ pre, IsTernary z := fun z hz =>
    hterns z (by rw [hterns_eq]; exact List.mem_append_left [last] hz)
  have hlast : IsTernary last :=
    hterns last (by rw [hterns_eq]; simp)
  rw [hterns_eq] at hv ⊢
  have hs_assoc : .lmark :: (if hasF then [.f] else []) ++ (pre ++ [last]) ++ [.rmark] =
      .lmark :: (if hasF then [.f] else []) ++ pre ++ [last, .rmark] := by
    simp [List.append_assoc]
  rw [hs_assoc] at hv ⊢
  rcases hlast with rfl | rfl | rfl
  · -- `last = .d0`
    obtain ⟨hasF', pre', b', hb', hpre', hpushX⟩ :=
      push_binary_prefix hasF pre hpre (Or.inl rfl) hv
    have hv_eq := val_steps_X hpushX
    let p_base := .lmark :: (if hasF' then [.f] else []) ++ pre'
    let x := evalFrom p_base 1
    have hF_push : Steps F_rules
        (.lmark :: (if hasF then [.f] else []) ++ pre ++ [.d0, .rmark])
        (p_base ++ [b', .d0, .rmark]) := by
      simpa [p_base, List.append_assoc] using
        Steps.mono (fun r hr => List.mem_append_right DF_rules hr) hpushX
    have hv_base : Val (p_base ++ [b', .d0, .rmark]) =
        Val (.lmark :: (if hasF then [.f] else []) ++ pre ++ [.d0, .rmark]) := by
      simpa [p_base, List.append_assoc] using hv_eq
    rcases hb' with rfl | rfl
    · have hmemA : ({ lhs := [.f, .d0], rhs := [.d0, .f] } : Rule Sym) ∈ F_rules := by decide
      have hmemDF : ({ lhs := [.d0, .f, .rmark], rhs := [.d0, .rmark] } : Rule Sym) ∈ F_rules := by decide
      have hA : Step F_rules (p_base ++ [.f, .d0, .rmark]) (p_base ++ [.d0, .f, .rmark]) := by
        have h1 : p_base ++ [.f, .d0, .rmark] = p_base ++ [.f, .d0] ++ [.rmark] := by simp [List.append_assoc]
        have h2 : p_base ++ [.d0, .f, .rmark] = p_base ++ [.d0, .f] ++ [.rmark] := by simp [List.append_assoc]
        rw [h1, h2]
        exact Step.mk p_base [.rmark] { lhs := [.f, .d0], rhs := [.d0, .f] } hmemA
      have hDF : Step F_rules (p_base ++ [.d0, .f, .rmark]) (p_base ++ [.d0, .rmark]) := by
        have h1 : p_base ++ [.d0, .f, .rmark] = p_base ++ [.d0, .f, .rmark] ++ [] := by simp
        have h2 : p_base ++ [.d0, .rmark] = p_base ++ [.d0, .rmark] ++ [] := by simp
        rw [h1, h2]
        exact Step.mk p_base [] { lhs := [.d0, .f, .rmark], rhs := [.d0, .rmark] } hmemDF
      refine ⟨p_base ++ [.d0, .rmark], (hF_push.tail hA).tail_to_stepsPlus hDF,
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
        unfold FarkasF
        have hm3 : (6 * x) % 3 ≠ 1 := by omega
        have hm2 : (6 * x) % 2 = 0 := by omega
        simp [hm3, hm2]
        omega
    · have hmemA : ({ lhs := [.t, .d0], rhs := [.d1, .t] } : Rule Sym) ∈ F_rules := by decide
      have hmemDF : ({ lhs := [.d1, .t, .rmark], rhs := [.d1, .d2, .rmark] } : Rule Sym) ∈ F_rules := by decide
      have hA : Step F_rules (p_base ++ [.t, .d0, .rmark]) (p_base ++ [.d1, .t, .rmark]) := by
        have h1 : p_base ++ [.t, .d0, .rmark] = p_base ++ [.t, .d0] ++ [.rmark] := by simp [List.append_assoc]
        have h2 : p_base ++ [.d1, .t, .rmark] = p_base ++ [.d1, .t] ++ [.rmark] := by simp [List.append_assoc]
        rw [h1, h2]
        exact Step.mk p_base [.rmark] { lhs := [.t, .d0], rhs := [.d1, .t] } hmemA
      have hDF : Step F_rules (p_base ++ [.d1, .t, .rmark]) (p_base ++ [.d1, .d2, .rmark]) := by
        have h1 : p_base ++ [.d1, .t, .rmark] = p_base ++ [.d1, .t, .rmark] ++ [] := by simp
        have h2 : p_base ++ [.d1, .d2, .rmark] = p_base ++ [.d1, .d2, .rmark] ++ [] := by simp
        rw [h1, h2]
        exact Step.mk p_base [] { lhs := [.d1, .t, .rmark], rhs := [.d1, .d2, .rmark] } hmemDF
      refine ⟨p_base ++ [.d1, .d2, .rmark], (hF_push.tail hA).tail_to_stepsPlus hDF,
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
        unfold FarkasF
        rw [if_neg (by omega), if_neg (by omega)]
        omega
  · -- `last = .d1`
    let p_base := .lmark :: (if hasF then [.f] else []) ++ pre
    let x := evalFrom p_base 1
    have hmemDF : ({ lhs := [.d1, .rmark], rhs := [.rmark] } : Rule Sym) ∈ F_rules := by decide
    have hDF : Step F_rules (p_base ++ [.d1, .rmark]) (p_base ++ [.rmark]) := by
      have h1 : p_base ++ [.d1, .rmark] = p_base ++ [.d1, .rmark] ++ [] := by simp
      have h2 : p_base ++ [.rmark] = p_base ++ [.rmark] ++ [] := by simp
      rw [h1, h2]
      exact Step.mk p_base [] { lhs := [.d1, .rmark], rhs := [.rmark] } hmemDF
    refine ⟨p_base ++ [.rmark], StepsPlus.single (by simpa [p_base, List.append_assoc] using hDF),
      ⟨hasF, pre, hpre, by simp [p_base, List.append_assoc]⟩, ?_⟩
    have hv1 : Val (p_base ++ [.d1, .rmark]) = 3 * x + 1 := by
      simp [Val, evalFrom_append, evalFrom, evalSym, x]
    have hv2 : Val (p_base ++ [.rmark]) = x := by
      simp [Val, evalFrom_append, evalFrom, evalSym, x]
    have h_eq : .lmark :: (if hasF then [.f] else []) ++ pre ++ [.d1, .rmark] = p_base ++ [.d1, .rmark] := by
      simp [p_base, List.append_assoc]
    rw [hv2, h_eq, hv1]
    unfold FarkasF
    rw [if_pos (by omega)]
    omega
  · -- `last = .d2`
    obtain ⟨hasF', pre', b', hb', hpre', hpushX⟩ :=
      push_binary_prefix hasF pre hpre (Or.inr (Or.inr rfl)) hv
    have hv_eq := val_steps_X hpushX
    let p_base := .lmark :: (if hasF' then [.f] else []) ++ pre'
    let x := evalFrom p_base 1
    have hF_push : Steps F_rules
        (.lmark :: (if hasF then [.f] else []) ++ pre ++ [.d2, .rmark])
        (p_base ++ [b', .d2, .rmark]) := by
      simpa [p_base, List.append_assoc] using
        Steps.mono (fun r hr => List.mem_append_right DF_rules hr) hpushX
    have hv_base : Val (p_base ++ [b', .d2, .rmark]) =
        Val (.lmark :: (if hasF then [.f] else []) ++ pre ++ [.d2, .rmark]) := by
      simpa [p_base, List.append_assoc] using hv_eq
    rcases hb' with rfl | rfl
    · have hmemA : ({ lhs := [.f, .d2], rhs := [.d1, .f] } : Rule Sym) ∈ F_rules := by decide
      have hmemDF : ({ lhs := [.d1, .f, .rmark], rhs := [.d1, .rmark] } : Rule Sym) ∈ F_rules := by decide
      have hA : Step F_rules (p_base ++ [.f, .d2, .rmark]) (p_base ++ [.d1, .f, .rmark]) := by
        have h1 : p_base ++ [.f, .d2, .rmark] = p_base ++ [.f, .d2] ++ [.rmark] := by simp [List.append_assoc]
        have h2 : p_base ++ [.d1, .f, .rmark] = p_base ++ [.d1, .f] ++ [.rmark] := by simp [List.append_assoc]
        rw [h1, h2]
        exact Step.mk p_base [.rmark] { lhs := [.f, .d2], rhs := [.d1, .f] } hmemA
      have hDF : Step F_rules (p_base ++ [.d1, .f, .rmark]) (p_base ++ [.d1, .rmark]) := by
        have h1 : p_base ++ [.d1, .f, .rmark] = p_base ++ [.d1, .f, .rmark] ++ [] := by simp
        have h2 : p_base ++ [.d1, .rmark] = p_base ++ [.d1, .rmark] ++ [] := by simp
        rw [h1, h2]
        exact Step.mk p_base [] { lhs := [.d1, .f, .rmark], rhs := [.d1, .rmark] } hmemDF
      refine ⟨p_base ++ [.d1, .rmark], (hF_push.tail hA).tail_to_stepsPlus hDF,
        ⟨hasF', pre' ++ [.d1], fun z hz => ?_, by simp [p_base, List.append_assoc]⟩, ?_⟩
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with hp | rfl
        · exact hpre' z hp
        · exact Or.inr (Or.inl rfl)
      · have hv1 : Val (p_base ++ [.f, .d2, .rmark]) = 6 * x + 2 := by
          simp [Val, evalFrom_append, evalFrom, evalSym, x]; omega
        have hv2 : Val (p_base ++ [.d1, .rmark]) = 3 * x + 1 := by
          simp [Val, evalFrom_append, evalFrom, evalSym, x]
        rw [hv2, ← hv_base, hv1]
        unfold FarkasF
        have hm3 : (6 * x + 2) % 3 ≠ 1 := by omega
        have hm2 : (6 * x + 2) % 2 = 0 := by omega
        simp [hm3, hm2]
        omega
    · have hmemA : ({ lhs := [.t, .d2], rhs := [.d2, .t] } : Rule Sym) ∈ F_rules := by decide
      have hmemDF : ({ lhs := [.d2, .t, .rmark], rhs := [.d2, .d2, .rmark] } : Rule Sym) ∈ F_rules := by decide
      have hA : Step F_rules (p_base ++ [.t, .d2, .rmark]) (p_base ++ [.d2, .t, .rmark]) := by
        have h1 : p_base ++ [.t, .d2, .rmark] = p_base ++ [.t, .d2] ++ [.rmark] := by simp [List.append_assoc]
        have h2 : p_base ++ [.d2, .t, .rmark] = p_base ++ [.d2, .t] ++ [.rmark] := by simp [List.append_assoc]
        rw [h1, h2]
        exact Step.mk p_base [.rmark] { lhs := [.t, .d2], rhs := [.d2, .t] } hmemA
      have hDF : Step F_rules (p_base ++ [.d2, .t, .rmark]) (p_base ++ [.d2, .d2, .rmark]) := by
        have h1 : p_base ++ [.d2, .t, .rmark] = p_base ++ [.d2, .t, .rmark] ++ [] := by simp
        have h2 : p_base ++ [.d2, .d2, .rmark] = p_base ++ [.d2, .d2, .rmark] ++ [] := by simp
        rw [h1, h2]
        exact Step.mk p_base [] { lhs := [.d2, .t, .rmark], rhs := [.d2, .d2, .rmark] } hmemDF
      refine ⟨p_base ++ [.d2, .d2, .rmark], (hF_push.tail hA).tail_to_stepsPlus hDF,
        ⟨hasF', pre' ++ [.d2, .d2], fun z hz => ?_, by simp [p_base, List.append_assoc]⟩, ?_⟩
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with hp | rfl | rfl
        · exact hpre' z hp
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inr rfl)
      · have hv1 : Val (p_base ++ [.t, .d2, .rmark]) = 6 * x + 5 := by
          simp [Val, evalFrom_append, evalFrom, evalSym, x]; omega
        have hv2 : Val (p_base ++ [.d2, .d2, .rmark]) = 9 * x + 8 := by
          simp [Val, evalFrom_append, evalFrom, evalSym, x]; omega
        rw [hv2, ← hv_base, hv1]
        unfold FarkasF
        have hm3 : (6 * x + 5) % 3 ≠ 1 := by omega
        have hm2 : (6 * x + 5) % 2 ≠ 0 := by omega
        simp [hm3, hm2]
        omega

/-- `SN F_rules` implies `FConvergent` (YAH §4.2). -/
theorem farkas_convergent_of_sn_F (hsn : SN F_rules) : FConvergent := by
  have hwf := (terminatesOn_iff_wf F_rules FGood).mp (terminatesOn_of_sn hsn)
  intro n hn
  by_cases hn5 : n ≤ 5
  · exact iterF_small hn hn5
  · let s0 := .lmark :: toTernaryAux n ++ [.rmark]
    have hg0 : FGood s0 := toTernaryAux_fgood n
    have hacc0 : Acc (StepsPlusFrom F_rules s0) s0 := acc_stepsPlusFrom hg0 (hwf.apply s0)
    have hrec : ∀ s, Acc (StepsPlusFrom F_rules s0) s →
        FGood s → Steps F_rules s0 s → ∃ k : Nat, iterF k (Val s) = 1 := by
      intro s hacc
      induction hacc with
      | intro s _ ih =>
        intro hg hs
        have hpos : 1 ≤ Val s := val_canonical_pos (fgood_canonical hg)
        by_cases hs5 : Val s ≤ 5
        · exact iterF_small hpos hs5
        · have hge6 : 6 ≤ Val s := by omega
          obtain ⟨s', hplus, hg', hv'⟩ := exists_step_F_of_ge_six hg hge6
          have hspf : StepsPlusFrom F_rules s0 s' s := stepsPlusFrom_of_stepsPlus hs hplus
          obtain ⟨k', hk'⟩ := ih s' hspf hg' (steps_of_stepsPlusFrom hspf)
          exact ⟨k' + 1, by simp [iterF, ← hv', hk']⟩
    have hres := hrec s0 hacc0 hg0 (Steps.refl s0)
    rwa [val_toTernaryAux hn] at hres

/-- Subsystem `T \ {r}` obtained by removing rule `r` from `T_rules`. -/
def TWithout (r : Rule Sym) : SRS Sym :=
  T_rules.filter (fun x => !decide (x = r))

/-- General rule-avoidance bridge for `T \ {r}` (YAH §4.3):
    if `T \ {r}` is terminating, any positive integer `n` admitting a `T \ {r}`-simulation
    must reach `1` under `iterT`. -/
theorem avoiding_rule_convergent_of_sn (r : Rule Sym) (hsn : SN (TWithout r))
    (n : Nat) (_hn : 1 ≤ n)
    (hsim : ∃ f : Nat → List Sym, Canonical (f 0) ∧ Val (f 0) = n ∧
      ∀ i, Val (f i) ≠ 1 → StepsPlus (TWithout r) (f i) (f (i + 1)) ∧
        Val (f (i + 1)) = T (Val (f i))) :
    ∃ k : Nat, iterT k n = 1 := by
  obtain ⟨f, hc0, hf0, hfstep⟩ := hsim
  apply Classical.byContradiction
  intro hnone
  have hne1 : ∀ i, Val (f i) ≠ 1 := by
    have hval : ∀ i, Val (f i) = iterT i n := by
      intro i
      induction i with
      | zero => exact hf0
      | succ j ih =>
        have hj_ne : Val (f j) ≠ 1 := by
          rw [ih]
          intro heq
          exact hnone ⟨j, heq⟩
        rw [(hfstep j hj_ne).2, ih]
        exact (iterT_succ_right j n).symm
    intro i hi
    rw [hval i] at hi
    exact hnone ⟨i, hi⟩
  have hwf := (terminatesOn_iff_wf (TWithout r) Canonical).mp (terminatesOn_of_sn hsn)
  have hacc0 : Acc (StepsPlusFrom (TWithout r) (f 0)) (f 0) :=
    acc_stepsPlusFrom hc0 (hwf.apply (f 0))
  have hno : ∀ s, Acc (StepsPlusFrom (TWithout r) (f 0)) s →
      ∀ i, f i = s → Steps (TWithout r) (f 0) s → False := by
    intro s hacc
    induction hacc with
    | intro s _ ih =>
      intro i hi hsteps
      subst hi
      have hplus := (hfstep i (hne1 i)).1
      have hspf := stepsPlusFrom_of_stepsPlus hsteps hplus
      exact ih (f (i + 1)) hspf (i + 1) rfl (steps_of_stepsPlusFrom hspf)
  exact hno (f 0) hacc0 0 rfl (Steps.refl (f 0))

/-- Arithmetic bridge for `T \ {t▷ → 2▷}`: trajectories avoiding odd steps converge. -/
theorem even_trajectory_convergent_of_sn_without_t_rmark
    (hsn : SN (TWithout { lhs := [.t, .rmark], rhs := [.d2, .rmark] })) :
    ∀ n : Nat, 1 ≤ n → (∀ k : Nat, iterT k n ≠ 1 → iterT k n % 2 = 0) →
      ∃ k : Nat, iterT k n = 1 := by
  let r0 : Rule Sym := { lhs := [.t, .rmark], rhs := [.d2, .rmark] }
  have hX_sub : ∀ r ∈ X_rules, r ∈ TWithout r0 := by
    intro r hr
    refine List.mem_filter.mpr ⟨List.mem_append_right DT_rules hr, ?_⟩
    simp only [X_rules, A_rules, B_rules, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;> decide
  have hf_sub : ({ lhs := [.f, .rmark], rhs := [.rmark] } : Rule Sym) ∈ TWithout r0 := by
    decide
  have hwf := (terminatesOn_iff_wf (TWithout r0) Canonical).mp (terminatesOn_of_sn hsn)
  intro n hn heven
  let s0 := toCanonical n
  have hc0 : Canonical s0 := canonical_toCanonical n
  have hacc0 : Acc (StepsPlusFrom (TWithout r0) s0) s0 := acc_stepsPlusFrom hc0 (hwf.apply s0)
  have hrec : ∀ s, Acc (StepsPlusFrom (TWithout r0) s0) s →
      Canonical s → Steps (TWithout r0) s0 s →
      (∀ k, iterT k (Val s) ≠ 1 → iterT k (Val s) % 2 = 0) →
      ∃ k : Nat, iterT k (Val s) = 1 := by
    intro s hacc
    induction hacc with
    | intro s _ ih =>
      intro hc hs hev
      by_cases hv1 : Val s = 1
      · exact ⟨0, by simp [iterT, hv1]⟩
      · have hpos := val_canonical_pos hc
        have hev0 : Val s % 2 = 0 := hev 0 (by simpa [iterT] using hv1)
        have hgt : 1 < Val s := by omega
        obtain ⟨s', s'', hX, hDT, hc'', hv''⟩ := exists_dt_step_of_gt_one hc hgt
        have hc' : Canonical s' := canonical_steps_X hc hX
        have hv' : Val s' = Val s := val_steps_X hX
        have hDT_mem : Step (TWithout r0) s' s'' := by
          obtain ⟨p, q, r, hr, hs'_eq, ht_eq⟩ := step_elim hDT
          simp only [DT_rules, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · rw [hs'_eq, ht_eq]
            exact Step.mk p q _ hf_sub
          · exfalso
            rcases hc' with ⟨mid', hmid', hs'_can⟩
            have hq : q = [] :=
              suffix_eq_nil_of_rmark (pre := [.t]) hmid' (hs'_can.symm.trans hs'_eq)
            subst hq
            have hvs' : Val s' = 2 * evalFrom p 1 + 1 := by
              rw [hs'_eq]
              simp [Val, evalFrom_append, evalFrom, evalSym]
            omega
        have hplus : StepsPlus (TWithout r0) s s'' :=
          (Steps.mono hX_sub hX).tail_to_stepsPlus hDT_mem
        have hspf := stepsPlusFrom_of_stepsPlus hs hplus
        have hev' : ∀ k, iterT k (Val s'') ≠ 1 → iterT k (Val s'') % 2 = 0 := by
          intro k hk
          rw [hv'']
          exact hev (k + 1) (by simpa [iterT, ← hv''] using hk)
        obtain ⟨k', hk'⟩ := ih s'' hspf hc'' (steps_of_stepsPlusFrom hspf) hev'
        exact ⟨k' + 1, by simp [iterT, ← hv'', hk']⟩
  have hres := hrec s0 hacc0 hc0 (Steps.refl s0) (by rwa [val_toCanonical hn])
  rwa [val_toCanonical hn] at hres

/-- Arithmetic bridge for `T \ {f▷ → ▷}`: trajectories avoiding even steps converge. -/
theorem odd_trajectory_convergent_of_sn_without_f_rmark
    (hsn : SN (TWithout { lhs := [.f, .rmark], rhs := [.rmark] })) :
    ∀ n : Nat, 1 ≤ n → (∀ k : Nat, iterT k n ≠ 1 → iterT k n % 2 = 1) →
      ∃ k : Nat, iterT k n = 1 := by
  let r0 : Rule Sym := { lhs := [.f, .rmark], rhs := [.rmark] }
  have hX_sub : ∀ r ∈ X_rules, r ∈ TWithout r0 := by
    intro r hr
    refine List.mem_filter.mpr ⟨List.mem_append_right DT_rules hr, ?_⟩
    simp only [X_rules, A_rules, B_rules, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;> decide
  have ht_sub : ({ lhs := [.t, .rmark], rhs := [.d2, .rmark] } : Rule Sym) ∈ TWithout r0 := by
    decide
  have hwf := (terminatesOn_iff_wf (TWithout r0) Canonical).mp (terminatesOn_of_sn hsn)
  intro n hn hodd
  let s0 := toCanonical n
  have hc0 : Canonical s0 := canonical_toCanonical n
  have hacc0 : Acc (StepsPlusFrom (TWithout r0) s0) s0 := acc_stepsPlusFrom hc0 (hwf.apply s0)
  have hrec : ∀ s, Acc (StepsPlusFrom (TWithout r0) s0) s →
      Canonical s → Steps (TWithout r0) s0 s →
      (∀ k, iterT k (Val s) ≠ 1 → iterT k (Val s) % 2 = 1) →
      ∃ k : Nat, iterT k (Val s) = 1 := by
    intro s hacc
    induction hacc with
    | intro s _ ih =>
      intro hc hs hod
      by_cases hv1 : Val s = 1
      · exact ⟨0, by simp [iterT, hv1]⟩
      · have hpos := val_canonical_pos hc
        have hod0 : Val s % 2 = 1 := hod 0 (by simpa [iterT] using hv1)
        have hgt : 1 < Val s := by omega
        obtain ⟨s', s'', hX, hDT, hc'', hv''⟩ := exists_dt_step_of_gt_one hc hgt
        have hc' : Canonical s' := canonical_steps_X hc hX
        have hv' : Val s' = Val s := val_steps_X hX
        have hDT_mem : Step (TWithout r0) s' s'' := by
          obtain ⟨p, q, r, hr, hs'_eq, ht_eq⟩ := step_elim hDT
          simp only [DT_rules, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exfalso
            rcases hc' with ⟨mid', hmid', hs'_can⟩
            have hq : q = [] :=
              suffix_eq_nil_of_rmark (pre := [.f]) hmid' (hs'_can.symm.trans hs'_eq)
            subst hq
            have hvs' : Val s' = 2 * evalFrom p 1 := by
              rw [hs'_eq]
              simp [Val, evalFrom_append, evalFrom, evalSym]
            omega
          · rw [hs'_eq, ht_eq]
            exact Step.mk p q _ ht_sub
        have hplus : StepsPlus (TWithout r0) s s'' :=
          (Steps.mono hX_sub hX).tail_to_stepsPlus hDT_mem
        have hspf := stepsPlusFrom_of_stepsPlus hs hplus
        have hod' : ∀ k, iterT k (Val s'') ≠ 1 → iterT k (Val s'') % 2 = 1 := by
          intro k hk
          rw [hv'']
          exact hod (k + 1) (by simpa [iterT, ← hv''] using hk)
        obtain ⟨k', hk'⟩ := ih s'' hspf hc'' (steps_of_stepsPlusFrom hspf) hod'
        exact ⟨k' + 1, by simp [iterT, ← hv'', hk']⟩
  have hres := hrec s0 hacc0 hc0 (Steps.refl s0) (by rwa [val_toCanonical hn])
  rwa [val_toCanonical hn] at hres

/-- Original (uncompressed) Collatz map `C(n)` and its iterates. -/
def CollatzC (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

def iterC : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iterC k (CollatzC n)

/-! ## 6. Nonterminating Controls (`TMinus_SRS` and `FiveNPlus1_SRS`) -/

/-- Helper to construct a concrete `Step R s t` with type unification via `s, t`. -/
private theorem mkStep {α : Type} {R : SRS α} {s t : List α} (p q : List α) (r : Rule α)
    (hr : r ∈ R) (hs : s = p ++ r.lhs ++ q) (ht : t = p ++ r.rhs ++ q) :
    Step R s t := by
  subst hs; subst ht; exact Step.mk p q r hr

/-- 11-rule mixed-base SRS for `TMinus` (`3n - 1` on positive integers). -/
def TMinus_SRS : SRS Sym :=
  [ { lhs := [.f, .rmark], rhs := [.rmark] }
  , { lhs := [.t, .rmark], rhs := [.d1, .rmark] }
  ] ++ X_rules

/-- Explicit 7-step cycle on `◁ f t ▷` (`Val = 5`, orbit `5 → 7 → 10 → 5`) in `TMinus_SRS`. -/
theorem tminus_cycle_5 :
    StepsPlus TMinus_SRS [.lmark, .f, .t, .rmark] [.lmark, .f, .t, .rmark] := by
  have s1 : Step TMinus_SRS [.lmark, .f, .t, .rmark] [.lmark, .f, .d1, .rmark] :=
    mkStep [.lmark, .f] [] { lhs := [.t, .rmark], rhs := [.d1, .rmark] } (by decide) rfl rfl
  have s2 : Step TMinus_SRS [.lmark, .f, .d1, .rmark] [.lmark, .d0, .t, .rmark] :=
    mkStep [.lmark] [.rmark] { lhs := [.f, .d1], rhs := [.d0, .t] } (by decide) rfl rfl
  have s3 : Step TMinus_SRS [.lmark, .d0, .t, .rmark] [.lmark, .d0, .d1, .rmark] :=
    mkStep [.lmark, .d0] [] { lhs := [.t, .rmark], rhs := [.d1, .rmark] } (by decide) rfl rfl
  have s4 : Step TMinus_SRS [.lmark, .d0, .d1, .rmark] [.lmark, .t, .d1, .rmark] :=
    mkStep [] [.d1, .rmark] { lhs := [.lmark, .d0], rhs := [.lmark, .t] } (by decide) rfl rfl
  have s5 : Step TMinus_SRS [.lmark, .t, .d1, .rmark] [.lmark, .d2, .f, .rmark] :=
    mkStep [.lmark] [.rmark] { lhs := [.t, .d1], rhs := [.d2, .f] } (by decide) rfl rfl
  have s6 : Step TMinus_SRS [.lmark, .d2, .f, .rmark] [.lmark, .d2, .rmark] :=
    mkStep [.lmark, .d2] [] { lhs := [.f, .rmark], rhs := [.rmark] } (by decide) rfl rfl
  have s7 : Step TMinus_SRS [.lmark, .d2, .rmark] [.lmark, .f, .t, .rmark] :=
    mkStep [] [.rmark] { lhs := [.lmark, .d2], rhs := [.lmark, .f, .t] } (by decide) rfl rfl
  exact ((((((StepsPlus.single s1).tail s2).tail s3).tail s4).tail s5).tail s6).tail s7

theorem not_sn_TMinus_SRS : ¬ SN TMinus_SRS :=
  not_sn_of_cycle tminus_cycle_5

theorem no_sound_nat_cert_TMinus (cert : NatRuleCert Sym) :
    checkNatFull cert allSyms TMinus_SRS = false := by
  cases h : checkNatFull cert allSyms TMinus_SRS
  · rfl
  · exact False.elim (not_sn_TMinus_SRS (natural_matrix_sound cert allSyms TMinus_SRS allSyms_complete h))

theorem no_sound_arctic_cert_TMinus (cert : ArcticRuleCert Sym) :
    checkArcticFull cert allSyms TMinus_SRS = false := by
  cases h : checkArcticFull cert allSyms TMinus_SRS
  · rfl
  · exact False.elim (not_sn_TMinus_SRS (arctic_matrix_sound cert allSyms TMinus_SRS allSyms_complete h))

/-- 9-symbol alphabet for the mixed binary–quinary `5n + 1` rewriting system. -/
inductive Sym5 : Type
  | f | t | q0 | q1 | q2 | q3 | q4 | lmark | rmark
  deriving DecidableEq, Repr

def allSyms5 : List Sym5 :=
  [.f, .t, .q0, .q1, .q2, .q3, .q4, .lmark, .rmark]

theorem allSyms5_complete (σ : Sym5) : σ ∈ allSyms5 := by
  cases σ <;> decide

def evalSym5 : Sym5 → Nat → Nat
  | .f, x => 2 * x
  | .t, x => 2 * x + 1
  | .q0, x => 5 * x
  | .q1, x => 5 * x + 1
  | .q2, x => 5 * x + 2
  | .q3, x => 5 * x + 3
  | .q4, x => 5 * x + 4
  | .lmark, _ => 1
  | .rmark, x => x

def evalFrom5 (s : List Sym5) (x : Nat) : Nat :=
  s.foldl (fun acc σ => evalSym5 σ acc) x

def Val5 (s : List Sym5) : Nat :=
  evalFrom5 s 1

/-- 17-rule mixed binary–quinary SRS simulating the compressed `5n + 1` map. -/
def FiveNPlus1_SRS : SRS Sym5 :=
  [ { lhs := [.f, .rmark], rhs := [.rmark] }
  , { lhs := [.t, .rmark], rhs := [.q3, .rmark] }
  , { lhs := [.f, .q0], rhs := [.q0, .f] }
  , { lhs := [.f, .q1], rhs := [.q0, .t] }
  , { lhs := [.f, .q2], rhs := [.q1, .f] }
  , { lhs := [.f, .q3], rhs := [.q1, .t] }
  , { lhs := [.f, .q4], rhs := [.q2, .f] }
  , { lhs := [.t, .q0], rhs := [.q2, .t] }
  , { lhs := [.t, .q1], rhs := [.q3, .f] }
  , { lhs := [.t, .q2], rhs := [.q3, .t] }
  , { lhs := [.t, .q3], rhs := [.q4, .f] }
  , { lhs := [.t, .q4], rhs := [.q4, .t] }
  , { lhs := [.lmark, .q0], rhs := [.lmark, .f, .t] }
  , { lhs := [.lmark, .q1], rhs := [.lmark, .t, .f] }
  , { lhs := [.lmark, .q2], rhs := [.lmark, .t, .t] }
  , { lhs := [.lmark, .q3], rhs := [.lmark, .f, .f, .f] }
  , { lhs := [.lmark, .q4], rhs := [.lmark, .f, .f, .t] }
  ]

/-- Explicit 21-step cycle on `◁ t f t ▷` (`Val5 = 13`, orbit `13 → 33 → 83 → 208 → 104 → 52 → 26 → 13`)
    in `FiveNPlus1_SRS`. -/
theorem fiveNPlus1_cycle_13 :
    StepsPlus FiveNPlus1_SRS [.lmark, .t, .f, .t, .rmark] [.lmark, .t, .f, .t, .rmark] := by
  have s1  : Step FiveNPlus1_SRS [.lmark, .t, .f, .t, .rmark] [.lmark, .t, .f, .q3, .rmark] :=
    mkStep [.lmark, .t, .f] [] { lhs := [.t, .rmark], rhs := [.q3, .rmark] } (by decide) rfl rfl
  have s2  : Step FiveNPlus1_SRS [.lmark, .t, .f, .q3, .rmark] [.lmark, .t, .q1, .t, .rmark] :=
    mkStep [.lmark, .t] [.rmark] { lhs := [.f, .q3], rhs := [.q1, .t] } (by decide) rfl rfl
  have s3  : Step FiveNPlus1_SRS [.lmark, .t, .q1, .t, .rmark] [.lmark, .t, .q1, .q3, .rmark] :=
    mkStep [.lmark, .t, .q1] [] { lhs := [.t, .rmark], rhs := [.q3, .rmark] } (by decide) rfl rfl
  have s4  : Step FiveNPlus1_SRS [.lmark, .t, .q1, .q3, .rmark] [.lmark, .q3, .f, .q3, .rmark] :=
    mkStep [.lmark] [.q3, .rmark] { lhs := [.t, .q1], rhs := [.q3, .f] } (by decide) rfl rfl
  have s5  : Step FiveNPlus1_SRS [.lmark, .q3, .f, .q3, .rmark] [.lmark, .f, .f, .f, .f, .q3, .rmark] :=
    mkStep [] [.f, .q3, .rmark] { lhs := [.lmark, .q3], rhs := [.lmark, .f, .f, .f] } (by decide) rfl rfl
  have s6  : Step FiveNPlus1_SRS [.lmark, .f, .f, .f, .f, .q3, .rmark] [.lmark, .f, .f, .f, .q1, .t, .rmark] :=
    mkStep [.lmark, .f, .f, .f] [.rmark] { lhs := [.f, .q3], rhs := [.q1, .t] } (by decide) rfl rfl
  have s7  : Step FiveNPlus1_SRS [.lmark, .f, .f, .f, .q1, .t, .rmark] [.lmark, .f, .f, .f, .q1, .q3, .rmark] :=
    mkStep [.lmark, .f, .f, .f, .q1] [] { lhs := [.t, .rmark], rhs := [.q3, .rmark] } (by decide) rfl rfl
  have s8  : Step FiveNPlus1_SRS [.lmark, .f, .f, .f, .q1, .q3, .rmark] [.lmark, .f, .f, .q0, .t, .q3, .rmark] :=
    mkStep [.lmark, .f, .f] [.q3, .rmark] { lhs := [.f, .q1], rhs := [.q0, .t] } (by decide) rfl rfl
  have s9  : Step FiveNPlus1_SRS [.lmark, .f, .f, .q0, .t, .q3, .rmark] [.lmark, .f, .f, .q0, .q4, .f, .rmark] :=
    mkStep [.lmark, .f, .f, .q0] [.rmark] { lhs := [.t, .q3], rhs := [.q4, .f] } (by decide) rfl rfl
  have s10 : Step FiveNPlus1_SRS [.lmark, .f, .f, .q0, .q4, .f, .rmark] [.lmark, .f, .f, .q0, .q4, .rmark] :=
    mkStep [.lmark, .f, .f, .q0, .q4] [] { lhs := [.f, .rmark], rhs := [.rmark] } (by decide) rfl rfl
  have s11 : Step FiveNPlus1_SRS [.lmark, .f, .f, .q0, .q4, .rmark] [.lmark, .f, .q0, .f, .q4, .rmark] :=
    mkStep [.lmark, .f] [.q4, .rmark] { lhs := [.f, .q0], rhs := [.q0, .f] } (by decide) rfl rfl
  have s12 : Step FiveNPlus1_SRS [.lmark, .f, .q0, .f, .q4, .rmark] [.lmark, .f, .q0, .q2, .f, .rmark] :=
    mkStep [.lmark, .f, .q0] [.rmark] { lhs := [.f, .q4], rhs := [.q2, .f] } (by decide) rfl rfl
  have s13 : Step FiveNPlus1_SRS [.lmark, .f, .q0, .q2, .f, .rmark] [.lmark, .f, .q0, .q2, .rmark] :=
    mkStep [.lmark, .f, .q0, .q2] [] { lhs := [.f, .rmark], rhs := [.rmark] } (by decide) rfl rfl
  have s14 : Step FiveNPlus1_SRS [.lmark, .f, .q0, .q2, .rmark] [.lmark, .q0, .f, .q2, .rmark] :=
    mkStep [.lmark] [.q2, .rmark] { lhs := [.f, .q0], rhs := [.q0, .f] } (by decide) rfl rfl
  have s15 : Step FiveNPlus1_SRS [.lmark, .q0, .f, .q2, .rmark] [.lmark, .q0, .q1, .f, .rmark] :=
    mkStep [.lmark, .q0] [.rmark] { lhs := [.f, .q2], rhs := [.q1, .f] } (by decide) rfl rfl
  have s16 : Step FiveNPlus1_SRS [.lmark, .q0, .q1, .f, .rmark] [.lmark, .q0, .q1, .rmark] :=
    mkStep [.lmark, .q0, .q1] [] { lhs := [.f, .rmark], rhs := [.rmark] } (by decide) rfl rfl
  have s17 : Step FiveNPlus1_SRS [.lmark, .q0, .q1, .rmark] [.lmark, .f, .t, .q1, .rmark] :=
    mkStep [] [.q1, .rmark] { lhs := [.lmark, .q0], rhs := [.lmark, .f, .t] } (by decide) rfl rfl
  have s18 : Step FiveNPlus1_SRS [.lmark, .f, .t, .q1, .rmark] [.lmark, .f, .q3, .f, .rmark] :=
    mkStep [.lmark, .f] [.rmark] { lhs := [.t, .q1], rhs := [.q3, .f] } (by decide) rfl rfl
  have s19 : Step FiveNPlus1_SRS [.lmark, .f, .q3, .f, .rmark] [.lmark, .f, .q3, .rmark] :=
    mkStep [.lmark, .f, .q3] [] { lhs := [.f, .rmark], rhs := [.rmark] } (by decide) rfl rfl
  have s20 : Step FiveNPlus1_SRS [.lmark, .f, .q3, .rmark] [.lmark, .q1, .t, .rmark] :=
    mkStep [.lmark] [.rmark] { lhs := [.f, .q3], rhs := [.q1, .t] } (by decide) rfl rfl
  have s21 : Step FiveNPlus1_SRS [.lmark, .q1, .t, .rmark] [.lmark, .t, .f, .t, .rmark] :=
    mkStep [] [.t, .rmark] { lhs := [.lmark, .q1], rhs := [.lmark, .t, .f] } (by decide) rfl rfl
  exact ((((((((((((((((((((StepsPlus.single s1).tail s2).tail s3).tail s4).tail s5).tail s6).tail s7).tail s8).tail s9).tail s10).tail s11).tail s12).tail s13).tail s14).tail s15).tail s16).tail s17).tail s18).tail s19).tail s20).tail s21

theorem not_sn_FiveNPlus1_SRS : ¬ SN FiveNPlus1_SRS :=
  not_sn_of_cycle fiveNPlus1_cycle_13

theorem no_sound_nat_cert_FiveNPlus1 (cert : NatRuleCert Sym5) :
    checkNatFull cert allSyms5 FiveNPlus1_SRS = false := by
  cases h : checkNatFull cert allSyms5 FiveNPlus1_SRS
  · rfl
  · exact False.elim (not_sn_FiveNPlus1_SRS (natural_matrix_sound cert allSyms5 FiveNPlus1_SRS allSyms5_complete h))

theorem no_sound_arctic_cert_FiveNPlus1 (cert : ArcticRuleCert Sym5) :
    checkArcticFull cert allSyms5 FiveNPlus1_SRS = false := by
  cases h : checkArcticFull cert allSyms5 FiveNPlus1_SRS
  · rfl
  · exact False.elim (not_sn_FiveNPlus1_SRS (arctic_matrix_sound cert allSyms5 FiveNPlus1_SRS allSyms5_complete h))

end CollatzResearch
