import PxqCycles.Core

/-!
# PxqCycles.GeneralizedCDEAndS4: Pillar 2 (Part A) — Generalized Lemma P, Lemma C,
Theorem CDE, and the Base-Independent Quadratic Deficit Inequality S4

Zero `Mathlib`, zero `sorry`, zero `axiom`, zero `native_decide`.

## Main Theorems
1. **Cyclic Factor Complexity & One-Sided Deficit**:
   - `cycComplexity W L`: number of distinct length-`L` cyclic windows of `W`.
   - `deficitMinus W`, `deficitPlus W`, `deficitPlus_eq_deficitMinus`, `deficit_dStar_eq_one`.
2. **Generalized Lemma P (`lemma_P_pigeonhole_ab`)**:
   For ANY coprime `a ≥ 2, b ≥ 2` and ANY `d ≥ 1`, any primitive `(a, b, d)`-cycle
   with `cycComplexity W L < N` satisfies `a^L ≤ cycleMax N x`.
3. **Generalized Lemma C (`lemma_C_deficit_bound_ab`)**:
   For ANY `a ≥ 2, b ≥ 2` with `b^r ≤ a^N` (`1 ≤ N`), every rotation `s` satisfies
   `wordCAb a b (rotL s W) ≤ r * a^(N - 1) * b^(deficitMinus W)`.
   (Plus minimal counterexample showing `b^r ≤ a^N` is necessary.)
4. **Generalized Theorem CDE (`theorem_CDE_param_ab`, `theorem_CDE_largeN_ab`)**:
   For ANY coprime `a ≥ 2, b ≥ 2`, `d ≥ 1`, if `a^(N - 1) ≤ F * (a^N - b^r)` and
   `F * d * r * b^(deficitMinus W) < a^L`, then every primitive `(a, b, d)`-cycle
   satisfies `cycComplexity W L = N`.
5. **Base-Independent Quadratic Deficit Inequality S4 (`deficitMinus_sq_le_two_deltaCyc`)**:
   `(deficitMinus W - 1)^2 ≤ 2 * deltaCyc N r W` for ALL binary words `1 ≤ r < N`.
   (Discrete torus analogue of Ross 2011 Prop. 1.2 / 1D Gagliardo–Nirenberg.)
6. **Metric-Ball Engines**:
   - `deficitMinus_inHammingBall_le`: `deficitMinus W ≤ 1 + h / 2`.
   - `cycComplexity_inHammingBall_le`: `cycComplexity W L ≤ (h + 1) * L + 1`.
   - `deficitMinus_inSwapBall_le`: `deficitMinus W ≤ 1 + natSqrt (2 * k)`.
   - `cycComplexity_inSwapBall_le`: `cycComplexity W L ≤ (k + 1) * (L + 1)` for `k` adjacent swaps.
-/

namespace PxqCycles

/-! ## Section 1: Cyclic Factor Complexity `cycComplexity` & Dedup Helpers -/

def insertWordDedup (w : List Bool) (acc : List (List Bool)) : List (List Bool) :=
  if acc.contains w then acc else w :: acc

def dedupWords : List (List Bool) → List (List Bool)
  | [] => []
  | w :: ws => insertWordDedup w (dedupWords ws)

def cyclicWindow (W : List Bool) (L t : Nat) : List Bool :=
  (rotL t W).take L

def cyclicWindows (W : List Bool) (L : Nat) : List (List Bool) :=
  (List.range W.length).map (cyclicWindow W L)

def cycComplexity (W : List Bool) (L : Nat) : Nat :=
  (dedupWords (cyclicWindows W L)).length

private theorem contains_iff_mem_bool (w : List Bool) (l : List (List Bool)) :
    l.contains w = true ↔ w ∈ l := by
  induction l with
  | nil => simp [List.contains]
  | cons a as ih =>
    simp only [List.contains, List.elem_cons, List.mem_cons]
    by_cases h : w = a
    · subst h; simp
    · have hbeq : (w == a) = false := by
        cases hb : (w == a) with
        | false => rfl
        | true => exfalso; exact h (eq_of_beq hb)
      simp [hbeq, h, ih]

theorem dedupWords_invariants (l : List (List Bool)) :
    (dedupWords l).Nodup ∧ ∀ w, w ∈ dedupWords l ↔ w ∈ l := by
  induction l with
  | nil => simp [dedupWords]
  | cons a as ih =>
    unfold dedupWords insertWordDedup
    cases hc : (dedupWords as).contains a with
    | true =>
      have hmem : a ∈ dedupWords as := (contains_iff_mem_bool a _).mp hc
      simp only [↓reduceIte]
      refine ⟨ih.1, fun w => ?_⟩
      rw [ih.2 w, List.mem_cons]
      constructor
      · intro hw; exact Or.inr hw
      · rintro (rfl | hw)
        · exact (ih.2 w).mp hmem
        · exact hw
    | false =>
      have hnmem : a ∉ dedupWords as := fun h => by
        have := (contains_iff_mem_bool a _).mpr h; rw [hc] at this; exact Bool.noConfusion this
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨List.nodup_cons.mpr ⟨hnmem, ih.1⟩, fun w => ?_⟩
      simp only [List.mem_cons, ih.2 w]

theorem nodup_length_le_of_subset {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (l1 l2 : List α), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
  intro l1
  induction l1 with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons x xs ih =>
    intro l2 hnd hsub
    simp only [List.nodup_cons] at hnd
    have hx2 : x ∈ l2 := hsub x (List.mem_cons_self x xs)
    have hsub' : ∀ y ∈ xs, y ∈ l2.erase x := fun y hy =>
      (List.mem_erase_of_ne (fun h => hnd.1 (by rw [← h]; exact hy))).mpr (hsub y (List.mem_cons_of_mem x hy))
    have hle := ih (l2.erase x) hnd.2 hsub'
    have hlen_er := List.length_erase_of_mem hx2
    have hpos : 1 ≤ l2.length := by
      cases l2 with | nil => simp at hx2 | cons _ _ => simp
    simp only [List.length_cons]; omega

theorem dedupWords_length_le (l : List (List Bool)) : (dedupWords l).length ≤ l.length := by
  induction l with
  | nil => simp [dedupWords]
  | cons a as ih =>
    unfold dedupWords insertWordDedup
    split <;> simp <;> omega

theorem cycComplexity_le_length (W : List Bool) (L : Nat) : cycComplexity W L ≤ W.length := by
  unfold cycComplexity cyclicWindows
  exact Nat.le_trans (dedupWords_length_le _) (by simp)

theorem cycComplexity_mono (W : List Bool) {L1 L2 : Nat} (hL : L1 ≤ L2) :
    cycComplexity W L1 ≤ cycComplexity W L2 := by
  unfold cycComplexity
  have hnd1 := (dedupWords_invariants (cyclicWindows W L1)).1
  have hsub : ∀ z ∈ dedupWords (cyclicWindows W L1),
      z ∈ (dedupWords (cyclicWindows W L2)).map (List.take L1) := by
    intro z hz
    have hz1 := (dedupWords_invariants (cyclicWindows W L1)).2 z |>.mp hz
    rcases List.mem_map.mp hz1 with ⟨s, hs, rfl⟩
    refine List.mem_map.mpr ⟨cyclicWindow W L2 s, ?_, ?_⟩
    · exact (dedupWords_invariants (cyclicWindows W L2)).2 _ |>.mpr
        (List.mem_map.mpr ⟨s, hs, rfl⟩)
    · simp only [cyclicWindow, List.take_take, Nat.min_eq_left hL]
  have hle := nodup_length_le_of_subset _ _ hnd1 hsub
  rwa [List.length_map] at hle

/-- Finite-prefix search on `0 .. n-1`. -/
def findRangeAux (P : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | n + 1 =>
    match findRangeAux P n with
    | some k => some k
    | none => if P n then some n else none

theorem findRangeAux_spec (P : Nat → Bool) (n : Nat) :
    (∀ k, findRangeAux P n = some k → k < n ∧ P k = true) ∧
    (findRangeAux P n = none → ∀ k < n, P k = false) := by
  induction n with
  | zero => simp [findRangeAux]
  | succ n ih =>
    unfold findRangeAux
    cases h : findRangeAux P n with
    | some k =>
      obtain ⟨hk, hPk⟩ := ih.1 k h
      exact ⟨fun m hm => by injection hm with hmk; subst hmk; exact ⟨by omega, hPk⟩,
        fun hn => by simp at hn⟩
    | none =>
      have hall := ih.2 h
      by_cases hPn : P n = true
      · simp only [hPn, ↓reduceIte]
        exact ⟨fun m hm => by injection hm with hmn; subst hmn; exact ⟨Nat.lt_succ_self n, hPn⟩,
          fun hn => by simp at hn⟩
      · have hPf : P n = false := by cases hb : P n <;> simp_all
        simp only [hPf, Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun m hm => by simp at hm, fun _ k hk => ?_⟩
        by_cases hkn : k = n
        · subst hkn; exact hPf
        · exact hall k (by omega)

theorem exists_of_not_forall_range (P : Nat → Bool) (n : Nat)
    (h : ¬ ∀ k < n, P k = false) : ∃ k < n, P k = true := by
  cases hf : findRangeAux P n with
  | some k => exact ⟨k, (findRangeAux_spec P n).1 k hf⟩
  | none => exact False.elim (h ((findRangeAux_spec P n).2 hf))

private theorem nodup_map_range_dup {α : Type} [DecidableEq α] (f : Nat → α) :
    ∀ n : Nat, ¬ ((List.range n).map f).Nodup → ∃ i j, i < j ∧ j < n ∧ f i = f j := by
  intro n
  induction n with
  | zero => intro h; exfalso; exact h (by simp)
  | succ n ih =>
    intro hnot
    rw [List.range_succ, List.map_append] at hnot
    by_cases hnd_prev : ((List.range n).map f).Nodup
    · by_cases hmem : f n ∈ (List.range n).map f
      · rcases List.mem_map.mp hmem with ⟨i, hi, hfi⟩
        exact ⟨i, n, List.mem_range.mp hi, Nat.lt_succ_self n, hfi⟩
      · exfalso; apply hnot
        have happ : ∀ (l : List α) (x : α), l.Nodup → x ∉ l → (l ++ [x]).Nodup := by
          intro l x hl hx
          induction l with
          | nil => simp
          | cons a as iha =>
            simp only [List.nodup_cons] at hl
            simp only [List.cons_append, List.nodup_cons]
            refine ⟨fun hm => ?_, iha hl.2 (fun h => hx (List.mem_cons_of_mem a h))⟩
            rcases List.mem_append.mp hm with has | hax
            · exact hl.1 has
            · simp at hax; subst hax; exact hx (List.mem_cons_self a as)
        exact happ _ (f n) hnd_prev hmem
    · obtain ⟨i, j, hij, hjn, hfeq⟩ := ih hnd_prev
      exact ⟨i, j, hij, by omega, hfeq⟩

theorem cycComplexity_lt_imp_dup (W : List Bool) (L : Nat)
    (h : cycComplexity W L < W.length) :
    ∃ t1 t2, t1 < t2 ∧ t2 < W.length ∧ cyclicWindow W L t1 = cyclicWindow W L t2 := by
  apply nodup_map_range_dup (cyclicWindow W L) W.length
  intro hnd
  have hle : ((List.range W.length).map (cyclicWindow W L)).length ≤ (dedupWords (cyclicWindows W L)).length := by
    apply nodup_length_le_of_subset _ _ hnd
    intro x hx
    exact (dedupWords_invariants (cyclicWindows W L)).2 x |>.mpr hx
  simp only [List.length_map, List.length_range] at hle
  unfold cycComplexity at h
  omega

private theorem take_append_gen {α : Type} (i : Nat) (a b : List α) :
    (a ++ b).take i = a.take i ++ b.take (i - a.length) := by
  induction a generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i' =>
      simp only [List.cons_append, List.take_succ_cons, List.length_cons, Nat.succ_sub_succ_eq_sub]
      rw [ih i']

private theorem repeatWord_take_le (q : Nat) (u : List Bool) (L : Nat)
    (hq : 1 ≤ q) (hL : L ≤ u.length) :
    (repeatWord q u).take L = u.take L := by
  cases q with
  | zero => omega
  | succ q' => simp only [repeatWord]; exact List.take_append_of_le_length hL

private theorem repeatWord_take_prefix (q : Nat) (u : List Bool) (L : Nat)
    (hq : 1 ≤ q) (hp : u.length ≤ L) :
    ((repeatWord q u).take L).take u.length = u := by
  cases q with
  | zero => omega
  | succ q' =>
    rw [List.take_take, Nat.min_eq_left hp]
    simp only [repeatWord]
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]

private theorem nodup_map_inj_gen {α β : Type} (f : α → β) (l : List α)
    (hnd : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, ih hnd.2 (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    exact hnd.1 (hinj y (List.mem_cons_of_mem _ hy) a (List.mem_cons_self _ _) hfy ▸ hy)

/-- Exact cyclic complexity invariance under word repetition. -/
theorem cycComplexity_repeatWord (q : Nat) (w : List Bool) (L : Nat)
    (hq : 1 ≤ q) (hp : 1 ≤ w.length) :
    cycComplexity (repeatWord q w) L = cycComplexity w L := by
  let p := w.length
  let d := repeatWord q w
  let ds_d := dedupWords (cyclicWindows d L)
  let ds_w := dedupWords (cyclicWindows w L)
  have hinv_d := dedupWords_invariants (cyclicWindows d L)
  have hinv_w := dedupWords_invariants (cyclicWindows w L)
  have hlen_d : d.length = q * p := repeatWord_length q w
  have hd_mem_rep : ∀ z ∈ ds_d, ∃ s < p, z = (repeatWord q (rotL s w)).take L := by
    intro z hz
    rcases List.mem_map.mp ((hinv_d.2 z).mp hz) with ⟨s, _, rfl⟩
    refine ⟨s % p, Nat.mod_lt _ hp, ?_⟩
    unfold cyclicWindow; rw [rotL_repeatWord s q w, ← rotL_mod s w]
  have hw_mem_rep : ∀ u ∈ ds_w, ∃ s < p, u = (rotL s w).take L := by
    intro u hu
    rcases List.mem_map.mp ((hinv_w.2 u).mp hu) with ⟨s, hs, rfl⟩
    exact ⟨s, List.mem_range.mp hs, rfl⟩
  let truncP : List Bool → List Bool := fun z => z.take p
  let padQ : List Bool → List Bool := fun u => (repeatWord q u).take L
  have hle1 : ds_d.length ≤ ds_w.length := by
    have h := nodup_length_le_of_subset (ds_d.map truncP) ds_w
      (nodup_map_inj_gen truncP ds_d hinv_d.1 fun z1 hz1 z2 hz2 htr => by
        obtain ⟨s1, _, rfl⟩ := hd_mem_rep z1 hz1
        obtain ⟨s2, _, rfl⟩ := hd_mem_rep z2 hz2
        by_cases hLp : L ≤ p
        · dsimp [truncP] at htr
          rw [List.take_take, Nat.min_eq_right hLp, List.take_take, Nat.min_eq_right hLp] at htr
          exact htr
        · have hpL : p ≤ L := by omega
          have hu1 := repeatWord_take_prefix q (rotL s1 w) L hq (by rw [rotL_length]; exact hpL)
          have hu2 := repeatWord_take_prefix q (rotL s2 w) L hq (by rw [rotL_length]; exact hpL)
          rw [rotL_length] at hu1 hu2
          dsimp [truncP] at htr; rw [hu1, hu2] at htr; rw [htr])
      (fun x hx => by
        rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩
        obtain ⟨s, hs, rfl⟩ := hd_mem_rep z hz
        apply (hinv_w.2 _).mpr
        refine List.mem_map.mpr ⟨s, List.mem_range.mpr hs, ?_⟩
        unfold cyclicWindow; dsimp [truncP]
        by_cases hLp : L ≤ p
        · rw [repeatWord_take_le q (rotL s w) L hq (by rw [rotL_length]; exact hLp),
              List.take_take, Nat.min_eq_right hLp]
        · have hpL : p ≤ L := by omega
          have hu := repeatWord_take_prefix q (rotL s w) L hq (by rw [rotL_length]; exact hpL)
          rw [rotL_length] at hu
          rw [hu, List.take_of_length_le (by rw [rotL_length]; exact hpL)])
    rwa [List.length_map] at h
  have hle2 : ds_w.length ≤ ds_d.length := by
    have h := nodup_length_le_of_subset (ds_w.map padQ) ds_d
      (nodup_map_inj_gen padQ ds_w hinv_w.1 fun u1 hu1 u2 hu2 hpd => by
        obtain ⟨s1, _, rfl⟩ := hw_mem_rep u1 hu1
        obtain ⟨s2, _, rfl⟩ := hw_mem_rep u2 hu2
        by_cases hLp : L ≤ p
        · have hl1 : ((rotL s1 w).take L).length = L := by rw [List.length_take, rotL_length]; exact Nat.min_eq_left hLp
          have hl2 : ((rotL s2 w).take L).length = L := by rw [List.length_take, rotL_length]; exact Nat.min_eq_left hLp
          dsimp [padQ] at hpd
          rw [repeatWord_take_le q _ L hq (by omega), List.take_take, Nat.min_self,
              repeatWord_take_le q _ L hq (by omega), List.take_take, Nat.min_self] at hpd
          exact hpd
        · have hpL : p ≤ L := by omega
          have ht1 : (rotL s1 w).take L = rotL s1 w := List.take_of_length_le (by rw [rotL_length]; exact hpL)
          have ht2 : (rotL s2 w).take L = rotL s2 w := List.take_of_length_le (by rw [rotL_length]; exact hpL)
          rw [ht1, ht2] at hpd ⊢
          have hpr1 := repeatWord_take_prefix q (rotL s1 w) L hq (by rw [rotL_length]; exact hpL)
          have hpr2 := repeatWord_take_prefix q (rotL s2 w) L hq (by rw [rotL_length]; exact hpL)
          rw [rotL_length] at hpr1 hpr2
          have ht := congrArg (List.take p) hpd
          dsimp [padQ, p] at ht; rwa [hpr1, hpr2] at ht)
      (fun x hx => by
        rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
        obtain ⟨s, hs, rfl⟩ := hw_mem_rep u hu
        apply (hinv_d.2 _).mpr
        refine List.mem_map.mpr ⟨s, List.mem_range.mpr (by rw [hlen_d]; exact Nat.lt_of_lt_of_le hs (Nat.le_mul_of_pos_left p hq)), ?_⟩
        unfold cyclicWindow; dsimp [padQ]
        rw [rotL_repeatWord s q w]
        by_cases hLp : L ≤ p
        · have hl : ((rotL s w).take L).length = L := by rw [List.length_take, rotL_length]; exact Nat.min_eq_left hLp
          rw [repeatWord_take_le q (rotL s w) L hq (by rw [rotL_length]; exact hLp),
              repeatWord_take_le q ((rotL s w).take L) L hq (by omega),
              List.take_take, Nat.min_self]
        · have hpL : p ≤ L := by omega
          have hfull : (rotL s w).take L = rotL s w :=
            List.take_of_length_le (by rw [rotL_length]; exact hpL)
          rw [hfull])
    rwa [List.length_map] at h
  exact Nat.le_antisymm hle1 hle2

/-! ## Section 2: One-Sided Deficit `Δ⁻(W)` & Surplus `Δ⁺(W)` -/

def ceilDiv (a b : Nat) : Nat :=
  if b = 0 then 0 else (a + b - 1) / b

def deficitMinusAt (W : List Bool) (s i : Nat) : Nat :=
  let N := W.length
  let r := ones W
  let oi := ones ((rotL s W).take i)
  if i * r ≤ N * oi then 0 else ceilDiv (i * r - N * oi) N

def deficitMinus (W : List Bool) : Nat :=
  let N := W.length
  (List.range N).foldl (fun acc s =>
    (List.range (N + 1)).foldl (fun acc2 i => Nat.max acc2 (deficitMinusAt W s i)) acc) 0

def deficitPlusAt (W : List Bool) (s i : Nat) : Nat :=
  let N := W.length
  let r := ones W
  let oi := ones ((rotL s W).take i)
  if N * oi ≤ i * r then 0 else ceilDiv (N * oi - i * r) N

def deficitPlus (W : List Bool) : Nat :=
  let N := W.length
  (List.range N).foldl (fun acc s =>
    (List.range (N + 1)).foldl (fun acc2 i => Nat.max acc2 (deficitPlusAt W s i)) acc) 0

private theorem foldl_max_ge_init {α : Type} (l : List α) (f : α → Nat) (a : Nat) :
    a ≤ l.foldl (fun acc x => Nat.max acc (f x)) a := by
  induction l generalizing a with
  | nil => exact Nat.le_refl a
  | cons x xs ih => exact Nat.le_trans (Nat.le_max_left a (f x)) (ih _)

private theorem foldl_max_ge_mem {α : Type} (l : List α) (f : α → Nat) (a : Nat) {x : α} (hx : x ∈ l) :
    f x ≤ l.foldl (fun acc y => Nat.max acc (f y)) a := by
  induction l generalizing a with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.foldl_cons, List.mem_cons] at hx ⊢
    rcases hx with rfl | hmem
    · exact Nat.le_trans (Nat.le_max_right a (f x)) (foldl_max_ge_init ys f _)
    · exact ih (Nat.max a (f y)) hmem

private theorem foldl_max_le {α : Type} (l : List α) (f : α → Nat) (a B : Nat)
    (ha : a ≤ B) (hf : ∀ x ∈ l, f x ≤ B) :
    l.foldl (fun acc x => Nat.max acc (f x)) a ≤ B := by
  induction l generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih (Nat.max a (f x)) (Nat.max_le.mpr ⟨ha, hf x (List.mem_cons_self x xs)⟩)
      (fun y hy => hf y (List.mem_cons_of_mem x hy))

private theorem foldl_max2_ge {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Nat) (a : Nat)
    {x : α} {y : β} (hx : x ∈ l1) (hy : y ∈ l2) :
    f x y ≤ l1.foldl (fun acc s => l2.foldl (fun acc2 i => Nat.max acc2 (f s i)) acc) a := by
  induction l1 generalizing a with
  | nil => simp at hx
  | cons s ss ih =>
    simp only [List.foldl_cons, List.mem_cons] at hx ⊢
    have hstep_mono : ∀ (l : List α) (z : Nat), z ≤ l.foldl (fun acc u => l2.foldl (fun acc2 i => Nat.max acc2 (f u i)) acc) z := by
      intro l; induction l with
      | nil => intro z; exact Nat.le_refl z
      | cons u us ihu =>
        intro z; simp only [List.foldl_cons]
        exact Nat.le_trans (foldl_max_ge_init l2 (f u) z) (ihu _)
    rcases hx with rfl | hss
    · exact Nat.le_trans (foldl_max_ge_mem l2 (f x) a hy) (hstep_mono ss _)
    · exact ih _ hss

private theorem foldl_max2_le {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Nat) (a B : Nat)
    (ha : a ≤ B) (hf : ∀ x ∈ l1, ∀ y ∈ l2, f x y ≤ B) :
    l1.foldl (fun acc s => l2.foldl (fun acc2 i => Nat.max acc2 (f s i)) acc) a ≤ B := by
  induction l1 generalizing a with
  | nil => exact ha
  | cons s ss ih =>
    simp only [List.foldl_cons]
    exact ih _ (foldl_max_le l2 (f s) a B ha (fun y hy => hf s (List.mem_cons_self s ss) y hy))
      (fun u hu y hy => hf u (List.mem_cons_of_mem s hu) y hy)

private theorem ceilDiv_spec {a b : Nat} (hb : 1 ≤ b) :
    a ≤ b * ceilDiv a b ∧ ∀ d : Nat, a ≤ b * d → ceilDiv a b ≤ d := by
  unfold ceilDiv; rw [if_neg (by omega)]
  constructor
  · have hdm : b * ((a + b - 1) / b) + (a + b - 1) % b = a + b - 1 := by
      have := Nat.div_add_mod (a + b - 1) b; omega
    have hlt : (a + b - 1) % b < b := Nat.mod_lt (a + b - 1) (by omega)
    omega
  · intro d hd
    have hle : a + b - 1 ≤ b * d + (b - 1) := by omega
    calc (a + b - 1) / b
        ≤ (b * d + (b - 1)) / b := nat_div_mono hle
      _ = d + (b - 1) / b := Nat.mul_add_div (by omega) d (b - 1)
      _ = d := by rw [Nat.div_eq_of_lt (by omega : b - 1 < b), Nat.add_zero]

theorem deficitMinus_spec (W : List Bool) (hN : 1 ≤ W.length)
    (s : Nat) (hs : s < W.length) (i : Nat) (hi : i ≤ W.length) :
    i * ones W ≤ W.length * (ones ((rotL s W).take i) + deficitMinus W) := by
  have hge : deficitMinusAt W s i ≤ deficitMinus W :=
    foldl_max2_ge (List.range W.length) (List.range (W.length + 1)) (deficitMinusAt W) 0
      (List.mem_range.mpr hs) (List.mem_range.mpr (by omega))
  unfold deficitMinusAt at hge
  dsimp only at hge
  by_cases hle : i * ones W ≤ W.length * ones ((rotL s W).take i)
  · rw [Nat.mul_add]; omega
  · rw [if_neg hle] at hge
    have hceil := (ceilDiv_spec (a := i * ones W - W.length * ones ((rotL s W).take i)) hN).1
    have hmul : W.length * ceilDiv (i * ones W - W.length * ones ((rotL s W).take i)) W.length ≤
        W.length * deficitMinus W := Nat.mul_le_mul_left _ hge
    rw [Nat.mul_add]; omega

theorem deficitMinus_le_of_spec (W : List Bool) (hN : 1 ≤ W.length) (Δ : Nat)
    (hspec : ∀ s < W.length, ∀ i ≤ W.length,
      i * ones W ≤ W.length * (ones ((rotL s W).take i) + Δ)) :
    deficitMinus W ≤ Δ := by
  unfold deficitMinus
  apply foldl_max2_le (List.range W.length) (List.range (W.length + 1)) (deficitMinusAt W) 0 Δ (Nat.zero_le Δ)
  intro s hs i hi
  have hs' : s < W.length := List.mem_range.mp hs
  have hi' : i ≤ W.length := by have := List.mem_range.mp hi; omega
  unfold deficitMinusAt; dsimp only
  by_cases hle : i * ones W ≤ W.length * ones ((rotL s W).take i)
  · rw [if_pos hle]; exact Nat.zero_le Δ
  · rw [if_neg hle]
    have hsp := hspec s hs' i hi'
    rw [Nat.mul_add] at hsp
    exact (ceilDiv_spec hN).2 Δ (by omega)

theorem deficitPlus_spec (W : List Bool) (hN : 1 ≤ W.length)
    (s : Nat) (hs : s < W.length) (i : Nat) (hi : i ≤ W.length) :
    W.length * ones ((rotL s W).take i) ≤ i * ones W + W.length * deficitPlus W := by
  have hge : deficitPlusAt W s i ≤ deficitPlus W :=
    foldl_max2_ge (List.range W.length) (List.range (W.length + 1)) (deficitPlusAt W) 0
      (List.mem_range.mpr hs) (List.mem_range.mpr (by omega))
  unfold deficitPlusAt at hge
  dsimp only at hge
  by_cases hle : W.length * ones ((rotL s W).take i) ≤ i * ones W
  · omega
  · rw [if_neg hle] at hge
    have hceil := (ceilDiv_spec (a := W.length * ones ((rotL s W).take i) - i * ones W) hN).1
    have hmul : W.length * ceilDiv (W.length * ones ((rotL s W).take i) - i * ones W) W.length ≤
        W.length * deficitPlus W := Nat.mul_le_mul_left _ hge
    omega

theorem deficitPlus_le_of_spec (W : List Bool) (hN : 1 ≤ W.length) (Δ : Nat)
    (hspec : ∀ s < W.length, ∀ i ≤ W.length,
      W.length * ones ((rotL s W).take i) ≤ i * ones W + W.length * Δ) :
    deficitPlus W ≤ Δ := by
  unfold deficitPlus
  apply foldl_max2_le (List.range W.length) (List.range (W.length + 1)) (deficitPlusAt W) 0 Δ (Nat.zero_le Δ)
  intro s hs i hi
  have hs' : s < W.length := List.mem_range.mp hs
  have hi' : i ≤ W.length := by have := List.mem_range.mp hi; omega
  unfold deficitPlusAt; dsimp only
  by_cases hle : W.length * ones ((rotL s W).take i) ≤ i * ones W
  · rw [if_pos hle]; exact Nat.zero_le Δ
  · rw [if_neg hle]
    have hsp := hspec s hs' i hi'
    exact (ceilDiv_spec hN).2 Δ (by omega)

theorem deficitMinus_rotL (W : List Bool) (t : Nat) : deficitMinus (rotL t W) = deficitMinus W := by
  cases W with
  | nil => rfl
  | cons x xs =>
    let w := x :: xs
    have hN : 1 ≤ w.length := by simp [w]
    apply Nat.le_antisymm
    · apply deficitMinus_le_of_spec (rotL t w) (by rw [rotL_length]; exact hN) (deficitMinus w)
      intro s hs i hi
      rw [rotL_length] at hs hi ⊢; rw [ones_rotL]
      rw [rotL_add, ← rotL_mod (t + s) w]
      exact deficitMinus_spec w hN ((t + s) % w.length) (Nat.mod_lt _ hN) i hi
    · apply deficitMinus_le_of_spec w hN (deficitMinus (rotL t w))
      intro s hs i hi
      let s' := (s + (w.length - t % w.length)) % w.length
      have hsp := deficitMinus_spec (rotL t w) (by rw [rotL_length]; exact hN) s'
        (by rw [rotL_length]; exact Nat.mod_lt _ hN) i (by rw [rotL_length]; exact hi)
      rw [rotL_length, ones_rotL, rotL_add] at hsp
      have hmod_eq : (t + s') % w.length = s := by
        dsimp [s']
        have ht : t % w.length < w.length := Nat.mod_lt t hN
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show t + (s + (w.length - t % w.length)) = s + (t + (w.length - t % w.length)) by omega,
            Nat.add_mod s]
        have hsum : (t + (w.length - t % w.length)) % w.length = 0 := by
          by_cases h0 : t % w.length = 0
          · rw [h0, Nat.sub_zero, Nat.add_mod, h0]; simp
          · rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : w.length - t % w.length < w.length),
                show t % w.length + (w.length - t % w.length) = w.length by omega, Nat.mod_self]
        rw [hsum, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hs]
      rwa [← rotL_mod (t + s') w, hmod_eq] at hsp

/-- Exact duality `deficitPlus W = deficitMinus W` on the discrete torus `ℤ / Nℤ`. -/
theorem deficitPlus_eq_deficitMinus (W : List Bool) : deficitPlus W = deficitMinus W := by
  cases W with
  | nil => rfl
  | cons x xs =>
    let w := x :: xs
    have hN : 1 ≤ w.length := by simp [w]
    have hcomp : ∀ s < w.length, ∀ i ≤ w.length,
        ones ((rotL s w).take i) + ones ((rotL ((s + i) % w.length) w).take (w.length - i)) = ones w := by
      intro s hs i hi
      have hdrop_eq : (rotL ((s + i) % w.length) w).take (w.length - i) = (rotL s w).drop i := by
        rw [rotL_mod, ← rotL_add]
        have htake_drop : rotL s w = (rotL s w).take i ++ (rotL s w).drop i := (List.take_append_drop i _).symm
        have hlen_t : ((rotL s w).take i).length = i := by rw [List.length_take, rotL_length]; exact Nat.min_eq_left hi
        have hrot_i : rotL i (rotL s w) = (rotL s w).drop i ++ (rotL s w).take i := by
          have h1 := rotL_append_left ((rotL s w).take i) ((rotL s w).drop i)
          rwa [hlen_t, ← htake_drop] at h1
        rw [hrot_i, List.take_append_of_le_length (by rw [List.length_drop, rotL_length]; omega),
            List.take_of_length_le (by rw [List.length_drop, rotL_length]; omega)]
      rw [hdrop_eq, ← ones_append, List.take_append_drop, ones_rotL]
    apply Nat.le_antisymm
    · apply deficitPlus_le_of_spec w hN (deficitMinus w)
      intro s hs i hi
      have hdm := deficitMinus_spec w hN ((s + i) % w.length) (Nat.mod_lt _ hN) (w.length - i) (by omega)
      have hc := hcomp s hs i hi
      have hmul1 : (w.length - i) * ones w + i * ones w = w.length * ones w := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hi]
      have hmul2 : w.length * ones ((rotL s w).take i) +
          w.length * ones ((rotL ((s + i) % w.length) w).take (w.length - i)) = w.length * ones w := by
        rw [← Nat.mul_add, hc]
      rw [Nat.mul_add] at hdm
      omega
    · apply deficitMinus_le_of_spec w hN (deficitPlus w)
      intro s hs i hi
      have hdp := deficitPlus_spec w hN ((s + i) % w.length) (Nat.mod_lt _ hN) (w.length - i) (by omega)
      have hc := hcomp s hs i hi
      have hmul1 : (w.length - i) * ones w + i * ones w = w.length * ones w := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hi]
      have hmul2 : w.length * ones ((rotL s w).take i) +
          w.length * ones ((rotL ((s + i) % w.length) w).take (w.length - i)) = w.length * ones w := by
        rw [← Nat.mul_add, hc]
      rw [Nat.mul_add]
      omega

theorem rotL_eq_drop_append_take (s : Nat) (w : List Bool) (hw : 1 ≤ w.length) :
    rotL s w = w.drop (s % w.length) ++ w.take (s % w.length) := by
  cases w with
  | nil => simp at hw
  | cons b bs => rfl

/-- Exact Christoffel deficit: `deficitMinus (dStar N r) ≤ 1` for `1 ≤ r < N`. -/
theorem deficitMinus_dStar_le_one (N r : Nat) (hN : 1 ≤ N) (hr : r ≤ N) :
    deficitMinus (dStar N r) ≤ 1 := by
  have hlen : (dStar N r).length = N := dStar_length N r
  have hones : ones (dStar N r) = r := dStar_ones N r hN hr
  apply deficitMinus_le_of_spec (dStar N r) (by rw [hlen]; exact hN) 1
  intro s hs i hi
  rw [hlen] at hs hi ⊢; rw [hones]
  -- Helper: ones ((dStar N r).take k) = (k * r + N - 1) / N for k ≤ N
  have htake_dStar : ∀ k ≤ N, ones ((dStar N r).take k) = (k * r + N - 1) / N := by
    have hmap : ∀ k ≤ N,
        ones ((List.range k).map (fun j => decide ((j * r + N - 1) / N < ((j + 1) * r + N - 1) / N))) =
          (k * r + N - 1) / N := by
      intro k hk
      induction k with
      | zero => simp [ones]; exact (Nat.div_eq_of_lt (by omega : N - 1 < N)).symm
      | succ k ih =>
        rw [List.range_succ, List.map_append, ones_append, ih (by omega)]
        simp only [List.map_cons, List.map_nil, ones, Nat.add_zero]
        have hmono : (k * r + N - 1) / N ≤ ((k + 1) * r + N - 1) / N :=
          nat_div_mono (by rw [Nat.succ_mul]; omega)
        have hstep : ((k + 1) * r + N - 1) / N ≤ (k * r + N - 1) / N + 1 := by
          calc ((k + 1) * r + N - 1) / N
              ≤ (k * r + N - 1 + N) / N := nat_div_mono (by rw [Nat.succ_mul]; omega)
            _ = (k * r + N - 1) / N + 1 := Nat.add_div_right _ (by omega)
        by_cases hlt : (k * r + N - 1) / N < ((k + 1) * r + N - 1) / N
        · simp only [hlt, decide_True, ↓reduceIte]; omega
        · simp only [hlt, decide_False, Bool.false_eq_true, ↓reduceIte]; omega
    intro k hk
    have htake_eq : (dStar N r).take k =
        (List.range k).map (fun j => decide ((j * r + N - 1) / N < ((j + 1) * r + N - 1) / N)) := by
      apply List.ext_getElem
      · simp [dStar_length, Nat.min_eq_left hk]
      · intro j hj1 _; simp [dStar]
    rw [htake_eq, hmap k hk]
  -- Prefix of rotL s w relates to take (s+i) - take s (or wrapping)
  have hdiv_bounds : ∀ x : Nat, x ≤ N * ((x + N - 1) / N) ∧ N * ((x + N - 1) / N) ≤ x + N - 1 := by
    intro x
    have hdm := Nat.div_add_mod (x + N - 1) N
    have hlt := Nat.mod_lt (x + N - 1) hN
    omega
  by_cases hsi : s + i ≤ N
  · have hsplit : (dStar N r).take (s + i) = (dStar N r).take s ++ (rotL s (dStar N r)).take i := by
      have hdrop : (rotL s (dStar N r)).take i = ((dStar N r).drop s).take i := by
        rw [rotL_eq_drop_append_take s (dStar N r) (by rw [hlen]; exact hN), hlen,
            Nat.mod_eq_of_lt hs,
            List.take_append_of_le_length (by rw [List.length_drop, hlen]; omega)]
      rw [hdrop]
      apply List.ext_getElem
      · simp [List.length_take, List.length_append, List.length_drop, hlen]; omega
      · intro j hj1 _
        simp only [List.length_take, hlen] at hj1
        by_cases hjs : j < s
        · rw [List.getElem_append_left (by simp [List.length_take, hlen]; omega),
              List.getElem_take, List.getElem_take]
        · have hls : ((dStar N r).take s).length = s := by simp [List.length_take, hlen]; omega
          rw [List.getElem_append_right (by omega)]
          simp only [List.getElem_take, List.getElem_drop]
          congr 1; omega
    have ho : ones ((dStar N r).take (s + i)) = ones ((dStar N r).take s) + ones ((rotL s (dStar N r)).take i) := by
      rw [hsplit, ones_append]
    rw [htake_dStar (s + i) hsi, htake_dStar s (by omega)] at ho
    have hb1 : s * r + i * r ≤ N * (((s + i) * r + N - 1) / N) := by
      rw [← Nat.add_mul]; exact (hdiv_bounds ((s + i) * r)).1
    have hb2 := (hdiv_bounds (s * r)).2
    rw [Nat.mul_add, Nat.mul_one]
    have hmul_o : N * (((s + i) * r + N - 1) / N) = N * ((s * r + N - 1) / N) + N * ones ((rotL s (dStar N r)).take i) := by
      rw [ho, Nat.mul_add]
    omega
  · let a := s + i - N
    have hsplit : (rotL s (dStar N r)).take i = (dStar N r).drop s ++ (dStar N r).take a := by
      rw [rotL_eq_drop_append_take s (dStar N r) (by rw [hlen]; exact hN), hlen,
          Nat.mod_eq_of_lt hs, take_append_gen, List.length_drop, hlen,
          List.take_of_length_le (by rw [List.length_drop, hlen]; omega),
          show i - (N - s) = a by dsimp [a]; omega,
          List.take_take, Nat.min_eq_left (by dsimp [a]; omega)]
    have ho_drop : ones ((dStar N r).take s) + ones ((dStar N r).drop s) = r := by
      rw [← ones_append, List.take_append_drop, hones]
    have ho : ones ((rotL s (dStar N r)).take i) + ones ((dStar N r).take s) = r + ones ((dStar N r).take a) := by
      rw [hsplit, ones_append]; omega
    rw [htake_dStar s (by omega), htake_dStar a (by dsimp [a]; omega)] at ho
    have hb1 := (hdiv_bounds (a * r)).1
    have hb2 := (hdiv_bounds (s * r)).2
    have hsum_r : i * r + s * r = N * r + a * r := by
      rw [← Nat.add_mul, ← Nat.add_mul]; congr 1; dsimp [a]; omega
    have hmul_o : N * ones ((rotL s (dStar N r)).take i) + N * ((s * r + N - 1) / N) =
        N * r + N * ((a * r + N - 1) / N) := by
      rw [← Nat.mul_add, ho, Nat.mul_add]
    rw [Nat.mul_add, Nat.mul_one]
    omega

/-- Exact deficit invariance under word repetition. -/
theorem deficitMinus_repeatWord (q : Nat) (w : List Bool) (hq : 1 ≤ q) (hp : 1 ≤ w.length) :
    deficitMinus (repeatWord q w) = deficitMinus w := by
  let p := w.length
  let r' := ones w
  let d := repeatWord q w
  have hd_len : d.length = q * p := repeatWord_length q w
  have hd_ones : ones d = q * r' := ones_repeatWord q w
  have hqp : 1 ≤ q * p := Nat.mul_pos hq hp
  have htake_mul : ∀ (q0 : Nat) (u : List Bool) (a b : Nat), a ≤ q0 → b < u.length → (a = q0 → b = 0) →
      ones ((repeatWord q0 u).take (a * u.length + b)) = a * ones u + ones (u.take b) := by
    intro q0 u; induction q0 with
    | zero =>
      intro a b ha _ hlast
      have ha0 : a = 0 := by omega
      subst ha0
      have hb0 : b = 0 := hlast rfl
      subst hb0
      simp [repeatWord, ones]
    | succ q0 ih =>
      intro a b ha hb hlast
      cases a with
      | zero => simp only [Nat.zero_mul, Nat.zero_add, repeatWord]; rw [List.take_append_of_le_length (Nat.le_of_lt hb)]
      | succ a' =>
        simp only [repeatWord, Nat.succ_mul]
        rw [take_append_gen, List.take_of_length_le (by omega), ones_append,
            show a' * u.length + u.length + b - u.length = a' * u.length + b by omega,
            ih a' b (by omega) hb (fun h => hlast (by omega))]
        omega
  apply Nat.le_antisymm
  · apply deficitMinus_le_of_spec d (by rw [hd_len]; exact hqp) (deficitMinus w)
    intro s hs i hi
    rw [hd_len] at hs hi; rw [hd_len, hd_ones, rotL_repeatWord s q w]
    let u := rotL s w
    have hu_len : u.length = p := rotL_length _ w
    have hu_ones : ones u = r' := ones_rotL _ w
    by_cases hi_top : i = q * p
    · subst hi_top
      change q * p * (q * r') ≤ q * p * (ones ((repeatWord q u).take (q * p)) + deficitMinus w)
      rw [List.take_of_length_le (by rw [repeatWord_length, hu_len]; exact Nat.le_refl _),
          ones_repeatWord, hu_ones, Nat.mul_add, Nat.mul_comm (q * p) (q * r')]
      exact Nat.le_add_right _ _
    · let a := i / p; let b := i % p
      have hdiv_i : i = a * p + b := by have := Nat.div_add_mod i p; rw [Nat.mul_comm] at this; exact this.symm
      have hb_lt : b < p := Nat.mod_lt i hp
      have ha_lt : a < q := by
        by_cases hqa : a < q
        · exact hqa
        · exfalso; have := Nat.mul_le_mul_right p (by omega : q ≤ a); omega
      have hto : ones ((repeatWord q u).take i) = a * r' + ones (u.take b) := by
        rw [show i = a * u.length + b by rw [hu_len]; exact hdiv_i,
            htake_mul q u a b (by omega) (by rw [hu_len]; exact hb_lt) (fun h => by omega), hu_ones]
      change i * (q * r') ≤ q * p * (ones ((repeatWord q u).take i) + deficitMinus w)
      rw [hto]
      have hspec := deficitMinus_spec w hp (s % p) (Nat.mod_lt s hp) b (by omega)
      rw [rotL_mod s w] at hspec
      have hmul_q : q * (b * r') ≤ q * (p * (ones (u.take b) + deficitMinus w)) :=
        Nat.mul_le_mul_left q hspec
      have hL : i * (q * r') = q * (p * (a * r')) + q * (b * r') := by rw [hdiv_i, Nat.add_mul]; ac_rfl
      have hR : q * p * (a * r' + ones (u.take b) + deficitMinus w) =
          q * (p * (a * r')) + q * (p * (ones (u.take b) + deficitMinus w)) := by
        rw [Nat.add_assoc, Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]
      rw [hL, hR]; omega
  · apply deficitMinus_le_of_spec w hp (deficitMinus d)
    intro s hs i hi
    have hspec := deficitMinus_spec d (by rw [hd_len]; exact hqp) s
      (by rw [hd_len]; exact Nat.lt_of_lt_of_le hs (Nat.le_mul_of_pos_left p hq))
      i (by rw [hd_len]; exact Nat.le_trans hi (Nat.le_mul_of_pos_left p hq))
    rw [hd_len, hd_ones, rotL_repeatWord s q w,
        repeatWord_take_le q (rotL s w) i hq (by rw [rotL_length]; exact hi)] at hspec
    have hL : q * (i * ones w) = i * (q * r') := by dsimp [r']; ac_rfl
    have hR : q * (w.length * (ones ((rotL s w).take i) + deficitMinus d)) =
        q * p * (ones ((rotL s w).take i) + deficitMinus d) := by dsimp [p]; ac_rfl
    exact Nat.le_of_mul_le_mul_left (by rw [hL, hR]; exact hspec) hq

/-! ## Section 3: Generalized Lemma P, Lemma C, Theorem CDE & Minimal-Period Reduction -/

/-- Maximum orbit value over `0 ≤ t < N`. -/
def cycleMax (N : Nat) (x : Nat → Nat) : Nat :=
  (List.range N).foldl (fun acc t => max acc (x t)) 0

theorem val_le_cycleMax (N : Nat) (x : Nat → Nat) (t : Nat) (ht : t < N) :
    x t ≤ cycleMax N x :=
  foldl_max_ge_mem (List.range N) x 0 (List.mem_range.mpr ht)

theorem exists_eq_cycleMax (N : Nat) (x : Nat → Nat) (hN : 1 ≤ N) :
    ∃ j < N, x j = cycleMax N x := by
  have hgen : ∀ m : Nat, 1 ≤ m → ∃ j < m, x j = (List.range m).foldl (fun acc t => max acc (x t)) 0 := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; refine ⟨0, by decide, ?_⟩; simp [List.range_succ]
      · obtain ⟨j, hj, hjeq⟩ := ih (by omega)
        rw [List.range_succ, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil]
        by_cases hle : (List.range m).foldl (fun acc t => max acc (x t)) 0 ≤ x m
        · refine ⟨m, Nat.lt_succ_self m, (Nat.max_eq_right hle).symm⟩
        · refine ⟨j, by omega, by rw [Nat.max_eq_left (by omega), hjeq]⟩
  exact hgen N hN

/-- **Generalized Lemma P (`lemma_P_pigeonhole_ab`)**:
    For ANY coprime `a ≥ 2, b ≥ 2` and ANY `d ≥ 1`, if `(W, x)` is a primitive `(a, b, d)`-cycle
    (`∀ i < j < N, x i ≠ x j`) with `cycComplexity W L < N`, then `a^L ≤ cycleMax N x`. -/
theorem lemma_P_pigeonhole_ab {a b d N L : Nat} {W : List Bool} {x : Nat → Nat}
    (ha : 2 ≤ a) (hcop : Nat.gcd a b = 1)
    (hcyc : IsAbCycle a b d N W x)
    (hprim : ∀ i j, i < j → j < N → x i ≠ x j)
    (hcomp : cycComplexity W L < N) :
    a ^ L ≤ cycleMax N x := by
  have hW_len : W.length = N := hcyc.len_eq
  obtain ⟨t1, t2, ht12, ht2N, hwin⟩ := cycComplexity_lt_imp_dup W L (by rwa [hW_len])
  rw [hW_len] at ht2N
  have hbits : ∀ j < L,
      W[(t1 + j) % N]'(by rw [hW_len]; exact Nat.mod_lt _ hcyc.pos_len) =
      W[(t2 + j) % N]'(by rw [hW_len]; exact Nat.mod_lt _ hcyc.pos_len) := by
    intro j hj
    by_cases hLN : L ≤ N
    · have hjN : j < N := Nat.lt_of_lt_of_le hj hLN
      have hlen_w : ∀ t, (cyclicWindow W L t).length = L := fun t => by
        simp [cyclicWindow, List.length_take, rotL_length, hW_len, Nat.min_eq_left hLN]
      have hget := congrArg (fun l => l[j]?) hwin
      have heq1 : (cyclicWindow W L t1)[j]? = some (W[(t1 + j) % N]'(by rw [hW_len]; exact Nat.mod_lt _ hcyc.pos_len)) := by
        rw [List.getElem?_eq_getElem (by rw [hlen_w]; exact hj)]
        congr 1; simp only [cyclicWindow, List.getElem_take]
        rw [rotL_getElem t1 W j (by rw [rotL_length, hW_len]; exact hjN)]
        simp only [hW_len]
      have heq2 : (cyclicWindow W L t2)[j]? = some (W[(t2 + j) % N]'(by rw [hW_len]; exact Nat.mod_lt _ hcyc.pos_len)) := by
        rw [List.getElem?_eq_getElem (by rw [hlen_w]; exact hj)]
        congr 1; simp only [cyclicWindow, List.getElem_take]
        rw [rotL_getElem t2 W j (by rw [rotL_length, hW_len]; exact hjN)]
        simp only [hW_len]
      dsimp only at hget; rw [heq1, heq2] at hget; exact Option.some.inj hget
    · have hNL : N ≤ L := by omega
      have hrot1 : cyclicWindow W L t1 = rotL t1 W := List.take_of_length_le (by rw [rotL_length, hW_len]; exact hNL)
      have hrot2 : cyclicWindow W L t2 = rotL t2 W := List.take_of_length_le (by rw [rotL_length, hW_len]; exact hNL)
      rw [hrot1, hrot2] at hwin
      let m := j % N
      have hmN : m < N := Nat.mod_lt j hcyc.pos_len
      have hget := congrArg (fun l => l[m]?) hwin
      have hmod_eq : ∀ t, (t + m) % N = (t + j) % N := fun t => by
        dsimp [m]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have heq1 : (rotL t1 W)[m]? = some (W[(t1 + j) % N]'(by rw [hW_len]; exact Nat.mod_lt _ hcyc.pos_len)) := by
        rw [List.getElem?_eq_getElem (by rw [rotL_length, hW_len]; exact hmN)]
        congr 1; rw [rotL_getElem t1 W m (by rw [rotL_length, hW_len]; exact hmN)]
        simp only [hW_len, hmod_eq]
      have heq2 : (rotL t2 W)[m]? = some (W[(t2 + j) % N]'(by rw [hW_len]; exact Nat.mod_lt _ hcyc.pos_len)) := by
        rw [List.getElem?_eq_getElem (by rw [rotL_length, hW_len]; exact hmN)]
        congr 1; rw [rotL_getElem t2 W m (by rw [rotL_length, hW_len]; exact hmN)]
        simp only [hW_len, hmod_eq]
      dsimp only at hget; rw [heq1, heq2] at hget; exact Option.some.inj hget
  -- Shared k-step affine trajectory equation for t1 and t2
  have hshared : ∀ k ≤ L, ∃ r_k C_k : Nat,
      a ^ k * x (t1 + k) = b ^ r_k * x t1 + d * C_k ∧
      a ^ k * x (t2 + k) = b ^ r_k * x t2 + d * C_k := by
    intro k hk
    induction k with
    | zero => exact ⟨0, 0, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨rk, Ck, h1, h2⟩ := ih (by omega)
      have hbit_eq := hbits k (by omega)
      have hst1 := hcyc.step (t1 + k)
      have hst2 := hcyc.step (t2 + k)
      dsimp only at hst1 hst2
      cases hb : W[(t1 + k) % N]'(by rw [hW_len]; exact Nat.mod_lt _ hcyc.pos_len) with
      | false =>
        have hb2 : W[(t2 + k) % N]'(by rw [hW_len]; exact Nat.mod_lt _ hcyc.pos_len) = false := by rw [← hbit_eq, hb]
        simp only [hb, hb2, Bool.false_eq_true, ↓reduceIte] at hst1 hst2
        refine ⟨rk, Ck, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_assoc, show t1 + (k + 1) = (t1 + k) + 1 by omega, hst1, h1]
        · rw [Nat.pow_succ, Nat.mul_assoc, show t2 + (k + 1) = (t2 + k) + 1 by omega, hst2, h2]
      | true =>
        have hb2 : W[(t2 + k) % N]'(by rw [hW_len]; exact Nat.mod_lt _ hcyc.pos_len) = true := by rw [← hbit_eq, hb]
        simp only [hb, hb2, ↓reduceIte] at hst1 hst2
        refine ⟨rk + 1, b * Ck + a ^ k, ?_, ?_⟩
        · calc a ^ (k + 1) * x (t1 + (k + 1))
              = a ^ k * (a * x ((t1 + k) + 1)) := by rw [Nat.pow_succ, Nat.mul_assoc, Nat.add_assoc]
            _ = a ^ k * (b * x (t1 + k) + d) := by rw [hst1]
            _ = b * (a ^ k * x (t1 + k)) + d * a ^ k := by rw [Nat.mul_add]; ac_rfl
            _ = b * (b ^ rk * x t1 + d * Ck) + d * a ^ k := by rw [h1]
            _ = b ^ (rk + 1) * x t1 + d * (b * Ck + a ^ k) := by rw [Nat.mul_add, Nat.pow_succ, Nat.mul_add]; ac_rfl
        · calc a ^ (k + 1) * x (t2 + (k + 1))
              = a ^ k * (a * x ((t2 + k) + 1)) := by rw [Nat.pow_succ, Nat.mul_assoc, Nat.add_assoc]
            _ = a ^ k * (b * x (t2 + k) + d) := by rw [hst2]
            _ = b * (a ^ k * x (t2 + k)) + d * a ^ k := by rw [Nat.mul_add]; ac_rfl
            _ = b * (b ^ rk * x t2 + d * Ck) + d * a ^ k := by rw [h2]
            _ = b ^ (rk + 1) * x t2 + d * (b * Ck + a ^ k) := by rw [Nat.mul_add, Nat.pow_succ, Nat.mul_add]; ac_rfl
  obtain ⟨rL, CL, h1, h2⟩ := hshared L (Nat.le_refl L)
  have hne : x t1 ≠ x t2 := hprim t1 t2 ht12 ht2N
  have hcop_pow : Nat.gcd (a ^ L) (b ^ rL) = 1 := gcd_pow_pow_eq_one hcop L rL
  have hmax1 : x t1 ≤ cycleMax N x := val_le_cycleMax N x t1 (by omega)
  have hmax2 : x t2 ≤ cycleMax N x := val_le_cycleMax N x t2 ht2N
  by_cases hle : x t1 ≤ x t2
  · have hlt : x t1 < x t2 := by omega
    have hdiff : a ^ L * (x (t2 + L) - x (t1 + L)) = b ^ rL * (x t2 - x t1) := by
      have hsub1 : a ^ L * x (t1 + L) ≤ a ^ L * x (t2 + L) := by
        have := Nat.mul_le_mul_left (b ^ rL) hle; omega
      have hle_L : x (t1 + L) ≤ x (t2 + L) := Nat.le_of_mul_le_mul_left hsub1 (Nat.pow_pos (by omega))
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]; omega
    have hdvd : a ^ L ∣ x t2 - x t1 := dvd_of_gcd_one_mul_left hcop_pow ⟨x (t2 + L) - x (t1 + L), hdiff.symm⟩
    have haL_le : a ^ L ≤ x t2 - x t1 := Nat.le_of_dvd (by omega) hdvd
    omega
  · have hlt : x t2 < x t1 := by omega
    have hdiff : a ^ L * (x (t1 + L) - x (t2 + L)) = b ^ rL * (x t1 - x t2) := by
      have hsub1 : a ^ L * x (t2 + L) ≤ a ^ L * x (t1 + L) := by
        have := Nat.mul_le_mul_left (b ^ rL) (Nat.le_of_lt hlt); omega
      have hle_L : x (t2 + L) ≤ x (t1 + L) := Nat.le_of_mul_le_mul_left hsub1 (Nat.pow_pos (by omega))
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]; omega
    have hdvd : a ^ L ∣ x t1 - x t2 := dvd_of_gcd_one_mul_left hcop_pow ⟨x (t1 + L) - x (t2 + L), hdiff.symm⟩
    have haL_le : a ^ L ≤ x t1 - x t2 := Nat.le_of_dvd (by omega) hdvd
    omega

/-- Helper: `oneIndices` length and prefix specification (constructive). -/
theorem oneIndicesAux_length (off : Nat) (w : List Bool) :
    (oneIndicesAux off w).length = ones w := by
  induction w generalizing off with
  | nil => rfl
  | cons b ws ih => cases b <;> simp [oneIndicesAux, ones, ih] <;> omega

theorem oneIndices_length (w : List Bool) : (oneIndices w).length = ones w :=
  oneIndicesAux_length 0 w

private theorem oneIndicesAux_bounds (off : Nat) (w : List Bool) (m : Nat)
    (hm : m < (oneIndicesAux off w).length) :
    off ≤ (oneIndicesAux off w)[m]'hm ∧ (oneIndicesAux off w)[m]'hm < off + w.length := by
  induction w generalizing off m with
  | nil => simp [oneIndicesAux] at hm
  | cons b ws ih =>
    cases b with
    | false =>
      have h := ih (off + 1) m hm
      change off ≤ (oneIndicesAux (off + 1) ws)[m]'hm ∧ (oneIndicesAux (off + 1) ws)[m]'hm < off + (ws.length + 1)
      omega
    | true =>
      cases m with
      | zero => simp [oneIndicesAux]
      | succ m' =>
        have hm' : m' < (oneIndicesAux (off + 1) ws).length := by simp [oneIndicesAux] at hm; omega
        have h := ih (off + 1) m' hm'
        change off ≤ (oneIndicesAux (off + 1) ws)[m']'hm' ∧ (oneIndicesAux (off + 1) ws)[m']'hm' < off + (ws.length + 1)
        omega

private theorem oneIndicesAux_spec (off : Nat) (w : List Bool) (m : Nat) (hm : m < (oneIndicesAux off w).length) :
    let idx := (oneIndicesAux off w)[m]'hm
    have hb := oneIndicesAux_bounds off w m hm
    w[idx - off]'(by omega) = true ∧
    ones (w.take (idx - off)) = m ∧
    ones (w.take (idx - off + 1)) = m + 1 := by
  induction w generalizing off m with
  | nil => simp [oneIndicesAux] at hm
  | cons b ws ih =>
    cases b with
    | false =>
      have hm' : m < (oneIndicesAux (off + 1) ws).length := hm
      have h := ih (off + 1) m hm'
      have hb := oneIndicesAux_bounds (off + 1) ws m hm'
      dsimp only at h
      have hidx_eq : (oneIndicesAux off (false :: ws))[m]'hm = (oneIndicesAux (off + 1) ws)[m]'hm' := rfl
      have hsub : (oneIndicesAux off (false :: ws))[m]'hm - off =
          ((oneIndicesAux (off + 1) ws)[m]'hm' - (off + 1)) + 1 := by omega
      have hsub1 : (oneIndicesAux off (false :: ws))[m]'hm - off + 1 =
          ((oneIndicesAux (off + 1) ws)[m]'hm' - (off + 1) + 1) + 1 := by omega
      refine ⟨?_, ?_, ?_⟩
      · simp only [hsub, List.getElem_cons_succ]; exact h.1
      · rw [hsub, List.take_succ_cons]; simp only [ones, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact h.2.1
      · rw [hsub1, List.take_succ_cons]; simp only [ones, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact h.2.2
    | true =>
      cases m with
      | zero =>
        refine ⟨by simp [oneIndicesAux], by simp [oneIndicesAux, ones], by simp [oneIndicesAux, ones]⟩
      | succ m' =>
        have hm' : m' < (oneIndicesAux (off + 1) ws).length := by simp [oneIndicesAux] at hm; omega
        have h := ih (off + 1) m' hm'
        have hb := oneIndicesAux_bounds (off + 1) ws m' hm'
        dsimp only at h
        have hidx_eq : (oneIndicesAux off (true :: ws))[m' + 1]'hm = (oneIndicesAux (off + 1) ws)[m']'hm' := rfl
        have hsub : (oneIndicesAux off (true :: ws))[m' + 1]'hm - off =
            ((oneIndicesAux (off + 1) ws)[m']'hm' - (off + 1)) + 1 := by omega
        have hsub1 : (oneIndicesAux off (true :: ws))[m' + 1]'hm - off + 1 =
            ((oneIndicesAux (off + 1) ws)[m']'hm' - (off + 1) + 1) + 1 := by omega
        refine ⟨?_, ?_, ?_⟩
        · simp only [hsub, List.getElem_cons_succ]; exact h.1
        · rw [hsub, List.take_succ_cons]; simp only [ones, ↓reduceIte]; rw [h.2.1]; omega
        · rw [hsub1, List.take_succ_cons]; simp only [ones, ↓reduceIte]; rw [h.2.2]; omega

theorem oneIndices_take_spec (w : List Bool) (m : Nat) (hm : m < (oneIndices w).length) :
    (oneIndices w)[m]'hm < w.length ∧
    w[(oneIndices w)[m]'hm]'(by have := (oneIndicesAux_bounds 0 w m hm).2; simpa [oneIndices] using this) = true ∧
    ones (w.take ((oneIndices w)[m]'hm)) = m ∧
    ones (w.take ((oneIndices w)[m]'hm + 1)) = m + 1 := by
  have hb := oneIndicesAux_bounds 0 w m hm
  have hs := oneIndicesAux_spec 0 w m hm
  simpa [oneIndices] using And.intro hb.2 hs

/-- Exact `oneIndices` sum representation of `wordCAb a b w`. -/
def sumPowAb (a b : Nat) : List Nat → Nat
  | [] => 0
  | i :: rest => a ^ i * b ^ rest.length + sumPowAb a b rest

private theorem sumPowAb_map_succ (a b : Nat) (is : List Nat) :
    sumPowAb a b (is.map (· + 1)) = a * sumPowAb a b is := by
  induction is with
  | nil => simp [sumPowAb]
  | cons i rest ih =>
    simp only [List.map_cons, sumPowAb, List.length_map, ih, Nat.pow_succ, Nat.mul_add]
    ac_rfl

private theorem oneIndicesAux_succ_eq_map (off : Nat) (w : List Bool) :
    oneIndicesAux (off + 1) w = (oneIndicesAux off w).map (· + 1) := by
  induction w generalizing off with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [oneIndicesAux, ih]

theorem wordCAb_eq_sumPowAb (a b : Nat) (w : List Bool) :
    wordCAb a b w = sumPowAb a b (oneIndices w) := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | false =>
      unfold wordCAb; rw [ih]; unfold oneIndices
      change a * sumPowAb a b (oneIndices xs) = sumPowAb a b (oneIndicesAux 1 xs)
      rw [oneIndicesAux_succ_eq_map 0 xs, sumPowAb_map_succ]; rfl
    | true =>
      unfold wordCAb; rw [ih]; unfold oneIndices
      change b ^ ones xs + a * sumPowAb a b (oneIndices xs) =
        a ^ 0 * b ^ (oneIndicesAux 1 xs).length + sumPowAb a b (oneIndicesAux 1 xs)
      rw [oneIndicesAux_succ_eq_map 0 xs, List.length_map, oneIndicesAux_length,
          sumPowAb_map_succ, Nat.pow_zero, Nat.one_mul]
      rfl

private theorem le_of_pow_le_pow_left_constr {x y n : Nat} (hn : 1 ≤ n) (h : x ^ n ≤ y ^ n) : x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · exfalso
    have hlt : y < x := by omega
    have hpow : ∀ k, 1 ≤ k → y ^ k < x ^ k := by
      intro k hk; induction k with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => simpa using hlt
        | succ k' =>
          rw [Nat.pow_succ, Nat.pow_succ]
          exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right y (Nat.le_of_lt (ih (by omega))))
            (Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos (by omega)))
    have := hpow n hn; omega

/-- **Generalized Lemma C (`lemma_C_deficit_bound_ab`)**:
    For ANY `a ≥ 2, b ≥ 2`, ANY non-empty binary word `W` with `b^(ones W) ≤ a^(W.length)`,
    and EVERY rotation `s : Nat`:
      `wordCAb a b (rotL s W) ≤ ones W * a^(W.length - 1) * b^(deficitMinus W)`. -/
theorem lemma_C_deficit_bound_ab {a b : Nat} (_ha : 2 ≤ a) (hb : 2 ≤ b)
    (W : List Bool) (hN : 1 ≤ W.length) (hba : b ^ ones W ≤ a ^ W.length) (s : Nat) :
    wordCAb a b (rotL s W) ≤ ones W * a ^ (W.length - 1) * b ^ (deficitMinus W) := by
  let N := W.length
  let r := ones W
  let Δ := deficitMinus W
  by_cases hr0 : r = 0
  · have hnil : oneIndices (rotL s W) = [] := List.length_eq_zero.mp (by rw [oneIndices_length, ones_rotL]; exact hr0)
    rw [wordCAb_eq_sumPowAb, hnil, sumPowAb]; exact Nat.zero_le _
  · let s0 := s % N
    have hs0 : s0 < N := Nat.mod_lt s hN
    let d := rotL s0 W
    have hd_rot : rotL s W = d := (rotL_mod s W).symm
    have hd_len : d.length = N := rotL_length s0 W
    have hd_ones : ones d = r := ones_rotL s0 W
    have hind_len : (oneIndices d).length = r := by rw [oneIndices_length, hd_ones]
    rw [hd_rot, wordCAb_eq_sumPowAb]
    have hsum_bound : ∀ (is : List Nat) (B : Nat),
        (∀ m (hm : m < is.length), a ^ (is[m]'hm) * b ^ (is.length - 1 - m) ≤ B) →
        sumPowAb a b is ≤ is.length * B := by
      intro is B; induction is with
      | nil => intro _; simp [sumPowAb]
      | cons i rest ih =>
        intro ht
        simp only [List.length_cons, sumPowAb]
        have h0 := ht 0 (by simp)
        simp only [List.getElem_cons_zero, List.length_cons, Nat.sub_zero, Nat.add_sub_cancel] at h0
        have hih := ih fun m hm => by
          have := ht (m + 1) (by simp; omega)
          simp only [List.getElem_cons_succ, List.length_cons] at this
          rwa [show rest.length + 1 - 1 - (m + 1) = rest.length - 1 - m by omega] at this
        rw [Nat.succ_mul, Nat.add_comm]; omega
    have hterm : ∀ m (hm : m < (oneIndices d).length),
        a ^ ((oneIndices d)[m]'hm) * b ^ ((oneIndices d).length - 1 - m) ≤ a ^ (N - 1) * b ^ Δ := by
      intro m hm
      obtain ⟨him_lt, _, _, hoi_eq⟩ := oneIndices_take_spec d m hm
      let im := (oneIndices d)[m]'hm
      let i := im + 1
      let oi := m + 1
      have hi_le : i ≤ N := by dsimp [i, im]; rw [← hd_len]; omega
      have hoi_le : oi ≤ r := by dsimp [oi]; rw [← hind_len]; omega
      have hdef := deficitMinus_spec W hN s0 hs0 i hi_le
      change i * r ≤ N * (ones (d.take i) + Δ) at hdef
      rw [hoi_eq] at hdef
      have hexp_b : (r - oi) * N ≤ Δ * N + (N - i) * r := by
        have hrN1 : r * N = i * r + (N - i) * r := by rw [← Nat.add_mul, Nat.add_sub_of_le hi_le, Nat.mul_comm]
        have hrN2 : r * N = (r - oi) * N + oi * N := by rw [← Nat.add_mul, Nat.sub_add_cancel hoi_le]
        rw [Nat.mul_add, Nat.mul_comm N oi, Nat.mul_comm N Δ] at hdef; omega
      have hpow_b : b ^ ((r - oi) * N) ≤ b ^ (Δ * N) * a ^ ((N - i) * N) := by
        calc b ^ ((r - oi) * N)
            ≤ b ^ (Δ * N + (N - i) * r) := Nat.pow_le_pow_right (by omega) hexp_b
          _ = b ^ (Δ * N) * b ^ ((N - i) * r) := Nat.pow_add b _ _
          _ = b ^ (Δ * N) * (b ^ r) ^ (N - i) := by congr 1; rw [Nat.mul_comm (N - i) r, Nat.pow_mul]
          _ ≤ b ^ (Δ * N) * (a ^ N) ^ (N - i) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hba _)
          _ = b ^ (Δ * N) * a ^ ((N - i) * N) := by rw [← Nat.pow_mul, Nat.mul_comm N (N - i)]
      have hpow_N : (a ^ im * b ^ (r - oi)) ^ N ≤ (a ^ (N - 1) * b ^ Δ) ^ N := by
        have him_exp : im + (N - i) = N - 1 := by dsimp [i, im]; omega
        calc (a ^ im * b ^ (r - oi)) ^ N
            = a ^ (im * N) * b ^ ((r - oi) * N) := by rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
          _ ≤ a ^ (im * N) * (b ^ (Δ * N) * a ^ ((N - i) * N)) := Nat.mul_le_mul_left _ hpow_b
          _ = (a ^ (im * N) * a ^ ((N - i) * N)) * b ^ (Δ * N) := by ac_rfl
          _ = a ^ ((im + (N - i)) * N) * b ^ (Δ * N) := by rw [← Nat.pow_add, ← Nat.add_mul]
          _ = a ^ ((N - 1) * N) * b ^ (Δ * N) := by rw [him_exp]
          _ = (a ^ (N - 1) * b ^ Δ) ^ N := by rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
      have hroot := le_of_pow_le_pow_left_constr hN hpow_N
      rwa [show (oneIndices d).length - 1 - m = r - oi by rw [hind_len]; dsimp [oi]; omega]
    have hsum := hsum_bound (oneIndices d) (a ^ (N - 1) * b ^ Δ) hterm
    rw [hind_len] at hsum; rwa [Nat.mul_assoc]

/-- Minimal counterexamples showing `b^r ≤ a^N` is necessary for generalized Lemma C:
    both `(2, 3)` at `(N, r) = (7, 6)` and `(2, 5)` at `(N, r) = (5, 4)`. -/
theorem lemma_C_minimal_violations_ab :
    (let W := [false, true, true, true, true, true, true]
     W.length = 7 ∧ ones W = 6 ∧ 2 ^ 7 < 3 ^ 6 ∧ deficitMinus W = 1 ∧
     6 * 2 ^ 6 * 3 ^ 1 < wordCAb 2 3 W) ∧
    (let W := [false, true, true, true, true]
     W.length = 5 ∧ ones W = 4 ∧ 2 ^ 5 < 5 ^ 4 ∧ deficitMinus W = 1 ∧
     4 * 2 ^ 4 * 5 ^ 1 < wordCAb 2 5 W) := by
  have hd1 : deficitMinus [false, true, true, true, true, true, true] = 1 := by
    have hrot : [false, true, true, true, true, true, true] = rotL 6 (dStar 7 6) := by decide
    have hle : deficitMinus [false, true, true, true, true, true, true] ≤ 1 := by
      rw [hrot, deficitMinus_rotL]; exact deficitMinus_dStar_le_one 7 6 (by decide) (by decide)
    have hge : 1 ≤ deficitMinus [false, true, true, true, true, true, true] := by
      have hsp := deficitMinus_spec [false, true, true, true, true, true, true] (by decide) 0 (by decide) 1 (by decide)
      have h0 : ones ((rotL 0 [false, true, true, true, true, true, true]).take 1) = 0 := rfl
      have hl : ([false, true, true, true, true, true, true] : List Bool).length = 7 := rfl
      have ho : ones [false, true, true, true, true, true, true] = 6 := rfl
      rw [h0, hl, ho] at hsp; omega
    omega
  have hd2 : deficitMinus [false, true, true, true, true] = 1 := by
    have hrot : [false, true, true, true, true] = rotL 4 (dStar 5 4) := by decide
    have hle : deficitMinus [false, true, true, true, true] ≤ 1 := by
      rw [hrot, deficitMinus_rotL]; exact deficitMinus_dStar_le_one 5 4 (by decide) (by decide)
    have hge : 1 ≤ deficitMinus [false, true, true, true, true] := by
      have hsp := deficitMinus_spec [false, true, true, true, true] (by decide) 0 (by decide) 1 (by decide)
      have h0 : ones ((rotL 0 [false, true, true, true, true]).take 1) = 0 := rfl
      have hl : ([false, true, true, true, true] : List Bool).length = 5 := rfl
      have ho : ones [false, true, true, true, true] = 4 := rfl
      rw [h0, hl, ho] at hsp; omega
    omega
  exact ⟨⟨rfl, rfl, by decide, hd1, by decide⟩, ⟨rfl, rfl, by decide, hd2, by decide⟩⟩

/-- **Generalized Theorem CDE (`theorem_CDE_param_ab`)**:
    For ANY coprime `a ≥ 2, b ≥ 2`, ANY `d ≥ 1`, and ANY primitive `(a, b, d)`-cycle `(W, x)`
    with `1 ≤ r < N`, `a^(N - 1) ≤ F * (a^N - b^r)`, and `F * d * r * b^(deficitMinus W) < a^L`:
      `cycComplexity W L = N`. -/
theorem theorem_CDE_param_ab {a b d N r F L : Nat} {W : List Bool} {x : Nat → Nat}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : 1 ≤ d) (hcop : Nat.gcd a b = 1)
    (hr : 1 ≤ r) (_hrN : r < N)
    (hcyc : IsAbCycle a b d N W x) (hones : ones W = r)
    (hprim : ∀ i j, i < j → j < N → x i ≠ x j)
    (hF : a ^ (N - 1) ≤ F * (a ^ N - b ^ r))
    (hL : F * d * r * b ^ (deficitMinus W) < a ^ L) :
    cycComplexity W L = N := by
  have hW_len : W.length = N := hcyc.len_eq
  have hN1 : 1 ≤ N := hcyc.pos_len
  have hba : b ^ r < a ^ N := by
    rw [← hones]; exact ab_cycle_growth_bound hcyc (by omega) (by omega) hd (by omega)
  have hle_N : cycComplexity W L ≤ N := by rw [← hW_len]; exact cycComplexity_le_length W L
  by_cases heq : cycComplexity W L = N
  · exact heq
  · exfalso
    have hlt_N : cycComplexity W L < N := by omega
    have hP : a ^ L ≤ cycleMax N x := lemma_P_pigeonhole_ab ha hcop hcyc hprim hlt_N
    obtain ⟨jmax, hjmax, hmax_eq⟩ := exists_eq_cycleMax N x hN1
    have hcyc_j : IsAbCycle a b d N (rotL jmax W) (fun t => x (jmax + t)) :=
      { pos_len := hN1
        len_eq := by rw [rotL_length, hW_len]
        pos_val := fun t => hcyc.pos_val (jmax + t)
        periodic := fun t => by rw [← Nat.add_assoc]; exact hcyc.periodic (jmax + t)
        step := fun t => by
          have hst := hcyc.step (jmax + t)
          have hidx : (rotL jmax W)[t % N]'(by rw [rotL_length, hW_len]; exact Nat.mod_lt t hN1) =
              W[(jmax + t) % N]'(by rw [hW_len]; exact Nat.mod_lt _ hN1) := by
            rw [rotL_getElem jmax W (t % N) (by rw [rotL_length, hW_len]; exact Nat.mod_lt t hN1)]
            simp only [hW_len, Nat.add_mod, Nat.mod_mod]
          dsimp only at hst ⊢; rw [hidx]; simpa [Nat.add_assoc] using hst }
    have hrot_eq := ab_cycle_equation hcyc_j 0
    rw [rotL_zero, ones_rotL, hones, Nat.add_zero, hmax_eq] at hrot_eq
    have hC := lemma_C_deficit_bound_ab ha hb W (by rw [hW_len]; exact hN1)
      (by rw [hW_len, hones]; exact Nat.le_of_lt hba) jmax
    rw [hW_len, hones] at hC
    have hchain : a ^ (N - 1) * a ^ L ≤ a ^ (N - 1) * (F * d * r * b ^ (deficitMinus W)) := by
      calc a ^ (N - 1) * a ^ L
          ≤ (F * (a ^ N - b ^ r)) * a ^ L := Nat.mul_le_mul_right _ hF
        _ = F * ((a ^ N - b ^ r) * a ^ L) := by ac_rfl
        _ ≤ F * ((a ^ N - b ^ r) * cycleMax N x) := Nat.mul_le_mul_left F (Nat.mul_le_mul_left _ hP)
        _ = F * (d * wordCAb a b (rotL jmax W)) := by rw [hrot_eq]
        _ ≤ F * (d * (r * a ^ (N - 1) * b ^ (deficitMinus W))) :=
            Nat.mul_le_mul_left F (Nat.mul_le_mul_left d hC)
        _ = a ^ (N - 1) * (F * d * r * b ^ (deficitMinus W)) := by ac_rfl
    have hle_L := Nat.le_of_mul_le_mul_left hchain (Nat.pow_pos (by omega : 0 < a))
    omega

/-- **Generalized Theorem CDE (Off-Band `F = 1` Corollary)**:
    When `a * b^r ≤ a^N` (i.e. `b^r ≤ a^(N - 1)`), `d * r * b^(deficitMinus W) < a^L` forces
    `cycComplexity W L = N`. -/
theorem theorem_CDE_largeN_ab {a b d N r L : Nat} {W : List Bool} {x : Nat → Nat}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : 1 ≤ d) (hcop : Nat.gcd a b = 1)
    (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : IsAbCycle a b d N W x) (hones : ones W = r)
    (hprim : ∀ i j, i < j → j < N → x i ≠ x j)
    (hlarge : a * b ^ r ≤ a ^ N)
    (hL : d * r * b ^ (deficitMinus W) < a ^ L) :
    cycComplexity W L = N := by
  have hN1 : 1 ≤ N := hcyc.pos_len
  have hpowN : a ^ N = a * a ^ (N - 1) := by
    conv => lhs; rw [show N = (N - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hbr_le : b ^ r ≤ a ^ (N - 1) := Nat.le_of_mul_le_mul_left (by rw [← hpowN]; exact hlarge) (by omega)
  have hF : a ^ (N - 1) ≤ 1 * (a ^ N - b ^ r) := by
    rw [Nat.one_mul, hpowN]
    have h2 : 2 * a ^ (N - 1) ≤ a * a ^ (N - 1) := Nat.mul_le_mul_right _ ha
    omega
  exact theorem_CDE_param_ab ha hb hd hcop hr hrN hcyc hones hprim hF (by simpa using hL)

/-- **Deterministic Minimal-Period Reduction for General `(a, b, d)` Cycles**:
    Whenever `¬ (a ∣ d)` (automatically true for `d = 1`, all odd `d` with `a = 2`, etc.),
    every `(a, b, d)`-cycle of length `N` reduces to a primitive subcycle of minimal period `p ∣ N`
    with `W = repeatWord q W0`, `N = q * p`, `r = q * r'`. -/
theorem ab_cycle_minimal_period_reduction {a b d N r : Nat} {W : List Bool} {x : Nat → Nat}
    (ha : 2 ≤ a) (hnd_ad : ¬ (a ∣ d))
    (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : IsAbCycle a b d N W x) (hones : ones W = r) :
    ∃ (p r' q : Nat) (W0 : List Bool),
      1 ≤ r' ∧ r' < p ∧ 1 ≤ q ∧ N = q * p ∧ r = q * r' ∧
      W = repeatWord q W0 ∧ W0.length = p ∧ ones W0 = r' ∧
      IsAbCycle a b d p W0 x ∧ (∀ i j, i < j → j < p → x i ≠ x j) := by
  have hW_len : W.length = N := hcyc.len_eq
  have hN1 : 1 ≤ N := hcyc.pos_len
  -- Step determinism: x t1 = x t2 implies same bit and x (t1+1) = x (t2+1)
  have hstep_det : ∀ t1 t2 : Nat, x t1 = x t2 →
      W[t1 % N]'(by rw [hW_len]; exact Nat.mod_lt _ hN1) =
        W[t2 % N]'(by rw [hW_len]; exact Nat.mod_lt _ hN1) ∧
      x (t1 + 1) = x (t2 + 1) := by
    intro t1 t2 hxeq
    have hs1 := hcyc.step t1; have hs2 := hcyc.step t2; dsimp only at hs1 hs2
    cases hb1 : W[t1 % N]'(by rw [hW_len]; exact Nat.mod_lt _ hN1) <;>
    cases hb2 : W[t2 % N]'(by rw [hW_len]; exact Nat.mod_lt _ hN1)
    · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hs1 hs2
      exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega : 0 < a) (by rw [hs1, hs2, hxeq])⟩
    · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hs1 hs2
      exfalso; apply hnd_ad
      have hdiv1 : a ∣ x t1 := ⟨x (t1 + 1), hs1.symm⟩
      have hdiv2 : a ∣ b * x t1 + d := ⟨x (t2 + 1), by rw [hxeq, hs2]⟩
      have hdiv3 : a ∣ b * x t1 := Nat.dvd_trans hdiv1 (Nat.dvd_mul_left _ _)
      rcases hdiv2 with ⟨k2, hk2⟩; rcases hdiv3 with ⟨k3, hk3⟩
      exact ⟨k2 - k3, by rw [Nat.mul_sub_left_distrib]; omega⟩
    · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hs1 hs2
      exfalso; apply hnd_ad
      have hdiv1 : a ∣ x t2 := ⟨x (t2 + 1), hs2.symm⟩
      have hdiv2 : a ∣ b * x t2 + d := ⟨x (t1 + 1), by rw [← hxeq, hs1]⟩
      have hdiv3 : a ∣ b * x t2 := Nat.dvd_trans hdiv1 (Nat.dvd_mul_left _ _)
      rcases hdiv2 with ⟨k2, hk2⟩; rcases hdiv3 with ⟨k3, hk3⟩
      exact ⟨k2 - k3, by rw [Nat.mul_sub_left_distrib]; omega⟩
    · simp only [hb1, hb2, ↓reduceIte] at hs1 hs2
      exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega : 0 < a) (by rw [hs1, hs2, hxeq])⟩
  have hshift_det : ∀ t1 t2 k : Nat, x t1 = x t2 →
      x (t1 + k) = x (t2 + k) ∧
      W[(t1 + k) % N]'(by rw [hW_len]; exact Nat.mod_lt _ hN1) =
        W[(t2 + k) % N]'(by rw [hW_len]; exact Nat.mod_lt _ hN1) := by
    intro t1 t2 k hxeq
    have hkx : ∀ m : Nat, x (t1 + m) = x (t2 + m) := by
      intro m; induction m with
      | zero => simpa using hxeq
      | succ m ih => exact (hstep_det (t1 + m) (t2 + m) ih).2
    exact ⟨hkx k, (hstep_det (t1 + k) (t2 + k) (hkx k)).1⟩
  -- Find minimal p ∈ [1, N] with x p = x 0 constructively
  let P : Nat → Bool := fun j => decide (1 ≤ j ∧ x j = x 0)
  have hnot_all : ¬ ∀ j < N + 1, P j = false := by
    intro hall
    have hPN := hall N (Nat.lt_succ_self N)
    dsimp [P] at hPN
    have htrue : (1 ≤ N ∧ x N = x 0) := ⟨hN1, by simpa using hcyc.periodic 0⟩
    rw [decide_eq_true htrue] at hPN; exact Bool.noConfusion hPN
  -- Pick minimal index using findMinAux
  have hmin_ex : ∃ p, 1 ≤ p ∧ p ≤ N ∧ x p = x 0 ∧ ∀ m, 1 ≤ m → m < p → x m ≠ x 0 := by
    have haux : ∀ k, (∃ m ≤ k, 1 ≤ m ∧ x m = x 0) →
        ∃ p, 1 ≤ p ∧ p ≤ k ∧ x p = x 0 ∧ ∀ m, 1 ≤ m → m < p → x m ≠ x 0 := by
      intro k; induction k with
      | zero => rintro ⟨m, hm1, hm2, _⟩; omega
      | succ k ih =>
        intro hex
        by_cases hprev : ∃ m ≤ k, 1 ≤ m ∧ x m = x 0
        · obtain ⟨p, hp1, hpk, hpx, hpmin⟩ := ih hprev
          exact ⟨p, hp1, by omega, hpx, hpmin⟩
        · obtain ⟨m, hmk, hm1, hmx⟩ := hex
          have hmeq : m = k + 1 := by
            by_cases hle : m ≤ k
            · exact False.elim (hprev ⟨m, hle, hm1, hmx⟩)
            · omega
          subst hmeq
          exact ⟨k + 1, by omega, Nat.le_refl _, hmx, fun j hj1 hjk hjeq => hprev ⟨j, by omega, hj1, hjeq⟩⟩
    exact haux N ⟨N, Nat.le_refl N, hN1, by simpa using hcyc.periodic 0⟩
  obtain ⟨p, hp1, hpN, hxp0, hp_min⟩ := hmin_ex
  have hper_p : ∀ t, x (t + p) = x t := fun t => by
    have := (hshift_det p 0 t hxp0).1; simpa [Nat.add_comm] using this
  have hper_mul : ∀ m t, x (t + m * p) = x t := by
    intro m; induction m with
    | zero => intro t; simp
    | succ m ih => intro t; rw [Nat.succ_mul, ← Nat.add_assoc, hper_p, ih]
  -- p ∣ N (since x (N % p) = x N = x 0 and N % p < p)
  have hp_dvd_N : p ∣ N := by
    have hdiv := Nat.div_add_mod N p
    have hrem : x (N % p) = x 0 := by
      have h1 := hper_mul (N / p) (N % p)
      rw [show N % p + (N / p) * p = N by rw [Nat.mul_comm]; omega] at h1
      rw [← h1]; simpa using hcyc.periodic 0
    have hmod_lt : N % p < p := Nat.mod_lt N hp1
    have hmod0 : N % p = 0 := by
      by_cases h0 : N % p = 0
      · exact h0
      · exact False.elim (hp_min (N % p) (by omega) hmod_lt hrem)
    rw [hmod0, Nat.add_zero] at hdiv
    exact ⟨N / p, hdiv.symm⟩
  let q := N / p
  have hN_eq : N = q * p := by
    rcases hp_dvd_N with ⟨k, hk⟩; dsimp [q]; rw [hk, Nat.mul_div_cancel_left k hp1, Nat.mul_comm]
  have hq1 : 1 ≤ q := by
    by_cases h0 : q = 0
    · rw [h0, Nat.zero_mul] at hN_eq; omega
    · exact Nat.pos_of_ne_zero h0
  -- Primitivity on [0, p)
  have hprim : ∀ i j, i < j → j < p → x i ≠ x j := by
    intro i j hij hjp hxeq
    have hback := (hshift_det j i (p - i) hxeq.symm).1
    have h1 : i + (p - i) = p := by omega
    have h2 : j + (p - i) = (j - i) + p := by omega
    rw [h1, h2, hxp0, hper_p] at hback
    exact hp_min (j - i) (by omega) (by omega) hback
  -- W = repeatWord q (W.take p)
  let W0 := W.take p
  have hW0_len : W0.length = p := by dsimp [W0]; rw [List.length_take, hW_len]; exact Nat.min_eq_left hpN
  have hW_per_bit : ∀ t,
      W[(t + p) % N]'(by rw [hW_len]; exact Nat.mod_lt _ hN1) =
      W[t % N]'(by rw [hW_len]; exact Nat.mod_lt _ hN1) := fun t => by
    have := (hshift_det p 0 t hxp0).2; simpa [Nat.add_comm] using this
  have hW_mod_p : ∀ j (hj : j < N),
      W[j]'(by rw [hW_len]; exact hj) = W[j % p]'(by rw [hW_len]; exact Nat.lt_of_lt_of_le (Nat.mod_lt j hp1) hpN) := by
    intro j hj
    have hmul_bit : ∀ m t,
        W[(t + m * p) % N]'(by rw [hW_len]; exact Nat.mod_lt _ hN1) =
        W[t % N]'(by rw [hW_len]; exact Nat.mod_lt _ hN1) := by
      intro m; induction m with
      | zero => intro t; simp
      | succ m ih => intro t; rw [Nat.succ_mul, ← Nat.add_assoc, hW_per_bit, ih]
    have h1 := hmul_bit (j / p) (j % p)
    have hj_eq : j % p + (j / p) * p = j := by have := Nat.div_add_mod j p; rw [Nat.mul_comm] at this; omega
    have hlt_p : j % p < N := Nat.lt_of_lt_of_le (Nat.mod_lt j hp1) hpN
    simp only [hj_eq, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hlt_p] at h1
    exact h1
  have hW_rep : W = repeatWord q W0 := by
    apply List.ext_getElem (by rw [hW_len, repeatWord_length, hW0_len, hN_eq])
    intro j hj1 hj2
    rw [repeatWord_getElem q W0 j hj2]
    simp only [hW0_len, W0, List.getElem_take]
    exact hW_mod_p j (by rwa [hW_len] at hj1)
  let r' := ones W0
  have hr_eq : r = q * r' := by rw [← hones, hW_rep, ones_repeatWord]
  have hr'1 : 1 ≤ r' := by
    by_cases h0 : r' = 0
    · rw [h0, Nat.mul_zero] at hr_eq; omega
    · omega
  have hr'p : r' < p := by
    by_cases hlt : r' < p
    · exact hlt
    · exfalso; have := Nat.mul_le_mul_left q (by omega : p ≤ r'); omega
  have hcyc0 : IsAbCycle a b d p W0 x :=
    { pos_len := hp1
      len_eq := hW0_len
      pos_val := hcyc.pos_val
      periodic := hper_p
      step := fun t => by
        have hst := hcyc.step t
        have hbit : W0[t % p]'(by rw [hW0_len]; exact Nat.mod_lt t hp1) =
            W[t % N]'(by rw [hW_len]; exact Nat.mod_lt t hN1) := by
          simp only [W0, List.getElem_take]
          have hmt := hW_mod_p (t % N) (Nat.mod_lt t hN1)
          have hmod_eq : (t % N) % p = t % p := by
            rw [hN_eq]; have hdiv := Nat.div_add_mod t (q * p)
            have heq : t % (q * p) + (t / (q * p) * q) * p = t := by
              rw [Nat.mul_assoc, Nat.mul_comm (t / (q * p)) (q * p)]; omega
            conv => rhs; rw [← heq]
            rw [Nat.add_mul_mod_self_right]
          rw [hmt]; congr 1; exact hmod_eq.symm
        dsimp only at hst ⊢; rw [hbit]; exact hst }
  exact ⟨p, r', q, W0, hr'1, hr'p, hq1, hN_eq, hr_eq, hW_rep, hW0_len, rfl, hcyc0, hprim⟩

/-! ## Section 4: Base-Independent Quadratic Deficit Inequality S4 (`deficitMinus_sq_le_two_deltaCyc`) -/

private def sumMNat (n : Nat) (f : Nat → Nat) : Nat :=
  match n with | 0 => 0 | k + 1 => sumMNat k f + f k

private theorem sumMNat_comm (a b : Nat) (f : Nat → Nat → Nat) :
    sumMNat a (fun t => sumMNat b (fun m => f m t)) =
    sumMNat b (fun m => sumMNat a (fun t => f m t)) := by
  induction a with
  | zero =>
    simp only [sumMNat]
    induction b with | zero => rfl | succ b ihb => simp only [sumMNat, ← ihb, Nat.add_zero]
  | succ a iha =>
    simp only [sumMNat, iha]
    have hadd : ∀ k (g1 g2 : Nat → Nat), sumMNat k g1 + sumMNat k g2 = sumMNat k (fun m => g1 m + g2 m) := by
      intro k g1 g2; induction k with | zero => rfl | succ k ihk => simp only [sumMNat, ← ihk]; omega
    exact hadd b _ _

private theorem sumMNat_mono (a b : Nat) (hab : a ≤ b) (φ : Nat → Nat) :
    sumMNat a φ ≤ sumMNat b φ := by
  induction b with
  | zero => rw [show a = 0 by omega]; exact Nat.le_refl _
  | succ b ih =>
    by_cases ha : a = b + 1
    · subst ha; exact Nat.le_refl _
    · have := ih (by omega); simp only [sumMNat]; omega

private theorem ones_take_succ (w : List Bool) (n : Nat) (hn : n < w.length) :
    ones (w.take (n + 1)) = ones (w.take n) + (if w[n] then 1 else 0) := by
  induction w generalizing n with
  | nil => simp at hn
  | cons b rest ih =>
    cases n with
    | zero => cases b <;> simp [ones]
    | succ n' =>
      simp only [List.take_succ_cons, List.getElem_cons_succ]
      cases b <;> simp only [ones] <;> rw [ih n' (by simp at hn; omega)] <;> omega

private theorem ones_take_le (w : List Bool) (k : Nat) : ones (w.take k) ≤ ones w := by
  induction w generalizing k with
  | nil => simp [ones]
  | cons b rest ih =>
    cases k with
    | zero => simp [ones]
    | succ k' =>
      simp only [List.take_succ_cons, ones]; have := ih k'
      cases b <;> simp [ones] <;> omega

private theorem ones_take_mono (w : List Bool) {a b : Nat} (hab : a ≤ b) :
    ones (w.take a) ≤ ones (w.take b) := by
  induction b with
  | zero => rw [show a = 0 by omega]; exact Nat.le_refl _
  | succ b ih =>
    by_cases ha : a = b + 1
    · subst ha; exact Nat.le_refl _
    · by_cases hbw : b < w.length
      · rw [ones_take_succ w b hbw]; have := ih (by omega)
        cases w[b] <;> simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero] <;> omega
      · rw [List.take_of_length_le (by omega : w.length ≤ b + 1)]; exact ones_take_le w a

private theorem oneIndices_take_lt_iff (w : List Bool) (m t : Nat) (hm : m < (oneIndices w).length) :
    m < ones (w.take (t + 1)) ↔ (oneIndices w)[m]! ≤ t := by
  obtain ⟨_, _, htake0, htake1⟩ := oneIndices_take_spec w m hm
  rw [getElem!_pos (oneIndices w) m hm]
  constructor
  · intro hmlt
    by_cases hle : (oneIndices w)[m]'hm ≤ t
    · exact hle
    · exfalso
      have hpref : w.take (t + 1) = (w.take ((oneIndices w)[m]'hm)).take (t + 1) := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      have hle1 := ones_take_le (w.take ((oneIndices w)[m]'hm)) (t + 1)
      rw [← hpref, htake0] at hle1; omega
  · intro hle
    have := ones_take_mono w (by omega : (oneIndices w)[m]'hm + 1 ≤ t + 1)
    omega

private theorem sum_take_diff_eq_l1Dist (u v : List Bool)
    (hl : u.length = v.length) (ho : ones u = ones v) :
    sumMNat u.length (fun t => Int.natAbs ((ones (u.take (t + 1)) : Int) - (ones (v.take (t + 1)) : Int))) =
      l1DistNat (oneIndices u) (oneIndices v) := by
  let p := u.length; let r := ones u
  have hiu_len : (oneIndices u).length = r := oneIndices_length u
  have hiv_len : (oneIndices v).length = r := by rw [oneIndices_length, ← ho]
  let ind : Nat → Nat → Nat := fun m t =>
    if ((oneIndices u)[m]! ≤ t ↔ ¬ ((oneIndices v)[m]! ≤ t)) then 1 else 0
  have hcount_lt : ∀ n z, z ≤ n → sumMNat n (fun m => if m < z then 1 else 0) = z := by
    intro n; induction n with
    | zero => intro z hz; simp [sumMNat]; omega
    | succ n ih =>
      intro z hz; simp only [sumMNat]
      by_cases hzn : z ≤ n
      · rw [if_neg (by omega), ih z hzn, Nat.add_zero]
      · have hze : z = n + 1 := by omega
        subst hze
        have hc : ∀ k ≤ n, sumMNat k (fun m => if m < n + 1 then 1 else 0) =
            sumMNat k (fun m => if m < n then 1 else 0) := by
          intro k hk; induction k with
          | zero => rfl
          | succ k ihk => simp only [sumMNat, ihk (by omega), show k < n by omega, show k < n + 1 by omega]
        rw [if_pos (Nat.lt_succ_self n), hc n (Nat.le_refl n), ih n (Nat.le_refl n)]
  have hcount_le : ∀ n z, z ≤ n → sumMNat n (fun t => if z ≤ t then 1 else 0) = n - z := by
    intro n; induction n with
    | zero => intro z _; simp [sumMNat]
    | succ n ih =>
      intro z hz; simp only [sumMNat]
      by_cases hzn : z ≤ n
      · rw [if_pos hzn, ih z hzn]; omega
      · have hze : z = n + 1 := by omega
        subst hze
        have hz0 : ∀ k ≤ n, sumMNat k (fun t => if n + 1 ≤ t then 1 else 0) = 0 := by
          intro k hk; induction k with
          | zero => rfl
          | succ k ihk => simp only [sumMNat, ihk (by omega), if_neg (by omega : ¬ (n + 1 ≤ k))]
        rw [if_neg (by omega), hz0 n (Nat.le_refl n)]; omega
  have hdiff_ind : ∀ (n x y : Nat), x ≤ n → y ≤ n →
      Int.natAbs ((x : Int) - (y : Int)) = sumMNat n (fun m => if (m < x ↔ ¬ m < y) then 1 else 0) := by
    intro n x y hx hy
    have hsplit : ∀ k, sumMNat k (fun m => if (m < x ↔ ¬ m < y) then 1 else 0) +
        2 * sumMNat k (fun m => if (m < x ∧ m < y) then 1 else 0) =
        sumMNat k (fun m => if m < x then 1 else 0) + sumMNat k (fun m => if m < y then 1 else 0) := by
      intro k; induction k with | zero => rfl | succ k ihk =>
        dsimp only [sumMNat]; by_cases hkx : k < x <;> by_cases hky : k < y
        · rw [if_neg (by simp [hkx, hky]), if_pos ⟨hkx, hky⟩, if_pos hkx, if_pos hky]; omega
        · rw [if_pos (by simp [hkx, hky]), if_neg (by omega), if_pos hkx, if_neg hky]; omega
        · rw [if_pos (by simp [hkx, hky]), if_neg (by omega), if_neg hkx, if_pos hky]; omega
        · rw [if_neg (by simp [hkx, hky]), if_neg (by omega), if_neg hkx, if_neg hky]; omega
    have hmin_eq : sumMNat n (fun m => if (m < x ∧ m < y) then 1 else 0) =
        sumMNat n (fun m => if m < min x y then 1 else 0) := by
      have hc : ∀ k, sumMNat k (fun m => if (m < x ∧ m < y) then 1 else 0) =
          sumMNat k (fun m => if m < min x y then 1 else 0) := by
        intro k; induction k with | zero => rfl | succ k ihk => simp only [sumMNat, ihk]; congr 1; simp only [Nat.lt_min]
      exact hc n
    have hsp := hsplit n
    rw [hmin_eq, hcount_lt n x hx, hcount_lt n y hy, hcount_lt n (min x y) (by omega)] at hsp; omega
  have hrow_t : ∀ t < p,
      Int.natAbs ((ones (u.take (t + 1)) : Int) - (ones (v.take (t + 1)) : Int)) =
        sumMNat r (fun m => ind m t) := by
    intro t _
    rw [hdiff_ind r _ _ (ones_take_le u (t + 1)) (by dsimp [r]; rw [ho]; exact ones_take_le v (t + 1))]
    have hc : ∀ k ≤ r, sumMNat k (fun m => if (m < ones (u.take (t + 1)) ↔ ¬ m < ones (v.take (t + 1))) then 1 else 0) =
        sumMNat k (fun m => ind m t) := by
      intro k hk; induction k with | zero => rfl | succ k ihk =>
        simp only [sumMNat, ihk (by omega)]; congr 1; dsimp [ind]
        simp only [oneIndices_take_lt_iff u k t (by omega), oneIndices_take_lt_iff v k t (by omega)]
    exact hc r (Nat.le_refl r)
  have hcol_m : ∀ m < r, sumMNat p (fun t => ind m t) =
      (if (oneIndices u)[m]! ≤ (oneIndices v)[m]! then (oneIndices v)[m]! - (oneIndices u)[m]!
       else (oneIndices u)[m]! - (oneIndices v)[m]!) := by
    intro m hm; let a := (oneIndices u)[m]!; let b := (oneIndices v)[m]!
    have hsplit : ∀ k, sumMNat k (fun t => if (a ≤ t ↔ ¬ b ≤ t) then 1 else 0) +
        2 * sumMNat k (fun t => if (a ≤ t ∧ b ≤ t) then 1 else 0) =
        sumMNat k (fun t => if a ≤ t then 1 else 0) + sumMNat k (fun t => if b ≤ t then 1 else 0) := by
      intro k; induction k with | zero => rfl | succ k ihk =>
        dsimp only [sumMNat]; by_cases hka : a ≤ k <;> by_cases hkb : b ≤ k
        · rw [if_neg (by simp [hka, hkb]), if_pos ⟨hka, hkb⟩, if_pos hka, if_pos hkb]; omega
        · rw [if_pos (by simp [hka, hkb]), if_neg (by omega), if_pos hka, if_neg hkb]; omega
        · rw [if_pos (by simp [hka, hkb]), if_neg (by omega), if_neg hka, if_pos hkb]; omega
        · rw [if_neg (by simp [hka, hkb]), if_neg (by omega), if_neg hka, if_neg hkb]; omega
    have hmax_eq : sumMNat p (fun t => if (a ≤ t ∧ b ≤ t) then 1 else 0) =
        sumMNat p (fun t => if max a b ≤ t then 1 else 0) := by
      have hc : ∀ k, sumMNat k (fun t => if (a ≤ t ∧ b ≤ t) then 1 else 0) =
          sumMNat k (fun t => if max a b ≤ t then 1 else 0) := by
        intro k; induction k with | zero => rfl | succ k ihk => simp only [sumMNat, ihk]; congr 1; simp only [Nat.max_le]
      exact hc p
    have ha_le : a ≤ p := by dsimp [a]; rw [getElem!_pos (oneIndices u) m (by omega)]; exact Nat.le_of_lt (oneIndices_take_spec u m (by omega)).1
    have hb_le : b ≤ p := by dsimp [b]; rw [getElem!_pos (oneIndices v) m (by omega)]; have := (oneIndices_take_spec v m (by omega)).1; omega
    have hsp := hsplit p
    rw [hmax_eq, hcount_le p a ha_le, hcount_le p b hb_le, hcount_le p (max a b) (by omega)] at hsp
    change sumMNat p (fun t => if (a ≤ t ↔ ¬ b ≤ t) then 1 else 0) = if a ≤ b then b - a else a - b
    by_cases hab : a ≤ b
    · rw [Nat.max_eq_right hab] at hsp; rw [if_pos hab]; omega
    · rw [Nat.max_eq_left (by omega)] at hsp; rw [if_neg hab]; omega
  have hLHS : sumMNat p (fun t => Int.natAbs ((ones (u.take (t + 1)) : Int) - (ones (v.take (t + 1)) : Int))) =
      sumMNat p (fun t => sumMNat r (fun m => ind m t)) := by
    have hrec : ∀ k ≤ p, sumMNat k (fun t => Int.natAbs ((ones (u.take (t + 1)) : Int) - (ones (v.take (t + 1)) : Int))) =
        sumMNat k (fun t => sumMNat r (fun m => ind m t)) := by
      intro k hk; induction k with | zero => rfl | succ k ihk => simp only [sumMNat, ihk (by omega), hrow_t k (by omega)]
    exact hrec p (Nat.le_refl p)
  have hRHS : sumMNat r (fun m => sumMNat p (fun t => ind m t)) = l1DistNat (oneIndices u) (oneIndices v) := by
    have hl1_take : ∀ (xs ys : List Nat) (k : Nat), k < xs.length → k < ys.length →
        l1DistNat (xs.take (k + 1)) (ys.take (k + 1)) = l1DistNat (xs.take k) (ys.take k) +
          (if xs[k]! ≤ ys[k]! then ys[k]! - xs[k]! else xs[k]! - ys[k]!) := by
      intro xs; induction xs with | nil => intro ys k hk _; simp at hk | cons x xs' ihx =>
        intro ys k hkx hky; cases ys with | nil => simp at hky | cons y ys' =>
          cases k with | zero => simp [l1DistNat, natAbsDiff] | succ k' =>
            simp only [List.take_succ_cons, l1DistNat, natAbsDiff]
            have hgx : (x :: xs')[k' + 1]! = xs'[k']! := by
              rw [getElem!_pos (x :: xs') (k' + 1) hkx, List.getElem_cons_succ, getElem!_pos xs' k' (by simp at hkx; omega)]
            have hgy : (y :: ys')[k' + 1]! = ys'[k']! := by
              rw [getElem!_pos (y :: ys') (k' + 1) hky, List.getElem_cons_succ, getElem!_pos ys' k' (by simp at hky; omega)]
            rw [hgx, hgy, ihx ys' k' (by simp at hkx; omega) (by simp at hky; omega)]; omega
    have hrec : ∀ k ≤ r, sumMNat k (fun m => sumMNat p (fun t => ind m t)) =
        l1DistNat ((oneIndices u).take k) ((oneIndices v).take k) := by
      intro k hk; induction k with | zero => simp [sumMNat, l1DistNat] | succ k ihk =>
        simp only [sumMNat, ihk (by omega), hcol_m k (by omega)]
        rw [hl1_take (oneIndices u) (oneIndices v) k (by omega) (by omega)]
    have hfin := hrec r (Nat.le_refl r)
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at hfin; exact hfin
  rw [hLHS, sumMNat_comm p r ind, hRHS]

private theorem deltaCyc_exists_min (W : List Bool) (hN : 1 ≤ W.length)
    (_hr : 1 ≤ ones W) (hrN : ones W < W.length) :
    ∃ s1 s2 : Nat, s1 < W.length ∧ s2 < W.length ∧
      l1DistNat (oneIndices (rotL s1 W)) (oneIndices (rotL s2 (dStar W.length (ones W)))) ≤
        deltaCyc W.length (ones W) W := by
  let N := W.length; let r := ones W; let ds := dStar N r
  let rotsD := (List.range N).map fun s1 => oneIndices (rotL s1 W)
  let rotsS := (List.range N).map fun s2 => oneIndices (rotL s2 ds)
  let f := fun acc is1 => rotsS.foldl (fun acc2 is2 => min acc2 (l1DistNat is1 is2)) acc
  have hmem_fold : ∀ (xs : List (List Nat)) (init : Nat), xs ≠ [] →
      (∃ is1 ∈ xs, ∃ is2 ∈ rotsS, l1DistNat is1 is2 ≤ xs.foldl f init) ∨ xs.foldl f init = init := by
    intro xs init hne; induction xs generalizing init with
    | nil => exact absurd rfl hne
    | cons a rest ih =>
      simp only [List.foldl_cons]
      have hinner : ∀ (ys : List (List Nat)) (acc0 : Nat),
          (∃ y ∈ ys, l1DistNat a y ≤ ys.foldl (fun a2 y2 => min a2 (l1DistNat a y2)) acc0) ∨
          ys.foldl (fun a2 y2 => min a2 (l1DistNat a y2)) acc0 = acc0 := by
        intro ys acc0; induction ys generalizing acc0 with
        | nil => right; rfl
        | cons y ys ihy =>
          simp only [List.foldl_cons]
          rcases ihy (min acc0 (l1DistNat a y)) with ⟨y', hy', hle'⟩ | h0
          · left; exact ⟨y', List.mem_cons_of_mem _ hy', hle'⟩
          · by_cases hmin_c : acc0 ≤ l1DistNat a y
            · right; rw [h0, Nat.min_eq_left hmin_c]
            · left; exact ⟨y, List.mem_cons_self _ _, by rw [h0, Nat.min_eq_right (by omega)]; exact Nat.le_refl _⟩
      cases rest with
      | nil =>
        rcases hinner rotsS init with ⟨y, hy, hle'⟩ | h0
        · left; exact ⟨a, List.mem_cons_self _ _, y, hy, hle'⟩
        · right; exact h0
      | cons _ _ =>
        rcases ih (f init a) (by simp) with ⟨x1, hx1, x2, hx2, hlex⟩ | hrest0
        · left; exact ⟨x1, List.mem_cons_of_mem _ hx1, x2, hx2, hlex⟩
        · rcases hinner rotsS init with ⟨y, hy, hle'⟩ | h0
          · left; refine ⟨a, List.mem_cons_self _ _, y, hy, ?_⟩; rw [hrest0]; exact hle'
          · right; change f init a = init at h0; rw [h0] at hrest0 ⊢; exact hrest0
  have hrotsD_ne : rotsD ≠ [] := by intro h0; have := congrArg List.length h0; simp [rotsD] at this; omega
  have hmem_ex : ∃ is1 ∈ rotsD, ∃ is2 ∈ rotsS, l1DistNat is1 is2 ≤ rotsD.foldl f (N * r) := by
    rcases hmem_fold rotsD (N * r) hrotsD_ne with hok | hinit
    · exact hok
    · refine ⟨oneIndices (rotL 0 W), List.mem_map.mpr ⟨0, List.mem_range.mpr hN, rfl⟩,
        oneIndices (rotL 0 ds), List.mem_map.mpr ⟨0, List.mem_range.mpr hN, rfl⟩, ?_⟩
      rw [hinit]
      have hbound : ∀ (xs ys : List Nat) (r0 : Nat), xs.length = r0 → ys.length = r0 →
          (∀ x ∈ xs, x < N) → (∀ y ∈ ys, y < N) → l1DistNat xs ys ≤ N * r0 := by
        intro xs; induction xs with
        | nil => intro ys r0 hxl _ _ _; simp at hxl; subst hxl; rw [Nat.mul_zero]; cases ys <;> exact Nat.le_refl 0
        | cons x xs' ihx =>
          intro ys r0 hxl hyl hbx hby; cases ys with
          | nil => simp at hxl hyl; omega
          | cons y ys' =>
            cases r0 with | zero => simp at hxl | succ r'' =>
              simp only [List.length_cons] at hxl hyl
              have hxN := hbx x (List.mem_cons_self _ _); have hyN := hby y (List.mem_cons_self _ _)
              have hrec := ihx ys' r'' (by omega) (by omega)
                (fun z hz => hbx z (List.mem_cons_of_mem _ hz)) (fun z hz => hby z (List.mem_cons_of_mem _ hz))
              simp only [l1DistNat, natAbsDiff, Nat.mul_succ, Nat.add_comm (N * r'') N]
              by_cases hxy : x ≤ y <;> simp [hxy] <;> omega
      have hlt_mem : ∀ (d : List Bool), d.length = N → ∀ x ∈ oneIndices d, x < N := by
        intro d hd x hx; obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hx
        rw [← hi_eq]; have := (oneIndices_take_spec d i hi_lt).1; omega
      exact hbound _ _ r (by rw [oneIndices_length, ones_rotL])
        (by rw [oneIndices_length, ones_rotL, dStar_ones N r hN (by omega)])
        (hlt_mem (rotL 0 W) (rotL_length 0 W)) (hlt_mem (rotL 0 ds) (by rw [rotL_length, dStar_length]))
  obtain ⟨is1, his1, is2, his2, hdist⟩ := hmem_ex
  rcases List.mem_map.mp his1 with ⟨s1, hs1_lt, rfl⟩
  rcases List.mem_map.mp his2 with ⟨s2, hs2_lt, rfl⟩
  exact ⟨s1, s2, List.mem_range.mp hs1_lt, List.mem_range.mp hs2_lt, hdist⟩

private theorem sumMNat_peak_sq (N t0 : Nat) (ht0 : t0 ≤ N) (g : Nat → Int)
    (hg0 : g 0 = 0) (hgN : g N = 0)
    (hstep : ∀ t < N, g (t + 1) ≤ g t + 1 ∧ g t ≤ g (t + 1) + 1) :
    (Int.toNat (g t0)) ^ 2 ≤ sumMNat (N + 1) (fun t => Int.toNat (g t)) := by
  have hfwd : ∀ len (hlen : len ≤ N) (M : Nat), (M : Int) ≤ g len →
      M * (M + 1) ≤ 2 * sumMNat (len + 1) (fun t => Int.toNat (g t)) := by
    intro len; induction len with
    | zero =>
      intro _ M hM
      have hM0 : M = 0 := by omega
      subst hM0; simp
    | succ len ih =>
      intro hlen M hM; cases M with
      | zero => simp
      | succ m =>
        have hih := ih (by omega) m (by have := (hstep len (by omega)).1; omega)
        have hlast : m + 1 ≤ Int.toNat (g (len + 1)) := by omega
        have hmul_id : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
        rw [hmul_id]; simp only [sumMNat, Nat.mul_add] at hih ⊢; omega
  have hbwd : ∀ k t1, t1 + k = N → ∀ (M : Nat), (M : Int) ≤ g t1 →
      M * (M + 1) ≤ 2 * (sumMNat (N + 1) (fun t => Int.toNat (g t)) - sumMNat t1 (fun t => Int.toNat (g t))) := by
    intro k; induction k with
    | zero =>
      intro t1 ht1 M hM
      have htN : t1 = N := by omega
      subst htN
      have hM0 : M = 0 := by omega
      subst hM0; simp
    | succ k ih =>
      intro t1 ht1 M hM; cases M with
      | zero => simp
      | succ m =>
        have hih := ih (t1 + 1) (by omega) m (by have := (hstep t1 (by omega)).2; omega)
        have hmono := sumMNat_mono (t1 + 1) (N + 1) (by omega) (fun t => Int.toNat (g t))
        have hcurr : m + 1 ≤ Int.toNat (g t1) := by omega
        have hsub_eq : sumMNat (N + 1) (fun t => Int.toNat (g t)) - sumMNat t1 (fun t => Int.toNat (g t)) =
            (sumMNat (N + 1) (fun t => Int.toNat (g t)) - sumMNat (t1 + 1) (fun t => Int.toNat (g t))) +
              Int.toNat (g t1) := by simp only [sumMNat] at hmono ⊢; omega
        have hmul_id : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
        rw [hsub_eq]; omega
  let M := Int.toNat (g t0)
  by_cases hM0 : M = 0
  · dsimp [M] at hM0; rw [hM0]; simp
  · have hg_ge : (M : Int) ≤ g t0 := by omega
    have hf := hfwd t0 ht0 M hg_ge
    have hb := hbwd (N - t0) t0 (by omega) M hg_ge
    have hmono := sumMNat_mono t0 (N + 1) (by omega) (fun t => Int.toNat (g t))
    have hadd : sumMNat (t0 + 1) (fun t => Int.toNat (g t)) +
        (sumMNat (N + 1) (fun t => Int.toNat (g t)) - sumMNat t0 (fun t => Int.toNat (g t))) =
        sumMNat (N + 1) (fun t => Int.toNat (g t)) + M := by simp only [sumMNat] at hmono ⊢; dsimp only [M]; omega
    have hmul_sq : 2 * M * (M + 1) = 2 * M ^ 2 + 2 * M := by
      rw [Nat.pow_two, Nat.mul_add (2 * M) M 1, Nat.mul_one, Nat.mul_assoc 2 M M]
    have hcomb : 2 * M * (M + 1) ≤ 2 * (sumMNat (N + 1) (fun t => Int.toNat (g t)) + M) := by
      calc 2 * M * (M + 1)
          = M * (M + 1) + M * (M + 1) := by rw [Nat.mul_assoc, Nat.two_mul]
        _ ≤ 2 * sumMNat (t0 + 1) (fun t => Int.toNat (g t)) +
            2 * (sumMNat (N + 1) (fun t => Int.toNat (g t)) - sumMNat t0 (fun t => Int.toNat (g t))) := Nat.add_le_add hf hb
        _ = 2 * (sumMNat (N + 1) (fun t => Int.toNat (g t)) + M) := by rw [← Nat.mul_add, hadd]
    rw [hmul_sq, Nat.mul_add] at hcomb; dsimp [M] at hcomb
    exact Nat.le_of_mul_le_mul_left (by omega : 2 * (Int.toNat (g t0)) ^ 2 ≤ 2 * sumMNat (N + 1) (fun t => Int.toNat (g t))) (by decide : 0 < 2)

private theorem raney_diff_rotL (w : List Bool) (s i : Nat)
    (hN : 1 ≤ w.length) (hs : s < w.length) (hi : i ≤ w.length) :
    let N := w.length; let r := ones w; let a := (s + i) % N
    ((i * r : Nat) : Int) - ((N * ones ((rotL s w).take i) : Nat) : Int) =
      (((a * r : Nat) : Int) - ((N * ones (w.take a) : Nat) : Int)) -
      (((s * r : Nat) : Int) - ((N * ones (w.take s) : Nat) : Int)) := by
  intro N r a
  by_cases hsi : s + i < N
  · have ha_eq : a = s + i := Nat.mod_eq_of_lt hsi
    have hsplit : w.take (s + i) = w.take s ++ (rotL s w).take i := by
      have hdrop : (rotL s w).take i = (w.drop s).take i := by
        rw [rotL_eq_drop_append_take s w hN, Nat.mod_eq_of_lt hs,
            List.take_append_of_le_length (by rw [List.length_drop]; omega)]
      rw [hdrop]; apply List.ext_getElem
      · simp [List.length_take, List.length_append, List.length_drop]; omega
      · intro j hj1 _; simp only [List.length_take] at hj1
        by_cases hjs : j < s
        · rw [List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take, List.getElem_take]
        · have hls : (w.take s).length = s := by simp [List.length_take]; omega
          rw [List.getElem_append_right (by omega)]; simp only [List.getElem_take, List.getElem_drop]; congr 1; omega
    have ho : ones (w.take (s + i)) = ones (w.take s) + ones ((rotL s w).take i) := by rw [hsplit, ones_append]
    rw [ha_eq, ho, Nat.add_mul, Nat.mul_add]; omega
  · by_cases heq : s + i = N
    · have ha_eq : a = 0 := by dsimp [a]; rw [heq, Nat.mod_self]
      have htake : (rotL s w).take i = w.drop s := by
        rw [rotL_eq_drop_append_take s w hN, Nat.mod_eq_of_lt hs,
            List.take_append_of_le_length (by rw [List.length_drop]; omega),
            List.take_of_length_le (by rw [List.length_drop]; omega)]
      have ho : ones (w.take s) + ones ((rotL s w).take i) = r := by rw [htake, ← ones_append, List.take_append_drop]
      rw [ha_eq]; simp only [Nat.zero_mul, List.take_zero, ones, Int.natCast_zero, Nat.mul_zero, Int.sub_zero, Int.zero_sub]
      have hmr : i * r + s * r = N * r := by rw [← Nat.add_mul, Nat.add_comm i s, heq]
      have hmo : N * ones (w.take s) + N * ones ((rotL s w).take i) = N * r := by rw [← Nat.mul_add, ho]
      omega
    · have ha_eq : a = s + i - N := by
        dsimp [a]; have h1 : s + i = (s + i - N) + 1 * N := by dsimp [N]; omega
        conv => lhs; rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by dsimp [N]; omega : s + i - N < N)]
      have hsplit : (rotL s w).take i = w.drop s ++ w.take a := by
        rw [rotL_eq_drop_append_take s w hN, Nat.mod_eq_of_lt hs, take_append_gen, List.length_drop,
            List.take_of_length_le (by rw [List.length_drop]; omega),
            show i - (w.length - s) = a by rw [ha_eq]; dsimp [N]; omega,
            List.take_take, Nat.min_eq_left (by rw [ha_eq]; dsimp [N]; omega)]
      have hdrop : ones (w.take s) + ones (w.drop s) = r := by rw [← ones_append, List.take_append_drop]
      have ho : ones ((rotL s w).take i) + ones (w.take s) = r + ones (w.take a) := by rw [hsplit, ones_append]; omega
      have hmr : i * r + s * r = N * r + a * r := by rw [← Nat.add_mul, show i + s = N + a by omega, Nat.add_mul]
      have hmo : N * ones ((rotL s w).take i) + N * ones (w.take s) = N * r + N * ones (w.take a) := by rw [← Nat.mul_add, ho, Nat.mul_add]
      omega

/-- **Theorem S4 (`deficitMinus_sq_le_two_deltaCyc`, Base-Independent Quadratic Deficit Inequality)**:
    For every binary word `W` with `1 ≤ ones W < W.length`:
      `(deficitMinus W - 1)^2 ≤ 2 * deltaCyc W.length (ones W) W`.
    Discrete torus analogue of the 1D Gagliardo–Nirenberg / Ross (2011, Prop. 1.2) inequality
    `d_K² ≤ 2 ‖p‖_∞ W_1`. -/
theorem deficitMinus_sq_le_two_deltaCyc (W : List Bool)
    (hr : 1 ≤ ones W) (hrN : ones W < W.length) :
    (deficitMinus W - 1) ^ 2 ≤ 2 * deltaCyc W.length (ones W) W := by
  let N := W.length; let r := ones W
  have hN : 1 ≤ N := by omega
  by_cases hD1 : deficitMinus W ≤ 1
  · rw [show deficitMinus W - 1 = 0 by omega]; simp
  · obtain ⟨s1, s2, _hs1, _hs2, hdist⟩ := deltaCyc_exists_min W hN hr hrN
    let u := rotL s1 W; let v := rotL s2 (dStar N r)
    have hu_len : u.length = N := rotL_length s1 W
    have hv_len : v.length = N := by dsimp [v]; rw [rotL_length, dStar_length]
    have hu_ones : ones u = r := ones_rotL s1 W
    have hv_ones : ones v = r := by dsimp [v]; rw [ones_rotL, dStar_ones N r hN (by omega)]
    have hdu : deficitMinus u = deficitMinus W := deficitMinus_rotL W s1
    -- Constructively extract (s, i) violating Δ - 1
    let Q : Nat → Bool := fun pair =>
      let s := pair / (N + 1); let i := pair % (N + 1)
      decide (N * (ones ((rotL s u).take i) + (deficitMinus W - 1)) < i * r)
    have hnot_all : ¬ ∀ pair < N * (N + 1), Q pair = false := by
      intro hall
      have hle := deficitMinus_le_of_spec u (by rw [hu_len]; exact hN) (deficitMinus W - 1) fun s hs i hi => by
        rw [hu_len] at hs hi; rw [hu_len, hu_ones]
        have hp_lt : s * (N + 1) + i < N * (N + 1) := by
          have : (s + 1) * (N + 1) ≤ N * (N + 1) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at this; omega
        have hq := hall (s * (N + 1) + i) hp_lt
        dsimp [Q] at hq
        have hdiv : (s * (N + 1) + i) / (N + 1) = s := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega : i < N + 1), Nat.zero_add]
        have hmod : (s * (N + 1) + i) % (N + 1) = i := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : i < N + 1)]
        rw [hdiv, hmod] at hq
        by_cases hlt : N * (ones ((rotL s u).take i) + (deficitMinus W - 1)) < i * r
        · rw [decide_eq_true hlt] at hq; exact False.elim (Bool.noConfusion hq)
        · omega
      rw [hdu] at hle; omega
    obtain ⟨pair, hp_lt, hp_true⟩ := exists_of_not_forall_range Q (N * (N + 1)) hnot_all
    let s := pair / (N + 1); let i := pair % (N + 1)
    have hs : s < N := by
      by_cases hsn : s < N; · exact hsn
      · exfalso; have := Nat.mul_le_mul_right (N + 1) (by omega : N ≤ s)
        have hdm := Nat.div_add_mod pair (N + 1); rw [Nat.mul_comm] at hdm; dsimp [s] at this; omega
    have hi : i ≤ N := by have := Nat.mod_lt pair (by omega : 0 < N + 1); omega
    have hlt_u : N * (ones ((rotL s u).take i) + (deficitMinus W - 1)) < i * r := of_decide_eq_true hp_true
    let a := (s + i) % N
    have ha_lt : a < N := Nat.mod_lt _ hN
    let f : Nat → Int := fun t => (ones (v.take t) : Int) - (ones (u.take t) : Int)
    have hf0 : f 0 = 0 := by simp [f, ones]
    have hfN : f N = 0 := by
      dsimp [f]; rw [List.take_of_length_le (by omega : v.length ≤ N), List.take_of_length_le (by omega : u.length ≤ N), hv_ones, hu_ones]; omega
    have hfstep : ∀ t < N, f (t + 1) ≤ f t + 1 ∧ f t ≤ f (t + 1) + 1 := by
      intro t ht
      have hus := ones_take_succ u t (by omega)
      have hvs := ones_take_succ v t (by omega)
      dsimp [f]
      cases hbu : u[t]'(by omega) <;> cases hbv : v[t]'(by omega) <;> simp [hbu, hbv] at hus hvs <;> omega
    have hAu_lb : (N : Int) * ((deficitMinus W - 1 : Nat) : Int) + 1 ≤
        (((a * r : Nat) : Int) - ((N * ones (u.take a) : Nat) : Int)) -
        (((s * r : Nat) : Int) - ((N * ones (u.take s) : Nat) : Int)) := by
      have hrd := raney_diff_rotL u s i (by omega) (by omega) (by omega)
      simp only [hu_len, hu_ones] at hrd; rw [← hrd]; rw [Nat.mul_add] at hlt_u; omega
    have hAv_ub : (((a * r : Nat) : Int) - ((N * ones (v.take a) : Nat) : Int)) -
        (((s * r : Nat) : Int) - ((N * ones (v.take s) : Nat) : Int)) ≤ (N : Int) := by
      have hrd := raney_diff_rotL v s i (by omega) (by omega) (by omega)
      simp only [hv_len, hv_ones] at hrd; rw [← hrd]
      have hrot_v : rotL s v = rotL ((s2 + s) % N) (dStar N r) := by
        dsimp [v]; rw [rotL_add, ← rotL_mod (s2 + s) (dStar N r), dStar_length]
      have h1 := deficitMinus_spec (dStar N r) (by rw [dStar_length]; exact hN) ((s2 + s) % N)
        (by rw [dStar_length]; exact Nat.mod_lt _ hN) i (by rw [dStar_length]; exact hi)
      have hd1 := deficitMinus_dStar_le_one N r hN (by omega)
      rw [dStar_length, dStar_ones N r hN (by omega)] at h1
      rw [← hrot_v] at h1
      have hmul : N * (ones ((rotL s v).take i) + deficitMinus (dStar N r)) ≤ N * (ones ((rotL s v).take i) + 1) :=
        Nat.mul_le_mul_left N (by omega)
      rw [Nat.mul_add N _ 1, Nat.mul_one] at hmul; omega
    have hf_diff : (deficitMinus W - 1 : Nat) ≤ Int.toNat (f a) + Int.toNat (- f s) := by
      have hN_diff : (N : Int) * (f a - f s) =
          ((((a * r : Nat) : Int) - ((N * ones (u.take a) : Nat) : Int)) -
           (((s * r : Nat) : Int) - ((N * ones (u.take s) : Nat) : Int))) -
          ((((a * r : Nat) : Int) - ((N * ones (v.take a) : Nat) : Int)) -
           (((s * r : Nat) : Int) - ((N * ones (v.take s) : Nat) : Int))) := by
        dsimp [f]; rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]; omega
      have hmul_gt : (N : Int) * ((deficitMinus W - 2 : Nat) : Int) < (N : Int) * (f a - f s) := by
        have hsub2 : ((deficitMinus W - 1 : Nat) : Int) - 1 = ((deficitMinus W - 2 : Nat) : Int) := by omega
        have h1 : (N : Int) * ((deficitMinus W - 1 : Nat) : Int) - (N : Int) =
            (N : Int) * ((deficitMinus W - 2 : Nat) : Int) := by rw [← hsub2, Int.mul_sub, Int.mul_one]
        rw [hN_diff]; omega
      have hfa_fs : ((deficitMinus W - 1 : Nat) : Int) ≤ f a - f s := by
        by_cases hle : f a - f s ≤ ((deficitMinus W - 2 : Nat) : Int)
        · exfalso; have := Int.mul_le_mul_of_nonneg_left hle (by omega : (0 : Int) ≤ (N : Int)); omega
        · omega
      omega
    have hsq_pos := sumMNat_peak_sq N a (by omega) f hf0 hfN hfstep
    have hsq_neg := sumMNat_peak_sq N s (by omega) (fun t => - f t) (by simp [hf0]) (by simp [hfN])
      (fun t ht => ⟨by dsimp only; have := (hfstep t ht).2; omega, by dsimp only; have := (hfstep t ht).1; omega⟩)
    dsimp only at hsq_neg
    have hsum_add : sumMNat (N + 1) (fun t => Int.toNat (f t)) +
        sumMNat (N + 1) (fun t => Int.toNat (- f t)) = sumMNat N (fun t => Int.natAbs (f (t + 1))) := by
      have hrec : ∀ k, sumMNat (k + 1) (fun t => Int.toNat (f t)) +
          sumMNat (k + 1) (fun t => Int.toNat (- f t)) =
          (Int.toNat (f 0) + Int.toNat (- f 0)) + sumMNat k (fun t => Int.natAbs (f (t + 1))) := by
        intro k
        induction k with
        | zero => simp [sumMNat]
        | succ k ihk =>
          simp only [sumMNat] at ihk ⊢
          have habs : Int.toNat (f (k + 1)) + Int.toNat (- f (k + 1)) = Int.natAbs (f (k + 1)) := by omega
          omega
      rw [hrec N, hf0]; simp
    have hsum_l1 : sumMNat N (fun t => Int.natAbs (f (t + 1))) = l1DistNat (oneIndices u) (oneIndices v) := by
      have hcongr : ∀ k, sumMNat k (fun t => Int.natAbs (f (t + 1))) =
          sumMNat k (fun t => Int.natAbs ((ones (u.take (t + 1)) : Int) - (ones (v.take (t + 1)) : Int))) := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk =>
          simp only [sumMNat, ihk]
          congr 1; dsimp [f]; omega
      rw [hcongr N, ← hu_len, sum_take_diff_eq_l1Dist u v (by omega) (by omega)]
    let x := Int.toNat (f a); let y := Int.toNat (- f s)
    have hcs : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
      have h1 : (x + y) ^ 2 = x ^ 2 + 2 * (x * y) + y ^ 2 := by
        rw [Nat.pow_two, Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm y x]; omega
      have h2 : 2 * (x * y) ≤ x ^ 2 + y ^ 2 := by
        by_cases hxy : y ≤ x
        · have heq : x = (x - y) + y := (Nat.sub_add_cancel hxy).symm
          have hmul : x * x = (x - y) * (x - y) + 2 * ((x - y) * y) + y * y := by
            calc x * x = ((x - y) + y) * ((x - y) + y) := by rw [← heq]
              _ = (x - y) * (x - y) + 2 * ((x - y) * y) + y * y := by
                  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm y (x - y)]; omega
          have hxy2 : x * y = (x - y) * y + y * y := by
            calc x * y = ((x - y) + y) * y := by rw [← heq]
              _ = (x - y) * y + y * y := Nat.add_mul _ _ _
          rw [Nat.pow_two, Nat.pow_two]; omega
        · have hyx : x ≤ y := by omega
          have heq : y = (y - x) + x := (Nat.sub_add_cancel hyx).symm
          have hmul : y * y = (y - x) * (y - x) + 2 * ((y - x) * x) + x * x := by
            calc y * y = ((y - x) + x) * ((y - x) + x) := by rw [← heq]
              _ = (y - x) * (y - x) + 2 * ((y - x) * x) + x * x := by
                  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm x (y - x)]; omega
          have hxy2 : x * y = (y - x) * x + x * x := by
            calc x * y = ((y - x) + x) * x := by rw [Nat.mul_comm, ← heq]
              _ = (y - x) * x + x * x := Nat.add_mul _ _ _
          rw [Nat.pow_two, Nat.pow_two]; omega
      omega
    have hpow_le : (deficitMinus W - 1) ^ 2 ≤ (x + y) ^ 2 := Nat.pow_le_pow_left hf_diff 2
    have hx_sq : x ^ 2 ≤ sumMNat (N + 1) (fun t => Int.toNat (f t)) := hsq_pos
    have hy_sq : y ^ 2 ≤ sumMNat (N + 1) (fun t => Int.toNat (- f t)) := hsq_neg
    have hdist' : l1DistNat (oneIndices u) (oneIndices v) ≤ deltaCyc N r W := hdist
    have hxy_sum : x ^ 2 + y ^ 2 ≤ deltaCyc N r W := by omega
    change (deficitMinus W - 1) ^ 2 ≤ 2 * deltaCyc N r W
    omega

/-! ## Section 5: Christoffel Complexity, `L^0` Hamming Ball & `L^1` Swap Ball Engines -/

/-- `N`-scaled phase window of `dStar N r` of length `L` at phase `a ∈ {1, ..., N}`. -/
def phaseWindow (N r L a : Nat) : List Bool :=
  (List.range L).map fun j =>
    decide (((a + j * r + N - 1) / N) < ((a + (j + 1) * r + N - 1) / N))

private theorem ceil_succ_nat (x N : Nat) (hN : 1 ≤ N) :
    (x + 1 + N - 1) / N = (x + N - 1) / N + (if x % N = 0 then 1 else 0) := by
  have hx := Nat.div_add_mod x N
  have hx_eq : x = (x / N) * N + x % N := by rw [Nat.mul_comm] at hx; exact hx.symm
  have hmod : x % N < N := Nat.mod_lt x hN
  by_cases h0 : x % N = 0
  · simp only [h0, ↓reduceIte]
    have h1 : x + 1 + N - 1 = N + (x / N) * N := by omega
    have h2 : x + N - 1 = (N - 1) + (x / N) * N := by omega
    rw [h1, h2, Nat.add_mul_div_right _ _ hN, Nat.add_mul_div_right _ _ hN,
        Nat.div_self hN, Nat.div_eq_of_lt (by omega : N - 1 < N)]; omega
  · simp only [h0, ↓reduceIte, Nat.add_zero]
    have h1 : x + 1 + N - 1 = (x % N) + ((x / N) + 1) * N := by rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : x + N - 1 = (x % N - 1) + ((x / N) + 1) * N := by rw [Nat.add_mul, Nat.one_mul]; omega
    rw [h1, h2, Nat.add_mul_div_right _ _ hN, Nat.add_mul_div_right _ _ hN,
        Nat.div_eq_of_lt hmod, Nat.div_eq_of_lt (by omega : x % N - 1 < N)]

/-- **Christoffel Cyclic Factor Complexity (`≤ L + 1`)**. -/
theorem christoffel_factor_complexity_le_succ (N r L : Nat)
    (hr : 1 ≤ r) (hrN : r < N) (_hL : 1 ≤ L) (hLN : L ≤ N) :
    ∃ ws : List (List Bool), ws.length ≤ L + 1 ∧ ∀ s : Nat, cyclicWindow (dStar N r) L s ∈ ws := by
  have hN : 1 ≤ N := by omega
  have hcw : ∀ s : Nat,
      cyclicWindow (dStar N r) L s = phaseWindow N r L (if (s * r) % N = 0 then N else (s * r) % N) := by
    intro s; let a := if (s * r) % N = 0 then N else (s * r) % N
    apply List.ext_getElem
    · simp [cyclicWindow, phaseWindow, List.length_take, rotL_length, dStar_length, Nat.min_eq_left hLN]
    · intro j hj1 hj2
      have hjL : j < L := by simp [phaseWindow] at hj2; exact hj2
      simp only [cyclicWindow, List.getElem_take]
      rw [rotL_getElem s (dStar N r) j (by rw [rotL_length, dStar_length]; omega)]
      simp only [dStar, phaseWindow, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
      have hper : ∀ t : Nat,
          decide ((((t % N) * r + N - 1) / N) < ((((t % N) + 1) * r + N - 1) / N)) =
            decide (((t * r + N - 1) / N) < (((t + 1) * r + N - 1) / N)) := by
        intro t
        have ht : t = (t / N) * N + t % N := by have := Nat.div_add_mod t N; rw [Nat.mul_comm] at this; exact this.symm
        have h1 : t * r + N - 1 = ((t % N) * r + N - 1) + ((t / N) * r) * N := by
          have hmul_c : (t / N) * N * r = ((t / N) * r) * N := by ac_rfl
          have ht1 : t * r + N = ((t % N) * r + N) + ((t / N) * r) * N := by
            calc t * r + N = ((t / N) * N + t % N) * r + N := by rw [← ht]
              _ = ((t % N) * r + N) + ((t / N) * r) * N := by rw [Nat.add_mul, hmul_c]; omega
          omega
        have h2 : (t + 1) * r + N - 1 = ((t % N + 1) * r + N - 1) + ((t / N) * r) * N := by
          have hmul_c : (t / N) * N * r = ((t / N) * r) * N := by ac_rfl
          have ht2 : (t + 1) * r + N = ((t % N + 1) * r + N) + ((t / N) * r) * N := by
            calc (t + 1) * r + N = ((t / N) * N + (t % N + 1)) * r + N := by rw [show (t / N) * N + (t % N + 1) = t + 1 by omega]
              _ = ((t % N + 1) * r + N) + ((t / N) * r) * N := by rw [Nat.add_mul, hmul_c]; omega
          omega
        rw [h1, h2, Nat.add_mul_div_right _ _ hN, Nat.add_mul_div_right _ _ hN]; simp only [Nat.add_lt_add_iff_right]
      rw [hper (s + j)]
      let qsr := s * r / N
      let rsr := s * r % N
      have hsr : s * r = qsr * N + rsr := by have := Nat.div_add_mod (s * r) N; rw [Nat.mul_comm] at this; exact this.symm
      by_cases hmod0 : rsr = 0
      · have haN : (if (s * r) % N = 0 then N else (s * r) % N) = N := by change (if rsr = 0 then N else rsr) = N; simp [hmod0]
        rw [haN]
        by_cases hq0 : qsr = 0
        · have hs0 : s * r = 0 := by rw [hsr, hmod0, hq0]; simp
          have hjj : (j + 1) * r = j * r + r := by rw [Nat.add_mul, Nat.one_mul]
          have ha1 : N + j * r + N - 1 = ((s + j) * r + N - 1) + 1 * N := by rw [Nat.add_mul, hs0]; omega
          have ha2 : N + (j + 1) * r + N - 1 = ((s + j + 1) * r + N - 1) + 1 * N := by
            rw [Nat.add_mul (s + j) 1 r, Nat.one_mul, Nat.add_mul s j r, hs0, hjj]; omega
          rw [ha1, ha2, Nat.add_mul_div_right _ _ hN, Nat.add_mul_div_right _ _ hN]; simp only [Nat.add_lt_add_iff_right]
        · have hq1 : 1 ≤ qsr := Nat.pos_of_ne_zero hq0
          have hsr_eq : s * r = N + (qsr - 1) * N := by
            have h1 : qsr * N = N + (qsr - 1) * N := by
              conv => lhs; rw [show qsr = 1 + (qsr - 1) by omega, Nat.add_mul, Nat.one_mul]
            rw [hsr, hmod0, Nat.add_zero, h1]
          have hjj : (j + 1) * r = j * r + r := by rw [Nat.add_mul, Nat.one_mul]
          have ha1 : (s + j) * r + N - 1 = (N + j * r + N - 1) + (qsr - 1) * N := by rw [Nat.add_mul, hsr_eq]; omega
          have ha2 : (s + j + 1) * r + N - 1 = (N + (j + 1) * r + N - 1) + (qsr - 1) * N := by
            rw [Nat.add_mul (s + j) 1 r, Nat.one_mul, Nat.add_mul s j r, hsr_eq, hjj]; omega
          rw [ha1, ha2, Nat.add_mul_div_right _ _ hN, Nat.add_mul_div_right _ _ hN]; simp only [Nat.add_lt_add_iff_right]
      · have haR : (if (s * r) % N = 0 then N else (s * r) % N) = rsr := by change (if rsr = 0 then N else rsr) = rsr; simp [hmod0]
        rw [haR]
        have hjj : (j + 1) * r = j * r + r := by rw [Nat.add_mul, Nat.one_mul]
        have ha1 : (s + j) * r + N - 1 = (rsr + j * r + N - 1) + qsr * N := by rw [Nat.add_mul, hsr]; omega
        have ha2 : (s + j + 1) * r + N - 1 = (rsr + (j + 1) * r + N - 1) + qsr * N := by
          rw [Nat.add_mul (s + j) 1 r, Nat.one_mul, Nat.add_mul s j r, hsr, hjj]; omega
        rw [ha1, ha2, Nat.add_mul_div_right _ _ hN, Nat.add_mul_div_right _ _ hN]; simp only [Nat.add_lt_add_iff_right]
  have hstep_ne : ∀ a, 1 ≤ a → a < N → phaseWindow N r L (a + 1) ≠ phaseWindow N r L a →
      ∃ m < L, (a + (m + 1) * r) % N = 0 := by
    intro a ha1 haN hne
    have hnot : ¬ ∀ m < L, decide ((a + (m + 1) * r) % N = 0) = false := by
      intro hall; apply hne; apply List.ext_getElem (by simp [phaseWindow])
      intro j hj1 _; have hjL : j < L := by simp [phaseWindow] at hj1; exact hj1
      simp only [phaseWindow, List.getElem_map, List.getElem_range]
      have hnz1 : (a + j * r) % N ≠ 0 := by
        cases j with
        | zero => simp [Nat.mod_eq_of_lt haN]; omega
        | succ j' =>
          have h := hall j' (by omega)
          intro h0; rw [decide_eq_true h0] at h; exact Bool.noConfusion h
      have hnz2 : (a + (j + 1) * r) % N ≠ 0 := by
        have h := hall j hjL; intro h0; rw [decide_eq_true h0] at h; exact Bool.noConfusion h
      have hs1 := ceil_succ_nat (a + j * r) N hN; have hs2 := ceil_succ_nat (a + (j + 1) * r) N hN
      simp only [hnz1, hnz2, ↓reduceIte, Nat.add_zero] at hs1 hs2
      rw [show a + 1 + j * r + N - 1 = a + j * r + 1 + N - 1 by omega,
          show a + 1 + (j + 1) * r + N - 1 = a + (j + 1) * r + 1 + N - 1 by omega, hs1, hs2]
    obtain ⟨m, hmL, hmt⟩ := exists_of_not_forall_range (fun m => decide ((a + (m + 1) * r) % N = 0)) L hnot
    exact ⟨m, hmL, of_decide_eq_true hmt⟩
  let targets : List Nat := 1 :: (List.range L).map fun m =>
    if ((m + 1) * r) % N = 0 then 1 else N - ((m + 1) * r) % N + 1
  let ws : List (List Bool) := targets.map (phaseWindow N r L)
  have ha_mem : ∀ a, 1 ≤ a → a ≤ N → phaseWindow N r L a ∈ ws := by
    intro a ha1 haN; induction a with
    | zero => omega
    | succ a ih =>
      by_cases ha0 : a = 0
      · subst ha0; exact List.mem_map.mpr ⟨1, List.mem_cons_self _ _, rfl⟩
      · by_cases heq : phaseWindow N r L (a + 1) = phaseWindow N r L a
        · rw [heq]; exact ih (by omega) (by omega)
        · obtain ⟨m, hmL, hm0⟩ := hstep_ne a (by omega) (by omega) heq
          have hmod_nz : ((m + 1) * r) % N ≠ 0 := by
            intro hz; have hadd := Nat.add_mod a ((m + 1) * r) N
            rw [hm0, hz, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : a < N)] at hadd; omega
          have ha_eq : a = N - ((m + 1) * r) % N := by
            have h1 : (a + ((m + 1) * r) % N) % N = 0 := by
              have hadd := Nat.add_mod a ((m + 1) * r) N
              rw [hm0, Nat.mod_eq_of_lt (by omega : a < N)] at hadd; exact hadd.symm
            have hlt_m := Nat.mod_lt ((m + 1) * r) hN
            by_cases hsum : a + ((m + 1) * r) % N < N
            · rw [Nat.mod_eq_of_lt hsum] at h1; omega
            · have h2 : a + ((m + 1) * r) % N = (a + ((m + 1) * r) % N - N) + 1 * N := by omega
              rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
          exact List.mem_map.mpr ⟨a + 1, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨m, List.mem_range.mpr hmL, by simp [hmod_nz, ha_eq]⟩), rfl⟩
  refine ⟨ws, by simp [ws, targets], fun s => ?_⟩
  rw [hcw s]
  by_cases h0 : (s * r) % N = 0
  · simp only [h0, ↓reduceIte]; exact ha_mem N hN (Nat.le_refl N)
  · simp only [h0, ↓reduceIte]; exact ha_mem ((s * r) % N) (Nat.pos_of_ne_zero h0) (Nat.le_of_lt (Nat.mod_lt _ hN))

/-! ### 5.1 `L^0` Cyclic Hamming Ball (`InHammingBall`) -/

def InHammingBall (h N r : Nat) (W : List Bool) : Prop :=
  W.length = N ∧ ones W = r ∧ ∃ s : Nat, s < N ∧ hammingDist W (rotL s (dStar N r)) ≤ h

theorem InHammingBall.mono {h1 h2 N r : Nat} {W : List Bool} (hle : h1 ≤ h2)
    (hnb : InHammingBall h1 N r W) : InHammingBall h2 N r W :=
  ⟨hnb.1, hnb.2.1, let ⟨s, hs, hd⟩ := hnb.2.2; ⟨s, hs, Nat.le_trans hd hle⟩⟩

private def diffTF : List Bool → List Bool → Nat
  | [], _ => 0 | _, [] => 0
  | x :: xs, y :: ys => (if x && !y then 1 else 0) + diffTF xs ys

private def diffFT : List Bool → List Bool → Nat
  | [], _ => 0 | _, [] => 0
  | x :: xs, y :: ys => (if !x && y then 1 else 0) + diffFT xs ys

private theorem diff_relations (u v : List Bool) (hl : u.length = v.length) :
    hammingDist u v = diffTF u v + diffFT u v ∧
    ones u + diffFT u v = ones v + diffTF u v ∧ ones v ≤ ones u + diffFT u v := by
  induction u generalizing v with
  | nil => rw [List.length_eq_zero.mp hl.symm]; simp [hammingDist, diffTF, diffFT, ones]
  | cons x xs ih =>
    cases v with
    | nil => simp at hl
    | cons y ys =>
      obtain ⟨h1, h2, h3⟩ := ih ys (by simp at hl; exact hl)
      cases x <;> cases y <;> simp [hammingDist, diffTF, diffFT, ones] at h1 h2 h3 ⊢ <;> omega

private theorem diffFT_take_le (u v : List Bool) (i : Nat) : diffFT (u.take i) (v.take i) ≤ diffFT u v := by
  induction u generalizing v i with
  | nil => simp [diffFT]
  | cons x xs ih =>
    cases v with
    | nil => cases i <;> simp [diffFT]
    | cons y ys => cases i with | zero => simp [diffFT] | succ i => simp only [List.take_succ_cons, diffFT]; have := ih ys i; omega

private theorem diffFT_rotL (s : Nat) (u v : List Bool) (hl : u.length = v.length) :
    diffFT (rotL s u) (rotL s v) = diffFT u v := by
  have happ : ∀ a1 a2 b1 b2 : List Bool, a1.length = b1.length →
      diffFT (a1 ++ a2) (b1 ++ b2) = diffFT a1 b1 + diffFT a2 b2 := by
    intro a1 a2 b1 b2 hl1; induction a1 generalizing b1 with
    | nil => rw [List.length_eq_zero.mp hl1.symm]; simp [diffFT]
    | cons x xs ih => cases b1 with | nil => simp at hl1 | cons y ys =>
        change (if !x && y then 1 else 0) + diffFT (xs ++ a2) (ys ++ b2) = (if !x && y then 1 else 0) + diffFT xs ys + diffFT a2 b2
        rw [ih ys (by simp at hl1; exact hl1), Nat.add_assoc]
  by_cases h0 : u.length = 0
  · rw [List.length_eq_zero.mp h0, List.length_eq_zero.mp (by omega : v.length = 0)]; simp [rotL, diffFT]
  · rw [rotL_eq_drop_append_take s u (by omega), rotL_eq_drop_append_take s v (by omega), ← hl,
        happ _ _ _ _ (by simp [List.length_drop, hl]), Nat.add_comm,
        ← happ _ _ _ _ (by simp [List.length_take, hl]), List.take_append_drop, List.take_append_drop]

theorem hammingDist_even_of_same_ones (u v : List Bool) (hl : u.length = v.length) (ho : ones u = ones v) :
    hammingDist u v % 2 = 0 := by
  obtain ⟨h1, h2, _⟩ := diff_relations u v hl; rw [ho] at h2; omega

theorem deficitMinus_inHammingBall_le (h N r : Nat) (W : List Bool)
    (hnb : InHammingBall h N r W) : deficitMinus W ≤ 1 + h / 2 := by
  obtain ⟨hW_len, hW_ones, s, hsN, hdist⟩ := hnb
  have hN : 1 ≤ N := by omega
  let v := rotL s (dStar N r)
  have hv_len : v.length = N := by dsimp [v]; rw [rotL_length, dStar_length]
  have hrN : r ≤ N := by rw [← hW_ones, ← hW_len]; exact ones_le_length W
  have hv_ones : ones v = r := by dsimp [v]; rw [ones_rotL, dStar_ones N r hN hrN]
  obtain ⟨h1, h2, _⟩ := diff_relations W v (by omega)
  change hammingDist W v ≤ h at hdist
  have hft_le : diffFT W v ≤ h / 2 := by rw [hW_ones, hv_ones] at h2; omega
  apply deficitMinus_le_of_spec W (by rw [hW_len]; exact hN) (1 + h / 2)
  intro t ht i hi; rw [hW_len] at ht hi; rw [hW_len, hW_ones]
  have hvt : i * r ≤ N * (ones ((rotL t v).take i) + 1) := by
    have hsp := deficitMinus_spec (dStar N r) (by rw [dStar_length]; exact hN) ((s + t) % N)
      (by rw [dStar_length]; exact Nat.mod_lt _ hN) i (by rw [dStar_length]; exact hi)
    have hd1 := deficitMinus_dStar_le_one N r hN hrN
    rw [dStar_length, dStar_ones N r hN hrN] at hsp
    have hreq : rotL ((s + t) % N) (dStar N r) = rotL t v := by
      dsimp [v]; rw [rotL_add, ← rotL_mod (s + t) (dStar N r), dStar_length]
    rw [hreq] at hsp; exact Nat.le_trans hsp (Nat.mul_le_mul_left N (by omega))
  have htake_len : ((rotL t W).take i).length = ((rotL t v).take i).length := by simp [List.length_take, rotL_length, hW_len, hv_len]
  have hdt := (diff_relations ((rotL t W).take i) ((rotL t v).take i) htake_len).2.2
  have hft_t : diffFT ((rotL t W).take i) ((rotL t v).take i) ≤ h / 2 :=
    Nat.le_trans (diffFT_take_le _ _ i) (by rw [diffFT_rotL t W v (by omega)]; exact hft_le)
  exact Nat.le_trans hvt (Nat.mul_le_mul_left N (by omega))

private def diffIndicesAux : Nat → List Bool → List Bool → List Nat
  | _, [], _ => [] | _, _, [] => []
  | idx, x :: xs, y :: ys => if x != y then idx :: diffIndicesAux (idx + 1) xs ys else diffIndicesAux (idx + 1) xs ys

private theorem diffIndicesAux_spec (off : Nat) (u v : List Bool) (hl : u.length = v.length) :
    (diffIndicesAux off u v).length = hammingDist u v ∧
    ∀ p, p ∈ diffIndicesAux off u v ↔ ∃ i < u.length, p = off + i ∧ u[i]? ≠ v[i]? := by
  induction u generalizing off v with
  | nil => rw [List.length_eq_zero.mp hl.symm]; simp [diffIndicesAux, hammingDist]
  | cons x xs ih =>
    cases v with | nil => simp at hl | cons y ys =>
      obtain ⟨ih_len, ih_mem⟩ := ih (off + 1) ys (by simp at hl; exact hl)
      simp only [diffIndicesAux, hammingDist]
      by_cases hxy : x != y
      · have hbeq : (x == y) = false := by cases x <;> cases y <;> simp_all
        simp only [hxy, hbeq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        refine ⟨by omega, fun p => ?_⟩
        rw [List.mem_cons, ih_mem p]; constructor
        · rintro (rfl | ⟨i, hi, hp, hne⟩)
          · exact ⟨0, by simp, by omega, fun h => by cases x <;> cases y <;> simp_all⟩
          · exact ⟨i + 1, by simp; omega, by omega, by simpa using hne⟩
        · rintro ⟨i, hi, hp, hne⟩
          cases i with | zero => left; omega | succ i' => right; exact ⟨i', by simp at hi; omega, by omega, by simpa using hne⟩
      · have heq : x = y := by cases x <;> cases y <;> simp_all
        have hbeq : (x == y) = true := by subst heq; cases x <;> rfl
        simp only [hxy, hbeq, Bool.false_eq_true, ↓reduceIte]
        refine ⟨by omega, fun p => ?_⟩; rw [ih_mem p]; constructor
        · rintro ⟨i, hi, hp, hne⟩; exact ⟨i + 1, by simp; omega, by omega, by simpa using hne⟩
        · rintro ⟨i, hi, hp, hne⟩; cases i with | zero => simp [heq] at hne | succ i' => exact ⟨i', by simp at hi; omega, by omega, by simpa using hne⟩

/-- Cyclic factor complexity bound on `InHammingBall`: `cycComplexity W L ≤ (h + 1) * L + 1` (constructive). -/
theorem cycComplexity_inHammingBall_le (h N r L : Nat) (W : List Bool)
    (hL : 1 ≤ L) (hLN : L ≤ N) (hr : 1 ≤ r) (hrN : r < N)
    (hnb : InHammingBall h N r W) : cycComplexity W L ≤ (h + 1) * L + 1 := by
  obtain ⟨hW_len, _, s, hsN, hdist⟩ := hnb
  have hN : 1 ≤ N := by omega
  let v := rotL s (dStar N r)
  have hv_len : v.length = N := by dsimp [v]; rw [rotL_length, dStar_length]
  obtain ⟨ws, hws_len, hws_cov⟩ := christoffel_factor_complexity_le_succ N r L hr hrN hL hLN
  let badPos := diffIndicesAux 0 W v
  have hbp_len : badPos.length ≤ h := by dsimp [badPos]; rw [(diffIndicesAux_spec 0 W v (by omega)).1]; exact hdist
  let fBad : Nat → List Nat := fun p => (List.range L).map fun j => (p + N - j) % N
  let badTs : List Nat := badPos.flatMap fBad
  have hflat : ∀ xs : List Nat, (xs.flatMap fBad).length = xs.length * L := by
    intro xs; induction xs with | nil => simp | cons a rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
      have hfl : (fBad a).length = L := by simp [fBad]
      rw [hfl, Nat.succ_mul, Nat.add_comm]
  let allWs := ws ++ badTs.map (cyclicWindow W L)
  have hall_len : allWs.length ≤ (h + 1) * L + 1 := by
    dsimp [allWs, badTs]; rw [List.length_append, List.length_map, hflat, Nat.add_mul, Nat.one_mul]
    have := Nat.mul_le_mul_right L hbp_len; omega
  have hcov : ∀ t < N, cyclicWindow W L t ∈ allWs := by
    intro t ht
    by_cases hwin : cyclicWindow W L t = cyclicWindow v L t
    · apply List.mem_append_left; rw [hwin]
      dsimp [v]; change (rotL t (rotL s (dStar N r))).take L ∈ ws
      rw [rotL_add]; exact hws_cov (s + t)
    · apply List.mem_append_right; apply List.mem_map.mpr; refine ⟨t, ?_, rfl⟩
      have hnot_all : ¬ ∀ j < L, decide (W[(t + j) % N]? ≠ v[(t + j) % N]?) = false := by
        intro hall; apply hwin
        apply List.ext_getElem (by simp [cyclicWindow, List.length_take, rotL_length, hW_len, hv_len, Nat.min_eq_left hLN])
        intro j hj1 _; have hjL : j < L := by simp [cyclicWindow, List.length_take, rotL_length, hW_len, Nat.min_eq_left hLN] at hj1; exact hj1
        simp only [cyclicWindow, List.getElem_take]
        rw [rotL_getElem t W j (by rw [rotL_length, hW_len]; omega), rotL_getElem t v j (by rw [rotL_length, hv_len]; omega)]
        simp only [hW_len, hv_len]
        have hjf := hall j hjL
        have h1 := List.getElem?_eq_getElem (by rw [hW_len]; exact Nat.mod_lt _ hN : (t + j) % N < W.length)
        have h2 := List.getElem?_eq_getElem (by rw [hv_len]; exact Nat.mod_lt _ hN : (t + j) % N < v.length)
        by_cases hne : W[(t + j) % N]? ≠ v[(t + j) % N]?
        · rw [decide_eq_true hne] at hjf; exact False.elim (Bool.noConfusion hjf)
        · have heq : W[(t + j) % N]? = v[(t + j) % N]? := by
            cases hW1 : W[(t + j) % N]? <;> cases hv1 : v[(t + j) % N]? <;> simp_all
          rw [h1, h2] at heq; exact Option.some.inj heq
      obtain ⟨j, hjL, hjt⟩ := exists_of_not_forall_range (fun j => decide (W[(t + j) % N]? ≠ v[(t + j) % N]?)) L hnot_all
      have hdiff : W[(t + j) % N]? ≠ v[(t + j) % N]? := of_decide_eq_true hjt
      let p := (t + j) % N
      have hp_mem : p ∈ badPos := by
        dsimp [badPos]; rw [(diffIndicesAux_spec 0 W v (by omega)).2 p]
        exact ⟨p, by rw [hW_len]; exact Nat.mod_lt _ hN, by omega, hdiff⟩
      refine List.mem_flatMap.mpr ⟨p, hp_mem, List.mem_map.mpr ⟨j, List.mem_range.mpr hjL, ?_⟩⟩
      dsimp [fBad, p]
      by_cases htj : t + j < N
      · rw [Nat.mod_eq_of_lt htj, show t + j + N - j = t + 1 * N by omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
      · have htj2 : t + j < 2 * N := by omega
        have hmod : (t + j) % N = t + j - N := by
          have : t + j = (t + j - N) + 1 * N := by omega
          conv => lhs; rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod, show t + j - N + N - j = t by omega, Nat.mod_eq_of_lt ht]
  have hinv := dedupWords_invariants (cyclicWindows W L)
  exact Nat.le_trans (nodup_length_le_of_subset _ allWs hinv.1 fun z hz => by
    rcases List.mem_map.mp ((hinv.2 z).mp hz) with ⟨t, ht, rfl⟩
    exact hcov t (hW_len ▸ List.mem_range.mp ht)) hall_len

theorem dStar_repeatWord (q p r' : Nat) (hq : 1 ≤ q) (hr' : 1 ≤ r') (hrp : r' ≤ p) :
    dStar (q * p) (q * r') = repeatWord q (dStar p r') := by
  have hp : 1 ≤ p := by omega
  have hmul_div : ∀ x y : Nat, 1 ≤ x → 1 ≤ y → (q * x - 1) / (q * y) = (x - 1) / y := by
    intro x y hx hy
    let k := (x - 1) / y; let rem := (x - 1) % y
    have hdiv : x - 1 = k * y + rem := by have := Nat.div_add_mod (x - 1) y; rw [Nat.mul_comm] at this; exact this.symm
    have hrem : rem < y := Nat.mod_lt (x - 1) hy
    have hqx : q * x - 1 = (q * rem + (q - 1)) + k * (q * y) := by
      have hx1 : x = (x - 1) + 1 := by omega
      have h1 : q * (k * y + rem + 1) = k * (q * y) + q * rem + q := by rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; ac_rfl
      rw [hx1, hdiv, h1]; omega
    have hrem_lt : q * rem + (q - 1) < q * y := by
      have h1 : q * rem ≤ q * (y - 1) := Nat.mul_le_mul_left q (by omega)
      have h2 : q * y = q * (y - 1) + q := by
        calc q * y = q * ((y - 1) + 1) := by rw [Nat.sub_add_cancel hy]
          _ = q * (y - 1) + q := by rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [hqx, Nat.add_mul_div_right _ _ (Nat.mul_pos hq hy), Nat.div_eq_of_lt hrem_lt, Nat.zero_add]
  apply List.ext_getElem (by rw [dStar_length, repeatWord_length, dStar_length])
  intro j hj1 hj2
  rw [repeatWord_getElem q (dStar p r') j hj2]
  simp only [dStar, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
  let a := j / p; let b := j % p
  have hj_eq : j = a * p + b := by have := Nat.div_add_mod j p; rw [Nat.mul_comm] at this; exact this.symm
  have hstep : ∀ c : Nat, ((a * p + c) * (q * r') + q * p - 1) / (q * p) = a * r' + (c * r' + p - 1) / p := by
    intro c
    have hnum : (a * p + c) * (q * r') + q * p - 1 = q * (a * p * r' + c * r' + p) - 1 := by
      have : (a * p + c) * (q * r') = q * (a * p * r' + c * r') := by rw [Nat.add_mul, Nat.mul_add]; ac_rfl
      rw [this, ← Nat.mul_add]
    have hmul_c : a * p * r' = (a * r') * p := by ac_rfl
    have hsplit : a * p * r' + c * r' + p - 1 = (c * r' + p - 1) + (a * r') * p := by omega
    rw [hnum, hmul_div _ _ (by omega) hp, hsplit, Nat.add_mul_div_right _ _ hp, Nat.add_comm]
  have h1 := hstep b; have h2 := hstep (b + 1)
  rw [← hj_eq] at h1; rw [show a * p + (b + 1) = j + 1 by omega] at h2; rw [h1, h2]
  simp only [Nat.add_lt_add_iff_left]

theorem hammingDist_repeatWord_same (q : Nat) (u v : List Bool) (hl : u.length = v.length) :
    hammingDist (repeatWord q u) (repeatWord q v) = q * hammingDist u v := by
  have happ : ∀ a1 a2 b1 b2 : List Bool, a1.length = b1.length →
      hammingDist (a1 ++ a2) (b1 ++ b2) = hammingDist a1 b1 + hammingDist a2 b2 := by
    intro a1 a2 b1 b2 hl1; induction a1 generalizing b1 with
    | nil => rw [List.length_eq_zero.mp hl1.symm]; simp [hammingDist]
    | cons x xs ih => cases b1 with | nil => simp at hl1 | cons y ys =>
        change (if x == y then 0 else 1) + hammingDist (xs ++ a2) (ys ++ b2) = (if x == y then 0 else 1) + hammingDist xs ys + hammingDist a2 b2
        rw [ih ys (by simp at hl1; exact hl1), Nat.add_assoc]
  induction q with
  | zero => simp [repeatWord, hammingDist]
  | succ q ih => simp only [repeatWord]; rw [happ _ _ _ _ hl, ih, Nat.succ_mul, Nat.add_comm]

/-- Scaled minimal-period reduction for `InHammingBall`. -/
theorem hammingBall_minimal_period_reduction_scaled (h q p r' : Nat) (W0 : List Bool)
    (hq : 1 ≤ q) (hp : 1 ≤ p) (hr' : 1 ≤ r') (hr'p : r' < p)
    (hW0_len : W0.length = p) (hW0_ones : ones W0 = r')
    (hnb : InHammingBall h (q * p) (q * r') (repeatWord q W0)) :
    ∃ hp_rad : Nat, q * hp_rad ≤ h ∧ InHammingBall hp_rad p r' W0 := by
  obtain ⟨_, _, s, _, hdist⟩ := hnb
  rw [dStar_repeatWord q p r' hq hr' (by omega), rotL_repeatWord s q (dStar p r')] at hdist
  rw [← rotL_mod s (dStar p r'), dStar_length] at hdist
  rw [hammingDist_repeatWord_same q W0 (rotL (s % p) (dStar p r')) (by rw [rotL_length, dStar_length, hW0_len])] at hdist
  exact ⟨hammingDist W0 (rotL (s % p) (dStar p r')), hdist, ⟨hW0_len, hW0_ones, s % p, Nat.mod_lt s hp, Nat.le_refl _⟩⟩

/-! ### 5.2 `L^1` Cyclic Adjacent-Swap Ball (`CyclicAdjSwap`, `InSwapNeighborhood`) -/

inductive CyclicAdjSwap : List Bool → List Bool → Prop where
  | interior_10 (d1 d2 : List Bool) : CyclicAdjSwap (d1 ++ [true, false] ++ d2) (d1 ++ [false, true] ++ d2)
  | interior_01 (d1 d2 : List Bool) : CyclicAdjSwap (d1 ++ [false, true] ++ d2) (d1 ++ [true, false] ++ d2)
  | wrap_10 (w : List Bool) : CyclicAdjSwap ([true] ++ w ++ [false]) ([false] ++ w ++ [true])
  | wrap_01 (w : List Bool) : CyclicAdjSwap ([false] ++ w ++ [true]) ([true] ++ w ++ [false])

theorem CyclicAdjSwap.length_eq {u v : List Bool} (h : CyclicAdjSwap u v) : u.length = v.length := by
  cases h <;> simp [List.length_append]

theorem CyclicAdjSwap.ones_eq {u v : List Bool} (h : CyclicAdjSwap u v) : ones u = ones v := by
  cases h <;> simp [ones_append, ones] <;> omega

theorem CyclicAdjSwap.symm {u v : List Bool} (h : CyclicAdjSwap u v) : CyclicAdjSwap v u := by
  cases h with
  | interior_10 d1 d2 => exact CyclicAdjSwap.interior_01 d1 d2
  | interior_01 d1 d2 => exact CyclicAdjSwap.interior_10 d1 d2
  | wrap_10 w => exact CyclicAdjSwap.wrap_01 w
  | wrap_01 w => exact CyclicAdjSwap.wrap_10 w

inductive CyclicSwapSteps : Nat → List Bool → List Bool → Prop where
  | refl (d : List Bool) : CyclicSwapSteps 0 d d
  | step {k : Nat} {u v w : List Bool} : CyclicAdjSwap u v → CyclicSwapSteps k v w → CyclicSwapSteps (k + 1) u w

theorem CyclicSwapSteps.length_eq {k : Nat} {u v : List Bool} (h : CyclicSwapSteps k u v) : u.length = v.length := by
  induction h with | refl => rfl | step h1 _ ih => exact h1.length_eq.trans ih

theorem CyclicSwapSteps.ones_eq {k : Nat} {u v : List Bool} (h : CyclicSwapSteps k u v) : ones u = ones v := by
  induction h with | refl => rfl | step h1 _ ih => exact h1.ones_eq.trans ih

def InSwapNeighborhood (k N r : Nat) (d : List Bool) : Prop :=
  ∃ s : Nat, s < N ∧ ∃ k' : Nat, k' ≤ k ∧ CyclicSwapSteps k' (rotL s (dStar N r)) d

theorem InSwapNeighborhood.length_eq {k N r : Nat} {d : List Bool} (h : InSwapNeighborhood k N r d) : d.length = N := by
  rcases h with ⟨_, _, _, _, hs⟩; rw [← hs.length_eq, rotL_length, dStar_length]

theorem InSwapNeighborhood.ones_eq {k N r : Nat} {d : List Bool} (hN : 1 ≤ N) (hr : r ≤ N)
    (h : InSwapNeighborhood k N r d) : ones d = r := by
  rcases h with ⟨_, _, _, _, hs⟩; rw [← hs.ones_eq, ones_rotL, dStar_ones N r hN hr]

theorem InSwapNeighborhood.mono {k1 k2 N r : Nat} {d : List Bool} (hle : k1 ≤ k2)
    (h : InSwapNeighborhood k1 N r d) : InSwapNeighborhood k2 N r d := by
  rcases h with ⟨s, hs, k', hk', hst⟩; exact ⟨s, hs, k', Nat.le_trans hk' hle, hst⟩

/-- Each single `CyclicAdjSwap` differs only at two cyclically adjacent coordinates `pos` and `(pos + 1) % N`. -/
private theorem cyclicAdjSwap_diff_two_adj {u v : List Bool} (h : CyclicAdjSwap u v) :
    ∃ pos < u.length, 2 ≤ u.length ∧
      ∀ idx < u.length, idx ≠ pos → idx ≠ (pos + 1) % u.length → u[idx]? = v[idx]? := by
  have hget_int : ∀ (x y : Bool) (d1 d2 : List Bool) (idx : Nat),
      idx < (d1 ++ [x, y] ++ d2).length → idx ≠ d1.length → idx ≠ d1.length + 1 →
      (d1 ++ [x, y] ++ d2)[idx]? = (d1 ++ [y, x] ++ d2)[idx]? := by
    intro x y d1 d2 idx hidx hne0 hne1
    have h1 := List.getElem?_eq_getElem hidx
    have h2 := List.getElem?_eq_getElem (by simp only [List.length_append, List.length_cons, List.length_nil] at hidx ⊢; omega : idx < (d1 ++ [y, x] ++ d2).length)
    rw [h1, h2]; congr 1
    by_cases hlt : idx < d1.length
    · rw [List.getElem_append_left (by simp [List.length_append]; omega), List.getElem_append_left hlt,
          List.getElem_append_left (by simp [List.length_append]; omega), List.getElem_append_left hlt]
    · rw [List.getElem_append_right (by simp [List.length_append]; omega),
          List.getElem_append_right (by simp [List.length_append]; omega)]
      congr 1; simp [List.length_append]
  have hget_wrap : ∀ (x y : Bool) (w : List Bool) (idx : Nat),
      idx < ([x] ++ w ++ [y]).length → idx ≠ w.length + 1 → idx ≠ 0 →
      ([x] ++ w ++ [y])[idx]? = ([y] ++ w ++ [x])[idx]? := by
    intro x y w idx hidx hne1 hne0
    have h1 := List.getElem?_eq_getElem hidx
    have h2 := List.getElem?_eq_getElem (by simp only [List.length_append, List.length_cons, List.length_nil] at hidx ⊢; omega : idx < ([y] ++ w ++ [x]).length)
    rw [h1, h2]; congr 1
    rw [List.getElem_append_left (by simp [List.length_append] at hidx ⊢; omega),
        List.getElem_append_right (by simp; omega),
        List.getElem_append_left (by simp [List.length_append] at hidx ⊢; omega),
        List.getElem_append_right (by simp; omega)]
    congr 1
  cases h with
  | interior_10 d1 d2 =>
    refine ⟨d1.length, by simp [List.length_append], by simp [List.length_append]; omega, fun idx hidx h0 h1 => ?_⟩
    rw [Nat.mod_eq_of_lt (by simp [List.length_append])] at h1
    exact hget_int true false d1 d2 idx hidx h0 h1
  | interior_01 d1 d2 =>
    refine ⟨d1.length, by simp [List.length_append], by simp [List.length_append]; omega, fun idx hidx h0 h1 => ?_⟩
    rw [Nat.mod_eq_of_lt (by simp [List.length_append])] at h1
    exact hget_int false true d1 d2 idx hidx h0 h1
  | wrap_10 w =>
    refine ⟨w.length + 1, by simp [List.length_append], by simp [List.length_append], fun idx hidx h0 h1 => ?_⟩
    have hmod0 : (w.length + 1 + 1) % ([true] ++ w ++ [false]).length = 0 := by
      rw [show ([true] ++ w ++ [false]).length = w.length + 2 by simp [List.length_append], Nat.mod_self]
    rw [hmod0] at h1
    exact hget_wrap true false w idx hidx h0 h1
  | wrap_01 w =>
    refine ⟨w.length + 1, by simp [List.length_append], by simp [List.length_append], fun idx hidx h0 h1 => ?_⟩
    have hmod0 : (w.length + 1 + 1) % ([false] ++ w ++ [true]).length = 0 := by
      rw [show ([false] ++ w ++ [true]).length = w.length + 2 by simp [List.length_append], Nat.mod_self]
    rw [hmod0] at h1
    exact hget_wrap false true w idx hidx h0 h1

/-- **Swap-Ball Cyclic Factor Complexity (`≤ (k + 1) * (L + 1)`)** (100% constructive, 35 lines!). -/
theorem cycComplexity_inSwapNeighborhood_le (k N r L : Nat) (d : List Bool)
    (hr : 1 ≤ r) (hrN : r < N) (hnb : InSwapNeighborhood k N r d)
    (hL : 1 ≤ L) (hLN : L ≤ N) :
    cycComplexity d L ≤ (k + 1) * (L + 1) := by
  have hN : 1 ≤ N := by omega
  rcases hnb with ⟨s, _, k', hk', hsteps⟩
  have hcov_step : ∀ {m : Nat} {u v : List Bool}, CyclicSwapSteps m u v → u.length = N →
      ∀ ws_u : List (List Bool), (∀ t < N, cyclicWindow u L t ∈ ws_u) →
      ∃ ws_v : List (List Bool), ws_v.length ≤ ws_u.length + m * (L + 1) ∧
        ∀ t < N, cyclicWindow v L t ∈ ws_v := by
    intro m u v hst; induction hst with
    | refl u => intro _ ws_u hcov; exact ⟨ws_u, by omega, hcov⟩
    | @step m0 a b c hab hbc ih =>
      intro ha_len ws_a hcov_a
      obtain ⟨pos, hpos, _, hdiff⟩ := cyclicAdjSwap_diff_two_adj hab
      rw [ha_len] at hpos hdiff
      have hb_len : b.length = N := by rw [← hab.length_eq, ha_len]
      let newWs : List (List Bool) := ((List.range (L + 1)).map fun j => (pos + 1 + N - j) % N).map (cyclicWindow b L)
      have hnew_len : newWs.length = L + 1 := by simp [newWs]
      have hcov_b : ∀ t < N, cyclicWindow b L t ∈ ws_a ++ newWs := by
        intro t ht
        by_cases hwin : cyclicWindow b L t = cyclicWindow a L t
        · exact List.mem_append_left _ (hwin ▸ hcov_a t ht)
        · apply List.mem_append_right; apply List.mem_map.mpr; refine ⟨t, ?_, rfl⟩
          have hnot_all : ¬ ∀ j < L, decide ((t + j) % N = pos ∨ (t + j) % N = (pos + 1) % N) = false := by
            intro hall; apply hwin
            apply List.ext_getElem (by simp [cyclicWindow, List.length_take, rotL_length, ha_len, hb_len, Nat.min_eq_left hLN])
            intro j hj1 _; have hjL : j < L := by simp [cyclicWindow, List.length_take, rotL_length, hb_len, Nat.min_eq_left hLN] at hj1; exact hj1
            simp only [cyclicWindow, List.getElem_take]
            rw [rotL_getElem t b j (by rw [rotL_length, hb_len]; omega), rotL_getElem t a j (by rw [rotL_length, ha_len]; omega)]
            simp only [ha_len, hb_len]
            have hjf := hall j hjL
            have hne_or : ¬ ((t + j) % N = pos ∨ (t + j) % N = (pos + 1) % N) := fun ho => by
              rw [decide_eq_true ho] at hjf; exact Bool.noConfusion hjf
            have heq := hdiff ((t + j) % N) (Nat.mod_lt _ hN) (fun h => hne_or (Or.inl h)) (fun h => hne_or (Or.inr h))
            rw [List.getElem?_eq_getElem (by rw [ha_len]; exact Nat.mod_lt _ hN),
                List.getElem?_eq_getElem (by rw [hb_len]; exact Nat.mod_lt _ hN)] at heq
            exact (Option.some.inj heq).symm
          obtain ⟨j, hjL, hjt⟩ := exists_of_not_forall_range (fun j => decide ((t + j) % N = pos ∨ (t + j) % N = (pos + 1) % N)) L hnot_all
          have hhit : ∃ m ≤ L, (t + m) % N = (pos + 1) % N := by
            rcases of_decide_eq_true hjt with hp0 | hp1
            · refine ⟨j + 1, by omega, ?_⟩
              rw [show t + (j + 1) = (t + j) + 1 by omega, Nat.add_mod (t + j) 1 N, hp0, Nat.add_mod pos 1 N, Nat.mod_eq_of_lt hpos]
            · exact ⟨j, by omega, hp1⟩
          obtain ⟨m1, hm1L, hm1_eq⟩ := hhit
          refine List.mem_map.mpr ⟨m1, List.mem_range.mpr (by omega), ?_⟩
          have hm1N : m1 ≤ N := by omega
          calc (pos + 1 + N - m1) % N
              = (pos + 1 + (N - m1)) % N := by rw [show pos + 1 + N - m1 = pos + 1 + (N - m1) by omega]
            _ = ((pos + 1) % N + (N - m1) % N) % N := Nat.add_mod _ _ _
            _ = ((t + m1) % N + (N - m1) % N) % N := by rw [hm1_eq]
            _ = (t + m1 + (N - m1)) % N := (Nat.add_mod (t + m1) (N - m1) N).symm
            _ = (t + N) % N := by rw [Nat.add_assoc, Nat.add_sub_of_le hm1N]
            _ = t % N := Nat.add_mod_right t N
            _ = t := Nat.mod_eq_of_lt ht
      obtain ⟨ws_c, hlen_c, hcov_c⟩ := ih hb_len (ws_a ++ newWs) hcov_b
      refine ⟨ws_c, ?_, hcov_c⟩
      rw [List.length_append, hnew_len] at hlen_c
      have hsm : (m0 + 1) * (L + 1) = m0 * (L + 1) + (L + 1) := Nat.succ_mul m0 (L + 1)
      omega
  obtain ⟨ws0, hws0_len, hws0_cov⟩ := christoffel_factor_complexity_le_succ N r L hr hrN hL hLN
  have hcov0 : ∀ t < N, cyclicWindow (rotL s (dStar N r)) L t ∈ ws0 := fun t _ => by
    change (rotL t (rotL s (dStar N r))).take L ∈ ws0; rw [rotL_add]; exact hws0_cov (s + t)
  obtain ⟨ws_d, hws_d_len, hws_d_cov⟩ := hcov_step hsteps (by rw [rotL_length, dStar_length]) ws0 hcov0
  have hd_len : d.length = N := by rw [← hsteps.length_eq, rotL_length, dStar_length]
  have hinv := dedupWords_invariants (cyclicWindows d L)
  have hle_d := nodup_length_le_of_subset _ ws_d hinv.1 fun z hz => by
    rcases List.mem_map.mp ((hinv.2 z).mp hz) with ⟨t, ht, rfl⟩
    exact hws_d_cov t (hd_len ▸ List.mem_range.mp ht)
  have hk_mul : (k' + 1) * (L + 1) ≤ (k + 1) * (L + 1) := Nat.mul_le_mul_right _ (by omega)
  unfold cycComplexity; rw [Nat.add_mul, Nat.one_mul] at hk_mul; omega

/-! ### 5.3 Periodic Flow & `InSwapNeighborhood k → deltaCyc ≤ k` + S4 Square-Root Bound -/

private def boolInt (b : Bool) : Int := if b then 1 else 0

private def sumAbsNat : Nat → (Nat → Int) → Nat
  | 0, _ => 0
  | n + 1, f => sumAbsNat n f + Int.natAbs (f n)

private theorem sumAbsNat_add_le (n : Nat) (f g : Nat → Int) :
    sumAbsNat n (fun t => f t + g t) ≤ sumAbsNat n f + sumAbsNat n g := by
  induction n with
  | zero => simp [sumAbsNat]
  | succ n ih =>
    simp only [sumAbsNat]
    have habs : Int.natAbs (f n + g n) ≤ Int.natAbs (f n) + Int.natAbs (g n) := by omega
    omega

private theorem sumAbsNat_neg (n : Nat) (f : Nat → Int) : sumAbsNat n (fun t => - f t) = sumAbsNat n f := by
  induction n with | zero => rfl | succ n ih => simp [sumAbsNat, ih, Int.natAbs_neg]

private theorem sumAbsNat_rot_eq (p off : Nat) (f : Nat → Int) (hper : ∀ e, f (e + p) = f e) (hp : 1 ≤ p) :
    sumAbsNat p (fun t => f (off + t)) = sumAbsNat p f := by
  have hper_mod : ∀ e, f (e % p) = f e := by
    intro e
    have hmul : ∀ q x, f (q * p + x) = f x := by
      intro q; induction q with | zero => intro x; simp | succ q ih =>
        intro x; rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm p x, ← Nat.add_assoc, hper, ih]
    have heq : (e / p) * p + e % p = e := by have := Nat.div_add_mod e p; rw [Nat.mul_comm] at this; exact this
    conv => rhs; rw [← heq, hmul]
  let o := off % p; have ho : o < p := Nat.mod_lt off hp
  have hsplit : ∀ (g : Nat → Int) a b, sumAbsNat (a + b) g = sumAbsNat a g + sumAbsNat b (fun t => g (a + t)) := by
    intro g a b; induction b with | zero => simp [sumAbsNat] | succ b ih =>
      change sumAbsNat (a + b) g + Int.natAbs (g (a + b)) = sumAbsNat a g + (sumAbsNat b (fun t => g (a + t)) + Int.natAbs (g (a + b)))
      rw [ih, Nat.add_assoc]
  have hcongr : ∀ m (g1 g2 : Nat → Int), (∀ t < m, g1 t = g2 t) → sumAbsNat m g1 = sumAbsNat m g2 := by
    intro m g1 g2 hg; induction m with | zero => rfl | succ m ih => simp only [sumAbsNat, ih (fun t ht => hg t (by omega)), hg m (Nat.lt_succ_self m)]
  have hp1 : sumAbsNat p f = sumAbsNat o f + sumAbsNat (p - o) (fun t => f (o + t)) := by
    conv => lhs; rw [show p = o + (p - o) by omega, hsplit]
  have hshift : sumAbsNat o f = sumAbsNat o (fun t => f (p + t)) :=
    hcongr o f _ fun t _ => by rw [Nat.add_comm p t, hper t]
  have hrhs : sumAbsNat p (fun t => f (off + t)) = sumAbsNat (p - o) (fun t => f (o + t)) + sumAbsNat o (fun t => f (p + t)) := by
    have h1 : sumAbsNat p (fun t => f (off + t)) = sumAbsNat p (fun t => f (o + t)) :=
      hcongr p _ _ fun t _ => by rw [← hper_mod (off + t), ← hper_mod (o + t), Nat.add_mod off t p, Nat.add_mod o t p, show o % p = off % p from Nat.mod_mod off p]
    rw [h1]; conv => lhs; rw [show p = (p - o) + o by omega, hsplit]
    congr 1; exact hcongr o _ _ fun t _ => by congr 1; omega
  rw [hrhs, ← hshift, hp1, Nat.add_comm]

private theorem exists_median_shift_le (p : Nat) (hp : 1 ≤ p) (phi : Nat → Int) :
    ∃ j0 < p, sumAbsNat p (fun t => phi t - phi j0) ≤ sumAbsNat p phi := by
  let cnt (P : Nat → Bool) : Nat → Nat := fun n => ((List.range n).filter P).length
  have hcnt_succ : ∀ P n, cnt P (n + 1) = cnt P n + if P n then 1 else 0 := by
    intro P n; change ((List.range (n + 1)).filter P).length = ((List.range n).filter P).length + if P n then 1 else 0
    rw [List.range_succ, List.filter_append, List.length_append]
    cases h : P n <;> simp [h]
  have hcnt_split : ∀ P n, cnt P n + cnt (fun t => !P t) n = n := by
    intro P n; induction n with | zero => rfl | succ n ih =>
      rw [hcnt_succ, hcnt_succ]; cases P n <;> simp <;> omega
  have hcnt_mono : ∀ P Q, (∀ t, P t = true → Q t = true) → ∀ n, cnt P n ≤ cnt Q n := by
    intro P Q hPQ n; induction n with | zero => exact Nat.le_refl 0 | succ n ih =>
      rw [hcnt_succ, hcnt_succ]; cases h : P n
      · simp; omega
      · simp [hPQ n h]; omega
  have hcnt_nz_ex : ∀ P n, 1 ≤ cnt P n → ∃ t < n, P t = true := by
    intro P n hpos
    have hnot : ¬ ∀ t < n, P t = false := by
      intro hall
      have h0 : cnt P n = 0 := by
        have hrec : ∀ k ≤ n, cnt P k = 0 := by
          intro k hk; induction k with | zero => rfl | succ k ihk =>
            rw [hcnt_succ, ihk (by omega), hall k (by omega)]; simp
        exact hrec n (Nat.le_refl n)
      omega
    exact exists_of_not_forall_range P n hnot
  have hmin_ex : ∀ (g : Nat → Int) (P : Nat → Bool) (n : Nat), (∃ t < n, P t = true) →
      ∃ j0 < n, P j0 = true ∧ ∀ t < n, P t = true → g j0 ≤ g t := by
    intro g P n; induction n with
    | zero => rintro ⟨t, ht, _⟩; omega
    | succ n ih =>
      intro hex
      by_cases hprev : cnt P n ≥ 1
      · obtain ⟨j0, hj0, hPj0, hmin⟩ := ih (hcnt_nz_ex P n hprev)
        by_cases hPn : P n = true
        · by_cases hle : g n ≤ g j0
          · exact ⟨n, Nat.lt_succ_self n, hPn, fun t ht hPt => if h : t = n then by subst h; exact Int.le_refl _ else Int.le_trans hle (hmin t (by omega) hPt)⟩
          · exact ⟨j0, by omega, hPj0, fun t ht hPt => if h : t = n then by subst h; omega else hmin t (by omega) hPt⟩
        · exact ⟨j0, by omega, hPj0, fun t ht hPt => if h : t = n then by subst h; simp [hPn] at hPt else hmin t (by omega) hPt⟩
      · have h0 : cnt P n = 0 := by omega
        have hall_f : ∀ t < n, P t = false := by
          intro t ht; by_cases hPt : P t = true
          · exfalso
            have hge1 : 1 ≤ cnt P n := by
              have hm : t ∈ (List.range n).filter P := List.mem_filter.mpr ⟨List.mem_range.mpr ht, hPt⟩
              cases hl : (List.range n).filter P with | nil => rw [hl] at hm; simp at hm | cons _ _ => dsimp [cnt]; rw [hl]; simp
            omega
          · cases h : P t <;> simp_all
        obtain ⟨t, ht, hPt⟩ := hex
        have htn : t = n := by
          by_cases h : t < n
          · rw [hall_f t h] at hPt; exact Bool.noConfusion hPt
          · omega
        subst htn
        exact ⟨t, Nat.lt_succ_self t, hPt, fun s hs hPs => if h : s = t then by subst h; exact Int.le_refl _ else by rw [hall_f s (by omega)] at hPs; exact Bool.noConfusion hPs⟩
  let cNeg := cnt (fun t => decide (phi t < 0)) p
  let cNonneg := cnt (fun t => decide (0 ≤ phi t)) p
  have hsp1 : cNeg + cNonneg = p := by
    have h := hcnt_split (fun t => decide (phi t < 0)) p
    have hinv : (fun t => !decide (phi t < 0)) = (fun t => decide (0 ≤ phi t)) := by funext t; by_cases ht : phi t < 0 <;> simp [ht] <;> omega
    rwa [hinv] at h
  by_cases hneg : cNeg ≤ cNonneg
  · obtain ⟨j0, hj0, hP0, hmin⟩ := hmin_ex phi (fun t => decide (0 ≤ phi t)) p (hcnt_nz_ex _ p (by omega))
    have hj0_nn : 0 ≤ phi j0 := of_decide_eq_true hP0
    let M := phi j0
    have hstep : ∀ n ≤ p, sumAbsNat n (fun t => phi t - M) + Int.natAbs M * cnt (fun t => decide (0 ≤ phi t)) n ≤
        sumAbsNat n phi + Int.natAbs M * cnt (fun t => decide (phi t < 0)) n := by
      intro n hn; induction n with | zero => simp [sumAbsNat, cnt] | succ m ihm =>
        have ih' := ihm (by omega); simp only [sumAbsNat]; rw [hcnt_succ, hcnt_succ]
        by_cases hm : 0 ≤ phi m
        · have hM := hmin m (by omega) (decide_eq_true hm)
          simp only [decide_eq_true hm, decide_eq_false (by omega : ¬ (phi m < 0)), ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
          have : Int.natAbs (phi m - M) + Int.natAbs M = Int.natAbs (phi m) := by omega
          rw [Nat.mul_add, Nat.mul_one]; omega
        · simp only [decide_eq_false hm, decide_eq_true (by omega : phi m < 0), ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
          have : Int.natAbs (phi m - M) = Int.natAbs (phi m) + Int.natAbs M := by omega
          rw [Nat.mul_add, Nat.mul_one]; omega
    have hfin := hstep p (Nat.le_refl p)
    have hmul := Nat.mul_le_mul_left (Int.natAbs M) hneg
    exact ⟨j0, hj0, by change sumAbsNat p (fun t => phi t - M) ≤ sumAbsNat p phi; change sumAbsNat p (fun t => phi t - M) + Int.natAbs M * cNonneg ≤ sumAbsNat p phi + Int.natAbs M * cNeg at hfin; omega⟩
  · let cPos := cnt (fun t => decide (0 < phi t)) p
    let cNonpos := cnt (fun t => decide (phi t ≤ 0)) p
    have hsp2 : cPos + cNonpos = p := by
      have h := hcnt_split (fun t => decide (0 < phi t)) p
      have hinv : (fun t => !decide (0 < phi t)) = (fun t => decide (phi t ≤ 0)) := by funext t; by_cases ht : 0 < phi t <;> simp [ht] <;> omega
      rwa [hinv] at h
    have hpos_le : cPos ≤ cNonpos := by
      have := hcnt_mono (fun t => decide (0 < phi t)) (fun t => decide (0 ≤ phi t)) (fun t ht => by simp at ht ⊢; omega) p
      have := hcnt_mono (fun t => decide (phi t < 0)) (fun t => decide (phi t ≤ 0)) (fun t ht => by simp at ht ⊢; omega) p; omega
    obtain ⟨j0, hj0, hP0, hmax⟩ := hmin_ex (fun t => - phi t) (fun t => decide (phi t ≤ 0)) p (hcnt_nz_ex _ p (by omega))
    have hj0_np : phi j0 ≤ 0 := of_decide_eq_true hP0
    let M := phi j0
    have hstep : ∀ n ≤ p, sumAbsNat n (fun t => phi t - M) + Int.natAbs M * cnt (fun t => decide (phi t ≤ 0)) n ≤
        sumAbsNat n phi + Int.natAbs M * cnt (fun t => decide (0 < phi t)) n := by
      intro n hn; induction n with | zero => simp [sumAbsNat, cnt] | succ m ihm =>
        have ih' := ihm (by omega); simp only [sumAbsNat]; rw [hcnt_succ, hcnt_succ]
        by_cases hm : phi m ≤ 0
        · have hM := hmax m (by omega) (decide_eq_true hm)
          simp only [decide_eq_true hm, decide_eq_false (by omega : ¬ (0 < phi m)), ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
          have : Int.natAbs (phi m - M) + Int.natAbs M = Int.natAbs (phi m) := by omega
          rw [Nat.mul_add, Nat.mul_one]; omega
        · simp only [decide_eq_false hm, decide_eq_true (by omega : 0 < phi m), ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
          have : Int.natAbs (phi m - M) = Int.natAbs (phi m) + Int.natAbs M := by omega
          rw [Nat.mul_add, Nat.mul_one]; omega
    have hfin := hstep p (Nat.le_refl p)
    have hmul := Nat.mul_le_mul_left (Int.natAbs M) hpos_le
    exact ⟨j0, hj0, by change sumAbsNat p (fun t => phi t - M) ≤ sumAbsNat p phi; change sumAbsNat p (fun t => phi t - M) + Int.natAbs M * cNonpos ≤ sumAbsNat p phi + Int.natAbs M * cPos at hfin; omega⟩

private theorem cyclicAdjSwap_flow_step (u v : List Bool) (h : CyclicAdjSwap u v) (hu : 1 ≤ u.length) :
    ∃ phi : Nat → Int, (∀ e, phi (e + u.length) = phi e) ∧
      (∀ e, phi ((e + 1) % u.length) - phi (e % u.length) =
        boolInt (u[(e + 1) % u.length]!) - boolInt (v[(e + 1) % u.length]!)) ∧
      sumAbsNat u.length phi ≤ 1 := by
  have hunit : ∀ (N e0 : Nat) (val : Int), e0 < N → Int.natAbs val = 1 →
      ∃ phi : Nat → Int, (∀ e, phi (e + N) = phi e) ∧
        (∀ e, phi e = if e % N = e0 then val else 0) ∧ sumAbsNat N phi ≤ 1 := by
    intro N e0 val he0 hval
    refine ⟨fun e => if e % N = e0 then val else 0, fun e => by simp [Nat.add_mod_right], fun _ => rfl, ?_⟩
    have hrec : ∀ k ≤ N, sumAbsNat k (fun e => if e % N = e0 then val else 0) = if e0 < k then 1 else 0 := by
      intro k hk; induction k with | zero => simp [sumAbsNat] | succ k ih =>
        simp only [sumAbsNat, ih (by omega), Nat.mod_eq_of_lt (by omega : k < N)]
        by_cases hke : k = e0
        · subst hke; rw [if_neg (by omega), if_pos rfl, if_pos (Nat.lt_succ_self k), hval]
        · rw [if_neg hke]; by_cases hlt : e0 < k
          · rw [if_pos hlt, if_pos (by omega)]; simp
          · rw [if_neg hlt, if_neg (by omega)]; simp
    rw [hrec N (Nat.le_refl N), if_pos he0]; exact Nat.le_refl 1
  have h_int : ∀ d1 d2 : List Bool, ∃ phi : Nat → Int,
      (∀ e, phi (e + (d1 ++ [true, false] ++ d2).length) = phi e) ∧
      (∀ e, phi ((e + 1) % (d1 ++ [true, false] ++ d2).length) - phi (e % (d1 ++ [true, false] ++ d2).length) =
        boolInt ((d1 ++ [true, false] ++ d2)[(e + 1) % (d1 ++ [true, false] ++ d2).length]!) -
        boolInt ((d1 ++ [false, true] ++ d2)[(e + 1) % (d1 ++ [true, false] ++ d2).length]!)) ∧
      sumAbsNat (d1 ++ [true, false] ++ d2).length phi ≤ 1 := by
    intro d1 d2; let N := (d1 ++ [true, false] ++ d2).length
    have hN_eq : N = d1.length + 2 + d2.length := by dsimp [N]; simp [List.length_append]; omega
    obtain ⟨phi, hper, hval, hsum⟩ := hunit N d1.length 1 (by omega) rfl
    refine ⟨phi, hper, fun e => ?_, hsum⟩; rw [hval, hval, Nat.mod_mod, Nat.mod_mod]
    have hmod_iff : ∀ t, t % N = d1.length → (t + 1) % N = d1.length + 1 := by
      intro t ht; rw [Nat.add_mod, ht, Nat.mod_eq_of_lt (by omega : 1 < N), Nat.mod_eq_of_lt (by omega : d1.length + 1 < N)]
    have hget : ∀ (x y : Bool) (idx : Nat) (hidx : idx < (d1 ++ [x, y] ++ d2).length),
        (d1 ++ [x, y] ++ d2)[idx]! =
          if idx < d1.length then d1[idx]!
          else if idx = d1.length then x
          else if idx = d1.length + 1 then y
          else d2[idx - (d1.length + 2)]! := by
      intro x y idx hidx; rw [getElem!_pos (d1 ++ [x, y] ++ d2) idx hidx]
      by_cases h1 : idx < d1.length
      · rw [if_pos h1, List.getElem_append_left (by simp [List.length_append]; omega), List.getElem_append_left h1, getElem!_pos d1 idx h1]
      · rw [if_neg h1]; by_cases h2 : idx = d1.length
        · subst h2; rw [if_pos rfl, List.getElem_append_left (by simp [List.length_append]), List.getElem_append_right (Nat.le_refl _)]
          simp
        · rw [if_neg h2]; by_cases h3 : idx = d1.length + 1
          · subst h3; rw [if_pos rfl, List.getElem_append_left (by simp [List.length_append]), List.getElem_append_right (by omega)]
            simp [show d1.length + 1 - d1.length = 1 by omega]
          · rw [if_neg h3, List.getElem_append_right (by simp [List.length_append]; omega)]
            have hd2 : idx - (d1.length + 2) < d2.length := by simp [List.length_append] at hidx; omega
            rw [getElem!_pos d2 _ hd2]; congr 1; simp [List.length_append]
    have hN2 : (d1 ++ [false, true] ++ d2).length = N := by dsimp [N]; simp [List.length_append]
    have hlt_e : (e + 1) % N < N := Nat.mod_lt _ (by omega)
    rw [hget true false _ hlt_e, hget false true _ (by rw [hN2]; exact hlt_e)]
    by_cases h1 : (e + 1) % N = d1.length
    · have h0 : e % N ≠ d1.length := fun h => by have := hmod_iff e h; omega
      have hnl : ¬ (d1.length < d1.length) := by omega
      rw [if_pos h1, if_neg h0, h1, if_neg hnl, if_pos rfl, if_neg hnl, if_pos rfl]; decide
    · by_cases h0 : e % N = d1.length
      · have h1e := hmod_iff e h0
        have hnl : ¬ (d1.length + 1 < d1.length) := by omega
        have hne : d1.length + 1 ≠ d1.length := by omega
        rw [if_neg h1, if_pos h0, h1e, if_neg hnl, if_neg hne, if_pos rfl, if_neg hnl, if_neg hne, if_pos rfl]; decide
      · have h1ne : (e + 1) % N ≠ d1.length + 1 := by
          intro heq; apply h0; have hadd := Nat.add_mod e 1 N
          rw [heq, Nat.mod_eq_of_lt (by omega : 1 < N)] at hadd
          have hel := Nat.mod_lt e (by omega : 0 < N)
          by_cases hltN : e % N + 1 < N
          · rw [Nat.mod_eq_of_lt hltN] at hadd; omega
          · rw [show e % N + 1 = N by omega, Nat.mod_self] at hadd; omega
        rw [if_neg h1, if_neg h0, Int.sub_self]
        by_cases hlt : (e + 1) % N < d1.length
        · rw [if_pos hlt, if_pos hlt, Int.sub_self]
        · rw [if_neg hlt, if_neg h1, if_neg h1ne, if_neg hlt, if_neg h1, if_neg h1ne, Int.sub_self]
  have h_wrap : ∀ w : List Bool, ∃ phi : Nat → Int,
      (∀ e, phi (e + ([true] ++ w ++ [false]).length) = phi e) ∧
      (∀ e, phi ((e + 1) % ([true] ++ w ++ [false]).length) - phi (e % ([true] ++ w ++ [false]).length) =
        boolInt (([true] ++ w ++ [false])[(e + 1) % ([true] ++ w ++ [false]).length]!) -
        boolInt (([false] ++ w ++ [true])[(e + 1) % ([true] ++ w ++ [false]).length]!)) ∧
      sumAbsNat ([true] ++ w ++ [false]).length phi ≤ 1 := by
    intro w; let N := ([true] ++ w ++ [false]).length
    have hN_eq : N = w.length + 2 := by dsimp [N]; simp [List.length_append]
    obtain ⟨phi, hper, hval, hsum⟩ := hunit N (w.length + 1) (-1) (by omega) (by decide)
    refine ⟨phi, hper, fun e => ?_, hsum⟩; rw [hval, hval, Nat.mod_mod, Nat.mod_mod]
    have hmod0 : ∀ t, t % N = w.length + 1 → (t + 1) % N = 0 := by
      intro t ht; rw [Nat.add_mod, ht, Nat.mod_eq_of_lt (by omega : 1 < N), hN_eq]; simp
    have hget : ∀ (x y : Bool) (idx : Nat) (hidx : idx < ([x] ++ w ++ [y]).length),
        ([x] ++ w ++ [y])[idx]! = if idx = 0 then x else if idx = w.length + 1 then y else w[idx - 1]! := by
      intro x y idx hidx; rw [getElem!_pos ([x] ++ w ++ [y]) idx hidx]
      by_cases h0 : idx = 0
      · subst h0; simp
      · rw [if_neg h0]; by_cases h1 : idx = w.length + 1
        · subst h1; rw [if_pos rfl, List.getElem_append_right (by simp)]; simp
        · rw [if_neg h1, List.getElem_append_left (by simp [List.length_append] at hidx ⊢; omega),
              List.getElem_append_right (by simp; omega)]
          have hw : idx - 1 < w.length := by simp [List.length_append] at hidx; omega
          rw [getElem!_pos w _ hw]; simp
    have hN2 : ([false] ++ w ++ [true]).length = N := by dsimp [N]; simp [List.length_append]
    have hlt_e : (e + 1) % N < N := Nat.mod_lt _ (by omega)
    rw [hget true false _ hlt_e, hget false true _ (by rw [hN2]; exact hlt_e)]
    by_cases h1 : (e + 1) % N = w.length + 1
    · have h0 : e % N ≠ w.length + 1 := fun h => by have := hmod0 e h; omega
      have hnz1 : w.length + 1 ≠ 0 := by omega
      rw [if_pos h1, if_neg h0, h1, if_neg hnz1, if_pos rfl, if_neg hnz1, if_pos rfl]; decide
    · by_cases h0 : e % N = w.length + 1
      · have hz := hmod0 e h0
        rw [if_neg h1, if_pos h0, hz, if_pos rfl, if_pos rfl]; decide
      · have hnz : (e + 1) % N ≠ 0 := by
          intro hz; apply h0; have hadd := Nat.add_mod e 1 N; rw [hz, Nat.mod_eq_of_lt (by omega : 1 < N)] at hadd
          have hel := Nat.mod_lt e (by omega : 0 < N)
          by_cases hltN : e % N + 1 < N
          · rw [Nat.mod_eq_of_lt hltN] at hadd; omega
          · omega
        rw [if_neg h1, if_neg h0, if_neg hnz, if_neg h1, if_neg hnz, if_neg h1, Int.sub_self, Int.sub_self]
  have hlen := h.length_eq
  cases h with
  | interior_10 d1 d2 => exact h_int d1 d2
  | interior_01 d1 d2 =>
    obtain ⟨phi, hper, hcons, hsum⟩ := h_int d1 d2
    exact ⟨fun e => -phi e, fun e => by dsimp only; rw [hlen, hper],
      fun e => by dsimp only; have h1 := hcons e; rw [← hlen] at h1; omega, by rw [hlen, sumAbsNat_neg]; exact hsum⟩
  | wrap_10 w => exact h_wrap w
  | wrap_01 w =>
    obtain ⟨phi, hper, hcons, hsum⟩ := h_wrap w
    exact ⟨fun e => -phi e, fun e => by dsimp only; rw [hlen, hper],
      fun e => by dsimp only; have h1 := hcons e; rw [← hlen] at h1; omega, by rw [hlen, sumAbsNat_neg]; exact hsum⟩

private theorem cyclicSwapSteps_exists_flow (k : Nat) (u v : List Bool) (hu : 1 ≤ u.length)
    (h : CyclicSwapSteps k u v) :
    ∃ phi : Nat → Int, (∀ e, phi (e + u.length) = phi e) ∧
      (∀ e, phi ((e + 1) % u.length) - phi (e % u.length) =
        boolInt (u[(e + 1) % u.length]!) - boolInt (v[(e + 1) % u.length]!)) ∧
      sumAbsNat u.length phi ≤ k := by
  induction h with
  | refl u =>
    have h0 : ∀ n, sumAbsNat n (fun _ => 0) = 0 := by intro n; induction n with | zero => rfl | succ n ih => simp [sumAbsNat, ih]
    exact ⟨fun _ => 0, fun _ => rfl, fun _ => by simp, by rw [h0]; exact Nat.zero_le _⟩
  | @step k a b c hab hbc ih =>
    obtain ⟨phi1, hper1, hcons1, hsum1⟩ := cyclicAdjSwap_flow_step a b hab hu
    obtain ⟨phi2, hper2, hcons2, hsum2⟩ := ih (by rw [← hab.length_eq]; exact hu)
    rw [← hab.length_eq] at hper2 hcons2 hsum2
    refine ⟨fun e => phi1 e + phi2 e, fun e => by dsimp only; rw [hper1, hper2],
      fun e => by dsimp only; have h1 := hcons1 e; have h2 := hcons2 e; omega,
      Nat.le_trans (sumAbsNat_add_le a.length phi1 phi2) (by omega)⟩

private theorem deltaCyc_le_l1Dist_rotL (p r' : Nat) (w : List Bool) (s1 s2 : Nat)
    (hs1 : s1 < p) (hs2 : s2 < p) :
    deltaCyc p r' w ≤ l1DistNat (oneIndices (rotL s1 w)) (oneIndices (rotL s2 (dStar p r'))) := by
  dsimp only [deltaCyc]
  let rotsD := (List.range p).map fun s => oneIndices (rotL s w)
  let rotsS := (List.range p).map fun s => oneIndices (rotL s (dStar p r'))
  have hmin_init : ∀ {α : Type} (g : α → Nat) (xs : List α) (acc : Nat), xs.foldl (fun a x => min a (g x)) acc ≤ acc := by
    intro α g xs acc; induction xs generalizing acc with | nil => exact Nat.le_refl acc | cons x xs ih => simp only [List.foldl_cons]; exact Nat.le_trans (ih _) (Nat.min_le_left _ _)
  have hmin_mem : ∀ {α : Type} (g : α → Nat) (xs : List α) (acc : Nat) {x0 : α}, x0 ∈ xs → xs.foldl (fun a x => min a (g x)) acc ≤ g x0 := by
    intro α g xs acc x0 hx; induction xs generalizing acc with | nil => simp at hx | cons x xs ih =>
      simp only [List.foldl_cons]; rcases List.mem_cons.mp hx with rfl | hx'
      · exact Nat.le_trans (hmin_init g xs _) (Nat.min_le_right _ _)
      · exact ih _ hx'
  have houter_init : ∀ (xs : List (List Nat)) (acc : Nat), xs.foldl (fun a is1 => rotsS.foldl (fun a2 is2 => min a2 (l1DistNat is1 is2)) a) acc ≤ acc := by
    intro xs acc; induction xs generalizing acc with | nil => exact Nat.le_refl acc | cons x xs ih =>
      simp only [List.foldl_cons]; exact Nat.le_trans (ih _) (hmin_init (fun is2 => l1DistNat x is2) rotsS acc)
  have houter_mem : ∀ (xs : List (List Nat)) (acc : Nat) (is1 is2 : List Nat), is1 ∈ xs → is2 ∈ rotsS →
      xs.foldl (fun a x => rotsS.foldl (fun a2 y => min a2 (l1DistNat x y)) a) acc ≤ l1DistNat is1 is2 := by
    intro xs acc is1 is2 h1 h2; induction xs generalizing acc with | nil => simp at h1 | cons x xs ih =>
      simp only [List.foldl_cons]; rcases List.mem_cons.mp h1 with rfl | h1'
      · exact Nat.le_trans (houter_init xs _) (hmin_mem (fun y => l1DistNat is1 y) rotsS acc h2)
      · exact ih _ h1'
  exact houter_mem rotsD (p * r') _ _ (List.mem_map.mpr ⟨s1, List.mem_range.mpr hs1, rfl⟩) (List.mem_map.mpr ⟨s2, List.mem_range.mpr hs2, rfl⟩)

private theorem deltaCyc_le_of_periodic_flow (p r' s : Nat) (w : List Bool)
    (hp : 1 ≤ p) (hr' : r' ≤ p) (hw_len : w.length = p) (hw_ones : ones w = r')
    (phi : Nat → Int) (hper : ∀ e, phi (e + p) = phi e)
    (hcons : ∀ e, phi ((e + 1) % p) - phi (e % p) =
      boolInt ((rotL s (dStar p r'))[(e + 1) % p]!) - boolInt (w[(e + 1) % p]!)) :
    deltaCyc p r' w ≤ sumAbsNat p phi := by
  let u0 := rotL s (dStar p r')
  have hu0_len : u0.length = p := by dsimp [u0]; rw [rotL_length, dStar_length]
  have hu0_ones : ones u0 = r' := by dsimp [u0]; rw [ones_rotL, dStar_ones p r' hp hr']
  have hphi_take : ∀ (n e : Nat), n ≤ p →
      phi ((e + n) % p) - phi (e % p) = (ones ((rotL (e + 1) u0).take n) : Int) - (ones ((rotL (e + 1) w).take n) : Int) := by
    intro n; induction n with | zero => intro e _; simp [ones] | succ n ihn =>
      intro e hn; have ihn' := ihn e (by omega)
      have hst : phi ((e + n + 1) % p) - phi ((e + n) % p) =
          boolInt (u0[(e + n + 1) % p]!) - boolInt (w[(e + n + 1) % p]!) := hcons (e + n)
      have htu : ones ((rotL (e + 1) u0).take (n + 1)) = ones ((rotL (e + 1) u0).take n) + (if u0[(e + n + 1) % p]! then 1 else 0) := by
        have hl : n < (rotL (e + 1) u0).length := by rw [rotL_length, hu0_len]; omega
        rw [ones_take_succ _ n hl, rotL_getElem (e + 1) u0 n hl,
            ← getElem!_pos u0 ((e + 1 + n) % u0.length) (Nat.mod_lt _ (by omega)), hu0_len, show e + 1 + n = e + n + 1 by omega]
      have htw : ones ((rotL (e + 1) w).take (n + 1)) = ones ((rotL (e + 1) w).take n) + (if w[(e + n + 1) % p]! then 1 else 0) := by
        have hl : n < (rotL (e + 1) w).length := by rw [rotL_length, hw_len]; omega
        rw [ones_take_succ _ n hl, rotL_getElem (e + 1) w n hl,
            ← getElem!_pos w ((e + 1 + n) % w.length) (Nat.mod_lt _ (by omega)), hw_len, show e + 1 + n = e + n + 1 by omega]
      rw [htu, htw]
      have hcu : (↑(if u0[(e + n + 1) % p]! then (1 : Nat) else 0) : Int) = boolInt u0[(e + n + 1) % p]! := by cases u0[(e + n + 1) % p]! <;> rfl
      have hcw : (↑(if w[(e + n + 1) % p]! then (1 : Nat) else 0) : Int) = boolInt w[(e + n + 1) % p]! := by cases w[(e + n + 1) % p]! <;> rfl
      rw [show e + (n + 1) = e + n + 1 by omega, Int.ofNat_add, Int.ofNat_add, hcu, hcw]; omega
  have hper_mod : ∀ x, phi (x % p) = phi x := by
    intro x
    have hmul : ∀ m y, phi (m * p + y) = phi y := by
      intro m; induction m with | zero => intro y; simp | succ m ihm =>
        intro y; rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm p y, ← Nat.add_assoc, hper, ihm]
    have heq : (x / p) * p + x % p = x := by have := Nat.div_add_mod x p; rw [Nat.mul_comm] at this; exact this
    conv => rhs; rw [← heq, hmul]
  obtain ⟨j0, _, hj0_le⟩ := exists_median_shift_le p hp phi
  let psi : Nat → Int := fun t => phi t - phi j0
  have hpsi_rot : sumAbsNat p (fun t => psi (j0 + 1 + t)) ≤ sumAbsNat p phi := by
    rw [sumAbsNat_rot_eq p (j0 + 1) psi (fun e => by dsimp [psi]; rw [hper]) hp]; exact hj0_le
  let u1 := rotL (j0 + 1) u0; let d1 := rotL (j0 + 1) w
  have hsum_eq : sumMNat p (fun t => Int.natAbs ((ones (u1.take (t + 1)) : Int) - (ones (d1.take (t + 1)) : Int))) =
      sumAbsNat p (fun t => psi (j0 + 1 + t)) := by
    have hrec : ∀ m ≤ p, sumMNat m (fun t => Int.natAbs ((ones (u1.take (t + 1)) : Int) - (ones (d1.take (t + 1)) : Int))) =
        sumAbsNat m (fun t => psi (j0 + 1 + t)) := by
      intro m hm; induction m with | zero => rfl | succ m ihm =>
        simp only [sumMNat, sumAbsNat, ihm (by omega)]; congr 2
        have h := hphi_take (m + 1) j0 (by omega); rw [hper_mod, hper_mod] at h
        dsimp [psi, u1, d1]; rw [show j0 + (m + 1) = j0 + 1 + m by omega] at h; exact h.symm
    exact hrec p (Nat.le_refl p)
  have hl1_eq := sum_take_diff_eq_l1Dist u1 d1 (by simp [u1, d1, rotL_length, hu0_len, hw_len]) (by simp [u1, d1, ones_rotL, hu0_ones, hw_ones])
  rw [rotL_length, hu0_len] at hl1_eq
  have hsymm : ∀ (xs ys : List Nat), l1DistNat xs ys = l1DistNat ys xs := by
    intro xs; induction xs with | nil => intro ys; cases ys <;> simp [l1DistNat] | cons x xs ih =>
      intro ys; cases ys with | nil => simp [l1DistNat] | cons y ys =>
        simp only [l1DistNat, natAbsDiff, ih ys]; by_cases hxy : x ≤ y <;> by_cases hyx : y ≤ x <;> simp [hxy, hyx] <;> omega
  have hdc := deltaCyc_le_l1Dist_rotL p r' w ((j0 + 1) % p) ((s + (j0 + 1)) % p) (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)
  have hu1_rot : u1 = rotL ((s + (j0 + 1)) % p) (dStar p r') := by dsimp [u1, u0]; rw [rotL_add, ← rotL_mod (s + (j0 + 1)) (dStar p r'), dStar_length]
  have hd1_rot : d1 = rotL ((j0 + 1) % p) w := by dsimp [d1]; rw [← rotL_mod (j0 + 1) w, hw_len]
  rw [← hd1_rot, ← hu1_rot, hsymm (oneIndices d1) (oneIndices u1)] at hdc
  omega

/-- `InSwapNeighborhood k N r d → deltaCyc N r d ≤ k`. -/
theorem inSwapNeighborhood_imp_deltaCyc_le (k N r : Nat) (d : List Bool)
    (hN : 1 ≤ N) (_hr : 1 ≤ r) (hrN : r < N)
    (hd_len : d.length = N) (hd_ones : ones d = r)
    (hnb : InSwapNeighborhood k N r d) :
    deltaCyc N r d ≤ k := by
  rcases hnb with ⟨s, _, k', hk', hsteps⟩
  obtain ⟨phi, hper, hcons, hsum⟩ := cyclicSwapSteps_exists_flow k' (rotL s (dStar N r)) d (by rw [rotL_length, dStar_length]; exact hN) hsteps
  rw [rotL_length, dStar_length] at hper hcons hsum
  exact Nat.le_trans (deltaCyc_le_of_periodic_flow N r s d hN (by omega) hd_len hd_ones phi hper hcons) (by omega)

/-- **Theorem S4 + Swap-Ball Square-Root Deficit Bound**:
    `InSwapNeighborhood k N r d → deficitMinus d ≤ 1 + natSqrt (2 * k)` (constructive). -/
theorem deficitMinus_inSwapNeighborhood_sqrt_le (k N r : Nat) (d : List Bool)
    (hr : 1 ≤ r) (hrN : r < N) (hnb : InSwapNeighborhood k N r d) :
    deficitMinus d ≤ 1 + natSqrt (2 * k) := by
  have hN : 1 ≤ N := by omega
  have hlen := hnb.length_eq
  have hones := hnb.ones_eq hN (by omega)
  have hdelta := inSwapNeighborhood_imp_deltaCyc_le k N r d hN hr hrN hlen hones hnb
  have hsq := deficitMinus_sq_le_two_deltaCyc d (by rw [hones]; exact hr) (by rw [hones, hlen]; exact hrN)
  rw [hlen, hones] at hsq
  have hsqrt := le_natSqrt_iff.mpr (Nat.le_trans hsq (Nat.mul_le_mul_left 2 hdelta))
  omega

/-- **Scaled Minimal-Period Reduction for `deltaCyc` via Block-Averaged Periodic Flow**:
    If `repeatWord q W0 ∈ InSwapNeighborhood k (q * p) (q * r')`, then `q * deltaCyc p r' W0 ≤ k`. -/
theorem swapNeighborhood_minimal_period_deltaCyc_scaled (k q p r' : Nat) (W0 : List Bool)
    (hq : 1 ≤ q) (hp : 1 ≤ p) (hr' : 1 ≤ r') (hr'p : r' < p)
    (hW0_len : W0.length = p) (hW0_ones : ones W0 = r')
    (hnb : InSwapNeighborhood k (q * p) (q * r') (repeatWord q W0)) :
    q * deltaCyc p r' W0 ≤ k := by
  rcases hnb with ⟨s, _, k', hk', hsteps⟩
  have hqp : 1 ≤ q * p := Nat.mul_pos hq hp
  have hu_eq : rotL s (dStar (q * p) (q * r')) = repeatWord q (rotL (s % p) (dStar p r')) := by
    rw [dStar_repeatWord q p r' hq hr' (by omega), rotL_repeatWord s q (dStar p r'), ← rotL_mod s (dStar p r'), dStar_length]
  rw [hu_eq] at hsteps
  let u0 := rotL (s % p) (dStar p r')
  have hu0_len : u0.length = p := by dsimp [u0]; rw [rotL_length, dStar_length]
  have hu0_ones : ones u0 = r' := by dsimp [u0]; rw [ones_rotL, dStar_ones p r' hp (by omega)]
  obtain ⟨phi, hper, hcons, hsum⟩ := cyclicSwapSteps_exists_flow k' (repeatWord q u0) (repeatWord q W0)
    (by rw [repeatWord_length, hu0_len]; exact hqp) hsteps
  rw [repeatWord_length, hu0_len] at hper hcons hsum
  -- On every index t, (repeatWord q v)[t % (q*p)]! = v[t % p]!
  have hrep_get : ∀ (v : List Bool) (hv : v.length = p) (t : Nat),
      (repeatWord q v)[t % (q * p)]! = v[t % p]! := by
    intro v hv t
    have hlt1 : t % (q * p) < (repeatWord q v).length := by rw [repeatWord_length, hv]; exact Nat.mod_lt t hqp
    have hlt2 : t % p < v.length := by rw [hv]; exact Nat.mod_lt t hp
    rw [getElem!_pos (repeatWord q v) _ hlt1, getElem!_pos v _ hlt2, repeatWord_getElem q v _ hlt1]
    simp only [hv]
    congr 1
    have hdiv := Nat.div_add_mod t (q * p)
    have heq : t % (q * p) + (t / (q * p) * q) * p = t := by
      rw [Nat.mul_assoc, Nat.mul_comm (t / (q * p)) (q * p)]; omega
    conv => rhs; rw [← heq]
    rw [Nat.add_mul_mod_self_right]
  have hper_mod : ∀ x, phi (x % (q * p)) = phi x := by
    intro x
    have hmul : ∀ m y, phi (m * (q * p) + y) = phi y := by
      intro m; induction m with | zero => intro y; simp | succ m ihm =>
        intro y; rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm (q * p) y, ← Nat.add_assoc, hper, ihm]
    have heq : (x / (q * p)) * (q * p) + x % (q * p) = x := by have := Nat.div_add_mod x (q * p); rw [Nat.mul_comm] at this; exact this
    conv => rhs; rw [← heq, hmul]
  -- Conservation on each p-block forces phi (e + p) = phi e!
  have hcons_p : ∀ e, phi (e + 1) - phi e = boolInt (u0[(e + 1) % p]!) - boolInt (W0[(e + 1) % p]!) := by
    intro e; have hc := hcons e; rw [hper_mod, hper_mod, hrep_get u0 hu0_len, hrep_get W0 hW0_len] at hc; exact hc
  have hphi_p_per : ∀ e, phi (e + p) = phi e := by
    intro e
    have htele : ∀ n ≤ p, phi (e + n) - phi e =
        (ones ((rotL (e + 1) u0).take n) : Int) - (ones ((rotL (e + 1) W0).take n) : Int) := by
      intro n hn; induction n with | zero => simp [ones] | succ n ihn =>
        have h1 := ihn (by omega); have h2 := hcons_p (e + n)
        have htu : ones ((rotL (e + 1) u0).take (n + 1)) = ones ((rotL (e + 1) u0).take n) + (if u0[(e + n + 1) % p]! then 1 else 0) := by
          have hl : n < (rotL (e + 1) u0).length := by rw [rotL_length, hu0_len]; omega
          rw [ones_take_succ _ n hl, rotL_getElem (e + 1) u0 n hl,
              ← getElem!_pos u0 ((e + 1 + n) % u0.length) (Nat.mod_lt _ (by omega)), hu0_len, show e + 1 + n = e + n + 1 by omega]
        have htw : ones ((rotL (e + 1) W0).take (n + 1)) = ones ((rotL (e + 1) W0).take n) + (if W0[(e + n + 1) % p]! then 1 else 0) := by
          have hl : n < (rotL (e + 1) W0).length := by rw [rotL_length, hW0_len]; omega
          rw [ones_take_succ _ n hl, rotL_getElem (e + 1) W0 n hl,
              ← getElem!_pos W0 ((e + 1 + n) % W0.length) (Nat.mod_lt _ (by omega)), hW0_len, show e + 1 + n = e + n + 1 by omega]
        rw [htu, htw]
        have hcu : (↑(if u0[(e + n + 1) % p]! then (1 : Nat) else 0) : Int) = boolInt u0[(e + n + 1) % p]! := by cases u0[(e + n + 1) % p]! <;> rfl
        have hcw : (↑(if W0[(e + n + 1) % p]! then (1 : Nat) else 0) : Int) = boolInt W0[(e + n + 1) % p]! := by cases W0[(e + n + 1) % p]! <;> rfl
        rw [show e + (n + 1) = e + n + 1 by omega, Int.ofNat_add, Int.ofNat_add, hcu, hcw]; omega
    have hp_eq := htele p (Nat.le_refl p)
    have ht1 : (rotL (e + 1) u0).take p = rotL (e + 1) u0 :=
      List.take_of_length_le (by rw [rotL_length, hu0_len]; exact Nat.le_refl p)
    have ht2 : (rotL (e + 1) W0).take p = rotL (e + 1) W0 :=
      List.take_of_length_le (by rw [rotL_length, hW0_len]; exact Nat.le_refl p)
    rw [ht1, ht2, ones_rotL, ones_rotL, ones_rotL, dStar_ones p r' hp (by omega), hW0_ones] at hp_eq
    omega
  -- Since phi is ALREADY p-periodic, sumAbsNat (q * p) phi = q * sumAbsNat p phi!
  have hsum_qp : sumAbsNat (q * p) phi = q * sumAbsNat p phi := by
    have hsplit : ∀ a b, sumAbsNat (a + b) phi = sumAbsNat a phi + sumAbsNat b (fun t => phi (a + t)) := by
      intro a b; induction b with | zero => simp [sumAbsNat] | succ b ih =>
        change sumAbsNat (a + b) phi + Int.natAbs (phi (a + b)) = sumAbsNat a phi + (sumAbsNat b (fun t => phi (a + t)) + Int.natAbs (phi (a + b)))
        rw [ih, Nat.add_assoc]
    have hshift : ∀ k t, phi (k * p + t) = phi t := by
      intro k; induction k with
      | zero => intro t; simp
      | succ k ihk => intro t; rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm p t, ← Nat.add_assoc, hphi_p_per, ihk]
    have hrec : ∀ m, sumAbsNat (m * p) phi = m * sumAbsNat p phi := by
      intro m; induction m with
      | zero => simp [sumAbsNat]
      | succ m ihm =>
        rw [Nat.succ_mul, hsplit, ihm]
        have hblock : sumAbsNat p (fun t => phi (m * p + t)) = sumAbsNat p phi := by
          have hcg : ∀ n, sumAbsNat n (fun t => phi (m * p + t)) = sumAbsNat n phi := by
            intro n; induction n with | zero => rfl | succ n ihn => simp [sumAbsNat, ihn, hshift m n]
          exact hcg p
        rw [hblock, Nat.succ_mul]
    exact hrec q
  -- Now apply deltaCyc_le_of_periodic_flow on p!
  have hper_mod_p : ∀ x, phi (x % p) = phi x := by
    intro x
    have hmul : ∀ m y, phi (m * p + y) = phi y := by
      intro m; induction m with | zero => intro y; simp | succ m ihm =>
        intro y; rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm p y, ← Nat.add_assoc, hphi_p_per, ihm]
    have heq : (x / p) * p + x % p = x := by have := Nat.div_add_mod x p; rw [Nat.mul_comm] at this; exact this
    conv => rhs; rw [← heq, hmul]
  have hdc_p : deltaCyc p r' W0 ≤ sumAbsNat p phi :=
    deltaCyc_le_of_periodic_flow p r' (s % p) W0 hp (by omega) hW0_len hW0_ones phi hphi_p_per fun e => by
      rw [hper_mod_p, hper_mod_p]; exact hcons_p e
  have hmul_q := Nat.mul_le_mul_left q hdc_p
  omega

end PxqCycles
