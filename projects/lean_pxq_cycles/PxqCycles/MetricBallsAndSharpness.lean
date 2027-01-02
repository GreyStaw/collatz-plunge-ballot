import PxqCycles.GeneralizedCDEAndS4

/-!
# PxqCycles.MetricBallsAndSharpness: Pillar 2 (Part B) — Universal Generalized
Theorems T5 (`L^1` Swap Ball `Θ(r^{2/3})`), T6 (`L^0` Hamming Ball `Θ(√r)`),
Bidirectional Incomparability, and Generalized Metric-Ball Sharpness (Obstruction 3)

Pure-`Init` Lean `v4.14.0` (zero `Mathlib`, zero `sorry`, zero `axiom`, zero `native_decide`).

## Main Results
1. **Diophantine Interfaces**:
   - `LogABIrrationalityMeasure a b μ C`: effective polynomial irrationality measure for `log_a b`.
   - `LogABSubexpMeasure a b C`: Baker/LMN/Laurent subexponential linear-form lower bound.
   - `deltaCyc_le_imp_inSwapNeighborhood` & `inSwapNeighborhood_iff_deltaCyc_le`.
   - `swapNeighborhood_minimal_period_reduction_scaled`.
2. **Universal Generalized Theorem T5 (`L^1` Swap Ball `Θ(r^{2/3})`)**:
   - `theorem_T5_param_ab`: for ANY coprime `2 ≤ a < b`, ANY `d ≥ 1`, ANY envelope `M` with
     `a^(N-1) ≤ F * (a^N - b^r)` and `a^2 * F * d * r < b^M`, no primitive `(a, b, d)`-cycle
     exists in `InSwapNeighborhood k N r` for `k ≤ (natCbrt (2 * r) - (M + 3) / 3)^2 / 2 - 1`.
     Universal leading constant `2^{-1/3} r^{2/3}` independent of `(a, b, d)`!
   - `theorem_T5_irrationality_ab`, `theorem_T5_nonprimitive_ab`, `theorem_T5_offband_ab`.
3. **Universal Generalized Theorem T6 (`L^0` Hamming Ball `Θ(√r)`)**:
   - `theorem_T6_param_ab`: for ANY coprime `2 ≤ a < b`, ANY `d ≥ 1`, ANY envelope `M`,
     no primitive `(a, b, d)`-cycle exists in `InHammingBall h N r` for `h + M + 3 ≤ natSqrt (2 * r)`.
     Universal leading constant `√(2 r)` independent of `(a, b, d)`!
   - `theorem_T6_irrationality_ab`, `theorem_T6_nonprimitive_ab`, `theorem_T6_offband_ab`.
4. **Universal Bidirectional Incomparability (`two_ball_incomparability_ab`)**:
   - For ANY `2 ≤ a < b`, ANY `B ≥ 4` with `b < a^B`, and all large `t`:
     explicit words inside `InHammingBall h N r \ InSwapNeighborhood k N r` (with `h = O(√r)`, `k = Θ(r^{2/3})`)
     AND inside `InSwapNeighborhood k N r \ InHammingBall h N r`.
5. **Generalized Obstruction 3 (`obstruction3_generalized_cde_sharpness_ab`)**:
   - Universal gap-coded counter-ruler words for ANY `2 ≤ a < b`, `d ≥ 1`, proving that neither
     the `r^{2/3}` swap exponent nor the `√r` Hamming exponent can be improved by generalized CDE.
-/

namespace PxqCycles

/-! ## Section 1: Generalized Diophantine Measures & `deltaCyc ↔ InSwapNeighborhood` Equivalence -/

/-- Effective polynomial irrationality measure for `log_a b` (`a^N ≤ C * N^μ * (a^N - b^r)`). -/
def LogABIrrationalityMeasure (a b μ C : Nat) : Prop :=
  2 ≤ a ∧ 2 ≤ b ∧ Nat.gcd a b = 1 ∧ 1 ≤ C ∧
    ∀ N r : Nat, 2 ≤ N → 1 ≤ r → b ^ r < a ^ N → a ^ N ≤ C * N ^ μ * (a ^ N - b ^ r)

/-- Effective Baker/LMN/Laurent subexponential linear-form lower bound:
    `a^N ≤ a^(C * (bitLen N)^2) * (a^N - b^r)` for all `2 ≤ N, 1 ≤ r, b^r < a^N`. -/
def LogABSubexpMeasure (a b C : Nat) : Prop :=
  2 ≤ a ∧ 2 ≤ b ∧ Nat.gcd a b = 1 ∧ 1 ≤ C ∧
    ∀ N r : Nat, 2 ≤ N → 1 ≤ r → b ^ r < a ^ N →
      a ^ N ≤ a ^ (C * (bitLen N) ^ 2) * (a ^ N - b ^ r)

private theorem pow_lt_pow_left_gen {x y n : Nat} (hlt : x < y) (hn : 1 ≤ n) : x ^ n < y ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simpa using hlt
    | succ n' =>
      rw [Nat.pow_succ, Nat.pow_succ]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right x (Nat.le_of_lt (ih (by omega))))
        (Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos (by omega)))

private theorem lt_of_pow_lt_pow_left {x y n : Nat} (_hn : 1 ≤ n) (h : x ^ n < y ^ n) : x < y := by
  by_cases hlt : x < y
  · exact hlt
  · exfalso; have := Nat.pow_le_pow_left (by omega : y ≤ x) n; omega

private theorem lt_natSqrt_of_lt_sq {a n : Nat} (h : n < a ^ 2) : natSqrt n < a := by
  by_cases hlt : natSqrt n < a
  · exact hlt
  · exfalso; have := le_natSqrt_iff.mp (by omega : a ≤ natSqrt n); omega

private theorem lt_natCbrt_of_lt_cube {a n : Nat} (h : n < a ^ 3) : natCbrt n < a := by
  by_cases hlt : natCbrt n < a
  · exact hlt
  · exfalso; have := le_natCbrt_iff.mp (by omega : a ≤ natCbrt n); omega

/-- Helper: `CyclicAdjSwap` preserves `rotL`, and `CyclicSwapSteps` is transitive & symmetric. -/
private def rotOne : List Bool → List Bool
  | [] => []
  | b :: rest => rest ++ [b]

private theorem rotOne_eq_rotL_one (w : List Bool) (hw : 1 ≤ w.length) : rotOne w = rotL 1 w := by
  cases w with
  | nil => simp at hw
  | cons b bs =>
    cases bs with
    | nil => simp [rotOne, rotL]
    | cons c cs =>
      rw [rotL_eq_drop_append_take 1 (b :: c :: cs) (by simp)]
      have hm : 1 % (b :: c :: cs).length = 1 := Nat.mod_eq_of_lt (by simp)
      rw [hm]; rfl

private theorem CyclicAdjSwap.rotOne {u v : List Bool} (h : CyclicAdjSwap u v) :
    CyclicAdjSwap (PxqCycles.rotOne u) (PxqCycles.rotOne v) := by
  cases h with
  | interior_10 d1 d2 =>
    cases d1 with
    | nil => exact CyclicAdjSwap.wrap_01 d2
    | cons b rest =>
      have h' := CyclicAdjSwap.interior_10 rest (d2 ++ [b])
      simpa only [PxqCycles.rotOne, List.cons_append, List.append_assoc] using h'
  | interior_01 d1 d2 =>
    cases d1 with
    | nil => exact CyclicAdjSwap.wrap_10 d2
    | cons b rest =>
      have h' := CyclicAdjSwap.interior_01 rest (d2 ++ [b])
      simpa only [PxqCycles.rotOne, List.cons_append, List.append_assoc] using h'
  | wrap_10 w =>
    have h' := CyclicAdjSwap.interior_01 w []
    simpa only [PxqCycles.rotOne, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] using h'
  | wrap_01 w =>
    have h' := CyclicAdjSwap.interior_10 w []
    simpa only [PxqCycles.rotOne, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] using h'

theorem CyclicAdjSwap.rotL (s : Nat) {u v : List Bool} (h : CyclicAdjSwap u v) :
    CyclicAdjSwap (PxqCycles.rotL s u) (PxqCycles.rotL s v) := by
  have hu1 : 1 ≤ u.length := by cases h <;> (simp; try omega)
  have hv1 : 1 ≤ v.length := by rw [← h.length_eq]; exact hu1
  induction s with
  | zero => rw [rotL_zero, rotL_zero]; exact h
  | succ s ih =>
    rw [show s + 1 = s + 1 from rfl, ← rotL_add s 1 u, ← rotL_add s 1 v,
        ← rotOne_eq_rotL_one _ (by rw [rotL_length]; exact hu1),
        ← rotOne_eq_rotL_one _ (by rw [rotL_length]; exact hv1)]
    exact ih.rotOne

theorem CyclicSwapSteps.rotL (s : Nat) {k : Nat} {u v : List Bool} (h : CyclicSwapSteps k u v) :
    CyclicSwapSteps k (PxqCycles.rotL s u) (PxqCycles.rotL s v) := by
  induction h with
  | refl d => exact CyclicSwapSteps.refl _
  | step h1 _ ih => exact CyclicSwapSteps.step (h1.rotL s) ih

theorem CyclicSwapSteps.trans {k1 k2 : Nat} {u v w : List Bool}
    (h1 : CyclicSwapSteps k1 u v) (h2 : CyclicSwapSteps k2 v w) :
    CyclicSwapSteps (k1 + k2) u w := by
  induction h1 with
  | refl => simpa using h2
  | step ha _ ih => rw [Nat.succ_add]; exact CyclicSwapSteps.step ha (ih h2)

theorem CyclicSwapSteps.symm {k : Nat} {u v : List Bool} (h : CyclicSwapSteps k u v) :
    CyclicSwapSteps k v u := by
  induction h with
  | refl d => exact CyclicSwapSteps.refl d
  | step ha _ ih => exact ih.trans (CyclicSwapSteps.step ha.symm (CyclicSwapSteps.refl _))

private theorem oneIndicesAux_strictMono (off : Nat) (d : List Bool) :
    (oneIndicesAux off d).Pairwise (· < ·) ∧ ∀ x ∈ oneIndicesAux off d, off ≤ x := by
  induction d generalizing off with
  | nil => simp [oneIndicesAux]
  | cons b rest ih =>
    obtain ⟨hpw, hge⟩ := ih (off + 1)
    cases b with
    | false => exact ⟨hpw, fun x hx => Nat.le_trans (Nat.le_succ off) (hge x hx)⟩
    | true =>
      simp only [oneIndicesAux, List.pairwise_cons]
      refine ⟨⟨fun y hy => Nat.lt_of_lt_of_le (Nat.lt_succ_self off) (hge y hy), hpw⟩, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_succ off) (hge x hx')

private theorem pairwise_lt_getElem (xs : List Nat) (hpw : xs.Pairwise (· < ·)) :
    ∀ a b (hab : a < b) (hb : b < xs.length), xs[a]'(Nat.lt_trans hab hb) < xs[b]'hb := by
  induction xs with
  | nil => intro _ _ _ hb; simp at hb
  | cons x rest ih =>
    rw [List.pairwise_cons] at hpw; intro a b hab hb
    cases a with
    | zero =>
      cases b with | zero => omega | succ b' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        exact hpw.1 _ (List.getElem_mem (by simp at hb; omega))
    | succ a' =>
      cases b with | zero => omega | succ b' =>
        simp only [List.getElem_cons_succ]; exact ih hpw.2 a' b' (by omega) (by simp at hb; omega)

private theorem oneIndices_append_add (off : Nat) (d1 d2 : List Bool) :
    oneIndicesAux off (d1 ++ d2) = oneIndicesAux off d1 ++ oneIndicesAux (off + d1.length) d2 := by
  induction d1 generalizing off with
  | nil => simp [oneIndicesAux]
  | cons b rest ih =>
    cases b with
    | false =>
      change oneIndicesAux (off + 1) (rest ++ d2) = oneIndicesAux (off + 1) rest ++ oneIndicesAux (off + (rest.length + 1)) d2
      rw [ih (off + 1), Nat.add_assoc, Nat.add_comm 1 rest.length]
    | true =>
      change off :: oneIndicesAux (off + 1) (rest ++ d2) = off :: oneIndicesAux (off + 1) rest ++ oneIndicesAux (off + (rest.length + 1)) d2
      rw [List.cons_append, ih (off + 1), Nat.add_assoc, Nat.add_comm 1 rest.length]

private theorem l1DistNat_append (a1 a2 b1 b2 : List Nat) (hl : a1.length = b1.length) :
    l1DistNat (a1 ++ a2) (b1 ++ b2) = l1DistNat a1 b1 + l1DistNat a2 b2 := by
  induction a1 generalizing b1 with
  | nil => rw [List.length_eq_zero.mp hl.symm]; simp [l1DistNat]
  | cons x xs ih =>
    cases b1 with | nil => simp at hl | cons y ys =>
      change natAbsDiff x y + l1DistNat (xs ++ a2) (ys ++ b2) = natAbsDiff x y + l1DistNat xs ys + l1DistNat a2 b2
      rw [ih ys (by simp at hl; exact hl), Nat.add_assoc]

private theorem l1DistNat_eq_zero_iff (xs ys : List Nat) (hl : xs.length = ys.length) :
    l1DistNat xs ys = 0 ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => rw [List.length_eq_zero.mp hl.symm]; simp [l1DistNat]
  | cons x xs ih =>
    cases ys with | nil => simp at hl | cons y ys =>
      simp only [l1DistNat, natAbsDiff, List.cons.injEq]
      have hih := ih ys (by simp at hl; exact hl)
      constructor
      · intro h0
        have hxy : x = y := by by_cases hle : x ≤ y <;> simp [hle] at h0 <;> omega
        have htl : l1DistNat xs ys = 0 := by by_cases hle : x ≤ y <;> simp [hle] at h0 <;> omega
        exact ⟨hxy, hih.mp htl⟩
      · rintro ⟨rfl, rfl⟩; simp [hih.mpr rfl]

private theorem eq_of_oneIndices_eq (u v : List Bool) (hl : u.length = v.length)
    (hi : oneIndices u = oneIndices v) : u = v := by
  have haux : ∀ off (a b : List Bool), a.length = b.length →
      oneIndicesAux off a = oneIndicesAux off b → a = b := by
    intro off a; induction a generalizing off with
    | nil => intro b h _; exact (List.length_eq_zero.mp h.symm).symm
    | cons x xs ih =>
      intro b h heq; cases b with | nil => simp at h | cons y ys =>
        cases x <;> cases y
        · congr 1; exact ih (off + 1) ys (by simp at h; exact h) heq
        · exfalso; have hmem : off ∈ oneIndicesAux off (false :: xs) := by rw [heq]; exact List.mem_cons_self _ _
          have hge := (oneIndicesAux_strictMono (off + 1) xs).2 off hmem; omega
        · exfalso; have hmem : off ∈ oneIndicesAux off (false :: ys) := by rw [← heq]; exact List.mem_cons_self _ _
          have hge := (oneIndicesAux_strictMono (off + 1) ys).2 off hmem; omega
        · congr 1; exact ih (off + 1) ys (by simp at h; exact h) (List.cons.inj heq).2
  exact haux 0 u v hl hi

private theorem cyclicSwapSteps_of_l1Dist_step (d : Nat) (u v : List Bool)
    (hl : u.length = v.length) (ho : ones u = ones v)
    (hd : l1DistNat (oneIndices u) (oneIndices v) = d + 1)
    (hex : ∃ m < (oneIndices u).length, (oneIndices u)[m]! < (oneIndices v)[m]!) :
    ∃ u' : List Bool, CyclicAdjSwap u u' ∧ u'.length = v.length ∧ ones u' = ones v ∧
      l1DistNat (oneIndices u') (oneIndices v) = d := by
  let is : List Nat := oneIndices u; let js : List Nat := oneIndices v
  have hij_len : is.length = js.length := by dsimp [is, js]; rw [oneIndices_length, oneIndices_length, ho]
  -- Pick largest m with is[m]! < js[m]! constructively
  have hmax_ex : ∀ n : Nat, (∃ m < n, is[m]! < js[m]!) →
      ∃ m < n, is[m]! < js[m]! ∧ ∀ k : Nat, m < k → k < n → ¬ (is[k]! < js[k]!) := by
    intro n; induction n with
    | zero => rintro ⟨m, hm, _⟩; omega
    | succ n ih =>
      intro h
      by_cases hn : is[n]! < js[n]!
      · exact ⟨n, Nat.lt_succ_self n, hn, fun k h1 h2 => by omega⟩
      · have hprev : ∃ m < n, is[m]! < js[m]! := by
          obtain ⟨m, hm, hlt⟩ := h
          by_cases hmn : m = n
          · subst hmn; exact False.elim (hn hlt)
          · exact ⟨m, by omega, hlt⟩
        obtain ⟨m, hm, hlt, hmax⟩ := ih hprev
        exact ⟨m, by omega, hlt, fun k h1 h2 => by
          by_cases hkn : k = n
          · subst hkn; exact hn
          · exact hmax k h1 (by omega)⟩
  obtain ⟨m, hm, hlt_m, hmax_m⟩ := hmax_ex is.length hex
  have hm_j : m < js.length := by omega
  let pos := is[m]'hm
  have hpos_eq : is[m]! = pos := getElem!_pos is m hm
  have hjs_eq : js[m]! = js[m]'hm_j := getElem!_pos js m hm_j
  have hpos_lt_j : pos < js[m]'hm_j := by omega
  have hj_lt_u : js[m]'hm_j < u.length := by rw [hl]; exact (oneIndices_take_spec v m hm_j).1
  have hpos1_lt : pos + 1 < u.length := by omega
  have hu_pos : u[pos]'(by omega) = true := (oneIndices_take_spec u m hm).2.1
  have hu_pos1 : u[pos + 1]'hpos1_lt = false := by
    by_cases htrue : u[pos + 1]'hpos1_lt = true
    · exfalso
      -- Then ones (u.take (pos + 2)) = m + 2, so m + 1 < is.length and is[m + 1] = pos + 1!
      have htake1 := (oneIndices_take_spec u m hm).2.2.2
      have htake2 : ones (u.take (pos + 2)) = m + 2 := by
        have hstep : ∀ (w : List Bool) (k : Nat) (hk : k < w.length),
            ones (w.take (k + 1)) = ones (w.take k) + if w[k]'hk then 1 else 0 := by
          intro w; induction w with
          | nil => intro k hk; simp at hk
          | cons b bs ihw =>
            intro k hk; cases k with
            | zero => cases b <;> simp [ones]
            | succ k' => simp only [List.take_succ_cons, List.getElem_cons_succ]; cases b <;> simp [ones, ihw k' (by simp at hk; omega)] <;> omega
        rw [hstep u (pos + 1) hpos1_lt, htake1, htrue]; simp
      have hm1_lt : m + 1 < is.length := by
        have hle := ones_le_length (u.take (pos + 2))
        have h2 : ones (u.take (pos + 2)) ≤ ones u := by
          have : u = u.take (pos + 2) ++ u.drop (pos + 2) := (List.take_append_drop _ _).symm
          conv => rhs; rw [this, ones_append]
          exact Nat.le_add_right _ _
        dsimp [is]; rw [oneIndices_length]; omega
      have his_m1 : is[m + 1]'hm1_lt = pos + 1 := by
        have hpw := (oneIndicesAux_strictMono 0 u).1
        have hgt := pairwise_lt_getElem is hpw m (m + 1) (Nat.lt_succ_self m) hm1_lt
        have hspec1 := oneIndices_take_spec u (m + 1) hm1_lt
        by_cases hgt2 : pos + 1 < is[m + 1]'hm1_lt
        · have hle_o : ones (u.take (pos + 2)) ≤ ones (u.take (is[m + 1]'hm1_lt)) := by
            have hpref : u.take (pos + 2) = (u.take (is[m + 1]'hm1_lt)).take (pos + 2) := by
              rw [List.take_take, Nat.min_eq_left (by omega)]
            rw [hpref]
            have : u.take (is[m + 1]'hm1_lt) = (u.take (is[m + 1]'hm1_lt)).take (pos + 2) ++
                (u.take (is[m + 1]'hm1_lt)).drop (pos + 2) := (List.take_append_drop _ _).symm
            conv => rhs; rw [this, ones_append]
            exact Nat.le_add_right _ _
          rw [htake2, hspec1.2.2.1] at hle_o; omega
        · omega
      have hm1_j : m + 1 < js.length := by omega
      have hpw_v : List.Pairwise (· < ·) js := (oneIndicesAux_strictMono 0 v).1
      have hjm1_gt : js[m]'hm_j < js[m + 1]'hm1_j :=
        pairwise_lt_getElem js hpw_v m (m + 1) (Nat.lt_succ_self m) hm1_j
      have hlt_m1 : is[m + 1]! < js[m + 1]! := by
        rw [getElem!_pos is (m + 1) hm1_lt, getElem!_pos js (m + 1) hm1_j, his_m1]; omega
      exact hmax_m (m + 1) (Nat.lt_succ_self m) hm1_lt hlt_m1
    · cases hb : u[pos + 1]'hpos1_lt <;> simp_all
  -- Split u = d1 ++ [true, false] ++ d2
  let d1 := u.take pos; let d2 := u.drop (pos + 2)
  have hd1_len : d1.length = pos := by dsimp [d1]; rw [List.length_take]; exact Nat.min_eq_left (by omega)
  have hu_eq : u = d1 ++ [true, false] ++ d2 := by
    apply List.ext_getElem (by dsimp [d1, d2]; simp [List.length_append]; omega)
    intro k hk1 _
    by_cases hk : k < pos
    · rw [List.getElem_append_left (by simp [List.length_append, hd1_len]; omega), List.getElem_append_left (by omega), List.getElem_take]
    · by_cases hk0 : k = pos
      · rw [List.getElem_append_left (by simp [List.length_append, hd1_len]; omega), List.getElem_append_right (by omega)]
        simp only [hd1_len, hk0, Nat.sub_self, List.getElem_cons_zero]; exact hu_pos
      · by_cases hk1e : k = pos + 1
        · rw [List.getElem_append_left (by simp [List.length_append, hd1_len]; omega), List.getElem_append_right (by omega)]
          simp only [hd1_len, hk1e, show pos + 1 - pos = 1 by omega, List.getElem_cons_succ, List.getElem_cons_zero]; exact hu_pos1
        · rw [List.getElem_append_right (by simp [List.length_append, hd1_len]; omega), List.getElem_drop]
          congr 1; simp [List.length_append, hd1_len]; omega
  let u' := d1 ++ [false, true] ++ d2
  have hswap : CyclicAdjSwap u u' := by rw [hu_eq]; exact CyclicAdjSwap.interior_10 d1 d2
  have ho_d1 : (oneIndices d1).length = m := by rw [oneIndices_length]; exact (oneIndices_take_spec u m hm).2.2.1
  have his_split : oneIndices u = oneIndices d1 ++ [pos] ++ oneIndicesAux (pos + 2) d2 := by
    rw [hu_eq]; unfold oneIndices
    rw [List.append_assoc d1 [true, false] d2, oneIndices_append_add 0 d1 _, Nat.zero_add, hd1_len]
    simp [oneIndicesAux, List.append_assoc]
  have his'_split : oneIndices u' = oneIndices d1 ++ [pos + 1] ++ oneIndicesAux (pos + 2) d2 := by
    dsimp [u']; unfold oneIndices
    rw [List.append_assoc d1 [false, true] d2, oneIndices_append_add 0 d1 _, Nat.zero_add, hd1_len]
    simp [oneIndicesAux, List.append_assoc]
  -- Split js = js1 ++ [js[m]] ++ js2
  let js1 := js.take m; let js2 := js.drop (m + 1)
  have hjs1_len : js1.length = m := by dsimp [js1]; rw [List.length_take]; exact Nat.min_eq_left (by omega)
  let jm := js[m]'hm_j
  have hjs_split : js = js1 ++ [jm] ++ js2 := by
    apply List.ext_getElem (by dsimp [js1, js2]; simp [List.length_append]; try omega)
    intro k hk1 _
    by_cases hk : k < m
    · rw [List.getElem_append_left (by simp [List.length_append, hjs1_len]; omega), List.getElem_append_left (by omega), List.getElem_take]
    · by_cases hkm : k = m
      · subst hkm; rw [List.getElem_append_left (by simp [List.length_append, hjs1_len]), List.getElem_append_right (by omega)]
        simp [hjs1_len, jm]
      · rw [List.getElem_append_right (by simp [List.length_append, hjs1_len]; omega), List.getElem_drop]
        congr 1; simp [List.length_append, hjs1_len]; omega
  have hdist_u : l1DistNat (oneIndices u) js =
      l1DistNat (oneIndices d1) js1 + natAbsDiff pos jm + l1DistNat (oneIndicesAux (pos + 2) d2) js2 := by
    rw [his_split, hjs_split, l1DistNat_append _ _ _ _ (by simp [ho_d1, hjs1_len]),
        l1DistNat_append _ _ _ _ (by omega)]; simp [l1DistNat]
  have hdist_u' : l1DistNat (oneIndices u') js =
      l1DistNat (oneIndices d1) js1 + natAbsDiff (pos + 1) jm + l1DistNat (oneIndicesAux (pos + 2) d2) js2 := by
    rw [his'_split, hjs_split, l1DistNat_append _ _ _ _ (by simp [ho_d1, hjs1_len]),
        l1DistNat_append _ _ _ _ (by omega)]; simp [l1DistNat]
  have hstep_abs : natAbsDiff pos jm = natAbsDiff (pos + 1) jm + 1 := by
    unfold natAbsDiff; rw [if_pos (by omega), if_pos (by omega)]; omega
  refine ⟨u', hswap, by rw [← hswap.length_eq, hl], by rw [← hswap.ones_eq, ho], ?_⟩
  change l1DistNat (oneIndices u') js = d
  change l1DistNat (oneIndices u) js = d + 1 at hd
  omega

/-- Exact converse: `deltaCyc N r d ≤ k → InSwapNeighborhood k N r d`. -/
theorem deltaCyc_le_imp_inSwapNeighborhood (k N r : Nat) (d : List Bool)
    (hN : 1 ≤ N) (_hr : 1 ≤ r) (hrN : r < N)
    (hd_len : d.length = N) (hd_ones : ones d = r)
    (hle : deltaCyc N r d ≤ k) : InSwapNeighborhood k N r d := by
  have hsymm_l1 : ∀ xs ys : List Nat, l1DistNat xs ys = l1DistNat ys xs := by
    intro xs; induction xs with | nil => intro ys; cases ys <;> rfl | cons x xs ih =>
      intro ys; cases ys with | nil => rfl | cons y ys =>
        simp only [l1DistNat, natAbsDiff, ih ys]; by_cases h1 : x ≤ y <;> by_cases h2 : y ≤ x <;> simp [h1, h2] <;> omega
  have hdir : ∀ (dist : Nat) (u v : List Bool), u.length = v.length → ones u = ones v →
      l1DistNat (oneIndices u) (oneIndices v) = dist → CyclicSwapSteps dist u v := by
    intro dist; induction dist with
    | zero =>
      intro u v hl ho hd0
      have hieq := (l1DistNat_eq_zero_iff (oneIndices u) (oneIndices v) (by rw [oneIndices_length, oneIndices_length, ho])).mp hd0
      rw [eq_of_oneIndices_eq u v hl hieq]; exact CyclicSwapSteps.refl v
    | succ dist ih =>
      intro u v hl ho hd
      let is := oneIndices u; let js := oneIndices v
      have hij : is.length = js.length := by dsimp [is, js]; rw [oneIndices_length, oneIndices_length, ho]
      by_cases hnot1 : ∀ m < is.length, decide (is[m]! < js[m]!) = false
      · have hnot2 : ¬ ∀ m < js.length, decide (js[m]! < is[m]!) = false := by
          intro hall2
          have hieq : is = js := by
            apply List.ext_getElem hij; intro m hm1 hm2
            have h1 := hnot1 m hm1; have h2 := hall2 m hm2
            rw [getElem!_pos is m hm1, getElem!_pos js m hm2] at h1 h2
            by_cases hlt1 : is[m]'hm1 < js[m]'hm2
            · rw [decide_eq_true hlt1] at h1; exact False.elim (Bool.noConfusion h1)
            · by_cases hlt2 : js[m]'hm2 < is[m]'hm1
              · rw [decide_eq_true hlt2] at h2; exact False.elim (Bool.noConfusion h2)
              · omega
          have h0 := (l1DistNat_eq_zero_iff is js hij).mpr hieq
          change l1DistNat is js = dist + 1 at hd; omega
        obtain ⟨m, hm, hmt⟩ := exists_of_not_forall_range (fun m => decide (js[m]! < is[m]!)) js.length hnot2
        obtain ⟨v', hswap, hlen', ho', hd'⟩ := cyclicSwapSteps_of_l1Dist_step dist v u hl.symm ho.symm
          (by rw [hsymm_l1]; exact hd) ⟨m, hm, of_decide_eq_true hmt⟩
        exact (CyclicSwapSteps.step hswap (ih v' u hlen' ho' hd')).symm
      · obtain ⟨m, hm, hmt⟩ := exists_of_not_forall_range (fun m => decide (is[m]! < js[m]!)) is.length hnot1
        obtain ⟨u', hswap, hlen', ho', hd'⟩ := cyclicSwapSteps_of_l1Dist_step dist u v hl ho hd ⟨m, hm, of_decide_eq_true hmt⟩
        exact CyclicSwapSteps.step hswap (ih u' v hlen' ho' hd')
  -- Extract minimizing rotations (s1, s2) via foldl search (constructive!)
  let ds := dStar N r
  let rotsD := (List.range N).map fun s1 => oneIndices (rotL s1 d)
  let rotsS := (List.range N).map fun s2 => oneIndices (rotL s2 ds)
  let Q : Nat → Bool := fun pair =>
    let s1 := pair / N; let s2 := pair % N
    decide (l1DistNat (oneIndices (rotL s1 d)) (oneIndices (rotL s2 ds)) ≤ k)
  -- Since deltaCyc N r d ≤ k, find (s1, s2) by checking deltaCyc minimum
  have hex_pair : ∃ s1 < N, ∃ s2 < N, l1DistNat (oneIndices (rotL s1 d)) (oneIndices (rotL s2 ds)) ≤ k := by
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
            · by_cases hm : acc0 ≤ l1DistNat a y
              · right; rw [h0, Nat.min_eq_left hm]
              · left; exact ⟨y, List.mem_cons_self _ _, by rw [h0, Nat.min_eq_right (by omega)]; exact Nat.le_refl _⟩
        cases rest with
        | nil =>
          rcases hinner rotsS init with ⟨y, hy, hle'⟩ | h0
          · exact Or.inl ⟨a, List.mem_cons_self _ _, y, hy, hle'⟩
          · exact Or.inr h0
        | cons _ _ =>
          rcases ih (f init a) (by simp) with ⟨x1, hx1, x2, hx2, hlex⟩ | hrest0
          · exact Or.inl ⟨x1, List.mem_cons_of_mem _ hx1, x2, hx2, hlex⟩
          · rcases hinner rotsS init with ⟨y, hy, hle'⟩ | h0
            · exact Or.inl ⟨a, List.mem_cons_self _ _, y, hy, by rw [hrest0]; exact hle'⟩
            · right; change f init a = init at h0; rw [h0] at hrest0 ⊢; exact hrest0
    have hne : rotsD ≠ [] := by intro h0; have := congrArg List.length h0; simp [rotsD] at this; omega
    have hdist_ex : ∃ is1 ∈ rotsD, ∃ is2 ∈ rotsS, l1DistNat is1 is2 ≤ deltaCyc N r d := by
      rcases hmem_fold rotsD (N * r) hne with hok | hinit
      · exact hok
      · refine ⟨oneIndices (rotL 0 d), List.mem_map.mpr ⟨0, List.mem_range.mpr hN, rfl⟩,
          oneIndices (rotL 0 ds), List.mem_map.mpr ⟨0, List.mem_range.mpr hN, rfl⟩, ?_⟩
        change l1DistNat _ _ ≤ rotsD.foldl f (N * r); rw [hinit]
        have hb : ∀ (xs ys : List Nat) (r0 : Nat), xs.length = r0 → ys.length = r0 →
            (∀ x ∈ xs, x < N) → (∀ y ∈ ys, y < N) → l1DistNat xs ys ≤ N * r0 := by
          intro xs; induction xs with
          | nil => intro ys r0 hxl _ _ _; simp at hxl; subst hxl; rw [Nat.mul_zero]; cases ys <;> exact Nat.le_refl 0
          | cons x xs' ihx =>
            intro ys r0 hxl hyl hbx hby; cases ys with | nil => simp at hxl hyl; omega | cons y ys' =>
              cases r0 with | zero => simp at hxl | succ r'' =>
                simp only [List.length_cons] at hxl hyl
                have hxN := hbx x (List.mem_cons_self _ _); have hyN := hby y (List.mem_cons_self _ _)
                have hrec := ihx ys' r'' (by omega) (by omega) (fun z hz => hbx z (List.mem_cons_of_mem _ hz)) (fun z hz => hby z (List.mem_cons_of_mem _ hz))
                simp only [l1DistNat, natAbsDiff, Nat.mul_succ, Nat.add_comm (N * r'') N]
                by_cases hxy : x ≤ y <;> simp [hxy] <;> omega
        have hlt_m : ∀ (w : List Bool), w.length = N → ∀ x ∈ oneIndices w, x < N := by
          intro w hw x hx; obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hx; rw [← hi_eq]; have := (oneIndices_take_spec w i hi_lt).1; omega
        exact hb _ _ r (by rw [oneIndices_length, ones_rotL, hd_ones]) (by rw [oneIndices_length, ones_rotL, dStar_ones N r hN (by omega)])
          (hlt_m _ (by rw [rotL_length, hd_len])) (hlt_m _ (by rw [rotL_length, dStar_length]))
    obtain ⟨is1, his1, is2, his2, hd0⟩ := hdist_ex
    rcases List.mem_map.mp his1 with ⟨s1, hs1, rfl⟩
    rcases List.mem_map.mp his2 with ⟨s2, hs2, rfl⟩
    exact ⟨s1, List.mem_range.mp hs1, s2, List.mem_range.mp hs2, Nat.le_trans hd0 hle⟩
  obtain ⟨s1, hs1, s2, hs2, hdist_le⟩ := hex_pair
  let k' := l1DistNat (oneIndices (rotL s2 ds)) (oneIndices (rotL s1 d))
  have hk'_le : k' ≤ k := by dsimp [k']; rw [hsymm_l1]; exact hdist_le
  have hsteps := hdir k' (rotL s2 ds) (rotL s1 d) (by rw [rotL_length, rotL_length, dStar_length, hd_len])
    (by rw [ones_rotL, ones_rotL, dStar_ones N r hN (by omega), hd_ones]) rfl
  let s1_inv := (N - s1) % N
  have hinv_rot : rotL s1_inv (rotL s1 d) = d := by
    rw [rotL_add, ← rotL_mod (s1 + s1_inv) d, hd_len]
    have hm : (s1 + s1_inv) % N = 0 := by
      dsimp [s1_inv]; by_cases h0 : s1 = 0
      · subst h0; simp
      · rw [Nat.mod_eq_of_lt (by omega : N - s1 < N), show s1 + (N - s1) = N by omega, Nat.mod_self]
    rw [hm, rotL_zero]
  have hsteps_rot := hsteps.rotL s1_inv
  rw [hinv_rot, rotL_add, ← rotL_mod (s2 + s1_inv) ds, dStar_length] at hsteps_rot
  exact ⟨(s2 + s1_inv) % N, Nat.mod_lt _ hN, k', hk'_le, hsteps_rot⟩

/-- Exact equivalence `InSwapNeighborhood k N r d ↔ deltaCyc N r d ≤ k` (constructive). -/
theorem inSwapNeighborhood_iff_deltaCyc_le {k N r : Nat} {d : List Bool}
    (hN : 1 ≤ N) (hr : 1 ≤ r) (hrN : r < N) (hd_len : d.length = N) (hd_ones : ones d = r) :
    InSwapNeighborhood k N r d ↔ deltaCyc N r d ≤ k :=
  ⟨inSwapNeighborhood_imp_deltaCyc_le k N r d hN hr hrN hd_len hd_ones,
   deltaCyc_le_imp_inSwapNeighborhood k N r d hN hr hrN hd_len hd_ones⟩

/-- Scaled minimal-period reduction for `InSwapNeighborhood` (`W0 ∈ InSwapNeighborhood (k / q) p r'`). -/
theorem swapNeighborhood_minimal_period_reduction_scaled (k q p r' : Nat) (W0 : List Bool)
    (hq : 1 ≤ q) (hp : 1 ≤ p) (hr' : 1 ≤ r') (hr'p : r' < p)
    (hW0_len : W0.length = p) (hW0_ones : ones W0 = r')
    (hnb : InSwapNeighborhood k (q * p) (q * r') (repeatWord q W0)) :
    ∃ k0 : Nat, q * k0 ≤ k ∧ InSwapNeighborhood k0 p r' W0 := by
  have hqdc := swapNeighborhood_minimal_period_deltaCyc_scaled k q p r' W0 hq hp hr' hr'p hW0_len hW0_ones hnb
  exact ⟨deltaCyc p r' W0, hqdc, deltaCyc_le_imp_inSwapNeighborhood _ p r' W0 hp hr' hr'p hW0_len hW0_ones (Nat.le_refl _)⟩

/-! ## Section 2: Universal Generalized Theorem T5 (`L^1` Swap Ball `Θ(r^{2/3})`) -/

/-- **Universal Generalized Theorem T5 (Parametric Core)**:
    For ANY coprime `2 ≤ a < b`, ANY `d ≥ 1`, ANY primitive `(a, b, d)`-cycle `(W, x)` with `8 ≤ r`,
    ANY denominator factor `F` and exponent envelope `M` such that:
      `a^(N - 1) ≤ F * (a^N - b^r)` and `a^2 * F * d * r < b^M`,
    letting `A3 = (M + 3) / 3` and `c = natCbrt (2 * r)`:
      NO cycle exists in `InSwapNeighborhood k N r` with `A3 < c` and `k ≤ (c - A3)^2 / 2 - 1`.
    Notice the leading radius `2^{-1/3} r^{2/3}` is **100% universal across all `(a, b, d)`**! -/
theorem theorem_T5_param_ab {a b d N r F M k : Nat} {W : List Bool} {x : Nat → Nat}
    (ha : 2 ≤ a) (hab : a < b) (hd : 1 ≤ d) (hcop : Nat.gcd a b = 1)
    (hr8 : 8 ≤ r) (hcyc : IsAbCycle a b d N W x) (hones : ones W = r)
    (hprim : ∀ i j, i < j → j < N → x i ≠ x j)
    (hF : a ^ (N - 1) ≤ F * (a ^ N - b ^ r))
    (hM : a ^ 2 * F * d * r < b ^ M)
    (hA3 : (M + 3) / 3 + 1 < natCbrt (2 * r))
    (hk : k ≤ (natCbrt (2 * r) - (M + 3) / 3) ^ 2 / 2 - 1)
    (hnb : InSwapNeighborhood k N r W) : False := by
  have hb : 2 ≤ b := by omega
  have hba : b ^ r < a ^ N := by rw [← hones]; exact ab_cycle_growth_bound hcyc (by omega) (by omega) hd (by omega)
  have hrN : r < N := by
    have har : a ^ r < a ^ N := Nat.lt_trans (pow_lt_pow_left_gen hab (by omega)) hba
    by_cases hlt : r < N; · exact hlt
    · exfalso; have := Nat.pow_le_pow_right (by omega : 1 ≤ a) (by omega : N ≤ r); omega
  let A3 := (M + 3) / 3
  let c := natCbrt (2 * r)
  let u := c - A3
  have hu2 : 2 ≤ u := by dsimp [u, c, A3]; omega
  have hM3 : M + 1 ≤ 3 * A3 := by dsimp [A3]; omega
  have hc3 : c ^ 3 ≤ 2 * r := (natCbrt_spec (2 * r)).1
  have h2k_le_u2 : 2 * (k + 1) ≤ u ^ 2 := by
    have hdiv_le : 2 * (u ^ 2 / 2) ≤ u ^ 2 := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self (u ^ 2) 2
    have hge2 : 2 ≤ u ^ 2 := Nat.le_trans (by decide) (Nat.pow_le_pow_left hu2 2)
    have hk' : k ≤ u ^ 2 / 2 - 1 := hk
    have hk1 : k + 1 ≤ u ^ 2 / 2 := by omega
    omega
  have hprod_le_r : (k + 1) * (M + 1 + natSqrt (2 * k)) ≤ r := by
    have hs_lt : natSqrt (2 * k) < u := lt_natSqrt_of_lt_sq (by omega : 2 * k < u ^ 2)
    have hcube : u ^ 2 * (u + 3 * A3) ≤ (u + A3) ^ 3 := by
      have hsq : (u + A3) ^ 2 = u ^ 2 + 2 * A3 * u + A3 ^ 2 := by
        rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, ← Nat.pow_two u, ← Nat.pow_two A3]
        have hcomm : u * A3 = A3 * u := Nat.mul_comm u A3
        rw [hcomm, show 2 * A3 * u = A3 * u + A3 * u by rw [Nat.mul_assoc, Nat.two_mul]]; omega
      have hexp : (u + A3) ^ 3 = u ^ 3 + 3 * A3 * u ^ 2 + 3 * A3 ^ 2 * u + A3 ^ 3 := by
        rw [Nat.pow_succ (u + A3) 2, hsq, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
        have h1 : u ^ 2 * u = u ^ 3 := (Nat.pow_succ u 2).symm
        have h2 : A3 ^ 2 * A3 = A3 ^ 3 := (Nat.pow_succ A3 2).symm
        have h3 : u ^ 2 * A3 = A3 * u ^ 2 := Nat.mul_comm _ _
        have h4 : 2 * A3 * u * u = 2 * A3 * u ^ 2 := by rw [Nat.pow_two]; ac_rfl
        have h5 : 2 * A3 * u * A3 = 2 * A3 ^ 2 * u := by rw [Nat.pow_two]; ac_rfl
        have h6 : 3 * A3 * u ^ 2 = 2 * A3 * u ^ 2 + A3 * u ^ 2 := by
          rw [show (3 : Nat) = 2 + 1 by rfl, Nat.add_mul, Nat.add_mul, Nat.one_mul]
        have h7 : 3 * A3 ^ 2 * u = A3 ^ 2 * u + 2 * A3 ^ 2 * u := by
          rw [show (3 : Nat) = 1 + 2 by rfl, Nat.add_mul, Nat.add_mul, Nat.one_mul]
        rw [h1, h2, h3, h4, h5, h6, h7]; omega
      have hmul : u ^ 2 * (u + 3 * A3) = u ^ 3 + 3 * A3 * u ^ 2 := by
        rw [Nat.mul_add, ← Nat.pow_succ, Nat.mul_comm (u ^ 2) (3 * A3)]
      omega
    have h1 : 2 * ((k + 1) * (M + 1 + natSqrt (2 * k))) ≤ u ^ 2 * (u + 3 * A3) := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul h2k_le_u2 (by omega)
    have h2 : (u + A3) ^ 3 = c ^ 3 := by dsimp [u]; rw [Nat.sub_add_cancel (by omega)]
    omega
  have h2k3_le_N : 2 * k + 3 ≤ N := by
    by_cases hu3 : u ≤ 3
    · have hu2 : u ^ 2 ≤ 9 := Nat.pow_le_pow_left hu3 2
      omega
    · have hu4 : 4 ≤ u := by omega
      have h4u2 : 4 * u ^ 2 ≤ c ^ 3 := by
        have h1 : 4 * u ^ 2 ≤ u ^ 3 := by
          rw [Nat.pow_succ u 2, Nat.mul_comm (u ^ 2) u]; exact Nat.mul_le_mul_right _ hu4
        have h2 : u ^ 3 ≤ c ^ 3 := Nat.pow_le_pow_left (by dsimp [u]; omega) 3
        omega
      omega
  let L := (N - 1) / (k + 1) - 1
  have hL1 : 1 ≤ L := by
    have hdiv : 2 ≤ (N - 1) / (k + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    dsimp [L]; omega
  have hLN : L ≤ N := by dsimp [L]; exact Nat.le_trans (Nat.sub_le _ 1) (Nat.le_trans (Nat.div_le_self _ _) (Nat.sub_le _ 1))
  have hN_le : N ≤ (k + 1) * (L + 2) := by
    have hdm := Nat.div_add_mod (N - 1) (k + 1)
    have hml := Nat.mod_lt (N - 1) (by omega : 0 < k + 1)
    have hL2 : L + 2 = (N - 1) / (k + 1) + 1 := by dsimp [L]; omega
    rw [hL2, Nat.mul_add, Nat.mul_one]; omega
  have hcomp_lt : cycComplexity W L < N := by
    have hc_le := cycComplexity_inSwapNeighborhood_le k N r L W (by omega) hrN hnb hL1 hLN
    have hL1_eq : L + 1 = (N - 1) / (k + 1) := by dsimp [L]; omega
    have hmul_le : (k + 1) * (L + 1) ≤ N - 1 := by rw [hL1_eq]; exact Nat.mul_div_le (N - 1) (k + 1)
    omega
  have hdef : deficitMinus W ≤ 1 + natSqrt (2 * k) :=
    deficitMinus_inSwapNeighborhood_sqrt_le k N r W (by omega) hrN hnb
  -- Base-independent exponent comparison: (b^(M + 1 + natSqrt(2k)))^(k+1) ≤ b^r < a^N ≤ (a^(L+2))^(k+1)
  have hpow_lt : (b ^ (M + 1 + natSqrt (2 * k))) ^ (k + 1) < (a ^ (L + 2)) ^ (k + 1) := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (M + 1 + natSqrt (2 * k)), Nat.mul_comm (L + 2)]
    exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hprod_le_r)
      (Nat.lt_of_lt_of_le hba (Nat.pow_le_pow_right (by omega) hN_le))
  have hroot_lt : b ^ (M + 1 + natSqrt (2 * k)) < a ^ (L + 2) := lt_of_pow_lt_pow_left (by omega) hpow_lt
  have hL_cde : F * d * r * b ^ (deficitMinus W) < a ^ L := by
    have h1 : a ^ 2 * (F * d * r * b ^ (deficitMinus W)) < a ^ 2 * a ^ L := by
      calc a ^ 2 * (F * d * r * b ^ (deficitMinus W))
          = (a ^ 2 * F * d * r) * b ^ (deficitMinus W) := by ac_rfl
        _ < b ^ M * b ^ (deficitMinus W) := Nat.mul_lt_mul_of_pos_right hM (Nat.pow_pos (by omega))
        _ = b ^ (M + deficitMinus W) := (Nat.pow_add b M _).symm
        _ ≤ b ^ (M + 1 + natSqrt (2 * k)) := Nat.pow_le_pow_right (by omega) (by omega)
        _ < a ^ (L + 2) := hroot_lt
        _ = a ^ 2 * a ^ L := by rw [Nat.add_comm L 2, Nat.pow_add]
    exact Nat.lt_of_mul_lt_mul_left h1
  have hfull := theorem_CDE_param_ab ha hb hd hcop (by omega) hrN hcyc hones hprim hF hL_cde
  omega

/-- **Universal Generalized Theorem T5 (Off-Band Unconditional `F = 1`, Zero Diophantine Assumptions)**:
    When `a * b^r ≤ a^N`, `F = 1`, so `a^2 * d * r < b^M` with `M = 2 + bitLen d + bitLen r + 1`
    (since `a^2 < b^2`, `d < 2^(bitLen d) < b^(bitLen d)`, `r < b^(bitLen r)`!). -/
theorem theorem_T5_offband_ab {a b d N r k : Nat} {W : List Bool} {x : Nat → Nat}
    (ha : 2 ≤ a) (hab : a < b) (hd : 1 ≤ d) (hcop : Nat.gcd a b = 1)
    (hr8 : 8 ≤ r) (hcyc : IsAbCycle a b d N W x) (hones : ones W = r)
    (hprim : ∀ i j, i < j → j < N → x i ≠ x j)
    (hoff : a * b ^ r ≤ a ^ N)
    (hA3 : (2 + bitLen d + bitLen r + 3) / 3 + 1 < natCbrt (2 * r))
    (hk : k ≤ (natCbrt (2 * r) - (2 + bitLen d + bitLen r + 3) / 3) ^ 2 / 2 - 1)
    (hnb : InSwapNeighborhood k N r W) : False := by
  have hN1 : 1 ≤ N := hcyc.pos_len
  have hpowN : a ^ N = a * a ^ (N - 1) := by
    conv => lhs; rw [show N = (N - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hbr_le : b ^ r ≤ a ^ (N - 1) := Nat.le_of_mul_le_mul_left (by rw [← hpowN]; exact hoff) (by omega)
  have hF : a ^ (N - 1) ≤ 1 * (a ^ N - b ^ r) := by
    rw [Nat.one_mul, hpowN]; have := Nat.mul_le_mul_right (a ^ (N - 1)) ha; omega
  have hM : a ^ 2 * 1 * d * r < b ^ (2 + bitLen d + bitLen r) := by
    have ha2 : a ^ 2 < b ^ 2 := pow_lt_pow_left_gen hab (by decide)
    have hd_lt : d < b ^ bitLen d := Nat.lt_of_lt_of_le ((bitLen_spec d).2 hd).2 (Nat.pow_le_pow_left (by omega : 2 ≤ b) _)
    have hr_lt : r < b ^ bitLen r := Nat.lt_of_lt_of_le ((bitLen_spec r).2 (by omega)).2 (Nat.pow_le_pow_left (by omega : 2 ≤ b) _)
    rw [Nat.mul_one, Nat.pow_add, Nat.pow_add]
    have h1 : a ^ 2 * d < b ^ 2 * b ^ bitLen d :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ha2 (by omega)) (Nat.mul_le_mul_left _ (Nat.le_of_lt hd_lt))
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (by omega)) (Nat.mul_le_mul_left _ (Nat.le_of_lt hr_lt))
  exact theorem_T5_param_ab ha hab hd hcop hr8 hcyc hones hprim hF hM (by omega) hk hnb

/-- Clean universal polynomial-measure exponent envelope for `a^2 * (C * N^μ) * d * r < b^M`:
    In the critical band `b^r < a^N < a * b^r`, we have `N ≤ (bitLen b + 1) * r` (in fact `N ≤ bitLen b * r + 1`),
    so `bitLen N ≤ bitLen (bitLen b + 1) + bitLen r` and `a^2 * C * N^μ * d * r < b^M` with
    `M = 2 + bitLen C + bitLen d + (μ + 1) * (bitLen (bitLen b + 1) + bitLen r)`! -/
private theorem crit_N_le_bitLen_mul_r {a b N r : Nat} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hr : 1 ≤ r) (hcrit : a ^ N < a * b ^ r) : N ≤ bitLen b * r := by
  have hb_lt : b < a ^ bitLen b :=
    Nat.lt_of_lt_of_le ((bitLen_spec b).2 (by omega)).2 (Nat.pow_le_pow_left ha _)
  have hbr_lt : b ^ r < a ^ (bitLen b * r) := by
    rw [Nat.pow_mul]; exact pow_lt_pow_left_gen hb_lt hr
  have haN_lt : a ^ N < a ^ (bitLen b * r + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.lt_of_lt_of_le hcrit (Nat.mul_le_mul_left a (Nat.le_of_lt hbr_lt))
  by_cases hle : N ≤ bitLen b * r
  · exact hle
  · exfalso; have := Nat.pow_le_pow_right (by omega : 1 ≤ a) (by omega : bitLen b * r + 1 ≤ N); omega

/-- Uniform T5 exponent envelope under `LogABIrrationalityMeasure a b μ C`. -/
def M_T5_gen (b d μ C r : Nat) : Nat :=
  2 + bitLen C + bitLen d + μ * (bitLen (bitLen b) + bitLen r) + bitLen r

/-- **Universal Generalized Theorem T5 under `LogABIrrationalityMeasure a b μ C` (Primitive)**:
    For ANY coprime `2 ≤ a < b`, ANY `d ≥ 1`, and ANY polynomial irrationality measure `(μ, C)`:
    NO primitive `(a, b, d)`-cycle exists in `InSwapNeighborhood k N r` for `8 ≤ r` and
    `k ≤ (natCbrt (2 * r) - (M_T5_gen b d μ C r + 3) / 3)^2 / 2 - 1`. -/
theorem theorem_T5_irrationality_ab {a b d μ C N r k : Nat} {W : List Bool} {x : Nat → Nat}
    (hlog : LogABIrrationalityMeasure a b μ C) (hab : a < b) (hd : 1 ≤ d)
    (hr8 : 8 ≤ r) (hcyc : IsAbCycle a b d N W x) (hones : ones W = r)
    (hprim : ∀ i j, i < j → j < N → x i ≠ x j)
    (hA3 : (M_T5_gen b d μ C r + 3) / 3 + 1 < natCbrt (2 * r))
    (hk : k ≤ (natCbrt (2 * r) - (M_T5_gen b d μ C r + 3) / 3) ^ 2 / 2 - 1)
    (hnb : InSwapNeighborhood k N r W) : False := by
  obtain ⟨ha, hb, hcop, hC1, hmeas⟩ := hlog
  have hba : b ^ r < a ^ N := by rw [← hones]; exact ab_cycle_growth_bound hcyc (by omega) (by omega) hd (by omega)
  have hN2 : 2 ≤ N := by
    have har : a ^ r < a ^ N := Nat.lt_trans (pow_lt_pow_left_gen hab (by omega)) hba
    by_cases h2 : 2 ≤ N; · exact h2
    · exfalso; have := Nat.pow_le_pow_right (by omega : 1 ≤ a) (by omega : N ≤ r); omega
  by_cases hoff : a * b ^ r ≤ a ^ N
  · have hM_mono : 2 + bitLen d + bitLen r ≤ M_T5_gen b d μ C r := by unfold M_T5_gen; omega
    have hA_mono : (2 + bitLen d + bitLen r + 3) / 3 ≤ (M_T5_gen b d μ C r + 3) / 3 := nat_div_mono (by omega)
    have hk' : k ≤ (natCbrt (2 * r) - (2 + bitLen d + bitLen r + 3) / 3) ^ 2 / 2 - 1 := by
      have hsub := Nat.pow_le_pow_left (by omega : natCbrt (2 * r) - (M_T5_gen b d μ C r + 3) / 3 ≤
          natCbrt (2 * r) - (2 + bitLen d + bitLen r + 3) / 3) 2
      have hdiv := nat_div_mono (d := 2) hsub; omega
    exact theorem_T5_offband_ab ha hab hd hcop hr8 hcyc hones hprim hoff (by omega) hk' hnb
  · have hcrit : a ^ N < a * b ^ r := by omega
    have hN_ub : N ≤ bitLen b * r := crit_N_le_bitLen_mul_r ha hb (by omega) hcrit
    have hF_full := hmeas N r hN2 (by omega) hba
    have hF : a ^ (N - 1) ≤ (C * N ^ μ) * (a ^ N - b ^ r) :=
      Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega : N - 1 ≤ N)) hF_full
    have hbl_b : 1 ≤ bitLen b := by
      have hlt := ((bitLen_spec b).2 (by omega)).2
      by_cases h0 : bitLen b = 0
      · rw [h0] at hlt; simp at hlt; omega
      · omega
    have hN_lt_pow : N < b ^ (bitLen (bitLen b) + bitLen r) := by
      have h1 : bitLen b < b ^ bitLen (bitLen b) :=
        Nat.lt_of_lt_of_le ((bitLen_spec (bitLen b)).2 hbl_b).2 (Nat.pow_le_pow_left (by omega : 2 ≤ b) _)
      have h2 : r < b ^ bitLen r :=
        Nat.lt_of_lt_of_le ((bitLen_spec r).2 (by omega)).2 (Nat.pow_le_pow_left (by omega : 2 ≤ b) _)
      rw [Nat.pow_add]
      exact Nat.lt_of_le_of_lt hN_ub
        (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (by omega)) (Nat.mul_le_mul_left _ (Nat.le_of_lt h2)))
    have hM_lt : a ^ 2 * (C * N ^ μ) * d * r < b ^ M_T5_gen b d μ C r := by
      have ha2 : a ^ 2 < b ^ 2 := pow_lt_pow_left_gen hab (by decide)
      have hC_lt : C < b ^ bitLen C := Nat.lt_of_lt_of_le ((bitLen_spec C).2 hC1).2 (Nat.pow_le_pow_left (by omega : 2 ≤ b) _)
      have hd_lt : d < b ^ bitLen d := Nat.lt_of_lt_of_le ((bitLen_spec d).2 hd).2 (Nat.pow_le_pow_left (by omega : 2 ≤ b) _)
      have hr_lt : r < b ^ bitLen r := Nat.lt_of_lt_of_le ((bitLen_spec r).2 (by omega)).2 (Nat.pow_le_pow_left (by omega : 2 ≤ b) _)
      have hNmu : N ^ μ ≤ b ^ (μ * (bitLen (bitLen b) + bitLen r)) := by
        rw [Nat.mul_comm μ, Nat.pow_mul]; exact Nat.pow_le_pow_left (Nat.le_of_lt hN_lt_pow) μ
      unfold M_T5_gen
      rw [Nat.pow_add, Nat.pow_add, Nat.pow_add, Nat.pow_add]
      have h1 : a ^ 2 * C < b ^ 2 * b ^ bitLen C :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ha2 hC1) (Nat.mul_le_mul_left _ (Nat.le_of_lt hC_lt))
      have h2 : a ^ 2 * C * d < b ^ 2 * b ^ bitLen C * b ^ bitLen d :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 hd) (Nat.mul_le_mul_left _ (Nat.le_of_lt hd_lt))
      have h3 : a ^ 2 * C * d * N ^ μ < b ^ 2 * b ^ bitLen C * b ^ bitLen d * b ^ (μ * (bitLen (bitLen b) + bitLen r)) :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h2 (Nat.pow_pos (by omega))) (Nat.mul_le_mul_left _ hNmu)
      have h4 : a ^ 2 * C * d * N ^ μ * r < b ^ 2 * b ^ bitLen C * b ^ bitLen d * b ^ (μ * (bitLen (bitLen b) + bitLen r)) * b ^ bitLen r :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h3 (by omega)) (Nat.mul_le_mul_left _ (Nat.le_of_lt hr_lt))
      have hre : a ^ 2 * (C * N ^ μ) * d * r = a ^ 2 * C * d * N ^ μ * r := by ac_rfl
      rw [hre]; exact h4
    exact theorem_T5_param_ab ha hab hd hcop hr8 hcyc hones hprim hF hM_lt (by omega) hk hnb

/-- If `Nat.gcd p0 r0 = 1`, then every common divisor `q` of `g * p0` and `g * r0` divides `g`. -/
private theorem dvd_of_common_divisor_coprime {g p0 r0 q p r' : Nat}
    (hcop : Nat.gcd p0 r0 = 1) (hN : g * p0 = q * p) (hr : g * r0 = q * r') :
    q ∣ g := by
  obtain ⟨u, v, huv⟩ := bezout_gcd p0 r0
  rw [hcop] at huv
  have hN_I : (g : Int) * (p0 : Int) = (q : Int) * (p : Int) := by exact_mod_cast hN
  have hr_I : (g : Int) * (r0 : Int) = (q : Int) * (r' : Int) := by exact_mod_cast hr
  have hI : (g : Int) = (q : Int) * (u * (p : Int) + v * (r' : Int)) := by
    have h1 : (g : Int) * (u * (p0 : Int) + v * (r0 : Int)) = (g : Int) := by
      rw [huv, show ((1 : Nat) : Int) = 1 from rfl, Int.mul_one]
    rw [Int.mul_add] at h1
    have t1 : (g : Int) * (u * (p0 : Int)) = u * ((g : Int) * (p0 : Int)) := by ac_rfl
    have t2 : (g : Int) * (v * (r0 : Int)) = v * ((g : Int) * (r0 : Int)) := by ac_rfl
    rw [t1, t2, hN_I, hr_I] at h1
    rw [Int.mul_add]
    have s1 : (q : Int) * (u * (p : Int)) = u * ((q : Int) * (p : Int)) := by ac_rfl
    have s2 : (q : Int) * (v * (r' : Int)) = v * ((q : Int) * (r' : Int)) := by ac_rfl
    rw [s1, s2, h1]
  exact Int.ofNat_dvd.mp ⟨u * (p : Int) + v * (r' : Int), hI⟩

private theorem bitLen_eq_of_bounds_mbs {n k : Nat} (hk : 1 ≤ k)
    (hlo : 2 ^ (k - 1) ≤ n) (hhi : n < 2 ^ k) : bitLen n = k := by
  have hpos : 1 ≤ n := Nat.le_trans (Nat.pow_pos (by decide)) hlo
  obtain ⟨hbl_lo, hbl_hi⟩ := (bitLen_spec n).2 hpos
  have h1 : bitLen n - 1 ≤ k - 1 := by
    by_cases h : bitLen n - 1 ≤ k - 1
    · exact h
    · exfalso
      have hpow : 2 ^ k ≤ 2 ^ (bitLen n - 1) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      omega
  have h2 : k ≤ bitLen n := by
    by_cases h : k ≤ bitLen n
    · exact h
    · exfalso
      have hpow : 2 ^ bitLen n ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      omega
  omega

/-- **Non-Primitive Generalized Theorem T5**:
    For ANY (not necessarily primitive) `(a, b, d)`-cycle with `¬ (a ∣ d)` and `LogABIrrationalityMeasure a b μ C`,
    if every common divisor `q` of `N` and `r` (`N = q * p`, `r = q * r'`, i.e., `q ∣ gcd(N, r)`) satisfies the
    T5 threshold `8 ≤ r'` and `k / q ≤ (natCbrt (2 * r') - (M_T5_gen b d μ C r' + 3) / 3)^2 / 2 - 1`,
    then NO such cycle exists. -/
theorem theorem_T5_nonprimitive_ab {a b d μ C N r k : Nat} {W : List Bool} {x : Nat → Nat}
    (hlog : LogABIrrationalityMeasure a b μ C) (hab : a < b) (hd : 1 ≤ d) (hnd_ad : ¬ (a ∣ d))
    (hr : 1 ≤ r) (hrN : r < N) (hcyc : IsAbCycle a b d N W x) (hones : ones W = r)
    (hsub : ∀ q p r' : Nat, 1 ≤ q → N = q * p → r = q * r' →
      8 ≤ r' ∧ (M_T5_gen b d μ C r' + 3) / 3 + 1 < natCbrt (2 * r') ∧
      k / q ≤ (natCbrt (2 * r') - (M_T5_gen b d μ C r' + 3) / 3) ^ 2 / 2 - 1)
    (hnb : InSwapNeighborhood k N r W) : False := by
  obtain ⟨p, r', q, W0, hr'1, hr'p, hq1, hN_eq, hr_eq, hW_rep, hW0_len, hW0_ones, hcyc0, hprim0⟩ :=
    ab_cycle_minimal_period_reduction hlog.1 hnd_ad hr hrN hcyc hones
  rw [hN_eq, hr_eq, hW_rep] at hnb
  obtain ⟨k0, hqk0, hnb0⟩ := swapNeighborhood_minimal_period_reduction_scaled k q p r' W0 hq1 (by omega) hr'1 hr'p hW0_len hW0_ones hnb
  obtain ⟨hr'8, hA3, hkq⟩ := hsub q p r' hq1 hN_eq hr_eq
  have hk0_le : k0 ≤ k / q := (Nat.le_div_iff_mul_le hq1).mpr (by rw [Nat.mul_comm]; exact hqk0)
  exact theorem_T5_irrationality_ab hlog hab hd hr'8 hcyc0 hW0_ones hprim0 hA3 (Nat.le_trans hk0_le hkq) hnb0

/-- **Anti-Vacuity Helper (Coprime `(N, r)`)**: When `Nat.gcd N r = 1`, the only common divisor
    is `q = 1`, so `hsub` in `theorem_T5_nonprimitive_ab` reduces directly to the primitive condition. -/
theorem theorem_T5_nonprimitive_hsub_of_coprime {b d μ C N r k : Nat}
    (hcop : Nat.gcd N r = 1)
    (h1 : 8 ≤ r ∧ (M_T5_gen b d μ C r + 3) / 3 + 1 < natCbrt (2 * r) ∧
      k ≤ (natCbrt (2 * r) - (M_T5_gen b d μ C r + 3) / 3) ^ 2 / 2 - 1) :
    ∀ q p r' : Nat, 1 ≤ q → N = q * p → r = q * r' →
      8 ≤ r' ∧ (M_T5_gen b d μ C r' + 3) / 3 + 1 < natCbrt (2 * r') ∧
      k / q ≤ (natCbrt (2 * r') - (M_T5_gen b d μ C r' + 3) / 3) ^ 2 / 2 - 1 := by
  intro q p r' hq1 hN hr
  have hq_dvd : q ∣ 1 := dvd_of_common_divisor_coprime hcop (by rw [Nat.one_mul]; exact hN) (by rw [Nat.one_mul]; exact hr)
  have hq_eq : q = 1 := Nat.eq_one_of_dvd_one hq_dvd
  subst hq_eq
  have hr'_eq : r' = r := by omega
  subst hr'_eq
  simpa only [Nat.div_one] using h1

/-- **Anti-Vacuity Helper (`2`-Fold Non-Primitive Repetition)**: For `N = 2 * p0, r = 2 * r0`
    with `Nat.gcd p0 r0 = 1`, the common divisors are strictly `q ∈ {1, 2}`. -/
theorem theorem_T5_nonprimitive_hsub_of_double_coprime {b d μ C p0 r0 k : Nat}
    (hcop : Nat.gcd p0 r0 = 1)
    (h1 : 8 ≤ 2 * r0 ∧ (M_T5_gen b d μ C (2 * r0) + 3) / 3 + 1 < natCbrt (2 * (2 * r0)) ∧
      k ≤ (natCbrt (2 * (2 * r0)) - (M_T5_gen b d μ C (2 * r0) + 3) / 3) ^ 2 / 2 - 1)
    (h2 : 8 ≤ r0 ∧ (M_T5_gen b d μ C r0 + 3) / 3 + 1 < natCbrt (2 * r0) ∧
      k / 2 ≤ (natCbrt (2 * r0) - (M_T5_gen b d μ C r0 + 3) / 3) ^ 2 / 2 - 1) :
    ∀ q p r' : Nat, 1 ≤ q → 2 * p0 = q * p → 2 * r0 = q * r' →
      8 ≤ r' ∧ (M_T5_gen b d μ C r' + 3) / 3 + 1 < natCbrt (2 * r') ∧
      k / q ≤ (natCbrt (2 * r') - (M_T5_gen b d μ C r' + 3) / 3) ^ 2 / 2 - 1 := by
  intro q p r' hq1 hN hr
  have hq_dvd : q ∣ 2 := dvd_of_common_divisor_coprime hcop hN hr
  have hq_le : q ≤ 2 := Nat.le_of_dvd (by decide) hq_dvd
  have hcases : q = 1 ∨ q = 2 := by omega
  rcases hcases with rfl | rfl
  · have hr'_eq : r' = 2 * r0 := by omega
    subst hr'_eq; simpa only [Nat.div_one] using h1
  · have hr'_eq : r' = r0 := by omega
    subst hr'_eq; exact h2

private theorem theorem_T5_nonprimitive_witness_aux (p0 r0 k : Nat)
    (hcop : Nat.gcd p0 r0 = 1) (hr0_8 : 8 ≤ r0) (hr0_lt : r0 < p0) (hk1 : 1 ≤ k)
    (hbl1 : bitLen 1 = 1) (hbl2 : bitLen 2 = 2) (hbl3 : bitLen 3 = 2) (hbl458 : bitLen 458 = 9)
    (hbl_r0 : bitLen r0 = 32) (hbl_2r0 : bitLen (2 * r0) = 33)
    (hc_r0 : 1625 ≤ natCbrt (2 * r0)) (hc_2r0 : 2048 ≤ natCbrt (2 * (2 * r0)))
    (hk_1 : k ≤ 1746579) :
    ∃ N r k0 : Nat, 1 ≤ r ∧ r < N ∧ 2 ∣ N ∧ 2 ∣ r ∧ 1 ≤ k0 ∧
      ∀ q p r' : Nat, 1 ≤ q → N = q * p → r = q * r' →
        8 ≤ r' ∧ (M_T5_gen 3 1 14 458 r' + 3) / 3 + 1 < natCbrt (2 * r') ∧
        k0 / q ≤ (natCbrt (2 * r') - (M_T5_gen 3 1 14 458 r' + 3) / 3) ^ 2 / 2 - 1 := by
  refine ⟨2 * p0, 2 * r0, k, by omega, by omega, ⟨p0, rfl⟩, ⟨r0, rfl⟩, hk1, ?_⟩
  have hM_r0 : M_T5_gen 3 1 14 458 r0 = 520 := by unfold M_T5_gen; rw [hbl_r0, hbl1, hbl3, hbl2, hbl458]
  have hM_2r0 : M_T5_gen 3 1 14 458 (2 * r0) = 535 := by unfold M_T5_gen; rw [hbl_2r0, hbl1, hbl3, hbl2, hbl458]
  apply theorem_T5_nonprimitive_hsub_of_double_coprime hcop
  · rw [hM_2r0, show (535 + 3) / 3 = 179 by decide]
    refine ⟨by omega, by omega, ?_⟩
    have hsq : 1869 ^ 2 ≤ (natCbrt (2 * (2 * r0)) - 179) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hdiv := nat_div_mono (d := 2) hsq
    omega
  · rw [hM_r0, show (520 + 3) / 3 = 174 by decide]
    refine ⟨by omega, by omega, ?_⟩
    have hsq : 1451 ^ 2 ≤ (natCbrt (2 * r0) - 174) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hdiv := nat_div_mono (d := 2) hsq
    omega

/-- **Concrete Non-Primitive Anti-Vacuity Witness for `theorem_T5_nonprimitive_ab` (REAL Rhin 1987 `(14, 458)`)**:
    Exhibits genuine non-primitive parameters (`2 ∣ N`, `2 ∣ r`, `N = 2 * 3403681053`, `r = 2 * 2^31`,
    `k = 1000000`) under the REAL Rhin (1987) universal irrationality measure `(μ = 14, C = 458)` on `(2, 3)`
    along the tight critical line (`1 < 2^N / 3^r ≈ 1.01133 < 2`), satisfying the full common-divisor
    hypothesis `hsub` of `theorem_T5_nonprimitive_ab`. -/
theorem theorem_T5_nonprimitive_hsub_witness :
    ∃ N r k : Nat, 1 ≤ r ∧ r < N ∧ 2 ∣ N ∧ 2 ∣ r ∧ 1 ≤ k ∧
      ∀ q p r' : Nat, 1 ≤ q → N = q * p → r = q * r' →
        8 ≤ r' ∧ (M_T5_gen 3 1 14 458 r' + 3) / 3 + 1 < natCbrt (2 * r') ∧
        k / q ≤ (natCbrt (2 * r') - (M_T5_gen 3 1 14 458 r' + 3) / 3) ^ 2 / 2 - 1 := by
  have hcop2 : Nat.gcd 3403681053 2 = 1 :=
    (Nat.gcd_comm 3403681053 2).trans <|
    (Nat.gcd_rec 2 3403681053).trans <|
    (congrArg (fun x => Nat.gcd x 2) (by decide : 3403681053 % 2 = 1)).trans
    (Nat.gcd_one_left 2)
  exact theorem_T5_nonprimitive_witness_aux 3403681053 (2 ^ 31) 1000000
    (gcd_pow_right_eq_one hcop2 31) (by decide) (by decide) (by decide)
    (bitLen_eq_of_bounds_mbs (by decide) (by decide) (by decide))
    (bitLen_eq_of_bounds_mbs (by decide) (by decide) (by decide))
    (bitLen_eq_of_bounds_mbs (by decide) (by decide) (by decide))
    (bitLen_eq_of_bounds_mbs (by decide) (by decide) (by decide))
    (bitLen_eq_of_bounds_mbs (by decide) (by decide) (by decide))
    (bitLen_eq_of_bounds_mbs (by decide) (by decide) (by decide))
    (le_natCbrt_iff.mpr (by decide))
    (le_natCbrt_iff.mpr (by decide))
    (by decide)

/-! ## Section 3: Universal Generalized Theorem T6 (`L^0` Hamming Ball `Θ(√r)`) -/

/-- **Universal Generalized Theorem T6 (Parametric Core)**:
    For ANY coprime `2 ≤ a < b`, ANY `d ≥ 1`, ANY primitive `(a, b, d)`-cycle `(W, x)` with `4 ≤ r`,
    ANY denominator factor `F` and envelope `M` with `a^(N - 1) ≤ F * (a^N - b^r)` and
    `a^2 * F * d * r < b^M`:
      NO cycle exists in `InHammingBall h N r` with `h + M + 3 ≤ natSqrt (2 * r)`.
    Notice the leading radius `√(2 r)` is **100% universal across all `(a, b, d)`**! -/
theorem theorem_T6_param_ab {a b d N r F M h : Nat} {W : List Bool} {x : Nat → Nat}
    (ha : 2 ≤ a) (hab : a < b) (hd : 1 ≤ d) (hcop : Nat.gcd a b = 1)
    (hr4 : 4 ≤ r) (hcyc : IsAbCycle a b d N W x) (hones : ones W = r)
    (hprim : ∀ i j, i < j → j < N → x i ≠ x j)
    (hF : a ^ (N - 1) ≤ F * (a ^ N - b ^ r))
    (hM : a ^ 2 * F * d * r < b ^ M)
    (hh : h + M + 3 ≤ natSqrt (2 * r))
    (hnb : InHammingBall h N r W) : False := by
  have hb : 2 ≤ b := by omega
  have hba : b ^ r < a ^ N := by rw [← hones]; exact ab_cycle_growth_bound hcyc (by omega) (by omega) hd (by omega)
  have hrN : r < N := by
    have har : a ^ r < a ^ N := Nat.lt_trans (pow_lt_pow_left_gen hab (by omega)) hba
    by_cases hlt : r < N; · exact hlt
    · exfalso; have := Nat.pow_le_pow_right (by omega : 1 ≤ a) (by omega : N ≤ r); omega
  let s := natSqrt (2 * r)
  have hs2 : s ^ 2 ≤ 2 * r := (natSqrt_spec (2 * r)).1
  have hprod_le_r : (h + 1) * (M + 1 + h / 2) ≤ r := by
    have h2 : 2 * ((h + 1) * (M + 1 + h / 2)) ≤ (h + M + 2) ^ 2 := by
      have h1 : 2 * (M + 1 + h / 2) ≤ h + 2 * M + 2 := by omega
      have hmul : 2 * ((h + 1) * (M + 1 + h / 2)) ≤ (h + 1) * (h + 2 * M + 2) := by
        rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left (h + 1) h1
      have hexp1 : (h + 1) * (h + 2 * M + 2) = h ^ 2 + 2 * (M * h) + 3 * h + 2 * M + 2 := by
        rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul,
            show h * (2 * M) = 2 * (M * h) by ac_rfl]; omega
      have hexp2 : (h + M + 2) ^ 2 = h ^ 2 + 2 * (M * h) + 4 * h + M ^ 2 + 4 * M + 4 := by
        rw [Nat.pow_two (h + M + 2), Nat.pow_two h, Nat.pow_two M, Nat.add_mul, Nat.add_mul,
            Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
            Nat.mul_comm h M]; omega
      omega
    have h3 : (h + M + 2) ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left (by dsimp [s]; omega) 2
    omega
  have hh3_le_N : h + 3 ≤ N := by
    by_cases hh0 : h = 0
    · omega
    · have hs4 : 4 ≤ s := by dsimp [s]; omega
      have h4h : 4 * h ≤ s ^ 2 := by
        have h1 : 4 * h ≤ s * s := Nat.mul_le_mul hs4 (by dsimp [s]; omega)
        rwa [Nat.pow_two]
      omega
  let L := (N - 2) / (h + 1)
  have hL1 : 1 ≤ L := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hLN : L ≤ N := Nat.le_trans (Nat.div_le_self _ _) (Nat.sub_le _ 2)
  have hN_le : N ≤ (h + 1) * (L + 2) := by
    have hdm := Nat.div_add_mod (N - 2) (h + 1)
    have hml := Nat.mod_lt (N - 2) (by omega : 0 < h + 1)
    rw [Nat.mul_add, show (h + 1) * 2 = (h + 1) + (h + 1) by omega]; dsimp [L]; omega
  have hcomp_lt : cycComplexity W L < N := by
    have hc_le := cycComplexity_inHammingBall_le h N r L W hL1 hLN (by omega) hrN hnb
    have hmul_le : (h + 1) * L ≤ N - 2 := Nat.mul_div_le (N - 2) (h + 1)
    omega
  have hdef : deficitMinus W ≤ 1 + h / 2 := deficitMinus_inHammingBall_le h N r W hnb
  have hpow_lt : (b ^ (M + 1 + h / 2)) ^ (h + 1) < (a ^ (L + 2)) ^ (h + 1) := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (M + 1 + h / 2), Nat.mul_comm (L + 2)]
    exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hprod_le_r)
      (Nat.lt_of_lt_of_le hba (Nat.pow_le_pow_right (by omega) hN_le))
  have hroot_lt : b ^ (M + 1 + h / 2) < a ^ (L + 2) := lt_of_pow_lt_pow_left (by omega) hpow_lt
  have hL_cde : F * d * r * b ^ (deficitMinus W) < a ^ L := by
    have h1 : a ^ 2 * (F * d * r * b ^ (deficitMinus W)) < a ^ 2 * a ^ L := by
      calc a ^ 2 * (F * d * r * b ^ (deficitMinus W))
          = (a ^ 2 * F * d * r) * b ^ (deficitMinus W) := by ac_rfl
        _ < b ^ M * b ^ (deficitMinus W) := Nat.mul_lt_mul_of_pos_right hM (Nat.pow_pos (by omega))
        _ = b ^ (M + deficitMinus W) := (Nat.pow_add b M _).symm
        _ ≤ b ^ (M + 1 + h / 2) := Nat.pow_le_pow_right (by omega) (by omega)
        _ < a ^ (L + 2) := hroot_lt
        _ = a ^ 2 * a ^ L := by rw [Nat.add_comm L 2, Nat.pow_add]
    exact Nat.lt_of_mul_lt_mul_left h1
  have hfull := theorem_CDE_param_ab ha hb hd hcop (by omega) hrN hcyc hones hprim hF hL_cde
  omega

/-- **Universal Generalized Theorem T6 (Off-Band Unconditional `F = 1`, Zero Diophantine Assumptions)**. -/
theorem theorem_T6_offband_ab {a b d N r h : Nat} {W : List Bool} {x : Nat → Nat}
    (ha : 2 ≤ a) (hab : a < b) (hd : 1 ≤ d) (hcop : Nat.gcd a b = 1)
    (hr4 : 4 ≤ r) (hcyc : IsAbCycle a b d N W x) (hones : ones W = r)
    (hprim : ∀ i j, i < j → j < N → x i ≠ x j)
    (hoff : a * b ^ r ≤ a ^ N)
    (hh : h + (2 + bitLen d + bitLen r) + 3 ≤ natSqrt (2 * r))
    (hnb : InHammingBall h N r W) : False := by
  have hN1 : 1 ≤ N := hcyc.pos_len
  have hpowN : a ^ N = a * a ^ (N - 1) := by
    conv => lhs; rw [show N = (N - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hbr_le : b ^ r ≤ a ^ (N - 1) := Nat.le_of_mul_le_mul_left (by rw [← hpowN]; exact hoff) (by omega)
  have hF : a ^ (N - 1) ≤ 1 * (a ^ N - b ^ r) := by
    rw [Nat.one_mul, hpowN]; have := Nat.mul_le_mul_right (a ^ (N - 1)) ha; omega
  have hM : a ^ 2 * 1 * d * r < b ^ (2 + bitLen d + bitLen r) := by
    have ha2 : a ^ 2 < b ^ 2 := pow_lt_pow_left_gen hab (by decide)
    have hd_lt : d < b ^ bitLen d := Nat.lt_of_lt_of_le ((bitLen_spec d).2 hd).2 (Nat.pow_le_pow_left (by omega : 2 ≤ b) _)
    have hr_lt : r < b ^ bitLen r := Nat.lt_of_lt_of_le ((bitLen_spec r).2 (by omega)).2 (Nat.pow_le_pow_left (by omega : 2 ≤ b) _)
    rw [Nat.mul_one, Nat.pow_add, Nat.pow_add]
    have h1 : a ^ 2 * d < b ^ 2 * b ^ bitLen d :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ha2 (by omega)) (Nat.mul_le_mul_left _ (Nat.le_of_lt hd_lt))
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (by omega)) (Nat.mul_le_mul_left _ (Nat.le_of_lt hr_lt))
  exact theorem_T6_param_ab ha hab hd hcop hr4 hcyc hones hprim hF hM hh hnb

/-- **Universal Generalized Theorem T6 under `LogABIrrationalityMeasure a b μ C` (Primitive)**. -/
theorem theorem_T6_irrationality_ab {a b d μ C N r h : Nat} {W : List Bool} {x : Nat → Nat}
    (hlog : LogABIrrationalityMeasure a b μ C) (hab : a < b) (hd : 1 ≤ d)
    (hr4 : 4 ≤ r) (hcyc : IsAbCycle a b d N W x) (hones : ones W = r)
    (hprim : ∀ i j, i < j → j < N → x i ≠ x j)
    (hh : h + M_T5_gen b d μ C r + 3 ≤ natSqrt (2 * r))
    (hnb : InHammingBall h N r W) : False := by
  obtain ⟨ha, hb, hcop, hC1, hmeas⟩ := hlog
  have hba : b ^ r < a ^ N := by rw [← hones]; exact ab_cycle_growth_bound hcyc (by omega) (by omega) hd (by omega)
  have hN2 : 2 ≤ N := by
    have har : a ^ r < a ^ N := Nat.lt_trans (pow_lt_pow_left_gen hab (by omega)) hba
    by_cases h2 : 2 ≤ N; · exact h2
    · exfalso; have := Nat.pow_le_pow_right (by omega : 1 ≤ a) (by omega : N ≤ r); omega
  by_cases hoff : a * b ^ r ≤ a ^ N
  · have hM_mono : 2 + bitLen d + bitLen r ≤ M_T5_gen b d μ C r := by unfold M_T5_gen; omega
    exact theorem_T6_offband_ab ha hab hd hcop hr4 hcyc hones hprim hoff (by omega) hnb
  · have hcrit : a ^ N < a * b ^ r := by omega
    have hN_ub : N ≤ bitLen b * r := crit_N_le_bitLen_mul_r ha hb (by omega) hcrit
    have hF_full := hmeas N r hN2 (by omega) hba
    have hF : a ^ (N - 1) ≤ (C * N ^ μ) * (a ^ N - b ^ r) :=
      Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega : N - 1 ≤ N)) hF_full
    have hbl_b : 1 ≤ bitLen b := by
      have hlt := ((bitLen_spec b).2 (by omega)).2
      by_cases h0 : bitLen b = 0
      · rw [h0] at hlt; simp at hlt; omega
      · omega
    have hN_lt_pow : N < b ^ (bitLen (bitLen b) + bitLen r) := by
      have h1 : bitLen b < b ^ bitLen (bitLen b) :=
        Nat.lt_of_lt_of_le ((bitLen_spec (bitLen b)).2 hbl_b).2 (Nat.pow_le_pow_left (by omega : 2 ≤ b) _)
      have h2 : r < b ^ bitLen r :=
        Nat.lt_of_lt_of_le ((bitLen_spec r).2 (by omega)).2 (Nat.pow_le_pow_left (by omega : 2 ≤ b) _)
      rw [Nat.pow_add]
      exact Nat.lt_of_le_of_lt hN_ub
        (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (by omega)) (Nat.mul_le_mul_left _ (Nat.le_of_lt h2)))
    have hM_lt : a ^ 2 * (C * N ^ μ) * d * r < b ^ M_T5_gen b d μ C r := by
      have ha2 : a ^ 2 < b ^ 2 := pow_lt_pow_left_gen hab (by decide)
      have hC_lt : C < b ^ bitLen C := Nat.lt_of_lt_of_le ((bitLen_spec C).2 hC1).2 (Nat.pow_le_pow_left (by omega : 2 ≤ b) _)
      have hd_lt : d < b ^ bitLen d := Nat.lt_of_lt_of_le ((bitLen_spec d).2 hd).2 (Nat.pow_le_pow_left (by omega : 2 ≤ b) _)
      have hr_lt : r < b ^ bitLen r := Nat.lt_of_lt_of_le ((bitLen_spec r).2 (by omega)).2 (Nat.pow_le_pow_left (by omega : 2 ≤ b) _)
      have hNmu : N ^ μ ≤ b ^ (μ * (bitLen (bitLen b) + bitLen r)) := by
        rw [Nat.mul_comm μ, Nat.pow_mul]; exact Nat.pow_le_pow_left (Nat.le_of_lt hN_lt_pow) μ
      unfold M_T5_gen
      rw [Nat.pow_add, Nat.pow_add, Nat.pow_add, Nat.pow_add]
      have h1 : a ^ 2 * C < b ^ 2 * b ^ bitLen C :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ha2 hC1) (Nat.mul_le_mul_left _ (Nat.le_of_lt hC_lt))
      have h2 : a ^ 2 * C * d < b ^ 2 * b ^ bitLen C * b ^ bitLen d :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 hd) (Nat.mul_le_mul_left _ (Nat.le_of_lt hd_lt))
      have h3 : a ^ 2 * C * d * N ^ μ < b ^ 2 * b ^ bitLen C * b ^ bitLen d * b ^ (μ * (bitLen (bitLen b) + bitLen r)) :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h2 (Nat.pow_pos (by omega))) (Nat.mul_le_mul_left _ hNmu)
      have h4 : a ^ 2 * C * d * N ^ μ * r < b ^ 2 * b ^ bitLen C * b ^ bitLen d * b ^ (μ * (bitLen (bitLen b) + bitLen r)) * b ^ bitLen r :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h3 (by omega)) (Nat.mul_le_mul_left _ (Nat.le_of_lt hr_lt))
      have hre : a ^ 2 * (C * N ^ μ) * d * r = a ^ 2 * C * d * N ^ μ * r := by ac_rfl
      rw [hre]; exact h4
    exact theorem_T6_param_ab ha hab hd hcop hr4 hcyc hones hprim hF hM_lt hh hnb

/-- **Non-Primitive Generalized Theorem T6**:
    For ANY (not necessarily primitive) `(a, b, d)`-cycle with `¬ (a ∣ d)` and `LogABIrrationalityMeasure a b μ C`,
    if every common divisor `q` of `N` and `r` (`N = q * p`, `r = q * r'`, i.e., `q ∣ gcd(N, r)`) satisfies the
    T6 threshold `4 ≤ r'` and `h / q + M_T5_gen b d μ C r' + 3 ≤ natSqrt (2 * r')`, then NO such cycle exists. -/
theorem theorem_T6_nonprimitive_ab {a b d μ C N r h : Nat} {W : List Bool} {x : Nat → Nat}
    (hlog : LogABIrrationalityMeasure a b μ C) (hab : a < b) (hd : 1 ≤ d) (hnd_ad : ¬ (a ∣ d))
    (hr : 1 ≤ r) (hrN : r < N) (hcyc : IsAbCycle a b d N W x) (hones : ones W = r)
    (hsub : ∀ q p r' : Nat, 1 ≤ q → N = q * p → r = q * r' →
      4 ≤ r' ∧ h / q + M_T5_gen b d μ C r' + 3 ≤ natSqrt (2 * r'))
    (hnb : InHammingBall h N r W) : False := by
  obtain ⟨p, r', q, W0, hr'1, hr'p, hq1, hN_eq, hr_eq, hW_rep, hW0_len, hW0_ones, hcyc0, hprim0⟩ :=
    ab_cycle_minimal_period_reduction hlog.1 hnd_ad hr hrN hcyc hones
  rw [hN_eq, hr_eq, hW_rep] at hnb
  obtain ⟨h0, hqh0, hnb0⟩ := hammingBall_minimal_period_reduction_scaled h q p r' W0 hq1 (by omega) hr'1 hr'p hW0_len hW0_ones hnb
  obtain ⟨hr'4, hhq⟩ := hsub q p r' hq1 hN_eq hr_eq
  have hh0_le : h0 ≤ h / q := (Nat.le_div_iff_mul_le hq1).mpr (by rw [Nat.mul_comm]; exact hqh0)
  exact theorem_T6_irrationality_ab hlog hab hd hr'4 hcyc0 hW0_ones hprim0 (by omega) hnb0

/-- **Anti-Vacuity Helper (Coprime `(N, r)`)**: When `Nat.gcd N r = 1`, `hsub` in
    `theorem_T6_nonprimitive_ab` reduces directly to the primitive condition (`q = 1`). -/
theorem theorem_T6_nonprimitive_hsub_of_coprime {b d μ C N r h : Nat}
    (hcop : Nat.gcd N r = 1)
    (h1 : 4 ≤ r ∧ h + M_T5_gen b d μ C r + 3 ≤ natSqrt (2 * r)) :
    ∀ q p r' : Nat, 1 ≤ q → N = q * p → r = q * r' →
      4 ≤ r' ∧ h / q + M_T5_gen b d μ C r' + 3 ≤ natSqrt (2 * r') := by
  intro q p r' hq1 hN hr
  have hq_dvd : q ∣ 1 := dvd_of_common_divisor_coprime hcop (by rw [Nat.one_mul]; exact hN) (by rw [Nat.one_mul]; exact hr)
  have hq_eq : q = 1 := Nat.eq_one_of_dvd_one hq_dvd
  subst hq_eq
  have hr'_eq : r' = r := by omega
  subst hr'_eq
  simpa only [Nat.div_one] using h1

/-- **Anti-Vacuity Helper (`2`-Fold Non-Primitive Repetition)**: For `N = 2 * p0, r = 2 * r0`
    with `Nat.gcd p0 r0 = 1`, the common divisors are strictly `q ∈ {1, 2}`. -/
theorem theorem_T6_nonprimitive_hsub_of_double_coprime {b d μ C p0 r0 h : Nat}
    (hcop : Nat.gcd p0 r0 = 1)
    (h1 : 4 ≤ 2 * r0 ∧ h + M_T5_gen b d μ C (2 * r0) + 3 ≤ natSqrt (2 * (2 * r0)))
    (h2 : 4 ≤ r0 ∧ h / 2 + M_T5_gen b d μ C r0 + 3 ≤ natSqrt (2 * r0)) :
    ∀ q p r' : Nat, 1 ≤ q → 2 * p0 = q * p → 2 * r0 = q * r' →
      4 ≤ r' ∧ h / q + M_T5_gen b d μ C r' + 3 ≤ natSqrt (2 * r') := by
  intro q p r' hq1 hN hr
  have hq_dvd : q ∣ 2 := dvd_of_common_divisor_coprime hcop hN hr
  have hq_le : q ≤ 2 := Nat.le_of_dvd (by decide) hq_dvd
  have hcases : q = 1 ∨ q = 2 := by omega
  rcases hcases with rfl | rfl
  · have hr'_eq : r' = 2 * r0 := by omega
    subst hr'_eq; simpa only [Nat.div_one] using h1
  · have hr'_eq : r' = r0 := by omega
    subst hr'_eq; exact h2

private theorem theorem_T6_nonprimitive_witness_aux (p0 r0 h : Nat)
    (hcop : Nat.gcd p0 r0 = 1) (hr0_4 : 4 ≤ r0) (hr0_lt : r0 < p0) (hh1 : 1 ≤ h)
    (hbl1 : bitLen 1 = 1) (hbl2 : bitLen 2 = 2) (hbl3 : bitLen 3 = 2) (hbl458 : bitLen 458 = 9)
    (hbl_r0 : bitLen r0 = 32) (hbl_2r0 : bitLen (2 * r0) = 33)
    (hs_r0 : 65536 ≤ natSqrt (2 * r0)) (hs_2r0 : 92681 ≤ natSqrt (2 * (2 * r0)))
    (hh_1 : h + 535 + 3 ≤ 92681) :
    ∃ N r h0 : Nat, 1 ≤ r ∧ r < N ∧ 2 ∣ N ∧ 2 ∣ r ∧ 1 ≤ h0 ∧
      ∀ q p r' : Nat, 1 ≤ q → N = q * p → r = q * r' →
        4 ≤ r' ∧ h0 / q + M_T5_gen 3 1 14 458 r' + 3 ≤ natSqrt (2 * r') := by
  refine ⟨2 * p0, 2 * r0, h, by omega, by omega, ⟨p0, rfl⟩, ⟨r0, rfl⟩, hh1, ?_⟩
  have hM_r0 : M_T5_gen 3 1 14 458 r0 = 520 := by unfold M_T5_gen; rw [hbl_r0, hbl1, hbl3, hbl2, hbl458]
  have hM_2r0 : M_T5_gen 3 1 14 458 (2 * r0) = 535 := by unfold M_T5_gen; rw [hbl_2r0, hbl1, hbl3, hbl2, hbl458]
  apply theorem_T6_nonprimitive_hsub_of_double_coprime hcop
  · exact ⟨by omega, by rw [hM_2r0]; omega⟩
  · exact ⟨by omega, by rw [hM_r0]; omega⟩

/-- **Concrete Non-Primitive Anti-Vacuity Witness for `theorem_T6_nonprimitive_ab` (REAL Rhin 1987 `(14, 458)`)**:
    Exhibits genuine non-primitive parameters (`2 ∣ N`, `2 ∣ r`, `N = 2 * 3403681053`, `r = 2 * 2^31`,
    `h = 90000`) under the REAL Rhin (1987) universal irrationality measure `(μ = 14, C = 458)` on `(2, 3)`
    along the tight critical line (`1 < 2^N / 3^r ≈ 1.01133 < 2`), satisfying the full common-divisor
    hypothesis `hsub` of `theorem_T6_nonprimitive_ab`. -/
theorem theorem_T6_nonprimitive_hsub_witness :
    ∃ N r h : Nat, 1 ≤ r ∧ r < N ∧ 2 ∣ N ∧ 2 ∣ r ∧ 1 ≤ h ∧
      ∀ q p r' : Nat, 1 ≤ q → N = q * p → r = q * r' →
        4 ≤ r' ∧ h / q + M_T5_gen 3 1 14 458 r' + 3 ≤ natSqrt (2 * r') := by
  have hcop2 : Nat.gcd 3403681053 2 = 1 :=
    (Nat.gcd_comm 3403681053 2).trans <|
    (Nat.gcd_rec 2 3403681053).trans <|
    (congrArg (fun x => Nat.gcd x 2) (by decide : 3403681053 % 2 = 1)).trans
    (Nat.gcd_one_left 2)
  exact theorem_T6_nonprimitive_witness_aux 3403681053 (2 ^ 31) 90000
    (gcd_pow_right_eq_one hcop2 31) (by decide) (by decide) (by decide)
    (bitLen_eq_of_bounds_mbs (by decide) (by decide) (by decide))
    (bitLen_eq_of_bounds_mbs (by decide) (by decide) (by decide))
    (bitLen_eq_of_bounds_mbs (by decide) (by decide) (by decide))
    (bitLen_eq_of_bounds_mbs (by decide) (by decide) (by decide))
    (bitLen_eq_of_bounds_mbs (by decide) (by decide) (by decide))
    (bitLen_eq_of_bounds_mbs (by decide) (by decide) (by decide))
    (le_natSqrt_iff.mpr (by decide))
    (le_natSqrt_iff.mpr (by decide))
    (by decide)

/-! ## Section 4: Universal Bidirectional Incomparability (`L^1` Swap Ball vs `L^0` Hamming Ball) -/

private theorem repeatWord_add_gen (m n : Nat) (w : List Bool) :
    repeatWord (m + n) w = repeatWord m w ++ repeatWord n w := by
  induction m with
  | zero => simp [repeatWord]
  | succ m ih => rw [Nat.succ_add, repeatWord, repeatWord, ih, List.append_assoc]

private theorem hammingDist_append_gen (a1 a2 b1 b2 : List Bool) (hl : a1.length = b1.length) :
    hammingDist (a1 ++ a2) (b1 ++ b2) = hammingDist a1 b1 + hammingDist a2 b2 := by
  induction a1 generalizing b1 with
  | nil => rw [List.length_eq_zero.mp hl.symm]; simp [hammingDist]
  | cons x xs ih =>
    cases b1 with | nil => simp at hl | cons y ys =>
      change (if x == y then 0 else 1) + hammingDist (xs ++ a2) (ys ++ b2) =
        (if x == y then 0 else 1) + hammingDist xs ys + hammingDist a2 b2
      rw [ih ys (by simp at hl; exact hl), Nat.add_assoc]

private theorem hammingDist_self_gen (u : List Bool) : hammingDist u u = 0 := by
  induction u with | nil => rfl | cons x xs ih => change (if x == x then 0 else 1) + hammingDist xs xs = 0; cases x <;> simp [ih]

private theorem l1DistNat_self_gen (xs : List Nat) : l1DistNat xs xs = 0 := by
  induction xs with | nil => rfl | cons x xs ih => simp [l1DistNat, natAbsDiff, ih]

private theorem l1DistNat_map_add_gen (c : Nat) (xs ys : List Nat) :
    l1DistNat (xs.map (· + c)) (ys.map (· + c)) = l1DistNat xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with | nil => rfl | cons y ys =>
      simp only [List.map_cons, l1DistNat, natAbsDiff, ih ys]
      by_cases h : x ≤ y
      · rw [if_pos (by omega), if_pos h]; omega
      · rw [if_neg (by omega), if_neg h]; omega

private theorem oneIndices_append_gen (u v : List Bool) :
    oneIndices (u ++ v) = oneIndices u ++ (oneIndices v).map (· + u.length) := by
  have hmap : ∀ off (w : List Bool), oneIndicesAux off w = (oneIndices w).map (· + off) := by
    intro off w; induction w generalizing off with
    | nil => rfl
    | cons b bs ih =>
      cases b with
      | false =>
        change oneIndicesAux (off + 1) bs = (oneIndicesAux 1 bs).map (· + off)
        rw [ih (off + 1), ih 1, List.map_map]; apply List.map_congr_left; intro x _; simp; omega
      | true =>
        change off :: oneIndicesAux (off + 1) bs = (0 :: oneIndicesAux 1 bs).map (· + off)
        simp only [List.map_cons, Nat.zero_add]; congr 1
        rw [ih (off + 1), ih 1, List.map_map]; apply List.map_congr_left; intro x _; simp; omega
  unfold oneIndices; rw [oneIndices_append_add 0 u v, Nat.zero_add]; congr 1; exact hmap u.length v

private theorem deltaCyc_le_l1Dist_zero (N r : Nat) (w : List Bool) (hN : 1 ≤ N) :
    deltaCyc N r w ≤ l1DistNat (oneIndices w) (oneIndices (dStar N r)) := by
  dsimp only [deltaCyc]
  let rotsD := (List.range N).map fun s => oneIndices (rotL s w)
  let rotsS := (List.range N).map fun s => oneIndices (rotL s (dStar N r))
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
  exact houter_mem rotsD (N * r) (oneIndices w) (oneIndices (dStar N r))
    (List.mem_map.mpr ⟨0, List.mem_range.mpr hN, by rw [rotL_zero]⟩)
    (List.mem_map.mpr ⟨0, List.mem_range.mpr hN, by rw [rotL_zero]⟩)

private theorem two_le_hammingDist_of_ne {u v : List Bool} (hl : u.length = v.length)
    (ho : ones u = ones v) (hne : u ≠ v) : 2 ≤ hammingDist u v := by
  have hev := hammingDist_even_of_same_ones u v hl ho
  have hnz : hammingDist u v ≠ 0 := by
    intro h0; apply hne
    have haux : ∀ (a b : List Bool), a.length = b.length → hammingDist a b = 0 → a = b := by
      intro a; induction a with
      | nil => intro b h _; exact (List.length_eq_zero.mp h.symm).symm
      | cons x xs ih =>
        intro b h hd; cases b with | nil => simp at h | cons y ys =>
          change (if x == y then 0 else 1) + hammingDist xs ys = 0 at hd
          have hxy : x = y := by cases x <;> cases y <;> simp at hd ⊢
          subst hxy; congr 1; exact ih ys (by simp at h; exact h) (by cases x <;> simp at hd ⊢ <;> omega)
    exact haux u v hl h0
  omega

/-- **Universal Bidirectional Incomparability (`two_ball_incomparability_ab`)**:
    For ANY `B ≥ 4` (e.g. `B = 4` satisfies `b < a^4` for ALL `(2,3), (2,5), (2,7), (3,5)`!),
    and ANY radii `(k, h)` with `1 ≤ k`, `2 * k ≤ t`, `h < 2 * k`, and `2 ≤ m` with `2 * m ≤ t`,
    `2 * m ≤ h`, `2 * k < (m - 1)^2` (simultaneously satisfied by `k = Θ(t^{2/3})`, `h = Θ(√t)`,
    `m = Θ(√t)` for all large `t`!):
    1) **Direction A**: `W1 ∈ InSwapNeighborhood k N r \ InHammingBall h N r`.
    2) **Direction B**: `W2 ∈ InHammingBall h N r \ InSwapNeighborhood k N r` (proved in 15 lines via Theorem S4!). -/
theorem two_ball_incomparability_ab {B t k h m : Nat}
    (hB : 4 ≤ B) (ht : 4 ≤ t) (hk1 : 1 ≤ k) (h2kt : 2 * k ≤ t) (h2k : h < 2 * k)
    (hm2 : 2 ≤ m) (hmt : 2 * m ≤ t) (hmh : 2 * m ≤ h) (hS4 : 2 * k < (m - 1) ^ 2) :
    let N := B * t; let r := t
    (∃ W1 : List Bool, W1.length = N ∧ ones W1 = r ∧
        InSwapNeighborhood k N r W1 ∧ ¬ InHammingBall h N r W1) ∧
    (∃ W2 : List Bool, W2.length = N ∧ ones W2 = r ∧
        InHammingBall h N r W2 ∧ ¬ InSwapNeighborhood k N r W2) := by
  intro N r
  let u0 : List Bool := true :: List.replicate (B - 1) false
  let m1 : List Bool := false :: true :: List.replicate (B - 2) false
  let zB : List Bool := List.replicate B false
  let o2 : List Bool := true :: true :: List.replicate (B - 2) false
  have hu0_len : u0.length = B := by dsimp [u0]; simp; omega
  have hm1_len : m1.length = B := by dsimp [m1]; simp; omega
  have hzB_len : zB.length = B := by dsimp [zB]; simp
  have ho2_len : o2.length = B := by dsimp [o2]; simp; omega
  have hu0_ones : ones u0 = 1 := by dsimp [u0]; simp [ones, ones_replicate_false]
  have hm1_ones : ones m1 = 1 := by dsimp [m1]; simp [ones, ones_replicate_false]
  have hzB_ones : ones zB = 0 := ones_replicate_false B
  have ho2_ones : ones o2 = 2 := by dsimp [o2]; simp [ones, ones_replicate_false]
  have hu0_dStar : dStar B 1 = u0 := by
    apply List.ext_getElem (by rw [dStar_length, hu0_len])
    intro j hj1 hj2; rw [dStar_length] at hj1
    simp only [dStar, List.getElem_map, List.getElem_range]
    cases j with
    | zero =>
      dsimp [u0]; simp only [List.getElem_cons_zero, Nat.zero_mul, Nat.zero_add, Nat.one_mul]
      rw [Nat.div_eq_of_lt (by omega : B - 1 < B), show 1 + B - 1 = B by omega, Nat.div_self (by omega)]; rfl
    | succ j' =>
      dsimp [u0]; simp only [List.getElem_cons_succ, List.getElem_replicate, Nat.mul_one]
      have h1 : (j' + 1 + B - 1) / B = 1 := by
        rw [show j' + 1 + B - 1 = j' + 1 * B by omega, Nat.add_mul_div_right _ _ (by omega),
            Nat.div_eq_of_lt (by omega : j' < B), Nat.zero_add]
      have h2 : (j' + 1 + 1 + B - 1) / B = 1 := by
        rw [show j' + 1 + 1 + B - 1 = (j' + 1) + 1 * B by omega, Nat.add_mul_div_right _ _ (by omega),
            Nat.div_eq_of_lt (by omega : j' + 1 < B), Nat.zero_add]
      rw [h1, h2]; rfl
  have hN_ge : 16 ≤ N := by dsimp [N]; exact Nat.mul_le_mul hB ht
  have hr_lt_N : r < N := by
    dsimp [N, r]
    have h4t : 4 * t ≤ B * t := Nat.mul_le_mul_right t hB
    omega
  have hdstar_N : dStar N r = repeatWord t u0 := by
    have hdr := dStar_repeatWord t B 1 (by omega) (by decide) (by omega)
    simp only [Nat.mul_one] at hdr
    dsimp [N, r]; rw [Nat.mul_comm B t, hdr, hu0_dStar]
  have hkt : k ≤ t := by omega
  constructor
  · -- Direction A: W1 = repeatWord k m1 ++ repeatWord (t - k) u0
    let W1 := repeatWord k m1 ++ repeatWord (t - k) u0
    have hW1_len : W1.length = N := by
      dsimp [W1, N]; rw [List.length_append, repeatWord_length, repeatWord_length, hm1_len, hu0_len,
          ← Nat.add_mul, Nat.add_sub_cancel' hkt, Nat.mul_comm]
    have hW1_ones : ones W1 = r := by dsimp [W1, r]; rw [ones_append, ones_repeatWord, ones_repeatWord, hm1_ones, hu0_ones]; omega
    have hin_swap : InSwapNeighborhood k N r W1 := by
      apply deltaCyc_le_imp_inSwapNeighborhood k N r W1 (by omega) (by dsimp [r]; omega) hr_lt_N hW1_len hW1_ones
      have h0 := deltaCyc_le_l1Dist_zero N r W1 (by omega)
      have hl1_u0_m1 : l1DistNat (oneIndices m1) (oneIndices u0) = 1 := by
        have hf : ∀ off n, oneIndicesAux off (List.replicate n false) = [] := by
          intro off n; induction n generalizing off with | zero => rfl | succ n ih => exact ih (off + 1)
        have ho1 : oneIndices u0 = [0] := by dsimp [u0]; unfold oneIndices oneIndicesAux; rw [hf 1 (B - 1)]
        have ho2 : oneIndices m1 = [1] := by
          dsimp [m1]; change 1 :: oneIndicesAux 2 (List.replicate (B - 2) false) = [1]; rw [hf 2 (B - 2)]
        rw [ho1, ho2]; rfl
      have hl1_rep : ∀ q, l1DistNat (oneIndices (repeatWord q m1)) (oneIndices (repeatWord q u0)) = q := by
        intro q; induction q with
        | zero => rfl
        | succ q ih =>
          simp only [repeatWord]; rw [oneIndices_append_gen, oneIndices_append_gen]
          rw [l1DistNat_append _ _ _ _ (by rw [oneIndices_length, oneIndices_length, hm1_ones, hu0_ones]),
              hm1_len, hu0_len, l1DistNat_map_add_gen, hl1_u0_m1, ih]; omega
      have hds_sp : dStar N r = repeatWord k u0 ++ repeatWord (t - k) u0 := by
        rw [hdstar_N, ← repeatWord_add_gen, Nat.add_sub_cancel' hkt]
      have hl1_W1 : l1DistNat (oneIndices W1) (oneIndices (dStar N r)) = k := by
        dsimp [W1]; rw [hds_sp, oneIndices_append_gen, oneIndices_append_gen,
            l1DistNat_append _ _ _ _ (by rw [oneIndices_length, oneIndices_length, ones_repeatWord, ones_repeatWord, hm1_ones, hu0_ones]),
            repeatWord_length, repeatWord_length, hm1_len, hu0_len, l1DistNat_map_add_gen, l1DistNat_self_gen, hl1_rep k, Nat.add_zero]
      omega
    refine ⟨W1, hW1_len, hW1_ones, hin_swap, fun hham => ?_⟩
    rcases hham with ⟨_, _, s, _, hhd⟩
    have hsp_r : rotL s (dStar N r) = repeatWord k (rotL s u0) ++ repeatWord (t - k) (rotL s u0) := by
      rw [hdstar_N, rotL_repeatWord s t u0, ← repeatWord_add_gen, Nat.add_sub_cancel' hkt]
    rw [hsp_r] at hhd; dsimp [W1] at hhd
    rw [hammingDist_append_gen _ _ _ _ (by rw [repeatWord_length, repeatWord_length, rotL_length, hm1_len, hu0_len]),
        hammingDist_repeatWord_same k m1 (rotL s u0) (by rw [rotL_length, hm1_len, hu0_len]),
        hammingDist_repeatWord_same (t - k) u0 (rotL s u0) (by rw [rotL_length])] at hhd
    by_cases hne1 : m1 ≠ rotL s u0
    · have h2 := two_le_hammingDist_of_ne (by rw [rotL_length, hm1_len, hu0_len]) (by rw [ones_rotL, hm1_ones, hu0_ones]) hne1
      have hm2 := Nat.mul_le_mul_left k h2; omega
    · have heq : rotL s u0 = m1 := by
        by_cases he : rotL s u0 = m1
        · exact he
        · exact False.elim (hne1 (fun h => he h.symm))
      have hne2 : u0 ≠ rotL s u0 := by rw [heq]; intro h; injection h with h0; exact Bool.noConfusion h0
      have h2 := two_le_hammingDist_of_ne (by rw [rotL_length]) (by rw [ones_rotL]) hne2
      have hm2 := Nat.mul_le_mul_left (t - k) h2; omega
  · -- Direction B: W2 = repeatWord m zB ++ repeatWord m o2 ++ repeatWord (t - 2 * m) u0
    let W2 := repeatWord m zB ++ repeatWord m o2 ++ repeatWord (t - 2 * m) u0
    have hW2_len : W2.length = N := by
      dsimp [W2, N]; rw [List.length_append, List.length_append, repeatWord_length, repeatWord_length, repeatWord_length,
          hzB_len, ho2_len, hu0_len, ← Nat.add_mul, ← Nat.add_mul, show m + m + (t - 2 * m) = t by omega, Nat.mul_comm]
    have hW2_ones : ones W2 = r := by dsimp [W2, r]; simp [ones_append, ones_repeatWord, hzB_ones, ho2_ones, hu0_ones]; omega
    have hin_ham : InHammingBall h N r W2 := by
      refine ⟨hW2_len, hW2_ones, 0, by omega, ?_⟩
      rw [rotL_zero, hdstar_N]
      have hds_sp : repeatWord t u0 = repeatWord m u0 ++ repeatWord m u0 ++ repeatWord (t - 2 * m) u0 := by
        rw [← repeatWord_add_gen, ← repeatWord_add_gen]; congr 1; omega
      rw [hds_sp]; dsimp [W2]
      rw [hammingDist_append_gen _ _ _ _ (by simp [List.length_append, repeatWord_length, hzB_len, ho2_len, hu0_len]),
          hammingDist_append_gen _ _ _ _ (by simp [repeatWord_length, hzB_len, hu0_len]),
          hammingDist_self_gen, Nat.add_zero,
          hammingDist_repeatWord_same m zB u0 (by rw [hzB_len, hu0_len]),
          hammingDist_repeatWord_same m o2 u0 (by rw [ho2_len, hu0_len])]
      have hd_z : hammingDist zB u0 = 1 := by
        dsimp [zB, u0]; rw [show B = (B - 1) + 1 by omega, List.replicate_succ]
        change (if false == true then 0 else 1) + hammingDist (List.replicate (B - 1) false) (List.replicate (B - 1) false) = 1
        rw [hammingDist_self_gen]; rfl
      have hd_o : hammingDist o2 u0 = 1 := by
        dsimp [o2, u0]; rw [show B - 1 = (B - 2) + 1 by omega, List.replicate_succ]
        change (if true == true then 0 else 1) + ((if true == false then 0 else 1) + hammingDist (List.replicate (B - 2) false) (List.replicate (B - 2) false)) = 1
        rw [hammingDist_self_gen]; rfl
      rw [hd_z, hd_o]; omega
    refine ⟨W2, hW2_len, hW2_ones, hin_ham, fun hswap => ?_⟩
    have hdef_ge : m ≤ deficitMinus W2 := by
      have hsp := deficitMinus_spec W2 (by rw [hW2_len]; omega) 0 (by rw [hW2_len]; omega) (m * B) (by rw [hW2_len]; dsimp [N]; rw [Nat.mul_comm]; exact Nat.mul_le_mul_left B (by omega))
      rw [rotL_zero, hW2_len, hW2_ones] at hsp
      have htake_0 : ones (W2.take (m * B)) = 0 := by
        dsimp [W2]; rw [List.append_assoc, List.take_append_of_le_length (by rw [repeatWord_length, hzB_len]; exact Nat.le_refl _),
            List.take_of_length_le (by rw [repeatWord_length, hzB_len]; exact Nat.le_refl _), ones_repeatWord, hzB_ones, Nat.mul_zero]
      rw [htake_0, Nat.zero_add] at hsp
      dsimp [N, r] at hsp
      have hmul_c : (m * B) * t = (B * t) * m := by ac_rfl
      rw [hmul_c] at hsp
      exact Nat.le_of_mul_le_mul_left hsp (Nat.mul_pos (by omega) (by omega))
    have hsq := deficitMinus_sq_le_two_deltaCyc W2 (by rw [hW2_ones]; dsimp [r]; omega) (by rw [hW2_ones, hW2_len]; exact hr_lt_N)
    have hdc := inSwapNeighborhood_imp_deltaCyc_le k N r W2 (by omega) (by dsimp [r]; omega) hr_lt_N hW2_len hW2_ones hswap
    rw [hW2_len, hW2_ones] at hsq
    have hm1_sq : (m - 1) ^ 2 ≤ (deficitMinus W2 - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega

/-! ============================================================================
    SECTION 5: Generalized Obstruction 3 — Exact Exponent Sharpness of
    Generalized CDE on L¹ Swap Balls (Θ(r^(2/3))) and L⁰ Hamming Balls (Θ(√r))
    for Arbitrary Coprime Bases 2 ≤ a < b and Offsets d ≥ 1
    ============================================================================ -/

section GeneralizedObstruction3

private theorem flatMap_length_const {α β : Type} (f : α → List β) (P : Nat)
    (hf : ∀ x, (f x).length = P) (xs : List α) : (xs.flatMap f).length = xs.length * P := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.flatMap_cons, List.length_append, hf x, ih, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

private theorem flatMap_getElem_const {α β : Type} (f : α → List β) (P : Nat)
    (hf : ∀ x, (f x).length = P) (xs : List α) (q r : Nat)
    (hq : q < xs.length) (hr : r < P) :
    (xs.flatMap f)[q * P + r]'(by rw [flatMap_length_const f P hf xs]; have := Nat.mul_le_mul_right P (by omega : q + 1 ≤ xs.length); rw [Nat.add_mul, Nat.one_mul] at this; omega) =
      (f (xs[q]'hq))[r]'(by rw [hf]; exact hr) := by
  induction xs generalizing q with
  | nil => simp at hq
  | cons x rest ih =>
    cases q with
    | zero =>
      simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem_append_left (by rw [hf]; exact hr)]
    | succ q' =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [List.getElem_append_right (by rw [hf]; rw [Nat.add_mul, Nat.one_mul]; omega)]
      have hidx : (q' + 1) * P + r - (f x).length = q' * P + r := by rw [hf, Nat.add_mul, Nat.one_mul]; omega
      simp only [hidx]
      exact ih q' (by simp at hq; omega)

private theorem ones_flatMap_const {α : Type} (f : α → List Bool) (w : Nat)
    (hw : ∀ x, ones (f x) = w) (xs : List α) : ones (xs.flatMap f) = xs.length * w := by
  induction xs with
  | nil => simp [ones]
  | cons x rest ih =>
    simp only [List.flatMap_cons, ones_append, hw x, ih, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

private theorem ones_subwindow_flatMap_bounds {α : Type} (f : α → List Bool) (P w : Nat)
    (hP : 1 ≤ P) (hf : ∀ x, (f x).length = P) (hw : ∀ x, ones (f x) = w)
    (xs : List α) (i len : Nat) (hhi : i + len ≤ xs.length * P) :
    (len / P - 1) * w ≤ ones ((xs.flatMap f).drop i |>.take len) ∧
    ones ((xs.flatMap f).drop i |>.take len) ≤ (len / P + 2) * w := by
  have htake_drop_eq : ∀ (xs : List α) (a b : Nat), a ≤ b → b ≤ xs.length →
      ((xs.flatMap f).drop (a * P)).take ((b - a) * P) = ((xs.drop a).take (b - a)).flatMap f := by
    intro xs a b hab hb
    have h1 : xs.flatMap f = (xs.take a).flatMap f ++ ((xs.drop a).take (b - a)).flatMap f ++ (xs.drop b).flatMap f := by
      have hxs : xs = xs.take a ++ (xs.drop a).take (b - a) ++ xs.drop b := by
        rw [List.append_assoc]
        have hdrop : xs.drop a = (xs.drop a).take (b - a) ++ (xs.drop a).drop (b - a) := (List.take_append_drop _ _).symm
        rw [List.drop_drop, show a + (b - a) = b by omega] at hdrop
        rw [← hdrop, List.take_append_drop]
      conv => lhs; rw [hxs]
      simp [List.flatMap_append]
    have hl1 : ((xs.take a).flatMap f).length = a * P := by
      rw [flatMap_length_const f P hf, List.length_take, Nat.min_eq_left (by omega)]
    have hl2 : (((xs.drop a).take (b - a)).flatMap f).length = (b - a) * P := by
      rw [flatMap_length_const f P hf, List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
    rw [h1, List.append_assoc, List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
        List.nil_append, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hsub_mono : ∀ (u : List Bool) (a1 a2 len1 len2 : Nat),
      a2 ≤ a1 → a1 + len1 ≤ a2 + len2 →
      ones ((u.drop a1).take len1) ≤ ones ((u.drop a2).take len2) := by
    intro u a1 a2 len1 len2 ha hle
    have hinner : (u.drop a1).take len1 = (((u.drop a2).take len2).drop (a1 - a2)).take len1 := by
      rw [List.drop_take, List.drop_drop, show a2 + (a1 - a2) = a1 by omega,
          List.take_take, Nat.min_eq_left (by omega)]
    rw [hinner]
    have h_le_take : ∀ (v : List Bool) (k : Nat), ones (v.take k) ≤ ones v := by
      intro v k
      conv => rhs; rw [← List.take_append_drop k v, ones_append]
      exact Nat.le_add_right _ _
    have h_le_drop : ∀ (v : List Bool) (k : Nat), ones (v.drop k) ≤ ones v := by
      intro v k
      conv => rhs; rw [← List.take_append_drop k v, ones_append]
      exact Nat.le_add_left _ _
    exact Nat.le_trans (h_le_take _ _) (h_le_drop _ _)
  let u := xs.flatMap f
  have hu_len : u.length = xs.length * P := flatMap_length_const f P hf xs
  constructor
  · -- Lower bound: if len / P ≤ 1 then LHS = 0; else pick q1 = i / P + 1, q2 = (i + len) / P
    by_cases hsmall : len / P ≤ 1
    · rw [show len / P - 1 = 0 by omega, Nat.zero_mul]; exact Nat.zero_le _
    · let q1 := i / P + 1; let q2 := (i + len) / P
      have hi_le : i ≤ q1 * P := by
        dsimp [q1]; rw [Nat.add_mul, Nat.one_mul]
        have hdm := Nat.div_add_mod i P; have hm := Nat.mod_lt i hP; rw [Nat.mul_comm] at hdm; omega
      have hq2_le : q2 * P ≤ i + len := by dsimp [q2]; rw [Nat.mul_comm]; exact Nat.mul_div_le (i + len) P
      have hq2_xs : q2 ≤ xs.length := by
        have hmul : P * q2 ≤ P * xs.length := by rw [Nat.mul_comm P q2, Nat.mul_comm P xs.length]; exact Nat.le_trans hq2_le hhi
        exact Nat.le_of_mul_le_mul_left hmul hP
      have hq_diff : len / P - 1 ≤ q2 - q1 := by
        have hdm1 := Nat.div_add_mod i P; have hm1 := Nat.mod_lt i hP
        have hdm2 := Nat.div_add_mod len P; have hm2 := Nat.mod_lt len hP
        have hge : i / P + len / P ≤ q2 := by
          dsimp [q2]; exact (Nat.le_div_iff_mul_le hP).mpr (by rw [Nat.add_mul, Nat.mul_comm (i / P), Nat.mul_comm (len / P)]; omega)
        dsimp [q1]; omega
      have hq12 : q1 ≤ q2 := by omega
      have heq := htake_drop_eq xs q1 q2 hq12 hq2_xs
      have hones_in : ones ((u.drop (q1 * P)).take ((q2 - q1) * P)) = (q2 - q1) * w := by
        dsimp [u]; rw [heq, ones_flatMap_const f w hw, List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
      have hle_sub := hsub_mono u (q1 * P) i ((q2 - q1) * P) len hi_le
        (by rw [← Nat.add_mul, Nat.add_sub_cancel' hq12]; exact hq2_le)
      rw [hones_in] at hle_sub
      exact Nat.le_trans (Nat.mul_le_mul_right w hq_diff) hle_sub
  · -- Upper bound: cover [i, i + len) by [q1 * P, q2 * P) with q1 = i / P, q2 = min xs.length ((i + len + P - 1) / P)
    let q1 := i / P; let q2 := min xs.length ((i + len + P - 1) / P)
    have hq1_le : q1 * P ≤ i := by dsimp [q1]; rw [Nat.mul_comm]; exact Nat.mul_div_le i P
    have hq2_ge : i + len ≤ q2 * P := by
      dsimp [q2]; by_cases hm : xs.length ≤ (i + len + P - 1) / P
      · rw [Nat.min_eq_left hm]; exact hhi
      · rw [Nat.min_eq_right (by omega)]
        have hdm := Nat.div_add_mod (i + len + P - 1) P; have hml := Nat.mod_lt (i + len + P - 1) hP
        rw [Nat.mul_comm]; omega
    have hq2_xs : q2 ≤ xs.length := Nat.min_le_left _ _
    have hq1_q2 : q1 ≤ q2 := by
      have hmul : P * q1 ≤ P * q2 := by
        rw [Nat.mul_comm P q1, Nat.mul_comm P q2]
        exact Nat.le_trans hq1_le (Nat.le_trans (Nat.le_add_right i len) hq2_ge)
      exact Nat.le_of_mul_le_mul_left hmul hP
    have hq_diff : q2 - q1 ≤ len / P + 2 := by
      have h1 : q2 ≤ (i + len + P - 1) / P := Nat.min_le_right _ _
      have hdm1 := Nat.div_add_mod i P; have hm1 := Nat.mod_lt i hP
      have hdm2 := Nat.div_add_mod len P; have hm2 := Nat.mod_lt len hP
      have hlt : i + len + P - 1 < (q1 + len / P + 3) * P := by
        dsimp [q1]; rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm (i / P), Nat.mul_comm (len / P)]; omega
      have hdiv_lt : (i + len + P - 1) / P < q1 + len / P + 3 :=
        (Nat.div_lt_iff_lt_mul hP).mpr hlt
      omega
    have heq := htake_drop_eq xs q1 q2 hq1_q2 hq2_xs
    have hones_out : ones ((u.drop (q1 * P)).take ((q2 - q1) * P)) = (q2 - q1) * w := by
      dsimp [u]; rw [heq, ones_flatMap_const f w hw, List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
    have hle_sub := hsub_mono u i (q1 * P) len ((q2 - q1) * P) hq1_le
      (by rw [← Nat.add_mul, Nat.add_sub_cancel' hq1_q2]; exact hq2_ge)
    rw [hones_out] at hle_sub
    exact Nat.le_trans hle_sub (Nat.mul_le_mul_right w hq_diff)

/-- Binary counter code sequence of `gCnt` frames, each `0 :: [b_0, ..., b_{w-1}]` (`b_j ∈ {1, 2}`). -/
private def frameCode (w g : Nat) : List Nat :=
  0 :: (List.range w).map (fun j => if (g / 2 ^ j) % 2 = 0 then 1 else 2)

private def counterCodes (gCnt w : Nat) : List Nat :=
  (List.range gCnt).flatMap (frameCode w)

private theorem frameCode_length (w g : Nat) : (frameCode w g).length = w + 1 := by
  simp [frameCode]

private theorem counterCodes_length (gCnt w : Nat) : (counterCodes gCnt w).length = gCnt * (w + 1) := by
  unfold counterCodes; rw [flatMap_length_const (frameCode w) (w + 1) (frameCode_length w), List.length_range]

private theorem counterCodes_getElem (gCnt w g j : Nat) (hg : g < gCnt) (hj : j < w + 1) :
    (counterCodes gCnt w)[g * (w + 1) + j]'(by rw [counterCodes_length]; have := Nat.mul_le_mul_right (w + 1) (by omega : g + 1 ≤ gCnt); rw [Nat.add_mul, Nat.one_mul] at this; omega) =
      if j = 0 then 0 else if (g / 2 ^ (j - 1)) % 2 = 0 then 1 else 2 := by
  unfold counterCodes
  rw [flatMap_getElem_const (frameCode w) (w + 1) (frameCode_length w) (List.range gCnt) g j (by simp; exact hg) hj]
  simp only [List.getElem_range]
  cases j with
  | zero => rfl
  | succ j' =>
    simp only [frameCode, List.getElem_cons_succ, List.getElem_map, List.getElem_range, Nat.add_sub_cancel]
    rfl

private theorem nat_eq_of_bits_eq (w a b : Nat) (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (hbits : ∀ j < w, (a / 2 ^ j) % 2 = (b / 2 ^ j) % 2) : a = b := by
  induction w generalizing a b with
  | zero => simp at ha hb; omega
  | succ w ih =>
    have h0 := hbits 0 (Nat.zero_lt_succ w); simp at h0
    have hdiv : a / 2 = b / 2 := by
      apply ih (a / 2) (b / 2) (by rw [Nat.pow_succ] at ha; omega) (by rw [Nat.pow_succ] at hb; omega)
      intro j hj
      have hj1 := hbits (j + 1) (by omega)
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hj1
      exact hj1
    omega

/-- Any matching slice of `counterCodes gCnt w` of length `2 * (w + 1)` forces identical start index. -/
private theorem counterCodes_slice_inj (gCnt w q1 q2 : Nat)
    (hg : gCnt ≤ 2 ^ w)
    (hq1 : q1 + 2 * (w + 1) ≤ gCnt * (w + 1)) (hq2 : q2 + 2 * (w + 1) ≤ gCnt * (w + 1))
    (heq : ∀ k (hk : k < 2 * (w + 1)),
      (counterCodes gCnt w)[q1 + k]'(by rw [counterCodes_length]; omega) =
      (counterCodes gCnt w)[q2 + k]'(by rw [counterCodes_length]; omega)) : q1 = q2 := by
  let P := w + 1
  have hP : 1 ≤ P := by dsimp [P]; omega
  -- Find offset t < P such that (q1 + t) % P = 0
  let t := (P - q1 % P) % P
  have ht : t < P := Nat.mod_lt _ hP
  have hdiv1 : (q1 + t) % P = 0 := by
    dsimp [t]; by_cases h0 : q1 % P = 0
    · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.add_zero]; exact h0
    · have hm := Nat.mod_lt q1 hP
      rw [Nat.mod_eq_of_lt (by omega : P - q1 % P < P), Nat.add_mod,
          Nat.mod_eq_of_lt (by omega : P - q1 % P < P),
          show q1 % P + (P - q1 % P) = P by omega, Nat.mod_self]
  let g1 := (q1 + t) / P
  have hq1t : q1 + t = g1 * P := by have := Nat.div_add_mod (q1 + t) P; rw [hdiv1, Nat.add_zero, Nat.mul_comm] at this; exact this.symm
  have hg1_lt : g1 < gCnt := by
    have : g1 * P < gCnt * P := by rw [← hq1t]; dsimp [P] at *; omega
    exact Nat.lt_of_mul_lt_mul_right this
  have hzero1 : (counterCodes gCnt w)[q1 + t]'(by rw [counterCodes_length]; dsimp [P] at *; omega) = 0 := by
    have h := counterCodes_getElem gCnt w g1 0 hg1_lt hP
    simpa only [hq1t, Nat.add_zero, ↓reduceIte] using h
  have hzero2 : (counterCodes gCnt w)[q2 + t]'(by rw [counterCodes_length]; dsimp [P] at *; omega) = 0 := by
    rw [← heq t (by dsimp [P] at *; omega)]; exact hzero1
  -- Therefore (q2 + t) % P = 0 as well!
  let g2 := (q2 + t) / P; let r2 := (q2 + t) % P
  have hr2_lt : r2 < P := Nat.mod_lt _ hP
  have hq2t_dm : g2 * P + r2 = q2 + t := by rw [Nat.mul_comm]; exact Nat.div_add_mod (q2 + t) P
  have hg2_lt : g2 < gCnt := by
    have : g2 * P < gCnt * P := by dsimp [P] at *; omega
    exact Nat.lt_of_mul_lt_mul_right this
  have hval2 := counterCodes_getElem gCnt w g2 r2 hg2_lt hr2_lt
  have hr2_zero : r2 = 0 := by
    have hval2' : (counterCodes gCnt w)[q2 + t]'(by rw [counterCodes_length]; dsimp [P] at *; omega) =
        if r2 = 0 then 0 else if (g2 / 2 ^ (r2 - 1)) % 2 = 0 then 1 else 2 := by
      simpa only [show g2 * (w + 1) + r2 = q2 + t from hq2t_dm] using hval2
    have h0 : (if r2 = 0 then 0 else if (g2 / 2 ^ (r2 - 1)) % 2 = 0 then 1 else 2) = 0 := hval2'.symm.trans hzero2
    by_cases hr0 : r2 = 0
    · exact hr0
    · rw [if_neg hr0] at h0; split at h0 <;> simp at h0
  have hq2t : q2 + t = g2 * P := by omega
  -- Compare the w payload bits at offsets t + 1 + j (0 ≤ j < w)
  have hg_eq : g1 = g2 := by
    apply nat_eq_of_bits_eq w g1 g2 (by omega) (by omega)
    intro j hj
    have he := heq (t + 1 + j) (by dsimp [P] at *; omega)
    have hv1 := counterCodes_getElem gCnt w g1 (j + 1) hg1_lt (by omega)
    have hv2 := counterCodes_getElem gCnt w g2 (j + 1) hg2_lt (by omega)
    have hi1 : g1 * P + (j + 1) = q1 + (t + 1 + j) := by omega
    have hi2 : g2 * P + (j + 1) = q2 + (t + 1 + j) := by omega
    simp only [hi1, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hv1
    simp only [hi2, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hv2
    have hbits_eq : (if (g1 / 2 ^ j) % 2 = 0 then 1 else 2) = (if (g2 / 2 ^ j) % 2 = 0 then 1 else 2) :=
      hv1.symm.trans (he.trans hv2)
    have hm1 := Nat.mod_lt (g1 / 2 ^ j) (by decide : 0 < 2)
    have hm2 := Nat.mod_lt (g2 / 2 ^ j) (by decide : 0 < 2)
    by_cases h1 : (g1 / 2 ^ j) % 2 = 0 <;> by_cases h2 : (g2 / 2 ^ j) % 2 = 0 <;> simp_all <;> omega
  rw [hg_eq] at hq1t; omega

/-- Ruler code sequence `T2` (`false ↦ u0`, `true ↦ m1`) for Region 2.
    Starts with `false`, followed by `M^2` pairs `(u, v) ∈ [0, M)^2`:
    `true :: replicate (S * (1 + u)) false ++ true :: replicate (S * (1 + 2 * M + v)) false`. -/
private def rulerPairCode (S M u v : Nat) : List Bool :=
  (true :: List.replicate (S * (1 + u)) false) ++ (true :: List.replicate (S * (1 + 2 * M + v)) false)

private def rulerCodes (S M : Nat) : List Bool :=
  (false :: (List.range (M * M)).flatMap (fun idx => rulerPairCode S M (idx / M) (idx % M))) ++ [true, false]

private theorem ones_rulerPairCode (S M u v : Nat) : ones (rulerPairCode S M u v) = 2 := by
  simp [rulerPairCode, ones_append, ones, ones_replicate_false]

private theorem rulerPairCode_length (S M u v : Nat) :
    (rulerPairCode S M u v).length = 2 + S * (2 + 2 * M + u + v) := by
  simp only [rulerPairCode, List.length_append, List.length_cons, List.length_replicate]
  rw [show S * (1 + u) + 1 + (S * (1 + 2 * M + v) + 1) = 2 + (S * (1 + u) + S * (1 + 2 * M + v)) by omega,
      ← Nat.mul_add]
  congr 1; congr 1; omega

private theorem ones_rulerCodes (S M : Nat) : ones (rulerCodes S M) = 2 * (M * M) + 1 := by
  unfold rulerCodes
  have hfm : ∀ (xs : List Nat), ones (xs.flatMap (fun idx => rulerPairCode S M (idx / M) (idx % M))) = 2 * xs.length := by
    intro xs; induction xs with
    | nil => simp [ones]
    | cons x rest ih => simp only [List.flatMap_cons, ones_append, ones_rulerPairCode, ih, List.length_cons]; omega
  simp [ones_append, ones, hfm, List.length_range]

private theorem rulerCodes_length_bounds (S M : Nat) (hS : 1 ≤ S) (hM : 8 ≤ M) :
    2 * S * M ^ 3 ≤ (rulerCodes S M).length ∧ (rulerCodes S M).length ≤ 6 * S * M ^ 3 := by
  have hfm_bounds : ∀ (xs : List Nat), (∀ x ∈ xs, x < M * M) →
      xs.length * (2 * S * M) ≤ (xs.flatMap (fun idx => rulerPairCode S M (idx / M) (idx % M))).length ∧
      (xs.flatMap (fun idx => rulerPairCode S M (idx / M) (idx % M))).length ≤ xs.length * (5 * S * M) := by
    intro xs; induction xs with
    | nil => intro _; simp
    | cons x rest ih =>
      intro hmem
      have hx := hmem x (List.mem_cons_self _ _)
      have hih := ih (fun y hy => hmem y (List.mem_cons_of_mem _ hy))
      have hdiv_lt : x / M < M := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; exact hx)
      have hmod_lt : x % M < M := Nat.mod_lt x (by omega)
      have hlen := rulerPairCode_length S M (x / M) (x % M)
      have hlo : 2 * S * M ≤ (rulerPairCode S M (x / M) (x % M)).length := by
        rw [hlen]
        have h1 : 2 * S * M = S * (2 * M) := by ac_rfl
        have h2 : S * (2 * M) ≤ S * (2 + 2 * M + x / M + x % M) :=
          Nat.mul_le_mul_left S (Nat.le_trans (Nat.le_add_left (2 * M) 2) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
        omega
      have hhi : (rulerPairCode S M (x / M) (x % M)).length ≤ 5 * S * M := by
        rw [hlen]
        have h2 : 2 ≤ S * M := Nat.le_trans (by omega) (Nat.mul_le_mul hS (by omega : 8 ≤ M))
        have h4 : S * (2 + 2 * M + x / M + x % M) ≤ S * (4 * M) := Nat.mul_le_mul_left S (by omega)
        have h5 : S * M + S * (4 * M) = 5 * S * M := by rw [← Nat.mul_add, show M + 4 * M = 5 * M by omega]; ac_rfl
        omega
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  have hb := hfm_bounds (List.range (M * M)) (fun x hx => List.mem_range.mp hx)
  rw [List.length_range] at hb
  have hM3 : M ^ 3 = M * M * M := by rw [Nat.pow_succ, Nat.pow_two]
  unfold rulerCodes; simp only [List.length_append, List.length_cons, List.length_nil]
  constructor
  · have h1 : M * M * (2 * S * M) = 2 * S * M ^ 3 := by rw [hM3]; ac_rfl
    omega
  · have h2 : M * M * (5 * S * M) = 5 * S * M ^ 3 := by rw [hM3]; ac_rfl
    have hSM3 : 8 ≤ S * M ^ 3 := by
      rw [hM3]; exact Nat.le_trans (by omega : 8 ≤ 1 * (8 * 8 * 8)) (Nat.mul_le_mul hS (Nat.mul_le_mul (Nat.mul_le_mul hM hM) hM))
    have h6 : 5 * S * M ^ 3 + S * M ^ 3 = 6 * S * M ^ 3 := by rw [← Nat.add_mul, show 5 * S + S = 6 * S by omega]
    omega

/-- Block encodings for the three regions (`B ≥ 8`). -/
private def encA (B : Nat) : Nat → List Bool
  | 0 => true :: true :: List.replicate (B - 2) false
  | 1 => true :: false :: true :: List.replicate (B - 3) false
  | _ => true :: false :: false :: true :: List.replicate (B - 4) false

private def encB (B : Nat) : Nat → List Bool
  | 0 => (true :: List.replicate (2 * B - 1) false) ++ (false :: true :: List.replicate (2 * B - 2) false)
  | 1 => (true :: List.replicate (2 * B - 1) false) ++ (false :: false :: true :: List.replicate (2 * B - 3) false)
  | _ => (true :: List.replicate (2 * B - 1) false) ++ (false :: false :: false :: true :: List.replicate (2 * B - 4) false)

private def enc2 (B : Nat) : Bool → List Bool
  | false => true :: List.replicate (B - 1) false
  | true  => false :: true :: List.replicate (B - 2) false

private theorem encA_length (B c : Nat) (hB : 8 ≤ B) : (encA B c).length = B := by
  cases c with | zero => simp [encA]; omega | succ c => cases c with | zero => simp [encA]; omega | succ _ => simp [encA]; omega

private theorem encA_ones (B c : Nat) : ones (encA B c) = 2 := by
  cases c with | zero => simp [encA, ones, ones_replicate_false] | succ c => cases c with | zero => simp [encA, ones, ones_replicate_false] | succ _ => simp [encA, ones, ones_replicate_false]

private theorem encB_length (B c : Nat) (hB : 8 ≤ B) : (encB B c).length = 4 * B := by
  cases c with | zero => simp [encB]; omega | succ c => cases c with | zero => simp [encB]; omega | succ _ => simp [encB]; omega

private theorem encB_ones (B c : Nat) : ones (encB B c) = 2 := by
  cases c with
  | zero => simp [encB, ones_append, ones, ones_replicate_false]
  | succ c => cases c with
    | zero => simp [encB, ones_append, ones, ones_replicate_false]
    | succ _ => simp [encB, ones_append, ones, ones_replicate_false]

private theorem enc2_length (B : Nat) (b : Bool) (hB : 8 ≤ B) : (enc2 B b).length = B := by
  cases b <;> (simp [enc2]; omega)

private theorem enc2_ones (B : Nat) (b : Bool) : ones (enc2 B b) = 1 := by
  cases b <;> simp [enc2, ones, ones_replicate_false]

/-- Unified `(B, S, M)` sharpness word parameters (`B ≥ 8, S ≥ 1, M ≥ 2 * bitLen B + 32`). -/
private def wExt (B S M : Nat) : Nat := bitLen (B * S * M) + 8
private def L0Ext (B S M : Nat) : Nat := (8 * S * M + 32) * B
private def LcutExt (B S M : Nat) : Nat := 2 * L0Ext B S M
private def g0Ext (B S M : Nat) : Nat := LcutExt B S M / (2 * (wExt B S M + 1)) + 1
private def KExt (B S M : Nat) : Nat := 2 * g0Ext B S M * (wExt B S M + 1)

private def reg1A (B S M : Nat) : List Bool := (counterCodes (2 * g0Ext B S M) (wExt B S M)).flatMap (encA B)
private def reg1B (B S M : Nat) : List Bool := (counterCodes (g0Ext B S M) (wExt B S M)).flatMap (encB B)
private def reg2 (B S M : Nat) : List Bool := (rulerCodes S M).flatMap (enc2 B)
private def Wext (B S M : Nat) : List Bool := reg1A B S M ++ reg1B B S M ++ reg2 B S M

private theorem reg1A_length (B S M : Nat) (hB : 8 ≤ B) : (reg1A B S M).length = KExt B S M * B := by
  unfold reg1A KExt; rw [flatMap_length_const _ B (fun c => encA_length B c hB), counterCodes_length]

private theorem reg1A_ones (B S M : Nat) : ones (reg1A B S M) = 2 * KExt B S M := by
  unfold reg1A KExt; rw [ones_flatMap_const _ 2 (encA_ones B), counterCodes_length]; omega

private theorem reg1B_length (B S M : Nat) (hB : 8 ≤ B) : (reg1B B S M).length = 2 * KExt B S M * B := by
  unfold reg1B KExt; rw [flatMap_length_const _ (4 * B) (fun c => encB_length B c hB), counterCodes_length, show 4 * B = 2 * (2 * B) by omega]; ac_rfl

private theorem reg1B_ones (B S M : Nat) : ones (reg1B B S M) = KExt B S M := by
  unfold reg1B KExt; rw [ones_flatMap_const _ 2 (encB_ones B), counterCodes_length]; ac_rfl

private theorem reg2_length (B S M : Nat) (hB : 8 ≤ B) : (reg2 B S M).length = (rulerCodes S M).length * B := by
  unfold reg2; rw [flatMap_length_const _ B (fun b => enc2_length B b hB)]

private theorem reg2_ones (B S M : Nat) : ones (reg2 B S M) = (rulerCodes S M).length := by
  unfold reg2; rw [ones_flatMap_const _ 1 (enc2_ones B), Nat.mul_one]

private theorem Wext_length_and_ones (B S M : Nat) (hB : 8 ≤ B) :
    (Wext B S M).length = (3 * KExt B S M + (rulerCodes S M).length) * B ∧
    ones (Wext B S M) = 3 * KExt B S M + (rulerCodes S M).length := by
  unfold Wext
  rw [List.length_append, List.length_append, reg1A_length B S M hB, reg1B_length B S M hB, reg2_length B S M hB,
      ones_append, ones_append, reg1A_ones, reg1B_ones, reg2_ones]
  constructor
  · rw [← Nat.add_mul, ← Nat.add_mul, show KExt B S M + 2 * KExt B S M = 3 * KExt B S M by omega]
  · omega

/-- Pairwise-disjoint `12 * B`-subwindow weight bands separating the three regions of `Wext`:
    - `reg1A` (block period `B`, weight `2`): every `12 * B`-subwindow has weight `≥ 22`;
    - `reg2`  (block period `B`, weight `1`): every `12 * B`-subwindow has weight in `[11, 14]`;
    - `reg1B` (block period `4 * B`, weight `2`): every `12 * B`-subwindow has weight `≤ 10`.
    Since `10 < 11` and `14 < 22`, the three regions are separated unambiguously by `12 * B`-window weights. -/
private theorem reg1A_sub12B_ones (B S M i : Nat) (hB : 8 ≤ B) (hi : i + 12 * B ≤ (reg1A B S M).length) :
    22 ≤ ones (((reg1A B S M).drop i).take (12 * B)) := by
  unfold reg1A at hi ⊢
  rw [flatMap_length_const _ B (fun c => encA_length B c hB)] at hi
  have h := (ones_subwindow_flatMap_bounds (encA B) B 2 (by omega) (fun c => encA_length B c hB) (encA_ones B) _ i (12 * B) hi).1
  rw [Nat.mul_div_cancel _ (by omega : 0 < B)] at h; exact h

private theorem reg1B_sub12B_ones (B S M i : Nat) (hB : 8 ≤ B) (hi : i + 12 * B ≤ (reg1B B S M).length) :
    ones (((reg1B B S M).drop i).take (12 * B)) ≤ 10 := by
  unfold reg1B at hi ⊢
  rw [flatMap_length_const _ (4 * B) (fun c => encB_length B c hB)] at hi
  have h := (ones_subwindow_flatMap_bounds (encB B) (4 * B) 2 (by omega) (fun c => encB_length B c hB) (encB_ones B) _ i (12 * B) hi).2
  rw [show 12 * B = 3 * (4 * B) by omega, Nat.mul_div_cancel _ (by omega : 0 < 4 * B)] at h
  rw [show 3 * (4 * B) = 12 * B by omega] at h; exact h

private theorem reg2_sub12B_ones (B S M i : Nat) (hB : 8 ≤ B) (hi : i + 12 * B ≤ (reg2 B S M).length) :
    11 ≤ ones (((reg2 B S M).drop i).take (12 * B)) ∧ ones (((reg2 B S M).drop i).take (12 * B)) ≤ 14 := by
  unfold reg2 at hi ⊢
  rw [flatMap_length_const _ B (fun b => enc2_length B b hB)] at hi
  have h := ones_subwindow_flatMap_bounds (enc2 B) B 1 (by omega) (fun b => enc2_length B b hB) (enc2_ones B) _ i (12 * B) hi
  rw [Nat.mul_div_cancel _ (by omega : 0 < B)] at h; exact h

/-- Exact start index of pair `k` in `rulerCodes S M` (after the initial `false`). -/
private def pairPos (S M : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => pairPos S M k + (rulerPairCode S M (k / M) (k % M)).length

private theorem pairPos_succ (S M k : Nat) :
    pairPos S M (k + 1) = pairPos S M k + (rulerPairCode S M (k / M) (k % M)).length := rfl

private theorem pairPos_mono (S M : Nat) {a b : Nat} (hab : a ≤ b) : pairPos S M a ≤ pairPos S M b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [pairPos_succ]; omega

private theorem pairPos_eq_prefix_len (S M k : Nat) :
    pairPos S M k = 1 + ((List.range k).flatMap (fun idx => rulerPairCode S M (idx / M) (idx % M))).length := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, pairPos_succ]
    omega

private theorem rulerCodes_len_eq_pairPos (S M : Nat) :
    (rulerCodes S M).length = pairPos S M (M * M) + 2 := by
  unfold rulerCodes; rw [List.length_append, List.length_cons, List.length_cons, List.length_cons, List.length_nil]
  have h := pairPos_eq_prefix_len S M (M * M); omega

private theorem rulerCodes_getElem_pair (S M idx off : Nat) (hidx : idx < M * M)
    (hoff : off < (rulerPairCode S M (idx / M) (idx % M)).length) :
    (rulerCodes S M)[pairPos S M idx + off]'(by
      have h1 := pairPos_mono S M (by omega : idx + 1 ≤ M * M)
      have h2 := rulerCodes_len_eq_pairPos S M
      rw [pairPos_succ] at h1; omega) =
    (rulerPairCode S M (idx / M) (idx % M))[off]'hoff := by
  have hrange_split : ∀ a k, List.range (a + 1 + k) = List.range a ++ a :: (List.range k).map (fun j => a + 1 + j) := by
    intro a k; induction k with
    | zero => rw [Nat.add_zero, List.range_succ]; rfl
    | succ k ih =>
      rw [show a + 1 + (k + 1) = (a + 1 + k) + 1 by omega, List.range_succ, ih, List.range_succ, List.map_append]
      simp [List.append_assoc]
  have hsplit : List.range (M * M) = List.range idx ++ idx :: ((List.range (M * M - idx - 1)).map (fun j => idx + 1 + j)) := by
    have := hrange_split idx (M * M - idx - 1)
    rwa [show idx + 1 + (M * M - idx - 1) = M * M by omega] at this
  let P1 := false :: (List.range idx).flatMap (fun j => rulerPairCode S M (j / M) (j % M))
  let P2 := rulerPairCode S M (idx / M) (idx % M)
  let P3 := (((List.range (M * M - idx - 1)).map (fun j => idx + 1 + j)).flatMap (fun j => rulerPairCode S M (j / M) (j % M))) ++ [true, false]
  have hrc : rulerCodes S M = P1 ++ P2 ++ P3 := by
    unfold rulerCodes; rw [hsplit, List.flatMap_append, List.flatMap_cons]
    dsimp [P1, P2, P3]; simp [List.cons_append, List.append_assoc]
  have hP1 : P1.length = pairPos S M idx := by dsimp [P1]; rw [pairPos_eq_prefix_len]; omega
  have hget : (P1 ++ P2 ++ P3)[pairPos S M idx + off]'(by
      rw [← hrc]; have h1 := pairPos_mono S M (by omega : idx + 1 ≤ M * M)
      have h2 := rulerCodes_len_eq_pairPos S M; rw [pairPos_succ] at h1; omega) = P2[off]'hoff := by
    rw [List.getElem_append_left (by rw [List.length_append, hP1]; dsimp [P2]; omega),
        List.getElem_append_right (by rw [hP1]; omega)]
    simp only [hP1, Nat.add_sub_cancel_left]
  simpa only [hrc] using hget

private theorem rulerCodes_getElem_zero (S M : Nat) :
    (rulerCodes S M)[0]'(by rw [rulerCodes_len_eq_pairPos]; omega) = false := by
  unfold rulerCodes; rfl

private theorem rulerCodes_getElem_tail (S M : Nat) :
    (rulerCodes S M)[pairPos S M (M * M)]'(by rw [rulerCodes_len_eq_pairPos]; omega) = true ∧
    (rulerCodes S M)[pairPos S M (M * M) + 1]'(by rw [rulerCodes_len_eq_pairPos]; omega) = false := by
  let P1 := false :: (List.range (M * M)).flatMap (fun j => rulerPairCode S M (j / M) (j % M))
  have hP1 : P1.length = pairPos S M (M * M) := by dsimp [P1]; rw [pairPos_eq_prefix_len]; omega
  have hrc : rulerCodes S M = P1 ++ [true, false] := rfl
  constructor
  · have h : (P1 ++ [true, false])[pairPos S M (M * M)]'(by rw [List.length_append, hP1]; simp) = true := by
      rw [List.getElem_append_right (by rw [hP1]; exact Nat.le_refl _)]; simp [hP1]
    simpa only [hrc] using h
  · have h : (P1 ++ [true, false])[pairPos S M (M * M) + 1]'(by rw [List.length_append, hP1]; simp) = false := by
      rw [List.getElem_append_right (by rw [hP1]; omega)]; simp [hP1, Nat.add_sub_cancel_left]
    simpa only [hrc] using h

private theorem rulerPairCode_getElem (S M u v t : Nat) (ht : t < (rulerPairCode S M u v).length) :
    (rulerPairCode S M u v)[t]'ht = (decide (t = 0) || decide (t = S * (1 + u) + 1)) := by
  unfold rulerPairCode
  by_cases hlt1 : t < S * (1 + u) + 1
  · rw [List.getElem_append_left (by simp; exact hlt1)]
    cases t with
    | zero => rfl
    | succ t' => simp [show t' + 1 ≠ S * (1 + u) + 1 by omega]
  · rw [List.getElem_append_right (by simp; omega)]
    have hsub : t - (true :: List.replicate (S * (1 + u)) false).length = t - (S * (1 + u) + 1) := by simp
    simp only [hsub]
    by_cases hte : t = S * (1 + u) + 1
    · subst hte; simp [Nat.sub_self]
    · have hgt : 1 ≤ t - (S * (1 + u) + 1) := by omega
      have hstep : ∀ (n k : Nat) (hk : k < (true :: List.replicate n false).length), 1 ≤ k →
          (true :: List.replicate n false)[k]'hk = false := by
        intro n k hk hk1; cases k with | zero => omega | succ k' => simp
      rw [hstep _ _ _ hgt]
      simp [show t ≠ 0 by omega, hte]

private theorem rulerCodes_no_adj_true (S M j : Nat) (hS : 1 ≤ S)
    (hj : j + 1 < (rulerCodes S M).length)
    (ht : (rulerCodes S M)[j]'(by omega) = true) :
    (rulerCodes S M)[j + 1]'hj = false := by
  have hlen := rulerCodes_len_eq_pairPos S M
  by_cases hj0 : j = 0
  · subst hj0; rw [rulerCodes_getElem_zero] at ht; cases ht
  · by_cases htail : pairPos S M (M * M) ≤ j
    · have hje : j = pairPos S M (M * M) := by omega
      subst hje; exact (rulerCodes_getElem_tail S M).2
    · have hex : ∀ n, 1 ≤ j → j < pairPos S M n → ∃ idx < n, pairPos S M idx ≤ j ∧ j < pairPos S M (idx + 1) := by
        intro n; induction n with
        | zero => intro h1 h2; change j < 1 at h2; omega
        | succ n ih =>
          intro h1 h2
          by_cases hge : pairPos S M n ≤ j
          · exact ⟨n, Nat.lt_succ_self n, hge, h2⟩
          · obtain ⟨idx, hlt, hlo, hhi⟩ := ih h1 (by omega)
            exact ⟨idx, by omega, hlo, hhi⟩
      obtain ⟨idx, hidx, hlo, hhi⟩ := hex (M * M) (by omega) (by omega)
      rw [pairPos_succ] at hhi
      let off := j - pairPos S M idx
      have hoff : off < (rulerPairCode S M (idx / M) (idx % M)).length := by dsimp [off]; omega
      have hge_eq : pairPos S M idx + off = j := by dsimp [off]; omega
      have hval := rulerCodes_getElem_pair S M idx off hidx hoff
      simp only [hge_eq] at hval; rw [ht] at hval
      let u := idx / M; let v := idx % M
      let a1 := S * (1 + u); let a2 := S * (1 + 2 * M + v)
      have ha1 : 1 ≤ a1 := Nat.mul_pos hS (Nat.add_pos_left (by decide) u)
      have ha2 : 1 ≤ a2 := Nat.mul_pos hS (Nat.add_pos_left (by omega) v)
      have hlen_uv : (rulerPairCode S M u v).length = a1 + a2 + 2 := by
        rw [rulerPairCode_length]; dsimp [a1, a2]
        rw [← Nat.mul_add, show 2 + 2 * M + u + v = 1 + u + (1 + 2 * M + v) by omega]; omega
      have hval_eval := rulerPairCode_getElem S M u v off hoff
      rw [← hval] at hval_eval
      have hoff_cases : off = 0 ∨ off = a1 + 1 := by
        by_cases h0 : off = 0
        · exact Or.inl h0
        · by_cases h1 : off = a1 + 1
          · exact Or.inr h1
          · simp [a1, h0, h1] at hval_eval
      have hoff1 : off + 1 < (rulerPairCode S M u v).length := by
        rw [hlen_uv]; rcases hoff_cases with h0 | h1 <;> omega
      have hnext := rulerCodes_getElem_pair S M idx (off + 1) hidx hoff1
      have hidx_next : pairPos S M idx + (off + 1) = j + 1 := by dsimp [off]; omega
      have hnext' : (rulerCodes S M)[j + 1]'hj = (rulerPairCode S M u v)[off + 1]'hoff1 := by
        simpa only [hidx_next] using hnext
      rw [hnext', rulerPairCode_getElem S M u v (off + 1) hoff1]
      rcases hoff_cases with h0 | h1
      · rw [h0]; simp [show 1 ≠ S * (1 + u) + 1 by dsimp [a1] at ha1; omega]
      · rw [h1]; simp [show a1 + 1 + 1 ≠ S * (1 + u) + 1 by dsimp [a1]; omega]

/-- Helper: exact characterization of every `true` position and its gap to the next `true` in `rulerCodes S M`. -/
private theorem rulerCodes_slice_inj (S M q1 q2 : Nat) (hS : 1 ≤ S) (hM : 8 ≤ M)
    (hq1 : q1 + (8 * S * M + 6) ≤ (rulerCodes S M).length)
    (hq2 : q2 + (8 * S * M + 6) ≤ (rulerCodes S M).length)
    (heq : ∀ k (hk : k < 8 * S * M + 6),
      (rulerCodes S M)[q1 + k]'(by omega) = (rulerCodes S M)[q2 + k]'(by omega)) : q1 = q2 := by
  have hlen := rulerCodes_len_eq_pairPos S M
  have hpair_le : ∀ idx, idx < M * M → (rulerPairCode S M (idx / M) (idx % M)).length ≤ 4 * S * M + 2 := by
    intro idx hidx
    have hdiv : idx / M < M := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; exact hidx)
    have hmod : idx % M < M := Nat.mod_lt idx (by omega)
    rw [rulerPairCode_length]
    have : S * (2 + 2 * M + idx / M + idx % M) ≤ S * (4 * M) := Nat.mul_le_mul_left S (by omega)
    have h4 : S * (4 * M) = 4 * S * M := by ac_rfl
    omega
  have hfind : ∀ n, n ≤ M * M → q1 < pairPos S M n → ∃ idx ≤ n, q1 ≤ pairPos S M idx ∧ pairPos S M idx ≤ q1 + (4 * S * M + 2) := by
    intro n; induction n with
    | zero => intro _ h; change q1 < 1 at h; exact ⟨0, Nat.le_refl 0, by change q1 ≤ 1; omega, by change 1 ≤ _; omega⟩
    | succ n ih =>
      intro hn hlt
      by_cases hle : q1 < pairPos S M n
      · obtain ⟨idx, h1, h2, h3⟩ := ih (by omega) hle; exact ⟨idx, by omega, h2, h3⟩
      · have hpl := hpair_le n (by omega)
        refine ⟨n + 1, Nat.le_refl _, by omega, ?_⟩
        rw [pairPos_succ]; omega
  have hq1_lt_end : q1 < pairPos S M (M * M) := by omega
  obtain ⟨idx1, hidx1_le, hq1_le_p1, hp1_le⟩ := hfind (M * M) (Nat.le_refl _) hq1_lt_end
  have h8SM : 8 * S * M = 4 * S * M + 4 * S * M := by rw [← Nat.add_mul, show 4 * S + 4 * S = 8 * S by omega]
  have hidx1_lt : idx1 < M * M := by
    by_cases h : idx1 < M * M
    · exact h
    · exfalso
      have heq' : idx1 = M * M := by omega
      subst heq'; omega
  let p1 := pairPos S M idx1
  let t := p1 - q1
  let u1 := idx1 / M; let v1 := idx1 % M
  have hu1_lt : u1 < M := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; exact hidx1_lt)
  have hv1_lt : v1 < M := Nat.mod_lt idx1 (by omega)
  let g1 := S * (1 + u1); let g2 := S * (1 + 2 * M + v1)
  have hg1_pos : 1 ≤ g1 := Nat.mul_pos hS (Nat.add_pos_left (by decide) u1)
  have hg1_le : g1 ≤ S * M := Nat.mul_le_mul_left S (by omega)
  have hg2_ge : S * (2 * M + 1) ≤ g2 := Nat.mul_le_mul_left S (by dsimp [v1]; omega)
  have hlen1 : (rulerPairCode S M u1 v1).length = g1 + g2 + 2 := by
    rw [rulerPairCode_length]; dsimp [g1, g2]
    rw [← Nat.mul_add, show 2 + 2 * M + u1 + v1 = 1 + u1 + (1 + 2 * M + v1) by omega]; omega
  have hpair1_le : g1 + g2 + 2 ≤ 4 * S * M + 2 := by rw [← hlen1]; exact hpair_le idx1 hidx1_lt
  have ht_le : t ≤ 4 * S * M + 2 := by dsimp [t, p1]; omega
  have hq1t : q1 + t = p1 := by dsimp [t, p1]; omega
  have ht_bound : t + g1 + g2 + 2 < 8 * S * M + 6 := by omega
  have hp1_end_le : p1 + g1 + g2 + 2 ≤ pairPos S M (M * M) := by
    have h1 := pairPos_mono S M (by omega : idx1 + 1 ≤ M * M)
    rw [pairPos_succ, hlen1] at h1; dsimp [p1]; omega
  have hp1_lt : p1 + g1 + g2 + 2 < (rulerCodes S M).length := by omega
  have hpat1_0 : (rulerCodes S M)[p1]'(by omega) = true := by
    have h := rulerCodes_getElem_pair S M idx1 0 hidx1_lt (by rw [hlen1]; omega)
    simp only [Nat.add_zero] at h; rw [rulerPairCode_getElem] at h; exact h
  have hpat1_f1 : ∀ d (hd1 : 1 ≤ d) (hd2 : d ≤ g1), (rulerCodes S M)[p1 + d]'(by omega) = false := by
    intro d hd1 hd2
    have h := rulerCodes_getElem_pair S M idx1 d hidx1_lt (by rw [hlen1]; omega)
    rw [rulerPairCode_getElem] at h
    simpa [g1, show d ≠ 0 by omega, show d ≠ S * (1 + u1) + 1 by dsimp [g1] at hd2; omega] using h
  have hpat1_m : (rulerCodes S M)[p1 + g1 + 1]'(by omega) = true := by
    have h := rulerCodes_getElem_pair S M idx1 (g1 + 1) hidx1_lt (by rw [hlen1]; omega)
    rw [rulerPairCode_getElem] at h
    simpa [Nat.add_assoc, g1] using h
  have hpat1_f2 : ∀ d (hd1 : 1 ≤ d) (hd2 : d ≤ g2), (rulerCodes S M)[p1 + g1 + 1 + d]'(by omega) = false := by
    intro d hd1 hd2
    have h := rulerCodes_getElem_pair S M idx1 (g1 + 1 + d) hidx1_lt (by rw [hlen1]; omega)
    rw [rulerPairCode_getElem] at h
    simpa [Nat.add_assoc, g1, show d ≠ 0 by omega, show g1 + 1 + d ≠ 0 by omega, show g1 + 1 + d ≠ S * (1 + u1) + 1 by dsimp [g1]; omega] using h
  have hpat1_end : (rulerCodes S M)[p1 + g1 + g2 + 2]'(by omega) = true := by
    have hnext_eq : p1 + g1 + g2 + 2 = pairPos S M (idx1 + 1) := by dsimp [p1]; rw [pairPos_succ, hlen1]; omega
    by_cases hlast : idx1 + 1 < M * M
    · have h := rulerCodes_getElem_pair S M (idx1 + 1) 0 hlast (by rw [rulerPairCode_length]; omega)
      simp only [Nat.add_zero] at h; rw [rulerPairCode_getElem] at h
      simpa only [hnext_eq] using h
    · have heq' : idx1 + 1 = M * M := by omega
      have h := (rulerCodes_getElem_tail S M).1
      simpa only [hnext_eq, heq'] using h
  let p2 := q2 + t
  have hp2_def : p2 = q2 + t := rfl
  have hp2_bound : p2 + g1 + g2 + 2 < (rulerCodes S M).length := by omega
  have hp2_0 : (rulerCodes S M)[p2]'(by omega) = true := by
    have h := heq t (by omega)
    have h' : (rulerCodes S M)[p1]'(by omega) = (rulerCodes S M)[p2]'(by omega) := by simpa only [hq1t, ← hp2_def] using h
    exact h'.symm.trans hpat1_0
  have hp2_f1 : ∀ d (hd1 : 1 ≤ d) (hd2 : d ≤ g1), (rulerCodes S M)[p2 + d]'(by omega) = false := by
    intro d hd1 hd2
    have h := heq (t + d) (by omega)
    have h' : (rulerCodes S M)[p1 + d]'(by omega) = (rulerCodes S M)[p2 + d]'(by omega) := by
      simpa only [show q1 + (t + d) = p1 + d by omega, show q2 + (t + d) = p2 + d by omega] using h
    exact h'.symm.trans (hpat1_f1 d hd1 hd2)
  have hp2_m : (rulerCodes S M)[p2 + g1 + 1]'(by omega) = true := by
    have h := heq (t + g1 + 1) (by omega)
    have h' : (rulerCodes S M)[p1 + g1 + 1]'(by omega) = (rulerCodes S M)[p2 + g1 + 1]'(by omega) := by
      simpa only [show q1 + (t + g1 + 1) = p1 + g1 + 1 by omega, show q2 + (t + g1 + 1) = p2 + g1 + 1 by omega] using h
    exact h'.symm.trans hpat1_m
  have hp2_f2 : ∀ d (hd1 : 1 ≤ d) (hd2 : d ≤ g2), (rulerCodes S M)[p2 + g1 + 1 + d]'(by omega) = false := by
    intro d hd1 hd2
    have h := heq (t + g1 + 1 + d) (by omega)
    have h' : (rulerCodes S M)[p1 + g1 + 1 + d]'(by omega) = (rulerCodes S M)[p2 + g1 + 1 + d]'(by omega) := by
      simpa only [show q1 + (t + g1 + 1 + d) = p1 + g1 + 1 + d by omega, show q2 + (t + g1 + 1 + d) = p2 + g1 + 1 + d by omega] using h
    exact h'.symm.trans (hpat1_f2 d hd1 hd2)
  have hp2_end : (rulerCodes S M)[p2 + g1 + g2 + 2]'(by omega) = true := by
    have h := heq (t + g1 + g2 + 2) (by omega)
    have h' : (rulerCodes S M)[p1 + g1 + g2 + 2]'(by omega) = (rulerCodes S M)[p2 + g1 + g2 + 2]'(by omega) := by
      simpa only [show q1 + (t + g1 + g2 + 2) = p1 + g1 + g2 + 2 by omega, show q2 + (t + g1 + g2 + 2) = p2 + g1 + g2 + 2 by omega] using h
    exact h'.symm.trans hpat1_end
  have hp2_ne0 : p2 ≠ 0 := by intro h0; simp only [h0, rulerCodes_getElem_zero] at hp2_0; cases hp2_0
  have hp2_lt_end : p2 < pairPos S M (M * M) := by omega
  have hfind2 : ∀ n, 1 ≤ p2 → p2 < pairPos S M n → ∃ idx < n, pairPos S M idx ≤ p2 ∧ p2 < pairPos S M (idx + 1) := by
    intro n; induction n with
    | zero => intro h1 h2; change p2 < 1 at h2; omega
    | succ n ih =>
      intro h1 h2
      by_cases hge : pairPos S M n ≤ p2
      · exact ⟨n, Nat.lt_succ_self n, hge, h2⟩
      · obtain ⟨idx, hlt, hlo, hhi⟩ := ih h1 (by omega); exact ⟨idx, by omega, hlo, hhi⟩
  obtain ⟨idx2, hidx2_lt, hp2_lo, hp2_hi⟩ := hfind2 (M * M) (by omega) hp2_lt_end
  rw [pairPos_succ] at hp2_hi
  let u2 := idx2 / M; let v2 := idx2 % M
  let h1 := S * (1 + u2); let h2 := S * (1 + 2 * M + v2)
  have hu2_lt : u2 < M := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; exact hidx2_lt)
  have hv2_lt : v2 < M := Nat.mod_lt idx2 (by omega)
  have hh1_pos : 1 ≤ h1 := Nat.mul_pos hS (Nat.add_pos_left (by decide) u2)
  have hh2_pos : 1 ≤ h2 := Nat.mul_pos hS (Nat.add_pos_left (by omega) v2)
  have hlen2 : (rulerPairCode S M u2 v2).length = h1 + h2 + 2 := by
    rw [rulerPairCode_length]; dsimp [h1, h2]
    rw [← Nat.mul_add, show 2 + 2 * M + u2 + v2 = 1 + u2 + (1 + 2 * M + v2) by omega]; omega
  let off2 := p2 - pairPos S M idx2
  have hoff2_eq : pairPos S M idx2 + off2 = p2 := by dsimp [off2]; omega
  have hlen2_eq : (rulerPairCode S M (idx2 / M) (idx2 % M)).length = (rulerPairCode S M u2 v2).length := rfl
  have hoff2 : off2 < (rulerPairCode S M u2 v2).length := by omega
  have hval2 := rulerCodes_getElem_pair S M idx2 off2 hidx2_lt hoff2
  have hval2' : true = (decide (off2 = 0) || decide (off2 = h1 + 1)) := by
    rw [rulerPairCode_getElem] at hval2
    have htmp : (rulerCodes S M)[p2]'(by omega) = (decide (off2 = 0) || decide (off2 = h1 + 1)) := by
      simpa only [hoff2_eq, h1] using hval2
    exact hp2_0.symm.trans htmp
  have hoff2_cases : off2 = 0 ∨ off2 = h1 + 1 := by
    by_cases ha : off2 = 0; · exact Or.inl ha
    · by_cases hb : off2 = h1 + 1; · exact Or.inr hb
      · simp [ha, hb] at hval2'
  have hoff2_zero : off2 = 0 := by
    rcases hoff2_cases with h0 | hmid
    · exact h0
    · exfalso
      have hh2_gt : g1 + 1 ≤ h2 := by
        have h2ge : S * (2 * M + 1) ≤ h2 := Nat.mul_le_mul_left S (by dsimp [v2]; omega)
        have hSM : S * M + 1 ≤ S * (2 * M + 1) := by
          have : S * M + S * 1 ≤ S * (2 * M + 1) := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left S (by omega)
          omega
        omega
      have hoff_m : h1 + 1 + (g1 + 1) < (rulerPairCode S M u2 v2).length := by rw [hlen2]; omega
      have hfm := rulerCodes_getElem_pair S M idx2 (h1 + 1 + (g1 + 1)) hidx2_lt hoff_m
      rw [rulerPairCode_getElem] at hfm
      have hidx_eq : pairPos S M idx2 + (h1 + 1 + (g1 + 1)) = p2 + g1 + 1 := by omega
      have hfm' : (rulerCodes S M)[p2 + g1 + 1]'(by omega) = (decide (h1 + 1 + (g1 + 1) = 0) || decide (h1 + 1 + (g1 + 1) = S * (1 + u2) + 1)) := by
        simpa only [hidx_eq] using hfm
      rw [hp2_m] at hfm'
      simp [h1, show h1 + 1 + (g1 + 1) ≠ 0 by omega, show h1 + 1 + (g1 + 1) ≠ S * (1 + u2) + 1 by dsimp [h1]; omega] at hfm'
  have hp2_eq : p2 = pairPos S M idx2 := by omega
  have hg1_eq_h1 : g1 = h1 := by
    by_cases hlt : g1 < h1
    · exfalso
      have hfm := rulerCodes_getElem_pair S M idx2 (g1 + 1) hidx2_lt (by rw [hlen2]; omega)
      rw [rulerPairCode_getElem] at hfm
      have hfm' : (rulerCodes S M)[p2 + g1 + 1]'(by omega) = (decide (g1 + 1 = 0) || decide (g1 + 1 = S * (1 + u2) + 1)) := by
        simpa only [show pairPos S M idx2 + (g1 + 1) = p2 + g1 + 1 by omega] using hfm
      rw [hp2_m] at hfm'
      simp [show g1 + 1 ≠ S * (1 + u2) + 1 by dsimp [h1] at hlt; omega] at hfm'
    · by_cases hgt : h1 < g1
      · exfalso
        have hfm := rulerCodes_getElem_pair S M idx2 (h1 + 1) hidx2_lt (by rw [hlen2]; omega)
        rw [rulerPairCode_getElem] at hfm
        have hfm' : (rulerCodes S M)[p2 + (h1 + 1)]'(by omega) = (decide (h1 + 1 = 0) || decide (h1 + 1 = S * (1 + u2) + 1)) := by
          simpa only [show pairPos S M idx2 + (h1 + 1) = p2 + (h1 + 1) by omega] using hfm
        rw [hp2_f1 (h1 + 1) (by omega) (by omega)] at hfm'
        simp [h1] at hfm'
      · omega
  have hg2_eq_h2 : g2 = h2 := by
    by_cases hlt : g2 < h2
    · exfalso
      have hfm := rulerCodes_getElem_pair S M idx2 (h1 + 1 + (g2 + 1)) hidx2_lt (by rw [hlen2]; omega)
      rw [rulerPairCode_getElem] at hfm
      have hfm' : (rulerCodes S M)[p2 + g1 + g2 + 2]'(by omega) = (decide (h1 + 1 + (g2 + 1) = 0) || decide (h1 + 1 + (g2 + 1) = S * (1 + u2) + 1)) := by
        simpa only [show pairPos S M idx2 + (h1 + 1 + (g2 + 1)) = p2 + g1 + g2 + 2 by omega] using hfm
      rw [hp2_end] at hfm'
      simp [show h1 + 1 + (g2 + 1) ≠ 0 by omega, show h1 + 1 + (g2 + 1) ≠ S * (1 + u2) + 1 by dsimp [h1]; omega] at hfm'
    · by_cases hgt : h2 < g2
      · exfalso
        have hnext_eq : p2 + g1 + 1 + (h2 + 1) = pairPos S M (idx2 + 1) := by rw [pairPos_succ, hlen2]; omega
        have htrue_next : (rulerCodes S M)[p2 + g1 + 1 + (h2 + 1)]'(by omega) = true := by
          by_cases hlast : idx2 + 1 < M * M
          · have h := rulerCodes_getElem_pair S M (idx2 + 1) 0 hlast (by rw [rulerPairCode_length]; omega)
            simp only [Nat.add_zero] at h; rw [rulerPairCode_getElem] at h
            simpa only [hnext_eq] using h
          · have heq' : idx2 + 1 = M * M := by omega
            have h := (rulerCodes_getElem_tail S M).1
            simpa only [hnext_eq, heq'] using h
        have hf := hp2_f2 (h2 + 1) (by omega) (by omega)
        rw [hf] at htrue_next; cases htrue_next
      · omega
  have hu_eq : u1 = u2 := by
    have h1u := Nat.eq_of_mul_eq_mul_left hS (hg1_eq_h1 : S * (1 + u1) = S * (1 + u2)); omega
  have hv_eq : v1 = v2 := by
    have h1v := Nat.eq_of_mul_eq_mul_left hS (hg2_eq_h2 : S * (1 + 2 * M + v1) = S * (1 + 2 * M + v2)); omega
  have hidx_eq : idx1 = idx2 := by
    have hd1 := Nat.div_add_mod idx1 M; have hd2 := Nat.div_add_mod idx2 M
    rw [show idx1 / M = idx2 / M from hu_eq, show idx1 % M = idx2 % M from hv_eq] at hd1; omega
  have hp12 : p1 = p2 := by dsimp [p1]; rw [hidx_eq, ← hp2_eq]
  dsimp [p2] at hp12; omega

/-- Helper: `counterCodes` entries are always `< 3`. -/
private theorem counterCodes_lt_three (gCnt w i : Nat) (hi : i < (counterCodes gCnt w).length) :
    (counterCodes gCnt w)[i]'hi < 3 := by
  rw [counterCodes_length] at hi
  let g := i / (w + 1); let j := i % (w + 1)
  have hg : g < gCnt := (Nat.div_lt_iff_lt_mul (by omega)).mpr hi
  have hj : j < w + 1 := Nat.mod_lt i (by omega)
  have hdm : g * (w + 1) + j = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i (w + 1)
  have h := counterCodes_getElem gCnt w g j hg hj
  have h' : (counterCodes gCnt w)[i]'(by rw [counterCodes_length]; exact hi) =
      (if j = 0 then 0 else if (g / 2 ^ (j - 1)) % 2 = 0 then 1 else 2) := by simpa only [hdm] using h
  rw [h']; split <;> (try split) <;> omega

/-- Pure-interior uniqueness for `reg1A`: `0001` aligns `i % B`, then `counterCodes_slice_inj` gives `i1 = i2`. -/
private theorem reg1A_interior_inj (B S M i1 i2 : Nat) (hB : 8 ≤ B)
    (hg : 2 * g0Ext B S M ≤ 2 ^ (wExt B S M))
    (hi1 : i1 + (2 * (wExt B S M + 1) + 2) * B ≤ (reg1A B S M).length)
    (hi2 : i2 + (2 * (wExt B S M + 1) + 2) * B ≤ (reg1A B S M).length)
    (heq : ∀ k (hk : k < (2 * (wExt B S M + 1) + 2) * B),
      (reg1A B S M)[i1 + k]'(by omega) = (reg1A B S M)[i2 + k]'(by omega)) : i1 = i2 := by
  let cs := counterCodes (2 * g0Ext B S M) (wExt B S M)
  have hcs_len : cs.length = (2 * g0Ext B S M) * (wExt B S M + 1) := counterCodes_length _ _
  have hlen : (reg1A B S M).length = cs.length * B := flatMap_length_const _ B (fun c => encA_length B c hB) cs
  have henc_get : ∀ c r (hr : r < B), (encA B c)[r]'(by rw [encA_length B c hB]; exact hr) =
      if r = 0 then true
      else if r = 1 then decide (c = 0)
      else if r = 2 then decide (c = 1)
      else if r = 3 then decide (c ≠ 0 ∧ c ≠ 1)
      else false := by
    intro c r hr
    cases c with
    | zero =>
      cases r with | zero => rfl | succ r => cases r with | zero => rfl | succ r =>
        simp only [encA, List.getElem_cons_succ, List.getElem_replicate]; cases r with | zero => rfl | succ r => cases r with | zero => rfl | succ _ => rfl
    | succ c =>
      cases c with
      | zero =>
        cases r with | zero => rfl | succ r => cases r with | zero => rfl | succ r => cases r with | zero => rfl | succ r =>
          simp only [encA, List.getElem_cons_succ, List.getElem_replicate]; cases r with | zero => rfl | succ _ => rfl
      | succ c =>
        cases r with | zero => rfl | succ r => cases r with | zero => rfl | succ r => cases r with | zero => rfl | succ r => cases r with | zero => rfl | succ r =>
          simp only [encA, List.getElem_cons_succ, List.getElem_replicate]; rfl
  have hget : ∀ j (hj : j < (reg1A B S M).length),
      (reg1A B S M)[j]'hj =
        (encA B (cs[j / B]'((Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [← hlen]; exact hj))))[j % B]'(by rw [encA_length B _ hB]; exact Nat.mod_lt j (by omega)) := by
    intro j hj
    have hq : j / B < cs.length := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [← hlen]; exact hj)
    have hr : j % B < B := Nat.mod_lt j (by omega)
    have hdm : j / B * B + j % B = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod j B
    have h := flatMap_getElem_const (encA B) B (fun c => encA_length B c hB) cs (j / B) (j % B) hq hr
    simpa only [hdm] using h
  have hFFFT : ∀ j (hj : j + 3 < (reg1A B S M).length),
      ((reg1A B S M)[j]'(by omega) = false ∧ (reg1A B S M)[j + 1]'(by omega) = false ∧
       (reg1A B S M)[j + 2]'(by omega) = false ∧ (reg1A B S M)[j + 3]'hj = true) ↔ j % B = B - 3 := by
    intro j hj
    have hdiv_same : ∀ d, j % B + d < B → (j + d) / B = j / B ∧ (j + d) % B = j % B + d := by
      intro d hd
      have hdm := Nat.div_add_mod j B
      have h1 : j + d = (j % B + d) + B * (j / B) := by omega
      constructor
      · rw [h1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hd, Nat.zero_add]
      · rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩
      have hrm := Nat.mod_lt j (by omega : 0 < B)
      by_cases hr3 : j % B ≤ 3
      · have h0s := hget j (by omega); rw [henc_get _ _ (Nat.mod_lt j (by omega))] at h0s
        have h1s := hget (j + 1) (by omega); rw [henc_get _ _ (Nat.mod_lt (j + 1) (by omega))] at h1s
        have h2s := hget (j + 2) (by omega); rw [henc_get _ _ (Nat.mod_lt (j + 2) (by omega))] at h2s
        have h3s := hget (j + 3) hj; rw [henc_get _ _ (Nat.mod_lt (j + 3) (by omega))] at h3s
        have hd1 := hdiv_same 1 (by omega); have hd2 := hdiv_same 2 (by omega); have hd3 := hdiv_same 3 (by omega)
        simp only [hd1.1, hd1.2] at h1s; simp only [hd2.1, hd2.2] at h2s; simp only [hd3.1, hd3.2] at h3s
        let c := cs[j / B]'((Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [← hlen]; omega))
        change _ = (if j % B = 0 then true else if j % B = 1 then decide (c = 0) else if j % B = 2 then decide (c = 1) else if j % B = 3 then decide (c ≠ 0 ∧ c ≠ 1) else false) at h0s
        change _ = (if j % B + 1 = 0 then true else if j % B + 1 = 1 then decide (c = 0) else if j % B + 1 = 2 then decide (c = 1) else if j % B + 1 = 3 then decide (c ≠ 0 ∧ c ≠ 1) else false) at h1s
        change _ = (if j % B + 2 = 0 then true else if j % B + 2 = 1 then decide (c = 0) else if j % B + 2 = 2 then decide (c = 1) else if j % B + 2 = 3 then decide (c ≠ 0 ∧ c ≠ 1) else false) at h2s
        change _ = (if j % B + 3 = 0 then true else if j % B + 3 = 1 then decide (c = 0) else if j % B + 3 = 2 then decide (c = 1) else if j % B + 3 = 3 then decide (c ≠ 0 ∧ c ≠ 1) else false) at h3s
        match hrm_val : j % B with
        | 0 => rw [hrm_val] at h0s; simp [h0] at h0s
        | 1 => rw [hrm_val] at h0s h1s h2s; by_cases hc0 : c = 0 <;> by_cases hc1 : c = 1 <;> simp_all
        | 2 => rw [hrm_val] at h0s h1s h3s; simp [h0, h1, h3] at h0s h1s h3s
        | 3 => rw [hrm_val] at h0s h3s; simp [h0, h3] at h0s h3s
        | _ + 4 => omega
      · by_cases hmid : j % B + 3 < B
        · have h3s := hget (j + 3) hj; rw [henc_get _ _ (Nat.mod_lt (j + 3) (by omega)), (hdiv_same 3 hmid).2] at h3s
          have : j % B + 3 ≠ 0 ∧ j % B + 3 ≠ 1 ∧ j % B + 3 ≠ 2 ∧ j % B + 3 ≠ 3 := by omega
          simp [this.1, this.2.1, this.2.2.1, this.2.2.2, h3] at h3s
        · by_cases heq3 : j % B = B - 3
          · exact heq3
          · by_cases heq2 : j % B = B - 2
            · have h2s := hget (j + 2) (by omega); rw [henc_get _ _ (Nat.mod_lt (j + 2) (by omega))] at h2s
              have hm2 : (j + 2) % B = 0 := by rw [Nat.add_mod, heq2, Nat.mod_eq_of_lt (by omega : 2 < B), show B - 2 + 2 = B by omega, Nat.mod_self]
              rw [hm2] at h2s; simp [h2] at h2s
            · have heq1 : j % B = B - 1 := by omega
              have h1s := hget (j + 1) (by omega); rw [henc_get _ _ (Nat.mod_lt (j + 1) (by omega))] at h1s
              have hm1 : (j + 1) % B = 0 := by rw [Nat.add_mod, heq1, Nat.mod_eq_of_lt (by omega : 1 < B), show B - 1 + 1 = B by omega, Nat.mod_self]
              rw [hm1] at h1s; simp [h1] at h1s
    · intro hmod
      have h0s := hget j (by omega); rw [henc_get _ _ (Nat.mod_lt j (by omega)), hmod] at h0s
      have h1s := hget (j + 1) (by omega); rw [henc_get _ _ (Nat.mod_lt (j + 1) (by omega)), (hdiv_same 1 (by omega)).2, hmod] at h1s
      have h2s := hget (j + 2) (by omega); rw [henc_get _ _ (Nat.mod_lt (j + 2) (by omega)), (hdiv_same 2 (by omega)).2, hmod] at h2s
      have h3s := hget (j + 3) hj; rw [henc_get _ _ (Nat.mod_lt (j + 3) (by omega))] at h3s
      have hm3 : (j + 3) % B = 0 := by rw [Nat.add_mod, hmod, Nat.mod_eq_of_lt (by omega : 3 < B), show B - 3 + 3 = B by omega, Nat.mod_self]
      rw [hm3] at h3s
      simp only [show B - 3 ≠ 0 by omega, show B - 3 ≠ 1 by omega, show B - 3 ≠ 2 by omega, show B - 3 ≠ 3 by omega,
                 show B - 3 + 1 ≠ 0 by omega, show B - 3 + 1 ≠ 1 by omega, show B - 3 + 1 ≠ 2 by omega, show B - 3 + 1 ≠ 3 by omega,
                 show B - 3 + 2 ≠ 0 by omega, show B - 3 + 2 ≠ 1 by omega, show B - 3 + 2 ≠ 2 by omega, show B - 3 + 2 ≠ 3 by omega, ↓reduceIte] at h0s h1s h2s h3s
      exact ⟨h0s, h1s, h2s, h3s⟩
  let d0 := (2 * B - 3 - i1 % B) % B
  have hd0_lt : d0 < B := Nat.mod_lt _ (by omega)
  have hd0_mod : (i1 + d0) % B = B - 3 := by
    have hm := Nat.mod_lt i1 (by omega : 0 < B)
    by_cases hle : i1 % B ≤ B - 3
    · have h1 : d0 = B - 3 - i1 % B := by
        dsimp [d0]; rw [show 2 * B - 3 - i1 % B = (B - 3 - i1 % B) + B by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [Nat.add_mod, h1, Nat.mod_eq_of_lt (by omega : B - 3 - i1 % B < B),
          show i1 % B + (B - 3 - i1 % B) = B - 3 by omega, Nat.mod_eq_of_lt (by omega)]
    · have h1 : d0 = 2 * B - 3 - i1 % B := by dsimp [d0]; exact Nat.mod_eq_of_lt (by omega)
      rw [Nat.add_mod, h1, Nat.mod_eq_of_lt (by omega : 2 * B - 3 - i1 % B < B),
          show i1 % B + (2 * B - 3 - i1 % B) = (B - 3) + B by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hL_ge : 2 * B ≤ (2 * (wExt B S M + 1) + 2) * B := Nat.mul_le_mul_right B (by omega)
  have hff1 := (hFFFT (i1 + d0) (by omega)).mpr hd0_mod
  have hff2 : (reg1A B S M)[i2 + d0]'(by omega) = false ∧ (reg1A B S M)[i2 + d0 + 1]'(by omega) = false ∧
      (reg1A B S M)[i2 + d0 + 2]'(by omega) = false ∧ (reg1A B S M)[i2 + d0 + 3]'(by omega) = true := by
    have e0 := heq d0 (by omega)
    have e1 := heq (d0 + 1) (by omega); simp only [← Nat.add_assoc] at e1
    have e2 := heq (d0 + 2) (by omega); simp only [← Nat.add_assoc] at e2
    have e3 := heq (d0 + 3) (by omega); simp only [← Nat.add_assoc] at e3
    exact ⟨e0.symm.trans hff1.1, e1.symm.trans hff1.2.1, e2.symm.trans hff1.2.2.1, e3.symm.trans hff1.2.2.2⟩
  have hmod2 := (hFFFT (i2 + d0) (by omega)).mp hff2
  have hmod_eq : i1 % B = i2 % B := by
    have hm1 := Nat.mod_lt i1 (by omega : 0 < B); have hm2 := Nat.mod_lt i2 (by omega : 0 < B)
    have hmd0 := Nat.mod_lt d0 (by omega : 0 < B)
    rw [Nat.add_mod] at hd0_mod hmod2
    by_cases h1 : i1 % B + d0 % B < B <;> by_cases h2 : i2 % B + d0 % B < B
    · rw [Nat.mod_eq_of_lt h1] at hd0_mod; rw [Nat.mod_eq_of_lt h2] at hmod2; omega
    · rw [Nat.mod_eq_of_lt h1] at hd0_mod; rw [show i2 % B + d0 % B = (i2 % B + d0 % B - B) + B by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod2; omega
    · rw [show i1 % B + d0 % B = (i1 % B + d0 % B - B) + B by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hd0_mod; rw [Nat.mod_eq_of_lt h2] at hmod2; omega
    · rw [show i1 % B + d0 % B = (i1 % B + d0 % B - B) + B by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hd0_mod
      rw [show i2 % B + d0 % B = (i2 % B + d0 % B - B) + B by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod2; omega
  let al := (B - i1 % B) % B
  have hal_lt : al < B := Nat.mod_lt _ (by omega)
  have hdiv1 : (i1 + al) % B = 0 := by
    dsimp [al]; by_cases h0 : i1 % B = 0
    · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.add_zero]; exact h0
    · have hm := Nat.mod_lt i1 (by omega : 0 < B)
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : B - i1 % B < B), Nat.mod_eq_of_lt (by omega : B - i1 % B < B),
          show i1 % B + (B - i1 % B) = B by omega, Nat.mod_self]
  have hdiv2 : (i2 + al) % B = 0 := by rw [Nat.add_mod, ← hmod_eq, ← Nat.add_mod]; exact hdiv1
  let q1 := (i1 + al) / B; let q2 := (i2 + al) / B
  have hq1_eq : i1 + al = q1 * B := by have := Nat.div_add_mod (i1 + al) B; rw [hdiv1, Nat.add_zero, Nat.mul_comm] at this; exact this.symm
  have hq2_eq : i2 + al = q2 * B := by have := Nat.div_add_mod (i2 + al) B; rw [hdiv2, Nat.add_zero, Nat.mul_comm] at this; exact this.symm
  have hq1_le : q1 + 2 * (wExt B S M + 1) ≤ (2 * g0Ext B S M) * (wExt B S M + 1) := by
    have hmul : B * (q1 + 2 * (wExt B S M + 1)) ≤ B * ((2 * g0Ext B S M) * (wExt B S M + 1)) := by
      rw [Nat.mul_comm B, Nat.mul_comm B, Nat.add_mul, ← hq1_eq, ← hcs_len, ← hlen]
      have : (2 * (wExt B S M + 1) + 2) * B = 2 * (wExt B S M + 1) * B + 2 * B := by rw [Nat.add_mul]
      omega
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hq2_le : q2 + 2 * (wExt B S M + 1) ≤ (2 * g0Ext B S M) * (wExt B S M + 1) := by
    have hmul : B * (q2 + 2 * (wExt B S M + 1)) ≤ B * ((2 * g0Ext B S M) * (wExt B S M + 1)) := by
      rw [Nat.mul_comm B, Nat.mul_comm B, Nat.add_mul, ← hq2_eq, ← hcs_len, ← hlen]
      have : (2 * (wExt B S M + 1) + 2) * B = 2 * (wExt B S M + 1) * B + 2 * B := by rw [Nat.add_mul]
      omega
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hq_eq : q1 = q2 := by
    apply counterCodes_slice_inj (2 * g0Ext B S M) (wExt B S M) q1 q2 hg hq1_le hq2_le
    intro k hk
    have hlt1 : q1 + k < cs.length := by rw [hcs_len]; omega
    have hlt2 : q2 + k < cs.length := by rw [hcs_len]; omega
    have hbound : al + k * B + 2 < (2 * (wExt B S M + 1) + 2) * B := by
      have : (k + 1) * B ≤ (2 * (wExt B S M + 1)) * B := Nat.mul_le_mul_right B (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      have : (2 * (wExt B S M + 1) + 2) * B = 2 * (wExt B S M + 1) * B + 2 * B := by rw [Nat.add_mul]
      omega
    have he1 := heq (al + k * B + 1) (by omega)
    have he2 := heq (al + k * B + 2) (by omega)
    have hf11 := flatMap_getElem_const (encA B) B (fun c => encA_length B c hB) cs (q1 + k) 1 hlt1 (by omega)
    have hf21 := flatMap_getElem_const (encA B) B (fun c => encA_length B c hB) cs (q2 + k) 1 hlt2 (by omega)
    have hf12 := flatMap_getElem_const (encA B) B (fun c => encA_length B c hB) cs (q1 + k) 2 hlt1 (by omega)
    have hf22 := flatMap_getElem_const (encA B) B (fun c => encA_length B c hB) cs (q2 + k) 2 hlt2 (by omega)
    have hi11 : (q1 + k) * B + 1 = i1 + (al + k * B + 1) := by rw [Nat.add_mul]; omega
    have hi21 : (q2 + k) * B + 1 = i2 + (al + k * B + 1) := by rw [Nat.add_mul]; omega
    have hi12 : (q1 + k) * B + 2 = i1 + (al + k * B + 2) := by rw [Nat.add_mul]; omega
    have hi22 : (q2 + k) * B + 2 = i2 + (al + k * B + 2) := by rw [Nat.add_mul]; omega
    have hb1 : decide (cs[q1 + k]'hlt1 = 0) = decide (cs[q2 + k]'hlt2 = 0) := by
      rw [henc_get _ 1 (by omega)] at hf11 hf21; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hf11 hf21
      have h1' : (reg1A B S M)[i1 + (al + k * B + 1)]'(by omega) = decide (cs[q1 + k]'hlt1 = 0) := by simpa only [hi11] using hf11
      have h2' : (reg1A B S M)[i2 + (al + k * B + 1)]'(by omega) = decide (cs[q2 + k]'hlt2 = 0) := by simpa only [hi21] using hf21
      exact h1'.symm.trans (he1.trans h2')
    have hb2 : decide (cs[q1 + k]'hlt1 = 1) = decide (cs[q2 + k]'hlt2 = 1) := by
      rw [henc_get _ 2 (by omega)] at hf12 hf22; simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte] at hf12 hf22
      have h1' : (reg1A B S M)[i1 + (al + k * B + 2)]'(by omega) = decide (cs[q1 + k]'hlt1 = 1) := by simpa only [hi12] using hf12
      have h2' : (reg1A B S M)[i2 + (al + k * B + 2)]'(by omega) = decide (cs[q2 + k]'hlt2 = 1) := by simpa only [hi22] using hf22
      exact h1'.symm.trans (he2.trans h2')
    have hc1 : cs[q1 + k]'hlt1 < 3 := counterCodes_lt_three (2 * g0Ext B S M) (wExt B S M) (q1 + k) hlt1
    have hc2 : cs[q2 + k]'hlt2 < 3 := counterCodes_lt_three (2 * g0Ext B S M) (wExt B S M) (q2 + k) hlt2
    change cs[q1 + k]'hlt1 = cs[q2 + k]'hlt2
    by_cases h0 : cs[q1 + k]'hlt1 = 0
    · simp [h0] at hb1; omega
    · by_cases h1 : cs[q1 + k]'hlt1 = 1
      · simp [h1] at hb2; omega
      · simp [h0] at hb1; simp [h1] at hb2; omega
  rw [hq_eq] at hq1_eq; omega

/-- Pure-interior uniqueness for `reg1B`: `isBEvenAt` aligns `i % (4*B)`, then `counterCodes_slice_inj` gives `i1 = i2`. -/
private theorem reg1B_interior_inj (B S M i1 i2 : Nat) (hB : 8 ≤ B)
    (hg : g0Ext B S M ≤ 2 ^ (wExt B S M))
    (hi1 : i1 + (2 * (wExt B S M + 1) + 2) * (4 * B) ≤ (reg1B B S M).length)
    (hi2 : i2 + (2 * (wExt B S M + 1) + 2) * (4 * B) ≤ (reg1B B S M).length)
    (heq : ∀ k (hk : k < (2 * (wExt B S M + 1) + 2) * (4 * B)),
      (reg1B B S M)[i1 + k]'(by omega) = (reg1B B S M)[i2 + k]'(by omega)) : i1 = i2 := by
  let cs := counterCodes (g0Ext B S M) (wExt B S M)
  have hcs_len : cs.length = g0Ext B S M * (wExt B S M + 1) := counterCodes_length _ _
  have hlen : (reg1B B S M).length = cs.length * (4 * B) := flatMap_length_const _ (4 * B) (fun c => encB_length B c hB) cs
  have henc_get : ∀ c r (hr : r < 4 * B), (encB B c)[r]'(by rw [encB_length B c hB]; exact hr) =
      if r = 0 then true
      else if r = 2 * B + 1 then decide (c = 0)
      else if r = 2 * B + 2 then decide (c = 1)
      else if r = 2 * B + 3 then decide (c ≠ 0 ∧ c ≠ 1)
      else false := by
    intro c r hr
    have hleft_len : (true :: List.replicate (2 * B - 1) false).length = 2 * B := by simp; omega
    by_cases hlt : r < 2 * B
    · have hne1 : r ≠ 2 * B + 1 := by omega
      have hne2 : r ≠ 2 * B + 2 := by omega
      have hne3 : r ≠ 2 * B + 3 := by omega
      cases c with
      | zero =>
        simp only [encB]; rw [List.getElem_append_left (by rw [hleft_len]; exact hlt)]
        cases r with | zero => rfl | succ r' => simp [hne1, hne2, hne3]
      | succ c => cases c with
        | zero =>
          simp only [encB]; rw [List.getElem_append_left (by rw [hleft_len]; exact hlt)]
          cases r with | zero => rfl | succ r' => simp [hne1, hne2, hne3]
        | succ _ =>
          simp only [encB]; rw [List.getElem_append_left (by rw [hleft_len]; exact hlt)]
          cases r with | zero => rfl | succ r' => simp [hne1, hne2, hne3]
    · have hne0 : r ≠ 0 := by omega
      cases c with
      | zero =>
        simp only [encB]; rw [List.getElem_append_right (by rw [hleft_len]; omega)]
        simp only [hleft_len]
        have hstep : ∀ k (hk : k < (false :: true :: List.replicate (2 * B - 2) false).length),
            (false :: true :: List.replicate (2 * B - 2) false)[k]'hk = decide (k = 1) := by
          intro k hk; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ _ => simp
        rw [hstep _ _]; simp only [hne0, ↓reduceIte]
        by_cases h1 : r = 2 * B + 1
        · subst h1; simp; omega
        · by_cases h2 : r = 2 * B + 2
          · subst h2; simp; omega
          · by_cases h3 : r = 2 * B + 3
            · subst h3; simp; omega
            · simp [h1, h2, h3, show r - 2 * B ≠ 1 by omega]
      | succ c => cases c with
        | zero =>
          simp only [encB]; rw [List.getElem_append_right (by rw [hleft_len]; omega)]
          simp only [hleft_len]
          have hstep : ∀ k (hk : k < (false :: false :: true :: List.replicate (2 * B - 3) false).length),
              (false :: false :: true :: List.replicate (2 * B - 3) false)[k]'hk = decide (k = 2) := by
            intro k hk; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ _ => simp
          rw [hstep _ _]; simp only [hne0, ↓reduceIte]
          by_cases h1 : r = 2 * B + 1
          · subst h1; simp; omega
          · by_cases h2 : r = 2 * B + 2
            · subst h2; simp; omega
            · by_cases h3 : r = 2 * B + 3
              · subst h3; simp; omega
              · simp [h1, h2, h3, show r - 2 * B ≠ 2 by omega]
        | succ _ =>
          simp only [encB]; rw [List.getElem_append_right (by rw [hleft_len]; omega)]
          simp only [hleft_len]
          have hstep : ∀ k (hk : k < (false :: false :: false :: true :: List.replicate (2 * B - 4) false).length),
              (false :: false :: false :: true :: List.replicate (2 * B - 4) false)[k]'hk = decide (k = 3) := by
            intro k hk; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ _ => simp
          rw [hstep _ _]; simp only [hne0, ↓reduceIte]
          by_cases h1 : r = 2 * B + 1
          · subst h1; simp; omega
          · by_cases h2 : r = 2 * B + 2
            · subst h2; simp; omega
            · by_cases h3 : r = 2 * B + 3
              · subst h3; simp; omega
              · simp [h1, h2, h3, show r - 2 * B ≠ 3 by omega]
  have hget : ∀ j (hj : j < (reg1B B S M).length),
      (reg1B B S M)[j]'hj =
        (encB B (cs[j / (4 * B)]'((Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [← hlen]; exact hj))))[j % (4 * B)]'(by rw [encB_length B _ hB]; exact Nat.mod_lt j (by omega)) := by
    intro j hj
    have hq : j / (4 * B) < cs.length := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [← hlen]; exact hj)
    have hr : j % (4 * B) < 4 * B := Nat.mod_lt j (by omega)
    have hdm : j / (4 * B) * (4 * B) + j % (4 * B) = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod j (4 * B)
    have h := flatMap_getElem_const (encB B) (4 * B) (fun c => encB_length B c hB) cs (j / (4 * B)) (j % (4 * B)) hq hr
    simpa only [hdm] using h
  have hdet : ∀ j (hj : j + 2 * B + 3 < (reg1B B S M).length),
      ((reg1B B S M)[j]'(by omega) = true ∧
        ((reg1B B S M)[j + 2 * B + 1]'(by omega) = true ∨
         (reg1B B S M)[j + 2 * B + 2]'(by omega) = true ∨
         (reg1B B S M)[j + 2 * B + 3]'hj = true)) ↔ j % (4 * B) = 0 := by
    intro j hj
    constructor
    · rintro ⟨h0, hpay⟩
      have h0s := hget j (by omega); rw [henc_get _ _ (Nat.mod_lt j (by omega))] at h0s
      by_cases hr0 : j % (4 * B) = 0
      · exact hr0
      · exfalso
        have hr_pay : j % (4 * B) = 2 * B + 1 ∨ j % (4 * B) = 2 * B + 2 ∨ j % (4 * B) = 2 * B + 3 := by
          by_cases h1 : j % (4 * B) = 2 * B + 1
          · exact Or.inl h1
          · by_cases h2 : j % (4 * B) = 2 * B + 2
            · exact Or.inr (Or.inl h2)
            · by_cases h3 : j % (4 * B) = 2 * B + 3
              · exact Or.inr (Or.inr h3)
              · simp [hr0, h1, h2, h3, h0] at h0s
        have hfalse_step : ∀ t (ht1 : 1 ≤ t) (ht3 : t ≤ 3), (reg1B B S M)[j + 2 * B + t]'(by omega) = false := by
          intro t ht1 ht3
          have hs := hget (j + 2 * B + t) (by omega); rw [henc_get _ _ (Nat.mod_lt (j + 2 * B + t) (by omega))] at hs
          have hmod_t : (j + 2 * B + t) % (4 * B) = j % (4 * B) - 2 * B + t := by
            have h1 : (j + 2 * B + t) % (4 * B) = (j % (4 * B) + (2 * B + t)) % (4 * B) := by
              rw [show j + 2 * B + t = j + (2 * B + t) by omega, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 2 * B + t < 4 * B)]
            rw [h1, show j % (4 * B) + (2 * B + t) = (j % (4 * B) - 2 * B + t) + 4 * B by rcases hr_pay with h | h | h <;> omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by rcases hr_pay with h | h | h <;> omega)]
          rw [hmod_t] at hs
          have hrng : 2 ≤ j % (4 * B) - 2 * B + t ∧ j % (4 * B) - 2 * B + t ≤ 6 := by rcases hr_pay with h | h | h <;> omega
          simpa [show j % (4 * B) - 2 * B + t ≠ 0 by omega,
                 show j % (4 * B) - 2 * B + t ≠ 2 * B + 1 by omega,
                 show j % (4 * B) - 2 * B + t ≠ 2 * B + 2 by omega,
                 show j % (4 * B) - 2 * B + t ≠ 2 * B + 3 by omega] using hs
        rcases hpay with ha | hb | hc
        · rw [hfalse_step 1 (by decide) (by decide)] at ha; cases ha
        · rw [hfalse_step 2 (by decide) (by decide)] at hb; cases hb
        · rw [hfalse_step 3 (by decide) (by decide)] at hc; cases hc
    · intro hmod
      have h0s := hget j (by omega); rw [henc_get _ _ (Nat.mod_lt j (by omega)), hmod] at h0s
      have hdiv_step : ∀ t, 1 ≤ t → t ≤ 3 → (j + 2 * B + t) / (4 * B) = j / (4 * B) ∧ (j + 2 * B + t) % (4 * B) = 2 * B + t := by
        intro t ht1 ht3
        have hdm := Nat.div_add_mod j (4 * B); rw [hmod, Nat.add_zero] at hdm
        have h1 : j + 2 * B + t = (2 * B + t) + 4 * B * (j / (4 * B)) := by omega
        constructor
        · rw [h1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
        · rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      refine ⟨by simpa using h0s, ?_⟩
      have hd1 := hdiv_step 1 (by decide) (by decide)
      have hd2 := hdiv_step 2 (by decide) (by decide)
      have hd3 := hdiv_step 3 (by decide) (by decide)
      have h1s := hget (j + 2 * B + 1) (by omega); rw [henc_get _ _ (Nat.mod_lt _ (by omega))] at h1s; simp only [hd1.1, hd1.2] at h1s
      have h2s := hget (j + 2 * B + 2) (by omega); rw [henc_get _ _ (Nat.mod_lt _ (by omega))] at h2s; simp only [hd2.1, hd2.2] at h2s
      have h3s := hget (j + 2 * B + 3) hj; rw [henc_get _ _ (Nat.mod_lt _ (by omega))] at h3s; simp only [hd3.1, hd3.2] at h3s
      simp only [show 2 * B + 1 ≠ 0 by omega, show 2 * B + 2 ≠ 0 by omega, show 2 * B + 2 ≠ 2 * B + 1 by omega,
                 show 2 * B + 3 ≠ 0 by omega, show 2 * B + 3 ≠ 2 * B + 1 by omega, show 2 * B + 3 ≠ 2 * B + 2 by omega, ↓reduceIte] at h1s h2s h3s
      let c := cs[j / (4 * B)]'((Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [← hlen]; omega))
      change _ = decide (c = 0) at h1s
      change _ = decide (c = 1) at h2s
      change _ = decide (c ≠ 0 ∧ c ≠ 1) at h3s
      by_cases hc0 : c = 0
      · left; simp [hc0] at h1s; exact h1s
      · by_cases hc1 : c = 1
        · right; left; simp [hc1] at h2s; exact h2s
        · right; right; simp [hc0, hc1] at h3s; exact h3s
  let al := (4 * B - i1 % (4 * B)) % (4 * B)
  have hal_lt : al < 4 * B := Nat.mod_lt _ (by omega)
  have hdiv1 : (i1 + al) % (4 * B) = 0 := by
    dsimp [al]; by_cases h0 : i1 % (4 * B) = 0
    · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.add_zero]; exact h0
    · have hm := Nat.mod_lt i1 (by omega : 0 < 4 * B)
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 4 * B - i1 % (4 * B) < 4 * B),
          Nat.mod_eq_of_lt (by omega : 4 * B - i1 % (4 * B) < 4 * B),
          show i1 % (4 * B) + (4 * B - i1 % (4 * B)) = 4 * B by omega, Nat.mod_self]
  have hL_ge : 2 * (4 * B) ≤ (2 * (wExt B S M + 1) + 2) * (4 * B) := Nat.mul_le_mul_right (4 * B) (by omega)
  have hd1 := (hdet (i1 + al) (by omega)).mpr hdiv1
  have hdiv2 : (i2 + al) % (4 * B) = 0 := by
    apply (hdet (i2 + al) (by omega)).mp
    have e0 := heq al (by omega)
    have e1 := heq (al + 2 * B + 1) (by omega); simp only [show i1 + (al + 2 * B + 1) = i1 + al + 2 * B + 1 by omega, show i2 + (al + 2 * B + 1) = i2 + al + 2 * B + 1 by omega] at e1
    have e2 := heq (al + 2 * B + 2) (by omega); simp only [show i1 + (al + 2 * B + 2) = i1 + al + 2 * B + 2 by omega, show i2 + (al + 2 * B + 2) = i2 + al + 2 * B + 2 by omega] at e2
    have e3 := heq (al + 2 * B + 3) (by omega); simp only [show i1 + (al + 2 * B + 3) = i1 + al + 2 * B + 3 by omega, show i2 + (al + 2 * B + 3) = i2 + al + 2 * B + 3 by omega] at e3
    refine ⟨e0.symm.trans hd1.1, ?_⟩
    rcases hd1.2 with ha | hb | hc
    · left; exact e1.symm.trans ha
    · right; left; exact e2.symm.trans hb
    · right; right; exact e3.symm.trans hc
  let q1 := (i1 + al) / (4 * B); let q2 := (i2 + al) / (4 * B)
  have hq1_eq : i1 + al = q1 * (4 * B) := by have := Nat.div_add_mod (i1 + al) (4 * B); rw [hdiv1, Nat.add_zero, Nat.mul_comm] at this; exact this.symm
  have hq2_eq : i2 + al = q2 * (4 * B) := by have := Nat.div_add_mod (i2 + al) (4 * B); rw [hdiv2, Nat.add_zero, Nat.mul_comm] at this; exact this.symm
  have hq1_le : q1 + 2 * (wExt B S M + 1) ≤ g0Ext B S M * (wExt B S M + 1) := by
    have hmul : (4 * B) * (q1 + 2 * (wExt B S M + 1)) ≤ (4 * B) * (g0Ext B S M * (wExt B S M + 1)) := by
      rw [Nat.mul_comm (4 * B), Nat.mul_comm (4 * B), Nat.add_mul, ← hq1_eq, ← hcs_len, ← hlen]
      have : (2 * (wExt B S M + 1) + 2) * (4 * B) = 2 * (wExt B S M + 1) * (4 * B) + 2 * (4 * B) := by rw [Nat.add_mul]
      omega
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hq2_le : q2 + 2 * (wExt B S M + 1) ≤ g0Ext B S M * (wExt B S M + 1) := by
    have hmul : (4 * B) * (q2 + 2 * (wExt B S M + 1)) ≤ (4 * B) * (g0Ext B S M * (wExt B S M + 1)) := by
      rw [Nat.mul_comm (4 * B), Nat.mul_comm (4 * B), Nat.add_mul, ← hq2_eq, ← hcs_len, ← hlen]
      have : (2 * (wExt B S M + 1) + 2) * (4 * B) = 2 * (wExt B S M + 1) * (4 * B) + 2 * (4 * B) := by rw [Nat.add_mul]
      omega
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hq_eq : q1 = q2 := by
    apply counterCodes_slice_inj (g0Ext B S M) (wExt B S M) q1 q2 hg hq1_le hq2_le
    intro k hk
    have hlt1 : q1 + k < cs.length := by rw [hcs_len]; omega
    have hlt2 : q2 + k < cs.length := by rw [hcs_len]; omega
    have hbound : al + k * (4 * B) + (2 * B + 2) < (2 * (wExt B S M + 1) + 2) * (4 * B) := by
      have : (k + 1) * (4 * B) ≤ (2 * (wExt B S M + 1)) * (4 * B) := Nat.mul_le_mul_right (4 * B) (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      have : (2 * (wExt B S M + 1) + 2) * (4 * B) = 2 * (wExt B S M + 1) * (4 * B) + 2 * (4 * B) := by rw [Nat.add_mul]
      omega
    have he1 := heq (al + k * (4 * B) + (2 * B + 1)) (by omega)
    have he2 := heq (al + k * (4 * B) + (2 * B + 2)) (by omega)
    have hf11 := flatMap_getElem_const (encB B) (4 * B) (fun c => encB_length B c hB) cs (q1 + k) (2 * B + 1) hlt1 (by omega)
    have hf21 := flatMap_getElem_const (encB B) (4 * B) (fun c => encB_length B c hB) cs (q2 + k) (2 * B + 1) hlt2 (by omega)
    have hf12 := flatMap_getElem_const (encB B) (4 * B) (fun c => encB_length B c hB) cs (q1 + k) (2 * B + 2) hlt1 (by omega)
    have hf22 := flatMap_getElem_const (encB B) (4 * B) (fun c => encB_length B c hB) cs (q2 + k) (2 * B + 2) hlt2 (by omega)
    have hi11 : (q1 + k) * (4 * B) + (2 * B + 1) = i1 + (al + k * (4 * B) + (2 * B + 1)) := by rw [Nat.add_mul]; omega
    have hi21 : (q2 + k) * (4 * B) + (2 * B + 1) = i2 + (al + k * (4 * B) + (2 * B + 1)) := by rw [Nat.add_mul]; omega
    have hi12 : (q1 + k) * (4 * B) + (2 * B + 2) = i1 + (al + k * (4 * B) + (2 * B + 2)) := by rw [Nat.add_mul]; omega
    have hi22 : (q2 + k) * (4 * B) + (2 * B + 2) = i2 + (al + k * (4 * B) + (2 * B + 2)) := by rw [Nat.add_mul]; omega
    have hb1 : decide (cs[q1 + k]'hlt1 = 0) = decide (cs[q2 + k]'hlt2 = 0) := by
      rw [henc_get _ (2 * B + 1) (by omega)] at hf11 hf21; simp only [show 2 * B + 1 ≠ 0 by omega, ↓reduceIte] at hf11 hf21
      have h1' : (reg1B B S M)[i1 + (al + k * (4 * B) + (2 * B + 1))]'(by omega) = decide (cs[q1 + k]'hlt1 = 0) := by simpa only [hi11] using hf11
      have h2' : (reg1B B S M)[i2 + (al + k * (4 * B) + (2 * B + 1))]'(by omega) = decide (cs[q2 + k]'hlt2 = 0) := by simpa only [hi21] using hf21
      exact h1'.symm.trans (he1.trans h2')
    have hb2 : decide (cs[q1 + k]'hlt1 = 1) = decide (cs[q2 + k]'hlt2 = 1) := by
      rw [henc_get _ (2 * B + 2) (by omega)] at hf12 hf22; simp only [show 2 * B + 2 ≠ 0 by omega, show 2 * B + 2 ≠ 2 * B + 1 by omega, ↓reduceIte] at hf12 hf22
      have h1' : (reg1B B S M)[i1 + (al + k * (4 * B) + (2 * B + 2))]'(by omega) = decide (cs[q1 + k]'hlt1 = 1) := by simpa only [hi12] using hf12
      have h2' : (reg1B B S M)[i2 + (al + k * (4 * B) + (2 * B + 2))]'(by omega) = decide (cs[q2 + k]'hlt2 = 1) := by simpa only [hi22] using hf22
      exact h1'.symm.trans (he2.trans h2')
    have hc1 : cs[q1 + k]'hlt1 < 3 := counterCodes_lt_three (g0Ext B S M) (wExt B S M) (q1 + k) hlt1
    have hc2 : cs[q2 + k]'hlt2 < 3 := counterCodes_lt_three (g0Ext B S M) (wExt B S M) (q2 + k) hlt2
    change cs[q1 + k]'hlt1 = cs[q2 + k]'hlt2
    by_cases h0 : cs[q1 + k]'hlt1 = 0
    · simp [h0] at hb1; omega
    · by_cases h1 : cs[q1 + k]'hlt1 = 1
      · simp [h1] at hb2; omega
      · simp [h0] at hb1; simp [h1] at hb2; omega
  rw [hq_eq] at hq1_eq; omega

/-- Pure-interior uniqueness for `reg2`: `isM1At` aligns `i % B`, then `rulerCodes_slice_inj` gives `i1 = i2`. -/
private theorem reg2_interior_inj (B S M i1 i2 : Nat) (hB : 8 ≤ B) (hS : 1 ≤ S) (hM : 8 ≤ M)
    (hi1 : i1 + (8 * S * M + 8) * B ≤ (reg2 B S M).length)
    (hi2 : i2 + (8 * S * M + 8) * B ≤ (reg2 B S M).length)
    (heq : ∀ k (hk : k < (8 * S * M + 8) * B),
      (reg2 B S M)[i1 + k]'(by omega) = (reg2 B S M)[i2 + k]'(by omega)) : i1 = i2 := by
  let rc := rulerCodes S M
  have hlen : (reg2 B S M).length = rc.length * B := flatMap_length_const _ B (fun b => enc2_length B b hB) rc
  have henc_get : ∀ b r (hr : r < B), (enc2 B b)[r]'(by rw [enc2_length B b hB]; exact hr) =
      if b then decide (r = 1) else decide (r = 0) := by
    intro b r hr; cases b
    · cases r with | zero => rfl | succ r' => simp [enc2]
    · cases r with | zero => rfl | succ r' => cases r' with | zero => rfl | succ _ => simp [enc2]
  have hget : ∀ j (hj : j < (reg2 B S M).length),
      (reg2 B S M)[j]'hj =
        (enc2 B (rc[j / B]'((Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [← hlen]; exact hj))))[j % B]'(by rw [enc2_length B _ hB]; exact Nat.mod_lt j (by omega)) := by
    intro j hj
    have hq : j / B < rc.length := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [← hlen]; exact hj)
    have hr : j % B < B := Nat.mod_lt j (by omega)
    have hdm : j / B * B + j % B = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod j B
    have h := flatMap_getElem_const (enc2 B) B (fun b => enc2_length B b hB) rc (j / B) (j % B) hq hr
    simpa only [hdm] using h
  have hdet : ∀ j (hj : j + B < (reg2 B S M).length),
      ((reg2 B S M)[j]'(by omega) = true ∧ (reg2 B S M)[j + B - 1]'(by omega) = true) ↔
        (j % B = 1 ∧ rc[j / B]'((Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [← hlen]; omega)) = true) := by
    intro j hj
    have hq_lt : j / B + 1 < rc.length := by
      have hmul : B * (j / B + 1) < B * rc.length := by
        rw [Nat.mul_comm B (j / B + 1), Nat.mul_comm B rc.length, Nat.add_mul, Nat.one_mul, ← hlen]
        have hdm := Nat.div_add_mod j B; rw [Nat.mul_comm] at hdm; omega
      exact Nat.lt_of_mul_lt_mul_left hmul
    constructor
    · rintro ⟨h0, h1⟩
      have hs0 := hget j (by omega); rw [henc_get _ _ (Nat.mod_lt j (by omega))] at hs0
      cases hb : rc[j / B]'(by omega)
      · rw [hb] at hs0; simp [h0] at hs0
        have hs1 := hget (j + B - 1) (by omega); rw [henc_get _ _ (Nat.mod_lt (j + B - 1) (by omega))] at hs1
        have hm1 : (j + B - 1) % B = B - 1 := by
          have hdm := Nat.div_add_mod j B; rw [hs0, Nat.add_zero] at hdm
          rw [show j + B - 1 = (B - 1) + B * (j / B) by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        rw [hm1] at hs1
        cases rc[(j + B - 1) / B]'((Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [← hlen]; omega)) <;>
          simp [h1, show B - 1 ≠ 0 by omega, show B - 1 ≠ 1 by omega] at hs1
      · rw [hb] at hs0; simp [h0] at hs0; exact ⟨hs0, rfl⟩
    · rintro ⟨hmod, htrue⟩
      have hs0 := hget j (by omega); rw [henc_get _ _ (Nat.mod_lt j (by omega)), htrue, hmod] at hs0
      have hs1 := hget (j + B - 1) (by omega); rw [henc_get _ _ (Nat.mod_lt (j + B - 1) (by omega))] at hs1
      have hdm := Nat.div_add_mod j B; rw [hmod] at hdm
      have hq1_eq : (j + B - 1) / B = j / B + 1 := by
        rw [show j + B - 1 = B * (j / B + 1) by rw [Nat.mul_add, Nat.mul_one]; omega, Nat.mul_div_right _ (by omega)]
      have hm1_eq : (j + B - 1) % B = 0 := by
        rw [show j + B - 1 = B * (j / B + 1) by rw [Nat.mul_add, Nat.mul_one]; omega, Nat.mul_mod_right]
      have hnext_f : rc[j / B + 1]'hq_lt = false := rulerCodes_no_adj_true S M (j / B) hS hq_lt htrue
      simp only [hq1_eq, hm1_eq, hnext_f] at hs1
      exact ⟨by simpa using hs0, by simpa using hs1⟩
  let q_start := i1 / B + 1
  have hqs_lt : q_start < pairPos S M (M * M) := by
    have hmul : B * (q_start + (8 * S * M + 6)) ≤ B * rc.length := by
      rw [Nat.mul_comm B, Nat.mul_comm B, ← hlen]
      have hdm := Nat.div_add_mod i1 B
      have h1 : (q_start + (8 * S * M + 6)) * B = (i1 / B) * B + (8 * S * M + 7) * B := by dsimp [q_start]; rw [← Nat.add_mul]; congr 1; omega
      have h2 : (8 * S * M + 8) * B = (8 * S * M + 7) * B + B := by rw [Nat.add_mul, Nat.add_mul]; omega
      rw [h1, Nat.mul_comm (i1 / B) B]; omega
    have hqle : q_start + (8 * S * M + 6) ≤ rc.length := Nat.le_of_mul_le_mul_left hmul (by omega)
    have hlen_p := rulerCodes_len_eq_pairPos S M; change rc.length = _ at hlen_p; omega
  have hpair_le : ∀ idx, idx < M * M → (rulerPairCode S M (idx / M) (idx % M)).length ≤ 4 * S * M + 2 := by
    intro idx hidx
    have hdiv : idx / M < M := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; exact hidx)
    have hmod : idx % M < M := Nat.mod_lt idx (by omega)
    rw [rulerPairCode_length]
    have : S * (2 + 2 * M + idx / M + idx % M) ≤ S * (4 * M) := Nat.mul_le_mul_left S (by omega)
    have h4 : S * (4 * M) = 4 * S * M := by ac_rfl
    omega
  have hfind : ∀ n, n ≤ M * M → q_start < pairPos S M n →
      ∃ idx ≤ n, q_start ≤ pairPos S M idx ∧ pairPos S M idx ≤ q_start + (4 * S * M + 2) := by
    intro n; induction n with
    | zero => intro _ h; change i1 / B + 1 < 1 at h; have := Nat.zero_le (i1 / B); omega
    | succ n ih =>
      intro hn hlt
      by_cases hle : q_start < pairPos S M n
      · obtain ⟨idx, h1, h2, h3⟩ := ih (by omega) hle; exact ⟨idx, by omega, h2, h3⟩
      · have hpl := hpair_le n (by omega)
        refine ⟨n + 1, Nat.le_refl _, by omega, ?_⟩
        rw [pairPos_succ]; omega
  obtain ⟨idx0, hidx0_le, hqs_le, hp_le⟩ := hfind (M * M) (Nat.le_refl _) hqs_lt
  let p := pairPos S M idx0
  have hp_lt_rc : p < rc.length := by
    have := pairPos_mono S M hidx0_le
    have hlen_p := rulerCodes_len_eq_pairPos S M; change rc.length = _ at hlen_p; dsimp [p]; omega
  have hp_true : rc[p]'hp_lt_rc = true := by
    by_cases hlt : idx0 < M * M
    · have h := rulerCodes_getElem_pair S M idx0 0 hlt (by rw [rulerPairCode_length]; omega)
      simp only [Nat.add_zero] at h; rw [rulerPairCode_getElem] at h; exact h
    · have heq' : idx0 = M * M := by omega
      have h := (rulerCodes_getElem_tail S M).1
      have hp_eq : p = pairPos S M (M * M) := by dsimp [p]; rw [heq']
      simpa only [← hp_eq] using h
  let j0 := p * B + 1
  have hj0_ge : i1 ≤ j0 := by
    have hdm := Nat.div_add_mod i1 B; have hml := Nat.mod_lt i1 (by omega : 0 < B)
    have h1 : q_start * B ≤ p * B := Nat.mul_le_mul_right B hqs_le
    dsimp [q_start, j0] at h1 ⊢; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (i1 / B) B] at h1; omega
  have h8SM : 8 * S * M = 4 * S * M + 4 * S * M := by rw [← Nat.add_mul, show 4 * S + 4 * S = 8 * S by omega]
  have hj0_hi : j0 - i1 + B < (8 * S * M + 8) * B := by
    have hdm := Nat.div_add_mod i1 B
    have h1 : p * B ≤ (q_start + (4 * S * M + 2)) * B := Nat.mul_le_mul_right B hp_le
    have h2 : (q_start + (4 * S * M + 2)) * B = (i1 / B) * B + (4 * S * M + 3) * B := by dsimp [q_start]; rw [← Nat.add_mul]; congr 1; omega
    have h3 : (4 * S * M + 3) * B + 2 * B ≤ (8 * S * M + 8) * B := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right B (by omega)
    dsimp [j0]; rw [h2, Nat.mul_comm (i1 / B) B] at h1; omega
  have hdet1 : (reg2 B S M)[j0]'(by omega) = true ∧ (reg2 B S M)[j0 + B - 1]'(by omega) = true := by
    apply (hdet j0 (by omega)).mpr
    have hdiv : j0 / B = p := by dsimp [j0]; rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega : 1 < B), Nat.add_zero]
    have hmod : j0 % B = 1 := by dsimp [j0]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < B)]
    exact ⟨hmod, by simpa only [hdiv] using hp_true⟩
  let d0 := j0 - i1
  have hdet2 : (reg2 B S M)[i2 + d0]'(by omega) = true ∧ (reg2 B S M)[i2 + d0 + B - 1]'(by omega) = true := by
    have e0 := heq d0 (by omega)
    simp only [show i1 + d0 = j0 by dsimp [d0]; omega] at e0
    have e1 := heq (d0 + B - 1) (by omega)
    simp only [show i1 + (d0 + B - 1) = j0 + B - 1 by dsimp [d0]; omega,
               show i2 + (d0 + B - 1) = i2 + d0 + B - 1 by omega] at e1
    exact ⟨e0.symm.trans hdet1.1, e1.symm.trans hdet1.2⟩
  have hmod2 : (i2 + d0) % B = 1 := ((hdet (i2 + d0) (by omega)).mp hdet2).1
  have hmod1 : (i1 + d0) % B = 1 := by rw [show i1 + d0 = j0 by dsimp [d0]; omega]; dsimp [j0]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < B)]
  have hmod_eq : i1 % B = i2 % B := by
    have hm1 := Nat.mod_lt i1 (by omega : 0 < B); have hm2 := Nat.mod_lt i2 (by omega : 0 < B)
    have hmd0 := Nat.mod_lt d0 (by omega : 0 < B)
    rw [Nat.add_mod] at hmod1 hmod2
    by_cases h1 : i1 % B + d0 % B < B <;> by_cases h2 : i2 % B + d0 % B < B
    · rw [Nat.mod_eq_of_lt h1] at hmod1; rw [Nat.mod_eq_of_lt h2] at hmod2; omega
    · rw [Nat.mod_eq_of_lt h1] at hmod1; rw [show i2 % B + d0 % B = (i2 % B + d0 % B - B) + B by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod2; omega
    · rw [show i1 % B + d0 % B = (i1 % B + d0 % B - B) + B by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod1; rw [Nat.mod_eq_of_lt h2] at hmod2; omega
    · rw [show i1 % B + d0 % B = (i1 % B + d0 % B - B) + B by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod1
      rw [show i2 % B + d0 % B = (i2 % B + d0 % B - B) + B by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod2; omega
  let al := (B - i1 % B) % B
  have hal_lt : al < B := Nat.mod_lt _ (by omega)
  have hdiv1 : (i1 + al) % B = 0 := by
    dsimp [al]; by_cases h0 : i1 % B = 0
    · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.add_zero]; exact h0
    · have hm := Nat.mod_lt i1 (by omega : 0 < B)
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : B - i1 % B < B), Nat.mod_eq_of_lt (by omega : B - i1 % B < B),
          show i1 % B + (B - i1 % B) = B by omega, Nat.mod_self]
  have hdiv2 : (i2 + al) % B = 0 := by rw [Nat.add_mod, ← hmod_eq, ← Nat.add_mod]; exact hdiv1
  let q1 := (i1 + al) / B; let q2 := (i2 + al) / B
  have hq1_eq : i1 + al = q1 * B := by have := Nat.div_add_mod (i1 + al) B; rw [hdiv1, Nat.add_zero, Nat.mul_comm] at this; exact this.symm
  have hq2_eq : i2 + al = q2 * B := by have := Nat.div_add_mod (i2 + al) B; rw [hdiv2, Nat.add_zero, Nat.mul_comm] at this; exact this.symm
  have hsplit86 : (8 * S * M + 8) * B = (8 * S * M + 6) * B + 2 * B := by rw [Nat.add_mul, Nat.add_mul]; omega
  have hq1_le : q1 + (8 * S * M + 6) ≤ rc.length := by
    have hmul : B * (q1 + (8 * S * M + 6)) ≤ B * rc.length := by
      rw [Nat.mul_comm B, Nat.mul_comm B, Nat.add_mul, ← hq1_eq, ← hlen]; omega
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hq2_le : q2 + (8 * S * M + 6) ≤ rc.length := by
    have hmul : B * (q2 + (8 * S * M + 6)) ≤ B * rc.length := by
      rw [Nat.mul_comm B, Nat.mul_comm B, Nat.add_mul, ← hq2_eq, ← hlen]; omega
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hq_eq : q1 = q2 := by
    apply rulerCodes_slice_inj S M q1 q2 hS hM hq1_le hq2_le
    intro k hk
    have hlt1 : q1 + k < rc.length := by omega
    have hlt2 : q2 + k < rc.length := by omega
    have hbound : al + k * B < (8 * S * M + 8) * B := by
      have : (k + 1) * B ≤ (8 * S * M + 6) * B := Nat.mul_le_mul_right B (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have he0 := heq (al + k * B) hbound
    have hf1 := flatMap_getElem_const (enc2 B) B (fun b => enc2_length B b hB) rc (q1 + k) 0 hlt1 (by omega)
    have hf2 := flatMap_getElem_const (enc2 B) B (fun b => enc2_length B b hB) rc (q2 + k) 0 hlt2 (by omega)
    rw [henc_get _ 0 (by omega)] at hf1 hf2
    have hi10 : (q1 + k) * B + 0 = i1 + (al + k * B) := by rw [Nat.add_mul]; omega
    have hi20 : (q2 + k) * B + 0 = i2 + (al + k * B) := by rw [Nat.add_mul]; omega
    have hb1 : (reg2 B S M)[i1 + (al + k * B)]'(by omega) = (if rc[q1 + k]'hlt1 then false else true) := by simpa only [hi10] using hf1
    have hb2 : (reg2 B S M)[i2 + (al + k * B)]'(by omega) = (if rc[q2 + k]'hlt2 then false else true) := by simpa only [hi20] using hf2
    have hneg : (if rc[q1 + k]'hlt1 then false else true) = (if rc[q2 + k]'hlt2 then false else true) := hb1.symm.trans (he0.trans hb2)
    cases h1 : rc[q1 + k]'hlt1 <;> cases h2 : rc[q2 + k]'hlt2 <;> simp_all
  rw [hq_eq] at hq1_eq; omega

/-! Parameter bounds, cyclic region isolation, and metric bounds for `Wext B S M`. -/

private theorem bitLen_mul_le (x y : Nat) : bitLen (x * y) ≤ bitLen x + bitLen y := by
  by_cases hx : x = 0
  · subst hx; simp [(bitLen_spec 0).1 rfl]
  · by_cases hy : y = 0
    · subst hy; simp [(bitLen_spec 0).1 rfl]
    · have h1 := ((bitLen_spec x).2 (by omega)).2
      have h2 := ((bitLen_spec y).2 (by omega)).2
      have hxy : x * y < 2 ^ (bitLen x + bitLen y) := by
        rw [Nat.pow_add]
        exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (by omega)) (Nat.mul_le_mul_left _ (Nat.le_of_lt h2))
      by_cases hle : bitLen (x * y) ≤ bitLen x + bitLen y
      · exact hle
      · exfalso
        have hlo := ((bitLen_spec (x * y)).2 (Nat.mul_pos (by omega) (by omega))).1
        have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : bitLen x + bitLen y ≤ bitLen (x * y) - 1)
        omega

private theorem bitLen_le_half_add (n : Nat) : bitLen n ≤ n / 2 + 2 := by
  have h2k : ∀ k, 2 * k + 2 ≤ 2 ^ (k + 2) := by
    intro k; induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega
  by_cases hn : n = 0
  · subst hn; rw [(bitLen_spec 0).1 rfl]; omega
  · by_cases hle : bitLen n ≤ n / 2 + 2
    · exact hle
    · exfalso
      have hlo := ((bitLen_spec n).2 (by omega)).1
      have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : n / 2 + 2 ≤ bitLen n - 1)
      have hk := h2k (n / 2)
      omega

private theorem ext_params_ok (B S M : Nat) (hB : 8 ≤ B) (hS : 1 ≤ S) (hM : 2 * bitLen B + 32 ≤ M) :
    (2 * (wExt B S M + 1) + 2) * (4 * B) ≤ (8 * S * M + 8) * B ∧
    2 * g0Ext B S M ≤ 2 ^ (wExt B S M) ∧
    LcutExt B S M ≤ KExt B S M ∧
    KExt B S M ≤ 22 * B * S * M ∧
    LcutExt B S M < (reg1A B S M).length ∧
    LcutExt B S M < (reg1B B S M).length ∧
    LcutExt B S M < (reg2 B S M).length := by
  have hSM : 2 * bitLen B + 32 ≤ S * M := Nat.le_trans hM (by simpa using Nat.mul_le_mul_right M hS)
  have hw_le : wExt B S M + 2 ≤ S * M := by
    unfold wExt
    have h1 := bitLen_mul_le B (S * M)
    have h2 := bitLen_le_half_add (S * M)
    rw [show B * S * M = B * (S * M) by ac_rfl]
    omega
  have hLcut_le : LcutExt B S M ≤ 20 * B * S * M := by
    unfold LcutExt L0Ext
    have h64 : 64 ≤ 4 * (S * M) := by omega
    have h1620 : 16 * S * M + 64 ≤ 20 * S * M := by
      have e1 : 16 * S * M = 16 * (S * M) := by ac_rfl
      have e2 : 20 * S * M = 20 * (S * M) := by ac_rfl
      omega
    have h1 : (16 * S * M + 64) * B ≤ (20 * S * M) * B := Nat.mul_le_mul_right B h1620
    have h2 : (20 * S * M) * B = 20 * B * S * M := by ac_rfl
    have h3 : 2 * ((8 * S * M + 32) * B) = (16 * S * M + 64) * B := by
      rw [← Nat.mul_assoc]; congr 1; rw [Nat.mul_add, show 2 * (8 * S * M) = 16 * S * M by ac_rfl]
    omega
  have h2g0 : 2 * g0Ext B S M ≤ 2 ^ (wExt B S M) := by
    unfold g0Ext
    have hpow : 2 ^ (wExt B S M) = 256 * 2 ^ bitLen (B * S * M) := by
      unfold wExt; rw [Nat.pow_add, Nat.mul_comm]
    have hbl := ((bitLen_spec (B * S * M)).2 (Nat.mul_pos (Nat.mul_pos (by omega) hS) (by omega))).2
    have h256 : 20 * B * S * M + 2 ≤ 256 * (B * S * M) := by
      have : 1 ≤ B * S * M := Nat.mul_pos (Nat.mul_pos (by omega) hS) (by omega)
      have h20 : 20 * B * S * M = 20 * (B * S * M) := by ac_rfl
      omega
    have h256_lt : 256 * (B * S * M) < 256 * 2 ^ bitLen (B * S * M) := Nat.mul_lt_mul_of_pos_left hbl (by decide)
    have h2L : 2 * (LcutExt B S M / (2 * (wExt B S M + 1))) ≤ LcutExt B S M := by
      have := Nat.mul_div_le (LcutExt B S M) (2 * (wExt B S M + 1))
      have h1 : 2 * (LcutExt B S M / (2 * (wExt B S M + 1))) ≤ (2 * (wExt B S M + 1)) * (LcutExt B S M / (2 * (wExt B S M + 1))) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    omega
  have hK_ge : LcutExt B S M ≤ KExt B S M := by
    unfold KExt g0Ext
    let P := 2 * (wExt B S M + 1)
    have hP_pos : 0 < P := by dsimp [P]; omega
    have hdm := Nat.div_add_mod (LcutExt B S M) P
    have hml := Nat.mod_lt (LcutExt B S M) hP_pos
    have hrewrite : 2 * (LcutExt B S M / P + 1) * (wExt B S M + 1) = P * (LcutExt B S M / P) + P := by
      dsimp [P]; rw [Nat.mul_add 2, Nat.mul_one, Nat.add_mul]; ac_rfl
    change LcutExt B S M ≤ 2 * (LcutExt B S M / P + 1) * (wExt B S M + 1)
    rw [hrewrite]; omega
  have hK_le : KExt B S M ≤ 22 * B * S * M := by
    unfold KExt g0Ext
    let P := 2 * (wExt B S M + 1)
    have hmul_le := Nat.mul_div_le (LcutExt B S M) P
    have h1 : 2 * (LcutExt B S M / P + 1) * (wExt B S M + 1) = P * (LcutExt B S M / P) + P := by
      dsimp [P]; rw [Nat.mul_add 2, Nat.mul_one, Nat.add_mul]; ac_rfl
    have h2 : P ≤ 2 * (B * S * M) := by
      have : S * M ≤ B * S * M := by
        rw [show B * S * M = B * (S * M) by ac_rfl]; exact Nat.le_mul_of_pos_left _ (by omega)
      dsimp [P]; omega
    have h22 : 20 * B * S * M + 2 * (B * S * M) = 22 * B * S * M := by
      have : 20 * B * S * M = 20 * (B * S * M) := by ac_rfl
      have : 22 * B * S * M = 22 * (B * S * M) := by ac_rfl
      omega
    change 2 * (LcutExt B S M / P + 1) * (wExt B S M + 1) ≤ 22 * B * S * M
    rw [h1]; omega
  refine ⟨?_, h2g0, hK_ge, hK_le, ?_, ?_, ?_⟩
  · have h1 : (2 * (wExt B S M + 1) + 2) * (4 * B) = (8 * wExt B S M + 16) * B := by
      rw [← Nat.mul_assoc]; congr 1; omega
    have h2 : 8 * wExt B S M + 16 ≤ 8 * S * M + 8 := by
      have e : 8 * S * M = 8 * (S * M) := by ac_rfl
      omega
    rw [h1]; exact Nat.mul_le_mul_right B h2
  · rw [reg1A_length B S M hB]
    have hpos : 1 ≤ LcutExt B S M := by unfold LcutExt L0Ext; exact Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega))
    have : LcutExt B S M * 8 ≤ KExt B S M * B := Nat.mul_le_mul hK_ge hB
    omega
  · rw [reg1B_length B S M hB]
    have hpos : 1 ≤ LcutExt B S M := by unfold LcutExt L0Ext; exact Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega))
    have : LcutExt B S M * 8 ≤ (2 * KExt B S M) * B := Nat.mul_le_mul (by omega) hB
    omega
  · rw [reg2_length B S M hB]
    have hrc := (rulerCodes_length_bounds S M hS (by omega)).1
    have hM2 : 64 ≤ M * M := Nat.mul_le_mul (by omega : 8 ≤ M) (by omega : 8 ≤ M)
    have hM3 : 64 * M ≤ M ^ 3 := by rw [Nat.pow_succ, Nat.pow_two]; exact Nat.mul_le_mul_right M hM2
    have h1 : 128 * (S * M) ≤ 2 * S * M ^ 3 := by
      have hmul : 2 * S * (64 * M) ≤ 2 * S * M ^ 3 := Nat.mul_le_mul_left (2 * S) hM3
      have heq : 2 * S * (64 * M) = 128 * (S * M) := by ac_rfl
      omega
    have h2 : (128 * (S * M)) * B ≤ (rulerCodes S M).length * B := Nat.mul_le_mul_right B (Nat.le_trans h1 hrc)
    have h3 : (128 * (S * M)) * B = 128 * (B * S * M) := by ac_rfl
    have h4 : 20 * B * S * M = 20 * (B * S * M) := by ac_rfl
    have hpos : 0 < B * S * M := Nat.mul_pos (Nat.mul_pos (by omega : 0 < B) (by omega : 0 < S)) (by omega : 0 < M)
    omega

/-- Helper: cyclic `take` inside `[0, W.length)` equals `drop`/`take`. -/
private theorem rotL_take_inside (W : List Bool) (s L : Nat) (h : s + L ≤ W.length) :
    (rotL s W).take L = (W.drop s).take L := by
  by_cases hL0 : L = 0
  · subst hL0; simp
  · by_cases hW : W.length = 0
    · rw [List.length_eq_zero.mp hW]; simp [rotL]
    · rw [rotL_eq_drop_append_take s W (by omega), Nat.mod_eq_of_lt (by omega : s < W.length)]
      exact List.take_append_of_le_length (by rw [List.length_drop]; omega)

private theorem rotL_drop_take_eq (W : List Bool) (s off len : Nat) (_hW : 1 ≤ W.length)
    (hsum : off + len ≤ W.length) :
    ((rotL s W).drop off).take len = (rotL ((s + off) % W.length) W).take len := by
  apply List.ext_getElem (by simp [rotL_length]; omega)
  intro k hk1 _
  simp only [List.length_take, List.length_drop, rotL_length] at hk1
  have hk : k < len := by omega
  rw [List.getElem_take, List.getElem_drop, List.getElem_take, rotL_getElem, rotL_getElem]
  congr 1
  rw [show s + (off + k) = (s + off) + k by omega, Nat.add_mod (s + off) k, Nat.add_mod ((s + off) % W.length) k, Nat.mod_mod]

private theorem subwindow_eq_of_take_eq {u v : List Bool} {L off len : Nat}
    (heq : u.take L = v.take L) (h : off + len ≤ L) :
    (u.drop off).take len = (v.drop off).take len := by
  have h1 : (u.drop off).take len = ((u.take L).drop off).take len := by
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have h2 : (v.drop off).take len = ((v.take L).drop off).take len := by
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  rw [h1, h2, heq]

/-- Helper: extracting a contiguous subword of `A ++ B ++ C` lying inside one of the 3 parts. -/
private theorem drop_take_part1 (A B C : List Bool) (i len : Nat) (h : i + len ≤ A.length) :
    ((A ++ B ++ C).drop i).take len = (A.drop i).take len := by
  rw [List.append_assoc, List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by rw [List.length_drop]; omega)]

private theorem drop_take_part2 (A B C : List Bool) (i len : Nat)
    (h1 : A.length ≤ i) (h2 : i + len ≤ A.length + B.length) :
    ((A ++ B ++ C).drop i).take len = (B.drop (i - A.length)).take len := by
  rw [List.append_assoc, List.drop_append_eq_append_drop,
      List.drop_of_length_le h1, List.nil_append,
      List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by rw [List.length_drop]; omega)]

private theorem drop_take_part3 (A B C : List Bool) (i len : Nat)
    (h1 : A.length + B.length ≤ i) (_h2 : i + len ≤ A.length + B.length + C.length) :
    ((A ++ B ++ C).drop i).take len = (C.drop (i - (A.length + B.length))).take len := by
  rw [List.drop_append_eq_append_drop, List.drop_of_length_le (by rw [List.length_append]; exact h1),
      List.nil_append, List.length_append]

/-- Single-region interior uniqueness for `Wext B S M` at window length `L0 = L0Ext B S M`. -/
private theorem Wext_region_inj (B S M s1 s2 : Nat) (hB : 8 ≤ B) (hS : 1 ≤ S)
    (hM : 2 * bitLen B + 32 ≤ M)
    (hs1 : s1 < (Wext B S M).length) (hs2 : s2 < (Wext B S M).length)
    (heq : (rotL s1 (Wext B S M)).take (L0Ext B S M) = (rotL s2 (Wext B S M)).take (L0Ext B S M))
    (hreg : s1 + L0Ext B S M ≤ (reg1A B S M).length ∨
      ((reg1A B S M).length ≤ s1 ∧ s1 + L0Ext B S M ≤ (reg1A B S M).length + (reg1B B S M).length) ∨
      ((reg1A B S M).length + (reg1B B S M).length ≤ s1 ∧ s1 + L0Ext B S M ≤ (Wext B S M).length)) :
    s1 = s2 := by
  have hparams := ext_params_ok B S M hB hS hM
  have hL0_eq0 : L0Ext B S M = (8 * S * M + 8) * B + 24 * B := by
    unfold L0Ext; rw [Nat.add_mul, Nat.add_mul]; omega
  suffices hgen : ∀ (W A Rb C : List Bool) (L0 L_int : Nat),
      s1 < W.length → s2 < W.length →
      (rotL s1 W).take L0 = (rotL s2 W).take L0 →
      (s1 + L0 ≤ A.length ∨ (A.length ≤ s1 ∧ s1 + L0 ≤ A.length + Rb.length) ∨
        (A.length + Rb.length ≤ s1 ∧ s1 + L0 ≤ W.length)) →
      W = A ++ Rb ++ C →
      (∀ i, i + 12 * B ≤ A.length → 22 ≤ ones ((A.drop i).take (12 * B))) →
      (∀ i, i + 12 * B ≤ Rb.length → ones ((Rb.drop i).take (12 * B)) ≤ 10) →
      (∀ i, i + 12 * B ≤ C.length → 11 ≤ ones ((C.drop i).take (12 * B)) ∧ ones ((C.drop i).take (12 * B)) ≤ 14) →
      (∀ i1 i2, (h1 : i1 + (2 * (wExt B S M + 1) + 2) * B ≤ A.length) →
        (h2 : i2 + (2 * (wExt B S M + 1) + 2) * B ≤ A.length) →
        (∀ k (hk : k < (2 * (wExt B S M + 1) + 2) * B), A[i1 + k]'(by omega) = A[i2 + k]'(by omega)) → i1 = i2) →
      (∀ i1 i2, (h1 : i1 + (2 * (wExt B S M + 1) + 2) * (4 * B) ≤ Rb.length) →
        (h2 : i2 + (2 * (wExt B S M + 1) + 2) * (4 * B) ≤ Rb.length) →
        (∀ k (hk : k < (2 * (wExt B S M + 1) + 2) * (4 * B)), Rb[i1 + k]'(by omega) = Rb[i2 + k]'(by omega)) → i1 = i2) →
      (∀ i1 i2, (h1 : i1 + L_int ≤ C.length) → (h2 : i2 + L_int ≤ C.length) →
        (∀ k (hk : k < L_int), C[i1 + k]'(by omega) = C[i2 + k]'(by omega)) → i1 = i2) →
      L0 = L_int + 24 * B → 2 * L0 < A.length → 2 * L0 < Rb.length → 2 * L0 < C.length →
      (2 * (wExt B S M + 1) + 2) * (4 * B) ≤ L_int → s1 = s2 from
    hgen (Wext B S M) (reg1A B S M) (reg1B B S M) (reg2 B S M) (L0Ext B S M) ((8 * S * M + 8) * B)
      hs1 hs2 heq hreg rfl
      (fun i hi => reg1A_sub12B_ones B S M i hB hi)
      (fun i hi => reg1B_sub12B_ones B S M i hB hi)
      (fun i hi => reg2_sub12B_ones B S M i hB hi)
      (fun i1 i2 h1 h2 hk => reg1A_interior_inj B S M i1 i2 hB hparams.2.1 h1 h2 hk)
      (fun i1 i2 h1 h2 hk => reg1B_interior_inj B S M i1 i2 hB (by have := hparams.2.1; omega) h1 h2 hk)
      (fun i1 i2 h1 h2 hk => reg2_interior_inj B S M i1 i2 hB hS (by omega) h1 h2 hk)
      hL0_eq0 hparams.2.2.2.2.1 hparams.2.2.2.2.2.1 hparams.2.2.2.2.2.2 hparams.1
  intro W A Rb C L0 L_int hs1 hs2 heq hreg hW_eq hA_sub hRb_sub hC_sub hA_inj hRb_inj hC_inj hL0_eq hL1_gt hL2_gt hL3_gt hLint_B
  have hN_eq : W.length = A.length + Rb.length + C.length := by
    rw [hW_eq, List.length_append, List.length_append]
  have hLint_A : (2 * (wExt B S M + 1) + 2) * B ≤ L_int := by
    have h2 : (2 * (wExt B S M + 1) + 2) * B ≤ (2 * (wExt B S M + 1) + 2) * (4 * B) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hsub_eq : ∀ off len, off + len ≤ L0 →
      (rotL ((s1 + off) % W.length) W).take len = (rotL ((s2 + off) % W.length) W).take len := by
    intro off len hle
    rw [← rotL_drop_take_eq W s1 off len (by omega) (by omega),
        ← rotL_drop_take_eq W s2 off len (by omega) (by omega)]
    exact subwindow_eq_of_take_eq heq hle
  have hLint_pos : 1 ≤ L_int := Nat.le_trans (Nat.mul_pos (by omega : 0 < 2 * (wExt B S M + 1) + 2) (by omega : 0 < 4 * B)) hLint_B
  have h12B_ge : 24 * B ≤ L0 := by omega
  have hget_of_dt : ∀ (X : List Bool) (i1 i2 len : Nat), (h1 : i1 + len ≤ X.length) → (h2 : i2 + len ≤ X.length) →
      (X.drop i1).take len = (X.drop i2).take len →
      ∀ k (hk : k < len), X[i1 + k]'(by omega) = X[i2 + k]'(by omega) := by
    intro X i1 i2 len h1 h2 hdt k hk
    have h := congrArg (fun l => l[k]?) hdt
    simp only [List.getElem?_take_of_lt hk, List.getElem?_drop, List.getElem?_eq_getElem (by omega : i1 + k < X.length),
               List.getElem?_eq_getElem (by omega : i2 + k < X.length)] at h
    exact Option.some.inj h
  rcases hreg with h1A | ⟨h1B_lo, h1B_hi⟩ | ⟨h2_lo, h2_hi⟩
  · -- Case 1: [s1, s1 + L0) ⊆ reg1A (every 12B subwindow has ones ≥ 22)
    have hones22 : ∀ off, off + 12 * B ≤ L0 → 22 ≤ ones ((rotL ((s2 + off) % W.length) W).take (12 * B)) := by
      intro off hoff
      rw [← hsub_eq off (12 * B) hoff, Nat.mod_eq_of_lt (by omega : s1 + off < W.length),
          rotL_take_inside W (s1 + off) (12 * B) (by omega), hW_eq, drop_take_part1 A Rb C (s1 + off) (12 * B) (by omega)]
      exact hA_sub (s1 + off) (by omega)
    have hs2_not_mid : ¬ (A.length ≤ s2 ∧ s2 + 12 * B ≤ W.length) := by
      rintro ⟨hlo, hhi⟩
      by_cases hb : s2 + 12 * B ≤ A.length + Rb.length
      · have h22 := hones22 0 (by omega); simp only [Nat.add_zero, Nat.mod_eq_of_lt hs2] at h22
        rw [rotL_take_inside W s2 (12 * B) (by omega), hW_eq, drop_take_part2 A Rb C s2 (12 * B) hlo hb] at h22
        have h10 := hRb_sub (s2 - A.length) (by omega); omega
      · by_cases hc : A.length + Rb.length ≤ s2
        · have h22 := hones22 0 (by omega); simp only [Nat.add_zero, Nat.mod_eq_of_lt hs2] at h22
          rw [rotL_take_inside W s2 (12 * B) (by omega), hW_eq, drop_take_part3 A Rb C s2 (12 * B) hc (by omega)] at h22
          have h14 := (hC_sub (s2 - (A.length + Rb.length)) (by omega)).2; omega
        · have h22 := hones22 (12 * B) (by omega)
          rw [Nat.mod_eq_of_lt (by omega : s2 + 12 * B < W.length), rotL_take_inside W (s2 + 12 * B) (12 * B) (by omega),
              hW_eq, drop_take_part3 A Rb C (s2 + 12 * B) (12 * B) (by omega) (by omega)] at h22
          have h14 := (hC_sub (s2 + 12 * B - (A.length + Rb.length)) (by omega)).2; omega
    have hs2_not_tail : ¬ (s2 < A.length ∧ A.length < s2 + L0 - 12 * B) := by
      rintro ⟨hlt, hgt⟩
      have h22 := hones22 (L0 - 12 * B) (by omega)
      rw [Nat.mod_eq_of_lt (by omega : s2 + (L0 - 12 * B) < W.length),
          rotL_take_inside W (s2 + (L0 - 12 * B)) (12 * B) (by omega),
          hW_eq, drop_take_part2 A Rb C (s2 + (L0 - 12 * B)) (12 * B) (by omega) (by omega)] at h22
      have h10 := hRb_sub (s2 + (L0 - 12 * B) - A.length) (by omega); omega
    let i2 := (s2 + 12 * B) % W.length
    have hi2_le : i2 + L_int ≤ A.length := by
      dsimp [i2]; by_cases hlt : s2 < A.length
      · rw [Nat.mod_eq_of_lt (by omega : s2 + 12 * B < W.length)]; omega
      · have hmod : (s2 + 12 * B) % W.length = s2 + 12 * B - W.length := by
          conv => lhs; rw [show s2 + 12 * B = (s2 + 12 * B - W.length) + W.length by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hmod]; omega
    have hslice : (A.drop (s1 + 12 * B)).take L_int = (A.drop i2).take L_int := by
      have h := hsub_eq (12 * B) L_int (by omega)
      rw [Nat.mod_eq_of_lt (by omega : s1 + 12 * B < W.length), rotL_take_inside W (s1 + 12 * B) L_int (by omega),
          rotL_take_inside W i2 L_int (by omega), hW_eq,
          drop_take_part1 A Rb C (s1 + 12 * B) L_int (by omega),
          drop_take_part1 A Rb C i2 L_int hi2_le] at h
      exact h
    have hinj := hA_inj (s1 + 12 * B) i2 (by omega) (by omega)
      (fun k hk => hget_of_dt A (s1 + 12 * B) i2 L_int (by omega) hi2_le hslice k (by omega))
    dsimp [i2] at hinj
    by_cases hlt : s2 + 12 * B < W.length
    · rw [Nat.mod_eq_of_lt hlt] at hinj; omega
    · have hmod : (s2 + 12 * B) % W.length = s2 + 12 * B - W.length := by
        conv => lhs; rw [show s2 + 12 * B = (s2 + 12 * B - W.length) + W.length by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmod] at hinj; omega
  · -- Case 2: [s1, s1 + L0) ⊆ reg1B (every 12B subwindow has ones ≤ 10)
    have hones10 : ∀ off, off + 12 * B ≤ L0 → ones ((rotL ((s2 + off) % W.length) W).take (12 * B)) ≤ 10 := by
      intro off hoff
      rw [← hsub_eq off (12 * B) hoff, Nat.mod_eq_of_lt (by omega : s1 + off < W.length),
          rotL_take_inside W (s1 + off) (12 * B) (by omega), hW_eq,
          drop_take_part2 A Rb C (s1 + off) (12 * B) (by omega) (by omega)]
      exact hRb_sub (s1 + off - A.length) (by omega)
    have hs2_ge : A.length - 12 * B < s2 := by
      by_cases hlt : s2 + 12 * B ≤ A.length
      · exfalso; have h10 := hones10 0 (by omega); simp only [Nat.add_zero, Nat.mod_eq_of_lt hs2] at h10
        rw [rotL_take_inside W s2 (12 * B) (by omega), hW_eq, drop_take_part1 A Rb C s2 (12 * B) hlt] at h10
        have h22 := hA_sub s2 hlt; omega
      · omega
    have hs2_le : s2 + L0 - 12 * B ≤ A.length + Rb.length := by
      by_cases hgt : A.length + Rb.length < s2 + L0 - 12 * B
      · exfalso
        by_cases h2c : A.length + Rb.length ≤ s2
        · by_cases hfit : s2 + 12 * B ≤ W.length
          · have h10 := hones10 0 (by omega); simp only [Nat.add_zero, Nat.mod_eq_of_lt hs2] at h10
            rw [rotL_take_inside W s2 (12 * B) (by omega), hW_eq, drop_take_part3 A Rb C s2 (12 * B) h2c (by omega)] at h10
            have h11 := (hC_sub (s2 - (A.length + Rb.length)) (by omega)).1; omega
          · have h10 := hones10 (12 * B) (by omega)
            let j := s2 + 12 * B - W.length
            have hmod : (s2 + 12 * B) % W.length = j := by
              dsimp [j]; conv => lhs; rw [show s2 + 12 * B = (s2 + 12 * B - W.length) + W.length by omega, Nat.add_mod_right]
              exact Nat.mod_eq_of_lt (by omega)
            have hj_le : j + 12 * B ≤ A.length := by dsimp [j]; omega
            have hrt : (rotL j W).take (12 * B) = (A.drop j).take (12 * B) := by
              rw [rotL_take_inside W j (12 * B) (by omega), hW_eq, drop_take_part1 A Rb C j (12 * B) hj_le]
            rw [hmod, hrt] at h10
            have h22 := hA_sub j hj_le; omega
        · have h10 := hones10 (L0 - 12 * B) (by omega)
          rw [Nat.mod_eq_of_lt (by omega : s2 + (L0 - 12 * B) < W.length),
              rotL_take_inside W (s2 + (L0 - 12 * B)) (12 * B) (by omega),
              hW_eq, drop_take_part3 A Rb C (s2 + (L0 - 12 * B)) (12 * B) (by omega) (by omega)] at h10
          have h11 := (hC_sub (s2 + (L0 - 12 * B) - (A.length + Rb.length)) (by omega)).1; omega
      · omega
    let i1 := s1 + 12 * B - A.length; let i2 := s2 + 12 * B - A.length
    have hslice : (Rb.drop i1).take L_int = (Rb.drop i2).take L_int := by
      have h := hsub_eq (12 * B) L_int (by omega)
      rw [Nat.mod_eq_of_lt (by omega : s1 + 12 * B < W.length), Nat.mod_eq_of_lt (by omega : s2 + 12 * B < W.length),
          rotL_take_inside W (s1 + 12 * B) L_int (by omega), rotL_take_inside W (s2 + 12 * B) L_int (by omega),
          hW_eq, drop_take_part2 A Rb C (s1 + 12 * B) L_int (by omega) (by omega),
          drop_take_part2 A Rb C (s2 + 12 * B) L_int (by omega) (by omega)] at h
      exact h
    have hinj := hRb_inj i1 i2 (by omega) (by omega)
      (fun k hk => hget_of_dt Rb i1 i2 L_int (by omega) (by omega) hslice k (by omega))
    dsimp [i1, i2] at hinj; omega
  · -- Case 3: [s1, s1 + L0) ⊆ reg2 (every 12B subwindow has 11 ≤ ones ≤ 14)
    have hones2 : ∀ off, off + 12 * B ≤ L0 →
        11 ≤ ones ((rotL ((s2 + off) % W.length) W).take (12 * B)) ∧
        ones ((rotL ((s2 + off) % W.length) W).take (12 * B)) ≤ 14 := by
      intro off hoff
      rw [← hsub_eq off (12 * B) hoff, Nat.mod_eq_of_lt (by omega : s1 + off < W.length),
          rotL_take_inside W (s1 + off) (12 * B) (by omega), hW_eq,
          drop_take_part3 A Rb C (s1 + off) (12 * B) (by omega) (by omega)]
      exact hC_sub (s1 + off - (A.length + Rb.length)) (by omega)
    have hs2_ge : A.length + Rb.length - 12 * B < s2 := by
      by_cases hlt : s2 + 12 * B ≤ A.length + Rb.length
      · exfalso
        by_cases ha : s2 + 12 * B ≤ A.length
        · have h14 := (hones2 0 (by omega)).2; simp only [Nat.add_zero, Nat.mod_eq_of_lt hs2] at h14
          rw [rotL_take_inside W s2 (12 * B) (by omega), hW_eq, drop_take_part1 A Rb C s2 (12 * B) ha] at h14
          have h22 := hA_sub s2 ha; omega
        · by_cases hb : A.length ≤ s2
          · have h11 := (hones2 0 (by omega)).1; simp only [Nat.add_zero, Nat.mod_eq_of_lt hs2] at h11
            rw [rotL_take_inside W s2 (12 * B) (by omega), hW_eq, drop_take_part2 A Rb C s2 (12 * B) hb hlt] at h11
            have h10 := hRb_sub (s2 - A.length) (by omega); omega
          · have h11 := (hones2 (12 * B) (by omega)).1
            rw [Nat.mod_eq_of_lt (by omega : s2 + 12 * B < W.length),
                rotL_take_inside W (s2 + 12 * B) (12 * B) (by omega), hW_eq,
                drop_take_part2 A Rb C (s2 + 12 * B) (12 * B) (by omega) (by omega)] at h11
            have h10 := hRb_sub (s2 + 12 * B - A.length) (by omega); omega
      · omega
    have hs2_le : s2 + L0 - 12 * B ≤ W.length := by
      by_cases hgt : W.length < s2 + L0 - 12 * B
      · exfalso
        have h14 := (hones2 (L0 - 12 * B) (by omega)).2
        let j := s2 + (L0 - 12 * B) - W.length
        have hmod : (s2 + (L0 - 12 * B)) % W.length = j := by
          dsimp [j]; conv => lhs; rw [show s2 + (L0 - 12 * B) = (s2 + (L0 - 12 * B) - W.length) + W.length by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        have hj_le : j + 12 * B ≤ A.length := by dsimp [j]; omega
        have hrt : (rotL j W).take (12 * B) = (A.drop j).take (12 * B) := by
          rw [rotL_take_inside W j (12 * B) (by omega), hW_eq, drop_take_part1 A Rb C j (12 * B) hj_le]
        rw [hmod, hrt] at h14
        have h22 := hA_sub j hj_le; omega
      · omega
    let i1 := s1 + 12 * B - (A.length + Rb.length); let i2 := s2 + 12 * B - (A.length + Rb.length)
    have hslice : (C.drop i1).take L_int = (C.drop i2).take L_int := by
      have h := hsub_eq (12 * B) L_int (by omega)
      rw [Nat.mod_eq_of_lt (by omega : s1 + 12 * B < W.length), Nat.mod_eq_of_lt (by omega : s2 + 12 * B < W.length),
          rotL_take_inside W (s1 + 12 * B) L_int (by omega), rotL_take_inside W (s2 + 12 * B) L_int (by omega),
          hW_eq, drop_take_part3 A Rb C (s1 + 12 * B) L_int (by omega) (by omega),
          drop_take_part3 A Rb C (s2 + 12 * B) L_int (by omega) (by omega)] at h
      exact h
    have hinj := hC_inj i1 i2 (by omega) (by omega)
      (fun k hk => hget_of_dt C i1 i2 L_int (by omega) (by omega) hslice k hk)
    dsimp [i1, i2] at hinj; omega

/-- Helper: if all `N` cyclic `L`-windows of `W` are distinct, `cycComplexity W L = W.length`. -/
private theorem cycComplexity_eq_length_of_inj (W : List Bool) (L : Nat)
    (hinj : ∀ s1 < W.length, ∀ s2 < W.length, (rotL s1 W).take L = (rotL s2 W).take L → s1 = s2) :
    cycComplexity W L = W.length := by
  have hdedup_nodup : ∀ (xs : List (List Bool)), xs.Pairwise (· ≠ ·) → (dedupWords xs).length = xs.length := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons x rest ih =>
      intro hpw; cases hpw with
      | cons hne hrest =>
        unfold dedupWords insertWordDedup
        have hnotmem : ¬ (x ∈ dedupWords rest) := by
          intro hmem
          have hm : ∀ (ys : List (List Bool)) (a : List Bool), a ∈ dedupWords ys → a ∈ ys := by
            intro ys a; induction ys with
            | nil => simp [dedupWords]
            | cons y ys' ihy =>
              unfold dedupWords insertWordDedup; split
              · intro h; exact List.mem_cons_of_mem _ (ihy h)
              · intro h; rcases List.mem_cons.mp h with rfl | h'
                · exact List.mem_cons_self _ _
                · exact List.mem_cons_of_mem _ (ihy h')
          exact hne x (hm rest x hmem) rfl
        have hnotc : ¬ ((dedupWords rest).contains x = true) := by
          intro hc
          have hm_c : ∀ (ys : List (List Bool)) (a : List Bool), ys.contains a = true → a ∈ ys := by
            intro ys a; induction ys with
            | nil => simp [List.contains]
            | cons y ys' ihy =>
              intro h; simp only [List.contains, List.elem, beq_iff_eq] at h
              cases heq : (a == y)
              · simp [heq] at h; exact List.mem_cons_of_mem _ (ihy (by simpa [List.contains] using h))
              · exact (beq_iff_eq.mp heq) ▸ List.mem_cons_self _ _
          exact hnotmem (hm_c (dedupWords rest) x hc)
        rw [if_neg hnotc]; simp [ih hrest]
  have hpw_map : (cyclicWindows W L).Pairwise (· ≠ ·) := by
    have hpw_r : (List.range W.length).Pairwise (· < ·) := by
      have hgen : ∀ n, (List.range n).Pairwise (· < ·) := by
        intro n; induction n with
        | zero => exact List.Pairwise.nil
        | succ n ih =>
          rw [List.range_succ, List.pairwise_append]
          exact ⟨ih, List.pairwise_singleton _ _, fun a ha b hb => by rw [List.mem_singleton.mp hb]; exact List.mem_range.mp ha⟩
      exact hgen W.length
    unfold cyclicWindows; rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hpw_r
    intro a b ha hb hlt heq
    have := hinj a (List.mem_range.mp ha) b (List.mem_range.mp hb) heq; omega
  unfold cycComplexity
  rw [hdedup_nodup _ hpw_map]; simp [cyclicWindows]

/-- Full complexity `cycComplexity (Wext B S M) (LcutExt B S M) = (Wext B S M).length`, and by monotonicity
    for every `L ≥ LcutExt B S M` as well! -/
private theorem cycComplexity_Wext_eq_length (B S M L : Nat) (hB : 8 ≤ B) (hS : 1 ≤ S)
    (hM : 2 * bitLen B + 32 ≤ M) (hL : LcutExt B S M ≤ L) :
    cycComplexity (Wext B S M) L = (Wext B S M).length := by
  apply cycComplexity_eq_length_of_inj
  intro s1 hs1 s2 hs2 heqL
  let W := Wext B S M; let L1 := (reg1A B S M).length; let L2 := (reg1B B S M).length; let L3 := (reg2 B S M).length
  let N := W.length; let L0 := L0Ext B S M
  have hN_eq : N = L1 + L2 + L3 := by dsimp [N, W, L1, L2, L3]; simp [Wext, List.length_append]; omega
  have hs1' : s1 < N := hs1
  have hs2' : s2 < N := hs2
  have hparams := ext_params_ok B S M hB hS hM
  have hL1_gt : 2 * L0 < L1 := hparams.2.2.2.2.1
  have hL2_gt : 2 * L0 < L2 := hparams.2.2.2.2.2.1
  have hL3_gt : 2 * L0 < L3 := hparams.2.2.2.2.2.2
  have hL' : 2 * L0 ≤ L := hL
  have heq2 : (rotL s1 W).take (2 * L0) = (rotL s2 W).take (2 * L0) := by
    have h1 := congrArg (List.take (2 * L0)) heqL
    rw [List.take_take, List.take_take, Nat.min_eq_left hL'] at h1; exact h1
  have hfirst : (rotL s1 W).take L0 = (rotL s2 W).take L0 := by
    have h1 := congrArg (List.take L0) heq2
    rw [List.take_take, List.take_take, Nat.min_eq_left (by omega)] at h1; exact h1
  by_cases hA : s1 + L0 ≤ L1
  · exact Wext_region_inj B S M s1 s2 hB hS hM hs1 hs2 hfirst (Or.inl hA)
  · by_cases hB' : L1 ≤ s1 ∧ s1 + L0 ≤ L1 + L2
    · exact Wext_region_inj B S M s1 s2 hB hS hM hs1 hs2 hfirst (Or.inr (Or.inl hB'))
    · by_cases hC : L1 + L2 ≤ s1 ∧ s1 + L0 ≤ N
      · exact Wext_region_inj B S M s1 s2 hB hS hM hs1 hs2 hfirst (Or.inr (Or.inr hC))
      · have hsec : (rotL ((s1 + L0) % N) W).take L0 = (rotL ((s2 + L0) % N) W).take L0 := by
          rw [← rotL_drop_take_eq W s1 L0 L0 (by omega) (by omega),
              ← rotL_drop_take_eq W s2 L0 L0 (by omega) (by omega)]
          exact subwindow_eq_of_take_eq heq2 (by omega)
        have hnext_reg : (s1 + L0) % N + L0 ≤ L1 ∨
            (L1 ≤ (s1 + L0) % N ∧ (s1 + L0) % N + L0 ≤ L1 + L2) ∨
            (L1 + L2 ≤ (s1 + L0) % N ∧ (s1 + L0) % N + L0 ≤ N) := by
          by_cases h1 : s1 < L1
          · right; left; rw [Nat.mod_eq_of_lt (by omega : s1 + L0 < N)]; omega
          · by_cases h2 : s1 < L1 + L2
            · right; right; rw [Nat.mod_eq_of_lt (by omega : s1 + L0 < N)]; omega
            · left; rw [show s1 + L0 = (s1 + L0 - N) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        have heq_mod := Wext_region_inj B S M ((s1 + L0) % N) ((s2 + L0) % N) hB hS hM
          (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hsec hnext_reg
        by_cases hm1 : s1 + L0 < N <;> by_cases hm2 : s2 + L0 < N
        · rw [Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt hm2] at heq_mod; omega
        · rw [Nat.mod_eq_of_lt hm1, show s2 + L0 = (s2 + L0 - N) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at heq_mod; omega
        · rw [show s1 + L0 = (s1 + L0 - N) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hm2] at heq_mod; omega
        · rw [show s1 + L0 = (s1 + L0 - N) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
              show s2 + L0 = (s2 + L0 - N) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at heq_mod; omega

/-- Deficit lower bound `KExt B S M ≤ deficitMinus (Wext B S M)` (from `reg1B` alone!). -/
private theorem deficitMinus_Wext_ge_K (B S M : Nat) (hB : 8 ≤ B) (hS : 1 ≤ S) (hM : 8 ≤ M) :
    KExt B S M ≤ deficitMinus (Wext B S M) := by
  have hlo := Wext_length_and_ones B S M hB
  have hL1 := reg1A_length B S M hB; have hL2 := reg1B_length B S M hB
  have hrc := (rulerCodes_length_bounds S M hS hM).1
  have hrc_pos : 1 ≤ (rulerCodes S M).length := by
    have : 1 ≤ 2 * S * M ^ 3 := Nat.mul_pos (Nat.mul_pos (by decide) hS) (Nat.pow_pos (by omega)); omega
  have hr_pos : 1 ≤ ones (Wext B S M) := by rw [hlo.2]; omega
  have hN_pos : 1 ≤ (Wext B S M).length := by rw [hlo.1]; exact Nat.mul_pos (by omega) (by omega)
  have hKB_lt : KExt B S M * B < (Wext B S M).length := by rw [hlo.1]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have h2KB_le : 2 * KExt B S M * B ≤ (Wext B S M).length := by rw [hlo.1]; exact Nat.mul_le_mul_right B (by omega)
  have h3KB_le : KExt B S M * B + 2 * KExt B S M * B ≤ (Wext B S M).length := by
    rw [hlo.1, show KExt B S M * B + 2 * KExt B S M * B = (3 * KExt B S M) * B by rw [← Nat.add_mul]; congr 1; omega]
    exact Nat.mul_le_mul_right B (by omega)
  have hsp := deficitMinus_spec (Wext B S M) hN_pos (KExt B S M * B) hKB_lt (2 * KExt B S M * B) h2KB_le
  have htake : (rotL (KExt B S M * B) (Wext B S M)).take (2 * KExt B S M * B) = reg1B B S M := by
    rw [rotL_take_inside (Wext B S M) (KExt B S M * B) (2 * KExt B S M * B) h3KB_le]
    change ((reg1A B S M ++ reg1B B S M ++ reg2 B S M).drop (KExt B S M * B)).take (2 * KExt B S M * B) = reg1B B S M
    rw [drop_take_part2 _ _ _ (KExt B S M * B) (2 * KExt B S M * B) (by rw [hL1]; exact Nat.le_refl _) (by rw [hL1, hL2]; omega),
        hL1, Nat.sub_self, List.drop_zero,
        List.take_of_length_le (by rw [hL2]; exact Nat.le_refl _)]
  rw [htake, reg1B_ones, hlo.1, ← hlo.2] at hsp
  have hmul : (ones (Wext B S M) * B) * (2 * KExt B S M) ≤ (ones (Wext B S M) * B) * (KExt B S M + deficitMinus (Wext B S M)) := by
    have h1 : 2 * KExt B S M * B * ones (Wext B S M) = (ones (Wext B S M) * B) * (2 * KExt B S M) := by ac_rfl
    omega
  have h2K := Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos hr_pos (by omega))
  omega

/-- Metric distance bounds for `Wext B S M` from `dStar N r = repeatWord r (enc2 B false)`. -/
private theorem Wext_metric_bounds (B S M : Nat) (hB : 8 ≤ B) (hS : 1 ≤ S) (hM : 8 ≤ M) :
    let W := Wext B S M; let N := W.length; let r := ones W; let K := KExt B S M
    hammingDist W (dStar N r) ≤ 6 * K + 4 * M * M + 2 ∧
    deltaCyc N r W ≤ 9 * B * K * K + 2 * M * M + 1 := by
  intro W N r K
  have hlo := Wext_length_and_ones B S M hB
  have hrc_lb := (rulerCodes_length_bounds S M hS hM).1
  have hrc_pos : 1 ≤ (rulerCodes S M).length := by
    have : 1 ≤ 2 * S * M ^ 3 := Nat.mul_pos (Nat.mul_pos (by decide) hS) (Nat.pow_pos (by omega)); omega
  have hr_pos : 1 ≤ r := by dsimp [r]; rw [hlo.2]; omega
  have hN_pos : 1 ≤ N := by dsimp [N]; rw [hlo.1]; exact Nat.mul_pos (by omega) (by omega)
  let u0 := enc2 B false; let m1 := enc2 B true
  have hu0_dStar : dStar B 1 = u0 := by
    apply List.ext_getElem (by rw [dStar_length, enc2_length B false hB])
    intro j hj1 _; rw [dStar_length] at hj1
    simp only [dStar, List.getElem_map, List.getElem_range]
    cases j with
    | zero =>
      dsimp [u0, enc2]; simp only [List.getElem_cons_zero, Nat.zero_mul, Nat.zero_add, Nat.one_mul]
      rw [Nat.div_eq_of_lt (by omega : B - 1 < B), show 1 + B - 1 = B by omega, Nat.div_self (by omega)]; rfl
    | succ j' =>
      dsimp [u0, enc2]; simp only [List.getElem_cons_succ, List.getElem_replicate, Nat.mul_one]
      have h1 : (j' + 1 + B - 1) / B = 1 := by
        rw [show j' + 1 + B - 1 = j' + 1 * B by omega, Nat.add_mul_div_right _ _ (by omega),
            Nat.div_eq_of_lt (by omega : j' < B), Nat.zero_add]
      have h2 : (j' + 1 + 1 + B - 1) / B = 1 := by
        rw [show j' + 1 + 1 + B - 1 = (j' + 1) + 1 * B by omega, Nat.add_mul_div_right _ _ (by omega),
            Nat.div_eq_of_lt (by omega : j' + 1 < B), Nat.zero_add]
      rw [h1, h2]; rfl
  have hdstar : dStar N r = repeatWord r u0 := by
    have hdr := dStar_repeatWord r B 1 hr_pos (by decide) (by omega)
    simp only [Nat.mul_one] at hdr
    dsimp [N, r]; rw [hlo.1, ← hlo.2, hdr, hu0_dStar]
  have hdstar_sp : dStar N r = repeatWord (3 * K) u0 ++ repeatWord (rulerCodes S M).length u0 := by
    rw [hdstar, ← repeatWord_add_gen]; congr 1; exact hlo.2
  have h12_len : (reg1A B S M ++ reg1B B S M).length = (3 * K) * B := by
    rw [List.length_append, reg1A_length B S M hB, reg1B_length B S M hB, ← Nat.add_mul]; congr 1; dsimp [K]; omega
  have h12_ones : ones (reg1A B S M ++ reg1B B S M) = 3 * K := by
    rw [ones_append, reg1A_ones, reg1B_ones]; dsimp [K]; omega
  have hrep12_len : (repeatWord (3 * K) u0).length = (3 * K) * B := by
    rw [repeatWord_length, enc2_length B false hB]
  have hrep12_ones : ones (repeatWord (3 * K) u0) = 3 * K := by
    rw [ones_repeatWord, enc2_ones, Nat.mul_one]
  -- Bound on reg2 vs repeatWord rc.length u0
  have hreg2_hd : ∀ (xs : List Bool), hammingDist (xs.flatMap (enc2 B)) (repeatWord xs.length u0) = 2 * ones xs := by
    intro xs; induction xs with
    | nil => rfl
    | cons b rest ih =>
      simp only [List.flatMap_cons, List.length_cons]
      have hrep_eq : repeatWord (rest.length + 1) u0 = u0 ++ repeatWord rest.length u0 := rfl
      rw [hrep_eq, hammingDist_append_gen _ _ _ _ (by rw [enc2_length B b hB, enc2_length B false hB]), ih]
      cases b
      · rw [hammingDist_self_gen]; simp [ones]
      · have hm : hammingDist m1 u0 = 2 := by
          dsimp [m1, u0, enc2]; rw [show B - 1 = (B - 2) + 1 by omega, List.replicate_succ]
          change (if false == true then 0 else 1) + ((if true == false then 0 else 1) +
            hammingDist (List.replicate (B - 2) false) (List.replicate (B - 2) false)) = 2
          rw [hammingDist_self_gen]; rfl
        rw [hm]; simp [ones]; omega
  have hreg2_l1 : ∀ (xs : List Bool), l1DistNat (oneIndices (xs.flatMap (enc2 B))) (oneIndices (repeatWord xs.length u0)) = ones xs := by
    have hf : ∀ off n, oneIndicesAux off (List.replicate n false) = [] := by
      intro off n; induction n generalizing off with | zero => rfl | succ n ih => exact ih (off + 1)
    have ho_u0 : oneIndices u0 = [0] := by dsimp [u0, enc2]; unfold oneIndices oneIndicesAux; rw [hf 1 (B - 1)]
    have ho_m1 : oneIndices m1 = [1] := by
      dsimp [m1, enc2]; change 1 :: oneIndicesAux 2 (List.replicate (B - 2) false) = [1]; rw [hf 2 (B - 2)]
    intro xs; induction xs with
    | nil => rfl
    | cons b rest ih =>
      simp only [List.flatMap_cons, List.length_cons]
      have hrep_eq : repeatWord (rest.length + 1) u0 = u0 ++ repeatWord rest.length u0 := rfl
      rw [hrep_eq, oneIndices_append_gen, oneIndices_append_gen,
          l1DistNat_append _ _ _ _ (by rw [oneIndices_length, oneIndices_length, enc2_ones, enc2_ones]),
          enc2_length B b hB, enc2_length B false hB, l1DistNat_map_add_gen, ih]
      cases b
      · rw [l1DistNat_self_gen]; simp [ones]
      · change l1DistNat (oneIndices m1) (oneIndices u0) + ones rest = ones (true :: rest)
        rw [ho_m1, ho_u0]; simp [l1DistNat, natAbsDiff, ones]
  constructor
  · -- Hamming bound: hammingDist u v ≤ ones u + ones v on the left, exact 2 * ones(rulerCodes) on the right
    have hhd_le_ones : ∀ (u v : List Bool), hammingDist u v ≤ ones u + ones v := by
      intro u; induction u with
      | nil => intro v; cases v <;> exact Nat.zero_le _
      | cons a u' ih =>
        intro v; cases v with
        | nil => exact Nat.zero_le _
        | cons b v' =>
          have := ih v'; cases a <;> cases b <;> (simp [hammingDist, ones]; try omega)
    have hW_sp : W = (reg1A B S M ++ reg1B B S M) ++ reg2 B S M := rfl
    rw [hW_sp, hdstar_sp, hammingDist_append_gen _ _ _ _ (by rw [h12_len, hrep12_len])]
    have hleft := hhd_le_ones (reg1A B S M ++ reg1B B S M) (repeatWord (3 * K) u0)
    rw [h12_ones, hrep12_ones] at hleft
    have hright := hreg2_hd (rulerCodes S M); rw [ones_rulerCodes] at hright
    change hammingDist (reg1A B S M ++ reg1B B S M) (repeatWord (3 * K) u0) +
           hammingDist ((rulerCodes S M).flatMap (enc2 B)) (repeatWord (rulerCodes S M).length u0) ≤ _
    have h4M : 4 * M * M = 4 * (M * M) := by ac_rfl
    rw [hright]; omega
  · -- Swap distance bound via l1DistNat at rotation 0
    have h0 := deltaCyc_le_l1Dist_zero N r W hN_pos
    have hW_sp : W = (reg1A B S M ++ reg1B B S M) ++ reg2 B S M := rfl
    have hl1_eq : l1DistNat (oneIndices W) (oneIndices (dStar N r)) =
        l1DistNat (oneIndices (reg1A B S M ++ reg1B B S M)) (oneIndices (repeatWord (3 * K) u0)) +
        ones (rulerCodes S M) := by
      rw [hW_sp, hdstar_sp,
          oneIndices_append_gen (reg1A B S M ++ reg1B B S M) (reg2 B S M),
          oneIndices_append_gen (repeatWord (3 * K) u0) (repeatWord (rulerCodes S M).length u0),
          l1DistNat_append _ _ _ _ (by rw [oneIndices_length, oneIndices_length, h12_ones, hrep12_ones]),
          h12_len, hrep12_len, l1DistNat_map_add_gen]
      exact congrArg (_ + ·) (hreg2_l1 (rulerCodes S M))
    have hl1_left : l1DistNat (oneIndices (reg1A B S M ++ reg1B B S M)) (oneIndices (repeatWord (3 * K) u0)) ≤
        (3 * K * B) * (3 * K) := by
      have hb : ∀ (L : Nat) (xs ys : List Nat), xs.length = ys.length →
          (∀ x ∈ xs, x < L) → (∀ y ∈ ys, y < L) → l1DistNat xs ys ≤ L * xs.length := by
        intro L xs; induction xs with
        | nil => intro ys _ _ _; cases ys <;> simp [l1DistNat]
        | cons x xs' ih =>
          intro ys hlen hbx hby; cases ys with
          | nil => simp at hlen
          | cons y ys' =>
            have hx := hbx x (List.mem_cons_self _ _); have hy := hby y (List.mem_cons_self _ _)
            have hrest := ih ys' (by simp at hlen; exact hlen)
              (fun z hz => hbx z (List.mem_cons_of_mem _ hz)) (fun z hz => hby z (List.mem_cons_of_mem _ hz))
            have hdiff : natAbsDiff x y ≤ L := by unfold natAbsDiff; split <;> omega
            simp only [l1DistNat, List.length_cons, Nat.mul_succ]; omega
      have hmem_lt : ∀ (w : List Bool) (off x : Nat), x ∈ oneIndicesAux off w → x < off + w.length := by
        intro w; induction w with
        | nil => intro off x h; simp [oneIndicesAux] at h
        | cons b bs ih =>
          intro off x h; cases b
          · have := ih (off + 1) x h; simp; omega
          · rcases List.mem_cons.mp h with rfl | h'
            · simp
            · have := ih (off + 1) x h'; simp; omega
      have h1 := hb (3 * K * B) (oneIndices (reg1A B S M ++ reg1B B S M)) (oneIndices (repeatWord (3 * K) u0))
        (by rw [oneIndices_length, oneIndices_length, h12_ones, hrep12_ones])
        (fun x hx => by have := hmem_lt _ 0 x hx; simp only [Nat.zero_add] at this; rwa [h12_len] at this)
        (fun y hy => by have := hmem_lt _ 0 y hy; simp only [Nat.zero_add] at this; rwa [hrep12_len] at this)
      rwa [oneIndices_length, h12_ones] at h1
    have h9 : (3 * K * B) * (3 * K) = 9 * B * K * K := by ac_rfl
    have h2M_eq : 2 * M * M = 2 * (M * M) := by ac_rfl
    rw [hl1_eq, ones_rulerCodes] at h0; omega

/-- **Generalized Obstruction 3 (Universal Exponent Sharpness of Generalized CDE on `L¹` Swap Balls
    and `L⁰` Hamming Balls for ALL Coprime Bases `2 ≤ a < b` and ALL Offsets `d ≥ 1`)**:
    Fix ANY `2 ≤ a < b`, ANY `d ≥ 1`, and ANY block length `B ≥ 8` with `b < a ^ B`
    (e.g. `B = 8` works uniformly for `(2,3), (2,5), (2,7), (3,5)`!).
    For EVERY `M ≥ max (2 * bitLen B + 32) (4 * B)`:
    1. **Swap-ball sharpness (`r^(2/3)` exponent unimprovable for generalized CDE)**:
       There exists a binary word `W` of length `N = B * r` and weight `r` (`2 * M^3 ≤ r ≤ 9 * M^3`,
       `b^r < a^N`) lying in `InSwapNeighborhood k N r` with `k ≤ 4400 * B^3 * M^2`
       (so `k = O_B(r^(2/3))`!), YET for EVERY `F ≥ 1` and EVERY `L ≥ 1` where generalized CDE's
       threshold `F * d * r * b ^ (deficitMinus W) < a ^ L` triggers, `cycComplexity W L = N`
       ALREADY holds (so generalized CDE yields zero contradiction!).
    2. **Hamming-ball sharpness (`√r` exponent unimprovable for generalized CDE)**:
       There exists a binary word `W` of length `N = B * r` and weight `r` (`2 * M^4 ≤ r ≤ 9 * M^4`,
       `b^r < a^N`) lying in `InHammingBall h N r` with `h ≤ 140 * B * M^2`
       (so `h = O_B(√r)`!), YET for EVERY `F ≥ 1` and EVERY `L ≥ 1` where generalized CDE's
       threshold `F * d * r * b ^ (deficitMinus W) < a ^ L` triggers, `cycComplexity W L = N`
       ALREADY holds! -/
theorem obstruction3_generalized_cde_sharpness_ab {a b d B M : Nat}
    (ha : 2 ≤ a) (hab : a < b) (hd : 1 ≤ d) (hB : 8 ≤ B) (hbB : b < a ^ B)
    (hM1 : 2 * bitLen B + 32 ≤ M) (hM2 : 4 * B ≤ M) :
    (∃ (W : List Bool) (N r k : Nat),
      W.length = N ∧ ones W = r ∧ b ^ r < a ^ N ∧
      2 * M ^ 3 ≤ r ∧ r ≤ 9 * M ^ 3 ∧
      k ≤ 4400 * B ^ 3 * M ^ 2 ∧
      InSwapNeighborhood k N r W ∧
      ∀ F L, 1 ≤ F → F * d * r * b ^ (deficitMinus W) < a ^ L → cycComplexity W L = N) ∧
    (∃ (W : List Bool) (N r h : Nat),
      W.length = N ∧ ones W = r ∧ b ^ r < a ^ N ∧
      2 * M ^ 4 ≤ r ∧ r ≤ 9 * M ^ 4 ∧
      h ≤ 140 * B * M ^ 2 ∧
      InHammingBall h N r W ∧
      ∀ F L, 1 ≤ F → F * d * r * b ^ (deficitMinus W) < a ^ L → cycComplexity W L = N) := by
  have hcde_immune : ∀ (S : Nat), 1 ≤ S →
      ∀ F L, 1 ≤ F → F * d * ones (Wext B S M) * b ^ (deficitMinus (Wext B S M)) < a ^ L →
        cycComplexity (Wext B S M) L = (Wext B S M).length := by
    intro S hS F L hF htrig
    have hparams := ext_params_ok B S M hB hS hM1
    have hdef := deficitMinus_Wext_ge_K B S M hB hS (by omega)
    have hlo := Wext_length_and_ones B S M hB
    have hrc := (rulerCodes_length_bounds S M hS (by omega)).1
    have hrc_pos : 1 ≤ (rulerCodes S M).length := by
      have : 1 ≤ 2 * S * M ^ 3 := Nat.mul_pos (Nat.mul_pos (by decide) hS) (Nat.pow_pos (by omega)); omega
    have hr1 : 1 ≤ ones (Wext B S M) := by rw [hlo.2]; omega
    have haL_lt : a ^ LcutExt B S M < a ^ L := by
      have h1 : a ^ LcutExt B S M ≤ b ^ (deficitMinus (Wext B S M)) :=
        Nat.le_trans (Nat.pow_le_pow_left (by omega : a ≤ b) _) (Nat.pow_le_pow_right (by omega : 1 ≤ b) (by omega))
      have hFdr : 1 ≤ F * d * ones (Wext B S M) := Nat.mul_pos (Nat.mul_pos hF hd) hr1
      have h2 : b ^ (deficitMinus (Wext B S M)) ≤ F * d * ones (Wext B S M) * b ^ (deficitMinus (Wext B S M)) :=
        Nat.le_mul_of_pos_left _ hFdr
      omega
    have hL_ge : LcutExt B S M ≤ L := by
      by_cases hle : LcutExt B S M ≤ L
      · exact hle
      · exfalso; have := Nat.pow_le_pow_right (by omega : 1 ≤ a) (by omega : L ≤ LcutExt B S M); omega
    exact cycComplexity_Wext_eq_length B S M L hB hS hM1 hL_ge
  have hM3 : M ^ 3 = M * M * M := by rw [Nat.pow_succ, Nat.pow_two]
  have hM2_eq : M ^ 2 = M * M := Nat.pow_two M
  have hB3 : B ^ 3 = B * B * B := by rw [Nat.pow_succ, Nat.pow_two]
  have h66B_le : 66 * B ≤ 3 * (M * M) := by
    have h1 : (4 * B) * 32 ≤ M * M := Nat.mul_le_mul hM2 (by omega)
    have h2 : (4 * B) * 32 = 128 * B := by ac_rfl
    omega
  constructor
  · -- Part 1: Swap ball (S = 1)
    let W := Wext B 1 M; let N := W.length; let r := ones W; let K := KExt B 1 M
    have hlo := Wext_length_and_ones B 1 M hB
    have hrc := rulerCodes_length_bounds 1 M (by decide) (by omega)
    have hparams := ext_params_ok B 1 M hB (by decide) hM1
    have hmet := Wext_metric_bounds B 1 M hB (by decide) (by omega)
    have hM3_pos : 1 ≤ M ^ 3 := Nat.pow_pos (by omega)
    have hr_lo : 2 * M ^ 3 ≤ r := by dsimp [r]; rw [hlo.2]; simp only [Nat.mul_one] at hrc; omega
    have hr_pos : 1 ≤ r := by omega
    have hr_hi : r ≤ 9 * M ^ 3 := by
      dsimp [r]; rw [hlo.2]; simp only [Nat.mul_one] at hrc
      have hK_le : K ≤ 22 * B * M := by simpa only [Nat.mul_one] using hparams.2.2.2.1
      have h3K : 3 * K ≤ 3 * M ^ 3 := by
        have h1 : 3 * (22 * B * M) = 66 * B * M := by ac_rfl
        have h3 : 66 * B * M ≤ 3 * (M * M) * M := Nat.mul_le_mul_right M h66B_le
        rw [hM3]; have : 3 * (M * M) * M = 3 * (M * M * M) := by ac_rfl
        omega
      omega
    have hbr_lt : b ^ r < a ^ N := by
      dsimp [N, r]; rw [hlo.1, ← hlo.2, Nat.mul_comm, Nat.pow_mul]
      exact pow_lt_pow_left_gen hbB hr_pos
    let k := 9 * B * K * K + 2 * M * M + 1
    have hk_le : k ≤ 4400 * B ^ 3 * M ^ 2 := by
      have hK_le : K ≤ 22 * B * M := by simpa only [Nat.mul_one] using hparams.2.2.2.1
      have hK2 : K * K ≤ (22 * B * M) * (22 * B * M) := Nat.mul_le_mul hK_le hK_le
      have h9 : 9 * B * K * K ≤ 4356 * B ^ 3 * M ^ 2 := by
        have h1 : 9 * B * (K * K) ≤ 9 * B * ((22 * B * M) * (22 * B * M)) := Nat.mul_le_mul_left (9 * B) hK2
        have h2 : 9 * B * ((22 * B * M) * (22 * B * M)) = 4356 * B ^ 3 * M ^ 2 := by rw [hB3, hM2_eq]; ac_rfl
        have h3 : 9 * B * K * K = 9 * B * (K * K) := by ac_rfl
        omega
      have h2M : 2 * M * M + 1 ≤ 44 * B ^ 3 * M ^ 2 := by
        have hB3_ge : 8 ≤ B ^ 3 := by rw [hB3]; exact Nat.le_trans (by decide : 8 ≤ 8 * 8 * 8) (Nat.mul_le_mul (Nat.mul_le_mul hB hB) hB)
        have hM2_pos : 1 ≤ M ^ 2 := by rw [hM2_eq]; exact Nat.mul_pos (by omega) (by omega)
        have h3_44 : 3 ≤ 44 * B ^ 3 := by omega
        have hmul := Nat.mul_le_mul_right (M ^ 2) h3_44
        have h2eq : 2 * M * M = 2 * M ^ 2 := by rw [hM2_eq]; ac_rfl
        omega
      have h4400 : 4356 * B ^ 3 * M ^ 2 + 44 * B ^ 3 * M ^ 2 = 4400 * B ^ 3 * M ^ 2 := by
        rw [← Nat.add_mul, ← Nat.add_mul]
      dsimp [k]; omega
    have hN_eq_rB : N = r * B := by dsimp [N, r]; rw [hlo.1, hlo.2]
    have hN_pos : 1 ≤ N := by rw [hN_eq_rB]; exact Nat.mul_pos hr_pos (by omega)
    have hr_lt_N : r < N := by rw [hN_eq_rB]; have := Nat.mul_le_mul_left r hB; omega
    have hnb : InSwapNeighborhood k N r W :=
      deltaCyc_le_imp_inSwapNeighborhood k N r W hN_pos hr_pos hr_lt_N rfl rfl hmet.2
    exact ⟨W, N, r, k, rfl, rfl, hbr_lt, hr_lo, hr_hi, hk_le, hnb, hcde_immune 1 (by decide)⟩
  · -- Part 2: Hamming ball (S = M)
    let W := Wext B M M; let N := W.length; let r := ones W; let K := KExt B M M
    have hlo := Wext_length_and_ones B M M hB
    have hrc := rulerCodes_length_bounds M M (by omega) (by omega)
    have hparams := ext_params_ok B M M hB (by omega) hM1
    have hmet := Wext_metric_bounds B M M hB (by omega) (by omega)
    have hM4 : M ^ 4 = M * M ^ 3 := by rw [Nat.pow_succ, Nat.mul_comm]
    have hM4_pos : 1 ≤ M ^ 4 := Nat.pow_pos (by omega)
    have hr_lo : 2 * M ^ 4 ≤ r := by
      dsimp [r]; rw [hlo.2]; rw [show 2 * M * M ^ 3 = 2 * M ^ 4 by rw [hM4]; ac_rfl] at hrc; omega
    have hr_pos : 1 ≤ r := by omega
    have hr_hi : r ≤ 9 * M ^ 4 := by
      dsimp [r]; rw [hlo.2]; rw [show 6 * M * M ^ 3 = 6 * M ^ 4 by rw [hM4]; ac_rfl] at hrc
      have hK_le : K ≤ 22 * B * M * M := hparams.2.2.2.1
      have h3K : 3 * K ≤ 3 * M ^ 4 := by
        have h3 : 66 * B * (M * M) ≤ 3 * (M * M) * (M * M) := Nat.mul_le_mul_right (M * M) h66B_le
        have h4 : 3 * (22 * B * M * M) = 66 * B * (M * M) := by ac_rfl
        have h5 : 3 * (M * M) * (M * M) = 3 * M ^ 4 := by rw [hM4, hM3]; ac_rfl
        omega
      omega
    have hbr_lt : b ^ r < a ^ N := by
      dsimp [N, r]; rw [hlo.1, ← hlo.2, Nat.mul_comm, Nat.pow_mul]
      exact pow_lt_pow_left_gen hbB hr_pos
    let h := 6 * K + 4 * M * M + 2
    have hh_le : h ≤ 140 * B * M ^ 2 := by
      have hK_le : K ≤ 22 * B * M * M := hparams.2.2.2.1
      have h132 : 6 * (22 * B * M * M) = 132 * B * M ^ 2 := by rw [hM2_eq]; ac_rfl
      have h8 : 4 * M * M + 2 ≤ 8 * B * M ^ 2 := by
        have hM2_pos : 1 ≤ M ^ 2 := by rw [hM2_eq]; exact Nat.mul_pos (by omega) (by omega)
        have h6_8B : 6 ≤ 8 * B := by omega
        have hmul := Nat.mul_le_mul_right (M ^ 2) h6_8B
        have h4eq : 4 * M * M = 4 * M ^ 2 := by rw [hM2_eq]; ac_rfl
        omega
      have h140 : 132 * B * M ^ 2 + 8 * B * M ^ 2 = 140 * B * M ^ 2 := by rw [← Nat.add_mul, ← Nat.add_mul]
      dsimp [h]; omega
    have hN_eq_rB : N = r * B := by dsimp [N, r]; rw [hlo.1, hlo.2]
    have hN_pos : 1 ≤ N := by rw [hN_eq_rB]; exact Nat.mul_pos hr_pos (by omega)
    have hnb : InHammingBall h N r W := ⟨rfl, rfl, 0, hN_pos, by rw [rotL_zero]; exact hmet.1⟩
    exact ⟨W, N, r, h, rfl, rfl, hbr_lt, hr_lo, hr_hi, hh_le, hnb, hcde_immune M (by omega)⟩

end GeneralizedObstruction3

end PxqCycles
