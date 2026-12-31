import CollatzResearch.Core
import CollatzResearch.Half1Reduction
import CollatzResearch.Stage19ChristoffelExtremal
import CollatzResearch.Stage19Half2Results
import CollatzResearch.Stage20Half2Results
import CollatzResearch.Stage21ComplexityDeficit
import CollatzResearch.Stage21HighEntropyFamilies
import CollatzResearch.Stage23GenericDensity
import CollatzResearch.Stage24SwapBallT5
import CollatzResearch.Stage24HammingBallAndSharpness
import CollatzResearch.Stage26FullEntropyFamilyC

/-!
# Stage 27: Sharp Full-Critical-Entropy `F_C^sharp`, Automatic Primitivity of `F_B^{tri}`,
  Formal Subexponential LMN Downgrades, Closed `2^(-Theta(N^(1/3)))` CDE Ceiling,
  and Steiner-Asymmetric Bilinear Counting (`Stage27SharpEntropyAndLMN.lean`)

Pure-`Init` Lean `v4.14.0` module (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom
axioms) establishing five upgrades over Stages 21–26 without modifying any existing module:
- Part I: Automatic primitivity of `F_B^{tri}` (`theorem_familyB_tri_all_nontrivial_exclusion`)
- Part II: Sharp full-critical-entropy `F_C^sharp` eliminating the `O(log N)` factor
- Part III: Formal subexponential two-logarithm downgrades (`Log23SubexpMeasure C`), including
  all-nontrivial `theorem_T6_subexp` and permanent breakdown of `F_A(Y_16)`
- Part IV: Pure-integer small-deviation upper bound & closed `2^(-Theta(N^(1/3)))` CDE ceiling
  (`nogo32_small_deviation_corridor_bound`, `nogo32_cde_cube_root_ceiling`)
- Part V: Steiner-asymmetric bilinear counting bound `D * |H_{N,r}| ≤ (D + 16 * 3^r) * 2^(4*((N-r)/5))`
  (`theorem_G1_asymmetric_master`, `rhin`, `subexp`, and `3n - 1` control)
-/

namespace CollatzResearch

-- ============================================================
-- Shared Elementary Helpers (Pure-Init Nat/Int/List)
-- ============================================================

private theorem nat_min_def_s27 (a b : Nat) : Nat.min a b = if a ≤ b then a else b := rfl

private theorem min_nat_def_s27 (a b : Nat) : min a b = if a ≤ b then a else b := rfl

private theorem nat_div_le_s27 {a b c : Nat} (h : a ≤ b) : a / c ≤ b / c := by
  by_cases hc : c = 0
  · subst hc; simp
  · exact (Nat.le_div_iff_mul_le (by omega)).mpr (Nat.le_trans (Nat.div_mul_le_self a c) h)

private theorem nat_pow_lt_pow_left_s27 {a b n : Nat} (hab : a < b) (hn : 1 ≤ n) : a ^ n < b ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h0 : n = 0
    · subst h0; simpa using hab
    · rw [Nat.pow_succ, Nat.pow_succ]
      exact Nat.mul_lt_mul_of_lt_of_lt (ih (by omega)) hab

private theorem natSqrt_le_iff_s27 {a n : Nat} : a ≤ natSqrt n ↔ a * a ≤ n := by
  constructor
  · intro h
    exact Nat.le_trans (Nat.mul_le_mul h h) (by simpa [Nat.pow_two] using (natSqrt_spec n).1)
  · intro h
    apply Classical.byContradiction
    intro hlt
    have hgt : natSqrt n + 1 ≤ a := by omega
    have hsq : (natSqrt n + 1) * (natSqrt n + 1) ≤ a * a := Nat.mul_le_mul hgt hgt
    have hsp := (natSqrt_spec n).2
    rw [Nat.pow_two] at hsp
    omega

private theorem growth_3r_2N_s27 (N r : Nat) (hr : 1 ≤ r) (h3lt2 : 3 ^ r < 2 ^ N) :
    3 * r < 2 * N ∧ r < N := by
  have hrN : r < N := by
    apply Classical.byContradiction
    intro hge
    have h1 : 2 ^ N ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ r < 3 ^ r := nat_pow_lt_pow_left_s27 (by decide : 2 < 3) hr
    omega
  have h32 : 3 * r < 2 * N := by
    apply Classical.byContradiction
    intro hge
    have h1 : 2 ^ (2 * N) ≤ 2 ^ (3 * r) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ (3 * r) < 3 ^ (2 * r) := by
      rw [Nat.pow_mul, Nat.pow_mul]
      exact nat_pow_lt_pow_left_s27 (by decide : 2 ^ 3 < 3 ^ 2) hr
    have h3 : 3 ^ (2 * r) < 2 ^ (2 * N) := by
      rw [Nat.mul_comm 2 r, Nat.pow_mul, Nat.mul_comm 2 N, Nat.pow_mul, Nat.pow_two, Nat.pow_two]
      exact Nat.mul_lt_mul_of_lt_of_lt h3lt2 h3lt2
    omega
  exact ⟨h32, hrN⟩

private theorem ones_append_s27 (u v : List Bool) : ones (u ++ v) = ones u + ones v := by
  induction u with
  | nil => simp [ones]
  | cons b bs ih => cases b <;> simp [ones, ih] <;> omega

private theorem ones_replicate_repeat_s27 (u : List Bool) :
    ∀ g : Nat, ones (repeatWord g u) = g * ones u := by
  intro g
  induction g with
  | zero => simp [repeatWord, ones]
  | succ g ih =>
    simp only [repeatWord, ones_append_s27, ih, Nat.succ_mul]
    omega

private theorem rotL_getElem_s27 (k : Nat) (v : List Bool) (hv : v.length ≠ 0) (j : Nat)
    (hj : j < (rotL k v).length) :
    (rotL k v)[j]'hj = v[(j + k) % v.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hv)) := by
  have hjv : j < v.length := by rw [rotL_length] at hj; exact hj
  have hkm : k % v.length < v.length := Nat.mod_lt k (Nat.pos_of_ne_zero hv)
  have hmod_add : (j + k) % v.length = (j + k % v.length) % v.length := by
    rw [Nat.add_mod j k v.length, Nat.mod_eq_of_lt hjv, Nat.add_mod j (k % v.length) v.length,
        Nat.mod_eq_of_lt hjv, Nat.mod_mod]
  unfold rotL
  simp only [hv, ↓reduceIte]
  dsimp only
  have hdl : (v.drop (k % v.length)).length = v.length - k % v.length := by simp
  by_cases hjlt : j < v.length - k % v.length
  · rw [List.getElem_append_left (by rw [hdl]; exact hjlt), List.getElem_drop]
    congr 1
    have hlt_mod : j + k % v.length < v.length := by omega
    rw [hmod_add, Nat.mod_eq_of_lt hlt_mod]
    omega
  · rw [List.getElem_append_right (by rw [hdl]; omega), List.getElem_take]
    congr 1
    rw [hdl]
    have hsp : j + k % v.length = (j - (v.length - k % v.length)) + 1 * v.length := by omega
    have hlt_mod : j - (v.length - k % v.length) < v.length := by omega
    rw [hmod_add, hsp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_mod]

private theorem rotL_add_s27 (w : List Bool) (a b : Nat) :
    rotL (a + b) w = rotL a (rotL b w) := by
  by_cases hw : w.length = 0
  · have : w = [] := List.eq_nil_of_length_eq_zero hw
    subst this; simp [rotL]
  · have hlb : (rotL b w).length = w.length := rotL_length b w
    apply List.ext_getElem
    · rw [rotL_length, rotL_length, hlb]
    · intro i hi1 hi2
      rw [rotL_getElem_s27 (a + b) w hw i hi1,
          rotL_getElem_s27 a (rotL b w) (by omega) i hi2,
          rotL_getElem_s27 b w hw ((i + a) % (rotL b w).length) (by rw [hlb]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero hw))]
      congr 1
      rw [hlb, Nat.add_mod ((i + a) % w.length) b w.length, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _),
          ← Nat.add_mod, Nat.add_assoc]

private theorem rotL_zero_s27 (w : List Bool) : rotL 0 w = w := by
  by_cases hw : w.length = 0
  · have : w = [] := List.eq_nil_of_length_eq_zero hw
    subst this; simp [rotL]
  · simp [rotL, hw]

private theorem rotL_len_s27 (w : List Bool) : rotL w.length w = w := by
  by_cases hw : w.length = 0
  · have : w = [] := List.eq_nil_of_length_eq_zero hw
    subst this; simp [rotL]
  · simp [rotL, hw]

private theorem rotL_mul_fix_s27 (w : List Bool) (p : Nat) (hfix : rotL p w = w) :
    ∀ k : Nat, rotL (k * p) w = w := by
  intro k
  induction k with
  | zero => simpa using rotL_zero_s27 w
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm, rotL_add_s27, ih, hfix]

private theorem rotL_mod_fix_s27 (w : List Bool) (a p : Nat)
    (ha : rotL a w = w) (hp : rotL p w = w) :
    rotL (a % p) w = w := by
  by_cases hp0 : p = 0
  · subst hp0; simpa using ha
  · have hdiv := Nat.div_add_mod a p
    have h1 : rotL (p * (a / p) + a % p) w = w := by rw [hdiv]; exact ha
    rw [Nat.add_comm, rotL_add_s27, Nat.mul_comm p (a / p), rotL_mul_fix_s27 w p hp (a / p)] at h1
    exact h1

private theorem periodic_take_eq_s27 (w : List Bool) (p : Nat)
    (hp : 1 ≤ p) (hpw : p ≤ w.length) (hfix : rotL p w = w) :
    ∀ j : Nat, j * p ≤ w.length → w.take (j * p) = repeatWord j (w.take p) := by
  intro j
  induction j with
  | zero => intro _; simp [repeatWord]
  | succ j ih =>
    intro hle
    have hj_add : (j + 1) * p = j * p + p := by rw [Nat.add_mul, Nat.one_mul]
    have hjp_le : j * p ≤ w.length := by omega
    have hw0 : w.length ≠ 0 := by omega
    have hrot_jp : rotL (j * p) w = w := rotL_mul_fix_s27 w p hfix j
    have hdrop_take : (w.drop (j * p)).take p = w.take p := by
      have h1 : (rotL (j * p) w).take p = w.take p := congrArg (List.take p) hrot_jp
      unfold rotL at h1
      simp only [hw0, ↓reduceIte] at h1
      have hmod : j * p % w.length = j * p := Nat.mod_eq_of_lt (by omega)
      rw [hmod, List.take_append_of_le_length (by rw [List.length_drop]; omega)] at h1
      exact h1
    have hsplit : w.take ((j + 1) * p) = w.take (j * p) ++ (w.drop (j * p)).take p := by
      apply List.ext_getElem
      · simp only [List.length_take, List.length_append, List.length_drop]; omega
      · intro i hi1 hi2
        have hlen1 : (w.take (j * p)).length = j * p := by simp; omega
        by_cases hij : i < j * p
        · rw [List.getElem_append_left (by omega), List.getElem_take, List.getElem_take]
        · rw [List.getElem_append_right (by omega), List.getElem_take, List.getElem_take,
              List.getElem_drop]
          congr 1; omega
    have hrep_succ : ∀ m : Nat, repeatWord (m + 1) (w.take p) = repeatWord m (w.take p) ++ w.take p := by
      intro m; induction m with
      | zero => simp [repeatWord]
      | succ m ihm =>
        change w.take p ++ repeatWord (m + 1) (w.take p) = (w.take p ++ repeatWord m (w.take p)) ++ w.take p
        rw [ihm, List.append_assoc]
    rw [hsplit, ih hjp_le, hdrop_take, hrep_succ j]

private theorem iterT_add_s27 (a b x : Nat) : iterT (a + b) x = iterT a (iterT b x) := by
  have hswap : ∀ m n y, iterT (m + n) y = iterT n (iterT m y) := by
    intro m
    induction m with
    | zero => intro n y; simp [iterT]
    | succ m ih =>
      intro n y
      rw [show m + 1 + n = (m + n) + 1 by omega]
      exact ih n (T y)
  rw [Nat.add_comm a b]
  exact hswap b a x

private theorem hammingDist_eq_zero_s27 : ∀ (u v : List Bool), u.length = v.length →
    hammingDist u v = 0 → u = v := by
  intro u
  induction u with
  | nil =>
    intro v hlen _; cases v with | nil => rfl | cons _ _ => simp at hlen
  | cons a us ih =>
    intro v hlen hdist
    cases v with
    | nil => simp at hlen
    | cons b bs =>
      unfold hammingDist at hdist
      have hab : a = b := by cases a <;> cases b <;> simp_all
      subst hab
      have htail : hammingDist us bs = 0 := by cases a <;> simp_all
      exact congrArg (a :: ·) (ih bs (by simp at hlen; exact hlen) htail)

-- ============================================================
-- Part I: Upgrade 2 — Automatic Primitivity of `F_B^{tri}`
-- ============================================================

private theorem list_sum_take_succ_s27 (l : List Nat) (k : Nat) (hk : k < l.length) :
    (l.take (k + 1)).sum = (l.take k).sum + l[k]'hk := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.take_succ_cons, List.sum_cons, List.getElem_cons_succ]
      rw [ih k (by simp at hk; exact hk), Nat.add_assoc]

private theorem triT_succ_s27 (N Q j : Nat) :
    triT N Q (j + 1) = triT N Q j + (N / (4 * Q) + if j < N % (4 * Q) then 1 else 0) := by
  dsimp [triT]
  have h1 : (j + 1) * (N / (4 * Q)) = j * (N / (4 * Q)) + N / (4 * Q) := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [h1, nat_min_def_s27, nat_min_def_s27]
  split <;> split <;> split <;> omega

private theorem triNs_take_sum_s27 (N Q k : Nat) (hk : k ≤ 4 * Q) :
    ((triNs N Q).take k).sum = triT N Q k := by
  induction k with
  | zero => simp [triT]
  | succ k ih =>
    have hk' : k < 4 * Q := by omega
    rw [list_sum_take_succ_s27 (triNs N Q) k (by simp [triNs]; exact hk'), ih (by omega), triT_succ_s27]
    simp [triNs]

private theorem triT_full_s27 (N Q : Nat) (hQ : 1 ≤ Q) : triT N Q (4 * Q) = N := by
  dsimp [triT]
  have hmod := Nat.mod_lt N (by omega : 0 < 4 * Q)
  have hdm := Nat.div_add_mod N (4 * Q)
  rw [nat_min_def_s27]
  split <;> omega

private theorem triR0_ge_s27 (N r Q j : Nat) (hN : 1 ≤ N) :
    (N / (4 * Q)) * r / N ≤ triR0 N r Q j := by
  dsimp [triR0, triR0Pref]
  rw [triT_succ_s27, Nat.add_mul]
  have hnj : N / (4 * Q) ≤ N / (4 * Q) + if j < N % (4 * Q) then 1 else 0 := by omega
  have hmul := Nat.mul_le_mul_right r hnj
  have hdiv : triT N Q j * r / N + (N / (4 * Q)) * r / N ≤
      (triT N Q j * r + (N / (4 * Q) + if j < N % (4 * Q) then 1 else 0) * r) / N := by
    apply (Nat.le_div_iff_mul_le hN).mpr
    rw [Nat.add_mul]
    have h1 := Nat.div_mul_le_self (triT N Q j * r) N
    have h2 := Nat.div_mul_le_self ((N / (4 * Q)) * r) N
    omega
  omega

private theorem triR0_le_s27 (N r Q j : Nat) (hN : 1 ≤ N) (hr : r ≤ N) :
    triR0 N r Q j + (N / (4 * Q)) * (N - r) / N ≤ N / (4 * Q) + if j < N % (4 * Q) then 1 else 0 := by
  let nj := N / (4 * Q) + if j < N % (4 * Q) then 1 else 0
  have hnj : N / (4 * Q) ≤ nj := by dsimp [nj]; omega
  dsimp [triR0, triR0Pref]
  rw [triT_succ_s27, Nat.add_mul]
  have hlt_mul : ((triT N Q j * r + nj * r) / N + nj * (N - r) / N) * N <
      (triT N Q j * r / N + nj + 1) * N := by
    rw [Nat.add_mul]
    have h1 := Nat.div_mul_le_self (triT N Q j * r + nj * r) N
    have h2 := Nat.div_mul_le_self (nj * (N - r)) N
    have h3 : nj * r + nj * (N - r) = nj * N := by rw [← Nat.mul_add, Nat.add_sub_of_le hr]
    have hdm := Nat.div_add_mod (triT N Q j * r) N
    have hmod := Nat.mod_lt (triT N Q j * r) hN
    have h4 : triT N Q j * r < (triT N Q j * r / N + 1) * N := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ N]; omega
    have h5 : (triT N Q j * r / N + 1) * N + nj * N = (triT N Q j * r / N + nj + 1) * N := by
      rw [← Nat.add_mul, Nat.add_assoc, Nat.add_comm 1 nj, ← Nat.add_assoc]
    omega
  have hle_plus : (triT N Q j * r + nj * r) / N + nj * (N - r) / N < triT N Q j * r / N + nj + 1 := by
    apply Classical.byContradiction; intro hge
    have := Nat.mul_le_mul_right N (by omega : triT N Q j * r / N + nj + 1 ≤ (triT N Q j * r + nj * r) / N + nj * (N - r) / N)
    omega
  have hdiv_nr : (N / (4 * Q)) * (N - r) / N ≤ nj * (N - r) / N :=
    nat_div_le_s27 (Nat.mul_le_mul_right (N - r) hnj)
  have hmono : triT N Q j * r / N ≤ (triT N Q j * r + nj * r) / N :=
    nat_div_le_s27 (Nat.le_add_right _ _)
  change (triT N Q j * r + nj * r) / N - triT N Q j * r / N + (N / (4 * Q)) * (N - r) / N ≤ nj
  omega

private theorem triRs_take_sum_ge_s27 (N r Q Dmax : Nat) (delta : List Nat)
    (hN : 1 ≤ N) (hQ : 1 ≤ Q) (hr : r ≤ N)
    (hdel : ∀ i < 2 * Q, delta[i]?.getD 0 ≤ Dmax)
    (hfeas1 : (1 + Dmax + 1) * N ≤ (N / (4 * Q)) * r)
    (hfeas2 : (1 + Dmax + 1) * N ≤ (N / (4 * Q)) * (N - r)) :
    (∀ j (hj : j < 4 * Q),
      1 ≤ (triRs N r Q 1 delta)[j]'(by simp [triRs]; exact hj) ∧
      (triRs N r Q 1 delta)[j]'(by simp [triRs]; exact hj) ≤
        (triNs N Q)[j]'(by simp [triNs]; exact hj) ∧
      triR0 N r Q j ≤ (triRs N r Q 1 delta)[j]'(by simp [triRs]; exact hj) + 1 + Dmax) ∧
    (∀ k ≤ 4 * Q,
      (((triRs N r Q 1 delta).take k).sum : Int) =
        (triR0Pref N r Q k : Int) +
          (if k ≤ 2 * Q then (k : Int) else ((4 * Q - k : Nat) : Int)) +
          (if k % 2 = 1 then ((delta[k / 2]?.getD 0 : Nat) : Int) else 0)) := by
  have hbd_r0 : ∀ j < 4 * Q, 1 + Dmax + 1 ≤ triR0 N r Q j ∧
      triR0 N r Q j + 1 + Dmax + 1 ≤ N / (4 * Q) + if j < N % (4 * Q) then 1 else 0 := by
    intro j _
    have h1 : 1 + Dmax + 1 ≤ (N / (4 * Q)) * r / N := (Nat.le_div_iff_mul_le hN).mpr hfeas1
    have h2 : 1 + Dmax + 1 ≤ (N / (4 * Q)) * (N - r) / N := (Nat.le_div_iff_mul_le hN).mpr hfeas2
    have hlo := triR0_ge_s27 N r Q j hN
    have hhi := triR0_le_s27 N r Q j hN hr
    omega
  have hget : ∀ j (hj : j < 4 * Q),
      (((triRs N r Q 1 delta)[j]'(by simp [triRs]; exact hj) : Nat) : Int) =
        (triR0 N r Q j : Int) +
          (if j / 2 < Q then (1 : Int) else -(1 : Int)) +
          (if j % 2 = 0 then ((delta[j / 2]?.getD 0 : Nat) : Int) else -((delta[j / 2]?.getD 0 : Nat) : Int)) := by
    intro j hj
    have hd := hdel (j / 2) (by omega)
    have hr0 := (hbd_r0 j hj).1
    simp only [triRs, List.getElem_map, List.getElem_range]
    split <;> omega
  constructor
  · intro j hj
    have hi := hget j hj
    have hd := hdel (j / 2) (by omega)
    have hr0 := hbd_r0 j hj
    simp only [triNs, List.getElem_map, List.getElem_range]
    omega
  · intro k hk
    induction k with
    | zero => simp [triR0Pref, triT]
    | succ k ih =>
      have hk' : k < 4 * Q := by omega
      rw [list_sum_take_succ_s27 (triRs N r Q 1 delta) k (by simp [triRs]; exact hk'),
          Int.natCast_add, ih (by omega), hget k hk']
      have hmono : triR0Pref N r Q k ≤ triR0Pref N r Q (k + 1) := by
        dsimp [triR0Pref]; rw [triT_succ_s27, Nat.add_mul]; exact nat_div_le_s27 (Nat.le_add_right _ _)
      have hr0_eq : (triR0Pref N r Q k : Int) + (triR0 N r Q k : Int) = (triR0Pref N r Q (k + 1) : Int) := by
        dsimp [triR0]; omega
      by_cases hk2 : k % 2 = 0
      · have hk1m : (k + 1) % 2 = 1 := by omega
        have hdiveq : (k + 1) / 2 = k / 2 := by omega
        simp only [hk2, ↓reduceIte, hk1m, hdiveq, Bool.false_eq_true]
        by_cases hkQ : k < 2 * Q
        · have h1 : k / 2 < Q := by omega
          have h2 : k ≤ 2 * Q := by omega
          have h3 : k + 1 ≤ 2 * Q := by omega
          simp only [h1, h2, h3, ↓reduceIte]; omega
        · by_cases heq : k = 2 * Q
          · have h1 : ¬(k / 2 < Q) := by omega
            have h2 : k ≤ 2 * Q := by omega
            have h3 : ¬(k + 1 ≤ 2 * Q) := by omega
            simp only [h1, h2, h3, ↓reduceIte]; omega
          · have h1 : ¬(k / 2 < Q) := by omega
            have h2 : ¬(k ≤ 2 * Q) := by omega
            have h3 : ¬(k + 1 ≤ 2 * Q) := by omega
            simp only [h1, h2, h3, ↓reduceIte]; omega
      · have hk1m : k % 2 = 1 := by omega
        have hk0f : ¬(k % 2 = 0) := by omega
        have hk1f : ¬((k + 1) % 2 = 1) := by omega
        simp only [hk1m, hk0f, hk1f, ↓reduceIte, Bool.false_eq_true]
        by_cases hkQ : k < 2 * Q
        · have h1 : k / 2 < Q := by omega
          have h2 : k ≤ 2 * Q := by omega
          have h3 : k + 1 ≤ 2 * Q := by omega
          simp only [h1, h2, h3, ↓reduceIte]; omega
        · have h1 : ¬(k / 2 < Q) := by omega
          have h2 : ¬(k ≤ 2 * Q) := by omega
          have h3 : ¬(k + 1 ≤ 2 * Q) := by omega
          simp only [h1, h2, h3, ↓reduceIte]; omega

private theorem buildFamilyBWord_seg_prefix_ones_s27 :
    ∀ (k : Nat) (ns rs : List Nat) (u : Nat)
      (hk : k < ns.length) (hlen : ns.length = rs.length),
      (∀ j (hj : j < ns.length), 1 ≤ ns[j]'hj ∧ rs[j]'(by omega) ≤ ns[j]'hj) →
      u ≤ ns[k]'hk →
      ones ((buildFamilyBWord ns rs).take ((ns.take k).sum + u)) =
        (rs.take k).sum + ones ((dStar (ns[k]'hk) (rs[k]'(by omega))).take u) := by
  intro k
  induction k with
  | zero =>
    intro ns rs u hk hlen hbd hu
    cases ns with
    | nil => simp at hk
    | cons n ns' =>
      cases rs with
      | nil => simp at hlen
      | cons r' rs' =>
        simp only [List.take_zero, List.sum_nil, Nat.zero_add, List.getElem_cons_zero] at hu ⊢
        unfold buildFamilyBWord
        simp only [List.zipWith_cons_cons, List.flatten_cons]
        rw [List.take_append_of_le_length (by rw [dStar_length]; exact hu)]
  | succ k ih =>
    intro ns rs u hk hlen hbd hu
    cases ns with
    | nil => simp at hk
    | cons n ns' =>
      cases rs with
      | nil => simp at hlen
      | cons r' rs' =>
        have hbd0 := hbd 0 (by simp)
        simp only [List.getElem_cons_zero] at hbd0
        have hbd' : ∀ j (hj : j < ns'.length), 1 ≤ ns'[j]'hj ∧ rs'[j]'(by simp at hlen; omega) ≤ ns'[j]'hj := by
          intro j hj; simpa using hbd (j + 1) (by simp; exact hj)
        have hdlen : (dStar n r').length = n := dStar_length n r'
        have hdones : ones (dStar n r') = r' := dStar_ones n r' hbd0.1 hbd0.2
        have hih := ih ns' rs' u (by simp at hk; exact hk) (by simp at hlen; exact hlen) hbd' (by simpa using hu)
        simp only [List.take_succ_cons, List.sum_cons, List.getElem_cons_succ]
        unfold buildFamilyBWord
        simp only [List.zipWith_cons_cons, List.flatten_cons]
        rw [List.take_append_eq_append_take, List.take_of_length_le (by omega), hdlen,
            show n + (ns'.take k).sum + u - n = (ns'.take k).sum + u by omega,
            ones_append_s27, hdones]
        change r' + ones ((buildFamilyBWord ns' rs').take ((ns'.take k).sum + u)) = _
        rw [hih]; omega

private theorem ones_dStar_take_ge_s27 (n r u : Nat) (hn : 1 ≤ n) (hr : r ≤ n) (hu : u ≤ n) :
    u * r ≤ n * ones ((dStar n r).take u) := by
  rw [dStar_ones_take n r u hn hr hu]
  have hdm := Nat.div_add_mod (u * r + n - 1) n
  have hmod := Nat.mod_lt (u * r + n - 1) (by omega : 0 < n)
  omega

/-- **Upgrade 2A (`triangleFamily_isPrimitiveWord`, Tier 1)**:
    Every word `W = triDeltaWord N r Q 1 delta` in `F_B^{tri}(N, r)` (`r ≥ 6,168`,
    `3^r < 2^N`, `N < 2*r`, `Q = ⌊√r/6⌋`, `Dmax = Q/4`) is automatically primitive. -/
theorem triangleFamily_isPrimitiveWord (N r : Nat) (delta : List Nat)
    (hr : 6168 ≤ r) (h3lt2 : 3 ^ r < 2 ^ N) (h2r : N < 2 * r)
    (hdel : ∀ i < 2 * (natSqrt r / 6), delta[i]?.getD 0 ≤ (natSqrt r / 6) / 4) :
    IsPrimitiveWord (triDeltaWord N r (natSqrt r / 6) 1 delta) := by
  let Q := natSqrt r / 6
  let Dmax := Q / 4
  let W := triDeltaWord N r Q 1 delta
  have hgr := growth_3r_2N_s27 N r (by omega) h3lt2
  have hs78 : 78 ≤ natSqrt r := natSqrt_le_iff_s27.mpr (by omega)
  have hQ13 : 13 ≤ Q := by dsimp [Q]; omega
  have h36QQ : 36 * Q * Q ≤ r := by
    have hsq := (natSqrt_spec r).1
    have h1 : 6 * Q ≤ natSqrt r := by dsimp [Q]; omega
    have h2 := Nat.mul_le_mul h1 h1
    rw [Nat.pow_two] at hsq
    have hmul : (6 * Q) * (6 * Q) = 36 * Q * Q := by
      rw [show (36 : Nat) = 6 * 6 by rfl]; ac_rfl
    omega
  have hn0_ge : 8 ≤ N / (4 * Q) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 4 * Q)).mpr
    have h3 : 32 * Q ≤ 36 * Q * Q := by
      have := Nat.mul_le_mul_left Q (by omega : 32 ≤ 36 * Q)
      have e1 : Q * 32 = 32 * Q := Nat.mul_comm _ _
      have e2 : Q * (36 * Q) = 36 * Q * Q := by rw [← Nat.mul_assoc, Nat.mul_comm Q 36]
      omega
    omega
  have hN_tight : 8 * N ≤ 9 * (4 * Q * (N / (4 * Q))) := by
    have hdm := Nat.div_add_mod N (4 * Q)
    have hmod := Nat.mod_lt N (by omega : 0 < 4 * Q)
    have h1 : 4 * Q * 8 ≤ 4 * Q * (N / (4 * Q)) := Nat.mul_le_mul_left (4 * Q) hn0_ge
    omega
  have hfeas1 : (1 + Dmax + 1) * N ≤ (N / (4 * Q)) * r := by
    have hlin : 36 * (2 + Dmax) ≤ 288 * Q := by dsimp [Dmax]; omega
    have hcoef : 9 * (1 + Dmax + 1) * (4 * Q) ≤ 8 * (36 * Q * Q) := by
      have h1 := Nat.mul_le_mul_right Q hlin
      have e1 : 9 * (1 + Dmax + 1) * (4 * Q) = 36 * (2 + Dmax) * Q := by
        rw [show 1 + Dmax + 1 = 2 + Dmax by omega, show (36 : Nat) = 9 * 4 by rfl]; ac_rfl
      have e2 : 8 * (36 * Q * Q) = 288 * Q * Q := by
        rw [show (288 : Nat) = 8 * 36 by rfl]; ac_rfl
      omega
    have hmul8 : 8 * ((1 + Dmax + 1) * N) ≤ 8 * ((N / (4 * Q)) * r) := by
      calc 8 * ((1 + Dmax + 1) * N)
          = (1 + Dmax + 1) * (8 * N) := by ac_rfl
        _ ≤ (1 + Dmax + 1) * (9 * (4 * Q * (N / (4 * Q)))) := Nat.mul_le_mul_left _ hN_tight
        _ = (N / (4 * Q)) * (9 * (1 + Dmax + 1) * (4 * Q)) := by ac_rfl
        _ ≤ (N / (4 * Q)) * (8 * (36 * Q * Q)) := Nat.mul_le_mul_left _ hcoef
        _ ≤ (N / (4 * Q)) * (8 * r) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 8 h36QQ)
        _ = 8 * ((N / (4 * Q)) * r) := by ac_rfl
    omega
  have hfeas2 : (1 + Dmax + 1) * N ≤ (N / (4 * Q)) * (N - r) := by
    have hlin : 36 * (2 + Dmax) ≤ 144 * Q := by dsimp [Dmax]; omega
    have hcoef : 9 * (1 + Dmax + 1) * (4 * Q) ≤ 4 * (36 * Q * Q) := by
      have h1 := Nat.mul_le_mul_right Q hlin
      have e1 : 9 * (1 + Dmax + 1) * (4 * Q) = 36 * (2 + Dmax) * Q := by
        rw [show 1 + Dmax + 1 = 2 + Dmax by omega, show (36 : Nat) = 9 * 4 by rfl]; ac_rfl
      have e2 : 4 * (36 * Q * Q) = 144 * Q * Q := by
        rw [show (144 : Nat) = 4 * 36 by rfl]; ac_rfl
      omega
    have hmul8 : 8 * ((1 + Dmax + 1) * N) ≤ 8 * ((N / (4 * Q)) * (N - r)) := by
      calc 8 * ((1 + Dmax + 1) * N)
          = (1 + Dmax + 1) * (8 * N) := by ac_rfl
        _ ≤ (1 + Dmax + 1) * (9 * (4 * Q * (N / (4 * Q)))) := Nat.mul_le_mul_left _ hN_tight
        _ = (N / (4 * Q)) * (9 * (1 + Dmax + 1) * (4 * Q)) := by ac_rfl
        _ ≤ (N / (4 * Q)) * (4 * (36 * Q * Q)) := Nat.mul_le_mul_left _ hcoef
        _ ≤ (N / (4 * Q)) * (4 * r) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 h36QQ)
        _ ≤ (N / (4 * Q)) * (8 * (N - r)) := Nat.mul_le_mul_left _ (by omega)
        _ = 8 * ((N / (4 * Q)) * (N - r)) := by ac_rfl
    omega
  have htri := triRs_take_sum_ge_s27 N r Q Dmax delta (by omega) (by omega) (by omega) hdel hfeas1 hfeas2
  have hW_len_ones : W.length = N ∧ ones W = r := by
    have hthm := (theorem_familyB_tri_exclusion N r hr h3lt2).1.1 delta hdel
    exact ⟨hthm.2.1, hthm.2.2.1⟩
  have hmid_pos : ∀ t, triT N Q Q ≤ t → t ≤ triT N Q (3 * Q) → t * r < N * ones (W.take t) := by
    intro t ht_lo ht_hi
    have hex_k : ∃ k, Q ≤ k ∧ k < 3 * Q ∧ triT N Q k ≤ t ∧ t ≤ triT N Q (k + 1) := by
      suffices hrec : ∀ m, Q ≤ m → m ≤ 3 * Q → triT N Q Q ≤ t → t ≤ triT N Q m →
          (t = triT N Q Q ∧ Q < 3 * Q) ∨ ∃ k, Q ≤ k ∧ k < m ∧ triT N Q k ≤ t ∧ t ≤ triT N Q (k + 1) by
        rcases hrec (3 * Q) (by omega) (Nat.le_refl _) ht_lo ht_hi with ⟨rfl, _⟩ | hex
        · exact ⟨Q, Nat.le_refl _, by omega, Nat.le_refl _, by rw [triT_succ_s27]; omega⟩
        · exact hex
      intro m
      induction m with
      | zero => intro hQm; omega
      | succ m ih =>
        intro hQm hm3 hlo hhi
        by_cases hmQ : m < Q
        · have : m + 1 = Q := by omega
          rw [this] at hhi
          exact Or.inl ⟨by omega, by omega⟩
        · by_cases hle : t ≤ triT N Q m
          · rcases ih (by omega) (by omega) hlo hle with h1 | ⟨k, hk1, hk2, hk3, hk4⟩
            · exact Or.inl h1
            · exact Or.inr ⟨k, hk1, by omega, hk3, hk4⟩
          · exact Or.inr ⟨m, by omega, by omega, by omega, hhi⟩
    obtain ⟨k, hkQ, hk3Q, htk_lo, htk_hi⟩ := hex_k
    let u := t - triT N Q k
    have hk4 : k < 4 * Q := by omega
    have hns_k : (triNs N Q)[k]'(by simp [triNs]; exact hk4) =
        N / (4 * Q) + if k < N % (4 * Q) then 1 else 0 := by simp [triNs]
    have hu_le : u ≤ (triNs N Q)[k]'(by simp [triNs]; exact hk4) := by
      rw [hns_k]; have := triT_succ_s27 N Q k; dsimp [u]; omega
    have hbd_all : ∀ j (hj : j < (triNs N Q).length),
        1 ≤ (triNs N Q)[j]'hj ∧ (triRs N r Q 1 delta)[j]'(by simp [triNs, triRs] at hj ⊢; exact hj) ≤ (triNs N Q)[j]'hj := by
      intro j hj
      have hj4 : j < 4 * Q := by simp [triNs] at hj; exact hj
      exact ⟨by simp [triNs]; omega, (htri.1 j hj4).2.1⟩
    have hones_t : ones (W.take t) =
        ((triRs N r Q 1 delta).take k).sum +
        ones ((dStar ((triNs N Q)[k]'(by simp [triNs]; exact hk4))
                     ((triRs N r Q 1 delta)[k]'(by simp [triRs]; exact hk4))).take u) := by
      have ht_eq : t = ((triNs N Q).take k).sum + u := by
        rw [triNs_take_sum_s27 N Q k (by omega)]; dsimp [u]; omega
      conv => lhs; rw [ht_eq]
      exact buildFamilyBWord_seg_prefix_ones_s27 k (triNs N Q) (triRs N r Q 1 delta) u
        (by simp [triNs]; exact hk4) (by simp [triNs, triRs]) hbd_all hu_le
    have hpref_ge : triR0Pref N r Q k + Q ≤ ((triRs N r Q 1 delta).take k).sum := by
      have hk_sum := htri.2 k (by omega)
      have hstep_ge : (Q : Int) ≤ if k ≤ 2 * Q then (k : Int) else ((4 * Q - k : Nat) : Int) := by
        split <;> omega
      have hdel_nn : (0 : Int) ≤ if k % 2 = 1 then ((delta[k / 2]?.getD 0 : Nat) : Int) else 0 := by
        split <;> omega
      omega
    have hN_pref : triT N Q k * r + (Q - 1) * N < N * ((triRs N r Q 1 delta).take k).sum + 1 := by
      have hdm := Nat.div_add_mod (triT N Q k * r) N
      have hmod := Nat.mod_lt (triT N Q k * r) (by omega : 0 < N)
      have hmul := Nat.mul_le_mul_left N hpref_ge
      rw [Nat.mul_add] at hmul
      dsimp [triR0Pref] at hmul
      have hQmul : (Q - 1) * N + N = N * Q := by
        rw [Nat.mul_comm N Q]
        conv => rhs; rw [show Q = (Q - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
      omega
    let nk := (triNs N Q)[k]'(by simp [triNs]; exact hk4)
    let rk := (triRs N r Q 1 delta)[k]'(by simp [triRs]; exact hk4)
    have hnk_pos : 1 ≤ nk := by dsimp [nk]; rw [hns_k]; omega
    have hrk_le : rk ≤ nk := (htri.1 k hk4).2.1
    have hd_ge := ones_dStar_take_ge_s27 nk rk u hnk_pos hrk_le hu_le
    have hr0_ge := triR0_ge_s27 N r Q k (by omega)
    have hrk_ge : (N / (4 * Q)) * r / N ≤ rk + 1 + Dmax := Nat.le_trans hr0_ge (htri.1 k hk4).2.2
    have hNrk : nk * r ≤ N * rk + (3 + Dmax) * N := by
      have hdm := Nat.div_add_mod ((N / (4 * Q)) * r) N
      have hmod := Nat.mod_lt ((N / (4 * Q)) * r) (by omega : 0 < N)
      have hmul := Nat.mul_le_mul_left N hrk_ge
      have hnk_le : nk ≤ N / (4 * Q) + 1 := by dsimp [nk]; rw [hns_k]; split <;> omega
      have hnkr : nk * r ≤ (N / (4 * Q)) * r + r := by
        have := Nat.mul_le_mul_right r hnk_le
        rwa [Nat.add_mul, Nat.one_mul] at this
      have h3D : N * (1 + Dmax) + N + r ≤ (3 + Dmax) * N := by
        have hr_lt_N : r < N := (growth_3r_2N_s27 N r (by omega) h3lt2).2
        rw [Nat.mul_comm N (1 + Dmax), Nat.add_mul 1 Dmax N, Nat.add_mul 3 Dmax N, Nat.one_mul]; omega
      have hm1 : N * (rk + 1 + Dmax) = N * rk + N * (1 + Dmax) := by
        rw [show rk + 1 + Dmax = rk + (1 + Dmax) by omega, Nat.mul_add]
      rw [hm1] at hmul
      omega
    have hNu : u * r ≤ N * ones ((dStar nk rk).take u) + (3 + Dmax) * N := by
      have h1 : nk * (u * r) = u * (nk * r) := by ac_rfl
      have h2 : u * (nk * r) ≤ u * (N * rk + (3 + Dmax) * N) := Nat.mul_le_mul_left u hNrk
      have h3 : u * (N * rk) = N * (u * rk) := by ac_rfl
      have h4 : N * (u * rk) ≤ N * (nk * ones ((dStar nk rk).take u)) := Nat.mul_le_mul_left N hd_ge
      have h5 : u * ((3 + Dmax) * N) ≤ nk * ((3 + Dmax) * N) := Nat.mul_le_mul_right _ hu_le
      have htot : nk * (u * r) ≤ nk * (N * ones ((dStar nk rk).take u) + (3 + Dmax) * N) := by
        rw [Nat.mul_add, h1]
        have h2' : u * (nk * r) ≤ u * (N * rk) + u * ((3 + Dmax) * N) := by rwa [Nat.mul_add] at h2
        have heq : N * (nk * ones ((dStar nk rk).take u)) = nk * (N * ones ((dStar nk rk).take u)) := by ac_rfl
        omega
      exact Nat.le_of_mul_le_mul_left htot hnk_pos
    have hQ_dom : (3 + Dmax) * N + N ≤ (Q - 1) * N := by
      have hle : 4 + Dmax ≤ Q - 1 := by dsimp [Dmax]; omega
      have h := Nat.mul_le_mul_right N hle
      have h1 : (3 + Dmax) * N + N = (4 + Dmax) * N := by
        conv => rhs; rw [show 4 + Dmax = (3 + Dmax) + 1 by omega, Nat.add_mul, Nat.one_mul]
      omega
    have ht_split : t * r = triT N Q k * r + u * r := by
      rw [← Nat.add_mul]; congr 1; dsimp [u]; omega
    dsimp only [nk, rk] at hNu
    rw [hones_t, Nat.mul_add, ht_split]
    omega
  intro p hp1 hpN hrot_p
  have hex_min : ∃ p0, 1 ≤ p0 ∧ p0 < N ∧ rotL p0 W = W ∧ ∀ q, 1 ≤ q → q < p0 → rotL q W ≠ W := by
    suffices h : ∀ b, (∃ p', 1 ≤ p' ∧ p' < N ∧ p' ≤ b ∧ rotL p' W = W) →
        ∃ p0, 1 ≤ p0 ∧ p0 < N ∧ rotL p0 W = W ∧ ∀ q, 1 ≤ q → q < p0 → rotL q W ≠ W by
      exact h p ⟨p, hp1, by rw [hW_len_ones.1] at hpN; exact hpN, Nat.le_refl _, hrot_p⟩
    intro b
    induction b with
    | zero => rintro ⟨p', hp', _, hle, _⟩; omega
    | succ b ih =>
      rintro ⟨p', hp1', hpN', hleb, hrot'⟩
      by_cases hex_sm : ∃ q, 1 ≤ q ∧ q < N ∧ q ≤ b ∧ rotL q W = W
      · exact ih hex_sm
      · refine ⟨p', hp1', hpN', hrot', fun q hq1 hqlt hqrot => ?_⟩
        exact hex_sm ⟨q, hq1, by omega, by omega, hqrot⟩
  obtain ⟨p0, hp0_1, hp0_N, hrot0, hmin0⟩ := hex_min
  have hmod0 : N % p0 = 0 := by
    have hrot_mod : rotL (N % p0) W = W :=
      rotL_mod_fix_s27 W N p0 (by rw [← hW_len_ones.1]; exact rotL_len_s27 W) hrot0
    by_cases hm : N % p0 = 0
    · exact hm
    · exact absurd hrot_mod (hmin0 (N % p0) (by omega) (Nat.mod_lt N (by omega)))
  let g := N / p0
  have hgp : g * p0 = N := by
    have := Nat.div_add_mod N p0
    rw [hmod0, Nat.add_zero, Nat.mul_comm] at this
    exact this
  have hg2 : 2 ≤ g := by
    have h1 : 1 * p0 < g * p0 := by rw [Nat.one_mul, hgp]; exact hp0_N
    have h2 : 1 < g := Nat.lt_of_mul_lt_mul_right h1
    omega
  have hzero_exc : ∀ j, j * p0 ≤ N → N * ones (W.take (j * p0)) = (j * p0) * r := by
    intro j hj
    have hW_rep : W = repeatWord g (W.take p0) := by
      have h1 := periodic_take_eq_s27 W p0 hp0_1 (by rw [hW_len_ones.1]; omega) hrot0 g (by rw [hW_len_ones.1]; omega)
      have htkW : W.take N = W := by rw [← hW_len_ones.1]; exact List.take_length W
      rw [hgp, htkW] at h1
      exact h1
    have hr_eq : r = g * ones (W.take p0) := by
      calc r = ones W := hW_len_ones.2.symm
        _ = ones (repeatWord g (W.take p0)) := congrArg ones hW_rep
        _ = g * ones (W.take p0) := ones_replicate_repeat_s27 (W.take p0) g
    have htk := periodic_take_eq_s27 W p0 hp0_1 (by rw [hW_len_ones.1]; omega) hrot0 j (by rw [hW_len_ones.1]; exact hj)
    rw [htk, ones_replicate_repeat_s27, ← hgp, hr_eq]
    ac_rfl
  let A := Q * (N / (4 * Q))
  have hdm : 4 * A + N % (4 * Q) = N := by
    have h1 := Nat.div_add_mod N (4 * Q)
    have h2 : 4 * Q * (N / (4 * Q)) = 4 * A := by dsimp [A]; ac_rfl
    omega
  have hmod := Nat.mod_lt N (by omega : 0 < 4 * Q)
  have hQn0 : 8 * Q ≤ A := by
    have := Nat.mul_le_mul_left Q hn0_ge
    dsimp [A]; rw [Nat.mul_comm 8 Q]; exact this
  have hT_Q_le : triT N Q Q ≤ A + Q := by
    dsimp [triT, A]; rw [nat_min_def_s27]; split <;> omega
  have hT_Q_ge : A ≤ triT N Q Q := by
    dsimp [triT, A]; omega
  have hT_3Q_ge : 3 * A ≤ triT N Q (3 * Q) := by
    dsimp [triT, A]; rw [Nat.mul_assoc 3 Q]; omega
  have hT_3Q_le : triT N Q (3 * Q) ≤ 3 * A + N % (4 * Q) := by
    dsimp [triT, A]; rw [Nat.mul_assoc 3 Q, nat_min_def_s27]; split <;> omega
  have hT_diff : 2 * A ≤ triT N Q (3 * Q) - triT N Q Q := by
    dsimp [triT, A]; rw [Nat.mul_assoc 3 Q, nat_min_def_s27, nat_min_def_s27]; split <;> split <;> omega
  have hex_j : ∃ j, triT N Q Q ≤ j * p0 ∧ j * p0 ≤ triT N Q (3 * Q) := by
    by_cases hg_eq2 : g = 2
    · refine ⟨1, ?_, ?_⟩
      · rw [Nat.one_mul]
        have h2p : 2 * p0 = N := by rw [← hg_eq2]; exact hgp
        omega
      · rw [Nat.one_mul]
        have h2p : 2 * p0 = N := by rw [← hg_eq2]; exact hgp
        omega
    · have hg3 : 3 ≤ g := by omega
      have h3p : 3 * p0 ≤ N := by
        rw [← hgp]; exact Nat.mul_le_mul_right p0 hg3
      have hwidth : p0 ≤ triT N Q (3 * Q) - triT N Q Q := by omega
      let j := (triT N Q Q + p0 - 1) / p0
      have hdmj := Nat.div_add_mod (triT N Q Q + p0 - 1) p0
      have hmodj := Nat.mod_lt (triT N Q Q + p0 - 1) (by omega : 0 < p0)
      refine ⟨j, ?_, ?_⟩
      · dsimp [j]; rw [Nat.mul_comm]; omega
      · dsimp [j]; rw [Nat.mul_comm]; omega
  obtain ⟨j, hj_lo, hj_hi⟩ := hex_j
  have hjN : j * p0 ≤ N := by omega
  have hpos := hmid_pos (j * p0) hj_lo hj_hi
  have heq := hzero_exc j hjN
  omega

/-- **Upgrade 2B (`theorem_familyB_tri_all_nontrivial_exclusion`, Tier 1 & Tier 2)**:
    Because every word `triDeltaWord N r Q 1 delta` in `F_B^{tri}` is automatically primitive
    (`triangleFamily_isPrimitiveWord`), NO nontrivial positive-integer `T`-cycle (primitive OR
    non-primitive!) has parity word in `F_B^{tri}(N, r)`:
    1) **Tier 1 (Unconditional)**: for `r ≥ 6,168` and `2 * r ≤ N ∨ r < 623,217,985 ∨ 2 * 3^r ≤ 2^N`;
    2) **Tier 2 (Global under `Log23IrrationalityMeasure 14 458`)**: for all `r ≥ 6,168` and `r < N`. -/
theorem theorem_familyB_tri_all_nontrivial_exclusion (N r x0 : Nat) (delta : List Nat)
    (hr : 6168 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hdel : ∀ i < 2 * (natSqrt r / 6), delta[i]?.getD 0 ≤ (natSqrt r / 6) / 4)
    (hW : parityWord N x0 = triDeltaWord N r (natSqrt r / 6) 1 delta) :
    ((2 * r ≤ N ∨ r < 623217985 ∨ 2 * 3 ^ r ≤ 2 ^ N) → False) ∧
    (Log23IrrationalityMeasure 14 458 → False) := by
  have h3lt2 : 3 ^ r < 2 ^ N := hodd ▸ cycle_growth_bound hcyc (by omega)
  have hprim_of_lt : N < 2 * r → ∀ i j, i < j → j < N → iterT i x0 ≠ iterT j x0 := by
    intro hlt2
    have hpw_prim : IsPrimitiveWord (parityWord N x0) := by
      rw [hW]; exact triangleFamily_isPrimitiveWord N r delta hr h3lt2 hlt2 hdel
    intro i j hij hjN heq
    have hd_pos : 1 ≤ j - i := by omega
    have hd_lt : j - i < N := by omega
    have hper : iterT (j - i) x0 = x0 := by
      have h1 : iterT (j - i) (iterT i x0) = iterT j x0 := by
        rw [← iterT_add_s27, show j - i + i = j by omega]
      have h2 : iterT (N - i) (iterT i x0) = x0 := by
        rw [← iterT_add_s27, show N - i + i = N by omega, hcyc]
      have h3 : iterT (N - i) (iterT (j - i) (iterT i x0)) = iterT (N - i) (iterT i x0) := by
        rw [h1, heq]
      rw [← iterT_add_s27, Nat.add_comm (N - i) (j - i), iterT_add_s27, h2] at h3
      exact h3
    have hrot_eq : rotL (j - i) (parityWord N x0) = parityWord N x0 := by
      have hlen : (parityWord N x0).length = N := parityWord_length N x0
      have hN0 : (parityWord N x0).length ≠ 0 := by omega
      apply List.ext_getElem
      · rw [rotL_length]
      · intro k hk1 hk2
        have hkN : k < N := by rw [hlen] at hk2; exact hk2
        rw [rotL_getElem_s27 (j - i) (parityWord N x0) hN0 k hk1]
        have hidx : (k + (j - i)) % (parityWord N x0).length = (k + (j - i)) % N := by rw [hlen]
        have hget_pw : ∀ (K m : Nat) (hm : m < (parityWord K x0).length),
            (parityWord K x0)[m]'hm = decide (parity m x0 = 1) := by
          intro K
          induction K with
          | zero => intro m hm; simp [parityWord] at hm
          | succ K ih =>
            intro m hm
            have hKlen : (parityWord K x0).length = K := parityWord_length K x0
            simp only [parityWord]
            by_cases hlt : m < K
            · rw [List.getElem_append_left (by omega)]
              exact ih m (by omega)
            · have heq : m = K := by rw [parityWord_length] at hm; omega
              subst heq
              rw [List.getElem_append_right (by omega)]
              simp [hKlen]
        rw [hget_pw N _ _, hget_pw N _ _, hidx]
        unfold parity
        have hit_mod : ∀ m : Nat, iterT (m % N) x0 = iterT m x0 := by
          intro m
          have hdiv := Nat.div_add_mod m N
          have hmul : ∀ q : Nat, iterT (q * N) x0 = x0 := by
            intro q; induction q with
            | zero => simp [iterT]
            | succ q ih => rw [Nat.succ_mul, Nat.add_comm, iterT_add_s27, ih, hcyc]
          conv => rhs; rw [← hdiv, Nat.mul_comm N (m / N), Nat.add_comm, iterT_add_s27, hmul]
        rw [hit_mod, iterT_add_s27, hper]
    exact hpw_prim (j - i) hd_pos (by rw [parityWord_length]; exact hd_lt) hrot_eq
  have hFB : InFamilyB N r (4 * (natSqrt r / 6)) (2 * (natSqrt r / 6) + (natSqrt r / 6) / 4 + 1) (parityWord N x0) := by
    rw [hW]; exact ((theorem_familyB_tri_exclusion N r hr h3lt2).1.1 delta hdel).1
  constructor
  · intro hprem
    rcases hprem with h2r | hr_lt | h23
    · exact cycle_ge_2r_exclusion N r x0 (by omega) hrN h2r hcyc hodd hmin
    · by_cases h2r : 2 * r ≤ N
      · exact cycle_ge_2r_exclusion N r x0 (by omega) hrN h2r hcyc hodd hmin
      · exact (theorem_familyB_tri_exclusion N r hr h3lt2).2.1 (Or.inr hr_lt) x0 hcyc hodd
          (hprim_of_lt (by omega)) hFB
    · by_cases h2r : 2 * r ≤ N
      · exact cycle_ge_2r_exclusion N r x0 (by omega) hrN h2r hcyc hodd hmin
      · exact (theorem_familyB_tri_exclusion N r hr h3lt2).2.1 (Or.inl h23) x0 hcyc hodd
          (hprim_of_lt (by omega)) hFB
  · intro hlog
    by_cases h2r : 2 * r ≤ N
    · exact cycle_ge_2r_exclusion N r x0 (by omega) hrN h2r hcyc hodd hmin
    · by_cases hr_lt : r < 623217985
      · exact (theorem_familyB_tri_exclusion N r hr h3lt2).2.1 (Or.inr hr_lt) x0 hcyc hodd
          (hprim_of_lt (by omega)) hFB
      · exact (theorem_familyB_tri_exclusion N r hr h3lt2).2.2 hlog (by omega) x0 hcyc hodd
          (hprim_of_lt (by omega)) hFB

-- ============================================================
-- Part II: Upgrade 1 — Sharp Full-Critical-Entropy `InFamilyCSharp`
--   Eliminating the `O(log N)` factor (`binCoeff N r ≤ |F_C^sharp| * 2^(28 * natCbrt N)`)
-- ============================================================

private theorem nat_sum_append_s27 (a b : List Nat) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

private theorem int_sum_append_s27 (a b : List Int) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih, Int.add_assoc]

private theorem list_sum_map_add_int_s27 {α : Type} (l : List α) (f g : α → Int) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

private theorem list_sum_map_mul_left_int_s27 {α : Type} (c : Int) (l : List α) (f : α → Int) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, Int.mul_add]

private theorem list_sum_map_le_int_s27 {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    omega

private theorem list_sum_map_nonneg_int_s27 {α : Type} (l : List α) (f : α → Int)
    (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    omega

private theorem list_sum_map_add_nat_s27 {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

private theorem list_sum_map_mul_left_nat_s27 {α : Type} (c : Nat) (l : List α) (f : α → Nat) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add]

private theorem list_sum_map_le_nat_s27 {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    omega

private theorem list_sum_map_const_nat_s27 {α : Type} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ xs ih => simp [ih, Nat.succ_mul]; omega

private theorem take_append_of_le_s27 {α : Type} (a b : List α) {n : Nat} (h : n ≤ a.length) :
    (a ++ b).take n = a.take n := by
  rw [List.take_append_eq_append_take, show n - a.length = 0 by omega, List.take_zero, List.append_nil]

private theorem take_append_of_ge_s27 {α : Type} (a b : List α) {n : Nat} (h : a.length ≤ n) :
    (a ++ b).take n = a ++ b.take (n - a.length) := by
  rw [List.take_append_eq_append_take, List.take_of_length_le h]

private theorem drop_append_of_le_s27 {α : Type} (a b : List α) {n : Nat} (h : n ≤ a.length) :
    (a ++ b).drop n = a.drop n ++ b := by
  rw [List.drop_append_eq_append_drop, show n - a.length = 0 by omega, List.drop_zero]

private theorem drop_append_of_ge_s27 {α : Type} (a b : List α) {n : Nat} (h : a.length ≤ n) :
    (a ++ b).drop n = b.drop (n - a.length) := by
  rw [List.drop_append_eq_append_drop, List.drop_eq_nil_of_le h, List.nil_append]

private theorem ones_take_add_drop_s27 (W : List Bool) (m : Nat) :
    ones (W.take m) + ones (W.drop m) = ones W := by
  rw [← ones_append_s27, List.take_append_drop]

private theorem natSqrt_div_cbrt_le_s27 (N : Nat) (hK : 1 ≤ natCbrt N) :
    natSqrt (N / natCbrt N) ≤ natCbrt N + 1 := by
  let K := natCbrt N
  have hlt : N < (K + 1) ^ 3 := (natCbrt_spec N).2
  have hcub : (K + 1) ^ 3 ≤ K * (K + 2) ^ 2 := by
    have e1 : (K + 1) ^ 3 = K * K * K + 3 * (K * K) + 3 * K + 1 := by
      rw [Nat.pow_succ, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.add_mul,
          Nat.one_mul, Nat.mul_one, Nat.add_mul, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
    have e2 : K * (K + 2) ^ 2 = K * K * K + 4 * (K * K) + 4 * K := by
      rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have a1 : K * (K * K) = K * K * K := by ac_rfl
      have a2 : K * (K * 2) = 2 * (K * K) := by ac_rfl
      have a3 : K * (2 * K) = 2 * (K * K) := by ac_rfl
      have a4 : K * (2 * 2) = 4 * K := by ac_rfl
      rw [a1, a2, a3, a4]; omega
    have := Nat.mul_pos hK hK; omega
  have hdiv_lt : N / K < (K + 2) ^ 2 :=
    Nat.lt_of_mul_lt_mul_left (a := K) (by have := Nat.mul_div_le N K; omega)
  have hsq := (natSqrt_spec (N / K)).1
  apply Classical.byContradiction; intro hgt
  have hge : K + 2 ≤ natSqrt (N / K) := by dsimp [K] at hgt ⊢; omega
  have hpow : (K + 2) ^ 2 ≤ (natSqrt (N / K)) ^ 2 := by
    rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hge hge
  omega

private theorem ones_take_block_split_s27 (W : List Bool) (M j t' : Nat)
    (hjm : j * M + t' ≤ W.length) (ht' : t' ≤ M) :
    ones (W.take (j * M + t')) = ones (W.take (j * M)) + ones (((W.drop (j * M)).take M).take t') := by
  have hlen : (W.take (j * M)).length = j * M := by simp; omega
  have hsp : W.take (j * M + t') = W.take (j * M) ++ (W.drop (j * M)).take t' := by
    conv => lhs; rw [(List.take_append_drop (j * M) W).symm]
    rw [take_append_of_ge_s27 _ _ (by omega : (W.take (j * M)).length ≤ j * M + t'), hlen,
        show j * M + t' - j * M = t' by omega]
  rw [hsp, ones_append_s27, List.take_take, Nat.min_eq_left ht']

private theorem ones_take_succ_block_s27 (W : List Bool) (M j : Nat)
    (hj : (j + 1) * M ≤ W.length) :
    ones (W.take ((j + 1) * M)) = ones (W.take (j * M)) + ones ((W.drop (j * M)).take M) := by
  have h1 := ones_take_block_split_s27 W M j M (by rw [Nat.succ_mul] at hj; exact hj) (Nat.le_refl M)
  rw [Nat.succ_mul]
  have htk : ((W.drop (j * M)).take M).take M = (W.drop (j * M)).take M := by
    rw [List.take_take, Nat.min_self]
  rw [htk] at h1
  exact h1

private theorem deficitMinus_le_two_mul_unrot_s27 (W : List Bool) (Δ : Nat) (hN : 1 ≤ W.length)
    (hunrot : ∀ t ≤ W.length, W.length * ones (W.take t) ≤ t * ones W + W.length * Δ ∧
      t * ones W ≤ W.length * ones (W.take t) + W.length * Δ) :
    deficitMinus W ≤ 2 * Δ := by
  apply deficitMinus_le_of_spec W hN (2 * Δ); intro s hs i hi; let N := W.length; let r := ones W
  have hrot_eq : rotL s W = W.drop s ++ W.take s := by
    unfold rotL; simp [show W.length ≠ 0 by omega, Nat.mod_eq_of_lt hs]
  by_cases hsi : s + i ≤ N
  · have htake : (rotL s W).take i = (W.drop s).take i := by
      rw [hrot_eq, take_append_of_le_s27]; simp [N]; omega
    have hones_si : ones (W.take (s + i)) = ones (W.take s) + ones ((W.drop s).take i) := by
      have hlen : (W.take s).length = s := by simp [N]; omega
      have hsp : W.take (s + i) = W.take s ++ (W.drop s).take i := by
        conv => lhs; rw [(List.take_append_drop s W).symm]
        rw [take_append_of_ge_s27 _ _ (by omega : (W.take s).length ≤ s + i), hlen, show s + i - s = i by omega]
      rw [hsp, ones_append_s27]
    have h1 := (hunrot (s + i) hsi).2; have h2 := (hunrot s (by omega)).1; rw [htake]
    have hmul_eq : (s + i) * r = s * r + i * r := Nat.add_mul s i r
    have hmul_o : N * ones (W.take (s + i)) = N * ones (W.take s) + N * ones ((W.drop s).take i) := by
      rw [hones_si, Nat.mul_add]
    have hmul_d : N * (ones ((W.drop s).take i) + 2 * Δ) = N * ones ((W.drop s).take i) + 2 * (N * Δ) := by
      rw [Nat.mul_add]; ac_rfl
    change i * r ≤ N * (ones ((W.drop s).take i) + 2 * Δ)
    rw [hmul_d]; dsimp only [N, r] at h1 h2 hmul_eq hmul_o ⊢; omega
  · have hlen_drop : (W.drop s).length = N - s := by simp [N]
    have htake : (rotL s W).take i = W.drop s ++ W.take (s + i - N) := by
      rw [hrot_eq, take_append_of_ge_s27 _ _ (by rw [hlen_drop]; dsimp only [N] at hs hi hsi ⊢; omega),
        hlen_drop, List.take_take, Nat.min_eq_left (by dsimp only [N] at hs hi hsi ⊢; omega),
        show i - (N - s) = s + i - N by dsimp only [N] at hs hi hsi ⊢; omega]
    have h1 := (hunrot (s + i - N) (by omega)).2; have h2 := (hunrot s (by omega)).1
    have hmul_i : s * r + i * r = N * r + (s + i - N) * r := by
      rw [← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
    have hmul_s : N * ones (W.take s) + N * ones (W.drop s) = N * r := by
      rw [← Nat.mul_add, ones_take_add_drop_s27]
    have hmul_rot : N * (ones ((rotL s W).take i) + 2 * Δ) =
        N * ones (W.drop s) + N * ones (W.take (s + i - N)) + 2 * (N * Δ) := by
      rw [htake, ones_append_s27, Nat.mul_add, Nat.mul_add]; ac_rfl
    change i * r ≤ N * (ones ((rotL s W).take i) + 2 * Δ)
    rw [hmul_rot]; dsimp only [N, r] at h1 h2 hmul_i hmul_s ⊢; omega

private theorem int_mul_bounds_s27 {c x b : Int} (hc : 0 ≤ c) (hx : -b ≤ x ∧ x ≤ b) :
    -(c * b) ≤ c * x ∧ c * x ≤ c * b := by
  have h1 := Int.mul_le_mul_of_nonneg_left hx.1 hc
  rw [Int.mul_neg] at h1
  exact ⟨h1, Int.mul_le_mul_of_nonneg_left hx.2 hc⟩

/-- **Sharp Full-Critical-Entropy Multi-Block Family `InFamilyCSharp N r W`**:
    With `K := natCbrt N`, `M := N / K`, `L := 17 * K`, `B := 2 * (natSqrt M + 1)`,
    and `r_main := r - ones (W.drop (K * M))`:
    (1) `W.length = N ∧ ones W = r`;
    (2) `IsPrimitiveWord W`;
    (3) every block `u_j = (W.drop (j * M)).take M` (`j < K`) stays in its own corridor
        `IsCorridorWord M (ones u_j) u_j`;
    (4) cumulative block-weight drift stays inside the corridor
        `|K * ones (W.take (j * M)) - j * r_main| ≤ K * (B + 2)` for all `j ≤ K`;
    (5) block `0` and block `1` share their length-`17 * K` prefix (`W.take L = (W.drop M).take L`).
    Relaxing per-block weight locking from Stage 26 removes the `O(log N)` cardinality loss
    while keeping `deficitMinus W ≤ 8 * K + 16`. -/
def InFamilyCSharp (N r : Nat) (W : List Bool) : Prop :=
  let K := natCbrt N
  let M := N / K
  let L := 17 * K
  let B := 2 * (natSqrt M + 1)
  let r_main := r - ones (W.drop (K * M))
  W.length = N ∧ ones W = r ∧ IsPrimitiveWord W ∧
  (∀ j < K,
    let u := (W.drop (j * M)).take M
    IsCorridorWord M (ones u) u) ∧
  (∀ j ≤ K,
    K * ones (W.take (j * M)) ≤ j * r_main + K * (B + 2) ∧
    j * r_main ≤ K * ones (W.take (j * M)) + K * (B + 2)) ∧
  W.take L = (W.drop M).take L

/-- Computable `Bool` mirror of `InFamilyCSharp`. -/
def inFamilyCSharpBool (N r : Nat) (W : List Bool) : Bool :=
  let K := natCbrt N
  let M := N / K
  let L := 17 * K
  let B := 2 * (natSqrt M + 1)
  let r_main := r - ones (W.drop (K * M))
  decide (W.length = N) && decide (ones W = r) && isPrimitiveWordBool W &&
  (List.range K).all (fun j =>
    let u := (W.drop (j * M)).take M
    isCorridorWordBool M (ones u) u) &&
  (List.range (K + 1)).all (fun j =>
    decide (K * ones (W.take (j * M)) ≤ j * r_main + K * (B + 2) ∧
            j * r_main ≤ K * ones (W.take (j * M)) + K * (B + 2))) &&
  decide (W.take L = (W.drop M).take L)

theorem inFamilyCSharpBool_iff (N r : Nat) (W : List Bool) :
    inFamilyCSharpBool N r W = true ↔ InFamilyCSharp N r W := by
  simp only [inFamilyCSharpBool, InFamilyCSharp, Bool.and_eq_true, decide_eq_true_eq,
    isPrimitiveWordBool_iff, List.all_eq_true, List.mem_range, isCorridorWordBool_eq_true_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    exact ⟨h1, h2, h3, h4, fun j hj => h5 j (by omega), h6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, fun j hj => h5 j (by omega)⟩, h6⟩

/-- **Global Deficit Bound (`familyCSharp_deficitMinus_le`, Tier 1)**:
    Every word `W ∈ InFamilyCSharp N r` (`natCbrt N ≥ 4`) satisfies
    `deficitMinus W ≤ 8 * natCbrt N + 16`. -/
theorem familyCSharp_deficitMinus_le (N r : Nat) (W : List Bool)
    (hK : 4 ≤ natCbrt N) (hFC : InFamilyCSharp N r W) :
    deficitMinus W ≤ 8 * natCbrt N + 16 := by
  let K := natCbrt N; let M := N / K; let R := N % K; let B := 2 * (natSqrt M + 1)
  obtain ⟨hWlen, hWones, _, hblks, hcum, _⟩ := hFC
  have hN_eq : K * M + R = N := Nat.div_add_mod N K
  have hR_lt : R < K := Nat.mod_lt N (by omega)
  have hK3_le : K ^ 3 ≤ N := (natCbrt_spec N).1
  have hM_ge : K * K ≤ M :=
    (Nat.le_div_iff_mul_le (by omega : 0 < K)).mpr (by
      rw [Nat.mul_comm]
      have : K ^ 3 = K * (K * K) := by rw [Nat.pow_succ, Nat.pow_two]; ac_rfl
      omega)
  have hM_pos : 0 < M := by have := Nat.mul_pos (by omega : 0 < K) (by omega : 0 < K); omega
  have hKM_pos : 0 < K * M := Nat.mul_pos (by omega) hM_pos
  have hN_pos : 1 ≤ W.length := by rw [hWlen]; omega
  let r_tail := ones (W.drop (K * M)); let r_main := r - r_tail
  have hr_split : r_main + r_tail = r := by
    have := ones_take_add_drop_s27 W (K * M); dsimp [r_main, r_tail]; omega
  have hr_tail_le : r_tail ≤ R := by
    have h1 := ones_le_length (W.drop (K * M)); simp [hWlen] at h1; dsimp [r_tail]; omega
  have hr_le_N : r ≤ N := by rw [← hWones, ← hWlen]; exact ones_le_length W
  have hsqrt_le : natSqrt M ≤ K + 1 := natSqrt_div_cbrt_le_s27 N (by omega)
  have hB_le : B ≤ 2 * K + 4 := by dsimp [B]; omega
  have hNr_diff : ((N : Int) * (r_main : Int) - ((K * M : Nat) : Int) * (r : Int)) ≤ (R : Int) * (N : Int) ∧
      -((R : Int) * (N : Int)) ≤ ((N : Int) * (r_main : Int) - ((K * M : Nat) : Int) * (r : Int)) := by
    have hid : (N : Int) * (r_main : Int) - ((K * M : Nat) : Int) * (r : Int) =
        (R : Int) * (r_main : Int) - ((K * M : Nat) : Int) * (r_tail : Int) := by
      have hNI : (N : Int) = ((K * M : Nat) : Int) + (R : Int) := by exact_mod_cast hN_eq.symm
      have hrI : (r : Int) = (r_main : Int) + (r_tail : Int) := by exact_mod_cast hr_split.symm
      rw [hNI, hrI, Int.add_mul, Int.mul_add]; omega
    have h1 := Int.mul_le_mul_of_nonneg_left (by omega : (r_main : Int) ≤ (N : Int)) (Int.ofNat_nonneg R)
    have h2 := Int.mul_le_mul (by omega : ((K * M : Nat) : Int) ≤ (N : Int))
      (by omega : (r_tail : Int) ≤ (R : Int)) (Int.ofNat_nonneg r_tail) (Int.ofNat_nonneg N)
    have h3 := Int.mul_nonneg (Int.ofNat_nonneg R) (Int.ofNat_nonneg r_main)
    have h4 := Int.mul_nonneg (Int.ofNat_nonneg (K * M)) (Int.ofNat_nonneg r_tail)
    rw [Int.mul_comm (N : Int) (R : Int)] at h2; rw [hid]; omega
  rw [show 8 * K + 16 = 2 * (4 * K + 8) by omega]
  apply deficitMinus_le_two_mul_unrot_s27 W (4 * K + 8) hN_pos
  intro t ht; rw [hWlen] at ht ⊢; rw [hWones]
  by_cases htKM : t < K * M
  · let j := t / M; let t' := t % M
    have hjK : j < K := (Nat.div_lt_iff_lt_mul hM_pos).mpr (Nat.mul_comm K M ▸ htKM)
    have ht'_lt : t' < M := Nat.mod_lt t hM_pos
    have ht_eq : j * M + t' = t := by
      have := Nat.div_add_mod t M; rw [Nat.mul_comm] at this; exact this
    have hones_t := ones_take_block_split_s27 W M j t' (by omega) (by omega)
    rw [ht_eq] at hones_t
    have hj1M : (j + 1) * M ≤ W.length := by
      have := Nat.mul_le_mul_right M (by omega : j + 1 ≤ K); omega
    have hones_succ := ones_take_succ_block_s27 W M j hj1M
    let Sj := ones (W.take (j * M))
    let Sj1 := ones (W.take ((j + 1) * M))
    let sj := ones ((W.drop (j * M)).take M)
    let x := ones (((W.drop (j * M)).take M).take t')
    have hSj1_eq : Sj1 = Sj + sj := hones_succ
    have hcorr_j : M * x ≤ sj * t' + (natSqrt M + 2) * M ∧ sj * t' ≤ M * x + (natSqrt M + 2) * M :=
      (hblks j hjK).2.2 t' (Nat.le_of_lt ht'_lt)
    have hcum_j := hcum j (Nat.le_of_lt hjK)
    have hcum_j1 := hcum (j + 1) (by omega)
    have hD1 : -(((K * M : Nat) : Int) * (N : Int) * ((K + 3 : Nat) : Int)) ≤
        (K : Int) * (N : Int) * ((M : Int) * (x : Int) - (sj : Int) * (t' : Int)) ∧
        (K : Int) * (N : Int) * ((M : Int) * (x : Int) - (sj : Int) * (t' : Int)) ≤
        ((K * M : Nat) : Int) * (N : Int) * ((K + 3 : Nat) : Int) := by
      have hle := Nat.mul_le_mul_right M (by omega : natSqrt M + 2 ≤ K + 3)
      have hb := int_mul_bounds_s27 (Int.mul_nonneg (Int.ofNat_nonneg K) (Int.ofNat_nonneg N))
        (x := (M : Int) * (x : Int) - (sj : Int) * (t' : Int)) (b := ((K + 3 : Nat) : Int) * (M : Int))
        ⟨by omega, by omega⟩
      rwa [show (K : Int) * (N : Int) * (((K + 3 : Nat) : Int) * (M : Int)) =
        ((K * M : Nat) : Int) * (N : Int) * ((K + 3 : Nat) : Int) by push_cast; ac_rfl] at hb
    have hD23 : -(((K * M : Nat) : Int) * (N : Int) * ((B + 2 : Nat) : Int)) ≤
        (N : Int) * ((M - t' : Nat) : Int) * ((K : Int) * (Sj : Int) - (j : Int) * (r_main : Int)) +
        (N : Int) * (t' : Int) * ((K : Int) * (Sj1 : Int) - ((j + 1 : Nat) : Int) * (r_main : Int)) ∧
        (N : Int) * ((M - t' : Nat) : Int) * ((K : Int) * (Sj : Int) - (j : Int) * (r_main : Int)) +
        (N : Int) * (t' : Int) * ((K : Int) * (Sj1 : Int) - ((j + 1 : Nat) : Int) * (r_main : Int)) ≤
        ((K * M : Nat) : Int) * (N : Int) * ((B + 2 : Nat) : Int) := by
      have hcj1 : (K : Int) * (Sj : Int) ≤ (j : Int) * (r_main : Int) + (K : Int) * ((B + 2 : Nat) : Int) := by
        dsimp only [Sj]; exact_mod_cast hcum_j.1
      have hcj2 : (j : Int) * (r_main : Int) ≤ (K : Int) * (Sj : Int) + (K : Int) * ((B + 2 : Nat) : Int) := by
        dsimp only [Sj]; exact_mod_cast hcum_j.2
      have hcj1_1 : (K : Int) * (Sj1 : Int) ≤ ((j + 1 : Nat) : Int) * (r_main : Int) + (K : Int) * ((B + 2 : Nat) : Int) := by
        dsimp only [Sj1]; exact_mod_cast hcum_j1.1
      have hcj1_2 : ((j + 1 : Nat) : Int) * (r_main : Int) ≤ (K : Int) * (Sj1 : Int) + (K : Int) * ((B + 2 : Nat) : Int) := by
        dsimp only [Sj1]; exact_mod_cast hcum_j1.2
      have hba := int_mul_bounds_s27
        (Int.mul_nonneg (Int.ofNat_nonneg N) (Int.ofNat_nonneg (M - t')))
        (x := (K : Int) * (Sj : Int) - (j : Int) * (r_main : Int))
        (b := (K : Int) * ((B + 2 : Nat) : Int)) ⟨by omega, by omega⟩
      have hbb := int_mul_bounds_s27
        (Int.mul_nonneg (Int.ofNat_nonneg N) (Int.ofNat_nonneg t'))
        (x := (K : Int) * (Sj1 : Int) - ((j + 1 : Nat) : Int) * (r_main : Int))
        (b := (K : Int) * ((B + 2 : Nat) : Int)) ⟨by omega, by omega⟩
      have hsum_b : (N : Int) * ((M - t' : Nat) : Int) * ((K : Int) * ((B + 2 : Nat) : Int)) +
          (N : Int) * (t' : Int) * ((K : Int) * ((B + 2 : Nat) : Int)) =
          ((K * M : Nat) : Int) * (N : Int) * ((B + 2 : Nat) : Int) := by
        rw [← Int.add_mul, ← Int.mul_add]
        have hMsplit : ((M - t' : Nat) : Int) + (t' : Int) = (M : Int) := by omega
        rw [hMsplit]; push_cast; ac_rfl
      omega
    have hD4 : -(((K * M : Nat) : Int) * (N : Int) * (R : Int)) ≤
        (t : Int) * ((N : Int) * (r_main : Int) - ((K * M : Nat) : Int) * (r : Int)) ∧
        (t : Int) * ((N : Int) * (r_main : Int) - ((K * M : Nat) : Int) * (r : Int)) ≤
        ((K * M : Nat) : Int) * (N : Int) * (R : Int) := by
      have hb := int_mul_bounds_s27 (Int.ofNat_nonneg t) ⟨hNr_diff.2, hNr_diff.1⟩
      have hle := Int.mul_le_mul_of_nonneg_right (by omega : (t : Int) ≤ ((K * M : Nat) : Int))
        (Int.mul_nonneg (Int.ofNat_nonneg R) (Int.ofNat_nonneg N))
      have hre : ((K * M : Nat) : Int) * ((R : Int) * (N : Int)) =
        ((K * M : Nat) : Int) * (N : Int) * (R : Int) := by ac_rfl
      omega
    have hsum_id : ((K * M : Nat) : Int) * ((N : Int) * (ones (W.take t) : Int) - (t : Int) * (r : Int)) =
        (K : Int) * (N : Int) * ((M : Int) * (x : Int) - (sj : Int) * (t' : Int)) +
        ((N : Int) * ((M - t' : Nat) : Int) * ((K : Int) * (Sj : Int) - (j : Int) * (r_main : Int)) +
         (N : Int) * (t' : Int) * ((K : Int) * (Sj1 : Int) - ((j + 1 : Nat) : Int) * (r_main : Int))) +
        (t : Int) * ((N : Int) * (r_main : Int) - ((K * M : Nat) : Int) * (r : Int)) := by
      have hoI : (ones (W.take t) : Int) = (Sj : Int) + (x : Int) := by exact_mod_cast hones_t
      have hSj1I : (Sj1 : Int) = (Sj : Int) + (sj : Int) := by exact_mod_cast hSj1_eq
      have hMtI : ((M - t' : Nat) : Int) = (M : Int) - (t' : Int) := by omega
      have hj1I : ((j + 1 : Nat) : Int) = (j : Int) + 1 := by omega
      have htI : (t : Int) = (j : Int) * (M : Int) + (t' : Int) := by exact_mod_cast ht_eq.symm
      have hL : ((K * M : Nat) : Int) * ((N : Int) * (ones (W.take t) : Int) - (t : Int) * (r : Int)) =
          (K : Int) * (N : Int) * ((M : Int) * (x : Int)) +
          (N : Int) * (M : Int) * ((K : Int) * (Sj : Int)) -
          (t : Int) * (((K * M : Nat) : Int) * (r : Int)) := by
        rw [hoI, Int.mul_sub, Int.mul_add, Int.mul_add]; push_cast
        have a1 : (K : Int) * (M : Int) * ((N : Int) * (Sj : Int)) = (N : Int) * (M : Int) * ((K : Int) * (Sj : Int)) := by ac_rfl
        have a2 : (K : Int) * (M : Int) * ((N : Int) * (x : Int)) = (K : Int) * (N : Int) * ((M : Int) * (x : Int)) := by ac_rfl
        have a3 : (K : Int) * (M : Int) * ((t : Int) * (r : Int)) = (t : Int) * ((K : Int) * (M : Int) * (r : Int)) := by ac_rfl
        rw [a1, a2, a3]; omega
      have hR1 : (K : Int) * (N : Int) * ((M : Int) * (x : Int) - (sj : Int) * (t' : Int)) =
          (K : Int) * (N : Int) * ((M : Int) * (x : Int)) - (N : Int) * (t' : Int) * ((K : Int) * (sj : Int)) := by
        rw [Int.mul_sub]; congr 1; ac_rfl
      have hR2 : (N : Int) * ((M - t' : Nat) : Int) * ((K : Int) * (Sj : Int) - (j : Int) * (r_main : Int)) =
          (N : Int) * (M : Int) * ((K : Int) * (Sj : Int)) - (N : Int) * (M : Int) * ((j : Int) * (r_main : Int)) -
          (N : Int) * (t' : Int) * ((K : Int) * (Sj : Int)) + (N : Int) * (t' : Int) * ((j : Int) * (r_main : Int)) := by
        rw [hMtI, Int.mul_sub (N : Int) (M : Int) (t' : Int), Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
      have hR3 : (N : Int) * (t' : Int) * ((K : Int) * (Sj1 : Int) - ((j + 1 : Nat) : Int) * (r_main : Int)) =
          (N : Int) * (t' : Int) * ((K : Int) * (Sj : Int)) + (N : Int) * (t' : Int) * ((K : Int) * (sj : Int)) -
          (N : Int) * (t' : Int) * ((j : Int) * (r_main : Int)) - (N : Int) * (t' : Int) * (r_main : Int) := by
        have e1 : (K : Int) * (Sj1 : Int) = (K : Int) * (Sj : Int) + (K : Int) * (sj : Int) := by
          rw [hSj1I, Int.mul_add]
        have e2 : ((j + 1 : Nat) : Int) * (r_main : Int) = (j : Int) * (r_main : Int) + (r_main : Int) := by
          rw [hj1I, Int.add_mul, Int.one_mul]
        rw [e1, e2, Int.mul_sub, Int.mul_add, Int.mul_add]; omega
      have hR4 : (t : Int) * ((N : Int) * (r_main : Int) - ((K * M : Nat) : Int) * (r : Int)) =
          (N : Int) * (M : Int) * ((j : Int) * (r_main : Int)) + (N : Int) * (t' : Int) * (r_main : Int) -
          (t : Int) * (((K * M : Nat) : Int) * (r : Int)) := by
        rw [Int.mul_sub]; congr 1
        rw [htI, Int.add_mul]
        have a1 : (j : Int) * (M : Int) * ((N : Int) * (r_main : Int)) = (N : Int) * (M : Int) * ((j : Int) * (r_main : Int)) := by ac_rfl
        have a2 : (t' : Int) * ((N : Int) * (r_main : Int)) = (N : Int) * (t' : Int) * (r_main : Int) := by ac_rfl
        rw [a1, a2]
      rw [hL, hR1, hR2, hR3, hR4]; omega
    have hcoeff_sum : ((K * M : Nat) : Int) * (N : Int) * ((K + 3 : Nat) : Int) +
        ((K * M : Nat) : Int) * (N : Int) * ((B + 2 : Nat) : Int) +
        ((K * M : Nat) : Int) * (N : Int) * (R : Int) ≤
        ((K * M : Nat) : Int) * ((N : Int) * ((4 * K + 8 : Nat) : Int)) := by
      have h2 := Int.mul_le_mul_of_nonneg_left
        (by omega : ((K + 3 : Nat) : Int) + ((B + 2 : Nat) : Int) + (R : Int) ≤ ((4 * K + 8 : Nat) : Int))
        (Int.mul_nonneg (Int.ofNat_nonneg (K * M)) (Int.ofNat_nonneg N))
      rw [Int.mul_add, Int.mul_add] at h2
      have hre : ((K * M : Nat) : Int) * (N : Int) * ((4 * K + 8 : Nat) : Int) =
        ((K * M : Nat) : Int) * ((N : Int) * ((4 * K + 8 : Nat) : Int)) := by ac_rfl
      omega
    have hKM_Ipos : (0 : Int) < ((K * M : Nat) : Int) := by omega
    have hhi' := Int.le_of_mul_le_mul_left
      (by omega : ((K * M : Nat) : Int) * ((N : Int) * (ones (W.take t) : Int) - (t : Int) * (r : Int)) ≤
        ((K * M : Nat) : Int) * ((N : Int) * ((4 * K + 8 : Nat) : Int))) hKM_Ipos
    have hlo' := Int.le_of_mul_le_mul_left
      (by rw [Int.mul_neg]; omega : ((K * M : Nat) : Int) * (-((N : Int) * ((4 * K + 8 : Nat) : Int))) ≤
        ((K * M : Nat) : Int) * ((N : Int) * (ones (W.take t) : Int) - (t : Int) * (r : Int))) hKM_Ipos
    constructor <;> omega
  · let t'' := t - K * M
    have ht''_le : t'' ≤ R := by dsimp [t'']; omega
    have ht_eq : t = K * M + t'' := by dsimp [t'']; omega
    have hones_t : ones (W.take t) = r_main + ones ((W.drop (K * M)).take t'') := by
      have hlen : (W.take (K * M)).length = K * M := by simp [hWlen]; omega
      have hsp : W.take t = W.take (K * M) ++ (W.drop (K * M)).take t'' := by
        conv => lhs; rw [(List.take_append_drop (K * M) W).symm]
        rw [take_append_of_ge_s27 _ _ (by omega : (W.take (K * M)).length ≤ t), hlen]
      have hmain : ones (W.take (K * M)) = r_main := by
        have := ones_take_add_drop_s27 W (K * M); dsimp [r_main, r_tail]; omega
      rw [hsp, ones_append_s27, hmain]
    let x := ones ((W.drop (K * M)).take t'')
    have hx_le : x ≤ R := by have := ones_le_length ((W.drop (K * M)).take t''); simp at this; omega
    have hsplit_I : (N : Int) * (ones (W.take t) : Int) - (t : Int) * (r : Int) =
        ((N : Int) * (r_main : Int) - ((K * M : Nat) : Int) * (r : Int)) +
        ((N : Int) * (x : Int) - (t'' : Int) * (r : Int)) := by
      have hoI : (ones (W.take t) : Int) = (r_main : Int) + (x : Int) := by exact_mod_cast hones_t
      have htI : (t : Int) = ((K * M : Nat) : Int) + (t'' : Int) := by exact_mod_cast ht_eq
      rw [hoI, htI, Int.mul_add, Int.add_mul]; omega
    have hNx_le : (N : Int) * (x : Int) ≤ (R : Int) * (N : Int) := by
      rw [Int.mul_comm (R : Int) (N : Int)]; exact Int.mul_le_mul_of_nonneg_left (by omega) (Int.ofNat_nonneg N)
    have htr_le : (t'' : Int) * (r : Int) ≤ (R : Int) * (N : Int) :=
      Int.mul_le_mul (by omega) (by omega) (Int.ofNat_nonneg r) (Int.ofNat_nonneg R)
    have h2RN : 2 * ((R : Int) * (N : Int)) ≤ (N : Int) * ((4 * K + 8 : Nat) : Int) := by
      have h2 := Int.mul_le_mul_of_nonneg_right
        (by omega : 2 * (R : Int) ≤ ((4 * K + 8 : Nat) : Int)) (Int.ofNat_nonneg N)
      have hre1 : 2 * (R : Int) * (N : Int) = 2 * ((R : Int) * (N : Int)) := by ac_rfl
      have hre2 : ((4 * K + 8 : Nat) : Int) * (N : Int) = (N : Int) * ((4 * K + 8 : Nat) : Int) := by ac_rfl
      omega
    have := Int.mul_nonneg (Int.ofNat_nonneg N) (Int.ofNat_nonneg x)
    have := Int.mul_nonneg (Int.ofNat_nonneg t'') (Int.ofNat_nonneg r)
    constructor <;> omega

private theorem nodup_length_le_of_subset_s27 {α : Type} [DecidableEq α] :
    ∀ (l1 l2 : List α), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
  intro l1
  induction l1 with
  | nil => intro _ _ _; simp
  | cons a rest ih =>
    intro l2 hnd hsub
    rw [List.nodup_cons] at hnd
    have ha_mem : a ∈ l2 := hsub a (by simp)
    let l2' := l2.erase a
    have hsub' : ∀ x ∈ rest, x ∈ l2' := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact List.mem_erase_of_ne hne |>.mpr (hsub x (by simp [hx]))
    have hlen' : l2'.length + 1 = l2.length := by
      have := List.length_erase_of_mem ha_mem
      have hpos : 0 < l2.length := List.length_pos_of_mem ha_mem
      dsimp [l2']; omega
    have hih := ih l2' hnd.2 hsub'
    simp only [List.length_cons]; omega

/-- **Cyclic Complexity Drop (`familyCSharp_cycComplexity_lt`, Tier 1)**:
    Every word `W ∈ InFamilyCSharp N r` (`natCbrt N ≥ 18`) has
    `cycComplexity W (17 * natCbrt N) < N`. -/
theorem familyCSharp_cycComplexity_lt (N r : Nat) (W : List Bool)
    (hK : 18 ≤ natCbrt N) (hFC : InFamilyCSharp N r W) :
    cycComplexity W (17 * natCbrt N) < N := by
  let K := natCbrt N; let M := N / K; let L := 17 * K
  obtain ⟨hWlen, _, _, _, _, hpref⟩ := hFC
  have hM_ge : K * K ≤ M :=
    (Nat.le_div_iff_mul_le (by omega : 0 < K)).mpr (by
      rw [Nat.mul_comm]
      have hsp := (natCbrt_spec N).1
      rw [Nat.pow_succ, Nat.pow_two, Nat.mul_assoc] at hsp; exact hsp)
  have hLM : L ≤ M := by
    have := Nat.mul_le_mul_right K (by omega : 17 ≤ K); dsimp [L]; omega
  have h2M_le : 2 * M ≤ N :=
    Nat.le_trans (Nat.mul_le_mul_right M (by omega : 2 ≤ K)) (Nat.mul_div_le N K)
  have hM_pos : 1 ≤ M := by have := Nat.mul_pos (by omega : 0 < K) (by omega : 0 < K); omega
  have hwin_eq : cyclicWindow W L 0 = cyclicWindow W L M := by
    unfold cyclicWindow; rw [rotL_zero]
    have hrotM : (rotL M W).take L = (W.drop M).take L := by
      unfold rotL
      simp only [show W.length ≠ 0 by omega, ↓reduceIte, Nat.mod_eq_of_lt (by omega : M < W.length)]
      rw [take_append_of_le_s27]; simp [hWlen]; omega
    rw [hrotM]; exact hpref
  have hsub : ∀ z ∈ dedupWords (cyclicWindows W L),
      z ∈ ((List.range N).filter (fun i => decide (i ≠ M))).map (cyclicWindow W L) := by
    intro z hz
    rcases List.mem_map.mp ((dedupWords_invariants (cyclicWindows W L)).2 z |>.mp hz) with ⟨i, hi_mem, rfl⟩
    have hiN : i < N := by rw [hWlen] at hi_mem; exact List.mem_range.mp hi_mem
    apply List.mem_map.mpr
    by_cases hiM : i = M
    · subst hiM
      exact ⟨0, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true (by omega)⟩, hwin_eq⟩
    · exact ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hiN, decide_eq_true hiM⟩, rfl⟩
  have hle := nodup_length_le_of_subset_s27 (dedupWords (cyclicWindows W L)) _ (dedupWords_invariants _).1 hsub
  rw [List.length_map] at hle
  have hfilt_lt_gen : ∀ (l : List Nat) (p : Nat → Bool), (∃ x ∈ l, p x = false) → (l.filter p).length < l.length := by
    intro l p; induction l with
    | nil => rintro ⟨_, hx, _⟩; cases hx
    | cons a rest ih =>
      rintro ⟨x, hx, hpx⟩; simp only [List.filter_cons, List.length_cons]
      rcases List.mem_cons.mp hx with rfl | hxr
      · rw [hpx]; simp only [Bool.false_eq_true, ↓reduceIte]; have := List.length_filter_le p rest; omega
      · cases p a
        · simp only [Bool.false_eq_true, ↓reduceIte]; have := List.length_filter_le p rest; omega
        · simp only [↓reduceIte, List.length_cons]; have := ih ⟨x, hxr, hpx⟩; omega
  have hfilt_lt := hfilt_lt_gen (List.range N) (fun i => decide (i ≠ M))
    ⟨M, List.mem_range.mpr (by omega), decide_eq_false (by omega)⟩
  rw [List.length_range] at hfilt_lt
  change (dedupWords (cyclicWindows W L)).length < N; omega

-- ============================================================
-- Part II-A: Unnormalized Integer Binomial Convolution Moments,
--   Root-Free 4th-Moment Two-Sided Step Mass, & Unimodality
-- ============================================================

private theorem binCoeff_zero_s27 (n : Nat) : binCoeff n 0 = 1 := by
  cases n <;> rfl

private theorem binCoeff_of_lt_s27 (n k : Nat) (h : n < k) : binCoeff n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ _ => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' => simp only [binCoeff, ih k' (by omega), ih (k' + 1) (by omega)]

private theorem binCoeff_self_s27 (n : Nat) : binCoeff n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [binCoeff, ih, binCoeff_of_lt_s27 n (n + 1) (Nat.lt_succ_self n)]

private theorem int_mul_self_nonneg_s27 (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h1 : 0 ≤ -a := by omega
    have h2 : a * a = (-a) * (-a) := (Int.neg_mul_neg a a).symm
    rw [h2]; exact Int.mul_nonneg h1 h1
private theorem int_mul_le_mul_nonneg_s27 {a b c d : Int} (hab : a ≤ b) (hcd : c ≤ d) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    a * c ≤ b * d :=
  Int.le_trans (Int.mul_le_mul_of_nonneg_right hab hc) (Int.mul_le_mul_of_nonneg_left hcd (Int.le_trans ha hab))
private theorem int_pow_zero_s27 (a : Int) : a ^ 0 = 1 := rfl
private theorem int_pow_succ_s27 (a : Int) (n : Nat) : a ^ (n + 1) = a ^ n * a := Int.pow_succ a n
private theorem int_pow_one_s27 (a : Int) : a ^ 1 = a := by
  rw [int_pow_succ_s27, int_pow_zero_s27, Int.one_mul]
private theorem int_pow_two_s27 (a : Int) : a ^ 2 = a * a := by
  rw [int_pow_succ_s27, int_pow_one_s27]
private theorem int_pow_three_s27 (a : Int) : a ^ 3 = a * a * a := by
  rw [int_pow_succ_s27, int_pow_two_s27]
private theorem int_pow_four_s27 (a : Int) : a ^ 4 = a * a * (a * a) := by
  rw [int_pow_succ_s27, int_pow_three_s27]; ac_rfl
private theorem int_pow_add_s27 (a : Int) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, int_pow_zero_s27, Int.mul_one]
  | succ n ih => rw [Nat.add_succ, int_pow_succ_s27, int_pow_succ_s27, ih, Int.mul_assoc]
private theorem int_pow_mul_s27 (a : Int) (m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => rw [Nat.mul_zero, int_pow_zero_s27, int_pow_zero_s27]
  | succ n ih => rw [Nat.mul_succ, int_pow_add_s27, int_pow_succ_s27, ih]
private theorem int_mul_pow_s27 (a b : Int) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => rw [int_pow_zero_s27, int_pow_zero_s27, int_pow_zero_s27, Int.mul_one]
  | succ n ih => rw [int_pow_succ_s27, int_pow_succ_s27, int_pow_succ_s27, ih]; ac_rfl
private theorem int_pow_nonneg_s27 {a : Int} (ha : 0 ≤ a) (n : Nat) : 0 ≤ a ^ n := by
  induction n with
  | zero => rw [int_pow_zero_s27]; omega
  | succ n ih => rw [int_pow_succ_s27]; exact Int.mul_nonneg ih ha
private theorem int_pow_pos_s27 {a : Int} (ha : 0 < a) (n : Nat) : 0 < a ^ n := by
  induction n with
  | zero => rw [int_pow_zero_s27]; omega
  | succ n ih => rw [int_pow_succ_s27]; exact Int.mul_pos ih ha

private theorem binCoeff_step_s27 (n k : Nat) (hk : k < n) :
    (k + 1) * binCoeff n (k + 1) = (n - k) * binCoeff n k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero =>
      have h1 : ∀ m, binCoeff (m + 1) 1 = m + 1 := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm =>
          change binCoeff (m + 1) 0 + binCoeff (m + 1) 1 = m + 1 + 1
          rw [binCoeff_zero_s27, ihm]; omega
      rw [h1 n, binCoeff_zero_s27]; simp
    | succ k' =>
      by_cases hlt : k' + 1 < n
      · have ih1 := ih k' (by omega)
        have ih2 := ih (k' + 1) hlt
        simp only [binCoeff, Nat.mul_add]
        have hstep1 : (k' + 1 + 1) * binCoeff n (k' + 1) = (k' + 1) * binCoeff n (k' + 1) + binCoeff n (k' + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        have hstep2 : (n + 1 - (k' + 1)) * binCoeff n k' = (n - k') * binCoeff n k' := by
          congr 1; omega
        have hstep3 : (n + 1 - (k' + 1)) * binCoeff n (k' + 1) = (n - (k' + 1)) * binCoeff n (k' + 1) + binCoeff n (k' + 1) := by
          rw [show n + 1 - (k' + 1) = (n - (k' + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul]
        omega
      · have heq : n = k' + 1 := by omega
        subst heq
        have hc1 : binCoeff (k' + 1 + 1) (k' + 1 + 1) = 1 := binCoeff_self_s27 (k' + 2)
        have hc2 : binCoeff (k' + 1 + 1) (k' + 1) = binCoeff (k' + 1) k' + 1 := by
          change binCoeff (k' + 1) k' + binCoeff (k' + 1) (k' + 1) = _
          rw [binCoeff_self_s27]
        have ih1 := ih k' (by omega)
        rw [binCoeff_self_s27, show k' + 1 - k' = 1 by omega, Nat.one_mul, Nat.mul_one] at ih1
        rw [hc1, hc2, show k' + 1 + 1 - (k' + 1) = 1 by omega]
        omega

/-- Unnormalized integer binomial weight `w_M(s) = C(M, s) * P^s * Q0^(M - s)`. -/
private def binomW_s27 (M P Q0 s : Nat) : Nat :=
  binCoeff M s * P ^ s * Q0 ^ (M - s)

private theorem binomW_succ_sum_s27 (M P Q0 : Nat) (f : Nat → Int) :
    ((List.range (M + 2)).map (fun s => (binomW_s27 (M + 1) P Q0 s : Int) * f s)).sum =
      (Q0 : Int) * ((List.range (M + 1)).map (fun s => (binomW_s27 M P Q0 s : Int) * f s)).sum +
      (P : Int) * ((List.range (M + 1)).map (fun s => (binomW_s27 M P Q0 s : Int) * f (s + 1))).sum := by
  have hrange_succ : ∀ m, List.range (m + 1) = 0 :: (List.range m).map (· + 1) := fun m =>
    List.ext_getElem (by simp) (fun i _ _ => by cases i <;> simp)
  conv => lhs; rw [hrange_succ (M + 1), List.map_cons, List.sum_cons, List.map_map]
  have hstep_map : (List.range (M + 1)).map ((fun s => (binomW_s27 (M + 1) P Q0 s : Int) * f s) ∘ (· + 1)) =
      (List.range (M + 1)).map (fun s =>
        (P : Int) * ((binomW_s27 M P Q0 s : Int) * f (s + 1)) +
        (Q0 : Int) * ((binomW_s27 M P Q0 (s + 1) : Int) * f (s + 1))) := by
    apply List.map_congr_left
    intro s hs
    have hsM : s ≤ M := by have := List.mem_range.mp hs; omega
    simp only [Function.comp_def, binomW_s27, binCoeff]
    by_cases hlt : s < M
    · have hpowQ : Q0 ^ (M - s) = Q0 * Q0 ^ (M - (s + 1)) := by
        conv => lhs; rw [show M - s = (M - (s + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      have hpowP : P ^ (s + 1) = P * P ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
      have heq_sub : M + 1 - (s + 1) = M - s := by omega
      have hnat : (binCoeff M s + binCoeff M (s + 1)) * P ^ (s + 1) * Q0 ^ (M + 1 - (s + 1)) =
          P * (binCoeff M s * P ^ s * Q0 ^ (M - s)) + Q0 * (binCoeff M (s + 1) * P ^ (s + 1) * Q0 ^ (M - (s + 1))) := by
        rw [heq_sub, Nat.add_mul, Nat.add_mul]
        have a1 : binCoeff M s * P ^ (s + 1) * Q0 ^ (M - s) = P * (binCoeff M s * P ^ s * Q0 ^ (M - s)) := by
          rw [hpowP]; ac_rfl
        have a2 : binCoeff M (s + 1) * P ^ (s + 1) * Q0 ^ (M - s) =
            Q0 * (binCoeff M (s + 1) * P ^ (s + 1) * Q0 ^ (M - (s + 1))) := by
          rw [hpowQ]; ac_rfl
        rw [a1, a2]
      have hint : (((binCoeff M s + binCoeff M (s + 1)) * P ^ (s + 1) * Q0 ^ (M + 1 - (s + 1)) : Nat) : Int) =
          (P : Int) * ((binCoeff M s * P ^ s * Q0 ^ (M - s) : Nat) : Int) +
          (Q0 : Int) * ((binCoeff M (s + 1) * P ^ (s + 1) * Q0 ^ (M - (s + 1)) : Nat) : Int) := by
        exact_mod_cast hnat
      rw [hint, Int.add_mul, Int.mul_assoc, Int.mul_assoc]
    · have hs_eq : s = M := by omega
      subst s
      rw [binCoeff_of_lt_s27 M (M + 1) (Nat.lt_succ_self M), Nat.add_zero, Nat.zero_mul, Nat.zero_mul]
      simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one, Int.natCast_zero, Int.zero_mul, Int.mul_zero, Int.add_zero]
      have h1 : binCoeff M M * P ^ (M + 1) = P * (binCoeff M M * P ^ M) := by
        rw [Nat.pow_succ]; ac_rfl
      have h2 : ((binCoeff M M * P ^ (M + 1) : Nat) : Int) = (P : Int) * ((binCoeff M M * P ^ M : Nat) : Int) := by
        exact_mod_cast h1
      rw [h2, Int.mul_assoc]
  rw [hstep_map, list_sum_map_add_int_s27, list_sum_map_mul_left_int_s27, list_sum_map_mul_left_int_s27]
  have hQ_shift : (binomW_s27 (M + 1) P Q0 0 : Int) * f 0 +
      (Q0 : Int) * ((List.range (M + 1)).map (fun s => (binomW_s27 M P Q0 (s + 1) : Int) * f (s + 1))).sum =
      (Q0 : Int) * ((List.range (M + 1)).map (fun s => (binomW_s27 M P Q0 s : Int) * f s)).sum := by
    conv => rhs; rw [hrange_succ M, List.map_cons, List.sum_cons, List.map_map, Int.mul_add]
    have h0 : (binomW_s27 (M + 1) P Q0 0 : Int) = (Q0 : Int) * (binomW_s27 M P Q0 0 : Int) := by
      simp only [binomW_s27, binCoeff_zero_s27, Nat.pow_zero, Nat.mul_one, Nat.one_mul, Nat.sub_zero, Nat.pow_succ]
      have : Q0 ^ M * Q0 = Q0 * Q0 ^ M := Nat.mul_comm _ _
      exact_mod_cast this
    have hlast : ((List.range (M + 1)).map (fun s => (binomW_s27 M P Q0 (s + 1) : Int) * f (s + 1))).sum =
        ((List.range M).map ((fun s => (binomW_s27 M P Q0 s : Int) * f s) ∘ (· + 1))).sum := by
      rw [List.range_succ, List.map_append, int_sum_append_s27]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero,
        binomW_s27, binCoeff_of_lt_s27 M (M + 1) (Nat.lt_succ_self M), Nat.zero_mul,
        Int.natCast_zero, Int.zero_mul, List.map_map, Function.comp_def]
    rw [h0, Int.mul_assoc, hlast]
  omega

/-- Exact central moments `0, 1, 2, 4` of the unnormalized integer binomial weights via
    one-step Bernoulli convolution induction on `M`. -/
private theorem binomW_central_moments_s27 (M P Q0 : Nat) :
    let D : Int := (P : Int) + (Q0 : Int)
    let y : Nat → Int := fun s => D * (s : Int) - (M : Int) * (P : Int)
    ((List.range (M + 1)).map (fun s => (binomW_s27 M P Q0 s : Int))).sum = D ^ M ∧
    ((List.range (M + 1)).map (fun s => (binomW_s27 M P Q0 s : Int) * y s)).sum = 0 ∧
    ((List.range (M + 1)).map (fun s => (binomW_s27 M P Q0 s : Int) * (y s) ^ 2)).sum =
      (M : Int) * (P : Int) * (Q0 : Int) * D ^ M ∧
    ((List.range (M + 1)).map (fun s => (binomW_s27 M P Q0 s : Int) * (y s) ^ 4)).sum =
      (M : Int) * (P : Int) * (Q0 : Int) * ((3 * (M : Int) - 6) * (P : Int) * (Q0 : Int) + D ^ 2) * D ^ M := by
  intro D
  induction M with
  | zero =>
    rw [show List.range (0 + 1) = [0] by rfl]
    simp [binomW_s27, binCoeff_zero_s27, int_pow_zero_s27, int_pow_two_s27, int_pow_four_s27]
  | succ M ih =>
    obtain ⟨ih0, ih1, ih2, ih4⟩ := ih
    let yM : Nat → Int := fun s => D * (s : Int) - (M : Int) * (P : Int)
    let yS : Nat → Int := fun s => D * (s : Int) - ((M + 1 : Nat) : Int) * (P : Int)
    have hy0 : ∀ s, yS s = yM s - (P : Int) := fun s => by
      dsimp [yS, yM]
      rw [Int.natCast_add M 1, Int.natCast_one, Int.add_mul (M : Int) 1 (P : Int), Int.one_mul]; omega
    have hy1 : ∀ s, yS (s + 1) = yM s + (Q0 : Int) := fun s => by
      dsimp [yS, yM, D]
      rw [Int.natCast_add M 1, Int.natCast_add s 1, Int.natCast_one,
          Int.mul_add ((P : Int) + (Q0 : Int)) (s : Int) 1,
          Int.add_mul (M : Int) 1 (P : Int), Int.mul_one, Int.one_mul]; omega
    have hstep : ∀ (g : Int → Int),
        ((List.range (M + 2)).map (fun s => (binomW_s27 (M + 1) P Q0 s : Int) * g (yS s))).sum =
        ((List.range (M + 1)).map (fun s => (binomW_s27 M P Q0 s : Int) *
          ((Q0 : Int) * g (yM s - (P : Int)) + (P : Int) * g (yM s + (Q0 : Int))))).sum := by
      intro g
      rw [binomW_succ_sum_s27 M P Q0 (fun s => g (yS s)),
          ← list_sum_map_mul_left_int_s27 (Q0 : Int), ← list_sum_map_mul_left_int_s27 (P : Int),
          ← list_sum_map_add_int_s27]
      apply congrArg List.sum; apply List.map_congr_left; intro s _
      rw [hy0 s, hy1 s, Int.mul_add]; congr 1 <;> ac_rfl
    have h0 : ((List.range (M + 2)).map (fun s => (binomW_s27 (M + 1) P Q0 s : Int))).sum = D ^ (M + 1) := by
      have h1 := hstep (fun _ => 1)
      simp only [Int.mul_one] at h1
      rw [h1]
      have hmap : (List.range (M + 1)).map (fun s => (binomW_s27 M P Q0 s : Int) * ((Q0 : Int) + (P : Int))) =
          (List.range (M + 1)).map (fun s => D * (binomW_s27 M P Q0 s : Int)) :=
        List.map_congr_left fun s _ => by dsimp [D]; rw [Int.mul_comm, Int.add_comm]
      rw [hmap, list_sum_map_mul_left_int_s27, ih0, int_pow_succ_s27, Int.mul_comm]
    have h1 : ((List.range (M + 2)).map (fun s => (binomW_s27 (M + 1) P Q0 s : Int) * yS s)).sum = 0 := by
      have hs := hstep id; dsimp only [id] at hs; rw [hs]
      have hmap : (List.range (M + 1)).map (fun s => (binomW_s27 M P Q0 s : Int) *
          ((Q0 : Int) * (yM s - (P : Int)) + (P : Int) * (yM s + (Q0 : Int)))) =
          (List.range (M + 1)).map (fun s => D * ((binomW_s27 M P Q0 s : Int) * yM s)) :=
        List.map_congr_left fun s _ => by
          have hid : (Q0 : Int) * (yM s - (P : Int)) + (P : Int) * (yM s + (Q0 : Int)) = D * yM s := by
            dsimp [D]; rw [Int.mul_sub, Int.mul_add, Int.add_mul, Int.mul_comm (Q0 : Int) (P : Int)]; omega
          rw [hid]; ac_rfl
      rw [hmap, list_sum_map_mul_left_int_s27, ih1, Int.mul_zero]
    have h2 : ((List.range (M + 2)).map (fun s => (binomW_s27 (M + 1) P Q0 s : Int) * (yS s) ^ 2)).sum =
        ((M + 1 : Nat) : Int) * (P : Int) * (Q0 : Int) * D ^ (M + 1) := by
      have hs := hstep (fun z => z ^ 2); dsimp only at hs; rw [hs]
      have halg : ∀ z : Int, (Q0 : Int) * (z - (P : Int)) ^ 2 + (P : Int) * (z + (Q0 : Int)) ^ 2 =
          D * z ^ 2 + (P : Int) * (Q0 : Int) * D := by
        intro z
        have e1 : (z - (P : Int)) ^ 2 = z ^ 2 - 2 * (P : Int) * z + (P : Int) * (P : Int) := by
          rw [int_pow_two_s27 (z - (P : Int)), int_pow_two_s27 z, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm z (P : Int)]
          have h2p : 2 * (P : Int) * z = 2 * ((P : Int) * z) := by ac_rfl
          omega
        have e2 : (z + (Q0 : Int)) ^ 2 = z ^ 2 + 2 * (Q0 : Int) * z + (Q0 : Int) * (Q0 : Int) := by
          rw [int_pow_two_s27 (z + (Q0 : Int)), int_pow_two_s27 z, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm z (Q0 : Int)]
          have h2q : 2 * (Q0 : Int) * z = 2 * ((Q0 : Int) * z) := by ac_rfl
          omega
        rw [e1, e2]; dsimp [D]
        rw [Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add]
        have c1 : (Q0 : Int) * (2 * (P : Int) * z) = (P : Int) * (2 * (Q0 : Int) * z) := by ac_rfl
        have c2 : (Q0 : Int) * ((P : Int) * (P : Int)) = (P : Int) * (Q0 : Int) * (P : Int) := by ac_rfl
        have c3 : (P : Int) * ((Q0 : Int) * (Q0 : Int)) = (P : Int) * (Q0 : Int) * (Q0 : Int) := by ac_rfl
        rw [c1, c2, c3]; omega
      have hmap : (List.range (M + 1)).map (fun s => (binomW_s27 M P Q0 s : Int) *
          ((Q0 : Int) * (yM s - (P : Int)) ^ 2 + (P : Int) * (yM s + (Q0 : Int)) ^ 2)) =
          (List.range (M + 1)).map (fun s =>
            D * ((binomW_s27 M P Q0 s : Int) * (yM s) ^ 2) +
            ((P : Int) * (Q0 : Int) * D) * (binomW_s27 M P Q0 s : Int)) :=
        List.map_congr_left fun s _ => by rw [halg (yM s), Int.mul_add]; congr 1 <;> ac_rfl
      rw [hmap, list_sum_map_add_int_s27, list_sum_map_mul_left_int_s27, list_sum_map_mul_left_int_s27, ih2, ih0]
      rw [Int.natCast_add M 1, Int.natCast_one, int_pow_succ_s27 D M,
          Int.add_mul (M : Int) 1 (P : Int), Int.one_mul,
          Int.add_mul ((M : Int) * (P : Int)) (P : Int) (Q0 : Int),
          Int.add_mul ((M : Int) * (P : Int) * (Q0 : Int)) ((P : Int) * (Q0 : Int)) (D ^ M * D)]
      have a1 : D * ((M : Int) * (P : Int) * (Q0 : Int) * D ^ M) = (M : Int) * (P : Int) * (Q0 : Int) * (D ^ M * D) := by ac_rfl
      have a2 : (P : Int) * (Q0 : Int) * D * D ^ M = (P : Int) * (Q0 : Int) * (D ^ M * D) := by ac_rfl
      rw [a1, a2]
    have h4 : ((List.range (M + 2)).map (fun s => (binomW_s27 (M + 1) P Q0 s : Int) * (yS s) ^ 4)).sum =
        ((M + 1 : Nat) : Int) * (P : Int) * (Q0 : Int) *
          ((3 * ((M + 1 : Nat) : Int) - 6) * (P : Int) * (Q0 : Int) + D ^ 2) * D ^ (M + 1) := by
      have hs := hstep (fun z => z ^ 4); dsimp only at hs; rw [hs]
      have halg4 : ∀ z : Int, (Q0 : Int) * (z - (P : Int)) ^ 4 + (P : Int) * (z + (Q0 : Int)) ^ 4 =
          D * z ^ 4 + (6 * (P : Int) * (Q0 : Int) * D) * z ^ 2 +
          (4 * (P : Int) * (Q0 : Int) * ((Q0 : Int) - (P : Int)) * D) * z +
          (P : Int) * (Q0 : Int) * D * (D ^ 2 - 3 * (P : Int) * (Q0 : Int)) := by
        intro z
        have hp4 : ∀ a b : Int, (a + b) ^ 4 = a ^ 4 + 4 * a ^ 3 * b + 6 * a ^ 2 * b ^ 2 + 4 * a * b ^ 3 + b ^ 4 := by
          intro a b
          have h2a : (a + b) ^ 2 = a * a + 2 * (a * b) + b * b := by
            rw [int_pow_two_s27 (a + b), Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]; omega
          have h4a : (a + b) ^ 4 = (a + b) ^ 2 * (a + b) ^ 2 := by
            rw [show (4 : Nat) = 2 + 2 by rfl, int_pow_add_s27 (a + b) 2 2]
          rw [h4a, h2a]
          have p4a : a ^ 4 = a * a * (a * a) := int_pow_four_s27 a
          have p4b : b ^ 4 = b * b * (b * b) := int_pow_four_s27 b
          have p3a : 4 * a ^ 3 * b = 4 * (a * a * (a * b)) := by rw [int_pow_three_s27]; ac_rfl
          have p3b : 4 * a * b ^ 3 = 4 * (a * b * (b * b)) := by rw [int_pow_three_s27]; ac_rfl
          have p22 : 6 * a ^ 2 * b ^ 2 = 6 * (a * a * (b * b)) := by rw [int_pow_two_s27 a, int_pow_two_s27 b]; ac_rfl
          have p2ab : (a * b) * (a * b) = a * a * (b * b) := by ac_rfl
          rw [p4a, p4b, p3a, p3b, p22]
          rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
              Int.mul_add, Int.mul_add]
          have c1 : a * a * (2 * (a * b)) = 2 * (a * a * (a * b)) := by ac_rfl
          have c2 : 2 * (a * b) * (a * a) = 2 * (a * a * (a * b)) := by ac_rfl
          have c3 : 2 * (a * b) * (2 * (a * b)) = 4 * (a * a * (b * b)) := by
            calc 2 * (a * b) * (2 * (a * b)) = 4 * ((a * b) * (a * b)) := by rw [show (4 : Int) = 2 * 2 by rfl]; ac_rfl
              _ = 4 * (a * a * (b * b)) := by rw [p2ab]
          have c4 : b * b * (a * a) = a * a * (b * b) := by ac_rfl
          have c5 : 2 * (a * b) * (b * b) = 2 * (a * b * (b * b)) := by ac_rfl
          have c6 : b * b * (2 * (a * b)) = 2 * (a * b * (b * b)) := by ac_rfl
          rw [c1, c2, c3, c4, c5, c6]; omega
        have e1 : (z - (P : Int)) ^ 4 = z ^ 4 - 4 * z ^ 3 * (P : Int) + 6 * z ^ 2 * (P : Int) ^ 2 -
            4 * z * (P : Int) ^ 3 + (P : Int) ^ 4 := by
          have := hp4 z (-(P : Int))
          rw [show z + -(P : Int) = z - (P : Int) by omega] at this
          rw [this]
          have n2 : (-(P : Int)) ^ 2 = (P : Int) ^ 2 := by rw [int_pow_two_s27 (-(P : Int)), int_pow_two_s27 (P : Int), Int.neg_mul_neg]
          have n3 : (-(P : Int)) ^ 3 = -((P : Int) ^ 3) := by
            rw [int_pow_succ_s27 (-(P : Int)) 2, int_pow_succ_s27 (P : Int) 2, n2, Int.mul_neg]
          have n4 : (-(P : Int)) ^ 4 = (P : Int) ^ 4 := by
            rw [int_pow_succ_s27 (-(P : Int)) 3, int_pow_succ_s27 (P : Int) 3, n3, Int.neg_mul_neg]
          rw [n2, n3, n4, Int.mul_neg, Int.mul_neg]; omega
        have e2 := hp4 z (Q0 : Int)
        rw [e1, e2]
        have hDsq : D * (D ^ 2 - 3 * (P : Int) * (Q0 : Int)) = (P : Int) ^ 3 + (Q0 : Int) ^ 3 := by
          have hd2 : D ^ 2 = (P : Int) ^ 2 + 2 * (P : Int) * (Q0 : Int) + (Q0 : Int) ^ 2 := by
            dsimp [D]; rw [int_pow_two_s27 ((P : Int) + (Q0 : Int)), int_pow_two_s27 (P : Int), int_pow_two_s27 (Q0 : Int),
              Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (Q0 : Int) (P : Int)]
            have : 2 * (P : Int) * (Q0 : Int) = 2 * ((P : Int) * (Q0 : Int)) := by ac_rfl
            omega
          rw [hd2]; dsimp [D]
          have h2pq : 2 * (P : Int) * (Q0 : Int) = 2 * ((P : Int) * (Q0 : Int)) := by ac_rfl
          have h3pq : 3 * (P : Int) * (Q0 : Int) = 3 * ((P : Int) * (Q0 : Int)) := by ac_rfl
          rw [show (P : Int) ^ 2 + 2 * (P : Int) * (Q0 : Int) + (Q0 : Int) ^ 2 - 3 * (P : Int) * (Q0 : Int) =
            (P : Int) ^ 2 - (P : Int) * (Q0 : Int) + (Q0 : Int) ^ 2 by omega]
          rw [Int.add_mul, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub]
          have q1 : (P : Int) * (P : Int) ^ 2 = (P : Int) ^ 3 := by rw [int_pow_succ_s27 (P : Int) 2, Int.mul_comm]
          have q2 : (Q0 : Int) * (Q0 : Int) ^ 2 = (Q0 : Int) ^ 3 := by rw [int_pow_succ_s27 (Q0 : Int) 2, Int.mul_comm]
          have q3 : (P : Int) * ((P : Int) * (Q0 : Int)) = (Q0 : Int) * (P : Int) ^ 2 := by rw [int_pow_two_s27 (P : Int)]; ac_rfl
          have q4 : (P : Int) * (Q0 : Int) ^ 2 = (Q0 : Int) * ((P : Int) * (Q0 : Int)) := by rw [int_pow_two_s27 (Q0 : Int)]; ac_rfl
          rw [q1, q2, q3, q4]; omega
        have hdiff : ((Q0 : Int) - (P : Int)) * D = (Q0 : Int) ^ 2 - (P : Int) ^ 2 := by
          dsimp [D]; rw [Int.sub_mul, Int.mul_add, Int.mul_add, int_pow_two_s27 (Q0 : Int), int_pow_two_s27 (P : Int),
            Int.mul_comm (Q0 : Int) (P : Int)]; omega
        have hPQD4 : (P : Int) * (Q0 : Int) * D * (D ^ 2 - 3 * (P : Int) * (Q0 : Int)) =
            (Q0 : Int) * (P : Int) ^ 4 + (P : Int) * (Q0 : Int) ^ 4 := by
          rw [Int.mul_assoc ((P : Int) * (Q0 : Int)), hDsq, Int.mul_add]
          have a1 : (P : Int) * (Q0 : Int) * (P : Int) ^ 3 = (Q0 : Int) * (P : Int) ^ 4 := by
            rw [int_pow_succ_s27 (P : Int) 3]; ac_rfl
          have a2 : (P : Int) * (Q0 : Int) * (Q0 : Int) ^ 3 = (P : Int) * (Q0 : Int) ^ 4 := by
            rw [int_pow_succ_s27 (Q0 : Int) 3]; ac_rfl
          rw [a1, a2]
        have hPQD2 : 6 * (P : Int) * (Q0 : Int) * D * z ^ 2 =
            (Q0 : Int) * (6 * z ^ 2 * (P : Int) ^ 2) + (P : Int) * (6 * z ^ 2 * (Q0 : Int) ^ 2) := by
          dsimp [D]; rw [Int.mul_add, Int.add_mul, int_pow_two_s27 (P : Int), int_pow_two_s27 (Q0 : Int)]
          have a1 : 6 * (P : Int) * (Q0 : Int) * (P : Int) * z ^ 2 = (Q0 : Int) * (6 * z ^ 2 * ((P : Int) * (P : Int))) := by ac_rfl
          have a2 : 6 * (P : Int) * (Q0 : Int) * (Q0 : Int) * z ^ 2 = (P : Int) * (6 * z ^ 2 * ((Q0 : Int) * (Q0 : Int))) := by ac_rfl
          rw [a1, a2]
        have hPQD1 : 4 * (P : Int) * (Q0 : Int) * ((Q0 : Int) - (P : Int)) * D * z =
            (P : Int) * (4 * z * (Q0 : Int) ^ 3) - (Q0 : Int) * (4 * z * (P : Int) ^ 3) := by
          rw [show 4 * (P : Int) * (Q0 : Int) * ((Q0 : Int) - (P : Int)) * D * z =
            4 * (P : Int) * (Q0 : Int) * (((Q0 : Int) - (P : Int)) * D) * z by ac_rfl,
            hdiff, Int.mul_sub, Int.sub_mul]
          have a1 : 4 * (P : Int) * (Q0 : Int) * (Q0 : Int) ^ 2 * z = (P : Int) * (4 * z * (Q0 : Int) ^ 3) := by
            rw [int_pow_succ_s27 (Q0 : Int) 2]; ac_rfl
          have a2 : 4 * (P : Int) * (Q0 : Int) * (P : Int) ^ 2 * z = (Q0 : Int) * (4 * z * (P : Int) ^ 3) := by
            rw [int_pow_succ_s27 (P : Int) 2]; ac_rfl
          rw [a1, a2]
        rw [hPQD4, hPQD2, hPQD1]
        dsimp [D]
        rw [Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub,
            Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.add_mul]
        have c3 : (Q0 : Int) * (4 * z ^ 3 * (P : Int)) = (P : Int) * (4 * z ^ 3 * (Q0 : Int)) := by ac_rfl
        rw [c3]; omega
      have hmap4 : (List.range (M + 1)).map (fun s => (binomW_s27 M P Q0 s : Int) *
          ((Q0 : Int) * (yM s - (P : Int)) ^ 4 + (P : Int) * (yM s + (Q0 : Int)) ^ 4)) =
          (List.range (M + 1)).map (fun s =>
            (D * ((binomW_s27 M P Q0 s : Int) * (yM s) ^ 4) +
             (6 * (P : Int) * (Q0 : Int) * D) * ((binomW_s27 M P Q0 s : Int) * (yM s) ^ 2)) +
            ((4 * (P : Int) * (Q0 : Int) * ((Q0 : Int) - (P : Int)) * D) * ((binomW_s27 M P Q0 s : Int) * yM s) +
             ((P : Int) * (Q0 : Int) * D * (D ^ 2 - 3 * (P : Int) * (Q0 : Int))) * (binomW_s27 M P Q0 s : Int))) :=
        List.map_congr_left fun s _ => by
          rw [halg4 (yM s), Int.mul_add, Int.mul_add, Int.mul_add]
          have a1 : (binomW_s27 M P Q0 s : Int) * (D * yM s ^ 4) = D * ((binomW_s27 M P Q0 s : Int) * yM s ^ 4) := by ac_rfl
          have a2 : (binomW_s27 M P Q0 s : Int) * (6 * (P : Int) * (Q0 : Int) * D * yM s ^ 2) =
            6 * (P : Int) * (Q0 : Int) * D * ((binomW_s27 M P Q0 s : Int) * yM s ^ 2) := by ac_rfl
          have a3 : (binomW_s27 M P Q0 s : Int) * (4 * (P : Int) * (Q0 : Int) * ((Q0 : Int) - (P : Int)) * D * yM s) =
            4 * (P : Int) * (Q0 : Int) * ((Q0 : Int) - (P : Int)) * D * ((binomW_s27 M P Q0 s : Int) * yM s) := by ac_rfl
          have a4 : (binomW_s27 M P Q0 s : Int) * ((P : Int) * (Q0 : Int) * D * (D ^ 2 - 3 * (P : Int) * (Q0 : Int))) =
            (P : Int) * (Q0 : Int) * D * (D ^ 2 - 3 * (P : Int) * (Q0 : Int)) * (binomW_s27 M P Q0 s : Int) := by ac_rfl
          rw [a1, a2, a3, a4]; omega
      rw [hmap4, list_sum_map_add_int_s27, list_sum_map_add_int_s27, list_sum_map_add_int_s27,
          list_sum_map_mul_left_int_s27, list_sum_map_mul_left_int_s27,
          list_sum_map_mul_left_int_s27, list_sum_map_mul_left_int_s27,
          ih4, ih2, ih1, ih0, Int.mul_zero, Int.zero_add]
      let PQ := (P : Int) * (Q0 : Int)
      have hLHS : D * ((M : Int) * (P : Int) * (Q0 : Int) * ((3 * (M : Int) - 6) * (P : Int) * (Q0 : Int) + D ^ 2) * D ^ M) +
          6 * (P : Int) * (Q0 : Int) * D * ((M : Int) * (P : Int) * (Q0 : Int) * D ^ M) +
          (P : Int) * (Q0 : Int) * D * (D ^ 2 - 3 * (P : Int) * (Q0 : Int)) * D ^ M =
          PQ * D ^ (M + 1) * (((M : Int) * ((3 * (M : Int) - 6) * PQ + D ^ 2) + 6 * (M : Int) * PQ) + (D ^ 2 - 3 * PQ)) := by
        rw [int_pow_succ_s27 D M]; dsimp [PQ]
        rw [Int.mul_add ((P : Int) * (Q0 : Int) * (D ^ M * D)),
            Int.mul_add ((P : Int) * (Q0 : Int) * (D ^ M * D))]
        have t1 : D * ((M : Int) * (P : Int) * (Q0 : Int) * ((3 * (M : Int) - 6) * (P : Int) * (Q0 : Int) + D ^ 2) * D ^ M) =
            (P : Int) * (Q0 : Int) * (D ^ M * D) * ((M : Int) * ((3 * (M : Int) - 6) * ((P : Int) * (Q0 : Int)) + D ^ 2)) := by
          have : (3 * (M : Int) - 6) * (P : Int) * (Q0 : Int) = (3 * (M : Int) - 6) * ((P : Int) * (Q0 : Int)) := by ac_rfl
          rw [this]; ac_rfl
        have t2 : 6 * (P : Int) * (Q0 : Int) * D * ((M : Int) * (P : Int) * (Q0 : Int) * D ^ M) =
            (P : Int) * (Q0 : Int) * (D ^ M * D) * (6 * (M : Int) * ((P : Int) * (Q0 : Int))) := by ac_rfl
        have t3 : (P : Int) * (Q0 : Int) * D * (D ^ 2 - 3 * (P : Int) * (Q0 : Int)) * D ^ M =
            (P : Int) * (Q0 : Int) * (D ^ M * D) * (D ^ 2 - 3 * ((P : Int) * (Q0 : Int))) := by
          have : 3 * (P : Int) * (Q0 : Int) = 3 * ((P : Int) * (Q0 : Int)) := by ac_rfl
          rw [this]; ac_rfl
        rw [t1, t2, t3]
      rw [hLHS]
      have hmid : ((M : Int) * ((3 * (M : Int) - 6) * PQ + D ^ 2) + 6 * (M : Int) * PQ) + (D ^ 2 - 3 * PQ) =
          ((M + 1 : Nat) : Int) * ((3 * ((M + 1 : Nat) : Int) - 6) * PQ + D ^ 2) := by
        rw [Int.natCast_add M 1, Int.natCast_one]
        have hL1 : (M : Int) * ((3 * (M : Int) - 6) * PQ + D ^ 2) =
            3 * ((M : Int) * (M : Int) * PQ) - 6 * ((M : Int) * PQ) + (M : Int) * D ^ 2 := by
          rw [Int.mul_add, Int.sub_mul, Int.mul_sub]
          have a1 : (M : Int) * (3 * (M : Int) * PQ) = 3 * ((M : Int) * (M : Int) * PQ) := by ac_rfl
          have a2 : (M : Int) * (6 * PQ) = 6 * ((M : Int) * PQ) := by ac_rfl
          rw [a1, a2]
        have hR1 : ((M : Int) + 1) * ((3 * ((M : Int) + 1) - 6) * PQ + D ^ 2) =
            3 * ((M : Int) * (M : Int) * PQ) - 3 * PQ + (M : Int) * D ^ 2 + D ^ 2 := by
          rw [show 3 * ((M : Int) + 1) - 6 = 3 * (M : Int) - 3 by omega,
              Int.add_mul (M : Int) 1, Int.one_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
          have a1 : (M : Int) * (3 * (M : Int) * PQ) = 3 * ((M : Int) * (M : Int) * PQ) := by ac_rfl
          have a2 : (M : Int) * (3 * PQ) = 3 * ((M : Int) * PQ) := by ac_rfl
          have a3 : 3 * (M : Int) * PQ = 3 * ((M : Int) * PQ) := by ac_rfl
          rw [a1, a2, a3]; omega
        have h6 : 6 * (M : Int) * PQ = 6 * ((M : Int) * PQ) := by ac_rfl
        rw [hL1, hR1, h6]; omega
      rw [hmid]; dsimp [PQ]
      have hfin : (P : Int) * (Q0 : Int) * D ^ (M + 1) *
          (((M + 1 : Nat) : Int) * ((3 * ((M + 1 : Nat) : Int) - 6) * ((P : Int) * (Q0 : Int)) + D ^ 2)) =
          ((M + 1 : Nat) : Int) * (P : Int) * (Q0 : Int) *
          ((3 * ((M + 1 : Nat) : Int) - 6) * (P : Int) * (Q0 : Int) + D ^ 2) * D ^ (M + 1) := by
        have : (3 * ((M + 1 : Nat) : Int) - 6) * ((P : Int) * (Q0 : Int)) =
          (3 * ((M + 1 : Nat) : Int) - 6) * (P : Int) * (Q0 : Int) := by ac_rfl
        rw [this]; ac_rfl
      exact hfin
    exact ⟨h0, h1, h2, h4⟩

/-- Pure-`Int` weighted Cauchy–Schwarz inequality (`w x ≥ 0`). -/
private theorem weighted_cs_int_s27 {α : Type} (l : List α) (w a b : α → Int)
    (hw : ∀ x ∈ l, 0 ≤ w x) :
    ((l.map (fun x => w x * a x * b x)).sum) ^ 2 ≤
      (l.map (fun x => w x * (a x) ^ 2)).sum * (l.map (fun x => w x * (b x) ^ 2)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hwx : 0 ≤ w x := hw x (by simp)
    have hih := ih (fun y hy => hw y (by simp [hy]))
    let S := (xs.map (fun y => w y * a y * b y)).sum
    let A := (xs.map (fun y => w y * (a y) ^ 2)).sum
    let B := (xs.map (fun y => w y * (b y) ^ 2)).sum
    have hcross : 2 * ((w x * a x * b x) * S) ≤ (w x * (a x) ^ 2) * B + (w x * (b x) ^ 2) * A := by
      have hterm : ∀ y ∈ xs,
          2 * (w x * a x * b x * (w y * a y * b y)) ≤
            w x * (a x) ^ 2 * (w y * (b y) ^ 2) + w x * (b x) ^ 2 * (w y * (a y) ^ 2) := by
        intro y hy
        have hwy : 0 ≤ w y := hw y (by simp [hy])
        have hsq : 0 ≤ (a x * b y - b x * a y) ^ 2 := by
          rw [int_pow_two_s27]; exact int_mul_self_nonneg_s27 _
        have hmul := Int.mul_nonneg (Int.mul_nonneg hwx hwy) hsq
        have hid : w x * w y * (a x * b y - b x * a y) ^ 2 =
            w x * (a x) ^ 2 * (w y * (b y) ^ 2) + w x * (b x) ^ 2 * (w y * (a y) ^ 2) -
            2 * (w x * a x * b x * (w y * a y * b y)) := by
          have hdiff_sq : ∀ u v : Int, (u - v) ^ 2 = u * u + v * v - 2 * (u * v) := fun u v => by
            rw [int_pow_two_s27 (u - v), Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm v u]; omega
          rw [hdiff_sq, int_pow_two_s27 (a x), int_pow_two_s27 (b y),
              int_pow_two_s27 (b x), int_pow_two_s27 (a y),
              Int.mul_sub, Int.mul_add]
          have t1 : w x * w y * (a x * b y * (a x * b y)) = w x * (a x * a x) * (w y * (b y * b y)) := by ac_rfl
          have t2 : w x * w y * (b x * a y * (b x * a y)) = w x * (b x * b x) * (w y * (a y * a y)) := by ac_rfl
          have t3 : w x * w y * (2 * (a x * b y * (b x * a y))) = 2 * (w x * a x * b x * (w y * a y * b y)) := by ac_rfl
          rw [t1, t2, t3]
        omega
      have hsum := list_sum_map_le_int_s27 xs
        (fun y => 2 * (w x * a x * b x * (w y * a y * b y)))
        (fun y => w x * (a x) ^ 2 * (w y * (b y) ^ 2) + w x * (b x) ^ 2 * (w y * (a y) ^ 2)) hterm
      rw [list_sum_map_mul_left_int_s27 2, list_sum_map_mul_left_int_s27 (w x * a x * b x),
          list_sum_map_add_int_s27, list_sum_map_mul_left_int_s27 (w x * (a x) ^ 2),
          list_sum_map_mul_left_int_s27 (w x * (b x) ^ 2)] at hsum
      exact hsum
    have hdiag : (w x * a x * b x) ^ 2 = (w x * (a x) ^ 2) * (w x * (b x) ^ 2) := by
      rw [int_pow_two_s27 (w x * a x * b x), int_pow_two_s27 (a x), int_pow_two_s27 (b x)]; ac_rfl
    simp only [List.map_cons, List.sum_cons]
    change (w x * a x * b x + S) ^ 2 ≤ (w x * (a x) ^ 2 + A) * (w x * (b x) ^ 2 + B)
    change S ^ 2 ≤ A * B at hih
    rw [int_pow_two_s27, Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add]
    have hS2 : S * S = S ^ 2 := (int_pow_two_s27 S).symm
    have hwx2 : w x * a x * b x * (w x * a x * b x) = (w x * a x * b x) ^ 2 := (int_pow_two_s27 _).symm
    have hcomm : S * (w x * a x * b x) = w x * a x * b x * S := Int.mul_comm _ _
    have hcomm2 : A * (w x * (b x) ^ 2) = w x * (b x) ^ 2 * A := Int.mul_comm _ _
    have h2S : w x * a x * b x * S + w x * a x * b x * S = 2 * ((w x * a x * b x) * S) := by omega
    rw [hS2, hwx2, hdiag, hcomm, hcomm2]
    omega

/-- **Two-Sided 4th-Moment Binomial Step Mass (`binomW_two_sided_mass_s27`, Tier 1)**:
    For `M ≥ 900`, `2 * D ≤ 5 * P`, `10 * P ≤ 7 * D` (`D = P + Q0 > 0`), and `B := 2 * (natSqrt M + 1)`,
    BOTH the nonnegative-deviation slice `0 ≤ D * s - M * P ≤ D * B` AND the nonpositive-deviation slice
    `-D * B ≤ D * s - M * P ≤ 0` carry at least `1/24` of the total binomial mass `D ^ M`. -/
private theorem binomW_two_sided_mass_s27 (M P Q0 : Nat)
    (hM : 900 ≤ M) (hD_pos : 1 ≤ P + Q0)
    (hP_lo : 2 * (P + Q0) ≤ 5 * P) (hP_hi : 10 * P ≤ 7 * (P + Q0)) :
    let D := P + Q0
    let B := 2 * (natSqrt M + 1)
    let Wpos := ((List.range (M + 1)).filter (fun s => decide (M * P ≤ D * s ∧ D * s ≤ M * P + D * B))).map
      (binomW_s27 M P Q0) |>.sum
    let Wneg := ((List.range (M + 1)).filter (fun s => decide (D * s ≤ M * P ∧ M * P ≤ D * s + D * B))).map
      (binomW_s27 M P Q0) |>.sum
    D ^ M ≤ 24 * Wpos ∧ D ^ M ≤ 24 * Wneg := by
  intro D B Wpos Wneg
  have hQ0_pos : 1 ≤ Q0 := by omega
  have hP_pos : 1 ≤ P := by omega
  let DI : Int := (P : Int) + (Q0 : Int)
  have hDI_eq : DI = (D : Int) := by dsimp [DI, D]; omega
  let y : Nat → Int := fun s => DI * (s : Int) - (M : Int) * (P : Int)
  let ay : Nat → Int := fun s => if 0 ≤ y s then y s else -(y s)
  have hay_nn : ∀ s, 0 ≤ ay s := fun s => by dsimp [ay]; split <;> omega
  have hay_sq : ∀ s, (ay s) ^ 2 = (y s) ^ 2 := fun s => by
    dsimp [ay]; split
    · rfl
    · rw [int_pow_two_s27, int_pow_two_s27, Int.neg_mul_neg]
  have h5PQ : (D : Int) ^ 2 ≤ 5 * (P : Int) * (Q0 : Int) := by
    have hfac : 0 ≤ (7 * (D : Int) - 10 * (P : Int)) * (10 * (P : Int) - 3 * (D : Int)) :=
      Int.mul_nonneg (by dsimp [D]; omega) (by dsimp [D]; omega)
    have hexp : (7 * (D : Int) - 10 * (P : Int)) * (10 * (P : Int) - 3 * (D : Int)) =
        100 * (P : Int) * (Q0 : Int) - 21 * (D : Int) ^ 2 := by
      have hQ : (Q0 : Int) = (D : Int) - (P : Int) := by dsimp [D]; omega
      rw [hQ, int_pow_two_s27, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
      have a1 : 7 * (D : Int) * (10 * (P : Int)) = 70 * ((P : Int) * (D : Int)) := by ac_rfl
      have a2 : 7 * (D : Int) * (3 * (D : Int)) = 21 * ((D : Int) * (D : Int)) := by ac_rfl
      have a3 : 10 * (P : Int) * (10 * (P : Int)) = 100 * ((P : Int) * (P : Int)) := by ac_rfl
      have a4 : 10 * (P : Int) * (3 * (D : Int)) = 30 * ((P : Int) * (D : Int)) := by ac_rfl
      have a5 : 100 * (P : Int) * (D : Int) = 100 * ((P : Int) * (D : Int)) := by ac_rfl
      have a6 : 100 * (P : Int) * (P : Int) = 100 * ((P : Int) * (P : Int)) := by ac_rfl
      rw [a1, a2, a3, a4, a5, a6]; omega
    have hD2 : 21 * (D : Int) ^ 2 ≤ 100 * ((P : Int) * (Q0 : Int)) := by
      have : 100 * (P : Int) * (Q0 : Int) = 100 * ((P : Int) * (Q0 : Int)) := by ac_rfl
      omega
    have hf : 0 ≤ (P : Int) * (Q0 : Int) := Int.mul_nonneg (Int.ofNat_nonneg P) (Int.ofNat_nonneg Q0)
    have h5e : 5 * (P : Int) * (Q0 : Int) = 5 * ((P : Int) * (Q0 : Int)) := by ac_rfl
    omega
  have h4PQ : 4 * (P : Int) * (Q0 : Int) ≤ (D : Int) ^ 2 := by
    have hsq : 0 ≤ ((P : Int) - (Q0 : Int)) ^ 2 := by rw [int_pow_two_s27]; exact int_mul_self_nonneg_s27 _
    have hid : (D : Int) ^ 2 - 4 * (P : Int) * (Q0 : Int) = ((P : Int) - (Q0 : Int)) ^ 2 := by
      have hDI : (D : Int) = (P : Int) + (Q0 : Int) := by dsimp [D]; omega
      rw [hDI, int_pow_two_s27, int_pow_two_s27, Int.add_mul, Int.mul_add, Int.mul_add,
        Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (Q0 : Int) (P : Int)]
      have h4e : 4 * (P : Int) * (Q0 : Int) = 4 * ((P : Int) * (Q0 : Int)) := by ac_rfl
      omega
    omega
  obtain ⟨hm0, hm1, hm2, hm4⟩ := binomW_central_moments_s27 M P Q0
  let V : Int := (M : Int) * (P : Int) * (Q0 : Int)
  have hV_pos : 0 < V := Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
  have hDM_pos : 0 < DI ^ M := by
    rw [hDI_eq]; exact int_pow_pos_s27 (by dsimp [D]; omega) M
  let M1 := ((List.range (M + 1)).map (fun s => (binomW_s27 M P Q0 s : Int) * ay s)).sum
  let M2 := ((List.range (M + 1)).map (fun s => (binomW_s27 M P Q0 s : Int) * (y s) ^ 2)).sum
  let M3 := ((List.range (M + 1)).map (fun s => (binomW_s27 M P Q0 s : Int) * (ay s) ^ 3)).sum
  let M4 := ((List.range (M + 1)).map (fun s => (binomW_s27 M P Q0 s : Int) * (y s) ^ 4)).sum
  have hM2_eq : M2 = V * DI ^ M := hm2
  have hM4_le : M4 ≤ 3 * V ^ 2 * DI ^ M := by
    have hM4_eq : M4 = V * ((3 * (M : Int) - 6) * (P : Int) * (Q0 : Int) + DI ^ 2) * DI ^ M := hm4
    rw [hM4_eq]
    have h6PQ : DI ^ 2 ≤ 6 * (P : Int) * (Q0 : Int) := by
      rw [hDI_eq]
      have hnn := Int.mul_nonneg (Int.ofNat_nonneg P) (Int.ofNat_nonneg Q0)
      have e5 : 5 * (P : Int) * (Q0 : Int) = 5 * ((P : Int) * (Q0 : Int)) := by ac_rfl
      have e6 : 6 * (P : Int) * (Q0 : Int) = 6 * ((P : Int) * (Q0 : Int)) := by ac_rfl
      omega
    have hinner : (3 * (M : Int) - 6) * (P : Int) * (Q0 : Int) + DI ^ 2 ≤ 3 * V := by
      dsimp [V]; rw [Int.sub_mul, Int.sub_mul]
      have e1 : 3 * (M : Int) * (P : Int) * (Q0 : Int) = 3 * ((M : Int) * (P : Int) * (Q0 : Int)) := by ac_rfl
      omega
    have hfac := Int.mul_le_mul_of_nonneg_left hinner (Int.le_of_lt hV_pos)
    have hmul := Int.mul_le_mul_of_nonneg_right hfac (Int.le_of_lt hDM_pos)
    have hre : V * (3 * V) * DI ^ M = 3 * V ^ 2 * DI ^ M := by rw [int_pow_two_s27]; ac_rfl
    omega
  have hcs1 : M2 ^ 2 ≤ M1 * M3 := by
    have h := weighted_cs_int_s27 (List.range (M + 1))
      (fun s => (binomW_s27 M P Q0 s : Int) * ay s) (fun _ => 1) ay
      (fun s _ => Int.mul_nonneg (Int.ofNat_nonneg _) (hay_nn s))
    have eL : (List.range (M + 1)).map (fun s => (binomW_s27 M P Q0 s : Int) * ay s * 1 * ay s) =
        (List.range (M + 1)).map (fun s => (binomW_s27 M P Q0 s : Int) * (y s) ^ 2) :=
      List.map_congr_left fun s _ => by rw [Int.mul_one, Int.mul_assoc, ← int_pow_two_s27, hay_sq]
    have eR1 : (List.range (M + 1)).map (fun s => (binomW_s27 M P Q0 s : Int) * ay s * (1 : Int) ^ 2) =
        (List.range (M + 1)).map (fun s => (binomW_s27 M P Q0 s : Int) * ay s) :=
      List.map_congr_left fun s _ => by rw [int_pow_two_s27, Int.mul_one, Int.mul_one]
    have eR2 : (List.range (M + 1)).map (fun s => (binomW_s27 M P Q0 s : Int) * ay s * (ay s) ^ 2) =
        (List.range (M + 1)).map (fun s => (binomW_s27 M P Q0 s : Int) * (ay s) ^ 3) :=
      List.map_congr_left fun s _ => by rw [Int.mul_assoc, show (ay s) * (ay s) ^ 2 = (ay s) ^ 3 by rw [int_pow_succ_s27 (ay s) 2, Int.mul_comm]]
    rw [eL, eR1, eR2] at h; exact h
  have hcs2 : M3 ^ 2 ≤ M2 * M4 := by
    have h := weighted_cs_int_s27 (List.range (M + 1))
      (fun s => (binomW_s27 M P Q0 s : Int)) ay (fun s => (y s) ^ 2)
      (fun s _ => Int.ofNat_nonneg _)
    have eL : (List.range (M + 1)).map (fun s => (binomW_s27 M P Q0 s : Int) * ay s * (y s) ^ 2) =
        (List.range (M + 1)).map (fun s => (binomW_s27 M P Q0 s : Int) * (ay s) ^ 3) :=
      List.map_congr_left fun s _ => by
        rw [← hay_sq s, Int.mul_assoc, show ay s * (ay s) ^ 2 = (ay s) ^ 3 by rw [int_pow_succ_s27 (ay s) 2, Int.mul_comm]]
    have eR1 : (List.range (M + 1)).map (fun s => (binomW_s27 M P Q0 s : Int) * (ay s) ^ 2) =
        (List.range (M + 1)).map (fun s => (binomW_s27 M P Q0 s : Int) * (y s) ^ 2) :=
      List.map_congr_left fun s _ => by rw [hay_sq]
    have eR2 : (List.range (M + 1)).map (fun s => (binomW_s27 M P Q0 s : Int) * ((y s) ^ 2) ^ 2) =
        (List.range (M + 1)).map (fun s => (binomW_s27 M P Q0 s : Int) * (y s) ^ 4) :=
      List.map_congr_left fun s _ => by rw [← int_pow_mul_s27]
    rw [eL, eR1, eR2] at h; exact h
  have hM1_nn : 0 ≤ M1 := list_sum_map_nonneg_int_s27 _ _ (fun s _ => Int.mul_nonneg (Int.ofNat_nonneg _) (hay_nn s))
  have hM2_pos : 0 < M2 := by rw [hM2_eq]; exact Int.mul_pos hV_pos hDM_pos
  have hM1_sq : V * (DI ^ M) ^ 2 ≤ 3 * M1 ^ 2 := by
    have h4 : (M2 ^ 2) ^ 2 ≤ (M1 * M3) ^ 2 := by
      rw [int_pow_two_s27 (M2 ^ 2), int_pow_two_s27 (M1 * M3)]
      exact int_mul_le_mul_nonneg_s27 hcs1 hcs1 (int_pow_nonneg_s27 (Int.le_of_lt hM2_pos) 2) (int_pow_nonneg_s27 (Int.le_of_lt hM2_pos) 2)
    have h5 : (M1 * M3) ^ 2 ≤ M1 ^ 2 * (M2 * M4) := by
      rw [int_mul_pow_s27]; exact Int.mul_le_mul_of_nonneg_left hcs2 (int_pow_nonneg_s27 hM1_nn 2)
    have h6 : M2 * M2 ^ 3 ≤ M2 * (M1 ^ 2 * M4) := by
      have e1 : (M2 ^ 2) ^ 2 = M2 * M2 ^ 3 := by
        rw [← int_pow_mul_s27, show (2 * 2 : Nat) = 1 + 3 by rfl, int_pow_add_s27, int_pow_one_s27]
      have e2 : M1 ^ 2 * (M2 * M4) = M2 * (M1 ^ 2 * M4) := by ac_rfl
      omega
    have h7 : M2 ^ 3 ≤ M1 ^ 2 * M4 := Int.le_of_mul_le_mul_left h6 hM2_pos
    have h8 : M1 ^ 2 * M4 ≤ M1 ^ 2 * (3 * V ^ 2 * DI ^ M) :=
      Int.mul_le_mul_of_nonneg_left hM4_le (int_pow_nonneg_s27 hM1_nn 2)
    have h9 : (V ^ 2 * DI ^ M) * (V * (DI ^ M) ^ 2) ≤ (V ^ 2 * DI ^ M) * (3 * M1 ^ 2) := by
      have eL : (V ^ 2 * DI ^ M) * (V * (DI ^ M) ^ 2) = M2 ^ 3 := by
        rw [hM2_eq, int_mul_pow_s27 V (DI ^ M) 3, int_pow_succ_s27 V 2, int_pow_succ_s27 (DI ^ M) 2]; ac_rfl
      have eR : (V ^ 2 * DI ^ M) * (3 * M1 ^ 2) = M1 ^ 2 * (3 * V ^ 2 * DI ^ M) := by ac_rfl
      omega
    exact Int.le_of_mul_le_mul_left h9 (Int.mul_pos (int_pow_pos_s27 hV_pos 2) hDM_pos)
  let Spos := ((List.range (M + 1)).map (fun s => if 0 ≤ y s then (binomW_s27 M P Q0 s : Int) * y s else 0)).sum
  let Sneg := ((List.range (M + 1)).map (fun s => if y s < 0 then (binomW_s27 M P Q0 s : Int) * (-(y s)) else 0)).sum
  have hS_eq : Spos = Sneg ∧ M1 = 2 * Spos := by
    have hsum_add : Spos + Sneg = M1 := by
      dsimp [Spos, Sneg, M1]
      rw [← list_sum_map_add_int_s27]
      apply congrArg List.sum; apply List.map_congr_left; intro s _
      dsimp [ay]; split <;> split <;> omega
    have hsum_sub : Spos - Sneg = 0 := by
      rw [← hm1]; dsimp [Spos, Sneg]
      have hneg : -Sneg = ((List.range (M + 1)).map (fun s => if y s < 0 then (binomW_s27 M P Q0 s : Int) * y s else 0)).sum := by
        dsimp [Sneg]
        have := list_sum_map_mul_left_int_s27 (-1) (List.range (M + 1))
          (fun s => if y s < 0 then (binomW_s27 M P Q0 s : Int) * (-(y s)) else 0)
        have hneg1 : (-1 : Int) * ((List.range (M + 1)).map (fun s => if y s < 0 then (binomW_s27 M P Q0 s : Int) * (-(y s)) else 0)).sum =
            -((List.range (M + 1)).map (fun s => if y s < 0 then (binomW_s27 M P Q0 s : Int) * (-(y s)) else 0)).sum := by omega
        rw [hneg1] at this
        rw [← this]; apply congrArg List.sum; apply List.map_congr_left; intro s _
        split
        · rw [Int.mul_neg, Int.neg_mul, Int.one_mul, Int.neg_neg]
        · omega
      rw [show Spos - Sneg = Spos + -Sneg by omega, hneg, ← list_sum_map_add_int_s27]
      apply congrArg List.sum; apply List.map_congr_left; intro s _
      dsimp only [y, DI]; split <;> split <;> omega
    omega
  have hSpos_sq : V * (DI ^ M) ^ 2 ≤ 12 * Spos ^ 2 := by
    rw [hS_eq.2, int_mul_pow_s27] at hM1_sq
    have e12 : 3 * ((2 : Int) ^ 2 * Spos ^ 2) = 12 * Spos ^ 2 := by
      rw [show (2 : Int) ^ 2 = 4 by decide, show (12 : Int) = 3 * 4 by rfl]; ac_rfl
    omega
  let T : Int := (D : Int) * (B : Int)
  have hT_pos : 0 < T := Int.mul_pos (by omega) (by dsimp [B]; omega)
  have hB_sq_lo : 4 * M ≤ B * B := by
    have hsp := (natSqrt_spec M).2
    have h1 : M ≤ (natSqrt M + 1) * (natSqrt M + 1) := by rw [Nat.pow_two] at hsp; omega
    dsimp [B]
    have h2 : 2 * (natSqrt M + 1) * (2 * (natSqrt M + 1)) = 4 * ((natSqrt M + 1) * (natSqrt M + 1)) := by
      rw [show (4 : Nat) = 2 * 2 by rfl]; ac_rfl
    omega
  have hB_sq_hi : B * B ≤ 5 * M := by
    have hs30 : 30 ≤ natSqrt M := natSqrt_le_iff_s27.mpr (by omega)
    have hsp := (natSqrt_spec M).1; rw [Nat.pow_two] at hsp
    have h30 : 30 * (natSqrt M + 1) ≤ 31 * natSqrt M := by omega
    have hsq := Nat.mul_le_mul h30 h30
    have h900 : 900 * ((natSqrt M + 1) * (natSqrt M + 1)) ≤ 961 * (natSqrt M * natSqrt M) := by
      have e1 : 30 * (natSqrt M + 1) * (30 * (natSqrt M + 1)) = 900 * ((natSqrt M + 1) * (natSqrt M + 1)) := by
        rw [show (900 : Nat) = 30 * 30 by rfl]; ac_rfl
      have e2 : 31 * natSqrt M * (31 * natSqrt M) = 961 * (natSqrt M * natSqrt M) := by
        rw [show (961 : Nat) = 31 * 31 by rfl]; ac_rfl
      omega
    have hB4 : B * B = 4 * ((natSqrt M + 1) * (natSqrt M + 1)) := by
      dsimp [B]; rw [show (4 : Nat) = 2 * 2 by rfl]; ac_rfl
    omega
  have hT2_lo : 16 * V ≤ T ^ 2 := by
    have h1 : 4 * V ≤ (M : Int) * (D : Int) ^ 2 := by
      have := Int.mul_le_mul_of_nonneg_left h4PQ (Int.ofNat_nonneg M)
      dsimp [V]; have e : (M : Int) * (4 * (P : Int) * (Q0 : Int)) = 4 * ((M : Int) * (P : Int) * (Q0 : Int)) := by ac_rfl
      omega
    have h2 : 4 * ((M : Int) * (D : Int) ^ 2) ≤ T ^ 2 := by
      dsimp [T]; rw [int_mul_pow_s27]
      have hB2I : 4 * (M : Int) ≤ (B : Int) ^ 2 := by rw [int_pow_two_s27]; exact_mod_cast hB_sq_lo
      have := Int.mul_le_mul_of_nonneg_right hB2I (int_pow_nonneg_s27 (Int.ofNat_nonneg D) 2)
      have e : 4 * (M : Int) * (D : Int) ^ 2 = 4 * ((M : Int) * (D : Int) ^ 2) := by ac_rfl
      have e2 : (B : Int) ^ 2 * (D : Int) ^ 2 = (D : Int) ^ 2 * (B : Int) ^ 2 := Int.mul_comm _ _
      omega
    omega
  have hT2_hi : T ^ 2 ≤ 25 * V := by
    have h1 : (M : Int) * (D : Int) ^ 2 ≤ 5 * V := by
      have := Int.mul_le_mul_of_nonneg_left h5PQ (Int.ofNat_nonneg M)
      dsimp [V]; have e : (M : Int) * (5 * (P : Int) * (Q0 : Int)) = 5 * ((M : Int) * (P : Int) * (Q0 : Int)) := by ac_rfl
      omega
    have h2 : T ^ 2 ≤ 5 * ((M : Int) * (D : Int) ^ 2) := by
      dsimp [T]; rw [int_mul_pow_s27]
      have hB2I : (B : Int) ^ 2 ≤ 5 * (M : Int) := by rw [int_pow_two_s27]; exact_mod_cast hB_sq_hi
      have := Int.mul_le_mul_of_nonneg_right hB2I (int_pow_nonneg_s27 (Int.ofNat_nonneg D) 2)
      have e : 5 * (M : Int) * (D : Int) ^ 2 = 5 * ((M : Int) * (D : Int) ^ 2) := by ac_rfl
      have e2 : (B : Int) ^ 2 * (D : Int) ^ 2 = (D : Int) ^ 2 * (B : Int) ^ 2 := Int.mul_comm _ _
      omega
    omega
  have h48_ineq : (T ^ 4 + 72 * V ^ 2) ^ 2 ≤ 48 * V * T ^ 6 := by
    have hT4 : T ^ 4 = (T ^ 2) ^ 2 := by rw [← int_pow_mul_s27]
    have hT6 : T ^ 6 = (T ^ 2) ^ 3 := by rw [← int_pow_mul_s27]
    rw [hT4, hT6]
    let X := T ^ 2
    change (X ^ 2 + 72 * V ^ 2) ^ 2 ≤ 48 * V * X ^ 3
    have hXlo : 16 * V ≤ X := hT2_lo
    have hXhi : X ≤ 25 * V := hT2_hi
    have hXpos : 0 < X := by omega
    have h1 : 23 * V * X ^ 3 ≤ 48 * V * X ^ 3 - X ^ 4 := by
      have hm := Int.mul_le_mul_of_nonneg_right hXhi (int_pow_nonneg_s27 (Int.le_of_lt hXpos) 3)
      have e1 : X * X ^ 3 = X ^ 4 := by rw [int_pow_succ_s27 X 3, Int.mul_comm]
      have e2 : 25 * V * X ^ 3 = 25 * (V * X ^ 3) := by ac_rfl
      have e3 : 48 * V * X ^ 3 = 48 * (V * X ^ 3) := by ac_rfl
      have e4 : 23 * V * X ^ 3 = 23 * (V * X ^ 3) := by ac_rfl
      omega
    have h2 : 144 * V ^ 2 * X ^ 2 ≤ 9 * V * X ^ 3 := by
      have hm := Int.mul_le_mul_of_nonneg_right hXlo (Int.mul_nonneg (Int.le_of_lt hV_pos) (int_pow_nonneg_s27 (Int.le_of_lt hXpos) 2))
      have e1 : 16 * V * (V * X ^ 2) = 16 * (V ^ 2 * X ^ 2) := by rw [int_pow_two_s27 V]; ac_rfl
      have e2 : X * (V * X ^ 2) = V * X ^ 3 := by rw [int_pow_succ_s27 X 2]; ac_rfl
      have hm9 := Int.mul_le_mul_of_nonneg_left (by omega : 16 * (V ^ 2 * X ^ 2) ≤ V * X ^ 3) (by decide : (0 : Int) ≤ 9)
      have e3 : 9 * (16 * (V ^ 2 * X ^ 2)) = 144 * V ^ 2 * X ^ 2 := by rw [show (144 : Int) = 9 * 16 by rfl]; ac_rfl
      have e4 : 9 * (V * X ^ 3) = 9 * V * X ^ 3 := by ac_rfl
      omega
    have h3 : 5184 * V ^ 4 ≤ 2 * V * X ^ 3 := by
      have hc : (16 * V) ^ 3 ≤ X ^ 3 := by
        rw [int_pow_succ_s27 (16 * V) 2, int_pow_two_s27 (16 * V), int_pow_succ_s27 X 2, int_pow_two_s27 X]
        have hsq := int_mul_le_mul_nonneg_s27 hXlo hXlo (by omega) (by omega)
        exact int_mul_le_mul_nonneg_s27 hsq hXlo (Int.mul_nonneg (by omega) (by omega)) (by omega)
      have hc' : 4096 * V ^ 3 ≤ X ^ 3 := by
        rw [int_mul_pow_s27, show (16 : Int) ^ 3 = 4096 by decide] at hc; exact hc
      have hm := Int.mul_le_mul_of_nonneg_left hc' (Int.le_of_lt hV_pos)
      have e1 : V * (4096 * V ^ 3) = 4096 * V ^ 4 := by rw [int_pow_succ_s27 V 3]; ac_rfl
      have e2 : 2 * V * X ^ 3 = 2 * (V * X ^ 3) := by ac_rfl
      have hV4_nn : 0 ≤ V ^ 4 := int_pow_nonneg_s27 (Int.le_of_lt hV_pos) 4
      omega
    have hexp : (X ^ 2 + 72 * V ^ 2) ^ 2 = X ^ 4 + 144 * V ^ 2 * X ^ 2 + 5184 * V ^ 4 := by
      rw [int_pow_two_s27 (X ^ 2 + 72 * V ^ 2), Int.add_mul, Int.mul_add, Int.mul_add]
      have a1 : X ^ 2 * X ^ 2 = X ^ 4 := by rw [← int_pow_add_s27]
      have a2 : X ^ 2 * (72 * V ^ 2) = 72 * V ^ 2 * X ^ 2 := by ac_rfl
      have a2b : 144 * V ^ 2 * X ^ 2 = 2 * (72 * V ^ 2 * X ^ 2) := by
        rw [show (144 : Int) = 2 * 72 by rfl]; ac_rfl
      have a3 : 72 * V ^ 2 * (72 * V ^ 2) = 5184 * V ^ 4 := by
        rw [show (4 : Nat) = 2 + 2 by rfl, int_pow_add_s27 V 2 2, show (5184 : Int) = 72 * 72 by decide]; ac_rfl
      omega
    have hV_X3_nn : 0 ≤ V * X ^ 3 := Int.mul_nonneg (Int.le_of_lt hV_pos) (int_pow_nonneg_s27 (Int.le_of_lt hXpos) 3)
    have hsum_coef : 9 * V * X ^ 3 + 2 * V * X ^ 3 ≤ 23 * V * X ^ 3 := by
      have c9 : 9 * V * X ^ 3 = 9 * (V * X ^ 3) := by ac_rfl
      have c2 : 2 * V * X ^ 3 = 2 * (V * X ^ 3) := by ac_rfl
      have c23 : 23 * V * X ^ 3 = 23 * (V * X ^ 3) := by ac_rfl
      omega
    omega
  have h24_Spos : (T ^ 4 + 72 * V ^ 2) * DI ^ M ≤ 24 * T ^ 3 * Spos := by
    have hSpos_nn : 0 ≤ Spos := list_sum_map_nonneg_int_s27 _ _ (fun s _ => by
      split
      · exact Int.mul_nonneg (Int.ofNat_nonneg _) (by omega)
      · omega)
    have hsq_le : ((T ^ 4 + 72 * V ^ 2) * DI ^ M) ^ 2 ≤ (24 * T ^ 3 * Spos) ^ 2 := by
      calc ((T ^ 4 + 72 * V ^ 2) * DI ^ M) ^ 2
          = (T ^ 4 + 72 * V ^ 2) ^ 2 * (DI ^ M) ^ 2 := int_mul_pow_s27 _ _ 2
        _ ≤ (48 * V * T ^ 6) * (DI ^ M) ^ 2 := Int.mul_le_mul_of_nonneg_right h48_ineq (int_pow_nonneg_s27 (Int.le_of_lt hDM_pos) 2)
        _ = 48 * T ^ 6 * (V * (DI ^ M) ^ 2) := by ac_rfl
        _ ≤ 48 * T ^ 6 * (12 * Spos ^ 2) := Int.mul_le_mul_of_nonneg_left hSpos_sq (Int.mul_nonneg (by decide) (int_pow_nonneg_s27 (Int.le_of_lt hT_pos) 6))
        _ = (24 * T ^ 3 * Spos) ^ 2 := by
          rw [int_mul_pow_s27 (24 * T ^ 3) Spos 2, int_mul_pow_s27 24 (T ^ 3) 2,
              ← int_pow_mul_s27 T 3 2, show (24 : Int) ^ 2 = 48 * 12 by decide]; ac_rfl
    apply Classical.byContradiction; intro hlt
    have h1 : 24 * T ^ 3 * Spos < (T ^ 4 + 72 * V ^ 2) * DI ^ M := by omega
    have h2 : 0 ≤ 24 * T ^ 3 * Spos := Int.mul_nonneg (Int.mul_nonneg (by decide) (int_pow_nonneg_s27 (Int.le_of_lt hT_pos) 3)) hSpos_nn
    have hsq_lt : (24 * T ^ 3 * Spos) ^ 2 < ((T ^ 4 + 72 * V ^ 2) * DI ^ M) ^ 2 := by
      rw [int_pow_two_s27, int_pow_two_s27]
      exact Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left (Int.le_of_lt h1) h2)
        (Int.mul_lt_mul_of_pos_right h1 (by omega))
    omega
  have hsum_filter_int : ∀ (p : Nat → Bool),
      (((List.range (M + 1)).filter p).map (binomW_s27 M P Q0)).sum =
      ((List.range (M + 1)).map (fun s => if p s then (binomW_s27 M P Q0 s : Int) else 0)).sum := by
    intro p
    suffices hgen : ∀ l : List Nat,
        (((l.filter p).map (binomW_s27 M P Q0)).sum : Int) =
        (l.map (fun s => if p s then (binomW_s27 M P Q0 s : Int) else 0)).sum from hgen (List.range (M + 1))
    intro l
    induction l with
    | nil => simp
    | cons a rest ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases hp : p a
      · simp [ih]
      · simp [ih]
  have hy4_nn : ∀ s, 0 ≤ (binomW_s27 M P Q0 s : Int) * (y s) ^ 4 := fun s =>
    Int.mul_nonneg (Int.ofNat_nonneg _)
      (by rw [show (4 : Nat) = 2 * 2 by rfl, int_pow_mul_s27]; exact int_pow_nonneg_s27 (by rw [int_pow_two_s27]; exact int_mul_self_nonneg_s27 _) 2)
  have hpos_split : T ^ 3 * Spos ≤ T ^ 4 * (Wpos : Int) + M4 := by
    have hterm : ∀ s ∈ List.range (M + 1),
        T ^ 3 * (if 0 ≤ y s then (binomW_s27 M P Q0 s : Int) * y s else 0) ≤
        T ^ 4 * (if decide (M * P ≤ D * s ∧ D * s ≤ M * P + D * B) then (binomW_s27 M P Q0 s : Int) else 0) +
        (binomW_s27 M P Q0 s : Int) * (y s) ^ 4 := by
      intro s _
      have h4nn := hy4_nn s
      have hT4_if_nn : 0 ≤ T ^ 4 * (if decide (M * P ≤ D * s ∧ D * s ≤ M * P + D * B) then (binomW_s27 M P Q0 s : Int) else 0) :=
        Int.mul_nonneg (int_pow_nonneg_s27 (Int.le_of_lt hT_pos) 4) (by split; exact Int.ofNat_nonneg _; omega)
      by_cases hy0 : 0 ≤ y s
      · by_cases hyT : y s ≤ T
        · have hdec : decide (M * P ≤ D * s ∧ D * s ≤ M * P + D * B) = true := by
            apply decide_eq_true; dsimp [y, T] at hy0 hyT; rw [hDI_eq] at hy0 hyT; omega
          simp only [hy0, hdec, ↓reduceIte]
          have h1 : T ^ 3 * ((binomW_s27 M P Q0 s : Int) * y s) ≤ T ^ 3 * ((binomW_s27 M P Q0 s : Int) * T) :=
            Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left hyT (Int.ofNat_nonneg _)) (int_pow_nonneg_s27 (Int.le_of_lt hT_pos) 3)
          have h2 : T ^ 3 * ((binomW_s27 M P Q0 s : Int) * T) = T ^ 4 * (binomW_s27 M P Q0 s : Int) := by
            rw [int_pow_succ_s27 T 3]; ac_rfl
          omega
        · simp only [hy0, ↓reduceIte]
          have hTle : T ^ 3 ≤ (y s) ^ 3 := by
            have hlt : T ≤ y s := by omega
            rw [int_pow_succ_s27 T 2, int_pow_two_s27 T, int_pow_succ_s27 (y s) 2, int_pow_two_s27 (y s)]
            have hsq := int_mul_le_mul_nonneg_s27 hlt hlt (Int.le_of_lt hT_pos) (Int.le_of_lt hT_pos)
            exact int_mul_le_mul_nonneg_s27 hsq hlt (Int.mul_nonneg (Int.le_of_lt hT_pos) (Int.le_of_lt hT_pos)) (Int.le_of_lt hT_pos)
          have h1 : T ^ 3 * ((binomW_s27 M P Q0 s : Int) * y s) ≤ (y s) ^ 3 * ((binomW_s27 M P Q0 s : Int) * y s) :=
            Int.mul_le_mul_of_nonneg_right hTle (Int.mul_nonneg (Int.ofNat_nonneg _) hy0)
          have h2 : (y s) ^ 3 * ((binomW_s27 M P Q0 s : Int) * y s) = (binomW_s27 M P Q0 s : Int) * (y s) ^ 4 := by
            rw [int_pow_succ_s27 (y s) 3]; ac_rfl
          omega
      · simp only [hy0, ↓reduceIte, Int.mul_zero]; omega
    have hsum := list_sum_map_le_int_s27 (List.range (M + 1)) _ _ hterm
    rw [list_sum_map_mul_left_int_s27, list_sum_map_add_int_s27, list_sum_map_mul_left_int_s27] at hsum
    rw [← hsum_filter_int] at hsum
    exact hsum
  have hneg_split : T ^ 3 * Sneg ≤ T ^ 4 * (Wneg : Int) + M4 := by
    have hterm : ∀ s ∈ List.range (M + 1),
        T ^ 3 * (if y s < 0 then (binomW_s27 M P Q0 s : Int) * (-(y s)) else 0) ≤
        T ^ 4 * (if decide (D * s ≤ M * P ∧ M * P ≤ D * s + D * B) then (binomW_s27 M P Q0 s : Int) else 0) +
        (binomW_s27 M P Q0 s : Int) * (y s) ^ 4 := by
      intro s _
      have h4nn := hy4_nn s
      have hT4_if_nn : 0 ≤ T ^ 4 * (if decide (D * s ≤ M * P ∧ M * P ≤ D * s + D * B) then (binomW_s27 M P Q0 s : Int) else 0) :=
        Int.mul_nonneg (int_pow_nonneg_s27 (Int.le_of_lt hT_pos) 4) (by split; exact Int.ofNat_nonneg _; omega)
      by_cases hy0 : y s < 0
      · by_cases hyT : -(y s) ≤ T
        · have hdec : decide (D * s ≤ M * P ∧ M * P ≤ D * s + D * B) = true := by
            apply decide_eq_true; dsimp [y, T] at hy0 hyT; rw [hDI_eq] at hy0 hyT; omega
          simp only [hy0, hdec, ↓reduceIte]
          have h1 : T ^ 3 * ((binomW_s27 M P Q0 s : Int) * (-(y s))) ≤ T ^ 3 * ((binomW_s27 M P Q0 s : Int) * T) :=
            Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left hyT (Int.ofNat_nonneg _)) (int_pow_nonneg_s27 (Int.le_of_lt hT_pos) 3)
          have h2 : T ^ 3 * ((binomW_s27 M P Q0 s : Int) * T) = T ^ 4 * (binomW_s27 M P Q0 s : Int) := by
            rw [int_pow_succ_s27 T 3]; ac_rfl
          omega
        · simp only [hy0, ↓reduceIte]
          have hTle : T ^ 3 ≤ (-(y s)) ^ 3 := by
            have hlt : T ≤ -(y s) := by omega
            rw [int_pow_succ_s27 T 2, int_pow_two_s27 T, int_pow_succ_s27 (-(y s)) 2, int_pow_two_s27 (-(y s))]
            have hsq := int_mul_le_mul_nonneg_s27 hlt hlt (Int.le_of_lt hT_pos) (Int.le_of_lt hT_pos)
            exact int_mul_le_mul_nonneg_s27 hsq hlt (Int.mul_nonneg (Int.le_of_lt hT_pos) (Int.le_of_lt hT_pos)) (Int.le_of_lt hT_pos)
          have h1 : T ^ 3 * ((binomW_s27 M P Q0 s : Int) * (-(y s))) ≤ (-(y s)) ^ 3 * ((binomW_s27 M P Q0 s : Int) * (-(y s))) :=
            Int.mul_le_mul_of_nonneg_right hTle (Int.mul_nonneg (Int.ofNat_nonneg _) (by omega))
          have hneg4 : (-(y s)) ^ 4 = (y s) ^ 4 := by
            rw [int_pow_four_s27 (-(y s)), int_pow_four_s27 (y s), Int.neg_mul_neg]
          have h2 : (-(y s)) ^ 3 * ((binomW_s27 M P Q0 s : Int) * (-(y s))) = (binomW_s27 M P Q0 s : Int) * (y s) ^ 4 := by
            rw [← hneg4, int_pow_succ_s27 (-(y s)) 3]; ac_rfl
          omega
      · simp only [hy0, ↓reduceIte, Int.mul_zero]; omega
    have hsum := list_sum_map_le_int_s27 (List.range (M + 1)) _ _ hterm
    rw [list_sum_map_mul_left_int_s27, list_sum_map_add_int_s27, list_sum_map_mul_left_int_s27] at hsum
    rw [← hsum_filter_int] at hsum
    exact hsum
  have hT4_pos : 0 < T ^ 4 := int_pow_pos_s27 hT_pos 4
  have hfinish : ∀ (W : Nat), T ^ 3 * Spos ≤ T ^ 4 * (W : Int) + M4 → D ^ M ≤ 24 * W := by
    intro W hsp
    have h1 : T ^ 4 * DI ^ M ≤ T ^ 4 * (24 * (W : Int)) := by
      have h2 := Int.mul_le_mul_of_nonneg_left hsp (by decide : (0 : Int) ≤ 24)
      have h3 := Int.mul_le_mul_of_nonneg_left hM4_le (by decide : (0 : Int) ≤ 24)
      rw [Int.mul_add] at h2
      have e1 : 24 * (T ^ 3 * Spos) = 24 * T ^ 3 * Spos := by ac_rfl
      have e2 : 24 * (T ^ 4 * (W : Int)) = T ^ 4 * (24 * (W : Int)) := by ac_rfl
      have e3 : (T ^ 4 + 72 * V ^ 2) * DI ^ M = T ^ 4 * DI ^ M + 24 * (3 * V ^ 2 * DI ^ M) := by
        rw [Int.add_mul]; have : 72 * V ^ 2 * DI ^ M = 24 * (3 * V ^ 2 * DI ^ M) := by
          rw [show (72 : Int) = 24 * 3 by rfl]; ac_rfl
        omega
      omega
    have h2 := Int.le_of_mul_le_mul_left h1 hT4_pos
    rw [hDI_eq] at h2
    exact_mod_cast h2
  exact ⟨hfinish Wpos hpos_split, hfinish Wneg (by rw [hS_eq.1]; exact hneg_split)⟩

/-- Unimodality and adjacent ratio `≤ 2` for `binomW_s27` in the central corridor `|D*s - M*P| ≤ D*(B + 3)`. -/
private theorem binomW_mode_and_ratio_s27 (M P Q0 : Nat)
    (hM : 900 ≤ M) (hD_pos : 1 ≤ P + Q0)
    (hP_lo : 2 * (P + Q0) ≤ 5 * P) (hP_hi : 10 * P ≤ 7 * (P + Q0)) :
    let D := P + Q0
    let B := 2 * (natSqrt M + 1)
    let sm := ((M + 1) * P) / D
    (∀ s ≤ M, binomW_s27 M P Q0 s ≤ binomW_s27 M P Q0 sm) ∧
    D ^ M ≤ (M + 1) * binomW_s27 M P Q0 sm ∧
    (∀ s, s < M →
      M * P ≤ D * s + D * (B + 3) → D * s ≤ M * P + D * (B + 3) →
      binomW_s27 M P Q0 s ≤ 2 * binomW_s27 M P Q0 (s + 1) ∧
      binomW_s27 M P Q0 (s + 1) ≤ 2 * binomW_s27 M P Q0 s) := by
  intro D B sm
  have hQ0_pos : 1 ≤ Q0 := by omega
  have hP_pos : 1 ≤ P := by omega
  have hsm_le : sm ≤ M := by
    have hlt : (M + 1) * P < (M + 1) * D := Nat.mul_lt_mul_of_pos_left (by dsimp [D]; omega) (by omega)
    have hdiv := (Nat.div_lt_iff_lt_mul (by dsimp [D]; exact hD_pos : 0 < D)).mpr hlt
    dsimp [sm]; omega
  have hstep_rel : ∀ s, s < M →
      (s + 1) * Q0 * binomW_s27 M P Q0 (s + 1) = (M - s) * P * binomW_s27 M P Q0 s := by
    intro s hs
    unfold binomW_s27
    have hbc := binCoeff_step_s27 M s hs
    have hpowQ : Q0 ^ (M - s) = Q0 * Q0 ^ (M - (s + 1)) := by
      conv => lhs; rw [show M - s = (M - (s + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hpowP : P ^ (s + 1) = P * P ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
    calc (s + 1) * Q0 * (binCoeff M (s + 1) * P ^ (s + 1) * Q0 ^ (M - (s + 1)))
        = ((s + 1) * binCoeff M (s + 1)) * P ^ (s + 1) * (Q0 * Q0 ^ (M - (s + 1))) := by ac_rfl
      _ = ((M - s) * binCoeff M s) * (P * P ^ s) * Q0 ^ (M - s) := by rw [hbc, hpowP, ← hpowQ]
      _ = (M - s) * P * (binCoeff M s * P ^ s * Q0 ^ (M - s)) := by ac_rfl
  have hinc : ∀ s, s < sm → binomW_s27 M P Q0 s ≤ binomW_s27 M P Q0 (s + 1) := by
    intro s hs
    have hsM : s < M := by omega
    have hleD : (s + 1) * D ≤ (M + 1) * P := by
      have h1 : s + 1 ≤ sm := by omega
      exact Nat.le_trans (Nat.mul_le_mul_right D h1) (by rw [Nat.mul_comm]; exact Nat.mul_div_le ((M + 1) * P) D)
    have hcmp : (s + 1) * Q0 ≤ (M - s) * P := by
      have e1 : (s + 1) * D = (s + 1) * P + (s + 1) * Q0 := by dsimp [D]; rw [Nat.mul_add]
      have e2 : (M + 1) * P = (s + 1) * P + (M - s) * P := by rw [← Nat.add_mul]; congr 1; omega
      omega
    have hmul : (s + 1) * Q0 * binomW_s27 M P Q0 s ≤ (s + 1) * Q0 * binomW_s27 M P Q0 (s + 1) := by
      rw [hstep_rel s hsM]; exact Nat.mul_le_mul_right _ hcmp
    exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (by omega) hQ0_pos)
  have hdec : ∀ s, sm ≤ s → s < M → binomW_s27 M P Q0 (s + 1) ≤ binomW_s27 M P Q0 s := by
    intro s hge hsM
    have hgtD : (M + 1) * P < (s + 1) * D := by
      have h1 : (M + 1) * P / D < s + 1 := by dsimp [sm] at hge; omega
      exact (Nat.div_lt_iff_lt_mul hD_pos).mp h1
    have hcmp : (M - s) * P ≤ (s + 1) * Q0 := by
      have e1 : (s + 1) * D = (s + 1) * P + (s + 1) * Q0 := by dsimp [D]; rw [Nat.mul_add]
      have e2 : (M + 1) * P = (s + 1) * P + (M - s) * P := by rw [← Nat.add_mul]; congr 1; omega
      omega
    have hmul : (s + 1) * Q0 * binomW_s27 M P Q0 (s + 1) ≤ (s + 1) * Q0 * binomW_s27 M P Q0 s := by
      rw [hstep_rel s hsM]; exact Nat.mul_le_mul_right _ hcmp
    exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (by omega) hQ0_pos)
  have hmode : ∀ s ≤ M, binomW_s27 M P Q0 s ≤ binomW_s27 M P Q0 sm := by
    intro s hsM
    by_cases hle : s ≤ sm
    · suffices h : ∀ d, d ≤ sm → binomW_s27 M P Q0 (sm - d) ≤ binomW_s27 M P Q0 sm by
        simpa [show sm - (sm - s) = s by omega] using h (sm - s) (by omega)
      intro d; induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        exact Nat.le_trans (by simpa [show sm - (d + 1) + 1 = sm - d by omega] using hinc (sm - (d + 1)) (by omega)) (ih (by omega))
    · suffices h : ∀ d, sm + d ≤ M → binomW_s27 M P Q0 (sm + d) ≤ binomW_s27 M P Q0 sm by
        simpa [show sm + (s - sm) = s by omega] using h (s - sm) (by omega)
      intro d; induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        exact Nat.le_trans (hdec (sm + d) (by omega) (by omega)) (ih (by omega))
  have hsum_nat : ((List.range (M + 1)).map (binomW_s27 M P Q0)).sum = D ^ M := by
    have hI := (binomW_central_moments_s27 M P Q0).1
    have hcast : (((List.range (M + 1)).map (binomW_s27 M P Q0)).sum : Int) =
        ((List.range (M + 1)).map (fun s => (binomW_s27 M P Q0 s : Int))).sum := by
      suffices ∀ l : List Nat, ((l.map (binomW_s27 M P Q0)).sum : Int) = (l.map (fun s => (binomW_s27 M P Q0 s : Int))).sum from this _
      intro l; induction l with | nil => simp | cons a r ih => simp [ih]
    rw [← hcast] at hI
    have hDcast : ((P : Int) + (Q0 : Int)) ^ M = ((D ^ M : Nat) : Int) := by dsimp [D]; exact_mod_cast rfl
    rw [hDcast] at hI
    exact_mod_cast hI
  have hmode_lb : D ^ M ≤ (M + 1) * binomW_s27 M P Q0 sm := by
    rw [← hsum_nat]
    have hle := list_sum_map_le_nat_s27 (List.range (M + 1)) (binomW_s27 M P Q0)
      (fun _ => binomW_s27 M P Q0 sm) (fun s hs => hmode s (by have := List.mem_range.mp hs; omega))
    rwa [list_sum_map_const_nat_s27, List.length_range] at hle
  have hratio : ∀ s, s < M →
      M * P ≤ D * s + D * (B + 3) → D * s ≤ M * P + D * (B + 3) →
      binomW_s27 M P Q0 s ≤ 2 * binomW_s27 M P Q0 (s + 1) ∧
      binomW_s27 M P Q0 (s + 1) ≤ 2 * binomW_s27 M P Q0 s := by
    intro s hsM hlo hhi
    have hB_small : 12 * (B + 4) ≤ M := by
      have hs30 : 30 ≤ natSqrt M := natSqrt_le_iff_s27.mpr (by omega)
      have hsp := (natSqrt_spec M).1; rw [Nat.pow_two] at hsp
      have h1 : 24 * natSqrt M + 72 ≤ 30 * natSqrt M := by omega
      have h2 : 30 * natSqrt M ≤ natSqrt M * natSqrt M := Nat.mul_le_mul_right _ hs30
      dsimp [B]; omega
    have h5PQ : D * D ≤ 5 * (P * Q0) := by
      have hP_ge : 2 * D ≤ 5 * P := hP_lo
      have hQ_ge : 3 * D ≤ 10 * Q0 := by dsimp [D]; omega
      have h1 := Nat.mul_le_mul hP_ge hQ_ge
      have e1 : 2 * D * (3 * D) = 6 * (D * D) := by rw [show (6 : Nat) = 2 * 3 by rfl]; ac_rfl
      have e2 : 5 * P * (10 * Q0) = 50 * (P * Q0) := by rw [show (50 : Nat) = 5 * 10 by rfl]; ac_rfl
      -- Better: exact (7D - 10P)(10P - 3D) ≥ 0
      have hI : (D : Int) * (D : Int) ≤ 5 * ((P : Int) * (Q0 : Int)) := by
        have hfac : 0 ≤ (7 * (D : Int) - 10 * (P : Int)) * (10 * (P : Int) - 3 * (D : Int)) :=
          Int.mul_nonneg (by dsimp [D]; omega) (by dsimp [D]; omega)
        have hexp : (7 * (D : Int) - 10 * (P : Int)) * (10 * (P : Int) - 3 * (D : Int)) =
            100 * ((P : Int) * (Q0 : Int)) - 21 * ((D : Int) * (D : Int)) := by
          have hQ : (Q0 : Int) = (D : Int) - (P : Int) := by dsimp [D]; omega
          rw [hQ, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
          have a1 : 7 * (D : Int) * (10 * (P : Int)) = 70 * ((P : Int) * (D : Int)) := by ac_rfl
          have a2 : 7 * (D : Int) * (3 * (D : Int)) = 21 * ((D : Int) * (D : Int)) := by ac_rfl
          have a3 : 10 * (P : Int) * (10 * (P : Int)) = 100 * ((P : Int) * (P : Int)) := by ac_rfl
          have a4 : 10 * (P : Int) * (3 * (D : Int)) = 30 * ((P : Int) * (D : Int)) := by ac_rfl
          have a5 : 100 * ((P : Int) * (D : Int)) = 100 * ((P : Int) * (D : Int)) := rfl
          rw [a1, a2, a3, a4]; omega
        omega
      exact_mod_cast hI
    have hbudget : 2 * (D * (B + 4) * D) ≤ M * P * Q0 := by
      have h1 : 12 * (D * (B + 4) * D) ≤ M * (D * D) := by
        have := Nat.mul_le_mul_right (D * D) hB_small
        have e : 12 * (B + 4) * (D * D) = 12 * (D * (B + 4) * D) := by ac_rfl
        omega
      have h2 : M * (D * D) ≤ 5 * (M * P * Q0) := by
        have := Nat.mul_le_mul_left M h5PQ
        have e : M * (5 * (P * Q0)) = 5 * (M * P * Q0) := by ac_rfl
        omega
      omega
    have hMD : D * M = M * P + M * Q0 := by dsimp [D]; rw [Nat.mul_comm, Nat.mul_add]
    have hDs_add : D * (M - s) + D * s = D * M := by rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hsM)]
    constructor
    · have hcmp : (s + 1) * Q0 ≤ 2 * ((M - s) * P) := by
        have h1 : D * ((s + 1) * Q0) ≤ M * P * Q0 + D * (B + 4) * Q0 := by
          have hDs1 : D * (s + 1) ≤ M * P + D * (B + 4) := by
            have e1 : D * (s + 1) = D * s + D := by rw [Nat.mul_add, Nat.mul_one]
            have e2 : D * (B + 4) = D * (B + 3) + D := by
              rw [show B + 4 = (B + 3) + 1 by omega, Nat.mul_add, Nat.mul_one]
            omega
          have hmul := Nat.mul_le_mul_right Q0 hDs1
          rw [Nat.add_mul (M * P)] at hmul
          have e : D * (s + 1) * Q0 = D * ((s + 1) * Q0) := by ac_rfl
          rw [e] at hmul; exact hmul
        have h2 : M * P * Q0 ≤ D * ((M - s) * P) + D * (B + 3) * P := by
          have hsub : M * Q0 ≤ D * (M - s) + D * (B + 3) := by omega
          have hmul := Nat.mul_le_mul_right P hsub
          rw [Nat.add_mul (D * (M - s))] at hmul
          have e1 : M * Q0 * P = M * P * Q0 := by ac_rfl
          have e2 : D * (M - s) * P = D * ((M - s) * P) := by ac_rfl
          rw [e1, e2] at hmul; exact hmul
        have h3 : D * (B + 4) * Q0 + 2 * (D * (B + 3) * P) ≤ M * P * Q0 := by
          have hB34 : D * (B + 3) * P ≤ D * (B + 4) * P :=
            Nat.mul_le_mul_right P (Nat.mul_le_mul_left D (by omega))
          have hPQ2D : Q0 + 2 * P ≤ 2 * D := by dsimp [D]; omega
          have hmul := Nat.mul_le_mul_left (D * (B + 4)) hPQ2D
          rw [Nat.mul_add] at hmul
          have e1 : D * (B + 4) * (2 * P) = 2 * (D * (B + 4) * P) := by ac_rfl
          have e2 : D * (B + 4) * (2 * D) = 2 * (D * (B + 4) * D) := by ac_rfl
          rw [e1, e2] at hmul
          omega
        have hD_fin : D * ((s + 1) * Q0) ≤ D * (2 * ((M - s) * P)) := by
          have e : D * (2 * ((M - s) * P)) = 2 * (D * ((M - s) * P)) := by ac_rfl
          omega
        exact Nat.le_of_mul_le_mul_left hD_fin (by dsimp [D]; exact hD_pos)
      have hmul : (s + 1) * Q0 * binomW_s27 M P Q0 s ≤ (s + 1) * Q0 * (2 * binomW_s27 M P Q0 (s + 1)) := by
        have e : (s + 1) * Q0 * (2 * binomW_s27 M P Q0 (s + 1)) = 2 * ((s + 1) * Q0 * binomW_s27 M P Q0 (s + 1)) := by ac_rfl
        rw [e, hstep_rel s hsM, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ hcmp
      exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (by omega) hQ0_pos)
    · have hcmp : (M - s) * P ≤ 2 * ((s + 1) * Q0) := by
        have h1 : D * ((M - s) * P) ≤ M * P * Q0 + D * (B + 3) * P := by
          have hsub : D * (M - s) ≤ M * Q0 + D * (B + 3) := by omega
          have hmul := Nat.mul_le_mul_right P hsub
          rw [Nat.add_mul (M * Q0)] at hmul
          have e1 : D * (M - s) * P = D * ((M - s) * P) := by ac_rfl
          have e2 : M * Q0 * P = M * P * Q0 := by ac_rfl
          rw [e1, e2] at hmul
          exact hmul
        have h2 : M * P * Q0 ≤ D * ((s + 1) * Q0) + D * (B + 3) * Q0 := by
          have hlo1 : M * P ≤ D * (s + 1) + D * (B + 3) := by
            have : D * s ≤ D * (s + 1) := Nat.mul_le_mul_left D (by omega); omega
          have hmul := Nat.mul_le_mul_right Q0 hlo1
          rw [Nat.add_mul (D * (s + 1))] at hmul
          have e : D * (s + 1) * Q0 = D * ((s + 1) * Q0) := by ac_rfl
          rw [e] at hmul
          exact hmul
        have h3 : D * (B + 3) * P + 2 * (D * (B + 3) * Q0) ≤ M * P * Q0 := by
          have hB34P : D * (B + 3) * P ≤ D * (B + 4) * P :=
            Nat.mul_le_mul_right P (Nat.mul_le_mul_left D (by omega))
          have hB34Q : D * (B + 3) * Q0 ≤ D * (B + 4) * Q0 :=
            Nat.mul_le_mul_right Q0 (Nat.mul_le_mul_left D (by omega))
          have hPQ2D : P + 2 * Q0 ≤ 2 * D := by dsimp [D]; omega
          have hmul := Nat.mul_le_mul_left (D * (B + 4)) hPQ2D
          rw [Nat.mul_add] at hmul
          have e1 : D * (B + 4) * (2 * Q0) = 2 * (D * (B + 4) * Q0) := by ac_rfl
          have e2 : D * (B + 4) * (2 * D) = 2 * (D * (B + 4) * D) := by ac_rfl
          rw [e1, e2] at hmul
          omega
        have hD_fin : D * ((M - s) * P) ≤ D * (2 * ((s + 1) * Q0)) := by
          have e : D * (2 * ((s + 1) * Q0)) = 2 * (D * ((s + 1) * Q0)) := by ac_rfl
          omega
        exact Nat.le_of_mul_le_mul_left hD_fin (by dsimp [D]; exact hD_pos)
      have hmul : (s + 1) * Q0 * binomW_s27 M P Q0 (s + 1) ≤ (s + 1) * Q0 * (2 * binomW_s27 M P Q0 s) := by
        rw [hstep_rel s hsM]
        have e : (s + 1) * Q0 * (2 * binomW_s27 M P Q0 s) = (2 * ((s + 1) * Q0)) * binomW_s27 M P Q0 s := by ac_rfl
        rw [e]; exact Nat.mul_le_mul_right _ hcmp
      exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (by omega) hQ0_pos)
  exact ⟨hmode, hmode_lb, hratio⟩

private theorem binomW_dist_ratio_s27 (M P Q0 : Nat)
    (hM : 900 ≤ M) (hD_pos : 1 ≤ P + Q0)
    (hP_lo : 2 * (P + Q0) ≤ 5 * P) (hP_hi : 10 * P ≤ 7 * (P + Q0)) :
    let D := P + Q0
    let B := 2 * (natSqrt M + 1)
    ∀ (d s : Nat), s + d ≤ M →
      M * P ≤ D * s + D * (B + 3) → D * (s + d) ≤ M * P + D * (B + 3) →
      binomW_s27 M P Q0 s ≤ 2 ^ d * binomW_s27 M P Q0 (s + d) ∧
      binomW_s27 M P Q0 (s + d) ≤ 2 ^ d * binomW_s27 M P Q0 s := by
  intro D B d
  have hrat := (binomW_mode_and_ratio_s27 M P Q0 hM hD_pos hP_lo hP_hi).2.2
  induction d with
  | zero => intro s _ _ _; simp
  | succ d ih =>
    intro s hsd hlo hhi
    have hhi_d : D * (s + d) ≤ M * P + D * (B + 3) :=
      Nat.le_trans (Nat.mul_le_mul_left D (by omega)) hhi
    have hih := ih s (by omega) hlo hhi_d
    have hlo_sd : M * P ≤ D * (s + d) + D * (B + 3) :=
      Nat.le_trans hlo (Nat.add_le_add_right (Nat.mul_le_mul_left D (by omega)) _)
    have hstep := hrat (s + d) (by omega) hlo_sd hhi_d
    rw [show s + (d + 1) = (s + d) + 1 by omega]
    constructor
    · calc binomW_s27 M P Q0 s ≤ 2 ^ d * binomW_s27 M P Q0 (s + d) := hih.1
        _ ≤ 2 ^ d * (2 * binomW_s27 M P Q0 (s + d + 1)) := Nat.mul_le_mul_left _ hstep.1
        _ = 2 ^ (d + 1) * binomW_s27 M P Q0 (s + d + 1) := by rw [Nat.pow_succ]; ac_rfl
    · calc binomW_s27 M P Q0 (s + d + 1) ≤ 2 * binomW_s27 M P Q0 (s + d) := hstep.2
        _ ≤ 2 * (2 ^ d * binomW_s27 M P Q0 s) := Nat.mul_le_mul_left 2 hih.2
        _ = 2 ^ (d + 1) * binomW_s27 M P Q0 s := by rw [Nat.pow_succ]; ac_rfl

private theorem binomW_corridor_point_lb_s27 (M P Q0 s : Nat)
    (hM : 900 ≤ M) (hD_pos : 1 ≤ P + Q0)
    (hP_lo : 2 * (P + Q0) ≤ 5 * P) (hP_hi : 10 * P ≤ 7 * (P + Q0))
    (hsM : s ≤ M)
    (hlo : M * P ≤ (P + Q0) * s + (P + Q0) * (2 * (natSqrt M + 1)))
    (hhi : (P + Q0) * s ≤ M * P + (P + Q0) * (2 * (natSqrt M + 1))) :
    (P + Q0) ^ M ≤ (M + 1) * 2 ^ (2 * (natSqrt M + 1) + 1) * binomW_s27 M P Q0 s := by
  let D := P + Q0
  let B := 2 * (natSqrt M + 1)
  let sm := ((M + 1) * P) / D
  have hlo' : M * P ≤ D * s + D * B := hlo
  have hhi' : D * s ≤ M * P + D * B := hhi
  have hmode_lb := (binomW_mode_and_ratio_s27 M P Q0 hM hD_pos hP_lo hP_hi).2.1
  have hdist := binomW_dist_ratio_s27 M P Q0 hM hD_pos hP_lo hP_hi
  have hsm_le_M : sm ≤ M := by
    have hlt : (M + 1) * P < (M + 1) * D := Nat.mul_lt_mul_of_pos_left (by dsimp [D]; omega) (by omega)
    have hdiv := (Nat.div_lt_iff_lt_mul (by dsimp [D]; exact hD_pos : 0 < D)).mpr hlt
    dsimp [sm]; omega
  have hsm_hi : D * sm ≤ M * P + D := by
    have h1 : D * sm ≤ (M + 1) * P := by dsimp [sm]; exact Nat.mul_div_le ((M + 1) * P) D
    have h2 : (M + 1) * P = M * P + P := by rw [Nat.add_mul, Nat.one_mul]
    have h3 : P ≤ D := by dsimp [D]; omega
    omega
  have hsm_lo : M * P ≤ D * sm + D := by
    have h1 : (M + 1) * P < D * (sm + 1) := by
      have hdiv := Nat.div_add_mod ((M + 1) * P) D
      have hmod := Nat.mod_lt ((M + 1) * P) (by dsimp [D]; exact hD_pos : 0 < D)
      have e : D * (sm + 1) = D * sm + D := by rw [Nat.mul_add, Nat.mul_one]
      dsimp [sm] at hdiv e ⊢; omega
    have h2 : M * P ≤ (M + 1) * P := Nat.mul_le_mul_right P (by omega)
    have e : D * (sm + 1) = D * sm + D := by rw [Nat.mul_add, Nat.mul_one]
    omega
  have hB3_ge : D * B ≤ D * (B + 3) := Nat.mul_le_mul_left D (by omega)
  have h1_le_B3 : D ≤ D * (B + 3) := by
    have := Nat.mul_le_mul_left D (by dsimp [B]; omega : 1 ≤ B + 3); rwa [Nat.mul_one] at this
  have hDB1 : D * B + D = D * (B + 1) := by rw [Nat.mul_add, Nat.mul_one]
  have hratio_sm : binomW_s27 M P Q0 sm ≤ 2 ^ (B + 1) * binomW_s27 M P Q0 s := by
    by_cases hle : s ≤ sm
    · have hd : sm - s ≤ B + 1 := by
        have hmul : D * (sm - s) ≤ D * (B + 1) := by
          have : D * s + D * (sm - s) = D * sm := by rw [← Nat.mul_add, Nat.add_sub_of_le hle]
          omega
        exact Nat.le_of_mul_le_mul_left hmul (by dsimp [D]; exact hD_pos)
      have hlo_s : M * P ≤ (P + Q0) * s + (P + Q0) * (2 * (natSqrt M + 1) + 3) := by
        change M * P ≤ D * s + D * (B + 3); omega
      have hhi_sm : (P + Q0) * (s + (sm - s)) ≤ M * P + (P + Q0) * (2 * (natSqrt M + 1) + 3) := by
        rw [Nat.add_sub_of_le hle]; change D * sm ≤ M * P + D * (B + 3); omega
      have hr := (hdist (sm - s) s (by omega) hlo_s hhi_sm).2
      rw [Nat.add_sub_of_le hle] at hr
      exact Nat.le_trans hr (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hd))
    · have hd : s - sm ≤ B + 1 := by
        have hmul : D * (s - sm) ≤ D * (B + 1) := by
          have : D * sm + D * (s - sm) = D * s := by rw [← Nat.mul_add, Nat.add_sub_of_le (by omega : sm ≤ s)]
          omega
        exact Nat.le_of_mul_le_mul_left hmul (by dsimp [D]; exact hD_pos)
      have hlo_sm : M * P ≤ (P + Q0) * sm + (P + Q0) * (2 * (natSqrt M + 1) + 3) := by
        change M * P ≤ D * sm + D * (B + 3); omega
      have hhi_s : (P + Q0) * (sm + (s - sm)) ≤ M * P + (P + Q0) * (2 * (natSqrt M + 1) + 3) := by
        rw [Nat.add_sub_of_le (by omega : sm ≤ s)]; change D * s ≤ M * P + D * (B + 3); omega
      have hr := (hdist (s - sm) sm (by omega) hlo_sm hhi_s).1
      rw [Nat.add_sub_of_le (by omega : sm ≤ s)] at hr
      exact Nat.le_trans hr (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hd))
  calc D ^ M ≤ (M + 1) * binomW_s27 M P Q0 sm := hmode_lb
    _ ≤ (M + 1) * (2 ^ (B + 1) * binomW_s27 M P Q0 s) := Nat.mul_le_mul_left _ hratio_sm
    _ = (M + 1) * 2 ^ (B + 1) * binomW_s27 M P Q0 s := by ac_rfl

private theorem binomW_a0_lb_s27 (K M P Q0 : Nat)
    (hK : 1 ≤ K) (hM : 900 ≤ M) (hDKM : P + Q0 = K * M)
    (hP_lo : 2 * (P + Q0) ≤ 5 * P) (hP_hi : 10 * P ≤ 7 * (P + Q0)) :
    (P + Q0) ^ M ≤ 2 * (M + 1) * binomW_s27 M P Q0 (P / K) := by
  let D := P + Q0; let B := 2 * (natSqrt M + 1); let a0 := P / K; let sm := ((M + 1) * P) / D
  have hD_pos : 1 ≤ D := by have := Nat.mul_pos hK (by omega : 0 < M); dsimp [D]; omega
  have hmode_lb := (binomW_mode_and_ratio_s27 M P Q0 hM hD_pos hP_lo hP_hi).2.1
  have hrat := (binomW_mode_and_ratio_s27 M P Q0 hM hD_pos hP_lo hP_hi).2.2
  have hdivP := Nat.div_add_mod P K
  have hmodP := Nat.mod_lt P (by omega : 0 < K)
  have hDa0_le : D * a0 ≤ M * P := by
    dsimp [D, a0]; rw [hDKM]
    have e : K * M * (P / K) = M * (K * (P / K)) := by ac_rfl
    rw [e]; exact Nat.mul_le_mul_left M (by omega)
  have hMP_lt : M * P < D * (a0 + 1) := by
    dsimp [D, a0]; rw [hDKM]
    have e : K * M * (P / K + 1) = M * (K * (P / K) + K) := by
      rw [Nat.mul_add (K * M) (P / K) 1, Nat.mul_one, Nat.mul_add M (K * (P / K)) K]
      have t1 : K * M * (P / K) = M * (K * (P / K)) := by ac_rfl
      have t2 : K * M = M * K := Nat.mul_comm K M
      rw [t1, t2]
    rw [e]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have ha0_le_sm : a0 ≤ sm :=
    (Nat.le_div_iff_mul_le hD_pos).mpr (Nat.le_trans (by rw [Nat.mul_comm]; exact hDa0_le) (Nat.mul_le_mul_right P (by omega)))
  have hsm_le_a01 : sm ≤ a0 + 1 := by
    have hlt : (M + 1) * P < (a0 + 2) * D := by
      have e1 : (M + 1) * P = M * P + P := by rw [Nat.add_mul, Nat.one_mul]
      have e2 : (a0 + 2) * D = D * (a0 + 1) + D := by
        rw [show a0 + 2 = (a0 + 1) + 1 by omega, Nat.add_mul, Nat.one_mul, Nat.mul_comm (a0 + 1) D]
      have hPD : P ≤ D := by dsimp [D]; omega
      omega
    have hdiv := (Nat.div_lt_iff_lt_mul hD_pos).mpr hlt
    dsimp [sm]; omega
  have ha0_lt_M : a0 < M := by
    have h1 : 10 * (K * a0) ≤ 7 * (K * M) := by dsimp [a0]; omega
    have e1 : 10 * (K * a0) = K * (10 * a0) := by ac_rfl
    have e2 : 7 * (K * M) = K * (7 * M) := by ac_rfl
    rw [e1, e2] at h1
    have h2 := Nat.le_of_mul_le_mul_left h1 (by omega : 0 < K)
    omega
  have hsm_le_2a0 : binomW_s27 M P Q0 sm ≤ 2 * binomW_s27 M P Q0 a0 := by
    by_cases heq : sm = a0
    · rw [heq]; omega
    · have hsm1 : sm = a0 + 1 := by omega
      rw [hsm1]
      have h1_le_B3 : D ≤ D * (B + 3) := by
        have := Nat.mul_le_mul_left D (by dsimp [B]; omega : 1 ≤ B + 3); rwa [Nat.mul_one] at this
      have hDa01 : D * (a0 + 1) = D * a0 + D := by rw [Nat.mul_add, Nat.mul_one]
      have hlo_a0 : M * P ≤ (P + Q0) * a0 + (P + Q0) * (2 * (natSqrt M + 1) + 3) := by
        change M * P ≤ D * a0 + D * (B + 3); omega
      have hhi_a0 : (P + Q0) * a0 ≤ M * P + (P + Q0) * (2 * (natSqrt M + 1) + 3) := by
        change D * a0 ≤ M * P + D * (B + 3); omega
      exact (hrat a0 ha0_lt_M hlo_a0 hhi_a0).2
  calc D ^ M ≤ (M + 1) * binomW_s27 M P Q0 sm := hmode_lb
    _ ≤ (M + 1) * (2 * binomW_s27 M P Q0 a0) := Nat.mul_le_mul_left _ hsm_le_2a0
    _ = 2 * (M + 1) * binomW_s27 M P Q0 a0 := by ac_rfl

private def natProd_s27 : List Nat → Nat
  | [] => 1
  | a :: rest => a * natProd_s27 rest

private theorem natProd_append_s27 (l1 l2 : List Nat) :
    natProd_s27 (l1 ++ l2) = natProd_s27 l1 * natProd_s27 l2 := by
  induction l1 with
  | nil => simp [natProd_s27]
  | cons a rest ih => simp [natProd_s27, ih, Nat.mul_assoc]

private theorem natProd_reverse_s27 (l : List Nat) : natProd_s27 l.reverse = natProd_s27 l := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp [natProd_s27, natProd_append_s27, ih, Nat.mul_comm]

private theorem nat_sum_reverse_s27 (l : List Nat) : l.reverse.sum = l.sum := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp [nat_sum_append_s27, ih, Nat.add_comm]

private theorem allBoolLists_length_s27 (n : Nat) : (allBoolLists n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [allBoolLists, List.length_append, List.length_map, ih, Nat.pow_succ]; omega

private theorem allBoolLists_mem_iff_s27 (n : Nat) (w : List Bool) : w ∈ allBoolLists n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp only [allBoolLists, List.mem_singleton, List.length_eq_zero]
  | succ n ih =>
    simp only [allBoolLists, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> simp [(ih u).mp hu]
    · intro hlen; cases w with
      | nil => simp at hlen
      | cons b u =>
        have hu : u.length = n := by simpa using hlen
        cases b
        · exact Or.inl ⟨u, (ih u).mpr hu, rfl⟩
        · exact Or.inr ⟨u, (ih u).mpr hu, rfl⟩

private theorem nodup_append_s27 {α : Type _} {l1 l2 : List α} (h1 : l1.Nodup) (h2 : l2.Nodup)
    (hdisj : ∀ x ∈ l1, x ∉ l2) : (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => simpa using h2
  | cons a rest ih =>
    rw [List.nodup_cons] at h1; simp only [List.cons_append, List.nodup_cons]
    refine ⟨fun hm => (List.mem_append.mp hm).elim h1.1 (hdisj a (by simp)),
      ih h1.2 (fun x hx => hdisj x (by simp [hx]))⟩

private theorem nodup_map_inj_s27 {α β : Type _} (f : α → β) (l : List α) (hnd : l.Nodup)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hnd.2 (fun x hx y hy => hinj x (by simp [hx]) y (by simp [hy]))⟩
    rcases List.mem_map.mp hm with ⟨b, hb, hfb⟩
    exact hnd.1 ((hinj b (by simp [hb]) a (by simp) hfb) ▸ hb)

private theorem allBoolLists_nodup_s27 (n : Nat) : (allBoolLists n).Nodup := by
  induction n with
  | zero => simp [allBoolLists]
  | succ n ih =>
    simp only [allBoolLists]
    refine nodup_append_s27
      (nodup_map_inj_s27 (false :: ·) _ ih (fun _ _ _ _ h => (List.cons.inj h).2))
      (nodup_map_inj_s27 (true :: ·) _ ih (fun _ _ _ _ h => (List.cons.inj h).2)) (fun x hx hy => ?_)
    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hy with ⟨_, _, hxy⟩
    exact Bool.noConfusion (List.cons.inj hxy).1

private theorem nodup_flatMap_s27 {α β : Type _} (l : List α) (f : α → List β)
    (hnd_l : l.Nodup) (hnd_f : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x ∈ f a, x ∉ f b) : (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd_l; simp only [List.flatMap_cons]
    refine nodup_append_s27 (hnd_f a (by simp))
      (ih hnd_l.2 (fun b hb => hnd_f b (by simp [hb]))
        (fun b hb c hc hbc => hdisj b (by simp [hb]) c (by simp [hc]) hbc)) (fun x hx hy => ?_)
    rcases List.mem_flatMap.mp hy with ⟨b, hb, hxb⟩
    exact hdisj a (by simp) b (by simp [hb]) (fun h => hnd_l.1 (h ▸ hb)) x hx hxb

private theorem length_flatMap_s27 {α β : Type _} (l : List α) (f : α → List β) :
    (l.flatMap f).length = (l.map (fun a => (f a).length)).sum := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp [List.flatMap_cons, List.length_append, ih]

private theorem sum_flatMap_nat_s27 {α β : Type _} (l : List α) (g : α → List β) (f : β → Nat) :
    ((l.flatMap g).map f).sum = (l.map (fun a => ((g a).map f).sum)).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp only [List.flatMap_cons, List.map_append, List.map_cons, List.sum_cons]; rw [nat_sum_append_s27, ih]

private theorem sum_filter_ge_of_zero_s27 (l : List Nat) (p : Nat → Bool) (f : Nat → Nat)
    (hz : ∀ x ∈ l, p x = false → f x = 0) : (l.map f).sum ≤ ((l.filter p).map f).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]; have := hz a (by simp) hp; have := ih (fun x hx => hz x (by simp [hx])); omega
    · simp only [↓reduceIte, List.map_cons, List.sum_cons]; have := ih (fun x hx => hz x (by simp [hx])); omega

private theorem getD_eq_getElem_s27 {α : Type _} (l : List α) (i : Nat) (d : α) (hi : i < l.length) :
    l.getD i d = l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a rest ih => cases i with | zero => rfl | succ i' => exact ih i' (by simpa using hi)

private theorem fixedWeightWords_nodup_s27 (M s : Nat) : (fixedWeightWords M s).Nodup :=
  (allBoolLists_nodup_s27 M).filter _

private theorem fixedWeightWords_mem_iff_s27 (M s : Nat) (u : List Bool) :
    u ∈ fixedWeightWords M s ↔ u.length = M ∧ ones u = s := by
  simp [fixedWeightWords, allBoolLists_mem_iff_s27]

private theorem cauchy_schwarz_nat_s27 {α : Type _} (l : List α) (f : α → Nat) :
    (l.map f).sum * (l.map f).sum ≤ l.length * (l.map (fun x => f x * f x)).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    let S := (rest.map f).sum; let Q := (rest.map (fun x => f x * f x)).sum
    have hcross : 2 * (f a * S) ≤ rest.length * (f a * f a) + Q := by
      have hgen : ∀ (xs : List α), 2 * (f a * (xs.map f).sum) ≤ xs.length * (f a * f a) + (xs.map (fun x => f x * f x)).sum := by
        intro xs; induction xs with
        | nil => simp
        | cons b bs ihb =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have h2ab : 2 * (f a * f b) ≤ f a * f a + f b * f b := by
            have hsq := int_mul_self_nonneg_s27 ((f a : Int) - (f b : Int))
            rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (f b : Int) (f a : Int)] at hsq
            exact Int.ofNat_le.mp (by push_cast; omega)
          rw [Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega
      exact hgen rest
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_add]
    change f a * f a + f a * S + (S * f a + S * S) ≤ (rest.length * (f a * f a) + rest.length * Q) + (f a * f a + Q)
    rw [Nat.mul_comm S (f a)]; dsimp only [S, Q] at hcross ⊢; omega

private theorem sum_group_by_take_s27 (L : Nat) (w : List Bool → Nat) (xs : List (List Bool))
    (hall : ∀ u ∈ xs, u.take L ∈ allBoolLists L) :
    (xs.map (fun u => w (u.take L))).sum =
      ((allBoolLists L).map (fun p => (xs.filter (fun u => decide (u.take L = p))).length * w p)).sum := by
  induction xs with
  | nil => simp [list_sum_map_const_nat_s27]
  | cons u rest ih =>
    have hih := ih (fun v hv => hall v (by simp [hv]))
    have hmap : (allBoolLists L).map (fun p => ((u :: rest).filter (fun v => decide (v.take L = p))).length * w p) =
        (allBoolLists L).map (fun p => (if u.take L = p then w p else 0) + (rest.filter (fun v => decide (v.take L = p))).length * w p) :=
      List.map_congr_left fun p _ => by
        simp only [List.filter_cons]; by_cases heq : u.take L = p <;> simp [heq, Nat.add_mul] <;> omega
    rw [hmap, list_sum_map_add_nat_s27, ← hih, List.map_cons, List.sum_cons]
    have hind : ∀ (ps : List (List Bool)), ps.Nodup → u.take L ∈ ps →
        (ps.map (fun p => if u.take L = p then w p else 0)).sum = w (u.take L) := by
      intro ps; induction ps with
      | nil => intro _ h; cases h
      | cons p restp ihp =>
        intro hnd hmem; rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hmem with hEq | hIn
        · rw [hEq]; simp only [↓reduceIte]
          rw [List.map_congr_left (fun q hq => by simp [show p ≠ q from fun h => hnd.1 (h ▸ hq)] :
            ∀ q ∈ restp, (if p = q then w q else 0) = 0), list_sum_map_const_nat_s27]; simp
        · simp only [show u.take L ≠ p from fun h => hnd.1 (h ▸ hIn), ↓reduceIte, Nat.zero_add]; exact ihp hnd.2 hIn
    rw [hind (allBoolLists L) (allBoolLists_nodup_s27 L) (hall u (by simp))]

private def cartesianConcat_s27 : List (List (List Bool)) → List (List Bool)
  | [] => [[]]
  | B :: rest => B.flatMap (fun u => (cartesianConcat_s27 rest).map (u ++ ·))

private theorem cartesianConcat_length_s27 (Bs : List (List (List Bool))) :
    (cartesianConcat_s27 Bs).length = natProd_s27 (Bs.map List.length) := by
  induction Bs with
  | nil => rfl
  | cons B rest ih =>
    simp only [cartesianConcat_s27, length_flatMap_s27, List.map_cons, natProd_s27]
    rw [List.map_congr_left (fun _ _ => by simp : ∀ u ∈ B, ((cartesianConcat_s27 rest).map (u ++ ·)).length = (cartesianConcat_s27 rest).length),
      list_sum_map_const_nat_s27, ih]

private theorem cartesianConcat_nodup_s27 (Bs : List (List (List Bool))) (M : Nat)
    (hnd : ∀ B ∈ Bs, B.Nodup) (hunif : ∀ B ∈ Bs, ∀ u ∈ B, u.length = M) :
    (cartesianConcat_s27 Bs).Nodup := by
  induction Bs with
  | nil => simp [cartesianConcat_s27]
  | cons B rest ih =>
    simp only [cartesianConcat_s27]
    have hnd_rest := ih (fun B' hB' => hnd B' (by simp [hB'])) (fun B' hB' => hunif B' (by simp [hB']))
    apply nodup_flatMap_s27 B _ (hnd B (by simp))
      (fun u _ => nodup_map_inj_s27 (u ++ ·) _ hnd_rest (fun _ _ _ _ h => List.append_cancel_left h))
    intro u hu v hv hne x hx hy
    rcases List.mem_map.mp hx with ⟨r1, _, rfl⟩; rcases List.mem_map.mp hy with ⟨r2, _, heq⟩
    have hul : u.length = M := hunif B (by simp) u hu
    have hvl : v.length = M := hunif B (by simp) v hv
    have htake := congrArg (List.take M) heq
    rw [take_append_of_le_s27 v r2 (by omega), take_append_of_le_s27 u r1 (by omega),
      List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at htake
    exact hne htake.symm

private theorem cartesianConcat_mem_extract_s27 (Bs : List (List (List Bool))) (M : Nat) :
    ∀ W ∈ cartesianConcat_s27 Bs, (∀ B ∈ Bs, ∀ u ∈ B, u.length = M) →
      W.length = Bs.length * M ∧ (∀ j (hj : j < Bs.length), (W.drop (j * M)).take M ∈ Bs[j]) := by
  induction Bs with
  | nil => intro W hW _; simp only [cartesianConcat_s27, List.mem_singleton] at hW; subst hW; exact ⟨by simp, fun j hj => by simp at hj⟩
  | cons B rest ih =>
    intro W hW hunif; rcases List.mem_flatMap.mp hW with ⟨u, hu, hW'⟩; rcases List.mem_map.mp hW' with ⟨Wrest, hWrest, rfl⟩
    have hul : u.length = M := hunif B (by simp) u hu
    obtain ⟨hWrest_len, hWrest_blk⟩ := ih Wrest hWrest (fun B' hB' => hunif B' (by simp [hB']))
    refine ⟨by simp [List.length_append, hul, hWrest_len, Nat.succ_mul]; omega, fun j hj => ?_⟩
    cases j with
    | zero => rw [Nat.zero_mul, List.drop_zero, take_append_of_le_s27 u Wrest (by omega), List.take_of_length_le (by omega)]; exact hu
    | succ j' =>
      rw [drop_append_of_ge_s27 u Wrest (by rw [Nat.succ_mul]; omega), hul,
        show (j' + 1) * M - M = j' * M by rw [Nat.succ_mul]; omega]
      simpa using hWrest_blk j' (by simpa using hj)

private theorem periodic_words_card_le_s27 (N : Nat) :
    ((allBoolLists N).filter (fun W => !isPrimitiveWordBool W)).length ≤ N * 2 ^ (N / 2) := by
  let recWord : Nat → List Bool → List Bool := fun p u => (List.range N).map (fun i => u.getD (i % p) false)
  let cand : List (List Bool) := (List.range (N / 2)).flatMap fun k => (allBoolLists (k + 1)).map (recWord (k + 1))
  have hsub : ∀ W ∈ (allBoolLists N).filter (fun W => !isPrimitiveWordBool W), W ∈ cand := by
    intro W hW; simp only [List.mem_filter, allBoolLists_mem_iff_s27, Bool.not_eq_true'] at hW
    obtain ⟨hWlen, hnotp⟩ := hW
    have hex : ∃ p, 1 ≤ p ∧ p < N ∧ rotL p W = W := Classical.byContradiction fun hno =>
      Bool.noConfusion (hnotp ▸ (isPrimitiveWordBool_iff W).mpr (fun p hp1 hpN hEq => hno ⟨p, hp1, by omega, hEq⟩))
    obtain ⟨p0, hp01, hp0N, hrot0⟩ := hex
    obtain ⟨p, hp1, hp_half, hrot⟩ : ∃ p, 1 ≤ p ∧ p ≤ N / 2 ∧ rotL p W = W := by
      by_cases hle : 2 * p0 ≤ N
      · exact ⟨p0, hp01, by omega, hrot0⟩
      · refine ⟨N - p0, by omega, by omega, ?_⟩
        have hadd := rotL_add (N - p0) p0 W
        rw [hrot0, show p0 + (N - p0) = W.length by omega] at hadd
        have hfull : rotL W.length W = W := by rw [← rotL_mod, Nat.mod_self, rotL_zero]
        rwa [hfull] at hadd
    have hper : ∀ n i, i ≤ n → (hiN : i < N) → W[i]'(by omega) = W[i % p]'(by have := Nat.mod_lt i (by omega : 0 < p); omega) := by
      intro n; induction n with
      | zero => intro i hin _; have hi0 : i = 0 := (by omega); subst hi0; simp
      | succ n ih =>
        intro i hin hiN
        by_cases hip : i < p
        · congr 1; exact (Nat.mod_eq_of_lt hip).symm
        · have hge := rotL_getElem p W (i - p) (by rw [rotL_length]; omega)
          have h1 : W[i - p]'(by omega) = W[i]'(by omega) := by
            rw [show W[i - p]'(by omega) = (rotL p W)[i - p]'(by rw [rotL_length]; omega) by simp [hrot], hge]
            congr 1; rw [show p + (i - p) = i by omega]; exact Nat.mod_eq_of_lt (by omega)
          have hmodp : (i - p) % p = i % p := by
            have := Nat.add_mod_right (i - p) p; rw [show i - p + p = i by omega] at this; exact this.symm
          rw [← h1, ih (i - p) (by omega) (by omega)]; congr 1
    apply List.mem_flatMap.mpr
    refine ⟨p - 1, List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨W.take p, (allBoolLists_mem_iff_s27 (p - 1 + 1) _).mpr (by simp [hWlen]; omega), ?_⟩⟩
    apply List.ext_getElem
    · simp [recWord, hWlen]
    · intro i hi1 _; have hiN : i < N := by omega
      have hmod_lt : i % p < p := Nat.mod_lt i (by omega)
      simp only [recWord, show p - 1 + 1 = p by omega, List.getElem_map, List.getElem_range]
      rw [getD_eq_getElem_s27 _ _ _ (by simp [hWlen]; omega), List.getElem_take, ← hper i i (Nat.le_refl i) hiN]
  have hle := nodup_length_le_of_subset_s27 _ cand ((allBoolLists_nodup_s27 N).filter _) hsub
  have hcand_le : cand.length ≤ N * 2 ^ (N / 2) := by
    rw [length_flatMap_s27]
    have hmap_le := list_sum_map_le_nat_s27 (List.range (N / 2))
      (fun k => ((allBoolLists (k + 1)).map (recWord (k + 1))).length) (fun _ => 2 ^ (N / 2))
      (fun k hk => by dsimp only; rw [List.length_map, allBoolLists_length_s27]; exact Nat.pow_le_pow_right (by decide) (by have := List.mem_range.mp hk; omega))
    rw [list_sum_map_const_nat_s27, List.length_range] at hmap_le
    have := Nat.mul_le_mul_right (2 ^ (N / 2)) (by omega : N / 2 ≤ N); omega
  exact Nat.le_trans hle hcand_le

private theorem binCoeff_crit_lb_s27 (N r : Nat) (hlo : N < 2 * r) (hhi : 3 * r < 2 * N) :
    3 ^ N ≤ (N + 1) * 2 ^ ((2 * N + 1) / 3) * binCoeff N r := by
  have hrange_succ : ∀ m, List.range (m + 1) = 0 :: (List.range m).map (· + 1) :=
    fun m => List.ext_getElem (by simp) (fun i _ _ => by cases i <;> simp)
  have hbinom3 : ∀ n, ((List.range (n + 1)).map (fun k => binCoeff n k * 2 ^ k)).sum = 3 ^ n := by
    intro n; induction n with
    | zero => decide
    | succ n ih =>
      have hsplit : ((List.range (n + 2)).map (fun k => binCoeff (n + 1) k * 2 ^ k)).sum =
          ((List.range (n + 1)).map (fun k => binCoeff n k * 2 ^ k)).sum +
          2 * ((List.range (n + 1)).map (fun k => binCoeff n k * 2 ^ k)).sum := by
        rw [hrange_succ (n + 1), List.map_cons, List.sum_cons, List.map_map]
        rw [List.map_congr_left (fun k _ => by
          simp only [Function.comp_def, binCoeff, Nat.add_mul, Nat.pow_succ]; ac_rfl :
          ∀ k ∈ List.range (n + 1), ((fun k => binCoeff (n + 1) k * 2 ^ k) ∘ (· + 1)) k =
            2 * (binCoeff n k * 2 ^ k) + binCoeff n (k + 1) * 2 ^ (k + 1))]
        rw [list_sum_map_add_nat_s27, list_sum_map_mul_left_nat_s27]
        have hshift : 1 + ((List.range (n + 1)).map (fun k => binCoeff n (k + 1) * 2 ^ (k + 1))).sum =
            ((List.range (n + 1)).map (fun k => binCoeff n k * 2 ^ k)).sum := by
          conv => lhs; rw [List.range_succ, List.map_append, nat_sum_append_s27]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
            binCoeff_of_lt_s27 n (n + 1) (by omega), Nat.zero_mul]
          conv => rhs; rw [hrange_succ n, List.map_cons, List.sum_cons, List.map_map]
          simp only [binCoeff_zero_s27, Nat.pow_zero, Nat.mul_one, Function.comp_def]
        rw [binCoeff_zero_s27, Nat.pow_zero, Nat.mul_one]; omega
      rw [hsplit, ih, Nat.pow_succ]; omega
  let T : Nat → Nat := fun k => binCoeff N k * 2 ^ k; let ks := (2 * N + 1) / 3
  have hT_inc : ∀ k < ks, T k ≤ T (k + 1) := by
    intro k hk; have hmul : (k + 1) * T k ≤ (k + 1) * T (k + 1) := by
      calc (k + 1) * (binCoeff N k * 2 ^ k) ≤ (2 * (N - k)) * (binCoeff N k * 2 ^ k) := Nat.mul_le_mul_right _ (by dsimp [ks] at hk; omega)
        _ = ((N - k) * binCoeff N k) * (2 ^ k * 2) := by ac_rfl
        _ = ((k + 1) * binCoeff N (k + 1)) * 2 ^ (k + 1) := by rw [← binCoeff_step_s27 N k (by dsimp [ks] at hk; omega), Nat.pow_succ]
        _ = (k + 1) * (binCoeff N (k + 1) * 2 ^ (k + 1)) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hT_dec : ∀ k, ks ≤ k → k < N → T (k + 1) ≤ T k := by
    intro k hk hkN; have hmul : (k + 1) * T (k + 1) ≤ (k + 1) * T k := by
      calc (k + 1) * (binCoeff N (k + 1) * 2 ^ (k + 1)) = ((k + 1) * binCoeff N (k + 1)) * (2 ^ k * 2) := by rw [Nat.pow_succ]; ac_rfl
        _ = (2 * (N - k)) * (binCoeff N k * 2 ^ k) := by rw [binCoeff_step_s27 N k hkN]; ac_rfl
        _ ≤ (k + 1) * (binCoeff N k * 2 ^ k) := Nat.mul_le_mul_right _ (by dsimp [ks] at hk; omega)
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hT_max : ∀ k ≤ N, T k ≤ T ks := by
    intro k hkN; by_cases hle : k ≤ ks
    · have hup : ∀ d, k + d ≤ ks → T k ≤ T (k + d) := fun d => by
        induction d with | zero => intro _; exact Nat.le_refl _ | succ d ihd => intro hd; exact Nat.le_trans (ihd (by omega)) (hT_inc (k + d) (by omega))
      have := hup (ks - k) (by omega); rwa [show k + (ks - k) = ks by omega] at this
    · have hdn : ∀ d, ks + d ≤ N → T (ks + d) ≤ T ks := fun d => by
        induction d with | zero => intro _; exact Nat.le_refl _ | succ d ihd => intro hd; exact Nat.le_trans (hT_dec (ks + d) (by omega) (by omega)) (ihd (by omega))
      have := hdn (k - ks) (by omega); rwa [show ks + (k - ks) = k by omega] at this
  have hsum_le : 3 ^ N ≤ (N + 1) * T ks := by
    rw [← hbinom3 N]
    have hle := list_sum_map_le_nat_s27 (List.range (N + 1)) T (fun _ => T ks)
      (fun k hk => hT_max k (by have := List.mem_range.mp hk; omega))
    rwa [list_sum_map_const_nat_s27, List.length_range] at hle
  have hC_dec : ∀ k, N < 2 * k → k < N → binCoeff N (k + 1) ≤ binCoeff N k := fun k hk hkN =>
    Nat.le_of_mul_le_mul_left (by rw [binCoeff_step_s27 N k hkN]; exact Nat.mul_le_mul_right _ (by omega) :
      (k + 1) * binCoeff N (k + 1) ≤ (k + 1) * binCoeff N k) (by omega)
  have hC_le : binCoeff N ks ≤ binCoeff N r := by
    have hdn : ∀ d, r + d ≤ N → binCoeff N (r + d) ≤ binCoeff N r := fun d => by
      induction d with | zero => intro _; exact Nat.le_refl _ | succ d ihd => intro hd; exact Nat.le_trans (hC_dec (r + d) (by omega) (by omega)) (ihd (by omega))
    have := hdn (ks - r) (by dsimp [ks]; omega); rwa [show r + (ks - r) = ks by dsimp [ks]; omega] at this
  calc 3 ^ N ≤ (N + 1) * (binCoeff N ks * 2 ^ ks) := hsum_le
    _ = (N + 1) * 2 ^ ks * binCoeff N ks := by ac_rfl
    _ ≤ (N + 1) * 2 ^ ks * binCoeff N r := Nat.mul_le_mul_left _ hC_le

private theorem pow2_19_le_pow3_12_s27 (q : Nat) : 2 ^ (19 * q) ≤ 3 ^ (12 * q) := by
  rw [Nat.pow_mul, Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide : 2 ^ 19 ≤ 3 ^ 12) q

private theorem pow3_17_mul_le_pow2_27_s27 (e : Nat) : 3 ^ (17 * e) ≤ 2 ^ (27 * e) := by
  rw [Nat.pow_mul, Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide : 3 ^ 17 ≤ 2 ^ 27) e

private theorem bitLen_le_cbrt_s27 (N : Nat) (hK : 30 ≤ natCbrt N) : bitLen N ≤ natCbrt N := by
  let K := natCbrt N
  have hcub_lt : ∀ k, 14 ≤ k → (k + 1) ^ 3 < 2 ^ k := by
    intro k hk; induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk14 : k = 13
      · subst hk14; decide
      · have hih := ih (by omega)
        have hstep : (k + 2) ^ 3 ≤ 2 * (k + 1) ^ 3 := by
          have h1 : (k + 2) ^ 3 = (k + 1) ^ 3 + 3 * (k + 1) ^ 2 + 3 * (k + 1) + 1 := by
            rw [show k + 2 = (k + 1) + 1 by omega]; generalize k + 1 = m
            rw [Nat.pow_succ, Nat.pow_two, Nat.pow_succ, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add,
              Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_one, Nat.mul_one, Nat.one_mul, Nat.add_mul, Nat.one_mul]; omega
          have h2 : 4 * (k + 1) ^ 2 ≤ (k + 1) ^ 3 := by rw [Nat.pow_succ (k + 1) 2, Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
          have h3 : 3 * (k + 1) + 1 ≤ (k + 1) ^ 2 := by rw [Nat.pow_two]; have := Nat.mul_le_mul_right (k + 1) (by omega : 4 ≤ k + 1); omega
          omega
        rw [show k + 1 + 1 = k + 2 by omega, Nat.pow_succ 2 k]; omega
  have hN_lt_pow : N < 2 ^ K := Nat.lt_trans (natCbrt_spec N).2 (hcub_lt K (by omega))
  have hN1 : 1 ≤ N := by
    have hsp : K ^ 3 ≤ N := (natCbrt_spec N).1; have : 0 < K ^ 3 := Nat.pow_pos (by dsimp [K]; omega); omega
  have hbl := (bitLen_spec N).2 hN1
  apply Classical.byContradiction; intro hgt
  have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by dsimp [K] at hgt ⊢; omega : K ≤ bitLen N - 1); omega

private theorem binom_term_le_pow_s27 (n P Q0 k : Nat) (hk : k ≤ n) :
    binCoeff n k * P ^ k * Q0 ^ (n - k) ≤ (P + Q0) ^ n := by
  have hsum : ((List.range (n + 1)).map (binomW_s27 n P Q0)).sum = (P + Q0) ^ n := by
    have hI := (binomW_central_moments_s27 n P Q0).1
    have hcast : (((List.range (n + 1)).map (binomW_s27 n P Q0)).sum : Int) =
        ((List.range (n + 1)).map (fun s => (binomW_s27 n P Q0 s : Int))).sum := by
      suffices ∀ l : List Nat, ((l.map (binomW_s27 n P Q0)).sum : Int) =
          (l.map (fun s => (binomW_s27 n P Q0 s : Int))).sum from this _
      intro l; induction l with | nil => simp | cons a r ih => simp [ih]
    rw [← hcast] at hI
    have hDcast : ((P : Int) + (Q0 : Int)) ^ n = (((P + Q0) ^ n : Nat) : Int) := by exact_mod_cast rfl
    rw [hDcast] at hI
    exact_mod_cast hI
  rw [← hsum]
  have hmem : k ∈ List.range (n + 1) := List.mem_range.mpr (by omega)
  rcases List.append_of_mem hmem with ⟨l1, l2, hl⟩
  rw [hl, List.map_append, nat_sum_append_s27, List.map_cons, List.sum_cons]
  unfold binomW_s27; omega

private theorem list_sum_le_length_mul_s27 (l : List Nat) (M : Nat) (h : ∀ x ∈ l, x ≤ M) :
    l.sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a r ih =>
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    have ha := h a (by simp)
    have hr := ih (fun x hx => h x (by simp [hx]))
    omega

private theorem natProd_binomW_eq_s27 (M P Q0 : Nat) :
    ∀ (ts : List Nat), (∀ s ∈ ts, s ≤ M) →
      natProd_s27 (ts.map (binomW_s27 M P Q0)) =
        natProd_s27 (ts.map (binCoeff M)) * P ^ ts.sum * Q0 ^ (ts.length * M - ts.sum) := by
  intro ts
  induction ts with
  | nil => intro _; simp [natProd_s27]
  | cons s rest ih =>
    intro hall
    have hsM : s ≤ M := hall s (by simp)
    have hrest := ih (fun x hx => hall x (by simp [hx]))
    have hrest_sum_le : rest.sum ≤ rest.length * M :=
      list_sum_le_length_mul_s27 rest M (fun x hx => hall x (by simp [hx]))
    simp only [List.map_cons, natProd_s27, List.sum_cons, List.length_cons, Nat.succ_mul]
    rw [hrest]
    unfold binomW_s27
    have hsub : rest.length * M + M - (s + rest.sum) = (M - s) + (rest.length * M - rest.sum) := by omega
    rw [hsub, Nat.pow_add P s rest.sum, Nat.pow_add Q0 (M - s) (rest.length * M - rest.sum)]
    ac_rfl

private def dpRev_s27 (K M r_main B a0 : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 =>
    let posStep := (List.range (M + 1)).filter (fun s => decide (r_main ≤ K * s ∧ K * s ≤ r_main + K * B))
    let negStep := (List.range (M + 1)).filter (fun s => decide (K * s ≤ r_main ∧ r_main ≤ K * s + K * B))
    (dpRev_s27 K M r_main B a0 n).flatMap (fun xs =>
      let S := 2 * a0 + xs.sum
      let steps := if (n + 2) * r_main ≤ K * S then negStep else posStep
      steps.map (fun s => s :: xs))

private theorem dpRev_nodup_s27 (K M r_main B a0 : Nat) :
    ∀ n, (dpRev_s27 K M r_main B a0 n).Nodup := by
  intro n
  induction n with
  | zero => simp [dpRev_s27]
  | succ n ih =>
    simp only [dpRev_s27]
    apply nodup_flatMap_s27 _ _ ih
    · intro xs _
      have hst_nd : (if (n + 2) * r_main ≤ K * (2 * a0 + xs.sum) then
          (List.range (M + 1)).filter (fun s => decide (K * s ≤ r_main ∧ r_main ≤ K * s + K * B))
        else
          (List.range (M + 1)).filter (fun s => decide (r_main ≤ K * s ∧ K * s ≤ r_main + K * B))).Nodup := by
        split <;> exact (List.nodup_range (M + 1)).filter _
      exact nodup_map_inj_s27 (fun s => s :: xs) _ hst_nd (fun _ _ _ _ h => (List.cons.inj h).1)
    · intro xs _ ys _ hne z hx hy
      rcases List.mem_map.mp hx with ⟨s1, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨s2, _, heq⟩
      exact hne (List.cons.inj heq).2.symm

private theorem dpRev_invariants_s27 (K M r_main B a0 : Nat)
    (hinit : K * (2 * a0) ≤ 2 * r_main + K * B ∧ 2 * r_main ≤ K * (2 * a0) + K * B) :
    ∀ n, ∀ xs ∈ dpRev_s27 K M r_main B a0 n,
      xs.length = n ∧ (∀ s ∈ xs, s ≤ M) ∧
      (∀ k ≤ n,
        K * (2 * a0 + (xs.reverse.take k).sum) ≤ (k + 2) * r_main + K * B ∧
        (k + 2) * r_main ≤ K * (2 * a0 + (xs.reverse.take k).sum) + K * B) := by
  intro n
  induction n with
  | zero =>
    intro xs hxs
    simp only [dpRev_s27, List.mem_singleton] at hxs
    subst hxs
    refine ⟨rfl, (fun _ h => by cases h), fun k hk => ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0; simpa using hinit
  | succ n ih =>
    intro ys hys
    simp only [dpRev_s27, List.mem_flatMap, List.mem_map] at hys
    rcases hys with ⟨xs, hxs, s, hs, rfl⟩
    obtain ⟨hxlen, hxM, hxdr⟩ := ih xs hxs
    have hcur := hxdr n (Nat.le_refl n)
    have hrev_n : xs.reverse.take n = xs.reverse := List.take_of_length_le (by simp [hxlen])
    rw [hrev_n, nat_sum_reverse_s27] at hcur
    have hsM_and_step : s ≤ M ∧
        K * (2 * a0 + (s + xs.sum)) ≤ (n + 3) * r_main + K * B ∧
        (n + 3) * r_main ≤ K * (2 * a0 + (s + xs.sum)) + K * B := by
      have hmul_sum : K * (2 * a0 + (s + xs.sum)) = K * (2 * a0 + xs.sum) + K * s := by
        rw [show 2 * a0 + (s + xs.sum) = (2 * a0 + xs.sum) + s by omega, Nat.mul_add]
      have hmul_n3 : (n + 3) * r_main = (n + 2) * r_main + r_main := by
        rw [show n + 3 = (n + 2) + 1 by omega, Nat.add_mul, Nat.one_mul]
      by_cases hge : (n + 2) * r_main ≤ K * (2 * a0 + xs.sum)
      · simp only [hge, ↓reduceIte, List.mem_filter, List.mem_range, decide_eq_true_eq] at hs
        refine ⟨by omega, by omega, by omega⟩
      · simp only [hge, ↓reduceIte, List.mem_filter, List.mem_range, decide_eq_true_eq] at hs
        refine ⟨by omega, by omega, by omega⟩
    refine ⟨by simp [hxlen], ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hxin
      · exact hsM_and_step.1
      · exact hxM x hxin
    · intro k hk
      by_cases hkn : k ≤ n
      · rw [List.reverse_cons, take_append_of_le_s27 xs.reverse [s] (by simp [hxlen]; exact hkn)]
        exact hxdr k hkn
      · have hkeq : k = n + 1 := by omega
        subst hkeq
        have htk : (s :: xs).reverse.take (n + 1) = (s :: xs).reverse :=
          List.take_of_length_le (by simp [hxlen])
        rw [htk, nat_sum_reverse_s27, List.sum_cons]
        exact ⟨hsM_and_step.2.1, hsM_and_step.2.2⟩

private theorem dpRev_mass_lb_s27 (K M r_main Q0 a0 : Nat)
    (hK : 1 ≤ K) (hM : 900 ≤ M) (hDKM : r_main + Q0 = K * M)
    (hP_lo : 2 * (r_main + Q0) ≤ 5 * r_main) (hP_hi : 10 * r_main ≤ 7 * (r_main + Q0)) :
    let D := r_main + Q0
    let B := 2 * (natSqrt M + 1)
    ∀ n, (D ^ M) ^ n ≤
      24 ^ n * ((dpRev_s27 K M r_main B a0 n).map (fun xs => natProd_s27 (xs.map (binomW_s27 M r_main Q0)))).sum := by
  intro D B n
  have hD_pos : 1 ≤ D := by have := Nat.mul_pos hK (by omega : 0 < M); dsimp [D]; omega
  have htw := binomW_two_sided_mass_s27 M r_main Q0 hM hD_pos hP_lo hP_hi
  have hpos_eq : (List.range (M + 1)).filter (fun s => decide (r_main ≤ K * s ∧ K * s ≤ r_main + K * B)) =
      (List.range (M + 1)).filter (fun s => decide (M * r_main ≤ D * s ∧ D * s ≤ M * r_main + D * B)) := by
    apply List.filter_congr; intro s _
    simp only [decide_eq_decide]
    have e1 : D * s = M * (K * s) := by dsimp [D]; rw [hDKM]; ac_rfl
    have e2 : D * B = M * (K * B) := by dsimp [D]; rw [hDKM]; ac_rfl
    rw [e1, e2, ← Nat.mul_add M r_main (K * B)]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨Nat.mul_le_mul_left M h1, Nat.mul_le_mul_left M h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Nat.le_of_mul_le_mul_left h1 (by omega), Nat.le_of_mul_le_mul_left h2 (by omega)⟩
  have hneg_eq : (List.range (M + 1)).filter (fun s => decide (K * s ≤ r_main ∧ r_main ≤ K * s + K * B)) =
      (List.range (M + 1)).filter (fun s => decide (D * s ≤ M * r_main ∧ M * r_main ≤ D * s + D * B)) := by
    apply List.filter_congr; intro s _
    simp only [decide_eq_decide]
    have e1 : D * s = M * (K * s) := by dsimp [D]; rw [hDKM]; ac_rfl
    have e2 : D * B = M * (K * B) := by dsimp [D]; rw [hDKM]; ac_rfl
    rw [e1, e2, ← Nat.mul_add M (K * s) (K * B)]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨Nat.mul_le_mul_left M h1, Nat.mul_le_mul_left M h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Nat.le_of_mul_le_mul_left h1 (by omega), Nat.le_of_mul_le_mul_left h2 (by omega)⟩
  let wProd : List Nat → Nat := fun xs => natProd_s27 (xs.map (binomW_s27 M r_main Q0))
  induction n with
  | zero => simp [dpRev_s27, wProd, natProd_s27]
  | succ n ih =>
    have hstep_sum : ((dpRev_s27 K M r_main B a0 (n + 1)).map wProd).sum =
        ((dpRev_s27 K M r_main B a0 n).map (fun xs =>
          let steps := if (n + 2) * r_main ≤ K * (2 * a0 + xs.sum) then
            (List.range (M + 1)).filter (fun s => decide (K * s ≤ r_main ∧ r_main ≤ K * s + K * B))
          else
            (List.range (M + 1)).filter (fun s => decide (r_main ≤ K * s ∧ K * s ≤ r_main + K * B))
          (steps.map (binomW_s27 M r_main Q0)).sum * wProd xs)).sum := by
      simp only [dpRev_s27]
      rw [sum_flatMap_nat_s27]
      congr 1; apply List.map_congr_left; intro xs _
      rw [List.map_map]
      have hfm : ∀ (st : List Nat),
          (st.map (wProd ∘ (fun s => s :: xs))).sum = (st.map (binomW_s27 M r_main Q0)).sum * wProd xs := by
        intro st
        have h1 : st.map (wProd ∘ (fun s => s :: xs)) = st.map (fun s => wProd xs * binomW_s27 M r_main Q0 s) :=
          List.map_congr_left (fun s _ => by simp only [Function.comp_def, wProd, List.map_cons, natProd_s27]; ac_rfl)
        rw [h1, list_sum_map_mul_left_nat_s27, Nat.mul_comm]
      exact hfm _
    have hstep_lb : D ^ M * ((dpRev_s27 K M r_main B a0 n).map wProd).sum ≤
        24 * ((dpRev_s27 K M r_main B a0 (n + 1)).map wProd).sum := by
      rw [hstep_sum, ← list_sum_map_mul_left_nat_s27, ← list_sum_map_mul_left_nat_s27]
      apply list_sum_map_le_nat_s27; intro xs _
      dsimp only
      have h24 : D ^ M ≤ 24 * ((if (n + 2) * r_main ≤ K * (2 * a0 + xs.sum) then
            (List.range (M + 1)).filter (fun s => decide (K * s ≤ r_main ∧ r_main ≤ K * s + K * B))
          else
            (List.range (M + 1)).filter (fun s => decide (r_main ≤ K * s ∧ K * s ≤ r_main + K * B))).map (binomW_s27 M r_main Q0)).sum := by
        split
        · rw [hneg_eq]; exact htw.2
        · rw [hpos_eq]; exact htw.1
      have hmul := Nat.mul_le_mul_right (wProd xs) h24
      rwa [Nat.mul_assoc] at hmul
    calc (D ^ M) ^ (n + 1) = D ^ M * (D ^ M) ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ D ^ M * (24 ^ n * ((dpRev_s27 K M r_main B a0 n).map wProd).sum) := Nat.mul_le_mul_left _ ih
      _ = 24 ^ n * (D ^ M * ((dpRev_s27 K M r_main B a0 n).map wProd).sum) := by ac_rfl
      _ ≤ 24 ^ n * (24 * ((dpRev_s27 K M r_main B a0 (n + 1)).map wProd).sum) := Nat.mul_le_mul_left _ hstep_lb
      _ = 24 ^ (n + 1) * ((dpRev_s27 K M r_main B a0 (n + 1)).map wProd).sum := by rw [Nat.pow_succ]; ac_rfl

/-- **Upgrade 1 Flagship Cardinality Bound (`familyCSharp_card_lower_bound`, Tier 1)**:
    For all `N ≥ 27,000` (`natCbrt N ≥ 30`) and all `r` on the critical strip
    `3^r < 2^N ∧ N < 2 * r`,
    `binCoeff N r ≤ ((allBoolLists N).filter (inFamilyCSharpBool N r)).length * 2 ^ (28 * natCbrt N)`.
    Completely eliminates the `O(log N)` factor from Stage 26, matching `No-Go #32`'s
    `2^(-Theta(N^(1/3)))` CDE horizon up to a constant in the exponent. -/
theorem familyCSharp_card_lower_bound (N r : Nat) (hN : 27000 ≤ N)
    (h3lt2 : 3 ^ r < 2 ^ N) (h2r : N < 2 * r) :
    binCoeff N r ≤
      ((allBoolLists N).filter (inFamilyCSharpBool N r)).length * 2 ^ (28 * natCbrt N) := by
  let K := natCbrt N; let M := N / K; let R := N % K; let L := 17 * K; let B := 2 * (natSqrt M + 1)
  have hK30 : 30 ≤ K := Classical.byContradiction fun hlt => by
    have hsp := natCbrt_spec N; have hcub := Nat.pow_le_pow_left (by omega : K + 1 ≤ 30) 3
    have h27 : 30 ^ 3 = 27000 := by decide
    dsimp only [K] at hcub ⊢; omega
  have hN_eq : K * M + R = N := Nat.div_add_mod N K
  have hR_lt : R < K := Nat.mod_lt N (by omega)
  have hM_ge_KK : K * K ≤ M :=
    (Nat.le_div_iff_mul_le (by omega : 0 < K)).mpr (by
      rw [Nat.mul_comm]; have hsp := (natCbrt_spec N).1; rw [Nat.pow_succ, Nat.pow_two, Nat.mul_assoc] at hsp; exact hsp)
  have hM900 : 900 ≤ M := by have := Nat.mul_le_mul hK30 hK30; omega
  have hLM : L ≤ M := by have := Nat.mul_le_mul_right K (by omega : 17 ≤ K); dsimp [L]; omega
  have hB_le : B ≤ 2 * K + 4 := by have := natSqrt_div_cbrt_le_s27 N (by omega); dsimp [B, M, K] at this ⊢; omega
  have hB_ge : 62 ≤ B := by
    have hs30 : 30 ≤ natSqrt M := natSqrt_le_iff_s27.mpr (by omega)
    dsimp [B]; omega
  have hr_bounds := growth_3r_2N_s27 N r (by omega) h3lt2
  have hr3_lt_2N : 3 * r < 2 * N := hr_bounds.1
  have hex_tail : ∃ r_tail ≤ R, r_tail ≤ r ∧ r - r_tail ≤ K * M ∧
      binCoeff N r ≤ (R + 1) * (binCoeff (K * M) (r - r_tail) * binCoeff R r_tail) := by
    have hv := vandermonde_binCoeff (K * M) R r; rw [hN_eq] at hv
    let g : Nat → Nat := fun rt => binCoeff (K * M) (r - rt) * binCoeff R rt
    have hmax_ex : ∀ (l : List Nat), l ≠ [] → ∃ m ∈ l, ∀ x ∈ l, g x ≤ g m := by
      intro l; induction l with
      | nil => intro h; exact absurd rfl h
      | cons a rest ih =>
        intro _; cases rest with
        | nil => exact ⟨a, by simp, fun x hx => by simp at hx; subst hx; exact Nat.le_refl _⟩
        | cons b bs =>
          obtain ⟨m, hm, hmax⟩ := ih (by simp)
          by_cases hga : g m ≤ g a
          · exact ⟨a, by simp, fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ Nat.le_refl _) (fun hxr => Nat.le_trans (hmax x hxr) hga)⟩
          · exact ⟨m, by simp [hm], fun x hx => (List.mem_cons.mp hx).elim (fun h => by subst h; omega) (fun hxr => hmax x hxr)⟩
    let m_lim := if r ≤ R then r else R
    obtain ⟨rt0, hrt0_mem, hrt0_max⟩ := hmax_ex (List.range (m_lim + 1)) (by simp)
    have hrt0_le : rt0 ≤ R ∧ rt0 ≤ r := by
      have := List.mem_range.mp hrt0_mem; dsimp only [m_lim] at this; split at this <;> omega
    have hbound : binCoeff N r ≤ (R + 1) * g rt0 := by
      rw [← hv]
      have hfilt := sum_filter_ge_of_zero_s27 (List.range (r + 1)) (fun r1 => decide (r - R ≤ r1))
        (fun r1 => binCoeff (K * M) r1 * binCoeff R (r - r1))
        (fun x hx hnot => by
          have hxle : x ≤ r := by have := List.mem_range.mp hx; omega
          simp only [decide_eq_false_iff_not] at hnot; dsimp only
          rw [binCoeff_of_lt_s27 R (r - x) (by omega)]; simp)
      have hterm : ∀ r1 ∈ (List.range (r + 1)).filter (fun r1 => decide (r - R ≤ r1)),
          binCoeff (K * M) r1 * binCoeff R (r - r1) ≤ g rt0 := by
        intro r1 hr1; simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hr1
        have hm := hrt0_max (r - r1) (List.mem_range.mpr (by dsimp only [m_lim]; split <;> omega))
        dsimp [g] at hm; rwa [show r - (r - r1) = r1 by omega] at hm
      have hlen_le : ((List.range (r + 1)).filter (fun r1 => decide (r - R ≤ r1))).length ≤ R + 1 := by
        have hle := nodup_length_le_of_subset_s27 ((List.range (r + 1)).filter (fun r1 => decide (r - R ≤ r1)))
          ((List.range (R + 1)).map (fun j => r - R + j)) ((List.nodup_range _).filter _) (fun x hx => by
            simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hx
            exact List.mem_map.mpr ⟨x - (r - R), List.mem_range.mpr (by omega), by omega⟩)
        simpa using hle
      have hle_c := list_sum_map_le_nat_s27 _ _ (fun _ => g rt0) hterm
      rw [list_sum_map_const_nat_s27] at hle_c
      exact Nat.le_trans (Nat.le_trans hfilt hle_c) (Nat.mul_le_mul_right _ hlen_le)
    by_cases hrm_le : r - rt0 ≤ K * M
    · exact ⟨rt0, hrt0_le.1, hrt0_le.2, hrm_le, hbound⟩
    · have hg0 : g rt0 = 0 := by dsimp [g]; rw [binCoeff_of_lt_s27 (K * M) (r - rt0) (by omega)]; simp
      have hpos : 0 < binCoeff N r := Classical.byContradiction fun h0 => by
        have hlb := binCoeff_crit_lb_s27 N r h2r hr3_lt_2N; have := Nat.pow_pos (a := 3) (n := N) (by decide)
        rw [show binCoeff N r = 0 by omega, Nat.mul_zero] at hlb; omega
      rw [hg0, Nat.mul_zero] at hbound; omega
  obtain ⟨r_tail, hrt_R, hrt_r, hrm_KM, hvand_tail⟩ := hex_tail
  let r_main := r - r_tail
  let Q0 := K * M - r_main
  let D := r_main + Q0
  have hDKM : D = K * M := by dsimp [D, Q0]; omega
  have hD_pos : 1 ≤ D := by have := Nat.mul_pos (by omega : 0 < K) (by omega : 0 < M); omega
  have h10K_le_N : 10 * K ≤ N := by
    have h1 := Nat.mul_le_mul_left K hM900; omega
  have hP_lo : 2 * D ≤ 5 * r_main := by dsimp [D, r_main]; omega
  have hP_hi : 10 * r_main ≤ 7 * D := by
    have h20K : 20 * K ≤ D := by have := Nat.mul_le_mul_left K (by omega : 20 ≤ M); omega
    dsimp [D, r_main]; omega
  have hP_pos : 1 ≤ r_main := by omega
  have hQ0_pos : 1 ≤ Q0 := by dsimp [D] at hP_hi; omega
  let a0 := r_main / K
  have ha0_le_M : a0 ≤ M := by
    have h1 : K * a0 ≤ r_main := Nat.mul_div_le r_main K
    exact Nat.le_of_mul_le_mul_left (by omega : K * a0 ≤ K * M) (by omega)
  have hinit_dr : K * (2 * a0) ≤ 2 * r_main + K * B ∧ 2 * r_main ≤ K * (2 * a0) + K * B := by
    have hdiv := Nat.div_add_mod r_main K
    have hmod := Nat.mod_lt r_main (by omega : 0 < K)
    have h2K_le : 2 * K ≤ K * B := by
      have := Nat.mul_le_mul_left K (by omega : 2 ≤ B); rw [Nat.mul_comm 2 K]; exact this
    have e : K * (2 * a0) = 2 * (K * a0) := by ac_rfl
    dsimp only [a0] at e ⊢; omega
  let dpEnd := dpRev_s27 K M r_main B a0 (K - 3)
  let tailSeqs : List (List Nat) := dpEnd.map (fun xs => xs.reverse ++ [r_main - (2 * a0 + xs.sum)])
  have hdp_nd : dpEnd.Nodup := dpRev_nodup_s27 K M r_main B a0 (K - 3)
  have hdp_inv := dpRev_invariants_s27 K M r_main B a0 hinit_dr (K - 3)
  have htailSeqs_nd : tailSeqs.Nodup := by
    apply nodup_map_inj_s27 _ dpEnd hdp_nd
    intro xs hxs ys hys heq
    have hxl := (hdp_inv xs hxs).1; have hyl := (hdp_inv ys hys).1
    have htk := congrArg (List.take (K - 3)) heq
    rw [take_append_of_le_s27 xs.reverse _ (by simp [hxl]), take_append_of_le_s27 ys.reverse _ (by simp [hyl]),
      List.take_of_length_le (by simp [hxl]), List.take_of_length_le (by simp [hyl])] at htk
    have hrev := congrArg List.reverse htk
    simpa using hrev
  have hKB_small_r : K * B ≤ r_main := by
    have h1 : 5 * (K * B) ≤ 2 * (K * M) := by
      have h5B : 5 * B ≤ 2 * M := by
        have h1 : 5 * (2 * K + 4) ≤ 2 * (K * K) := by
          have := Nat.mul_le_mul_right K hK30; omega
        omega
      have := Nat.mul_le_mul_left K h5B
      have e1 : K * (5 * B) = 5 * (K * B) := by ac_rfl
      have e2 : K * (2 * M) = 2 * (K * M) := by ac_rfl
      omega
    omega
  have hKB_small_M : K * B + r_main ≤ K * M := by
    have h1 : 10 * (K * B) ≤ 3 * (K * M) := by
      have h10B : 10 * B ≤ 3 * M := by
        have := Nat.mul_le_mul_right K hK30; omega
      have := Nat.mul_le_mul_left K h10B
      have e1 : K * (10 * B) = 10 * (K * B) := by ac_rfl
      have e2 : K * (3 * M) = 3 * (K * M) := by ac_rfl
      omega
    omega
  have hlast_props : ∀ xs ∈ dpEnd,
      let S := 2 * a0 + xs.sum
      let sLast := r_main - S
      S ≤ r_main ∧ sLast ≤ M ∧
      M * r_main ≤ D * sLast + D * B ∧ D * sLast ≤ M * r_main + D * B ∧
      D ^ M ≤ (M + 1) * 2 ^ (B + 1) * binomW_s27 M r_main Q0 sLast := by
    intro xs hxs
    obtain ⟨hxlen, _, hxdr⟩ := hdp_inv xs hxs
    have hlast_dr := hxdr (K - 3) (Nat.le_refl _)
    have hrev_k : xs.reverse.take (K - 3) = xs.reverse := List.take_of_length_le (by simp [hxlen])
    rw [hrev_k, nat_sum_reverse_s27, show K - 3 + 2 = K - 1 by omega] at hlast_dr
    let S := 2 * a0 + xs.sum; let sLast := r_main - S
    have hlast_dr' : K * S ≤ (K - 1) * r_main + K * B ∧ (K - 1) * r_main ≤ K * S + K * B := hlast_dr
    have hK_r : (K - 1) * r_main + r_main = K * r_main := by
      conv => rhs; rw [show K = (K - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
    have hS_le : S ≤ r_main := Nat.le_of_mul_le_mul_left (by omega : K * S ≤ K * r_main) (by omega)
    have hK_sLast : K * sLast + K * S = K * r_main := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hS_le]
    have hsLast_dr : r_main ≤ K * sLast + K * B ∧ K * sLast ≤ r_main + K * B := ⟨by omega, by omega⟩
    have hsLast_M : sLast ≤ M := Nat.le_of_mul_le_mul_left (by omega : K * sLast ≤ K * M) (by omega)
    have hDs_lo : M * r_main ≤ D * sLast + D * B := by
      have e1 : D * sLast = M * (K * sLast) := by rw [hDKM]; ac_rfl
      have e2 : D * B = M * (K * B) := by rw [hDKM]; ac_rfl
      rw [e1, e2, ← Nat.mul_add M (K * sLast) (K * B)]; exact Nat.mul_le_mul_left M hsLast_dr.1
    have hDs_hi : D * sLast ≤ M * r_main + D * B := by
      have e1 : D * sLast = M * (K * sLast) := by rw [hDKM]; ac_rfl
      have e2 : D * B = M * (K * B) := by rw [hDKM]; ac_rfl
      rw [e1, e2, ← Nat.mul_add M r_main (K * B)]; exact Nat.mul_le_mul_left M hsLast_dr.2
    exact ⟨hS_le, hsLast_M, hDs_lo, hDs_hi,
      binomW_corridor_point_lb_s27 M r_main Q0 sLast hM900 hD_pos hP_lo hP_hi hsLast_M hDs_lo hDs_hi⟩
  have htailSeqs_props : ∀ ts ∈ tailSeqs,
      ts.length = K - 2 ∧ (∀ s ∈ ts, s ≤ M) ∧ 2 * a0 + ts.sum = r_main ∧
      (∀ k ≤ K - 2,
        K * (2 * a0 + (ts.take k).sum) ≤ (k + 2) * r_main + K * B ∧
        (k + 2) * r_main ≤ K * (2 * a0 + (ts.take k).sum) + K * B) := by
    intro ts hts
    rcases List.mem_map.mp hts with ⟨xs, hxs, rfl⟩
    obtain ⟨hxlen, hxM, hxdr⟩ := hdp_inv xs hxs
    obtain ⟨hS_le, hsLast_M, _, _, _⟩ := hlast_props xs hxs
    refine ⟨by simp [hxlen]; omega, ?_, ?_, ?_⟩
    · intro s hs
      rcases List.mem_append.mp hs with h1 | h2
      · exact hxM s (List.mem_reverse.mp h1)
      · simp only [List.mem_singleton] at h2; subst h2; exact hsLast_M
    · rw [nat_sum_append_s27, nat_sum_reverse_s27]; simp; omega
    · intro k hk
      by_cases hk3 : k ≤ K - 3
      · rw [take_append_of_le_s27 xs.reverse _ (by simp [hxlen]; exact hk3)]
        exact hxdr k hk3
      · have hkeq : k = K - 2 := by omega
        subst hkeq
        have htk : (xs.reverse ++ [r_main - (2 * a0 + xs.sum)]).take (K - 2) =
            xs.reverse ++ [r_main - (2 * a0 + xs.sum)] :=
          List.take_of_length_le (by simp [hxlen]; omega)
        rw [htk, nat_sum_append_s27, nat_sum_reverse_s27, show K - 2 + 2 = K by omega]
        simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
        have hsum_eq : 2 * a0 + (xs.sum + (r_main - (2 * a0 + xs.sum))) = r_main := by omega
        rw [hsum_eq]; omega
  let wProd : List Nat → Nat := fun xs => natProd_s27 (xs.map (binomW_s27 M r_main Q0))
  have htail_mass : (D ^ M) ^ (K - 2) ≤ 24 ^ (K - 3) * ((M + 1) * 2 ^ (B + 1)) * (tailSeqs.map wProd).sum := by
    have hdp_m := dpRev_mass_lb_s27 K M r_main Q0 a0 (by omega) hM900 hDKM hP_lo hP_hi (K - 3)
    have hstep : D ^ M * (dpEnd.map wProd).sum ≤ ((M + 1) * 2 ^ (B + 1)) * (tailSeqs.map wProd).sum := by
      dsimp [tailSeqs]
      rw [List.map_map, ← list_sum_map_mul_left_nat_s27, ← list_sum_map_mul_left_nat_s27]
      apply list_sum_map_le_nat_s27; intro xs hxs
      have hlp := (hlast_props xs hxs).2.2.2.2
      have hw_eq : (wProd ∘ (fun xs => xs.reverse ++ [r_main - (2 * a0 + xs.sum)])) xs =
          wProd xs * binomW_s27 M r_main Q0 (r_main - (2 * a0 + xs.sum)) := by
        simp only [Function.comp_def, wProd, List.map_append, natProd_append_s27, List.map_reverse,
          natProd_reverse_s27, List.map_cons, List.map_nil, natProd_s27, Nat.mul_one]
      rw [hw_eq]
      calc D ^ M * wProd xs ≤ ((M + 1) * 2 ^ (B + 1) * binomW_s27 M r_main Q0 (r_main - (2 * a0 + xs.sum))) * wProd xs :=
            Nat.mul_le_mul_right _ hlp
        _ = (M + 1) * 2 ^ (B + 1) * (wProd xs * binomW_s27 M r_main Q0 (r_main - (2 * a0 + xs.sum))) := by ac_rfl
    calc (D ^ M) ^ (K - 2) = D ^ M * (D ^ M) ^ (K - 3) := by
          conv => lhs; rw [show K - 2 = (K - 3) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      _ ≤ D ^ M * (24 ^ (K - 3) * (dpEnd.map wProd).sum) := Nat.mul_le_mul_left _ hdp_m
      _ = 24 ^ (K - 3) * (D ^ M * (dpEnd.map wProd).sum) := by ac_rfl
      _ ≤ 24 ^ (K - 3) * (((M + 1) * 2 ^ (B + 1)) * (tailSeqs.map wProd).sum) := Nat.mul_le_mul_left _ hstep
      _ = 24 ^ (K - 3) * ((M + 1) * 2 ^ (B + 1)) * (tailSeqs.map wProd).sum := by ac_rfl
  let S_bin : Nat := (tailSeqs.map (fun ts => binCoeff M a0 * binCoeff M a0 * natProd_s27 (ts.map (binCoeff M)))).sum
  have hS_bin_lb : binCoeff (K * M) r_main ≤ 4 * (M + 1) ^ 3 * 24 ^ (K - 3) * 2 ^ (B + 1) * S_bin := by
    have ha0_lb := binomW_a0_lb_s27 K M r_main Q0 (by omega) hM900 hDKM hP_lo hP_hi
    have hpow_split : D ^ (K * M) = (D ^ M) * (D ^ M) * (D ^ M) ^ (K - 2) := by
      conv => lhs; rw [Nat.mul_comm K M, Nat.pow_mul, show K = (K - 2) + 1 + 1 by omega, Nat.pow_succ, Nat.pow_succ]
      ac_rfl
    have hDKM_le : D ^ (K * M) ≤
        4 * (M + 1) ^ 3 * 24 ^ (K - 3) * 2 ^ (B + 1) *
          (binomW_s27 M r_main Q0 a0 * binomW_s27 M r_main Q0 a0 * (tailSeqs.map wProd).sum) := by
      rw [hpow_split]
      calc D ^ M * D ^ M * (D ^ M) ^ (K - 2)
          ≤ (2 * (M + 1) * binomW_s27 M r_main Q0 a0) * (2 * (M + 1) * binomW_s27 M r_main Q0 a0) *
              (24 ^ (K - 3) * ((M + 1) * 2 ^ (B + 1)) * (tailSeqs.map wProd).sum) :=
            Nat.mul_le_mul (Nat.mul_le_mul ha0_lb ha0_lb) htail_mass
        _ = 4 * (M + 1) ^ 3 * 24 ^ (K - 3) * 2 ^ (B + 1) *
              (binomW_s27 M r_main Q0 a0 * binomW_s27 M r_main Q0 a0 * (tailSeqs.map wProd).sum) := by
            rw [Nat.pow_succ (M + 1) 2, Nat.pow_two (M + 1), show (4 : Nat) = 2 * 2 by rfl]; ac_rfl
    have hfactor_sum : binomW_s27 M r_main Q0 a0 * binomW_s27 M r_main Q0 a0 * (tailSeqs.map wProd).sum =
        S_bin * (r_main ^ r_main * Q0 ^ (K * M - r_main)) := by
      dsimp [S_bin]
      rw [← list_sum_map_mul_left_nat_s27, Nat.mul_comm _ (r_main ^ r_main * Q0 ^ (K * M - r_main)),
        ← list_sum_map_mul_left_nat_s27]
      congr 1; apply List.map_congr_left; intro ts hts
      obtain ⟨htlen, htM, htsum, _⟩ := htailSeqs_props ts hts
      dsimp only [wProd]
      rw [natProd_binomW_eq_s27 M r_main Q0 ts htM, htlen]
      unfold binomW_s27
      have htsum_le : ts.sum ≤ (K - 2) * M := by
        have := list_sum_le_length_mul_s27 ts M htM; rwa [htlen] at this
      have hQ_exp : (M - a0) + (M - a0) + ((K - 2) * M - ts.sum) = K * M - r_main := by
        have hKM_sp : (K - 2) * M + M + M = K * M := by
          rw [show K * M = ((K - 2) + 1 + 1) * M by congr 1; omega, Nat.add_mul, Nat.add_mul, Nat.one_mul]
        omega
      calc binCoeff M a0 * r_main ^ a0 * Q0 ^ (M - a0) * (binCoeff M a0 * r_main ^ a0 * Q0 ^ (M - a0)) *
            (natProd_s27 (ts.map (binCoeff M)) * r_main ^ ts.sum * Q0 ^ ((K - 2) * M - ts.sum))
          = (r_main ^ a0 * r_main ^ a0 * r_main ^ ts.sum) * (Q0 ^ (M - a0) * Q0 ^ (M - a0) * Q0 ^ ((K - 2) * M - ts.sum)) *
            (binCoeff M a0 * binCoeff M a0 * natProd_s27 (ts.map (binCoeff M))) := by ac_rfl
        _ = (r_main ^ r_main * Q0 ^ (K * M - r_main)) *
            (binCoeff M a0 * binCoeff M a0 * natProd_s27 (ts.map (binCoeff M))) := by
            rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add,
              show a0 + a0 + ts.sum = r_main by omega, hQ_exp]
    have hterm_le := binom_term_le_pow_s27 (K * M) r_main Q0 r_main hrm_KM
    rw [hfactor_sum] at hDKM_le
    have hcomb : binCoeff (K * M) r_main * (r_main ^ r_main * Q0 ^ (K * M - r_main)) ≤
        (4 * (M + 1) ^ 3 * 24 ^ (K - 3) * 2 ^ (B + 1) * S_bin) * (r_main ^ r_main * Q0 ^ (K * M - r_main)) := by
      calc binCoeff (K * M) r_main * (r_main ^ r_main * Q0 ^ (K * M - r_main))
          = binCoeff (K * M) r_main * r_main ^ r_main * Q0 ^ (K * M - r_main) := by ac_rfl
        _ ≤ D ^ (K * M) := hterm_le
        _ ≤ _ := by rw [Nat.mul_assoc]; exact hDKM_le
    have hcomb' : (r_main ^ r_main * Q0 ^ (K * M - r_main)) * binCoeff (K * M) r_main ≤
        (r_main ^ r_main * Q0 ^ (K * M - r_main)) * (4 * (M + 1) ^ 3 * 24 ^ (K - 3) * 2 ^ (B + 1) * S_bin) := by
      rwa [Nat.mul_comm _ (binCoeff (K * M) r_main), Nat.mul_comm _ (4 * (M + 1) ^ 3 * 24 ^ (K - 3) * 2 ^ (B + 1) * S_bin)]
    exact Nat.le_of_mul_le_mul_left hcomb' (Nat.mul_pos (Nat.pow_pos hP_pos) (Nat.pow_pos hQ0_pos))
  let Corr : Nat → List (List Bool) := fun s => (fixedWeightWords M s).filter (isCorridorWordBool M s)
  have hCorr_ge : ∀ s ≤ M, binCoeff M s ≤ 2 * (Corr s).length :=
    fun s hs => corridor_words_card_ge_half M s (by omega) hs
  let sharedPairs : List (List Bool) :=
    (Corr a0).flatMap fun u0 => ((Corr a0).filter (fun u1 => decide (u0.take L = u1.take L))).map (fun u1 => u0 ++ u1)
  have hshared_len : ∀ p ∈ sharedPairs, p.length = 2 * M := by
    intro p hp; rcases List.mem_flatMap.mp hp with ⟨u0, hu0, hp'⟩; rcases List.mem_map.mp hp' with ⟨u1, hu1, rfl⟩
    have h0 := ((fixedWeightWords_mem_iff_s27 _ _ _).mp (List.mem_filter.mp hu0).1).1
    have h1 := ((fixedWeightWords_mem_iff_s27 _ _ _).mp (List.mem_filter.mp (List.mem_filter.mp hu1).1).1).1
    simp [List.length_append, h0, h1]; omega
  have hshared_nd : sharedPairs.Nodup := nodup_flatMap_s27 (Corr a0) _ ((fixedWeightWords_nodup_s27 _ _).filter _)
    (fun u0 _ => nodup_map_inj_s27 (u0 ++ ·) _ (((fixedWeightWords_nodup_s27 _ _).filter _).filter _)
      (fun _ _ _ _ h => List.append_cancel_left h))
    (fun u0 hu0 v0 hv0 hne _ hx hy => by
      rcases List.mem_map.mp hx with ⟨u1, _, rfl⟩; rcases List.mem_map.mp hy with ⟨v1, _, heq⟩
      have hu0l := ((fixedWeightWords_mem_iff_s27 _ _ _).mp (List.mem_filter.mp hu0).1).1
      have hv0l := ((fixedWeightWords_mem_iff_s27 _ _ _).mp (List.mem_filter.mp hv0).1).1
      have htake := congrArg (List.take M) heq
      rw [take_append_of_le_s27 v0 v1 (by omega), take_append_of_le_s27 u0 u1 (by omega),
        List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at htake
      exact hne htake.symm)
  have hshared_cs : (Corr a0).length * (Corr a0).length ≤ 2 ^ L * sharedPairs.length := by
    let cnt : List Bool → Nat := fun p => ((Corr a0).filter (fun u => decide (u.take L = p))).length
    have hallL : ∀ u ∈ Corr a0, u.take L ∈ allBoolLists L := fun u hu =>
      (allBoolLists_mem_iff_s27 L _).mpr (by simp [((fixedWeightWords_mem_iff_s27 _ _ _).mp (List.mem_filter.mp hu).1).1]; omega)
    have hsum_cnt : ((allBoolLists L).map cnt).sum = (Corr a0).length := by
      have h1 := sum_group_by_take_s27 L (fun _ => 1) (Corr a0) hallL
      rw [list_sum_map_const_nat_s27, Nat.mul_one] at h1
      rw [h1]; exact congrArg List.sum (List.map_congr_left fun p _ => by simp [cnt])
    have hsum_sq : sharedPairs.length = ((allBoolLists L).map (fun p => cnt p * cnt p)).sum := by
      rw [length_flatMap_s27,
        show ((Corr a0).map (fun u0 => (((Corr a0).filter (fun u1 => decide (u0.take L = u1.take L))).map (u0 ++ ·)).length)).sum =
          ((Corr a0).map (fun u0 => cnt (u0.take L))).sum from
          congrArg List.sum (List.map_congr_left fun u0 _ => by
            rw [List.length_map]; dsimp [cnt]; congr 1; exact List.filter_congr (fun _ _ => by simp [eq_comm]))]
      exact sum_group_by_take_s27 L cnt (Corr a0) hallL
    have hcs := cauchy_schwarz_nat_s27 (allBoolLists L) cnt
    rwa [hsum_cnt, allBoolLists_length_s27, ← hsum_sq] at hcs
  let tailWords : List Nat → List (List Bool) := fun ts => cartesianConcat_s27 (ts.map Corr)
  let allTailWords : List (List Bool) := tailSeqs.flatMap tailWords
  have hallTail_nd : allTailWords.Nodup := by
    apply nodup_flatMap_s27 tailSeqs tailWords htailSeqs_nd
    · intro ts _
      exact cartesianConcat_nodup_s27 (ts.map Corr) M
        (fun C' hC' => by rcases List.mem_map.mp hC' with ⟨s, _, rfl⟩; exact (fixedWeightWords_nodup_s27 M s).filter _)
        (fun C' hC' u hu => by rcases List.mem_map.mp hC' with ⟨s, _, rfl⟩; exact ((fixedWeightWords_mem_iff_s27 M s u).mp (List.mem_filter.mp hu).1).1)
    · intro ts1 hts1 ts2 hts2 hne w hw1 hw2
      have hex1 := cartesianConcat_mem_extract_s27 (ts1.map Corr) M w hw1
        (fun C' hC' u hu => by rcases List.mem_map.mp hC' with ⟨s, _, rfl⟩; exact ((fixedWeightWords_mem_iff_s27 M s u).mp (List.mem_filter.mp hu).1).1)
      have hex2 := cartesianConcat_mem_extract_s27 (ts2.map Corr) M w hw2
        (fun C' hC' u hu => by rcases List.mem_map.mp hC' with ⟨s, _, rfl⟩; exact ((fixedWeightWords_mem_iff_s27 M s u).mp (List.mem_filter.mp hu).1).1)
      apply hne
      apply List.ext_getElem
      · rw [(htailSeqs_props ts1 hts1).1, (htailSeqs_props ts2 hts2).1]
      · intro i hi1 hi2
        have h1 := hex1.2 i (by simp [hi1]); simp only [List.getElem_map] at h1
        have h2 := hex2.2 i (by simp [hi2]); simp only [List.getElem_map] at h2
        have ho1 := ((fixedWeightWords_mem_iff_s27 M _ _).mp (List.mem_filter.mp h1).1).2
        have ho2 := ((fixedWeightWords_mem_iff_s27 M _ _).mp (List.mem_filter.mp h2).1).2
        omega
  have hallTail_len : allTailWords.length = (tailSeqs.map (fun ts => (tailWords ts).length)).sum :=
    length_flatMap_s27 tailSeqs tailWords
  have hS_bin_to_words : S_bin ≤ 2 ^ K * 2 ^ L * (sharedPairs.length * allTailWords.length) := by
    have hprod_ts : ∀ ts : List Nat, (∀ s ∈ ts, s ≤ M) →
        natProd_s27 (ts.map (binCoeff M)) ≤ 2 ^ ts.length * (tailWords ts).length := by
      intro ts
      induction ts with
      | nil => intro _; simp [tailWords, cartesianConcat_s27, natProd_s27]
      | cons s rest ih =>
        intro hall
        have h1 := hCorr_ge s (hall s (by simp))
        have h2 := ih (fun x hx => hall x (by simp [hx]))
        have hlen : (tailWords (s :: rest)).length = (Corr s).length * (tailWords rest).length := by
          dsimp [tailWords]; rw [cartesianConcat_length_s27, cartesianConcat_length_s27]; simp [natProd_s27]
        rw [hlen, List.map_cons, natProd_s27, List.length_cons, Nat.pow_succ]
        calc binCoeff M s * natProd_s27 (rest.map (binCoeff M))
            ≤ (2 * (Corr s).length) * (2 ^ rest.length * (tailWords rest).length) := Nat.mul_le_mul h1 h2
          _ = 2 ^ rest.length * 2 * ((Corr s).length * (tailWords rest).length) := by ac_rfl
    have hK_sp : 2 ^ K = 2 * 2 * 2 ^ (K - 2) := by
      conv => lhs; rw [show K = (K - 2) + 1 + 1 by omega, Nat.pow_succ, Nat.pow_succ]
      ac_rfl
    rw [hallTail_len, ← Nat.mul_assoc, ← list_sum_map_mul_left_nat_s27]
    dsimp [S_bin]
    apply list_sum_map_le_nat_s27; intro ts hts
    obtain ⟨htlen, htM, _, _⟩ := htailSeqs_props ts hts
    have ha0_c := hCorr_ge a0 ha0_le_M
    have hts_c := hprod_ts ts htM; rw [htlen] at hts_c
    calc binCoeff M a0 * binCoeff M a0 * natProd_s27 (ts.map (binCoeff M))
        ≤ (2 * (Corr a0).length) * (2 * (Corr a0).length) * (2 ^ (K - 2) * (tailWords ts).length) :=
          Nat.mul_le_mul (Nat.mul_le_mul ha0_c ha0_c) hts_c
      _ = 2 ^ K * ((Corr a0).length * (Corr a0).length * (tailWords ts).length) := by rw [hK_sp]; ac_rfl
      _ ≤ 2 ^ K * ((2 ^ L * sharedPairs.length) * (tailWords ts).length) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hshared_cs)
      _ = 2 ^ K * 2 ^ L * sharedPairs.length * (tailWords ts).length := by ac_rfl
  let preMain := sharedPairs.flatMap (fun p => allTailWords.map (p ++ ·))
  let preFamily := preMain.flatMap (fun u => (fixedWeightWords R r_tail).map (u ++ ·))
  have hpreMain_nd : preMain.Nodup := nodup_flatMap_s27 sharedPairs _ hshared_nd
    (fun p _ => nodup_map_inj_s27 (p ++ ·) _ hallTail_nd (fun _ _ _ _ h => List.append_cancel_left h))
    (fun p hp q hq hne _ hx hy => by
      rcases List.mem_map.mp hx with ⟨r1, _, rfl⟩; rcases List.mem_map.mp hy with ⟨r2, _, heq⟩
      have hpl := hshared_len p hp; have hql := hshared_len q hq
      have htake := congrArg (List.take (2 * M)) heq
      rw [take_append_of_le_s27 q r2 (by omega), take_append_of_le_s27 p r1 (by omega),
        List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at htake
      exact hne htake.symm)
  have hpreMain_len_mem : ∀ u ∈ preMain, u.length = K * M := by
    intro u hu; rcases List.mem_flatMap.mp hu with ⟨p, hp, hu'⟩; rcases List.mem_map.mp hu' with ⟨w, hw, rfl⟩
    rcases List.mem_flatMap.mp hw with ⟨ts, hts, hw'⟩
    have hwl := (cartesianConcat_mem_extract_s27 (ts.map Corr) M w hw'
      (fun C' hC' v hv => by rcases List.mem_map.mp hC' with ⟨s, _, rfl⟩; exact ((fixedWeightWords_mem_iff_s27 M s v).mp (List.mem_filter.mp hv).1).1)).1
    simp only [List.length_map, (htailSeqs_props ts hts).1] at hwl
    rw [List.length_append, hshared_len p hp, hwl, ← Nat.add_mul, show 2 + (K - 2) = K by omega]
  have hpreFamily_nd : preFamily.Nodup := nodup_flatMap_s27 preMain _ hpreMain_nd
    (fun u _ => nodup_map_inj_s27 (u ++ ·) _ (fixedWeightWords_nodup_s27 R r_tail) (fun _ _ _ _ h => List.append_cancel_left h))
    (fun u hu v hv hne _ hx hy => by
      rcases List.mem_map.mp hx with ⟨t1, _, rfl⟩; rcases List.mem_map.mp hy with ⟨t2, _, heq⟩
      have hul := hpreMain_len_mem u hu; have hvl := hpreMain_len_mem v hv
      have htake := congrArg (List.take (K * M)) heq
      rw [take_append_of_le_s27 v t2 (by omega), take_append_of_le_s27 u t1 (by omega),
        List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at htake
      exact hne htake.symm)
  have hpreFamily_len : preFamily.length = sharedPairs.length * allTailWords.length * binCoeff R r_tail := by
    have hpm : preMain.length = sharedPairs.length * allTailWords.length := by
      rw [length_flatMap_s27,
        List.map_congr_left (fun _ _ => by simp : ∀ p ∈ sharedPairs, (allTailWords.map (p ++ ·)).length = allTailWords.length),
        list_sum_map_const_nat_s27]
    rw [length_flatMap_s27,
      List.map_congr_left (fun _ _ => by simp [fixedWeightWords_length] : ∀ u ∈ preMain, ((fixedWeightWords R r_tail).map (u ++ ·)).length = binCoeff R r_tail),
      list_sum_map_const_nat_s27, hpm]
  let LossFactor : Nat := (R + 1) * (4 * (M + 1) ^ 3 * 24 ^ (K - 3) * 2 ^ (B + 1) * (2 ^ K * 2 ^ L))
  have hpre_lb : binCoeff N r ≤ preFamily.length * LossFactor := by
    calc binCoeff N r ≤ (R + 1) * (binCoeff (K * M) r_main * binCoeff R r_tail) := hvand_tail
      _ ≤ (R + 1) * ((4 * (M + 1) ^ 3 * 24 ^ (K - 3) * 2 ^ (B + 1) * S_bin) * binCoeff R r_tail) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hS_bin_lb)
      _ ≤ (R + 1) * ((4 * (M + 1) ^ 3 * 24 ^ (K - 3) * 2 ^ (B + 1) * (2 ^ K * 2 ^ L * (sharedPairs.length * allTailWords.length))) * binCoeff R r_tail) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hS_bin_to_words))
      _ = preFamily.length * LossFactor := by rw [hpreFamily_len]; dsimp [LossFactor]; ac_rfl
  have hpre_in_FC : ∀ W ∈ preFamily, isPrimitiveWordBool W = true → W ∈ (allBoolLists N).filter (inFamilyCSharpBool N r) := by
    intro W hW hprimB
    rcases List.mem_flatMap.mp hW with ⟨u, hu, hW'⟩; rcases List.mem_map.mp hW' with ⟨tailW, htailW, rfl⟩
    rcases List.mem_flatMap.mp hu with ⟨p, hp, hu'⟩; rcases List.mem_map.mp hu' with ⟨wrest, hwrest, rfl⟩
    rcases List.mem_flatMap.mp hp with ⟨u0, hu0, hp'⟩; rcases List.mem_map.mp hp' with ⟨u1, hu1, rfl⟩
    rcases List.mem_flatMap.mp hwrest with ⟨ts, hts, hwrest'⟩
    have hu0p := (fixedWeightWords_mem_iff_s27 M a0 u0).mp (List.mem_filter.mp hu0).1
    have hu1_f := List.mem_filter.mp hu1
    have hu1p := (fixedWeightWords_mem_iff_s27 M a0 u1).mp (List.mem_filter.mp hu1_f.1).1
    have htakeL : u0.take L = u1.take L := decide_eq_true_eq.mp hu1_f.2
    have htail_p := (fixedWeightWords_mem_iff_s27 R r_tail tailW).mp htailW
    obtain ⟨htlen, _, htsum, htdr⟩ := htailSeqs_props ts hts
    obtain ⟨hwrest_len, hwrest_blk⟩ := cartesianConcat_mem_extract_s27 (ts.map Corr) M wrest hwrest'
      (fun C' hC' v hv => by rcases List.mem_map.mp hC' with ⟨s, _, rfl⟩; exact ((fixedWeightWords_mem_iff_s27 M s v).mp (List.mem_filter.mp hv).1).1)
    simp only [List.length_map, htlen] at hwrest_len hwrest_blk
    have hmain_len : (u0 ++ u1 ++ wrest).length = K * M := by
      simp only [List.length_append, hu0p.1, hu1p.1, hwrest_len]
      rw [show M + M + (K - 2) * M = (1 + 1 + (K - 2)) * M by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul],
        show 1 + 1 + (K - 2) = K by omega]
    let Wfull := u0 ++ u1 ++ wrest ++ tailW
    have hfull_len : Wfull.length = N := by dsimp [Wfull]; rw [List.length_append, hmain_len, htail_p.1, hN_eq]
    have hdropKM : Wfull.drop (K * M) = tailW := by
      dsimp [Wfull]; rw [drop_append_of_ge_s27 _ _ (by omega), hmain_len, Nat.sub_self, List.drop_zero]
    have hblk_extract : ∀ j (hj : j < K),
        let b := (Wfull.drop (j * M)).take M
        let wj := if j < 2 then a0 else ts.getD (j - 2) 0
        b ∈ Corr wj := by
      intro j hj
      have hjm : j * M + M ≤ K * M := by have := Nat.mul_le_mul_right M (by omega : j + 1 ≤ K); rwa [Nat.succ_mul] at this
      dsimp only [Wfull]
      rw [drop_append_of_le_s27 _ _ (by omega), take_append_of_le_s27 _ _ (by rw [List.length_drop, hmain_len]; omega)]
      cases j with
      | zero =>
        simp only [Nat.zero_mul, List.drop_zero, show 0 < 2 by decide, ↓reduceIte]
        rw [List.append_assoc, take_append_of_le_s27 u0 _ (by omega), List.take_of_length_le (by omega)]; exact hu0
      | succ j' =>
        cases j' with
        | zero =>
          simp only [Nat.zero_add, Nat.one_mul, show 1 < 2 by decide, ↓reduceIte]
          rw [List.append_assoc, drop_append_of_ge_s27 u0 _ (by omega), hu0p.1, Nat.sub_self, List.drop_zero,
            take_append_of_le_s27 u1 _ (by omega), List.take_of_length_le (by omega)]; exact hu1_f.1
        | succ j'' =>
          have hnot2 : ¬ (j'' + 1 + 1 < 2) := by omega
          simp only [hnot2, ↓reduceIte]
          rw [show j'' + 1 + 1 - 2 = j'' by omega]
          have hlen01 : (u0 ++ u1).length = 2 * M := by simp [hu0p.1, hu1p.1]; omega
          have hmul2 : (j'' + 1 + 1) * M = j'' * M + 2 * M := by
            rw [show j'' + 1 + 1 = j'' + 2 by omega, Nat.add_mul]
          rw [drop_append_of_ge_s27 (u0 ++ u1) wrest (by rw [hlen01, hmul2]; omega), hlen01, hmul2, Nat.add_sub_cancel]
          have hmem := hwrest_blk j'' (by omega)
          simp only [List.getElem_map] at hmem
          rwa [getD_eq_getElem_s27 ts j'' 0 (by omega)]
    have hones_prefix : ∀ k ≤ K - 2, ones (Wfull.take ((k + 2) * M)) = 2 * a0 + (ts.take k).sum := by
      intro k
      induction k with
      | zero =>
        intro _
        have htk2 : Wfull.take (2 * M) = u0 ++ u1 := by
          dsimp [Wfull]
          rw [List.append_assoc, take_append_of_le_s27 (u0 ++ u1) _ (by simp [hu0p.1, hu1p.1]; omega),
            List.take_of_length_le (by simp [hu0p.1, hu1p.1]; omega)]
        rw [Nat.zero_add, htk2, ones_append_s27, hu0p.2, hu1p.2]; simp; omega
      | succ k ih =>
        intro hk
        have hlen_le : (k + 2 + 1) * M ≤ Wfull.length := by
          have := Nat.mul_le_mul_right M (by omega : k + 2 + 1 ≤ K); omega
        rw [show k + 1 + 2 = (k + 2) + 1 by omega, ones_take_succ_block_s27 Wfull M (k + 2) hlen_le,
          ih (by omega)]
        have hbk := hblk_extract (k + 2) (by omega)
        simp only [show ¬ (k + 2 < 2) by omega, ↓reduceIte, show k + 2 - 2 = k by omega] at hbk
        have hbk_o := ((fixedWeightWords_mem_iff_s27 M _ _).mp (List.mem_filter.mp hbk).1).2
        rw [hbk_o, getD_eq_getElem_s27 ts k 0 (by omega), list_sum_take_succ_s27 ts k (by omega)]; omega
    have hmain_ones : ones (Wfull.take (K * M)) = r_main := by
      have h := hones_prefix (K - 2) (Nat.le_refl _)
      rw [show K - 2 + 2 = K by omega, List.take_of_length_le (by omega : ts.length ≤ K - 2)] at h
      omega
    have hfull_ones : ones Wfull = r := by
      have h := ones_take_add_drop_s27 Wfull (K * M)
      rw [hmain_ones, hdropKM, htail_p.2] at h; dsimp [r_main] at h; omega
    refine List.mem_filter.mpr ⟨(allBoolLists_mem_iff_s27 N _).mpr hfull_len,
      (inFamilyCSharpBool_iff N r Wfull).mpr ⟨hfull_len, hfull_ones, (isPrimitiveWordBool_iff _).mp hprimB, ?_, ?_, ?_⟩⟩
    · intro j hj
      have hbk := hblk_extract j hj
      have hbk_o := ((fixedWeightWords_mem_iff_s27 M _ _).mp (List.mem_filter.mp hbk).1).2
      have hbk_c := (isCorridorWordBool_eq_true_iff M _ _).mp (List.mem_filter.mp hbk).2
      dsimp only
      change IsCorridorWord M (ones ((Wfull.drop (j * M)).take M)) ((Wfull.drop (j * M)).take M)
      rw [hbk_o]; exact hbk_c
    · intro j hj
      change K * ones (Wfull.take (j * M)) ≤ j * (r - ones (Wfull.drop (K * M))) + K * (B + 2) ∧
        j * (r - ones (Wfull.drop (K * M))) ≤ K * ones (Wfull.take (j * M)) + K * (B + 2)
      rw [hdropKM, htail_p.2]
      have hKB2 : K * B ≤ K * (B + 2) := Nat.mul_le_mul_left K (by omega)
      cases j with
      | zero => simp [ones]
      | succ j' =>
        cases j' with
        | zero =>
          have htk1 : Wfull.take M = u0 := by
            dsimp [Wfull]
            rw [List.append_assoc, List.append_assoc, take_append_of_le_s27 u0 _ (by omega),
              List.take_of_length_le (by omega)]
          simp only [Nat.zero_add, Nat.one_mul]
          rw [htk1, hu0p.2]
          have hdiv := Nat.div_add_mod r_main K; have hmod := Nat.mod_lt r_main (by omega : 0 < K)
          have hK_le : K ≤ K * (B + 2) := by
            have := Nat.mul_le_mul_left K (by omega : 1 ≤ B + 2); rwa [Nat.mul_one] at this
          have hKa0_eq : K * a0 + r_main % K = r_main := hdiv
          change K * a0 ≤ r_main + K * (B + 2) ∧ r_main ≤ K * a0 + K * (B + 2)
          omega
        | succ j'' =>
          have h := htdr j'' (by omega)
          rw [show j'' + 1 + 1 = j'' + 2 by omega, hones_prefix j'' (by omega)]
          change K * (2 * a0 + (ts.take j'').sum) ≤ (j'' + 2) * r_main + K * (B + 2) ∧
            (j'' + 2) * r_main ≤ K * (2 * a0 + (ts.take j'').sum) + K * (B + 2)
          omega
    · change Wfull.take L = (Wfull.drop M).take L
      dsimp [Wfull]
      rw [List.append_assoc, List.append_assoc, take_append_of_le_s27 u0 _ (by omega),
        drop_append_of_ge_s27 u0 _ (by omega), hu0p.1, Nat.sub_self, List.drop_zero,
        take_append_of_le_s27 u1 _ (by omega), htakeL]
  let FC := (allBoolLists N).filter (inFamilyCSharpBool N r)
  let nonPrim := (allBoolLists N).filter (fun W => !isPrimitiveWordBool W)
  have hsub_len := nodup_length_le_of_subset_s27 preFamily (FC ++ nonPrim) hpreFamily_nd (fun W hW => by
    by_cases hp : isPrimitiveWordBool W = true
    · exact List.mem_append_left _ (hpre_in_FC W hW hp)
    · apply List.mem_append_right _
      rcases List.mem_flatMap.mp hW with ⟨u, hu, hW'⟩; rcases List.mem_map.mp hW' with ⟨tW, htW, rfl⟩
      have hWlen : (u ++ tW).length = N := by
        rw [List.length_append, hpreMain_len_mem u hu, ((fixedWeightWords_mem_iff_s27 _ _ _).mp htW).1, hN_eq]
      exact List.mem_filter.mpr ⟨(allBoolLists_mem_iff_s27 N _).mpr hWlen, by cases hb : isPrimitiveWordBool (u ++ tW) <;> simp_all⟩)
  rw [List.length_append] at hsub_len
  have hloss_le : 2 * LossFactor ≤ 2 ^ (28 * K) := by
    have hM1_le : M + 1 ≤ (K + 2) ^ 2 := by
      have hlt : N < (K + 1) ^ 3 := (natCbrt_spec N).2
      have hcub : (K + 1) ^ 3 ≤ K * ((K + 2) ^ 2 - 1) := by
        have e1 : (K + 1) ^ 3 = K * K * K + 3 * (K * K) + 3 * K + 1 := by
          rw [Nat.pow_succ, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.add_mul,
            Nat.one_mul, Nat.mul_one, Nat.add_mul, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
        have e2 : (K + 2) ^ 2 = K * K + 4 * K + 4 := by
          rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        have e3 : K * ((K + 2) ^ 2 - 1) = K * K * K + 4 * (K * K) + 3 * K := by
          rw [show (K + 2) ^ 2 - 1 = K * K + 4 * K + 3 by omega, Nat.mul_add, Nat.mul_add]
          have a1 : K * (K * K) = K * K * K := by ac_rfl
          have a2 : K * (4 * K) = 4 * (K * K) := by ac_rfl
          have a3 : K * 3 = 3 * K := by ac_rfl
          rw [a1, a2, a3]
        have := Nat.mul_pos (by omega : 0 < K) (by omega : 0 < K); omega
      have hdiv_lt : M < (K + 2) ^ 2 - 1 :=
        Nat.lt_of_mul_lt_mul_left (a := K) (by have := Nat.mul_div_le N K; dsimp [M]; omega)
      omega
    have hpoly_le : (R + 1) * (M + 1) ^ 3 ≤ 2 ^ (2 * K) := by
      have hq4 : ∀ q, 7 ≤ q → 4 * q + 5 ≤ 2 ^ q := by
        intro q hq; induction q with
        | zero => omega
        | succ q ih =>
          by_cases hq7 : q = 6
          · subst hq7; decide
          · have hih := ih (by omega); rw [Nat.pow_succ]; omega
      have hK2_pow : K + 2 ≤ 2 ^ (K / 4) := by
        have := hq4 (K / 4) (by omega); have := Nat.div_add_mod K 4; have := Nat.mod_lt K (by decide : 0 < 4); omega
      have hM3 : (M + 1) ^ 3 ≤ (K + 2) ^ 6 := by
        rw [show (6 : Nat) = 2 * 3 by rfl, Nat.pow_mul]; exact Nat.pow_le_pow_left hM1_le 3
      calc (R + 1) * (M + 1) ^ 3 ≤ (K + 2) * (K + 2) ^ 6 := Nat.mul_le_mul (by omega) hM3
        _ = (K + 2) ^ 7 := by rw [Nat.pow_succ (K + 2) 6, Nat.mul_comm]
        _ ≤ (2 ^ (K / 4)) ^ 7 := Nat.pow_le_pow_left hK2_pow 7
        _ = 2 ^ (K / 4 * 7) := (Nat.pow_mul 2 (K / 4) 7).symm
        _ ≤ 2 ^ (2 * K) := Nat.pow_le_pow_right (by decide) (by omega)
    have h24_le : 24 ^ (K - 3) ≤ 2 ^ (5 * (K - 3)) := by
      rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide : 24 ≤ 2 ^ 5) (K - 3)
    have hB1_le : 2 ^ (B + 1) ≤ 2 ^ (2 * K + 5) := Nat.pow_le_pow_right (by decide) (by omega)
    calc 2 * LossFactor
        = ((R + 1) * (M + 1) ^ 3) * (2 ^ 3 * 24 ^ (K - 3) * 2 ^ (B + 1) * 2 ^ K * 2 ^ L) := by
          dsimp [LossFactor]; rw [show (8 : Nat) = 2 * 4 by rfl]; ac_rfl
      _ ≤ 2 ^ (2 * K) * (2 ^ 3 * 2 ^ (5 * (K - 3)) * 2 ^ (2 * K + 5) * 2 ^ K * 2 ^ (17 * K)) :=
          Nat.mul_le_mul hpoly_le
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ h24_le) hB1_le)))
      _ = 2 ^ (2 * K + 3 + 5 * (K - 3) + (2 * K + 5) + K + 17 * K) := by
          rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      _ ≤ 2 ^ (28 * K) := Nat.pow_le_pow_right (by decide) (by omega)
  have hnonPrim_small : nonPrim.length * (2 * LossFactor) ≤ binCoeff N r := by
    have hnp := periodic_words_card_le_s27 N
    have hcrit := binCoeff_crit_lb_s27 N r h2r hr3_lt_2N
    have hbl_le_K : bitLen N ≤ K := bitLen_le_cbrt_s27 N hK30
    have hbl := (bitLen_spec N).2 (by omega)
    have hE_margin : N / 2 + (2 * N + 1) / 3 + 28 * K + 2 * bitLen N ≤ 19 * (N / 12) := by
      have hK3 : K * (K * K) ≤ N := by
        have hsp := (natCbrt_spec N).1; rw [Nat.pow_succ, Nat.pow_two, Nat.mul_assoc] at hsp; exact hsp
      have h900K : 900 * K ≤ N := by
        have := Nat.mul_le_mul_left K (Nat.mul_le_mul hK30 hK30); rw [Nat.mul_comm K 900] at this; omega
      have := Nat.div_add_mod N 12; have := Nat.mod_lt N (by decide : 0 < 12)
      have h19 : 12 * (19 * (N / 12)) = 19 * (12 * (N / 12)) := by ac_rfl
      omega
    have hmul_big : ((N + 1) * 2 ^ ((2 * N + 1) / 3)) * (nonPrim.length * (2 * LossFactor)) ≤
        ((N + 1) * 2 ^ ((2 * N + 1) / 3)) * binCoeff N r := by
      calc _ ≤ ((N + 1) * 2 ^ ((2 * N + 1) / 3)) * ((N * 2 ^ (N / 2)) * 2 ^ (28 * K)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hnp hloss_le)
        _ ≤ (2 ^ bitLen N * 2 ^ ((2 * N + 1) / 3)) * ((2 ^ bitLen N * 2 ^ (N / 2)) * 2 ^ (28 * K)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
        _ = 2 ^ (N / 2 + (2 * N + 1) / 3 + 28 * K + 2 * bitLen N) := by
            rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
        _ ≤ 2 ^ (19 * (N / 12)) := Nat.pow_le_pow_right (by decide) hE_margin
        _ ≤ 3 ^ (12 * (N / 12)) := pow2_19_le_pow3_12_s27 (N / 12)
        _ ≤ 3 ^ N := Nat.pow_le_pow_right (by decide) (Nat.mul_div_le N 12)
        _ ≤ (N + 1) * 2 ^ ((2 * N + 1) / 3) * binCoeff N r := hcrit
    exact Nat.le_of_mul_le_mul_left hmul_big (Nat.mul_pos (by omega) (Nat.pow_pos (by decide)))
  have hcomb : 2 * binCoeff N r ≤ FC.length * (2 * LossFactor) + binCoeff N r := by
    calc 2 * binCoeff N r ≤ 2 * (preFamily.length * LossFactor) := Nat.mul_le_mul_left 2 hpre_lb
      _ = preFamily.length * (2 * LossFactor) := by ac_rfl
      _ ≤ (FC.length + nonPrim.length) * (2 * LossFactor) := Nat.mul_le_mul_right _ hsub_len
      _ = FC.length * (2 * LossFactor) + nonPrim.length * (2 * LossFactor) := Nat.add_mul _ _ _
      _ ≤ FC.length * (2 * LossFactor) + binCoeff N r := Nat.add_le_add_left hnonPrim_small _
  exact Nat.le_trans (by omega : binCoeff N r ≤ FC.length * (2 * LossFactor)) (Nat.mul_le_mul_left FC.length hloss_le)

private theorem iterT_comm_T_s27 (n x : Nat) : iterT n (T x) = T (iterT n x) := by
  induction n generalizing x with | zero => rfl | succ n ih => simp only [iterT, ih]

private theorem iterT_mul_cycle_s27 (N x0 : Nat) (hcyc : iterT N x0 = x0) : ∀ q, iterT (q * N) x0 = x0 := by
  intro q; induction q with | zero => simp [iterT] | succ q ih => rw [Nat.succ_mul, iterT_add_s27, hcyc, ih]

private theorem iterT_mod_cycle_s27 (N x0 k : Nat) (hcyc : iterT N x0 = x0) : iterT (k % N) x0 = iterT k x0 := by
  have hdiv : k = k % N + (k / N) * N := by have := Nat.div_add_mod k N; rw [Nat.mul_comm] at this; omega
  conv => rhs; rw [hdiv]; rw [iterT_add_s27, iterT_mul_cycle_s27 N x0 hcyc]

private theorem parityWord_getElem_s27 (n y m : Nat) (hm : m < n) :
    (parityWord n y)[m]'(by rw [parityWord_length]; exact hm) = decide (iterT m y % 2 = 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hlt : m < n
    · simp only [parityWord]; rw [List.getElem_append_left (by rw [parityWord_length]; exact hlt)]; exact ih hlt
    · have hmeq : m = n := by omega
      subst hmeq; simp only [parityWord]
      rw [List.getElem_append_right (by rw [parityWord_length]; exact Nat.le_refl m)]; simp [parityWord_length, parity]

private theorem cycle_prim_of_isPrimitiveWord_s27 (N x0 : Nat) (hN : 1 ≤ N)
    (hcyc : iterT N x0 = x0) (hprimW : IsPrimitiveWord (parityWord N x0)) :
    ∀ i j, i < j → j < N → iterT i x0 ≠ iterT j x0 := by
  intro i j hij hjN hEq; let d := j - i
  have hcycd : iterT d x0 = x0 := by
    have h1 := congrArg (iterT (N - i)) hEq.symm
    rwa [← iterT_add_s27, ← iterT_add_s27, show N - i + i = N by omega, hcyc,
      show N - i + j = d + N by omega, iterT_add_s27, hcyc] at h1
  have hrot : rotL d (parityWord N x0) = parityWord N x0 := by
    apply List.ext_getElem
    · simp [rotL_length]
    · intro t ht1 ht2; have htN : t < N := by rw [parityWord_length] at ht2; exact ht2
      rw [rotL_getElem d (parityWord N x0) t ht1]
      simp only [show (d + t) % (parityWord N x0).length = (d + t) % N by rw [parityWord_length]]
      rw [parityWord_getElem_s27 N x0 ((d + t) % N) (Nat.mod_lt _ (by omega)), parityWord_getElem_s27 N x0 t htN]
      rw [iterT_mod_cycle_s27 N x0 (d + t) hcyc, show d + t = t + d by omega, iterT_add_s27, hcycd]
  exact hprimW d (by omega) (by rw [parityWord_length]; omega) hrot

private theorem cde_ineq_tier1_s27 (K r : Nat) (hK : 30 ≤ K) (hr : r < 623217985) :
    4723957906 * r * 3 ^ (8 * K + 16) < 2 ^ (17 * K) := by
  have h1 : 4723957906 * r < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) (by decide : 4723957906 * 623217985 < 2 ^ 63)
  have hpow17 : (4723957906 * r * 3 ^ (8 * K + 16)) ^ 17 < (2 ^ (17 * K)) ^ 17 := by
    have h3p : (3 ^ (8 * K + 16)) ^ 17 ≤ (2 ^ (17 * K - 63)) ^ 17 := by
      calc (3 ^ (8 * K + 16)) ^ 17 = 3 ^ (17 * (8 * K + 16)) := by rw [← Nat.pow_mul, Nat.mul_comm]
        _ ≤ 2 ^ (27 * (8 * K + 16)) := pow3_17_mul_le_pow2_27_s27 (8 * K + 16)
        _ ≤ 2 ^ ((17 * K - 63) * 17) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        _ = (2 ^ (17 * K - 63)) ^ 17 := Nat.pow_mul 2 (17 * K - 63) 17
    calc _ = (4723957906 * r) ^ 17 * (3 ^ (8 * K + 16)) ^ 17 := Nat.mul_pow _ _ 17
      _ < (2 ^ 63) ^ 17 * (2 ^ (17 * K - 63)) ^ 17 :=
          Nat.mul_lt_mul_of_lt_of_le' (nat_pow_lt_pow_left_s27 h1 (by decide)) h3p (Nat.pow_pos (Nat.pow_pos (by decide)))
      _ = (2 ^ (17 * K)) ^ 17 := by rw [← Nat.mul_pow, ← Nat.pow_add, show 63 + (17 * K - 63) = 17 * K by omega]
  exact Classical.byContradiction fun hge => Nat.not_lt_of_ge (Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 17) hpow17

private theorem cde_ineq_tier2_s27 (K N r : Nat) (hK : 854 ≤ K) (hrN : r < N) (hN : N < (K + 1) ^ 3) :
    458 * r * N ^ 14 * 3 ^ (8 * K + 16) < 2 ^ (17 * K) := by
  have hq_pow : ∀ q, 10 ≤ q → 25 * (q + 1) ≤ 2 ^ q := by
    intro q hq; induction q with
    | zero => omega
    | succ q ih =>
      by_cases hq10 : q = 9
      · subst hq10; decide
      · have := ih (by omega); rw [Nat.pow_succ]; omega
  have hKp : K + 1 ≤ 2 ^ (K / 25) := by
    have := hq_pow (K / 25) (by omega); have := Nat.div_add_mod K 25; have := Nat.mod_lt K (by decide : 0 < 25); omega
  have hmul_N : 458 * r * N ^ 14 < 2 ^ (9 + 45 * (K / 25)) := by
    have hN3 : N ≤ 2 ^ (3 * (K / 25)) := by
      rw [Nat.mul_comm 3, Nat.pow_mul]; exact Nat.le_trans (Nat.le_of_lt hN) (Nat.pow_le_pow_left hKp 3)
    have hN14 : N ^ 14 ≤ 2 ^ (3 * (K / 25) * 14) := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hN3 14
    have hprod : r * N ^ 14 ≤ 2 ^ (45 * (K / 25)) := by
      have hle := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt hrN) hN3) hN14
      rwa [← Nat.pow_add, show 3 * (K / 25) + 3 * (K / 25) * 14 = 45 * (K / 25) by omega] at hle
    calc 458 * r * N ^ 14 = 458 * (r * N ^ 14) := by ac_rfl
      _ ≤ 458 * 2 ^ (45 * (K / 25)) := Nat.mul_le_mul_left 458 hprod
      _ < 2 ^ 9 * 2 ^ (45 * (K / 25)) := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide))
      _ = 2 ^ (9 + 45 * (K / 25)) := (Nat.pow_add 2 _ _).symm
  have hpow17 : (458 * r * N ^ 14 * 3 ^ (8 * K + 16)) ^ 17 < (2 ^ (17 * K)) ^ 17 := by
    have h1 : (458 * r * N ^ 14) ^ 17 < 2 ^ ((9 + 45 * (K / 25)) * 17) := by
      have := nat_pow_lt_pow_left_s27 hmul_N (by decide : 1 ≤ 17); rwa [← Nat.pow_mul] at this
    have h3p : (3 ^ (8 * K + 16)) ^ 17 ≤ 2 ^ (27 * (8 * K + 16)) := by
      rw [← Nat.pow_mul, Nat.mul_comm (8 * K + 16) 17]; exact pow3_17_mul_le_pow2_27_s27 (8 * K + 16)
    calc _ = (458 * r * N ^ 14) ^ 17 * (3 ^ (8 * K + 16)) ^ 17 := Nat.mul_pow _ _ 17
      _ < 2 ^ ((9 + 45 * (K / 25)) * 17) * 2 ^ (27 * (8 * K + 16)) :=
          Nat.mul_lt_mul_of_lt_of_le' h1 h3p (Nat.pow_pos (Nat.pow_pos (by decide)))
      _ = 2 ^ ((9 + 45 * (K / 25)) * 17 + 27 * (8 * K + 16)) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ (17 * K * 17) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2 ^ (17 * K)) ^ 17 := Nat.pow_mul 2 (17 * K) 17
  exact Classical.byContradiction fun hge => Nat.not_lt_of_ge (Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 17) hpow17

/-- **Upgrade 1 Tier 1 Exclusion (`theorem_familyCSharp_unconditional_below`, Tier 1)**:
    Unconditionally (zero `Log23IrrationalityMeasure`, zero numerical cycle search),
    for all `1 ≤ r < N`, no nontrivial positive-integer `T`-cycle has
    `2 * r ≤ N ∨ (r < 623,217,985 ∧ 27,000 ≤ N ∧ InFamilyCSharp N r (parityWord N x0))`. -/
theorem theorem_familyCSharp_unconditional_below
    (N r x0 : Nat) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hprem : 2 * r ≤ N ∨ (r < 623217985 ∧ 27000 ≤ N ∧ InFamilyCSharp N r (parityWord N x0))) :
    False := by
  rcases hprem with h2r | ⟨hr_lt, hN27, hFC⟩
  · exact cycle_ge_2r_exclusion N r x0 hr hrN h2r hcyc hodd hmin
  · have hK30 : 30 ≤ natCbrt N := by
      have hsp := natCbrt_spec N
      apply Classical.byContradiction; intro hlt
      have hcub : (natCbrt N + 1) ^ 3 ≤ 30 ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have h27 : 30 ^ 3 = 27000 := by decide
      omega
    have hprim := cycle_prim_of_isPrimitiveWord_s27 N x0 (by omega) hcyc hFC.2.2.1
    have hdef := familyCSharp_deficitMinus_le N r (parityWord N x0) (by omega) hFC
    have hcyc_lt := familyCSharp_cycComplexity_lt N r (parityWord N x0) (by omega) hFC
    have hL : 4723957906 * r * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ (17 * natCbrt N) := by
      have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hdef
      have hmul := Nat.mul_le_mul_left (4723957906 * r) hpow
      exact Nat.lt_of_le_of_lt hmul (cde_ineq_tier1_s27 (natCbrt N) r hK30 hr_lt)
    have heq := theorem_CDE_unconditional_below N r x0 (17 * natCbrt N) (by omega) hr hrN hcyc hodd hprim
      (Or.inr hr_lt) hL
    omega

/-- **Upgrade 1 Global Sharp Full-Critical-Entropy Exclusion
    (`theorem_familyCSharp_full_critical_entropy_exclusion`, Tier 2 under
    `Log23IrrationalityMeasure 14 458`)**:
    Globally across all `N ≥ 27,000` and all `r` on the critical strip `3^r < 2^N ∧ N < 2 * r`,
    (1) no nontrivial positive-integer `T`-cycle has parity word in `InFamilyCSharp N r`, AND
    (2) `binCoeff N r ≤ ((allBoolLists N).filter (inFamilyCSharpBool N r)).length * 2 ^ (28 * natCbrt N)`,
    matching the `2^(-Theta(N^(1/3)))` CDE sparsity horizon up to a constant in the exponent
    with ZERO `O(log N)` gap while remaining `o(1)` zero density. -/
theorem theorem_familyCSharp_full_critical_entropy_exclusion
    (hlog : Log23IrrationalityMeasure 14 458)
    (N r : Nat) (hN : 27000 ≤ N) (h3lt2 : 3 ^ r < 2 ^ N) (h2r : N < 2 * r) :
    (∀ x0 : Nat, iterT N x0 = x0 → oddCount N x0 = r → (∀ j < N, 2 ≤ iterT j x0) →
      ¬ InFamilyCSharp N r (parityWord N x0)) ∧
    binCoeff N r ≤
      ((allBoolLists N).filter (inFamilyCSharpBool N r)).length * 2 ^ (28 * natCbrt N) := by
  refine ⟨?_, familyCSharp_card_lower_bound N r hN h3lt2 h2r⟩
  intro x0 hcyc hodd hmin hFC
  have hr : 1 ≤ r := by omega
  have hrN : r < N := (growth_3r_2N_s27 N r hr h3lt2).2
  by_cases hr_lt : r < 623217985
  · exact theorem_familyCSharp_unconditional_below N r x0 hr hrN hcyc hodd hmin (Or.inr ⟨hr_lt, hN, hFC⟩)
  · have hK854 : 854 ≤ natCbrt N := by
      have hsp := natCbrt_spec N
      apply Classical.byContradiction; intro hlt
      have hcub : (natCbrt N + 1) ^ 3 ≤ 854 ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have h854 : 854 ^ 3 = 622835864 := by decide
      omega
    have hprim := cycle_prim_of_isPrimitiveWord_s27 N x0 (by omega) hcyc hFC.2.2.1
    have hdef := familyCSharp_deficitMinus_le N r (parityWord N x0) (by omega) hFC
    have hcyc_lt := familyCSharp_cycComplexity_lt N r (parityWord N x0) (by omega) hFC
    have hL : 458 * r * N ^ 14 * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ (17 * natCbrt N) := by
      have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hdef
      have hmul := Nat.mul_le_mul_left (458 * r * N ^ 14) hpow
      exact Nat.lt_of_le_of_lt hmul (cde_ineq_tier2_s27 (natCbrt N) N r hK854 hrN (natCbrt_spec N).2)
    have heq := theorem_CDE_exclusion hlog N r x0 (17 * natCbrt N) (by omega) hr hrN hcyc hodd hprim hL
    omega

-- ============================================================
-- Part III: Formal Subexponential Two-Logarithm Downgrade (§9)
-- ============================================================

/-- Subexponential two-logarithm irrationality measure (`Log23SubexpMeasure C`):
    `3^r ≤ 2^(C * (bitLen N)^2) * (2^N - 3^r)` for all `N ≥ 2, r ≥ 1, 3^r < 2^N`.
    LMN (1995) Corollaire 2 (strict `log A_1 = 1`) certifies `C = 20`;
    Laurent (2008) Table 1 certifies `C ∈ {21, 25, 29}`. -/
def Log23SubexpMeasure (C : Nat) : Prop :=
  1 ≤ C ∧ ∀ N r : Nat, 2 ≤ N → 1 ≤ r → 3 ^ r < 2 ^ N →
    3 ^ r ≤ 2 ^ (C * (bitLen N) ^ 2) * (2 ^ N - 3 ^ r)

/-- Helper: `2^(N - 1) ≤ 2^(C * (bitLen N)^2) * (2^N - 3^r)` under `Log23SubexpMeasure C`. -/
theorem pow2_pred_le_subexp_denom {C N r : Nat} (hsub : Log23SubexpMeasure C)
    (hN : 2 ≤ N) (hr : 1 ≤ r) (h3lt2 : 3 ^ r < 2 ^ N) :
    2 ^ (N - 1) ≤ 2 ^ (C * (bitLen N) ^ 2) * (2 ^ N - 3 ^ r) := by
  by_cases h23 : 2 * 3 ^ r ≤ 2 ^ N
  · have hD : 2 ^ (N - 1) ≤ 2 ^ N - 3 ^ r := by
      have h2N : 2 ^ N = 2 * 2 ^ (N - 1) := by
        conv => lhs; rw [show N = (N - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      omega
    exact Nat.le_trans hD (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  · have hlt : 2 ^ (N - 1) ≤ 3 ^ r := by
      have h2N : 2 ^ N = 2 * 2 ^ (N - 1) := by
        conv => lhs; rw [show N = (N - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      omega
    exact Nat.le_trans hlt (hsub.2 N r hN hr h3lt2)

/-- **Theorem CDE under Subexponential Measure (`theorem_CDE_subexp`)**:
    Under `Log23SubexpMeasure C`, any primitive integer `T`-cycle (`N ≥ 2, 1 ≤ r < N`)
    satisfying `2^(C * (bitLen N)^2) * r * 3^(deficitMinus W) < 2^L` has `cycComplexity W L = N`. -/
theorem theorem_CDE_subexp {C : Nat} (hsub : Log23SubexpMeasure C)
    (N r x0 L : Nat) (hN : 2 ≤ N) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hprim : ∀ i j, i < j → j < N → iterT i x0 ≠ iterT j x0)
    (hL : 2 ^ (C * (bitLen N) ^ 2) * r * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ L) :
    cycComplexity (parityWord N x0) L = N := by
  have h3lt2 : 3 ^ r < 2 ^ N := hodd ▸ cycle_growth_bound hcyc (by omega)
  exact theorem_CDE_param N r x0 (2 ^ (C * (bitLen N) ^ 2)) L hN hr hrN hcyc hodd hprim
    (pow2_pred_le_subexp_denom hsub hN hr h3lt2) hL

private theorem bitLen_ge_of_pow2_le_s27 {n k : Nat} (hn : 1 ≤ n) (h : 2 ^ k ≤ n) : k + 1 ≤ bitLen n := by
  have hsp := (bitLen_spec n).2 hn
  apply Classical.byContradiction; intro hlt
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : bitLen n ≤ k)
  omega

private theorem bitLen_le_of_lt_pow2_s27 {n k : Nat} (hn : 1 ≤ n) (h : n < 2 ^ k) : bitLen n ≤ k := by
  have hsp := (bitLen_spec n).2 hn
  apply Classical.byContradiction; intro hgt
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ bitLen n - 1)
  omega

private theorem pow2_19_lt_pow3_12_s27 : 2 ^ 19 < 3 ^ 12 := by decide
private theorem pow3_17_lt_pow2_27_s27 : 3 ^ 17 < 2 ^ 27 := by decide

private theorem quad_le_pow2_sub_s27 : ∀ b : Nat, 30 ≤ b → 180 * b ^ 2 + 5 * b + 100 ≤ 2 ^ (b - 1) := by
  intro b hb
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hb30 : b = 29
    · subst hb30; decide
    · have hih := ih (by omega)
      have hpow : 2 ^ (b + 1 - 1) = 2 * 2 ^ (b - 1) := by
        rw [show b + 1 - 1 = (b - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      have hsq : (b + 1) ^ 2 = b ^ 2 + 2 * b + 1 := by
        rw [Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      have hb2 : 30 * b ≤ b ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right b (by omega)
      rw [hsq]; omega

/-- **Theorem G1 Seamless Downgrade (`theorem_G1_subexp_all_N_ge_17`)**:
    Under `Log23SubexpMeasure C` for ANY `C ≤ 36` (covering LMN 1995 `C = 20` and all Laurent
    2008 variants `C ∈ {21, 25, 29}`), the bilinear counting density bound `G1` holds
    seamlessly for ALL `N ≥ 17` and `1 ≤ r < N` with `3^r < 2^N`. -/
theorem theorem_G1_subexp_all_N_ge_17 {C : Nat} (hsub : Log23SubexpMeasure C) (hC : C ≤ 36)
    (N r : Nat) (hN17 : 17 ≤ N) (hr : 1 ≤ r) (hrN : r < N) (h3lt2 : 3 ^ r < 2 ^ N) :
    let D := 2 ^ N - 3 ^ r
    let hits := (allBoolLists N).filter (fun d => decide (ones d = r ∧ D ∣ wordC d))
    hits.length ≤ splitFiberBound N r ∧ hits.length ^ 2 ≤ (r + 1) * binCoeff N r := by
  by_cases hN681 : N ≤ 681
  · exact G1_v2_unconditional_17_to_681 N r hN17 hN681 hr hrN h3lt2
  · apply G1_v2_conditional_density N r (by omega) hr hrN h3lt2
    by_cases h23 : 2 * 3 ^ r ≤ 2 ^ N
    · have hD : 2 ^ (N - 1) ≤ 2 ^ N - 3 ^ r := by
        have h2N : 2 ^ N = 2 * 2 ^ (N - 1) := by
          conv => lhs; rw [show N = (N - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        omega
      have h32 : 3 ^ ((N + 1) / 2) ≤ 2 ^ (N - 1) := by
        have hpow17 : (3 ^ ((N + 1) / 2)) ^ 17 ≤ (2 ^ (N - 1)) ^ 17 := by
          rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm ((N + 1) / 2) 17, Nat.pow_mul]
          calc (3 ^ 17) ^ ((N + 1) / 2)
              ≤ (2 ^ 27) ^ ((N + 1) / 2) := Nat.pow_le_pow_left (Nat.le_of_lt pow3_17_lt_pow2_27_s27) _
            _ = 2 ^ (27 * ((N + 1) / 2)) := (Nat.pow_mul 2 27 _).symm
            _ ≤ 2 ^ ((N - 1) * 17) := Nat.pow_le_pow_right (by decide) (by omega)
        exact Classical.byContradiction fun hlt =>
          Nat.not_lt_of_ge hpow17 (nat_pow_lt_pow_left_s27 (by omega) (by decide))
      exact Nat.le_trans h32 hD
    · by_cases hr_lt : r < 623217985
      · have hD := (tier1_denom_lower_623217985 hr hr_lt h3lt2).2
        have h32 : 9447915812 * 3 ^ ((N + 1) / 2) ≤ 2 ^ N := by
          have h1 : 9447915812 ≤ 2 ^ 34 := by decide
          have h2 : 3 ^ ((N + 1) / 2) ≤ 2 ^ (N - 34) := by
            have hpow17 : (3 ^ ((N + 1) / 2)) ^ 17 ≤ (2 ^ (N - 34)) ^ 17 := by
              rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm ((N + 1) / 2) 17, Nat.pow_mul]
              calc (3 ^ 17) ^ ((N + 1) / 2)
                  ≤ (2 ^ 27) ^ ((N + 1) / 2) := Nat.pow_le_pow_left (Nat.le_of_lt pow3_17_lt_pow2_27_s27) _
                _ = 2 ^ (27 * ((N + 1) / 2)) := (Nat.pow_mul 2 27 _).symm
                _ ≤ 2 ^ ((N - 34) * 17) := Nat.pow_le_pow_right (by decide) (by omega)
            exact Classical.byContradiction fun hlt =>
              Nat.not_lt_of_ge hpow17 (nat_pow_lt_pow_left_s27 (by omega) (by decide))
          calc 9447915812 * 3 ^ ((N + 1) / 2)
              ≤ 2 ^ 34 * 2 ^ (N - 34) := Nat.mul_le_mul h1 h2
            _ = 2 ^ N := by rw [← Nat.pow_add, show 34 + (N - 34) = N by omega]
        exact Nat.le_of_mul_le_mul_left (Nat.le_trans h32 hD) (by decide : 0 < 9447915812)
      · have hN_ge : 2 ^ 29 ≤ N := by
          have : 2 ^ 29 = 536870912 := by decide
          omega
        have hb30 : 30 ≤ bitLen N := bitLen_ge_of_pow2_le_s27 (by omega) hN_ge
        have hN_lb : 2 ^ (bitLen N - 1) ≤ N := ((bitLen_spec N).2 (by omega)).1
        have hquad := quad_le_pow2_sub_s27 (bitLen N) hb30
        have hD := pow2_pred_le_subexp_denom hsub (by omega) hr h3lt2
        let E := C * (bitLen N) ^ 2
        have hE_le : 5 * E + 20 ≤ N := by
          have hCE : E ≤ 36 * (bitLen N) ^ 2 := Nat.mul_le_mul_right _ hC
          omega
        have h32 : 2 ^ E * 3 ^ ((N + 1) / 2) ≤ 2 ^ (N - 1) := by
          have hpow : 3 ^ ((N + 1) / 2) ≤ 2 ^ (N - 1 - E) := by
            have hpow17 : (3 ^ ((N + 1) / 2)) ^ 17 ≤ (2 ^ (N - 1 - E)) ^ 17 := by
              rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm ((N + 1) / 2) 17, Nat.pow_mul]
              calc (3 ^ 17) ^ ((N + 1) / 2)
                  ≤ (2 ^ 27) ^ ((N + 1) / 2) := Nat.pow_le_pow_left (Nat.le_of_lt pow3_17_lt_pow2_27_s27) _
                _ = 2 ^ (27 * ((N + 1) / 2)) := (Nat.pow_mul 2 27 _).symm
                _ ≤ 2 ^ ((N - 1 - E) * 17) := Nat.pow_le_pow_right (by decide) (by omega)
            exact Classical.byContradiction fun hlt =>
              Nat.not_lt_of_ge hpow17 (nat_pow_lt_pow_left_s27 (by omega) (by decide))
          calc 2 ^ E * 3 ^ ((N + 1) / 2)
              ≤ 2 ^ E * 2 ^ (N - 1 - E) := Nat.mul_le_mul_left _ hpow
            _ = 2 ^ (N - 1) := by rw [← Nat.pow_add, show E + (N - 1 - E) = N - 1 by omega]
        exact Nat.le_of_mul_le_mul_left (Nat.le_trans h32 hD) (Nat.pow_pos (by decide))

/-- **Theorem T3 Seamless Downgrade (`theorem_T3_subexp`)**:
    Under `Log23SubexpMeasure C` (`C ≤ 36`), fixed-radius swap exclusion `0 ≤ k ≤ 10`
    holds seamlessly for ALL `1 ≤ r < N` (zero Rhin, zero Bařina). -/
theorem theorem_T3_subexp {C : Nat} (hsub : Log23SubexpMeasure C) (hC : C ≤ 36)
    (k N r x0 : Nat) (hk : k ≤ 10) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hnb : InSwapNeighborhood k N r (parityWord N x0)) : False := by
  by_cases h2r : 2 * r ≤ N
  · exact theorem_T3_unconditional_below k N r x0 hk hr hrN hcyc hodd hmin hnb (Or.inl h2r)
  · obtain ⟨p, r', q, hr', hr'p, hq, hNq, hr_eq, hcp, hoddp, hprim, hpw_eq⟩ :=
      cycle_minimal_period_reduction_s21 N r x0 hr hrN hcyc hodd
    have hmin_p : ∀ j < p, 2 ≤ iterT j x0 := fun j hj =>
      hmin j (by rw [hNq]; exact Nat.lt_of_lt_of_le hj (Nat.le_mul_of_pos_left p hq))
    have hnb_p : InSwapNeighborhood k p r' (parityWord p x0) := by
      have hnb_rep : InSwapNeighborhood k (q * p) (q * r') (repeatWord q (parityWord p x0)) := by
        rw [← hNq, ← hr_eq, ← hpw_eq]; exact hnb
      obtain ⟨kp, hqkp, hnbp⟩ := repeatWord_inSwapNeighborhood_scaled k q p r' (parityWord p x0)
        hq (by omega) hr' hr'p (parityWord_length p x0) (ones_parityWord p x0 ▸ hoddp) hnb_rep
      have hkp_le : kp ≤ k := Nat.le_trans (Nat.le_mul_of_pos_left kp hq) hqkp
      exact InSwapNeighborhood.mono hkp_le hnbp
    by_cases hr'_lt : r' < 623217985
    · exact theorem_T3_unconditional_below k p r' x0 hk hr' hr'p hcp hoddp hmin_p hnb_p (Or.inr hr'_lt)
    · have hp_ge : 2 ^ 29 ≤ p := by
        have : 2 ^ 29 = 536870912 := by decide
        omega
      have hb30 : 30 ≤ bitLen p := bitLen_ge_of_pow2_le_s27 (by omega) hp_ge
      have hp_lb : 2 ^ (bitLen p - 1) ≤ p := ((bitLen_spec p).2 (by omega)).1
      let L := (p - 1) / (k + 1) - 1
      have hL1 : 1 ≤ L := by
        have h1 : 2 * (k + 1) ≤ p - 1 := by omega
        have h2 := (Nat.le_div_iff_mul_le (by omega : 0 < k + 1)).mpr h1
        dsimp [L]; omega
      have hLp : L ≤ p := by
        have := Nat.div_le_self (p - 1) (k + 1); dsimp [L]; omega
      have hcomp : cycComplexity (parityWord p x0) L < p := by
        have h1 := cycComplexity_inSwapNeighborhood_le k p r' L (parityWord p x0) hr' hr'p hnb_p hL1 hLp
        have hdiv : (k + 1) * ((p - 1) / (k + 1)) ≤ p - 1 := by
          rw [Nat.mul_comm]; exact Nat.div_mul_le_self (p - 1) (k + 1)
        rw [show L + 1 = (p - 1) / (k + 1) by dsimp [L]; omega] at h1
        omega
      have hdef : deficitMinus (parityWord p x0) ≤ 5 := by
        have h1 := deficitMinus_inSwapNeighborhood_sqrt_le k p r' (parityWord p x0) hr' hr'p hnb_p
        have hsq : natSqrt (2 * k) ≤ 4 := by
          apply Classical.byContradiction; intro hgt
          have : 5 * 5 ≤ 2 * k := natSqrt_le_iff_s27.mp (by omega)
          omega
        omega
      have hL_cde : 2 ^ (C * (bitLen p) ^ 2) * r' * 3 ^ (deficitMinus (parityWord p x0)) < 2 ^ L := by
        have hr_lt : r' < 2 ^ bitLen p := Nat.lt_trans hr'p ((bitLen_spec p).2 (by omega)).2
        have h3_le : 3 ^ (deficitMinus (parityWord p x0)) ≤ 2 ^ 8 :=
          Nat.le_trans (Nat.pow_le_pow_right (by decide) hdef) (by decide : 3 ^ 5 ≤ 2 ^ 8)
        have hL_ge : C * (bitLen p) ^ 2 + bitLen p + 8 ≤ L := by
          have hCE : C * (bitLen p) ^ 2 ≤ 36 * (bitLen p) ^ 2 := Nat.mul_le_mul_right _ hC
          have h11 : p - 1 ≤ 11 * (L + 2) := by
            have hdm := Nat.div_add_mod (p - 1) (k + 1)
            have hmod := Nat.mod_lt (p - 1) (by omega : 0 < k + 1)
            have h1 : p - 1 ≤ (k + 1) * (L + 2) := by
              have : L + 2 = (p - 1) / (k + 1) + 1 := by dsimp [L]; omega
              rw [this, Nat.mul_add, Nat.mul_one]; omega
            exact Nat.le_trans h1 (Nat.mul_le_mul_right _ (by omega))
          have h400 : 400 * (bitLen p) ^ 2 + 20 * bitLen p + 200 ≤ 2 ^ (bitLen p - 1) := by
            have hb_pow : ∀ b, 30 ≤ b → 400 * b ^ 2 + 20 * b + 200 ≤ 2 ^ (b - 1) := by
              intro b hb; induction b with
              | zero => omega
              | succ b ih =>
                by_cases h29 : b = 29
                · subst h29; decide
                · have hih := ih (by omega)
                  have hp2 : 2 ^ (b + 1 - 1) = 2 * 2 ^ (b - 1) := by
                    rw [show b + 1 - 1 = (b - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
                  rw [hp2]
                  have hsq : (b + 1) ^ 2 = b ^ 2 + 2 * b + 1 := by
                    rw [Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
                  have hb2 : 30 * b ≤ b ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right b (by omega)
                  rw [hsq]; omega
            exact hb_pow (bitLen p) hb30
          omega
        calc 2 ^ (C * (bitLen p) ^ 2) * r' * 3 ^ (deficitMinus (parityWord p x0))
            < 2 ^ (C * (bitLen p) ^ 2) * 2 ^ bitLen p * 2 ^ 8 := by
              have h1 := Nat.mul_lt_mul_of_pos_left hr_lt (Nat.pow_pos (a := 2) (n := C * (bitLen p) ^ 2) (by decide))
              exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by decide)))
                (Nat.mul_le_mul_left _ h3_le)
          _ = 2 ^ (C * (bitLen p) ^ 2 + bitLen p + 8) := by rw [← Nat.pow_add, ← Nat.pow_add]
          _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hL_ge
      have heq := theorem_CDE_subexp hsub p r' x0 L (by omega) hr' hr'p hcp hoddp hprim hL_cde
      omega

/-- **Theorem `F_A(P_7)` Seamless Downgrade (`theorem_familyA_P7_subexp`)**:
    Under `Log23SubexpMeasure C` (`C ≤ 36`), the zero-entropy linear-swap family `F_A(P_7)`
    is excluded seamlessly for ALL `r ≥ 243` (zero Rhin, zero Bařina). -/
theorem theorem_familyA_P7_subexp {C : Nat} (hsub : Log23SubexpMeasure C) (hC : C ≤ 36)
    (N r x0 : Nat) (e : List Bool)
    (hN : 2 ≤ N) (hr1 : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hprim : ∀ i j, i < j → j < N → iterT i x0 ≠ iterT j x0)
    (he : e.length = Nat.min r (N - r))
    (hW : parityWord N x0 = phiFamilyA N r e)
    (hcomp_e : ∀ ℓ, 1 ≤ ℓ → cycComplexity e ℓ ≤ 7 + ℓ)
    (hr243 : 243 ≤ r) : False := by
  by_cases hr_lt : r < 623217985
  · exact theorem_familyA_P7_unconditional_below N r x0 e hN hr1 hrN hcyc hodd hprim he hW hcomp_e
      (Or.inl ⟨hr243, hr_lt⟩)
  · have h3lt2 : 3 ^ r < 2 ^ N := hodd ▸ cycle_growth_bound hcyc (by omega)
    by_cases h23 : 2 * 3 ^ r ≤ 2 ^ N
    · exact theorem_familyA_P7_unconditional_below N r x0 e hN hr1 hrN hcyc hodd hprim he hW hcomp_e
        (Or.inr (Or.inr ⟨hr243, h23⟩))
    · have hN_ge : 2 ^ 29 ≤ N := by
        have : 2 ^ 29 = 536870912 := by decide
        omega
      have hb30 : 30 ≤ bitLen N := bitLen_ge_of_pow2_le_s27 (by omega) hN_ge
      have hN_lb : 2 ^ (bitLen N - 1) ≤ N := ((bitLen_spec N).2 (by omega)).1
      let L := C * (bitLen N) ^ 2 + bitLen N + 4
      have hL_lt_N : L < N := by
        have hq := quad_le_pow2_sub_s27 (bitLen N) hb30
        have hCE : C * (bitLen N) ^ 2 ≤ 36 * (bitLen N) ^ 2 := Nat.mul_le_mul_right _ hC
        dsimp [L]; omega
      have hdef2 : deficitMinus (parityWord N x0) ≤ 2 := by
        rw [hW]; exact (deficitMinus_familyA_le_two N r e hr1 hrN).2
      have hL_cde : 2 ^ (C * (bitLen N) ^ 2) * r * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ L := by
        have hr_ltN : r < 2 ^ bitLen N := Nat.lt_trans hrN ((bitLen_spec N).2 (by omega)).2
        have h3_le : 3 ^ (deficitMinus (parityWord N x0)) ≤ 2 ^ 4 :=
          Nat.le_trans (Nat.pow_le_pow_right (by decide) hdef2) (by decide : 3 ^ 2 ≤ 2 ^ 4)
        calc 2 ^ (C * (bitLen N) ^ 2) * r * 3 ^ (deficitMinus (parityWord N x0))
            < 2 ^ (C * (bitLen N) ^ 2) * 2 ^ bitLen N * 2 ^ 4 := by
              have h1 := Nat.mul_lt_mul_of_pos_left hr_ltN (Nat.pow_pos (a := 2) (n := C * (bitLen N) ^ 2) (by decide))
              exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by decide)))
                (Nat.mul_le_mul_left _ h3_le)
          _ = 2 ^ L := by rw [← Nat.pow_add, ← Nat.pow_add]
      have hc_eq := theorem_CDE_subexp hsub N r x0 L hN hr1 hrN hcyc hodd hprim hL_cde
      have hc_fam := cycComplexity_familyA_le N r e L hr1 hrN he (by dsimp [L]; omega) (Nat.le_of_lt hL_lt_N)
      let m := Nat.min r (N - r)
      let ell' := Nat.min m ((L * m + N - 1) / N + 1)
      have hce := hcomp_e ell' (Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨hr1, by omega⟩, Nat.succ_pos _⟩)
      have hm2 : 2 * m ≤ N := by dsimp [m]; rw [nat_min_def_s27]; split <;> omega
      have hell_le : ell' ≤ L / 2 + 2 := by
        have h1 : ell' ≤ (L * m + N - 1) / N + 1 := Nat.min_le_right _ _
        have h2 : L * m + N - 1 < N * (L / 2 + 2) := by
          have hmul : 2 * (L * m) ≤ L * N := by
            have := Nat.mul_le_mul_left L hm2
            have heq : 2 * (L * m) = L * (2 * m) := by ac_rfl
            omega
          have hdm := Nat.div_add_mod L 2
          have hmod := Nat.mod_lt L (by decide : 0 < 2)
          have hLN : L * N ≤ 2 * (N * (L / 2)) + N := by
            have : L * N = (2 * (L / 2) + L % 2) * N := by rw [hdm]
            rw [this, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (L / 2) N]
            have : L % 2 * N ≤ N := by
              have := Nat.mul_le_mul_right N (by omega : L % 2 ≤ 1); simpa using this
            omega
          rw [Nat.mul_add, Nat.mul_comm N 2]; omega
        have hdiv := (Nat.div_lt_iff_lt_mul (by omega : 0 < N)).mpr (by rw [Nat.mul_comm]; exact h2)
        omega
      have hprod_lt : (L + 3) * (7 + ell') < N := by
        have hL_le : L ≤ 36 * (bitLen N) ^ 2 + bitLen N + 4 := by
          have := Nat.mul_le_mul_right ((bitLen N) ^ 2) hC; dsimp [L]; omega
        have hgr := growth_3r_2N_s27 N r hr1 h3lt2
        have hN_934 : 934826978 ≤ N := by omega
        by_cases hb30_eq : bitLen N = 30
        · rw [hb30_eq] at hL_le
          have hL32 : L ≤ 32434 := by omega
          have hprod : (L + 3) * (7 + ell') ≤ (32434 + 3) * (9 + 32434 / 2) :=
            Nat.mul_le_mul (by omega) (by omega)
          have hnum : (32434 + 3) * (9 + 32434 / 2) < 934826978 := by decide
          omega
        · have hb31 : 31 ≤ bitLen N := by omega
          have hquart : ∀ b, 31 ≤ b → (36 * b ^ 2 + b + 7) * (18 * b ^ 2 + b + 11) < 2 ^ (b - 1) := by
            intro b hb
            induction b with
            | zero => omega
            | succ b ih =>
              by_cases h30 : b = 30
              · subst h30; decide
              · have hih := ih (by omega)
                have hp2 : 2 ^ (b + 1 - 1) = 2 * 2 ^ (b - 1) := by
                  rw [show b + 1 - 1 = (b - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
                rw [hp2]
                let A0 := 36 * b ^ 2 + b + 7
                let A1 := 36 * (b + 1) ^ 2 + (b + 1) + 7
                let B0 := 18 * b ^ 2 + b + 11
                let B1 := 18 * (b + 1) ^ 2 + (b + 1) + 11
                have hsq : (b + 1) ^ 2 = b ^ 2 + 2 * b + 1 := by
                  rw [Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
                have hb2 : 31 * b ≤ b ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right b (by omega)
                have hA : 10 * A1 ≤ 11 * A0 := by dsimp [A0, A1]; rw [hsq]; omega
                have hB : 10 * B1 ≤ 11 * B0 := by dsimp [B0, B1]; rw [hsq]; omega
                have hmul := Nat.mul_le_mul hA hB
                have h100 : 100 * (A1 * B1) ≤ 121 * (A0 * B0) := by
                  have e1 : 10 * A1 * (10 * B1) = 100 * (A1 * B1) := by
                    rw [show (100 : Nat) = 10 * 10 by rfl]; ac_rfl
                  have e2 : 11 * A0 * (11 * B0) = 121 * (A0 * B0) := by
                    rw [show (121 : Nat) = 11 * 11 by rfl]; ac_rfl
                  omega
                change A1 * B1 < 2 * 2 ^ (b - 1)
                change A0 * B0 < 2 ^ (b - 1) at hih
                omega
          have hq := hquart (bitLen N) hb31
          have hprod : (L + 3) * (7 + ell') ≤ (36 * (bitLen N) ^ 2 + bitLen N + 7) * (18 * (bitLen N) ^ 2 + bitLen N + 11) :=
            Nat.mul_le_mul (by omega) (by omega)
          omega
      rw [← hW, hc_eq] at hc_fam
      have hmul := Nat.mul_le_mul_left (L + 3) hce
      exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans hc_fam hmul) hprod_lt) (Nat.lt_irrefl N)

/-- Subexponential Hamming envelope `M_T6_subexp` and radius `H_T6_subexp`:
    retains the exact asymptotic `lim_{r → ∞} H_T6_subexp C r / √r = √2` under `Log23SubexpMeasure C`. -/
def M_T6_subexp (C r : Nat) : Nat :=
  2 + 12 * ((C * (bitLen r + 1) ^ 2 + bitLen r + 19) / 19)

def H_T6_subexp (C r : Nat) : Nat :=
  if r < 623217985 then H_T6 r
  else natSqrt (2 * r) - (M_T6_subexp C r + 2)

private theorem bitLen_mono_s27 {a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) : bitLen a ≤ bitLen b := by
  have h1 : 1 ≤ bitLen a := bitLen_ge_of_pow2_le_s27 ha (by omega : 2 ^ 0 ≤ a)
  have h2 := bitLen_ge_of_pow2_le_s27 (by omega : 1 ≤ b) (Nat.le_trans ((bitLen_spec a).2 ha).1 hab)
  omega

private theorem M_T6_subexp_mono_s27 {C a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) :
    M_T6_subexp C a ≤ M_T6_subexp C b := by
  have hbl := bitLen_mono_s27 ha hab
  unfold M_T6_subexp
  have hsq : (bitLen a + 1) ^ 2 ≤ (bitLen b + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hmul : C * (bitLen a + 1) ^ 2 ≤ C * (bitLen b + 1) ^ 2 := Nat.mul_le_mul_left C hsq
  have hdiv := nat_div_le_s27 (c := 19) (by omega : C * (bitLen a + 1) ^ 2 + bitLen a + 19 ≤ C * (bitLen b + 1) ^ 2 + bitLen b + 19)
  omega

private theorem H_T6_le_H_T6_T1_below_s27 {r : Nat} (hr : 1 ≤ r) (hlt : r < 623217985) :
    H_T6 r ≤ H_T6_T1 r := by
  have hge1 : 1 ≤ H_T6_T1 r := by
    unfold H_T6_T1
    simp only [show r ≠ 0 by omega, ↓reduceIte]
    split
    · exact Nat.le_max_left 1 _
    · split
      · exact Nat.le_max_left 1 _
      · exact Nat.le_max_left 1 _
  unfold H_T6
  simp only [show r ≠ 0 by omega, hlt, ↓reduceIte]
  exact Nat.max_le.mpr ⟨hge1, Nat.min_le_left _ _⟩

/-- `H_T6_subexp C r ≤ H_T6 r` for all `C ≥ 1` and `r ≥ 1`. -/
theorem H_T6_subexp_le_H_T6 (C r : Nat) (hC1 : 1 ≤ C) (hr : 1 ≤ r) :
    H_T6_subexp C r ≤ H_T6 r := by
  by_cases hlt : r < 623217985
  · unfold H_T6_subexp; simp only [hlt, ↓reduceIte]; exact Nat.le_refl _
  · unfold H_T6_subexp; simp only [hlt, ↓reduceIte]
    have h29 : 2 ^ 29 = 536870912 := by decide
    have hr_pow : 2 ^ 29 ≤ r := by omega
    have hb30 : 30 ≤ bitLen r := bitLen_ge_of_pow2_le_s27 hr hr_pow
    have hM_ge : M_T6_T2 r + 14 ≤ M_T6_subexp C r + 2 := by
      unfold M_T6_T2 M_T6_subexp
      have hC_sq : (bitLen r + 1) ^ 2 ≤ C * (bitLen r + 1) ^ 2 := by
        have := Nat.mul_le_mul_right ((bitLen r + 1) ^ 2) hC1; rwa [Nat.one_mul] at this
      have hb2 : 30 * (bitLen r + 1) ≤ (bitLen r + 1) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ (by omega)
      have hnum : 15 * bitLen r + 18 + 57 ≤ C * (bitLen r + 1) ^ 2 + bitLen r + 19 := by omega
      have hdiv : (15 * bitLen r + 18) / 19 + 3 ≤ (C * (bitLen r + 1) ^ 2 + bitLen r + 19) / 19 := by
        have h1 : (15 * bitLen r + 18 + 3 * 19) / 19 = (15 * bitLen r + 18) / 19 + 3 :=
          Nat.add_mul_div_right _ _ (by decide)
        have h2 := nat_div_le_s27 (c := 19) hnum
        omega
      omega
    have hle_raw : natSqrt (2 * r) - (M_T6_subexp C r + 2) ≤ H_T6_T2_raw r := by
      unfold H_T6_T2_raw; simp only [show r ≠ 0 by omega, ↓reduceIte]; omega
    have hle_mono : H_T6_T2_raw r ≤ H_T6_T2_mono r := by
      unfold H_T6_T2_mono
      have h13 : 2 ^ 13 = 8192 := by decide
      have : ¬ (r < 2 ^ 13) := by omega
      simp only [this, ↓reduceIte]; exact Nat.le_max_left _ _
    have hle_lin : natSqrt (2 * r) - (M_T6_subexp C r + 2) ≤ 1 + r / 200 := by
      have hsq : natSqrt (2 * r) ≤ 1 + r / 200 := by
        apply Classical.byContradiction; intro hgt
        have hge : 1 + r / 200 + 1 ≤ natSqrt (2 * r) := by omega
        have h1 := natSqrt_le_iff_s27.mp hge
        have hq : 3116089 ≤ r / 200 := by omega
        have hdm := Nat.div_add_mod r 200; have hrm := Nat.mod_lt r (by decide : 0 < 200)
        have h401 : 401 * (r / 200) ≤ (r / 200) * (r / 200) := Nat.mul_le_mul_right _ (by omega)
        have hmul : (r / 200) * (r / 200) ≤ (1 + r / 200 + 1) * (1 + r / 200 + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
      omega
    unfold H_T6; simp only [show r ≠ 0 by omega, hlt, ↓reduceIte]
    exact Nat.le_trans (Nat.le_min.mpr ⟨Nat.le_trans hle_raw hle_mono, hle_lin⟩) (Nat.le_max_right 1 _)

private theorem sqrt_scale_subexp_s27 (q r' M a b : Nat)
    (hq : 2 ≤ q) (hs_ge : 35000 ≤ natSqrt (2 * r'))
    (hfrac : b * M ≤ a * natSqrt (2 * r'))
    (hquad : ∀ t : Nat, q ≤ t → (b * t - a * (t - 1)) ^ 2 ≥ b ^ 2 * t + (b ^ 2 / 40) * t)
    (ha_lt : a < b) (hb7 : 7 ≤ b) :
    natSqrt (2 * (q * r')) ≤ q * (natSqrt (2 * r') - M) + M := by
  let s := natSqrt (2 * r')
  have hMs : M ≤ s := by
    have : b * M ≤ b * s := Nat.le_trans hfrac (Nat.mul_le_mul_right s (by omega))
    exact Nat.le_of_mul_le_mul_left this (by omega)
  let R := q * (s - M) + M
  have h2r_lt : 2 * r' < (s + 1) * (s + 1) := by
    have hsp := (natSqrt_spec (2 * r')).2; rw [Nat.pow_two] at hsp; exact hsp
  have h2qr_lt : 2 * (q * r') < q * ((s + 1) * (s + 1)) := by
    rw [show 2 * (q * r') = q * (2 * r') by ac_rfl]
    exact Nat.mul_lt_mul_of_pos_left h2r_lt (by omega)
  have hR_lb : (b * q - a * (q - 1)) * s ≤ b * R := by
    have h1 : q * s = R + (q - 1) * M := by
      dsimp [R]; rw [Nat.mul_sub_left_distrib]
      have hqm : (q - 1) * M + M = q * M := by
        calc (q - 1) * M + M = (q - 1) * M + 1 * M := by rw [Nat.one_mul]
          _ = (q - 1 + 1) * M := (Nat.add_mul (q - 1) 1 M).symm
          _ = q * M := by rw [show q - 1 + 1 = q by omega]
      have hqm_le : q * M ≤ q * s := Nat.mul_le_mul_left q hMs
      omega
    have h2 : b * (q * s) = b * R + (q - 1) * (b * M) := by
      rw [h1, Nat.mul_add]; congr 1; ac_rfl
    have h3 : (q - 1) * (b * M) ≤ (q - 1) * (a * s) := Nat.mul_le_mul_left (q - 1) hfrac
    have h4 : (b * q - a * (q - 1)) * s + (q - 1) * (a * s) = b * (q * s) := by
      have haq : a * (q - 1) ≤ b * q := Nat.mul_le_mul (by omega) (by omega)
      rw [Nat.mul_sub_right_distrib]
      have e1 : a * (q - 1) * s = (q - 1) * (a * s) := by ac_rfl
      have e2 : b * q * s = b * (q * s) := by ac_rfl
      rw [e1, e2]; exact Nat.sub_add_cancel (by rw [← e1, ← e2]; exact Nat.mul_le_mul_right s haq)
    omega
  have hsq_R : (b * q - a * (q - 1)) ^ 2 * (s * s) ≤ b ^ 2 * (R * R) := by
    have hmul := Nat.mul_le_mul hR_lb hR_lb
    have e1 : (b * q - a * (q - 1)) * s * ((b * q - a * (q - 1)) * s) = (b * q - a * (q - 1)) ^ 2 * (s * s) := by
      rw [Nat.pow_two]; ac_rfl
    have e2 : b * R * (b * R) = b ^ 2 * (R * R) := by rw [Nat.pow_two]; ac_rfl
    omega
  have hq_ineq := hquad q (Nat.le_refl q)
  have hcoeff : b ^ 2 * (q * ((s + 1) * (s + 1))) ≤ (b * q - a * (q - 1)) ^ 2 * (s * s) := by
    have hexp : (s + 1) * (s + 1) = s * s + (2 * s + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    rw [hexp]
    have hmul1 : (b ^ 2 * q + (b ^ 2 / 40) * q) * (s * s) ≤ (b * q - a * (q - 1)) ^ 2 * (s * s) :=
      Nat.mul_le_mul_right (s * s) hq_ineq
    have htail : b ^ 2 * (q * (2 * s + 1)) ≤ (b ^ 2 / 40) * q * (s * s) := by
      have hb2_ge : 49 ≤ b ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hb7 hb7
      have h40 : b ^ 2 ≤ 80 * (b ^ 2 / 40) := by
        have := Nat.div_add_mod (b ^ 2) 40; have := Nat.mod_lt (b ^ 2) (by decide : 0 < 40); omega
      have h1 : b ^ 2 * (q * (2 * s + 1)) ≤ 80 * (b ^ 2 / 40) * (q * (2 * s + 1)) :=
        Nat.mul_le_mul_right _ h40
      have h2 : 80 * (b ^ 2 / 40) * (q * (2 * s + 1)) = (b ^ 2 / 40) * q * (80 * (2 * s + 1)) := by ac_rfl
      have h3 : 80 * (2 * s + 1) ≤ s * s := by
        have : 35000 * s ≤ s * s := Nat.mul_le_mul_right s hs_ge
        omega
      exact Nat.le_trans h1 (by rw [h2]; exact Nat.mul_le_mul_left _ h3)
    have hdist : b ^ 2 * (q * (s * s + (2 * s + 1))) = b ^ 2 * q * (s * s) + b ^ 2 * (q * (2 * s + 1)) := by
      rw [Nat.mul_add q, Nat.mul_add (b ^ 2), Nat.mul_assoc]
    rw [Nat.add_mul] at hmul1
    omega
  have hlt_sq : 2 * (q * r') < (R + 1) * (R + 1) := by
    have hb2_pos : 0 < b ^ 2 := Nat.pow_pos (by omega)
    have hlt1 : b ^ 2 * (2 * (q * r')) < b ^ 2 * (R * R) :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h2qr_lt hb2_pos) (Nat.le_trans hcoeff hsq_R)
    have hlt2 : 2 * (q * r') < R * R := Nat.lt_of_mul_lt_mul_left hlt1
    have hRR : R * R ≤ (R + 1) * (R + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  change natSqrt (2 * (q * r')) ≤ R
  apply Classical.byContradiction; intro hgt
  have hge : R + 1 ≤ natSqrt (2 * (q * r')) := by omega
  have hsp := natSqrt_le_iff_s27.mp hge
  omega

/-- **Non-Primitive Scaling for `H_T6_subexp` (`H_T6_subexp_nonprimitive_scaling`, Tier 1)**:
    For all `1 ≤ C ≤ 36`, `q ≥ 1`, and `r' ≥ 1`, `H_T6_subexp C (q * r') ≤ q * H_T6_subexp C r'`. -/
theorem H_T6_subexp_nonprimitive_scaling (C q r' : Nat)
    (hC1 : 1 ≤ C) (hC : C ≤ 36) (hq : 1 ≤ q) (hr' : 1 ≤ r') :
    H_T6_subexp C (q * r') ≤ q * H_T6_subexp C r' := by
  by_cases hq1 : q = 1
  · subst hq1; simp
  · have hq2 : 2 ≤ q := by omega
    by_cases hr'_lt : r' < 623217985
    · have h1 := H_T6_subexp_le_H_T6 C (q * r') hC1 (Nat.mul_pos hq hr')
      have h2 := H_T6_nonprimitive_scaling q r' hq hr'
      have h3 : H_T6_subexp C r' = H_T6 r' := by unfold H_T6_subexp; simp only [hr'_lt, ↓reduceIte]
      rw [h3]; exact Nat.le_trans h1 h2
    · have hqr_ge : ¬ (q * r' < 623217985) := by
        have := Nat.le_mul_of_pos_left r' hq; omega
      unfold H_T6_subexp; simp only [hr'_lt, hqr_ge, ↓reduceIte]
      have hM_mono : M_T6_subexp C r' ≤ M_T6_subexp C (q * r') :=
        M_T6_subexp_mono_s27 hr' (Nat.le_mul_of_pos_left r' hq)
      by_cases hr'_30 : 2 ^ 30 ≤ r'
      · have hb31 : 31 ≤ bitLen r' := bitLen_ge_of_pow2_le_s27 hr' hr'_30
        have h30_val : 2 ^ 30 = 1073741824 := by decide
        have hs_ge : 46340 ≤ natSqrt (2 * r') := natSqrt_le_iff_s27.mpr (by omega)
        have hM_le : M_T6_subexp C r' + 2 ≤ 24 * (bitLen r' + 1) ^ 2 := by
          dsimp [M_T6_subexp]
          have hCE : C * (bitLen r' + 1) ^ 2 ≤ 36 * (bitLen r' + 1) ^ 2 := Nat.mul_le_mul_right _ hC
          have hb2 : 31 * (bitLen r' + 1) ≤ (bitLen r' + 1) ^ 2 := by
            rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ (by omega)
          have hdiv_lt : (C * (bitLen r' + 1) ^ 2 + bitLen r' + 19) / 19 < 2 * (bitLen r' + 1) ^ 2 := by
            apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 19)).mpr
            have : 2 * (bitLen r' + 1) ^ 2 * 19 = 38 * (bitLen r' + 1) ^ 2 := by
              rw [show (38 : Nat) = 2 * 19 by rfl]; ac_rfl
            omega
          omega
        have h20M : 20 * (M_T6_subexp C r' + 2) ≤ 11 * natSqrt (2 * r') := by
          have h481 : 20 * (M_T6_subexp C r' + 2) + 11 ≤ 481 * (bitLen r' + 1) ^ 2 := by
            have hb2 : 31 * 31 ≤ (bitLen r' + 1) ^ 2 := by
              rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
            omega
          have hsq_b : ∀ b, 31 ≤ b → (481 * (b + 1) ^ 2) * (481 * (b + 1) ^ 2) ≤ 121 * 2 ^ b := by
            intro b hb
            induction b with
            | zero => omega
            | succ b ih =>
              by_cases h30 : b = 30
              · subst h30; decide
              · have hih := ih (by omega)
                have hp2 : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ, Nat.mul_comm]
                rw [hp2]
                let U0 := 481 * (b + 1) ^ 2
                let U1 := 481 * (b + 2) ^ 2
                have e1 : (b + 2) ^ 2 = (b + 1) ^ 2 + 2 * (b + 1) + 1 := by
                  rw [Nat.pow_two, Nat.pow_two, show b + 2 = (b + 1) + 1 by omega,
                      Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
                have hb2 : 31 * (b + 1) ≤ (b + 1) ^ 2 := by
                  rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ (by omega)
                have hstep : 10 * U1 ≤ 11 * U0 := by dsimp [U0, U1]; rw [e1]; omega
                have hmul := Nat.mul_le_mul hstep hstep
                have h100 : 100 * (U1 * U1) ≤ 121 * (U0 * U0) := by
                  have eq1 : 10 * U1 * (10 * U1) = 100 * (U1 * U1) := by
                    rw [show (100 : Nat) = 10 * 10 by rfl]; ac_rfl
                  have eq2 : 11 * U0 * (11 * U0) = 121 * (U0 * U0) := by
                    rw [show (121 : Nat) = 11 * 11 by rfl]; ac_rfl
                  omega
                change U1 * U1 ≤ 121 * (2 * 2 ^ b)
                change U0 * U0 ≤ 121 * 2 ^ b at hih
                omega
          have h2r_lb : 2 ^ bitLen r' ≤ 2 * r' := by
            have h1 := ((bitLen_spec r').2 hr').1
            have : 2 ^ bitLen r' = 2 * 2 ^ (bitLen r' - 1) := by
              conv => lhs; rw [show bitLen r' = (bitLen r' - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
            omega
          have h2r_lt : 2 * r' < (natSqrt (2 * r') + 1) * (natSqrt (2 * r') + 1) := by
            have hsp := (natSqrt_spec (2 * r')).2; rw [Nat.pow_two] at hsp; exact hsp
          have hsq_lt : (20 * (M_T6_subexp C r' + 2) + 11) * (20 * (M_T6_subexp C r' + 2) + 11) <
              (11 * (natSqrt (2 * r') + 1)) * (11 * (natSqrt (2 * r') + 1)) := by
            have h1 := Nat.mul_le_mul h481 h481
            have h2 := Nat.le_trans h1 (Nat.le_trans (hsq_b (bitLen r') hb31) (Nat.mul_le_mul_left 121 h2r_lb))
            have h3 := Nat.mul_lt_mul_of_pos_left h2r_lt (by decide : 0 < 121)
            have h4 : 121 * ((natSqrt (2 * r') + 1) * (natSqrt (2 * r') + 1)) =
                (11 * (natSqrt (2 * r') + 1)) * (11 * (natSqrt (2 * r') + 1)) := by
              rw [show (121 : Nat) = 11 * 11 by rfl]; ac_rfl
            omega
          apply Classical.byContradiction; intro hgt
          have hge : 11 * (natSqrt (2 * r') + 1) ≤ 20 * (M_T6_subexp C r' + 2) + 11 := by omega
          have := Nat.mul_le_mul hge hge
          omega
        have hquad20 : ∀ t : Nat, q ≤ t → (20 * t - 11 * (t - 1)) ^ 2 ≥ 20 ^ 2 * t + (20 ^ 2 / 40) * t := by
          intro t ht
          have hsub : 20 * t - 11 * (t - 1) = 9 * t + 11 := by
            rw [Nat.mul_sub_left_distrib, Nat.mul_one]; omega
          rw [hsub, Nat.pow_two]
          let u := t - 2
          have ht_eq : t = u + 2 := by omega
          rw [ht_eq]
          have hlin : 9 * (u + 2) + 11 = 9 * u + 29 := by omega
          rw [hlin, Nat.add_mul, Nat.mul_add, Nat.mul_add]
          have h20 : 20 ^ 2 = 400 := by decide
          have hdiv : 20 ^ 2 / 40 = 10 := by decide
          have a1 : 9 * u * 29 = 261 * u := by omega
          have a2 : 29 * (9 * u) = 261 * u := by omega
          have a3 : 29 * 29 = 841 := by decide
          rw [h20, hdiv]; omega
        have hsc := sqrt_scale_subexp_s27 q r' (M_T6_subexp C r' + 2) 11 20 hq2 (by omega) h20M hquad20 (by decide) (by decide)
        omega
      · have hr'_lt30 : r' < 2 ^ 30 := by omega
        have h29_val : 2 ^ 29 = 536870912 := by decide
        have hr'_ge29 : 2 ^ 29 ≤ r' := by omega
        have hbl30 : bitLen r' = 30 := by
          have h1 := bitLen_ge_of_pow2_le_s27 hr' hr'_ge29
          have h2 := bitLen_le_of_lt_pow2_s27 hr' hr'_lt30
          omega
        have hs_ge : 35304 ≤ natSqrt (2 * r') := natSqrt_le_iff_s27.mpr (by omega)
        have hM0_le : M_T6_subexp C r' + 2 ≤ 21880 := by
          unfold M_T6_subexp; rw [hbl30]
          have h1 : C * (30 + 1) ^ 2 ≤ 36 * (30 + 1) ^ 2 := Nat.mul_le_mul_right _ hC
          have h2 := nat_div_le_s27 (c := 19) (by omega : C * (30 + 1) ^ 2 + 30 + 19 ≤ 36 * (30 + 1) ^ 2 + 30 + 19)
          have h3 : (36 * (30 + 1) ^ 2 + 30 + 19) / 19 = 1823 := by decide
          omega
        by_cases hq2_eq : q = 2
        · subst hq2_eq
          have hbl31 : bitLen (2 * r') = 31 := by
            have h30_val : 2 ^ 30 = 1073741824 := by decide
            have h1 := bitLen_ge_of_pow2_le_s27 (k := 30) (by omega : 1 ≤ 2 * r') (by omega)
            have h2 := bitLen_le_of_lt_pow2_s27 (k := 31) (by omega : 1 ≤ 2 * r') (by
              have : 2 ^ 31 = 2 * 2 ^ 30 := by rw [Nat.pow_succ, Nat.mul_comm]
              omega)
            omega
          have hM_diff : 2 * (M_T6_subexp C r' + 2) ≤ (M_T6_subexp C (2 * r') + 2) + 20460 := by
            unfold M_T6_subexp; rw [hbl30, hbl31]
            have hchk : (List.range 37).all (fun c =>
                decide (2 * (2 + 12 * ((c * (30 + 1) ^ 2 + 30 + 19) / 19) + 2) ≤
                  (2 + 12 * ((c * (31 + 1) ^ 2 + 31 + 19) / 19) + 2) + 20460)) = true := by decide
            have hmem : C ∈ List.range 37 := List.mem_range.mpr (by omega)
            exact decide_eq_true_eq.mp (List.all_eq_true.mp hchk C hmem)
          have hsq_gap : natSqrt (2 * (2 * r')) + 20460 ≤ 2 * natSqrt (2 * r') := by
            let s := natSqrt (2 * r')
            have h2r_lt : 2 * r' < (s + 1) * (s + 1) := by
              have hsp := (natSqrt_spec (2 * r')).2; rw [Nat.pow_two] at hsp; exact hsp
            have h4r_lt : 2 * (2 * r') < 2 * ((s + 1) * (s + 1)) := by omega
            have hcomp : 2 * ((s + 1) * (s + 1)) ≤ (2 * s - 20460 + 1) * (2 * s - 20460 + 1) := by
              let d := s - 35304
              have hs_eq : s = d + 35304 := by omega
              rw [hs_eq]
              have hL1 : d + 35304 + 1 = d + 35305 := by omega
              have hR1 : 2 * (d + 35304) - 20460 + 1 = 2 * d + 50149 := by omega
              rw [hL1, hR1, Nat.add_mul d 35305, Nat.mul_add d, Nat.mul_add 35305,
                  Nat.add_mul (2 * d) 50149, Nat.mul_add (2 * d), Nat.mul_add 50149]
              have hdd : 2 * (d * d) ≤ 2 * d * (2 * d) := by
                have : 2 * d * (2 * d) = 4 * (d * d) := by
                  rw [Nat.mul_assoc, Nat.mul_left_comm d 2 d, ← Nat.mul_assoc, show (2 : Nat) * 2 = 4 by decide]
                omega
              have hc : 2 * (35305 * 35305) ≤ 50149 * 50149 := by decide
              have hl1 : d * 35305 = 35305 * d := Nat.mul_comm d 35305
              have hr1 : 2 * d * 50149 = 100298 * d := by omega
              have hr2 : 50149 * (2 * d) = 100298 * d := by omega
              omega
            apply Classical.byContradiction; intro hgt
            have hge : 2 * s - 20460 + 1 ≤ natSqrt (2 * (2 * r')) := by omega
            have hsp := natSqrt_le_iff_s27.mp hge
            omega
          omega
        · have hq3 : 3 ≤ q := by omega
          have h100M : 100 * (M_T6_subexp C r' + 2) ≤ 62 * natSqrt (2 * r') := by omega
          have hquad100 : ∀ t : Nat, q ≤ t → (100 * t - 62 * (t - 1)) ^ 2 ≥ 100 ^ 2 * t + (100 ^ 2 / 40) * t := by
            intro t ht
            have hsub : 100 * t - 62 * (t - 1) = 38 * t + 62 := by
              rw [Nat.mul_sub_left_distrib, Nat.mul_one]; omega
            rw [hsub, Nat.pow_two]
            let u := t - 3
            have ht_eq : t = u + 3 := by omega
            rw [ht_eq]
            have hlin : 38 * (u + 3) + 62 = 38 * u + 176 := by omega
            rw [hlin, Nat.add_mul, Nat.mul_add, Nat.mul_add]
            have h100 : 100 ^ 2 = 10000 := by decide
            have hdiv : 100 ^ 2 / 40 = 250 := by decide
            have a1 : 38 * u * 176 = 6688 * u := by omega
            have a2 : 176 * (38 * u) = 6688 * u := by omega
            have a3 : 176 * 176 = 30976 := by decide
            rw [h100, hdiv]; omega
          have hsc := sqrt_scale_subexp_s27 q r' (M_T6_subexp C r' + 2) 62 100 hq2 (by omega) h100M hquad100 (by decide) (by decide)
          omega

private theorem theorem_T6_subexp_prim {C : Nat} (hsub : Log23SubexpMeasure C) (hC : C ≤ 36)
    (h N r x0 : Nat) (hh : h ≤ H_T6_subexp C r) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hprim : ∀ i j, i < j → j < N → iterT i x0 ≠ iterT j x0)
    (hnb : InHammingBall h N r (parityWord N x0)) : False := by
  by_cases h2r : 2 * r ≤ N
  · exact cycle_ge_2r_exclusion N r x0 hr hrN h2r hcyc hodd hmin
  · by_cases hr_lt : r < 623217985
    · have hh1 : h ≤ H_T6_T1 r := by
        unfold H_T6_subexp at hh; simp only [hr_lt, ↓reduceIte] at hh
        exact Nat.le_trans hh (H_T6_le_H_T6_T1_below_s27 hr hr_lt)
      exact theorem_T6_hamming_unconditional_below h N r x0 hh1 hr hrN hcyc hodd hmin hnb (Or.inr hr_lt)
    · have hh2 : h ≤ natSqrt (2 * r) - (M_T6_subexp C r + 2) := by
        unfold H_T6_subexp at hh; simp only [hr_lt, ↓reduceIte] at hh; exact hh
      by_cases hh1 : h ≤ 1
      · rcases hnb with ⟨hlen, hones, s, hs, hdist⟩
        have hev := hammingDist_even_of_same_ones (parityWord N x0) (rotL s (dStar N r))
          (by rw [hlen, rotL_length, dStar_length])
          (by rw [hones, ones_rotL, dStar_ones N r (by omega) (by omega)])
        have hd0 : hammingDist (parityWord N x0) (rotL s (dStar N r)) = 0 := by omega
        have heq_w : parityWord N x0 = rotL s (dStar N r) :=
          hammingDist_eq_zero_s27 (parityWord N x0) (rotL s (dStar N r))
            (by rw [hlen, rotL_length, dStar_length]) hd0
        exact knight_no_nontrivial_high_cycle_unconditional N r x0 hr hrN hcyc hodd hmin ⟨s, hs, heq_w⟩
      · have hh_ge2 : 2 ≤ h := by omega
        have h3lt2 : 3 ^ r < 2 ^ N := hodd ▸ cycle_growth_bound hcyc (by omega)
        have hr_pow : 2 ^ 29 ≤ r := by
          have : 2 ^ 29 = 536870912 := by decide
          omega
        have hb_r30 : 30 ≤ bitLen r := bitLen_ge_of_pow2_le_s27 hr hr_pow
        have hN_bit : bitLen N ≤ bitLen r + 1 := by
          apply bitLen_le_of_lt_pow2_s27 (by omega)
          have hr_lt2 := ((bitLen_spec r).2 hr).2
          rw [Nat.pow_succ, Nat.mul_comm _ 2]; omega
        have hsq_M : (h + M_T6_subexp C r + 2) ^ 2 ≤ 2 * r := by
          have hM_lt : M_T6_subexp C r + 2 ≤ natSqrt (2 * r) := by
            apply natSqrt_le_iff_s27.mpr
            have h2r_lb : 2 ^ (bitLen r) ≤ 2 * r := by
              have h1 := ((bitLen_spec r).2 hr).1
              have : 2 ^ bitLen r = 2 * 2 ^ (bitLen r - 1) := by
                conv => lhs; rw [show bitLen r = (bitLen r - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
              omega
            have hM_le : M_T6_subexp C r + 2 ≤ 24 * (bitLen r + 1) ^ 2 := by
              dsimp [M_T6_subexp]
              have hCE : C * (bitLen r + 1) ^ 2 ≤ 36 * (bitLen r + 1) ^ 2 := Nat.mul_le_mul_right _ hC
              have hb2 : 30 * (bitLen r + 1) ≤ (bitLen r + 1) ^ 2 := by
                rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ (by omega)
              have hdiv_lt : (C * (bitLen r + 1) ^ 2 + bitLen r + 19) / 19 < 2 * (bitLen r + 1) ^ 2 := by
                apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 19)).mpr
                have : 2 * (bitLen r + 1) ^ 2 * 19 = 38 * (bitLen r + 1) ^ 2 := by
                  rw [show (38 : Nat) = 2 * 19 by rfl]; ac_rfl
                omega
              omega
            have hsq_le : ∀ b, 30 ≤ b → (24 * (b + 1) ^ 2) * (24 * (b + 1) ^ 2) ≤ 2 ^ b := by
              intro b hb
              induction b with
              | zero => omega
              | succ b ih =>
                by_cases h29 : b = 29
                · subst h29; decide
                · have hih := ih (by omega)
                  have hp2 : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ, Nat.mul_comm]
                  rw [hp2]
                  let U0 := 24 * (b + 1) ^ 2
                  let U1 := 24 * (b + 2) ^ 2
                  have e1 : (b + 2) ^ 2 = (b + 1) ^ 2 + 2 * (b + 1) + 1 := by
                    rw [Nat.pow_two, Nat.pow_two, show b + 2 = (b + 1) + 1 by omega,
                        Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
                  have hb2 : 30 * (b + 1) ≤ (b + 1) ^ 2 := by
                    rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ (by omega)
                  have hstep : 10 * U1 ≤ 11 * U0 := by dsimp [U0, U1]; rw [e1]; omega
                  have hmul := Nat.mul_le_mul hstep hstep
                  have h100 : 100 * (U1 * U1) ≤ 121 * (U0 * U0) := by
                    have eq1 : 10 * U1 * (10 * U1) = 100 * (U1 * U1) := by
                      rw [show (100 : Nat) = 10 * 10 by rfl]; ac_rfl
                    have eq2 : 11 * U0 * (11 * U0) = 121 * (U0 * U0) := by
                      rw [show (121 : Nat) = 11 * 11 by rfl]; ac_rfl
                    omega
                  change U1 * U1 ≤ 2 * 2 ^ b
                  change U0 * U0 ≤ 2 ^ b at hih
                  omega
            exact Nat.le_trans (Nat.mul_le_mul hM_le hM_le) (Nat.le_trans (hsq_le (bitLen r) hb_r30) h2r_lb)
          have hle : h + M_T6_subexp C r + 2 ≤ natSqrt (2 * r) := by omega
          rw [Nat.pow_two]
          exact Nat.le_trans (Nat.mul_le_mul hle hle) (by simpa [Nat.pow_two] using (natSqrt_spec (2 * r)).1)
        let L := (N - 2) / (h + 1)
        have hL1 : 1 ≤ L := by
          have hh_sq : h * h ≤ 2 * r := by
            have hle : h ≤ h + M_T6_subexp C r + 2 := by omega
            exact Nat.le_trans (Nat.mul_le_mul hle hle) (by simpa [Nat.pow_two] using hsq_M)
          have hlt_r : h + 1 ≤ N - 2 := by
            by_cases h1000 : h ≤ 1000
            · omega
            · have hm := Nat.mul_le_mul (by omega : 1000 ≤ h) (Nat.le_refl h)
              omega
          dsimp [L]; exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have hLN : L ≤ N := Nat.le_trans (Nat.div_le_self (N - 2) (h + 1)) (by omega)
        have hcomp_lt : cycComplexity (parityWord N x0) L < N := by
          have hc := cycComplexity_inHammingBall_le h N r L (parityWord N x0) hL1 hLN hr hrN hnb
          have hdm := Nat.div_add_mod (N - 2) (h + 1)
          have hmul : (h + 1) * L ≤ N - 2 := by dsimp [L]; omega
          omega
        have hdef := deficitMinus_inHammingBall_le h N r (parityWord N x0) hnb
        have hnot_cde : ¬(2 ^ (C * (bitLen N) ^ 2) * r * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ L) := by
          intro hgt
          have heq := theorem_CDE_subexp hsub N r x0 L (by omega) hr hrN hcyc hodd hprim hgt
          omega
        have h2L1 : 2 ^ (L + 1) ≤ 2 ^ (C * (bitLen r + 1) ^ 2 + bitLen r + 1) * 3 ^ (1 + h / 2) := by
          have h1 : 2 ^ L ≤ 2 ^ (C * (bitLen N) ^ 2) * r * 3 ^ (1 + h / 2) :=
            Nat.le_trans (Nat.le_of_not_lt hnot_cde)
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hdef))
          have h2 : 2 ^ (L + 1) ≤ 2 * (2 ^ (C * (bitLen N) ^ 2) * r * 3 ^ (1 + h / 2)) := by
            rw [Nat.pow_succ, Nat.mul_comm _ 2]; exact Nat.mul_le_mul_left 2 h1
          have hr_lt2 : r ≤ 2 ^ bitLen r := Nat.le_of_lt ((bitLen_spec r).2 hr).2
          have hpowC : 2 ^ (C * (bitLen N) ^ 2) ≤ 2 ^ (C * (bitLen r + 1) ^ 2) :=
            Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hN_bit 2))
          calc 2 ^ (L + 1) ≤ 2 * (2 ^ (C * (bitLen N) ^ 2) * r * 3 ^ (1 + h / 2)) := h2
            _ ≤ 2 * (2 ^ (C * (bitLen r + 1) ^ 2) * 2 ^ bitLen r * 3 ^ (1 + h / 2)) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul hpowC hr_lt2))
            _ = 2 ^ (C * (bitLen r + 1) ^ 2 + bitLen r + 1) * 3 ^ (1 + h / 2) := by
              conv => rhs; rw [Nat.pow_succ, Nat.pow_add]
              ac_rfl
        have hM_3 : 2 ^ (C * (bitLen r + 1) ^ 2 + bitLen r + 1) < 3 ^ (M_T6_subexp C r) := by
          let E := C * (bitLen r + 1) ^ 2 + bitLen r + 1
          let q := (E + 18) / 19
          have h19q : E ≤ 19 * q := by
            have := Nat.div_add_mod (E + 18) 19; have := Nat.mod_lt (E + 18) (by decide : 0 < 19)
            dsimp [q]; omega
          have hq1 : 1 ≤ q := by dsimp [q, E]; omega
          have hM_eq : M_T6_subexp C r = 2 + 12 * q := by
            dsimp [M_T6_subexp, q, E]
          rw [hM_eq]
          calc 2 ^ E ≤ 2 ^ (19 * q) := Nat.pow_le_pow_right (by decide) h19q
            _ = (2 ^ 19) ^ q := by rw [Nat.pow_mul]
            _ < (3 ^ 12) ^ q := nat_pow_lt_pow_left_s27 pow2_19_lt_pow3_12_s27 hq1
            _ = 3 ^ (12 * q) := (Nat.pow_mul 3 12 q).symm
            _ ≤ 3 ^ (2 + 12 * q) := Nat.pow_le_pow_right (by decide) (by omega)
        have hL_lt : 2 ^ (L + 1) < 3 ^ (M_T6_subexp C r + 1 + h / 2) := by
          calc 2 ^ (L + 1) ≤ 2 ^ (C * (bitLen r + 1) ^ 2 + bitLen r + 1) * 3 ^ (1 + h / 2) := h2L1
            _ < 3 ^ (M_T6_subexp C r) * 3 ^ (1 + h / 2) := Nat.mul_lt_mul_of_pos_right hM_3 (Nat.pow_pos (by decide))
            _ = 3 ^ (M_T6_subexp C r + 1 + h / 2) := by rw [← Nat.pow_add, Nat.add_assoc]
        have hN_le : N ≤ (h + 1) * (L + 1) + 1 := by
          have hdm := Nat.div_add_mod (N - 2) (h + 1)
          have hmod := Nat.mod_lt (N - 2) (by omega : 0 < h + 1)
          dsimp [L]; rw [Nat.mul_add, Nat.mul_one]; omega
        have h3_lt : 3 ^ r < 3 ^ (1 + (h + 1) * (M_T6_subexp C r + 1 + h / 2)) := by
          calc 3 ^ r < 2 ^ N := h3lt2
            _ ≤ 2 ^ ((h + 1) * (L + 1) + 1) := Nat.pow_le_pow_right (by decide) hN_le
            _ = 2 * (2 ^ (L + 1)) ^ (h + 1) := by rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_comm (h + 1), Nat.pow_mul]
            _ < 2 * (3 ^ (M_T6_subexp C r + 1 + h / 2)) ^ (h + 1) :=
              Nat.mul_lt_mul_of_pos_left (nat_pow_lt_pow_left_s27 hL_lt (by omega)) (by decide)
            _ < 3 * 3 ^ ((h + 1) * (M_T6_subexp C r + 1 + h / 2)) := by
              rw [← Nat.pow_mul, Nat.mul_comm _ (h + 1)]
              exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide))
            _ = 3 ^ (1 + (h + 1) * (M_T6_subexp C r + 1 + h / 2)) := by
              rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm]
        have hM1 : 1 ≤ M_T6_subexp C r := by dsimp [M_T6_subexp]; omega
        have hquad_exp : 2 * (1 + (h + 1) * (M_T6_subexp C r + 1 + h / 2)) ≤ (h + M_T6_subexp C r + 2) ^ 2 := by
          let M := M_T6_subexp C r
          have h2h : 2 * (M + 1 + h / 2) ≤ h + 2 * M + 2 := by omega
          have h1 : 2 * ((h + 1) * (M + 1 + h / 2)) ≤ (h + 1) * (h + 2 * M + 2) := by
            have := Nat.mul_le_mul_left (h + 1) h2h
            have he : 2 * ((h + 1) * (M + 1 + h / 2)) = (h + 1) * (2 * (M + 1 + h / 2)) := by ac_rfl
            omega
          have h2 : (h + 1) * (h + 2 * M + 2) + 2 ≤ (h + M + 2) ^ 2 := by
            rw [Nat.pow_two]
            have e1 : (h + 1) * (h + 2 * M + 2) = h * h + 2 * (h * M) + 3 * h + 2 * M + 2 := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul]
              have a0 : h * (2 * M) = 2 * (h * M) := by ac_rfl
              omega
            have e2 : (h + M + 2) * (h + M + 2) = h * h + 2 * (h * M) + 4 * h + M * M + 4 * M + 4 := by
              rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
                  Nat.mul_add, Nat.mul_add]
              have a1 : M * h = h * M := Nat.mul_comm M h
              have a2 : 2 * h = h * 2 := Nat.mul_comm 2 h
              have a3 : 2 * M = M * 2 := Nat.mul_comm 2 M
              omega
            have hMsq : 1 ≤ M * M := Nat.mul_le_mul hM1 hM1
            omega
          change 2 * (1 + (h + 1) * (M + 1 + h / 2)) ≤ (h + M + 2) ^ 2
          omega
        have hexp_le : 1 + (h + 1) * (M_T6_subexp C r + 1 + h / 2) ≤ r := by omega
        exact Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide : 1 ≤ 3) hexp_le) h3_lt

/-- **Theorem T6 Seamless `√(2r)` Downgrade — All Nontrivial Cycles (`theorem_T6_subexp`)**:
    Under `Log23SubexpMeasure C` (`C ≤ 36`), NO nontrivial positive-integer `T`-cycle (primitive
    or non-primitive!) lies in `InHammingBall h N r (parityWord N x0)` with `h ≤ H_T6_subexp C r`. -/
theorem theorem_T6_subexp {C : Nat} (hsub : Log23SubexpMeasure C) (hC : C ≤ 36)
    (h N r x0 : Nat) (hh : h ≤ H_T6_subexp C r) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hnb : InHammingBall h N r (parityWord N x0)) : False := by
  obtain ⟨p, r', q, hr', hr'p, hq, hN_eq, hr_eq, hcyc', hodd', hprim', hpw_eq⟩ :=
    cycle_minimal_period_reduction_s21 N r x0 hr hrN hcyc hodd
  have hp1 : 1 ≤ p := by omega
  have hnb_rep : InHammingBall h (q * p) (q * r') (repeatWord q (parityWord p x0)) := by
    rw [← hN_eq, ← hr_eq, ← hpw_eq]; exact hnb
  obtain ⟨hp_rad, hq_hp, hnb'⟩ :=
    hammingBall_minimal_period_reduction_scaled h q p r' (parityWord p x0) hq hp1 hr' hr'p
      (parityWord_length p x0) (by rw [ones_parityWord, hodd']) hnb_rep
  have hsc := H_T6_subexp_nonprimitive_scaling C q r' hsub.1 hC hq hr'
  have hq_le : q * hp_rad ≤ q * H_T6_subexp C r' := by
    rw [hr_eq] at hh; exact Nat.le_trans hq_hp (Nat.le_trans hh hsc)
  have hhp_le : hp_rad ≤ H_T6_subexp C r' := Nat.le_of_mul_le_mul_left hq_le (by omega)
  have hmin' : ∀ j < p, 2 ≤ iterT j x0 := fun j hj =>
    hmin j (Nat.lt_of_lt_of_le hj (by rw [hN_eq]; exact Nat.le_mul_of_pos_left p hq))
  exact theorem_T6_subexp_prim hsub hC hp_rad p r' x0 hhp_le hr' hr'p hcyc' hodd' hmin' hprim' hnb'

/-- **Permanent Breakdown of Positive-Entropy `F_A(Y_16)` under ANY `Log23SubexpMeasure C`
    (`theorem_familyA_Y16_subexp_breakdown`, Tier 1)**:
    For EVERY `C ≥ 1` and EVERY `(N, r)` on the tight critical line `3^r < 2^N < 2 * 3^r`
    with `bitLen N ≥ 38` (or for ALL `N ≥ 2` whenever `C ≥ 18`), any window length `L`
    satisfying the subexponential CDE threshold `2^(C * (bitLen N)^2) * r * 9 < 2^L`
    forces the `F_A(Y_16)` complexity envelope to strictly exceed `N`. -/
theorem theorem_familyA_Y16_subexp_breakdown (C N r L : Nat)
    (hC : 1 ≤ C) (hr : 1 ≤ r) (hrN : r < N) (h3lt2 : 3 ^ r < 2 ^ N) (h23 : 2 ^ N < 2 * 3 ^ r)
    (hL_cde : 2 ^ (C * (bitLen N) ^ 2) * r * 9 < 2 ^ L)
    (hreg : 38 ≤ bitLen N ∨ 18 ≤ C) :
    let m := Nat.min r (N - r)
    let ell := (L * m + N - 1) / N + 1
    N < (L + 3) * (16 * 2 ^ ((ell + 15) / 16) + ell + 14) := by
  intro m ell
  have hL_ge : C * (bitLen N) ^ 2 + 1 ≤ L := by
    have hpow_lt : 2 ^ (C * (bitLen N) ^ 2) < 2 ^ L :=
      Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega : 0 < r * 9))
        (by rwa [Nat.mul_assoc] at hL_cde)
    apply Classical.byContradiction; intro hle
    exact Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : L ≤ C * (bitLen N) ^ 2)) hpow_lt
  have hN_lt : N < 2 ^ (bitLen N) := ((bitLen_spec N).2 (by omega)).2
  have hgr := growth_3r_2N_s27 N r hr h3lt2
  have hN_le2r : N ≤ 2 * r := by
    apply Classical.byContradiction; intro hgt
    have h1 : 2 ^ (2 * r + 1) ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 * 3 ^ r < 2 ^ (2 * r + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.pow_mul]
      exact Nat.mul_lt_mul_of_pos_left (nat_pow_lt_pow_left_s27 (by decide : 3 < 2 ^ 2) hr) (by decide)
    omega
  have hm3 : N ≤ 3 * m := by
    dsimp [m]; rw [nat_min_def_s27]; split <;> omega
  have hell_ge : L / 3 ≤ ell := by
    have h1 : L * N ≤ 3 * (L * m) := by
      have hlm := Nat.mul_le_mul_left L hm3
      have heq : 3 * (L * m) = L * (3 * m) := by ac_rfl
      omega
    have h2 : L / 3 * N ≤ L * m := by
      have hdm := Nat.div_add_mod L 3
      have h3 : 3 * (L / 3) ≤ L := by omega
      have hmul := Nat.mul_le_mul_right N h3
      have e1 : 3 * (L / 3 * N) = 3 * (L / 3) * N := by ac_rfl
      omega
    have hdiv : L / 3 ≤ (L * m) / N := (Nat.le_div_iff_mul_le (by omega)).mpr h2
    have hmono : (L * m) / N ≤ (L * m + N - 1) / N := nat_div_le_s27 (by omega)
    dsimp [ell]; omega
  have h16_pow : 16 * 2 ^ ((ell + 15) / 16) = 2 ^ (4 + (ell + 15) / 16) := by
    rw [Nat.pow_add]
  rcases hreg with hb38 | hC18
  · have hL_lb : (bitLen N) ^ 2 ≤ L := by
      have h1 := Nat.mul_le_mul_right ((bitLen N) ^ 2) hC
      rw [Nat.one_mul] at h1
      omega
    have hL3_ge : 2 ^ 10 ≤ L + 3 := by
      have : 38 * 38 ≤ (bitLen N) ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hb38 hb38
      omega
    have hexp : bitLen N ≤ 14 + (ell + 15) / 16 := by
      have hquad_pos : 48 * (bitLen N - 14) ≤ (bitLen N) ^ 2 := by
        rw [Nat.pow_two]
        have h2 : bitLen N * bitLen N = (bitLen N - 24) * (bitLen N - 24) + 48 * bitLen N - 576 := by
          have : bitLen N = (bitLen N - 24) + 24 := by omega
          conv => lhs; rw [this, Nat.add_mul, Nat.mul_add, Nat.mul_add]
          omega
        omega
      have hdiv3 : 16 * (bitLen N - 14) ≤ L / 3 := by
        have := Nat.div_add_mod L 3; have := Nat.mod_lt L (by decide : 0 < 3); omega
      have hdiv16 : bitLen N - 14 ≤ (ell + 15) / 16 := by
        have := Nat.div_add_mod (ell + 15) 16; have := Nat.mod_lt (ell + 15) (by decide : 0 < 16); omega
      omega
    calc N < 2 ^ (bitLen N) := hN_lt
      _ ≤ 2 ^ (14 + (ell + 15) / 16) := Nat.pow_le_pow_right (by decide) hexp
      _ = 2 ^ 10 * 2 ^ (4 + (ell + 15) / 16) := by
        rw [← Nat.pow_add, show 10 + (4 + (ell + 15) / 16) = 14 + (ell + 15) / 16 by omega]
      _ ≤ (L + 3) * (16 * 2 ^ ((ell + 15) / 16)) := by rw [← h16_pow]; exact Nat.mul_le_mul_right _ hL3_ge
      _ ≤ (L + 3) * (16 * 2 ^ ((ell + 15) / 16) + ell + 14) := Nat.mul_le_mul_left _ (by omega)
  · have hL_lb : 18 * (bitLen N) ^ 2 ≤ L :=
      Nat.le_trans (Nat.mul_le_mul_right ((bitLen N) ^ 2) hC18) (by omega)
    have hb2 : 2 ≤ bitLen N := bitLen_ge_of_pow2_le_s27 (by omega) (by omega : 2 ^ 1 ≤ N)
    have hL3_ge : 2 ^ 6 ≤ L + 3 := by
      have : 4 ≤ (bitLen N) ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hb2 hb2
      omega
    have hexp : bitLen N ≤ 10 + (ell + 15) / 16 := by
      by_cases hb10 : bitLen N ≤ 10
      · omega
      · have hquad_pos : 48 * (bitLen N - 10) ≤ 18 * (bitLen N) ^ 2 := by
          have : 11 * bitLen N ≤ (bitLen N) ^ 2 := by
            rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ (by omega)
          omega
        have hdiv3 : 16 * (bitLen N - 10) ≤ L / 3 := by
          have := Nat.div_add_mod L 3; have := Nat.mod_lt L (by decide : 0 < 3); omega
        have hdiv16 : bitLen N - 10 ≤ (ell + 15) / 16 := by
          have := Nat.div_add_mod (ell + 15) 16; have := Nat.mod_lt (ell + 15) (by decide : 0 < 16); omega
        omega
    calc N < 2 ^ (bitLen N) := hN_lt
      _ ≤ 2 ^ (10 + (ell + 15) / 16) := Nat.pow_le_pow_right (by decide) hexp
      _ = 2 ^ 6 * 2 ^ (4 + (ell + 15) / 16) := by
        rw [← Nat.pow_add, show 6 + (4 + (ell + 15) / 16) = 10 + (ell + 15) / 16 by omega]
      _ ≤ (L + 3) * (16 * 2 ^ ((ell + 15) / 16)) := by rw [← h16_pow]; exact Nat.mul_le_mul_right _ hL3_ge
      _ ≤ (L + 3) * (16 * 2 ^ ((ell + 15) / 16) + ell + 14) := Nat.mul_le_mul_left _ (by omega)

-- ============================================================
-- Part IV: Obstruction 4(5) Pure-Integer Small-Deviation Upper Bound
--   and Closed `2^(-Theta(N^(1/3)))` CDE Capability Ceiling
-- ============================================================

private theorem list_sum_map_le_of_nodup_subset_s27 {α : Type} [DecidableEq α]
    (xs ys : List α) (f : α → Nat) (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) :
    (xs.map f).sum ≤ (ys.map f).sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ ys := hsub a (List.mem_cons_self _ _)
    have hrest : ∀ z ∈ rest, z ∈ ys.erase a := fun z hz =>
      (List.mem_erase_of_ne (fun heq => hnd.1 (by rw [← heq]; exact hz))).mpr (hsub z (List.mem_cons_of_mem _ hz))
    have hih := ih (ys.erase a) hnd.2 hrest
    have her : ∀ l : List α, a ∈ l → (l.map f).sum = f a + ((l.erase a).map f).sum := by
      intro l hl; induction l with
      | nil => simp at hl
      | cons y tl ihl =>
        by_cases hy : y = a
        · subst hy; simp [List.erase_cons_head]
        · have hne : (y == a) = false := beq_false_of_ne hy
          have htl : a ∈ tl := by rcases List.mem_cons.mp hl with rfl | h; exact absurd rfl hy; exact h
          simp only [List.erase_cons, hne, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
          rw [ihl htl]; omega
    rw [her ys ha]; simp only [List.map_cons, List.sum_cons]; omega

private theorem list_sum_append_nat_s27 (l1 l2 : List Nat) : (l1 ++ l2).sum = l1.sum + l2.sum := by
  induction l1 with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append, List.sum_cons, ih]; omega

private theorem list_sum_flatMap_nat_s27 {α β : Type} (l : List α) (F : α → List β) (f : β → Nat) :
    ((l.flatMap F).map f).sum = (l.map (fun x => ((F x).map f).sum)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_append, list_sum_append_nat_s27, List.map_cons, List.sum_cons, ih]

private theorem sum_allBoolLists_by_ones_s27 (m : Nat) (g : Nat → Nat) :
    ((allBoolLists m).map (fun u => g (ones u))).sum =
      ((List.range (m + 1)).map (fun s => binCoeff m s * g s)).sum := by
  have hrange_succ : ∀ k, List.range (k + 1) = 0 :: (List.range k).map (· + 1) := fun k =>
    List.ext_getElem (by simp) (fun i _ _ => by cases i <;> simp)
  induction m generalizing g with
  | zero =>
    rw [show List.range 1 = [0] by rfl]
    simp [allBoolLists, ones, binCoeff_zero_s27]
  | succ m ih =>
    simp only [allBoolLists, List.map_append, list_sum_append_nat_s27, List.map_map]
    have hF : ((allBoolLists m).map ((fun u => g (ones u)) ∘ (false :: ·))).sum =
        ((allBoolLists m).map (fun u => g (ones u))).sum := rfl
    have hT : ((allBoolLists m).map ((fun u => g (ones u)) ∘ (true :: ·))).sum =
        ((allBoolLists m).map (fun u => g (ones u + 1))).sum := rfl
    rw [hF, hT, ih g, ih (fun s => g (s + 1))]
    conv => rhs; rw [hrange_succ (m + 1), List.map_cons, List.sum_cons, List.map_map]
    conv => lhs; arg 1; rw [hrange_succ m, List.map_cons, List.sum_cons, List.map_map]
    have h0 : binCoeff (m + 1) 0 * g 0 = binCoeff m 0 * g 0 := by simp [binCoeff_zero_s27]
    have htail : ((List.range m).map ((fun s => binCoeff m s * g s) ∘ (· + 1))).sum +
        ((List.range (m + 1)).map (fun s => binCoeff m s * g (s + 1))).sum =
        ((List.range (m + 1)).map ((fun s => binCoeff (m + 1) s * g s) ∘ (· + 1))).sum := by
      have hpad : ((List.range m).map ((fun s => binCoeff m s * g s) ∘ (· + 1))).sum =
          ((List.range (m + 1)).map (fun s => binCoeff m (s + 1) * g (s + 1))).sum := by
        rw [List.range_succ, List.map_append, list_sum_append_nat_s27]
        simp [Function.comp_def, binCoeff_of_lt_s27 m (m + 1) (Nat.lt_succ_self m)]
      rw [hpad, ← list_sum_map_add_nat_s27]
      congr 1; apply List.map_congr_left; intro s _
      simp only [Function.comp_def, binCoeff, Nat.add_mul]; omega
    rw [h0]; omega

/-- Exact unimodal peak bound for `binomW_s27 N r (N - r)` at `s = r` (all `N ≥ 2, 1 ≤ r < N`). -/
private theorem binomW_unimodal_peak_s27 (N r : Nat) (_hN : 2 ≤ N) (_hr : 1 ≤ r) (hrN : r < N) :
    N ^ N ≤ (N + 1) * (binCoeff N r * r ^ r * (N - r) ^ (N - r)) := by
  let Q0 := N - r
  have hQ0_pos : 1 ≤ Q0 := by omega
  have hD_eq : r + Q0 = N := by dsimp [Q0]; omega
  have hbin_step : ∀ m k, (k + 1) * binCoeff m (k + 1) = (m - k) * binCoeff m k := by
    intro m
    induction m with
    | zero => intro k; simp [binCoeff]
    | succ m ih =>
      intro k
      cases k with
      | zero =>
        simp only [binCoeff_zero_s27, Nat.one_mul, Nat.sub_zero, Nat.mul_one]
        have h1 : ∀ n, binCoeff n 1 = n := by
          intro n; induction n with
          | zero => rfl
          | succ n ihn => simp [binCoeff, binCoeff_zero_s27, ihn]; omega
        simpa using h1 (m + 1)
      | succ k' =>
        simp only [binCoeff]
        have h1 := ih k'
        have h2 := ih (k' + 1)
        by_cases hlt : k' + 1 ≤ m
        · have heq : m + 1 - (k' + 1) = (m - (k' + 1)) + 1 := by omega
          have heq2 : m - k' = (m - (k' + 1)) + 1 := by omega
          rw [Nat.mul_add, Nat.mul_add]
          have hsub : (k' + 1 + 1) * binCoeff m (k' + 1) = (k' + 1) * binCoeff m (k' + 1) + binCoeff m (k' + 1) := by
            rw [Nat.add_mul, Nat.one_mul]
          rw [hsub, h1, h2, heq, heq2, Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul]
          omega
        · have hlt2 : m < k' + 1 := by omega
          rw [binCoeff_of_lt_s27 m (k' + 1) hlt2, binCoeff_of_lt_s27 m (k' + 2) (by omega)]
          by_cases heq : m = k'
          · subst heq; simp [binCoeff_of_lt_s27 m (m + 1) (Nat.lt_succ_self m)]
          · rw [binCoeff_of_lt_s27 m k' (by omega)]; simp
  have hstep_rel : ∀ s, s < N →
      (s + 1) * Q0 * binomW_s27 N r Q0 (s + 1) = (N - s) * r * binomW_s27 N r Q0 s := by
    intro s hsN
    unfold binomW_s27
    have h1 := hbin_step N s
    have hpP : r ^ (s + 1) = r * r ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpQ : Q0 ^ (N - s) = Q0 * Q0 ^ (N - (s + 1)) := by
      conv => lhs; rw [show N - s = (N - (s + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    calc (s + 1) * Q0 * (binCoeff N (s + 1) * r ^ (s + 1) * Q0 ^ (N - (s + 1)))
        = ((s + 1) * binCoeff N (s + 1)) * r * r ^ s * (Q0 * Q0 ^ (N - (s + 1))) := by rw [hpP]; ac_rfl
      _ = ((N - s) * binCoeff N s) * r * r ^ s * Q0 ^ (N - s) := by rw [h1, ← hpQ]
      _ = (N - s) * r * (binCoeff N s * r ^ s * Q0 ^ (N - s)) := by ac_rfl
  have hinc : ∀ s, s < r → binomW_s27 N r Q0 s ≤ binomW_s27 N r Q0 (s + 1) := by
    intro s hsr
    have hcmp : (s + 1) * Q0 ≤ (N - s) * r := by
      have e1 : (s + 1) * N = (s + 1) * r + (s + 1) * Q0 := by rw [← hD_eq, Nat.mul_add]
      have e2 : (N + 1) * r = (s + 1) * r + (N - s) * r := by rw [← Nat.add_mul]; congr 1; omega
      have h1 : (s + 1) * N ≤ r * N := Nat.mul_le_mul_right N (by omega)
      have h2 : r * N ≤ (N + 1) * r := by rw [Nat.mul_comm r N, Nat.add_mul, Nat.one_mul]; omega
      omega
    have hmul : (s + 1) * Q0 * binomW_s27 N r Q0 s ≤ (s + 1) * Q0 * binomW_s27 N r Q0 (s + 1) := by
      rw [hstep_rel s (by omega)]; exact Nat.mul_le_mul_right _ hcmp
    exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (by omega) hQ0_pos)
  have hdec : ∀ s, r ≤ s → s < N → binomW_s27 N r Q0 (s + 1) ≤ binomW_s27 N r Q0 s := by
    intro s hge hsN
    have hcmp : (N - s) * r ≤ (s + 1) * Q0 := by
      have e1 : (s + 1) * N = (s + 1) * r + (s + 1) * Q0 := by rw [← hD_eq, Nat.mul_add]
      have e2 : (N + 1) * r = (s + 1) * r + (N - s) * r := by rw [← Nat.add_mul]; congr 1; omega
      have h1 : (N + 1) * r < (r + 1) * N := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm N r]; omega
      have h2 : (r + 1) * N ≤ (s + 1) * N := Nat.mul_le_mul_right N (by omega)
      omega
    have hmul : (s + 1) * Q0 * binomW_s27 N r Q0 (s + 1) ≤ (s + 1) * Q0 * binomW_s27 N r Q0 s := by
      rw [hstep_rel s hsN]; exact Nat.mul_le_mul_right _ hcmp
    exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (by omega) hQ0_pos)
  have hmode : ∀ s ≤ N, binomW_s27 N r Q0 s ≤ binomW_s27 N r Q0 r := by
    intro s hsN
    by_cases hle : s ≤ r
    · suffices h : ∀ d, d ≤ r → binomW_s27 N r Q0 (r - d) ≤ binomW_s27 N r Q0 r by
        simpa [show r - (r - s) = s by omega] using h (r - s) (by omega)
      intro d; induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        exact Nat.le_trans (by simpa [show r - (d + 1) + 1 = r - d by omega] using hinc (r - (d + 1)) (by omega)) (ih (by omega))
    · suffices h : ∀ d, r + d ≤ N → binomW_s27 N r Q0 (r + d) ≤ binomW_s27 N r Q0 r by
        simpa [show r + (s - r) = s by omega] using h (s - r) (by omega)
      intro d; induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        exact Nat.le_trans (hdec (r + d) (by omega) (by omega)) (ih (by omega))
  have hsum_nat : ((List.range (N + 1)).map (binomW_s27 N r Q0)).sum = N ^ N := by
    have hI := (binomW_central_moments_s27 N r Q0).1
    have hcast : (((List.range (N + 1)).map (binomW_s27 N r Q0)).sum : Int) =
        ((List.range (N + 1)).map (fun s => (binomW_s27 N r Q0 s : Int))).sum := by
      suffices ∀ l : List Nat, ((l.map (binomW_s27 N r Q0)).sum : Int) =
          (l.map (fun s => (binomW_s27 N r Q0 s : Int))).sum from this _
      intro l; induction l with | nil => simp | cons a tl ih => simp [ih]
    rw [← hcast] at hI
    have hDcast : ((r : Int) + (Q0 : Int)) ^ N = ((N ^ N : Nat) : Int) := by
      rw [show (r : Int) + (Q0 : Int) = (N : Int) by omega]; exact_mod_cast rfl
    rw [hDcast] at hI
    exact_mod_cast hI
  rw [← hsum_nat]
  have hle := list_sum_map_le_nat_s27 (List.range (N + 1)) (binomW_s27 N r Q0)
    (fun _ => binomW_s27 N r Q0 r) (fun s hs => hmode s (by have := List.mem_range.mp hs; omega))
  rwa [list_sum_map_const_nat_s27, List.length_range] at hle

/-- Single-block 4th-moment Paley–Zygmund small-deviation bound:
    for balanced weights `3*r ≤ 2*N ∧ N ≤ 3*r` and block length `M = 9*Δ^2`,
    at most `11/12` of the binomial weight `N^M` stays inside `|N*s - M*r| ≤ N*Δ`. -/
private theorem binomW_small_dev_block_s27 (N r Δ : Nat)
    (hN : 2 ≤ N) (hr : 1 ≤ r) (hrN : r < N)
    (hbal_hi : 3 * r ≤ 2 * N) (hbal_lo : N ≤ 3 * r) (hΔ : 1 ≤ Δ) :
    let M := 9 * Δ ^ 2
    let inB : Nat → Bool := fun s => decide (M * r ≤ N * s + N * Δ ∧ N * s ≤ M * r + N * Δ)
    12 * (((List.range (M + 1)).filter inB).map (binomW_s27 M r (N - r))).sum ≤ 11 * N ^ M := by
  intro M inB
  let P := r
  let Q0 := N - r
  have hD_eq : P + Q0 = N := by dsimp [P, Q0]; omega
  have hQ0_pos : 1 ≤ Q0 := by dsimp [Q0]; omega
  have hM_pos : 1 ≤ M := by
    have : 1 ≤ Δ ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hΔ hΔ
    dsimp [M]; omega
  let DI : Int := (P : Int) + (Q0 : Int)
  have hDI_eq : DI = (N : Int) := by dsimp [DI, P, Q0]; omega
  let y : Nat → Int := fun s => DI * (s : Int) - (M : Int) * (P : Int)
  let T : Int := (N : Int) * (Δ : Int)
  have h2N2_le_9PQ : 2 * (N : Int) ^ 2 ≤ 9 * (P : Int) * (Q0 : Int) := by
    have hfac : 0 ≤ (2 * (N : Int) - 3 * (P : Int)) * (3 * (P : Int) - (N : Int)) :=
      Int.mul_nonneg (by dsimp [P]; omega) (by dsimp [P]; omega)
    have hexp : (2 * (N : Int) - 3 * (P : Int)) * (3 * (P : Int) - (N : Int)) =
        9 * (P : Int) * (Q0 : Int) - 2 * (N : Int) ^ 2 := by
      have hQ : (Q0 : Int) = (N : Int) - (P : Int) := by dsimp [P, Q0]; omega
      rw [hQ, int_pow_two_s27, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
      have a1 : 2 * (N : Int) * (3 * (P : Int)) = 6 * ((P : Int) * (N : Int)) := by ac_rfl
      have a2 : 2 * (N : Int) * (N : Int) = 2 * ((N : Int) * (N : Int)) := by ac_rfl
      have a3 : 3 * (P : Int) * (3 * (P : Int)) = 9 * ((P : Int) * (P : Int)) := by ac_rfl
      have a4 : 3 * (P : Int) * (N : Int) = 3 * ((P : Int) * (N : Int)) := by ac_rfl
      have a5 : 9 * (P : Int) * (N : Int) = 9 * ((P : Int) * (N : Int)) := by ac_rfl
      have a6 : 9 * (P : Int) * (P : Int) = 9 * ((P : Int) * (P : Int)) := by ac_rfl
      rw [a1, a2, a3, a4, a5, a6]; omega
    omega
  have h6PQ : DI ^ 2 ≤ 6 * (P : Int) * (Q0 : Int) := by
    rw [hDI_eq]
    have hnn : 0 ≤ (P : Int) * (Q0 : Int) := Int.mul_nonneg (Int.ofNat_nonneg P) (Int.ofNat_nonneg Q0)
    have e6 : 6 * (P : Int) * (Q0 : Int) = 6 * ((P : Int) * (Q0 : Int)) := by ac_rfl
    have e9 : 9 * (P : Int) * (Q0 : Int) = 9 * ((P : Int) * (Q0 : Int)) := by ac_rfl
    omega
  obtain ⟨hm0, _, hm2, hm4⟩ := binomW_central_moments_s27 M P Q0
  let V : Int := (M : Int) * (P : Int) * (Q0 : Int)
  have hV_pos : 0 < V := Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
  have hDM_pos : 0 < DI ^ M := by rw [hDI_eq]; exact int_pow_pos_s27 (by omega) M
  have h2T2_le_V : 2 * T ^ 2 ≤ V := by
    have h9V : 18 * T ^ 2 ≤ 9 * V := by
      have hT2 : T ^ 2 = (N : Int) ^ 2 * ((Δ : Int) ^ 2) := by
        dsimp [T]; rw [int_pow_two_s27, int_pow_two_s27, int_pow_two_s27]; ac_rfl
      have hM_cast : (M : Int) = 9 * ((Δ : Int) ^ 2) := by
        dsimp [M]; rw [Int.natCast_mul, Int.natCast_pow]; rfl
      have hΔ2_nn : (0 : Int) ≤ (Δ : Int) ^ 2 := by rw [int_pow_two_s27]; exact int_mul_self_nonneg_s27 (Δ : Int)
      have hmul := Int.mul_le_mul_of_nonneg_right h2N2_le_9PQ hΔ2_nn
      have hL : 2 * (N : Int) ^ 2 * (Δ : Int) ^ 2 = 2 * T ^ 2 := by rw [hT2]; ac_rfl
      have hR : 9 * (P : Int) * (Q0 : Int) * (Δ : Int) ^ 2 = V := by
        dsimp [V]; rw [hM_cast]; ac_rfl
      omega
    omega
  let M4 := ((List.range (M + 1)).map (fun s => (binomW_s27 M P Q0 s : Int) * (y s) ^ 4)).sum
  have hM4_le : M4 ≤ 3 * V ^ 2 * DI ^ M := by
    have hM4_eq : M4 = V * ((3 * (M : Int) - 6) * (P : Int) * (Q0 : Int) + DI ^ 2) * DI ^ M := hm4
    rw [hM4_eq]
    have hinner : (3 * (M : Int) - 6) * (P : Int) * (Q0 : Int) + DI ^ 2 ≤ 3 * V := by
      dsimp [V]; rw [Int.sub_mul, Int.sub_mul]
      have e1 : 3 * (M : Int) * (P : Int) * (Q0 : Int) = 3 * ((M : Int) * (P : Int) * (Q0 : Int)) := by ac_rfl
      omega
    have hfac := Int.mul_le_mul_of_nonneg_left hinner (Int.le_of_lt hV_pos)
    have hmul := Int.mul_le_mul_of_nonneg_right hfac (Int.le_of_lt hDM_pos)
    have hre : V * (3 * V) * DI ^ M = 3 * V ^ 2 * DI ^ M := by rw [int_pow_two_s27]; ac_rfl
    omega
  have hfilter_split : ∀ (l : List Nat) (p : Nat → Bool) (f : Nat → Int),
      (l.map f).sum = ((l.filter p).map f).sum + ((l.filter (fun s => !(p s))).map f).sum := by
    intro l p f; induction l with
    | nil => simp
    | cons a rest ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases hpa : p a <;> simp [ih] <;> omega
  let lIn := (List.range (M + 1)).filter inB
  let lOut := (List.range (M + 1)).filter (fun s => !(inB s))
  let W_in : Int := (lIn.map (fun s => (binomW_s27 M P Q0 s : Int))).sum
  let W_out : Int := (lOut.map (fun s => (binomW_s27 M P Q0 s : Int))).sum
  let S_in2 : Int := (lIn.map (fun s => (binomW_s27 M P Q0 s : Int) * (y s) ^ 2)).sum
  let S_out2 : Int := (lOut.map (fun s => (binomW_s27 M P Q0 s : Int) * (y s) ^ 2)).sum
  have hW_sum : W_in + W_out = DI ^ M := by
    have := hfilter_split (List.range (M + 1)) inB (fun s => (binomW_s27 M P Q0 s : Int))
    dsimp [W_in, W_out, lIn, lOut, DI] at *; omega
  have hS2_sum : S_in2 + S_out2 = V * DI ^ M := by
    have := hfilter_split (List.range (M + 1)) inB (fun s => (binomW_s27 M P Q0 s : Int) * (y s) ^ 2)
    dsimp [S_in2, S_out2, lIn, lOut, y, DI, V] at *; omega
  have hW_in_le : W_in ≤ DI ^ M := by
    have hW_out_nn : 0 ≤ W_out := by
      have h0 := list_sum_map_le_int_s27 lOut (fun _ => (0 : Int)) (fun s => (binomW_s27 M P Q0 s : Int))
        (fun s _ => Int.ofNat_nonneg _)
      have hz : (lOut.map (fun _ => (0 : Int))).sum = 0 := by
        suffices ∀ l : List Nat, (l.map (fun _ => (0 : Int))).sum = 0 from this _
        intro l; induction l with | nil => simp | cons _ tl ih => simp [ih]
      dsimp [W_out]; omega
    omega
  have hS_in2_le : S_in2 ≤ T ^ 2 * DI ^ M := by
    have hterm : ∀ s ∈ lIn, (binomW_s27 M P Q0 s : Int) * (y s) ^ 2 ≤ T ^ 2 * (binomW_s27 M P Q0 s : Int) := by
      intro s hs
      have hin := decide_eq_true_eq.mp (List.mem_filter.mp hs).2
      have hy_lo : -T ≤ y s := by dsimp [y, T, P]; rw [hDI_eq]; omega
      have hy_hi : y s ≤ T := by dsimp [y, T, P]; rw [hDI_eq]; omega
      have hy2 : (y s) ^ 2 ≤ T ^ 2 := by
        have hfac : 0 ≤ (T - y s) * (T + y s) := Int.mul_nonneg (by omega) (by omega)
        have hexp : (T - y s) * (T + y s) = T ^ 2 - (y s) ^ 2 := by
          rw [int_pow_two_s27, int_pow_two_s27, Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm (y s) T]; omega
        omega
      rw [Int.mul_comm (T ^ 2)]
      exact Int.mul_le_mul_of_nonneg_left hy2 (Int.ofNat_nonneg _)
    have hsum := list_sum_map_le_int_s27 lIn _ _ hterm
    rw [list_sum_map_mul_left_int_s27] at hsum
    have hT2_nn : 0 ≤ T ^ 2 := by rw [int_pow_two_s27]; exact int_mul_self_nonneg_s27 T
    exact Int.le_trans hsum (Int.mul_le_mul_of_nonneg_left hW_in_le hT2_nn)
  have h2S_out2 : V * DI ^ M ≤ 2 * S_out2 := by
    have h1 : 2 * S_in2 ≤ 2 * (T ^ 2 * DI ^ M) := by omega
    have h2 : 2 * (T ^ 2 * DI ^ M) = (2 * T ^ 2) * DI ^ M := by ac_rfl
    have h3 : (2 * T ^ 2) * DI ^ M ≤ V * DI ^ M := Int.mul_le_mul_of_nonneg_right h2T2_le_V (Int.le_of_lt hDM_pos)
    omega
  have hM4_out_le : (lOut.map (fun s => (binomW_s27 M P Q0 s : Int) * (y s) ^ 4)).sum ≤ M4 := by
    have hsp := hfilter_split (List.range (M + 1)) inB (fun s => (binomW_s27 M P Q0 s : Int) * (y s) ^ 4)
    have hin_nn : 0 ≤ (lIn.map (fun s => (binomW_s27 M P Q0 s : Int) * (y s) ^ 4)).sum := by
      have h0 := list_sum_map_le_int_s27 lIn (fun _ => (0 : Int)) (fun s => (binomW_s27 M P Q0 s : Int) * (y s) ^ 4)
        (fun s _ => Int.mul_nonneg (Int.ofNat_nonneg _) (by rw [int_pow_four_s27]; exact int_mul_self_nonneg_s27 _))
      have hz : (lIn.map (fun _ => (0 : Int))).sum = 0 := by
        suffices ∀ l : List Nat, (l.map (fun _ => (0 : Int))).sum = 0 from this _
        intro l; induction l with | nil => simp | cons _ tl ih => simp [ih]
      omega
    dsimp [M4, lIn, lOut] at hsp hin_nn ⊢; omega
  have hcs : S_out2 ^ 2 ≤ W_out * (3 * V ^ 2 * DI ^ M) := by
    have h := weighted_cs_int_s27 lOut (fun s => (binomW_s27 M P Q0 s : Int)) (fun _ => 1) (fun s => (y s) ^ 2)
      (fun s _ => Int.ofNat_nonneg _)
    have eL : lOut.map (fun s => (binomW_s27 M P Q0 s : Int) * 1 * (y s) ^ 2) =
        lOut.map (fun s => (binomW_s27 M P Q0 s : Int) * (y s) ^ 2) :=
      List.map_congr_left fun s _ => by rw [Int.mul_one]
    have eR1 : lOut.map (fun s => (binomW_s27 M P Q0 s : Int) * (1 : Int) ^ 2) =
        lOut.map (fun s => (binomW_s27 M P Q0 s : Int)) :=
      List.map_congr_left fun s _ => by rw [int_pow_two_s27, Int.mul_one, Int.mul_one]
    have eR2 : lOut.map (fun s => (binomW_s27 M P Q0 s : Int) * ((y s) ^ 2) ^ 2) =
        lOut.map (fun s => (binomW_s27 M P Q0 s : Int) * (y s) ^ 4) :=
      List.map_congr_left fun s _ => by
        rw [int_pow_two_s27 ((y s) ^ 2), int_pow_two_s27 (y s), int_pow_four_s27 (y s)]
    rw [eL, eR1, eR2] at h
    have hW_out_nn : 0 ≤ W_out := by
      have h0 := list_sum_map_le_int_s27 lOut (fun _ => (0 : Int)) (fun s => (binomW_s27 M P Q0 s : Int))
        (fun s _ => Int.ofNat_nonneg _)
      have hz : (lOut.map (fun _ => (0 : Int))).sum = 0 := by
        suffices ∀ l : List Nat, (l.map (fun _ => (0 : Int))).sum = 0 from this _
        intro l; induction l with | nil => simp | cons _ tl ih => simp [ih]
      dsimp [W_out]; omega
    exact Int.le_trans h (Int.mul_le_mul_of_nonneg_left (Int.le_trans hM4_out_le hM4_le) hW_out_nn)
  have h12W_out : DI ^ M ≤ 12 * W_out := by
    have hsq1 : (V * DI ^ M) ^ 2 ≤ (2 * S_out2) ^ 2 := by
      rw [int_pow_two_s27, int_pow_two_s27]
      have hV_DM_nn : 0 ≤ V * DI ^ M := Int.le_of_lt (Int.mul_pos hV_pos hDM_pos)
      exact Int.mul_le_mul h2S_out2 h2S_out2 hV_DM_nn (by omega)
    have hsq2 : (2 * S_out2) ^ 2 = 4 * S_out2 ^ 2 := by
      rw [int_pow_two_s27, int_pow_two_s27]; ac_rfl
    have hchain : (V ^ 2 * DI ^ M) * DI ^ M ≤ (V ^ 2 * DI ^ M) * (12 * W_out) := by
      have eL : (V ^ 2 * DI ^ M) * DI ^ M = (V * DI ^ M) ^ 2 := by
        rw [int_pow_two_s27, int_pow_two_s27]; ac_rfl
      have eR : (V ^ 2 * DI ^ M) * (12 * W_out) = 4 * (W_out * (3 * V ^ 2 * DI ^ M)) := by
        rw [show (12 : Int) = 4 * 3 by rfl]; ac_rfl
      rw [eL, eR]; omega
    have hpos_fac : 0 < V ^ 2 * DI ^ M :=
      Int.mul_pos (by rw [int_pow_two_s27]; exact Int.mul_pos hV_pos hV_pos) hDM_pos
    apply Classical.byContradiction; intro hgt
    have hlt : 12 * W_out < DI ^ M := by omega
    have := Int.mul_lt_mul_of_pos_left hlt hpos_fac
    omega
  have h12W_in : 12 * W_in ≤ 11 * DI ^ M := by omega
  have hW_in_cast : (((lIn.map (binomW_s27 M P Q0)).sum : Nat) : Int) = W_in := by
    dsimp [W_in]
    suffices ∀ l : List Nat, ((l.map (binomW_s27 M P Q0)).sum : Int) =
        (l.map (fun s => (binomW_s27 M P Q0 s : Int))).sum from this _
    intro l; induction l with | nil => simp | cons a tl ih => simp [ih]
  have hD_cast : ((N ^ M : Nat) : Int) = DI ^ M := by rw [hDI_eq]; exact_mod_cast rfl
  have hfinal : ((12 * (lIn.map (binomW_s27 M P Q0)).sum : Nat) : Int) ≤ ((11 * N ^ M : Nat) : Int) := by
    rw [Int.natCast_mul, Int.natCast_mul, hW_in_cast, hD_cast]; exact h12W_in
  exact_mod_cast hfinal

private def repConcat_s27 : Nat → List (List Bool) → List (List Bool) → List (List Bool)
  | 0, _, T => T
  | k + 1, B, T => B.flatMap (fun u => (repConcat_s27 k B T).map (u ++ ·))

private def wWord_s27 (N r : Nat) (w : List Bool) : Nat :=
  r ^ ones w * (N - r) ^ (w.length - ones w)

private theorem wWord_append_s27 (N r : Nat) (u v : List Bool) :
    wWord_s27 N r (u ++ v) = wWord_s27 N r u * wWord_s27 N r v := by
  unfold wWord_s27
  have hu : ones u ≤ u.length := ones_le_length u
  have hv : ones v ≤ v.length := ones_le_length v
  rw [ones_append_s27, List.length_append, Nat.pow_add,
      show u.length + v.length - (ones u + ones v) = (u.length - ones u) + (v.length - ones v) by omega,
      Nat.pow_add]
  ac_rfl

private theorem repConcat_wWord_sum_s27 (N r : Nat) (k : Nat) (B T : List (List Bool)) :
    ((repConcat_s27 k B T).map (wWord_s27 N r)).sum =
      (B.map (wWord_s27 N r)).sum ^ k * (T.map (wWord_s27 N r)).sum := by
  induction k with
  | zero => simp [repConcat_s27]
  | succ k ih =>
    simp only [repConcat_s27, list_sum_flatMap_nat_s27, List.map_map]
    have hmap : B.map (fun u => ((repConcat_s27 k B T).map (wWord_s27 N r ∘ (u ++ ·))).sum) =
        B.map (fun u => wWord_s27 N r u * ((repConcat_s27 k B T).map (wWord_s27 N r)).sum) := by
      apply List.map_congr_left; intro u _
      have heq : (repConcat_s27 k B T).map (wWord_s27 N r ∘ (u ++ ·)) =
          (repConcat_s27 k B T).map (fun v => wWord_s27 N r u * wWord_s27 N r v) :=
        List.map_congr_left fun v _ => wWord_append_s27 N r u v
      rw [heq, list_sum_map_mul_left_nat_s27]
    rw [hmap, ih]
    have hcomm : (B.map (fun u => wWord_s27 N r u * ((B.map (wWord_s27 N r)).sum ^ k * (T.map (wWord_s27 N r)).sum))).sum =
        ((B.map (wWord_s27 N r)).sum ^ k * (T.map (wWord_s27 N r)).sum) * (B.map (wWord_s27 N r)).sum := by
      rw [← list_sum_map_mul_left_nat_s27 ((B.map (wWord_s27 N r)).sum ^ k * (T.map (wWord_s27 N r)).sum) B]
      congr 1; apply List.map_congr_left; intro u _; exact Nat.mul_comm _ _
    rw [hcomm, Nat.pow_succ]; ac_rfl

private theorem mem_repConcat_s27 (k M R : Nat) (B T : List (List Bool)) (W : List Bool)
    (hlen : W.length = k * M + R)
    (hblk : ∀ j < k, (W.drop (j * M)).take M ∈ B)
    (htail : W.drop (k * M) ∈ T) :
    W ∈ repConcat_s27 k B T := by
  induction k generalizing W with
  | zero =>
    simp only [Nat.zero_mul, List.drop_zero] at htail
    simpa [repConcat_s27] using htail
  | succ k ih =>
    simp only [repConcat_s27, List.mem_flatMap, List.mem_map]
    refine ⟨W.take M, ?_, W.drop M, ?_, List.take_append_drop M W⟩
    · simpa [Nat.zero_mul, List.drop_zero] using hblk 0 (by omega)
    · apply ih (W.drop M)
      · rw [List.length_drop, hlen, Nat.succ_mul]; omega
      · intro j hj
        have hdrop : ((W.drop M).drop (j * M)).take M = (W.drop ((j + 1) * M)).take M := by
          rw [List.drop_drop, show M + j * M = (j + 1) * M by rw [Nat.succ_mul, Nat.add_comm]]
        rw [hdrop]; exact hblk (j + 1) (by omega)
      · rw [List.drop_drop, show M + k * M = (k + 1) * M by rw [Nat.succ_mul, Nat.add_comm]]
        exact htail

/-- **Obstruction 4(5a): Pure-Integer Small-Deviation Corridor Upper Bound
    (`nogo32_small_deviation_corridor_bound`, Tier 1)**:
    For every `N ≥ 2`, `1 ≤ r < N` with balanced weights `3*r ≤ 2*N ∧ N ≤ 3*r`, and every `Δ ≥ 1`,
    the fixed-weight words with `deficitMinus W ≤ Δ` satisfy
    `12^(N / (9 * Δ^2)) * |{W ∈ D_{N,r} : deficitMinus W ≤ Δ}| ≤ 11^(N / (9 * Δ^2)) * (N + 1) * binCoeff N r`. -/
theorem nogo32_small_deviation_corridor_bound (N r Δ : Nat)
    (hN : 2 ≤ N) (hr : 1 ≤ r) (hrN : r < N)
    (hbal_hi : 3 * r ≤ 2 * N) (hbal_lo : N ≤ 3 * r) (hΔ : 1 ≤ Δ) :
    let good := (fixedWeightWords N r).filter (fun W => decide (deficitMinus W ≤ Δ))
    12 ^ (N / (9 * Δ ^ 2)) * good.length ≤ 11 ^ (N / (9 * Δ ^ 2)) * (N + 1) * binCoeff N r := by
  intro good
  let M := 9 * Δ ^ 2
  let K := N / M
  let R := N % M
  have hM_pos : 1 ≤ M := by
    have : 1 ≤ Δ ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hΔ hΔ
    dsimp [M]; omega
  have hN_eq : N = K * M + R := by
    have := Nat.div_add_mod N M; rw [Nat.mul_comm] at this; exact this.symm
  by_cases hK0 : K = 0
  · change 12 ^ K * good.length ≤ 11 ^ K * (N + 1) * binCoeff N r
    simp only [hK0, Nat.pow_zero, Nat.one_mul]
    have h1 : good.length ≤ (fixedWeightWords N r).length := List.length_filter_le _ _
    rw [fixedWeightWords_length] at h1
    have h2 : binCoeff N r ≤ (N + 1) * binCoeff N r := Nat.le_mul_of_pos_left _ (by omega)
    omega
  · let inB : Nat → Bool := fun s => decide (M * r ≤ N * s + N * Δ ∧ N * s ≤ M * r + N * Δ)
    let goodBlocks := (allBoolLists M).filter (fun u => inB (ones u))
    have hsub : ∀ W ∈ good, W ∈ repConcat_s27 K goodBlocks (allBoolLists R) := by
      intro W hW
      rcases List.mem_filter.mp hW with ⟨hFW, hdef_b⟩
      obtain ⟨hW_len, hW_ones⟩ := (fixedWeightWords_mem_iff_s27 N r W).mp hFW
      have hdef : deficitMinus W ≤ Δ := decide_eq_true_eq.mp hdef_b
      apply mem_repConcat_s27 K M R goodBlocks (allBoolLists R) W (by omega)
      · intro j hj
        have hjm_le : j * M + M ≤ N := by
          have : (j + 1) * M ≤ K * M := Nat.mul_le_mul_right M (by omega)
          rw [Nat.succ_mul] at this; omega
        have hrot_take : (rotL (j * M) W).take M = (W.drop (j * M)).take M := by
          unfold rotL
          simp only [show W.length ≠ 0 by omega, ↓reduceIte]
          rw [Nat.mod_eq_of_lt (by omega : j * M < W.length),
              List.take_append_of_le_length (by rw [List.length_drop]; omega)]
        have hdm := deficitMinus_spec W (by omega) (j * M) (by omega) M (by omega)
        have hdp := deficitPlus_spec W (by omega) (j * M) (by omega) M (by omega)
        rw [deficitPlus_eq_deficitMinus] at hdp
        rw [hW_len, hW_ones, hrot_take] at hdm hdp
        have hblen : ((W.drop (j * M)).take M).length = M := by
          simp only [List.length_take, List.length_drop]; omega
        refine List.mem_filter.mpr ⟨(allBoolLists_mem_iff_s27 M _).mpr hblen, decide_eq_true_eq.mpr ⟨?_, ?_⟩⟩
        · rw [Nat.mul_add] at hdm
          have : N * deficitMinus W ≤ N * Δ := Nat.mul_le_mul_left N hdef
          omega
        · have : N * deficitMinus W ≤ N * Δ := Nat.mul_le_mul_left N hdef
          omega
      · exact (allBoolLists_mem_iff_s27 R _).mpr (by rw [List.length_drop, hW_len]; omega)
    have hnd : good.Nodup := (fixedWeightWords_nodup_s27 N r).filter _
    have hsum_le := list_sum_map_le_of_nodup_subset_s27 good (repConcat_s27 K goodBlocks (allBoolLists R))
      (wWord_s27 N r) hnd hsub
    have hLHS : (good.map (wWord_s27 N r)).sum = good.length * (r ^ r * (N - r) ^ (N - r)) := by
      have hconst : good.map (wWord_s27 N r) = good.map (fun _ => r ^ r * (N - r) ^ (N - r)) := by
        apply List.map_congr_left; intro W hW
        obtain ⟨hW_len, hW_ones⟩ := (fixedWeightWords_mem_iff_s27 N r W).mp (List.mem_filter.mp hW).1
        unfold wWord_s27; rw [hW_len, hW_ones]
      rw [hconst, list_sum_map_const_nat_s27]
    have hGB_sum : (goodBlocks.map (wWord_s27 N r)).sum =
        (((List.range (M + 1)).filter inB).map (binomW_s27 M r (N - r))).sum := by
      have hfilt_eq : ∀ {α : Type} (l : List α) (p : α → Bool) (f : α → Nat),
          ((l.filter p).map f).sum = (l.map (fun x => if p x then f x else 0)).sum := by
        intro α l p f; induction l with
        | nil => simp
        | cons a tl ih =>
          simp only [List.filter_cons, List.map_cons, List.sum_cons]
          cases p a <;> simp [ih]
      have hL1 : (goodBlocks.map (wWord_s27 N r)).sum =
          ((allBoolLists M).map (fun u => if inB (ones u) then r ^ ones u * (N - r) ^ (M - ones u) else 0)).sum := by
        dsimp [goodBlocks]; rw [hfilt_eq]
        congr 1; apply List.map_congr_left; intro u hu
        have hlen := (allBoolLists_mem_iff_s27 M u).mp hu
        unfold wWord_s27; rw [hlen]
      rw [hL1, sum_allBoolLists_by_ones_s27 M (fun s => if inB s then r ^ s * (N - r) ^ (M - s) else 0), hfilt_eq]
      congr 1; apply List.map_congr_left; intro s _
      cases inB s <;> simp [binomW_s27, Nat.mul_assoc]
    have hTail_sum : ((allBoolLists R).map (wWord_s27 N r)).sum = N ^ R := by
      have hL1 : ((allBoolLists R).map (wWord_s27 N r)).sum =
          ((allBoolLists R).map (fun u => r ^ ones u * (N - r) ^ (R - ones u))).sum := by
        congr 1; apply List.map_congr_left; intro u hu
        have hlen := (allBoolLists_mem_iff_s27 R u).mp hu
        unfold wWord_s27; rw [hlen]
      rw [hL1, sum_allBoolLists_by_ones_s27 R (fun s => r ^ s * (N - r) ^ (R - s))]
      have hI := (binomW_central_moments_s27 R r (N - r)).1
      have hcast : (((List.range (R + 1)).map (fun s => binCoeff R s * (r ^ s * (N - r) ^ (R - s)))).sum : Int) =
          ((List.range (R + 1)).map (fun s => (binomW_s27 R r (N - r) s : Int))).sum := by
        suffices ∀ l : List Nat, ((l.map (fun s => binCoeff R s * (r ^ s * (N - r) ^ (R - s)))).sum : Int) =
            (l.map (fun s => (binomW_s27 R r (N - r) s : Int))).sum from this _
        intro l; induction l with
        | nil => simp
        | cons a tl ih => simp [binomW_s27, Nat.mul_assoc, ih]
      rw [← hcast] at hI
      have hDcast : ((r : Int) + ((N - r : Nat) : Int)) ^ R = ((N ^ R : Nat) : Int) := by
        rw [show (r : Int) + ((N - r : Nat) : Int) = (N : Int) by omega]; exact_mod_cast rfl
      rw [hDcast] at hI
      exact_mod_cast hI
    rw [hLHS, repConcat_wWord_sum_s27, hGB_sum, hTail_sum] at hsum_le
    have hblk_12 := binomW_small_dev_block_s27 N r Δ hN hr hrN hbal_hi hbal_lo hΔ
    let W_in := (((List.range (M + 1)).filter inB).map (binomW_s27 M r (N - r))).sum
    have h12K : 12 ^ K * W_in ^ K ≤ 11 ^ K * (N ^ M) ^ K := by
      rw [← Nat.mul_pow, ← Nat.mul_pow]
      exact Nat.pow_le_pow_left hblk_12 K
    have hNMK : (N ^ M) ^ K * N ^ R = N ^ N := by
      rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm M K, ← hN_eq]
    have hchain : (12 ^ K * good.length) * (r ^ r * (N - r) ^ (N - r)) ≤
        (11 ^ K * (N + 1) * binCoeff N r) * (r ^ r * (N - r) ^ (N - r)) := by
      calc (12 ^ K * good.length) * (r ^ r * (N - r) ^ (N - r))
          = 12 ^ K * (good.length * (r ^ r * (N - r) ^ (N - r))) := by ac_rfl
        _ ≤ 12 ^ K * (W_in ^ K * N ^ R) := Nat.mul_le_mul_left _ hsum_le
        _ = (12 ^ K * W_in ^ K) * N ^ R := by ac_rfl
        _ ≤ (11 ^ K * (N ^ M) ^ K) * N ^ R := Nat.mul_le_mul_right _ h12K
        _ = 11 ^ K * ((N ^ M) ^ K * N ^ R) := by ac_rfl
        _ = 11 ^ K * N ^ N := by rw [hNMK]
        _ ≤ 11 ^ K * ((N + 1) * (binCoeff N r * r ^ r * (N - r) ^ (N - r))) :=
            Nat.mul_le_mul_left _ (binomW_unimodal_peak_s27 N r hN hr hrN)
        _ = (11 ^ K * (N + 1) * binCoeff N r) * (r ^ r * (N - r) ^ (N - r)) := by ac_rfl
    have hpos : 0 < r ^ r * (N - r) ^ (N - r) :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    rw [Nat.mul_comm (12 ^ K * good.length), Nat.mul_comm (11 ^ K * (N + 1) * binCoeff N r)] at hchain
    exact Nat.le_of_mul_le_mul_left hchain hpos

private theorem cycComplexity_mono_s27 (W : List Bool) {L1 L2 : Nat} (hL : L1 ≤ L2) :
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

/-- Boolean decision predicate for ideal (`F = 1`) CDE reachability of a length-`N` word `W`:
    checks whether some window length `L ∈ {1, ..., 2*N}` satisfies
    `3^(deficitMinus W) < 2^L ∧ cycComplexity W L < N`. -/
def cdeReachableBool (N : Nat) (W : List Bool) : Bool :=
  (List.range (2 * N + 1)).any (fun L =>
    decide (1 ≤ L ∧ 3 ^ deficitMinus W < 2 ^ L ∧ cycComplexity W L < N))

/-- Exact equivalence between `cdeReachableBool N W = true` and unbounded existential
    ideal (`F = 1`) CDE reachability `∃ L ≥ 1, 3^(deficitMinus W) < 2^L ∧ cycComplexity W L < N`. -/
theorem cdeReachableBool_iff (N : Nat) (W : List Bool) (hN : 1 ≤ N) (hW : W.length = N) :
    cdeReachableBool N W = true ↔
      ∃ L : Nat, 1 ≤ L ∧ 3 ^ deficitMinus W < 2 ^ L ∧ cycComplexity W L < N := by
  unfold cdeReachableBool
  rw [List.any_eq_true]
  constructor
  · rintro ⟨L, _, hL⟩
    exact ⟨L, decide_eq_true_eq.mp hL⟩
  · rintro ⟨L, hL1, h32, hcyc⟩
    by_cases hL2N : L ≤ 2 * N
    · exact ⟨L, List.mem_range.mpr (by omega), decide_eq_true_eq.mpr ⟨hL1, h32, hcyc⟩⟩
    · refine ⟨2 * N, List.mem_range.mpr (by omega), decide_eq_true_eq.mpr ⟨by omega, ?_, ?_⟩⟩
      · have hdef_le : deficitMinus W ≤ N := by
          rw [← hW]
          apply deficitMinus_le_of_spec W (by omega) W.length
          intro s _ i hi
          have ho : ones W ≤ W.length := ones_le_length W
          have h1 : i * ones W ≤ W.length * W.length := Nat.mul_le_mul hi ho
          rw [Nat.mul_add]; omega
        have h3N_lt : 3 ^ N < 2 ^ (2 * N) := by
          rw [Nat.pow_mul]
          exact nat_pow_lt_pow_left_s27 (by decide : 3 < 2 ^ 2) hN
        exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 1 ≤ 3) hdef_le) h3N_lt
      · exact Nat.lt_of_le_of_lt (cycComplexity_mono_s27 W (by omega)) hcyc

/-- **Obstruction 4(5b): Closed `2^(-Theta(N^(1/3)))` CDE Capability Ceiling
    (`nogo32_cde_cube_root_ceiling`, Tier 1)**:
    For every `N ≥ 27` and balanced critical-strip weight `1 ≤ r < N`, `3*r ≤ 2*N ∧ N ≤ 3*r`,
    even under an idealized `F = 1` oracle and across ALL window lengths `L ≥ 1`,
    the entire CDE-reachable subset of `D_{N,r}` has density bounded by `2^(-Omega(N^(1/3)))`:
    `2^(natCbrt N / 81) * |{W ∈ D_{N,r} : cdeReachableBool N W}| ≤ (N * (N - 1) / 2 + 1) * (N + 1) * binCoeff N r`. -/
theorem nogo32_cde_cube_root_ceiling (N r : Nat)
    (hN : 27 ≤ N) (hr : 1 ≤ r) (hrN : r < N)
    (hbal_hi : 3 * r ≤ 2 * N) (hbal_lo : N ≤ 3 * r) :
    let reachable := (fixedWeightWords N r).filter (cdeReachableBool N)
    2 ^ (natCbrt N / 81) * reachable.length ≤
      (N * (N - 1) / 2 + 1) * (N + 1) * binCoeff N r := by
  intro reachable
  let K0 := natCbrt N
  have hK3 : 3 ≤ K0 := by
    have hsp := (natCbrt_spec N).2
    apply Classical.byContradiction; intro hlt
    have hcub : (K0 + 1) ^ 3 ≤ 3 ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h27 : 3 ^ 3 = 27 := by decide
    dsimp [K0] at hcub; omega
  have hK3_le : K0 ^ 3 ≤ N := (natCbrt_spec N).1
  have h2K0 : 2 * K0 ≤ N := by
    have h9 : 9 * K0 ≤ K0 ^ 3 := by
      rw [Nat.pow_succ, Nat.pow_two]
      have : 9 ≤ K0 * K0 := Nat.mul_le_mul hK3 hK3
      have := Nat.mul_le_mul_right K0 this; omega
    omega
  let S1 := (fixedWeightWords N r).filter (fun W => decide (deficitMinus W ≤ K0))
  let S2 := (fixedWeightWords N r).filter (fun W => decide (cycComplexity W K0 < N))
  have hsub : ∀ W ∈ reachable, W ∈ S1 ++ S2 := by
    intro W hW
    rcases List.mem_filter.mp hW with ⟨hFW, hreach⟩
    obtain ⟨hW_len, _⟩ := (fixedWeightWords_mem_iff_s27 N r W).mp hFW
    obtain ⟨L, hL1, h32, hcyc⟩ := (cdeReachableBool_iff N W (by omega) hW_len).mp hreach
    by_cases hdef : deficitMinus W ≤ K0
    · exact List.mem_append_left S2 (List.mem_filter.mpr ⟨hFW, decide_eq_true_eq.mpr hdef⟩)
    · have hK0_lt_L : K0 ≤ L := by
        apply Classical.byContradiction; intro hgt
        have h1 : 2 ^ L ≤ 3 ^ L := Nat.pow_le_pow_left (by decide : 2 ≤ 3) L
        have h2 : 3 ^ L ≤ 3 ^ deficitMinus W := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega)
        omega
      have hcyc_K0 : cycComplexity W K0 < N :=
        Nat.lt_of_le_of_lt (cycComplexity_mono_s27 W hK0_lt_L) hcyc
      exact List.mem_append_right S1 (List.mem_filter.mpr ⟨hFW, decide_eq_true_eq.mpr hcyc_K0⟩)
  have hlen_split : reachable.length ≤ S1.length + S2.length := by
    have hnd : reachable.Nodup := (fixedWeightWords_nodup_s27 N r).filter _
    have hle := nodup_length_le_of_subset reachable (S1 ++ S2) hnd hsub
    rwa [List.length_append] at hle
  let e := K0 / 81
  have hS1_bd : 2 ^ e * S1.length ≤ (N + 1) * binCoeff N r := by
    have hsd := nogo32_small_deviation_corridor_bound N r K0 (by omega) hr hrN hbal_hi hbal_lo (by omega)
    let m := N / (9 * K0 ^ 2)
    have h9e_le_m : 9 * e ≤ m := by
      have hmul_le : (9 * e) * (9 * K0 ^ 2) ≤ N := by
        have h81 : 81 * e ≤ K0 := Nat.mul_div_le K0 81
        have h1 : (9 * e) * (9 * K0 ^ 2) = (81 * e) * K0 ^ 2 := by rw [show (81 : Nat) = 9 * 9 by rfl]; ac_rfl
        have h2 : K0 * K0 ^ 2 = K0 ^ 3 := by rw [Nat.pow_succ K0 2, Nat.mul_comm]
        rw [h1]; exact Nat.le_trans (Nat.mul_le_mul_right (K0 ^ 2) h81) (by rw [h2]; exact hK3_le)
      have hpos : 0 < 9 * K0 ^ 2 := by
        have : 1 ≤ K0 ^ 2 := Nat.pow_pos (by omega); omega
      exact (Nat.le_div_iff_mul_le hpos).mpr hmul_le
    have h2_11_12 : 2 ^ e * 11 ^ m ≤ 12 ^ m := by
      have hbase : 2 * 11 ^ 9 ≤ 12 ^ 9 := by decide
      have hpow : (2 * 11 ^ 9) ^ e ≤ (12 ^ 9) ^ e := Nat.pow_le_pow_left hbase e
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpow
      have hrem : 11 ^ (m - 9 * e) ≤ 12 ^ (m - 9 * e) := Nat.pow_le_pow_left (by decide) _
      have hmul := Nat.mul_le_mul hpow hrem
      have hL : 2 ^ e * 11 ^ (9 * e) * 11 ^ (m - 9 * e) = 2 ^ e * 11 ^ m := by
        rw [Nat.mul_assoc, ← Nat.pow_add, show 9 * e + (m - 9 * e) = m by omega]
      have hR : 12 ^ (9 * e) * 12 ^ (m - 9 * e) = 12 ^ m := by
        rw [← Nat.pow_add, show 9 * e + (m - 9 * e) = m by omega]
      omega
    have hmul : 12 ^ m * (2 ^ e * S1.length) ≤ 12 ^ m * ((N + 1) * binCoeff N r) := by
      calc 12 ^ m * (2 ^ e * S1.length)
          = 2 ^ e * (12 ^ m * S1.length) := by ac_rfl
        _ ≤ 2 ^ e * (11 ^ m * (N + 1) * binCoeff N r) := Nat.mul_le_mul_left _ hsd
        _ = (2 ^ e * 11 ^ m) * ((N + 1) * binCoeff N r) := by ac_rfl
        _ ≤ 12 ^ m * ((N + 1) * binCoeff N r) := Nat.mul_le_mul_right _ h2_11_12
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide : 0 < 12))
  have hS2_bd : 2 ^ e * S2.length ≤ (N * (N - 1) / 2) * (N + 1) * binCoeff N r := by
    obtain ⟨_, hbad_mem, hbad_bd⟩ := cde_counting_bound_r N r K0 (by omega) h2K0 hr hrN
    let badR := (allBoolLists N).filter (fun W => decide (ones W = r ∧ cycComplexity W K0 < N))
    have hS2_le_bad : S2.length ≤ badR.length := by
      apply nodup_length_le_of_subset S2 badR ((fixedWeightWords_nodup_s27 N r).filter _)
      intro W hW
      rcases List.mem_filter.mp hW with ⟨hFW, hcyc⟩
      obtain ⟨hW_len, hW_ones⟩ := (fixedWeightWords_mem_iff_s27 N r W).mp hFW
      exact (hbad_mem W).mpr ⟨hW_len, hW_ones, decide_eq_true_eq.mp hcyc⟩
    let Mmax := Nat.max r (N - r)
    have h3M_le_2N : 3 * Mmax ≤ 2 * N := by
      dsimp [Mmax]
      rw [show Nat.max r (N - r) = if r ≤ N - r then N - r else r from rfl]
      split <;> omega
    have h2e_M : 2 ^ e * Mmax ^ K0 ≤ N ^ K0 := by
      have h2e_le_K0 : 2 * e ≤ K0 := by
        have := Nat.mul_div_le K0 81; dsimp [e]; omega
      have h2e_2_3 : 2 ^ e * 2 ^ K0 ≤ 3 ^ K0 := by
        have hbase : 2 * 2 ^ 2 ≤ 3 ^ 2 := by decide
        have hpow := Nat.pow_le_pow_left hbase e
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpow
        have hrem : 2 ^ (K0 - 2 * e) ≤ 3 ^ (K0 - 2 * e) := Nat.pow_le_pow_left (by decide) _
        have hmul := Nat.mul_le_mul hpow hrem
        have hL : 2 ^ e * 2 ^ (2 * e) * 2 ^ (K0 - 2 * e) = 2 ^ e * 2 ^ K0 := by
          rw [Nat.mul_assoc, ← Nat.pow_add, show 2 * e + (K0 - 2 * e) = K0 by omega]
        have hR : 3 ^ (2 * e) * 3 ^ (K0 - 2 * e) = 3 ^ K0 := by
          rw [← Nat.pow_add, show 2 * e + (K0 - 2 * e) = K0 by omega]
        omega
      have h3K : 3 ^ K0 * (2 ^ e * Mmax ^ K0) ≤ 3 ^ K0 * N ^ K0 := by
        calc 3 ^ K0 * (2 ^ e * Mmax ^ K0)
            = 2 ^ e * (3 * Mmax) ^ K0 := by rw [Nat.mul_pow]; ac_rfl
          _ ≤ 2 ^ e * (2 * N) ^ K0 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3M_le_2N K0)
          _ = (2 ^ e * 2 ^ K0) * N ^ K0 := by rw [Nat.mul_pow]; ac_rfl
          _ ≤ 3 ^ K0 * N ^ K0 := Nat.mul_le_mul_right _ h2e_2_3
      exact Nat.le_of_mul_le_mul_left h3K (Nat.pow_pos (by decide : 0 < 3))
    have hmul : (2 ^ e * S2.length) * N ^ K0 ≤ ((N * (N - 1) / 2) * (N + 1) * binCoeff N r) * N ^ K0 := by
      calc (2 ^ e * S2.length) * N ^ K0
          ≤ (2 ^ e * badR.length) * N ^ K0 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hS2_le_bad)
        _ = 2 ^ e * (badR.length * N ^ K0) := by ac_rfl
        _ ≤ 2 ^ e * ((N * (N - 1) / 2) * (N + 1) * binCoeff N r * Mmax ^ K0) := Nat.mul_le_mul_left _ hbad_bd
        _ = ((N * (N - 1) / 2) * (N + 1) * binCoeff N r) * (2 ^ e * Mmax ^ K0) := by ac_rfl
        _ ≤ ((N * (N - 1) / 2) * (N + 1) * binCoeff N r) * N ^ K0 := Nat.mul_le_mul_left _ h2e_M
    rw [Nat.mul_comm (2 ^ e * S2.length), Nat.mul_comm ((N * (N - 1) / 2) * (N + 1) * binCoeff N r)] at hmul
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by omega : 0 < N))
  have hsum : 2 ^ e * reachable.length ≤ 2 ^ e * S1.length + 2 ^ e * S2.length := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hlen_split
  have hrhs : (N + 1) * binCoeff N r + (N * (N - 1) / 2) * (N + 1) * binCoeff N r =
      (N * (N - 1) / 2 + 1) * (N + 1) * binCoeff N r := by
    rw [Nat.add_mul (N * (N - 1) / 2) 1 (N + 1), Nat.one_mul,
        Nat.add_mul ((N * (N - 1) / 2) * (N + 1)) (N + 1) (binCoeff N r), Nat.add_comm]
  change 2 ^ e * reachable.length ≤ (N * (N - 1) / 2 + 1) * (N + 1) * binCoeff N r
  omega

-- ============================================================
-- Part V: Theorem G1 Steiner-Asymmetric Bilinear Split Upgrade
-- ============================================================

private theorem wordC_lt_steiner_s27 (u : List Bool) :
    wordC u < 2 ^ (u.length - ones u) * 3 ^ ones u := by
  induction u with
  | nil => decide
  | cons b rest ih =>
    have ho : ones rest ≤ rest.length := ones_le_length rest
    cases b
    · rw [wordC_cons_false, List.length_cons, ones]
      have hsub : rest.length + 1 - ones rest = (rest.length - ones rest) + 1 := by omega
      rw [hsub, Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left ih (by decide)
    · rw [wordC_cons_true, List.length_cons, ones]
      have hsub : rest.length + 1 - (ones rest + 1) = rest.length - ones rest := by omega
      rw [hsub, Nat.pow_succ, Nat.mul_comm _ 3]
      have h1 : 1 ≤ 2 ^ (rest.length - ones rest) := Nat.pow_pos (by decide)
      have h2 : 3 ^ ones rest ≤ 2 ^ (rest.length - ones rest) * 3 ^ ones rest :=
        Nat.le_mul_of_pos_left _ h1
      have h3 : 2 ^ (rest.length - ones rest) * (3 * 3 ^ ones rest) =
          3 * (2 ^ (rest.length - ones rest) * 3 ^ ones rest) := by ac_rfl
      omega

private theorem dvd_of_dvd_three_mul_s27 {D m : Nat} (h3 : D % 3 ≠ 0) (hdvd : D ∣ 3 * m) : D ∣ m := by
  rcases hdvd with ⟨k, hk⟩
  have hmod : (D * k) % 3 = 0 := by rw [← hk]; omega
  have hDk : (D % 3 * (k % 3)) % 3 = 0 := by rw [← Nat.mul_mod, hmod]
  have hrD : D % 3 = 1 ∨ D % 3 = 2 := by have := Nat.mod_lt D (by decide : 0 < 3); omega
  have hrk : k % 3 < 3 := Nat.mod_lt k (by decide : 0 < 3)
  have hk0 : k % 3 = 0 := by
    rcases hrD with h1 | h2
    · rw [h1] at hDk; omega
    · rw [h2] at hDk; omega
  refine ⟨k / 3, ?_⟩
  have hk3 : k = 3 * (k / 3) := by have := Nat.div_add_mod k 3; omega
  rw [hk3] at hk
  have : D * (3 * (k / 3)) = 3 * (D * (k / 3)) := by ac_rfl
  omega

private theorem dvd_of_dvd_pow3_mul_s27 {D m : Nat} (h3 : D % 3 ≠ 0) :
    ∀ k : Nat, D ∣ 3 ^ k * m → D ∣ m := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro h
    rw [Nat.pow_succ, Nat.mul_comm _ 3, Nat.mul_assoc] at h
    exact ih (dvd_of_dvd_three_mul_s27 h3 h)

private theorem mod_eq_of_mul_pow3_add_dvd_s27 {D a b c k : Nat}
    (hD_pos : 0 < D) (hcop3 : Nat.gcd D 3 = 1)
    (ha : D ∣ 3 ^ k * a + c) (hb : D ∣ 3 ^ k * b + c) :
    a % D = b % D := by
  have h3ne : D % 3 ≠ 0 := by
    intro h0
    have h3D : 3 ∣ D := Nat.dvd_of_mod_eq_zero h0
    have h3g : 3 ∣ Nat.gcd D 3 := Nat.dvd_gcd h3D (Nat.dvd_refl 3)
    rw [hcop3] at h3g
    rcases h3g with ⟨q, hq⟩; omega
  have hmod_ab : (3 ^ k * a) % D = (3 ^ k * b) % D := by
    have hma : (3 ^ k * a + c) % D = 0 := Nat.mod_eq_zero_of_dvd ha
    have hmb : (3 ^ k * b + c) % D = 0 := Nat.mod_eq_zero_of_dvd hb
    rw [Nat.add_mod] at hma hmb
    have h1 := Nat.mod_lt (3 ^ k * a) hD_pos
    have h2 := Nat.mod_lt (3 ^ k * b) hD_pos
    have h3 := Nat.mod_lt c hD_pos
    have hsub : ∀ x y z : Nat, x < D → y < D → z < D → (x + z) % D = 0 → (y + z) % D = 0 → x = y := by
      intro x y z hx hy hz hxz hyz
      by_cases hz0 : z = 0
      · subst hz0; simp only [Nat.add_zero] at hxz hyz
        rw [Nat.mod_eq_of_lt hx] at hxz; rw [Nat.mod_eq_of_lt hy] at hyz; omega
      · have hxz_ge : D ≤ x + z := by
          apply Classical.byContradiction; intro hlt
          rw [Nat.mod_eq_of_lt (by omega)] at hxz; omega
        have hyz_ge : D ≤ y + z := by
          apply Classical.byContradiction; intro hlt
          rw [Nat.mod_eq_of_lt (by omega)] at hyz; omega
        have h1' : (x + z - D) % D = 0 := by
          have : x + z = (x + z - D) + D := by omega
          rw [this, Nat.add_mod_right] at hxz; exact hxz
        have h2' : (y + z - D) % D = 0 := by
          have : y + z = (y + z - D) + D := by omega
          rw [this, Nat.add_mod_right] at hyz; exact hyz
        rw [Nat.mod_eq_of_lt (by omega)] at h1'
        rw [Nat.mod_eq_of_lt (by omega)] at h2'
        omega
    exact hsub _ _ _ h1 h2 h3 hma hmb
  have hmod_red : (3 ^ k * (a % D)) % D = (3 ^ k * (b % D)) % D := by
    have hL : (3 ^ k * (a % D)) % D = (3 ^ k * a) % D := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hR : (3 ^ k * (b % D)) % D = (3 ^ k * b) % D := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [hL, hR, hmod_ab]
  have hdvd_diff : ∀ x y : Nat, x ≤ y → y < D → (3 ^ k * x) % D = (3 ^ k * y) % D → x = y := by
    intro x y hxy hyD hxy_mod
    have hd : D ∣ 3 ^ k * (y - x) := by
      have hsub : 3 ^ k * (y - x) = 3 ^ k * y - 3 ^ k * x := Nat.mul_sub_left_distrib _ _ _
      have hle : 3 ^ k * x ≤ 3 ^ k * y := Nat.mul_le_mul_left _ hxy
      rw [hsub]
      refine ⟨3 ^ k * y / D - 3 ^ k * x / D, ?_⟩
      have d1 := Nat.div_add_mod (3 ^ k * y) D
      have d2 := Nat.div_add_mod (3 ^ k * x) D
      rw [Nat.mul_sub_left_distrib]; omega
    have hd' := dvd_of_dvd_pow3_mul_s27 h3ne k hd
    rcases hd' with ⟨q, hq⟩
    cases q with
    | zero => omega
    | succ q' =>
      have : D ≤ D * (q' + 1) := Nat.le_mul_of_pos_right D (by omega)
      omega
  by_cases hle : a % D ≤ b % D
  · exact hdvd_diff (a % D) (b % D) hle (Nat.mod_lt b hD_pos) hmod_red
  · exact (hdvd_diff (b % D) (a % D) (by omega) (Nat.mod_lt a hD_pos) hmod_red.symm).symm

private theorem nodup_map_of_inj_on_s27 {α β : Type _} (f : α → β) (l : List α)
    (hnd : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hnd.2 (fun x hx y hy =>
      hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    rcases List.mem_map.mp hm with ⟨y, hy, heq⟩
    have hay : y = a := hinj y (List.mem_cons_of_mem _ hy) a (List.mem_cons_self _ _) heq
    exact hnd.1 (hay ▸ hy)

/-- Parametric Steiner-asymmetric quotient-pigeonhole master bound (applies to ANY `D > 0`
    coprime to `3`, covering both `3n + 1` and `3n - 1` uniformly with ZERO `N ≥ 17` cutoff). -/
private theorem G1_asymmetric_core_s27 (N r D : Nat)
    (_hN : 2 ≤ N) (hr : 1 ≤ r) (hrN : r < N) (hD_pos : 0 < D) (hcop3 : Nat.gcd D 3 = 1) :
    let hits := (allBoolLists N).filter (fun d => decide (ones d = r ∧ D ∣ wordC d))
    D * hits.length ≤ (D + 16 * 3 ^ r) * 2 ^ (4 * ((N - r) / 5)) := by
  intro hits
  let q := (N - r) / 5
  let L2 := 4 * q
  let L1 := N - L2
  have hL2_le : L2 ≤ N - r := by
    have := Nat.mul_div_le (N - r) 5; dsimp [L2, q]; omega
  have hr_le_L1 : r ≤ L1 := by dsimp [L1]; omega
  have hL12 : L1 + L2 = N := by dsimp [L1]; omega
  let fiber : List Bool → List (List Bool) := fun v =>
    (allBoolLists L1).filter (fun u => decide (ones u + ones v = r ∧ D ∣ wordC (u ++ v)))
  have hhits_sub : ∀ d ∈ hits, d ∈ (allBoolLists L2).flatMap (fun v => (fiber v).map (· ++ v)) := by
    intro d hd
    rcases List.mem_filter.mp hd with ⟨hd_mem, hd_p⟩
    have hd_len := (allBoolLists_mem_iff_s27 N d).mp hd_mem
    obtain ⟨hd_ones, hd_dvd⟩ := decide_eq_true_eq.mp hd_p
    refine List.mem_flatMap.mpr ⟨d.drop L1, (allBoolLists_mem_iff_s27 L2 _).mpr (by rw [List.length_drop, hd_len]; omega),
      List.mem_map.mpr ⟨d.take L1, List.mem_filter.mpr ⟨(allBoolLists_mem_iff_s27 L1 _).mpr (by rw [List.length_take, hd_len]; omega),
        decide_eq_true_eq.mpr ⟨?_, ?_⟩⟩, List.take_append_drop L1 d⟩⟩
    · rw [← ones_append_s27, List.take_append_drop, hd_ones]
    · rw [List.take_append_drop]; exact hd_dvd
  have hhits_len : hits.length ≤ ((allBoolLists L2).map (fun v => (fiber v).length)).sum := by
    have hnd : hits.Nodup := (allBoolLists_nodup_s27 N).filter _
    have hle := nodup_length_le_of_subset _ _ hnd hhits_sub
    have hfl : ∀ {α β : Type} (xs : List α) (F : α → List β),
        (xs.flatMap F).length = (xs.map (fun x => (F x).length)).sum := by
      intro α β xs F; induction xs with
      | nil => simp
      | cons a rest ih => simp [List.flatMap_cons, List.length_append, ih]
    rw [hfl] at hle
    have hmap : (allBoolLists L2).map (fun v => ((fiber v).map (· ++ v)).length) =
        (allBoolLists L2).map (fun v => (fiber v).length) :=
      List.map_congr_left fun v _ => List.length_map _ _
    rwa [hmap] at hle
  have hfiber_bd : ∀ v ∈ allBoolLists L2,
      3 ^ L2 * (D * (fiber v).length) ≤
        3 ^ L2 * D + 2 ^ (L1 - r) * 3 ^ r * (2 ^ ones v * 3 ^ (L2 - ones v)) := by
    intro v hv
    have hv_len := (allBoolLists_mem_iff_s27 L2 v).mp hv
    have hv_ones_le : ones v ≤ L2 := by rw [← hv_len]; exact ones_le_length v
    by_cases hvr : ones v ≤ r
    · let r2 := ones v
      let r1 := r - r2
      let B := 2 ^ (L1 - r1) * 3 ^ r1
      have hinj : ∀ u1 ∈ fiber v, ∀ u2 ∈ fiber v, wordC u1 / D = wordC u2 / D → u1 = u2 := by
        intro u1 hu1 u2 hu2 hq_eq
        rcases List.mem_filter.mp hu1 with ⟨hu1m, hu1p⟩
        rcases List.mem_filter.mp hu2 with ⟨hu2m, hu2p⟩
        have hu1_len := (allBoolLists_mem_iff_s27 L1 u1).mp hu1m
        have hu2_len := (allBoolLists_mem_iff_s27 L1 u2).mp hu2m
        obtain ⟨ho1, hd1⟩ := decide_eq_true_eq.mp hu1p
        obtain ⟨ho2, hd2⟩ := decide_eq_true_eq.mp hu2p
        rw [wordC_append, hu1_len] at hd1
        rw [wordC_append, hu2_len] at hd2
        have hmod_eq := mod_eq_of_mul_pow3_add_dvd_s27 hD_pos hcop3 hd1 hd2
        have hw_eq : wordC u1 = wordC u2 := by
          have d1 := Nat.div_add_mod (wordC u1) D
          have d2 := Nat.div_add_mod (wordC u2) D
          rw [hq_eq, hmod_eq] at d1; omega
        exact wordC_inj_fixed_weight L1 r1 u1 u2 hu1_len hu2_len (by omega) (by omega) hw_eq
      have hnd_img : ((fiber v).map (fun u => wordC u / D)).Nodup :=
        nodup_map_of_inj_on_s27 (fun u => wordC u / D) (fiber v) ((allBoolLists_nodup_s27 L1).filter _) hinj
      have hsub_rng : ∀ z ∈ (fiber v).map (fun u => wordC u / D), z ∈ List.range (B / D + 1) := by
        intro z hz
        rcases List.mem_map.mp hz with ⟨u, hu, rfl⟩
        rcases List.mem_filter.mp hu with ⟨hum, hup⟩
        have hu_len := (allBoolLists_mem_iff_s27 L1 u).mp hum
        have hu_ones : ones u = r1 := by have := (decide_eq_true_eq.mp hup).1; dsimp [r1, r2]; omega
        have hst := wordC_lt_steiner_s27 u
        rw [hu_len, hu_ones] at hst
        have hdiv : wordC u / D ≤ B / D := nat_div_le_s27 (Nat.le_of_lt hst)
        exact List.mem_range.mpr (by omega)
      have hcard := nodup_length_le_of_subset _ _ hnd_img hsub_rng
      rw [List.length_map, List.length_range] at hcard
      have hD_card : D * (fiber v).length ≤ D + B := by
        have h1 : D * (fiber v).length ≤ D * (B / D + 1) := Nat.mul_le_mul_left D hcard
        have h2 : D * (B / D) ≤ B := Nat.mul_div_le B D
        rw [Nat.mul_add, Nat.mul_one] at h1; omega
      have h3B : 3 ^ L2 * B = 2 ^ (L1 - r) * 3 ^ r * (2 ^ r2 * 3 ^ (L2 - r2)) := by
        dsimp [B]
        have he2 : L1 - r1 = (L1 - r) + r2 := by dsimp [r1]; omega
        have he3 : L2 + r1 = r + (L2 - r2) := by dsimp [r1]; omega
        rw [he2, Nat.pow_add]
        calc 3 ^ L2 * (2 ^ (L1 - r) * 2 ^ r2 * 3 ^ r1)
            = 2 ^ (L1 - r) * 2 ^ r2 * (3 ^ L2 * 3 ^ r1) := by ac_rfl
          _ = 2 ^ (L1 - r) * 2 ^ r2 * 3 ^ (L2 + r1) := by rw [← Nat.pow_add 3 L2 r1]
          _ = 2 ^ (L1 - r) * 2 ^ r2 * 3 ^ (r + (L2 - r2)) := by rw [he3]
          _ = 2 ^ (L1 - r) * 2 ^ r2 * (3 ^ r * 3 ^ (L2 - r2)) := by rw [Nat.pow_add]
          _ = 2 ^ (L1 - r) * 3 ^ r * (2 ^ r2 * 3 ^ (L2 - r2)) := by ac_rfl
      calc 3 ^ L2 * (D * (fiber v).length)
          ≤ 3 ^ L2 * (D + B) := Nat.mul_le_mul_left _ hD_card
        _ = 3 ^ L2 * D + 3 ^ L2 * B := Nat.mul_add _ _ _
        _ = 3 ^ L2 * D + 2 ^ (L1 - r) * 3 ^ r * (2 ^ r2 * 3 ^ (L2 - r2)) := by rw [h3B]
    · have hempty : (fiber v).length = 0 := by
        rw [List.length_eq_zero]
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro u hu
        have := (decide_eq_true_eq.mp (List.mem_filter.mp hu).2).1
        omega
      rw [hempty, Nat.mul_zero, Nat.mul_zero]
      exact Nat.zero_le _
  have hsum_bd := list_sum_map_le_nat_s27 (allBoolLists L2)
    (fun v => 3 ^ L2 * (D * (fiber v).length))
    (fun v => 3 ^ L2 * D + 2 ^ (L1 - r) * 3 ^ r * (2 ^ ones v * 3 ^ (L2 - ones v))) hfiber_bd
  rw [list_sum_map_mul_left_nat_s27 (3 ^ L2), list_sum_map_mul_left_nat_s27 D,
      list_sum_map_add_nat_s27, list_sum_map_const_nat_s27, allBoolLists_length_s27,
      list_sum_map_mul_left_nat_s27 (2 ^ (L1 - r) * 3 ^ r)] at hsum_bd
  have h5_sum : ((allBoolLists L2).map (fun v => 2 ^ ones v * 3 ^ (L2 - ones v))).sum = 5 ^ L2 := by
    rw [sum_allBoolLists_by_ones_s27 L2 (fun s => 2 ^ s * 3 ^ (L2 - s))]
    have hI := (binomW_central_moments_s27 L2 2 3).1
    have hcast : (((List.range (L2 + 1)).map (fun s => binCoeff L2 s * (2 ^ s * 3 ^ (L2 - s)))).sum : Int) =
        ((List.range (L2 + 1)).map (fun s => (binomW_s27 L2 2 3 s : Int))).sum := by
      suffices ∀ l : List Nat, ((l.map (fun s => binCoeff L2 s * (2 ^ s * 3 ^ (L2 - s)))).sum : Int) =
          (l.map (fun s => (binomW_s27 L2 2 3 s : Int))).sum from this _
      intro l; induction l with
      | nil => simp
      | cons a tl ih => simp [binomW_s27, Nat.mul_assoc, ih]
    rw [← hcast] at hI
    have h5cast : (((2 : Nat) : Int) + ((3 : Nat) : Int)) ^ L2 = ((5 ^ L2 : Nat) : Int) := by
      have : ((2 : Nat) : Int) + ((3 : Nat) : Int) = ((5 : Nat) : Int) := by decide
      rw [this]; exact_mod_cast rfl
    rw [h5cast] at hI
    exact_mod_cast hI
  rw [h5_sum] at hsum_bd
  have hmagic : 2 ^ (L1 - r) * 5 ^ L2 ≤ 16 * (2 ^ L2 * 3 ^ L2) := by
    let rem := (N - r) % 5
    have hrem : rem ≤ 4 := by have := Nat.mod_lt (N - r) (by decide : 0 < 5); dsimp [rem]; omega
    have hL1r : L1 - r = rem + q := by
      have hdm := Nat.div_add_mod (N - r) 5
      dsimp [L1, L2, q, rem]; omega
    rw [hL1r, Nat.pow_add]
    have hbase : 2 * 5 ^ 4 ≤ 6 ^ 4 := by decide
    have hpow := Nat.pow_le_pow_left hbase q
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpow
    have hrem2 : 2 ^ rem ≤ 16 := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hrem
      simpa [show (2 ^ 4 : Nat) = 16 by decide] using this
    have h6eq : 6 ^ (4 * q) = 2 ^ L2 * 3 ^ L2 := by
      dsimp [L2]; rw [show (6 : Nat) = 2 * 3 by rfl, Nat.mul_pow]
    calc 2 ^ rem * 2 ^ q * 5 ^ L2
        = 2 ^ rem * (2 ^ q * 5 ^ (4 * q)) := by dsimp [L2]; ac_rfl
      _ ≤ 16 * 6 ^ (4 * q) := Nat.mul_le_mul hrem2 hpow
      _ = 16 * (2 ^ L2 * 3 ^ L2) := by rw [h6eq]
  have hchain : 3 ^ L2 * (D * hits.length) ≤ 3 ^ L2 * ((D + 16 * 3 ^ r) * 2 ^ L2) := by
    calc 3 ^ L2 * (D * hits.length)
        ≤ 3 ^ L2 * (D * ((allBoolLists L2).map (fun v => (fiber v).length)).sum) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left D hhits_len)
      _ ≤ 2 ^ L2 * (3 ^ L2 * D) + 2 ^ (L1 - r) * 3 ^ r * 5 ^ L2 := hsum_bd
      _ = 2 ^ L2 * (3 ^ L2 * D) + 3 ^ r * (2 ^ (L1 - r) * 5 ^ L2) := by ac_rfl
      _ ≤ 2 ^ L2 * (3 ^ L2 * D) + 3 ^ r * (16 * (2 ^ L2 * 3 ^ L2)) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ hmagic) _
      _ = 3 ^ L2 * ((D + 16 * 3 ^ r) * 2 ^ L2) := by rw [Nat.add_mul, Nat.mul_add]; ac_rfl
  exact Nat.le_of_mul_le_mul_left hchain (Nat.pow_pos (by decide : 0 < 3))

/-- **Theorem G1 Steiner-Asymmetric Master Bound (`theorem_G1_asymmetric_master`, Tier 1)**:
    Unconditionally for ALL `N ≥ 2`, `1 ≤ r < N`, `3^r < 2^N` (NO `N ≥ 17` cutoff!),
    `D * |H_{N,r}| ≤ (D + 16 * 3^r) * 2^(4 * ((N - r) / 5))`, where `D = 2^N - 3^r`.
    Along the tight critical line (`r / N → log_3 2`), this lowers the symmetric `G1` hit
    exponent from `0.474978 N` to `0.8 * (1 - log_3 2) N ≈ 0.295256 N`.
    (Fixed-`(N, r)` counting density bound only; NOT pointwise `= 0`.) -/
theorem theorem_G1_asymmetric_master (N r : Nat)
    (hN : 2 ≤ N) (hr : 1 ≤ r) (hrN : r < N) (h3lt2 : 3 ^ r < 2 ^ N) :
    let D := 2 ^ N - 3 ^ r
    let hits := (allBoolLists N).filter (fun d => decide (ones d = r ∧ D ∣ wordC d))
    D * hits.length ≤ (D + 16 * 3 ^ r) * 2 ^ (4 * ((N - r) / 5)) :=
  G1_asymmetric_core_s27 N r (2 ^ N - 3 ^ r) hN hr hrN (by omega)
    (D_coprime_two_and_three N r hr hN h3lt2).2

/-- **Off-Band Tier 1 Corollary (`theorem_G1_asymmetric_offband`)**:
    Whenever `2 * 3^r ≤ 2^N`, `|H_{N,r}| ≤ 17 * 2^(4 * ((N - r) / 5))`. -/
theorem theorem_G1_asymmetric_offband (N r : Nat)
    (hN : 2 ≤ N) (hr : 1 ≤ r) (hrN : r < N) (h23 : 2 * 3 ^ r ≤ 2 ^ N) :
    let D := 2 ^ N - 3 ^ r
    let hits := (allBoolLists N).filter (fun d => decide (ones d = r ∧ D ∣ wordC d))
    hits.length ≤ 17 * 2 ^ (4 * ((N - r) / 5)) := by
  intro D hits
  have h3lt2 : 3 ^ r < 2 ^ N := by have := Nat.pow_pos (a := 3) (n := r) (by decide); omega
  have hD_pos : 0 < D := by dsimp [D]; omega
  have h3_le_D : 3 ^ r ≤ D := by dsimp [D]; omega
  have hmaster := theorem_G1_asymmetric_master N r hN hr hrN h3lt2
  have h1 : D + 16 * 3 ^ r ≤ D * 17 := by omega
  have h2 : D * hits.length ≤ D * (17 * 2 ^ (4 * ((N - r) / 5))) := by
    calc D * hits.length ≤ (D + 16 * 3 ^ r) * 2 ^ (4 * ((N - r) / 5)) := hmaster
      _ ≤ (D * 17) * 2 ^ (4 * ((N - r) / 5)) := Nat.mul_le_mul_right _ h1
      _ = D * (17 * 2 ^ (4 * ((N - r) / 5))) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left h2 hD_pos

/-- **Rhin Tier 2 Corollary (`theorem_G1_asymmetric_rhin`)**:
    Under `Log23IrrationalityMeasure 14 458`, for ALL `N ≥ 2`, `1 ≤ r < N`, `3^r < 2^N`,
    `|H_{N,r}| ≤ (1 + 7328 * N^14) * 2^(4 * ((N - r) / 5))`. -/
theorem theorem_G1_asymmetric_rhin (hlog : Log23IrrationalityMeasure 14 458)
    (N r : Nat) (hN : 2 ≤ N) (hr : 1 ≤ r) (hrN : r < N) (h3lt2 : 3 ^ r < 2 ^ N) :
    let D := 2 ^ N - 3 ^ r
    let hits := (allBoolLists N).filter (fun d => decide (ones d = r ∧ D ∣ wordC d))
    hits.length ≤ (1 + 7328 * N ^ 14) * 2 ^ (4 * ((N - r) / 5)) := by
  intro D hits
  have hD_pos : 0 < D := by dsimp [D]; omega
  have hrhin := hlog.2 N r hN hr h3lt2
  have hmaster := theorem_G1_asymmetric_master N r hN hr hrN h3lt2
  have h1 : D + 16 * 3 ^ r ≤ D * (1 + 7328 * N ^ 14) := by
    have hmul : 16 * 3 ^ r ≤ 16 * (458 * N ^ 14 * D) := Nat.mul_le_mul_left 16 hrhin
    have heq : 16 * (458 * N ^ 14 * D) = D * (7328 * N ^ 14) := by
      rw [show (7328 : Nat) = 16 * 458 by rfl]; ac_rfl
    rw [Nat.mul_add, Nat.mul_one]; omega
  have h2 : D * hits.length ≤ D * ((1 + 7328 * N ^ 14) * 2 ^ (4 * ((N - r) / 5))) := by
    calc D * hits.length ≤ (D + 16 * 3 ^ r) * 2 ^ (4 * ((N - r) / 5)) := hmaster
      _ ≤ (D * (1 + 7328 * N ^ 14)) * 2 ^ (4 * ((N - r) / 5)) := Nat.mul_le_mul_right _ h1
      _ = D * ((1 + 7328 * N ^ 14) * 2 ^ (4 * ((N - r) / 5))) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left h2 hD_pos

/-- **Subexponential LMN/Laurent Tier 2 Corollary (`theorem_G1_asymmetric_subexp`)**:
    Under `Log23SubexpMeasure C` for ANY `C ≥ 1` and ALL `N ≥ 2`, `1 ≤ r < N`, `3^r < 2^N`,
    `|H_{N,r}| ≤ (1 + 16 * 2^(C * (bitLen N)^2)) * 2^(4 * ((N - r) / 5))`. -/
theorem theorem_G1_asymmetric_subexp {C : Nat} (hsub : Log23SubexpMeasure C)
    (N r : Nat) (hN : 2 ≤ N) (hr : 1 ≤ r) (hrN : r < N) (h3lt2 : 3 ^ r < 2 ^ N) :
    let D := 2 ^ N - 3 ^ r
    let hits := (allBoolLists N).filter (fun d => decide (ones d = r ∧ D ∣ wordC d))
    hits.length ≤ (1 + 16 * 2 ^ (C * (bitLen N) ^ 2)) * 2 ^ (4 * ((N - r) / 5)) := by
  intro D hits
  have hD_pos : 0 < D := by dsimp [D]; omega
  have hlm := hsub.2 N r hN hr h3lt2
  have hmaster := theorem_G1_asymmetric_master N r hN hr hrN h3lt2
  have h1 : D + 16 * 3 ^ r ≤ D * (1 + 16 * 2 ^ (C * (bitLen N) ^ 2)) := by
    have hmul : 16 * 3 ^ r ≤ 16 * (2 ^ (C * (bitLen N) ^ 2) * D) := Nat.mul_le_mul_left 16 hlm
    have heq : 16 * (2 ^ (C * (bitLen N) ^ 2) * D) = D * (16 * 2 ^ (C * (bitLen N) ^ 2)) := by ac_rfl
    rw [Nat.mul_add, Nat.mul_one]; omega
  have h2 : D * hits.length ≤ D * ((1 + 16 * 2 ^ (C * (bitLen N) ^ 2)) * 2 ^ (4 * ((N - r) / 5))) := by
    calc D * hits.length ≤ (D + 16 * 3 ^ r) * 2 ^ (4 * ((N - r) / 5)) := hmaster
      _ ≤ (D * (1 + 16 * 2 ^ (C * (bitLen N) ^ 2))) * 2 ^ (4 * ((N - r) / 5)) := Nat.mul_le_mul_right _ h1
      _ = D * ((1 + 16 * 2 ^ (C * (bitLen N) ^ 2)) * 2 ^ (4 * ((N - r) / 5))) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left h2 hD_pos

/-- **Honest `3n - 1` Control (`theorem_G1_asymmetric_tminus_control`, Tier 1)**:
    The exact same Steiner-asymmetric master bound holds identically for `3n - 1`
    (`Dm = 3^r - 2^N > 0`), confirming that even the sharpened `2^(0.2953 N)` counting bound
    does not separate `3n + 1` from `3n - 1` and cannot establish pointwise cycle nonexistence. -/
theorem theorem_G1_asymmetric_tminus_control (N r : Nat)
    (hN : 2 ≤ N) (hr : 1 ≤ r) (hrN : r < N) (h2lt3 : 2 ^ N < 3 ^ r) :
    let Dm := 3 ^ r - 2 ^ N
    let hits := (allBoolLists N).filter (fun d => decide (ones d = r ∧ Dm ∣ wordC d))
    Dm * hits.length ≤ (Dm + 16 * 3 ^ r) * 2 ^ (4 * ((N - r) / 5)) :=
  G1_asymmetric_core_s27 N r (3 ^ r - 2 ^ N) hN hr hrN (by omega)
    (D_minus_coprime_two_and_three N r hr hN h2lt3).2

end CollatzResearch
