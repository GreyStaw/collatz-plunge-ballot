import CollatzResearch.Stage21ComplexityDeficit

/-!
# Stage 21 High-Entropy Structured Families (`F_A`, `F_B`) & `No-Go #32` (`Stage21HighEntropyFamilies.lean`, Module #109)

Pure-`Init` Lean `v4.14.0` formalization (zero Mathlib, zero `sorry`, zero `admit`, zero `axiom`,
zero `native_decide`, zero `ofReduceBool`, `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`)
of `ADMITTED_FOR_LEAN.module_109_high_entropy_families_and_nogo32` (`theory/49RT_ADMISSION_VERDICT.md §§3, 5`).

Strict Scope Notice (`H21.3`): Every exclusion theorem in this file applies **strictly** to the
explicit structured families `F_A(P_7)`, `F_A(Y_{16})`, `F_B(M, Φ)`, and `F_B^{tri}` — never to
general `k = Θ(r^{3/2})` cycles or positive-proportion subsets of `{0,1}^N`.
-/

namespace CollatzResearch

/-! ## Local Pure-`Nat` Helpers -/

private theorem nat_div_le_div_right_s21f {a b c : Nat} (h : a ≤ b) : a / c ≤ b / c := by
  by_cases hc : c = 0
  · subst hc; simp
  · exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hc)).mpr
      (Nat.le_trans (by rw [Nat.mul_comm]; exact Nat.mul_div_le a c) h)

private theorem ceil_div_subadd_s21f (a b N : Nat) (hN : 1 ≤ N) :
    (a + b + N - 1) / N ≤ (a + N - 1) / N + (b + N - 1) / N := by
  have ha : a ≤ N * ((a + N - 1) / N) := by
    have hdiv := Nat.div_add_mod (a + N - 1) N
    have hmod := Nat.mod_lt (a + N - 1) hN
    omega
  have hb : b ≤ N * ((b + N - 1) / N) := by
    have hdiv := Nat.div_add_mod (b + N - 1) N
    have hmod := Nat.mod_lt (b + N - 1) hN
    omega
  have hsum : a + b + N - 1 < N * ((a + N - 1) / N + (b + N - 1) / N + 1) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
  exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hN).mpr (by rw [Nat.mul_comm]; exact hsum))

private theorem ceil_div_sub_floor_s21f (a b N : Nat) (hN : 1 ≤ N) :
    (a + N - 1) / N + b / N ≤ (a + b + N - 1) / N := by
  have hq : (b / N) * N ≤ b := Nat.div_mul_le_self b N
  have h1 : a + (b / N) * N + N - 1 ≤ a + b + N - 1 := by omega
  have h2 : (a + (b / N) * N + N - 1) / N ≤ (a + b + N - 1) / N := nat_div_le_div_right_s21f h1
  have h3 : a + (b / N) * N + N - 1 = (a + N - 1) + (b / N) * N := by omega
  rw [h3, Nat.add_mul_div_right _ _ hN] at h2
  exact h2

private theorem ones_take_succ_s21f (w : List Bool) (t : Nat) (ht : t < w.length) :
    ones (w.take (t + 1)) = ones (w.take t) + if w[t] then 1 else 0 := by
  have hcons : ∀ b (l : List Bool), ones (b :: l) = (if b then 1 else 0) + ones l := by
    intro b l; cases b <;> simp [ones] <;> omega
  induction w generalizing t with
  | nil => simp at ht
  | cons b bs ih =>
    cases t with
    | zero => cases b <;> rfl
    | succ t' =>
      have ht' : t' < bs.length := by simp at ht; exact ht
      simp only [List.take_succ_cons, List.getElem_cons_succ, hcons]
      rw [ih t' ht']; omega

private theorem ones_take_mono_s21f (w : List Bool) (a b : Nat) (hab : a ≤ b) :
    ones (w.take a) ≤ ones (w.take b) := by
  induction b with
  | zero => rw [show a = 0 by omega]; exact Nat.le_refl _
  | succ b ih =>
    by_cases ha : a = b + 1
    · subst ha; exact Nat.le_refl _
    · have hr := ih (by omega)
      by_cases hbw : b < w.length
      · rw [ones_take_succ_s21f w b hbw]; cases w[b] <;> simp <;> omega
      · have hle_b : w.length ≤ b := Nat.le_of_not_lt hbw
        rw [List.take_of_length_le (by omega : w.length ≤ b + 1)]
        rw [List.take_of_length_le hle_b] at hr
        exact hr

private theorem take_append_s21f {α : Type _} (i : Nat) (a b : List α) :
    (a ++ b).take i = a.take i ++ b.take (i - a.length) := by
  induction a generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i' =>
      simp only [List.cons_append, List.take_succ_cons, List.length_cons, Nat.succ_sub_succ_eq_sub]
      rw [ih i']

private theorem dStar_getElem_s21f (N r t : Nat) (ht : t < N) :
    (dStar N r)[t]'(by rw [dStar_length]; exact ht) =
      decide ((t * r + N - 1) / N < ((t + 1) * r + N - 1) / N) := by
  unfold dStar
  rw [List.getElem_map, List.getElem_range]

private theorem dStar_zero_true_s21f (N r : Nat) (hr : 1 ≤ r) (hrN : r < N) :
    (dStar N r)[0]'(by rw [dStar_length]; omega) = true := by
  have hN : 1 ≤ N := by omega
  rw [dStar_getElem_s21f N r 0 hN]
  simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul]
  have h0 : (N - 1) / N = 0 := Nat.div_eq_of_lt (by omega)
  have h1 : 1 ≤ (r + N - 1) / N := (Nat.le_div_iff_mul_le hN).mpr (by rw [Nat.one_mul]; omega)
  exact decide_eq_true (by omega)

private theorem dStar_last_false_s21f (N r : Nat) (hr : 1 ≤ r) (hrN : r < N) :
    (dStar N r)[N - 1]'(by rw [dStar_length]; omega) = false := by
  have hN : 1 ≤ N := by omega
  rw [dStar_getElem_s21f N r (N - 1) (by omega)]
  have hsub : N - 1 + 1 = N := by omega
  rw [hsub]
  have hL : ((N - 1) * r + N - 1) / N = r := by
    have heq : (N - 1) * r + N - 1 = (N - 1 - r) + r * N := by
      have h1 : (N - 1) * r + r = N * r := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hN]
      rw [Nat.mul_comm r N]; omega
    rw [heq, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt (by omega : N - 1 - r < N), Nat.zero_add]
  have hR : (N * r + N - 1) / N = r := by
    have heq : N * r + N - 1 = (N - 1) + r * N := by rw [Nat.mul_comm r N]; omega
    rw [heq, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt (by omega : N - 1 < N), Nat.zero_add]
  rw [hL, hR]
  simp [Nat.lt_irrefl]

private theorem ceil_mul_sub_eq_s21f (t r N : Nat) (hN : 1 ≤ N) (hrN : r ≤ N) :
    (t * r + N - 1) / N + (t * (N - r)) / N = t := by
  have hdiv := Nat.div_add_mod (t * (N - r)) N
  have hmod := Nat.mod_lt (t * (N - r)) hN
  let q := (t * (N - r)) / N
  let rem := (t * (N - r)) % N
  have hdiv_q : N * q + rem = t * (N - r) := hdiv
  have hsum : t * r + t * (N - r) = t * N := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hrN]
  have hq_le_t : q ≤ t := by
    have hmul : N * q ≤ N * t := by
      have : t * (N - r) ≤ t * N := Nat.mul_le_mul_left t (by omega)
      rw [Nat.mul_comm N t]; omega
    exact Nat.le_of_mul_le_mul_left hmul hN
  have htr : t * r = (t - q) * N - rem := by
    have hmul_sub : (t - q) * N = t * N - q * N := Nat.mul_sub_right_distrib t q N
    have hqN : q * N ≤ t * N := Nat.mul_le_mul_right N hq_le_t
    rw [Nat.mul_comm N q] at hdiv_q
    omega
  by_cases hrem0 : rem = 0
  · have heq : t * r + N - 1 = (N - 1) + (t - q) * N := by omega
    rw [heq, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt (by omega : N - 1 < N), Nat.zero_add]
    change t - q + q = t
    omega
  · have hpos_rem : 1 ≤ rem := Nat.pos_of_ne_zero hrem0
    have heq : t * r + N - 1 = (N - 1 - rem) + (t - q) * N := by
      have h1_tq : 1 ≤ t - q := by
        apply Classical.byContradiction; intro h0
        have h1' : t ≤ q := by omega
        have hmul_sub_l : t * (N - r) = t * N - t * r := Nat.mul_sub_left_distrib t N r
        have h2' : t * (N - r) ≤ t * N := by omega
        have h3' : t * N ≤ q * N := Nat.mul_le_mul_right N h1'
        exact absurd (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hpos_rem)
          (by rw [hdiv_q]; exact Nat.le_trans h2' (Nat.mul_comm q N ▸ h3'))) (Nat.lt_irrefl _)
      have hN_tq : N ≤ (t - q) * N := by
        have := Nat.mul_le_mul_right N h1_tq; rwa [Nat.one_mul] at this
      omega
    rw [heq, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt (by omega : N - 1 - rem < N), Nat.zero_add]
    change t - q + q = t
    omega

private theorem dStar_eq_false_iff_floor_lt_s21f (N r t : Nat) (hrN : r < N) (ht : t < N) :
    (dStar N r)[t]'(by rw [dStar_length]; exact ht) = false ↔
      (t * (N - r)) / N < ((t + 1) * (N - r)) / N := by
  have hN : 1 ≤ N := by omega
  have h0 := ceil_mul_sub_eq_s21f t r N hN (by omega)
  have h1 := ceil_mul_sub_eq_s21f (t + 1) r N hN (by omega)
  rw [dStar_getElem_s21f N r t ht]
  have hmono : (t * r + N - 1) / N ≤ ((t + 1) * r + N - 1) / N :=
    nat_div_le_div_right_s21f (by rw [Nat.add_mul, Nat.one_mul]; omega)
  have hmono2 : (t * (N - r)) / N ≤ ((t + 1) * (N - r)) / N :=
    nat_div_le_div_right_s21f (by rw [Nat.add_mul, Nat.one_mul]; omega)
  rw [decide_eq_false_iff_not]
  omega

private theorem dStar_ones_rotL_le_ceil_s21f (N r s L : Nat)
    (hN : 1 ≤ N) (hr : r ≤ N) (hL : L ≤ N) :
    ones ((rotL s (dStar N r)).take L) ≤ (L * r + N - 1) / N := by
  let d := dStar N r
  let s0 := s % N
  have hs0 : s0 < N := Nat.mod_lt s hN
  have hrot : rotL s d = rotL s0 d := (rotL_mod s d).symm.trans (by simp [s0, d, dStar_length])
  rw [hrot]
  have hd_len : d.length = N := dStar_length N r
  have hd_ones : ones d = r := dStar_ones N r hN hr
  by_cases hsL : s0 + L ≤ N
  · have htake : (rotL s0 d).take L = (d.drop s0).take L := by
      unfold rotL
      have hne : d.length ≠ 0 := by omega
      rw [if_neg hne, hd_len, Nat.mod_eq_of_lt hs0,
          List.take_append_of_le_length (by rw [List.length_drop, hd_len]; omega)]
    have hsplit : d.take (s0 + L) = d.take s0 ++ (rotL s0 d).take L := by
      rw [htake]
      apply List.ext_getElem
      · simp only [List.length_take, List.length_append, List.length_drop, hd_len]; omega
      · intro j hj1 _
        simp only [List.length_take, hd_len] at hj1
        by_cases hjs : j < s0
        · rw [List.getElem_append_left (by simp [List.length_take, hd_len]; omega),
              List.getElem_take, List.getElem_take]
        · have hs_le : s0 ≤ j := by omega
          have hlen_s : (d.take s0).length = s0 := by simp [List.length_take, hd_len]; omega
          simp only [List.getElem_append_right (by rw [hlen_s]; exact hs_le), hlen_s,
              List.getElem_take, List.getElem_drop]
          congr 1; omega
    have hones : ones (d.take (s0 + L)) = ones (d.take s0) + ones ((rotL s0 d).take L) := by
      rw [hsplit, ones_append]
    have h1 := dStar_ones_take N r (s0 + L) hN hr hsL
    have h2 := dStar_ones_take N r s0 hN hr (by omega)
    have hsub := ceil_div_subadd_s21f (s0 * r) (L * r) N hN
    rw [← Nat.add_mul] at hsub
    dsimp [d] at *
    omega
  · have hN_lt : N < s0 + L := by omega
    let t := s0 + L - N
    have ht_le : t ≤ N := by dsimp [t]; omega
    have hsplit : (rotL s0 d).take L = d.drop s0 ++ d.take t := by
      unfold rotL
      have hne : d.length ≠ 0 := by omega
      rw [if_neg hne, hd_len, Nat.mod_eq_of_lt hs0, take_append_s21f, List.length_drop, hd_len,
          List.take_of_length_le (by rw [List.length_drop, hd_len]; omega)]
      have hsub_t : L - (N - s0) = t := by dsimp [t]; omega
      rw [hsub_t, List.take_take, Nat.min_eq_left (by dsimp [t]; omega)]
    have hdrop : ones (d.take s0) + ones (d.drop s0) = r := by
      rw [← ones_append, List.take_append_drop, hd_ones]
    have hones : ones ((rotL s0 d).take L) + ones (d.take s0) = r + ones (d.take t) := by
      rw [hsplit, ones_append]; omega
    have h1 := dStar_ones_take N r t hN hr ht_le
    have h2 := dStar_ones_take N r s0 hN hr (by omega)
    have hceil_t : ((s0 + L) * r + N - 1) / N = (t * r + N - 1) / N + r := by
      have heq : (s0 + L) * r + N - 1 = (t * r + N - 1) + r * N := by
        have hsum : s0 + L = t + N := by dsimp [t]; omega
        rw [hsum, Nat.add_mul, Nat.mul_comm N r]; omega
      rw [heq, Nat.add_mul_div_right _ _ hN]
    have hsub := ceil_div_subadd_s21f (s0 * r) (L * r) N hN
    rw [← Nat.add_mul, hceil_t] at hsub
    dsimp [d, t] at *
    omega

private theorem dStar_ones_rotL_ge_floor_s21f (N r s L : Nat)
    (hN : 1 ≤ N) (hr : r ≤ N) (hL : L ≤ N) :
    L * r / N ≤ ones ((rotL s (dStar N r)).take L) := by
  let d := dStar N r
  let s0 := s % N
  have hs0 : s0 < N := Nat.mod_lt s hN
  have hrot : rotL s d = rotL s0 d := (rotL_mod s d).symm.trans (by simp [s0, d, dStar_length])
  rw [hrot]
  have hd_len : d.length = N := dStar_length N r
  have hd_ones : ones d = r := dStar_ones N r hN hr
  by_cases hsL : s0 + L ≤ N
  · have htake : (rotL s0 d).take L = (d.drop s0).take L := by
      unfold rotL
      have hne : d.length ≠ 0 := by omega
      rw [if_neg hne, hd_len, Nat.mod_eq_of_lt hs0,
          List.take_append_of_le_length (by rw [List.length_drop, hd_len]; omega)]
    have hsplit : d.take (s0 + L) = d.take s0 ++ (rotL s0 d).take L := by
      rw [htake]
      apply List.ext_getElem
      · simp only [List.length_take, List.length_append, List.length_drop, hd_len]; omega
      · intro j hj1 _
        simp only [List.length_take, hd_len] at hj1
        by_cases hjs : j < s0
        · rw [List.getElem_append_left (by simp [List.length_take, hd_len]; omega),
              List.getElem_take, List.getElem_take]
        · have hs_le : s0 ≤ j := by omega
          have hlen_s : (d.take s0).length = s0 := by simp [List.length_take, hd_len]; omega
          simp only [List.getElem_append_right (by rw [hlen_s]; exact hs_le), hlen_s,
              List.getElem_take, List.getElem_drop]
          congr 1; omega
    have hones : ones (d.take (s0 + L)) = ones (d.take s0) + ones ((rotL s0 d).take L) := by
      rw [hsplit, ones_append]
    have h1 := dStar_ones_take N r (s0 + L) hN hr hsL
    have h2 := dStar_ones_take N r s0 hN hr (by omega)
    have hsub := ceil_div_sub_floor_s21f (s0 * r) (L * r) N hN
    rw [← Nat.add_mul] at hsub
    dsimp [d] at *
    omega
  · have hN_lt : N < s0 + L := by omega
    let t := s0 + L - N
    have ht_le : t ≤ N := by dsimp [t]; omega
    have hsplit : (rotL s0 d).take L = d.drop s0 ++ d.take t := by
      unfold rotL
      have hne : d.length ≠ 0 := by omega
      rw [if_neg hne, hd_len, Nat.mod_eq_of_lt hs0, take_append_s21f, List.length_drop, hd_len,
          List.take_of_length_le (by rw [List.length_drop, hd_len]; omega)]
      have hsub_t : L - (N - s0) = t := by dsimp [t]; omega
      rw [hsub_t, List.take_take, Nat.min_eq_left (by dsimp [t]; omega)]
    have hdrop : ones (d.take s0) + ones (d.drop s0) = r := by
      rw [← ones_append, List.take_append_drop, hd_ones]
    have hones : ones ((rotL s0 d).take L) + ones (d.take s0) = r + ones (d.take t) := by
      rw [hsplit, ones_append]; omega
    have h1 := dStar_ones_take N r t hN hr ht_le
    have h2 := dStar_ones_take N r s0 hN hr (by omega)
    have hceil_t : ((s0 + L) * r + N - 1) / N = (t * r + N - 1) / N + r := by
      have heq : (s0 + L) * r + N - 1 = (t * r + N - 1) + r * N := by
        have hsum : s0 + L = t + N := by dsimp [t]; omega
        rw [hsum, Nat.add_mul, Nat.mul_comm N r]; omega
      rw [heq, Nat.add_mul_div_right _ _ hN]
    have hsub := ceil_div_sub_floor_s21f (s0 * r) (L * r) N hN
    rw [← Nat.add_mul, hceil_t] at hsub
    dsimp [d, t] at *
    omega

private theorem ones_rotL_take_split_s21f (w : List Bool) (s i : Nat)
    (hs : s < w.length) (hi : i ≤ w.length) :
    (s + i ≤ w.length → ones (w.take s) + ones ((rotL s w).take i) = ones (w.take (s + i))) ∧
    (w.length < s + i → ones (w.take s) + ones ((rotL s w).take i) = ones w + ones (w.take (s + i - w.length))) := by
  have hN0 : w.length ≠ 0 := by omega
  constructor
  · intro hsi
    have htake : (rotL s w).take i = (w.drop s).take i := by
      unfold rotL
      rw [if_neg hN0, Nat.mod_eq_of_lt hs,
          List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    have hsplit : w.take (s + i) = w.take s ++ (rotL s w).take i := by
      rw [htake]
      apply List.ext_getElem
      · simp only [List.length_take, List.length_append, List.length_drop]; omega
      · intro j hj1 _
        simp only [List.length_take] at hj1
        by_cases hjs : j < s
        · rw [List.getElem_append_left (by simp [List.length_take]; omega),
              List.getElem_take, List.getElem_take]
        · have hs_le : s ≤ j := by omega
          have hlen_s : (w.take s).length = s := by simp [List.length_take]; omega
          simp only [List.getElem_append_right (by rw [hlen_s]; exact hs_le), hlen_s,
              List.getElem_take, List.getElem_drop]
          congr 1; omega
    rw [hsplit, ones_append]
  · intro hN_lt
    let t := s + i - w.length
    have hsplit : (rotL s w).take i = w.drop s ++ w.take t := by
      unfold rotL
      rw [if_neg hN0, Nat.mod_eq_of_lt hs, take_append_s21f, List.length_drop,
          List.take_of_length_le (by rw [List.length_drop]; omega)]
      have hsub_t : i - (w.length - s) = t := by dsimp [t]; omega
      rw [hsub_t, List.take_take, Nat.min_eq_left (by dsimp [t]; omega)]
    have hdrop : ones (w.take s) + ones (w.drop s) = ones w := by
      rw [← ones_append, List.take_append_drop]
    rw [hsplit, ones_append]
    dsimp [t] at *
    omega

/-! ## Section 1: Family A Combinatorics (`S21-FamilyA-Combinatorics`, Tier 1, `(d)`) -/

/-- Canonical cyclic `"10"` block start positions `p_0 < p_1 < ... < p_{m-1}` in `dStar N r`,
    where `m = min r (N - r)`. -/
def tenPositions (N r : Nat) : List Nat :=
  if 2 * r ≤ N then
    (List.range r).map fun j => j * N / r
  else
    let m := N - r
    (List.range m).map fun j => ((j + 1) * N + m - 1) / m - 2

private theorem tenPositions_length_s21f (N r : Nat) :
    (tenPositions N r).length = Nat.min r (N - r) := by
  unfold tenPositions
  simp only [Nat.min_def]
  by_cases h2r : 2 * r ≤ N
  · have hle : r ≤ N - r := by omega
    simp [h2r, hle]
  · have hgt : ¬ (r ≤ N - r) := by omega
    simp [h2r, hgt]

private theorem tenPositions_sub_half_spec_s21f (N r : Nat) (hr : 1 ≤ r) (hrN : r < N) (h2r : 2 * r ≤ N) :
    let ps := tenPositions N r
    ps.length = r ∧
    (∀ j (hj : j < r), ps[j]'(by simp [ps, tenPositions, h2r]; exact hj) + 1 < N ∧
      (dStar N r)[ps[j]'(by simp [ps, tenPositions, h2r]; exact hj)]'(by
        have hj' : j < r := hj
        have h := dStar_oneIndices_eq N r j hr (by omega) hj'
        have h1 := (oneIndices_take_spec (dStar N r) j (by rw [oneIndices_length, dStar_ones N r (by omega) (by omega)]; exact hj')).1
        have hpsj : ps[j]'(by simp [ps, tenPositions, h2r]; exact hj') = j * N / r := by
          simp [ps, tenPositions, h2r]
        rw [dStar_length] at h1; rw [dStar_length, hpsj, ← h]; exact h1) = true) ∧
    (∀ j1 j2 (h1 : j1 < r) (h2 : j2 < r), j1 < j2 →
      ps[j1]'(by simp [ps, tenPositions, h2r]; exact h1) + 2 ≤
        ps[j2]'(by simp [ps, tenPositions, h2r]; exact h2)) := by
  intro ps
  have hps_len : ps.length = r := by simp [ps, tenPositions, h2r]
  have hget : ∀ j (hj : j < r), ps[j]'(by rw [hps_len]; exact hj) = j * N / r := by
    intro j hj; simp [ps, tenPositions, h2r]
  refine ⟨hps_len, ?_, ?_⟩
  · intro j hj
    have hpj : ps[j]'(by rw [hps_len]; exact hj) = j * N / r := hget j hj
    have hlt_N1 : j * N / r + 1 < N := by
      have hjr : j * N ≤ (r - 1) * N := Nat.mul_le_mul_right N (by omega)
      have h2le : (r - 1) * N ≤ (N - 2) * r := by
        have h1 : (r - 1) * N + N = r * N := by rw [← Nat.succ_mul]; congr 1; omega
        have h2 : (N - 2) * r + 2 * r = N * r := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        rw [Nat.mul_comm r N] at h1; omega
      have hlt : j * N < (N - 1) * r := by
        have : (N - 2) * r + r = (N - 1) * r := by rw [← Nat.succ_mul]; congr 1; omega
        omega
      have hdiv : j * N / r < N - 1 := (Nat.div_lt_iff_lt_mul hr).mpr hlt
      omega
    have hlt_p : ps[j]'(by rw [hps_len]; exact hj) + 1 < N := by rw [hpj]; exact hlt_N1
    refine ⟨hlt_p, ?_⟩
    have hm_len : j < (oneIndices (dStar N r)).length := by
      rw [oneIndices_length, dStar_ones N r (by omega) (by omega)]; exact hj
    have heq := dStar_oneIndices_eq N r j hr (by omega) hj
    have hspec := (oneIndices_take_spec (dStar N r) j hm_len).2.1
    simp only [heq] at hspec
    have hcongr : (dStar N r)[ps[j]'(by rw [hps_len]; exact hj)]'(by rw [dStar_length]; exact Nat.lt_of_succ_lt hlt_p) =
        (dStar N r)[j * N / r]'(by rw [dStar_length]; exact Nat.lt_of_succ_lt hlt_N1) := by
      congr 1
    rw [hcongr]
    exact hspec
  · intro j1 j2 h1 h2 hj12
    rw [hget j1 h1, hget j2 h2]
    have hadd : j1 * N + N ≤ j2 * N := by
      have : (j1 + 1) * N ≤ j2 * N := Nat.mul_le_mul_right N hj12
      rw [Nat.add_mul, Nat.one_mul] at this; exact this
    have h2div : 2 ≤ N / r := (Nat.le_div_iff_mul_le hr).mpr h2r
    have hdiv_add : j1 * N / r + N / r ≤ (j1 * N + N) / r := by
      have h1' : (j1 * N / r) * r ≤ j1 * N := Nat.div_mul_le_self _ r
      have h2' : (N / r) * r ≤ N := Nat.div_mul_le_self _ r
      exact (Nat.le_div_iff_mul_le hr).mpr (by rw [Nat.add_mul]; omega)
    have hmono := @nat_div_le_div_right_s21f (j1 * N + N) (j2 * N) r hadd
    omega

private theorem tenPositions_sub_half_next_false_s21f (N r : Nat) (hr : 1 ≤ r) (hrN : r < N) (h2r : 2 * r ≤ N) :
    ∀ j (hj : j < r),
      let p := (tenPositions N r)[j]'(by simp [tenPositions, h2r]; exact hj)
      (dStar N r)[p + 1]'(by
        have := (tenPositions_sub_half_spec_s21f N r hr hrN h2r).2.1 j hj
        rw [dStar_length]; exact this.1) = false := by
  intro j hj p
  have hN : 1 ≤ N := by omega
  have hspec := tenPositions_sub_half_spec_s21f N r hr hrN h2r
  have hp_eq : p = j * N / r := by simp [p, tenPositions, h2r]
  have hp_lt : p + 1 < N := (hspec.2.1 j hj).1
  have hm_len : j < (oneIndices (dStar N r)).length := by
    rw [oneIndices_length, dStar_ones N r hN (by omega)]; exact hj
  have h1 := (oneIndices_take_spec (dStar N r) j hm_len).2.2.2
  have heq := dStar_oneIndices_eq N r j hr (by omega) hj
  rw [heq, ← hp_eq] at h1
  have htake_succ := ones_take_succ_s21f (dStar N r) (p + 1) (by rw [dStar_length]; exact hp_lt)
  by_cases hj1 : j + 1 < r
  · have h2 := (oneIndices_take_spec (dStar N r) (j + 1) (by rw [oneIndices_length, dStar_ones N r hN (by omega)]; exact hj1)).2.2.1
    have heq2 := dStar_oneIndices_eq N r (j + 1) hr (by omega) hj1
    have hgap := hspec.2.2 j (j + 1) hj hj1 (Nat.lt_succ_self j)
    have hp2_ge : p + 2 ≤ (j + 1) * N / r := by
      simp only [tenPositions, h2r, ↓reduceIte, List.getElem_map, List.getElem_range] at hgap
      rw [hp_eq]; exact hgap
    rw [heq2] at h2
    have hmono := ones_take_mono_s21f (dStar N r) (p + 2) ((j + 1) * N / r) hp2_ge
    cases hb : (dStar N r)[p + 1]'(by rw [dStar_length]; exact hp_lt)
    · rfl
    · rw [hb] at htake_succ; simp at htake_succ; rw [show p + 1 + 1 = p + 2 by omega] at htake_succ; omega
  · have hfull : ones (dStar N r) = r := dStar_ones N r hN (by omega)
    have hmono : ones ((dStar N r).take (p + 2)) ≤ ones (dStar N r) := by
      have hsp := List.take_append_drop (p + 2) (dStar N r)
      have := ones_append ((dStar N r).take (p + 2)) ((dStar N r).drop (p + 2))
      rw [hsp] at this; omega
    cases hb : (dStar N r)[p + 1]'(by rw [dStar_length]; exact hp_lt)
    · rfl
    · rw [hb] at htake_succ; simp at htake_succ; rw [show p + 1 + 1 = p + 2 by omega] at htake_succ; omega

private theorem tenPositions_super_half_spec_s21f (N r : Nat) (_hr : 1 ≤ r) (hrN : r < N) (h2r : ¬ (2 * r ≤ N)) :
    let m := N - r
    let ps := tenPositions N r
    ps.length = m ∧
    (∀ j (hj : j < m),
      let p := ps[j]'(by simp [ps, tenPositions, h2r, m]; exact hj)
      p + 1 < N ∧
      (dStar N r)[p]'(by
        have hp_ltN : p < N := by
          simp only [p, ps, tenPositions, h2r, ↓reduceIte, List.getElem_map, List.getElem_range]
          have h1 : (j + 1) * N + m - 1 < (N + 1) * m := by
            have hj1 : j + 1 ≤ m := hj
            have hmul : (j + 1) * N ≤ m * N := Nat.mul_le_mul_right N hj1
            conv => rhs; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
            dsimp [m] at *; omega
          have hdiv : ((j + 1) * N + m - 1) / m < N + 1 :=
            (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr h1
          dsimp [m] at *; omega
        rw [dStar_length]; exact hp_ltN) = true ∧
      (dStar N r)[p + 1]'(by
        have hp_ltN : p + 1 < N := by
          simp only [p, ps, tenPositions, h2r, ↓reduceIte, List.getElem_map, List.getElem_range]
          have h1 : (j + 1) * N + m - 1 < (N + 1) * m := by
            have hj1 : j + 1 ≤ m := hj
            have hmul : (j + 1) * N ≤ m * N := Nat.mul_le_mul_right N hj1
            conv => rhs; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
            dsimp [m] at *; omega
          have hdiv : ((j + 1) * N + m - 1) / m < N + 1 :=
            (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr h1
          dsimp [m] at *; omega
        rw [dStar_length]; exact hp_ltN) = false) ∧
    (∀ j1 j2 (h1 : j1 < m) (h2 : j2 < m), j1 < j2 →
      ps[j1]'(by simp [ps, tenPositions, h2r, m]; exact h1) + 2 ≤
        ps[j2]'(by simp [ps, tenPositions, h2r, m]; exact h2)) := by
  intro m ps
  have hm : 1 ≤ m := by dsimp [m]; omega
  have h2m : 2 * m < N := by dsimp [m]; omega
  have hps_len : ps.length = m := by simp [ps, tenPositions, h2r, m]
  have hget : ∀ j (hj : j < m), ps[j]'(by rw [hps_len]; exact hj) = ((j + 1) * N + m - 1) / m - 2 := by
    intro j hj; simp [ps, tenPositions, h2r, m]
  have hq_bounds : ∀ j, j < m →
      let q := ((j + 1) * N + m - 1) / m - 1
      1 ≤ q ∧ q < N ∧ j * N < (q - 1) * m ∧ q * m < (j + 1) * N ∧ (j + 1) * N ≤ (q + 1) * m := by
    intro j hj q
    have h1N : 1 ≤ (j + 1) * N := Nat.mul_pos (Nat.succ_pos j) (by omega)
    have hdiv_eq : ((j + 1) * N + m - 1) / m - 1 = ((j + 1) * N - 1) / m := by
      have heq : (j + 1) * N + m - 1 = ((j + 1) * N - 1) + 1 * m := by omega
      rw [heq, Nat.add_mul_div_right _ _ hm]
      simp
    have hq_eq : q = ((j + 1) * N - 1) / m := hdiv_eq
    have hdiv := Nat.div_add_mod ((j + 1) * N - 1) m
    have hmod := Nat.mod_lt ((j + 1) * N - 1) hm
    have hqm_le : q * m ≤ (j + 1) * N - 1 := by
      rw [hq_eq, Nat.mul_comm (((j + 1) * N - 1) / m) m]; omega
    have hq1m_ge : (j + 1) * N ≤ (q + 1) * m := by
      rw [hq_eq]
      conv => rhs; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (((j + 1) * N - 1) / m) m]
      omega
    have hq_ge2 : 2 ≤ q := by
      have : 2 * m ≤ (j + 1) * N - 1 := by
        have : N ≤ (j + 1) * N := Nat.le_mul_of_pos_left N (Nat.succ_pos j)
        omega
      rw [hq_eq]
      exact (Nat.le_div_iff_mul_le hm).mpr this
    have hq_ltN : q < N := by
      have hmul : (j + 1) * N - 1 < m * N := by
        have : (j + 1) * N ≤ m * N := Nat.mul_le_mul_right N hj
        omega
      have hdiv_lt : ((j + 1) * N - 1) / m < N :=
        (Nat.div_lt_iff_lt_mul hm).mpr (by rw [Nat.mul_comm N m]; exact hmul)
      omega
    have hq1_gt : j * N < (q - 1) * m := by
      have h2eq : (q - 1) * m + 2 * m = (q + 1) * m := by
        rw [← Nat.add_mul]; congr 1; omega
      have hj_mul : (j + 1) * N = j * N + N := by rw [Nat.add_mul, Nat.one_mul]
      dsimp [m] at *; omega
    exact ⟨by omega, hq_ltN, hq1_gt, by omega, hq1m_ge⟩
  refine ⟨hps_len, ?_, ?_⟩
  · intro j hj p
    have hp_eq : p = ((j + 1) * N + m - 1) / m - 2 := hget j hj
    have hqb := hq_bounds j hj
    let q := ((j + 1) * N + m - 1) / m - 1
    have hp1 : p + 1 = q := by dsimp [q]; rw [hp_eq]; have := hqb.1; omega
    have hqN : q < N := hqb.2.1
    have hpN : p < N := by omega
    have hqm : (q - 1) * m / N = j := by
      have h1 : j * N < (q - 1) * m := hqb.2.2.1
      have h2 : (q - 1) * m < (j + 1) * N := by
        have : (q - 1) * m ≤ q * m := Nat.mul_le_mul_right m (Nat.sub_le q 1)
        exact Nat.lt_of_le_of_lt this hqb.2.2.2.1
      have hdiv1 : j ≤ (q - 1) * m / N := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hdiv2 : (q - 1) * m / N < j + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr h2
      dsimp [m] at *; omega
    have hqm0 : q * m / N = j := by
      have h1 : j * N < q * m := by
        have : (q - 1) * m ≤ q * m := Nat.mul_le_mul_right m (Nat.sub_le q 1)
        exact Nat.lt_of_lt_of_le hqb.2.2.1 this
      have h2 : q * m < (j + 1) * N := hqb.2.2.2.1
      have hdiv1 : j ≤ q * m / N := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hdiv2 : q * m / N < j + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr h2
      dsimp [m] at *; omega
    have hqm1 : (q + 1) * m / N = j + 1 := by
      have h1 : (j + 1) * N ≤ (q + 1) * m := hqb.2.2.2.2
      have h2 : (q + 1) * m < (j + 2) * N := by
        have hqm_lt : q * m < (j + 1) * N := hqb.2.2.2.1
        have hqm1_eq : (q + 1) * m = q * m + m := by rw [Nat.add_mul, Nat.one_mul]
        have hadd_N : (j + 2) * N = (j + 1) * N + N := by
          rw [show j + 2 = (j + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
        rw [hqm1_eq, hadd_N]; dsimp [m] at *; omega
      have hdiv1 : j + 1 ≤ (q + 1) * m / N := (Nat.le_div_iff_mul_le (by omega)).mpr h1
      have hdiv2 : (q + 1) * m / N < j + 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr h2
      dsimp [m] at *; omega
    have hf_p : (dStar N r)[p]'(by rw [dStar_length]; exact hpN) ≠ false := by
      intro hpf
      have hlt := (dStar_eq_false_iff_floor_lt_s21f N r p hrN hpN).mp hpf
      have hp_q1 : p = q - 1 := by omega
      have hmr_eq : N - r = m := rfl
      rw [hp_q1, show q - 1 + 1 = q by have := hqb.1; omega, hmr_eq, hqm, hqm0] at hlt
      omega
    have ht_p : (dStar N r)[p]'(by rw [dStar_length]; exact hpN) = true := by
      cases h : (dStar N r)[p]'(by rw [dStar_length]; exact hpN)
      · exact absurd h hf_p
      · rfl
    have hf_q : (dStar N r)[p + 1]'(by rw [dStar_length]; omega) = false := by
      have h1' : (dStar N r)[q]'(by rw [dStar_length]; exact hqN) = false := by
        rw [dStar_eq_false_iff_floor_lt_s21f N r q hrN hqN]
        have hmr_eq : N - r = m := rfl
        rw [hmr_eq, hqm0, hqm1]
        exact Nat.lt_succ_self j
      have hcongr : (dStar N r)[p + 1]'(by rw [dStar_length]; omega) =
          (dStar N r)[q]'(by rw [dStar_length]; exact hqN) := by congr 1
      rw [hcongr]; exact h1'
    exact ⟨by omega, ht_p, hf_q⟩
  · intro j1 j2 h1 h2 hj12
    rw [hget j1 h1, hget j2 h2]
    have hqb1 := hq_bounds j1 h1
    have hqb2 := hq_bounds j2 h2
    let q1 := ((j1 + 1) * N + m - 1) / m - 1
    let q2 := ((j2 + 1) * N + m - 1) / m - 1
    have hq_gap : q1 + 2 ≤ q2 := by
      apply Classical.byContradiction
      intro hlt
      have hle : q2 ≤ q1 + 1 := by omega
      have hle_m : (q2 + 1) * m ≤ (q1 + 2) * m := Nat.mul_le_mul_right m (by omega)
      have hq1_lt : q1 * m < (j1 + 1) * N := hqb1.2.2.2.1
      have hq2_ge : (j2 + 1) * N ≤ (q2 + 1) * m := hqb2.2.2.2.2
      have hj_step : (j1 + 1) * N + N ≤ (j2 + 1) * N := by
        have hmul : (j1 + 1) * N ≤ j2 * N := Nat.mul_le_mul_right N hj12
        have h1' : (j2 + 1) * N = j2 * N + N := by rw [Nat.add_mul, Nat.one_mul]
        omega
      have hq1_2m : (q1 + 2) * m = q1 * m + 2 * m := by rw [Nat.add_mul]
      omega
    change q1 - 1 + 2 ≤ q2 - 1
    have hq1_1 := hqb1.1
    have hq2_1 := hqb2.1
    omega

private theorem nodup_of_strict_mono_getElem_s21f (l : List Nat)
    (hmono : ∀ i j (hi : i < l.length) (hj : j < l.length), i < j → l[i] < l[j]) :
    l.Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons]
    refine ⟨?_, ih (fun i j hi hj hij =>
      hmono (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij))⟩
    intro hx
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hx
    have h1 := hmono 0 (j + 1) (Nat.succ_pos _) (Nat.succ_lt_succ hj) (Nat.succ_pos j)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, hj_eq] at h1
    omega

private theorem getElem_congr_s21f {l : List Bool} {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) :
    l[i]'hi = l[j]'hj := by
  subst h; rfl

private theorem tenPositions_mem_iff_s21f (N r t : Nat) (hr : 1 ≤ r) (hrN : r < N) (ht : t < N) :
    t ∈ tenPositions N r ↔
      (dStar N r)[t]'(by rw [dStar_length]; exact ht) = true ∧
      (dStar N r)[(t + 1) % N]'(by rw [dStar_length]; exact Nat.mod_lt _ (by omega)) = false := by
  have hN : 1 ≤ N := by omega
  by_cases h2r : 2 * r ≤ N
  · have hspec := tenPositions_sub_half_spec_s21f N r hr hrN h2r
    have hnf := tenPositions_sub_half_next_false_s21f N r hr hrN h2r
    constructor
    · intro hmem
      obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hmem
      have hjr : j < r := by rw [← hspec.1]; exact hj
      have h1 := (hspec.2.1 j hjr).1
      have h2 := (hspec.2.1 j hjr).2
      have h3 := hnf j hjr
      have hp_eq : (tenPositions N r)[j]'(by rw [hspec.1]; exact hjr) = t := hj_eq
      have hmod : ((tenPositions N r)[j]'(by rw [hspec.1]; exact hjr) + 1) % N =
          (tenPositions N r)[j]'(by rw [hspec.1]; exact hjr) + 1 := Nat.mod_eq_of_lt h1
      have hd1 : (dStar N r)[t]'(Nat.lt_of_lt_of_eq ht (dStar_length N r).symm) = true := by
        have hc : (dStar N r)[t]'(Nat.lt_of_lt_of_eq ht (dStar_length N r).symm) =
            (dStar N r)[(tenPositions N r)[j]'(by rw [hspec.1]; exact hjr)]'(
              Nat.lt_of_lt_of_eq (Nat.lt_of_succ_lt h1) (dStar_length N r).symm) := by
          congr 1; exact hp_eq.symm
        exact hc.trans h2
      have hd2 : (dStar N r)[(t + 1) % N]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hN) (dStar_length N r).symm) = false := by
        have hmod_t : (t + 1) % N = (tenPositions N r)[j]'(by rw [hspec.1]; exact hjr) + 1 := by
          rw [← hp_eq]; exact hmod
        have hc : (dStar N r)[(t + 1) % N]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hN) (dStar_length N r).symm) =
            (dStar N r)[(tenPositions N r)[j]'(by rw [hspec.1]; exact hjr) + 1]'(
              Nat.lt_of_lt_of_eq h1 (dStar_length N r).symm) := by
          congr 1
        exact hc.trans h3
      exact ⟨hd1, hd2⟩
    · rintro ⟨ht1, _⟩
      have ht_in_oi : t ∈ oneIndices (dStar N r) := by
        have hcnt := ones_take_succ_s21f (dStar N r) t (by rw [dStar_length]; exact ht)
        rw [ht1] at hcnt
        simp only [↓reduceIte] at hcnt
        let k := ones ((dStar N r).take t)
        have hkr : k < r := by
          have hsp := List.take_append_drop (t + 1) (dStar N r)
          have hoa := ones_append ((dStar N r).take (t + 1)) ((dStar N r).drop (t + 1))
          rw [hsp, dStar_ones N r hN (by omega)] at hoa
          omega
        have hk_len : k < (oneIndices (dStar N r)).length := by
          rw [oneIndices_length, dStar_ones N r hN (by omega)]; exact hkr
        have hsp_k := oneIndices_take_spec (dStar N r) k hk_len
        let p := (oneIndices (dStar N r))[k]
        have hp_eq_t : p = t := by
          apply Classical.byContradiction
          intro hne
          rcases Nat.lt_or_gt_of_ne hne with hpt | htp
          · have := ones_take_mono_s21f (dStar N r) (p + 1) t (by omega)
            have hk1 := hsp_k.2.2.2
            change ones ((dStar N r).take (p + 1)) = k + 1 at hk1
            omega
          · have := ones_take_mono_s21f (dStar N r) (t + 1) p (by omega)
            have hk0 := hsp_k.2.2.1
            change ones ((dStar N r).take p) = k at hk0
            omega
        rw [← hp_eq_t]
        exact List.getElem_mem hk_len
      obtain ⟨j, hj_len, hj_eq⟩ := List.mem_iff_getElem.mp ht_in_oi
      have hjr : j < r := by rw [oneIndices_length, dStar_ones N r hN (by omega)] at hj_len; exact hj_len
      rw [dStar_oneIndices_eq N r j hr (by omega) hjr] at hj_eq
      rw [← hj_eq]
      simp only [tenPositions, h2r, ↓reduceIte]
      exact List.mem_map.mpr ⟨j, List.mem_range.mpr hjr, rfl⟩
  · have hspec := tenPositions_super_half_spec_s21f N r hr hrN h2r
    let m := N - r
    constructor
    · intro hmem
      obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hmem
      have hjm : j < m := by dsimp [m]; rw [← hspec.1]; exact hj
      have h1 := (hspec.2.1 j hjm).1
      have h2 := (hspec.2.1 j hjm).2.1
      have h3 := (hspec.2.1 j hjm).2.2
      have hp_eq : (tenPositions N r)[j]'(by rw [hspec.1]; exact hjm) = t := hj_eq
      have hmod : ((tenPositions N r)[j]'(by rw [hspec.1]; exact hjm) + 1) % N =
          (tenPositions N r)[j]'(by rw [hspec.1]; exact hjm) + 1 := Nat.mod_eq_of_lt h1
      have hd1 : (dStar N r)[t]'(Nat.lt_of_lt_of_eq ht (dStar_length N r).symm) = true := by
        have hc : (dStar N r)[t]'(Nat.lt_of_lt_of_eq ht (dStar_length N r).symm) =
            (dStar N r)[(tenPositions N r)[j]'(by rw [hspec.1]; exact hjm)]'(
              Nat.lt_of_lt_of_eq (Nat.lt_of_succ_lt h1) (dStar_length N r).symm) := by
          congr 1; exact hp_eq.symm
        exact hc.trans h2
      have hd2 : (dStar N r)[(t + 1) % N]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hN) (dStar_length N r).symm) = false := by
        have hmod_t : (t + 1) % N = (tenPositions N r)[j]'(by rw [hspec.1]; exact hjm) + 1 := by
          rw [← hp_eq]; exact hmod
        have hc : (dStar N r)[(t + 1) % N]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hN) (dStar_length N r).symm) =
            (dStar N r)[(tenPositions N r)[j]'(by rw [hspec.1]; exact hjm) + 1]'(
              Nat.lt_of_lt_of_eq h1 (dStar_length N r).symm) := by
          congr 1
        exact hc.trans h3
      exact ⟨hd1, hd2⟩
    · rintro ⟨ht1, ht2⟩
      by_cases ht_last : t = N - 1
      · subst ht_last
        have hfalse := dStar_last_false_s21f N r hr hrN
        rw [ht1] at hfalse; contradiction
      · have ht1_lt : t + 1 < N := by omega
        have hmod : (t + 1) % N = t + 1 := Nat.mod_eq_of_lt ht1_lt
        have ht2' : (dStar N r)[t + 1]'(by rw [dStar_length]; exact ht1_lt) = false := by
          rw [getElem_congr_s21f (by rw [dStar_length]; exact ht1_lt)
                (by rw [dStar_length]; exact Nat.mod_lt _ (by omega)) hmod.symm]
          exact ht2
        let zs := (List.range N).filter fun k => !(dStar N r)[k]!
        have hzs_len : zs.length = m := by
          have hcnt : ∀ l : List Bool, (l.filter fun b => !b).length + ones l = l.length := by
            intro l
            induction l with
            | nil => simp [ones]
            | cons b bs ih => cases b <;> simp [ones] <;> omega
          have hmap_len : zs.length = ((dStar N r).filter fun b => !b).length := by
            have hgen : ∀ (n : Nat) (l : List Bool), n = l.length →
                ((List.range n).filter fun k => !l[k]!).length = (l.filter fun b => !b).length := by
              intro n l hn
              induction l generalizing n with
              | nil => simp at hn; subst hn; simp
              | cons b bs ih =>
                cases n with
                | zero => simp at hn
                | succ n' =>
                  simp only [List.length_cons] at hn
                  have hrng : List.range (n' + 1) = 0 :: (List.range n').map (· + 1) := by
                    clear ih hcnt hn
                    induction n' with
                    | zero => rfl
                    | succ m' ihm =>
                      calc List.range (m' + 1 + 1)
                          = List.range (m' + 1) ++ [m' + 1] := List.range_succ _
                        _ = (0 :: (List.range m').map (· + 1)) ++ [m' + 1] := by rw [ihm]
                        _ = 0 :: (List.range m' ++ [m']).map (· + 1) := by simp [List.map_append]
                        _ = 0 :: (List.range (m' + 1)).map (· + 1) := by rw [← List.range_succ]
                  have hfilt_map : ∀ (xs : List Nat) (p : Nat → Bool),
                      (xs.map (· + 1)).filter p = ((xs.filter (fun k => p (k + 1))).map (· + 1)) := by
                    intro xs p
                    induction xs with
                    | nil => rfl
                    | cons x xs ihx =>
                      simp only [List.map_cons, List.filter_cons]
                      cases p (x + 1) <;> simp [ihx]
                  rw [hrng, List.filter_cons, hfilt_map]
                  have hcongr : (List.range n').filter (fun k => !(b :: bs)[k + 1]!) =
                      (List.range n').filter (fun k => !bs[k]!) := by
                    apply List.filter_congr
                    intro k hk
                    have hk_lt : k < n' := List.mem_range.mp hk
                    have h1 : k + 1 < (b :: bs).length := by simp; omega
                    have h2 : k < bs.length := by omega
                    rw [getElem!_pos (b :: bs) (k + 1) h1, getElem!_pos bs k h2]
                    rfl
                  cases b <;> simp [List.length_map, hcongr, ih n' (by omega)] <;> omega
            exact hgen N (dStar N r) (dStar_length N r).symm
          rw [hmap_len]
          have hsum := hcnt (dStar N r)
          rw [dStar_length, dStar_ones N r hN (by omega)] at hsum
          dsimp [m]
          omega
        let qs := (tenPositions N r).map (· + 1)
        have hqs_len : qs.length = m := by dsimp [qs]; rw [List.length_map, hspec.1]
        have hqs_nodup : qs.Nodup := by
          apply nodup_of_strict_mono_getElem_s21f
          intro i j hi hj hij
          have hii : i < m := by rw [hqs_len] at hi; exact hi
          have hjj : j < m := by rw [hqs_len] at hj; exact hj
          have hgap := hspec.2.2 i j hii hjj hij
          simp only [qs, List.getElem_map]
          omega
        have hqs_sub : ∀ x ∈ qs, x ∈ zs := by
          intro x hx
          obtain ⟨p, hp_mem, hp_eq⟩ := List.mem_map.mp hx
          obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hp_mem
          have hjm : j < m := by dsimp [m]; rw [← hspec.1]; exact hj
          have h1 := (hspec.2.1 j hjm).1
          have h3 := (hspec.2.1 j hjm).2.2
          have hp_val : (tenPositions N r)[j]'(by rw [hspec.1]; exact hjm) = p := hj_eq
          have h1' : p + 1 < N := by rw [← hp_val]; exact h1
          have h3' : (dStar N r)[p + 1]'(by rw [dStar_length]; exact h1') = false := by
            rw [getElem_congr_s21f (by rw [dStar_length]; exact h1')
                  (by rw [dStar_length]; exact h1) (by rw [hp_val])]
            exact h3
          subst hp_eq
          apply List.mem_filter.mpr
          refine ⟨List.mem_range.mpr h1', ?_⟩
          rw [getElem!_pos (dStar N r) (p + 1) (by rw [dStar_length]; exact h1'), h3']
          rfl
        have ht1_in_zs : t + 1 ∈ zs := by
          apply List.mem_filter.mpr
          refine ⟨List.mem_range.mpr ht1_lt, ?_⟩
          rw [getElem!_pos (dStar N r) (t + 1) (by rw [dStar_length]; exact ht1_lt), ht2']
          rfl
        have ht1_in_qs : t + 1 ∈ qs := by
          apply Classical.byContradiction
          intro hnotin
          have hnd : ((t + 1) :: qs).Nodup :=
            List.pairwise_cons.mpr ⟨fun y hy heq => hnotin (heq ▸ hy), hqs_nodup⟩
          have hsub : ∀ x ∈ ((t + 1) :: qs), x ∈ zs := by
            intro x hx
            rcases List.mem_cons.mp hx with hxeq | hxq
            · rw [hxeq]; exact ht1_in_zs
            · exact hqs_sub x hxq
          have hle := nodup_length_le_of_subset ((t + 1) :: qs) zs hnd hsub
          simp only [List.length_cons, hqs_len, hzs_len] at hle
          omega
        obtain ⟨p, hp_mem, hp_eq⟩ := List.mem_map.mp ht1_in_qs
        have hp_t : p = t := by omega
        exact hp_t ▸ hp_mem

private theorem tenPositions_lt_N_s21f (N r j : Nat) (hr : 1 ≤ r) (hrN : r < N)
    (hj : j < Nat.min r (N - r)) :
    (tenPositions N r)[j]'(by rw [tenPositions_length_s21f]; exact hj) + 1 < N := by
  by_cases h2r : 2 * r ≤ N
  · exact ((tenPositions_sub_half_spec_s21f N r hr hrN h2r).2.1 j
      (Nat.lt_of_lt_of_le hj (Nat.min_le_left r (N - r)))).1
  · exact ((tenPositions_super_half_spec_s21f N r hr hrN h2r).2.1 j
      (Nat.lt_of_lt_of_le hj (Nat.min_le_right r (N - r)))).1

/-- **Lemma A0 (`familyA_10_positions_disjoint`, Tier 1, `(d)`)**:
    For all `1 ≤ r < N`, `m = min r (N - r)`, the `m` cyclic `"10"` blocks `{p_j, p_j + 1}` of
    `dStar N r` satisfy `dStar[0] = true`, `dStar[N - 1] = false`, `p_j + 1 < N`,
    `p_{j1} + 2 ≤ p_{j2}` (`j1 < j2`), and `t ∈ tenPositions N r` characterizes every cyclic
    `"10"` position in `dStar N r`. -/
theorem familyA_10_positions_disjoint (N r : Nat) (hr : 1 ≤ r) (hrN : r < N) :
    let m := Nat.min r (N - r)
    let ps := tenPositions N r
    ps.length = m ∧
    (dStar N r)[0]'(by rw [dStar_length]; omega) = true ∧
    (dStar N r)[N - 1]'(by rw [dStar_length]; omega) = false ∧
    (∀ j (hj : j < m),
      let p := ps[j]'(by rw [tenPositions_length_s21f]; exact hj)
      p + 1 < N ∧
      (dStar N r)[p]'(by rw [dStar_length]; exact Nat.lt_of_succ_lt (tenPositions_lt_N_s21f N r j hr hrN hj)) = true ∧
      (dStar N r)[p + 1]'(by rw [dStar_length]; exact tenPositions_lt_N_s21f N r j hr hrN hj) = false) ∧
    (∀ j1 j2 (h1 : j1 < m) (h2 : j2 < m), j1 < j2 →
      ps[j1]'(by rw [tenPositions_length_s21f]; exact h1) + 2 ≤
        ps[j2]'(by rw [tenPositions_length_s21f]; exact h2)) ∧
    (∀ t (ht : t < N), t ∈ ps ↔
      (dStar N r)[t]'(by rw [dStar_length]; exact ht) = true ∧
      (dStar N r)[(t + 1) % N]'(by rw [dStar_length]; exact Nat.mod_lt _ (by omega)) = false) := by
  intro m ps
  refine ⟨tenPositions_length_s21f N r, dStar_zero_true_s21f N r hr hrN,
    dStar_last_false_s21f N r hr hrN, ?_, ?_, fun t ht => tenPositions_mem_iff_s21f N r t hr hrN ht⟩
  · by_cases h2r : 2 * r ≤ N
    · have hspec := tenPositions_sub_half_spec_s21f N r hr hrN h2r
      have hnf := tenPositions_sub_half_next_false_s21f N r hr hrN h2r
      intro j hj
      have hjr : j < r := Nat.lt_of_lt_of_le hj (Nat.min_le_left r (N - r))
      exact ⟨(hspec.2.1 j hjr).1, (hspec.2.1 j hjr).2, hnf j hjr⟩
    · have hspec := tenPositions_super_half_spec_s21f N r hr hrN h2r
      intro j hj
      have hjm : j < N - r := Nat.lt_of_lt_of_le hj (Nat.min_le_right r (N - r))
      exact hspec.2.1 j hjm
  · by_cases h2r : 2 * r ≤ N
    · have hspec := tenPositions_sub_half_spec_s21f N r hr hrN h2r
      intro j1 j2 h1 h2 hij
      have hj1r : j1 < r := Nat.lt_of_lt_of_le h1 (Nat.min_le_left r (N - r))
      have hj2r : j2 < r := Nat.lt_of_lt_of_le h2 (Nat.min_le_left r (N - r))
      exact hspec.2.2 j1 j2 hj1r hj2r hij
    · have hspec := tenPositions_super_half_spec_s21f N r hr hrN h2r
      intro j1 j2 h1 h2 hij
      have hj1m : j1 < N - r := Nat.lt_of_lt_of_le h1 (Nat.min_le_right r (N - r))
      have hj2m : j2 < N - r := Nat.lt_of_lt_of_le h2 (Nat.min_le_right r (N - r))
      exact hspec.2.2 j1 j2 hj1m hj2m hij

/-- Lookup helper for `phiFamilyA`: returns `some false` at `p_j`, `some true` at `p_j + 1`
    whenever `e[j] = true`, and `none` otherwise. -/
def phiLookup : List Nat → List Bool → Nat → Option Bool
  | p :: ps, b :: bs, t =>
    if b then
      if t == p then some false
      else if t == p + 1 then some true
      else phiLookup ps bs t
    else phiLookup ps bs t
  | _, _, _ => none

/-- Linear-swap embedding `Φ_{N,r}(e)`: applies disjoint `10 → 01` swaps at the `"10"` blocks
    of `dStar N r` selected by `e : List Bool`. -/
def phiFamilyA (N r : Nat) (e : List Bool) : List Bool :=
  (List.range N).map fun t =>
    (phiLookup (tenPositions N r) e t).getD ((dStar N r)[t]?.getD false)

theorem phiFamilyA_length (N r : Nat) (e : List Bool) :
    (phiFamilyA N r e).length = N := by
  simp [phiFamilyA]

private theorem phiLookup_spec_s21f (ps : List Nat) (e : List Bool) (t : Nat)
    (hgap : ∀ j1 j2 (h1 : j1 < ps.length) (h2 : j2 < ps.length), j1 < j2 → ps[j1] + 2 ≤ ps[j2]) :
    (phiLookup ps e t = some false ↔ ∃ j, ∃ (hj1 : j < ps.length) (hj2 : j < e.length), e[j] = true ∧ ps[j] = t) ∧
    (phiLookup ps e t = some true ↔ ∃ j, ∃ (hj1 : j < ps.length) (hj2 : j < e.length), e[j] = true ∧ ps[j] + 1 = t) := by
  induction ps generalizing e with
  | nil =>
    cases e <;> simp [phiLookup]
  | cons p ps ih =>
    cases e with
    | nil => simp [phiLookup]
    | cons b bs =>
      have hgap' : ∀ j1 j2 (h1 : j1 < ps.length) (h2 : j2 < ps.length), j1 < j2 → ps[j1] + 2 ≤ ps[j2] := by
        intro j1 j2 h1 h2 hij
        exact hgap (j1 + 1) (j2 + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2) (Nat.succ_lt_succ hij)
      have hp_lt_ps : ∀ j (hj : j < ps.length), p + 2 ≤ ps[j] := by
        intro j hj
        exact hgap 0 (j + 1) (Nat.succ_pos _) (Nat.succ_lt_succ hj) (Nat.succ_pos j)
      obtain ⟨ihf, iht⟩ := ih bs hgap'
      simp only [phiLookup]
      by_cases hb : b = true
      · subst hb
        simp only [↓reduceIte]
        by_cases htp : t = p
        · subst htp
          simp only [beq_self_eq_true, ↓reduceIte]
          constructor
          · constructor
            · intro _; exact ⟨0, Nat.succ_pos _, Nat.succ_pos _, rfl, rfl⟩
            · intro _; trivial
          · constructor
            · intro h; simp at h
            · rintro ⟨j, hj1, hj2, _, hjp⟩
              cases j with
              | zero => simp at hjp
              | succ j' =>
                have h2 := hp_lt_ps j' (Nat.lt_of_succ_lt_succ hj1)
                simp only [List.getElem_cons_succ] at hjp
                omega
        · by_cases htp1 : t = p + 1
          · subst htp1
            have hne : (p + 1 == p) = false := beq_false_of_ne (by omega)
            simp only [hne, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
            constructor
            · constructor
              · intro h; simp at h
              · rintro ⟨j, hj1, hj2, _, hjp⟩
                cases j with
                | zero => simp at hjp
                | succ j' =>
                  have h2 := hp_lt_ps j' (Nat.lt_of_succ_lt_succ hj1)
                  simp only [List.getElem_cons_succ] at hjp
                  omega
            · constructor
              · intro _; exact ⟨0, Nat.succ_pos _, Nat.succ_pos _, rfl, rfl⟩
              · intro _; trivial
          · have hne1 : (t == p) = false := beq_false_of_ne htp
            have hne2 : (t == p + 1) = false := beq_false_of_ne htp1
            simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte]
            constructor
            · rw [ihf]
              constructor
              · rintro ⟨j, hj1, hj2, hej, hjp⟩
                exact ⟨j + 1, Nat.succ_lt_succ hj1, Nat.succ_lt_succ hj2, hej, hjp⟩
              · rintro ⟨j, hj1, hj2, hej, hjp⟩
                cases j with
                | zero => simp at hjp; exact absurd hjp.symm htp
                | succ j' => exact ⟨j', Nat.lt_of_succ_lt_succ hj1, Nat.lt_of_succ_lt_succ hj2, hej, hjp⟩
            · rw [iht]
              constructor
              · rintro ⟨j, hj1, hj2, hej, hjp⟩
                exact ⟨j + 1, Nat.succ_lt_succ hj1, Nat.succ_lt_succ hj2, hej, hjp⟩
              · rintro ⟨j, hj1, hj2, hej, hjp⟩
                cases j with
                | zero => simp at hjp; exact absurd hjp.symm htp1
                | succ j' => exact ⟨j', Nat.lt_of_succ_lt_succ hj1, Nat.lt_of_succ_lt_succ hj2, hej, hjp⟩
      · have hbf : b = false := by cases b <;> simp_all
        subst hbf
        simp only [Bool.false_eq_true, ↓reduceIte]
        constructor
        · rw [ihf]
          constructor
          · rintro ⟨j, hj1, hj2, hej, hjp⟩
            exact ⟨j + 1, Nat.succ_lt_succ hj1, Nat.succ_lt_succ hj2, hej, hjp⟩
          · rintro ⟨j, hj1, hj2, hej, hjp⟩
            cases j with
            | zero => simp at hej
            | succ j' => exact ⟨j', Nat.lt_of_succ_lt_succ hj1, Nat.lt_of_succ_lt_succ hj2, hej, hjp⟩
        · rw [iht]
          constructor
          · rintro ⟨j, hj1, hj2, hej, hjp⟩
            exact ⟨j + 1, Nat.succ_lt_succ hj1, Nat.succ_lt_succ hj2, hej, hjp⟩
          · rintro ⟨j, hj1, hj2, hej, hjp⟩
            cases j with
            | zero => simp at hej
            | succ j' => exact ⟨j', Nat.lt_of_succ_lt_succ hj1, Nat.lt_of_succ_lt_succ hj2, hej, hjp⟩

open Classical in
private theorem phiFamilyA_take_ones_eq_s21f (N r : Nat) (e : List Bool)
    (hr : 1 ≤ r) (hrN : r < N) (i : Nat) (hi : i ≤ N) :
    let ps := tenPositions N r
    ones ((phiFamilyA N r e).take i) +
      (if ∃ j, ∃ (hj1 : j < ps.length) (hj2 : j < e.length), e[j] = true ∧ ps[j] + 1 = i then 1 else 0) =
    ones ((dStar N r).take i) := by
  intro ps
  have hA := familyA_10_positions_disjoint N r hr hrN
  have hps_len : ps.length = Nat.min r (N - r) := hA.1
  have hgap : ∀ j1 j2 (h1 : j1 < ps.length) (h2 : j2 < ps.length), j1 < j2 → ps[j1] + 2 ≤ ps[j2] := by
    intro j1 j2 h1 h2 hij
    exact hA.2.2.2.2.1 j1 j2 (by rw [← hps_len]; exact h1) (by rw [← hps_len]; exact h2) hij
  have hget_W : ∀ t (ht : t < N),
      (phiFamilyA N r e)[t]'(by rw [phiFamilyA_length]; exact ht) =
        (phiLookup ps e t).getD ((dStar N r)[t]'(by rw [dStar_length]; exact ht)) := by
    intro t ht
    simp only [phiFamilyA, List.getElem_map, List.getElem_range]
    rw [getElem?_pos (dStar N r) t (by rw [dStar_length]; exact ht)]
    rfl
  induction i with
  | zero =>
    simp only [List.take_zero, ones, Nat.zero_add]
    have hno : ¬ ∃ j, ∃ (hj1 : j < ps.length) (hj2 : j < e.length), e[j] = true ∧ ps[j] + 1 = 0 := by
      rintro ⟨j, _, _, _, hj0⟩; omega
    simp only [hno, ↓reduceIte]
  | succ i ih =>
    have hi' : i < N := by omega
    have ih' := ih (by omega)
    rw [ones_take_succ_s21f (phiFamilyA N r e) i (by rw [phiFamilyA_length]; exact hi')]
    rw [ones_take_succ_s21f (dStar N r) i (by rw [dStar_length]; exact hi')]
    rw [hget_W i hi']
    have hspec := phiLookup_spec_s21f ps e i hgap
    cases hl : phiLookup ps e i with
    | some b =>
      cases b with
      | false =>
        obtain ⟨j, hj1, hj2, hej, hjp⟩ := hspec.1.mp hl
        have hnot_i : ¬ ∃ j', ∃ (hj1' : j' < ps.length) (hj2' : j' < e.length), e[j'] = true ∧ ps[j'] + 1 = i := by
          rintro ⟨j', hj1', _, _, hj'p⟩
          rcases Nat.lt_trichotomy j j' with hlt | heq | hgt
          · have hg := hgap j j' hj1 hj1' hlt; omega
          · subst heq; omega
          · have hg := hgap j' j hj1' hj1 hgt; omega
        have hyes_i1 : ∃ j', ∃ (hj1' : j' < ps.length) (hj2' : j' < e.length), e[j'] = true ∧ ps[j'] + 1 = i + 1 :=
          ⟨j, hj1, hj2, hej, by omega⟩
        have hd_true : (dStar N r)[i]'(by rw [dStar_length]; exact hi') = true := by
          have hj_m : j < Nat.min r (N - r) := by rw [← hps_len]; exact hj1
          have hbit := (hA.2.2.2.1 j hj_m).2.1
          have hpi : (tenPositions N r)[j]'(by rw [tenPositions_length_s21f]; exact hj_m) = i := hjp
          have hidx : (dStar N r)[i]'(by rw [dStar_length]; exact hi') =
              (dStar N r)[(tenPositions N r)[j]'(by rw [tenPositions_length_s21f]; exact hj_m)]'(by
                rw [dStar_length]; have := (hA.2.2.2.1 j hj_m).1; omega) := by
            congr 1; exact hpi.symm
          rw [hidx]; exact hbit
        simp only [hnot_i, ↓reduceIte, Nat.add_zero] at ih'
        simp only [hyes_i1, ↓reduceIte, Option.getD_some, hd_true]
        simp; omega
      | true =>
        obtain ⟨j, hj1, hj2, hej, hjp⟩ := hspec.2.mp hl
        have hyes_i : ∃ j', ∃ (hj1' : j' < ps.length) (hj2' : j' < e.length), e[j'] = true ∧ ps[j'] + 1 = i :=
          ⟨j, hj1, hj2, hej, hjp⟩
        have hnot_i1 : ¬ ∃ j', ∃ (hj1' : j' < ps.length) (hj2' : j' < e.length), e[j'] = true ∧ ps[j'] + 1 = i + 1 := by
          rintro ⟨j', hj1', _, _, hj'p⟩
          rcases Nat.lt_trichotomy j j' with hlt | heq | hgt
          · have hg := hgap j j' hj1 hj1' hlt; omega
          · subst heq; omega
          · have hg := hgap j' j hj1' hj1 hgt; omega
        have hd_false : (dStar N r)[i]'(by rw [dStar_length]; exact hi') = false := by
          have hj_m : j < Nat.min r (N - r) := by rw [← hps_len]; exact hj1
          have hbit := (hA.2.2.2.1 j hj_m).2.2
          have hpi : (tenPositions N r)[j]'(by rw [tenPositions_length_s21f]; exact hj_m) + 1 = i := hjp
          have hidx : (dStar N r)[i]'(by rw [dStar_length]; exact hi') =
              (dStar N r)[(tenPositions N r)[j]'(by rw [tenPositions_length_s21f]; exact hj_m) + 1]'(by
                rw [dStar_length]; exact (hA.2.2.2.1 j hj_m).1) :=
            getElem_congr_s21f _ _ hpi.symm
          rw [hidx]; exact hbit
        simp only [hyes_i, ↓reduceIte] at ih'
        simp only [hnot_i1, ↓reduceIte, Nat.add_zero, Option.getD_some, hd_false, Bool.false_eq_true]
        omega
    | none =>
      have hnot_i : ¬ ∃ j', ∃ (hj1' : j' < ps.length) (hj2' : j' < e.length), e[j'] = true ∧ ps[j'] + 1 = i := by
        rintro ⟨j', hj1', hj2', hej', hj'p⟩
        have : phiLookup ps e i = some true := hspec.2.mpr ⟨j', hj1', hj2', hej', hj'p⟩
        rw [hl] at this; contradiction
      have hnot_i1 : ¬ ∃ j', ∃ (hj1' : j' < ps.length) (hj2' : j' < e.length), e[j'] = true ∧ ps[j'] + 1 = i + 1 := by
        rintro ⟨j', hj1', hj2', hej', hj'p⟩
        have : phiLookup ps e i = some false := hspec.1.mpr ⟨j', hj1', hj2', hej', by omega⟩
        rw [hl] at this; contradiction
      simp only [hnot_i, ↓reduceIte, Nat.add_zero] at ih'
      simp only [hnot_i1, ↓reduceIte, Nat.add_zero, Option.getD_none]
      rw [ih']

private theorem phiFamilyA_take_ones_bounds_s21f (N r : Nat) (e : List Bool)
    (hr : 1 ≤ r) (hrN : r < N) (i : Nat) (hi : i ≤ N) :
    ones ((phiFamilyA N r e).take i) ≤ ones ((dStar N r).take i) ∧
    ones ((dStar N r).take i) ≤ ones ((phiFamilyA N r e).take i) + 1 := by
  classical
  have h := phiFamilyA_take_ones_eq_s21f N r e hr hrN i hi
  dsimp only at h
  split at h <;> omega

theorem phiFamilyA_ones (N r : Nat) (e : List Bool) (hr : 1 ≤ r) (hrN : r < N) :
    ones (phiFamilyA N r e) = r := by
  have hN : 1 ≤ N := by omega
  have htake := phiFamilyA_take_ones_eq_s21f N r e hr hrN N (Nat.le_refl N)
  have hA := familyA_10_positions_disjoint N r hr hrN
  have hno : ¬ ∃ j, ∃ (hj1 : j < (tenPositions N r).length) (hj2 : j < e.length),
      e[j] = true ∧ (tenPositions N r)[j] + 1 = N := by
    rintro ⟨j, hj1, _, _, hjN⟩
    have hj_m : j < Nat.min r (N - r) := by rw [← hA.1]; exact hj1
    have hlt := (hA.2.2.2.1 j hj_m).1
    omega
  simp only [hno, ↓reduceIte, Nat.add_zero] at htake
  rw [List.take_of_length_le (by rw [phiFamilyA_length]; exact Nat.le_refl _),
      List.take_of_length_le (by rw [dStar_length]; exact Nat.le_refl _)] at htake
  rw [htake, dStar_ones N r hN (by omega)]

/-- **Theorem A1 (`deficitMinus_familyA_le_two`, Tier 1, `(d)`)**:
    For all `1 ≤ r < N` and all `e : List Bool`, `W = phiFamilyA N r e` satisfies
    `ones ((rotL s (dStar N r)).take i) ≤ ones ((rotL s W).take i) + 1` for all `s < N, i ≤ N`,
    and hence `deficitMinus (phiFamilyA N r e) ≤ 2` unconditionally. -/
theorem deficitMinus_familyA_le_two (N r : Nat) (e : List Bool) (hr : 1 ≤ r) (hrN : r < N) :
    let W := phiFamilyA N r e
    (∀ s < N, ∀ i ≤ N,
      ones ((rotL s (dStar N r)).take i) ≤ ones ((rotL s W).take i) + 1) ∧
    deficitMinus W ≤ 2 := by
  intro W
  have hN : 1 ≤ N := by omega
  have hW_len : W.length = N := phiFamilyA_length N r e
  have hW_ones : ones W = r := phiFamilyA_ones N r e hr hrN
  have hd_len : (dStar N r).length = N := dStar_length N r
  have hd_ones : ones (dStar N r) = r := dStar_ones N r hN (by omega)
  have htake_diff : ∀ t ≤ N,
      ones (W.take t) ≤ ones ((dStar N r).take t) ∧
      ones ((dStar N r).take t) ≤ ones (W.take t) + 1 :=
    fun t ht => phiFamilyA_take_ones_bounds_s21f N r e hr hrN t ht
  have hrot_bound : ∀ s < N, ∀ i ≤ N,
      ones ((rotL s (dStar N r)).take i) ≤ ones ((rotL s W).take i) + 1 := by
    intro s hs i hi
    have hspW := ones_rotL_take_split_s21f W s i (by rw [hW_len]; exact hs) (by rw [hW_len]; exact hi)
    have hspD := ones_rotL_take_split_s21f (dStar N r) s i (by rw [hd_len]; exact hs) (by rw [hd_len]; exact hi)
    by_cases hsi : s + i ≤ N
    · have h1 := hspW.1 (by rw [hW_len]; exact hsi)
      have h2 := hspD.1 (by rw [hd_len]; exact hsi)
      have hs_b := htake_diff s (by omega)
      have hsi_b := htake_diff (s + i) hsi
      omega
    · have hlt : N < s + i := by omega
      have h1 := hspW.2 (by rw [hW_len]; exact hlt)
      have h2 := hspD.2 (by rw [hd_len]; exact hlt)
      rw [hW_len, hW_ones] at h1
      rw [hd_len, hd_ones] at h2
      have hs_b := htake_diff s (by omega)
      have hsi_b := htake_diff (s + i - N) (by omega)
      omega
  refine ⟨hrot_bound, ?_⟩
  apply deficitMinus_le_of_spec W (by rw [hW_len]; exact hN) 2
  intro s hs i hi
  rw [hW_len] at hs hi ⊢
  rw [hW_ones]
  have h1 := deficitMinus_spec (dStar N r) (by rw [hd_len]; exact hN) s (by rw [hd_len]; exact hs) i (by rw [hd_len]; exact hi)
  rw [hd_len, hd_ones, (deficit_dStar_eq_one N r hr hrN).1] at h1
  have h2 := hrot_bound s hs i hi
  have hmul : N * (ones ((rotL s (dStar N r)).take i) + 1) ≤ N * (ones ((rotL s W).take i) + 2) :=
    Nat.mul_le_mul_left N (by omega)
  exact Nat.le_trans h1 hmul

private def setAtBool_s21f : List Bool → Nat → Bool → List Bool
  | [], _, _ => []
  | _ :: xs, 0, b => b :: xs
  | x :: xs, n + 1, b => x :: setAtBool_s21f xs n b

private theorem setAtBool_length_s21f (l : List Bool) (n : Nat) (b : Bool) :
    (setAtBool_s21f l n b).length = l.length := by
  induction l generalizing n with
  | nil => simp [setAtBool_s21f]
  | cons x xs ih =>
    cases n with
    | zero => simp [setAtBool_s21f]
    | succ n' => simp [setAtBool_s21f, ih n']

private theorem setAtBool_getElem_s21f (l : List Bool) (n : Nat) (b : Bool) (k : Nat)
    (hk : k < l.length) :
    (setAtBool_s21f l n b)[k]'(by rw [setAtBool_length_s21f]; exact hk) =
      if k = n then b else l[k] := by
  induction l generalizing n k with
  | nil => simp at hk
  | cons x xs ih =>
    cases n with
    | zero =>
      cases k with
      | zero => simp [setAtBool_s21f]
      | succ k' => simp [setAtBool_s21f]
    | succ n' =>
      cases k with
      | zero => simp [setAtBool_s21f]
      | succ k' =>
        simp only [setAtBool_s21f, List.getElem_cons_succ]
        have hk' : k' < xs.length := by simp at hk; exact hk
        rw [ih n' k' hk']
        by_cases hkn : k' = n'
        · subst hkn; simp
        · simp [hkn, show k' + 1 ≠ n' + 1 by omega]

private def applySwapFlips_s21f (arr : List Bool) : List Nat → List Bool → List Bool
  | t :: ts, b :: bs =>
    let arr' := if b then setAtBool_s21f (setAtBool_s21f arr t false) (t + 1) true else arr
    applySwapFlips_s21f arr' ts bs
  | _, _ => arr

private theorem applySwapFlips_length_s21f (arr : List Bool) (ts : List Nat) (bs : List Bool) :
    (applySwapFlips_s21f arr ts bs).length = arr.length := by
  induction ts generalizing arr bs with
  | nil => simp [applySwapFlips_s21f]
  | cons t ts ih =>
    cases bs with
    | nil => simp [applySwapFlips_s21f]
    | cons b bs =>
      simp only [applySwapFlips_s21f]
      rw [ih]
      cases b <;> simp [setAtBool_length_s21f]

open Classical in
private theorem applySwapFlips_getElem_s21f (arr : List Bool) (ts : List Nat) (bs : List Bool)
    (hnd : ts.Nodup) (hts_gap : ∀ a ∈ ts, a + 1 ∉ ts) (hle : ts.length ≤ bs.length)
    (k : Nat) (hk : k < arr.length) :
    (applySwapFlips_s21f arr ts bs)[k]'(by rw [applySwapFlips_length_s21f]; exact hk) =
      if _h1 : ∃ idx, ∃ (hi : idx < ts.length), bs[idx]'(Nat.lt_of_lt_of_le hi hle) = true ∧ ts[idx] = k then false
      else if _h2 : ∃ idx, ∃ (hi : idx < ts.length), bs[idx]'(Nat.lt_of_lt_of_le hi hle) = true ∧ ts[idx] + 1 = k then true
      else arr[k] := by
  induction ts generalizing arr bs with
  | nil =>
    have h1 : ¬ ∃ idx, ∃ (hi : idx < ([] : List Nat).length),
        bs[idx]'(Nat.lt_of_lt_of_le hi hle) = true ∧ ([] : List Nat)[idx] = k := by
      rintro ⟨idx, hi, _⟩; simp at hi
    have h2 : ¬ ∃ idx, ∃ (hi : idx < ([] : List Nat).length),
        bs[idx]'(Nat.lt_of_lt_of_le hi hle) = true ∧ ([] : List Nat)[idx] + 1 = k := by
      rintro ⟨idx, hi, _⟩; simp at hi
    simp only [applySwapFlips_s21f, dif_neg h1, dif_neg h2]
  | cons t ts ih =>
    cases bs with
    | nil => simp at hle
    | cons b bs =>
      rw [List.nodup_cons] at hnd
      have hts_gap' : ∀ a ∈ ts, a + 1 ∉ ts := fun a ha hmem => hts_gap a (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hmem)
      have ht_not_succ : t + 1 ∉ ts := fun hmem => hts_gap t (List.mem_cons_self _ _) (List.mem_cons_of_mem _ hmem)
      have hsucc_not_t : ∀ a ∈ ts, a + 1 ≠ t := fun a ha heq => hts_gap a (List.mem_cons_of_mem _ ha) (heq ▸ List.mem_cons_self _ _)
      have hle' : ts.length ≤ bs.length := by simp at hle; exact hle
      let arr' := if b then setAtBool_s21f (setAtBool_s21f arr t false) (t + 1) true else arr
      have harr'_len : arr'.length = arr.length := by
        dsimp [arr']; cases b <;> simp [setAtBool_length_s21f]
      have ih_res := ih arr' bs hnd.2 hts_gap' hle' (by rw [harr'_len]; exact hk)
      change (applySwapFlips_s21f arr' ts bs)[k]'(by rw [applySwapFlips_length_s21f, harr'_len]; exact hk) = _
      rw [ih_res]
      by_cases hb : b = true
      · subst hb
        by_cases hkt : k = t
        · have h1_rhs : ∃ idx, ∃ (hi : idx < (t :: ts).length), (true :: bs)[idx]'(Nat.lt_of_lt_of_le hi hle) = true ∧ (t :: ts)[idx] = k :=
            ⟨0, Nat.succ_pos _, rfl, hkt.symm⟩
          simp only [dif_pos h1_rhs]
          split
          · rfl
          · split
            · rename_i h2
              obtain ⟨idx, hi, _, heq⟩ := h2
              exfalso; exact hsucc_not_t ts[idx] (List.getElem_mem hi) (by omega)
            · dsimp [arr']
              rw [setAtBool_getElem_s21f _ (t + 1) true k (by rw [setAtBool_length_s21f]; exact hk)]
              simp only [show k ≠ t + 1 by omega, ↓reduceIte]
              rw [setAtBool_getElem_s21f _ t false k hk, if_pos hkt]
        · by_cases hkt1 : k = t + 1
          · have h1_rhs : ¬ ∃ idx, ∃ (hi : idx < (t :: ts).length), (true :: bs)[idx]'(Nat.lt_of_lt_of_le hi hle) = true ∧ (t :: ts)[idx] = k := by
              rintro ⟨idx, hi, _, heq⟩
              cases idx with
              | zero => simp at heq; omega
              | succ idx' => exact ht_not_succ (by rw [← hkt1, ← heq]; exact List.getElem_mem (Nat.lt_of_succ_lt_succ hi))
            have h2_rhs : ∃ idx, ∃ (hi : idx < (t :: ts).length), (true :: bs)[idx]'(Nat.lt_of_lt_of_le hi hle) = true ∧ (t :: ts)[idx] + 1 = k :=
              ⟨0, Nat.succ_pos _, rfl, hkt1.symm⟩
            simp only [dif_neg h1_rhs, dif_pos h2_rhs]
            have h1_lhs : ¬ ∃ idx, ∃ (hi : idx < ts.length), bs[idx]'(Nat.lt_of_lt_of_le hi hle') = true ∧ ts[idx] = k := by
              rintro ⟨idx, hi, _, heq⟩; exact ht_not_succ (by rw [← hkt1, ← heq]; exact List.getElem_mem hi)
            have h2_lhs : ¬ ∃ idx, ∃ (hi : idx < ts.length), bs[idx]'(Nat.lt_of_lt_of_le hi hle') = true ∧ ts[idx] + 1 = k := by
              rintro ⟨idx, hi, _, heq⟩
              exact hnd.1 ((show t = ts[idx] by omega) ▸ List.getElem_mem hi)
            simp only [dif_neg h1_lhs, dif_neg h2_lhs]
            dsimp [arr']
            rw [setAtBool_getElem_s21f _ (t + 1) true k (by rw [setAtBool_length_s21f]; exact hk), if_pos hkt1]
          · have h1_iff : (∃ idx, ∃ (hi : idx < ts.length), bs[idx]'(Nat.lt_of_lt_of_le hi hle') = true ∧ ts[idx] = k) ↔
                (∃ idx, ∃ (hi : idx < (t :: ts).length), (true :: bs)[idx]'(Nat.lt_of_lt_of_le hi hle) = true ∧ (t :: ts)[idx] = k) := by
              constructor
              · rintro ⟨idx, hi, hb', heq⟩; exact ⟨idx + 1, Nat.succ_lt_succ hi, hb', heq⟩
              · rintro ⟨idx, hi, hb', heq⟩
                cases idx with
                | zero => simp at heq; exact absurd heq.symm hkt
                | succ idx' => exact ⟨idx', Nat.lt_of_succ_lt_succ hi, hb', heq⟩
            have h2_iff : (∃ idx, ∃ (hi : idx < ts.length), bs[idx]'(Nat.lt_of_lt_of_le hi hle') = true ∧ ts[idx] + 1 = k) ↔
                (∃ idx, ∃ (hi : idx < (t :: ts).length), (true :: bs)[idx]'(Nat.lt_of_lt_of_le hi hle) = true ∧ (t :: ts)[idx] + 1 = k) := by
              constructor
              · rintro ⟨idx, hi, hb', heq⟩; exact ⟨idx + 1, Nat.succ_lt_succ hi, hb', heq⟩
              · rintro ⟨idx, hi, hb', heq⟩
                cases idx with
                | zero => simp at heq; exact absurd heq.symm hkt1
                | succ idx' => exact ⟨idx', Nat.lt_of_succ_lt_succ hi, hb', heq⟩
            have harr'_k : arr'[k]'(by rw [harr'_len]; exact hk) = arr[k] := by
              dsimp [arr']
              rw [setAtBool_getElem_s21f _ (t + 1) true k (by rw [setAtBool_length_s21f]; exact hk)]
              simp only [hkt1, ↓reduceIte]
              rw [setAtBool_getElem_s21f _ t false k hk]
              simp only [hkt, ↓reduceIte]
            rw [harr'_k]
            by_cases h1l : ∃ idx, ∃ (hi : idx < ts.length), bs[idx]'(Nat.lt_of_lt_of_le hi hle') = true ∧ ts[idx] = k
            · rw [dif_pos h1l, dif_pos (h1_iff.mp h1l)]
            · rw [dif_neg h1l, dif_neg (fun h => h1l (h1_iff.mpr h))]
              by_cases h2l : ∃ idx, ∃ (hi : idx < ts.length), bs[idx]'(Nat.lt_of_lt_of_le hi hle') = true ∧ ts[idx] + 1 = k
              · rw [dif_pos h2l, dif_pos (h2_iff.mp h2l)]
              · rw [dif_neg h2l, dif_neg (fun h => h2l (h2_iff.mpr h))]
      · have hbf : b = false := by cases b <;> simp_all
        subst hbf
        have h1_iff : (∃ idx, ∃ (hi : idx < ts.length), bs[idx]'(Nat.lt_of_lt_of_le hi hle') = true ∧ ts[idx] = k) ↔
            (∃ idx, ∃ (hi : idx < (t :: ts).length), (false :: bs)[idx]'(Nat.lt_of_lt_of_le hi hle) = true ∧ (t :: ts)[idx] = k) := by
          constructor
          · rintro ⟨idx, hi, hb', heq⟩; exact ⟨idx + 1, Nat.succ_lt_succ hi, hb', heq⟩
          · rintro ⟨idx, hi, hb', heq⟩
            cases idx with
            | zero => simp at hb'
            | succ idx' => exact ⟨idx', Nat.lt_of_succ_lt_succ hi, hb', heq⟩
        have h2_iff : (∃ idx, ∃ (hi : idx < ts.length), bs[idx]'(Nat.lt_of_lt_of_le hi hle') = true ∧ ts[idx] + 1 = k) ↔
            (∃ idx, ∃ (hi : idx < (t :: ts).length), (false :: bs)[idx]'(Nat.lt_of_lt_of_le hi hle) = true ∧ (t :: ts)[idx] + 1 = k) := by
          constructor
          · rintro ⟨idx, hi, hb', heq⟩; exact ⟨idx + 1, Nat.succ_lt_succ hi, hb', heq⟩
          · rintro ⟨idx, hi, hb', heq⟩
            cases idx with
            | zero => simp at hb'
            | succ idx' => exact ⟨idx', Nat.lt_of_succ_lt_succ hi, hb', heq⟩
        dsimp only [arr'] at ih_res ⊢
        simp only [Bool.false_eq_true, ↓reduceIte] at ih_res ⊢
        by_cases h1l : ∃ idx, ∃ (hi : idx < ts.length), bs[idx]'(Nat.lt_of_lt_of_le hi hle') = true ∧ ts[idx] = k
        · rw [dif_pos h1l, dif_pos (h1_iff.mp h1l)]
        · rw [dif_neg h1l, dif_neg (fun h => h1l (h1_iff.mpr h))]
          by_cases h2l : ∃ idx, ∃ (hi : idx < ts.length), bs[idx]'(Nat.lt_of_lt_of_le hi hle') = true ∧ ts[idx] + 1 = k
          · rw [dif_pos h2l, dif_pos (h2_iff.mp h2l)]
          · rw [dif_neg h2l, dif_neg (fun h => h2l (h2_iff.mpr h))]

private def reconstructFamAWin_s21f (u v : List Bool) (L : Nat) : List Bool :=
  let ts := (List.range (L + 1)).filter fun t => u[t]?.getD false && !(u[t + 1]?.getD false)
  ((applySwapFlips_s21f u ts v).drop 1).take L

private theorem cycComplexity_pos_s21f (w : List Bool) (hw : 1 ≤ w.length) (L : Nat) :
    1 ≤ cycComplexity w L := by
  unfold cycComplexity
  have hinv := dedupWords_invariants (cyclicWindows w L)
  have hmem : cyclicWindow w L 0 ∈ dedupWords (cyclicWindows w L) := by
    apply (hinv.2 _).mpr
    exact List.mem_map.mpr ⟨0, List.mem_range.mpr hw, rfl⟩
  exact List.length_pos_of_mem hmem

private theorem filter_range_strict_mono_s21f (n : Nat) (p : Nat → Bool) :
    ∀ i j (hi : i < ((List.range n).filter p).length) (hj : j < ((List.range n).filter p).length),
      i < j → ((List.range n).filter p)[i] < ((List.range n).filter p)[j] := by
  induction n with
  | zero => intro i j hi; simp at hi
  | succ n ih =>
    rw [List.range_succ, List.filter_append]
    by_cases hp : p n = true
    · simp only [List.filter_cons, hp, ↓reduceIte, List.filter_nil]
      intro i j hi hj hij
      have hlt_n : ∀ x ∈ (List.range n).filter p, x < n := fun x hx =>
        List.mem_range.mp (List.mem_filter.mp hx).1
      rw [List.length_append, List.length_singleton] at hj
      by_cases hjn : j = ((List.range n).filter p).length
      · have hi_lt : i < ((List.range n).filter p).length := by omega
        rw [List.getElem_append_left hi_lt, List.getElem_append_right (by omega)]
        have hmem := List.getElem_mem hi_lt
        have hxn := hlt_n _ hmem
        simp [hjn]; exact hxn
      · have hj_lt : j < ((List.range n).filter p).length := by omega
        have hi_lt : i < ((List.range n).filter p).length := Nat.lt_trans hij hj_lt
        rw [List.getElem_append_left hi_lt, List.getElem_append_left hj_lt]
        exact ih i j hi_lt hj_lt hij
    · have hpf : p n = false := by cases h : p n <;> simp_all
      simp only [List.filter_cons, hpf, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil]
      exact ih

private theorem eq_of_strict_mono_mem_iff_s21f (l1 l2 : List Nat)
    (hm1 : ∀ i j (hi : i < l1.length) (hj : j < l1.length), i < j → l1[i] < l1[j])
    (hm2 : ∀ i j (hi : i < l2.length) (hj : j < l2.length), i < j → l2[i] < l2[j])
    (hmem : ∀ x, x ∈ l1 ↔ x ∈ l2) : l1 = l2 := by
  have hgen : ∀ k (a b : List Nat), a.length = k → b.length = k →
      (∀ i j (hi : i < a.length) (hj : j < a.length), i < j → a[i] < a[j]) →
      (∀ i j (hi : i < b.length) (hj : j < b.length), i < j → b[i] < b[j]) →
      (∀ x, x ∈ a ↔ x ∈ b) → a = b := by
    intro k
    induction k with
    | zero =>
      intro a b ha hb _ _ _
      rw [List.length_eq_zero.mp ha, List.length_eq_zero.mp hb]
    | succ k ih =>
      intro a b ha hb hma hmb hm
      cases a with
      | nil => simp at ha
      | cons x xs =>
        cases b with
        | nil => simp at hb
        | cons y ys =>
          have hxy : x = y := by
            have hx_b := (hm x).mp (List.mem_cons_self _ _)
            have hy_a := (hm y).mpr (List.mem_cons_self _ _)
            rcases List.mem_cons.mp hx_b with rfl | hxs
            · rfl
            · rcases List.mem_cons.mp hy_a with rfl | hya
              · rfl
              · obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hxs
                obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hya
                have h1 := hmb 0 (i + 1) (Nat.succ_pos _) (Nat.succ_lt_succ hi) (Nat.succ_pos i)
                have h2 := hma 0 (j + 1) (Nat.succ_pos _) (Nat.succ_lt_succ hj) (Nat.succ_pos j)
                simp only [List.getElem_cons_zero, List.getElem_cons_succ, hi_eq, hj_eq] at h1 h2
                omega
          subst hxy
          congr 1
          have hx_not_xs : x ∉ xs := by
            intro hmem_x
            obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hmem_x
            have h1 := hma 0 (i + 1) (Nat.succ_pos _) (Nat.succ_lt_succ hi) (Nat.succ_pos i)
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, hi_eq] at h1
            omega
          have hx_not_ys : x ∉ ys := by
            intro hmem_x
            obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hmem_x
            have h1 := hmb 0 (i + 1) (Nat.succ_pos _) (Nat.succ_lt_succ hi) (Nat.succ_pos i)
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, hi_eq] at h1
            omega
          apply ih xs ys (by simp at ha; exact ha) (by simp at hb; exact hb)
          · intro i j hi hj hij
            exact hma (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij)
          · intro i j hi hj hij
            exact hmb (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij)
          · intro z
            by_cases hzx : z = x
            · subst hzx; exact ⟨fun h => absurd h hx_not_xs, fun h => absurd h hx_not_ys⟩
            · constructor
              · intro hz
                rcases List.mem_cons.mp ((hm z).mp (List.mem_cons_of_mem _ hz)) with rfl | hzy
                · exact absurd rfl hzx
                · exact hzy
              · intro hz
                rcases List.mem_cons.mp ((hm z).mpr (List.mem_cons_of_mem _ hz)) with rfl | hzx'
                · exact absurd rfl hzx
                · exact hzx'
  have hnd1 := nodup_of_strict_mono_getElem_s21f l1 hm1
  have hnd2 := nodup_of_strict_mono_getElem_s21f l2 hm2
  have hlen1 : l1.length ≤ l2.length := nodup_length_le_of_subset l1 l2 hnd1 (fun x hx => (hmem x).mp hx)
  have hlen2 : l2.length ≤ l1.length := nodup_length_le_of_subset l2 l1 hnd2 (fun x hx => (hmem x).mpr hx)
  exact hgen l1.length l1 l2 rfl (by omega) hm1 hm2 hmem

private theorem cycFamA_ts_mem_iff_s21f (N r L s' : Nat)
    (hr : 1 ≤ r) (hrN : r < N) (hL2 : L + 2 ≤ N) (_hs' : s' < N) :
    let u := cyclicWindow (dStar N r) (L + 2) s'
    let ts := (List.range (L + 1)).filter fun t => u[t]?.getD false && !(u[t + 1]?.getD false)
    ∀ t, t ∈ ts ↔ t < L + 1 ∧ (s' + t) % N ∈ tenPositions N r := by
  intro u ts t
  have hN : 1 ≤ N := by omega
  have hA := familyA_10_positions_disjoint N r hr hrN
  have hu_len : u.length = L + 2 := by
    dsimp [u, cyclicWindow]
    rw [List.length_take, rotL_length, dStar_length, Nat.min_eq_left hL2]
  have hu_get : ∀ i (hi : i < L + 2),
      u[i]'(by rw [hu_len]; exact hi) =
        (dStar N r)[(s' + i) % N]'(by rw [dStar_length]; exact Nat.mod_lt _ hN) := by
    intro i hi
    dsimp [u, cyclicWindow]
    rw [List.getElem_take, rotL_getElem s' (dStar N r) i (by rw [rotL_length, dStar_length]; exact Nat.lt_of_lt_of_le hi hL2)]
    simp only [dStar_length]
  dsimp [ts]
  rw [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨ht, hcond⟩
    have ht1 : t < L + 2 := by omega
    have ht2 : t + 1 < L + 2 := by omega
    rw [getElem?_pos u t (by rw [hu_len]; exact ht1),
        getElem?_pos u (t + 1) (by rw [hu_len]; exact ht2)] at hcond
    simp only [Option.getD_some, Bool.and_eq_true, Bool.not_eq_true'] at hcond
    rw [hu_get t ht1, hu_get (t + 1) ht2] at hcond
    refine ⟨ht, (hA.2.2.2.2.2 ((s' + t) % N) (Nat.mod_lt _ hN)).mpr ?_⟩
    have hmod1 : ((s' + t) % N + 1) % N = (s' + (t + 1)) % N := by
      rw [Nat.add_mod ((s' + t) % N) 1 N, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hcongr : (dStar N r)[((s' + t) % N + 1) % N]'(by rw [dStar_length]; exact Nat.mod_lt _ hN) =
        (dStar N r)[(s' + (t + 1)) % N]'(by rw [dStar_length]; exact Nat.mod_lt _ hN) := by
      congr 1
    rw [hcongr]
    exact hcond
  · rintro ⟨ht, hp⟩
    refine ⟨ht, ?_⟩
    have ht1 : t < L + 2 := by omega
    have ht2 : t + 1 < L + 2 := by omega
    rw [getElem?_pos u t (by rw [hu_len]; exact ht1),
        getElem?_pos u (t + 1) (by rw [hu_len]; exact ht2)]
    simp only [Option.getD_some, Bool.and_eq_true, Bool.not_eq_true']
    rw [hu_get t ht1, hu_get (t + 1) ht2]
    have hmod1 : (s' + (t + 1)) % N = ((s' + t) % N + 1) % N := by
      rw [Nat.add_mod ((s' + t) % N) 1 N, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hcongr : (dStar N r)[(s' + (t + 1)) % N]'(by rw [dStar_length]; exact Nat.mod_lt _ hN) =
        (dStar N r)[((s' + t) % N + 1) % N]'(by rw [dStar_length]; exact Nat.mod_lt _ hN) := by
      congr 1
    rw [hcongr]
    exact (hA.2.2.2.2.2 ((s' + t) % N) (Nat.mod_lt _ hN)).mp hp

private theorem cycFamA_ts_le_ceil_s21f (N r L s : Nat)
    (hr : 1 ≤ r) (hrN : r < N) (hL : 1 ≤ L) (hL2 : L + 2 ≤ N) (hs : s < N) :
    let s' := (s + N - 1) % N
    let u := cyclicWindow (dStar N r) (L + 2) s'
    let ts := (List.range (L + 1)).filter fun t => u[t]?.getD false && !(u[t + 1]?.getD false)
    ts.length ≤ (L * Nat.min r (N - r) + N - 1) / N + 1 := by
  intro s' u ts
  have hN : 1 ≤ N := by omega
  have hs' : s' < N := Nat.mod_lt _ hN
  have hA := familyA_10_positions_disjoint N r hr hrN
  have hts_mem_iff := cycFamA_ts_mem_iff_s21f N r L s' hr hrN hL2 hs'
  have hts_nodup : ts.Nodup :=
    nodup_of_strict_mono_getElem_s21f ts (filter_range_strict_mono_s21f (L + 1) _)
  have hmap_nd : ∀ (f : Nat → Nat) (l : List Nat), l.Nodup → (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup := by
    intro f l hnd hi
    induction l with
    | nil => simp
    | cons x xs ihx =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, ihx hnd.2 (fun a ha b hb => hi a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
      rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
      exact hnd.1 ((hi y (List.mem_cons_of_mem _ hy) x (List.mem_cons_self _ _) hfy) ▸ hy)
  by_cases h2r : 2 * r ≤ N
  · have hmr : Nat.min r (N - r) = r := Nat.min_eq_left (by omega)
    rw [hmr]
    let ts1 := ts.filter (fun t => decide (1 ≤ t))
    have hts_split : ts.length ≤ ts1.length + 1 := by
      have h01 : ∀ (l : List Nat), l.Nodup → l.length ≤ (l.filter (fun t => decide (1 ≤ t))).length + 1 := by
        intro l hnd
        induction l with
        | nil => simp
        | cons x xs ihx =>
          rw [List.nodup_cons] at hnd
          simp only [List.filter_cons]
          by_cases hx0 : x = 0
          · subst hx0
            have hnot0 : 0 ∉ xs := hnd.1
            have hxs_pos : ∀ y ∈ xs, decide (1 ≤ y) = true := fun y hy =>
              decide_eq_true (Nat.pos_of_ne_zero (fun hy0 => hnot0 (hy0 ▸ hy)))
            have hfilt : xs.filter (fun t => decide (1 ≤ t)) = xs := List.filter_eq_self.mpr hxs_pos
            simp [hfilt]
          · have h1x : decide (1 ≤ x) = true := decide_eq_true (Nat.pos_of_ne_zero hx0)
            simp only [h1x, ↓reduceIte, List.length_cons]
            have := ihx hnd.2
            omega
      exact h01 ts hts_nodup
    let idx1 := ts1.map (· - 1)
    have hidx1_nd : idx1.Nodup := by
      apply hmap_nd _ ts1 (hts_nodup.filter _)
      intro a ha b hb heq
      have ha1 : 1 ≤ a := of_decide_eq_true (List.mem_filter.mp ha).2
      have hb1 : 1 ≤ b := of_decide_eq_true (List.mem_filter.mp hb).2
      omega
    let onesList := (List.range L).filter fun k => ((rotL s (dStar N r)).take L)[k]!
    have hones_len : onesList.length = ones ((rotL s (dStar N r)).take L) := by
      have hgen : ∀ (l : List Bool), ((List.range l.length).filter fun k => l[k]!).length = ones l := by
        intro l
        induction l with
        | nil => simp [ones]
        | cons b bs ihb =>
          have hrng : List.range (bs.length + 1) = 0 :: (List.range bs.length).map (· + 1) := by
            clear ihb hidx1_nd hts_split hts_nodup hts_mem_iff
            induction bs.length with
            | zero => rfl
            | succ m' ihm =>
              conv => lhs; rw [List.range_succ, ihm]
              rw [List.range_succ, List.map_append, List.map_singleton, List.cons_append]
          have hfilt_map : ∀ (xs : List Nat) (p : Nat → Bool),
              (xs.map (· + 1)).filter p = ((xs.filter (fun k => p (k + 1))).map (· + 1)) := by
            intro xs p
            induction xs with
            | nil => rfl
            | cons x xs ihx =>
              simp only [List.map_cons, List.filter_cons]
              cases p (x + 1) <;> simp [ihx]
          simp only [List.length_cons]
          rw [hrng, List.filter_cons, hfilt_map]
          have hcongr : (List.range bs.length).filter (fun k => (b :: bs)[k + 1]!) =
              (List.range bs.length).filter (fun k => bs[k]!) := by
            apply List.filter_congr
            intro k hk
            have hk_lt : k < bs.length := List.mem_range.mp hk
            rw [getElem!_pos (b :: bs) (k + 1) (by simp; omega), getElem!_pos bs k hk_lt]
            rfl
          cases b <;> simp [List.length_map, hcongr, ihb, ones] <;> omega
      have hlen_take : ((rotL s (dStar N r)).take L).length = L := by
        rw [List.length_take, rotL_length, dStar_length, Nat.min_eq_left (by omega)]
      conv => rhs; rw [← hgen ((rotL s (dStar N r)).take L)]
      rw [hlen_take]
    have hsub1 : ∀ k ∈ idx1, k ∈ onesList := by
      intro k hk
      rcases List.mem_map.mp hk with ⟨t, ht_mem, rfl⟩
      have ht_ts := (List.mem_filter.mp ht_mem).1
      have ht1 : 1 ≤ t := of_decide_eq_true (List.mem_filter.mp ht_mem).2
      obtain ⟨ht_lt, hp_mem⟩ := (hts_mem_iff t).mp ht_ts
      have ht1_lt : t - 1 < L := by omega
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr ht1_lt, ?_⟩
      have hlen_take : ((rotL s (dStar N r)).take L).length = L := by
        rw [List.length_take, rotL_length, dStar_length, Nat.min_eq_left (by omega)]
      rw [getElem!_pos _ (t - 1) (by rw [hlen_take]; exact ht1_lt), List.getElem_take,
          rotL_getElem s (dStar N r) (t - 1) (by rw [rotL_length, dStar_length]; omega)]
      simp only [dStar_length]
      have hmod_eq : (s + (t - 1)) % N = (s' + t) % N := by
        have h1 : (s' + t) % N = ((s + N - 1) + t) % N := by
          dsimp [s']; rw [Nat.add_mod ((s + N - 1) % N) t N, Nat.mod_mod, ← Nat.add_mod]
        have h2 : s + N - 1 + t = (s + (t - 1)) + 1 * N := by omega
        rw [h1, h2, Nat.add_mul_mod_self_right]
      have hcongr : (dStar N r)[(s + (t - 1)) % N]'(by rw [dStar_length]; exact Nat.mod_lt _ hN) =
          (dStar N r)[(s' + t) % N]'(by rw [dStar_length]; exact Nat.mod_lt _ hN) := by
        congr 1
      rw [hcongr]
      exact ((hA.2.2.2.2.2 ((s' + t) % N) (Nat.mod_lt _ hN)).mp hp_mem).1
    have hle_ones := nodup_length_le_of_subset idx1 onesList hidx1_nd hsub1
    rw [List.length_map, hones_len] at hle_ones
    have hceil := dStar_ones_rotL_le_ceil_s21f N r s L hN (by omega) (by omega)
    omega
  · have hm_nr : Nat.min r (N - r) = N - r := Nat.min_eq_right (by omega)
    rw [hm_nr]
    let tsL := ts.filter (fun t => decide (t < L))
    have hts_split : ts.length ≤ tsL.length + 1 := by
      have h0L : ∀ (l : List Nat), l.Nodup → (∀ x ∈ l, x < L + 1) →
          l.length ≤ (l.filter (fun t => decide (t < L))).length + 1 := by
        intro l hnd hlt
        induction l with
        | nil => simp
        | cons x xs ihx =>
          rw [List.nodup_cons] at hnd
          simp only [List.filter_cons]
          by_cases hxL : x = L
          · have hnotL : L ∉ xs := hxL ▸ hnd.1
            have hxs_lt : ∀ y ∈ xs, decide (y < L) = true := fun y hy => by
              have hy1 := hlt y (List.mem_cons_of_mem _ hy)
              exact decide_eq_true (by have hne : y ≠ L := fun h => hnotL (h ▸ hy); omega)
            have hfilt : xs.filter (fun t => decide (t < L)) = xs := List.filter_eq_self.mpr hxs_lt
            have hx_not_lt : decide (x < L) = false := decide_eq_false (by omega)
            simp [hx_not_lt, hfilt]
          · have hxl : x < L := by have := hlt x (List.mem_cons_self _ _); omega
            simp only [decide_eq_true hxl, ↓reduceIte, List.length_cons]
            have := ihx hnd.2 (fun y hy => hlt y (List.mem_cons_of_mem _ hy))
            omega
      exact h0L ts hts_nodup (fun t ht => ((hts_mem_iff t).mp ht).1)
    let zerosList := (List.range L).filter fun k => !((rotL s (dStar N r)).take L)[k]!
    have hzeros_len : zerosList.length + ones ((rotL s (dStar N r)).take L) = L := by
      have hgen : ∀ (l : List Bool), ((List.range l.length).filter fun k => !l[k]!).length + ones l = l.length := by
        intro l
        induction l with
        | nil => simp [ones]
        | cons b bs ihb =>
          have hrng : List.range (bs.length + 1) = 0 :: (List.range bs.length).map (· + 1) := by
            clear ihb hts_split hts_nodup hts_mem_iff
            induction bs.length with
            | zero => rfl
            | succ m' ihm =>
              conv => lhs; rw [List.range_succ, ihm]
              rw [List.range_succ, List.map_append, List.map_singleton, List.cons_append]
          have hfilt_map : ∀ (xs : List Nat) (p : Nat → Bool),
              (xs.map (· + 1)).filter p = ((xs.filter (fun k => p (k + 1))).map (· + 1)) := by
            intro xs p
            induction xs with
            | nil => rfl
            | cons x xs ihx =>
              simp only [List.map_cons, List.filter_cons]
              cases p (x + 1) <;> simp [ihx]
          simp only [List.length_cons]
          rw [hrng, List.filter_cons, hfilt_map]
          have hcongr : (List.range bs.length).filter (fun k => !(b :: bs)[k + 1]!) =
              (List.range bs.length).filter (fun k => !bs[k]!) := by
            apply List.filter_congr
            intro k hk
            have hk_lt : k < bs.length := List.mem_range.mp hk
            rw [getElem!_pos (b :: bs) (k + 1) (by simp; omega), getElem!_pos bs k hk_lt]
            rfl
          cases b <;> simp [List.length_map, hcongr, ihb, ones] <;> omega
      have hlen_take : ((rotL s (dStar N r)).take L).length = L := by
        rw [List.length_take, rotL_length, dStar_length, Nat.min_eq_left (by omega)]
      have hg := hgen ((rotL s (dStar N r)).take L)
      rwa [hlen_take] at hg
    have hsub0 : ∀ t ∈ tsL, t ∈ zerosList := by
      intro t ht_mem
      have ht_ts := (List.mem_filter.mp ht_mem).1
      have htL : t < L := of_decide_eq_true (List.mem_filter.mp ht_mem).2
      obtain ⟨_, hp_mem⟩ := (hts_mem_iff t).mp ht_ts
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr htL, ?_⟩
      have hlen_take : ((rotL s (dStar N r)).take L).length = L := by
        rw [List.length_take, rotL_length, dStar_length, Nat.min_eq_left (by omega)]
      rw [getElem!_pos _ t (by rw [hlen_take]; exact htL), List.getElem_take,
          rotL_getElem s (dStar N r) t (by rw [rotL_length, dStar_length]; omega)]
      simp only [dStar_length]
      have hmod_eq : (s + t) % N = ((s' + t) % N + 1) % N := by
        have h1 : ((s' + t) % N + 1) % N = (s' + t + 1) % N := by
          rw [Nat.add_mod ((s' + t) % N) 1 N, Nat.mod_mod, ← Nat.add_mod]
        have h2 : (s' + t + 1) % N = (s + N - 1 + t + 1) % N := by
          dsimp [s']
          rw [Nat.add_assoc ((s + N - 1) % N) t 1, Nat.add_mod ((s + N - 1) % N) (t + 1) N,
              Nat.mod_mod, ← Nat.add_mod, ← Nat.add_assoc]
        have h3 : s + N - 1 + t + 1 = (s + t) + 1 * N := by omega
        rw [h1, h2, h3, Nat.add_mul_mod_self_right]
      have hfalse := ((hA.2.2.2.2.2 ((s' + t) % N) (Nat.mod_lt _ hN)).mp hp_mem).2
      rw [getElem_congr_s21f (by rw [dStar_length]; exact Nat.mod_lt _ hN)
            (by rw [dStar_length]; exact Nat.mod_lt _ hN) hmod_eq, hfalse]
      rfl
    have hle_zeros := nodup_length_le_of_subset tsL zerosList (hts_nodup.filter _) hsub0
    have hfloor := dStar_ones_rotL_ge_floor_s21f N r s L hN (by omega) (by omega)
    have hceil_sub := ceil_mul_sub_eq_s21f L (N - r) N hN (by omega)
    rw [show N - (N - r) = r by omega] at hceil_sub
    omega

private theorem cycFamA_ts_aligned_s21f (N r L s' : Nat)
    (hr : 1 ≤ r) (hrN : r < N) (hL2 : L + 2 ≤ N) (hs' : s' < N) :
    let m := Nat.min r (N - r)
    let ps := tenPositions N r
    let u := cyclicWindow (dStar N r) (L + 2) s'
    let ts := (List.range (L + 1)).filter fun t => u[t]?.getD false && !(u[t + 1]?.getD false)
    ∃ j0 : Nat, j0 < m ∧
      ∀ k (hk : k < ts.length),
        ps[(j0 + k) % m]'(by rw [tenPositions_length_s21f]; exact Nat.mod_lt _ (Nat.le_min.mpr ⟨hr, by omega⟩)) =
          (s' + ts[k]) % N := by
  intro m ps u ts
  have hN : 1 ≤ N := by omega
  have hm_pos : 1 ≤ m := Nat.le_min.mpr ⟨hr, by omega⟩
  have hA := familyA_10_positions_disjoint N r hr hrN
  have hps_len : ps.length = m := hA.1
  have hts_mem_iff := cycFamA_ts_mem_iff_s21f N r L s' hr hrN hL2 hs'
  have hts_mono := filter_range_strict_mono_s21f (L + 1) (fun t => u[t]?.getD false && !(u[t + 1]?.getD false))
  have hps_mono : ∀ a b (ha : a < m) (hb : b < m), a < b →
      ps[a]'(by rw [hps_len]; exact ha) < ps[b]'(by rw [hps_len]; exact hb) := by
    intro a b ha hb hab
    have := hA.2.2.2.2.1 a b ha hb hab
    dsimp [ps] at *; omega
  by_cases hts_nil : ts = []
  · refine ⟨0, hm_pos, fun k hk => ?_⟩
    rw [hts_nil] at hk; simp at hk
  · have hts_pos : 0 < ts.length := Nat.pos_of_ne_zero (fun h => hts_nil (List.length_eq_zero.mp h))
    let t0 := ts[0]'hts_pos
    have ht0_mem : t0 ∈ ts := List.getElem_mem hts_pos
    have hp0_mem := ((hts_mem_iff t0).mp ht0_mem).2
    obtain ⟨j0, hj0_len, hj0_eq⟩ := List.mem_iff_getElem.mp hp0_mem
    have hj0_m : j0 < m := by rw [← hps_len]; exact hj0_len
    refine ⟨j0, hj0_m, fun k hk => ?_⟩
    induction k with
    | zero =>
      simp only [Nat.add_zero, Nat.mod_eq_of_lt hj0_m]
      exact hj0_eq
    | succ k ihk =>
      have hk_lt : k < ts.length := Nat.lt_trans (Nat.lt_succ_self k) hk
      have hjk_eq : ps[(j0 + k) % m]'(by rw [hps_len]; exact Nat.mod_lt _ hm_pos) = (s' + ts[k]) % N := ihk hk_lt
      have htk_mem : ts[k] ∈ ts := List.getElem_mem hk_lt
      have htk1_mem : ts[k + 1] ∈ ts := List.getElem_mem hk
      have hpk1_mem := ((hts_mem_iff ts[k + 1]).mp htk1_mem).2
      obtain ⟨j', hj'_len, hj'_eq⟩ := List.mem_iff_getElem.mp hpk1_mem
      have hj'_m : j' < m := by rw [← hps_len]; exact hj'_len
      have htk_lt_k1 : ts[k] < ts[k + 1] := hts_mono k (k + 1) hk_lt hk (Nat.lt_succ_self k)
      have htk_lt_L1 : ts[k] < L + 1 := ((hts_mem_iff ts[k]).mp htk_mem).1
      have htk1_lt_L1 : ts[k + 1] < L + 1 := ((hts_mem_iff ts[k + 1]).mp htk1_mem).1
      have hno_mid : ∀ t_mid, ts[k] < t_mid → t_mid < ts[k + 1] → (s' + t_mid) % N ∉ ps := by
        intro t_mid hm1 hm2 hmem_mid
        have ht_mid_ts : t_mid ∈ ts := (hts_mem_iff t_mid).mpr ⟨by omega, hmem_mid⟩
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp ht_mid_ts
        have hm1' : ts[k]'hk_lt < ts[idx]'hidx_lt := hidx_eq.symm ▸ hm1
        have hm2' : ts[idx]'hidx_lt < ts[k + 1]'hk := hidx_eq.symm ▸ hm2
        rcases Nat.lt_trichotomy idx (k + 1) with hlt | heq | hgt
        · have hle_k : idx ≤ k := by omega
          rcases Nat.eq_or_lt_of_le hle_k with rfl | hlt_k
          · omega
          · have h_lt : ts[idx]'hidx_lt < ts[k]'hk_lt := hts_mono idx k hidx_lt hk_lt hlt_k; omega
        · subst heq; omega
        · have h_lt : ts[k + 1]'hk < ts[idx]'hidx_lt := hts_mono (k + 1) idx hk hidx_lt hgt; omega
      have hjk_m : (j0 + k) % m < m := Nat.mod_lt _ hm_pos
      have hj_ne : j' ≠ (j0 + k) % m := by
        intro heq
        have hj'_eq_same : ps[(j0 + k) % m]'(by rw [hps_len]; exact hjk_m) = (s' + ts[k + 1]) % N := by
          have hc : ps[(j0 + k) % m]'(by rw [hps_len]; exact hjk_m) = ps[j']'hj'_len := by
            congr 1; exact heq.symm
          exact hc.trans hj'_eq
        have hdiff := hjk_eq.symm.trans hj'_eq_same
        have hmod_lt : ts[k + 1] - ts[k] < N := by omega
        have h1 : (s' + ts[k + 1]) % N = ((s' + ts[k]) % N + (ts[k + 1] - ts[k])) % N := by
          rw [Nat.add_mod ((s' + ts[k]) % N), Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
        rw [← hdiff] at h1
        have hrem_ltN : (s' + ts[k]) % N < N := Nat.mod_lt _ hN
        by_cases hrem : (s' + ts[k]) % N + (ts[k + 1] - ts[k]) < N
        · rw [Nat.mod_eq_of_lt hrem] at h1; omega
        · have heq2 : (s' + ts[k]) % N + (ts[k + 1] - ts[k]) =
              ((s' + ts[k]) % N + (ts[k + 1] - ts[k]) - N) + 1 * N := by omega
          have hmod_r : ((s' + ts[k]) % N + (ts[k + 1] - ts[k]) - N) % N =
              (s' + ts[k]) % N + (ts[k + 1] - ts[k]) - N := Nat.mod_eq_of_lt (by omega)
          conv at h1 => rhs; rw [heq2, Nat.add_mul_mod_self_right, hmod_r]
          omega
      have hj'_next : j' = ((j0 + k) % m + 1) % m := by
        by_cases hwrap : s' + ts[k + 1] < N
        · have hpk_val : ps[(j0 + k) % m]'(by rw [hps_len]; exact hjk_m) = s' + ts[k] :=
            hjk_eq.trans (Nat.mod_eq_of_lt (by omega))
          have hpk1_val : ps[j']'(by rw [hps_len]; exact hj'_m) = s' + ts[k + 1] :=
            hj'_eq.trans (Nat.mod_eq_of_lt hwrap)
          have hjk_lt_j' : (j0 + k) % m < j' := by
            apply Classical.byContradiction; intro hge
            have hlt : j' < (j0 + k) % m := by omega
            have := hps_mono j' ((j0 + k) % m) hj'_m hjk_m hlt
            omega
          have hj'_eq_succ : j' = (j0 + k) % m + 1 := by
            apply Classical.byContradiction; intro hne
            have hmid_idx : (j0 + k) % m + 1 < j' := by omega
            have hlt1 := hps_mono ((j0 + k) % m) ((j0 + k) % m + 1) hjk_m (by omega) (Nat.lt_succ_self _)
            have hlt2 := hps_mono ((j0 + k) % m + 1) j' (by omega) hj'_m hmid_idx
            let p_mid := ps[(j0 + k) % m + 1]'(by rw [hps_len]; omega)
            have ht_mid_ex : ts[k] < p_mid - s' ∧ p_mid - s' < ts[k + 1] ∧ (s' + (p_mid - s')) % N = p_mid := by
              have h1 : s' + ts[k] < p_mid := by rw [← hpk_val]; exact hlt1
              have h2 : p_mid < s' + ts[k + 1] := by rw [← hpk1_val]; exact hlt2
              refine ⟨by omega, by omega, ?_⟩
              rw [show s' + (p_mid - s') = p_mid by omega, Nat.mod_eq_of_lt (by omega)]
            exact hno_mid (p_mid - s') ht_mid_ex.1 ht_mid_ex.2.1
              (ht_mid_ex.2.2.symm ▸ List.getElem_mem (by rw [hps_len]; omega))
          have hlt_m : (j0 + k) % m + 1 < m := by omega
          rw [hj'_eq_succ, Nat.mod_eq_of_lt hlt_m]
        · by_cases hwrap_k : N ≤ s' + ts[k]
          · have hpk_val : ps[(j0 + k) % m]'(by rw [hps_len]; exact hjk_m) = s' + ts[k] - N := by
              refine hjk_eq.trans ?_
              have heq : s' + ts[k] = (s' + ts[k] - N) + 1 * N := by omega
              conv => lhs; rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            have hpk1_val : ps[j']'(by rw [hps_len]; exact hj'_m) = s' + ts[k + 1] - N := by
              refine hj'_eq.trans ?_
              have heq : s' + ts[k + 1] = (s' + ts[k + 1] - N) + 1 * N := by omega
              conv => lhs; rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            have hjk_lt_j' : (j0 + k) % m < j' := by
              apply Classical.byContradiction; intro hge
              have hlt : j' < (j0 + k) % m := by omega
              have := hps_mono j' ((j0 + k) % m) hj'_m hjk_m hlt
              omega
            have hj'_eq_succ : j' = (j0 + k) % m + 1 := by
              apply Classical.byContradiction; intro hne
              have hmid_idx : (j0 + k) % m + 1 < j' := by omega
              have hlt1 := hps_mono ((j0 + k) % m) ((j0 + k) % m + 1) hjk_m (by omega) (Nat.lt_succ_self _)
              have hlt2 := hps_mono ((j0 + k) % m + 1) j' (by omega) hj'_m hmid_idx
              let p_mid := ps[(j0 + k) % m + 1]'(by rw [hps_len]; omega)
              let t_mid := p_mid + N - s'
              have h1 : s' + ts[k] - N < p_mid := by rw [← hpk_val]; exact hlt1
              have h2 : p_mid < s' + ts[k + 1] - N := by rw [← hpk1_val]; exact hlt2
              have hmod : (s' + t_mid) % N = p_mid := by
                have : s' + t_mid = p_mid + 1 * N := by dsimp [t_mid]; omega
                rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
              exact hno_mid t_mid (by dsimp [t_mid]; omega) (by dsimp [t_mid]; omega)
                (hmod.symm ▸ List.getElem_mem (by rw [hps_len]; omega))
            have hlt_m : (j0 + k) % m + 1 < m := by omega
            rw [hj'_eq_succ, Nat.mod_eq_of_lt hlt_m]
          · have hsk_lt : s' + ts[k] < N := by omega
            have hpk_val : ps[(j0 + k) % m]'(by rw [hps_len]; exact hjk_m) = s' + ts[k] :=
              hjk_eq.trans (Nat.mod_eq_of_lt hsk_lt)
            have hpk1_val : ps[j']'(by rw [hps_len]; exact hj'_m) = s' + ts[k + 1] - N := by
              refine hj'_eq.trans ?_
              have heq : s' + ts[k + 1] = (s' + ts[k + 1] - N) + 1 * N := by omega
              conv => lhs; rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            have hjk_last : (j0 + k) % m = m - 1 := by
              apply Classical.byContradiction; intro hne
              have hlt_m : (j0 + k) % m + 1 < m := by omega
              have hlt1 := hps_mono ((j0 + k) % m) ((j0 + k) % m + 1) hjk_m hlt_m (Nat.lt_succ_self _)
              let p_mid := ps[(j0 + k) % m + 1]'(by rw [hps_len]; exact hlt_m)
              have hp_lt_N : p_mid + 1 < N := (hA.2.2.2.1 ((j0 + k) % m + 1) hlt_m).1
              have h1 : s' + ts[k] < p_mid := by rw [← hpk_val]; exact hlt1
              let t_mid := p_mid - s'
              have hmod : (s' + t_mid) % N = p_mid := by
                rw [show s' + t_mid = p_mid by dsimp [t_mid]; omega, Nat.mod_eq_of_lt (by omega)]
              exact hno_mid t_mid (by dsimp [t_mid]; omega) (by dsimp [t_mid]; omega)
                (hmod ▸ List.getElem_mem (by rw [hps_len]; exact hlt_m))
            have hj'_zero : j' = 0 := by
              apply Classical.byContradiction; intro hne
              have hpos : 0 < j' := Nat.pos_of_ne_zero hne
              have hlt1 := hps_mono 0 j' hm_pos hj'_m hpos
              let p_mid := ps[0]'(by rw [hps_len]; exact hm_pos)
              have h2 : p_mid < s' + ts[k + 1] - N := by rw [← hpk1_val]; exact hlt1
              let t_mid := p_mid + N - s'
              have hmod : (s' + t_mid) % N = p_mid := by
                have : s' + t_mid = p_mid + 1 * N := by dsimp [t_mid]; omega
                rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
              exact hno_mid t_mid (by dsimp [t_mid]; omega) (by dsimp [t_mid]; omega)
                (hmod ▸ List.getElem_mem (by rw [hps_len]; exact hm_pos))
            rw [hj'_zero, hjk_last, show m - 1 + 1 = m by omega, Nat.mod_self]
      have hmod_next : (j0 + (k + 1)) % m = ((j0 + k) % m + 1) % m := by
        rw [Nat.add_mod ((j0 + k) % m) 1 m, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have hcongr : ps[(j0 + (k + 1)) % m]'(by rw [hps_len]; exact Nat.mod_lt _ hm_pos) =
          ps[j']'(by rw [hps_len]; exact hj'_m) := by
        congr 1; exact hmod_next.trans hj'_next.symm
      rw [hcongr]; exact hj'_eq

private theorem cycFamA_ts_le_m_s21f (N r L s' : Nat)
    (hr : 1 ≤ r) (hrN : r < N) (hL2 : L + 2 ≤ N) (hs' : s' < N) :
    let u := cyclicWindow (dStar N r) (L + 2) s'
    let ts := (List.range (L + 1)).filter fun t => u[t]?.getD false && !(u[t + 1]?.getD false)
    ts.length ≤ Nat.min r (N - r) := by
  intro u ts
  have hN : 1 ≤ N := by omega
  have hA := familyA_10_positions_disjoint N r hr hrN
  have hts_mem_iff := cycFamA_ts_mem_iff_s21f N r L s' hr hrN hL2 hs'
  have hts_nodup : ts.Nodup :=
    nodup_of_strict_mono_getElem_s21f ts (filter_range_strict_mono_s21f (L + 1) _)
  let mapped := ts.map fun t => (s' + t) % N
  have hmap_nd : mapped.Nodup := by
    have hinj : ∀ a ∈ ts, ∀ b ∈ ts, (s' + a) % N = (s' + b) % N → a = b := by
      intro a ha b hb heq
      have ha_lt : a < L + 1 := ((hts_mem_iff a).mp ha).1
      have hb_lt : b < L + 1 := ((hts_mem_iff b).mp hb).1
      have hm_lt1 : (s' + a) % N < N := Nat.mod_lt _ hN
      have hm_lt2 : (s' + b) % N < N := Nat.mod_lt _ hN
      by_cases hab : a ≤ b
      · have hba_lt : b - a < N := by omega
        have hdiff : (b - a) % N = 0 := by
          have h1 : (s' + b) % N = ((s' + a) % N + (b - a)) % N := by
            rw [Nat.add_mod ((s' + a) % N), Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
          rw [← heq] at h1
          by_cases hba : b - a = 0
          · rw [hba]; simp
          · exfalso
            by_cases hrem : (s' + a) % N + (b - a) < N
            · rw [Nat.mod_eq_of_lt hrem] at h1; omega
            · have heq2 : (s' + a) % N + (b - a) = ((s' + a) % N + (b - a) - N) + 1 * N := by omega
              have hmod_r : ((s' + a) % N + (b - a) - N) % N = (s' + a) % N + (b - a) - N := Nat.mod_eq_of_lt (by omega)
              conv at h1 => rhs; rw [heq2, Nat.add_mul_mod_self_right, hmod_r]
              omega
        rw [Nat.mod_eq_of_lt hba_lt] at hdiff; omega
      · have hab_lt : a - b < N := by omega
        have h1 : (s' + a) % N = ((s' + b) % N + (a - b)) % N := by
          rw [Nat.add_mod ((s' + b) % N), Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
        rw [heq] at h1
        by_cases hrem : (s' + b) % N + (a - b) < N
        · rw [Nat.mod_eq_of_lt hrem] at h1; omega
        · have heq2 : (s' + b) % N + (a - b) = ((s' + b) % N + (a - b) - N) + 1 * N := by omega
          have hmod_r : ((s' + b) % N + (a - b) - N) % N = (s' + b) % N + (a - b) - N := Nat.mod_eq_of_lt (by omega)
          conv at h1 => rhs; rw [heq2, Nat.add_mul_mod_self_right, hmod_r]
          omega
    have haux : ∀ (f : Nat → Nat) (l : List Nat), l.Nodup → (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup := by
      intro f l hnd hi
      induction l with
      | nil => simp
      | cons x xs ihx =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hmem => ?_, ihx hnd.2 (fun a ha b hb => hi a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
        rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
        exact hnd.1 ((hi y (List.mem_cons_of_mem _ hy) x (List.mem_cons_self _ _) hfy) ▸ hy)
    exact haux _ ts hts_nodup hinj
  have hsub : ∀ x ∈ mapped, x ∈ tenPositions N r := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
    exact ((hts_mem_iff t).mp ht).2
  have hle := nodup_length_le_of_subset mapped (tenPositions N r) hmap_nd hsub
  rwa [List.length_map, hA.1] at hle

private theorem cycFamA_reconstruct_eq_s21f (N r L s j0 : Nat) (e : List Bool)
    (hr : 1 ≤ r) (hrN : r < N) (he : e.length = Nat.min r (N - r))
    (hL : 1 ≤ L) (hL2 : L + 2 ≤ N) (hs : s < N) (hj0_m : j0 < Nat.min r (N - r))
    (hj0_spec :
      let s' := (s + N - 1) % N
      let u := cyclicWindow (dStar N r) (L + 2) s'
      let ts := (List.range (L + 1)).filter fun t => u[t]?.getD false && !(u[t + 1]?.getD false)
      ∀ k (hk : k < ts.length),
        (tenPositions N r)[(j0 + k) % Nat.min r (N - r)]'(by rw [tenPositions_length_s21f]; exact Nat.mod_lt _ (by omega)) =
          (s' + ts[k]) % N) :
    let m := Nat.min r (N - r)
    let ell := Nat.min m ((L * m + N - 1) / N + 1)
    let s' := (s + N - 1) % N
    let u := cyclicWindow (dStar N r) (L + 2) s'
    let v := cyclicWindow e ell j0
    reconstructFamAWin_s21f u v L = cyclicWindow (phiFamilyA N r e) L s := by
  intro m ell s' u v
  have hN : 1 ≤ N := by omega
  have hm_pos : 1 ≤ m := by dsimp [m]; omega
  have hLN : L ≤ N := by omega
  have hs' : s' < N := Nat.mod_lt _ hN
  have hs'1 : (s' + 1) % N = s := by
    dsimp [s']
    have : s + N - 1 + 1 = s + 1 * N := by omega
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, this, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hs]
  have hu_len : u.length = L + 2 := by
    dsimp [u, cyclicWindow]
    rw [List.length_take, rotL_length, dStar_length, Nat.min_eq_left hL2]
  have hu_get : ∀ t (ht : t < L + 2),
      u[t]'(by rw [hu_len]; exact ht) =
        (dStar N r)[(s' + t) % N]'(by rw [dStar_length]; exact Nat.mod_lt _ hN) := by
    intro t ht
    dsimp [u, cyclicWindow]
    rw [List.getElem_take, rotL_getElem s' (dStar N r) t (by rw [rotL_length, dStar_length]; exact Nat.lt_of_lt_of_le ht hL2)]
    simp only [dStar_length]
  let ts := (List.range (L + 1)).filter fun t => u[t]?.getD false && !(u[t + 1]?.getD false)
  have hA := familyA_10_positions_disjoint N r hr hrN
  let ps := tenPositions N r
  have hps_len : ps.length = m := hA.1
  have hts_mem_iff := cycFamA_ts_mem_iff_s21f N r L s' hr hrN hL2 hs'
  have hts_nodup : ts.Nodup :=
    nodup_of_strict_mono_getElem_s21f ts (filter_range_strict_mono_s21f (L + 1) _)
  have hts_gap : ∀ a ∈ ts, a + 1 ∉ ts := by
    intro a ha ha1
    obtain ⟨_, hpa⟩ := (hts_mem_iff a).mp ha
    obtain ⟨_, hpa1⟩ := (hts_mem_iff (a + 1)).mp ha1
    have hst1 := (hA.2.2.2.2.2 ((s' + a) % N) (Nat.mod_lt _ hN)).mp hpa
    have hst2 := (hA.2.2.2.2.2 ((s' + (a + 1)) % N) (Nat.mod_lt _ hN)).mp hpa1
    have hmod1 : ((s' + a) % N + 1) % N = (s' + (a + 1)) % N := by
      rw [Nat.add_mod ((s' + a) % N) 1 N, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hcongr : (dStar N r)[((s' + a) % N + 1) % N]'(by rw [dStar_length]; exact Nat.mod_lt _ hN) =
        (dStar N r)[(s' + (a + 1)) % N]'(by rw [dStar_length]; exact Nat.mod_lt _ hN) := by
      congr 1
    have h1 := hst1.2
    rw [hcongr] at h1
    have h2 := hst2.1
    rw [h1] at h2
    contradiction
  have hts_le_ell : ts.length ≤ ell :=
    Nat.le_min.mpr ⟨cycFamA_ts_le_m_s21f N r L s' hr hrN hL2 hs',
      cycFamA_ts_le_ceil_s21f N r L s hr hrN hL hL2 hs⟩
  have hv_len : v.length = ell := by
    dsimp [v, cyclicWindow]
    rw [List.length_take, rotL_length, he]
    exact Nat.min_eq_left (Nat.min_le_left _ _)
  let W := phiFamilyA N r e
  have hW_len : W.length = N := phiFamilyA_length N r e
  dsimp [reconstructFamAWin_s21f]
  change ((applySwapFlips_s21f u ts v).drop 1).take L = cyclicWindow W L s
  have hlen_lhs : (((applySwapFlips_s21f u ts v).drop 1).take L).length = L := by
    rw [List.length_take, List.length_drop, applySwapFlips_length_s21f, hu_len]
    omega
  have hlen_rhs : (cyclicWindow W L s).length = L := by
    dsimp [cyclicWindow]
    rw [List.length_take, rotL_length, hW_len]
    exact Nat.min_eq_left hLN
  apply List.ext_getElem (hlen_lhs.trans hlen_rhs.symm)
  intro k hk1 hk2
  have hkL : k < L := by rw [hlen_lhs] at hk1; exact hk1
  rw [List.getElem_take, List.getElem_drop]
  have h1k : 1 + k = k + 1 := Nat.add_comm 1 k
  have hkL1 : k + 1 < (applySwapFlips_s21f u ts v).length := by rw [applySwapFlips_length_s21f, hu_len]; omega
  rw [getElem_congr_s21f (by rw [applySwapFlips_length_s21f, hu_len]; omega) hkL1 h1k]
  rw [applySwapFlips_getElem_s21f u ts v hts_nodup hts_gap (by rw [hv_len]; exact hts_le_ell) (k + 1) (by rw [hu_len]; omega)]
  dsimp [cyclicWindow]
  rw [List.getElem_take, rotL_getElem s W k (by rw [rotL_length, hW_len]; exact Nat.lt_of_lt_of_le hkL hLN)]
  simp only [hW_len]
  have hW_get : W[(s + k) % N]'(by rw [hW_len]; exact Nat.mod_lt _ hN) =
      (phiLookup ps e ((s + k) % N)).getD ((dStar N r)[(s + k) % N]'(by rw [dStar_length]; exact Nat.mod_lt _ hN)) := by
    simp only [W, phiFamilyA, List.getElem_map, List.getElem_range]
    rw [getElem?_pos (dStar N r) ((s + k) % N) (by rw [dStar_length]; exact Nat.mod_lt _ hN)]
    rfl
  rw [hW_get]
  have hgap_ps : ∀ j1 j2 (h1 : j1 < ps.length) (h2 : j2 < ps.length), j1 < j2 → ps[j1] + 2 ≤ ps[j2] := by
    intro j1 j2 h1 h2 hij
    rw [tenPositions_length_s21f] at h1 h2
    exact hA.2.2.2.2.1 j1 j2 h1 h2 hij
  have hphi := phiLookup_spec_s21f ps e ((s + k) % N) hgap_ps
  have hmod_sk : (s' + (k + 1)) % N = (s + k) % N := by
    calc (s' + (k + 1)) % N
        = ((s' + 1) + k) % N := by rw [Nat.add_comm k 1, ← Nat.add_assoc]
      _ = ((s' + 1) % N + k % N) % N := Nat.add_mod _ _ _
      _ = (s % N + k % N) % N := by rw [hs'1, Nat.mod_eq_of_lt hs]
      _ = (s + k) % N := (Nat.add_mod _ _ _).symm
  have hv_get : ∀ idx (hi : idx < ts.length),
      v[idx]'(Nat.lt_of_lt_of_le hi (by rw [hv_len]; exact hts_le_ell)) =
        e[(j0 + idx) % m]'(by rw [he]; exact Nat.mod_lt _ hm_pos) := by
    intro idx hi
    dsimp [v, cyclicWindow]
    rw [List.getElem_take, rotL_getElem j0 e idx (by rw [rotL_length, he]; exact Nat.lt_of_lt_of_le hi (Nat.le_trans hts_le_ell (Nat.min_le_left _ _)))]
    simp only [he]
  have hps_len' : (tenPositions N r).length = m := tenPositions_length_s21f N r
  have h1_iff : (∃ idx, ∃ (hi : idx < ts.length), v[idx]'(Nat.lt_of_lt_of_le hi (by rw [hv_len]; exact hts_le_ell)) = true ∧ ts[idx] = k + 1) ↔
      phiLookup ps e ((s + k) % N) = some false := by
    rw [hphi.1]
    constructor
    · rintro ⟨idx, hi, hvb, htk⟩
      rw [hv_get idx hi] at hvb
      have hps_eq := hj0_spec idx hi
      rw [htk, hmod_sk] at hps_eq
      exact ⟨(j0 + idx) % m, by dsimp [ps]; rw [hps_len']; exact Nat.mod_lt _ hm_pos,
        by rw [he]; exact Nat.mod_lt _ hm_pos, hvb, hps_eq⟩
    · rintro ⟨j, hj1, hj2, hej, hjp⟩
      have hk1_mem : k + 1 ∈ ts := by
        apply (hts_mem_iff (k + 1)).mpr ⟨by omega, ?_⟩
        rw [hmod_sk, ← hjp]; exact List.getElem_mem hj1
      obtain ⟨idx, hi, hidx_eq⟩ := List.mem_iff_getElem.mp hk1_mem
      have hps_eq := hj0_spec idx hi
      rw [hidx_eq, hmod_sk] at hps_eq
      have heq_j : (j0 + idx) % m = j := by
        apply Classical.byContradiction; intro hne
        have h1 : (j0 + idx) % m < m := Nat.mod_lt _ hm_pos
        have hj_m : j < m := by dsimp [ps] at hj1; rw [← hps_len']; exact hj1
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have hgap := hA.2.2.2.2.1 ((j0 + idx) % m) j h1 hj_m hlt
          have hcongr1 : (tenPositions N r)[(j0 + idx) % m]'(by rw [hps_len']; exact h1) = (s + k) % N := hps_eq
          have hcongr2 : (tenPositions N r)[j]'(by rw [hps_len']; exact hj_m) = (s + k) % N := hjp
          omega
        · have hgap := hA.2.2.2.2.1 j ((j0 + idx) % m) hj_m h1 hgt
          have hcongr1 : (tenPositions N r)[(j0 + idx) % m]'(by rw [hps_len']; exact h1) = (s + k) % N := hps_eq
          have hcongr2 : (tenPositions N r)[j]'(by rw [hps_len']; exact hj_m) = (s + k) % N := hjp
          omega
      refine ⟨idx, hi, ?_, hidx_eq⟩
      exact (hv_get idx hi).trans ((getElem_congr_s21f (by rw [he]; exact Nat.mod_lt _ hm_pos) hj2 heq_j).trans hej)
  have h2_iff : (∃ idx, ∃ (hi : idx < ts.length), v[idx]'(Nat.lt_of_lt_of_le hi (by rw [hv_len]; exact hts_le_ell)) = true ∧ ts[idx] + 1 = k + 1) ↔
      phiLookup ps e ((s + k) % N) = some true := by
    rw [hphi.2]
    constructor
    · rintro ⟨idx, hi, hvb, htk⟩
      rw [hv_get idx hi] at hvb
      have htk' : ts[idx] = k := by omega
      have hps_eq := hj0_spec idx hi
      rw [htk'] at hps_eq
      have hj_m : (j0 + idx) % m < m := Nat.mod_lt _ hm_pos
      have hp_ltN : (tenPositions N r)[(j0 + idx) % m]'(by rw [hps_len']; exact hj_m) + 1 < N :=
        (hA.2.2.2.1 ((j0 + idx) % m) hj_m).1
      have hmod_k : (s' + k) % N + 1 = (s + k) % N := by
        rw [hps_eq] at hp_ltN
        rw [← hmod_sk]
        have h1 : (s' + (k + 1)) % N = ((s' + k) % N + 1) % N := by
          rw [Nat.add_mod ((s' + k) % N) 1 N, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        rw [h1, Nat.mod_eq_of_lt hp_ltN]
      exact ⟨(j0 + idx) % m, by dsimp [ps]; rw [hps_len']; exact hj_m,
        by rw [he]; exact Nat.mod_lt _ hm_pos, hvb, by dsimp [ps]; rw [hps_eq, hmod_k]⟩
    · rintro ⟨j, hj1, hj2, hej, hjp⟩
      have hmod_k : (s' + k) % N = ps[j] := by
        have h1 : ((s' + k) % N + 1) % N = (s + k) % N := by
          rw [← hmod_sk, Nat.add_mod ((s' + k) % N) 1 N, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        rw [← hjp] at h1
        have hlt1 : (s' + k) % N < N := Nat.mod_lt _ hN
        by_cases hwrap : (s' + k) % N + 1 = N
        · rw [hwrap, Nat.mod_self] at h1; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
      have hk_mem : k ∈ ts := by
        apply (hts_mem_iff k).mpr ⟨by omega, ?_⟩
        rw [hmod_k]; exact List.getElem_mem hj1
      obtain ⟨idx, hi, hidx_eq⟩ := List.mem_iff_getElem.mp hk_mem
      have hps_eq := hj0_spec idx hi
      rw [hidx_eq, hmod_k] at hps_eq
      have heq_j : (j0 + idx) % m = j := by
        apply Classical.byContradiction; intro hne
        have h1 : (j0 + idx) % m < m := Nat.mod_lt _ hm_pos
        have hj_m : j < m := by dsimp [ps] at hj1; rw [← hps_len']; exact hj1
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have hgap := hA.2.2.2.2.1 ((j0 + idx) % m) j h1 hj_m hlt
          have hcongr1 : (tenPositions N r)[(j0 + idx) % m]'(by rw [hps_len']; exact h1) = (tenPositions N r)[j]'(by rw [hps_len']; exact hj_m) := hps_eq
          omega
        · have hgap := hA.2.2.2.2.1 j ((j0 + idx) % m) hj_m h1 hgt
          have hcongr1 : (tenPositions N r)[(j0 + idx) % m]'(by rw [hps_len']; exact h1) = (tenPositions N r)[j]'(by rw [hps_len']; exact hj_m) := hps_eq
          omega
      refine ⟨idx, hi, ?_, by omega⟩
      exact (hv_get idx hi).trans ((getElem_congr_s21f (by rw [he]; exact Nat.mod_lt _ hm_pos) hj2 heq_j).trans hej)
  split
  · rename_i h1
    rw [h1_iff.mp h1]; rfl
  · rename_i h1
    split
    · rename_i h2
      rw [h2_iff.mp h2]; rfl
    · rename_i h2
      have hnf : phiLookup ps e ((s + k) % N) ≠ some false := fun h => h1 (h1_iff.mpr h)
      have hnt : phiLookup ps e ((s + k) % N) ≠ some true := fun h => h2 (h2_iff.mpr h)
      have hnone : phiLookup ps e ((s + k) % N) = none := by
        cases h : phiLookup ps e ((s + k) % N) with
        | none => rfl
        | some b => cases b with | false => exact absurd h hnf | true => exact absurd h hnt
      rw [hnone, Option.getD_none]
      exact (hu_get (k + 1) (by omega)).trans (getElem_congr_s21f (by rw [dStar_length]; exact Nat.mod_lt _ hN) (by rw [dStar_length]; exact Nat.mod_lt _ hN) hmod_sk)

/-- **Theorem A2 (`cycComplexity_familyA_le`, Tier 1, `(d)`, `E-FAM-3`)**:
    For all `1 ≤ r < N`, `m = min r (N - r)`, `e.length = m`, and `1 ≤ L ≤ N`,
    `cycComplexity (phiFamilyA N r e) L ≤ (L + 3) * cycComplexity e ℓ`, where
    `ℓ = min m (⌈L * m / N⌉ + 1)`. Splits `L ≤ N - 2` vs `N - 1 ≤ L` per `E-FAM-3`. -/
theorem cycComplexity_familyA_le (N r : Nat) (e : List Bool) (L : Nat)
    (hr : 1 ≤ r) (hrN : r < N) (he : e.length = Nat.min r (N - r))
    (hL : 1 ≤ L) (hLN : L ≤ N) :
    let m := Nat.min r (N - r)
    let ell := Nat.min m ((L * m + N - 1) / N + 1)
    cycComplexity (phiFamilyA N r e) L ≤ (L + 3) * cycComplexity e ell := by
  intro m ell
  have hN : 1 ≤ N := by omega
  have hm_pos : 1 ≤ m := Nat.le_min.mpr ⟨hr, by omega⟩
  let W := phiFamilyA N r e
  have hW_len : W.length = N := phiFamilyA_length N r e
  by_cases hL_hi : N - 1 ≤ L
  · have hc1 : cycComplexity W L ≤ N := by
      have := cycComplexity_le_length W L; rwa [hW_len] at this
    have hc2 : 1 ≤ cycComplexity e ell := cycComplexity_pos_s21f e (by rw [he]; exact hm_pos) ell
    have hN3 : N ≤ L + 3 := by omega
    have hmul : L + 3 ≤ (L + 3) * cycComplexity e ell := Nat.le_mul_of_pos_right _ hc2
    exact Nat.le_trans (Nat.le_trans hc1 hN3) hmul
  · have hL2 : L + 2 ≤ N := by omega
    obtain ⟨ws_d, hws_d_len, hws_d_cov⟩ :=
      (christoffel_factor_complexity_le_succ N r (L + 2) hr hrN (by omega) hL2).1
    let ws_e := dedupWords (cyclicWindows e ell)
    have hinv_e := dedupWords_invariants (cyclicWindows e ell)
    have hws_e_len : ws_e.length = cycComplexity e ell := rfl
    let cand := ws_d.flatMap fun u => ws_e.map fun v => reconstructFamAWin_s21f u v L
    have hcand_len : cand.length ≤ (L + 3) * cycComplexity e ell := by
      have hlen_fm : ∀ (xs : List (List Bool)) (f : List Bool → List (List Bool)) (B : Nat),
          (∀ x ∈ xs, (f x).length = B) → (xs.flatMap f).length = xs.length * B := by
        intro xs f B hB
        induction xs with
        | nil => simp
        | cons x xs ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          rw [hB x (List.mem_cons_self _ _), ih (fun z hz => hB z (List.mem_cons_of_mem _ hz)),
              Nat.succ_mul, Nat.add_comm]
      have hlen_map : cand.length = ws_d.length * ws_e.length := by
        apply hlen_fm
        intro u _; simp [List.length_map]
      rw [hlen_map, hws_e_len]
      exact Nat.mul_le_mul_right _ hws_d_len
    have hcov : ∀ z ∈ dedupWords (cyclicWindows W L), z ∈ cand := by
      intro z hz
      have hinvW := dedupWords_invariants (cyclicWindows W L)
      have hz_mem := (hinvW.2 z).mp hz
      rcases List.mem_map.mp hz_mem with ⟨s, hs_mem, rfl⟩
      have hs : s < N := by rw [hW_len] at hs_mem; exact List.mem_range.mp hs_mem
      let s' := (s + N - 1) % N
      have hs' : s' < N := Nat.mod_lt _ hN
      let u := cyclicWindow (dStar N r) (L + 2) s'
      have hu_mem : u ∈ ws_d := hws_d_cov s'
      obtain ⟨j0, hj0_m, hj0_spec⟩ := cycFamA_ts_aligned_s21f N r L s' hr hrN hL2 hs'
      let v := cyclicWindow e ell j0
      have hv_in : v ∈ ws_e := by
        apply (hinv_e.2 v).mpr
        exact List.mem_map.mpr ⟨j0, List.mem_range.mpr (by rw [he]; exact hj0_m), rfl⟩
      have hrec_eq := cycFamA_reconstruct_eq_s21f N r L s j0 e hr hrN he hL hL2 hs hj0_m hj0_spec
      exact List.mem_flatMap.mpr ⟨u, hu_mem, List.mem_map.mpr ⟨v, hv_in, hrec_eq⟩⟩
    have hinvW := dedupWords_invariants (cyclicWindows W L)
    exact Nat.le_trans (nodup_length_le_of_subset _ cand hinvW.1 hcov) hcand_len

/-- Canonical forbidden 7-bit block `P_7 = [1, 1, 0, 1, 0, 0, 0]`. -/
def P7Block : List Bool := [true, true, false, true, false, false, false]

/-- Circle rotation word `R_{m, a, σ, k}[j] = 1_{((j + σ) * a mod m) ≥ m - k}`. -/
def rotWord (m a sigma k : Nat) : List Bool :=
  (List.range m).map fun j => decide (m - k ≤ ((j + sigma) * a) % m)

theorem rotWord_length (m a sigma k : Nat) : (rotWord m a sigma k).length = m := by
  simp [rotWord]

/-- **Theorem A3.2 (`P7_not_in_rotation_word`, Tier 1, `(d)`)**:
    For every `m ≥ 7`, `a` coprime to `m`, `sigma`, `k ≤ m`, and rotation `s`,
    `P_7 = [1, 1, 0, 1, 0, 0, 0]` never occurs as a contiguous cyclic subword of `rotWord m a sigma k`. -/
theorem P7_not_in_rotation_word (m a sigma k s : Nat)
    (hm : 7 ≤ m) (hgcd : Nat.gcd m a = 1) (hk : k ≤ m) :
    cyclicWindow (rotWord m a sigma k) 7 s ≠ P7Block := by
  intro hwin
  have hm_pos : 0 < m := by omega
  have ha_nz : a % m ≠ 0 := by
    intro h0
    have hdvd : m ∣ a := Nat.dvd_of_mod_eq_zero h0
    have hg : m ∣ Nat.gcd m a := Nat.dvd_gcd (Nat.dvd_refl m) hdvd
    rw [hgcd] at hg
    have := Nat.le_of_dvd (by decide) hg
    omega
  let a' := a % m
  have ha'1 : 1 ≤ a' := Nat.pos_of_ne_zero ha_nz
  have ha'm : a' < m := Nat.mod_lt a hm_pos
  let x : Nat → Nat := fun t => ((s + t + sigma) * a) % m
  have hx_get : ∀ t (ht : t < 7),
      (cyclicWindow (rotWord m a sigma k) 7 s)[t]'(by
        dsimp [cyclicWindow]; rw [List.length_take, rotL_length, rotWord_length, Nat.min_eq_left (by omega)]; exact ht) =
        decide (m - k ≤ x t) := by
    intro t ht
    simp only [cyclicWindow, List.getElem_take]
    rw [rotL_getElem s (rotWord m a sigma k) t (by rw [rotL_length, rotWord_length]; omega)]
    simp only [rotWord, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
    have h1 : (((s + t) % m + sigma) * a) % m = ((s + t + sigma) * a) % m := by
      rw [Nat.mul_mod, Nat.add_mod ((s + t) % m) sigma m, Nat.mod_mod, ← Nat.add_mod, ← Nat.mul_mod]
    dsimp [x]; rw [h1]
  have hx_bit : ∀ t (ht : t < 7), decide (m - k ≤ x t) = P7Block[t]'(by simp [P7Block]; exact ht) := by
    intro t ht
    rw [← hx_get t ht]
    have := congrArg (fun l => l[t]?) hwin
    have hl1 : t < (cyclicWindow (rotWord m a sigma k) 7 s).length := by
      dsimp [cyclicWindow]; rw [List.length_take, rotL_length, rotWord_length, Nat.min_eq_left (by omega)]; exact ht
    have hl2 : t < P7Block.length := by simp [P7Block]; exact ht
    simp only [List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2] at this
    exact Option.some.inj this
  have hx0 : m - k ≤ x 0 := of_decide_eq_true (hx_bit 0 (by decide))
  have hx1 : m - k ≤ x 1 := of_decide_eq_true (hx_bit 1 (by decide))
  have hx2 : x 2 < m - k := by have := of_decide_eq_false (hx_bit 2 (by decide)); omega
  have hx3 : m - k ≤ x 3 := of_decide_eq_true (hx_bit 3 (by decide))
  have hx4 : x 4 < m - k := by have := of_decide_eq_false (hx_bit 4 (by decide)); omega
  have hx5 : x 5 < m - k := by have := of_decide_eq_false (hx_bit 5 (by decide)); omega
  have hx6 : x 6 < m - k := by have := of_decide_eq_false (hx_bit 6 (by decide)); omega
  have hx_lt : ∀ t, x t < m := fun t => Nat.mod_lt _ hm_pos
  have hx_step : ∀ t, x (t + 1) = (x t + a') % m := by
    intro t; dsimp [x, a']
    have h1 : (s + (t + 1) + sigma) * a = (s + t + sigma) * a + a := by
      rw [show s + (t + 1) + sigma = (s + t + sigma) + 1 by omega, Nat.add_mul, Nat.one_mul]
    rw [h1, Nat.add_mod]
  have h01 : x 1 = (x 0 + a') % m := hx_step 0
  have h12 : x 2 = (x 1 + a') % m := hx_step 1
  have h23 : x 3 = (x 2 + a') % m := hx_step 2
  have h45 : x 5 = (x 4 + a') % m := hx_step 4
  have h56 : x 6 = (x 5 + a') % m := hx_step 5
  by_cases h2a : 2 * a' ≤ m
  · have hx2_lt : x 2 < a' := by
      by_cases hw : x 1 + a' < m
      · rw [Nat.mod_eq_of_lt hw] at h12; omega
      · have heq : x 1 + a' = (x 1 + a' - m) + 1 * m := by omega
        rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by have := hx_lt 1; omega)] at h12
        have := hx_lt 1; omega
    have hmk_lt_2a : m - k < 2 * a' := by
      rw [Nat.mod_eq_of_lt (by omega : x 2 + a' < m)] at h23
      omega
    have hk_lt_a : k < a' := by
      by_cases hw4 : x 4 + a' < m
      · rw [Nat.mod_eq_of_lt hw4] at h45
        by_cases hw5 : x 5 + a' < m
        · rw [Nat.mod_eq_of_lt hw5] at h56; omega
        · omega
      · omega
    have hw01 : x 0 + a' ≥ m := by
      by_cases hw : x 0 + a' < m
      · rw [Nat.mod_eq_of_lt hw] at h01
        have := hx_lt 1; omega
      · omega
    have hx1_lt : x 1 < a' := by
      have heq : x 0 + a' = (x 0 + a' - m) + 1 * m := by omega
      rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by have := hx_lt 0; omega)] at h01
      have := hx_lt 0; omega
    omega
  · let b' := m - a'
    have hb'1 : 1 ≤ b' := by dsimp [b']; omega
    have h2b : 2 * b' < m := by dsimp [b']; omega
    have hx_bstep : ∀ t, x t = (x (t + 1) + b') % m := by
      intro t
      have hs := hx_step t
      have hmod : (x (t + 1) + b') % m = ((x t + a') + b') % m := by
        rw [hs, Nat.add_mod ((x t + a') % m) b' m, Nat.mod_mod, ← Nat.add_mod]
      have hsum : x t + a' + b' = x t + 1 * m := by dsimp [b']; omega
      rw [hmod, hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hx_lt t)]
    have hb01 : x 0 = (x 1 + b') % m := hx_bstep 0
    have hb12 : x 1 = (x 2 + b') % m := hx_bstep 1
    have hb23 : x 2 = (x 3 + b') % m := hx_bstep 2
    have hb45 : x 4 = (x 5 + b') % m := hx_bstep 4
    have hb56 : x 5 = (x 6 + b') % m := hx_bstep 5
    have hx2_lt : x 2 < b' := by
      by_cases hw : x 3 + b' < m
      · rw [Nat.mod_eq_of_lt hw] at hb23; omega
      · have heq : x 3 + b' = (x 3 + b' - m) + 1 * m := by omega
        rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by have := hx_lt 3; omega)] at hb23
        have := hx_lt 3; omega
    have hmk_lt_2b : m - k < 2 * b' := by
      rw [Nat.mod_eq_of_lt (by omega : x 2 + b' < m)] at hb12
      omega
    have hk_lt_b : k < b' := by
      by_cases hw5 : x 6 + b' < m
      · rw [Nat.mod_eq_of_lt hw5] at hb56
        by_cases hw4 : x 5 + b' < m
        · rw [Nat.mod_eq_of_lt hw4] at hb45; omega
        · omega
      · omega
    have hw01 : x 1 + b' ≥ m := by
      by_cases hw : x 1 + b' < m
      · rw [Nat.mod_eq_of_lt hw] at hb01
        have := hx_lt 0; omega
      · omega
    have hx0_lt : x 0 < b' := by
      have heq : x 1 + b' = (x 1 + b' - m) + 1 * m := by omega
      rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by have := hx_lt 1; omega)] at hb01
      have := hx_lt 1; omega
    omega

/-- Hamming distance between two binary words of equal length. -/
def hammingDist : List Bool → List Bool → Nat
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => (if x != y then 1 else 0) + hammingDist xs ys

/-- `e` contains `K` pairwise disjoint contiguous occurrences of `P_7 = [1, 1, 0, 1, 0, 0, 0]`. -/
def HasDisjointP7 (e : List Bool) (K : Nat) : Prop :=
  ∃ starts : List Nat,
    starts.length = K ∧
    (∀ j, j < K → starts[j]! + 7 ≤ e.length) ∧
    (∀ j1 j2, j1 < K → j2 < K → j1 < j2 → starts[j1]! + 7 ≤ starts[j2]!) ∧
    (∀ j, j < K → (e.drop starts[j]!).take 7 = P7Block)

private theorem hammingDist_append_s21f (a1 a2 b1 b2 : List Bool) (hl : a1.length = b1.length) :
    hammingDist (a1 ++ a2) (b1 ++ b2) = hammingDist a1 b1 + hammingDist a2 b2 := by
  induction a1 generalizing b1 with
  | nil =>
    have hb : b1 = [] := List.length_eq_zero.mp hl.symm
    subst hb; simp [hammingDist]
  | cons x xs ih =>
    cases b1 with
    | nil => simp at hl
    | cons y ys =>
      change (if x != y then 1 else 0) + hammingDist (xs ++ a2) (ys ++ b2) =
        (if x != y then 1 else 0) + hammingDist xs ys + hammingDist a2 b2
      rw [ih ys (by simp at hl; exact hl), Nat.add_assoc]

private theorem hammingDist_pos_of_ne_s21f (a b : List Bool) (hl : a.length = b.length) (hne : a ≠ b) :
    1 ≤ hammingDist a b := by
  induction a generalizing b with
  | nil =>
    have hb : b = [] := List.length_eq_zero.mp hl.symm
    subst hb; exact absurd rfl hne
  | cons x xs ih =>
    cases b with
    | nil => simp at hl
    | cons y ys =>
      simp only [hammingDist]
      by_cases hxy : x = y
      · subst hxy
        have hxs : xs ≠ ys := fun h => hne (by rw [h])
        have := ih ys (by simp at hl; exact hl) hxs
        omega
      · have hne_b : (x != y) = true := by cases x <;> cases y <;> simp_all
        simp [hne_b]

private theorem hasDisjointP7_bounds_s21f (e w : List Bool) (K : Nat)
    (hl : e.length = w.length) (hP7 : HasDisjointP7 e K)
    (hno : ∀ j (_hj : j < K) (st : Nat), (w.drop st).take 7 ≠ P7Block) :
    3 * K ≤ ones e ∧ 4 * K ≤ e.length - ones e ∧ K ≤ hammingDist e w := by
  rcases hP7 with ⟨starts, hlen, hbd, hgap, hmatch⟩
  have hgen : ∀ (k : Nat) (sts : List Nat) (a b : List Bool) (off : Nat),
      sts.length = k → a.length = b.length →
      (∀ j (_hj : j < k), off ≤ sts[j]! ∧ sts[j]! + 7 ≤ off + a.length) →
      (∀ j1 j2 (_h1 : j1 < k) (_h2 : j2 < k), j1 < j2 → sts[j1]! + 7 ≤ sts[j2]!) →
      (∀ j (_hj : j < k), (a.drop (sts[j]! - off)).take 7 = P7Block) →
      (∀ j (_hj : j < k), (b.drop (sts[j]! - off)).take 7 ≠ P7Block) →
      3 * k ≤ ones a ∧ 4 * k ≤ a.length - ones a ∧ k ≤ hammingDist a b := by
    intro k
    induction k with
    | zero =>
      intro sts a b off _ _ _ _ _ _
      exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    | succ k ih =>
      intro sts a b off hsk hab hbd_s hgap_s hm_a hm_b
      cases sts with
      | nil => simp at hsk
      | cons s0 rest =>
        have hs0_bd := hbd_s 0 (Nat.succ_pos k)
        simp only [getElem!_pos (s0 :: rest) 0 (Nat.succ_pos _), List.getElem_cons_zero] at hs0_bd
        let d := s0 - off
        have hd7 : d + 7 ≤ a.length := by dsimp [d]; omega
        have hd7_b : d + 7 ≤ b.length := by omega
        let a_pre := a.take (d + 7)
        let a_suf := a.drop (d + 7)
        let b_pre := b.take (d + 7)
        let b_suf := b.drop (d + 7)
        have ha_sp : a = a_pre ++ a_suf := (List.take_append_drop (d + 7) a).symm
        have hb_sp : b = b_pre ++ b_suf := (List.take_append_drop (d + 7) b).symm
        have hpre_len : a_pre.length = b_pre.length := by
          dsimp [a_pre, b_pre]; rw [List.length_take, List.length_take, Nat.min_eq_left hd7, Nat.min_eq_left hd7_b]
        have ha_pre_7 : (a_pre.drop d).take 7 = P7Block := by
          have := hm_a 0 (Nat.succ_pos k)
          simp only [getElem!_pos (s0 :: rest) 0 (Nat.succ_pos _), List.getElem_cons_zero] at this
          dsimp [a_pre, d]
          have h1 : ((a.take (s0 - off + 7)).drop (s0 - off)) = (a.drop (s0 - off)).take 7 := by
            rw [List.drop_take]; congr 1; omega
          rw [h1, List.take_take, Nat.min_self]
          exact this
        have hb_pre_ne : (b_pre.drop d).take 7 ≠ P7Block := by
          have := hm_b 0 (Nat.succ_pos k)
          simp only [getElem!_pos (s0 :: rest) 0 (Nat.succ_pos _), List.getElem_cons_zero] at this
          dsimp [b_pre, d]
          have h1 : ((b.take (s0 - off + 7)).drop (s0 - off)) = (b.drop (s0 - off)).take 7 := by
            rw [List.drop_take]; congr 1; omega
          rw [h1, List.take_take, Nat.min_self]
          exact this
        have hlen_ad : (a_pre.drop d).length = 7 := by
          dsimp [a_pre]; rw [List.length_drop, List.length_take, Nat.min_eq_left hd7]; omega
        have hlen_bd : (b_pre.drop d).length = 7 := by
          dsimp [b_pre]; rw [List.length_drop, List.length_take, Nat.min_eq_left hd7_b]; omega
        have ha_drop_eq : a_pre.drop d = P7Block := by
          have htk : (a_pre.drop d).take 7 = a_pre.drop d :=
            List.take_of_length_le (by rw [hlen_ad]; exact Nat.le_refl 7)
          rw [← htk]
          exact ha_pre_7
        have hb_drop_ne : b_pre.drop d ≠ P7Block := by
          intro h; apply hb_pre_ne; rw [h]; rfl
        have hones_pre : 3 ≤ ones a_pre ∧ 4 ≤ a_pre.length - ones a_pre := by
          have hsp := List.take_append_drop d a_pre
          have hoa := ones_append (a_pre.take d) (a_pre.drop d)
          rw [hsp, ha_drop_eq] at hoa
          have hlen_sum : (a_pre.take d).length + 7 = a_pre.length := by
            have := congrArg List.length hsp; rw [List.length_append, hlen_ad] at this; exact this
          have hle_t := ones_le_length (a_pre.take d)
          have hp7_ones : ones P7Block = 3 := rfl
          omega
        have hdist_pre : 1 ≤ hammingDist a_pre b_pre := by
          have hspa : a_pre = a_pre.take d ++ a_pre.drop d := (List.take_append_drop d a_pre).symm
          have hspb : b_pre = b_pre.take d ++ b_pre.drop d := (List.take_append_drop d b_pre).symm
          have htl : (a_pre.take d).length = (b_pre.take d).length := by
            simp only [List.length_take, hpre_len]
          conv => rhs; rw [hspa, hspb]
          rw [hammingDist_append_s21f _ _ _ _ htl]
          have h1 := hammingDist_pos_of_ne_s21f (a_pre.drop d) (b_pre.drop d)
            (hlen_ad.trans hlen_bd.symm) (fun h => hb_drop_ne (ha_drop_eq ▸ h.symm))
          omega
        have hrest_len : rest.length = k := by simp at hsk; exact hsk
        have hih := ih rest a_suf b_suf (s0 + 7) hrest_len
          (by dsimp [a_suf, b_suf]; rw [List.length_drop, List.length_drop, hab])
          (fun j hj => by
            have hg := hgap_s 0 (j + 1) (Nat.succ_pos k) (Nat.succ_lt_succ hj) (Nat.succ_pos j)
            have hb := hbd_s (j + 1) (Nat.succ_lt_succ hj)
            have h0 : (s0 :: rest)[0]! = s0 := by simp
            have h1 : (s0 :: rest)[j + 1]! = rest[j]'(by rw [hrest_len]; exact hj) := by
              rw [getElem!_pos (s0 :: rest) (j + 1) (Nat.succ_lt_succ (by rw [hrest_len]; exact hj))]
              rfl
            have h2 : rest[j]! = rest[j]'(by rw [hrest_len]; exact hj) :=
              getElem!_pos rest j (by rw [hrest_len]; exact hj)
            rw [h0] at hg
            rw [h1] at hg hb
            rw [h2]
            dsimp [a_suf]; rw [List.length_drop]
            exact ⟨hg, by omega⟩)
          (fun j1 j2 h1 h2 hij => by
            have hg := hgap_s (j1 + 1) (j2 + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2) (Nat.succ_lt_succ hij)
            have ha1 : (s0 :: rest)[j1 + 1]! = rest[j1]'(by rw [hrest_len]; exact h1) := by
              rw [getElem!_pos (s0 :: rest) (j1 + 1) (Nat.succ_lt_succ (by rw [hrest_len]; exact h1))]; rfl
            have ha2 : (s0 :: rest)[j2 + 1]! = rest[j2]'(by rw [hrest_len]; exact h2) := by
              rw [getElem!_pos (s0 :: rest) (j2 + 1) (Nat.succ_lt_succ (by rw [hrest_len]; exact h2))]; rfl
            have hb1 : rest[j1]! = rest[j1]'(by rw [hrest_len]; exact h1) := getElem!_pos rest j1 (by rw [hrest_len]; exact h1)
            have hb2 : rest[j2]! = rest[j2]'(by rw [hrest_len]; exact h2) := getElem!_pos rest j2 (by rw [hrest_len]; exact h2)
            rw [ha1, ha2] at hg
            rw [hb1, hb2]
            exact hg)
          (fun j hj => by
            have hg := hgap_s 0 (j + 1) (Nat.succ_pos k) (Nat.succ_lt_succ hj) (Nat.succ_pos j)
            have hm := hm_a (j + 1) (Nat.succ_lt_succ hj)
            have h0 : (s0 :: rest)[0]! = s0 := by simp
            have h1 : (s0 :: rest)[j + 1]! = rest[j]'(by rw [hrest_len]; exact hj) := by
              rw [getElem!_pos (s0 :: rest) (j + 1) (Nat.succ_lt_succ (by rw [hrest_len]; exact hj))]; rfl
            have h2 : rest[j]! = rest[j]'(by rw [hrest_len]; exact hj) := getElem!_pos rest j (by rw [hrest_len]; exact hj)
            rw [h0] at hg
            rw [h1] at hg hm
            rw [h2]
            dsimp [a_suf]; rw [List.drop_drop]
            have hadd : (s0 - off + 7) + (rest[j]'(by rw [hrest_len]; exact hj) - (s0 + 7)) =
                rest[j]'(by rw [hrest_len]; exact hj) - off := by omega
            rwa [hadd])
          (fun j hj => by
            have hg := hgap_s 0 (j + 1) (Nat.succ_pos k) (Nat.succ_lt_succ hj) (Nat.succ_pos j)
            have hm := hm_b (j + 1) (Nat.succ_lt_succ hj)
            have h0 : (s0 :: rest)[0]! = s0 := by simp
            have h1 : (s0 :: rest)[j + 1]! = rest[j]'(by rw [hrest_len]; exact hj) := by
              rw [getElem!_pos (s0 :: rest) (j + 1) (Nat.succ_lt_succ (by rw [hrest_len]; exact hj))]; rfl
            have h2 : rest[j]! = rest[j]'(by rw [hrest_len]; exact hj) := getElem!_pos rest j (by rw [hrest_len]; exact hj)
            rw [h0] at hg
            rw [h1] at hg hm
            rw [h2]
            dsimp [b_suf]; rw [List.drop_drop]
            have hadd : (s0 - off + 7) + (rest[j]'(by rw [hrest_len]; exact hj) - (s0 + 7)) =
                rest[j]'(by rw [hrest_len]; exact hj) - off := by omega
            rwa [hadd])
        have hoa_full : ones a = ones a_pre + ones a_suf := by
          conv => lhs; rw [ha_sp, ones_append]
        have hlen_full : a.length = a_pre.length + a_suf.length := by
          conv => lhs; rw [ha_sp, List.length_append]
        have hdist_full : hammingDist a b = hammingDist a_pre b_pre + hammingDist a_suf b_suf := by
          conv => lhs; rw [ha_sp, hb_sp]
          exact hammingDist_append_s21f _ _ _ _ hpre_len
        have hones_suf_le : ones a_suf ≤ a_suf.length := ones_le_length a_suf
        have hones_pre_le : ones a_pre ≤ a_pre.length := ones_le_length a_pre
        omega
  refine hgen K starts e w 0 hlen hl (fun j hj => ⟨Nat.zero_le _, by simpa using hbd j hj⟩)
    hgap (fun j hj => by simpa using hmatch j hj) (fun j hj => hno j hj starts[j]!)

private theorem hasDisjointP7_counts_s21f (e : List Bool) (K : Nat) (hP7 : HasDisjointP7 e K) :
    3 * K ≤ ones e ∧ 4 * K ≤ e.length - ones e := by
  let w := List.replicate e.length true
  have hw_len : e.length = w.length := by simp [w]
  have hno : ∀ j (_hj : j < K) (st : Nat), (w.drop st).take 7 ≠ P7Block := by
    intro j _ st h
    have h2 : ((w.drop st).take 7)[2]? = P7Block[2]? := congrArg (fun l => l[2]?) h
    have hlen : (w.drop st).length = e.length - st := by simp [w]
    by_cases hst : st + 3 ≤ e.length
    · have h2l : 2 < ((w.drop st).take 7).length := by
        rw [List.length_take, hlen]; omega
      rw [getElem?_pos ((w.drop st).take 7) 2 h2l, List.getElem_take, List.getElem_drop,
          getElem?_pos P7Block 2 (by simp [P7Block])] at h2
      have hrep : w[st + 2]'(by simp [w]; omega) = true := by simp [w]
      rw [hrep] at h2
      simp [P7Block] at h2
    · have h2n : ((w.drop st).take 7)[2]? = none := by
        apply List.getElem?_eq_none
        rw [List.length_take, hlen]; omega
      rw [h2n] at h2
      simp [P7Block] at h2
  have hb := hasDisjointP7_bounds_s21f e w K hw_len hP7 hno
  exact ⟨hb.1, hb.2.1⟩

private theorem range_succ_cons_s21f (n : Nat) :
    List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  induction n with
  | zero => rfl
  | succ m ihm =>
    conv => lhs; rw [List.range_succ, ihm]
    rw [List.range_succ, List.map_append, List.map_singleton, List.cons_append]

private def sumNat_s21f : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat_s21f xs

private theorem sumNat_nil_s21f : sumNat_s21f [] = 0 := rfl
private theorem sumNat_cons_s21f (x : Nat) (xs : List Nat) :
    sumNat_s21f (x :: xs) = x + sumNat_s21f xs := rfl
private theorem sumNat_singleton_s21f (x : Nat) :
    sumNat_s21f [x] = x := Nat.add_zero x
private theorem sumNat_append_s21f (xs ys : List Nat) :
    sumNat_s21f (xs ++ ys) = sumNat_s21f xs + sumNat_s21f ys := by
  induction xs with
  | nil => simp [sumNat_s21f]
  | cons x xs ih => simp [sumNat_s21f, ih, Nat.add_assoc]

private theorem l1DistNat_eq_sum_prefix_s21f (u v : List Bool)
    (hl : u.length = v.length) (ho : ones u = ones v) :
    sumNat_s21f ((List.range u.length).map fun y =>
      Int.natAbs ((ones (u.take y) : Int) - (ones (v.take y) : Int))) =
    l1DistNat (oneIndices u) (oneIndices v) := by
  let N := u.length
  let r := ones u
  have hiu : (oneIndices u).length = r := oneIndices_length u
  have hiv : (oneIndices v).length = r := by rw [oneIndices_length, ← ho]
  have hshift : ∀ n (f : Nat → Nat), f 0 = 0 → f n = 0 →
      sumNat_s21f ((List.range n).map f) = sumNat_s21f ((List.range n).map fun y => f (y + 1)) := by
    intro n f h0 hn
    induction n with
    | zero => simp [sumNat_s21f]
    | succ n _ =>
      conv => lhs; rw [range_succ_cons_s21f n, List.map_cons, h0, sumNat_cons_s21f, Nat.zero_add, List.map_map]
      rw [List.range_succ, List.map_append, List.map_singleton, sumNat_append_s21f, sumNat_singleton_s21f, hn, Nat.add_zero]
      rfl
  let f : Nat → Nat := fun y => Int.natAbs ((ones (u.take y) : Int) - (ones (v.take y) : Int))
  have hf0 : f 0 = 0 := by simp [f, ones]
  have hfN : f N = 0 := by
    dsimp [f, N]
    rw [List.take_length, List.take_of_length_le (by omega), ho]
    simp
  rw [hshift N f hf0 hfN]
  have hsum_range : ∀ k (g : Nat → Nat), sumNat_s21f ((List.range (k + 1)).map g) = sumNat_s21f ((List.range k).map g) + g k := by
    intro k g; rw [List.range_succ, List.map_append, List.map_singleton, sumNat_append_s21f, sumNat_singleton_s21f]
  have hcomm : ∀ a b (g : Nat → Nat → Nat),
      sumNat_s21f ((List.range a).map fun t => sumNat_s21f ((List.range b).map fun m => g m t)) =
      sumNat_s21f ((List.range b).map fun m => sumNat_s21f ((List.range a).map fun t => g m t)) := by
    intro a b g
    induction a with
    | zero =>
      simp only [List.range_zero, List.map_nil, sumNat_nil_s21f]
      induction b with
      | zero => simp [sumNat_s21f]
      | succ b ihb => rw [hsum_range, ← ihb, Nat.add_zero]
    | succ a iha =>
      rw [hsum_range, iha]
      have hadd : ∀ k (g1 g2 : Nat → Nat),
          sumNat_s21f ((List.range k).map g1) + sumNat_s21f ((List.range k).map g2) =
            sumNat_s21f ((List.range k).map fun m => g1 m + g2 m) := by
        intro k g1 g2
        induction k with
        | zero => simp [sumNat_s21f]
        | succ k ihk => rw [hsum_range, hsum_range, hsum_range, ← ihk]; omega
      rw [hadd b (fun m => sumNat_s21f ((List.range a).map fun t => g m t)) (fun m => g m a)]
      congr 1
      apply List.map_congr_left
      intro m _
      exact (hsum_range a (fun t => g m t)).symm
  let ind : Nat → Nat → Nat := fun m t =>
    if ((oneIndices u)[m]! ≤ t ↔ ¬ ((oneIndices v)[m]! ≤ t)) then 1 else 0
  have hones_le : ∀ (w : List Bool) (k : Nat), ones (w.take k) ≤ ones w := by
    intro w k
    have hsp := List.take_append_drop k w
    have := ones_append (w.take k) (w.drop k)
    rw [hsp] at this; omega
  have hdiff_ind : ∀ (n x y : Nat), x ≤ n → y ≤ n →
      Int.natAbs ((x : Int) - (y : Int)) =
        sumNat_s21f ((List.range n).map fun m => if (m < x ↔ ¬ m < y) then 1 else 0) := by
    intro n
    induction n with
    | zero => intro x y hx hy; rw [show x = 0 by omega, show y = 0 by omega]; simp [sumNat_s21f]
    | succ n ihn =>
      intro x y hx hy
      rw [hsum_range]
      by_cases hxn : x = n + 1
      · subst hxn
        by_cases hyn : y = n + 1
        · subst hyn
          have h1 := ihn n n (Nat.le_refl n) (Nat.le_refl n)
          have hf : ¬ (n < n + 1 ↔ ¬ n < n + 1) := by omega
          simp only [hf, ↓reduceIte, Nat.add_zero]
          have hce : ((List.range n).map fun m => if (m < n + 1 ↔ ¬ m < n + 1) then 1 else 0) =
              ((List.range n).map fun m => if (m < n ↔ ¬ m < n) then 1 else 0) := by
            apply List.map_congr_left; intro m hm; have := List.mem_range.mp hm
            simp [show m < n by omega, show m < n + 1 by omega]
          rw [hce, ← h1]; simp
        · have h1 := ihn n y (Nat.le_refl n) (by omega)
          have ht : (n < n + 1 ↔ ¬ n < y) := by omega
          simp only [ht, ↓reduceIte]
          have hce : ((List.range n).map fun m => if (m < n + 1 ↔ ¬ m < y) then 1 else 0) =
              ((List.range n).map fun m => if (m < n ↔ ¬ m < y) then 1 else 0) := by
            apply List.map_congr_left; intro m hm; have := List.mem_range.mp hm
            simp [show m < n by omega, show m < n + 1 by omega]
          rw [hce, ← h1]; omega
      · by_cases hyn : y = n + 1
        · subst hyn
          have h1 := ihn x n (by omega) (Nat.le_refl n)
          have ht : (n < x ↔ ¬ n < n + 1) := by omega
          simp only [ht, ↓reduceIte]
          have hce : ((List.range n).map fun m => if (m < x ↔ ¬ m < n + 1) then 1 else 0) =
              ((List.range n).map fun m => if (m < x ↔ ¬ m < n) then 1 else 0) := by
            apply List.map_congr_left; intro m hm; have := List.mem_range.mp hm
            simp [show m < n by omega, show m < n + 1 by omega]
          rw [hce, ← h1]; omega
        · have h1 := ihn x y (by omega) (by omega)
          have hf : ¬ (n < x ↔ ¬ n < y) := by omega
          simp only [hf, ↓reduceIte, Nat.add_zero]
          exact h1
  have htake_iff : ∀ (w : List Bool) (m t : Nat), m < (oneIndices w).length →
      (m < ones (w.take (t + 1)) ↔ (oneIndices w)[m]! ≤ t) := by
    intro w m t hm
    obtain ⟨_, _, ht0, ht1⟩ := oneIndices_take_spec w m hm
    rw [getElem!_pos (oneIndices w) m hm]
    constructor
    · intro hlt
      apply Classical.byContradiction; intro hgt
      have := ones_take_mono_s21f w (t + 1) (oneIndices w)[m] (by omega)
      omega
    · intro hle
      have := ones_take_mono_s21f w ((oneIndices w)[m] + 1) (t + 1) (by omega)
      omega
  have hLHS : ((List.range N).map fun y => f (y + 1)) =
      ((List.range N).map fun t => sumNat_s21f ((List.range r).map fun m => ind m t)) := by
    apply List.map_congr_left
    intro t _
    dsimp [f]
    rw [hdiff_ind r _ _ (hones_le u (t + 1)) (by dsimp [r]; rw [ho]; exact hones_le v (t + 1))]
    congr 1
    apply List.map_congr_left
    intro m hm
    have hm_r : m < r := List.mem_range.mp hm
    have hu_iff := htake_iff u m t (by omega)
    have hv_iff := htake_iff v m t (by omega)
    dsimp [ind]; simp only [hu_iff, hv_iff]
  rw [hLHS, hcomm N r ind]
  have hcol : ∀ m (hm : m < r),
      sumNat_s21f ((List.range N).map fun t => ind m t) =
        if (oneIndices u)[m]! ≤ (oneIndices v)[m]! then (oneIndices v)[m]! - (oneIndices u)[m]!
        else (oneIndices u)[m]! - (oneIndices v)[m]! := by
    intro m hm
    let a := (oneIndices u)[m]!
    let b := (oneIndices v)[m]!
    have hmu : m < (oneIndices u).length := by omega
    have hmv : m < (oneIndices v).length := by omega
    have haN : a < N := by dsimp [a]; rw [getElem!_pos (oneIndices u) m hmu]; exact (oneIndices_take_spec u m hmu).1
    have hbN : b < N := by dsimp [b]; rw [getElem!_pos (oneIndices v) m hmv]; have := (oneIndices_take_spec v m hmv).1; omega
    have hrep_zero : ∀ k', sumNat_s21f (List.replicate k' 0) = 0 := by
      intro k'; induction k' with | zero => rfl | succ m ihm => rw [List.replicate_succ, sumNat_cons_s21f, ihm]
    have hsum_ab : ∀ n x y : Nat, x < n → y < n →
        sumNat_s21f ((List.range n).map fun t => if (x ≤ t ↔ ¬ y ≤ t) then 1 else 0) =
          if x ≤ y then y - x else x - y := by
      intro n
      induction n with
      | zero => intro x _ hx; omega
      | succ n ihn =>
        intro x y hx hy
        rw [hsum_range]
        have hcnt : ∀ k z : Nat, z ≤ k →
            sumNat_s21f ((List.range k).map fun t => if z ≤ t then 1 else 0) = k - z := by
          intro k z hz
          induction k with
          | zero => simp [sumNat_s21f]
          | succ k ihk =>
            rw [hsum_range]
            by_cases hzk : z ≤ k
            · rw [ihk hzk, if_pos hzk]; omega
            · have hzk1 : z = k + 1 := by omega
              subst hzk1
              have h0 : sumNat_s21f ((List.range k).map fun t => if k + 1 ≤ t then 1 else 0) = 0 := by
                have hce : ((List.range k).map fun t => if k + 1 ≤ t then 1 else 0) = List.replicate k 0 := by
                  apply List.ext_getElem (by simp)
                  intro i hi1 _; simp only [List.length_map, List.length_range] at hi1
                  simp [show ¬ (k + 1 ≤ i) by omega]
                rw [hce, hrep_zero]
              rw [h0, if_neg (by omega)]; omega
        by_cases hxn : x = n
        · by_cases hyn : y = n
          · have hf : ¬ (x ≤ n ↔ ¬ y ≤ n) := by omega
            simp only [hf, ↓reduceIte, Nat.add_zero, show x ≤ y by omega, show y - x = 0 by omega]
            have hce : ((List.range n).map fun t => if (x ≤ t ↔ ¬ y ≤ t) then 1 else 0) = List.replicate n 0 := by
              apply List.ext_getElem (by simp)
              intro i hi1 _; simp only [List.length_map, List.length_range] at hi1
              simp [show ¬ (x ≤ i) by omega, show ¬ (y ≤ i) by omega]
            rw [hce, hrep_zero]
          · have hf : ¬ (x ≤ n ↔ ¬ y ≤ n) := by omega
            simp only [hf, ↓reduceIte, Nat.add_zero, show ¬ (x ≤ y) by omega]
            have hce : ((List.range n).map fun t => if (x ≤ t ↔ ¬ y ≤ t) then 1 else 0) =
                ((List.range n).map fun t => if y ≤ t then 1 else 0) := by
              apply List.map_congr_left; intro t ht; have := List.mem_range.mp ht
              simp [show ¬ (x ≤ t) by omega]
            rw [hce, hcnt n y (by omega)]; omega
        · by_cases hyn : y = n
          · have hf : ¬ (x ≤ n ↔ ¬ y ≤ n) := by omega
            simp only [hf, ↓reduceIte, Nat.add_zero, show x ≤ y by omega]
            have hce : ((List.range n).map fun t => if (x ≤ t ↔ ¬ y ≤ t) then 1 else 0) =
                ((List.range n).map fun t => if x ≤ t then 1 else 0) := by
              apply List.map_congr_left; intro t ht; have := List.mem_range.mp ht
              simp [show ¬ (y ≤ t) by omega]
            rw [hce, hcnt n x (by omega)]; omega
          · have hf : ¬ (x ≤ n ↔ ¬ y ≤ n) := by omega
            simp only [hf, ↓reduceIte, Nat.add_zero]
            exact ihn x y (by omega) (by omega)
    exact hsum_ab N a b haN hbN
  have hmap_col : ((List.range r).map fun m => sumNat_s21f ((List.range N).map fun t => ind m t)) =
      ((List.range r).map fun m =>
        if (oneIndices u)[m]! ≤ (oneIndices v)[m]! then (oneIndices v)[m]! - (oneIndices u)[m]!
        else (oneIndices u)[m]! - (oneIndices v)[m]!) :=
    List.map_congr_left (fun m hm => hcol m (List.mem_range.mp hm))
  rw [hmap_col]
  have hl1_eq : ∀ k (xs ys : List Nat), xs.length = k → ys.length = k →
      sumNat_s21f ((List.range k).map fun m => if xs[m]! ≤ ys[m]! then ys[m]! - xs[m]! else xs[m]! - ys[m]!) =
        l1DistNat xs ys := by
    intro k
    induction k with
    | zero =>
      intro xs ys hx hy
      rw [List.length_eq_zero.mp hx, List.length_eq_zero.mp hy]; rfl
    | succ k ih =>
      intro xs ys hx hy
      cases xs with
      | nil => simp at hx
      | cons x xs =>
        cases ys with
        | nil => simp at hy
        | cons y ys =>
          have hrng : List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
            clear ih hx hy
            induction k with
            | zero => rfl
            | succ m ihm =>
              conv => lhs; rw [List.range_succ, ihm]
              rw [List.range_succ, List.map_append, List.map_singleton, List.cons_append]
          rw [hrng, List.map_cons, sumNat_cons_s21f, List.map_map]
          simp only [l1DistNat]
          have h0 : (if (x :: xs)[0]! ≤ (y :: ys)[0]! then (y :: ys)[0]! - (x :: xs)[0]!
              else (x :: xs)[0]! - (y :: ys)[0]!) =
              if x ≤ y then y - x else x - y := by simp
          have hcongr : ((List.range k).map (fun m =>
              if (x :: xs)[m + 1]! ≤ (y :: ys)[m + 1]! then (y :: ys)[m + 1]! - (x :: xs)[m + 1]!
              else (x :: xs)[m + 1]! - (y :: ys)[m + 1]!)) =
              ((List.range k).map fun m =>
                if xs[m]! ≤ ys[m]! then ys[m]! - xs[m]! else xs[m]! - ys[m]!) := by
            apply List.map_congr_left; intro m hm; have hm_k := List.mem_range.mp hm
            rw [getElem!_pos (x :: xs) (m + 1) (by simp at hx ⊢; omega),
                getElem!_pos (y :: ys) (m + 1) (by simp at hy ⊢; omega),
                getElem!_pos xs m (by simp at hx; omega),
                getElem!_pos ys m (by simp at hy; omega)]
            rfl
          rw [h0]
          change ((if x ≤ y then y - x else x - y) +
              sumNat_s21f ((List.range k).map fun m =>
                if (x :: xs)[m + 1]! ≤ (y :: ys)[m + 1]! then (y :: ys)[m + 1]! - (x :: xs)[m + 1]!
                else (x :: xs)[m + 1]! - (y :: ys)[m + 1]!)) =
              ((if x ≤ y then y - x else x - y) + l1DistNat xs ys)
          rw [hcongr, ih xs ys (by simp at hx; exact hx) (by simp at hy; exact hy)]
  exact hl1_eq r (oneIndices u) (oneIndices v) hiu hiv

private theorem deltaCyc_ge_of_all_s21f (N r lb : Nat) (W : List Bool)
    (hlb : lb ≤ N * r)
    (hall : ∀ s1 < N, ∀ s2 < N, lb ≤ l1DistNat (oneIndices (rotL s1 W)) (oneIndices (rotL s2 (dStar N r)))) :
    lb ≤ deltaCyc N r W := by
  unfold deltaCyc
  let rotsD := (List.range N).map fun s1 => oneIndices (rotL s1 W)
  let rotsS := (List.range N).map fun s2 => oneIndices (rotL s2 (dStar N r))
  have hall_m : ∀ is1 ∈ rotsD, ∀ is2 ∈ rotsS, lb ≤ l1DistNat is1 is2 := by
    intro is1 h1 is2 h2
    rcases List.mem_map.mp h1 with ⟨s1, hs1, rfl⟩
    rcases List.mem_map.mp h2 with ⟨s2, hs2, rfl⟩
    exact hall s1 (List.mem_range.mp hs1) s2 (List.mem_range.mp hs2)
  have hfold_inner : ∀ (ys : List (List Nat)) (acc : Nat) (is1 : List Nat),
      lb ≤ acc → (∀ y ∈ ys, lb ≤ l1DistNat is1 y) →
      lb ≤ ys.foldl (fun acc2 is2 => Nat.min acc2 (l1DistNat is1 is2)) acc := by
    intro ys acc is1 ha hy
    induction ys generalizing acc with
    | nil => exact ha
    | cons y ys ihy =>
      simp only [List.foldl_cons]
      apply ihy _ (Nat.le_min.mpr ⟨ha, hy y (List.mem_cons_self _ _)⟩)
        (fun z hz => hy z (List.mem_cons_of_mem _ hz))
  have hfold_outer : ∀ (xs : List (List Nat)) (acc : Nat),
      lb ≤ acc → (∀ x ∈ xs, ∀ y ∈ rotsS, lb ≤ l1DistNat x y) →
      lb ≤ xs.foldl (fun acc is1 => rotsS.foldl (fun acc2 is2 => Nat.min acc2 (l1DistNat is1 is2)) acc) acc := by
    intro xs acc ha hx
    induction xs generalizing acc with
    | nil => exact ha
    | cons x xs ihx =>
      simp only [List.foldl_cons]
      apply ihx _ (hfold_inner rotsS acc x ha (hx x (List.mem_cons_self _ _)))
        (fun z hz => hx z (List.mem_cons_of_mem _ hz))
  exact hfold_outer rotsD (N * r) hlb hall_m

private theorem rotL_take_diff_eq_fs_s21f (W d : List Bool) (N s1 s2 : Nat)
    (hN : 1 ≤ N) (hW : W.length = N) (hd : d.length = N) (ho : ones W = ones d)
    (hs1 : s1 < N) (_hs2 : s2 < N) :
    let s := (s2 + N - s1) % N
    ∀ y ≤ N,
      (ones ((rotL s1 W).take y) : Int) - (ones ((rotL s2 d).take y) : Int) =
        ((ones (W.take ((s1 + y) % N)) : Int) - (ones ((rotL s d).take ((s1 + y) % N)) : Int)) -
        ((ones (W.take s1) : Int) - (ones ((rotL s d).take s1) : Int)) := by
  intro s y hy
  let f : Nat → Int := fun t => (ones (W.take t) : Int) - (ones ((rotL s d).take t) : Int)
  have hstep_f : ∀ t (ht : t < N),
      f ((t + 1) % N) - f t =
        (if W[t]'(by rw [hW]; exact ht) then (1 : Int) else 0) -
        (if (rotL s d)[t]'(by rw [rotL_length, hd]; exact ht) then (1 : Int) else 0) := by
    intro t ht
    by_cases ht1 : t + 1 < N
    · rw [Nat.mod_eq_of_lt ht1]
      dsimp [f]
      rw [ones_take_succ_s21f W t (by rw [hW]; exact ht),
          ones_take_succ_s21f (rotL s d) t (by rw [rotL_length, hd]; exact ht),
          Int.natCast_add, Int.natCast_add]
      cases W[t]'(by rw [hW]; exact ht) <;> cases (rotL s d)[t]'(by rw [rotL_length, hd]; exact ht) <;> simp <;> omega
    · have htn : t = N - 1 := by omega
      have hmod : (t + 1) % N = 0 := by rw [htn, Nat.sub_add_cancel hN, Nat.mod_self]
      rw [hmod]
      dsimp [f]
      have hf0 : ones (W.take 0) = 0 := by simp [ones]
      have hg0 : ones ((rotL s d).take 0) = 0 := by simp [ones]
      have hW_full := ones_take_succ_s21f W t (by rw [hW]; exact ht)
      have hd_full := ones_take_succ_s21f (rotL s d) t (by rw [rotL_length, hd]; exact ht)
      have htw : W.take (t + 1) = W := by
        rw [htn, Nat.sub_add_cancel hN]; exact List.take_of_length_le (by rw [hW]; exact Nat.le_refl N)
      have htd : (rotL s d).take (t + 1) = rotL s d := by
        rw [htn, Nat.sub_add_cancel hN]; exact List.take_of_length_le (by rw [rotL_length, hd]; exact Nat.le_refl N)
      rw [htw] at hW_full
      rw [htd, ones_rotL] at hd_full
      simp only [List.take_zero, ones] at hW_full hd_full ⊢
      dsimp [f]
      simp only [List.take_zero, ones, Int.natCast_zero, Int.zero_sub]
      have hho : ones W = ones d := ho
      cases hWt : W[t]'(by rw [hW]; exact ht) <;>
        cases hdt : (rotL s d)[t]'(by rw [rotL_length, hd]; exact ht) <;>
        simp only [hWt, hdt, ↓reduceIte, Bool.false_eq_true] at hW_full hd_full ⊢ <;> omega
  induction y with
  | zero => simp [ones, Nat.mod_eq_of_lt hs1]
  | succ y ih =>
    have hy' : y < N := by omega
    have ih' := ih (by omega)
    rw [ones_take_succ_s21f (rotL s1 W) y (by rw [rotL_length, hW]; exact hy'),
        ones_take_succ_s21f (rotL s2 d) y (by rw [rotL_length, hd]; exact hy'),
        rotL_getElem s1 W y (by rw [rotL_length, hW]; exact hy'),
        rotL_getElem s2 d y (by rw [rotL_length, hd]; exact hy')]
    simp only [hW, hd]
    have hrot_s : (rotL s d)[(s1 + y) % N]'(by rw [rotL_length, hd]; exact Nat.mod_lt _ hN) =
        d[(s2 + y) % N]'(by rw [hd]; exact Nat.mod_lt _ hN) := by
      rw [rotL_getElem s d ((s1 + y) % N) (by rw [rotL_length, hd]; exact Nat.mod_lt _ hN)]
      simp only [hd]
      congr 1
      have h1 : (s + (s1 + y) % N) % N = ((s2 + N - s1) + (s1 + y)) % N := by
        dsimp [s]
        rw [Nat.add_mod ((s2 + N - s1) % N), Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
      have h2 : s2 + N - s1 + (s1 + y) = (s2 + y) + 1 * N := by omega
      rw [h1, h2, Nat.add_mul_mod_self_right]
    have hmod_next : (s1 + (y + 1)) % N = ((s1 + y) % N + 1) % N := by
      rw [Nat.add_mod ((s1 + y) % N) 1 N, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hsf := hstep_f ((s1 + y) % N) (Nat.mod_lt _ hN)
    rw [← hmod_next, hrot_s] at hsf
    change ((ones ((rotL s1 W).take y) + if W[(s1 + y) % N]'(by rw [hW]; exact Nat.mod_lt _ hN) then 1 else 0 : Nat) : Int) -
        ((ones ((rotL s2 d).take y) + if d[(s2 + y) % N]'(by rw [hd]; exact Nat.mod_lt _ hN) then 1 else 0 : Nat) : Int) =
      f ((s1 + (y + 1)) % N) - f s1
    dsimp [f] at hsf ih' ⊢
    cases hW1 : W[(s1 + y) % N]'(by rw [hW]; exact Nat.mod_lt _ hN) <;>
      cases hd1 : d[(s2 + y) % N]'(by rw [hd]; exact Nat.mod_lt _ hN) <;>
      simp only [hW1, hd1, ↓reduceIte, Bool.false_eq_true] at hsf ⊢ <;> omega

private theorem dStar_rotL_eq_indicator_s21f (N r s t : Nat)
    (hr : 1 ≤ r) (hrN : r < N) (hs : s < N) (ht : t < N) :
    let a : Nat → Nat := fun u => (N - (u * r) % N) % N
    ((ones ((dStar N r).take t) : Int) - (ones ((rotL s (dStar N r)).take t) : Int) = 1 ↔ N ≤ a t + a s) ∧
    ((ones ((dStar N r).take t) : Int) - (ones ((rotL s (dStar N r)).take t) : Int) = 0 ↔ a t + a s < N) := by
  intro a
  have hN : 1 ≤ N := by omega
  let d := dStar N r
  have hd_len : d.length = N := dStar_length N r
  have hd_ones : ones d = r := dStar_ones N r hN (by omega)
  have ha_lt : ∀ u, a u < N := fun u => Nat.mod_lt _ hN
  have ha_eq : ∀ u, u ≤ N → u * r + a u = N * ones (d.take u) := by
    intro u hu
    dsimp [d]; rw [dStar_ones_take N r u hN (by omega) hu]
    have hdiv := Nat.div_add_mod (u * r) N
    rw [Nat.mul_comm N (u * r / N)] at hdiv
    have hmod := Nat.mod_lt (u * r) hN
    by_cases hm0 : (u * r) % N = 0
    · have hau : a u = 0 := by dsimp [a]; rw [hm0]; simp
      have hceil : (u * r + N - 1) / N = (u * r) / N := by
        by_cases hur : u * r = 0
        · rw [hur, Nat.zero_add, Nat.zero_div]; exact Nat.div_eq_of_lt (by omega)
        · have hpos_q : 1 ≤ u * r / N := by
            apply Classical.byContradiction; intro h0
            have hq0 : u * r / N = 0 := Nat.eq_zero_of_not_pos h0
            rw [hq0, Nat.zero_mul, hm0] at hdiv; omega
          have hN_le_q : N ≤ (u * r / N) * N := by
            have := Nat.mul_le_mul_right N hpos_q; rwa [Nat.one_mul] at this
          have heq2 : u * r + N - 1 = (N - 1) + (u * r / N) * N := by omega
          rw [heq2, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt (by omega : N - 1 < N), Nat.zero_add]
      rw [hau, hceil, Nat.add_zero, Nat.mul_comm N (u * r / N)]; omega
    · have hau : a u = N - (u * r) % N := by dsimp [a]; exact Nat.mod_eq_of_lt (by omega)
      have hpos_mod : 1 ≤ (u * r) % N := Nat.pos_of_ne_zero hm0
      have hceil : (u * r + N - 1) / N = (u * r) / N + 1 := by
        have heq : u * r + N - 1 = ((u * r) % N - 1) + ((u * r) / N + 1) * N := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [heq, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt (by omega : (u * r) % N - 1 < N), Nat.zero_add]
      rw [hau, hceil, Nat.mul_add, Nat.mul_one, Nat.mul_comm N (u * r / N)]; omega
  have hsp := ones_rotL_take_split_s21f d s t (by rw [hd_len]; exact hs) (by rw [hd_len]; exact Nat.le_of_lt ht)
  have heq_N : (N : Int) * ((ones (d.take t) : Int) - (ones ((rotL s d).take t) : Int)) =
      (a t : Int) + (a s : Int) - (a ((s + t) % N) : Int) := by
    rw [Int.mul_sub, ← Int.natCast_mul, ← Int.natCast_mul]
    have hat := ha_eq t (Nat.le_of_lt ht)
    have has := ha_eq s (Nat.le_of_lt hs)
    have hast := ha_eq ((s + t) % N) (Nat.le_of_lt (Nat.mod_lt _ hN))
    by_cases hst : s + t ≤ N
    · have h1 := hsp.1 (by rw [hd_len]; exact hst)
      by_cases hstN : s + t = N
      · rw [hstN, Nat.mod_self] at hast ⊢
        have htakeN : d.take N = d := List.take_of_length_le (by rw [hd_len]; exact Nat.le_refl N)
        rw [hstN, htakeN, hd_ones] at h1
        have ha0 : a 0 = 0 := by simp [a]
        rw [ha0] at hast ⊢
        have hsum : s + t = N := hstN
        have hmul : t * r + s * r = N * r := by rw [← Nat.add_mul, Nat.add_comm t s, hsum]
        have hN_mul : N * r = N * (ones (d.take s) + ones ((rotL s d).take t)) := by rw [← h1]
        rw [Nat.mul_add] at hN_mul
        dsimp [d] at *; omega
      · have hst_lt : s + t < N := by omega
        rw [Nat.mod_eq_of_lt hst_lt] at hast ⊢
        have hmul : t * r + s * r = (s + t) * r := by rw [← Nat.add_mul, Nat.add_comm t s]
        have hN_mul : N * ones (d.take (s + t)) = N * (ones (d.take s) + ones ((rotL s d).take t)) := by rw [← h1]
        rw [Nat.mul_add] at hN_mul
        dsimp [d] at *; omega
    · have hlt_N : N < s + t := by omega
      have h1 := hsp.2 (by rw [hd_len]; exact hlt_N)
      rw [hd_ones, hd_len] at h1
      have hmod : (s + t) % N = s + t - N := by
        have heq : s + t = (s + t - N) + 1 * N := by omega
        conv => lhs; rw [heq, Nat.add_mul_mod_self_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmod] at hast ⊢
      have hmul : t * r + s * r = N * r + (s + t - N) * r := by
        rw [← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
      have hN_mul : N * (r + ones (d.take (s + t - N))) = N * (ones (d.take s) + ones ((rotL s d).take t)) := by rw [← h1]
      rw [Nat.mul_add, Nat.mul_add] at hN_mul
      dsimp [d] at *; omega
  have ha_t := ha_lt t
  have ha_s := ha_lt s
  have ha_st := ha_lt ((s + t) % N)
  have hg_bounds : 0 ≤ (ones (d.take t) : Int) - (ones ((rotL s d).take t) : Int) ∧
      (ones (d.take t) : Int) - (ones ((rotL s d).take t) : Int) ≤ 1 := by
    have : -1 * (N : Int) < (N : Int) * ((ones (d.take t) : Int) - (ones ((rotL s d).take t) : Int)) ∧
        (N : Int) * ((ones (d.take t) : Int) - (ones ((rotL s d).take t) : Int)) < 2 * (N : Int) := by
      omega
    constructor
    · apply Classical.byContradiction; intro hlt
      have hle : (ones (d.take t) : Int) - (ones ((rotL s d).take t) : Int) ≤ -1 := by omega
      have : (N : Int) * ((ones (d.take t) : Int) - (ones ((rotL s d).take t) : Int)) ≤ (N : Int) * (-1) :=
        Int.mul_le_mul_of_nonneg_left hle (by omega)
      omega
    · apply Classical.byContradiction; intro hgt
      have hge : 2 ≤ (ones (d.take t) : Int) - (ones ((rotL s d).take t) : Int) := by omega
      have : (N : Int) * 2 ≤ (N : Int) * ((ones (d.take t) : Int) - (ones ((rotL s d).take t) : Int)) :=
        Int.mul_le_mul_of_nonneg_left hge (by omega)
      omega
  have hmod_a : ((a t + a s) % N) = a ((s + t) % N) := by
    have hsum_t : (t * r + a t) % N = 0 := by rw [ha_eq t (Nat.le_of_lt ht), Nat.mul_comm, Nat.mul_mod_left]
    have hsum_s : (s * r + a s) % N = 0 := by rw [ha_eq s (Nat.le_of_lt hs), Nat.mul_comm, Nat.mul_mod_left]
    have hsum_st : (((s + t) % N) * r + a ((s + t) % N)) % N = 0 := by
      rw [ha_eq ((s + t) % N) (Nat.le_of_lt (Nat.mod_lt _ hN)), Nat.mul_comm, Nat.mul_mod_left]
    have hm1 : ((s + t) * r + (a t + a s)) % N = 0 := by
      have : (s + t) * r + (a t + a s) = (s * r + a s) + (t * r + a t) := by
        rw [Nat.add_mul]; omega
      rw [this, Nat.add_mod, hsum_s, hsum_t]; simp
    have hm2 : ((s + t) * r + a ((s + t) % N)) % N = 0 := by
      have hmod_mul : ((s + t) * r) % N = (((s + t) % N) * r) % N := by
        rw [Nat.mul_mod (s + t) r N, Nat.mul_mod ((s + t) % N) r N, Nat.mod_mod]
      rw [Nat.add_mod ((s + t) * r), hmod_mul, ← Nat.add_mod, hsum_st]
    have hdiff_mod : (a t + a s) % N = a ((s + t) % N) % N := by
      have h1 : ((s + t) * r % N + (a t + a s) % N) % N = 0 := by rw [← Nat.add_mod, hm1]
      have h2 : ((s + t) * r % N + a ((s + t) % N) % N) % N = 0 := by rw [← Nat.add_mod, hm2]
      have hlt1 := Nat.mod_lt ((s + t) * r) hN
      have hlt2 := Nat.mod_lt (a t + a s) hN
      have hlt3 := Nat.mod_lt (a ((s + t) % N)) hN
      by_cases hsum_0 : (s + t) * r % N + (a t + a s) % N = 0
      · have h0a : (a t + a s) % N = 0 := by omega
        have h0r : (s + t) * r % N = 0 := by omega
        rw [h0r, Nat.zero_add, Nat.mod_eq_of_lt hlt3] at h2
        omega
      · have hgeN : (s + t) * r % N + (a t + a s) % N ≥ N := by
          apply Classical.byContradiction; intro hlt
          rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
        have hsum1 : (s + t) * r % N + (a t + a s) % N = N := by
          have hlt2N : (s + t) * r % N + (a t + a s) % N < 2 * N := by omega
          have heq : (s + t) * r % N + (a t + a s) % N = ((s + t) * r % N + (a t + a s) % N - N) + 1 * N := by omega
          rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
        have hgeN2 : (s + t) * r % N + a ((s + t) % N) % N ≥ N := by
          apply Classical.byContradiction; intro hlt
          rw [Nat.mod_eq_of_lt (by omega)] at h2
          omega
        have hsum2 : (s + t) * r % N + a ((s + t) % N) % N = N := by
          have heq : (s + t) * r % N + a ((s + t) % N) % N = ((s + t) * r % N + a ((s + t) % N) % N - N) + 1 * N := by omega
          rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at h2; omega
        omega
    rwa [Nat.mod_eq_of_lt ha_st] at hdiff_mod
  constructor
  · constructor
    · intro hg1; rw [hg1, Int.mul_one] at heq_N; omega
    · intro hle
      have hmod : (a t + a s) % N = a t + a s - N := by
        have heq : a t + a s = (a t + a s - N) + 1 * N := by omega
        conv => lhs; rw [heq, Nat.add_mul_mod_self_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmod] at hmod_a
      have h1 : (N : Int) * ((ones (d.take t) : Int) - (ones ((rotL s d).take t) : Int)) = (N : Int) * 1 := by
        rw [Int.mul_one]; omega
      exact Int.eq_of_mul_eq_mul_left (by omega) h1
  · constructor
    · intro hg0; rw [hg0, Int.mul_zero] at heq_N; omega
    · intro hlt
      rw [Nat.mod_eq_of_lt hlt] at hmod_a
      have h1 : (N : Int) * ((ones (d.take t) : Int) - (ones ((rotL s d).take t) : Int)) = (N : Int) * 0 := by
        rw [Int.mul_zero]; omega
      exact Int.eq_of_mul_eq_mul_left (by omega) h1

private theorem gcd_add_self_right_s21f (a b : Nat) : Nat.gcd (a + b) b = Nat.gcd a b := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · have hd := Nat.dvd_sub (Nat.le_add_left b a) (Nat.gcd_dvd_left (a + b) b) (Nat.gcd_dvd_right (a + b) b)
      rwa [Nat.add_sub_cancel] at hd
    · exact Nat.gcd_dvd_right (a + b) b
  · apply Nat.dvd_gcd
    · exact Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
    · exact Nat.gcd_dvd_right a b

private theorem a_at_tenPositions_s21f (N r : Nat) (hr : 1 ≤ r) (hrN : r < N) (hgcd : Nat.gcd N r = 1) :
    let m := Nat.min r (N - r)
    let α := if 2 * r ≤ N then N % m else (m - N % m) % m
    let σ := if 2 * r ≤ N then 0 else 1
    let a : Nat → Nat := fun u => (N - (u * r) % N) % N
    Nat.gcd m α = 1 ∧
    ∀ j (hj : j < m),
      let p := (tenPositions N r)[j]'(by rw [tenPositions_length_s21f]; exact hj)
      a (p + 1) = (N - m) + ((j + σ) * α) % m := by
  intro m α σ a
  have hN : 1 ≤ N := by omega
  have hm_pos : 1 ≤ m := Nat.le_min.mpr ⟨hr, by omega⟩
  by_cases h2r : 2 * r ≤ N
  · have hmr : m = r := Nat.min_eq_left (by omega)
    have hα : α = N % r := by simp [α, h2r, hmr]
    have hσ : σ = 0 := by simp [σ, h2r]
    have hgcd_m : Nat.gcd m α = 1 := by
      rw [hmr, hα, Nat.gcd_comm, ← Nat.gcd_rec r N, Nat.gcd_comm]
      exact hgcd
    refine ⟨hgcd_m, fun j hj => ?_⟩
    intro p
    have hjr : j < r := by rw [← hmr]; exact hj
    have hp_eq : p = j * N / r := by simp [p, tenPositions, h2r]
    have hdiv := Nat.div_add_mod (j * N) r
    have hmod := Nat.mod_lt (j * N) hr
    have hpr : (p + 1) * r = j * N + (r - (j * N) % r) := by
      rw [hp_eq, Nat.add_mul, Nat.one_mul, Nat.mul_comm (j * N / r) r]; omega
    have hrem_pos : 1 ≤ r - (j * N) % r := by omega
    have hrem_lt : r - (j * N) % r < N := by omega
    have hmod_pr : ((p + 1) * r) % N = r - (j * N) % r := by
      rw [hpr, Nat.add_comm (j * N), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
    have ha_val : a (p + 1) = N - (r - (j * N) % r) := by
      dsimp [a]; rw [hmod_pr, Nat.mod_eq_of_lt (by omega)]
    have hmod_α : (j * N) % r = ((j + σ) * α) % m := by
      rw [hσ, Nat.add_zero, hmr, hα]; rw [Nat.mul_mod j (N % r) r, Nat.mod_mod, ← Nat.mul_mod]
    rw [ha_val, ← hmod_α]; rw [show r = m from hmr.symm] at hmod ⊢; omega
  · have hmr : m = N - r := Nat.min_eq_right (by omega)
    have hα : α = (m - N % m) % m := by simp [α, h2r]
    have hσ : σ = 1 := by simp [σ, h2r]
    have hgcd_mN : Nat.gcd m N = 1 := by
      have hsub : ∀ x y, y ≤ x → Nat.gcd x y = Nat.gcd (x - y) y := by
        intro x y hy
        conv => lhs; rw [show x = (x - y) + y by omega, gcd_add_self_right_s21f]
      have hg1 : Nat.gcd N m = Nat.gcd r m := by rw [hsub N m (by omega), show N - m = r by omega]
      have hg2 : Nat.gcd N r = Nat.gcd m r := by rw [hsub N r (by omega), show N - r = m from hmr.symm]
      rw [Nat.gcd_comm m N, hg1, Nat.gcd_comm r m, ← hg2, hgcd]
    have hgcd_m : Nat.gcd m α = 1 := by
      have h1 : Nat.gcd m (m - N % m) = Nat.gcd m (N % m) := by
        have hm_le : N % m ≤ m := Nat.le_of_lt (Nat.mod_lt N hm_pos)
        calc Nat.gcd m (m - N % m)
            = Nat.gcd (m - N % m) m := Nat.gcd_comm _ _
          _ = Nat.gcd (m - N % m) (N % m + (m - N % m)) := by congr 1; omega
          _ = Nat.gcd (N % m) (m - N % m) := by rw [Nat.gcd_comm, gcd_add_self_right_s21f]
          _ = Nat.gcd ((m - N % m) + N % m) (N % m) := by
              rw [Nat.gcd_comm, ← gcd_add_self_right_s21f]
          _ = Nat.gcd m (N % m) := by congr 1; omega
      have hmod_g : Nat.gcd m α = Nat.gcd m (m - N % m) := by
        rw [hα, Nat.gcd_comm, ← Nat.gcd_rec m (m - N % m)]
      rw [hmod_g, h1, Nat.gcd_comm, ← Nat.gcd_rec m N]
      exact hgcd_mN
    refine ⟨hgcd_m, fun j hj => ?_⟩
    intro p
    have hjm : j < m := by omega
    have hp_eq : p = ((j + 1) * N + m - 1) / m - 2 := by simp [p, tenPositions, h2r, hmr]
    let q := p + 1
    have hq_eq : q = ((j + 1) * N - 1) / m := by
      dsimp [q]; rw [hp_eq]
      have h1 : 1 ≤ (j + 1) * N := Nat.mul_pos (Nat.succ_pos j) hN
      have heq : (j + 1) * N + m - 1 = ((j + 1) * N - 1) + 1 * m := by omega
      rw [heq, Nat.add_mul_div_right _ _ hm_pos]
      have h2m : 2 * m ≤ (j + 1) * N - 1 := by
        have : N ≤ (j + 1) * N := Nat.le_mul_of_pos_left N (Nat.succ_pos j)
        omega
      have hq2 : 2 ≤ ((j + 1) * N - 1) / m + 1 := by
        have := (Nat.le_div_iff_mul_le hm_pos).mpr h2m
        omega
      omega
    have hdiv := Nat.div_add_mod ((j + 1) * N - 1) m
    have hmod := Nat.mod_lt ((j + 1) * N - 1) hm_pos
    let rem := ((j + 1) * N - 1) % m
    have hqm : q * m = (j + 1) * N - 1 - rem := by
      rw [hq_eq, Nat.mul_comm (((j + 1) * N - 1) / m) m]
      have h1 : 1 ≤ (j + 1) * N := Nat.mul_pos (Nat.succ_pos j) hN
      omega
    have hqr : q * r = (q - j - 1) * N + (rem + 1) := by
      have h1 : r = N - m := by omega
      have hqm_lt : q * m < (j + 1) * N := by
        have h1 : 1 ≤ (j + 1) * N := Nat.mul_pos (Nat.succ_pos j) hN
        rw [hqm]; omega
      have hq_ge : j + 1 ≤ q := by
        have hqm_ge : (j + 1) * N ≤ q * m + m := by
          rw [hq_eq, Nat.mul_comm (((j + 1) * N - 1) / m) m]; omega
        have hq_gt_j : j < q := by
          apply Classical.byContradiction; intro hle
          have hqm_le : q * m ≤ j * m := Nat.mul_le_mul_right m (by omega)
          have h2m : 2 * m < N := by omega
          have hj_mul : j * m + m ≤ j * N + m := by
            have := Nat.mul_le_mul_left j (by omega : m ≤ N); omega
          have hjN : (j + 1) * N = j * N + N := by rw [Nat.add_mul, Nat.one_mul]
          omega
        omega
      have hsub_mul : (q - j - 1) * N = q * N - (j + 1) * N := by
        rw [show q - j - 1 = q - (j + 1) by omega, Nat.mul_sub_right_distrib]
      have hqr_eq : q * r + q * m = q * N := by
        rw [← Nat.mul_add]; congr 1; omega
      have h1 : 1 ≤ (j + 1) * N := Nat.mul_pos (Nat.succ_pos j) hN
      have hqN_ge : (j + 1) * N ≤ q * N := Nat.mul_le_mul_right N hq_ge
      rw [hsub_mul]; omega
    have hrem1_lt : rem + 1 < N := by omega
    have hmod_qr : (q * r) % N = rem + 1 := by
      rw [hqr, Nat.add_comm ((q - j - 1) * N), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem1_lt]
    have ha_val : a (p + 1) = (N - m) + (m - 1 - rem) := by
      change a q = (N - m) + (m - 1 - rem)
      dsimp [a]; rw [hmod_qr, Nat.mod_eq_of_lt (by omega)]
      omega
    have hmod_α : m - 1 - rem = ((j + σ) * α) % m := by
      rw [hσ]
      have hrem_lt_m : rem < m := hmod
      have hadd : (((j + 1) * N) % m + (m - 1 - rem)) % m = 0 := by
        have h1 : 1 ≤ (j + 1) * N := Nat.mul_pos (Nat.succ_pos j) hN
        have h2 : (j + 1) * N = q * m + (rem + 1) := by omega
        have h3 : (j + 1) * N + (m - 1 - rem) = (q + 1) * m := by
          rw [h2]; conv => rhs; rw [Nat.add_mul, Nat.one_mul]
          omega
        rw [Nat.add_mod ((j + 1) * N % m), Nat.mod_mod, ← Nat.add_mod, h3, Nat.mul_mod_left]
      have hadd2 : (((j + 1) * N) % m + ((j + 1) * α) % m) % m = 0 := by
        have h1 : (j + 1) * N + (j + 1) * (m - N % m) = (j + 1) * (N + m - N % m) := by
          rw [← Nat.mul_add]; congr 1; have := Nat.mod_lt N hm_pos; omega
        have hdiv_N : N = (N / m) * m + N % m := by
          have := Nat.div_add_mod N m; rw [Nat.mul_comm] at this; exact this.symm
        have h2 : N + m - N % m = (N / m + 1) * m := by rw [Nat.add_mul, Nat.one_mul]; omega
        rw [h2] at h1
        have hα_mod : ((j + 1) * α) % m = ((j + 1) * (m - N % m)) % m := by
          rw [hα, Nat.mul_mod (j + 1) ((m - N % m) % m) m, Nat.mod_mod, ← Nat.mul_mod]
        have hlhs : (((j + 1) * N) % m + ((j + 1) * α) % m) % m = ((j + 1) * N + (j + 1) * (m - N % m)) % m := by
          rw [hα_mod, ← Nat.add_mod]
        rw [hlhs, h1, ← Nat.mul_assoc, Nat.mul_mod_left]
      have hlt1 : m - 1 - rem < m := by omega
      have hlt2 : ((j + 1) * α) % m < m := Nat.mod_lt _ hm_pos
      have hlt3 := Nat.mod_lt ((j + 1) * N) hm_pos
      by_cases h0 : (j + 1) * N % m = 0
      · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt hlt1] at hadd
        rw [h0, Nat.zero_add, Nat.mod_eq_of_lt hlt2] at hadd2
        omega
      · have hge1 : m ≤ (j + 1) * N % m + (m - 1 - rem) := by
          apply Classical.byContradiction; intro hlt
          rw [Nat.mod_eq_of_lt (by omega)] at hadd; omega
        have hge2 : m ≤ (j + 1) * N % m + ((j + 1) * α) % m := by
          apply Classical.byContradiction; intro hlt
          rw [Nat.mod_eq_of_lt (by omega)] at hadd2; omega
        have hs1 : (j + 1) * N % m + (m - 1 - rem) = m := by
          have heq : (j + 1) * N % m + (m - 1 - rem) = ((j + 1) * N % m + (m - 1 - rem) - m) + 1 * m := by omega
          conv at hadd => lhs; rw [heq, Nat.add_mul_mod_self_right]
          rw [Nat.mod_eq_of_lt (by omega)] at hadd; omega
        have hs2 : (j + 1) * N % m + ((j + 1) * α) % m = m := by
          have heq : (j + 1) * N % m + ((j + 1) * α) % m = ((j + 1) * N % m + ((j + 1) * α) % m - m) + 1 * m := by omega
          conv at hadd2 => lhs; rw [heq, Nat.add_mul_mod_self_right]
          rw [Nat.mod_eq_of_lt (by omega)] at hadd2; omega
        omega
    rw [ha_val, hmod_α]

/-- **Corollary A3.3 (`familyA_P7_deltaCyc_ge`, Tier 1, `(d)`)**:
    For every coprime `(N, r)` (`1 ≤ r < N`, `Nat.gcd N r = 1`) and every `e : List Bool` of length
    `m = min r (N - r)` containing `K` pairwise disjoint occurrences of `P_7 = [1, 1, 0, 1, 0, 0, 0]`,
    `deltaCyc N r (phiFamilyA N r e) ≥ K` unconditionally. -/
theorem familyA_P7_deltaCyc_ge (N r K : Nat) (e : List Bool)
    (hr : 1 ≤ r) (hrN : r < N) (hgcd : Nat.gcd N r = 1)
    (he : e.length = Nat.min r (N - r)) (hP7 : HasDisjointP7 e K) :
    K ≤ deltaCyc N r (phiFamilyA N r e) := by
  classical
  have hN : 1 ≤ N := by omega
  let m := Nat.min r (N - r)
  have hm_pos : 1 ≤ m := Nat.le_min.mpr ⟨hr, by omega⟩
  let W := phiFamilyA N r e
  have hW_len : W.length = N := phiFamilyA_length N r e
  have hW_ones : ones W = r := phiFamilyA_ones N r e hr hrN
  have hd_len : (dStar N r).length = N := dStar_length N r
  have hd_ones : ones (dStar N r) = r := dStar_ones N r hN (by omega)
  have hA := familyA_10_positions_disjoint N r hr hrN
  let ps := tenPositions N r
  have hps_len : ps.length = m := hA.1
  have hps_sub_range : ∀ j (hj : j < m),
      ps[j]'(by rw [hps_len]; exact hj) + 1 ∈ List.range N := fun j hj =>
    List.mem_range.mpr (hA.2.2.2.1 j hj).1
  have hps1_nodup : (ps.map (· + 1)).Nodup := by
    apply nodup_of_strict_mono_getElem_s21f
    intro i j hi hj hij
    rw [List.length_map, hps_len] at hi hj
    simp only [List.getElem_map]
    have := hA.2.2.2.2.1 i j hi hj hij
    dsimp [ps]; omega
  let α := if 2 * r ≤ N then N % m else (m - N % m) % m
  let σ := if 2 * r ≤ N then 0 else 1
  have ha_spec := a_at_tenPositions_s21f N r hr hrN hgcd
  have hgcd_m : Nat.gcd m α = 1 := ha_spec.1
  let ind : Nat → Nat := fun t =>
    if ∃ j, ∃ (_hj1 : j < ps.length) (_hj2 : j < e.length), e[j] = true ∧ ps[j] + 1 = t then 1 else 0
  have hcounts := hasDisjointP7_counts_s21f e K hP7
  have hK_ones : K ≤ ones e := by omega
  have hK_zeros : K ≤ m - ones e := by dsimp [m]; rw [← he]; omega
  have h_lb_all : ∀ s1 < N, ∀ s2 < N,
      K ≤ l1DistNat (oneIndices (rotL s1 W)) (oneIndices (rotL s2 (dStar N r))) := by
    intro s1 hs1 s2 hs2
    let s := (s2 + N - s1) % N
    have hs : s < N := Nat.mod_lt _ hN
    let f : Nat → Int := fun t => (ones (W.take t) : Int) - (ones ((rotL s (dStar N r)).take t) : Int)
    let g : Nat → Int := fun t => (ones ((dStar N r).take t) : Int) - (ones ((rotL s (dStar N r)).take t) : Int)
    have hind_eq_f : ∀ t (ht : t < N), f t = g t - (ind t : Int) := by
      intro t ht
      have htake := phiFamilyA_take_ones_eq_s21f N r e hr hrN t (Nat.le_of_lt ht)
      dsimp [f, g, ind, W, ps]
      omega
    have hl1 := l1DistNat_eq_sum_prefix_s21f (rotL s1 W) (rotL s2 (dStar N r))
      (by rw [rotL_length, rotL_length, hW_len, hd_len])
      (by rw [ones_rotL, ones_rotL, hW_ones, hd_ones])
    rw [rotL_length, hW_len] at hl1
    have hshift := rotL_take_diff_eq_fs_s21f W (dStar N r) N s1 s2 hN hW_len hd_len
      (hW_ones.trans hd_ones.symm) hs1 hs2
    let m0 := f s1
    have hm_bound : m0 = 1 ∨ m0 = 0 ∨ m0 = -1 := by
      have hg := dStar_rotL_eq_indicator_s21f N r s s1 hr hrN hs hs1
      have hgb : g s1 = 0 ∨ g s1 = 1 := by
        by_cases hNle : N ≤ (N - (s1 * r) % N) % N + (N - (s * r) % N) % N
        · right; exact hg.1.mpr hNle
        · left; exact hg.2.mpr (Nat.lt_of_not_le hNle)
      have hib : ind s1 = 0 ∨ ind s1 = 1 := by dsimp [ind]; split <;> omega
      have hf1 := hind_eq_f s1 hs1
      change m0 = g s1 - (ind s1 : Int) at hf1
      rcases hgb with hg0 | hg0 <;> rcases hib with hi0 | hi0 <;> omega
    have hsum_perm : sumNat_s21f ((List.range N).map fun y => Int.natAbs ((ones ((rotL s1 W).take y) : Int) -
        (ones ((rotL s2 (dStar N r)).take y) : Int))) =
        sumNat_s21f ((List.range N).map fun t => Int.natAbs (f t - m0)) := by
      have hcongr : ((List.range N).map fun y => Int.natAbs ((ones ((rotL s1 W).take y) : Int) -
          (ones ((rotL s2 (dStar N r)).take y) : Int))) =
          ((List.range N).map fun y => Int.natAbs (f ((s1 + y) % N) - m0)) := by
        apply List.map_congr_left
        intro y hy
        rw [hshift y (Nat.le_of_lt (List.mem_range.mp hy))]
      rw [hcongr]
      have hcyc_sum : ∀ (h : Nat → Nat),
          sumNat_s21f ((List.range N).map fun y => h ((s1 + y) % N)) = sumNat_s21f ((List.range N).map h) := by
        intro h
        have hlen1 : ((List.range N).drop s1).length = N - s1 := by rw [List.length_drop, List.length_range]
        have hlen2 : ((List.range N).take s1).length = s1 := by rw [List.length_take, List.length_range]; omega
        have hrot_rng : (List.range N).map (fun y => (s1 + y) % N) = (List.range N).drop s1 ++ (List.range N).take s1 := by
          apply List.ext_getElem
          · simp only [List.length_map, List.length_append, hlen1, hlen2, List.length_range]; omega
          · intro j hj1 _
            simp only [List.length_map, List.length_range] at hj1
            rw [List.getElem_map, List.getElem_range]
            by_cases hj_s : j < N - s1
            · rw [List.getElem_append_left (by rw [hlen1]; exact hj_s), List.getElem_drop, List.getElem_range]
              exact Nat.mod_eq_of_lt (by omega)
            · have hj_ge : N - s1 ≤ j := by omega
              have hsub : j - ((List.range N).drop s1).length = j - (N - s1) := by rw [hlen1]
              rw [List.getElem_append_right (by rw [hlen1]; exact hj_ge), List.getElem_take, List.getElem_range, hsub]
              have heq : s1 + j = (j - (N - s1)) + 1 * N := by omega
              rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have h1 : ((List.range N).map fun y => h ((s1 + y) % N)) =
            ((List.range N).map (fun y => (s1 + y) % N)).map h := by rw [List.map_map]; rfl
        rw [h1, hrot_rng, List.map_append, sumNat_append_s21f, Nat.add_comm, ← sumNat_append_s21f,
            ← List.map_append, List.take_append_drop]
      exact hcyc_sum (fun t => Int.natAbs (f t - m0))
    rw [← hl1, hsum_perm]
    have hsub_sum_gen : ∀ (phi : Nat → Nat),
        sumNat_s21f ((ps.map (· + 1)).map phi) ≤ sumNat_s21f ((List.range N).map phi) := by
      intro phi
      have hgen : ∀ (xs ys : List Nat), xs.Nodup → (∀ x ∈ xs, x ∈ ys) →
          sumNat_s21f (xs.map phi) ≤ sumNat_s21f (ys.map phi) := by
        intro xs
        induction xs with
        | nil => intro ys _ _; simp [sumNat_s21f]
        | cons x xs ihx =>
          intro ys hnd_x hsub_x
          rw [List.nodup_cons] at hnd_x
          have hx_y := hsub_x x (List.mem_cons_self _ _)
          have hrest : ∀ z ∈ xs, z ∈ ys.erase x := fun z hz =>
            (List.mem_erase_of_ne (fun heq => hnd_x.1 (by rw [← heq]; exact hz))).mpr
              (hsub_x z (List.mem_cons_of_mem _ hz))
          have hih := ihx (ys.erase x) hnd_x.2 hrest
          have hsum_er : sumNat_s21f ((ys.erase x).map phi) + phi x = sumNat_s21f (ys.map phi) := by
            clear hih ihx hrest hsub_x hnd_x
            induction ys with
            | nil => simp at hx_y
            | cons y ys ihy =>
              rcases List.mem_cons.mp hx_y with rfl | hys
              · simp [List.erase_cons_head, sumNat_cons_s21f]; omega
              · by_cases hyx : y = x
                · subst hyx; simp [List.erase_cons_head, sumNat_cons_s21f]; omega
                · have hne : (y == x) = false := beq_false_of_ne hyx
                  have her : (y :: ys).erase x = y :: ys.erase x := List.erase_cons_tail (by rw [hne]; decide)
                  rw [her, List.map_cons, sumNat_cons_s21f]
                  simp only [List.map_cons, sumNat_cons_s21f]
                  have := ihy hys
                  omega
          simp only [List.map_cons, sumNat_cons_s21f]
          omega
      exact hgen (ps.map (· + 1)) (List.range N) hps1_nodup (fun q hq => by
        rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
        obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hp
        rw [← hj_eq]
        exact hps_sub_range j (by rw [← hps_len]; exact hj))
    have hind_at_ps : ∀ j (hj : j < m),
        ind (ps[j]'(by rw [hps_len]; exact hj) + 1) =
          if e[j]'(by rw [he]; exact hj) then 1 else 0 := by
      intro j hj
      let t := ps[j]'(by rw [hps_len]; exact hj) + 1
      dsimp [ind]
      by_cases hej : e[j]'(by rw [he]; exact hj) = true
      · have hex : ∃ j', ∃ (_hj1 : j' < ps.length) (_hj2 : j' < e.length), e[j'] = true ∧ ps[j'] + 1 = t :=
          ⟨j, by rw [hps_len]; exact hj, by rw [he]; exact hj, hej, rfl⟩
        rw [if_pos hex, hej]; rfl
      · have hno : ¬ ∃ j', ∃ (_hj1 : j' < ps.length) (_hj2 : j' < e.length), e[j'] = true ∧ ps[j'] + 1 = t := by
          rintro ⟨j', hj1', _, hej', hjp'⟩
          have hjm' : j' < m := by rw [← hps_len]; exact hj1'
          rcases Nat.lt_trichotomy j' j with hlt | heq | hgt
          · have hg := hA.2.2.2.2.1 j' j hjm' hj hlt
            have hcongr1 : ps[j']'hj1' = (tenPositions N r)[j']'(by rw [tenPositions_length_s21f]; exact hjm') := rfl
            have hcongr2 : ps[j]'(by rw [hps_len]; exact hj) = (tenPositions N r)[j]'(by rw [tenPositions_length_s21f]; exact hj) := rfl
            dsimp [t] at hjp'; omega
          · subst heq; exact absurd hej' hej
          · have hg := hA.2.2.2.2.1 j j' hj hjm' hgt
            have hcongr1 : ps[j']'hj1' = (tenPositions N r)[j']'(by rw [tenPositions_length_s21f]; exact hjm') := rfl
            have hcongr2 : ps[j]'(by rw [hps_len]; exact hj) = (tenPositions N r)[j]'(by rw [tenPositions_length_s21f]; exact hj) := rfl
            dsimp [t] at hjp'; omega
        rw [if_neg hno]
        have hkf : e[j]'(by rw [he]; exact hj) = false := by cases h : e[j]'(by rw [he]; exact hj) <;> simp_all
        rw [hkf]; rfl
    have hsum_ps_ind : sumNat_s21f ((ps.map (· + 1)).map ind) = ones e := by
      have hgen : ∀ k, k ≤ m →
          sumNat_s21f (((List.range k).map fun j => ps[j]! + 1).map ind) =
            ones (e.take k) := by
        intro k hk
        induction k with
        | zero => simp [ones, sumNat_s21f]
        | succ k ihk =>
          simp only [List.range_succ, List.map_append, List.map_singleton,
            sumNat_append_s21f, sumNat_singleton_s21f]
          rw [ihk (by omega), ones_take_succ_s21f e k (by rw [he]; exact hk),
              getElem!_pos ps k (by rw [hps_len]; exact hk), hind_at_ps k hk]
      have hfull := hgen m (Nat.le_refl m)
      rw [List.take_of_length_le (by rw [he]; exact Nat.le_refl _)] at hfull
      have hmap_ps : (List.range m).map (fun j => ps[j]! + 1) = ps.map (· + 1) := by
        apply List.ext_getElem (by simp [hps_len])
        intro j hj1 _; simp only [List.length_map, List.length_range] at hj1
        simp only [List.getElem_map, List.getElem_range]
        rw [getElem!_pos ps j (by rw [hps_len]; exact hj1)]
      rwa [← hmap_ps]
    have hsum_ps_zero : sumNat_s21f ((ps.map (· + 1)).map fun t => 1 - ind t) = m - ones e := by
      have hgen : ∀ k, k ≤ m →
          sumNat_s21f (((List.range k).map fun j => ps[j]! + 1).map fun t => 1 - ind t) +
            sumNat_s21f (((List.range k).map fun j => ps[j]! + 1).map ind) = k := by
        intro k hk
        induction k with
        | zero => simp [sumNat_s21f]
        | succ k ihk =>
          simp only [List.range_succ, List.map_append, List.map_singleton,
            sumNat_append_s21f, sumNat_singleton_s21f]
          have h1 := ihk (by omega)
          have h2 := hind_at_ps k hk
          rw [getElem!_pos ps k (by rw [hps_len]; exact hk)]
          have hle1 : ind (ps[k]'(by rw [hps_len]; exact hk) + 1) ≤ 1 := by rw [h2]; split <;> omega
          omega
      have hfull := hgen m (Nat.le_refl m)
      have hmap_ps : (List.range m).map (fun j => ps[j]! + 1) = ps.map (· + 1) := by
        apply List.ext_getElem (by simp [hps_len])
        intro j hj1 _; simp only [List.length_map, List.length_range] at hj1
        simp only [List.getElem_map, List.getElem_range]
        rw [getElem!_pos ps j (by rw [hps_len]; exact hj1)]
      rw [hmap_ps, hsum_ps_ind] at hfull
      omega
    have hmap_le : ∀ (xs : List Nat) (a b : Nat → Nat),
        (∀ x ∈ xs, a x ≤ b x) → sumNat_s21f (xs.map a) ≤ sumNat_s21f (xs.map b) := by
      intro xs a b h
      induction xs with
      | nil => simp [sumNat_s21f]
      | cons x xs ih =>
        simp only [List.map_cons, sumNat_cons_s21f]
        exact Nat.add_le_add (h x (List.mem_cons_self _ _)) (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)))
    rcases hm_bound with hm1 | hm0 | hm_neg
    · have hle_each : ∀ t (ht : t < N), ind t ≤ Int.natAbs (f t - m0) := by
        intro t ht
        have hg := dStar_rotL_eq_indicator_s21f N r s t hr hrN hs ht
        have hind := hind_eq_f t ht
        have hgb : g t = 0 ∨ g t = 1 := by
          by_cases hNle : N ≤ (N - (t * r) % N) % N + (N - (s * r) % N) % N
          · right; exact hg.1.mpr hNle
          · left; exact hg.2.mpr (Nat.lt_of_not_le hNle)
        have hib : ind t = 0 ∨ ind t = 1 := by dsimp [ind]; split <;> omega
        rw [hm1, hind]
        rcases hgb with h | h <;> rcases hib with hi | hi <;> omega
      have h1 := hsub_sum_gen ind
      have h2 := hmap_le (List.range N) ind (fun t => Int.natAbs (f t - m0)) (fun t ht => hle_each t (List.mem_range.mp ht))
      omega
    · rw [hm0]
      simp only [Int.sub_zero]
      let a_fn : Nat → Nat := fun u => (N - (u * r) % N) % N
      by_cases hkm : m < a_fn s
      · have hle_each : ∀ p ∈ ps.map (· + 1), 1 - ind p ≤ Int.natAbs (f p) := by
          intro t ht_mem
          rcases List.mem_map.mp ht_mem with ⟨p, hp_mem, rfl⟩
          obtain ⟨j, hj_len, hj_eq⟩ := List.mem_iff_getElem.mp hp_mem
          have hj : j < m := by rw [← hps_len]; exact hj_len
          have ht : ps[j]'(by rw [hps_len]; exact hj) + 1 < N := (hA.2.2.2.1 j hj).1
          have ha_j := ha_spec.2 j hj
          have hmod_lt : ((j + σ) * α) % m < m := Nat.mod_lt _ hm_pos
          have ha_ge : N - m ≤ a_fn (ps[j]'(by rw [hps_len]; exact hj) + 1) := by
            dsimp only at ha_j; dsimp [a_fn, ps]; rw [ha_j]; omega
          have hsum_N : N ≤ a_fn (ps[j]'(by rw [hps_len]; exact hj) + 1) + a_fn s := by omega
          have hg1 : g (ps[j]'(by rw [hps_len]; exact hj) + 1) = 1 :=
            (dStar_rotL_eq_indicator_s21f N r s _ hr hrN hs ht).1.mpr hsum_N
          have hind := hind_eq_f _ ht
          have hib : ind (ps[j]'(by rw [hps_len]; exact hj) + 1) = 0 ∨ ind (ps[j]'(by rw [hps_len]; exact hj) + 1) = 1 := by
            dsimp [ind]; split <;> omega
          rw [← hj_eq]
          rw [hind, hg1]
          rcases hib with hi | hi <;> omega
        have h1 := hsub_sum_gen (fun t => Int.natAbs (f t))
        have h2 := hmap_le (ps.map (· + 1)) (fun t => 1 - ind t) (fun t => Int.natAbs (f t)) hle_each
        rw [hsum_ps_zero] at h2
        omega
      · let k := a_fn s
        have hk : k ≤ m := by omega
        have hps_len' : (tenPositions N r).length = m := tenPositions_length_s21f N r
        have hsum_ham : sumNat_s21f ((ps.map (· + 1)).map fun t => Int.natAbs (f t)) =
            hammingDist e (rotWord m α σ k) := by
          have hgen : ∀ n, n ≤ m →
              sumNat_s21f (((List.range n).map fun j => ps[j]! + 1).map fun t => Int.natAbs (f t)) =
                hammingDist (e.take n) ((rotWord m α σ k).take n) := by
            intro n hn
            induction n with
            | zero => simp [hammingDist, sumNat_s21f]
            | succ n ihn =>
              simp only [List.range_succ, List.map_append, List.map_singleton,
                sumNat_append_s21f, sumNat_singleton_s21f]
              rw [ihn (by omega), getElem!_pos ps n (by rw [hps_len]; exact hn)]
              have htake_e : e.take (n + 1) = e.take n ++ [e[n]'(by rw [he]; exact hn)] := by
                rw [List.take_add_one, getElem?_pos e n (by rw [he]; exact hn)]; rfl
              have htake_r : (rotWord m α σ k).take (n + 1) =
                  (rotWord m α σ k).take n ++ [(rotWord m α σ k)[n]'(by rw [rotWord_length]; exact hn)] := by
                rw [List.take_add_one, getElem?_pos (rotWord m α σ k) n (by rw [rotWord_length]; exact hn)]; rfl
              have hlen_t : (e.take n).length = ((rotWord m α σ k).take n).length := by
                rw [List.length_take, List.length_take, he, rotWord_length]
              rw [htake_e, htake_r, hammingDist_append_s21f _ _ _ _ hlen_t]
              congr 1
              let tn := ps[n]'(by rw [hps_len]; exact hn) + 1
              have htn : tn < N := (hA.2.2.2.1 n hn).1
              have hind := hind_eq_f tn htn
              have hind_v := hind_at_ps n hn
              have ha_n := ha_spec.2 n hn
              have hg_iff := dStar_rotL_eq_indicator_s21f N r s tn hr hrN hs htn
              have hmod_lt : ((n + σ) * α) % m < m := Nat.mod_lt _ hm_pos
              have hrw_bit : (rotWord m α σ k)[n]'(by rw [rotWord_length]; exact hn) =
                  decide (m - k ≤ ((n + σ) * α) % m) := by
                simp only [rotWord, List.getElem_map, List.getElem_range]
              have hg_val : g tn = if m - k ≤ ((n + σ) * α) % m then 1 else 0 := by
                by_cases hcond : m - k ≤ ((n + σ) * α) % m
                · have hNle : N ≤ a_fn tn + k := by
                    dsimp only at ha_n
                    have ha_n' : (N - ((tenPositions N r)[n]'(by rw [hps_len']; exact hn) + 1) * r % N) % N =
                        N - m + ((n + σ) * α) % m := ha_n
                    dsimp [a_fn, tn, ps]; rw [ha_n']; omega
                  rw [if_pos hcond]; exact hg_iff.1.mpr hNle
                · have hNlt : a_fn tn + k < N := by
                    dsimp only at ha_n
                    have ha_n' : a_fn tn = N - m + ((n + σ) * α) % m := ha_n
                    have hm_le : m ≤ N := Nat.le_trans (Nat.min_le_left _ _) (Nat.le_of_lt hrN)
                    have hlt_mk : ((n + σ) * α) % m < m - k := Nat.lt_of_not_le hcond
                    rw [ha_n']; omega
                  rw [if_neg hcond]; exact hg_iff.2.mpr hNlt
              dsimp [tn] at hind hg_val
              rw [hind, hg_val, hind_v]
              simp only [hammingDist, hrw_bit, Nat.add_zero]
              cases e[n]'(by rw [he]; exact hn) <;> by_cases hcond : m - k ≤ ((n + σ) * α) % m <;> simp [hcond]
          have hfull := hgen m (Nat.le_refl m)
          rw [List.take_of_length_le (by rw [he]; exact Nat.le_refl _),
              List.take_of_length_le (by rw [rotWord_length]; exact Nat.le_refl _)] at hfull
          have hmap_ps : (List.range m).map (fun j => ps[j]! + 1) = ps.map (· + 1) := by
            apply List.ext_getElem (by simp [hps_len])
            intro j hj1 _; simp only [List.length_map, List.length_range] at hj1
            simp only [List.getElem_map, List.getElem_range]
            rw [getElem!_pos ps j (by rw [hps_len]; exact hj1)]
          rwa [← hmap_ps]
        have h1 := hsub_sum_gen (fun t => Int.natAbs (f t))
        rw [hsum_ham] at h1
        cases K with
        | zero => exact Nat.zero_le _
        | succ k' =>
          have hm7 : 7 ≤ m := by
            rcases hP7 with ⟨starts, hlen, hbd, _, _⟩
            have := hbd 0 (Nat.succ_pos k')
            omega
          have hno : ∀ j (hj : j < k' + 1) (st : Nat),
              ((rotWord m α σ k).drop st).take 7 ≠ P7Block := by
            intro j _ st heq
            by_cases hst7 : st + 7 ≤ m
            · have hwin_eq : ((rotWord m α σ k).drop st).take 7 = cyclicWindow (rotWord m α σ k) 7 st := by
                unfold cyclicWindow rotL
                have hne : (rotWord m α σ k).length ≠ 0 := by rw [rotWord_length]; omega
                rw [if_neg hne, rotWord_length, Nat.mod_eq_of_lt (by omega : st < m),
                    List.take_append_of_le_length (by rw [List.length_drop, rotWord_length]; omega)]
              rw [hwin_eq] at heq
              exact P7_not_in_rotation_word m α σ k st hm7 hgcd_m hk heq
            · have hlen_lt : (((rotWord m α σ k).drop st).take 7).length < 7 := by
                rw [List.length_take, List.length_drop, rotWord_length]; omega
              have hlen_p7 : P7Block.length = 7 := rfl
              rw [heq, hlen_p7] at hlen_lt
              omega
          have hham_ge := (hasDisjointP7_bounds_s21f e (rotWord m α σ k) (k' + 1)
            (he.trans (rotWord_length m α σ k).symm) hP7 hno).2.2
          omega
    · have hle_each : ∀ t (ht : t < N), 1 - ind t ≤ Int.natAbs (f t - m0) := by
        intro t ht
        have hg := dStar_rotL_eq_indicator_s21f N r s t hr hrN hs ht
        have hind := hind_eq_f t ht
        have hgb : g t = 0 ∨ g t = 1 := by
          by_cases hNle : N ≤ (N - (t * r) % N) % N + (N - (s * r) % N) % N
          · right; exact hg.1.mpr hNle
          · left; exact hg.2.mpr (Nat.lt_of_not_le hNle)
        have hib : ind t = 0 ∨ ind t = 1 := by dsimp [ind]; split <;> omega
        rw [hm_neg, hind]
        rcases hgb with h | h <;> rcases hib with hi | hi <;> omega
      have h1 := hsub_sum_gen (fun t => 1 - ind t)
      have h2 := hmap_le (List.range N) (fun t => 1 - ind t) (fun t => Int.natAbs (f t - m0))
        (fun t ht => hle_each t (List.mem_range.mp ht))
      rw [hsum_ps_zero] at h1
      omega
  have hK_le_Nr : K ≤ N * r := by
    have h1 : K ≤ m := by omega
    have h2 : m ≤ r := Nat.min_le_left _ _
    have h3 : r ≤ N * r := Nat.le_mul_of_pos_left r hN
    omega
  exact deltaCyc_ge_of_all_s21f N r K W hK_le_Nr h_lb_all

/-! ## Section 2: Family A Exclusions, `Y_{16}` Positive Entropy, & Anchors (`S21-FamilyA-Exclusions`) -/

private def fastPowFuel (fuel a n : Nat) : Nat :=
  match fuel with
  | 0 => 1
  | f + 1 =>
    if n = 0 then 1
    else
      let half := fastPowFuel f a (n / 2)
      if n % 2 = 0 then half * half else a * half * half

private def fastPow (a n : Nat) : Nat := fastPowFuel 20 a n

private theorem fastPowFuel_eq_s21f (fuel a n : Nat) (h : n < 2 ^ fuel) :
    fastPowFuel fuel a n = a ^ n := by
  induction fuel generalizing n with
  | zero =>
    have hn : n = 0 := by simp at h; omega
    subst hn; rfl
  | succ f ih =>
    simp only [fastPowFuel]
    split
    · next h0 => subst h0; rfl
    · next h0 =>
      have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [Nat.pow_succ, Nat.mul_comm]
      have hn2 : n / 2 < 2 ^ f := by rw [hpow] at h; omega
      rw [ih (n / 2) hn2]
      split
      · next hev =>
        have hn : n = n / 2 + n / 2 := by omega
        conv => rhs; rw [hn, Nat.pow_add]
      · next hod =>
        have hn : n = n / 2 + n / 2 + 1 := by omega
        conv => rhs; rw [hn, Nat.pow_add, Nat.pow_add, Nat.pow_one]
        ac_rfl

private theorem fastPow_eq_s21f (a n : Nat) (hn : n < 1048576) : fastPow a n = a ^ n :=
  fastPowFuel_eq_s21f 20 a n (by simpa [show (2 ^ 20 : Nat) = 1048576 by decide] using hn)

private theorem nat_pow_lt_pow_left_s21f {a b n : Nat} (hab : a < b) (hn : 0 < n) :
    a ^ n < b ^ n := by
  cases n with
  | zero => omega
  | succ k =>
    clear hn
    induction k with
    | zero => simpa using hab
    | succ k ih =>
      rw [Nat.pow_succ a (k + 1), Nat.pow_succ b (k + 1)]
      by_cases ha0 : a = 0
      · subst ha0
        have hb0 : 0 < b := by omega
        rw [Nat.mul_zero]
        exact Nat.mul_pos (Nat.pow_pos hb0) hb0
      · have hap : 0 < a := Nat.pos_of_ne_zero ha0
        exact Nat.lt_of_lt_of_le
          (Nat.mul_lt_mul_of_pos_right ih hap)
          (Nat.mul_le_mul_left (b ^ (k + 1)) (Nat.le_of_lt hab))

private theorem nat_pow_lt_pow_right_s21f {a m n : Nat} (ha : 1 < a) (hmn : m < n) :
    a ^ m < a ^ n := by
  have hlt1 : a ^ m < a ^ (m + 1) := by
    rw [Nat.pow_succ]
    have h1 : a ^ m * 1 < a ^ m * a := Nat.mul_lt_mul_of_pos_left ha (Nat.pow_pos (by omega))
    rwa [Nat.mul_one] at h1
  exact Nat.lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by omega) hmn)

private theorem nat_le_of_mul_le_mul_right_s21f {a b c : Nat} (h : a * c ≤ b * c) (hc : 0 < c) :
    a ≤ b := by
  rw [Nat.mul_comm a c, Nat.mul_comm b c] at h
  exact Nat.le_of_mul_le_mul_left h hc

private theorem nat_mul_lt_mul_s21f {a b c d : Nat} (h1 : a < b) (h2 : c < d) :
    a * c < b * d :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.le_of_lt h2)) (Nat.mul_lt_mul_of_pos_right h1 (by omega))

private theorem nat_even_or_odd_s21f (n : Nat) : (∃ k, n = 2 * k) ∨ (∃ k, n = 2 * k + 1) := by
  by_cases h : n % 2 = 0
  · exact Or.inl ⟨n / 2, by omega⟩
  · exact Or.inr ⟨n / 2, by omega⟩

private theorem F_tier1_pw_range_s21f (r : Nat) : 1 ≤ F_tier1_pw r + 1 ∧ F_tier1_pw r ≤ 9447915811 := by
  unfold F_tier1_pw
  split
  · omega
  · split
    · omega
    · split
      · omega
      · split
        · omega
        · split
          · omega
          · split
            · omega
            · split <;> omega

private theorem pow2_lt_iff_exp_lt_s21f {a b : Nat} : 2 ^ a < 2 ^ b ↔ a < b := by
  constructor
  · intro h
    apply Classical.byContradiction; intro hle
    have hge : b ≤ a := by omega
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge
    omega
  · intro h; exact nat_pow_lt_pow_right_s21f (by decide : 1 < 2) h

private theorem pow_add3_eq_s21f (a b c d n : Nat) (h : n = b + c + d) :
    a ^ n = a ^ b * a ^ c * a ^ d := by
  subst h; rw [Nat.pow_add, Nat.pow_add]

private theorem pow_add2_eq_s21f (a b c n : Nat) (h : n = b + c) :
    a ^ n = a ^ b * a ^ c := by
  subst h; rw [Nat.pow_add]

private theorem growth_lower_1054_665_s21f (N r : Nat) (hr : 1 ≤ r) (h3lt2 : 3 ^ r < 2 ^ N) :
    1054 * r < 665 * N := by
  have hbase : 2 ^ 1054 < 3 ^ 665 := by
    rw [← fastPow_eq_s21f 2 1054 (by decide), ← fastPow_eq_s21f 3 665 (by decide)]
    decide
  have hpow1 : (2 ^ 1054) ^ r < (3 ^ 665) ^ r := nat_pow_lt_pow_left_s21f hbase (by omega)
  have h250 := nat_pow_lt_pow_left_s21f h3lt2 (by decide : 0 < 250)
  have h165 := nat_pow_lt_pow_left_s21f h3lt2 (by decide : 0 < 165)
  have hpow2 : (3 ^ r) ^ 250 * (3 ^ r) ^ 250 * (3 ^ r) ^ 165 <
      (2 ^ N) ^ 250 * (2 ^ N) ^ 250 * (2 ^ N) ^ 165 :=
    nat_mul_lt_mul_s21f (nat_mul_lt_mul_s21f h250 h250) h165
  have heq3 : (3 ^ r) ^ 250 * (3 ^ r) ^ 250 * (3 ^ r) ^ 165 = 3 ^ (665 * r) := by
    rw [← Nat.pow_mul 3 r 250, ← Nat.pow_mul 3 r 165, ← Nat.pow_add, ← Nat.pow_add]
    congr 1; omega
  have heq2 : (2 ^ N) ^ 250 * (2 ^ N) ^ 250 * (2 ^ N) ^ 165 = 2 ^ (665 * N) := by
    rw [← Nat.pow_mul 2 N 250, ← Nat.pow_mul 2 N 165, ← Nat.pow_add, ← Nat.pow_add]
    congr 1; omega
  have hchain : 2 ^ (1054 * r) < 2 ^ (665 * N) := by
    calc 2 ^ (1054 * r) = (2 ^ 1054) ^ r := Nat.pow_mul 2 1054 r
      _ < (3 ^ 665) ^ r := hpow1
      _ = 3 ^ (665 * r) := (Nat.pow_mul 3 665 r).symm
      _ = (3 ^ r) ^ 250 * (3 ^ r) ^ 250 * (3 ^ r) ^ 165 := heq3.symm
      _ < (2 ^ N) ^ 250 * (2 ^ N) ^ 250 * (2 ^ N) ^ 165 := hpow2
      _ = 2 ^ (665 * N) := heq2
  exact pow2_lt_iff_exp_lt_s21f.mp hchain

private theorem critical_band_upper_485_306_s21f (N r : Nat) (hN : 1 ≤ N)
    (hlt : 2 ^ N < 2 * 3 ^ r) :
    306 * N < 485 * r + 306 ∧ 485 * (N - r) < 179 * N + 306 := by
  have hbase : 3 ^ 306 < 2 ^ 485 := by
    rw [← fastPow_eq_s21f 3 306 (by decide), ← fastPow_eq_s21f 2 485 (by decide)]
    decide
  have h2N : 2 ^ (N - 1) < 3 ^ r := by
    have hpow : 2 ^ N = 2 * 2 ^ (N - 1) := by
      have : N = (N - 1) + 1 := by omega
      conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
    omega
  have h200 := nat_pow_lt_pow_left_s21f h2N (by decide : 0 < 200)
  have h106 := nat_pow_lt_pow_left_s21f h2N (by decide : 0 < 106)
  have hpow1 : (2 ^ (N - 1)) ^ 200 * (2 ^ (N - 1)) ^ 106 < (3 ^ r) ^ 200 * (3 ^ r) ^ 106 :=
    nat_mul_lt_mul_s21f h200 h106
  have hpow2 : (3 ^ 306) ^ r < (2 ^ 485) ^ r :=
    nat_pow_lt_pow_left_s21f hbase (by
      cases r with
      | zero =>
        simp at hlt
        have h2N : 2 ≤ 2 ^ N := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hN
        omega
      | succ _ => exact Nat.succ_pos _)
  have heq2 : (2 ^ (N - 1)) ^ 200 * (2 ^ (N - 1)) ^ 106 = 2 ^ ((N - 1) * 306) := by
    rw [← Nat.pow_mul 2 (N - 1) 200, ← Nat.pow_mul 2 (N - 1) 106, ← Nat.pow_add]
    congr 1; omega
  have heq3 : (3 ^ r) ^ 200 * (3 ^ r) ^ 106 = 3 ^ (306 * r) := by
    rw [← Nat.pow_mul 3 r 200, ← Nat.pow_mul 3 r 106, ← Nat.pow_add]
    congr 1; omega
  have hchain : 2 ^ ((N - 1) * 306) < 2 ^ (485 * r) := by
    calc 2 ^ ((N - 1) * 306) = (2 ^ (N - 1)) ^ 200 * (2 ^ (N - 1)) ^ 106 := heq2.symm
      _ < (3 ^ r) ^ 200 * (3 ^ r) ^ 106 := hpow1
      _ = 3 ^ (306 * r) := heq3
      _ = (3 ^ 306) ^ r := Nat.pow_mul 3 306 r
      _ < (2 ^ 485) ^ r := hpow2
      _ = 2 ^ (485 * r) := (Nat.pow_mul 2 485 r).symm
  have hexp := pow2_lt_iff_exp_lt_s21f.mp hchain
  have h1 : 306 * N < 485 * r + 306 := by omega
  have h2 : 485 * (N - r) < 179 * N + 306 := by omega
  exact ⟨h1, h2⟩

private theorem m_ge_half_r_s21f (N r : Nat) (hr : 1 ≤ r) (h3lt2 : 3 ^ r < 2 ^ N) :
    r / 2 ≤ Nat.min r (N - r) := by
  have hg := growth_lower_1054_665_s21f N r hr h3lt2
  exact Nat.le_min.mpr ⟨by omega, by omega⟩

private theorem three_pow_deficit_famA_le_9_s21f (N r : Nat) (e : List Bool)
    (hr : 1 ≤ r) (hrN : r < N) :
    3 ^ (deficitMinus (phiFamilyA N r e)) ≤ 9 := by
  have hd := (deficitMinus_familyA_le_two N r e hr hrN).2
  have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hd
  omega

private theorem ceil_mul_m_le_s21f {L m N B : Nat} (hN : 1 ≤ N) (hm : L * m ≤ B * N) :
    (L * m + N - 1) / N ≤ B := by
  apply Nat.lt_succ_iff.mp
  rw [Nat.div_lt_iff_lt_mul hN]
  rw [Nat.succ_mul]
  omega

private theorem largeN_famA_P7_L_bounds_s21f (N r L : Nat) (hr : 243 ≤ r) (hrN : r < N)
    (h3lt2 : 3 ^ r < 2 ^ N) (hL_eq : L = bitLen (9 * r)) :
    1 ≤ L ∧ L ≤ N ∧ 9 * r < 2 ^ L ∧
    (L + 3) * (7 + Nat.min (Nat.min r (N - r)) ((L * Nat.min r (N - r) + N - 1) / N + 1)) < N := by
  have hgr := growth_lower_1054_665_s21f N r (by omega) h3lt2
  have hN386 : 386 ≤ N := by omega
  have h9r_pos : 1 ≤ 9 * r := by omega
  have hbs := (bitLen_spec (9 * r)).2 h9r_pos
  have hL_ge12 : 12 ≤ L := by
    apply Classical.byContradiction; intro hlt
    have hL11 : L ≤ 11 := by omega
    have hpow : 2 ^ L ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) hL11
    have h1 : 9 * r < 2 ^ L := by rw [hL_eq]; exact hbs.2
    have : 9 * r < 2 ^ 11 := Nat.lt_of_lt_of_le h1 hpow
    omega
  have hquad_lt : (L + 3) * (9 + L / 2) < N := by
    by_cases hL14 : L ≤ 14
    · have : (L + 3) * (9 + L / 2) ≤ 17 * 16 := by
        have h1 : L + 3 ≤ 17 := by omega
        have h2 : 9 + L / 2 ≤ 16 := by omega
        exact Nat.mul_le_mul h1 h2
      omega
    · have hL15 : 15 ≤ L := by omega
      have hpoly_pow : ∀ k, 15 ≤ k → 9 * ((k + 3) * (9 + k / 2)) < 2 ^ (k - 1) := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ih =>
          by_cases hk15 : k = 14
          · subst hk15; decide
          · have hk_ge : 15 ≤ k := by omega
            have ihk := ih hk_ge
            have hpow_succ : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
              have : k + 1 - 1 = (k - 1) + 1 := by omega
              rw [this, Nat.pow_succ, Nat.mul_comm]
            have hstep : 9 * ((k + 1 + 3) * (9 + (k + 1) / 2)) ≤ 2 * (9 * ((k + 3) * (9 + k / 2))) := by
              have hdiv : (k + 1) / 2 ≤ k / 2 + 1 := by omega
              have h1 : (k + 1 + 3) * (9 + (k + 1) / 2) ≤ (k + 4) * (9 + k / 2 + 1) :=
                Nat.mul_le_mul (by omega) (by omega)
              have hexp1 : (k + 4) * (9 + k / 2 + 1) = (k + 3) * (9 + k / 2) + (9 + k / 2) + (k + 4) := by
                simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
              have hle_prod : 9 + k / 2 + (k + 4) ≤ (k + 3) * (9 + k / 2) := by
                have hk3 : 18 ≤ k + 3 := by omega
                have hk2 : 16 ≤ 9 + k / 2 := by omega
                have : 18 * (9 + k / 2) ≤ (k + 3) * (9 + k / 2) := Nat.mul_le_mul_right _ hk3
                omega
              have h2 : (k + 1 + 3) * (9 + (k + 1) / 2) ≤ 2 * ((k + 3) * (9 + k / 2)) := by omega
              have h3 := Nat.mul_le_mul_left 9 h2
              rw [Nat.mul_left_comm 9 2] at h3
              exact h3
            rw [hpow_succ]; omega
      have h1 := hpoly_pow L hL15
      have h2 : 2 ^ (L - 1) ≤ 9 * r := by rw [hL_eq]; exact hbs.1
      omega
  have hL_le_N : L ≤ N := by
    have h1 : L ≤ L + 3 := by omega
    have h2 : L + 3 ≤ (L + 3) * (9 + L / 2) := Nat.le_mul_of_pos_right _ (by omega)
    exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_of_lt hquad_lt))
  let m := Nat.min r (N - r)
  have hm_half : 2 * m ≤ N := by
    have h1 : m ≤ r := Nat.min_le_left r (N - r)
    have h2 : m ≤ N - r := Nat.min_le_right r (N - r)
    omega
  have hell_le : Nat.min m ((L * m + N - 1) / N + 1) ≤ L / 2 + 2 := by
    apply Nat.le_trans (Nat.min_le_right _ _)
    have hdiv : (L * m + N - 1) / N ≤ L / 2 + 1 := by
      apply ceil_mul_m_le_s21f (by omega)
      have hmul : L * (2 * m) ≤ L * N := Nat.mul_le_mul_left L hm_half
      have hLN_mul : L * N ≤ (2 * (L / 2) + 2) * N := Nat.mul_le_mul_right N (by omega)
      have h1 : 2 * (L * m) = L * (2 * m) := by ac_rfl
      have h2 : 2 * ((L / 2 + 1) * N) = (2 * (L / 2) + 2) * N := by
        rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
      have h_two : 2 * (L * m) ≤ 2 * ((L / 2 + 1) * N) := by omega
      exact Nat.le_of_mul_le_mul_left h_two (by decide)
    omega
  have hprod : (L + 3) * (7 + Nat.min m ((L * m + N - 1) / N + 1)) ≤ (L + 3) * (9 + L / 2) :=
    Nat.mul_le_mul_left _ (by omega)
  refine ⟨by omega, hL_le_N, ?_, Nat.lt_of_le_of_lt hprod hquad_lt⟩
  rw [hL_eq]; exact hbs.2

private theorem tier1_pw_famA_P7_L_bounds_s21f (N r : Nat) (hr : 243 ≤ r) (hr_lt : r < 623217985)
    (hrN : r < N) (h3lt2 : 3 ^ r < 2 ^ N) :
    ∃ L : Nat, 1 ≤ L ∧ L ≤ N ∧ (F_tier1_pw r + 1) * r * 9 < 2 ^ (L + 1) ∧
      (2 * 3 ^ r ≤ 2 ^ N ∨
        (L + 3) * (7 + Nat.min (Nat.min r (N - r)) ((L * Nat.min r (N - r) + N - 1) / N + 1)) < N) := by
  have hN_pos : 1 ≤ N := by omega
  have hgr := growth_lower_1054_665_s21f N r (by omega) h3lt2
  by_cases h23 : 2 * 3 ^ r ≤ 2 ^ N
  · let L := bitLen ((F_tier1_pw r + 1) * r * 9)
    have hFrng := F_tier1_pw_range_s21f r
    have hpos : 1 ≤ (F_tier1_pw r + 1) * r * 9 :=
      Nat.mul_pos (Nat.mul_pos hFrng.1 (by omega)) (by decide)
    have hbs := (bitLen_spec _).2 hpos
    have hpow_le : 2 ^ L ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ L)
    have hL_le_N : L ≤ N := by
      have hF_bd : F_tier1_pw r ≤ 9447915811 := hFrng.2
      have hbd : (F_tier1_pw r + 1) * r * 9 < 2 ^ 38 * r := by
        have h1 : (F_tier1_pw r + 1) * 9 ≤ 9447915812 * 9 := Nat.mul_le_mul_right 9 (by omega)
        have h2 : 9447915812 * 9 < 2 ^ 38 := by decide
        have h3 : (F_tier1_pw r + 1) * r * 9 = ((F_tier1_pw r + 1) * 9) * r := by ac_rfl
        rw [h3]; exact Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_lt h1 h2) (by omega)
      have hpow_r : 2 ^ (L - 1) < 2 ^ 38 * r := Nat.lt_of_le_of_lt hbs.1 hbd
      have hN386 : 386 ≤ N := by omega
      by_cases hL70 : L ≤ 70
      · omega
      · have hL71 : 71 ≤ L := by omega
        have hpow_lin : ∀ k, 71 ≤ k → 2 ^ 38 * k < 2 ^ (k - 1) := by
          intro k hk
          induction k with
          | zero => omega
          | succ k ih =>
            by_cases hk70 : k = 70
            · subst hk70; decide
            · have ihk := ih (by omega)
              have hpow_succ : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
                have : k + 1 - 1 = (k - 1) + 1 := by omega
                rw [this, Nat.pow_succ, Nat.mul_comm]
              rw [hpow_succ, Nat.mul_add, Nat.mul_one]
              have : 2 ^ 38 ≤ 2 ^ 38 * k := Nat.le_mul_of_pos_right _ (by omega)
              omega
        have hk := hpow_lin L hL71
        have hmul_lt : 2 ^ 38 * L < 2 ^ 38 * r := Nat.lt_trans hk hpow_r
        have : L < r := Nat.lt_of_mul_lt_mul_left hmul_lt
        omega
    exact ⟨L, by
      apply Classical.byContradiction; intro h0
      have : L = 0 := by omega
      have hz := (bitLen_spec ((F_tier1_pw r + 1) * r * 9)).1.mpr this
      omega, hL_le_N, Nat.lt_of_lt_of_le hbs.2 hpow_le, Or.inl h23⟩
  · have hcb := critical_band_upper_485_306_s21f N r hN_pos (by omega)
    let m := Nat.min r (N - r)
    have hm_le : m ≤ N - r := Nat.min_le_right r (N - r)
    have hm_cb : 485 * m < 179 * N + 306 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 485 hm_le) hcb.2
    have hhelper : ∀ L Nmin B : Nat, Nmin ≤ N →
        (L * 179 * Nmin + L * 306 ≤ B * 485 * Nmin) →
        (L + 3) * (7 + B + 1) < Nmin →
        (L * m + N - 1) / N + 1 ≤ B + 1 ∧ (L + 3) * (7 + Nat.min m ((L * m + N - 1) / N + 1)) < N := by
      intro L Nmin B hNmin hmul hprod
      have h1 : 485 * (L * m) ≤ L * 179 * N + L * 306 := by
        have hle := Nat.mul_le_mul_left L (Nat.le_of_lt hm_cb)
        rw [Nat.mul_add] at hle
        have ha1 : 485 * (L * m) = L * (485 * m) := by ac_rfl
        have ha2 : L * (179 * N) = L * 179 * N := by ac_rfl
        omega
      have h2 : L * 179 * Nmin ≤ B * 485 * Nmin := Nat.le_trans (Nat.le_add_right _ _) hmul
      have h3 : L * 179 ≤ B * 485 := nat_le_of_mul_le_mul_right_s21f h2 (by omega : 0 < Nmin)
      have hdiff_mul : (B * 485 - L * 179) * Nmin ≤ (B * 485 - L * 179) * N :=
        Nat.mul_le_mul_left _ hNmin
      have hsub1 : (B * 485 - L * 179) * Nmin = B * 485 * Nmin - L * 179 * Nmin :=
        Nat.mul_sub_right_distrib _ _ _
      have hsub2 : (B * 485 - L * 179) * N = B * 485 * N - L * 179 * N :=
        Nat.mul_sub_right_distrib _ _ _
      have hle_BN : L * 179 * N ≤ B * 485 * N := Nat.mul_le_mul_right N h3
      have h4 : 485 * (L * m) ≤ 485 * (B * N) := by
        have ha3 : B * 485 * N = 485 * (B * N) := by ac_rfl
        omega
      have h5 : L * m ≤ B * N := Nat.le_of_mul_le_mul_left h4 (by decide)
      have hdiv : (L * m + N - 1) / N ≤ B := ceil_mul_m_le_s21f hN_pos h5
      have hell : Nat.min m ((L * m + N - 1) / N + 1) ≤ B + 1 :=
        Nat.le_trans (Nat.min_le_right _ _) (by omega)
      have hp_le : (L + 3) * (7 + Nat.min m ((L * m + N - 1) / N + 1)) ≤ (L + 3) * (7 + B + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      exact ⟨by omega, Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hp_le hprod) hNmin⟩
    by_cases hr1 : r ≤ 476
    · have hF : F_tier1_pw r = 978 := by
        unfold F_tier1_pw
        simp only [show ¬(r < 2) by omega, ↓reduceIte, show ¬(r < 94) by omega, show r < 971 by omega]
      have hL_bd : (F_tier1_pw r + 1) * r * 9 < 2 ^ (21 + 1) := by
        rw [hF]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 9 (Nat.mul_le_mul_left _ hr1)) (by decide)
      have hcb_ok := hhelper 21 386 8 (by omega) (by decide) (by decide)
      exact ⟨21, by decide, by omega, hL_bd, Or.inr hcb_ok.2⟩
    · by_cases hr2 : r < 971
      · have hF : F_tier1_pw r = 978 := by
          unfold F_tier1_pw
          simp only [show ¬(r < 2) by omega, ↓reduceIte, show ¬(r < 94) by omega, hr2]
        have hL_bd : (F_tier1_pw r + 1) * r * 9 < 2 ^ (23 + 1) := by
          rw [hF]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 9 (Nat.mul_le_mul_left _ (by omega : r ≤ 970))) (by decide)
        have hcb_ok := hhelper 23 757 9 (by omega) (by decide) (by decide)
        exact ⟨23, by decide, by omega, hL_bd, Or.inr hcb_ok.2⟩
      · by_cases hr3 : r < 1636
        · have hF : F_tier1_pw r = 1022 := by
            unfold F_tier1_pw
            simp only [show ¬(r < 2) by omega, ↓reduceIte, show ¬(r < 94) by omega, hr2, hr3]
          have hL_bd : (F_tier1_pw r + 1) * r * 9 < 2 ^ (23 + 1) := by
            rw [hF]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 9 (Nat.mul_le_mul_left _ (by omega : r ≤ 1635))) (by decide)
          have hcb_ok := hhelper 23 1539 9 (by omega) (by decide) (by decide)
          exact ⟨23, by decide, by omega, hL_bd, Or.inr hcb_ok.2⟩
        · by_cases hr4 : r < 47468
          · have hF : F_tier1_pw r = 59362 := by
              unfold F_tier1_pw
              simp only [show ¬(r < 2) by omega, ↓reduceIte, show ¬(r < 94) by omega, hr2, hr3, hr4]
            have hL_bd : (F_tier1_pw r + 1) * r * 9 < 2 ^ (34 + 1) := by
              rw [hF]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 9 (Nat.mul_le_mul_left _ (by omega : r ≤ 47467))) (by decide)
            have hcb_ok := hhelper 34 2593 13 (by omega) (by decide) (by decide)
            exact ⟨34, by decide, by omega, hL_bd, Or.inr hcb_ok.2⟩
          · by_cases hr5 : r < 10781274
            · have hF : F_tier1_pw r = 15502073 := by
                unfold F_tier1_pw
                simp only [show ¬(r < 2) by omega, ↓reduceIte, show ¬(r < 94) by omega, hr2, hr3, hr4, hr5]
              have hL_bd : (F_tier1_pw r + 1) * r * 9 < 2 ^ (50 + 1) := by
                rw [hF]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 9 (Nat.mul_le_mul_left _ (by omega : r ≤ 10781273))) (by decide)
              have hcb_ok := hhelper 50 75235 19 (by omega) (by decide) (by decide)
              exact ⟨50, by decide, by omega, hL_bd, Or.inr hcb_ok.2⟩
            · by_cases hr6 : r < 64497107
              · have hF : F_tier1_pw r = 81920325 := by
                  unfold F_tier1_pw
                  simp only [show ¬(r < 2) by omega, ↓reduceIte, show ¬(r < 94) by omega, hr2, hr3, hr4, hr5, hr6]
                have hL_bd : (F_tier1_pw r + 1) * r * 9 < 2 ^ (55 + 1) := by
                  rw [hF]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 9 (Nat.mul_le_mul_left _ (by omega : r ≤ 64497106))) (by decide)
                have hcb_ok := hhelper 55 17087914 21 (by omega) (by decide) (by decide)
                exact ⟨55, by decide, by omega, hL_bd, Or.inr hcb_ok.2⟩
              · have hF : F_tier1_pw r = 9447915811 := by
                  unfold F_tier1_pw
                  simp only [show ¬(r < 2) by omega, ↓reduceIte, show ¬(r < 94) by omega, hr2, hr3, hr4, hr5, hr6, hr_lt]
                have hL_bd : (F_tier1_pw r + 1) * r * 9 < 2 ^ (65 + 1) := by
                  rw [hF]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 9 (Nat.mul_le_mul_left _ (by omega : r ≤ 623217984))) (by decide)
                have hNmin6 : 102225490 ≤ N := by
                  have hr64 : 64497107 ≤ r := by omega
                  have : 1054 * 64497107 < 665 * N := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 1054 hr64) hgr
                  omega
                have hcb_ok := hhelper 65 102225490 24 hNmin6 (by decide) (by decide)
                exact ⟨65, by decide, by omega, hL_bd, Or.inr hcb_ok.2⟩

private theorem tier1_unif_famA_P7_L_bounds_s21f (N r : Nat) (hr : 758 ≤ r)
    (hrN : r < N) (h3lt2 : 3 ^ r < 2 ^ N) :
    ∃ L : Nat, 1 ≤ L ∧ L ≤ N ∧ 4723957906 * r * 9 < 2 ^ L ∧
      (2 * 3 ^ r ≤ 2 ^ N ∨
        (L + 3) * (7 + Nat.min (Nat.min r (N - r)) ((L * Nat.min r (N - r) + N - 1) / N + 1)) < N) := by
  have hN_pos : 1 ≤ N := by omega
  have hgr := growth_lower_1054_665_s21f N r (by omega) h3lt2
  by_cases h23 : 2 * 3 ^ r ≤ 2 ^ N
  · obtain ⟨hL1, hLN, h9r, hcomp⟩ := largeN_famA_P7_L_bounds_s21f N r (bitLen (9 * r)) (by omega) hrN h3lt2 rfl
    have hL2 : 1 ≤ bitLen (4723957906 * r * 9) := by
      apply Classical.byContradiction; intro h0
      have : bitLen (4723957906 * r * 9) = 0 := by omega
      have hz := (bitLen_spec (4723957906 * r * 9)).1.mpr this
      omega
    have hbs := (bitLen_spec (4723957906 * r * 9)).2 (by omega)
    exact ⟨bitLen (4723957906 * r * 9), hL2, by
      have hbd : 4723957906 * r * 9 < 2 ^ 36 * r := by
        have : 4723957906 * 9 < 2 ^ 36 := by decide
        have ha : 4723957906 * r * 9 = (4723957906 * 9) * r := by ac_rfl
        rw [ha]; exact Nat.mul_lt_mul_of_pos_right this (by omega)
      have hpow_r : 2 ^ (bitLen (4723957906 * r * 9) - 1) < 2 ^ 36 * r := Nat.lt_of_le_of_lt hbs.1 hbd
      by_cases hL70 : bitLen (4723957906 * r * 9) ≤ 70
      · omega
      · have h71 : 71 ≤ bitLen (4723957906 * r * 9) := by omega
        have hlin : ∀ k, 71 ≤ k → 2 ^ 36 * k < 2 ^ (k - 1) := by
          intro k hk
          induction k with
          | zero => omega
          | succ k ih =>
            by_cases hk70 : k = 70
            · subst hk70; decide
            · have ihk := ih (by omega)
              have hp : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
                have : k + 1 - 1 = (k - 1) + 1 := by omega
                rw [this, Nat.pow_succ, Nat.mul_comm]
              rw [hp, Nat.mul_add, Nat.mul_one]
              have : 2 ^ 36 ≤ 2 ^ 36 * k := Nat.le_mul_of_pos_right _ (by omega)
              omega
        have hk := hlin _ h71
        have hlt_r : 2 ^ 36 * bitLen (4723957906 * r * 9) < 2 ^ 36 * r := Nat.lt_trans hk hpow_r
        have := Nat.lt_of_mul_lt_mul_left hlt_r
        omega, hbs.2, Or.inl h23⟩
  · have hcb := critical_band_upper_485_306_s21f N r hN_pos (by omega)
    let m := Nat.min r (N - r)
    have hm_le : m ≤ N - r := Nat.min_le_right r (N - r)
    have hm_cb : 485 * m < 179 * N + 306 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 485 hm_le) hcb.2
    have hhelper : ∀ L Nmin B : Nat, Nmin ≤ N →
        L * 179 * Nmin + L * 306 ≤ B * 485 * Nmin →
        (L + 3) * (7 + B + 1) < Nmin →
        1 ≤ L → (L + 3) * (7 + Nat.min m ((L * m + N - 1) / N + 1)) < N := by
      intro L Nmin B hNmin hmul hprod hL1
      have h1 : 485 * (L * m) ≤ L * 179 * N + L * 306 := by
        have hlt := Nat.mul_lt_mul_of_pos_left hm_cb (by omega : 0 < L)
        rw [Nat.mul_add] at hlt
        have ha1 : 485 * (L * m) = L * (485 * m) := by ac_rfl
        have ha2 : L * (179 * N) = L * 179 * N := by ac_rfl
        omega
      have h2 : L * 179 * Nmin ≤ B * 485 * Nmin := Nat.le_trans (Nat.le_add_right _ _) hmul
      have h3 : L * 179 ≤ B * 485 := nat_le_of_mul_le_mul_right_s21f h2 (by omega : 0 < Nmin)
      have hdiff_mul : (B * 485 - L * 179) * Nmin ≤ (B * 485 - L * 179) * N :=
        Nat.mul_le_mul_left _ hNmin
      have hsub1 : (B * 485 - L * 179) * Nmin = B * 485 * Nmin - L * 179 * Nmin :=
        Nat.mul_sub_right_distrib _ _ _
      have hsub2 : (B * 485 - L * 179) * N = B * 485 * N - L * 179 * N :=
        Nat.mul_sub_right_distrib _ _ _
      have hle_BN : L * 179 * N ≤ B * 485 * N := Nat.mul_le_mul_right N h3
      have h4 : 485 * (L * m) ≤ 485 * (B * N) := by
        have ha3 : B * 485 * N = 485 * (B * N) := by ac_rfl
        omega
      have hdiv : (L * m + N - 1) / N ≤ B := ceil_mul_m_le_s21f hN_pos (Nat.le_of_mul_le_mul_left h4 (by decide))
      have hell : Nat.min m ((L * m + N - 1) / N + 1) ≤ B + 1 :=
        Nat.le_trans (Nat.min_le_right _ _) (by omega)
      have hp_le : (L + 3) * (7 + Nat.min m ((L * m + N - 1) / N + 1)) ≤ (L + 3) * (7 + B + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hp_le hprod) hNmin
    by_cases hr1 : r ≤ 827
    · have hL_bd : 4723957906 * r * 9 < 2 ^ 45 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 9 (Nat.mul_le_mul_left _ hr1)) (by decide)
      exact ⟨45, by decide, by omega, hL_bd, Or.inr (hhelper 45 1202 17 (by omega) (by decide) (by decide) (by decide))⟩
    · by_cases hr2 : r ≤ 1655
      · have hL_bd : 4723957906 * r * 9 < 2 ^ 46 :=
          Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 9 (Nat.mul_le_mul_left _ hr2)) (by decide)
        exact ⟨46, by decide, by omega, hL_bd, Or.inr (hhelper 46 1313 17 (by omega) (by decide) (by decide) (by decide))⟩
      · by_cases hr3 : r ≤ 3310
        · have hL_bd : 4723957906 * r * 9 < 2 ^ 47 :=
            Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 9 (Nat.mul_le_mul_left _ hr3)) (by decide)
          exact ⟨47, by decide, by omega, hL_bd, Or.inr (hhelper 47 2625 18 (by omega) (by decide) (by decide) (by decide))⟩
        · have hr3311 : 3311 ≤ r := by omega
          let L := bitLen (4723957906 * r * 9)
          have hbs := (bitLen_spec (4723957906 * r * 9)).2 (by omega)
          have hL48 : 48 ≤ L := by
            apply Classical.byContradiction; intro hlt
            have hL47 : L ≤ 47 := by omega
            have hpow : 2 ^ L ≤ 2 ^ 47 := Nat.pow_le_pow_right (by decide) hL47
            have h1 : 2 ^ 47 < 4723957906 * 3311 * 9 := by decide
            have h2 : 4723957906 * 3311 * 9 ≤ 4723957906 * r * 9 :=
              Nat.mul_le_mul_right 9 (Nat.mul_le_mul_left _ hr3311)
            exact absurd (Nat.lt_trans (Nat.lt_of_le_of_lt hpow h1) (Nat.lt_of_le_of_lt h2 hbs.2)) (Nat.lt_irrefl _)
          have hpow_r : 2 ^ (L - 37) < r := by
            have hbd : 4723957906 * r * 9 < 2 ^ 36 * r := by
              have : 4723957906 * 9 < 2 ^ 36 := by decide
              have ha : 4723957906 * r * 9 = (4723957906 * 9) * r := by ac_rfl
              rw [ha]; exact Nat.mul_lt_mul_of_pos_right this (by omega)
            have h1 : 2 ^ (L - 1) < 2 ^ 36 * r := Nat.lt_of_le_of_lt hbs.1 hbd
            have h2 : 2 ^ (L - 1) = 2 ^ 36 * 2 ^ (L - 37) := by
              rw [← Nat.pow_add]; congr 1; omega
            rw [h2] at h1
            exact Nat.lt_of_mul_lt_mul_left h1
          have hpoly : ∀ k, 48 ≤ k → (k + 3) * (9 + k / 2) < 2 ^ (k - 37) := by
            intro k hk
            induction k with
            | zero => omega
            | succ k ih =>
              by_cases hk47 : k = 47
              · subst hk47; decide
              · have ihk := ih (by omega)
                have hp : 2 ^ (k + 1 - 37) = 2 * 2 ^ (k - 37) := by
                  have : k + 1 - 37 = (k - 37) + 1 := by omega
                  rw [this, Nat.pow_succ, Nat.mul_comm]
                have hstep : (k + 1 + 3) * (9 + (k + 1) / 2) ≤ 2 * ((k + 3) * (9 + k / 2)) := by
                  have h1 : (k + 1 + 3) * (9 + (k + 1) / 2) ≤ (k + 4) * (9 + k / 2 + 1) :=
                    Nat.mul_le_mul (by omega) (by omega)
                  have hexp : (k + 4) * (9 + k / 2 + 1) = (k + 3) * (9 + k / 2) + (9 + k / 2) + (k + 4) := by
                    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
                  have hle : 9 + k / 2 + (k + 4) ≤ (k + 3) * (9 + k / 2) := by
                    have : 51 * (9 + k / 2) ≤ (k + 3) * (9 + k / 2) := Nat.mul_le_mul_right _ (by omega)
                    omega
                  omega
                rw [hp]; omega
          have hquad := hpoly L hL48
          have hell : Nat.min m ((L * m + N - 1) / N + 1) ≤ L / 2 + 2 := by
            apply Nat.le_trans (Nat.min_le_right _ _)
            have hm_half : 2 * m ≤ N := by
              have h1 := Nat.min_le_left r (N - r); have h2 := Nat.min_le_right r (N - r); omega
            have hdiv : (L * m + N - 1) / N ≤ L / 2 + 1 := by
              apply ceil_mul_m_le_s21f hN_pos
              have hmul : L * (2 * m) ≤ L * N := Nat.mul_le_mul_left L hm_half
              have hLN_mul : L * N ≤ (2 * (L / 2) + 2) * N := Nat.mul_le_mul_right N (by omega)
              have h1 : 2 * (L * m) = L * (2 * m) := by ac_rfl
              have h2 : 2 * ((L / 2 + 1) * N) = (2 * (L / 2) + 2) * N := by
                rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
              have h_two : 2 * (L * m) ≤ 2 * ((L / 2 + 1) * N) := by omega
              exact Nat.le_of_mul_le_mul_left h_two (by decide)
            omega
          have hprod : (L + 3) * (7 + Nat.min m ((L * m + N - 1) / N + 1)) ≤ (L + 3) * (9 + L / 2) :=
            Nat.mul_le_mul_left _ (by omega)
          have hlt_N : (L + 3) * (7 + Nat.min m ((L * m + N - 1) / N + 1)) < N :=
            Nat.lt_trans (Nat.lt_of_le_of_lt hprod hquad) (Nat.lt_trans hpow_r hrN)
          have hL_le_N : L ≤ N := by
            have h1 : L ≤ L + 3 := by omega
            have h2 : L + 3 ≤ (L + 3) * (7 + Nat.min m ((L * m + N - 1) / N + 1)) :=
              Nat.le_mul_of_pos_right _ (by omega)
            exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_of_lt hlt_N))
          exact ⟨L, by omega, hL_le_N, hbs.2, Or.inr hlt_N⟩

private theorem lt_two_pow_s21f (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
    omega

private theorem tier2_famA_P7_L_bounds_s21f (N r : Nat) (hr : 13555 ≤ r)
    (hrN : r < N) (h3lt2 : 3 ^ r < 2 ^ N) (hlt23 : N < 2 ^ N ∧ 2 ^ N < 2 * 3 ^ r) :
    ∃ L : Nat, 1 ≤ L ∧ L ≤ N ∧ 458 * r * N ^ 14 * 9 < 2 ^ L ∧
      (L + 3) * (7 + Nat.min (Nat.min r (N - r)) ((L * Nat.min r (N - r) + N - 1) / N + 1)) < N := by
  have hN_pos : 1 ≤ N := by omega
  have hgr := growth_lower_1054_665_s21f N r (by omega) h3lt2
  have hN21485 : 21485 ≤ N := by omega
  have hcb := critical_band_upper_485_306_s21f N r hN_pos hlt23.2
  let m := Nat.min r (N - r)
  have hm_le : m ≤ N - r := Nat.min_le_right r (N - r)
  have hm_cb : 485 * m < 179 * N + 306 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 485 hm_le) hcb.2
  let L := bitLen (458 * r * N ^ 14 * 9)
  have hpos_arg : 1 ≤ 458 * r * N ^ 14 * 9 := by
    have : 1 ≤ N ^ 14 := Nat.pow_pos hN_pos
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) this) (by decide)
  have hbs := (bitLen_spec (458 * r * N ^ 14 * 9)).2 hpos_arg
  have hL_pos : 1 ≤ L := by
    apply Classical.byContradiction; intro h0
    have : L = 0 := by omega
    have hz := (bitLen_spec (458 * r * N ^ 14 * 9)).1.mpr this
    omega
  have hhelper : ∀ Lmax Nmin B : Nat, Nmin ≤ N → L ≤ Lmax →
      Lmax * 179 * Nmin + Lmax * 306 ≤ B * 485 * Nmin →
      (Lmax + 3) * (7 + B + 1) < Nmin →
      (L + 3) * (7 + Nat.min m ((L * m + N - 1) / N + 1)) < N := by
    intro Lmax Nmin B hNmin hLL hmul hprod
    have h1 : 485 * (L * m) ≤ Lmax * 179 * N + Lmax * 306 := by
      have hlt := Nat.mul_lt_mul_of_pos_left hm_cb (by omega : 0 < L)
      rw [Nat.mul_add] at hlt
      have ha1 : 485 * (L * m) = L * (485 * m) := by ac_rfl
      have hmul2 : L * (179 * N) ≤ Lmax * (179 * N) := Nat.mul_le_mul_right _ hLL
      have hmul3 : L * 306 ≤ Lmax * 306 := Nat.mul_le_mul_right _ hLL
      have ha2 : Lmax * (179 * N) = Lmax * 179 * N := by ac_rfl
      omega
    have h2 : Lmax * 179 * Nmin ≤ B * 485 * Nmin := by omega
    have h3 : Lmax * 179 ≤ B * 485 := nat_le_of_mul_le_mul_right_s21f h2 (by omega : 0 < Nmin)
    have hdiff_mul : (B * 485 - Lmax * 179) * Nmin ≤ (B * 485 - Lmax * 179) * N :=
      Nat.mul_le_mul_left _ hNmin
    have hsub1 : (B * 485 - Lmax * 179) * Nmin = B * 485 * Nmin - Lmax * 179 * Nmin :=
      Nat.mul_sub_right_distrib _ _ _
    have hsub2 : (B * 485 - Lmax * 179) * N = B * 485 * N - Lmax * 179 * N :=
      Nat.mul_sub_right_distrib _ _ _
    have hle_BN : Lmax * 179 * N ≤ B * 485 * N := Nat.mul_le_mul_right N h3
    have h4 : 485 * (L * m) ≤ 485 * (B * N) := by
      have ha3 : B * 485 * N = 485 * (B * N) := by ac_rfl
      omega
    have hdiv : (L * m + N - 1) / N ≤ B := ceil_mul_m_le_s21f hN_pos (Nat.le_of_mul_le_mul_left h4 (by decide))
    have hell : Nat.min m ((L * m + N - 1) / N + 1) ≤ B + 1 :=
      Nat.le_trans (Nat.min_le_right _ _) (by omega)
    have hp_le : (L + 3) * (7 + Nat.min m ((L * m + N - 1) / N + 1)) ≤ (Lmax + 3) * (7 + B + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hp_le hprod) hNmin
  have hbit_bound : ∀ Lmax : Nat, 458 * r * N ^ 14 * 9 < 2 ^ Lmax → L ≤ Lmax := by
    intro Lmax hlt
    apply Classical.byContradiction; intro hgt
    have hge : Lmax ≤ L - 1 := by omega
    have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge
    have h1 := hbs.1
    exact absurd (Nat.lt_of_lt_of_le hlt (Nat.le_trans hpow h1)) (Nat.lt_irrefl _)
  by_cases hN1 : N ≤ 22193
  · have hr_le : r ≤ 14002 := by omega
    have hbd : 458 * r * N ^ 14 * 9 < 2 ^ 228 := by
      have h1 : 458 * r * N ^ 14 * 9 ≤ 458 * 14002 * 22193 ^ 14 * 9 := by
        have hp : N ^ 14 ≤ 22193 ^ 14 := Nat.pow_le_pow_left hN1 14
        exact Nat.mul_le_mul_right 9 (Nat.mul_le_mul (Nat.mul_le_mul_left 458 hr_le) hp)
      have h2 : 458 * 14002 * 22193 ^ 14 * 9 < 2 ^ 228 := by decide
      omega
    have hL_le := hbit_bound 228 hbd
    exact ⟨L, hL_pos, by omega, hbs.2, hhelper 228 21485 85 (by omega) hL_le (by decide) (by decide)⟩
  · by_cases hN2 : N ≤ 24000
    · have hr_le : r ≤ 15142 := by omega
      have hbd : 458 * r * N ^ 14 * 9 < 2 ^ 230 := by
        have h1 : 458 * r * N ^ 14 * 9 ≤ 458 * 15142 * 24000 ^ 14 * 9 := by
          have hp : N ^ 14 ≤ 24000 ^ 14 := Nat.pow_le_pow_left hN2 14
          exact Nat.mul_le_mul_right 9 (Nat.mul_le_mul (Nat.mul_le_mul_left 458 hr_le) hp)
        have h2 : 458 * 15142 * 24000 ^ 14 * 9 < 2 ^ 230 := by decide
        omega
      have hL_le := hbit_bound 230 hbd
      exact ⟨L, hL_pos, by omega, hbs.2, hhelper 230 22194 86 (by omega) hL_le (by decide) (by decide)⟩
    · by_cases hN3 : N ≤ 32767
      · have hr_le : r ≤ 20673 := by omega
        have hbd : 458 * r * N ^ 14 * 9 < 2 ^ 237 := by
          have h1 : 458 * r * N ^ 14 * 9 ≤ 458 * 20673 * 32767 ^ 14 * 9 := by
            have hp : N ^ 14 ≤ 32767 ^ 14 := Nat.pow_le_pow_left hN3 14
            exact Nat.mul_le_mul_right 9 (Nat.mul_le_mul (Nat.mul_le_mul_left 458 hr_le) hp)
          have h2 : 458 * 20673 * 32767 ^ 14 * 9 < 2 ^ 237 := by decide
          omega
        have hL_le := hbit_bound 237 hbd
        exact ⟨L, hL_pos, by omega, hbs.2, hhelper 237 24001 88 (by omega) hL_le (by decide) (by decide)⟩
      · by_cases hN4 : N ≤ 65535
        · have hr_le : r ≤ 41350 := by omega
          have hbd : 458 * r * N ^ 14 * 9 < 2 ^ 252 := by
            have h1 : 458 * r * N ^ 14 * 9 ≤ 458 * 41350 * 65535 ^ 14 * 9 := by
              have hp : N ^ 14 ≤ 65535 ^ 14 := Nat.pow_le_pow_left hN4 14
              exact Nat.mul_le_mul_right 9 (Nat.mul_le_mul (Nat.mul_le_mul_left 458 hr_le) hp)
            have h2 : 458 * 41350 * 65535 ^ 14 * 9 < 2 ^ 252 := by decide
            omega
          have hL_le := hbit_bound 252 hbd
          exact ⟨L, hL_pos, by omega, hbs.2, hhelper 252 32768 94 (by omega) hL_le (by decide) (by decide)⟩
        · have hN65536 : 65536 ≤ N := by omega
          let b := bitLen N
          have hbsN := (bitLen_spec N).2 hN_pos
          have hb17 : 17 ≤ b := by
            apply Classical.byContradiction; intro hlt
            have hb16 : b ≤ 16 := by omega
            have hpow : 2 ^ b ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hb16
            have hNlt : N < 2 ^ 16 := Nat.lt_of_lt_of_le hbsN.2 hpow
            omega
          have hbd : 458 * r * N ^ 14 * 9 < 2 ^ (13 + 15 * b) := by
            have h1 : 458 * r * N ^ 14 * 9 ≤ 4122 * N ^ 15 := by
              have hN15 : N ^ 15 = N * N ^ 14 := by rw [Nat.pow_succ, Nat.mul_comm]
              have hr_N : r * N ^ 14 ≤ N * N ^ 14 := Nat.mul_le_mul_right _ (Nat.le_of_lt hrN)
              have hfold : 458 * r * N ^ 14 * 9 = 4122 * (r * N ^ 14) := by
                rw [show (4122 : Nat) = 9 * 458 from rfl]; ac_rfl
              rw [hfold, hN15]; exact Nat.mul_le_mul_left 4122 hr_N
            have h2 : 4122 < 2 ^ 13 := by decide
            have h3 : N ^ 15 < (2 ^ b) ^ 15 := nat_pow_lt_pow_left_s21f hbsN.2 (by decide)
            have h4 : 4122 * N ^ 15 < 2 ^ 13 * (2 ^ b) ^ 15 := nat_mul_lt_mul_s21f h2 h3
            have h5 : 2 ^ 13 * (2 ^ b) ^ 15 = 2 ^ (13 + 15 * b) := by
              rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm b 15]
            omega
          have hL_le := hbit_bound (13 + 15 * b) hbd
          have hpoly : ∀ k, 17 ≤ k → (15 * k + 16) * (9 + (15 * k + 13) / 2) < 2 ^ (k - 1) := by
            intro k hk
            induction k with
            | zero => omega
            | succ k ih =>
              by_cases hk16 : k = 16
              · subst hk16; decide
              · have ihk := ih (by omega)
                have hp : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
                  have : k + 1 - 1 = (k - 1) + 1 := by omega
                  rw [this, Nat.pow_succ, Nat.mul_comm]
                have hstep : (15 * (k + 1) + 16) * (9 + (15 * (k + 1) + 13) / 2) ≤
                    2 * ((15 * k + 16) * (9 + (15 * k + 13) / 2)) := by
                  have hdiv : (15 * (k + 1) + 13) / 2 ≤ (15 * k + 13) / 2 + 8 := by omega
                  have h1 : (15 * (k + 1) + 16) * (9 + (15 * (k + 1) + 13) / 2) ≤
                      (15 * k + 16 + 15) * ((9 + (15 * k + 13) / 2) + 8) :=
                    Nat.mul_le_mul (by omega) (by omega)
                  have ha_ge : 271 ≤ 15 * k + 16 := by omega
                  have hb_ge : 143 ≤ 9 + (15 * k + 13) / 2 := by omega
                  have hexp : (15 * k + 16 + 15) * ((9 + (15 * k + 13) / 2) + 8) =
                      (15 * k + 16) * (9 + (15 * k + 13) / 2) +
                      8 * (15 * k + 16) + 15 * (9 + (15 * k + 13) / 2) + 120 := by
                    simp only [Nat.add_mul, Nat.mul_add]; omega
                  have h8 : 8 * (15 * k + 16) + 15 * (9 + (15 * k + 13) / 2) + 120 ≤
                      (15 * k + 16) * (9 + (15 * k + 13) / 2) := by
                    have hmul_a : 17 * (15 * k + 16) ≤ (15 * k + 16) * (9 + (15 * k + 13) / 2) := by
                      rw [Nat.mul_comm 17]; exact Nat.mul_le_mul_left _ (by omega)
                    have hmul_b : 15 * (9 + (15 * k + 13) / 2) + 120 ≤ 9 * (15 * k + 16) := by omega
                    omega
                  omega
                rw [hp]; omega
          have hq := hpoly b hb17
          have hL_le' : L ≤ 15 * b + 13 := by omega
          have hell : Nat.min m ((L * m + N - 1) / N + 1) ≤ L / 2 + 2 := by
            apply Nat.le_trans (Nat.min_le_right _ _)
            have hm_half : 2 * m ≤ N := by
              have h1 := Nat.min_le_left r (N - r); have h2 := Nat.min_le_right r (N - r); omega
            have hdiv : (L * m + N - 1) / N ≤ L / 2 + 1 := by
              apply ceil_mul_m_le_s21f hN_pos
              have hmul : L * (2 * m) ≤ L * N := Nat.mul_le_mul_left L hm_half
              have hLN_mul : L * N ≤ (2 * (L / 2) + 2) * N := Nat.mul_le_mul_right N (by omega)
              have h1 : 2 * (L * m) = L * (2 * m) := by ac_rfl
              have h2 : 2 * ((L / 2 + 1) * N) = (2 * (L / 2) + 2) * N := by
                rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
              have h_two : 2 * (L * m) ≤ 2 * ((L / 2 + 1) * N) := by omega
              exact Nat.le_of_mul_le_mul_left h_two (by decide)
            omega
          have hprod_le : (L + 3) * (7 + Nat.min m ((L * m + N - 1) / N + 1)) ≤
              (15 * b + 16) * (9 + (15 * b + 13) / 2) :=
            Nat.mul_le_mul (by omega) (by omega)
          have hlt_N : (L + 3) * (7 + Nat.min m ((L * m + N - 1) / N + 1)) < N :=
            Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hprod_le hq) hbsN.1
          have hL_le_N : L ≤ N := by
            have h1 : L ≤ L + 3 := by omega
            have h2 : L + 3 ≤ (L + 3) * (7 + Nat.min m ((L * m + N - 1) / N + 1)) :=
              Nat.le_mul_of_pos_right _ (by omega)
            exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_of_lt hlt_N))
          exact ⟨L, hL_pos, hL_le_N, hbs.2, hlt_N⟩

/-- **Theorem A4-Tier1 (`theorem_familyA_P7_unconditional_below`, Tier 1, `(b)` `缩小 R`)**:
    Unconditionally (zero `Log23IrrationalityMeasure`), no primitive integer `T`-cycle `(N, r, x0)`
    whose parity word `W = parityWord N x0` lies in the `P_7` Family A sub-family
    (`W = phiFamilyA N r e` with `cycComplexity e ℓ ≤ 7 + ℓ`) can exist when
    - `(243 ≤ r ∧ r < 623217985)` (piecewise Tier 1), OR
    - `(758 ≤ r ∧ (2 * 3 ^ r ≤ 2 ^ N ∨ r < 623217985))` (uniform Tier 1 `F = 4723957906`), OR
    - `(243 ≤ r ∧ 2 * 3 ^ r ≤ 2 ^ N)` (`F = 1`). -/
theorem theorem_familyA_P7_unconditional_below (N r x0 : Nat) (e : List Bool)
    (hN : 2 ≤ N) (hr1 : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hprim : ∀ i j, i < j → j < N → iterT i x0 ≠ iterT j x0)
    (he : e.length = Nat.min r (N - r))
    (hW : parityWord N x0 = phiFamilyA N r e)
    (hcomp_e : ∀ ℓ, 1 ≤ ℓ → cycComplexity e ℓ ≤ 7 + ℓ)
    (hreg : (243 ≤ r ∧ r < 623217985) ∨
            (758 ≤ r ∧ (2 * 3 ^ r ≤ 2 ^ N ∨ r < 623217985)) ∨
            (243 ≤ r ∧ 2 * 3 ^ r ≤ 2 ^ N)) :
    False := by
  have h3lt2 : 3 ^ r < 2 ^ N := hodd ▸ cycle_growth_bound hcyc (hodd ▸ hr1)
  have h3pow := three_pow_deficit_famA_le_9_s21f N r e hr1 hrN
  rcases hreg with ⟨hr243, hr_lt⟩ | ⟨hr758, hbelow⟩ | ⟨hr243, h23⟩
  · obtain ⟨L, hL1, hLN, hL_bd, hcb⟩ := tier1_pw_famA_P7_L_bounds_s21f N r hr243 hr_lt hrN h3lt2
    rcases hcb with h23 | hcomp
    · obtain ⟨hL1', hLN', h9r, hcomp'⟩ :=
        largeN_famA_P7_L_bounds_s21f N r (bitLen (9 * r)) hr243 hrN h3lt2 rfl
      have hL_cde : r * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ (bitLen (9 * r)) := by
        rw [hW]
        have : r * 3 ^ (deficitMinus (phiFamilyA N r e)) ≤ r * 9 := Nat.mul_le_mul_left r h3pow
        rw [Nat.mul_comm r 9] at this
        exact Nat.lt_of_le_of_lt this h9r
      have hc_eq := theorem_CDE_largeN N r x0 (bitLen (9 * r)) hN hr1 hrN hcyc hodd hprim h23 hL_cde
      have hc_fam := cycComplexity_familyA_le N r e (bitLen (9 * r)) hr1 hrN he hL1' hLN'
      let ell' := Nat.min (Nat.min r (N - r)) ((bitLen (9 * r) * Nat.min r (N - r) + N - 1) / N + 1)
      have hce := hcomp_e ell' (Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨hr1, by omega⟩, Nat.succ_pos _⟩)
      have hmul := Nat.mul_le_mul_left (bitLen (9 * r) + 3) hce
      rw [← hW, hc_eq] at hc_fam
      exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans hc_fam hmul) hcomp') (Nat.lt_irrefl N)
    · have hL_cde : (F_tier1_pw r + 1) * r * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ (L + 1) := by
        rw [hW]
        have : (F_tier1_pw r + 1) * r * 3 ^ (deficitMinus (phiFamilyA N r e)) ≤ (F_tier1_pw r + 1) * r * 9 :=
          Nat.mul_le_mul_left _ h3pow
        exact Nat.lt_of_le_of_lt this hL_bd
      have hc_eq := theorem_CDE_unconditional_below_pw N r x0 L hN hr1 hrN hcyc hodd hprim hr_lt hL_cde
      have hc_fam := cycComplexity_familyA_le N r e L hr1 hrN he hL1 hLN
      let ell' := Nat.min (Nat.min r (N - r)) ((L * Nat.min r (N - r) + N - 1) / N + 1)
      have hce := hcomp_e ell' (Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨hr1, by omega⟩, Nat.succ_pos _⟩)
      have hmul := Nat.mul_le_mul_left (L + 3) hce
      rw [← hW, hc_eq] at hc_fam
      exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans hc_fam hmul) hcomp) (Nat.lt_irrefl N)
  · obtain ⟨L, hL1, hLN, hL_bd, hcb⟩ := tier1_unif_famA_P7_L_bounds_s21f N r hr758 hrN h3lt2
    rcases hcb with h23 | hcomp
    · obtain ⟨hL1', hLN', h9r, hcomp'⟩ :=
        largeN_famA_P7_L_bounds_s21f N r (bitLen (9 * r)) (by omega) hrN h3lt2 rfl
      have hL_cde : r * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ (bitLen (9 * r)) := by
        rw [hW]
        have : r * 3 ^ (deficitMinus (phiFamilyA N r e)) ≤ r * 9 := Nat.mul_le_mul_left r h3pow
        rw [Nat.mul_comm r 9] at this
        exact Nat.lt_of_le_of_lt this h9r
      have hc_eq := theorem_CDE_largeN N r x0 (bitLen (9 * r)) hN hr1 hrN hcyc hodd hprim h23 hL_cde
      have hc_fam := cycComplexity_familyA_le N r e (bitLen (9 * r)) hr1 hrN he hL1' hLN'
      let ell' := Nat.min (Nat.min r (N - r)) ((bitLen (9 * r) * Nat.min r (N - r) + N - 1) / N + 1)
      have hce := hcomp_e ell' (Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨hr1, by omega⟩, Nat.succ_pos _⟩)
      have hmul := Nat.mul_le_mul_left (bitLen (9 * r) + 3) hce
      rw [← hW, hc_eq] at hc_fam
      exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans hc_fam hmul) hcomp') (Nat.lt_irrefl N)
    · have hL_cde : 4723957906 * r * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ L := by
        rw [hW]
        have : 4723957906 * r * 3 ^ (deficitMinus (phiFamilyA N r e)) ≤ 4723957906 * r * 9 :=
          Nat.mul_le_mul_left _ h3pow
        exact Nat.lt_of_le_of_lt this hL_bd
      have hc_eq := theorem_CDE_unconditional_below N r x0 L hN hr1 hrN hcyc hodd hprim hbelow hL_cde
      have hc_fam := cycComplexity_familyA_le N r e L hr1 hrN he hL1 hLN
      let ell' := Nat.min (Nat.min r (N - r)) ((L * Nat.min r (N - r) + N - 1) / N + 1)
      have hce := hcomp_e ell' (Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨hr1, by omega⟩, Nat.succ_pos _⟩)
      have hmul := Nat.mul_le_mul_left (L + 3) hce
      rw [← hW, hc_eq] at hc_fam
      exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans hc_fam hmul) hcomp) (Nat.lt_irrefl N)
  · obtain ⟨hL1', hLN', h9r, hcomp'⟩ :=
      largeN_famA_P7_L_bounds_s21f N r (bitLen (9 * r)) hr243 hrN h3lt2 rfl
    have hL_cde : r * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ (bitLen (9 * r)) := by
      rw [hW]
      have : r * 3 ^ (deficitMinus (phiFamilyA N r e)) ≤ r * 9 := Nat.mul_le_mul_left r h3pow
      rw [Nat.mul_comm r 9] at this
      exact Nat.lt_of_le_of_lt this h9r
    have hc_eq := theorem_CDE_largeN N r x0 (bitLen (9 * r)) hN hr1 hrN hcyc hodd hprim h23 hL_cde
    have hc_fam := cycComplexity_familyA_le N r e (bitLen (9 * r)) hr1 hrN he hL1' hLN'
    let ell' := Nat.min (Nat.min r (N - r)) ((bitLen (9 * r) * Nat.min r (N - r) + N - 1) / N + 1)
    have hce := hcomp_e ell' (Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨hr1, by omega⟩, Nat.succ_pos _⟩)
    have hmul := Nat.mul_le_mul_left (bitLen (9 * r) + 3) hce
    rw [← hW, hc_eq] at hc_fam
    exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans hc_fam hmul) hcomp') (Nat.lt_irrefl N)

/-- Pure Tier-2 `E-FAM-4` universal cutoff (`r ≥ 13,555`) for `P_7` Family A. -/
theorem theorem_familyA_P7_tier2_cutoff
    (hlog : Log23IrrationalityMeasure 14 458)
    (N r x0 : Nat) (e : List Bool)
    (hN : 2 ≤ N) (hr1 : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hprim : ∀ i j, i < j → j < N → iterT i x0 ≠ iterT j x0)
    (he : e.length = Nat.min r (N - r))
    (hW : parityWord N x0 = phiFamilyA N r e)
    (hcomp_e : ∀ ℓ, 1 ≤ ℓ → cycComplexity e ℓ ≤ 7 + ℓ)
    (hr13555 : 13555 ≤ r) :
    False := by
  have h3lt2 : 3 ^ r < 2 ^ N := hodd ▸ cycle_growth_bound hcyc (hodd ▸ hr1)
  have h3pow := three_pow_deficit_famA_le_9_s21f N r e hr1 hrN
  by_cases h23 : 2 * 3 ^ r ≤ 2 ^ N
  · exact theorem_familyA_P7_unconditional_below N r x0 e hN hr1 hrN hcyc hodd hprim he hW hcomp_e
      (Or.inr (Or.inr ⟨by omega, h23⟩))
  · obtain ⟨L, hL1, hLN, hL_bd, hcomp⟩ :=
      tier2_famA_P7_L_bounds_s21f N r hr13555 hrN h3lt2 ⟨lt_two_pow_s21f N, by omega⟩
    have hL_cde : 458 * r * N ^ 14 * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ L := by
      rw [hW]
      have : 458 * r * N ^ 14 * 3 ^ (deficitMinus (phiFamilyA N r e)) ≤ 458 * r * N ^ 14 * 9 :=
        Nat.mul_le_mul_left _ h3pow
      exact Nat.lt_of_le_of_lt this hL_bd
    have hc_eq := theorem_CDE_exclusion hlog N r x0 L hN hr1 hrN hcyc hodd hprim hL_cde
    have hc_fam := cycComplexity_familyA_le N r e L hr1 hrN he hL1 hLN
    let ell' := Nat.min (Nat.min r (N - r)) ((L * Nat.min r (N - r) + N - 1) / N + 1)
    have hce := hcomp_e ell' (Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨hr1, by omega⟩, Nat.succ_pos _⟩)
    have hmul := Nat.mul_le_mul_left (L + 3) hce
    rw [← hW, hc_eq] at hc_fam
    exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans hc_fam hmul) hcomp) (Nat.lt_irrefl N)

/-- **Theorem A4-Tier2 (`theorem_familyA_P7_exclusion`, Tier 2 under `Log23IrrationalityMeasure 14 458`, `(b)` `缩小 R`, `E-FAM-4`)**:
    Under `Log23IrrationalityMeasure 14 458`, no primitive integer `T`-cycle `(N, r, x0)`
    whose parity word `W = parityWord N x0` lies in the `P_7` Family A sub-family
    (`W = phiFamilyA N r e` with `cycComplexity e ℓ ≤ 7 + ℓ`) can exist for `r ≥ 13,555`
    (pure Tier 2 universal cutoff per `E-FAM-4`), and stitching with Tier 1 excludes ALL `r ≥ 243`. -/
theorem theorem_familyA_P7_exclusion
    (hlog : Log23IrrationalityMeasure 14 458)
    (N r x0 : Nat) (e : List Bool)
    (hN : 2 ≤ N) (hr1 : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hprim : ∀ i j, i < j → j < N → iterT i x0 ≠ iterT j x0)
    (he : e.length = Nat.min r (N - r))
    (hW : parityWord N x0 = phiFamilyA N r e)
    (hcomp_e : ∀ ℓ, 1 ≤ ℓ → cycComplexity e ℓ ≤ 7 + ℓ)
    (hr243 : 243 ≤ r) :
    False := by
  by_cases hr_lt : r < 623217985
  · exact theorem_familyA_P7_unconditional_below N r x0 e hN hr1 hrN hcyc hodd hprim he hW hcomp_e
      (Or.inl ⟨hr243, hr_lt⟩)
  · exact theorem_familyA_P7_tier2_cutoff hlog N r x0 e hN hr1 hrN hcyc hodd hprim he hW hcomp_e (by omega)

/-- Canonical `P_7`-periodic swap-control word of length `m`. -/
def eP7 (m : Nat) : List Bool :=
  repeatWord (m / 7) P7Block ++ List.replicate (m % 7) false

theorem eP7_length (m : Nat) : (eP7 m).length = m := by
  unfold eP7
  rw [List.length_append, repeatWord_length_s21, List.length_replicate]
  have hp : P7Block.length = 7 := rfl
  rw [hp]; omega

private theorem repeatWord_getElem_s21f (q : Nat) (w : List Bool) (hw : 1 ≤ w.length)
    (i : Nat) (hi : i < q * w.length) :
    (repeatWord q w)[i]'(by rw [repeatWord_length_s21]; exact hi) =
      w[i % w.length]'(Nat.mod_lt _ hw) := by
  induction q generalizing i with
  | zero => simp at hi
  | succ q ih =>
    simp only [repeatWord]
    by_cases hiw : i < w.length
    · rw [List.getElem_append_left hiw]
      congr 1; exact (Nat.mod_eq_of_lt hiw).symm
    · have hi_ge : w.length ≤ i := by omega
      rw [List.getElem_append_right hi_ge]
      have hiq : i - w.length < q * w.length := by
        rw [Nat.succ_mul] at hi; omega
      have hcongr : (i - w.length) % w.length = i % w.length := by
        have : i = (i - w.length) + 1 * w.length := by omega
        conv => rhs; rw [this, Nat.add_mul_mod_self_right]
      have hres := ih (i - w.length) hiq
      have helem : w[(i - w.length) % w.length]'(Nat.mod_lt _ hw) = w[i % w.length]'(Nat.mod_lt _ hw) := by
        congr 1
      exact hres.trans helem

theorem eP7_hasDisjointP7 (m : Nat) : HasDisjointP7 (eP7 m) (m / 7) := by
  let K := m / 7
  refine ⟨(List.range K).map (· * 7), by simp, ?_, ?_, ?_⟩
  · intro j hj
    rw [getElem!_pos _ j (by simp; exact hj), List.getElem_map, List.getElem_range, eP7_length]
    omega
  · intro j1 j2 h1 h2 hij
    rw [getElem!_pos _ j1 (by simp; exact h1), getElem!_pos _ j2 (by simp; exact h2),
        List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_range]
    omega
  · intro j hj
    rw [getElem!_pos _ j (by simp; exact hj), List.getElem_map, List.getElem_range]
    apply List.ext_getElem
    · rw [List.length_take, List.length_drop, eP7_length]
      have : P7Block.length = 7 := rfl
      rw [this]; omega
    · intro t ht _
      have ht7 : t < 7 := by
        rw [List.length_take, List.length_drop, eP7_length] at ht
        omega
      rw [List.getElem_take, List.getElem_drop]
      have hlen_rep : (repeatWord K P7Block).length = K * 7 := by
        rw [repeatWord_length_s21]; rfl
      have hlt_rep : j * 7 + t < (repeatWord K P7Block).length := by
        rw [hlen_rep]; omega
      unfold eP7
      rw [List.getElem_append_left hlt_rep]
      rw [repeatWord_getElem_s21f K P7Block (by decide) (j * 7 + t) (by rw [hlen_rep] at hlt_rep; exact hlt_rep)]
      have hmod : (j * 7 + t) % P7Block.length = t := by
        have : P7Block.length = 7 := rfl
        rw [this, Nat.add_comm (j * 7) t, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht7]
      congr 1

private theorem eP7_cycComplexity_le_s21f (m ℓ : Nat) (hℓ : 1 ≤ ℓ) :
    cycComplexity (eP7 m) ℓ ≤ 7 + ℓ + 5 := by
  let K := m / 7
  have he_len : (eP7 m).length = m := eP7_length m
  by_cases hm7 : m < 7
  · exact Nat.le_trans (cycComplexity_le_length _ _) (by rw [he_len]; omega)
  · by_cases hℓm : m ≤ ℓ
    · exact Nat.le_trans (cycComplexity_le_length _ _) (by rw [he_len]; omega)
    · have h7m : 7 ≤ m := by omega
      have hK1 : 1 ≤ K := by dsimp [K]; omega
      have hℓ_lt : ℓ < m := by omega
      let perWin : Nat → List Bool := fun rem =>
        (List.range ℓ).map fun i => P7Block[(rem + i) % 7]'(Nat.mod_lt _ (by decide))
      let seamBase := if ℓ ≤ 7 * K + 1 then 7 * K + 1 - ℓ else 0
      let cand := (List.range 7).map perWin ++
        (List.range (ℓ + 5)).map fun t => cyclicWindow (eP7 m) ℓ (seamBase + t)
      have hcand_len : cand.length ≤ 7 + ℓ + 5 := by
        dsimp [cand]; rw [List.length_append, List.length_map, List.length_map, List.length_range, List.length_range]; omega
      have hinv := dedupWords_invariants (cyclicWindows (eP7 m) ℓ)
      have hsub : ∀ z ∈ dedupWords (cyclicWindows (eP7 m) ℓ), z ∈ cand := by
        intro z hz
        rcases List.mem_map.mp ((hinv.2 z).mp hz) with ⟨s, hs_mem, rfl⟩
        have hs : s < m := by rw [he_len] at hs_mem; exact List.mem_range.mp hs_mem
        by_cases hgood : s + ℓ ≤ 7 * K
        · apply List.mem_append_left
          apply List.mem_map.mpr
          refine ⟨s % 7, List.mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
          apply List.ext_getElem
          · simp [perWin, cyclicWindow, List.length_take, rotL_length, he_len]; omega
          · intro i hi1 hi2
            simp only [perWin, List.length_map, List.length_range] at hi1
            simp only [perWin, List.getElem_map, List.getElem_range]
            have hiℓ : i < ℓ := hi1
            dsimp [cyclicWindow]
            rw [List.getElem_take, rotL_getElem s (eP7 m) i (by rw [rotL_length, he_len]; omega)]
            have hidx_eq : (s + i) % (eP7 m).length = s + i := by
              rw [he_len]; exact Nat.mod_eq_of_lt (by omega)
            have hge_eq : (eP7 m)[(s + i) % (eP7 m).length]'(Nat.mod_lt _ (by rw [he_len]; omega)) =
                (eP7 m)[s + i]'(by rw [he_len]; omega) := by
              congr 1
            rw [hge_eq]
            unfold eP7
            have hlt_rep : s + i < (repeatWord K P7Block).length := by
              rw [repeatWord_length_s21, show P7Block.length = 7 from rfl]; omega
            rw [List.getElem_append_left hlt_rep]
            rw [repeatWord_getElem_s21f K P7Block (by decide) (s + i)
              (by rw [repeatWord_length_s21] at hlt_rep; exact hlt_rep)]
            have hmod : (s + i) % P7Block.length = (s % 7 + i) % 7 := by
              rw [show P7Block.length = 7 from rfl, Nat.add_mod s i 7, Nat.add_mod (s % 7) i 7, Nat.mod_mod]
            congr 1; exact hmod.symm
        · apply List.mem_append_right
          apply List.mem_map.mpr
          have hm_le : m ≤ 7 * K + 6 := by dsimp [K]; omega
          refine ⟨s - seamBase, List.mem_range.mpr (by dsimp [seamBase]; split <;> omega), ?_⟩
          have hs_eq : seamBase + (s - seamBase) = s := by dsimp [seamBase]; split <;> omega
          rw [hs_eq]
      exact Nat.le_trans (nodup_length_le_of_subset _ cand hinv.1 hsub) hcand_len

/-- Canonical `Y_{16}` base block `U_0 = P_7 ++ 0^9` (length 16). -/
def Y16_U0 : List Bool := P7Block ++ [false, false, false, false, false, false, false, false, false]

/-- Canonical `Y_{16}` branch block `U_1 = P_7 ++ 0^7 ++ [1, 0]` (length 16, differs from `U_0` only at index 14). -/
def Y16_U1 : List Bool := P7Block ++ [false, false, false, false, false, false, false, true, false]

/-- Construct the `Y_{16}` swap-control word of length `m` from `bits : List Bool` of length `m / 16`. -/
def buildY16Word (m : Nat) (bits : List Bool) : List Bool :=
  (bits.flatMap fun b => if b then Y16_U1 else Y16_U0) ++ List.replicate (m % 16) false

private theorem y16_flatMap_length_s21f (bs : List Bool) :
    (bs.flatMap fun b => if b then Y16_U1 else Y16_U0).length = 16 * bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
    have hlen : (if b then Y16_U1 else Y16_U0).length = 16 := by cases b <;> rfl
    rw [hlen]; omega

theorem buildY16Word_length (m : Nat) (bits : List Bool) (hb : bits.length = m / 16) :
    (buildY16Word m bits).length = m := by
  unfold buildY16Word
  rw [List.length_append, y16_flatMap_length_s21f, hb, List.length_replicate]
  omega

private theorem y16_flatMap_getElem_s21f (bits : List Bool) (i : Nat) (hi : i < 16 * bits.length) :
    (bits.flatMap fun b => if b then Y16_U1 else Y16_U0)[i]'(by
      rw [y16_flatMap_length_s21f]; exact hi) =
      if i % 16 = 14 then bits[i / 16]'(by omega)
      else Y16_U0[i % 16]'(Nat.mod_lt _ (by decide)) := by
  induction bits generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    simp only [List.flatMap_cons]
    have hblk_len : (if b then Y16_U1 else Y16_U0).length = 16 := by cases b <;> rfl
    by_cases hi16 : i < 16
    · rw [List.getElem_append_left (by rw [hblk_len]; exact hi16)]
      have hdiv0 : i / 16 = 0 := Nat.div_eq_of_lt hi16
      have hmod_i : i % 16 = i := Nat.mod_eq_of_lt hi16
      simp only [hdiv0, hmod_i, List.getElem_cons_zero]
      have hfin : ∀ j (hj : j < 16),
          (if b then Y16_U1 else Y16_U0)[j]'(by rw [hblk_len]; exact hj) =
            if j = 14 then b else Y16_U0[j]'(by rw [show Y16_U0.length = 16 by rfl]; exact hj) := by
        intro j hj
        cases b <;>
          match j with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
          | n + 16 => exact absurd hj (by omega)
      exact hfin i hi16
    · have hi_ge : (if b then Y16_U1 else Y16_U0).length ≤ i := by rw [hblk_len]; omega
      rw [List.getElem_append_right hi_ge]
      have h16 : 16 ≤ i := by omega
      have hsub_lt : i - 16 < 16 * bs.length := by rw [List.length_cons, Nat.mul_succ] at hi; omega
      have ih' := ih (i - 16) hsub_lt
      have heq_idx : i - (if b then Y16_U1 else Y16_U0).length = i - 16 := by rw [hblk_len]
      have hc : (bs.flatMap fun b => if b then Y16_U1 else Y16_U0)[i - (if b then Y16_U1 else Y16_U0).length]'(by
          rw [hblk_len, y16_flatMap_length_s21f]; exact hsub_lt) =
          (bs.flatMap fun b => if b then Y16_U1 else Y16_U0)[i - 16]'(by
            rw [y16_flatMap_length_s21f]; exact hsub_lt) := by
        congr 1
      rw [hc, ih']
      have hmod : (i - 16) % 16 = i % 16 := by
        have : i = (i - 16) + 1 * 16 := by omega
        conv => rhs; rw [this, Nat.add_mul_mod_self_right]
      have hdiv : i / 16 = (i - 16) / 16 + 1 := by
        have : i = (i - 16) + 1 * 16 := by omega
        conv => lhs; rw [this, Nat.add_mul_div_right _ _ (by decide : 0 < 16)]
      simp only [hmod, hdiv, List.getElem_cons_succ]

theorem buildY16Word_getElem_lt (m : Nat) (bits : List Bool) (hb : bits.length = m / 16)
    (i : Nat) (hi : i < 16 * (m / 16)) :
    (buildY16Word m bits)[i]'(by rw [buildY16Word_length m bits hb]; omega) =
      if i % 16 = 14 then bits[i / 16]'(by rw [hb]; omega)
      else Y16_U0[i % 16]'(Nat.mod_lt _ (by decide)) := by
  unfold buildY16Word
  rw [List.getElem_append_left (by rw [y16_flatMap_length_s21f, hb]; exact hi)]
  exact y16_flatMap_getElem_s21f bits i (by rw [hb]; exact hi)

theorem buildY16Word_hasDisjointP7 (m : Nat) (bits : List Bool) (hb : bits.length = m / 16) :
    HasDisjointP7 (buildY16Word m bits) (m / 16) := by
  let K := m / 16
  refine ⟨(List.range K).map (· * 16), by simp, ?_, ?_, ?_⟩
  · intro j hj
    rw [getElem!_pos _ j (by simp; exact hj), List.getElem_map, List.getElem_range, buildY16Word_length m bits hb]
    omega
  · intro j1 j2 h1 h2 hij
    rw [getElem!_pos _ j1 (by simp; exact h1), getElem!_pos _ j2 (by simp; exact h2),
        List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_range]
    omega
  · intro j hj
    rw [getElem!_pos _ j (by simp; exact hj), List.getElem_map, List.getElem_range]
    apply List.ext_getElem
    · rw [List.length_take, List.length_drop, buildY16Word_length m bits hb]
      have : P7Block.length = 7 := rfl
      rw [this]; omega
    · intro t ht _
      have ht7 : t < 7 := by
        rw [List.length_take, List.length_drop, buildY16Word_length m bits hb] at ht
        omega
      rw [List.getElem_take, List.getElem_drop]
      rw [buildY16Word_getElem_lt m bits hb (j * 16 + t) (by omega)]
      have hmod : (j * 16 + t) % 16 = t := by
        rw [Nat.add_comm (j * 16) t, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      simp only [hmod, show t ≠ 14 by omega, ↓reduceIte]
      match t with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
      | n + 7 => exact absurd ht7 (by omega)

/-- Enumerates all `2^k` binary words of length `k`. -/
def allBoolLists : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allBoolLists k).map (false :: ·) ++ (allBoolLists k).map (true :: ·)

private theorem allBoolLists_length (k : Nat) : (allBoolLists k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [allBoolLists, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

private theorem allBoolLists_mem_iff (k : Nat) (l : List Bool) :
    l ∈ allBoolLists k ↔ l.length = k := by
  induction k generalizing l with
  | zero => simp [allBoolLists]
  | succ k ih =>
    simp only [allBoolLists, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨xs, hxs, rfl⟩ | ⟨xs, hxs, rfl⟩) <;>
        (simp only [List.length_cons]; rw [(ih xs).mp hxs])
    · intro hl
      cases l with
      | nil => simp at hl
      | cons b bs =>
        have hbs : bs ∈ allBoolLists k := (ih bs).mpr (by simp at hl; exact hl)
        cases b
        · exact Or.inl ⟨bs, hbs, rfl⟩
        · exact Or.inr ⟨bs, hbs, rfl⟩

private theorem allBoolLists_nodup (k : Nat) : (allBoolLists k).Nodup := by
  induction k with
  | zero => simp [allBoolLists, List.Nodup]
  | succ k ih =>
    simp only [allBoolLists]
    have hmap_nd : ∀ (b : Bool) (xs : List (List Bool)), xs.Nodup → (xs.map (b :: ·)).Nodup := by
      intro b xs hnd
      induction xs with
      | nil => simp
      | cons x xs ihx =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ihx hnd.2⟩
        rcases List.mem_map.mp hm with ⟨y, hy, heq⟩
        injection heq with _ hyx
        exact hnd.1 (hyx ▸ hy)
    have hdisj : ∀ a ∈ (allBoolLists k).map (false :: ·), a ∉ (allBoolLists k).map (true :: ·) := by
      intro a h1 h2
      rcases List.mem_map.mp h1 with ⟨x, _, rfl⟩
      rcases List.mem_map.mp h2 with ⟨y, _, heq⟩
      simp at heq
    have aux_app : ∀ (l1 l2 : List (List Bool)), l1.Nodup → l2.Nodup → (∀ a ∈ l1, a ∉ l2) → (l1 ++ l2).Nodup := by
      intro l1 l2 h1 h2 hd
      induction l1 with
      | nil => simpa using h2
      | cons x xs ihx =>
        rw [List.nodup_cons] at h1
        simp only [List.cons_append, List.nodup_cons, List.mem_append]
        refine ⟨fun hm => ?_, ihx h1.2 (fun a ha => hd a (List.mem_cons_of_mem _ ha))⟩
        rcases hm with hxs | hl2
        · exact h1.1 hxs
        · exact hd x (List.mem_cons_self _ _) hl2
    exact aux_app _ _ (hmap_nd false _ ih) (hmap_nd true _ ih) hdisj

/-- **Lemma (`buildY16Word_cycComplexity_le`, Tier 1, `(d)`, `E-FAM-6`)**:
    Every `Y_{16}` word `e = buildY16Word m bits` satisfies
    `cycComplexity e ℓ ≤ 16 * 2 ^ ((ℓ + 15) / 16) + ℓ + 14`. -/
theorem buildY16Word_cycComplexity_le (m ℓ : Nat) (bits : List Bool)
    (hb : bits.length = m / 16) (hℓ : 1 ≤ ℓ) :
    cycComplexity (buildY16Word m bits) ℓ ≤ 16 * 2 ^ ((ℓ + 15) / 16) + ℓ + 14 := by
  let e := buildY16Word m bits
  have he_len : e.length = m := buildY16Word_length m bits hb
  let K := m / 16
  by_cases hm16 : m < 16
  · have hle : cycComplexity e ℓ ≤ m := by simpa [he_len] using cycComplexity_le_length e ℓ
    dsimp [e] at hle
    have hpow : 1 ≤ 2 ^ ((ℓ + 15) / 16) := Nat.pow_pos (by decide)
    omega
  · by_cases hℓm : m ≤ ℓ
    · have hle : cycComplexity e ℓ ≤ m := by simpa [he_len] using cycComplexity_le_length e ℓ
      dsimp [e] at hle
      have hpow : 1 ≤ 2 ^ ((ℓ + 15) / 16) := Nat.pow_pos (by decide)
      omega
    · have h16m : 16 ≤ m := by omega
      have hℓ_lt : ℓ < m := by omega
      let q := (ℓ + 15) / 16
      let winFromPair : Nat → List Bool → List Bool := fun rem mask =>
        (List.range ℓ).map fun i =>
          if (rem + i) % 16 = 14 then
            let d := if rem ≤ 14 then (rem + i) / 16 else (rem + i) / 16 - 1
            mask[d]?.getD false
          else Y16_U0[(rem + i) % 16]'(Nat.mod_lt _ (by decide))
      let goodCand := (List.range 16).flatMap fun rem => (allBoolLists q).map (winFromPair rem)
      let seamBase := if ℓ ≤ 16 * K + 1 then 16 * K + 1 - ℓ else 0
      let badCand := (List.range (ℓ + 14)).map fun t => cyclicWindow e ℓ (seamBase + t)
      let cand := goodCand ++ badCand
      have hgood_len : goodCand.length = 16 * 2 ^ q := by
        have hlen_fm : ∀ (xs : List Nat) (f : Nat → List (List Bool)) (B : Nat),
            (∀ x ∈ xs, (f x).length = B) → (xs.flatMap f).length = xs.length * B := by
          intro xs f B hB
          induction xs with
          | nil => simp
          | cons x xs ih =>
            simp only [List.flatMap_cons, List.length_append, List.length_cons]
            rw [hB x (List.mem_cons_self _ _), ih (fun z hz => hB z (List.mem_cons_of_mem _ hz)),
                Nat.succ_mul, Nat.add_comm]
        dsimp [goodCand]
        rw [hlen_fm _ _ (2 ^ q) (fun _ _ => by rw [List.length_map, allBoolLists_length]), List.length_range]
      have hcand_len : cand.length ≤ 16 * 2 ^ q + ℓ + 14 := by
        dsimp [cand]; rw [List.length_append, hgood_len]
        dsimp [badCand]; rw [List.length_map, List.length_range]; omega
      have hinv := dedupWords_invariants (cyclicWindows e ℓ)
      have hsub : ∀ z ∈ dedupWords (cyclicWindows e ℓ), z ∈ cand := by
        intro z hz
        rcases List.mem_map.mp ((hinv.2 z).mp hz) with ⟨s, hs_mem, rfl⟩
        have hs : s < m := by rw [he_len] at hs_mem; exact List.mem_range.mp hs_mem
        by_cases hgood : s + ℓ ≤ 16 * K
        · apply List.mem_append_left
          apply List.mem_flatMap.mpr
          let rem := s % 16
          let b0 := if rem ≤ 14 then s / 16 else s / 16 + 1
          let mask := (List.range q).map fun t => bits[b0 + t]?.getD false
          refine ⟨rem, List.mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
          apply List.mem_map.mpr
          refine ⟨mask, (allBoolLists_mem_iff q mask).mpr (by simp [mask]), ?_⟩
          apply List.ext_getElem
          · simp [winFromPair, cyclicWindow, List.length_take, rotL_length, he_len]; omega
          · intro i hi1 hi2
            simp only [winFromPair, List.length_map, List.length_range] at hi1
            simp only [winFromPair, List.getElem_map, List.getElem_range]
            have hiℓ : i < ℓ := hi1
            dsimp [cyclicWindow]
            rw [List.getElem_take, rotL_getElem s e i (by rw [rotL_length, he_len]; omega)]
            have hidx_eq : (s + i) % e.length = s + i := by
              rw [he_len]; exact Nat.mod_eq_of_lt (by omega)
            have hge_eq : e[(s + i) % e.length]'(Nat.mod_lt _ (by rw [he_len]; omega)) = e[s + i]'(by rw [he_len]; omega) := by
              congr 1
            rw [hge_eq]
            rw [buildY16Word_getElem_lt m bits hb (s + i) (by omega)]
            have hmod_eq : (s + i) % 16 = (rem + i) % 16 := by
              dsimp [rem]; rw [Nat.add_mod s i 16, Nat.add_mod (s % 16) i 16, Nat.mod_mod]
            by_cases h14 : (rem + i) % 16 = 14
            · have h14' : (s + i) % 16 = 14 := by omega
              simp only [h14, h14', ↓reduceIte]
              have hs_eq : s = 16 * (s / 16) + rem := by have := Nat.div_add_mod s 16; omega
              have hsi_eq : s + i = 16 * ((s + i) / 16) + 14 := by
                have := Nat.div_add_mod (s + i) 16; rw [← hmod_eq] at h14; omega
              have hd_lt : (if rem ≤ 14 then (rem + i) / 16 else (rem + i) / 16 - 1) < q ∧
                  (s + i) / 16 = b0 + (if rem ≤ 14 then (rem + i) / 16 else (rem + i) / 16 - 1) := by
                have hrem_lt : rem < 16 := Nat.mod_lt _ (by decide)
                have hsi_div : (s + i) / 16 = s / 16 + (rem + i) / 16 := by
                  have h1 : s + i = (rem + i) + (s / 16) * 16 := by omega
                  rw [h1, Nat.add_mul_div_right _ _ (by decide : 0 < 16), Nat.add_comm]
                by_cases hle14 : rem ≤ 14
                · have hdiv_lt : (rem + i) / 16 < q := by
                    dsimp [q]
                    have h14r : (rem + i) % 16 = 14 := by omega
                    have hdm := Nat.div_add_mod (rem + i) 16
                    omega
                  simp only [hle14, ↓reduceIte, b0, hsi_div]; exact ⟨hdiv_lt, trivial⟩
                · have hrem15 : rem = 15 := by omega
                  have hi_pos : 1 ≤ (rem + i) / 16 := by
                    apply Classical.byContradiction; intro h0
                    have : (rem + i) / 16 = 0 := by omega
                    have : rem + i < 16 := by
                      have := Nat.div_add_mod (rem + i) 16; omega
                    omega
                  have hdiv_lt : (rem + i) / 16 - 1 < q := by
                    dsimp [q]
                    have : (rem + i) / 16 - 1 ≤ (15 + (ℓ - 1)) / 16 - 1 := by
                      have := nat_div_le_div_right_s21f (c := 16) (by omega : rem + i ≤ 15 + (ℓ - 1))
                      omega
                    omega
                  simp only [hle14, ↓reduceIte, b0, hsi_div]
                  exact ⟨hdiv_lt, by omega⟩
              let d := if rem ≤ 14 then (rem + i) / 16 else (rem + i) / 16 - 1
              have hmask_get : mask[d]?.getD false = bits[b0 + d]'(by rw [hb]; omega) := by
                have hdl : d < mask.length := by simp [mask]; exact hd_lt.1
                rw [List.getElem?_eq_getElem hdl, Option.getD_some]
                simp only [mask, List.getElem_map, List.getElem_range]
                rw [List.getElem?_eq_getElem (by rw [hb]; omega), Option.getD_some]
              rw [hmask_get]
              congr 1; exact hd_lt.2.symm
            · have h14' : (s + i) % 16 ≠ 14 := by omega
              simp only [h14, h14', ↓reduceIte]
              congr 1; exact hmod_eq.symm
        · apply List.mem_append_right
          apply List.mem_map.mpr
          have hm_le : m ≤ 16 * K + 15 := by dsimp [K]; omega
          refine ⟨s - seamBase, List.mem_range.mpr (by dsimp [seamBase]; split <;> omega), ?_⟩
          have hs_eq : seamBase + (s - seamBase) = s := by dsimp [seamBase]; split <;> omega
          rw [hs_eq]
      exact Nat.le_trans (nodup_length_le_of_subset _ cand hinv.1 hsub) hcand_len

private theorem largeN_famA_Y16_L_bounds_s21f (N r L : Nat) (hr : 1214 ≤ r) (hrN : r < N)
    (h3lt2 : 3 ^ r < 2 ^ N) (hL_eq : L = bitLen (9 * r)) :
    1 ≤ L ∧ L ≤ N ∧ 9 * r < 2 ^ L ∧
    let ell := Nat.min (Nat.min r (N - r)) ((L * Nat.min r (N - r) + N - 1) / N + 1)
    (L + 3) * (16 * 2 ^ ((ell + 15) / 16) + ell + 14) < N := by
  have hgr := growth_lower_1054_665_s21f N r (by omega) h3lt2
  have hN1925 : 1925 ≤ N := by omega
  have h9r_pos : 1 ≤ 9 * r := by omega
  have hbs := (bitLen_spec (9 * r)).2 h9r_pos
  have hL14 : 14 ≤ L := by
    apply Classical.byContradiction; intro hlt
    have hL13 : L ≤ 13 := by omega
    have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hL13
    have h1 : 9 * r < 2 ^ L := by rw [hL_eq]; exact hbs.2
    have : 9 * r < 2 ^ 13 := Nat.lt_of_lt_of_le h1 hpow
    omega
  let m := Nat.min r (N - r)
  have hm_half : 2 * m ≤ N := by
    have h1 : m ≤ r := Nat.min_le_left r (N - r)
    have h2 : m ≤ N - r := Nat.min_le_right r (N - r)
    omega
  have hell_le : Nat.min m ((L * m + N - 1) / N + 1) ≤ L / 2 + 2 := by
    apply Nat.le_trans (Nat.min_le_right _ _)
    have hdiv : (L * m + N - 1) / N ≤ L / 2 + 1 := by
      apply ceil_mul_m_le_s21f (by omega)
      have hmul : L * (2 * m) ≤ L * N := Nat.mul_le_mul_left L hm_half
      have hLN_mul : L * N ≤ (2 * (L / 2) + 2) * N := Nat.mul_le_mul_right N (by omega)
      have h1 : 2 * (L * m) = L * (2 * m) := by ac_rfl
      have h2 : 2 * ((L / 2 + 1) * N) = (2 * (L / 2) + 2) * N := by rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
      have h_two : 2 * (L * m) ≤ 2 * ((L / 2 + 1) * N) := by omega
      exact Nat.le_of_mul_le_mul_left h_two (by decide)
    omega
  have hq_le : (Nat.min m ((L * m + N - 1) / N + 1) + 15) / 16 ≤ (L + 34) / 32 := by
    have : Nat.min m ((L * m + N - 1) / N + 1) + 15 ≤ L / 2 + 17 := by omega
    have h1 := nat_div_le_div_right_s21f (c := 16) this
    have h2 : (L / 2 + 17) / 16 = (L + 34) / 32 := by omega
    omega
  have hbound_lt : (L + 3) * (16 * 2 ^ ((L + 34) / 32) + (L / 2 + 2) + 14) < N := by
    by_cases hL23 : L ≤ 23
    · have hq1 : (L + 34) / 32 = 1 := by omega
      rw [hq1]
      have h1 : L + 3 ≤ 26 := by omega
      have h2 : 16 * 2 ^ 1 + (L / 2 + 2) + 14 ≤ 60 := by omega
      have : (L + 3) * (16 * 2 ^ 1 + (L / 2 + 2) + 14) ≤ 26 * 60 := Nat.mul_le_mul h1 h2
      omega
    · have hL24 : 24 ≤ L := by omega
      have hpoly : ∀ k, 24 ≤ k → 9 * ((k + 3) * (16 * 2 ^ ((k + 34) / 32) + k / 2 + 16)) < 2 ^ (k - 1) := by
        intro k hk
        have hstep2 : ∀ m, 24 ≤ m →
            9 * ((m + 3) * (16 * 2 ^ ((m + 34) / 32) + m / 2 + 16)) < 2 ^ (m - 1) →
            9 * ((m + 2 + 3) * (16 * 2 ^ ((m + 2 + 34) / 32) + (m + 2) / 2 + 16)) < 2 ^ (m + 2 - 1) := by
          intro m hm hih
          have hdiv : (m + 2 + 34) / 32 ≤ (m + 34) / 32 + 1 := by omega
          have hpow : 2 ^ ((m + 2 + 34) / 32) ≤ 2 * 2 ^ ((m + 34) / 32) := by
            have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hdiv
            rwa [Nat.pow_succ, Nat.mul_comm] at this
          have hpow2 : 2 ^ (m + 2 - 1) = 4 * 2 ^ (m - 1) := by
            have : m + 2 - 1 = (m - 1) + 2 := by omega
            rw [this, Nat.pow_add, show (2 ^ 2 : Nat) = 4 by decide, Nat.mul_comm]
          have hm1 : m + 2 + 3 ≤ 2 * (m + 3) := by omega
          have hm2 : 16 * 2 ^ ((m + 2 + 34) / 32) + (m + 2) / 2 + 16 ≤ 2 * (16 * 2 ^ ((m + 34) / 32) + m / 2 + 16) := by
            omega
          have hprod := Nat.mul_le_mul hm1 hm2
          have ha : (2 * (m + 3)) * (2 * (16 * 2 ^ ((m + 34) / 32) + m / 2 + 16)) =
              4 * ((m + 3) * (16 * 2 ^ ((m + 34) / 32) + m / 2 + 16)) := by
            rw [Nat.mul_assoc 2 (m + 3), Nat.mul_left_comm (m + 3) 2, ← Nat.mul_assoc 2 2]
          rw [ha] at hprod
          rw [hpow2]; omega
        have hpair : ∀ n, (9 * ((2 * n + 24 + 3) * (16 * 2 ^ ((2 * n + 24 + 34) / 32) + (2 * n + 24) / 2 + 16)) < 2 ^ (2 * n + 24 - 1)) ∧
            (9 * ((2 * n + 25 + 3) * (16 * 2 ^ ((2 * n + 25 + 34) / 32) + (2 * n + 25) / 2 + 16)) < 2 ^ (2 * n + 25 - 1)) := by
          intro n
          induction n with
          | zero => exact ⟨by decide, by decide⟩
          | succ n ihn =>
            have h1 := hstep2 (2 * n + 24) (by omega) ihn.1
            have h2 := hstep2 (2 * n + 25) (by omega) ihn.2
            have hi1 : 2 * (n + 1) + 24 = 2 * n + 24 + 2 := by omega
            have hi2 : 2 * (n + 1) + 25 = 2 * n + 25 + 2 := by omega
            exact ⟨by rw [hi1]; exact h1, by rw [hi2]; exact h2⟩
        rcases nat_even_or_odd_s21f (k - 24) with ⟨n, hn⟩ | ⟨n, hn⟩
        · have hk_eq : k = 2 * n + 24 := by omega
          rw [hk_eq]; exact (hpair n).1
        · have hk_eq : k = 2 * n + 25 := by omega
          rw [hk_eq]; exact (hpair n).2
      have h1 := hpoly L hL24
      have h2 : 2 ^ (L - 1) ≤ 9 * r := by rw [hL_eq]; exact hbs.1
      have hlt_r : (L + 3) * (16 * 2 ^ ((L + 34) / 32) + L / 2 + 16) < r := by
        have h9 : 9 * ((L + 3) * (16 * 2 ^ ((L + 34) / 32) + L / 2 + 16)) < 9 * r := Nat.lt_of_lt_of_le h1 h2
        omega
      have heq_rhs : 16 * 2 ^ ((L + 34) / 32) + (L / 2 + 2) + 14 = 16 * 2 ^ ((L + 34) / 32) + L / 2 + 16 := by omega
      rw [heq_rhs]
      exact Nat.lt_trans hlt_r hrN
  have hprod_le : (L + 3) * (16 * 2 ^ ((Nat.min m ((L * m + N - 1) / N + 1) + 15) / 16) +
      Nat.min m ((L * m + N - 1) / N + 1) + 14) ≤ (L + 3) * (16 * 2 ^ ((L + 34) / 32) + (L / 2 + 2) + 14) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by decide) hq_le)) hell_le) (Nat.le_refl _))
  have hlt_N := Nat.lt_of_le_of_lt hprod_le hbound_lt
  have hL_le_N : L ≤ N := by
    have h1 : L ≤ L + 3 := by omega
    have h2 : L + 3 ≤ (L + 3) * (16 * 2 ^ ((Nat.min m ((L * m + N - 1) / N + 1) + 15) / 16) +
        Nat.min m ((L * m + N - 1) / N + 1) + 14) := Nat.le_mul_of_pos_right _ (by omega)
    exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_of_lt hlt_N))
  refine ⟨by omega, hL_le_N, ?_, hlt_N⟩
  rw [hL_eq]; exact hbs.2

private theorem tier1_pw_famA_Y16_L_bounds_s21f (N r : Nat) (hr : 1214 ≤ r) (hr_lt : r < 623217985)
    (hrN : r < N) (h3lt2 : 3 ^ r < 2 ^ N) :
    ∃ L : Nat, 1 ≤ L ∧ L ≤ N ∧ (F_tier1_pw r + 1) * r * 9 < 2 ^ (L + 1) ∧
      (2 * 3 ^ r ≤ 2 ^ N ∨
        let ell := Nat.min (Nat.min r (N - r)) ((L * Nat.min r (N - r) + N - 1) / N + 1)
        (L + 3) * (16 * 2 ^ ((ell + 15) / 16) + ell + 14) < N) := by
  have hN_pos : 1 ≤ N := by omega
  have hgr := growth_lower_1054_665_s21f N r (by omega) h3lt2
  by_cases h23 : 2 * 3 ^ r ≤ 2 ^ N
  · obtain ⟨L, hL1, hLN, hL_bd, hcomp⟩ := tier1_pw_famA_P7_L_bounds_s21f N r (by omega) hr_lt hrN h3lt2
    exact ⟨L, hL1, hLN, hL_bd, Or.inl h23⟩
  · have hcb := critical_band_upper_485_306_s21f N r hN_pos (by omega)
    let m := Nat.min r (N - r)
    have hm_le : m ≤ N - r := Nat.min_le_right r (N - r)
    have hm_cb : 485 * m < 179 * N + 306 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 485 hm_le) hcb.2
    have hhelper : ∀ L Nmin B : Nat, Nmin ≤ N →
        L * 179 * Nmin + L * 306 ≤ B * 485 * Nmin →
        (L + 3) * (16 * 2 ^ ((B + 1 + 15) / 16) + (B + 1) + 14) < Nmin →
        1 ≤ L →
        (L + 3) * (16 * 2 ^ ((Nat.min m ((L * m + N - 1) / N + 1) + 15) / 16) +
          Nat.min m ((L * m + N - 1) / N + 1) + 14) < N := by
      intro L Nmin B hNmin hmul hprod hL1
      have h1 : 485 * (L * m) ≤ L * 179 * N + L * 306 := by
        have hlt := Nat.mul_lt_mul_of_pos_left hm_cb (by omega : 0 < L)
        rw [Nat.mul_add] at hlt
        have ha1 : 485 * (L * m) = L * (485 * m) := by ac_rfl
        have ha2 : L * (179 * N) = L * 179 * N := by ac_rfl
        omega
      have h2 : L * 179 * Nmin ≤ B * 485 * Nmin := Nat.le_trans (Nat.le_add_right _ _) hmul
      have h3 : L * 179 ≤ B * 485 := nat_le_of_mul_le_mul_right_s21f h2 (by omega : 0 < Nmin)
      have hdiff_mul : (B * 485 - L * 179) * Nmin ≤ (B * 485 - L * 179) * N := Nat.mul_le_mul_left _ hNmin
      have hsub1 : (B * 485 - L * 179) * Nmin = B * 485 * Nmin - L * 179 * Nmin := Nat.mul_sub_right_distrib _ _ _
      have hsub2 : (B * 485 - L * 179) * N = B * 485 * N - L * 179 * N := Nat.mul_sub_right_distrib _ _ _
      have hle_BN : L * 179 * N ≤ B * 485 * N := Nat.mul_le_mul_right N h3
      have h4 : 485 * (L * m) ≤ 485 * (B * N) := by
        have ha3 : B * 485 * N = 485 * (B * N) := by ac_rfl
        omega
      have hdiv : (L * m + N - 1) / N ≤ B := ceil_mul_m_le_s21f hN_pos (Nat.le_of_mul_le_mul_left h4 (by decide))
      have hell : Nat.min m ((L * m + N - 1) / N + 1) ≤ B + 1 := Nat.le_trans (Nat.min_le_right _ _) (by omega)
      have hq_le : (Nat.min m ((L * m + N - 1) / N + 1) + 15) / 16 ≤ (B + 1 + 15) / 16 :=
        nat_div_le_div_right_s21f (by omega)
      have hp_le : (L + 3) * (16 * 2 ^ ((Nat.min m ((L * m + N - 1) / N + 1) + 15) / 16) +
          Nat.min m ((L * m + N - 1) / N + 1) + 14) ≤ (L + 3) * (16 * 2 ^ ((B + 1 + 15) / 16) + (B + 1) + 14) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by decide) hq_le)) hell) (Nat.le_refl _))
      exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hp_le hprod) hNmin
    by_cases hr3 : r < 1636
    · have hF : F_tier1_pw r = 1022 := by
        unfold F_tier1_pw
        simp only [show ¬(r < 2) by omega, ↓reduceIte, show ¬(r < 94) by omega, show ¬(r < 971) by omega, hr3]
      have hL_bd : (F_tier1_pw r + 1) * r * 9 < 2 ^ (23 + 1) := by
        rw [hF]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 9 (Nat.mul_le_mul_left _ (by omega : r ≤ 1635))) (by decide)
      exact ⟨23, by decide, by omega, hL_bd, Or.inr (hhelper 23 1925 9 (by omega) (by decide) (by decide) (by decide))⟩
    · by_cases hr4 : r < 47468
      · have hF : F_tier1_pw r = 59362 := by
          unfold F_tier1_pw
          simp only [show ¬(r < 2) by omega, ↓reduceIte, show ¬(r < 94) by omega, show ¬(r < 971) by omega, hr3, hr4]
        have hL_bd : (F_tier1_pw r + 1) * r * 9 < 2 ^ (34 + 1) := by
          rw [hF]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 9 (Nat.mul_le_mul_left _ (by omega : r ≤ 47467))) (by decide)
        exact ⟨34, by decide, by omega, hL_bd, Or.inr (hhelper 34 2593 13 (by omega) (by decide) (by decide) (by decide))⟩
      · by_cases hr5 : r < 10781274
        · have hF : F_tier1_pw r = 15502073 := by
            unfold F_tier1_pw
            simp only [show ¬(r < 2) by omega, ↓reduceIte, show ¬(r < 94) by omega, show ¬(r < 971) by omega, hr3, hr4, hr5]
          have hL_bd : (F_tier1_pw r + 1) * r * 9 < 2 ^ (50 + 1) := by
            rw [hF]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 9 (Nat.mul_le_mul_left _ (by omega : r ≤ 10781273))) (by decide)
          exact ⟨50, by decide, by omega, hL_bd, Or.inr (hhelper 50 75235 19 (by omega) (by decide) (by decide) (by decide))⟩
        · by_cases hr6 : r < 64497107
          · have hF : F_tier1_pw r = 81920325 := by
              unfold F_tier1_pw
              simp only [show ¬(r < 2) by omega, ↓reduceIte, show ¬(r < 94) by omega, show ¬(r < 971) by omega, hr3, hr4, hr5, hr6]
            have hL_bd : (F_tier1_pw r + 1) * r * 9 < 2 ^ (55 + 1) := by
              rw [hF]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 9 (Nat.mul_le_mul_left _ (by omega : r ≤ 64497106))) (by decide)
            exact ⟨55, by decide, by omega, hL_bd, Or.inr (hhelper 55 17087914 21 (by omega) (by decide) (by decide) (by decide))⟩
          · have hF : F_tier1_pw r = 9447915811 := by
              unfold F_tier1_pw
              simp only [show ¬(r < 2) by omega, ↓reduceIte, show ¬(r < 94) by omega, show ¬(r < 971) by omega, hr3, hr4, hr5, hr6, hr_lt]
            have hL_bd : (F_tier1_pw r + 1) * r * 9 < 2 ^ (65 + 1) := by
              rw [hF]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 9 (Nat.mul_le_mul_left _ (by omega : r ≤ 623217984))) (by decide)
            have hNmin6 : 102225490 ≤ N := by
              have hr64 : 64497107 ≤ r := by omega
              have : 1054 * 64497107 < 665 * N := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 1054 hr64) hgr
              omega
            exact ⟨65, by decide, by omega, hL_bd, Or.inr (hhelper 65 102225490 24 hNmin6 (by decide) (by decide) (by decide))⟩

private theorem tier1_unif_famA_Y16_L_bounds_s21f (N r : Nat) (hr : 4731 ≤ r)
    (hrN : r < N) (h3lt2 : 3 ^ r < 2 ^ N) :
    ∃ L : Nat, 1 ≤ L ∧ L ≤ N ∧ 4723957906 * r * 9 < 2 ^ L ∧
      (2 * 3 ^ r ≤ 2 ^ N ∨
        let ell := Nat.min (Nat.min r (N - r)) ((L * Nat.min r (N - r) + N - 1) / N + 1)
        (L + 3) * (16 * 2 ^ ((ell + 15) / 16) + ell + 14) < N) := by
  have hN_pos : 1 ≤ N := by omega
  have hgr := growth_lower_1054_665_s21f N r (by omega) h3lt2
  by_cases h23 : 2 * 3 ^ r ≤ 2 ^ N
  · obtain ⟨L, hL1, hLN, hL_bd, _⟩ := tier1_unif_famA_P7_L_bounds_s21f N r (by omega) hrN h3lt2
    exact ⟨L, hL1, hLN, hL_bd, Or.inl h23⟩
  · have hcb := critical_band_upper_485_306_s21f N r hN_pos (by omega)
    let m := Nat.min r (N - r)
    have hm_le : m ≤ N - r := Nat.min_le_right r (N - r)
    have hm_cb : 485 * m < 179 * N + 306 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 485 hm_le) hcb.2
    have hhelper : ∀ L Nmin B : Nat, Nmin ≤ N →
        L * 179 * Nmin + L * 306 ≤ B * 485 * Nmin →
        (L + 3) * (16 * 2 ^ ((B + 1 + 15) / 16) + (B + 1) + 14) < Nmin →
        1 ≤ L →
        (L + 3) * (16 * 2 ^ ((Nat.min m ((L * m + N - 1) / N + 1) + 15) / 16) +
          Nat.min m ((L * m + N - 1) / N + 1) + 14) < N := by
      intro L Nmin B hNmin hmul hprod hL1
      have h1 : 485 * (L * m) ≤ L * 179 * N + L * 306 := by
        have hlt := Nat.mul_lt_mul_of_pos_left hm_cb (by omega : 0 < L)
        rw [Nat.mul_add] at hlt
        have ha1 : 485 * (L * m) = L * (485 * m) := by ac_rfl
        have ha2 : L * (179 * N) = L * 179 * N := by ac_rfl
        omega
      have h2 : L * 179 * Nmin ≤ B * 485 * Nmin := Nat.le_trans (Nat.le_add_right _ _) hmul
      have h3 : L * 179 ≤ B * 485 := nat_le_of_mul_le_mul_right_s21f h2 (by omega : 0 < Nmin)
      have hdiff_mul : (B * 485 - L * 179) * Nmin ≤ (B * 485 - L * 179) * N := Nat.mul_le_mul_left _ hNmin
      have hsub1 : (B * 485 - L * 179) * Nmin = B * 485 * Nmin - L * 179 * Nmin := Nat.mul_sub_right_distrib _ _ _
      have hsub2 : (B * 485 - L * 179) * N = B * 485 * N - L * 179 * N := Nat.mul_sub_right_distrib _ _ _
      have hle_BN : L * 179 * N ≤ B * 485 * N := Nat.mul_le_mul_right N h3
      have h4 : 485 * (L * m) ≤ 485 * (B * N) := by
        have ha3 : B * 485 * N = 485 * (B * N) := by ac_rfl
        omega
      have hdiv : (L * m + N - 1) / N ≤ B := ceil_mul_m_le_s21f hN_pos (Nat.le_of_mul_le_mul_left h4 (by decide))
      have hell : Nat.min m ((L * m + N - 1) / N + 1) ≤ B + 1 := Nat.le_trans (Nat.min_le_right _ _) (by omega)
      have hq_le : (Nat.min m ((L * m + N - 1) / N + 1) + 15) / 16 ≤ (B + 1 + 15) / 16 :=
        nat_div_le_div_right_s21f (by omega)
      have hp_le : (L + 3) * (16 * 2 ^ ((Nat.min m ((L * m + N - 1) / N + 1) + 15) / 16) +
          Nat.min m ((L * m + N - 1) / N + 1) + 14) ≤ (L + 3) * (16 * 2 ^ ((B + 1 + 15) / 16) + (B + 1) + 14) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by decide) hq_le)) hell) (Nat.le_refl _))
      exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hp_le hprod) hNmin
    by_cases hr1 : r ≤ 6620
    · have hL_bd : 4723957906 * r * 9 < 2 ^ 48 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 9 (Nat.mul_le_mul_left _ hr1)) (by decide)
      exact ⟨48, by decide, by omega, hL_bd, Or.inr (hhelper 48 7499 19 (by omega) (by decide) (by decide) (by decide))⟩
    · by_cases hr2 : r ≤ 13241
      · have hL_bd : 4723957906 * r * 9 < 2 ^ 49 :=
          Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 9 (Nat.mul_le_mul_left _ hr2)) (by decide)
        exact ⟨49, by decide, by omega, hL_bd, Or.inr (hhelper 49 10495 19 (by omega) (by decide) (by decide) (by decide))⟩
      · by_cases hr3 : r ≤ 52964
        · have hL_bd : 4723957906 * r * 9 < 2 ^ 51 :=
            Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 9 (Nat.mul_le_mul_left _ hr3)) (by decide)
          exact ⟨51, by decide, by omega, hL_bd, Or.inr (hhelper 51 20989 20 (by omega) (by decide) (by decide) (by decide))⟩
        · have hr52965 : 52965 ≤ r := by omega
          let L := bitLen (4723957906 * r * 9)
          have hbs := (bitLen_spec (4723957906 * r * 9)).2 (by omega)
          have hL52 : 52 ≤ L := by
            apply Classical.byContradiction; intro hlt
            have hL51 : L ≤ 51 := by omega
            have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hL51
            have h1 : 2 ^ 51 < 4723957906 * 52965 * 9 := by decide
            have h2 : 4723957906 * 52965 * 9 ≤ 4723957906 * r * 9 :=
              Nat.mul_le_mul_right 9 (Nat.mul_le_mul_left _ hr52965)
            exact absurd (Nat.lt_trans (Nat.lt_of_le_of_lt hpow h1) (Nat.lt_of_le_of_lt h2 hbs.2)) (Nat.lt_irrefl _)
          have hpow_r : 2 ^ (L - 37) < r := by
            have hbd : 4723957906 * r * 9 < 2 ^ 36 * r := by
              have : 4723957906 * 9 < 2 ^ 36 := by decide
              have ha : 4723957906 * r * 9 = (4723957906 * 9) * r := by ac_rfl
              rw [ha]; exact Nat.mul_lt_mul_of_pos_right this (by omega)
            have h1 : 2 ^ (L - 1) < 2 ^ 36 * r := Nat.lt_of_le_of_lt hbs.1 hbd
            have h2 : 2 ^ (L - 1) = 2 ^ 36 * 2 ^ (L - 37) := by
              rw [← Nat.pow_add]; congr 1; omega
            rw [h2] at h1
            exact Nat.lt_of_mul_lt_mul_left h1
          have hpoly : ∀ k, 52 ≤ k → (k + 3) * (16 * 2 ^ ((k + 34) / 32) + k / 2 + 16) < 2 ^ (k - 37) := by
            intro k hk
            have hstep2 : ∀ m, 52 ≤ m →
                (m + 3) * (16 * 2 ^ ((m + 34) / 32) + m / 2 + 16) < 2 ^ (m - 37) →
                (m + 2 + 3) * (16 * 2 ^ ((m + 2 + 34) / 32) + (m + 2) / 2 + 16) < 2 ^ (m + 2 - 37) := by
              intro m hm hih
              have hdiv : (m + 2 + 34) / 32 ≤ (m + 34) / 32 + 1 := by omega
              have hpow : 2 ^ ((m + 2 + 34) / 32) ≤ 2 * 2 ^ ((m + 34) / 32) := by
                have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hdiv
                rwa [Nat.pow_succ, Nat.mul_comm] at this
              have hpow2 : 2 ^ (m + 2 - 37) = 4 * 2 ^ (m - 37) := by
                have : m + 2 - 37 = (m - 37) + 2 := by omega
                rw [this, Nat.pow_add, show (2 ^ 2 : Nat) = 4 by decide, Nat.mul_comm]
              have hm1 : m + 2 + 3 ≤ 2 * (m + 3) := by omega
              have hm2 : 16 * 2 ^ ((m + 2 + 34) / 32) + (m + 2) / 2 + 16 ≤ 2 * (16 * 2 ^ ((m + 34) / 32) + m / 2 + 16) := by
                omega
              have hprod := Nat.mul_le_mul hm1 hm2
              have ha : (2 * (m + 3)) * (2 * (16 * 2 ^ ((m + 34) / 32) + m / 2 + 16)) =
                  4 * ((m + 3) * (16 * 2 ^ ((m + 34) / 32) + m / 2 + 16)) := by
                rw [Nat.mul_assoc 2 (m + 3), Nat.mul_left_comm (m + 3) 2, ← Nat.mul_assoc 2 2]
              rw [ha] at hprod
              rw [hpow2]; omega
            have hpair : ∀ n, ((2 * n + 52 + 3) * (16 * 2 ^ ((2 * n + 52 + 34) / 32) + (2 * n + 52) / 2 + 16) < 2 ^ (2 * n + 52 - 37)) ∧
                ((2 * n + 53 + 3) * (16 * 2 ^ ((2 * n + 53 + 34) / 32) + (2 * n + 53) / 2 + 16) < 2 ^ (2 * n + 53 - 37)) := by
              intro n
              induction n with
              | zero => exact ⟨by decide, by decide⟩
              | succ n ihn =>
                have h1 := hstep2 (2 * n + 52) (by omega) ihn.1
                have h2 := hstep2 (2 * n + 53) (by omega) ihn.2
                have hi1 : 2 * (n + 1) + 52 = 2 * n + 52 + 2 := by omega
                have hi2 : 2 * (n + 1) + 53 = 2 * n + 53 + 2 := by omega
                exact ⟨by rw [hi1]; exact h1, by rw [hi2]; exact h2⟩
            rcases nat_even_or_odd_s21f (k - 52) with ⟨n, hn⟩ | ⟨n, hn⟩
            · have hk_eq : k = 2 * n + 52 := by omega
              rw [hk_eq]; exact (hpair n).1
            · have hk_eq : k = 2 * n + 53 := by omega
              rw [hk_eq]; exact (hpair n).2
          have hq := hpoly L hL52
          have hell : Nat.min m ((L * m + N - 1) / N + 1) ≤ L / 2 + 2 := by
            apply Nat.le_trans (Nat.min_le_right _ _)
            have hm_half : 2 * m ≤ N := by
              have h1 := Nat.min_le_left r (N - r); have h2 := Nat.min_le_right r (N - r); omega
            have hdiv : (L * m + N - 1) / N ≤ L / 2 + 1 := by
              apply ceil_mul_m_le_s21f hN_pos
              have hmul : L * (2 * m) ≤ L * N := Nat.mul_le_mul_left L hm_half
              have hLN_mul : L * N ≤ (2 * (L / 2) + 2) * N := Nat.mul_le_mul_right N (by omega)
              have h1 : 2 * (L * m) = L * (2 * m) := by ac_rfl
              have h2 : 2 * ((L / 2 + 1) * N) = (2 * (L / 2) + 2) * N := by rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
              have h_two : 2 * (L * m) ≤ 2 * ((L / 2 + 1) * N) := by omega
              exact Nat.le_of_mul_le_mul_left h_two (by decide)
            omega
          have hq_le : (Nat.min m ((L * m + N - 1) / N + 1) + 15) / 16 ≤ (L + 34) / 32 := by
            have : Nat.min m ((L * m + N - 1) / N + 1) + 15 ≤ L / 2 + 17 := by omega
            have h1 := nat_div_le_div_right_s21f (c := 16) this
            have h2 : (L / 2 + 17) / 16 = (L + 34) / 32 := by omega
            omega
          have hprod_le : (L + 3) * (16 * 2 ^ ((Nat.min m ((L * m + N - 1) / N + 1) + 15) / 16) +
              Nat.min m ((L * m + N - 1) / N + 1) + 14) ≤ (L + 3) * (16 * 2 ^ ((L + 34) / 32) + L / 2 + 16) := by
            have hp := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hq_le)
            exact Nat.mul_le_mul_left _ (by omega)
          have hlt_N : (L + 3) * (16 * 2 ^ ((Nat.min m ((L * m + N - 1) / N + 1) + 15) / 16) +
              Nat.min m ((L * m + N - 1) / N + 1) + 14) < N :=
            Nat.lt_trans (Nat.lt_of_le_of_lt hprod_le hq) (Nat.lt_trans hpow_r hrN)
          have hL_le_N : L ≤ N := by
            have h1 : L ≤ L + 3 := by omega
            have h2 : L + 3 ≤ (L + 3) * (16 * 2 ^ ((Nat.min m ((L * m + N - 1) / N + 1) + 15) / 16) +
                Nat.min m ((L * m + N - 1) / N + 1) + 14) := Nat.le_mul_of_pos_right _ (by omega)
            exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_of_lt hlt_N))
          exact ⟨L, by omega, hL_le_N, hbs.2, Or.inr hlt_N⟩

private theorem tier2_y16_helper_s21f (N m L Lmax Nmin B : Nat)
    (hN_pos : 1 ≤ N) (hL_pos : 1 ≤ L) (hm_cb : 485 * m < 179 * N + 306)
    (hNmin : Nmin ≤ N) (hLL : L ≤ Lmax)
    (hmul : Lmax * 179 * Nmin + Lmax * 306 ≤ B * 485 * Nmin)
    (hprod : (Lmax + 3) * (16 * 2 ^ ((B + 1 + 15) / 16) + (B + 1) + 14) < Nmin) :
    (L + 3) * (16 * 2 ^ ((Nat.min m ((L * m + N - 1) / N + 1) + 15) / 16) +
      Nat.min m ((L * m + N - 1) / N + 1) + 14) < N := by
  have h1 : 485 * (L * m) ≤ Lmax * 179 * N + Lmax * 306 := by
    have hlt := Nat.mul_lt_mul_of_pos_left hm_cb (by omega : 0 < L)
    rw [Nat.mul_add] at hlt
    have ha1 : 485 * (L * m) = L * (485 * m) := by ac_rfl
    have hmul2 : L * (179 * N) ≤ Lmax * (179 * N) := Nat.mul_le_mul_right _ hLL
    have hmul3 : L * 306 ≤ Lmax * 306 := Nat.mul_le_mul_right _ hLL
    have ha2 : Lmax * (179 * N) = Lmax * 179 * N := by ac_rfl
    omega
  have h2 : Lmax * 179 * Nmin ≤ B * 485 * Nmin := by omega
  have h3 : Lmax * 179 ≤ B * 485 := nat_le_of_mul_le_mul_right_s21f h2 (by omega : 0 < Nmin)
  have hdiff_mul : (B * 485 - Lmax * 179) * Nmin ≤ (B * 485 - Lmax * 179) * N := Nat.mul_le_mul_left _ hNmin
  have hsub1 : (B * 485 - Lmax * 179) * Nmin = B * 485 * Nmin - Lmax * 179 * Nmin := Nat.mul_sub_right_distrib _ _ _
  have hsub2 : (B * 485 - Lmax * 179) * N = B * 485 * N - Lmax * 179 * N := Nat.mul_sub_right_distrib _ _ _
  have hle_BN : Lmax * 179 * N ≤ B * 485 * N := Nat.mul_le_mul_right N h3
  have h4 : 485 * (L * m) ≤ 485 * (B * N) := by
    have ha3 : B * 485 * N = 485 * (B * N) := by ac_rfl
    omega
  have hdiv : (L * m + N - 1) / N ≤ B := ceil_mul_m_le_s21f hN_pos (Nat.le_of_mul_le_mul_left h4 (by decide))
  have hell : Nat.min m ((L * m + N - 1) / N + 1) ≤ B + 1 := Nat.le_trans (Nat.min_le_right _ _) (by omega)
  have hq_le : (Nat.min m ((L * m + N - 1) / N + 1) + 15) / 16 ≤ (B + 1 + 15) / 16 :=
    nat_div_le_div_right_s21f (by omega)
  have hp_le : (L + 3) * (16 * 2 ^ ((Nat.min m ((L * m + N - 1) / N + 1) + 15) / 16) +
      Nat.min m ((L * m + N - 1) / N + 1) + 14) ≤ (Lmax + 3) * (16 * 2 ^ ((B + 1 + 15) / 16) + (B + 1) + 14) :=
    Nat.mul_le_mul (by omega) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by decide) hq_le)) hell) (Nat.le_refl _))
  exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hp_le hprod) hNmin

private theorem tier2_y16_lin_s21f (k : Nat) (hk : 24 ≤ k) : 15 * k + 13 ≤ 2 ^ (k - 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk23 : k = 23
    · subst hk23; decide
    · have := ih (by omega)
      have hp : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
        have : k + 1 - 1 = (k - 1) + 1 := by omega
        rw [this, Nat.pow_succ, Nat.mul_comm]
      rw [hp]; omega

private theorem tier2_y16_poly_s21f (k : Nat) (hk : 24 ≤ k) :
    (15 * k + 16) * (16 * 2 ^ ((2685 * k + 11057) / 7760) + (2685 * k + 2812) / 485 + 16) < 2 ^ (k - 1) := by
  have hstep3 : ∀ m, 24 ≤ m →
      (15 * m + 16) * (16 * 2 ^ ((2685 * m + 11057) / 7760) + (2685 * m + 2812) / 485 + 16) < 2 ^ (m - 1) →
      (15 * (m + 3) + 16) * (16 * 2 ^ ((2685 * (m + 3) + 11057) / 7760) + (2685 * (m + 3) + 2812) / 485 + 16) <
        2 ^ (m + 3 - 1) := by
    intro m hm hih
    have hdiv : (2685 * (m + 3) + 11057) / 7760 ≤ (2685 * m + 11057) / 7760 + 2 := by omega
    have hpow : 2 ^ ((2685 * (m + 3) + 11057) / 7760) ≤ 4 * 2 ^ ((2685 * m + 11057) / 7760) := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hdiv
      rwa [Nat.pow_add, show (2 ^ 2 : Nat) = 4 by decide, Nat.mul_comm _ 4] at this
    have hpow2 : 2 ^ (m + 3 - 1) = 8 * 2 ^ (m - 1) := by
      have : m + 3 - 1 = (m - 1) + 3 := by omega
      rw [this, Nat.pow_add, show (2 ^ 3 : Nat) = 8 by decide, Nat.mul_comm]
    have hm1 : 15 * (m + 3) + 16 ≤ 2 * (15 * m + 16) := by omega
    have hm2 : 16 * 2 ^ ((2685 * (m + 3) + 11057) / 7760) + (2685 * (m + 3) + 2812) / 485 + 16 ≤
        4 * (16 * 2 ^ ((2685 * m + 11057) / 7760) + (2685 * m + 2812) / 485 + 16) := by omega
    have hprod := Nat.mul_le_mul hm1 hm2
    have ha : (2 * (15 * m + 16)) * (4 * (16 * 2 ^ ((2685 * m + 11057) / 7760) + (2685 * m + 2812) / 485 + 16)) =
        8 * ((15 * m + 16) * (16 * 2 ^ ((2685 * m + 11057) / 7760) + (2685 * m + 2812) / 485 + 16)) := by
      rw [Nat.mul_assoc 2 (15 * m + 16), Nat.mul_left_comm (15 * m + 16) 4, ← Nat.mul_assoc 2 4]
    rw [ha] at hprod
    rw [hpow2]; omega
  have htrip : ∀ n,
      ((15 * (3 * n + 24) + 16) * (16 * 2 ^ ((2685 * (3 * n + 24) + 11057) / 7760) + (2685 * (3 * n + 24) + 2812) / 485 + 16) < 2 ^ (3 * n + 24 - 1)) ∧
      ((15 * (3 * n + 25) + 16) * (16 * 2 ^ ((2685 * (3 * n + 25) + 11057) / 7760) + (2685 * (3 * n + 25) + 2812) / 485 + 16) < 2 ^ (3 * n + 25 - 1)) ∧
      ((15 * (3 * n + 26) + 16) * (16 * 2 ^ ((2685 * (3 * n + 26) + 11057) / 7760) + (2685 * (3 * n + 26) + 2812) / 485 + 16) < 2 ^ (3 * n + 26 - 1)) := by
    intro n
    induction n with
    | zero => exact ⟨by decide, by decide, by decide⟩
    | succ n ihn =>
      have h1 := hstep3 (3 * n + 24) (by omega) ihn.1
      have h2 := hstep3 (3 * n + 25) (by omega) ihn.2.1
      have h3 := hstep3 (3 * n + 26) (by omega) ihn.2.2
      have hi1 : 3 * (n + 1) + 24 = 3 * n + 24 + 3 := by omega
      have hi2 : 3 * (n + 1) + 25 = 3 * n + 25 + 3 := by omega
      have hi3 : 3 * (n + 1) + 26 = 3 * n + 26 + 3 := by omega
      exact ⟨by rw [hi1]; exact h1, by rw [hi2]; exact h2, by rw [hi3]; exact h3⟩
  have hmod3 : (k - 24) % 3 = 0 ∨ (k - 24) % 3 = 1 ∨ (k - 24) % 3 = 2 := by omega
  rcases hmod3 with hm0 | hm1 | hm2
  · have hk_eq : k = 3 * ((k - 24) / 3) + 24 := by omega
    rw [hk_eq]; exact (htrip _).1
  · have hk_eq : k = 3 * ((k - 24) / 3) + 25 := by omega
    rw [hk_eq]; exact (htrip _).2.1
  · have hk_eq : k = 3 * ((k - 24) / 3) + 26 := by omega
    rw [hk_eq]; exact (htrip _).2.2

private theorem tier2_y16_case1_s21f (N r L m : Nat)
    (hrN : r < N) (hN_pos : 1 ≤ N) (hL_pos : 1 ≤ L) (hN2794174 : 2794174 ≤ N) (hN1 : N < 4194304)
    (hm_cb : 485 * m < 179 * N + 306)
    (hbit_bound : ∀ Lmax : Nat, 458 * r * N ^ 14 * 9 < 2 ^ Lmax → L ≤ Lmax) :
    L ≤ N ∧
    (L + 3) * (16 * 2 ^ ((Nat.min m ((L * m + N - 1) / N + 1) + 15) / 16) +
      Nat.min m ((L * m + N - 1) / N + 1) + 14) < N := by
  have hbd : 458 * r * N ^ 14 * 9 < 2 ^ 343 := by
    have h1 : 458 * r * N ^ 14 * 9 ≤ 4122 * 4194304 ^ 15 := by
      have hN15 : N ^ 15 ≤ 4194304 ^ 15 := Nat.pow_le_pow_left (by omega) 15
      have hr_N : r * N ^ 14 ≤ N * N ^ 14 := Nat.mul_le_mul_right _ (Nat.le_of_lt hrN)
      have hN15_eq : N ^ 15 = N * N ^ 14 := by rw [Nat.pow_succ, Nat.mul_comm]
      have hfold : 458 * r * N ^ 14 * 9 = 4122 * (r * N ^ 14) := by
        rw [show (4122 : Nat) = 9 * 458 from rfl]; ac_rfl
      rw [hfold]; exact Nat.mul_le_mul_left 4122 (Nat.le_trans hr_N (by rw [← hN15_eq]; exact hN15))
    have h2 : 4122 * 4194304 ^ 15 < 2 ^ 343 := by
      have ha : 4122 < 2 ^ 13 := by decide
      have hb : 4194304 = 2 ^ 22 := by decide
      have hlt_exp : 4122 * (2 ^ 22) ^ 15 < 2 ^ 13 * (2 ^ 22) ^ 15 :=
        Nat.mul_lt_mul_of_pos_right ha (Nat.pow_pos (Nat.pow_pos (by decide)))
      have hpow_eq : (2 ^ 13) * (2 ^ 22) ^ 15 = 2 ^ 343 := by
        have h343 : (343 : Nat) = 13 + 22 * 15 := rfl
        have : ∀ a c d e n : Nat, n = c + d * e → a ^ c * (a ^ d) ^ e = a ^ n := by
          intro a c d e n h; subst h; rw [← Nat.pow_mul, ← Nat.pow_add]
        exact this 2 13 22 15 343 h343
      rw [hb]; exact Nat.lt_of_lt_of_eq hlt_exp hpow_eq
    exact Nat.lt_of_le_of_lt h1 h2
  have hL_le := hbit_bound 343 hbd
  exact ⟨by omega,
    tier2_y16_helper_s21f N m L 343 2794174 127 hN_pos hL_pos hm_cb (by omega) hL_le (by decide) (by decide)⟩

private theorem tier2_y16_case2_s21f (N r L m : Nat)
    (hrN : r < N) (hN_pos : 1 ≤ N) (hL_pos : 1 ≤ L) (hN1 : 4194304 ≤ N) (hN2 : N < 8388608)
    (hm_cb : 485 * m < 179 * N + 306)
    (hbit_bound : ∀ Lmax : Nat, 458 * r * N ^ 14 * 9 < 2 ^ Lmax → L ≤ Lmax) :
    L ≤ N ∧
    (L + 3) * (16 * 2 ^ ((Nat.min m ((L * m + N - 1) / N + 1) + 15) / 16) +
      Nat.min m ((L * m + N - 1) / N + 1) + 14) < N := by
  have hbd : 458 * r * N ^ 14 * 9 < 2 ^ 358 := by
    have h1 : 458 * r * N ^ 14 * 9 ≤ 4122 * 8388608 ^ 15 := by
      have hN15 : N ^ 15 ≤ 8388608 ^ 15 := Nat.pow_le_pow_left (by omega) 15
      have hr_N : r * N ^ 14 ≤ N * N ^ 14 := Nat.mul_le_mul_right _ (Nat.le_of_lt hrN)
      have hN15_eq : N ^ 15 = N * N ^ 14 := by rw [Nat.pow_succ, Nat.mul_comm]
      have hfold : 458 * r * N ^ 14 * 9 = 4122 * (r * N ^ 14) := by
        rw [show (4122 : Nat) = 9 * 458 from rfl]; ac_rfl
      rw [hfold]; exact Nat.mul_le_mul_left 4122 (Nat.le_trans hr_N (by rw [← hN15_eq]; exact hN15))
    have h2 : 4122 * 8388608 ^ 15 < 2 ^ 358 := by
      have ha : 4122 < 2 ^ 13 := by decide
      have hb : 8388608 = 2 ^ 23 := by decide
      have hlt_exp : 4122 * (2 ^ 23) ^ 15 < 2 ^ 13 * (2 ^ 23) ^ 15 :=
        Nat.mul_lt_mul_of_pos_right ha (Nat.pow_pos (Nat.pow_pos (by decide)))
      have hpow_eq : (2 ^ 13) * (2 ^ 23) ^ 15 = 2 ^ 358 := by
        have h358 : (358 : Nat) = 13 + 23 * 15 := rfl
        have : ∀ a c d e n : Nat, n = c + d * e → a ^ c * (a ^ d) ^ e = a ^ n := by
          intro a c d e n h; subst h; rw [← Nat.pow_mul, ← Nat.pow_add]
        exact this 2 13 23 15 358 h358
      rw [hb]; exact Nat.lt_of_lt_of_eq hlt_exp hpow_eq
    exact Nat.lt_of_le_of_lt h1 h2
  have hL_le := hbit_bound 358 hbd
  exact ⟨by omega,
    tier2_y16_helper_s21f N m L 358 4194304 133 hN_pos hL_pos hm_cb (by omega) hL_le (by decide) (by decide)⟩

private theorem tier2_y16_case3_L_s21f (N r L b : Nat)
    (hrN : r < N) (hbsN2 : N < 2 ^ b)
    (hbit_bound : ∀ Lmax : Nat, 458 * r * N ^ 14 * 9 < 2 ^ Lmax → L ≤ Lmax) :
    L ≤ 15 * b + 13 := by
  have hbd : 458 * r * N ^ 14 * 9 < 2 ^ (13 + 15 * b) := by
    have h1 : 458 * r * N ^ 14 * 9 ≤ 4122 * N ^ 15 := by
      have hN15 : N ^ 15 = N * N ^ 14 := by rw [Nat.pow_succ, Nat.mul_comm]
      have hr_N : r * N ^ 14 ≤ N * N ^ 14 := Nat.mul_le_mul_right _ (Nat.le_of_lt hrN)
      have hfold : 458 * r * N ^ 14 * 9 = 4122 * (r * N ^ 14) := by
        rw [show (4122 : Nat) = 9 * 458 from rfl]; ac_rfl
      rw [hfold, hN15]; exact Nat.mul_le_mul_left 4122 hr_N
    have h2 : 4122 < 2 ^ 13 := by decide
    have h3 : N ^ 15 < (2 ^ b) ^ 15 := nat_pow_lt_pow_left_s21f hbsN2 (by decide)
    have h4 : 4122 * N ^ 15 < 2 ^ 13 * (2 ^ b) ^ 15 := nat_mul_lt_mul_s21f h2 h3
    have h5 : 2 ^ 13 * (2 ^ b) ^ 15 = 2 ^ (13 + 15 * b) := by
      rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm b 15]
    exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_eq h4 h5)
  exact Nat.le_trans (hbit_bound (13 + 15 * b) hbd) (by omega)

private theorem tier2_y16_case3_comp_s21f (N L m b : Nat)
    (hN_pos : 1 ≤ N) (hL_pos : 1 ≤ L) (hb24 : 24 ≤ b)
    (hbsN1 : 2 ^ (b - 1) ≤ N) (hm_cb : 485 * m < 179 * N + 306) (hL_le' : L ≤ 15 * b + 13) :
    L ≤ N ∧
    (L + 3) * (16 * 2 ^ ((Nat.min m ((L * m + N - 1) / N + 1) + 15) / 16) +
      Nat.min m ((L * m + N - 1) / N + 1) + 14) < N := by
  have hell_cb : Nat.min m ((L * m + N - 1) / N + 1) ≤ (2685 * b + 2812) / 485 + 2 := by
    apply Nat.le_trans (Nat.min_le_right _ _)
    have hdiv : (L * m + N - 1) / N ≤ (2685 * b + 2812) / 485 + 1 := by
      apply ceil_mul_m_le_s21f hN_pos
      have h1 : 485 * (L * m) ≤ (15 * b + 13) * 179 * N + (15 * b + 13) * 306 := by
        have hlt := Nat.mul_lt_mul_of_pos_left hm_cb (by omega : 0 < L)
        rw [Nat.mul_add] at hlt
        have ha1 : 485 * (L * m) = L * (485 * m) := by ac_rfl
        have hm2 : L * (179 * N) ≤ (15 * b + 13) * (179 * N) := Nat.mul_le_mul_right _ hL_le'
        have hm3 : L * 306 ≤ (15 * b + 13) * 306 := Nat.mul_le_mul_right _ hL_le'
        have ha2 : (15 * b + 13) * (179 * N) = (15 * b + 13) * 179 * N := by ac_rfl
        rw [ha1, ← ha2]
        exact Nat.le_trans (Nat.le_of_lt hlt) (Nat.add_le_add hm2 hm3)
      have h2 : (15 * b + 13) * 179 * N + (15 * b + 13) * 306 ≤ ((2685 * b + 2812) / 485 + 1) * 485 * N := by
        have hrem : 2685 * b + 2812 < (((2685 * b + 2812) / 485) + 1) * 485 := by
          have := Nat.div_add_mod (2685 * b + 2812) 485
          have := Nat.mod_lt (2685 * b + 2812) (by decide : 0 < 485)
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((2685 * b + 2812) / 485) 485]; omega
        have heq1 : (15 * b + 13) * 179 = 2685 * b + 2327 := by omega
        have h306 : (15 * b + 13) * 306 ≤ 485 * N := by
          have hN_lin : 15 * b + 13 ≤ N := Nat.le_trans (tier2_y16_lin_s21f b hb24) hbsN1
          rw [Nat.mul_comm 485 N]; exact Nat.mul_le_mul hN_lin (by decide : 306 ≤ 485)
        rw [heq1]
        have ha : ((2685 * b + 2812) / 485 + 1) * 485 * N =
            (((2685 * b + 2812) / 485 + 1) * 485) * N := by ac_rfl
        have hb_mul : (2685 * b + 2327) * N + 485 * N = (2685 * b + 2812) * N := by
          rw [← Nat.add_mul]
        have hc := Nat.mul_le_mul_right N (Nat.le_of_lt hrem)
        rw [ha]
        exact Nat.le_trans (Nat.add_le_add_left h306 _) (by rw [hb_mul]; exact hc)
      have ha3 : ((2685 * b + 2812) / 485 + 1) * 485 * N = 485 * (((2685 * b + 2812) / 485 + 1) * N) := by ac_rfl
      have h4 : 485 * (L * m) ≤ 485 * (((2685 * b + 2812) / 485 + 1) * N) := by
        rw [← ha3]; exact Nat.le_trans h1 h2
      exact Nat.le_of_mul_le_mul_left h4 (by decide)
    omega
  have hq_le : (Nat.min m ((L * m + N - 1) / N + 1) + 15) / 16 ≤ (2685 * b + 11057) / 7760 := by
    have h1 : Nat.min m ((L * m + N - 1) / N + 1) + 15 ≤ (2685 * b + 2812) / 485 + 17 := by omega
    have h2 := nat_div_le_div_right_s21f (c := 16) h1
    have h3 : ((2685 * b + 2812) / 485 + 17) / 16 = (2685 * b + 11057) / 7760 := by omega
    exact Nat.le_trans h2 (Nat.le_of_eq h3)
  have hq := tier2_y16_poly_s21f b hb24
  have hprod_le : (L + 3) * (16 * 2 ^ ((Nat.min m ((L * m + N - 1) / N + 1) + 15) / 16) +
      Nat.min m ((L * m + N - 1) / N + 1) + 14) ≤
      (15 * b + 16) * (16 * 2 ^ ((2685 * b + 11057) / 7760) + (2685 * b + 2812) / 485 + 16) := by
    have hpow_bd := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hq_le)
    have hL3 : L + 3 ≤ 15 * b + 16 := Nat.add_le_add_right hL_le' 3
    have h14 : Nat.min m ((L * m + N - 1) / N + 1) + 14 ≤ (2685 * b + 2812) / 485 + 16 :=
      Nat.add_le_add_right hell_cb 14
    have hsum : 16 * 2 ^ ((Nat.min m ((L * m + N - 1) / N + 1) + 15) / 16) +
        Nat.min m ((L * m + N - 1) / N + 1) + 14 ≤
        16 * 2 ^ ((2685 * b + 11057) / 7760) + (2685 * b + 2812) / 485 + 16 := by
      rw [Nat.add_assoc _ _ 14, Nat.add_assoc _ _ 16]
      exact Nat.add_le_add hpow_bd h14
    exact Nat.mul_le_mul hL3 hsum
  have hlt_N := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hprod_le hq) hbsN1
  have hL_le_N : L ≤ N := by
    have h1 : L ≤ L + 3 := by omega
    have h2 : L + 3 ≤ (L + 3) * (16 * 2 ^ ((Nat.min m ((L * m + N - 1) / N + 1) + 15) / 16) +
        Nat.min m ((L * m + N - 1) / N + 1) + 14) := Nat.le_mul_of_pos_right _ (by omega)
    exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_of_lt hlt_N))
  exact ⟨hL_le_N, hlt_N⟩

private theorem tier2_y16_case3_s21f (N r L m : Nat)
    (hrN : r < N) (hN_pos : 1 ≤ N) (hL_pos : 1 ≤ L) (hN8M : 8388608 ≤ N)
    (hm_cb : 485 * m < 179 * N + 306)
    (hbit_bound : ∀ Lmax : Nat, 458 * r * N ^ 14 * 9 < 2 ^ Lmax → L ≤ Lmax) :
    L ≤ N ∧
    (L + 3) * (16 * 2 ^ ((Nat.min m ((L * m + N - 1) / N + 1) + 15) / 16) +
      Nat.min m ((L * m + N - 1) / N + 1) + 14) < N := by
  have hbsN := (bitLen_spec N).2 hN_pos
  have hb24 : 24 ≤ bitLen N := by
    apply Classical.byContradiction; intro hlt
    have hb23 : bitLen N ≤ 23 := by omega
    have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hb23
    have hNlt : N < 2 ^ 23 := Nat.lt_of_lt_of_le hbsN.2 hpow
    omega
  have hL_le' := tier2_y16_case3_L_s21f N r L (bitLen N) hrN hbsN.2 hbit_bound
  exact tier2_y16_case3_comp_s21f N L m (bitLen N) hN_pos hL_pos hb24 hbsN.1 hm_cb hL_le'

private theorem tier2_famA_Y16_L_bounds_s21f (N r : Nat) (hr : 1762929 ≤ r)
    (hrN : r < N) (h3lt2 : 3 ^ r < 2 ^ N) (hlt23 : 2 ^ N < 2 * 3 ^ r) :
    ∃ L : Nat, 1 ≤ L ∧ L ≤ N ∧ 458 * r * N ^ 14 * 9 < 2 ^ L ∧
      let ell := Nat.min (Nat.min r (N - r)) ((L * Nat.min r (N - r) + N - 1) / N + 1)
      (L + 3) * (16 * 2 ^ ((ell + 15) / 16) + ell + 14) < N := by
  have hN_pos : 1 ≤ N := by omega
  have hgr := growth_lower_1054_665_s21f N r (by omega) h3lt2
  have hN2794174 : 2794174 ≤ N := by omega
  have hcb := critical_band_upper_485_306_s21f N r hN_pos hlt23
  let m := Nat.min r (N - r)
  have hm_le : m ≤ N - r := Nat.min_le_right r (N - r)
  have hm_cb : 485 * m < 179 * N + 306 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 485 hm_le) hcb.2
  let L := bitLen (458 * r * N ^ 14 * 9)
  have hpos_arg : 1 ≤ 458 * r * N ^ 14 * 9 := by
    have : 1 ≤ N ^ 14 := Nat.pow_pos hN_pos
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) this) (by decide)
  have hbs := (bitLen_spec (458 * r * N ^ 14 * 9)).2 hpos_arg
  have hL_pos : 1 ≤ L := by
    apply Classical.byContradiction; intro h0
    have : L = 0 := by omega
    have hz := (bitLen_spec (458 * r * N ^ 14 * 9)).1.mpr this
    omega
  have hbit_bound : ∀ Lmax : Nat, 458 * r * N ^ 14 * 9 < 2 ^ Lmax → L ≤ Lmax := by
    intro Lmax hlt
    apply Classical.byContradiction; intro hgt
    have hge : Lmax ≤ L - 1 := by omega
    have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge
    have h1 := hbs.1
    exact absurd (Nat.lt_of_lt_of_le hlt (Nat.le_trans hpow h1)) (Nat.lt_irrefl _)
  by_cases hN1 : N < 4194304
  · obtain ⟨hLN, hcomp⟩ := tier2_y16_case1_s21f N r L m hrN hN_pos hL_pos hN2794174 hN1 hm_cb hbit_bound
    exact ⟨L, hL_pos, hLN, hbs.2, hcomp⟩
  · by_cases hN2 : N < 8388608
    · obtain ⟨hLN, hcomp⟩ := tier2_y16_case2_s21f N r L m hrN hN_pos hL_pos (by omega) hN2 hm_cb hbit_bound
      exact ⟨L, hL_pos, hLN, hbs.2, hcomp⟩
    · obtain ⟨hLN, hcomp⟩ := tier2_y16_case3_s21f N r L m hrN hN_pos hL_pos (by omega) hm_cb hbit_bound
      exact ⟨L, hL_pos, hLN, hbs.2, hcomp⟩

/-- **Theorem (`theorem_familyA_Y16_unconditional_below`, Tier 1, `(b)` `缩小 R`, `E-FAM-6`)**:
    Unconditionally (zero `Log23IrrationalityMeasure`), for any primitive integer `T`-cycle `(N, r, x0)`
    whose parity word lies in the positive-entropy `Y_{16}` Family A sub-family
    (`parityWord N x0 = phiFamilyA N r (buildY16Word (Nat.min r (N - r)) bits)` with `bits.length = m / 16`),
    both:
    1) `r / 32 ≤ Nat.min r (N - r) / 16`, and when `Nat.gcd N r = 1`, `r / 32 ≤ deltaCyc N r (parityWord N x0)`;
    2) No such primitive cycle exists when
       `(1214 ≤ r ∧ r < 623217985) ∨ (4731 ≤ r ∧ (2 * 3 ^ r ≤ 2 ^ N ∨ r < 623217985)) ∨ (1214 ≤ r ∧ 2 * 3 ^ r ≤ 2 ^ N)`. -/
theorem theorem_familyA_Y16_unconditional_below (N r x0 : Nat) (bits : List Bool)
    (hN : 2 ≤ N) (hr1 : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hprim : ∀ i j, i < j → j < N → iterT i x0 ≠ iterT j x0)
    (hb : bits.length = (Nat.min r (N - r)) / 16)
    (hW : parityWord N x0 = phiFamilyA N r (buildY16Word (Nat.min r (N - r)) bits))
    (hreg : (1214 ≤ r ∧ r < 623217985) ∨
            (4731 ≤ r ∧ (2 * 3 ^ r ≤ 2 ^ N ∨ r < 623217985)) ∨
            (1214 ≤ r ∧ 2 * 3 ^ r ≤ 2 ^ N)) :
    (r / 32 ≤ (Nat.min r (N - r)) / 16 ∧
      (Nat.gcd N r = 1 → r / 32 ≤ deltaCyc N r (parityWord N x0))) ∧ False := by
  have h3lt2 : 3 ^ r < 2 ^ N := hodd ▸ cycle_growth_bound hcyc (hodd ▸ hr1)
  have hm_ge := m_ge_half_r_s21f N r hr1 h3lt2
  have hr32 : r / 32 ≤ (Nat.min r (N - r)) / 16 := by omega
  have he_len : (buildY16Word (Nat.min r (N - r)) bits).length = Nat.min r (N - r) :=
    buildY16Word_length _ bits hb
  have hdelta : Nat.gcd N r = 1 → r / 32 ≤ deltaCyc N r (parityWord N x0) := by
    intro hgcd
    rw [hW]
    have hd := familyA_P7_deltaCyc_ge N r ((Nat.min r (N - r)) / 16)
      (buildY16Word (Nat.min r (N - r)) bits) hr1 hrN hgcd he_len
      (buildY16Word_hasDisjointP7 _ bits hb)
    omega
  refine ⟨⟨hr32, hdelta⟩, ?_⟩
  have h3pow := three_pow_deficit_famA_le_9_s21f N r (buildY16Word (Nat.min r (N - r)) bits) hr1 hrN
  rcases hreg with ⟨hr1214, hr_lt⟩ | ⟨hr4731, hbelow⟩ | ⟨hr1214, h23⟩
  · obtain ⟨L, hL1, hLN, hL_bd, hcb⟩ := tier1_pw_famA_Y16_L_bounds_s21f N r hr1214 hr_lt hrN h3lt2
    rcases hcb with h23 | hcomp
    · obtain ⟨hL1', hLN', h9r, hcomp'⟩ :=
        largeN_famA_Y16_L_bounds_s21f N r (bitLen (9 * r)) hr1214 hrN h3lt2 rfl
      have hL_cde : r * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ (bitLen (9 * r)) := by
        rw [hW]
        have : r * 3 ^ (deficitMinus (phiFamilyA N r (buildY16Word (Nat.min r (N - r)) bits))) ≤ r * 9 :=
          Nat.mul_le_mul_left r h3pow
        rw [Nat.mul_comm r 9] at this
        exact Nat.lt_of_le_of_lt this h9r
      have hc_eq := theorem_CDE_largeN N r x0 (bitLen (9 * r)) hN hr1 hrN hcyc hodd hprim h23 hL_cde
      have hc_fam := cycComplexity_familyA_le N r (buildY16Word (Nat.min r (N - r)) bits) (bitLen (9 * r)) hr1 hrN he_len hL1' hLN'
      have hce := buildY16Word_cycComplexity_le (Nat.min r (N - r))
        (Nat.min (Nat.min r (N - r)) ((bitLen (9 * r) * Nat.min r (N - r) + N - 1) / N + 1)) bits hb
        (Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨hr1, by omega⟩, Nat.succ_pos _⟩)
      have hmul := Nat.mul_le_mul_left (bitLen (9 * r) + 3) hce
      rw [← hW, hc_eq] at hc_fam
      exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans hc_fam hmul) hcomp') (Nat.lt_irrefl N)
    · have hL_cde : (F_tier1_pw r + 1) * r * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ (L + 1) := by
        rw [hW]
        have : (F_tier1_pw r + 1) * r * 3 ^ (deficitMinus (phiFamilyA N r (buildY16Word (Nat.min r (N - r)) bits))) ≤
            (F_tier1_pw r + 1) * r * 9 := Nat.mul_le_mul_left _ h3pow
        exact Nat.lt_of_le_of_lt this hL_bd
      have hc_eq := theorem_CDE_unconditional_below_pw N r x0 L hN hr1 hrN hcyc hodd hprim hr_lt hL_cde
      have hc_fam := cycComplexity_familyA_le N r (buildY16Word (Nat.min r (N - r)) bits) L hr1 hrN he_len hL1 hLN
      have hce := buildY16Word_cycComplexity_le (Nat.min r (N - r))
        (Nat.min (Nat.min r (N - r)) ((L * Nat.min r (N - r) + N - 1) / N + 1)) bits hb
        (Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨hr1, by omega⟩, Nat.succ_pos _⟩)
      have hmul := Nat.mul_le_mul_left (L + 3) hce
      rw [← hW, hc_eq] at hc_fam
      exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans hc_fam hmul) hcomp) (Nat.lt_irrefl N)
  · obtain ⟨L, hL1, hLN, hL_bd, hcb⟩ := tier1_unif_famA_Y16_L_bounds_s21f N r hr4731 hrN h3lt2
    rcases hcb with h23 | hcomp
    · obtain ⟨hL1', hLN', h9r, hcomp'⟩ :=
        largeN_famA_Y16_L_bounds_s21f N r (bitLen (9 * r)) (by omega) hrN h3lt2 rfl
      have hL_cde : r * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ (bitLen (9 * r)) := by
        rw [hW]
        have : r * 3 ^ (deficitMinus (phiFamilyA N r (buildY16Word (Nat.min r (N - r)) bits))) ≤ r * 9 :=
          Nat.mul_le_mul_left r h3pow
        rw [Nat.mul_comm r 9] at this
        exact Nat.lt_of_le_of_lt this h9r
      have hc_eq := theorem_CDE_largeN N r x0 (bitLen (9 * r)) hN hr1 hrN hcyc hodd hprim h23 hL_cde
      have hc_fam := cycComplexity_familyA_le N r (buildY16Word (Nat.min r (N - r)) bits) (bitLen (9 * r)) hr1 hrN he_len hL1' hLN'
      have hce := buildY16Word_cycComplexity_le (Nat.min r (N - r))
        (Nat.min (Nat.min r (N - r)) ((bitLen (9 * r) * Nat.min r (N - r) + N - 1) / N + 1)) bits hb
        (Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨hr1, by omega⟩, Nat.succ_pos _⟩)
      have hmul := Nat.mul_le_mul_left (bitLen (9 * r) + 3) hce
      rw [← hW, hc_eq] at hc_fam
      exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans hc_fam hmul) hcomp') (Nat.lt_irrefl N)
    · have hL_cde : 4723957906 * r * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ L := by
        rw [hW]
        have : 4723957906 * r * 3 ^ (deficitMinus (phiFamilyA N r (buildY16Word (Nat.min r (N - r)) bits))) ≤
            4723957906 * r * 9 := Nat.mul_le_mul_left _ h3pow
        exact Nat.lt_of_le_of_lt this hL_bd
      have hc_eq := theorem_CDE_unconditional_below N r x0 L hN hr1 hrN hcyc hodd hprim hbelow hL_cde
      have hc_fam := cycComplexity_familyA_le N r (buildY16Word (Nat.min r (N - r)) bits) L hr1 hrN he_len hL1 hLN
      have hce := buildY16Word_cycComplexity_le (Nat.min r (N - r))
        (Nat.min (Nat.min r (N - r)) ((L * Nat.min r (N - r) + N - 1) / N + 1)) bits hb
        (Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨hr1, by omega⟩, Nat.succ_pos _⟩)
      have hmul := Nat.mul_le_mul_left (L + 3) hce
      rw [← hW, hc_eq] at hc_fam
      exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans hc_fam hmul) hcomp) (Nat.lt_irrefl N)
  · obtain ⟨hL1', hLN', h9r, hcomp'⟩ :=
      largeN_famA_Y16_L_bounds_s21f N r (bitLen (9 * r)) hr1214 hrN h3lt2 rfl
    have hL_cde : r * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ (bitLen (9 * r)) := by
      rw [hW]
      have : r * 3 ^ (deficitMinus (phiFamilyA N r (buildY16Word (Nat.min r (N - r)) bits))) ≤ r * 9 :=
        Nat.mul_le_mul_left r h3pow
      rw [Nat.mul_comm r 9] at this
      exact Nat.lt_of_le_of_lt this h9r
    have hc_eq := theorem_CDE_largeN N r x0 (bitLen (9 * r)) hN hr1 hrN hcyc hodd hprim h23 hL_cde
    have hc_fam := cycComplexity_familyA_le N r (buildY16Word (Nat.min r (N - r)) bits) (bitLen (9 * r)) hr1 hrN he_len hL1' hLN'
    have hce := buildY16Word_cycComplexity_le (Nat.min r (N - r))
      (Nat.min (Nat.min r (N - r)) ((bitLen (9 * r) * Nat.min r (N - r) + N - 1) / N + 1)) bits hb
      (Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨hr1, by omega⟩, Nat.succ_pos _⟩)
    have hmul := Nat.mul_le_mul_left (bitLen (9 * r) + 3) hce
    rw [← hW, hc_eq] at hc_fam
    exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans hc_fam hmul) hcomp') (Nat.lt_irrefl N)

/-- Pure Tier-2 universal cutoff (`r ≥ 1,762,929 << 623,217,985`) for `Y_{16}` Family A (`E-FAM-6`). -/
theorem theorem_familyA_Y16_tier2_cutoff
    (hlog : Log23IrrationalityMeasure 14 458)
    (N r x0 : Nat) (bits : List Bool)
    (hN : 2 ≤ N) (hr1 : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hprim : ∀ i j, i < j → j < N → iterT i x0 ≠ iterT j x0)
    (hb : bits.length = (Nat.min r (N - r)) / 16)
    (hW : parityWord N x0 = phiFamilyA N r (buildY16Word (Nat.min r (N - r)) bits))
    (hr176 : 1762929 ≤ r) :
    False := by
  have h3lt2 : 3 ^ r < 2 ^ N := hodd ▸ cycle_growth_bound hcyc (hodd ▸ hr1)
  have he_len : (buildY16Word (Nat.min r (N - r)) bits).length = Nat.min r (N - r) :=
    buildY16Word_length _ bits hb
  have h3pow := three_pow_deficit_famA_le_9_s21f N r (buildY16Word (Nat.min r (N - r)) bits) hr1 hrN
  by_cases h23 : 2 * 3 ^ r ≤ 2 ^ N
  · exact (theorem_familyA_Y16_unconditional_below N r x0 bits hN hr1 hrN hcyc hodd hprim hb hW
      (Or.inr (Or.inr ⟨by omega, h23⟩))).2
  · obtain ⟨L, hL1, hLN, hL_bd, hcomp⟩ :=
      tier2_famA_Y16_L_bounds_s21f N r hr176 hrN h3lt2 (by omega)
    have hL_cde : 458 * r * N ^ 14 * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ L := by
      rw [hW]
      have : 458 * r * N ^ 14 * 3 ^ (deficitMinus (phiFamilyA N r (buildY16Word (Nat.min r (N - r)) bits))) ≤
          458 * r * N ^ 14 * 9 := Nat.mul_le_mul_left _ h3pow
      exact Nat.lt_of_le_of_lt this hL_bd
    have hc_eq := theorem_CDE_exclusion hlog N r x0 L hN hr1 hrN hcyc hodd hprim hL_cde
    have hc_fam := cycComplexity_familyA_le N r (buildY16Word (Nat.min r (N - r)) bits) L hr1 hrN he_len hL1 hLN
    have hce := buildY16Word_cycComplexity_le (Nat.min r (N - r))
      (Nat.min (Nat.min r (N - r)) ((L * Nat.min r (N - r) + N - 1) / N + 1)) bits hb
      (Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨hr1, by omega⟩, Nat.succ_pos _⟩)
    have hmul := Nat.mul_le_mul_left (L + 3) hce
    rw [← hW, hc_eq] at hc_fam
    exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans hc_fam hmul) hcomp) (Nat.lt_irrefl N)

/-- **Theorem (`theorem_familyA_Y16_exclusion`, Tier 2 under `Log23IrrationalityMeasure 14 458`, `(b)` `缩小 R`, `E-FAM-6`)**:
    Under `Log23IrrationalityMeasure 14 458`, no primitive integer `T`-cycle `(N, r, x0)`
    whose parity word lies in the `Y_{16}` Family A sub-family can exist for `r ≥ 1,762,929 << 623,217,985`
    (pure Tier 2), and stitching with Tier 1 excludes ALL `r ≥ 1,214`. -/
theorem theorem_familyA_Y16_exclusion
    (hlog : Log23IrrationalityMeasure 14 458)
    (N r x0 : Nat) (bits : List Bool)
    (hN : 2 ≤ N) (hr1 : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hprim : ∀ i j, i < j → j < N → iterT i x0 ≠ iterT j x0)
    (hb : bits.length = (Nat.min r (N - r)) / 16)
    (hW : parityWord N x0 = phiFamilyA N r (buildY16Word (Nat.min r (N - r)) bits))
    (hr1214 : 1214 ≤ r) :
    False := by
  by_cases hr_lt : r < 623217985
  · exact (theorem_familyA_Y16_unconditional_below N r x0 bits hN hr1 hrN hcyc hodd hprim hb hW
      (Or.inl ⟨hr1214, hr_lt⟩)).2
  · exact theorem_familyA_Y16_tier2_cutoff hlog N r x0 bits hN hr1 hrN hcyc hodd hprim hb hW (by omega)

/-- **Cardinality Theorem (`familyA_Y16_card_ge`, Tier 1, `(d)`, `E-FAM-5`)**:
    For every `(N, r)` with `r ≥ 163`, `r < N`, and `3 ^ r < 2 ^ N`, the `Y_{16}` Family A
    sub-family at `(N, r)` contains at least `2 ^ ((r + 31) / 32) ≥ 2 ^ (r / 32)` distinct
    binary words `W` of length `N`, weight `r`, `deficitMinus W ≤ 2`, and (when `Nat.gcd N r = 1`)
    `deltaCyc N r W ≥ (r + 31) / 32`. -/
theorem familyA_Y16_card_ge (N r : Nat) (hr : 163 ≤ r) (hrN : r < N) (h3lt2 : 3 ^ r < 2 ^ N) :
    ∃ ws : List (List Bool),
      ws.Nodup ∧
      2 ^ ((r + 31) / 32) ≤ ws.length ∧
      ∀ W ∈ ws, W.length = N ∧ ones W = r ∧ deficitMinus W ≤ 2 ∧
        (Nat.gcd N r = 1 → (r + 31) / 32 ≤ deltaCyc N r W) := by
  let m := Nat.min r (N - r)
  let K := m / 16
  have hK_ge : (r + 31) / 32 ≤ K := by
    have hm_r : (r + 31) / 32 * 16 ≤ r := by omega
    have hNr_ge : (r + 31) / 32 * 16 ≤ N - r := by
      by_cases hr189 : 189 ≤ r
      · have hgr := growth_lower_1054_665_s21f N r (by omega) h3lt2
        omega
      · have hk_le : r - 163 ≤ 25 := by omega
        have hbase : 2 ^ 200 * 2 ^ 58 < 3 ^ 163 := by
          rw [← fastPow_eq_s21f 2 200 (by decide), ← fastPow_eq_s21f 2 58 (by decide),
              ← fastPow_eq_s21f 3 163 (by decide)]
          decide
        have h23_k : 2 ^ (r - 163) ≤ 3 ^ (r - 163) := Nat.pow_le_pow_left (by decide) _
        have hpow_lt : 2 ^ 200 * 2 ^ 58 * 2 ^ (r - 163) < 3 ^ r := by
          have : r = 163 + (r - 163) := by omega
          conv => rhs; rw [this, Nat.pow_add]
          exact Nat.lt_of_lt_of_le
            (Nat.mul_lt_mul_of_pos_right hbase (Nat.pow_pos (by decide)))
            (Nat.mul_le_mul_left (3 ^ 163) h23_k)
        have hpow_lt' : 2 ^ (200 + 58 + (r - 163)) < 3 ^ r := by
          have h20058 : ∀ a b c : Nat, 2 ^ (a + b + c) = 2 ^ a * 2 ^ b * 2 ^ c := by
            intro a b c; rw [Nat.pow_add, Nat.pow_add]
          rw [h20058 200 58 (r - 163)]; exact hpow_lt
        have hlt_N := pow2_lt_iff_exp_lt_s21f.mp (Nat.lt_trans hpow_lt' h3lt2)
        have hNr96 : 96 ≤ N - r := by omega
        have hq6 : (r + 31) / 32 ≤ 6 := by omega
        omega
    have : (r + 31) / 32 * 16 ≤ m := Nat.le_min.mpr ⟨hm_r, hNr_ge⟩
    dsimp [K]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 16)).mpr (by omega)
  have hinj_y16 : ∀ b1 b2 : List Bool, b1.length = K → b2.length = K →
      buildY16Word m b1 = buildY16Word m b2 → b1 = b2 := by
    intro b1 b2 hb1 hb2 heq
    apply List.ext_getElem (hb1.trans hb2.symm)
    intro j hj1 hj2
    have hjK : j < K := by rw [hb1] at hj1; exact hj1
    have hlen_y : (buildY16Word m b1).length = m := buildY16Word_length m b1 hb1
    have hidx_lt : 16 * j + 14 < 16 * K := by omega
    have h1 := buildY16Word_getElem_lt m b1 hb1 (16 * j + 14) hidx_lt
    have h2 := buildY16Word_getElem_lt m b2 hb2 (16 * j + 14) hidx_lt
    have hmod : (16 * j + 14) % 16 = 14 := by omega
    have hdiv : (16 * j + 14) / 16 = j := by omega
    simp only [hmod, ↓reduceIte] at h1 h2
    have hget_eq : (buildY16Word m b1)[16 * j + 14]'(by rw [hlen_y]; omega) =
        (buildY16Word m b2)[16 * j + 14]'(by rw [buildY16Word_length m b2 hb2]; omega) := by
      have hopt : (buildY16Word m b1)[16 * j + 14]? = (buildY16Word m b2)[16 * j + 14]? :=
        congrArg (·[16 * j + 14]?) heq
      rw [List.getElem?_eq_getElem (by rw [hlen_y]; omega),
          List.getElem?_eq_getElem (by rw [buildY16Word_length m b2 hb2]; omega)] at hopt
      exact Option.some.inj hopt
    rw [h1, h2] at hget_eq
    have hc1 : b1[(16 * j + 14) / 16]'(by rw [hb1]; omega) = b1[j]'hj1 := by congr 1
    have hc2 : b2[(16 * j + 14) / 16]'(by rw [hb2]; omega) = b2[j]'hj2 := by congr 1
    rw [← hc1, ← hc2]; exact hget_eq
  have hinj_phi : ∀ e1 e2 : List Bool, e1.length = m → e2.length = m →
      phiFamilyA N r e1 = phiFamilyA N r e2 → e1 = e2 := by
    intro e1 e2 he1 he2 heq
    have hA := familyA_10_positions_disjoint N r (by omega) hrN
    let ps := tenPositions N r
    have hps_len : ps.length = m := hA.1
    have hgap : ∀ j1 j2 (h1 : j1 < ps.length) (h2 : j2 < ps.length), j1 < j2 → ps[j1] + 2 ≤ ps[j2] := by
      intro j1 j2 h1 h2 hij
      exact hA.2.2.2.2.1 j1 j2 (by rw [hps_len] at h1; exact h1) (by rw [hps_len] at h2; exact h2) hij
    apply List.ext_getElem (he1.trans he2.symm)
    intro j hj1 hj2
    have hjm : j < m := by rw [he1] at hj1; exact hj1
    let p := ps[j]'(by rw [hps_len]; exact hjm)
    have hpN : p < N := by
      have := (hA.2.2.2.1 j hjm).1
      change ps[j]'(by rw [hps_len]; exact hjm) + 1 < N at this
      omega
    have hphi1 := phiLookup_spec_s21f ps e1 p hgap
    have hphi2 := phiLookup_spec_s21f ps e2 p hgap
    have hg1 : (phiFamilyA N r e1)[p]'(by rw [phiFamilyA_length]; exact hpN) =
        (phiLookup ps e1 p).getD ((dStar N r)[p]'(by rw [dStar_length]; exact hpN)) := by
      simp only [phiFamilyA, List.getElem_map, List.getElem_range]
      rw [List.getElem?_eq_getElem (by rw [dStar_length]; exact hpN)]; rfl
    have hg2 : (phiFamilyA N r e2)[p]'(by rw [phiFamilyA_length]; exact hpN) =
        (phiLookup ps e2 p).getD ((dStar N r)[p]'(by rw [dStar_length]; exact hpN)) := by
      simp only [phiFamilyA, List.getElem_map, List.getElem_range]
      rw [List.getElem?_eq_getElem (by rw [dStar_length]; exact hpN)]; rfl
    have hget_eq : (phiFamilyA N r e1)[p]'(by rw [phiFamilyA_length]; exact hpN) =
        (phiFamilyA N r e2)[p]'(by rw [phiFamilyA_length]; exact hpN) := by
      have hopt : (phiFamilyA N r e1)[p]? = (phiFamilyA N r e2)[p]? := congrArg (·[p]?) heq
      rw [List.getElem?_eq_getElem (by rw [phiFamilyA_length]; exact hpN),
          List.getElem?_eq_getElem (by rw [phiFamilyA_length]; exact hpN)] at hopt
      exact Option.some.inj hopt
    have hd_true : (dStar N r)[p]'(by rw [dStar_length]; exact hpN) = true := (hA.2.2.2.1 j hjm).2.1
    have hno_true : ∀ e : List Bool, phiLookup ps e p ≠ some true := by
      intro e ht
      obtain ⟨j', hj1', _, _, hjp'⟩ := (phiLookup_spec_s21f ps e p hgap).2.mp ht
      have hjm' : j' < m := by rw [← hps_len]; exact hj1'
      rcases Nat.lt_trichotomy j' j with hlt | heq' | hgt
      · have := hA.2.2.2.2.1 j' j hjm' hjm hlt
        dsimp [p] at hjp'
        change (tenPositions N r)[j']'hj1' + 1 = (tenPositions N r)[j]'_ at hjp'
        omega
      · subst heq'; dsimp [p] at hjp'; omega
      · have := hA.2.2.2.2.1 j j' hjm hjm' hgt
        dsimp [p] at hjp'
        change (tenPositions N r)[j']'hj1' + 1 = (tenPositions N r)[j]'_ at hjp'
        omega
    have hiff_e : ∀ (e : List Bool) (he : e.length = m) (hj' : j < e.length),
        (phiLookup ps e p).getD true = !e[j]'hj' := by
      intro e he hj'
      by_cases hej : e[j]'hj' = true
      · have hsf : phiLookup ps e p = some false :=
          (phiLookup_spec_s21f ps e p hgap).1.mpr ⟨j, by rw [hps_len]; exact hjm, hj', hej, rfl⟩
        rw [hsf, hej]; rfl
      · have hnotf : phiLookup ps e p ≠ some false := by
          intro hf
          obtain ⟨j', hj1', hj2', hej', hjp'⟩ := (phiLookup_spec_s21f ps e p hgap).1.mp hf
          have hjm' : j' < m := by rw [← hps_len]; exact hj1'
          rcases Nat.lt_trichotomy j' j with hlt | heq' | hgt
          · have := hA.2.2.2.2.1 j' j hjm' hjm hlt
            dsimp [p] at hjp'
            change (tenPositions N r)[j']'hj1' = (tenPositions N r)[j]'_ at hjp'
            omega
          · subst heq'; exact absurd hej' hej
          · have := hA.2.2.2.2.1 j j' hjm hjm' hgt
            dsimp [p] at hjp'
            change (tenPositions N r)[j']'hj1' = (tenPositions N r)[j]'_ at hjp'
            omega
        have hnone : phiLookup ps e p = none := by
          cases h : phiLookup ps e p with
          | none => rfl
          | some b => cases b with | false => exact absurd h hnotf | true => exact absurd h (hno_true e)
        have hkf : e[j]'hj' = false := by cases h : e[j]'hj' <;> simp_all
        rw [hnone, hkf]; rfl
    rw [hg1, hg2, hd_true, hiff_e e1 he1 hj1, hiff_e e2 he2 hj2] at hget_eq
    cases h1 : e1[j]'hj1 <;> cases h2 : e2[j]'hj2 <;> simp_all
  let f : List Bool → List Bool := fun bits => phiFamilyA N r (buildY16Word m bits)
  let ws := (allBoolLists K).map f
  have hnd : ws.Nodup := by
    have haux : ∀ (xs : List (List Bool)), xs.Nodup → (∀ a ∈ xs, a.length = K) → (xs.map f).Nodup := by
      intro xs hnd_x hlen_x
      induction xs with
      | nil => simp
      | cons x xs ih =>
        rw [List.nodup_cons] at hnd_x
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hnd_x.2 (fun z hz => hlen_x z (List.mem_cons_of_mem _ hz))⟩
        rcases List.mem_map.mp hm with ⟨y, hy, hfy⟩
        have hxK : x.length = K := hlen_x x (List.mem_cons_self _ _)
        have hyK : y.length = K := hlen_x y (List.mem_cons_of_mem _ hy)
        have he_eq := hinj_phi (buildY16Word m y) (buildY16Word m x)
          (buildY16Word_length m y hyK) (buildY16Word_length m x hxK) hfy
        have hyx := hinj_y16 y x hyK hxK he_eq
        exact hnd_x.1 (hyx ▸ hy)
    exact haux (allBoolLists K) (allBoolLists_nodup K) (fun a ha => (allBoolLists_mem_iff K a).mp ha)
  refine ⟨ws, hnd, ?_, ?_⟩
  · dsimp [ws]; rw [List.length_map, allBoolLists_length]
    exact Nat.pow_le_pow_right (by decide) hK_ge
  · intro W hW
    rcases List.mem_map.mp hW with ⟨bits, hbits, rfl⟩
    have hb : bits.length = K := (allBoolLists_mem_iff K bits).mp hbits
    have he_len : (buildY16Word m bits).length = m := buildY16Word_length m bits hb
    refine ⟨phiFamilyA_length N r _, phiFamilyA_ones N r _ (by omega) hrN,
      (deficitMinus_familyA_le_two N r _ (by omega) hrN).2, ?_⟩
    intro hgcd
    have hd := familyA_P7_deltaCyc_ge N r K (buildY16Word m bits) (by omega) hrN hgcd he_len
      (buildY16Word_hasDisjointP7 m bits hb)
    exact Nat.le_trans hK_ge hd

/-- **Concrete Non-Vacuous Anchors (`familyA_anchors_n1000_n5000`, Tier 1, `H21.2`)**:
    Explicit non-vacuous Family A witnesses at `(N, r) = (1000, 629)` (`m = 371 = 7 * 53`) and
    `(5000, 3153)` (`m = 1847`, `K_P7 = 263`, `K_Y16 = 115`), proving simultaneously:
    1) `gcd = 1`, `3^r < 2^N` and `2 * 3^r ≤ 2^N` (`F = 1` large-`N` regime), `length = N`, `ones = r`, `deficitMinus ≤ 2`;
    2) positive `deltaCyc` lower bounds (`53`, `263`, `115`);
    3) strict complexity gap (`cycComplexity W L < N`) and Tier-1 exclusion of primitive cycles! -/
theorem familyA_anchors_n1000_n5000 :
    let W1000 := phiFamilyA 1000 629 (eP7 371)
    let W5000_P7 := phiFamilyA 5000 3153 (eP7 1847)
    let W5000_Y16 := phiFamilyA 5000 3153 (buildY16Word 1847 (List.replicate 115 false))
    (Nat.gcd 1000 629 = 1 ∧ 3 ^ 629 < 2 ^ 1000 ∧ 2 * 3 ^ 629 ≤ 2 ^ 1000 ∧
      W1000.length = 1000 ∧ ones W1000 = 629 ∧ deficitMinus W1000 ≤ 2 ∧
      53 ≤ deltaCyc 1000 629 W1000 ∧ cycComplexity W1000 22 < 1000 ∧
      (∀ x0, iterT 1000 x0 = x0 → oddCount 1000 x0 = 629 →
        (∀ i j, i < j → j < 1000 → iterT i x0 ≠ iterT j x0) → parityWord 1000 x0 ≠ W1000)) ∧
    (Nat.gcd 5000 3153 = 1 ∧ 3 ^ 3153 < 2 ^ 5000 ∧ 2 * 3 ^ 3153 ≤ 2 ^ 5000 ∧
      W5000_P7.length = 5000 ∧ ones W5000_P7 = 3153 ∧ deficitMinus W5000_P7 ≤ 2 ∧
      263 ≤ deltaCyc 5000 3153 W5000_P7 ∧ cycComplexity W5000_P7 30 < 5000 ∧
      (∀ x0, iterT 5000 x0 = x0 → oddCount 5000 x0 = 3153 →
        (∀ i j, i < j → j < 5000 → iterT i x0 ≠ iterT j x0) → parityWord 5000 x0 ≠ W5000_P7) ∧
      W5000_Y16.length = 5000 ∧ ones W5000_Y16 = 3153 ∧ deficitMinus W5000_Y16 ≤ 2 ∧
      115 ≤ deltaCyc 5000 3153 W5000_Y16 ∧ cycComplexity W5000_Y16 30 < 5000 ∧
      (∀ x0, iterT 5000 x0 = x0 → oddCount 5000 x0 = 3153 →
        (∀ i j, i < j → j < 5000 → iterT i x0 ≠ iterT j x0) → parityWord 5000 x0 ≠ W5000_Y16)) := by
  intro W1000 W5000_P7 W5000_Y16
  have h1000_gcd : Nat.gcd 1000 629 = 1 := by decide
  have h1000_32 : 3 ^ 629 < 2 ^ 1000 := by
    rw [← fastPow_eq_s21f 3 629 (by decide), ← fastPow_eq_s21f 2 1000 (by decide)]
    decide
  have h1000_23 : 2 * 3 ^ 629 ≤ 2 ^ 1000 := by
    rw [← fastPow_eq_s21f 3 629 (by decide), ← fastPow_eq_s21f 2 1000 (by decide)]
    decide
  have hm1000 : Nat.min 629 (1000 - 629) = 371 := by decide
  have he1000_len : (eP7 371).length = Nat.min 629 (1000 - 629) := by rw [eP7_length, hm1000]
  have h1000_def : deficitMinus W1000 ≤ 2 :=
    (deficitMinus_familyA_le_two 1000 629 (eP7 371) (by decide) (by decide)).2
  have h1000_delta : 53 ≤ deltaCyc 1000 629 W1000 := by
    have := familyA_P7_deltaCyc_ge 1000 629 (371 / 7) (eP7 371) (by decide) (by decide) h1000_gcd he1000_len
      (eP7_hasDisjointP7 371)
    change 53 ≤ deltaCyc 1000 629 W1000 at this
    exact this
  have h1000_cyc : cycComplexity W1000 22 < 1000 := by
    have hca := cycComplexity_familyA_le 1000 629 (eP7 371) 22 (by decide) (by decide) he1000_len (by decide) (by decide)
    have hell : Nat.min (Nat.min 629 (1000 - 629)) ((22 * Nat.min 629 (1000 - 629) + 1000 - 1) / 1000 + 1) = 10 := by
      decide
    have hce := eP7_cycComplexity_le_s21f 371 10 (by decide)
    dsimp only at hca
    rw [hell] at hca
    exact Nat.lt_of_le_of_lt (Nat.le_trans hca (Nat.mul_le_mul_left _ hce)) (by decide)
  have h1000_excl : ∀ x0, iterT 1000 x0 = x0 → oddCount 1000 x0 = 629 →
      (∀ i j, i < j → j < 1000 → iterT i x0 ≠ iterT j x0) → parityWord 1000 x0 ≠ W1000 := by
    intro x0 hcyc hodd hprim hpw
    have hF : F_tier1_pw 629 = 978 := by decide
    have h3pow : 3 ^ (deficitMinus W1000) ≤ 9 := Nat.pow_le_pow_right (by decide) h1000_def
    have hL : (F_tier1_pw 629 + 1) * 629 * 3 ^ (deficitMinus (parityWord 1000 x0)) < 2 ^ (22 + 1) := by
      rw [hpw, hF]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ h3pow) (by decide)
    have hc := theorem_CDE_unconditional_below_pw 1000 629 x0 22 (by decide) (by decide) (by decide)
      hcyc hodd hprim (by decide) hL
    rw [hpw] at hc
    omega
  have h5000_gcd : Nat.gcd 5000 3153 = 1 := by decide
  have h5000_32 : 3 ^ 3153 < 2 ^ 5000 := by
    rw [← fastPow_eq_s21f 3 3153 (by decide), ← fastPow_eq_s21f 2 5000 (by decide)]
    decide
  have h5000_23 : 2 * 3 ^ 3153 ≤ 2 ^ 5000 := by
    rw [← fastPow_eq_s21f 3 3153 (by decide), ← fastPow_eq_s21f 2 5000 (by decide)]
    decide
  have hm5000 : Nat.min 3153 (5000 - 3153) = 1847 := by decide
  have he5000_p7_len : (eP7 1847).length = Nat.min 3153 (5000 - 3153) := by rw [eP7_length, hm5000]
  have h5000_p7_def : deficitMinus W5000_P7 ≤ 2 :=
    (deficitMinus_familyA_le_two 5000 3153 (eP7 1847) (by decide) (by decide)).2
  have h5000_p7_delta : 263 ≤ deltaCyc 5000 3153 W5000_P7 := by
    have := familyA_P7_deltaCyc_ge 5000 3153 (1847 / 7) (eP7 1847) (by decide) (by decide) h5000_gcd he5000_p7_len
      (eP7_hasDisjointP7 1847)
    change 263 ≤ deltaCyc 5000 3153 W5000_P7 at this
    exact this
  have h5000_p7_cyc : cycComplexity W5000_P7 30 < 5000 := by
    have hca := cycComplexity_familyA_le 5000 3153 (eP7 1847) 30 (by decide) (by decide) he5000_p7_len (by decide) (by decide)
    have hell : Nat.min (Nat.min 3153 (5000 - 3153)) ((30 * Nat.min 3153 (5000 - 3153) + 5000 - 1) / 5000 + 1) = 13 := by
      decide
    have hce := eP7_cycComplexity_le_s21f 1847 13 (by decide)
    dsimp only at hca
    rw [hell] at hca
    exact Nat.lt_of_le_of_lt (Nat.le_trans hca (Nat.mul_le_mul_left _ hce)) (by decide)
  have h5000_p7_excl : ∀ x0, iterT 5000 x0 = x0 → oddCount 5000 x0 = 3153 →
      (∀ i j, i < j → j < 5000 → iterT i x0 ≠ iterT j x0) → parityWord 5000 x0 ≠ W5000_P7 := by
    intro x0 hcyc hodd hprim hpw
    have hF : F_tier1_pw 3153 = 59362 := by decide
    have h3pow : 3 ^ (deficitMinus W5000_P7) ≤ 9 := Nat.pow_le_pow_right (by decide) h5000_p7_def
    have hL : (F_tier1_pw 3153 + 1) * 3153 * 3 ^ (deficitMinus (parityWord 5000 x0)) < 2 ^ (30 + 1) := by
      rw [hpw, hF]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ h3pow) (by decide)
    have hc := theorem_CDE_unconditional_below_pw 5000 3153 x0 30 (by decide) (by decide) (by decide)
      hcyc hodd hprim (by decide) hL
    rw [hpw] at hc
    omega
  have hb5000 : (List.replicate 115 false).length = 1847 / 16 := by simp
  have he5000_y16_len : (buildY16Word 1847 (List.replicate 115 false)).length = Nat.min 3153 (5000 - 3153) := by
    rw [buildY16Word_length 1847 _ hb5000, hm5000]
  have h5000_y16_def : deficitMinus W5000_Y16 ≤ 2 :=
    (deficitMinus_familyA_le_two 5000 3153 _ (by decide) (by decide)).2
  have h5000_y16_delta : 115 ≤ deltaCyc 5000 3153 W5000_Y16 := by
    have := familyA_P7_deltaCyc_ge 5000 3153 (1847 / 16) _ (by decide) (by decide) h5000_gcd he5000_y16_len
      (buildY16Word_hasDisjointP7 1847 _ hb5000)
    change 115 ≤ deltaCyc 5000 3153 W5000_Y16 at this
    exact this
  have h5000_y16_cyc : cycComplexity W5000_Y16 30 < 5000 := by
    have hca := cycComplexity_familyA_le 5000 3153 _ 30 (by decide) (by decide) he5000_y16_len (by decide) (by decide)
    have hell : Nat.min (Nat.min 3153 (5000 - 3153)) ((30 * Nat.min 3153 (5000 - 3153) + 5000 - 1) / 5000 + 1) = 13 := by
      decide
    have hce := buildY16Word_cycComplexity_le 1847 13 _ hb5000 (by decide)
    dsimp only at hca
    rw [hell] at hca
    exact Nat.lt_of_le_of_lt (Nat.le_trans hca (Nat.mul_le_mul_left _ hce)) (by decide)
  have h5000_y16_excl : ∀ x0, iterT 5000 x0 = x0 → oddCount 5000 x0 = 3153 →
      (∀ i j, i < j → j < 5000 → iterT i x0 ≠ iterT j x0) → parityWord 5000 x0 ≠ W5000_Y16 := by
    intro x0 hcyc hodd hprim hpw
    have hF : F_tier1_pw 3153 = 59362 := by decide
    have h3pow : 3 ^ (deficitMinus W5000_Y16) ≤ 9 := Nat.pow_le_pow_right (by decide) h5000_y16_def
    have hL : (F_tier1_pw 3153 + 1) * 3153 * 3 ^ (deficitMinus (parityWord 5000 x0)) < 2 ^ (30 + 1) := by
      rw [hpw, hF]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ h3pow) (by decide)
    have hc := theorem_CDE_unconditional_below_pw 5000 3153 x0 30 (by decide) (by decide) (by decide)
      hcyc hodd hprim (by decide) hL
    rw [hpw] at hc
    omega
  exact ⟨⟨h1000_gcd, h1000_32, h1000_23, phiFamilyA_length 1000 629 _, phiFamilyA_ones 1000 629 _ (by decide) (by decide),
      h1000_def, h1000_delta, h1000_cyc, h1000_excl⟩,
    ⟨h5000_gcd, h5000_32, h5000_23, phiFamilyA_length 5000 3153 _, phiFamilyA_ones 5000 3153 _ (by decide) (by decide),
      h5000_p7_def, h5000_p7_delta, h5000_p7_cyc, h5000_p7_excl,
      phiFamilyA_length 5000 3153 _, phiFamilyA_ones 5000 3153 _ (by decide) (by decide),
      h5000_y16_def, h5000_y16_delta, h5000_y16_cyc, h5000_y16_excl⟩⟩

/-! ## Section 3: Family B Combinatorics (`S21-FamilyB-Combinatorics`, Tier 1, `(d)`/`(e)`) -/

/-- Piecewise segment partition of `(N, r)` into `M ≥ 1` segments with `1 ≤ n_j` and `r_j ≤ n_j`. -/
structure SegmentPartition (N r M : Nat) where
  ns : List Nat
  rs : List Nat
  hM : 1 ≤ M
  hlenN : ns.length = M
  hlenR : rs.length = M
  hns_pos : ∀ j (hj : j < M), 1 ≤ ns[j]'(by rw [hlenN]; exact hj)
  hrs_le : ∀ j (hj : j < M), rs[j]'(by rw [hlenR]; exact hj) ≤ ns[j]'(by rw [hlenN]; exact hj)
  hsumN : ns.sum = N
  hsumR : rs.sum = r

/-- Construct a piecewise Christoffel Family B word by flattening `dStar n_j r_j` over segments. -/
def buildFamilyBWord (ns rs : List Nat) : List Bool :=
  (List.zipWith dStar ns rs).flatten

/-- Segment-boundary cumulative discrepancy bound `max_{a,b} (A_seg[a] - A_seg[b]) ≤ N * DeltaB`. -/
def segDiscrepancyBound (N r M DeltaB : Nat) (P : SegmentPartition N r M) : Prop :=
  ∀ k1 k2 : Nat, k1 ≤ M → k2 ≤ M →
    ((P.ns.take k1).sum * r : Int) - (N * (P.rs.take k1).sum : Int) -
      (((P.ns.take k2).sum * r : Int) - (N * (P.rs.take k2).sum : Int)) ≤ (N * DeltaB : Int)

/-- Membership predicate for the canonical piecewise-Christoffel Family `F_B(M, Phi; DeltaB)`. -/
def InFamilyB (N r M DeltaB : Nat) (W : List Bool) : Prop :=
  ∃ P : SegmentPartition N r M, W = buildFamilyBWord P.ns P.rs ∧ segDiscrepancyBound N r M DeltaB P

private theorem buildFamilyBWord_spec_s21f (ns rs : List Nat) (hlen : ns.length = rs.length)
    (hbd : ∀ j (hj : j < ns.length), 1 ≤ ns[j]'hj ∧ rs[j]'(by rw [← hlen]; exact hj) ≤ ns[j]'hj) :
    (buildFamilyBWord ns rs).length = ns.sum ∧ ones (buildFamilyBWord ns rs) = rs.sum := by
  induction ns generalizing rs with
  | nil =>
    cases rs with
    | nil => simp [buildFamilyBWord, ones]
    | cons _ _ => simp at hlen
  | cons n ns' ih =>
    cases rs with
    | nil => simp at hlen
    | cons r' rs' =>
      have hbd0 := hbd 0 (by simp)
      simp only [List.getElem_cons_zero] at hbd0
      have hlen' : ns'.length = rs'.length := by simp at hlen; exact hlen
      have hbd' : ∀ j (hj : j < ns'.length), 1 ≤ ns'[j]'hj ∧ rs'[j]'(by rw [← hlen']; exact hj) ≤ ns'[j]'hj := by
        intro j hj
        have := hbd (j + 1) (by simp; exact hj)
        simpa using this
      obtain ⟨ih_len, ih_ones⟩ := ih rs' hlen' hbd'
      unfold buildFamilyBWord
      simp only [List.zipWith_cons_cons, List.flatten_cons, List.length_append, ones_append,
        List.sum_cons, dStar_length, dStar_ones n r' hbd0.1 hbd0.2]
      exact ⟨by change n + (buildFamilyBWord ns' rs').length = n + ns'.sum; rw [ih_len],
        by change r' + ones (buildFamilyBWord ns' rs') = r' + rs'.sum; rw [ih_ones]⟩

theorem buildFamilyBWord_length_ones {N r M : Nat} (P : SegmentPartition N r M) :
    (buildFamilyBWord P.ns P.rs).length = N ∧ ones (buildFamilyBWord P.ns P.rs) = r := by
  have hlen : P.ns.length = P.rs.length := P.hlenN.trans P.hlenR.symm
  have hbd : ∀ j (hj : j < P.ns.length), 1 ≤ P.ns[j]'hj ∧ P.rs[j]'(by rw [← hlen]; exact hj) ≤ P.ns[j]'hj := by
    intro j hj
    have hjM : j < M := by rw [← P.hlenN]; exact hj
    exact ⟨P.hns_pos j hjM, P.hrs_le j hjM⟩
  have h := buildFamilyBWord_spec_s21f P.ns P.rs hlen hbd
  rw [P.hsumN, P.hsumR] at h
  exact h

private theorem buildFamilyBWord_take_drop_s21f :
    ∀ (k : Nat) (ns rs : List Nat), k ≤ ns.length → ns.length = rs.length →
      buildFamilyBWord ns rs = buildFamilyBWord (ns.take k) (rs.take k) ++ buildFamilyBWord (ns.drop k) (rs.drop k) := by
  intro k
  induction k with
  | zero =>
    intro ns rs _ _
    simp [buildFamilyBWord]
  | succ k ih =>
    intro ns rs hk hlen
    cases ns with
    | nil => simp at hk
    | cons n ns' =>
      cases rs with
      | nil => simp at hlen
      | cons r' rs' =>
        have hk' : k ≤ ns'.length := by simp at hk; exact hk
        have hlen' : ns'.length = rs'.length := by simp at hlen; exact hlen
        have hrec := ih ns' rs' hk' hlen'
        unfold buildFamilyBWord at hrec ⊢
        simp only [List.take_succ_cons, List.drop_succ_cons, List.zipWith_cons_cons, List.flatten_cons, List.append_assoc]
        congr 1

private theorem list_sum_take_succ_s21f (l : List Nat) (k : Nat) (hk : k < l.length) :
    (l.take (k + 1)).sum = (l.take k).sum + l[k]'hk := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.take_succ_cons, List.sum_cons, List.getElem_cons_succ]
      rw [ih k (by simp at hk; exact hk), Nat.add_assoc]

private theorem dStar_zero_s21f (n : Nat) (hn : 1 ≤ n) :
    dStar n 0 = List.replicate n false := by
  apply List.ext_getElem
  · rw [dStar_length, List.length_replicate]
  · intro i hi1 _
    rw [dStar_length] at hi1
    unfold dStar
    simp only [List.getElem_map, List.getElem_range, List.getElem_replicate, Nat.mul_zero, Nat.zero_add]
    have hdiv : (n - 1) / n = 0 := Nat.div_eq_of_lt (by omega)
    rw [hdiv]
    rfl

private theorem dStar_full_s21f (n : Nat) (hn : 1 ≤ n) :
    dStar n n = List.replicate n true := by
  apply List.ext_getElem
  · rw [dStar_length, List.length_replicate]
  · intro i hi1 _
    rw [dStar_length] at hi1
    unfold dStar
    simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
    have h1 : (i * n + n - 1) / n = i := by
      have : i * n + n - 1 = (n - 1) + i * n := by omega
      rw [this, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt (by omega : n - 1 < n), Nat.zero_add]
    have h2 : ((i + 1) * n + n - 1) / n = i + 1 := by
      have : (i + 1) * n + n - 1 = (n - 1) + (i + 1) * n := by omega
      rw [this, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt (by omega : n - 1 < n), Nat.zero_add]
    rw [h1, h2]
    simp [Nat.lt_succ_self]

private theorem drop_take_eq_cyclicWindow_s21f (w : List Bool) (u L : Nat)
    (hL : 1 ≤ L) (h : u + L ≤ w.length) :
    (w.drop u).take L = cyclicWindow w L u := by
  have hw0 : w.length ≠ 0 := by omega
  unfold cyclicWindow rotL
  rw [if_neg hw0, Nat.mod_eq_of_lt (by omega : u < w.length),
      List.take_append_of_le_length (by rw [List.length_drop]; omega)]

private theorem drop_buildFamilyBWord_seg_s21f :
    ∀ (j : Nat) (ns rs : List Nat) (hj : j < ns.length) (hlen : ns.length = rs.length),
      (buildFamilyBWord ns rs).drop (ns.take j).sum =
        dStar (ns[j]'hj) (rs[j]'(by omega)) ++ buildFamilyBWord (ns.drop (j + 1)) (rs.drop (j + 1)) := by
  intro j
  induction j with
  | zero =>
    intro ns rs hj hlen
    cases ns with
    | nil => simp at hj
    | cons n ns' =>
      cases rs with
      | nil => simp at hlen
      | cons r' rs' =>
        simp [buildFamilyBWord]
  | succ j ih =>
    intro ns rs hj hlen
    cases ns with
    | nil => simp at hj
    | cons n ns' =>
      cases rs with
      | nil => simp at hlen
      | cons r' rs' =>
        have hj' : j < ns'.length := by simp at hj; exact hj
        have hlen' : ns'.length = rs'.length := by simp at hlen; exact hlen
        have hrec := ih ns' rs' hj' hlen'
        unfold buildFamilyBWord at hrec ⊢
        simp only [List.take_succ_cons, List.sum_cons, List.drop_succ_cons, List.zipWith_cons_cons,
          List.flatten_cons, List.getElem_cons_succ]
        rw [← List.drop_drop]
        rw [List.drop_append_of_le_length (by rw [dStar_length]; exact Nat.le_refl _)]
        have hdrop0 : (dStar n r').drop n = [] := by
          have hlen_ds : n = (dStar n r').length := (dStar_length n r').symm
          conv => lhs; arg 1; rw [hlen_ds]
          exact List.drop_length (dStar n r')
        rw [hdrop0, List.nil_append]
        exact hrec

private theorem list_sum_take_le_s21f (l : List Nat) (k : Nat) : (l.take k).sum ≤ l.sum := by
  induction l generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k => simp only [List.take_succ_cons, List.sum_cons]; have := ih k; omega

private theorem segLinearCover_s21f (n r' L : Nat) (hn : 1 ≤ n) (hr' : r' ≤ n)
    (hL : 1 ≤ L) (hLn : L ≤ n) :
    ∃ ws : List (List Bool), ws.length ≤ L + 1 ∧
      ∀ u : Nat, u + L ≤ n → ((dStar n r').drop u).take L ∈ ws := by
  by_cases hr0 : r' = 0
  · subst hr0
    refine ⟨[List.replicate L false], by simp, fun u hu => ?_⟩
    rw [dStar_zero_s21f n hn]
    have heq : ((List.replicate n false).drop u).take L = List.replicate L false := by
      apply List.ext_getElem
      · simp only [List.length_take, List.length_drop, List.length_replicate]; omega
      · intro i hi1 _
        simp only [List.length_take, List.length_drop, List.length_replicate] at hi1
        rw [List.getElem_take, List.getElem_drop, List.getElem_replicate, List.getElem_replicate]
    rw [heq]; simp
  · by_cases hrn : r' = n
    · subst hrn
      refine ⟨[List.replicate L true], by simp, fun u hu => ?_⟩
      rw [dStar_full_s21f r' hn]
      have heq : ((List.replicate r' true).drop u).take L = List.replicate L true := by
        apply List.ext_getElem
        · simp only [List.length_take, List.length_drop, List.length_replicate]; omega
        · intro i hi1 _
          simp only [List.length_take, List.length_drop, List.length_replicate] at hi1
          rw [List.getElem_take, List.getElem_drop, List.getElem_replicate, List.getElem_replicate]
      rw [heq]; simp
    · obtain ⟨ws, hws_len, hws_cov⟩ :=
        (christoffel_factor_complexity_le_succ n r' L (by omega) (by omega) hL hLn).1
      refine ⟨ws, hws_len, fun u hu => ?_⟩
      rw [drop_take_eq_cyclicWindow_s21f (dStar n r') u L hL (by rw [dStar_length]; exact hu)]
      exact hws_cov u

private theorem seg_decompose_s21f :
    ∀ (ns : List Nat), (∀ j (hj : j < ns.length), 1 ≤ ns[j]'hj) →
      ∀ s : Nat, s < ns.sum →
        ∃ j, ∃ hj : j < ns.length, ∃ u, u < ns[j]'hj ∧ s = (ns.take j).sum + u := by
  intro ns
  induction ns with
  | nil => intro _ s hs; simp at hs
  | cons n ns' ih =>
    intro hpos s hs
    simp only [List.sum_cons] at hs
    by_cases hsn : s < n
    · exact ⟨0, by simp, s, by simpa using hsn, by simp⟩
    · have hpos' : ∀ j (hj : j < ns'.length), 1 ≤ ns'[j]'hj := by
        intro j hj; simpa using hpos (j + 1) (by simp; exact hj)
      obtain ⟨j', hj', u, hu, heq⟩ := ih hpos' (s - n) (by omega)
      refine ⟨j' + 1, by simp; exact hj', u, by simpa using hu, ?_⟩
      simp only [List.take_succ_cons, List.sum_cons]
      omega

private theorem flatMap_length_le_s21f {α β : Type _} (xs : List α) (f : α → List β) (B : Nat)
    (hB : ∀ x ∈ xs, (f x).length ≤ B) :
    (xs.flatMap f).length ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs' ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have hx := hB x (List.mem_cons_self _ _)
    have hxs := ih (fun y hy => hB y (List.mem_cons_of_mem _ hy))
    omega

/-- **Lemma B1 (`familyB_cycComplexity_le`, Tier 1, `(d)`/`(e)`)**:
    For every `W ∈ F_B(M, Phi; DeltaB)`, `cycComplexity W L ≤ 2 * M * L` for `1 ≤ L`,
    and `cycComplexity W L ≤ M * (2 * L + 2)` for all `L : Nat`. -/
theorem familyB_cycComplexity_le (N r M DeltaB L : Nat) (W : List Bool)
    (hW : InFamilyB N r M DeltaB W) :
    (1 ≤ L → cycComplexity W L ≤ 2 * M * L) ∧ cycComplexity W L ≤ M * (2 * L + 2) := by
  rcases hW with ⟨P, rfl, _⟩
  obtain ⟨hW_len, _⟩ := buildFamilyBWord_length_ones P
  have hM1 := P.hM
  by_cases hL0 : L = 0
  · subst hL0
    refine ⟨fun h1 => by omega, ?_⟩
    have hinv := dedupWords_invariants (cyclicWindows (buildFamilyBWord P.ns P.rs) 0)
    have hsub : ∀ z ∈ dedupWords (cyclicWindows (buildFamilyBWord P.ns P.rs) 0), z ∈ [[]] := by
      intro z hz
      rcases List.mem_map.mp ((hinv.2 z).mp hz) with ⟨s, _, rfl⟩
      simp [cyclicWindow]
    have hle := nodup_length_le_of_subset _ [[]] hinv.1 hsub
    change cycComplexity (buildFamilyBWord P.ns P.rs) 0 ≤ 1 at hle
    have : 1 ≤ M * (2 * 0 + 2) := by
      calc 1 ≤ M := hM1
        _ ≤ M * 2 := Nat.le_mul_of_pos_right M (by decide)
    exact Nat.le_trans hle this
  · have hL : 1 ≤ L := by omega
    let W0 := buildFamilyBWord P.ns P.rs
    have hseg_cov : ∀ j : Nat, ∃ cov : List (List Bool), cov.length ≤ 2 * L ∧
        (∀ hj : j < M, ∀ u < P.ns[j]'(by rw [P.hlenN]; exact hj),
          cyclicWindow W0 L ((P.ns.take j).sum + u) ∈ cov) := by
      intro j
      by_cases hjM : j < M
      · let nj := P.ns[j]'(by rw [P.hlenN]; exact hjM)
        let rj := P.rs[j]'(by rw [P.hlenR]; exact hjM)
        let tj := (P.ns.take j).sum
        have hnj1 : 1 ≤ nj := P.hns_pos j hjM
        have hrj : rj ≤ nj := P.hrs_le j hjM
        by_cases hLnj : L ≤ nj
        · obtain ⟨ws, hws_len, hws_cov⟩ := segLinearCover_s21f nj rj L hnj1 hrj hL hLnj
          let seam := (List.range (L - 1)).map fun d =>
            cyclicWindow W0 L (tj + nj - (L - 1) + d)
          refine ⟨ws ++ seam, ?_, fun _ u hu => ?_⟩
          · rw [List.length_append]
            have hs_len : seam.length = L - 1 := by dsimp [seam]; rw [List.length_map, List.length_range]
            omega
          · by_cases huL : u + L ≤ nj
            · apply List.mem_append_left
              have hdrop_mem := hws_cov u huL
              have hW_sub : tj + u + L ≤ W0.length := by
                have hsum_le : (P.ns.take (j + 1)).sum ≤ P.ns.sum :=
                  list_sum_take_le_s21f P.ns (j + 1)
                have hsucc : (P.ns.take (j + 1)).sum = tj + nj :=
                  list_sum_take_succ_s21f P.ns j (by rw [P.hlenN]; exact hjM)
                rw [hW_len, ← P.hsumN]
                omega
              have hwin_eq : cyclicWindow W0 L (tj + u) = ((dStar nj rj).drop u).take L := by
                rw [← drop_take_eq_cyclicWindow_s21f W0 (tj + u) L hL hW_sub]
                have hd1 := drop_buildFamilyBWord_seg_s21f j P.ns P.rs (by rw [P.hlenN]; exact hjM) (P.hlenN.trans P.hlenR.symm)
                rw [← List.drop_drop]
                change (((buildFamilyBWord P.ns P.rs).drop tj).drop u).take L = ((dStar nj rj).drop u).take L
                rw [hd1, List.drop_append_of_le_length (by rw [dStar_length]; exact Nat.le_of_lt hu),
                  List.take_append_of_le_length (by rw [List.length_drop, dStar_length]; omega)]
              rw [hwin_eq]
              exact hdrop_mem
            · apply List.mem_append_right
              apply List.mem_map.mpr
              refine ⟨u - (nj - (L - 1)), List.mem_range.mpr (by omega), ?_⟩
              congr 1; omega
        · refine ⟨(List.range nj).map fun u => cyclicWindow W0 L (tj + u), ?_, fun _ u hu => ?_⟩
          · rw [List.length_map, List.length_range]; omega
          · exact List.mem_map.mpr ⟨u, List.mem_range.mpr hu, rfl⟩
      · exact ⟨[], by simp, fun hj => absurd hj hjM⟩
    let covFn : Nat → List (List Bool) := fun j => Classical.choose (hseg_cov j)
    let cand := (List.range M).flatMap covFn
    have hcand_len : cand.length ≤ 2 * M * L := by
      have hfm := flatMap_length_le_s21f (List.range M) covFn (2 * L)
        (fun j _ => (Classical.choose_spec (hseg_cov j)).1)
      rw [List.length_range] at hfm
      dsimp [cand]
      have ha : M * (2 * L) = 2 * M * L := by ac_rfl
      omega
    have hinv := dedupWords_invariants (cyclicWindows W0 L)
    have hsub : ∀ z ∈ dedupWords (cyclicWindows W0 L), z ∈ cand := by
      intro z hz
      rcases List.mem_map.mp ((hinv.2 z).mp hz) with ⟨s, hs_mem, rfl⟩
      have hs_N : s < P.ns.sum := by
        rw [List.mem_range, hW_len, ← P.hsumN] at hs_mem; exact hs_mem
      obtain ⟨j, hj, u, hu, hs_eq⟩ := seg_decompose_s21f P.ns
        (fun j hj => P.hns_pos j (by rw [← P.hlenN]; exact hj)) s hs_N
      have hjM : j < M := by rw [← P.hlenN]; exact hj
      rw [hs_eq]
      exact List.mem_flatMap.mpr
        ⟨j, List.mem_range.mpr hjM, (Classical.choose_spec (hseg_cov j)).2 hjM u hu⟩
    have hbound : cycComplexity W0 L ≤ 2 * M * L :=
      Nat.le_trans (nodup_length_le_of_subset _ cand hinv.1 hsub) hcand_len
    have hcons : 2 * M * L ≤ M * (2 * L + 2) := by
      have h1 : M * (2 * L + 2) = 2 * M * L + 2 * M := by
        calc M * (2 * L + 2) = M * (2 * L) + M * 2 := Nat.mul_add M (2 * L) 2
          _ = 2 * M * L + 2 * M := by rw [Nat.mul_left_comm M 2 L, Nat.mul_comm M 2, Nat.mul_assoc 2 M L]
      omega
    exact ⟨fun _ => hbound, Nat.le_trans hbound hcons⟩

private theorem dStar_ones_take_int_s21f (n r u : Nat) (hn : 1 ≤ n) (hr : r ≤ n) (hu : u ≤ n) :
    (0 : Int) ≤ (n : Int) * (ones ((dStar n r).take u) : Int) - ((u * r : Nat) : Int) ∧
    (n : Int) * (ones ((dStar n r).take u) : Int) - ((u * r : Nat) : Int) ≤ (n : Int) - 1 := by
  rw [dStar_ones_take n r u hn hr hu]
  have hdm := Nat.div_add_mod (u * r + n - 1) n
  have hmod := Nat.mod_lt (u * r + n - 1) hn
  omega

private theorem seg_A_identity_int_s21f (N r nj rj tj u Rj o : Int) :
    nj * ((tj + u) * r - N * (Rj + o)) =
      (nj - u) * (tj * r - N * Rj) + u * ((tj + nj) * r - N * (Rj + rj)) -
        N * (nj * o - u * rj) := by
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul]
  have ha1 : nj * (tj * r) = (nj * tj) * r := (Int.mul_assoc nj tj r).symm
  have ha2 : nj * (u * r) = u * (nj * r) := by rw [← Int.mul_assoc, Int.mul_comm nj u, Int.mul_assoc]
  have ha3 : u * (tj * r) = (u * tj) * r := (Int.mul_assoc u tj r).symm
  have ha4 : u * (nj * r) = (u * nj) * r := (Int.mul_assoc u nj r).symm
  have hb1 : nj * (N * Rj) = N * (nj * Rj) := Int.mul_left_comm nj N Rj
  have hb2 : u * (N * Rj) = N * (u * Rj) := Int.mul_left_comm u N Rj
  have hb3 : u * (N * rj) = N * (u * rj) := Int.mul_left_comm u N rj
  have hb4 : nj * (N * o) = N * (nj * o) := Int.mul_left_comm nj N o
  omega

private theorem convex4_comb_bound_int_s21f (a00 a01 a10 a11 B : Int)
    (n1 u1 n2 u2 : Int) (hn1 : 0 ≤ n1 - u1) (hu1 : 0 ≤ u1) (hn2 : 0 ≤ n2 - u2) (hu2 : 0 ≤ u2)
    (h00 : a00 ≤ B) (h01 : a01 ≤ B) (h10 : a10 ≤ B) (h11 : a11 ≤ B) :
    (n1 - u1) * (n2 - u2) * a00 + (n1 - u1) * u2 * a01 + u1 * (n2 - u2) * a10 + u1 * u2 * a11 ≤
      n1 * n2 * B := by
  have h1 := Int.mul_le_mul_of_nonneg_left h00 (Int.mul_nonneg hn1 hn2)
  have h2 := Int.mul_le_mul_of_nonneg_left h01 (Int.mul_nonneg hn1 hu2)
  have h3 := Int.mul_le_mul_of_nonneg_left h10 (Int.mul_nonneg hu1 hn2)
  have h4 := Int.mul_le_mul_of_nonneg_left h11 (Int.mul_nonneg hu1 hu2)
  have hsum : (n1 - u1) * (n2 - u2) * B + (n1 - u1) * u2 * B + u1 * (n2 - u2) * B + u1 * u2 * B =
      n1 * n2 * B := by
    have hs1 : (n1 - u1) * (n2 - u2) * B + (n1 - u1) * u2 * B = (n1 - u1) * n2 * B := by
      rw [← Int.add_mul, ← Int.mul_add]; congr 2; omega
    have hs2 : u1 * (n2 - u2) * B + u1 * u2 * B = u1 * n2 * B := by
      rw [← Int.add_mul, ← Int.mul_add]; congr 2; omega
    have hs3 : (n1 - u1) * n2 * B + u1 * n2 * B = n1 * n2 * B := by
      rw [← Int.add_mul, ← Int.add_mul]; congr 2; omega
    omega
  omega

private theorem getElem_le_sum_s21f (l : List Nat) (j : Nat) (hj : j < l.length) :
    l[j]'hj ≤ l.sum := by
  induction l generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.getElem_cons_succ, List.sum_cons]
      have h1 := ih j (by simp at hj; exact hj)
      omega

private theorem head_le_sum_s21f (l : List Nat) (hl : 0 < l.length) : l[0]'hl ≤ l.sum := by
  cases l with
  | nil => simp at hl
  | cons x xs => simp

/-- **Lemma B2 (`familyB_deficitMinus_le`, Tier 1, `(e)`)**:
    For every `W ∈ F_B(M, Phi; DeltaB)`, `deficitMinus W ≤ DeltaB + 1` (and `≤ DeltaB + 2`). -/
theorem familyB_deficitMinus_le (N r M DeltaB : Nat) (W : List Bool)
    (hW : InFamilyB N r M DeltaB W) :
    deficitMinus W ≤ DeltaB + 1 ∧ deficitMinus W ≤ DeltaB + 2 := by
  rcases hW with ⟨P, rfl, hdisc⟩
  let W0 := buildFamilyBWord P.ns P.rs
  obtain ⟨hW_len, hW_ones⟩ := buildFamilyBWord_length_ones P
  have hM1 := P.hM
  have hN1 : 1 ≤ N := by
    have h0 := P.hns_pos 0 hM1
    have hle : P.ns[0]'(by rw [P.hlenN]; exact hM1) ≤ P.ns.sum :=
      head_le_sum_s21f P.ns (by rw [P.hlenN]; exact hM1)
    rw [P.hsumN] at hle; omega
  let A_W : Nat → Int := fun t => (t * r : Int) - (N * ones (W0.take t) : Int)
  let A_seg : Nat → Int := fun k => ((P.ns.take k).sum * r : Int) - (N * (P.rs.take k).sum : Int)
  have htake_ones : ∀ j (hj : j < M) u (hu : u ≤ P.ns[j]'(by rw [P.hlenN]; exact hj)),
      ones (W0.take ((P.ns.take j).sum + u)) =
        (P.rs.take j).sum + ones ((dStar (P.ns[j]'(by rw [P.hlenN]; exact hj)) (P.rs[j]'(by rw [P.hlenR]; exact hj))).take u) := by
    intro j hj u hu
    have hlen_eq : P.ns.length = P.rs.length := P.hlenN.trans P.hlenR.symm
    have hpre_spec := buildFamilyBWord_spec_s21f (P.ns.take j) (P.rs.take j)
      (by rw [List.length_take, List.length_take, P.hlenN, P.hlenR])
      (fun k hk => by
        have hk' : k < j := by rw [List.length_take, P.hlenN] at hk; omega
        have hkM : k < M := by omega
        rw [List.getElem_take, List.getElem_take]
        exact ⟨P.hns_pos k hkM, P.hrs_le k hkM⟩)
    have hsp := buildFamilyBWord_take_drop_s21f j P.ns P.rs (by rw [P.hlenN]; omega) hlen_eq
    have hdrop_eq := drop_buildFamilyBWord_seg_s21f j P.ns P.rs (by rw [P.hlenN]; exact hj) hlen_eq
    have hd_drop : buildFamilyBWord (P.ns.drop j) (P.rs.drop j) =
        dStar (P.ns[j]'(by rw [P.hlenN]; exact hj)) (P.rs[j]'(by rw [P.hlenR]; exact hj)) ++
          buildFamilyBWord (P.ns.drop (j + 1)) (P.rs.drop (j + 1)) := by
      have hdrop_take : (buildFamilyBWord P.ns P.rs).drop (P.ns.take j).sum =
          buildFamilyBWord (P.ns.drop j) (P.rs.drop j) := by
        conv => lhs; rw [hsp]
        rw [List.drop_append_of_le_length (by rw [hpre_spec.1]; exact Nat.le_refl _)]
        have h0 : (buildFamilyBWord (P.ns.take j) (P.rs.take j)).drop (P.ns.take j).sum = [] := by
          conv => lhs; rw [← hpre_spec.1]
          exact List.drop_length _
        rw [h0, List.nil_append]
      rw [← hdrop_take]; exact hdrop_eq
    have hW_take : W0.take ((P.ns.take j).sum + u) =
        buildFamilyBWord (P.ns.take j) (P.rs.take j) ++
          (dStar (P.ns[j]'(by rw [P.hlenN]; exact hj)) (P.rs[j]'(by rw [P.hlenR]; exact hj))).take u := by
      change (buildFamilyBWord P.ns P.rs).take ((P.ns.take j).sum + u) = _
      rw [hsp, hd_drop, take_append_s21f, hpre_spec.1,
          List.take_of_length_le (by rw [hpre_spec.1]; exact Nat.le_add_right _ _)]
      have hsub : (P.ns.take j).sum + u - (P.ns.take j).sum = u := by omega
      rw [hsub, List.take_append_of_le_length (by rw [dStar_length]; exact hu)]
    rw [hW_take, ones_append, hpre_spec.2]
  have hAW_diff : ∀ t1 t2 : Nat, t1 < N → t2 < N →
      A_W t1 - A_W t2 < (N : Int) * ((DeltaB : Int) + 1) := by
    intro t1 t2 ht1 ht2
    have h1sum : t1 < P.ns.sum := by rw [P.hsumN]; exact ht1
    have h2sum : t2 < P.ns.sum := by rw [P.hsumN]; exact ht2
    obtain ⟨j1, hj1, u1, hu1, ht1_eq⟩ := seg_decompose_s21f P.ns
      (fun j hj => P.hns_pos j (by rw [← P.hlenN]; exact hj)) t1 h1sum
    obtain ⟨j2, hj2, u2, hu2, ht2_eq⟩ := seg_decompose_s21f P.ns
      (fun j hj => P.hns_pos j (by rw [← P.hlenN]; exact hj)) t2 h2sum
    have hj1M : j1 < M := by rw [← P.hlenN]; exact hj1
    have hj2M : j2 < M := by rw [← P.hlenN]; exact hj2
    let n1 := P.ns[j1]'hj1
    let r1 := P.rs[j1]'(by rw [P.hlenR]; exact hj1M)
    let n2 := P.ns[j2]'hj2
    let r2 := P.rs[j2]'(by rw [P.hlenR]; exact hj2M)
    have hn1_pos : 1 ≤ n1 := P.hns_pos j1 hj1M
    have hr1_le : r1 ≤ n1 := P.hrs_le j1 hj1M
    have hn2_pos : 1 ≤ n2 := P.hns_pos j2 hj2M
    have hr2_le : r2 ≤ n2 := P.hrs_le j2 hj2M
    let o1 := ones ((dStar n1 r1).take u1)
    let o2 := ones ((dStar n2 r2).take u2)
    have ho1_eq : ones (W0.take t1) = (P.rs.take j1).sum + o1 := by
      rw [ht1_eq]; exact htake_ones j1 hj1M u1 (Nat.le_of_lt hu1)
    have ho2_eq : ones (W0.take t2) = (P.rs.take j2).sum + o2 := by
      rw [ht2_eq]; exact htake_ones j2 hj2M u2 (Nat.le_of_lt hu2)
    have hseg1 : (n1 : Int) * A_W t1 =
        ((n1 : Int) - u1) * A_seg j1 + (u1 : Int) * A_seg (j1 + 1) -
          (N : Int) * ((n1 : Int) * o1 - (u1 * r1 : Int)) := by
      dsimp [A_W, A_seg]
      rw [ho1_eq, ht1_eq]
      have hsuccN := list_sum_take_succ_s21f P.ns j1 hj1
      have hsuccR := list_sum_take_succ_s21f P.rs j1 (by rw [P.hlenR]; exact hj1M)
      rw [hsuccN, hsuccR]
      simp only [Int.natCast_add, Int.natCast_mul]
      exact seg_A_identity_int_s21f N r n1 r1 ((P.ns.take j1).sum) u1 ((P.rs.take j1).sum) o1
    have hseg2 : (n2 : Int) * A_W t2 =
        ((n2 : Int) - u2) * A_seg j2 + (u2 : Int) * A_seg (j2 + 1) -
          (N : Int) * ((n2 : Int) * o2 - (u2 * r2 : Int)) := by
      dsimp [A_W, A_seg]
      rw [ho2_eq, ht2_eq]
      have hsuccN := list_sum_take_succ_s21f P.ns j2 hj2
      have hsuccR := list_sum_take_succ_s21f P.rs j2 (by rw [P.hlenR]; exact hj2M)
      rw [hsuccN, hsuccR]
      simp only [Int.natCast_add, Int.natCast_mul]
      exact seg_A_identity_int_s21f N r n2 r2 ((P.ns.take j2).sum) u2 ((P.rs.take j2).sum) o2
    have hdo1 := dStar_ones_take_int_s21f n1 r1 u1 hn1_pos hr1_le (Nat.le_of_lt hu1)
    have hdo2 := dStar_ones_take_int_s21f n2 r2 u2 hn2_pos hr2_le (Nat.le_of_lt hu2)
    have hseg1_ub : (n1 : Int) * A_W t1 ≤ ((n1 : Int) - u1) * A_seg j1 + (u1 : Int) * A_seg (j1 + 1) := by
      have hNn : 0 ≤ (N : Int) * ((n1 : Int) * o1 - (u1 * r1 : Int)) :=
        Int.mul_nonneg (by omega) (by simpa [Int.natCast_mul] using hdo1.1)
      omega
    have hseg2_lb : ((n2 : Int) - u2) * A_seg j2 + (u2 : Int) * A_seg (j2 + 1) - (N : Int) * ((n2 : Int) - 1) ≤
        (n2 : Int) * A_W t2 := by
      have hNn : (N : Int) * ((n2 : Int) * o2 - (u2 * r2 : Int)) ≤ (N : Int) * ((n2 : Int) - 1) :=
        Int.mul_le_mul_of_nonneg_left (by simpa [Int.natCast_mul] using hdo2.2) (by omega)
      omega
    have hmul_comb : (n1 : Int) * (n2 : Int) * (A_W t1 - A_W t2) ≤
        ((n1 : Int) - u1) * ((n2 : Int) - u2) * (A_seg j1 - A_seg j2) +
        ((n1 : Int) - u1) * (u2 : Int) * (A_seg j1 - A_seg (j2 + 1)) +
        (u1 : Int) * ((n2 : Int) - u2) * (A_seg (j1 + 1) - A_seg j2) +
        (u1 : Int) * (u2 : Int) * (A_seg (j1 + 1) - A_seg (j2 + 1)) +
        (n1 : Int) * ((N : Int) * ((n2 : Int) - 1)) := by
      have hA1 : (n2 : Int) * ((n1 : Int) * A_W t1) ≤
          (n2 : Int) * (((n1 : Int) - u1) * A_seg j1 + (u1 : Int) * A_seg (j1 + 1)) :=
        Int.mul_le_mul_of_nonneg_left hseg1_ub (by omega)
      have hA2 : (n1 : Int) * (((n2 : Int) - u2) * A_seg j2 + (u2 : Int) * A_seg (j2 + 1) - (N : Int) * ((n2 : Int) - 1)) ≤
          (n1 : Int) * ((n2 : Int) * A_W t2) :=
        Int.mul_le_mul_of_nonneg_left hseg2_lb (by omega)
      have hlhs_eq : (n1 : Int) * (n2 : Int) * (A_W t1 - A_W t2) =
          (n2 : Int) * ((n1 : Int) * A_W t1) - (n1 : Int) * ((n2 : Int) * A_W t2) := by
        rw [Int.mul_sub, Int.mul_assoc n1 n2 (A_W t2), Int.mul_comm n1 n2, Int.mul_assoc n2 n1 (A_W t1)]
      have hrhs_eq : (n2 : Int) * (((n1 : Int) - u1) * A_seg j1 + (u1 : Int) * A_seg (j1 + 1)) -
          (n1 : Int) * (((n2 : Int) - u2) * A_seg j2 + (u2 : Int) * A_seg (j2 + 1) - (N : Int) * ((n2 : Int) - 1)) =
          ((n1 : Int) - u1) * ((n2 : Int) - u2) * (A_seg j1 - A_seg j2) +
          ((n1 : Int) - u1) * (u2 : Int) * (A_seg j1 - A_seg (j2 + 1)) +
          (u1 : Int) * ((n2 : Int) - u2) * (A_seg (j1 + 1) - A_seg j2) +
          (u1 : Int) * (u2 : Int) * (A_seg (j1 + 1) - A_seg (j2 + 1)) +
          (n1 : Int) * ((N : Int) * ((n2 : Int) - 1)) := by
        have hp1 : (n2 : Int) * (((n1 : Int) - u1) * A_seg j1) =
            ((n1 : Int) - u1) * ((n2 : Int) - u2) * A_seg j1 + ((n1 : Int) - u1) * (u2 : Int) * A_seg j1 := by
          have hA : ((n1 : Int) - u1) * (n2 : Int) =
              ((n1 : Int) - u1) * ((n2 : Int) - u2) + ((n1 : Int) - u1) * (u2 : Int) := by
            rw [Int.mul_sub]; omega
          calc (n2 : Int) * (((n1 : Int) - u1) * A_seg j1)
              = (((n1 : Int) - u1) * A_seg j1) * (n2 : Int) := Int.mul_comm _ _
            _ = (((n1 : Int) - u1) * (n2 : Int)) * A_seg j1 := Int.mul_right_comm _ _ _
            _ = (((n1 : Int) - u1) * ((n2 : Int) - u2) + ((n1 : Int) - u1) * (u2 : Int)) * A_seg j1 := by rw [hA]
            _ = _ := Int.add_mul _ _ _
        have hp2 : (n2 : Int) * ((u1 : Int) * A_seg (j1 + 1)) =
            (u1 : Int) * ((n2 : Int) - u2) * A_seg (j1 + 1) + (u1 : Int) * (u2 : Int) * A_seg (j1 + 1) := by
          have hA : (u1 : Int) * (n2 : Int) =
              (u1 : Int) * ((n2 : Int) - u2) + (u1 : Int) * (u2 : Int) := by
            rw [Int.mul_sub]; omega
          calc (n2 : Int) * ((u1 : Int) * A_seg (j1 + 1))
              = ((u1 : Int) * A_seg (j1 + 1)) * (n2 : Int) := Int.mul_comm _ _
            _ = ((u1 : Int) * (n2 : Int)) * A_seg (j1 + 1) := Int.mul_right_comm _ _ _
            _ = ((u1 : Int) * ((n2 : Int) - u2) + (u1 : Int) * (u2 : Int)) * A_seg (j1 + 1) := by rw [hA]
            _ = _ := Int.add_mul _ _ _
        have hq1 : (n1 : Int) * (((n2 : Int) - u2) * A_seg j2) =
            ((n1 : Int) - u1) * ((n2 : Int) - u2) * A_seg j2 + (u1 : Int) * ((n2 : Int) - u2) * A_seg j2 := by
          have hA : (n1 : Int) * ((n2 : Int) - u2) =
              ((n1 : Int) - u1) * ((n2 : Int) - u2) + (u1 : Int) * ((n2 : Int) - u2) := by
            rw [Int.sub_mul]; omega
          calc (n1 : Int) * (((n2 : Int) - u2) * A_seg j2)
              = ((n1 : Int) * ((n2 : Int) - u2)) * A_seg j2 := (Int.mul_assoc _ _ _).symm
            _ = (((n1 : Int) - u1) * ((n2 : Int) - u2) + (u1 : Int) * ((n2 : Int) - u2)) * A_seg j2 := by rw [hA]
            _ = _ := Int.add_mul _ _ _
        have hq2 : (n1 : Int) * ((u2 : Int) * A_seg (j2 + 1)) =
            ((n1 : Int) - u1) * (u2 : Int) * A_seg (j2 + 1) + (u1 : Int) * (u2 : Int) * A_seg (j2 + 1) := by
          have hA : (n1 : Int) * (u2 : Int) =
              ((n1 : Int) - u1) * (u2 : Int) + (u1 : Int) * (u2 : Int) := by
            rw [Int.sub_mul]; omega
          calc (n1 : Int) * ((u2 : Int) * A_seg (j2 + 1))
              = ((n1 : Int) * (u2 : Int)) * A_seg (j2 + 1) := (Int.mul_assoc _ _ _).symm
            _ = (((n1 : Int) - u1) * (u2 : Int) + (u1 : Int) * (u2 : Int)) * A_seg (j2 + 1) := by rw [hA]
            _ = _ := Int.add_mul _ _ _
        simp only [Int.mul_add, Int.mul_sub]
        rw [hp1, hp2, hq1, hq2]
        simp only [Int.mul_sub]
        omega
      omega
    have hB00 := hdisc j1 j2 (by omega) (by omega)
    have hB01 := hdisc j1 (j2 + 1) (by omega) (by omega)
    have hB10 := hdisc (j1 + 1) j2 (by omega) (by omega)
    have hB11 := hdisc (j1 + 1) (j2 + 1) (by omega) (by omega)
    have hc4 := convex4_comb_bound_int_s21f
      (A_seg j1 - A_seg j2) (A_seg j1 - A_seg (j2 + 1))
      (A_seg (j1 + 1) - A_seg j2) (A_seg (j1 + 1) - A_seg (j2 + 1))
      ((N * DeltaB : Nat) : Int)
      (n1 : Int) (u1 : Int) (n2 : Int) (u2 : Int)
      (by omega) (by omega) (by omega) (by omega)
      (by simpa [A_seg] using hB00) (by simpa [A_seg] using hB01)
      (by simpa [A_seg] using hB10) (by simpa [A_seg] using hB11)
    have hstrict : (n1 : Int) * (n2 : Int) * (A_W t1 - A_W t2) <
        (n1 : Int) * (n2 : Int) * ((N : Int) * ((DeltaB : Int) + 1)) := by
      have h1 : (n1 : Int) * ((N : Int) * ((n2 : Int) - 1)) < (n1 : Int) * ((N : Int) * (n2 : Int)) := by
        apply Int.mul_lt_mul_of_pos_left _ (by omega)
        apply Int.mul_lt_mul_of_pos_left _ (by omega)
        omega
      have ha1 : (n1 : Int) * ((N : Int) * (n2 : Int)) = (n1 : Int) * (n2 : Int) * (N : Int) := by
        rw [Int.mul_comm (N : Int) (n2 : Int), ← Int.mul_assoc]
      have ha2 : (n1 : Int) * (n2 : Int) * ((N * DeltaB : Nat) : Int) + (n1 : Int) * (n2 : Int) * (N : Int) =
          (n1 : Int) * (n2 : Int) * ((N : Int) * ((DeltaB : Int) + 1)) := by
        rw [Int.natCast_mul, Int.mul_add, Int.mul_one, Int.mul_add]
      omega
    exact Int.lt_of_mul_lt_mul_left hstrict (by
      have : (0 : Int) < (n1 : Int) * (n2 : Int) := Int.mul_pos (by omega) (by omega)
      omega)
  have hspec : ∀ s < W0.length, ∀ i ≤ W0.length,
      i * ones W0 ≤ W0.length * (ones ((rotL s W0).take i) + (DeltaB + 1)) := by
    intro s hs i hi
    rw [hW_len] at hs hi ⊢
    rw [hW_ones]
    have hrot := ones_rotL_take_split_s21f W0 s i (by rw [hW_len]; exact hs) (by rw [hW_len]; exact hi)
    by_cases hsi : s + i ≤ N
    · by_cases hsi_eq : s + i = N
      · have hone_all := hrot.1 (by rw [hW_len]; exact hsi)
        rw [hsi_eq, show W0.take N = W0 from by rw [← hW_len]; exact List.take_length W0, hW_ones] at hone_all
        have hlt_diff := hAW_diff 0 s hN1 hs
        have hAW0 : A_W 0 = 0 := by simp [A_W, ones]
        rw [hAW0] at hlt_diff
        dsimp [A_W] at hlt_diff
        have hcast : ((i * r : Nat) : Int) - ((N * ones ((rotL s W0).take i) : Nat) : Int) =
            ((N * ones (W0.take s) : Nat) : Int) - ((s * r : Nat) : Int) := by
          simp only [Int.natCast_mul]
          have : (i : Int) + (s : Int) = (N : Int) := by omega
          have : (ones (W0.take s) : Int) + (ones ((rotL s W0).take i) : Int) = (r : Int) := by omega
          have h1 : (i : Int) * (r : Int) + (s : Int) * (r : Int) = (N : Int) * (r : Int) := by
            rw [← Int.add_mul]; congr 1
          have h2 : (N : Int) * (ones (W0.take s) : Int) + (N : Int) * (ones ((rotL s W0).take i) : Int) = (N : Int) * (r : Int) := by
            rw [← Int.mul_add]; congr 1
          omega
        have h1c : ((1 : Nat) : Int) = 1 := rfl
        simp only [Int.natCast_mul] at hlt_diff hcast ⊢
        have h_int : ((i * r : Nat) : Int) ≤ ((N * ones ((rotL s W0).take i) + N * (DeltaB + 1) : Nat) : Int) := by
          simp only [Int.natCast_add, Int.natCast_mul, h1c]
          omega
        exact Nat.le_trans (Int.ofNat_le.mp h_int) (Nat.le_of_eq (Nat.mul_add _ _ _).symm)
      · have hsi_lt : s + i < N := by omega
        have hlt_diff := hAW_diff (s + i) s hsi_lt hs
        have hone_eq := hrot.1 (by rw [hW_len]; exact hsi)
        dsimp [A_W] at hlt_diff
        have hmul1 : (((s + i) * r : Nat) : Int) - ((s * r : Nat) : Int) = ((i * r : Nat) : Int) := by
          simp only [Int.natCast_add, Int.natCast_mul, Int.add_mul]; omega
        have hmul2 : ((N * ones (W0.take (s + i)) : Nat) : Int) - ((N * ones (W0.take s) : Nat) : Int) =
            ((N * ones ((rotL s W0).take i) : Nat) : Int) := by
          simp only [Int.natCast_mul]
          rw [← hone_eq, Int.natCast_add, Int.mul_add]; omega
        have h1c : ((1 : Nat) : Int) = 1 := rfl
        simp only [Int.natCast_mul] at hlt_diff hmul1 hmul2 ⊢
        have h_int : ((i * r : Nat) : Int) ≤ ((N * ones ((rotL s W0).take i) + N * (DeltaB + 1) : Nat) : Int) := by
          simp only [Int.natCast_add, Int.natCast_mul, h1c]
          omega
        exact Nat.le_trans (Int.ofNat_le.mp h_int) (Nat.le_of_eq (Nat.mul_add _ _ _).symm)
    · have hN_lt : N < s + i := by omega
      have hmod_lt : s + i - N < N := by omega
      have hlt_diff := hAW_diff (s + i - N) s hmod_lt hs
      have hone_eq := hrot.2 (by rw [hW_len]; exact hN_lt)
      rw [hW_len, hW_ones] at hone_eq
      dsimp [A_W] at hlt_diff
      have hmul1 : (((s + i - N : Nat) * r : Nat) : Int) - ((s * r : Nat) : Int) =
          ((i * r : Nat) : Int) - ((N * r : Nat) : Int) := by
        simp only [Int.natCast_mul]
        have h1 : ((s + i - N : Nat) : Int) + (N : Int) = (s : Int) + (i : Int) := by omega
        have h2 : (((s + i - N : Nat) : Int) + (N : Int)) * (r : Int) = ((s : Int) + (i : Int)) * (r : Int) := by
          congr 1
        simp only [Int.add_mul] at h2
        omega
      have hmul2 : ((N * ones (W0.take (s + i - N)) : Nat) : Int) - ((N * ones (W0.take s) : Nat) : Int) =
          ((N * ones ((rotL s W0).take i) : Nat) : Int) - ((N * r : Nat) : Int) := by
        simp only [Int.natCast_mul]
        have h1 : (ones (W0.take s) : Int) + (ones ((rotL s W0).take i) : Int) =
            (r : Int) + (ones (W0.take (s + i - N)) : Int) := by omega
        have h2 := congrArg (fun x => (N : Int) * x) h1
        simp only [Int.mul_add] at h2
        omega
      have h1c : ((1 : Nat) : Int) = 1 := rfl
      simp only [Int.natCast_mul] at hlt_diff hmul1 hmul2 ⊢
      have h_int : ((i * r : Nat) : Int) ≤ ((N * ones ((rotL s W0).take i) + N * (DeltaB + 1) : Nat) : Int) := by
        simp only [Int.natCast_add, Int.natCast_mul, h1c]
        omega
      exact Nat.le_trans (Int.ofNat_le.mp h_int) (Nat.le_of_eq (Nat.mul_add _ _ _).symm)
  have hdef := deficitMinus_le_of_spec W0 (by rw [hW_len]; exact hN1) (DeltaB + 1) hspec
  exact ⟨hdef, Nat.le_trans hdef (by omega)⟩

/-- Uniform segment lengths for the `4 * Q` triangle-wave construction `F_B^{tri}`. -/
def triNs (N Q : Nat) : List Nat :=
  (List.range (4 * Q)).map fun j => N / (4 * Q) + if j < N % (4 * Q) then 1 else 0

/-- Exact cumulative boundary prefix `t_k` for `triNs N Q`. -/
def triT (N Q k : Nat) : Nat :=
  k * (N / (4 * Q)) + Nat.min k (N % (4 * Q))

/-- Baseline cumulative `1`-count `R_k^{(0)} = ⌊t_k * r / N⌋` for `F_B^{tri}`. -/
def triR0Pref (N r Q k : Nat) : Nat :=
  triT N Q k * r / N

/-- Baseline segment `1`-count `r_j^{(0)} = R_{j+1}^{(0)} - R_j^{(0)}`. -/
def triR0 (N r Q j : Nat) : Nat :=
  triR0Pref N r Q (j + 1) - triR0Pref N r Q j

/-- Triangle-wave + pair-perturbation segment `1`-counts `r_j` (`0 ≤ j < 4 * Q`). -/
def triRs (N r Q a : Nat) (delta : List Nat) : List Nat :=
  (List.range (4 * Q)).map fun j =>
    let i := j / 2
    let s : Int := if i < Q then (a : Int) else -(a : Int)
    let d : Int := ((delta[i]?.getD 0 : Nat) : Int)
    if j % 2 = 0 then ((triR0 N r Q j : Int) + s + d).toNat
    else ((triR0 N r Q j : Int) + s - d).toNat

/-- Explicit word `W(delta)` in the triangle-wave + pair-perturbation subfamily `F_B^{tri}`. -/
def triDeltaWord (N r Q a : Nat) (delta : List Nat) : List Bool :=
  buildFamilyBWord (triNs N Q) (triRs N r Q a delta)

private theorem triNs_length_s21f (N Q : Nat) : (triNs N Q).length = 4 * Q := by
  simp [triNs]

private theorem triRs_length_s21f (N r Q a : Nat) (delta : List Nat) :
    (triRs N r Q a delta).length = 4 * Q := by
  simp [triRs]

private theorem triNs_getElem_s21f (N Q j : Nat) (hj : j < 4 * Q) :
    (triNs N Q)[j]'(by rw [triNs_length_s21f]; exact hj) =
      N / (4 * Q) + if j < N % (4 * Q) then 1 else 0 := by
  simp [triNs]

private theorem triNs_take_sum_s21f (N Q k : Nat) (hk : k ≤ 4 * Q) :
    ((triNs N Q).take k).sum = triT N Q k := by
  induction k with
  | zero => simp [triT]
  | succ k ih =>
    have hk' : k < 4 * Q := by omega
    rw [list_sum_take_succ_s21f (triNs N Q) k (by rw [triNs_length_s21f]; exact hk'),
      ih (by omega), triNs_getElem_s21f N Q k hk']
    dsimp [triT]
    have h1 : (k + 1) * (N / (4 * Q)) = k * (N / (4 * Q)) + N / (4 * Q) := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [h1]
    by_cases hrem : k < N % (4 * Q)
    · have hm1 : Nat.min k (N % (4 * Q)) = k := Nat.min_eq_left (by omega)
      have hm2 : Nat.min (k + 1) (N % (4 * Q)) = k + 1 := Nat.min_eq_left (by omega)
      simp only [hrem, ↓reduceIte, hm1, hm2]; omega
    · have hm1 : Nat.min k (N % (4 * Q)) = N % (4 * Q) := Nat.min_eq_right (by omega)
      have hm2 : Nat.min (k + 1) (N % (4 * Q)) = N % (4 * Q) := Nat.min_eq_right (by omega)
      simp only [hrem, ↓reduceIte, hm1, hm2]; omega

private theorem triNs_sum_s21f (N Q : Nat) (hQ : 1 ≤ Q) : (triNs N Q).sum = N := by
  have htake : (triNs N Q).take (4 * Q) = triNs N Q := by
    rw [← triNs_length_s21f N Q]; exact List.take_length _
  rw [← htake, triNs_take_sum_s21f N Q (4 * Q) (Nat.le_refl _)]
  dsimp [triT]
  have hrem_le : N % (4 * Q) < 4 * Q := Nat.mod_lt N (by omega)
  have hm_eq : (4 * Q).min (N % (4 * Q)) = N % (4 * Q) := Nat.min_eq_right (Nat.le_of_lt hrem_le)
  rw [hm_eq]
  exact Nat.div_add_mod N (4 * Q)

private theorem triT_succ_s21f (N Q j : Nat) :
    triT N Q (j + 1) = triT N Q j + (N / (4 * Q) + if j < N % (4 * Q) then 1 else 0) := by
  dsimp [triT]
  have h1 : (j + 1) * (N / (4 * Q)) = j * (N / (4 * Q)) + N / (4 * Q) := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [h1]
  by_cases hrem : j < N % (4 * Q)
  · have hm1 : Nat.min j (N % (4 * Q)) = j := Nat.min_eq_left (by omega)
    have hm2 : Nat.min (j + 1) (N % (4 * Q)) = j + 1 := Nat.min_eq_left (by omega)
    simp only [hrem, ↓reduceIte, hm1, hm2]; omega
  · have hm1 : Nat.min j (N % (4 * Q)) = N % (4 * Q) := Nat.min_eq_right (by omega)
    have hm2 : Nat.min (j + 1) (N % (4 * Q)) = N % (4 * Q) := Nat.min_eq_right (by omega)
    simp only [hrem, ↓reduceIte, hm1, hm2]; omega

private theorem triR0Pref_mono_s21f (N r Q k1 k2 : Nat) (hk : k1 ≤ k2) :
    triR0Pref N r Q k1 ≤ triR0Pref N r Q k2 := by
  dsimp [triR0Pref, triT]
  have hmin_le : Nat.min k1 (N % (4 * Q)) ≤ Nat.min k2 (N % (4 * Q)) :=
    Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) hk, Nat.min_le_right _ _⟩
  exact nat_div_le_div_right_s21f (Nat.mul_le_mul_right r (Nat.add_le_add
    (Nat.mul_le_mul_right _ hk) hmin_le))

private theorem triR0_bounds_s21f (N r Q j : Nat) (hN : 1 ≤ N) (hr : r ≤ N) :
    let nj := N / (4 * Q) + if j < N % (4 * Q) then 1 else 0
    (N / (4 * Q)) * r / N ≤ triR0 N r Q j ∧
    triR0 N r Q j + (N / (4 * Q)) * (N - r) / N ≤ nj := by
  intro nj
  dsimp [triR0, triR0Pref]
  have hT_succ : triT N Q (j + 1) = triT N Q j + nj := triT_succ_s21f N Q j
  rw [hT_succ, Nat.add_mul]
  have hnj_ge : N / (4 * Q) ≤ nj := by dsimp [nj]; omega
  have hmul_ge : (N / (4 * Q)) * r ≤ nj * r := Nat.mul_le_mul_right r hnj_ge
  have hdiv_ge : triT N Q j * r / N + (N / (4 * Q)) * r / N ≤ (triT N Q j * r + nj * r) / N := by
    apply (Nat.le_div_iff_mul_le hN).mpr
    rw [Nat.add_mul]
    have h1 := Nat.div_mul_le_self (triT N Q j * r) N
    have h2 := Nat.div_mul_le_self ((N / (4 * Q)) * r) N
    omega
  have hdiv_le : (triT N Q j * r + nj * r) / N + nj * (N - r) / N ≤ triT N Q j * r / N + nj := by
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
    omega
  have hdiv_nr : (N / (4 * Q)) * (N - r) / N ≤ nj * (N - r) / N :=
    nat_div_le_div_right_s21f (Nat.mul_le_mul_right (N - r) hnj_ge)
  have hmono : triT N Q j * r / N ≤ (triT N Q j * r + nj * r) / N :=
    nat_div_le_div_right_s21f (Nat.le_add_right _ _)
  omega

private def triStepSum_s21f (Q a k : Nat) : Int :=
  if k ≤ 2 * Q then (k : Int) * (a : Int) else ((4 * Q - k : Nat) : Int) * (a : Int)

private theorem triRs_take_sum_s21f (N r Q a Dmax : Nat) (delta : List Nat)
    (hN : 1 ≤ N) (hQ : 1 ≤ Q) (hr : r ≤ N)
    (hdel : ∀ i < 2 * Q, delta[i]?.getD 0 ≤ Dmax)
    (hfeas1 : (a + Dmax + 1) * N ≤ (N / (4 * Q)) * r)
    (hfeas2 : (a + Dmax + 1) * N ≤ (N / (4 * Q)) * (N - r)) :
    (∀ j (hj : j < 4 * Q),
      1 ≤ (triRs N r Q a delta)[j]'(by rw [triRs_length_s21f]; exact hj) ∧
      (triRs N r Q a delta)[j]'(by rw [triRs_length_s21f]; exact hj) <
        (triNs N Q)[j]'(by rw [triNs_length_s21f]; exact hj)) ∧
    (∀ k ≤ 4 * Q,
      (((triRs N r Q a delta).take k).sum : Int) =
        (triR0Pref N r Q k : Int) + triStepSum_s21f Q a k +
          if k % 2 = 1 then ((delta[k / 2]?.getD 0 : Nat) : Int) else 0) := by
  have hbd_r0 : ∀ j < 4 * Q, a + Dmax + 1 ≤ triR0 N r Q j ∧
      triR0 N r Q j + a + Dmax + 1 ≤ N / (4 * Q) + if j < N % (4 * Q) then 1 else 0 := by
    intro j hj
    have hbounds := triR0_bounds_s21f N r Q j hN hr
    have h1 : a + Dmax + 1 ≤ (N / (4 * Q)) * r / N := (Nat.le_div_iff_mul_le hN).mpr hfeas1
    have h2 : a + Dmax + 1 ≤ (N / (4 * Q)) * (N - r) / N := (Nat.le_div_iff_mul_le hN).mpr hfeas2
    omega
  have hget_int : ∀ j (hj : j < 4 * Q),
      (((triRs N r Q a delta)[j]'(by rw [triRs_length_s21f]; exact hj) : Nat) : Int) =
        (triR0 N r Q j : Int) +
          (if j / 2 < Q then (a : Int) else -(a : Int)) +
          (if j % 2 = 0 then ((delta[j / 2]?.getD 0 : Nat) : Int) else -((delta[j / 2]?.getD 0 : Nat) : Int)) := by
    intro j hj
    have hj_div : j / 2 < 2 * Q := by omega
    have hd_bd := hdel (j / 2) hj_div
    have hr0_bd := (hbd_r0 j hj).1
    simp only [triRs, List.getElem_map, List.getElem_range]
    split <;> omega
  constructor
  · intro j hj
    rw [triNs_getElem_s21f N Q j hj]
    have hi := hget_int j hj
    have hd_bd := hdel (j / 2) (by omega)
    have hr0_bd := hbd_r0 j hj
    omega
  · intro k hk
    induction k with
    | zero => simp [triR0Pref, triT, triStepSum_s21f]
    | succ k ih =>
      have hk' : k < 4 * Q := by omega
      rw [list_sum_take_succ_s21f (triRs N r Q a delta) k (by rw [triRs_length_s21f]; exact hk'),
        Int.natCast_add, ih (by omega), hget_int k hk']
      have hmono := triR0Pref_mono_s21f N r Q k (k + 1) (Nat.le_succ k)
      have hr0_eq : (triR0Pref N r Q k : Int) + (triR0 N r Q k : Int) = (triR0Pref N r Q (k + 1) : Int) := by
        dsimp [triR0]; omega
      have h2c : ((2 : Nat) : Int) = 2 := rfl
      by_cases hk2 : k % 2 = 0
      · have hk1_mod : (k + 1) % 2 = 1 := by omega
        have hdiv_eq : (k + 1) / 2 = k / 2 := by omega
        simp only [hk2, ↓reduceIte, hk1_mod, hdiv_eq, Bool.false_eq_true]
        by_cases hkQ : k < 2 * Q
        · have hk2Q : k ≤ 2 * Q := by omega
          have hk1_2Q : k + 1 ≤ 2 * Q := by omega
          have hdivQ : k / 2 < Q := by omega
          simp only [triStepSum_s21f, hk2Q, hk1_2Q, hdivQ, ↓reduceIte, Int.natCast_add, Int.add_mul, Int.one_mul]
          omega
        · by_cases heq : k = 2 * Q
          · subst heq
            have hdivQ : ¬(2 * Q / 2 < Q) := by omega
            have hle1 : 2 * Q ≤ 2 * Q := Nat.le_refl _
            have hgt1 : ¬(2 * Q + 1 ≤ 2 * Q) := by omega
            simp only [triStepSum_s21f, hle1, hgt1, hdivQ, ↓reduceIte, Bool.false_eq_true]
            have hsub_eq : ((4 * Q - (2 * Q + 1) : Nat) : Int) = (2 * Q : Int) - 1 := by omega
            rw [hsub_eq, Int.sub_mul, Int.one_mul]
            simp only [Int.natCast_mul, h2c] at *
            omega
          · have hle1 : ¬(k ≤ 2 * Q) := by omega
            have hgt1 : ¬(k + 1 ≤ 2 * Q) := by omega
            have hdivQ : ¬(k / 2 < Q) := by omega
            simp only [triStepSum_s21f, hle1, hgt1, hdivQ, ↓reduceIte, Bool.false_eq_true]
            have hsub_eq : ((4 * Q - (k + 1) : Nat) : Int) = ((4 * Q - k : Nat) : Int) - 1 := by omega
            rw [hsub_eq, Int.sub_mul, Int.one_mul]
            omega
      · have hk_mod1 : k % 2 = 1 := by omega
        have hk_not0 : ¬(k % 2 = 0) := by omega
        have hk1_not1 : ¬((k + 1) % 2 = 1) := by omega
        simp only [hk_mod1, hk_not0, hk1_not1, ↓reduceIte, Bool.false_eq_true]
        by_cases hkQ : k < 2 * Q
        · have hk2Q : k ≤ 2 * Q := by omega
          have hk1_2Q : k + 1 ≤ 2 * Q := by omega
          have hdivQ : k / 2 < Q := by omega
          simp only [triStepSum_s21f, hk2Q, hk1_2Q, hdivQ, ↓reduceIte, Int.natCast_add, Int.add_mul, Int.one_mul]
          omega
        · have hk2Q : ¬(k ≤ 2 * Q) := by omega
          have hk1_2Q : ¬(k + 1 ≤ 2 * Q) := by omega
          have hdivQ : ¬(k / 2 < Q) := by omega
          simp only [triStepSum_s21f, hk2Q, hk1_2Q, hdivQ, ↓reduceIte, Bool.false_eq_true]
          have hsub_eq : ((4 * Q - (k + 1) : Nat) : Int) = ((4 * Q - k : Nat) : Int) - 1 := by omega
          rw [hsub_eq, Int.sub_mul, Int.one_mul]
          omega

private def sumMNat_s21 (n : Nat) (φ : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | n + 1 => sumMNat_s21 n φ + φ n

private theorem sumMNat_mono_s21 (a b : Nat) (hab : a ≤ b) (φ : Nat → Nat) :
    sumMNat_s21 a φ ≤ sumMNat_s21 b φ := by
  induction b with
  | zero =>
    have h0 : a = 0 := by omega
    subst h0
    exact Nat.le_refl _
  | succ b ih =>
    by_cases hle : a ≤ b
    · exact Nat.le_trans (ih hle) (Nat.le_add_right _ _)
    · have h1 : a = b + 1 := by omega
      subst h1
      exact Nat.le_refl _

private theorem sumMNat_s21f_add (a b : Nat) (φ : Nat → Nat) :
    sumMNat_s21 (a + b) φ = sumMNat_s21 a φ + sumMNat_s21 b (fun i => φ (a + i)) := by
  induction b with
  | zero => simp [sumMNat_s21]
  | succ b ih =>
    rw [← Nat.add_assoc, sumMNat_s21, sumMNat_s21, ih, Nat.add_assoc]

private theorem sumMNat_s21f_le (n : Nat) (φ ψ : Nat → Nat) (h : ∀ i < n, φ i ≤ ψ i) :
    sumMNat_s21 n φ ≤ sumMNat_s21 n ψ := by
  induction n with
  | zero => simp [sumMNat_s21]
  | succ n ih =>
    simp only [sumMNat_s21]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

private theorem sumMNat_s21f_const (n c : Nat) :
    sumMNat_s21 n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumMNat_s21]
  | succ n ih => simp [sumMNat_s21, ih, Nat.succ_mul]

private theorem rotL_A_diff_s21f (W : List Bool) (N r s y : Nat)
    (hW_len : W.length = N) (hW_ones : ones W = r) (hs : s < N) (hy : y < N) :
    (y : Int) * (r : Int) - (N : Int) * (ones ((rotL s W).take y) : Int) =
      ((((s + y) % N : Nat) : Int) * (r : Int) - (N : Int) * (ones (W.take ((s + y) % N)) : Int)) -
        ((s : Int) * (r : Int) - (N : Int) * (ones (W.take s) : Int)) := by
  have hrot := ones_rotL_take_split_s21f W s y (by rw [hW_len]; exact hs) (by rw [hW_len]; exact Nat.le_of_lt hy)
  by_cases hsi : s + y ≤ N
  · have he1 := hrot.1 (by rw [hW_len]; exact hsi)
    by_cases heq : s + y = N
    · have htakeN : W.take N = W := by
        have hl : N = W.length := hW_len.symm
        conv => lhs; arg 1; rw [hl]
        exact List.take_length W
      rw [heq, htakeN, hW_ones] at he1
      rw [heq, Nat.mod_self]
      simp only [List.take_zero, ones, Int.natCast_zero, Int.zero_mul, Int.mul_zero, Int.sub_zero]
      have hy_eq : (y : Int) = (N : Int) - (s : Int) := by omega
      have hoy_eq : (ones ((rotL s W).take y) : Int) = (r : Int) - (ones (W.take s) : Int) := by omega
      rw [hy_eq, hoy_eq, Int.sub_mul, Int.mul_sub]
      omega
    · have hlt : s + y < N := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have h1 : (((s + y : Nat) : Int) * (r : Int)) = (s : Int) * (r : Int) + (y : Int) * (r : Int) := by
        rw [Int.natCast_add, Int.add_mul]
      have h2 : (N : Int) * (ones (W.take (s + y)) : Int) =
          (N : Int) * (ones (W.take s) : Int) + (N : Int) * (ones ((rotL s W).take y) : Int) := by
        rw [← he1, Int.natCast_add, Int.mul_add]
      omega
  · have hNlt : N < s + y := by omega
    have hmod : (s + y) % N = s + y - N := by
      have hsp : s + y = (s + y - N) + 1 * N := by omega
      conv => lhs; arg 1; rw [hsp]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have he2 := hrot.2 (by rw [hW_len]; exact hNlt)
    rw [hW_len, hW_ones] at he2
    rw [hmod]
    have h1 : ((s + y - N : Nat) : Int) * (r : Int) + (N : Int) * (r : Int) =
        (s : Int) * (r : Int) + (y : Int) * (r : Int) := by
      rw [← Int.add_mul, ← Int.add_mul]; congr 1; omega
    have h2 : (N : Int) * (ones (W.take s) : Int) + (N : Int) * (ones ((rotL s W).take y) : Int) =
        (N : Int) * (r : Int) + (N : Int) * (ones (W.take (s + y - N)) : Int) := by
      rw [← Int.mul_add, ← Int.natCast_add, he2, Int.natCast_add, Int.mul_add]
    omega

/-- **Theorem B3 (`triangleFamily_deltaCyc_ge`, Tier 1, `E-FAM-1`)**:
    For the triangle-wave + pair-perturbation subfamily `F_B^{tri}` (`M = 4*Q`, `Delta_tri = 2*Q*a + Dmax + 1`):
    1) `InFamilyB N r (4 * Q) (2 * Q * a + Dmax + 1) (triDeltaWord N r Q a delta)`;
    2) Exact `-2` lower bound: `2 * Q * n0 * ((Q - 1) * a - Dmax - 2) - N ≤ deltaCyc N r W`;
    3) Under `Q ≥ 10`, `n0 ≥ 8`, `4 * Dmax ≤ Q * a`, `1 ≤ a`:
       `N * (2 * Q * a + Dmax + 1) ≤ 25 * deltaCyc N r W` (`c = 1/25`). -/
theorem triangleFamily_deltaCyc_ge (N r Q a Dmax : Nat) (delta : List Nat)
    (hN : 1 ≤ N) (hQ : 1 ≤ Q) (hr : 1 ≤ r) (hrN : r < N) (ha : 1 ≤ a)
    (hdel : ∀ i < 2 * Q, delta[i]?.getD 0 ≤ Dmax)
    (hfeas1 : (a + Dmax + 1) * N ≤ (N / (4 * Q)) * r)
    (hfeas2 : (a + Dmax + 1) * N ≤ (N / (4 * Q)) * (N - r)) :
    let W := triDeltaWord N r Q a delta
    let n0 := N / (4 * Q)
    InFamilyB N r (4 * Q) (2 * Q * a + Dmax + 1) W ∧
    2 * Q * n0 * ((Q - 1) * a - Dmax - 2) - N ≤ deltaCyc N r W ∧
    ((10 ≤ Q ∧ 8 ≤ n0 ∧ 4 * Dmax ≤ Q * a) →
      N * (2 * Q * a + Dmax + 1) ≤ 25 * deltaCyc N r W) := by
  intro W n0
  have _ := hr
  have htr := triRs_take_sum_s21f N r Q a Dmax delta hN hQ (Nat.le_of_lt hrN) hdel hfeas1 hfeas2
  have hsum_rs : (triRs N r Q a delta).sum = r := by
    have htake : (triRs N r Q a delta).take (4 * Q) = triRs N r Q a delta := by
      rw [← triRs_length_s21f N r Q a delta]; exact List.take_length _
    have h4Q := htr.2 (4 * Q) (Nat.le_refl _)
    rw [htake] at h4Q
    have hpref : triR0Pref N r Q (4 * Q) = r := by
      dsimp [triR0Pref, triT]
      have hrem : N % (4 * Q) < 4 * Q := Nat.mod_lt N (by omega)
      have hm_eq : (4 * Q).min (N % (4 * Q)) = N % (4 * Q) := Nat.min_eq_right (Nat.le_of_lt hrem)
      have hdm : 4 * Q * (N / (4 * Q)) + N % (4 * Q) = N := Nat.div_add_mod N (4 * Q)
      rw [hm_eq, hdm]
      exact Nat.mul_div_right r hN
    have hstep : triStepSum_s21f Q a (4 * Q) = 0 := by
      have hle : ¬(4 * Q ≤ 2 * Q) := by omega
      simp [triStepSum_s21f, hle]
    have hmod : (4 * Q) % 2 = 0 := by omega
    rw [hpref, hstep, hmod] at h4Q
    omega
  let P : SegmentPartition N r (4 * Q) :=
    { ns := triNs N Q
      rs := triRs N r Q a delta
      hM := by omega
      hlenN := triNs_length_s21f N Q
      hlenR := triRs_length_s21f N r Q a delta
      hns_pos := fun j hj => (htr.1 j hj).1 |> fun h1 => Nat.le_trans h1 (Nat.le_of_lt (htr.1 j hj).2)
      hrs_le := fun j hj => Nat.le_of_lt (htr.1 j hj).2
      hsumN := triNs_sum_s21f N Q hQ
      hsumR := hsum_rs }
  have hA_seg_bd : ∀ k ≤ 4 * Q,
      let Ak := ((P.ns.take k).sum * r : Int) - (N * (P.rs.take k).sum : Int)
      (Ak ≤ (N : Int) - 1) ∧
      ((k ≤ 2 * Q → Ak ≤ (N : Int) - 1 - (k : Int) * (a : Int) * (N : Int) ∧
        -((k : Int) * (a : Int) * (N : Int)) - (Dmax : Int) * (N : Int) ≤ Ak) ∧
      (2 * Q ≤ k → Ak ≤ (N : Int) - 1 - ((4 * Q - k : Nat) : Int) * (a : Int) * (N : Int) ∧
        -(((4 * Q - k : Nat) : Int) * (a : Int) * (N : Int)) - (Dmax : Int) * (N : Int) ≤ Ak)) := by
    intro k hk
    have htk := triNs_take_sum_s21f N Q k hk
    have hrk := htr.2 k hk
    change (((triNs N Q).take k).sum * r : Int) - (N * ((triRs N r Q a delta).take k).sum : Int) ≤ _ ∧ _
    rw [htk]
    simp only [Int.natCast_mul]
    rw [hrk]
    have hrem0 : (0 : Int) ≤ (triT N Q k * r : Int) - (N * triR0Pref N r Q k : Int) ∧
        (triT N Q k * r : Int) - (N * triR0Pref N r Q k : Int) ≤ (N : Int) - 1 := by
      have hrem0_nat : N * triR0Pref N r Q k ≤ triT N Q k * r ∧
          triT N Q k * r ≤ N * triR0Pref N r Q k + (N - 1) := by
        dsimp [triR0Pref]
        have hdm := Nat.div_add_mod (triT N Q k * r) N
        have hmod := Nat.mod_lt (triT N Q k * r) hN
        omega
      have hlo : (N : Int) * (triR0Pref N r Q k : Int) ≤ (triT N Q k : Int) * (r : Int) := by
        simpa only [Int.natCast_mul] using Int.ofNat_le.mpr hrem0_nat.1
      have hhi : (triT N Q k : Int) * (r : Int) ≤ (N : Int) * (triR0Pref N r Q k : Int) + ((N : Int) - 1) := by
        have := Int.ofNat_le.mpr hrem0_nat.2
        simp only [Int.natCast_add, Int.natCast_mul] at this
        omega
      omega
    have hd_le : (0 : Int) ≤ (if k % 2 = 1 then ((delta[k / 2]?.getD 0 : Nat) : Int) else 0) ∧
        (if k % 2 = 1 then ((delta[k / 2]?.getD 0 : Nat) : Int) else 0) ≤ (Dmax : Int) := by
      split
      · have : k / 2 < 2 * Q := by omega
        have := hdel (k / 2) this
        omega
      · omega
    have hmul_N : (N : Int) * ((triR0Pref N r Q k : Int) + triStepSum_s21f Q a k +
        (if k % 2 = 1 then ((delta[k / 2]?.getD 0 : Nat) : Int) else 0)) =
        (N : Int) * (triR0Pref N r Q k : Int) + (N : Int) * triStepSum_s21f Q a k +
          (N : Int) * (if k % 2 = 1 then ((delta[k / 2]?.getD 0 : Nat) : Int) else 0) := by
      rw [Int.mul_add, Int.mul_add]
    have hNd_bd : 0 ≤ (N : Int) * (if k % 2 = 1 then ((delta[k / 2]?.getD 0 : Nat) : Int) else 0) ∧
        (N : Int) * (if k % 2 = 1 then ((delta[k / 2]?.getD 0 : Nat) : Int) else 0) ≤ (Dmax : Int) * (N : Int) := by
      constructor
      · exact Int.mul_nonneg (by omega) hd_le.1
      · rw [Int.mul_comm (N : Int)]; exact Int.mul_le_mul_of_nonneg_right hd_le.2 (by omega)
    have hstep_nonneg : 0 ≤ (N : Int) * triStepSum_s21f Q a k := by
      apply Int.mul_nonneg (by omega)
      dsimp [triStepSum_s21f]
      split
      · exact Int.mul_nonneg (Int.ofNat_nonneg _) (Int.ofNat_nonneg _)
      · exact Int.mul_nonneg (Int.ofNat_nonneg _) (Int.ofNat_nonneg _)
    refine ⟨?_, ?_, ?_⟩
    · rw [hmul_N]; omega
    · intro hk2Q
      have hst : triStepSum_s21f Q a k = (k : Int) * (a : Int) := by
        simp [triStepSum_s21f, hk2Q]
      have hcomm : (N : Int) * ((k : Int) * (a : Int)) = (k : Int) * (a : Int) * (N : Int) := by
        rw [Int.mul_comm (N : Int)]
      rw [hmul_N, hst, hcomm]
      omega
    · intro h2Qk
      have hst : triStepSum_s21f Q a k = ((4 * Q - k : Nat) : Int) * (a : Int) := by
        by_cases heq : k = 2 * Q
        · subst heq; have hsub : 4 * Q - 2 * Q = 2 * Q := by omega
          simp [triStepSum_s21f, hsub]
        · have : ¬(k ≤ 2 * Q) := by omega
          simp [triStepSum_s21f, this]
      have hcomm : (N : Int) * (((4 * Q - k : Nat) : Int) * (a : Int)) =
          ((4 * Q - k : Nat) : Int) * (a : Int) * (N : Int) := by
        rw [Int.mul_comm (N : Int)]
      rw [hmul_N, hst, hcomm]
      omega
  have hdisc : segDiscrepancyBound N r (4 * Q) (2 * Q * a + Dmax + 1) P := by
    intro k1 k2 hk1 hk2
    have hb1 := hA_seg_bd k1 hk1
    have hb2 := hA_seg_bd k2 hk2
    dsimp [P] at hb1 hb2 ⊢
    have h2c : ((2 : Nat) : Int) = 2 := rfl
    have h1c : ((1 : Nat) : Int) = 1 := rfl
    have hlb2 : -(((2 * Q * a + Dmax : Nat) : Int) * (N : Int)) ≤
        ((triNs N Q |>.take k2).sum * r : Int) - (N * (triRs N r Q a delta |>.take k2).sum : Int) := by
      by_cases hk2Q : k2 ≤ 2 * Q
      · have h2 := (hb2.2.1 hk2Q).2
        have hka : (k2 : Int) * (a : Int) * (N : Int) ≤ (2 * Q : Int) * (a : Int) * (N : Int) := by
          apply Int.mul_le_mul_of_nonneg_right _ (by omega)
          apply Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        simp only [Int.natCast_add, Int.natCast_mul, h2c, Int.add_mul]
        omega
      · have h2 := (hb2.2.2 (by omega)).2
        have hka : ((4 * Q - k2 : Nat) : Int) * (a : Int) * (N : Int) ≤ (2 * Q : Int) * (a : Int) * (N : Int) := by
          apply Int.mul_le_mul_of_nonneg_right _ (by omega)
          apply Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        simp only [Int.natCast_add, Int.natCast_mul, h2c, Int.add_mul]
        omega
    simp only [Int.natCast_add, Int.natCast_mul, h2c, h1c, Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one] at hlb2 ⊢
    rw [Int.mul_comm (N : Int) (2 * (Q : Int) * (a : Int)), Int.mul_comm (N : Int) (Dmax : Int)]
    omega
  have hinF : InFamilyB N r (4 * Q) (2 * Q * a + Dmax + 1) W := ⟨P, rfl, hdisc⟩
  obtain ⟨hW_len, hW_ones⟩ := buildFamilyBWord_length_ones P
  let A_W : Nat → Int := fun t => (t * r : Int) - (N * ones (W.take t) : Int)
  let A_seg : Nat → Int := fun k => ((P.ns.take k).sum * r : Int) - (N * (P.rs.take k).sum : Int)
  have htake_ones : ∀ j (hj : j < 4 * Q) u (hu : u ≤ P.ns[j]'(by rw [P.hlenN]; exact hj)),
      ones (W.take ((P.ns.take j).sum + u)) =
        (P.rs.take j).sum + ones ((dStar (P.ns[j]'(by rw [P.hlenN]; exact hj)) (P.rs[j]'(by rw [P.hlenR]; exact hj))).take u) := by
    intro j hj u hu
    have hlen_eq : P.ns.length = P.rs.length := P.hlenN.trans P.hlenR.symm
    have hpre_spec := buildFamilyBWord_spec_s21f (P.ns.take j) (P.rs.take j)
      (by rw [List.length_take, List.length_take, P.hlenN, P.hlenR])
      (fun k hk => by
        have hk' : k < j := by rw [List.length_take, P.hlenN] at hk; omega
        have hkM : k < 4 * Q := by omega
        rw [List.getElem_take, List.getElem_take]
        exact ⟨P.hns_pos k hkM, P.hrs_le k hkM⟩)
    have hsp := buildFamilyBWord_take_drop_s21f j P.ns P.rs (by rw [P.hlenN]; omega) hlen_eq
    have hdrop_eq := drop_buildFamilyBWord_seg_s21f j P.ns P.rs (by rw [P.hlenN]; exact hj) hlen_eq
    have hd_drop : buildFamilyBWord (P.ns.drop j) (P.rs.drop j) =
        dStar (P.ns[j]'(by rw [P.hlenN]; exact hj)) (P.rs[j]'(by rw [P.hlenR]; exact hj)) ++
          buildFamilyBWord (P.ns.drop (j + 1)) (P.rs.drop (j + 1)) := by
      have hdrop_take : (buildFamilyBWord P.ns P.rs).drop (P.ns.take j).sum =
          buildFamilyBWord (P.ns.drop j) (P.rs.drop j) := by
        conv => lhs; rw [hsp]
        rw [List.drop_append_of_le_length (by rw [hpre_spec.1]; exact Nat.le_refl _)]
        have h0 : (buildFamilyBWord (P.ns.take j) (P.rs.take j)).drop (P.ns.take j).sum = [] := by
          conv => lhs; rw [← hpre_spec.1]
          exact List.drop_length _
        rw [h0, List.nil_append]
      rw [← hdrop_take]; exact hdrop_eq
    have hW_take : W.take ((P.ns.take j).sum + u) =
        buildFamilyBWord (P.ns.take j) (P.rs.take j) ++
          (dStar (P.ns[j]'(by rw [P.hlenN]; exact hj)) (P.rs[j]'(by rw [P.hlenR]; exact hj))).take u := by
      change (buildFamilyBWord P.ns P.rs).take ((P.ns.take j).sum + u) = _
      rw [hsp, hd_drop, take_append_s21f, hpre_spec.1,
          List.take_of_length_le (by rw [hpre_spec.1]; exact Nat.le_add_right _ _)]
      have hsub : (P.ns.take j).sum + u - (P.ns.take j).sum = u := by omega
      rw [hsub, List.take_append_of_le_length (by rw [dStar_length]; exact hu)]
    rw [hW_take, ones_append, hpre_spec.2]
  have hW_len' : W.length = N := hW_len
  have hW_ones' : ones W = r := hW_ones
  have hseg_AW_bd : ∀ j (hj : j < 4 * Q) u (hu : u < P.ns[j]'(by rw [P.hlenN]; exact hj)),
      let t := (P.ns.take j).sum + u
      (∀ lb : Int, lb ≤ A_seg j → lb ≤ A_seg (j + 1) → lb - ((N : Int) - 1) ≤ A_W t) ∧
      (∀ ub : Int, A_seg j ≤ ub → A_seg (j + 1) ≤ ub → A_W t ≤ ub) := by
    intro j hj u hu t
    let nj := P.ns[j]'(by rw [P.hlenN]; exact hj)
    let rj := P.rs[j]'(by rw [P.hlenR]; exact hj)
    have hn1 : 1 ≤ nj := P.hns_pos j hj
    have hr1 : rj ≤ nj := P.hrs_le j hj
    let o := ones ((dStar nj rj).take u)
    have ho_eq : ones (W.take t) = (P.rs.take j).sum + o := htake_ones j hj u (Nat.le_of_lt hu)
    have hdo := dStar_ones_take_int_s21f nj rj u hn1 hr1 (Nat.le_of_lt hu)
    have hid : (nj : Int) * A_W t =
        ((nj : Int) - u) * A_seg j + (u : Int) * A_seg (j + 1) -
          (N : Int) * ((nj : Int) * o - (u * rj : Int)) := by
      dsimp [A_W, A_seg, t]
      rw [ho_eq]
      have hsuccN := list_sum_take_succ_s21f P.ns j (by rw [P.hlenN]; exact hj)
      have hsuccR := list_sum_take_succ_s21f P.rs j (by rw [P.hlenR]; exact hj)
      rw [hsuccN, hsuccR]
      simp only [Int.natCast_add, Int.natCast_mul]
      exact seg_A_identity_int_s21f N r nj rj ((P.ns.take j).sum) u ((P.rs.take j).sum) o
    constructor
    · intro lb hlb1 hlb2
      have h1 := Int.mul_le_mul_of_nonneg_left hlb1 (by omega : 0 ≤ (nj : Int) - u)
      have h2 := Int.mul_le_mul_of_nonneg_left hlb2 (by omega : 0 ≤ (u : Int))
      have h3 : ((nj : Int) - u) * lb + (u : Int) * lb = (nj : Int) * lb := by
        rw [← Int.add_mul]; congr 1; omega
      have hnj_le_N : nj ≤ N := by
        have h1 := getElem_le_sum_s21f P.ns j (by rw [P.hlenN]; exact hj)
        rw [P.hsumN] at h1
        exact h1
      have h4 : (N : Int) * ((nj : Int) * o - (u * rj : Int)) ≤ (nj : Int) * ((N : Int) - 1) := by
        have hmul := Int.mul_le_mul_of_nonneg_left (by simpa [Int.natCast_mul] using hdo.2) (by omega : 0 ≤ (N : Int))
        have hswap : (N : Int) * ((nj : Int) - 1) ≤ (nj : Int) * ((N : Int) - 1) := by
          rw [Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_one, Int.mul_comm (N : Int) (nj : Int)]
          omega
        exact Int.le_trans hmul hswap
      have hlb_n : (nj : Int) * (lb - ((N : Int) - 1)) ≤ (nj : Int) * A_W t := by
        rw [hid, Int.mul_sub]; omega
      apply Classical.byContradiction; intro hlt
      have := Int.mul_lt_mul_of_pos_left (by omega : A_W t < lb - ((N : Int) - 1)) (by omega : 0 < (nj : Int))
      omega
    · intro ub hub1 hub2
      have h1 := Int.mul_le_mul_of_nonneg_left hub1 (by omega : 0 ≤ (nj : Int) - u)
      have h2 := Int.mul_le_mul_of_nonneg_left hub2 (by omega : 0 ≤ (u : Int))
      have h3 : ((nj : Int) - u) * ub + (u : Int) * ub = (nj : Int) * ub := by
        rw [← Int.add_mul]; congr 1; omega
      have h4 : 0 ≤ (N : Int) * ((nj : Int) * o - (u * rj : Int)) :=
        Int.mul_nonneg (by omega) (by simpa [Int.natCast_mul] using hdo.1)
      have hub_n : (nj : Int) * A_W t ≤ (nj : Int) * ub := by
        rw [hid]; omega
      apply Classical.byContradiction; intro hlt
      have := Int.mul_lt_mul_of_pos_left (by omega : ub < A_W t) (by omega : 0 < (nj : Int))
      omega
  have hpair_diff : ∀ j (hj : j < Q) u (hu : u < n0),
      (((Q - 1 : Nat) : Int) * (a : Int) - (Dmax : Int) - 2) * (N : Int) ≤
        A_W (triT N Q j + u) - A_W (triT N Q (j + Q) + u) ∧
      (((Q - 1 : Nat) : Int) * (a : Int) - (Dmax : Int) - 2) * (N : Int) ≤
        A_W (triT N Q (3 * Q + j) + u) - A_W (triT N Q (2 * Q + j) + u) := by
    intro j hj u hu
    have hn0_le : ∀ k (hk : k < 4 * Q), n0 ≤ P.ns[k]'(by rw [P.hlenN]; exact hk) := by
      intro k hk; dsimp [P]; rw [triNs_getElem_s21f N Q k hk]; omega
    have htriT_eq : ∀ k ≤ 4 * Q, (P.ns.take k).sum = triT N Q k := triNs_take_sum_s21f N Q
    have hb_lo1 : -(((j + 1 : Nat) : Int) * (a : Int) * (N : Int)) - (Dmax : Int) * (N : Int) - ((N : Int) - 1) ≤
        A_W (triT N Q j + u) := by
      have ha1 := (hA_seg_bd j (by omega)).2.1 (by omega)
      have ha2 := (hA_seg_bd (j + 1) (by omega)).2.1 (by omega)
      have hja : (j : Int) * (a : Int) * (N : Int) ≤ ((j + 1 : Nat) : Int) * (a : Int) * (N : Int) := by
        apply Int.mul_le_mul_of_nonneg_right _ (by omega)
        apply Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have hseg := (hseg_AW_bd j (by omega) u (Nat.lt_of_lt_of_le hu (hn0_le j (by omega)))).1
        (-(((j + 1 : Nat) : Int) * (a : Int) * (N : Int)) - (Dmax : Int) * (N : Int))
        (by dsimp [A_seg, P] at ha1 ⊢; omega) (by dsimp [A_seg, P] at ha2 ⊢; omega)
      rw [htriT_eq j (by omega)] at hseg
      exact hseg
    have hb_hi1 : A_W (triT N Q (j + Q) + u) ≤
        (N : Int) - 1 - (((j + Q : Nat) : Int) * (a : Int) * (N : Int)) := by
      have ha1 := (hA_seg_bd (j + Q) (by omega)).2.1 (by omega)
      have ha2 := (hA_seg_bd (j + Q + 1) (by omega)).2.1 (by omega)
      have hja : ((j + Q : Nat) : Int) * (a : Int) * (N : Int) ≤
          ((j + Q + 1 : Nat) : Int) * (a : Int) * (N : Int) := by
        apply Int.mul_le_mul_of_nonneg_right _ (by omega)
        apply Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have hseg := (hseg_AW_bd (j + Q) (by omega) u (Nat.lt_of_lt_of_le hu (hn0_le (j + Q) (by omega)))).2
        ((N : Int) - 1 - (((j + Q : Nat) : Int) * (a : Int) * (N : Int)))
        (by dsimp [A_seg, P] at ha1 ⊢; omega) (by dsimp [A_seg, P] at ha2 ⊢; omega)
      rw [htriT_eq (j + Q) (by omega)] at hseg
      exact hseg
    have hb_lo2 : -(((Q - j : Nat) : Int) * (a : Int) * (N : Int)) - (Dmax : Int) * (N : Int) - ((N : Int) - 1) ≤
        A_W (triT N Q (3 * Q + j) + u) := by
      have ha1 := (hA_seg_bd (3 * Q + j) (by omega)).2.2 (by omega)
      have ha2 := (hA_seg_bd (3 * Q + j + 1) (by omega)).2.2 (by omega)
      have h1 : 4 * Q - (3 * Q + j) = Q - j := by omega
      have h2 : 4 * Q - (3 * Q + j + 1) ≤ Q - j := by omega
      have hja : ((4 * Q - (3 * Q + j + 1) : Nat) : Int) * (a : Int) * (N : Int) ≤
          ((Q - j : Nat) : Int) * (a : Int) * (N : Int) := by
        apply Int.mul_le_mul_of_nonneg_right _ (by omega)
        apply Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      rw [h1] at ha1
      have hseg := (hseg_AW_bd (3 * Q + j) (by omega) u (Nat.lt_of_lt_of_le hu (hn0_le (3 * Q + j) (by omega)))).1
        (-(((Q - j : Nat) : Int) * (a : Int) * (N : Int)) - (Dmax : Int) * (N : Int))
        (by dsimp [A_seg, P] at ha1 ⊢; omega) (by dsimp [A_seg, P] at ha2 ⊢; omega)
      rw [htriT_eq (3 * Q + j) (by omega)] at hseg
      exact hseg
    have hb_hi2 : A_W (triT N Q (2 * Q + j) + u) ≤
        (N : Int) - 1 - (((2 * Q - j - 1 : Nat) : Int) * (a : Int) * (N : Int)) := by
      have ha1 := (hA_seg_bd (2 * Q + j) (by omega)).2.2 (by omega)
      have ha2 := (hA_seg_bd (2 * Q + j + 1) (by omega)).2.2 (by omega)
      have h1 : 4 * Q - (2 * Q + j + 1) = 2 * Q - j - 1 := by omega
      have h2 : 2 * Q - j - 1 ≤ 4 * Q - (2 * Q + j) := by omega
      have hja : ((2 * Q - j - 1 : Nat) : Int) * (a : Int) * (N : Int) ≤
          ((4 * Q - (2 * Q + j) : Nat) : Int) * (a : Int) * (N : Int) := by
        apply Int.mul_le_mul_of_nonneg_right _ (by omega)
        apply Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      rw [h1] at ha2
      have hseg := (hseg_AW_bd (2 * Q + j) (by omega) u (Nat.lt_of_lt_of_le hu (hn0_le (2 * Q + j) (by omega)))).2
        ((N : Int) - 1 - (((2 * Q - j - 1 : Nat) : Int) * (a : Int) * (N : Int)))
        (by dsimp [A_seg, P] at ha1 ⊢; omega) (by dsimp [A_seg, P] at ha2 ⊢; omega)
      rw [htriT_eq (2 * Q + j) (by omega)] at hseg
      exact hseg
    have hmul_id1 : (((j + Q : Nat) : Int) * (a : Int) * (N : Int)) - (((j + 1 : Nat) : Int) * (a : Int) * (N : Int)) =
        ((Q - 1 : Nat) : Int) * (a : Int) * (N : Int) := by
      have : ((j + Q : Nat) : Int) - ((j + 1 : Nat) : Int) = ((Q - 1 : Nat) : Int) := by omega
      rw [← Int.sub_mul, ← Int.sub_mul, this]
    have hmul_id2 : (((2 * Q - j - 1 : Nat) : Int) * (a : Int) * (N : Int)) - (((Q - j : Nat) : Int) * (a : Int) * (N : Int)) =
        ((Q - 1 : Nat) : Int) * (a : Int) * (N : Int) := by
      have : ((2 * Q - j - 1 : Nat) : Int) - ((Q - j : Nat) : Int) = ((Q - 1 : Nat) : Int) := by omega
      rw [← Int.sub_mul, ← Int.sub_mul, this]
    have hdist_sub1 : (((Q - 1 : Nat) : Int) * (a : Int) - (Dmax : Int) - 2) * (N : Int) =
        ((Q - 1 : Nat) : Int) * (a : Int) * (N : Int) - (Dmax : Int) * (N : Int) - 2 * (N : Int) := by
      simp only [Int.sub_mul]
    constructor <;> omega
  have hsum_all_pairs : 2 * Q * n0 * ((Q - 1) * a - Dmax - 2) - N ≤ deltaCyc N r W := by
    by_cases hpos_gap : (Q - 1) * a < Dmax + 2
    · have hzero : 2 * Q * n0 * ((Q - 1) * a - Dmax - 2) - N = 0 := by
        have : (Q - 1) * a - Dmax - 2 = 0 := by omega
        rw [this, Nat.mul_zero]; omega
      rw [hzero]; exact Nat.zero_le _
    · have hgap_ge : Dmax + 2 ≤ (Q - 1) * a := by omega
      let gap := (Q - 1) * a - Dmax - 2
      have hgap_int : (((Q - 1 : Nat) : Int) * (a : Int) - (Dmax : Int) - 2) = (gap : Int) := by
        dsimp [gap]; omega
      have hdelta_lb : 2 * Q * n0 * gap - N ≤ deltaCyc N r W := by
        by_cases hbig : N ≤ 2 * Q * n0 * gap
        · have hl1_all : ∀ s1 < N, ∀ s2 < N,
              2 * Q * n0 * gap - N ≤ l1DistNat (oneIndices (rotL s1 W)) (oneIndices (rotL s2 (dStar N r))) := by
            intro s1 hs1 s2 hs2
            let u := rotL s1 W
            let v := rotL s2 (dStar N r)
            have hu_len : u.length = N := by dsimp [u]; rw [rotL_length, hW_len']
            have hv_len : v.length = N := by dsimp [v]; rw [rotL_length, dStar_length]
            have hu_ones : ones u = r := by dsimp [u]; rw [ones_rotL, hW_ones']
            have hv_ones : ones v = r := by dsimp [v]; rw [ones_rotL, dStar_ones N r hN (Nat.le_of_lt hrN)]
            have hl1 := l1DistNat_eq_sum_prefix_s21f u v (hu_len.trans hv_len.symm) (hu_ones.trans hv_ones.symm)
            have hsum_eq : ∀ (n : Nat) (f : Nat → Nat),
                sumNat_s21f ((List.range n).map f) = sumMNat_s21 n f := by
              intro n f
              induction n with
              | zero => simp [sumNat_s21f, sumMNat_s21]
              | succ n ih =>
                rw [List.range_succ, List.map_append, List.map_singleton, sumNat_append_s21f,
                    sumNat_singleton_s21f, ih, sumMNat_s21]
            rw [hu_len, hsum_eq] at hl1
            let C : Int := A_W s1
            let A_d : Nat → Int := fun t => (t * r : Int) - (N * ones ((dStar N r).take t) : Int)
            have hterm_ge : ∀ y < N,
                (Int.natAbs (A_W ((s1 + y) % N) - C) : Int) - (N : Int) ≤
                  (N : Int) * (Int.natAbs ((ones (u.take y) : Int) - (ones (v.take y) : Int)) : Int) := by
              intro y hy
              have hW_id : (y : Int) * (r : Int) - (N : Int) * (ones (u.take y) : Int) =
                  A_W ((s1 + y) % N) - C := by
                have h := rotL_A_diff_s21f W N r s1 y hW_len' hW_ones' hs1 hy
                dsimp [A_W, C, u]
                exact h
              have hd_id : (y : Int) * (r : Int) - (N : Int) * (ones (v.take y) : Int) =
                  A_d ((s2 + y) % N) - A_d s2 := by
                have hd_ones : ones (dStar N r) = r := dStar_ones N r hN (Nat.le_of_lt hrN)
                have h := rotL_A_diff_s21f (dStar N r) N r s2 y (dStar_length N r) hd_ones hs2 hy
                dsimp [A_d, v]
                exact h
              let y2 := (s2 + y) % N
              have hy2_lt : y2 < N := Nat.mod_lt _ hN
              obtain ⟨hb1, hb2⟩ := dStar_ones_take_int_s21f N r y2 hN (Nat.le_of_lt hrN) (Nat.le_of_lt hy2_lt)
              obtain ⟨hs1', hs2'⟩ := dStar_ones_take_int_s21f N r s2 hN (Nat.le_of_lt hrN) (Nat.le_of_lt hs2)
              have hdiff_Ad : -(N : Int) < (A_d ((s2 + y) % N) - A_d s2) ∧ (A_d ((s2 + y) % N) - A_d s2) < (N : Int) := by
                change -(N : Int) < (A_d y2 - A_d s2) ∧ (A_d y2 - A_d s2) < (N : Int)
                dsimp [A_d]
                simp only [Int.natCast_mul] at hb1 hb2 hs1' hs2'
                omega
              have hN_abs : (N : Int) * (Int.natAbs ((ones (u.take y) : Int) - (ones (v.take y) : Int)) : Int) =
                  (Int.natAbs ((N : Int) * ((ones (u.take y) : Int) - (ones (v.take y) : Int))) : Int) := by
                by_cases hnonneg : 0 ≤ (ones (u.take y) : Int) - (ones (v.take y) : Int)
                · have hmul : 0 ≤ (N : Int) * ((ones (u.take y) : Int) - (ones (v.take y) : Int)) :=
                    Int.mul_nonneg (Int.ofNat_nonneg N) hnonneg
                  have ha : (Int.natAbs ((ones (u.take y) : Int) - (ones (v.take y) : Int)) : Int) =
                      (ones (u.take y) : Int) - (ones (v.take y) : Int) := by omega
                  have hb : (Int.natAbs ((N : Int) * ((ones (u.take y) : Int) - (ones (v.take y) : Int))) : Int) =
                      (N : Int) * ((ones (u.take y) : Int) - (ones (v.take y) : Int)) := by omega
                  rw [ha, hb]
                · have hneg : (ones (u.take y) : Int) - (ones (v.take y) : Int) ≤ 0 := by omega
                  have hmul : (N : Int) * ((ones (u.take y) : Int) - (ones (v.take y) : Int)) ≤ 0 := by
                    have := Int.mul_le_mul_of_nonneg_left hneg (Int.ofNat_nonneg N)
                    simpa using this
                  have ha : (Int.natAbs ((ones (u.take y) : Int) - (ones (v.take y) : Int)) : Int) =
                      -((ones (u.take y) : Int) - (ones (v.take y) : Int)) := by omega
                  have hb : (Int.natAbs ((N : Int) * ((ones (u.take y) : Int) - (ones (v.take y) : Int))) : Int) =
                      -((N : Int) * ((ones (u.take y) : Int) - (ones (v.take y) : Int))) := by omega
                  rw [ha, hb, Int.mul_neg]
              have hsub_eq : (N : Int) * ((ones (u.take y) : Int) - (ones (v.take y) : Int)) =
                  (A_d ((s2 + y) % N) - A_d s2) - (A_W ((s1 + y) % N) - C) := by
                rw [Int.mul_sub]
                have h1 : (N : Int) * (ones (u.take y) : Int) = (y : Int) * (r : Int) - (A_W ((s1 + y) % N) - C) := by
                  rw [← hW_id]; omega
                have h2 : (N : Int) * (ones (v.take y) : Int) = (y : Int) * (r : Int) - (A_d ((s2 + y) % N) - A_d s2) := by
                  rw [← hd_id]; omega
                omega
              rw [hN_abs, hsub_eq]
              omega
            have hsum_congr : ∀ n (f g : Nat → Nat), (∀ i < n, f i = g i) → sumMNat_s21 n f = sumMNat_s21 n g := by
              intro n f g hfg
              induction n with
              | zero => simp [sumMNat_s21]
              | succ n ih =>
                simp only [sumMNat_s21]
                rw [ih (fun i hi => hfg i (by omega)), hfg n (by omega)]
            have hsum_rot : sumMNat_s21 N (fun t => Int.natAbs (A_W t - C)) ≤ N * l1DistNat (oneIndices u) (oneIndices v) + N * N := by
              have hrot_sum : sumMNat_s21 N (fun t => Int.natAbs (A_W t - C)) =
                  sumMNat_s21 N (fun y => Int.natAbs (A_W ((s1 + y) % N) - C)) := by
                have hsplit1 : N = s1 + (N - s1) := by omega
                have hsplit2 : N = (N - s1) + s1 := by omega
                conv => lhs; arg 1; rw [hsplit1]
                rw [sumMNat_s21f_add]
                conv => rhs; arg 1; rw [hsplit2]
                rw [sumMNat_s21f_add]
                have hp1 : sumMNat_s21 (N - s1) (fun y => Int.natAbs (A_W ((s1 + y) % N) - C)) =
                    sumMNat_s21 (N - s1) (fun i => Int.natAbs (A_W (s1 + i) - C)) :=
                  hsum_congr _ _ _ fun i hi => by rw [Nat.mod_eq_of_lt (by omega)]
                have hp2 : sumMNat_s21 s1 (fun i => Int.natAbs (A_W ((s1 + (N - s1 + i)) % N) - C)) =
                    sumMNat_s21 s1 (fun t => Int.natAbs (A_W t - C)) :=
                  hsum_congr _ _ _ fun i hi => by
                    have hmod_eq : s1 + (N - s1 + i) = i + 1 * N := by omega
                    rw [hmod_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : i < N)]
                rw [hp1, hp2, Nat.add_comm]
              have hle_sum : sumMNat_s21 N (fun y => Int.natAbs (A_W ((s1 + y) % N) - C)) ≤
                  sumMNat_s21 N (fun y => N * Int.natAbs ((ones (u.take y) : Int) - (ones (v.take y) : Int)) + N) := by
                apply sumMNat_s21f_le
                intro y hy
                have hty := hterm_ge y hy
                omega
              have hadd_N : sumMNat_s21 N (fun y => N * Int.natAbs ((ones (u.take y) : Int) - (ones (v.take y) : Int)) + N) =
                  N * sumMNat_s21 N (fun y => Int.natAbs ((ones (u.take y) : Int) - (ones (v.take y) : Int))) + N * N := by
                have hsplit : ∀ n (f : Nat → Nat),
                    sumMNat_s21 n (fun y => N * f y + N) = N * sumMNat_s21 n f + n * N := by
                  intro n f
                  induction n with
                  | zero => simp [sumMNat_s21]
                  | succ n ih =>
                    simp only [sumMNat_s21, ih, Nat.succ_mul, Nat.mul_add]
                    omega
                exact hsplit N _
              rw [hrot_sum]
              rw [hadd_N, hl1] at hle_sum
              exact hle_sum
            have hsum_seg : 2 * Q * n0 * (N * gap) ≤ sumMNat_s21 N (fun t => Int.natAbs (A_W t - C)) := by
              have htri_sum_eq : ∀ k ≤ 4 * Q,
                  sumMNat_s21 (triT N Q k) (fun t => Int.natAbs (A_W t - C)) =
                    sumMNat_s21 k (fun j => sumMNat_s21 (N / (4 * Q) + if j < N % (4 * Q) then 1 else 0)
                      (fun u => Int.natAbs (A_W (triT N Q j + u) - C))) := by
                intro k hk
                induction k with
                | zero => simp [triT, sumMNat_s21]
                | succ k ih =>
                  rw [triT_succ_s21f, sumMNat_s21f_add, ih (by omega), sumMNat_s21]
              have h4Q_eq : triT N Q (4 * Q) = N := by
                have := triNs_take_sum_s21f N Q (4 * Q) (Nat.le_refl _)
                have htk : (triNs N Q).take (4 * Q) = triNs N Q := by
                  rw [← triNs_length_s21f N Q]; exact List.take_length _
                rw [htk, triNs_sum_s21f N Q hQ] at this
                exact this.symm
              have hge_n0 : sumMNat_s21 (4 * Q) (fun j => sumMNat_s21 n0 (fun u => Int.natAbs (A_W (triT N Q j + u) - C))) ≤
                  sumMNat_s21 N (fun t => Int.natAbs (A_W t - C)) := by
                conv => rhs; arg 1; rw [← h4Q_eq]
                rw [htri_sum_eq (4 * Q) (Nat.le_refl _)]
                apply sumMNat_s21f_le
                intro j _
                exact sumMNat_mono_s21 n0 (n0 + if j < N % (4 * Q) then 1 else 0) (Nat.le_add_right n0 _) _
              have h4blocks : sumMNat_s21 (4 * Q) (fun j => sumMNat_s21 n0 (fun u => Int.natAbs (A_W (triT N Q j + u) - C))) =
                  sumMNat_s21 Q (fun j =>
                    sumMNat_s21 n0 (fun u => Int.natAbs (A_W (triT N Q j + u) - C)) +
                    sumMNat_s21 n0 (fun u => Int.natAbs (A_W (triT N Q (j + Q) + u) - C))) +
                  sumMNat_s21 Q (fun j =>
                    sumMNat_s21 n0 (fun u => Int.natAbs (A_W (triT N Q (3 * Q + j) + u) - C)) +
                    sumMNat_s21 n0 (fun u => Int.natAbs (A_W (triT N Q (2 * Q + j) + u) - C))) := by
                let g : Nat → Nat := fun j => sumMNat_s21 n0 (fun u => Int.natAbs (A_W (triT N Q j + u) - C))
                have h4Q : 4 * Q = Q + Q + Q + Q := by omega
                have hadd_dist : ∀ n (f1 f2 : Nat → Nat),
                    sumMNat_s21 n f1 + sumMNat_s21 n f2 = sumMNat_s21 n (fun i => f1 i + f2 i) := by
                  intro n f1 f2
                  induction n with
                  | zero => simp [sumMNat_s21]
                  | succ n ih => simp only [sumMNat_s21, ih]; omega
                have h1 : sumMNat_s21 (4 * Q) g =
                    sumMNat_s21 Q g + sumMNat_s21 Q (fun j => g (Q + j)) +
                    sumMNat_s21 Q (fun j => g (2 * Q + j)) + sumMNat_s21 Q (fun j => g (3 * Q + j)) := by
                  rw [h4Q, sumMNat_s21f_add, sumMNat_s21f_add, sumMNat_s21f_add]
                  have hs1 : sumMNat_s21 Q (fun i => g (Q + Q + i)) = sumMNat_s21 Q (fun j => g (2 * Q + j)) :=
                    hsum_congr _ _ _ fun i _ => by congr 1; omega
                  have hs2 : sumMNat_s21 Q (fun i => g (Q + Q + Q + i)) = sumMNat_s21 Q (fun j => g (3 * Q + j)) :=
                    hsum_congr _ _ _ fun i _ => by congr 1; omega
                  rw [hs1, hs2]
                have h2 : sumMNat_s21 Q (fun j => g (Q + j)) = sumMNat_s21 Q (fun j => g (j + Q)) :=
                  hsum_congr _ _ _ fun j _ => by rw [Nat.add_comm]
                rw [h1, h2, ← hadd_dist Q (fun j => g (3 * Q + j)) (fun j => g (2 * Q + j)),
                    ← hadd_dist Q g (fun j => g (j + Q))]
                omega
              have hb1 : Q * (n0 * (N * gap)) ≤
                  sumMNat_s21 Q (fun j =>
                    sumMNat_s21 n0 (fun u => Int.natAbs (A_W (triT N Q j + u) - C)) +
                    sumMNat_s21 n0 (fun u => Int.natAbs (A_W (triT N Q (j + Q) + u) - C))) := by
                calc Q * (n0 * (N * gap))
                    = sumMNat_s21 Q (fun _ => n0 * (N * gap)) := (sumMNat_s21f_const Q _).symm
                  _ = sumMNat_s21 Q (fun _ => sumMNat_s21 n0 (fun _ => N * gap)) :=
                        hsum_congr _ _ _ fun _ _ => by rw [sumMNat_s21f_const]
                  _ ≤ _ := by
                        apply sumMNat_s21f_le
                        intro j hj
                        have hdist : ∀ n (f1 f2 : Nat → Nat),
                            sumMNat_s21 n f1 + sumMNat_s21 n f2 = sumMNat_s21 n (fun i => f1 i + f2 i) := by
                          intro n f1 f2; induction n with | zero => simp [sumMNat_s21] | succ n ih => simp only [sumMNat_s21, ih]; omega
                        rw [hdist]
                        apply sumMNat_s21f_le
                        intro u hu
                        have hp := (hpair_diff j hj u hu).1
                        have hcomm : (((Q - 1 : Nat) : Int) * (a : Int) - (Dmax : Int) - 2) * (N : Int) = ((N * gap : Nat) : Int) := by
                          rw [hgap_int, Int.natCast_mul, Int.mul_comm]
                        rw [hcomm] at hp
                        omega
              have hb2 : Q * (n0 * (N * gap)) ≤
                  sumMNat_s21 Q (fun j =>
                    sumMNat_s21 n0 (fun u => Int.natAbs (A_W (triT N Q (3 * Q + j) + u) - C)) +
                    sumMNat_s21 n0 (fun u => Int.natAbs (A_W (triT N Q (2 * Q + j) + u) - C))) := by
                calc Q * (n0 * (N * gap))
                    = sumMNat_s21 Q (fun _ => n0 * (N * gap)) := (sumMNat_s21f_const Q _).symm
                  _ = sumMNat_s21 Q (fun _ => sumMNat_s21 n0 (fun _ => N * gap)) :=
                        hsum_congr _ _ _ fun _ _ => by rw [sumMNat_s21f_const]
                  _ ≤ _ := by
                        apply sumMNat_s21f_le
                        intro j hj
                        have hdist : ∀ n (f1 f2 : Nat → Nat),
                            sumMNat_s21 n f1 + sumMNat_s21 n f2 = sumMNat_s21 n (fun i => f1 i + f2 i) := by
                          intro n f1 f2; induction n with | zero => simp [sumMNat_s21] | succ n ih => simp only [sumMNat_s21, ih]; omega
                        rw [hdist]
                        apply sumMNat_s21f_le
                        intro u hu
                        have hp := (hpair_diff j hj u hu).2
                        have hcomm : (((Q - 1 : Nat) : Int) * (a : Int) - (Dmax : Int) - 2) * (N : Int) = ((N * gap : Nat) : Int) := by
                          rw [hgap_int, Int.natCast_mul, Int.mul_comm]
                        rw [hcomm] at hp
                        omega
              have hcomb : 2 * Q * n0 * (N * gap) = Q * (n0 * (N * gap)) + Q * (n0 * (N * gap)) := by
                have : 2 * Q * n0 * (N * gap) = 2 * (Q * (n0 * (N * gap))) := by ac_rfl
                rw [this, Nat.two_mul]
              rw [hcomb]
              exact Nat.le_trans (Nat.add_le_add hb1 hb2) (by rw [← h4blocks]; exact hge_n0)
            have hN_mul : N * (2 * Q * n0 * gap) ≤ N * l1DistNat (oneIndices u) (oneIndices v) + N * N := by
              have ha : N * (2 * Q * n0 * gap) = 2 * Q * n0 * (N * gap) := by ac_rfl
              rw [ha]; exact Nat.le_trans hsum_seg hsum_rot
            have hN_sub : N * (2 * Q * n0 * gap - N) ≤ N * l1DistNat (oneIndices u) (oneIndices v) := by
              rw [Nat.mul_sub_left_distrib]
              omega
            exact Nat.le_of_mul_le_mul_left hN_sub hN
          have hlb_nr : 2 * Q * n0 * gap - N ≤ N * r := by
            have hl0 := hl1_all 0 hN 0 hN
            have hbound : ∀ (xs ys : List Nat) (r0 : Nat), xs.length = r0 → ys.length = r0 →
                (∀ x ∈ xs, x < N) → (∀ y ∈ ys, y < N) → l1DistNat xs ys ≤ N * r0 := by
              intro xs
              induction xs with
              | nil =>
                intro ys r0 hxl _ _ _
                simp only [List.length_nil] at hxl
                subst hxl; simp [l1DistNat]
              | cons x xs' ihx =>
                intro ys r0 hxl hyl hbx hby
                cases ys with
                | nil => simp at hxl hyl; omega
                | cons y ys' =>
                  cases r0 with
                  | zero => simp at hxl
                  | succ r'' =>
                    simp only [List.length_cons] at hxl hyl
                    have hrec := ihx ys' r'' (by omega) (by omega)
                      (fun z hz => hbx z (List.mem_cons_of_mem _ hz))
                      (fun z hz => hby z (List.mem_cons_of_mem _ hz))
                    simp only [l1DistNat]
                    have hxN := hbx x (List.mem_cons_self _ _)
                    have hyN := hby y (List.mem_cons_self _ _)
                    have hmul : N * (r'' + 1) = N + N * r'' := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
                    rw [hmul]
                    by_cases hxy : x ≤ y <;> simp [hxy] <;> omega
            have hlt_mem : ∀ (d : List Bool), d.length = N → ∀ x ∈ oneIndices d, x < N := by
              intro d hd x hx
              obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hx
              rw [← hi_eq]
              have := (oneIndices_take_spec d i hi_lt).1
              omega
            have hle_nr := hbound (oneIndices (rotL 0 W)) (oneIndices (rotL 0 (dStar N r))) r
              (by rw [oneIndices_length, ones_rotL, hW_ones'])
              (by rw [oneIndices_length, ones_rotL, dStar_ones N r hN (Nat.le_of_lt hrN)])
              (hlt_mem _ (by rw [rotL_length, hW_len']))
              (hlt_mem _ (by rw [rotL_length, dStar_length]))
            exact Nat.le_trans hl0 hle_nr
          exact deltaCyc_ge_of_all_s21f N r (2 * Q * n0 * gap - N) W hlb_nr hl1_all
        · have : 2 * Q * n0 * gap - N = 0 := by omega
          rw [this]; exact Nat.zero_le _
      exact hdelta_lb
  refine ⟨hinF, hsum_all_pairs, ?_⟩
  rintro ⟨hQ10, hn8, hD_le⟩
  let gap := (Q - 1) * a - Dmax - 2
  have hgap20 : 9 * Q * a ≤ 20 * gap := by
    have hQa_le : Q * a + 12 * a ≤ 4 * Q * a := by
      have : 4 * a ≤ Q * a := Nat.mul_le_mul_right a (by omega)
      have h12 : 12 * a = 3 * (4 * a) := by ac_rfl
      have h4Q : 4 * Q * a = Q * a + 3 * (Q * a) := by
        rw [Nat.mul_assoc 4 Q a, show (4 : Nat) = 1 + 3 from rfl, Nat.add_mul, Nat.one_mul]
      omega
    have hQa_sub : (Q - 1) * a + a = Q * a := by
      conv => lhs; rhs; rw [← Nat.one_mul a]
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 1 ≤ Q)]
    have hD_4 : 4 * (Dmax + 2) ≤ 4 * ((Q - 1) * a) := by
      have h8 : 8 ≤ 8 * a := Nat.le_mul_of_pos_right 8 ha
      have h4sub : 4 * ((Q - 1) * a) + 4 * a = 4 * Q * a := by
        rw [← Nat.mul_add, hQa_sub, Nat.mul_assoc]
      omega
    have hD_le_sub : Dmax + 2 ≤ (Q - 1) * a := by omega
    have hgap_add : gap + (Dmax + 2) + a = Q * a := by
      dsimp [gap]; omega
    have h20_eq : 20 * gap + 20 * (Dmax + 2) + 20 * a = 20 * (Q * a) := by
      rw [← Nat.mul_add, ← Nat.mul_add, hgap_add]
    have h20_ub : 20 * (Dmax + 2) + 20 * a ≤ 11 * (Q * a) := by
      have h40 : 40 ≤ 40 * a := Nat.le_mul_of_pos_right 40 ha
      have h60 : 60 * a ≤ 6 * (Q * a) := by
        have := Nat.mul_le_mul_right a hQ10
        omega
      have h20D : 20 * Dmax = 5 * (4 * Dmax) := by ac_rfl
      omega
    have h9Q : 9 * Q * a = 9 * (Q * a) := Nat.mul_assoc 9 Q a
    omega
  have hn0_N : 4 * N ≤ 9 * (2 * Q * n0) := by
    have hlt_N : N < 4 * Q * (n0 + 1) := by
      have hdm := Nat.div_add_mod N (4 * Q)
      have hmod := Nat.mod_lt N (by omega : 0 < 4 * Q)
      rw [Nat.mul_add, Nat.mul_one]; dsimp [n0]; omega
    have h8_9 : 8 * (n0 + 1) ≤ 9 * n0 := by omega
    have h1 : 8 * N ≤ 8 * (4 * Q * (n0 + 1)) := Nat.mul_le_mul_left 8 (Nat.le_of_lt hlt_N)
    have h2 : 8 * (4 * Q * (n0 + 1)) = 4 * Q * (8 * (n0 + 1)) := by ac_rfl
    have h3 : 4 * Q * (8 * (n0 + 1)) ≤ 4 * Q * (9 * n0) := Nat.mul_le_mul_left _ h8_9
    have h4 : 4 * Q * (9 * n0) = 2 * (9 * (2 * Q * n0)) := by ac_rfl
    omega
  have h5_ge : N * Q * a ≤ 5 * (2 * Q * n0 * gap) := by
    have h1 : 4 * (N * Q * a) = (4 * N) * (Q * a) := by ac_rfl
    have h2 : (4 * N) * (Q * a) ≤ (9 * (2 * Q * n0)) * (Q * a) := Nat.mul_le_mul_right (Q * a) hn0_N
    have h3 : (9 * (2 * Q * n0)) * (Q * a) = (2 * Q * n0) * (9 * Q * a) := by ac_rfl
    have h4 : (2 * Q * n0) * (9 * Q * a) ≤ (2 * Q * n0) * (20 * gap) := Nat.mul_le_mul_left _ hgap20
    have h5 : (2 * Q * n0) * (20 * gap) = 4 * (5 * (2 * Q * n0 * gap)) := by ac_rfl
    omega
  have hN_small : 10 * N ≤ N * Q * a := by
    have h10 : 10 ≤ Q * a := Nat.le_trans hQ10 (Nat.le_mul_of_pos_right Q ha)
    have hmul := Nat.mul_le_mul_left N h10
    rwa [Nat.mul_comm N 10, ← Nat.mul_assoc] at hmul
  have h50_ge : 5 * (N * Q * a) ≤ 50 * (2 * Q * n0 * gap - N) := by
    by_cases hbig : N ≤ 2 * Q * n0 * gap
    · have h1 : 50 * (2 * Q * n0 * gap - N) = 50 * (2 * Q * n0 * gap) - 50 * N :=
        Nat.mul_sub_left_distrib _ _ _
      have h2 : 10 * (N * Q * a) ≤ 50 * (2 * Q * n0 * gap) := by omega
      omega
    · exfalso; omega
  have hdelta_bd : 20 * (2 * Q * a + Dmax + 1) ≤ 50 * Q * a := by
    have h10_qa : 10 ≤ Q * a := Nat.le_trans hQ10 (Nat.le_mul_of_pos_right Q ha)
    have h1 : 20 * (2 * Q * a) = 40 * (Q * a) := by ac_rfl
    have h2 : 20 * Dmax = 5 * (4 * Dmax) := by ac_rfl
    have h3 : 20 * (2 * Q * a + Dmax + 1) = 40 * (Q * a) + 5 * (4 * Dmax) + 20 := by
      rw [Nat.mul_add, Nat.mul_add, h1, h2]
    have h4 : 50 * Q * a = 50 * (Q * a) := Nat.mul_assoc 50 Q a
    omega
  have h25_fin : 20 * (N * (2 * Q * a + Dmax + 1)) ≤ 20 * (25 * (2 * Q * n0 * gap - N)) := by
    have h1 : 20 * (N * (2 * Q * a + Dmax + 1)) = N * (20 * (2 * Q * a + Dmax + 1)) := by ac_rfl
    have h2 : N * (50 * Q * a) = 10 * (5 * (N * Q * a)) := by ac_rfl
    have h3 : 10 * (50 * (2 * Q * n0 * gap - N)) = 20 * (25 * (2 * Q * n0 * gap - N)) := by
      rw [← Nat.mul_assoc 10 50, ← Nat.mul_assoc 20 25]
    have h4 : N * (20 * (2 * Q * a + Dmax + 1)) ≤ N * (50 * Q * a) := Nat.mul_le_mul_left N hdelta_bd
    have h5 : 10 * (5 * (N * Q * a)) ≤ 10 * (50 * (2 * Q * n0 * gap - N)) := Nat.mul_le_mul_left 10 h50_ge
    omega
  exact Nat.le_trans (Nat.le_of_mul_le_mul_left h25_fin (by decide)) (Nat.mul_le_mul_left 25 hsum_all_pairs)

private def allBoundedLists_s21f (B : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 => (List.range B).flatMap fun a => (allBoundedLists_s21f B k).map (a :: ·)

private theorem allBoundedLists_length_s21f (B k : Nat) :
    (allBoundedLists_s21f B k).length = B ^ k := by
  induction k with
  | zero => simp [allBoundedLists_s21f]
  | succ k ih =>
    simp only [allBoundedLists_s21f]
    have hfm : ∀ xs : List Nat,
        (xs.flatMap fun a => (allBoundedLists_s21f B k).map (a :: ·)).length = xs.length * B ^ k := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ihx => simp [List.flatMap_cons, List.length_append, List.length_map, ih, ihx, Nat.succ_mul, Nat.add_comm]
    rw [hfm, List.length_range, Nat.pow_succ, Nat.mul_comm]

private theorem allBoundedLists_mem_iff_s21f (B k : Nat) (l : List Nat) :
    l ∈ allBoundedLists_s21f B k ↔ ∃ hl : l.length = k, ∀ i (hi : i < k), l[i]'(by rw [hl]; exact hi) < B := by
  induction k generalizing l with
  | zero =>
    simp only [allBoundedLists_s21f, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, fun i hi => by omega⟩
    · rintro ⟨hl, _⟩; exact List.eq_nil_of_length_eq_zero hl
  | succ k ih =>
    simp only [allBoundedLists_s21f, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨a, ha, l', hl', rfl⟩
      obtain ⟨hll, hbd⟩ := (ih l').mp hl'
      refine ⟨by simp [hll], fun i hi => ?_⟩
      cases i with
      | zero => simpa using ha
      | succ i => simpa using hbd i (by omega)
    · rintro ⟨hl, hbd⟩
      cases l with
      | nil => simp at hl
      | cons a l' =>
        have ha : a < B := hbd 0 (by omega)
        have hbd' : ∀ i (hi : i < k), l'[i]'(by simp at hl; omega) < B := by
          intro i hi; simpa using hbd (i + 1) (by omega)
        exact ⟨a, ha, l', (ih l').mpr ⟨by simp at hl; exact hl, hbd'⟩, rfl⟩

private theorem nodup_map_inj_s21f {α β : Type _} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup := by
  intro xs hnd
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hnd.2⟩
    rcases List.mem_map.mp hm with ⟨y, hy, heq⟩
    exact hnd.1 (hinj y x heq ▸ hy)

private theorem nodup_append_s21f {α : Type _} {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hdisj : ∀ a ∈ l1, a ∉ l2) : (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => simpa using h2
  | cons x xs ih =>
    rw [List.nodup_cons] at h1
    simp only [List.cons_append, List.nodup_cons, List.mem_append]
    refine ⟨fun hm => ?_, ih h1.2 (fun a ha => hdisj a (List.mem_cons_of_mem _ ha))⟩
    rcases hm with hxs | hl2
    · exact h1.1 hxs
    · exact hdisj x (List.mem_cons_self _ _) hl2

private theorem range_nodup_s21f (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => simp [List.Nodup]
  | succ n ih =>
    rw [List.range_succ]
    refine nodup_append_s21f ih (by simp [List.Nodup]) (fun a ha hm => ?_)
    have ha' := List.mem_range.mp ha
    simp at hm
    omega

private theorem allBoundedLists_nodup_s21f (B k : Nat) :
    (allBoundedLists_s21f B k).Nodup := by
  induction k with
  | zero => simp [allBoundedLists_s21f, List.Nodup]
  | succ k ih =>
    simp only [allBoundedLists_s21f]
    have hmap_nd : ∀ a, ((allBoundedLists_s21f B k).map (a :: ·)).Nodup := by
      intro a
      exact nodup_map_inj_s21f (fun x y h => (List.cons.inj h).2) ih
    have hfm_nd : ∀ xs : List Nat, xs.Nodup →
        (xs.flatMap fun a => (allBoundedLists_s21f B k).map (a :: ·)).Nodup := by
      intro xs hxs
      induction xs with
      | nil => simp [List.Nodup]
      | cons x xs' ihx =>
        simp only [List.flatMap_cons]
        have hx_notin : x ∉ xs' := (List.nodup_cons.mp hxs).1
        have hxs_nd : xs'.Nodup := (List.nodup_cons.mp hxs).2
        refine nodup_append_s21f (hmap_nd x) (ihx hxs_nd) (fun z hz1 hz2 => ?_)
        rcases List.mem_map.mp hz1 with ⟨l1, _, rfl⟩
        rcases List.mem_flatMap.mp hz2 with ⟨y, hy, hy2⟩
        rcases List.mem_map.mp hy2 with ⟨l2, _, heq⟩
        have hxy : y = x := (List.cons.inj heq).1
        subst hxy
        exact hx_notin hy
    exact hfm_nd (List.range B) (range_nodup_s21f B)

private theorem card_exp_step_s21f (A B t : Nat) (hbase : B ^ t * 2 ≤ A ^ t) :
    ∀ k : Nat, B ^ k * 2 ^ (k / t) ≤ A ^ k := by
  intro k
  have hdiv : ∀ q r0 : Nat, r0 < t → B ^ (t * q + r0) * 2 ^ q ≤ A ^ (t * q + r0) := by
    intro q
    induction q with
    | zero =>
      intro r0 _
      simp only [Nat.mul_zero, Nat.zero_add, Nat.pow_zero, Nat.mul_one]
      by_cases hBA : B ≤ A
      · exact Nat.pow_le_pow_left hBA r0
      · exfalso
        have hAB : A < B := by omega
        by_cases ht0 : t = 0
        · subst ht0; simp at hbase
        · have : A ^ t < B ^ t := nat_pow_lt_pow_left_s21f hAB (by omega)
          have : 1 ≤ B ^ t := Nat.pow_pos (by omega)
          omega
    | succ q ih =>
      intro r0 hr0
      have ih0 := ih r0 hr0
      have hmul : t * (q + 1) + r0 = (t * q + r0) + t := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [hmul, Nat.pow_add B (t * q + r0) t, Nat.pow_add A (t * q + r0) t, Nat.pow_succ 2 q]
      have hcomm : (B ^ (t * q + r0) * B ^ t) * (2 ^ q * 2) =
          (B ^ (t * q + r0) * 2 ^ q) * (B ^ t * 2) := by ac_rfl
      rw [hcomm]
      exact Nat.mul_le_mul ih0 hbase
  have ht0 : 0 < t := by
    by_cases ht : t = 0
    · subst ht; simp at hbase
    · omega
  have hdm := Nat.div_add_mod k t
  have hmod := Nat.mod_lt k ht0
  have hq := hdiv (k / t) (k % t) hmod
  rwa [hdm] at hq

private theorem le_natSqrt_iff_s21f {a n : Nat} : a ≤ natSqrt n ↔ a ^ 2 ≤ n := by
  constructor
  · intro h
    have hsq : a ^ 2 ≤ (natSqrt n) ^ 2 := by rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul h h
    exact Nat.le_trans hsq (natSqrt_spec n).1
  · intro h
    apply Classical.byContradiction
    intro hlt
    have hle : natSqrt n + 1 ≤ a := by omega
    have hsq : (natSqrt n + 1) ^ 2 ≤ a ^ 2 := by rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hle hle
    have h2 := (natSqrt_spec n).2
    omega

private theorem card_c12_ineq_s21f (r : Nat) (hr : 360000 ≤ r) :
    let s := natSqrt r
    let Q := s / 6
    let D := Q / 4
    r ^ (s + 1) ≤ (D + 1) ^ (24 * Q) := by
  intro s Q D
  have hs600 : 600 ≤ s := le_natSqrt_iff_s21f.mpr (by omega)
  have hr_lt : r < (s + 1) ^ 2 := (natSqrt_spec r).2
  have hr_pow : r ^ (s + 1) ≤ (s + 1) ^ (2 * (s + 1)) := by
    have h1 : r ^ (s + 1) ≤ ((s + 1) ^ 2) ^ (s + 1) := Nat.pow_le_pow_left (Nat.le_of_lt hr_lt) _
    rwa [← Nat.pow_mul] at h1
  have hD25 : 25 ≤ D := by dsimp [D, Q]; omega
  have hs_le_D : s + 1 ≤ 24 * (D + 1) := by dsimp [D, Q]; omega
  have h13_12 : 13 * (s + 1) ≤ 12 * (D + 1) ^ 2 := by
    have h1 : 13 * (s + 1) ≤ 13 * (24 * (D + 1)) := Nat.mul_le_mul_left 13 hs_le_D
    have h2 : 13 * (24 * (D + 1)) = 312 * (D + 1) := by omega
    have h3 : 312 * (D + 1) ≤ 12 * (D + 1) * (D + 1) := Nat.mul_le_mul_right (D + 1) (by omega)
    have h4 : 12 * (D + 1) * (D + 1) = 12 * (D + 1) ^ 2 := by rw [Nat.pow_two, Nat.mul_assoc]
    omega
  have h12Q : 2 * s - 10 ≤ 12 * Q := by dsimp [Q]; omega
  have hD_pos : 1 ≤ (D + 1) ^ 2 := Nat.pow_pos (by omega)
  have hstep1 : ((s + 1) ^ 2) ^ (s + 1) ≤ ((D + 1) ^ 2) ^ (12 * Q) := by
    have hpow_12Q : ((D + 1) ^ 2) ^ (2 * s - 10) ≤ ((D + 1) ^ 2) ^ (12 * Q) :=
      Nat.pow_le_pow_right hD_pos h12Q
    have hpow_base : 12 ^ (2 * s - 10) * ((s + 1) ^ 2) ^ (s + 1) ≤ 12 ^ (2 * s - 10) * ((D + 1) ^ 2) ^ (2 * s - 10) := by
      have h13_pow : (13 * (s + 1)) ^ (2 * s - 10) ≤ (12 * (D + 1) ^ 2) ^ (2 * s - 10) :=
        Nat.pow_le_pow_left h13_12 _
      rw [Nat.mul_pow, Nat.mul_pow] at h13_pow
      have hbase_step : 12 ^ (2 * s - 10) * 2 ^ ((2 * s - 10) / 9) ≤ 13 ^ (2 * s - 10) :=
        card_exp_step_s21f 13 12 9 (by decide) (2 * s - 10)
      have hpoly_step : ∀ k : Nat, 600 ≤ k → (k + 1) ^ 12 ≤ 2 ^ ((2 * k - 10) / 9) := by
        intro k hk
        have hstep9 : ∀ m : Nat, 600 ≤ m → (m + 1) ^ 12 ≤ 2 ^ ((2 * m - 10) / 9) →
            (m + 9 + 1) ^ 12 ≤ 2 ^ ((2 * (m + 9) - 10) / 9) := by
          intro m hm hih
          have hm_10 : 10 * (m + 9 + 1) ≤ 11 * (m + 1) := by omega
          have hp12 : 10 ^ 12 * (m + 9 + 1) ^ 12 ≤ 4 * 10 ^ 12 * (m + 1) ^ 12 := by
            have h1 := Nat.pow_le_pow_left hm_10 12
            rw [Nat.mul_pow, Nat.mul_pow] at h1
            have h11_10 : (11 : Nat) ^ 12 ≤ 4 * 10 ^ 12 := by decide
            have h2 := Nat.mul_le_mul_right ((m + 1) ^ 12) h11_10
            have h3 : (4 * 10 ^ 12) * (m + 1) ^ 12 = 4 * 10 ^ 12 * (m + 1) ^ 12 := rfl
            omega
          have h4_le : (m + 9 + 1) ^ 12 ≤ 4 * (m + 1) ^ 12 := by
            have ha : 10 ^ 12 * (4 * (m + 1) ^ 12) = 4 * 10 ^ 12 * (m + 1) ^ 12 := by ac_rfl
            rw [← ha] at hp12
            exact Nat.le_of_mul_le_mul_left hp12 (by decide)
          have hexp : (2 * (m + 9) - 10) / 9 = (2 * m - 10) / 9 + 2 := by omega
          rw [hexp, Nat.pow_add, show (2 ^ 2 : Nat) = 4 by decide, Nat.mul_comm _ 4]
          omega
        have hbase_9 : ∀ r0 : Nat, r0 < 9 → (600 + r0 + 1) ^ 12 ≤ 2 ^ ((2 * (600 + r0) - 10) / 9) := by
          intro r0 hr0
          have h1 : (600 + r0 + 1) ^ 12 ≤ (2 ^ 10) ^ 12 := Nat.pow_le_pow_left (by omega) 12
          have h2 : (2 ^ 10) ^ 12 = 2 ^ 120 := (Nat.pow_mul 2 10 12).symm
          have h3 : 120 ≤ (2 * (600 + r0) - 10) / 9 := by omega
          exact Nat.le_trans h1 (by rw [h2]; exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) h3)
        have hdm : k = 600 + 9 * ((k - 600) / 9) + (k - 600) % 9 := by omega
        have hgen : ∀ q r0 : Nat, r0 < 9 → (600 + 9 * q + r0 + 1) ^ 12 ≤ 2 ^ ((2 * (600 + 9 * q + r0) - 10) / 9) := by
          intro q
          induction q with
          | zero => intro r0 hr0; simp; exact hbase_9 r0 hr0
          | succ q ih =>
            intro r0 hr0
            have h1 := hstep9 (600 + 9 * q + r0) (by omega) (ih r0 hr0)
            have heq : 600 + 9 * (q + 1) + r0 = 600 + 9 * q + r0 + 9 := by omega
            rw [heq]; exact h1
        have hfinal := hgen ((k - 600) / 9) ((k - 600) % 9) (Nat.mod_lt _ (by decide))
        rwa [← hdm] at hfinal
      have hpoly_k := hpoly_step s hs600
      have hsplit_s : (s + 1) ^ (2 * s - 10) * 2 ^ ((2 * s - 10) / 9) ≥ ((s + 1) ^ 2) ^ (s + 1) := by
        have h1 : 2 * s - 10 + 12 = 2 * (s + 1) := by omega
        have h2 : ((s + 1) ^ 2) ^ (s + 1) = (s + 1) ^ (2 * (s + 1)) := (Nat.pow_mul _ _ _).symm
        rw [h2, ← h1, Nat.pow_add]
        exact Nat.mul_le_mul_left _ hpoly_k
      have hmul_c : 12 ^ (2 * s - 10) * ((s + 1) ^ 2) ^ (s + 1) ≤
          (12 ^ (2 * s - 10) * 2 ^ ((2 * s - 10) / 9)) * (s + 1) ^ (2 * s - 10) := by
        have ha : (12 ^ (2 * s - 10) * 2 ^ ((2 * s - 10) / 9)) * (s + 1) ^ (2 * s - 10) =
            12 ^ (2 * s - 10) * ((s + 1) ^ (2 * s - 10) * 2 ^ ((2 * s - 10) / 9)) := by ac_rfl
        rw [ha]
        exact Nat.mul_le_mul_left _ hsplit_s
      have hmul_d := Nat.mul_le_mul_right ((s + 1) ^ (2 * s - 10)) hbase_step
      exact Nat.le_trans hmul_c (Nat.le_trans hmul_d h13_pow)
    have hpow_le : ((s + 1) ^ 2) ^ (s + 1) ≤ ((D + 1) ^ 2) ^ (2 * s - 10) :=
      Nat.le_of_mul_le_mul_left hpow_base (Nat.pow_pos (by decide))
    exact Nat.le_trans hpow_le hpow_12Q
  have hr_eq : (s + 1) ^ (2 * (s + 1)) = ((s + 1) ^ 2) ^ (s + 1) := Nat.pow_mul _ 2 (s + 1)
  have hD_eq : ((D + 1) ^ 2) ^ (12 * Q) = (D + 1) ^ (24 * Q) := by
    rw [← Nat.pow_mul, show 2 * (12 * Q) = 24 * Q by omega]
  exact Nat.le_trans hr_pow (by rw [hr_eq, ← hD_eq]; exact hstep1)

private theorem card_c10_ineq_s21f (r : Nat) (hr : 176400 ≤ r) :
    let s := natSqrt r
    let Q := s / 5
    let D := Q / 4
    r ^ (s + 1) ≤ (D + 1) ^ (20 * Q) := by
  intro s Q D
  have hs420 : 420 ≤ s := le_natSqrt_iff_s21f.mpr (by omega)
  have hr_lt : r < (s + 1) ^ 2 := (natSqrt_spec r).2
  have hr_pow : r ^ (s + 1) ≤ (s + 1) ^ (2 * (s + 1)) := by
    have h1 : r ^ (s + 1) ≤ ((s + 1) ^ 2) ^ (s + 1) := Nat.pow_le_pow_left (Nat.le_of_lt hr_lt) _
    rwa [← Nat.pow_mul] at h1
  have hD21 : 21 ≤ D := by dsimp [D, Q]; omega
  have hs_le_D : s + 1 ≤ 20 * (D + 1) := by dsimp [D, Q]; omega
  have h11_10 : 11 * (s + 1) ≤ 10 * (D + 1) ^ 2 := by
    have h1 : 11 * (s + 1) ≤ 11 * (20 * (D + 1)) := Nat.mul_le_mul_left 11 hs_le_D
    have h2 : 11 * (20 * (D + 1)) = 220 * (D + 1) := by omega
    have h3 : 220 * (D + 1) ≤ 10 * (D + 1) * (D + 1) := Nat.mul_le_mul_right (D + 1) (by omega)
    have h4 : 10 * (D + 1) * (D + 1) = 10 * (D + 1) ^ 2 := by rw [Nat.pow_two, Nat.mul_assoc]
    omega
  have h10Q : 2 * s - 8 ≤ 10 * Q := by dsimp [Q]; omega
  have hD_pos : 1 ≤ (D + 1) ^ 2 := Nat.pow_pos (by omega)
  have hstep1 : ((s + 1) ^ 2) ^ (s + 1) ≤ ((D + 1) ^ 2) ^ (10 * Q) := by
    have hpow_10Q : ((D + 1) ^ 2) ^ (2 * s - 8) ≤ ((D + 1) ^ 2) ^ (10 * Q) :=
      Nat.pow_le_pow_right hD_pos h10Q
    have hpow_base : 10 ^ (2 * s - 8) * ((s + 1) ^ 2) ^ (s + 1) ≤ 10 ^ (2 * s - 8) * ((D + 1) ^ 2) ^ (2 * s - 8) := by
      have h11_pow : (11 * (s + 1)) ^ (2 * s - 8) ≤ (10 * (D + 1) ^ 2) ^ (2 * s - 8) :=
        Nat.pow_le_pow_left h11_10 _
      rw [Nat.mul_pow, Nat.mul_pow] at h11_pow
      have hbase_step : 10 ^ (2 * s - 8) * 2 ^ ((2 * s - 8) / 8) ≤ 11 ^ (2 * s - 8) :=
        card_exp_step_s21f 11 10 8 (by decide) (2 * s - 8)
      have hpoly_step : ∀ k : Nat, 420 ≤ k → (k + 1) ^ 10 ≤ 2 ^ ((2 * k - 8) / 8) := by
        intro k hk
        have hstep8 : ∀ m : Nat, 420 ≤ m → (m + 1) ^ 10 ≤ 2 ^ ((2 * m - 8) / 8) →
            (m + 8 + 1) ^ 10 ≤ 2 ^ ((2 * (m + 8) - 8) / 8) := by
          intro m hm hih
          have hm_10 : 10 * (m + 8 + 1) ≤ 11 * (m + 1) := by omega
          have hp10 : 10 ^ 10 * (m + 8 + 1) ^ 10 ≤ 4 * 10 ^ 10 * (m + 1) ^ 10 := by
            have h1 := Nat.pow_le_pow_left hm_10 10
            rw [Nat.mul_pow, Nat.mul_pow] at h1
            have h11_10' : (11 : Nat) ^ 10 ≤ 4 * 10 ^ 10 := by decide
            have h2 := Nat.mul_le_mul_right ((m + 1) ^ 10) h11_10'
            have h3 : (4 * 10 ^ 10) * (m + 1) ^ 10 = 4 * 10 ^ 10 * (m + 1) ^ 10 := rfl
            omega
          have h4_le : (m + 8 + 1) ^ 10 ≤ 4 * (m + 1) ^ 10 := by
            have ha : 10 ^ 10 * (4 * (m + 1) ^ 10) = 4 * 10 ^ 10 * (m + 1) ^ 10 := by ac_rfl
            rw [← ha] at hp10
            exact Nat.le_of_mul_le_mul_left hp10 (by decide)
          have hexp : (2 * (m + 8) - 8) / 8 = (2 * m - 8) / 8 + 2 := by omega
          rw [hexp, Nat.pow_add, show (2 ^ 2 : Nat) = 4 by decide, Nat.mul_comm _ 4]
          omega
        have hbase_8 : ∀ r0 : Nat, r0 < 8 → (420 + r0 + 1) ^ 10 ≤ 2 ^ ((2 * (420 + r0) - 8) / 8) := by
          intro r0 hr0
          have h1 : (420 + r0 + 1) ^ 10 ≤ (2 ^ 9) ^ 10 := Nat.pow_le_pow_left (by omega) 10
          have h2 : (2 ^ 9) ^ 10 = 2 ^ 90 := (Nat.pow_mul 2 9 10).symm
          have h3 : 90 ≤ (2 * (420 + r0) - 8) / 8 := by omega
          exact Nat.le_trans h1 (by rw [h2]; exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) h3)
        have hdm : k = 420 + 8 * ((k - 420) / 8) + (k - 420) % 8 := by omega
        have hgen : ∀ q r0 : Nat, r0 < 8 → (420 + 8 * q + r0 + 1) ^ 10 ≤ 2 ^ ((2 * (420 + 8 * q + r0) - 8) / 8) := by
          intro q
          induction q with
          | zero => intro r0 hr0; simp; exact hbase_8 r0 hr0
          | succ q ih =>
            intro r0 hr0
            have h1 := hstep8 (420 + 8 * q + r0) (by omega) (ih r0 hr0)
            have heq : 420 + 8 * (q + 1) + r0 = 420 + 8 * q + r0 + 8 := by omega
            rw [heq]; exact h1
        have hfinal := hgen ((k - 420) / 8) ((k - 420) % 8) (Nat.mod_lt _ (by decide))
        rwa [← hdm] at hfinal
      have hpoly_k := hpoly_step s hs420
      have hsplit_s : (s + 1) ^ (2 * s - 8) * 2 ^ ((2 * s - 8) / 8) ≥ ((s + 1) ^ 2) ^ (s + 1) := by
        have h1 : 2 * s - 8 + 10 = 2 * (s + 1) := by omega
        have h2 : ((s + 1) ^ 2) ^ (s + 1) = (s + 1) ^ (2 * (s + 1)) := (Nat.pow_mul _ _ _).symm
        rw [h2, ← h1, Nat.pow_add]
        exact Nat.mul_le_mul_left _ hpoly_k
      have hmul_c : 10 ^ (2 * s - 8) * ((s + 1) ^ 2) ^ (s + 1) ≤
          (10 ^ (2 * s - 8) * 2 ^ ((2 * s - 8) / 8)) * (s + 1) ^ (2 * s - 8) := by
        have ha : (10 ^ (2 * s - 8) * 2 ^ ((2 * s - 8) / 8)) * (s + 1) ^ (2 * s - 8) =
            10 ^ (2 * s - 8) * ((s + 1) ^ (2 * s - 8) * 2 ^ ((2 * s - 8) / 8)) := by ac_rfl
        rw [ha]
        exact Nat.mul_le_mul_left _ hsplit_s
      have hmul_d := Nat.mul_le_mul_right ((s + 1) ^ (2 * s - 8)) hbase_step
      exact Nat.le_trans hmul_c (Nat.le_trans hmul_d h11_pow)
    have hpow_le : ((s + 1) ^ 2) ^ (s + 1) ≤ ((D + 1) ^ 2) ^ (2 * s - 8) :=
      Nat.le_of_mul_le_mul_left hpow_base (Nat.pow_pos (by decide))
    exact Nat.le_trans hpow_le hpow_10Q
  have hr_eq : (s + 1) ^ (2 * (s + 1)) = ((s + 1) ^ 2) ^ (s + 1) := Nat.pow_mul _ 2 (s + 1)
  have hD_eq : ((D + 1) ^ 2) ^ (10 * Q) = (D + 1) ^ (20 * Q) := by
    rw [← Nat.pow_mul, show 2 * (10 * Q) = 20 * Q by omega]
  exact Nat.le_trans hr_pow (by rw [hr_eq, ← hD_eq]; exact hstep1)

/-- **Lemma B4 (`triangleFamily_card_ge`, Tier 1, `(e)`, `E-FAM-2`)**:
    1) `triDeltaWord N r Q a` is injective on `delta ∈ {0, ..., Dmax}^{2Q}`, yielding
       `(Dmax + 1) ^ (2 * Q)` distinct words in `InFamilyB N r (4 * Q) (2 * Q * a + Dmax + 1)`;
    2) Super-polynomial size threshold: for `r ≥ 360,000` (`c' = 1/12`, `Q = ⌊√r / 6⌋, Dmax = ⌊Q/4⌋`),
       `(Dmax + 1) ^ (24 * Q) ≥ r ^ (⌊√r⌋ + 1)` (and for `r ≥ 176,400`, `c' = 1/10`, `Q = ⌊√r / 5⌋, Dmax = ⌊Q/4⌋`,
       `(Dmax + 1) ^ (20 * Q) ≥ r ^ (⌊√r⌋ + 1)`). -/
theorem triangleFamily_card_ge (N r Q a Dmax : Nat)
    (hN : 1 ≤ N) (hQ : 1 ≤ Q) (hr : 1 ≤ r) (hrN : r < N) (ha : 1 ≤ a)
    (hfeas1 : (a + Dmax + 1) * N ≤ (N / (4 * Q)) * r)
    (hfeas2 : (a + Dmax + 1) * N ≤ (N / (4 * Q)) * (N - r)) :
    (∃ Ws : List (List Bool), Ws.Nodup ∧ Ws.length = (Dmax + 1) ^ (2 * Q) ∧
      ∀ w ∈ Ws, InFamilyB N r (4 * Q) (2 * Q * a + Dmax + 1) w ∧ w.length = N ∧ ones w = r) ∧
    (360000 ≤ r → r ^ (natSqrt r + 1) ≤ (natSqrt r / 6 / 4 + 1) ^ (24 * (natSqrt r / 6))) ∧
    (176400 ≤ r → r ^ (natSqrt r + 1) ≤ (natSqrt r / 5 / 4 + 1) ^ (20 * (natSqrt r / 5))) := by
  have hinj : ∀ d1 d2 : List Nat,
      (hl1 : d1.length = 2 * Q) → (∀ i (hi : i < 2 * Q), d1[i]'(by rw [hl1]; exact hi) ≤ Dmax) →
      (hl2 : d2.length = 2 * Q) → (∀ i (hi : i < 2 * Q), d2[i]'(by rw [hl2]; exact hi) ≤ Dmax) →
      triDeltaWord N r Q a d1 = triDeltaWord N r Q a d2 → d1 = d2 := by
    intro d1 d2 hl1 hb1 hl2 hb2 heq
    apply List.ext_getElem (hl1.trans hl2.symm)
    intro i hi1 hi2
    have hiQ : i < 2 * Q := by omega
    have hdel1 : ∀ k < 2 * Q, d1[k]?.getD 0 ≤ Dmax := by
      intro k hk
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact hb1 k hk
    have hdel2 : ∀ k < 2 * Q, d2[k]?.getD 0 ≤ Dmax := by
      intro k hk
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact hb2 k hk
    have htr1 := triRs_take_sum_s21f N r Q a Dmax d1 hN hQ (Nat.le_of_lt hrN) hdel1 hfeas1 hfeas2
    have htr2 := triRs_take_sum_s21f N r Q a Dmax d2 hN hQ (Nat.le_of_lt hrN) hdel2 hfeas1 hfeas2
    have hns_len : (triNs N Q).length = 4 * Q := triNs_length_s21f N Q
    have hrs1_len : (triRs N r Q a d1).length = 4 * Q := triRs_length_s21f N r Q a d1
    have hrs2_len : (triRs N r Q a d2).length = 4 * Q := triRs_length_s21f N r Q a d2
    have hdrop1 := drop_buildFamilyBWord_seg_s21f (2 * i) (triNs N Q) (triRs N r Q a d1)
      (by rw [hns_len]; omega) (hns_len.trans hrs1_len.symm)
    have hdrop2 := drop_buildFamilyBWord_seg_s21f (2 * i) (triNs N Q) (triRs N r Q a d2)
      (by rw [hns_len]; omega) (hns_len.trans hrs2_len.symm)
    let nj := (triNs N Q)[2 * i]'(by rw [hns_len]; exact Nat.lt_of_lt_of_le (by omega : 2 * i < 4 * Q) (Nat.le_refl _))
    let r1j := (triRs N r Q a d1)[2 * i]'(by rw [hrs1_len]; omega)
    let r2j := (triRs N r Q a d2)[2 * i]'(by rw [hrs2_len]; omega)
    have hd_eq : dStar nj r1j = dStar nj r2j := by
      have ht : ((triDeltaWord N r Q a d1).drop ((triNs N Q).take (2 * i)).sum).take nj =
          ((triDeltaWord N r Q a d2).drop ((triNs N Q).take (2 * i)).sum).take nj := by
        rw [heq]
      dsimp [triDeltaWord] at ht
      rw [hdrop1, hdrop2,
          List.take_append_of_le_length (by rw [dStar_length]; exact Nat.le_refl _),
          List.take_append_of_le_length (by rw [dStar_length]; exact Nat.le_refl _),
          List.take_of_length_le (by rw [dStar_length]; exact Nat.le_refl _),
          List.take_of_length_le (by rw [dStar_length]; exact Nat.le_refl _)] at ht
      exact ht
    have hones_eq : r1j = r2j := by
      have h1 := congrArg ones hd_eq
      rw [dStar_ones nj r1j (Nat.le_trans (htr1.1 (2 * i) (by omega)).1 (Nat.le_of_lt (htr1.1 (2 * i) (by omega)).2))
            (Nat.le_of_lt (htr1.1 (2 * i) (by omega)).2),
          dStar_ones nj r2j (Nat.le_trans (htr2.1 (2 * i) (by omega)).1 (Nat.le_of_lt (htr2.1 (2 * i) (by omega)).2))
            (Nat.le_of_lt (htr2.1 (2 * i) (by omega)).2)] at h1
      exact h1
    have hr0_1 : (r1j : Int) = (triR0 N r Q (2 * i) : Int) + (if i < Q then (a : Int) else -(a : Int)) + (d1[i]'hi1 : Int) := by
      dsimp [r1j, triRs]
      rw [List.getElem_map, List.getElem_range]
      have hdiv : (2 * i) / 2 = i := by omega
      have hmod : (2 * i) % 2 = 0 := by omega
      rw [hdiv, hmod, List.getElem?_eq_getElem hi1, Option.getD_some]
      simp only [↓reduceIte]
      have hge1 := (htr1.1 (2 * i) (by omega)).1
      dsimp [triRs] at hge1
      rw [List.getElem_map, List.getElem_range, hdiv, hmod, List.getElem?_eq_getElem hi1, Option.getD_some] at hge1
      simp only [↓reduceIte] at hge1
      omega
    have hr0_2 : (r2j : Int) = (triR0 N r Q (2 * i) : Int) + (if i < Q then (a : Int) else -(a : Int)) + (d2[i]'hi2 : Int) := by
      dsimp [r2j, triRs]
      rw [List.getElem_map, List.getElem_range]
      have hdiv : (2 * i) / 2 = i := by omega
      have hmod : (2 * i) % 2 = 0 := by omega
      rw [hdiv, hmod, List.getElem?_eq_getElem hi2, Option.getD_some]
      simp only [↓reduceIte]
      have hge1 := (htr2.1 (2 * i) (by omega)).1
      dsimp [triRs] at hge1
      rw [List.getElem_map, List.getElem_range, hdiv, hmod, List.getElem?_eq_getElem hi2, Option.getD_some] at hge1
      simp only [↓reduceIte] at hge1
      omega
    omega
  let ds := allBoundedLists_s21f (Dmax + 1) (2 * Q)
  let Ws := ds.map (triDeltaWord N r Q a)
  have hnodup_Ws : Ws.Nodup := by
    have hnd_ds := allBoundedLists_nodup_s21f (Dmax + 1) (2 * Q)
    have hmem_fn : ∀ d1 ∈ ds, ∀ d2 ∈ ds, triDeltaWord N r Q a d1 = triDeltaWord N r Q a d2 → d1 = d2 := by
      intro d1 hd1 d2 hd2 heq
      obtain ⟨hl1, hb1⟩ := (allBoundedLists_mem_iff_s21f (Dmax + 1) (2 * Q) d1).mp hd1
      obtain ⟨hl2, hb2⟩ := (allBoundedLists_mem_iff_s21f (Dmax + 1) (2 * Q) d2).mp hd2
      exact hinj d1 d2 hl1 (fun i hi => Nat.lt_succ_iff.mp (hb1 i hi)) hl2 (fun i hi => Nat.lt_succ_iff.mp (hb2 i hi)) heq
    have hnd_gen : ∀ l : List (List Nat), l.Nodup →
        (∀ d1 ∈ l, ∀ d2 ∈ l, triDeltaWord N r Q a d1 = triDeltaWord N r Q a d2 → d1 = d2) →
        (l.map (triDeltaWord N r Q a)).Nodup := by
      intro l hnd hl_fn
      induction l with
      | nil => simp [List.Nodup]
      | cons d ds' ih =>
        simp only [List.map_cons]
        have hnd' := List.nodup_cons.mp hnd
        refine List.nodup_cons.mpr ⟨?_, ih hnd'.2 (fun x hx y hy => hl_fn x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
        intro hmem
        rcases List.mem_map.mp hmem with ⟨d', hd', heq⟩
        have hd_eq := hl_fn d' (List.mem_cons_of_mem _ hd') d (List.mem_cons_self _ _) heq
        rw [hd_eq] at hd'
        exact hnd'.1 hd'
    exact hnd_gen ds hnd_ds hmem_fn
  have hlen_Ws : Ws.length = (Dmax + 1) ^ (2 * Q) := by
    dsimp [Ws, ds]; rw [List.length_map, allBoundedLists_length_s21f]
  have hmem_Ws : ∀ w ∈ Ws, InFamilyB N r (4 * Q) (2 * Q * a + Dmax + 1) w ∧ w.length = N ∧ ones w = r := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨d, hd, rfl⟩
    obtain ⟨hdl, hdb⟩ := (allBoundedLists_mem_iff_s21f (Dmax + 1) (2 * Q) d).mp hd
    have hdel : ∀ i < 2 * Q, d[i]?.getD 0 ≤ Dmax := by
      intro i hi
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact Nat.lt_succ_iff.mp (hdb i hi)
    have htri := (triangleFamily_deltaCyc_ge N r Q a Dmax d hN hQ hr hrN ha hdel hfeas1 hfeas2).1
    rcases htri with ⟨P, hW_eq, hdisc⟩
    have hlo := buildFamilyBWord_length_ones P
    rw [← hW_eq] at hlo
    exact ⟨⟨P, hW_eq, hdisc⟩, hlo⟩
  exact ⟨⟨Ws, hnodup_Ws, hlen_Ws, hmem_Ws⟩, card_c12_ineq_s21f r, card_c10_ineq_s21f r⟩

/-! ## Section 4: Family B Exclusions & `N ≥ 200` Anchors (`S21-FamilyB-Exclusions`, `(b)`) -/

/-- **Tier-1 Family B Exclusion (`theorem_familyB_cde_unconditional_below`, Tier 1, `(b)`, `缩小 R`)**:
    Every structured Family B word `W ∈ F_B(M, Phi; DeltaB)` satisfies `p_W(L) ≤ 2*M*L ≤ M*(2L+2)`
    and `Δ^-(W) ≤ DeltaB + 1`, and is therefore excluded unconditionally from being a primitive
    cycle's parity word whenever `2*M*L < N` (in particular whenever `M*(2L+2) < N`) and the
    corresponding Tier-1 CDE threshold holds. -/
theorem theorem_familyB_cde_unconditional_below (N r M DeltaB L : Nat) (x0 : Nat)
    (hN : 2 ≤ N) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hprim : ∀ i j, i < j → j < N → iterT i x0 ≠ iterT j x0)
    (hFamB : InFamilyB N r M DeltaB (parityWord N x0)) :
    ((2 * 3 ^ r ≤ 2 ^ N ∨ r < 623217985) →
      2 * M * L < N → 4723957906 * r * 3 ^ (DeltaB + 1) < 2 ^ L → False) ∧
    (r < 623217985 →
      2 * M * L < N → (F_tier1_pw r + 1) * r * 3 ^ (DeltaB + 1) < 2 ^ (L + 1) → False) ∧
    (2 * 3 ^ r ≤ 2 ^ N →
      2 * M * L < N → r * 3 ^ (DeltaB + 1) < 2 ^ L → False) := by
  have hlt_le : 1 ≤ L → 2 * M * L < N → cycComplexity (parityWord N x0) L < N := by
    intro hL1 hML
    have hc := (familyB_cycComplexity_le N r M DeltaB L (parityWord N x0) hFamB).1 hL1
    exact Nat.lt_of_le_of_lt hc hML
  have hdm : deficitMinus (parityWord N x0) ≤ DeltaB + 1 :=
    (familyB_deficitMinus_le N r M DeltaB (parityWord N x0) hFamB).1
  have h3dm : 3 ^ (deficitMinus (parityWord N x0)) ≤ 3 ^ (DeltaB + 1) :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 3) hdm
  refine ⟨?_, ?_, ?_⟩
  · intro hbelow hML hL
    have hL1 : 1 ≤ L := by
      by_cases hL0 : L = 0
      · subst hL0
        have h1 : 1 ≤ 4723957906 * r * 3 ^ (DeltaB + 1) :=
          Nat.mul_pos (Nat.mul_pos (by decide) hr) (Nat.pow_pos (by decide))
        simp only [Nat.pow_zero] at hL; omega
      · omega
    have hL' : 4723957906 * r * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ L := by
      have hm := Nat.mul_le_mul_left (4723957906 * r) h3dm
      exact Nat.lt_of_le_of_lt hm hL
    have heq := theorem_CDE_unconditional_below N r x0 L hN hr hrN hcyc hodd hprim hbelow hL'
    have hlt := hlt_le hL1 hML
    omega
  · intro hrl hML hL
    have hL1 : 1 ≤ L := by
      by_cases hL0 : L = 0
      · subst hL0
        have hF1 : 1 ≤ F_tier1_pw r := by
          unfold F_tier1_pw
          repeat (first | split | omega)
        have h2 : 2 ≤ (F_tier1_pw r + 1) * r * 3 ^ (DeltaB + 1) := by
          have hm1 : 2 ≤ (F_tier1_pw r + 1) * r :=
            calc 2 ≤ F_tier1_pw r + 1 := by omega
              _ = (F_tier1_pw r + 1) * 1 := (Nat.mul_one _).symm
              _ ≤ (F_tier1_pw r + 1) * r := Nat.mul_le_mul_left _ hr
          calc 2 ≤ (F_tier1_pw r + 1) * r := hm1
            _ = (F_tier1_pw r + 1) * r * 1 := (Nat.mul_one _).symm
            _ ≤ (F_tier1_pw r + 1) * r * 3 ^ (DeltaB + 1) :=
              Nat.mul_le_mul_left _ (Nat.pow_pos (by decide))
        simp only [Nat.zero_add, Nat.pow_one] at hL; omega
      · omega
    have hL' : (F_tier1_pw r + 1) * r * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ (L + 1) := by
      have hm := Nat.mul_le_mul_left ((F_tier1_pw r + 1) * r) h3dm
      exact Nat.lt_of_le_of_lt hm hL
    have heq := theorem_CDE_unconditional_below_pw N r x0 L hN hr hrN hcyc hodd hprim hrl hL'
    have hlt := hlt_le hL1 hML
    omega
  · intro h23 hML hL
    have hL1 : 1 ≤ L := by
      by_cases hL0 : L = 0
      · subst hL0
        have h1 : 1 ≤ r * 3 ^ (DeltaB + 1) := Nat.mul_pos hr (Nat.pow_pos (by decide))
        simp only [Nat.pow_zero] at hL; omega
      · omega
    have hL' : r * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ L := by
      have hm := Nat.mul_le_mul_left r h3dm
      exact Nat.lt_of_le_of_lt hm hL
    have heq := theorem_CDE_largeN N r x0 L hN hr hrN hcyc hodd hprim h23 hL'
    have hlt := hlt_le hL1 hML
    omega

/-- **Tier-2 Family B Exclusion (`theorem_familyB_cde_exclusion`, Tier 2 under `Log23IrrationalityMeasure 14 458`, `(b)`, `缩小 R`)**:
    Strictly for structured Family B words `W ∈ F_B(M, Phi; DeltaB)`: whenever `2*M*L < N`
    (in particular `M*(2L+2) < N`) and `458 * r * N^14 * 3^(DeltaB + 1) < 2^L`, no primitive
    cycle `(N, r, x0)` can have `parityWord N x0 ∈ F_B(M, Phi; DeltaB)`. -/
theorem theorem_familyB_cde_exclusion (hlog : Log23IrrationalityMeasure 14 458)
    (N r M DeltaB L : Nat) (x0 : Nat)
    (hN : 2 ≤ N) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hprim : ∀ i j, i < j → j < N → iterT i x0 ≠ iterT j x0)
    (hFamB : InFamilyB N r M DeltaB (parityWord N x0))
    (hML : 2 * M * L < N)
    (hL : 458 * r * N ^ 14 * 3 ^ (DeltaB + 1) < 2 ^ L) : False := by
  have hL1 : 1 ≤ L := by
    by_cases hL0 : L = 0
    · subst hL0
      have h1 : 1 ≤ 458 * r * N ^ 14 * 3 ^ (DeltaB + 1) :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hr) (Nat.pow_pos (by omega)))
          (Nat.pow_pos (by decide))
      simp only [Nat.pow_zero] at hL; omega
    · omega
  have hlt : cycComplexity (parityWord N x0) L < N :=
    Nat.lt_of_le_of_lt ((familyB_cycComplexity_le N r M DeltaB L (parityWord N x0) hFamB).1 hL1) hML
  have hdm : deficitMinus (parityWord N x0) ≤ DeltaB + 1 :=
    (familyB_deficitMinus_le N r M DeltaB (parityWord N x0) hFamB).1
  have h3dm : 3 ^ (deficitMinus (parityWord N x0)) ≤ 3 ^ (DeltaB + 1) :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 3) hdm
  have hL' : 458 * r * N ^ 14 * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ L :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (458 * r * N ^ 14) h3dm) hL
  have heq := theorem_CDE_exclusion hlog N r x0 L hN hr hrN hcyc hodd hprim hL'
  omega

private theorem tri_canon_feas_s21f (N r : Nat) (hr : 6168 ≤ r) (h3lt2 : 3 ^ r < 2 ^ N) :
    let Q := natSqrt r / 6
    let Dmax := Q / 4
    1 ≤ N ∧ 10 ≤ Q ∧ 8 ≤ N / (4 * Q) ∧ 4 * Dmax ≤ Q ∧
      (1 + Dmax + 1) * N ≤ (N / (4 * Q)) * r ∧
      (1 + Dmax + 1) * N ≤ (N / (4 * Q)) * (N - r) := by
  intro Q Dmax
  have hs78 : 78 ≤ natSqrt r := le_natSqrt_iff_s21f.mpr (by omega)
  have hQ13 : 13 ≤ Q := by dsimp [Q]; omega
  have h4D : 4 * Dmax ≤ Q := by dsimp [Dmax]; omega
  have hgr := growth_lower_1054_665_s21f N r (by omega) h3lt2
  have hN1 : 1 ≤ N := by omega
  have hs_le : 6 * Q ≤ natSqrt r := by dsimp [Q]; omega
  have h36Q2 : 36 * Q ^ 2 ≤ r := by
    have h1 : (6 * Q) ^ 2 ≤ (natSqrt r) ^ 2 := by rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hs_le hs_le
    have h2 : (6 * Q) ^ 2 = 36 * Q ^ 2 := by
      calc (6 * Q) ^ 2 = (6 * Q) * (6 * Q) := Nat.pow_two _
        _ = 36 * (Q * Q) := by ac_rfl
        _ = 36 * Q ^ 2 := by rw [← Nat.pow_two Q]
    have h3 := (natSqrt_spec r).1
    omega
  have hQr_lt : 4 * Q * (1 + Dmax + 1 + 1) ≤ r := by
    have h1 : 1 + Dmax + 1 + 1 ≤ Q / 4 + 3 := by dsimp [Dmax]; omega
    have h2 : 4 * Q * (Q / 4 + 3) ≤ Q * Q + 12 * Q := by
      have h4D4 : 4 * (Q / 4) ≤ Q := by omega
      have h4a : 4 * Q * (Q / 4) ≤ Q * Q := by
        calc 4 * Q * (Q / 4) = Q * (4 * (Q / 4)) := by ac_rfl
          _ ≤ Q * Q := Nat.mul_le_mul_left Q h4D4
      have h4b : 4 * Q * 3 = 12 * Q := by ac_rfl
      rw [Nat.mul_add]
      omega
    have h3 : Q * Q + 12 * Q ≤ 36 * Q ^ 2 := by
      rw [Nat.pow_two]
      have h12q : 12 * Q ≤ 12 * (Q * Q) :=
        Nat.mul_le_mul_left 12 (Nat.le_mul_of_pos_right Q (by omega : 0 < Q))
      omega
    exact Nat.le_trans (Nat.mul_le_mul_left (4 * Q) h1) (Nat.le_trans h2 (Nat.le_trans h3 h36Q2))
  have h13Q2 : 4 * Q * (1 + Dmax + 1 + 1) ≤ 13 * (Q * Q) := by
    have h1 : 1 + Dmax + 1 + 1 ≤ Q / 4 + 3 := by dsimp [Dmax]; omega
    have h2 : 4 * Q * (Q / 4 + 3) ≤ Q * Q + 12 * Q := by
      have h4D4 : 4 * (Q / 4) ≤ Q := by omega
      have h4a : 4 * Q * (Q / 4) ≤ Q * Q := by
        calc 4 * Q * (Q / 4) = Q * (4 * (Q / 4)) := by ac_rfl
          _ ≤ Q * Q := Nat.mul_le_mul_left Q h4D4
      have h4b : 4 * Q * 3 = 12 * Q := by ac_rfl
      rw [Nat.mul_add]
      omega
    have h12q : 12 * Q ≤ 12 * (Q * Q) :=
      Nat.mul_le_mul_left 12 (Nat.le_mul_of_pos_right Q (by omega : 0 < Q))
    exact Nat.le_trans (Nat.mul_le_mul_left (4 * Q) h1) (by omega)
  have h36_13r : 36 * (4 * Q * (1 + Dmax + 1 + 1)) ≤ 13 * r := by
    calc 36 * (4 * Q * (1 + Dmax + 1 + 1))
        ≤ 36 * (13 * (Q * Q)) := Nat.mul_le_mul_left 36 h13Q2
      _ = 13 * (36 * Q ^ 2) := by rw [← Nat.pow_two Q]; ac_rfl
      _ ≤ 13 * r := Nat.mul_le_mul_left 13 h36Q2
  have hrN : r < N := by omega
  have hN_eq : N = r + (N - r) := by omega
  have hQN_lt : 4 * Q * (1 + Dmax + 1 + 1) ≤ N - r := by omega
  have hn0_ge : 8 ≤ N / (4 * Q) := by
    have h32 : 8 * (4 * Q) = 32 * Q := by ac_rfl
    have h1 : 32 * Q ≤ 36 * Q ^ 2 := by
      rw [Nat.pow_two]
      have h13q : 13 * Q ≤ Q * Q := Nat.mul_le_mul_right Q hQ13
      omega
    have h2 : 8 * (4 * Q) ≤ N := by omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr h2
  have hdm := Nat.div_add_mod N (4 * Q)
  have hmod := Nat.mod_lt N (by omega : 0 < 4 * Q)
  have hN_le : N ≤ 4 * Q * (N / (4 * Q) + 1) := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  have hfeas1 : (1 + Dmax + 1) * N ≤ (N / (4 * Q)) * r := by
    have h_step : (1 + Dmax + 1) * (4 * Q * (N / (4 * Q) + 1)) ≤ (N / (4 * Q)) * r := by
      have h_mul : (1 + Dmax + 1) * (N / (4 * Q) + 1) ≤ (1 + Dmax + 1 + 1) * (N / (4 * Q)) := by
        have h1 : (1 + Dmax + 1) * (N / (4 * Q) + 1) = (1 + Dmax + 1) * (N / (4 * Q)) + (1 + Dmax + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
        have h2 : (1 + Dmax + 1 + 1) * (N / (4 * Q)) = (1 + Dmax + 1) * (N / (4 * Q)) + (N / (4 * Q)) := by
          rw [Nat.add_mul, Nat.one_mul]
        have hD_le_n0 : 1 + Dmax + 1 ≤ N / (4 * Q) := by
          have : 4 * Q * (1 + Dmax + 1) ≤ N := by
            have := Nat.mul_le_mul_left (4 * Q) (by omega : 1 + Dmax + 1 ≤ 1 + Dmax + 1 + 1)
            omega
          exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact this)
        omega
      calc (1 + Dmax + 1) * (4 * Q * (N / (4 * Q) + 1))
          = 4 * Q * ((1 + Dmax + 1) * (N / (4 * Q) + 1)) := by ac_rfl
        _ ≤ 4 * Q * ((1 + Dmax + 1 + 1) * (N / (4 * Q))) := Nat.mul_le_mul_left _ h_mul
        _ = (4 * Q * (1 + Dmax + 1 + 1)) * (N / (4 * Q)) := by ac_rfl
        _ ≤ r * (N / (4 * Q)) := Nat.mul_le_mul_right _ hQr_lt
        _ = (N / (4 * Q)) * r := Nat.mul_comm _ _
    exact Nat.le_trans (Nat.mul_le_mul_left _ hN_le) h_step
  have hfeas2 : (1 + Dmax + 1) * N ≤ (N / (4 * Q)) * (N - r) := by
    have h_step : (1 + Dmax + 1) * (4 * Q * (N / (4 * Q) + 1)) ≤ (N / (4 * Q)) * (N - r) := by
      have h_mul : (1 + Dmax + 1) * (N / (4 * Q) + 1) ≤ (1 + Dmax + 1 + 1) * (N / (4 * Q)) := by
        have h1 : (1 + Dmax + 1) * (N / (4 * Q) + 1) = (1 + Dmax + 1) * (N / (4 * Q)) + (1 + Dmax + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
        have h2 : (1 + Dmax + 1 + 1) * (N / (4 * Q)) = (1 + Dmax + 1) * (N / (4 * Q)) + (N / (4 * Q)) := by
          rw [Nat.add_mul, Nat.one_mul]
        have hD_le_n0 : 1 + Dmax + 1 ≤ N / (4 * Q) := by
          have : 4 * Q * (1 + Dmax + 1) ≤ N := by
            have := Nat.mul_le_mul_left (4 * Q) (by omega : 1 + Dmax + 1 ≤ 1 + Dmax + 1 + 1)
            omega
          exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact this)
        omega
      calc (1 + Dmax + 1) * (4 * Q * (N / (4 * Q) + 1))
          = 4 * Q * ((1 + Dmax + 1) * (N / (4 * Q) + 1)) := by ac_rfl
        _ ≤ 4 * Q * ((1 + Dmax + 1 + 1) * (N / (4 * Q))) := Nat.mul_le_mul_left _ h_mul
        _ = (4 * Q * (1 + Dmax + 1 + 1)) * (N / (4 * Q)) := by ac_rfl
        _ ≤ (N - r) * (N / (4 * Q)) := Nat.mul_le_mul_right _ hQN_lt
        _ = (N / (4 * Q)) * (N - r) := Nat.mul_comm _ _
    exact Nat.le_trans (Nat.mul_le_mul_left _ hN_le) h_step
  exact ⟨hN1, by omega, hn0_ge, h4D, hfeas1, hfeas2⟩

private theorem pow14_21_le_2_20_s21f : 21 ^ 14 ≤ 2 * 20 ^ 14 := by decide

private theorem tri_tier1_L_bound_s21f (N r : Nat) (hr : 6168 ≤ r) (h3lt2 : 3 ^ r < 2 ^ N) :
    let Q := natSqrt r / 6
    let L := (N - 1) / (8 * Q)
    4723957906 * r * 3 ^ (2 * Q + Q / 4 + 2) < 2 ^ L := by
  intro Q L
  have hs78 : 78 ≤ natSqrt r := le_natSqrt_iff_s21f.mpr (by omega)
  have hQ13 : 13 ≤ Q := by dsimp [Q]; omega
  have hgr := growth_lower_1054_665_s21f N r (by omega) h3lt2
  have hr_lt : r < 36 * (Q + 1) ^ 2 := by
    have hs_lt : natSqrt r < 6 * (Q + 1) := by dsimp [Q]; omega
    have h1 := (natSqrt_spec r).2
    have h2 : (natSqrt r + 1) ^ 2 ≤ (6 * (Q + 1)) ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hs_lt hs_lt
    have h3 : (6 * (Q + 1)) ^ 2 = 36 * (Q + 1) ^ 2 := by
      calc (6 * (Q + 1)) ^ 2 = (6 * (Q + 1)) * (6 * (Q + 1)) := Nat.pow_two _
        _ = (6 * 6) * ((Q + 1) * (Q + 1)) := by ac_rfl
        _ = 36 * (Q + 1) ^ 2 := by rw [show (6 * 6 : Nat) = 36 from rfl, ← Nat.pow_two (Q + 1)]
    omega
  have h36Q2 : 36 * Q ^ 2 ≤ r := by
    have h1 : (6 * Q) ^ 2 ≤ (natSqrt r) ^ 2 := by
      have : 6 * Q ≤ natSqrt r := by dsimp [Q]; omega
      rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul this this
    have h2 : (6 * Q) ^ 2 = 36 * Q ^ 2 := by
      calc (6 * Q) ^ 2 = (6 * Q) * (6 * Q) := Nat.pow_two _
        _ = 36 * (Q * Q) := by ac_rfl
        _ = 36 * Q ^ 2 := by rw [← Nat.pow_two Q]
    have h3 := (natSqrt_spec r).1
    omega
  by_cases hQ_eq13 : Q = 13
  · rw [hQ_eq13]
    have hdm : 2 * 13 + 13 / 4 + 2 = 31 := by decide
    rw [hdm]
    by_cases hr_sm : r < 6780
    · have hN9777 : 9777 ≤ N := by omega
      have hL94 : 94 ≤ L := by
        dsimp [L]; rw [hQ_eq13]
        exact (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
      have hbase : 4723957906 * 6780 * 3 ^ 31 < 2 ^ 94 := by
        rw [← fastPow_eq_s21f 3 31 (by decide), ← fastPow_eq_s21f 2 94 (by decide)]
        decide
      have hl : 4723957906 * r * 3 ^ 31 ≤ 4723957906 * 6780 * 3 ^ 31 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      exact Nat.lt_of_le_of_lt hl (Nat.lt_of_lt_of_le hbase (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hL94))
    · have hN10746 : 10746 ≤ N := by omega
      have hL103 : 103 ≤ L := by
        dsimp [L]; rw [hQ_eq13]
        exact (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
      have hr7056 : r < 7056 := by rw [hQ_eq13] at hr_lt; omega
      have hbase : 4723957906 * 7056 * 3 ^ 31 < 2 ^ 103 := by
        rw [← fastPow_eq_s21f 3 31 (by decide), ← fastPow_eq_s21f 2 103 (by decide)]
        decide
      have hl : 4723957906 * r * 3 ^ 31 ≤ 4723957906 * 7056 * 3 ^ 31 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      exact Nat.lt_of_le_of_lt hl (Nat.lt_of_lt_of_le hbase (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hL103))
  · have hQ14 : 14 ≤ Q := by omega
    have hL_ge : 7 * Q + 1 ≤ L := by
      have hN_ge : 8 * Q * (7 * Q + 1) + 1 ≤ N := by
        have hmul : 8 * Q * (7 * Q + 1) = 56 * (Q * Q) + 8 * Q := by
          calc 8 * Q * (7 * Q + 1) = 8 * Q * (7 * Q) + 8 * Q * 1 := Nat.mul_add _ _ _
            _ = 56 * (Q * Q) + 8 * Q := by rw [Nat.mul_one]; ac_rfl
        have h1 : 665 * (8 * Q * (7 * Q + 1) + 1) ≤ 1054 * (36 * Q ^ 2) := by
          rw [hmul, Nat.pow_two Q]
          have hq : 14 * Q ≤ Q * Q := Nat.mul_le_mul_right Q hQ14
          have hq2 : 14 * 14 ≤ Q * Q := Nat.mul_le_mul hQ14 hQ14
          omega
        omega
      dsimp [L]
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; omega)
    have hq_step : ∀ q : Nat, 14 ≤ q →
        4723957906 * (36 * (q + 1) ^ 2) * 3 ^ (2 * q + q / 4 + 2) < 2 ^ (7 * q + 1) := by
      have hgen : ∀ d : Nat,
          4723957906 * (36 * ((14 + d) + 1) ^ 2) * 3 ^ (2 * (14 + d) + (14 + d) / 4 + 2) <
            2 ^ (7 * (14 + d) + 1) := by
        intro d
        induction d with
        | zero =>
          rw [← fastPow_eq_s21f 3 33 (by decide), ← fastPow_eq_s21f 2 99 (by decide)]
          decide
        | succ d ih =>
          let m := 14 + d
          have h_eq : 14 + (d + 1) = m + 1 := by dsimp [m]; omega
          rw [h_eq]
          have hm14 : 14 ≤ m := by dsimp [m]; omega
          have hsq : (m + 1 + 1) ^ 2 ≤ 2 * (m + 1) ^ 2 := by
            rw [Nat.pow_two, Nat.pow_two]
            have hmm : 14 * m ≤ m * m := Nat.mul_le_mul_right m hm14
            have ha : m + 1 + 1 = m + 2 := by omega
            rw [ha]
            have h1 : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by
              rw [Nat.mul_add, Nat.add_mul]; omega
            have h2 : 2 * ((m + 1) * (m + 1)) = 2 * (m * m) + 4 * m + 2 := by
              rw [Nat.mul_add, Nat.add_mul]; omega
            omega
          have h3_exp : 2 * (m + 1) + (m + 1) / 4 + 2 ≤ (2 * m + m / 4 + 2) + 3 := by omega
          have h3_pow : 3 ^ (2 * (m + 1) + (m + 1) / 4 + 2) ≤ 27 * 3 ^ (2 * m + m / 4 + 2) := by
            calc 3 ^ (2 * (m + 1) + (m + 1) / 4 + 2)
                ≤ 3 ^ ((2 * m + m / 4 + 2) + 3) := Nat.pow_le_pow_right (by decide : 1 ≤ 3) h3_exp
              _ = 3 ^ (2 * m + m / 4 + 2) * 3 ^ 3 := Nat.pow_add 3 _ 3
              _ = 27 * 3 ^ (2 * m + m / 4 + 2) := by
                rw [show (3 ^ 3 : Nat) = 27 from rfl, Nat.mul_comm]
          have h2_exp : 7 * (m + 1) + 1 = (7 * m + 1) + 7 := by omega
          have h54_128 :
              4723957906 * (36 * (m + 1 + 1) ^ 2) * 3 ^ (2 * (m + 1) + (m + 1) / 4 + 2) ≤
                54 * (4723957906 * (36 * (m + 1) ^ 2) * 3 ^ (2 * m + m / 4 + 2)) := by
            have h_m : 36 * (m + 1 + 1) ^ 2 ≤ 2 * (36 * (m + 1) ^ 2) := by
              have : (m + 1 + 1) ^ 2 ≤ 2 * (m + 1) ^ 2 := hsq
              omega
            calc 4723957906 * (36 * (m + 1 + 1) ^ 2) * 3 ^ (2 * (m + 1) + (m + 1) / 4 + 2)
                ≤ 4723957906 * (2 * (36 * (m + 1) ^ 2)) * (27 * 3 ^ (2 * m + m / 4 + 2)) :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left _ h_m) h3_pow
              _ = 54 * (4723957906 * (36 * (m + 1) ^ 2) * 3 ^ (2 * m + m / 4 + 2)) := by
                rw [show (54 : Nat) = 2 * 27 from rfl]; ac_rfl
          have ih_m : 4723957906 * (36 * (m + 1) ^ 2) * 3 ^ (2 * m + m / 4 + 2) < 2 ^ (7 * m + 1) := ih
          have ih_mul := Nat.mul_lt_mul_of_pos_left ih_m (by decide : 0 < 54)
          have h_128 : 54 * 2 ^ (7 * m + 1) ≤ 128 * 2 ^ (7 * m + 1) := Nat.mul_le_mul_right _ (by decide)
          have h_rhs : 128 * 2 ^ (7 * m + 1) = 2 ^ (7 * (m + 1) + 1) := by
            rw [h2_exp, Nat.pow_add 2 (7 * m + 1) 7, show (2 ^ 7 : Nat) = 128 from rfl, Nat.mul_comm]
          calc 4723957906 * (36 * (m + 1 + 1) ^ 2) * 3 ^ (2 * (m + 1) + (m + 1) / 4 + 2)
              ≤ 54 * (4723957906 * (36 * (m + 1) ^ 2) * 3 ^ (2 * m + m / 4 + 2)) := h54_128
            _ < 54 * 2 ^ (7 * m + 1) := ih_mul
            _ ≤ 128 * 2 ^ (7 * m + 1) := h_128
            _ = 2 ^ (7 * (m + 1) + 1) := h_rhs
      intro q hq
      have h := hgen (q - 14)
      rwa [show 14 + (q - 14) = q from by omega] at h
    have h1 := Nat.mul_le_mul_right (3 ^ (2 * Q + Q / 4 + 2)) (Nat.mul_le_mul_left 4723957906 (Nat.le_of_lt hr_lt))
    have h2 := hq_step Q hQ14
    have h3 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hL_ge
    exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le h2 h3)

private theorem tri_tier2_L_step_s21f (Q L0 rmax dm : Nat) (hL20 : 20 ≤ L0)
    (hbase : 458 * rmax * (8 * Q * (L0 + 1)) ^ 14 * 3 ^ dm < 2 ^ L0) :
    ∀ L : Nat, L0 ≤ L → 458 * rmax * (8 * Q * (L + 1)) ^ 14 * 3 ^ dm < 2 ^ L := by
  have hgen : ∀ d : Nat, 458 * rmax * (8 * Q * (L0 + d + 1)) ^ 14 * 3 ^ dm < 2 ^ (L0 + d) := by
    intro d
    induction d with
    | zero => simpa using hbase
    | succ d ih =>
      let m := L0 + d
      have h_eq : L0 + (d + 1) = m + 1 := by dsimp [m]; omega
      rw [h_eq]
      have h20 : 20 ≤ m := by dsimp [m]; omega
      have hstep14 : (m + 1 + 1) ^ 14 ≤ 2 * (m + 1) ^ 14 := by
        have hlin : 20 * (m + 1 + 1) ≤ 21 * (m + 1) := by omega
        have hp14 : 20 ^ 14 * (m + 1 + 1) ^ 14 ≤ 21 ^ 14 * (m + 1) ^ 14 := by
          have := Nat.pow_le_pow_left hlin 14
          rwa [Nat.mul_pow, Nat.mul_pow] at this
        have hp2 : 20 ^ 14 * (m + 1 + 1) ^ 14 ≤ 20 ^ 14 * (2 * (m + 1) ^ 14) := by
          calc 20 ^ 14 * (m + 1 + 1) ^ 14
              ≤ 21 ^ 14 * (m + 1) ^ 14 := hp14
            _ ≤ (2 * 20 ^ 14) * (m + 1) ^ 14 := Nat.mul_le_mul_right _ pow14_21_le_2_20_s21f
            _ = 20 ^ 14 * (2 * (m + 1) ^ 14) := by ac_rfl
        exact Nat.le_of_mul_le_mul_left hp2 (by decide)
      have hmul : 458 * rmax * (8 * Q * (m + 1 + 1)) ^ 14 * 3 ^ dm ≤
          2 * (458 * rmax * (8 * Q * (m + 1)) ^ 14 * 3 ^ dm) := by
        have hpow : (8 * Q * (m + 1 + 1)) ^ 14 ≤ 2 * (8 * Q * (m + 1)) ^ 14 := by
          rw [Nat.mul_pow (8 * Q) (m + 1 + 1) 14, Nat.mul_pow (8 * Q) (m + 1) 14]
          calc (8 * Q) ^ 14 * (m + 1 + 1) ^ 14
              ≤ (8 * Q) ^ 14 * (2 * (m + 1) ^ 14) := Nat.mul_le_mul_left _ hstep14
            _ = 2 * ((8 * Q) ^ 14 * (m + 1) ^ 14) := by ac_rfl
        calc 458 * rmax * (8 * Q * (m + 1 + 1)) ^ 14 * 3 ^ dm
            ≤ 458 * rmax * (2 * (8 * Q * (m + 1)) ^ 14) * 3 ^ dm :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
          _ = 2 * (458 * rmax * (8 * Q * (m + 1)) ^ 14 * 3 ^ dm) := by ac_rfl
      have ih_m : 458 * rmax * (8 * Q * (m + 1)) ^ 14 * 3 ^ dm < 2 ^ m := ih
      have ih2 := Nat.mul_lt_mul_of_pos_left ih_m (by decide : 0 < 2)
      rw [Nat.pow_succ 2 m, Nat.mul_comm _ 2]
      exact Nat.lt_of_le_of_lt hmul ih2
  intro L hL
  have h := hgen (L - L0)
  rwa [show L0 + (L - L0) = L from by omega] at h

private theorem tri_tier2_smallQ_base_s21f (Q0 L0 dm0 a b c : Nat)
    (hsum : L0 = a + b + c) (ha : a < 1048576) (hb : b < 1048576) (hc : c < 1048576) (hdm : dm0 < 1048576)
    (hfast : 458 * (36 * (Q0 + 1) ^ 2) * fastPow (8 * Q0 * (L0 + 1)) 14 * fastPow 3 dm0 <
      fastPow 2 a * fastPow 2 b * fastPow 2 c) :
    458 * (36 * (Q0 + 1) ^ 2) * (8 * Q0 * (L0 + 1)) ^ 14 * 3 ^ dm0 < 2 ^ L0 := by
  rw [← fastPow_eq_s21f (8 * Q0 * (L0 + 1)) 14 (by decide), ← fastPow_eq_s21f 3 dm0 hdm]
  rw [pow_add3_eq_s21f 2 a b c L0 hsum, ← fastPow_eq_s21f 2 a ha, ← fastPow_eq_s21f 2 b hb,
    ← fastPow_eq_s21f 2 c hc]
  exact hfast

private theorem mul_pow_le_cancel_s21f (a b X Y k : Nat) (ha : 0 < a)
    (h1 : a * X ≤ b * Y) (h2 : b ^ k ≤ 2 * a ^ k) :
    X ^ k ≤ 2 * Y ^ k := by
  have hp : (a * X) ^ k ≤ (b * Y) ^ k := Nat.pow_le_pow_left h1 k
  rw [Nat.mul_pow, Nat.mul_pow] at hp
  have hchain : a ^ k * X ^ k ≤ a ^ k * (2 * Y ^ k) := by
    calc a ^ k * X ^ k ≤ b ^ k * Y ^ k := hp
      _ ≤ (2 * a ^ k) * Y ^ k := Nat.mul_le_mul_right (Y ^ k) h2
      _ = a ^ k * (2 * Y ^ k) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left hchain (Nat.pow_pos ha)

private theorem tri_tier2_Q88_base0_s21f :
    458 * (36 * (88 + 1) ^ 2) * (8 * 88 * (7 * 88 + 1)) ^ 14 * 3 ^ (2 * 88 + 88 / 4 + 2) <
      2 ^ 200 * 2 ^ 200 * 2 ^ 216 := by
  rw [show 2 * 88 + 88 / 4 + 2 = 200 by decide]
  rw [← fastPow_eq_s21f (8 * 88 * (7 * 88 + 1)) 14 (by decide), ← fastPow_eq_s21f 3 200 (by decide),
    ← fastPow_eq_s21f 2 200 (by decide), ← fastPow_eq_s21f 2 216 (by decide)]
  decide

private theorem tri_tier2_L14_step_s21f (m : Nat) (hm : 88 ≤ m) :
    ((m + 1) * (7 * (m + 1) + 1)) ^ 14 ≤ 2 * (m * (7 * m + 1)) ^ 14 := by
  have hlin : 20 * ((m + 1) * (7 * (m + 1) + 1)) ≤ 21 * (m * (7 * m + 1)) := by
    have ha : 7 * (m + 1) + 1 = 7 * m + 8 := by omega
    have hmul1 : 20 * ((m + 1) * (7 * (m + 1) + 1)) = 140 * (m * m) + 300 * m + 160 := by
      rw [ha, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have h1 : 20 * (m * (7 * m)) = 140 * (m * m) := by ac_rfl
      omega
    have hmul2 : 21 * (m * (7 * m + 1)) = 147 * (m * m) + 21 * m := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_add]
      have h1 : 21 * (m * (7 * m)) = 147 * (m * m) := by ac_rfl
      omega
    have hmm : 88 * m ≤ m * m := Nat.mul_le_mul_right m hm
    omega
  exact mul_pow_le_cancel_s21f 20 21 ((m + 1) * (7 * (m + 1) + 1)) (m * (7 * m + 1)) 14
    (by decide) hlin pow14_21_le_2_20_s21f

private theorem tri_tier2_Q88_base_s21f : ∀ q : Nat, 88 ≤ q →
    458 * (36 * (q + 1) ^ 2) * (8 * q * (7 * q + 1)) ^ 14 * 3 ^ (2 * q + q / 4 + 2) < 2 ^ (7 * q) := by
  have hgen : ∀ d : Nat,
      458 * (36 * ((88 + d) + 1) ^ 2) * (8 * (88 + d) * (7 * (88 + d) + 1)) ^ 14 *
        3 ^ (2 * (88 + d) + (88 + d) / 4 + 2) < 2 ^ (7 * (88 + d)) := by
    intro d
    induction d with
    | zero =>
      have h_exp : 7 * (88 + Nat.zero) = 200 + 200 + 216 := by decide
      rw [h_exp, Nat.pow_add 2 (200 + 200) 216, Nat.pow_add 2 200 200, Nat.mul_assoc]
      rw [Nat.add_zero]
      exact tri_tier2_Q88_base0_s21f
    | succ d ih =>
      let m := 88 + d
      have h_eq : 88 + (d + 1) = m + 1 := by dsimp [m]; omega
      rw [h_eq]
      have hm : 88 ≤ m := by dsimp [m]; omega
      have h_r : (m + 1 + 1) ^ 2 ≤ 2 * (m + 1) ^ 2 := by
        rw [Nat.pow_two, Nat.pow_two]
        have hmm : 88 * m ≤ m * m := Nat.mul_le_mul_right m hm
        have ha : m + 1 + 1 = m + 2 := by omega
        rw [ha]
        have h1 : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by
          rw [Nat.mul_add, Nat.add_mul]; omega
        have h2 : 2 * ((m + 1) * (m + 1)) = 2 * (m * m) + 4 * m + 2 := by
          rw [Nat.mul_add, Nat.add_mul]; omega
        omega
      have h_L14 : ((m + 1) * (7 * (m + 1) + 1)) ^ 14 ≤ 2 * (m * (7 * m + 1)) ^ 14 :=
        tri_tier2_L14_step_s21f m hm
      have h_r14 : (36 * (m + 1 + 1) ^ 2) ≤ 2 * (36 * (m + 1) ^ 2) := by
        have : (m + 1 + 1) ^ 2 ≤ 2 * (m + 1) ^ 2 := h_r
        omega
      have h_L14' : (8 * (m + 1) * (7 * (m + 1) + 1)) ^ 14 ≤ 2 * (8 * m * (7 * m + 1)) ^ 14 := by
        rw [Nat.mul_assoc 8 (m + 1), Nat.mul_assoc 8 m, Nat.mul_pow 8, Nat.mul_pow 8]
        calc 8 ^ 14 * ((m + 1) * (7 * (m + 1) + 1)) ^ 14
            ≤ 8 ^ 14 * (2 * (m * (7 * m + 1)) ^ 14) := Nat.mul_le_mul_left _ h_L14
          _ = 2 * (8 ^ 14 * (m * (7 * m + 1)) ^ 14) := by ac_rfl
      have h_3exp : 2 * (m + 1) + (m + 1) / 4 + 2 ≤ (2 * m + m / 4 + 2) + 3 := by omega
      have h_3pow : 3 ^ (2 * (m + 1) + (m + 1) / 4 + 2) ≤ 27 * 3 ^ (2 * m + m / 4 + 2) := by
        calc 3 ^ (2 * (m + 1) + (m + 1) / 4 + 2)
            ≤ 3 ^ ((2 * m + m / 4 + 2) + 3) := Nat.pow_le_pow_right (by decide : 1 ≤ 3) h_3exp
          _ = 3 ^ (2 * m + m / 4 + 2) * 3 ^ 3 := Nat.pow_add 3 _ 3
          _ = 27 * 3 ^ (2 * m + m / 4 + 2) := by
            rw [show (3 ^ 3 : Nat) = 27 from rfl, Nat.mul_comm]
      have h_step : 458 * (36 * (m + 1 + 1) ^ 2) * (8 * (m + 1) * (7 * (m + 1) + 1)) ^ 14 * 3 ^ (2 * (m + 1) + (m + 1) / 4 + 2) ≤
          108 * (458 * (36 * (m + 1) ^ 2) * (8 * m * (7 * m + 1)) ^ 14 * 3 ^ (2 * m + m / 4 + 2)) := by
        calc 458 * (36 * (m + 1 + 1) ^ 2) * (8 * (m + 1) * (7 * (m + 1) + 1)) ^ 14 * 3 ^ (2 * (m + 1) + (m + 1) / 4 + 2)
            ≤ 458 * (2 * (36 * (m + 1) ^ 2)) * (2 * (8 * m * (7 * m + 1)) ^ 14) * (27 * 3 ^ (2 * m + m / 4 + 2)) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 458 h_r14) h_L14') h_3pow
          _ = 108 * (458 * (36 * (m + 1) ^ 2) * (8 * m * (7 * m + 1)) ^ 14 * 3 ^ (2 * m + m / 4 + 2)) := by
            rw [show (108 : Nat) = 2 * 2 * 27 from rfl]; ac_rfl
      have h2_exp : 7 * (m + 1) = 7 * m + 7 := by omega
      have ih_m : 458 * (36 * (m + 1) ^ 2) * (8 * m * (7 * m + 1)) ^ 14 * 3 ^ (2 * m + m / 4 + 2) < 2 ^ (7 * m) := ih
      have ih_108 := Nat.mul_lt_mul_of_pos_left ih_m (by decide : 0 < 108)
      have h108_128 : 108 * 2 ^ (7 * m) ≤ 128 * 2 ^ (7 * m) := Nat.mul_le_mul_right _ (by decide)
      have h_rhs : 128 * 2 ^ (7 * m) = 2 ^ (7 * (m + 1)) := by
        rw [h2_exp, Nat.pow_add 2 (7 * m) 7, show (2 ^ 7 : Nat) = 128 from rfl, Nat.mul_comm]
      calc 458 * (36 * (m + 1 + 1) ^ 2) * (8 * (m + 1) * (7 * (m + 1) + 1)) ^ 14 * 3 ^ (2 * (m + 1) + (m + 1) / 4 + 2)
          ≤ 108 * (458 * (36 * (m + 1) ^ 2) * (8 * m * (7 * m + 1)) ^ 14 * 3 ^ (2 * m + m / 4 + 2)) := h_step
        _ < 108 * 2 ^ (7 * m) := ih_108
        _ ≤ 128 * 2 ^ (7 * m) := h108_128
        _ = 2 ^ (7 * (m + 1)) := h_rhs
  intro q hq
  have h := hgen (q - 88)
  rwa [show 88 + (q - 88) = q from by omega] at h

private theorem tri_tier2_L_bound_s21f (N r : Nat) (hr : 236311 ≤ r) (h3lt2 : 3 ^ r < 2 ^ N) :
    let Q := natSqrt r / 6
    let L := (N - 1) / (8 * Q)
    458 * r * N ^ 14 * 3 ^ (2 * Q + Q / 4 + 2) < 2 ^ L := by
  intro Q L
  have hs486 : 486 ≤ natSqrt r := le_natSqrt_iff_s21f.mpr (by omega)
  have hQ81 : 81 ≤ Q := by dsimp [Q]; omega
  have hgr := growth_lower_1054_665_s21f N r (by omega) h3lt2
  have hr_lt : r < 36 * (Q + 1) ^ 2 := by
    have hs_lt : natSqrt r < 6 * (Q + 1) := by dsimp [Q]; omega
    have h1 := (natSqrt_spec r).2
    have h2 : (natSqrt r + 1) ^ 2 ≤ (6 * (Q + 1)) ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hs_lt hs_lt
    have h3 : (6 * (Q + 1)) ^ 2 = 36 * (Q + 1) ^ 2 := by
      calc (6 * (Q + 1)) ^ 2 = (6 * (Q + 1)) * (6 * (Q + 1)) := Nat.pow_two _
        _ = (6 * 6) * ((Q + 1) * (Q + 1)) := by ac_rfl
        _ = 36 * (Q + 1) ^ 2 := by rw [show (6 * 6 : Nat) = 36 from rfl, ← Nat.pow_two (Q + 1)]
    omega
  have h36Q2 : 36 * Q ^ 2 ≤ r := by
    have h1 : (6 * Q) ^ 2 ≤ (natSqrt r) ^ 2 := by
      have : 6 * Q ≤ natSqrt r := by dsimp [Q]; omega
      rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul this this
    have h2 : (6 * Q) ^ 2 = 36 * Q ^ 2 := by
      calc (6 * Q) ^ 2 = (6 * Q) * (6 * Q) := Nat.pow_two _
        _ = 36 * (Q * Q) := by ac_rfl
        _ = 36 * Q ^ 2 := by rw [← Nat.pow_two Q]
    have h3 := (natSqrt_spec r).1
    omega
  have hN_ub : N ≤ 8 * Q * (L + 1) := by
    have hdm := Nat.div_add_mod (N - 1) (8 * Q)
    have hmod := Nat.mod_lt (N - 1) (by omega : 0 < 8 * Q)
    have h1 : 1 ≤ N := by omega
    have hmul : 8 * Q * (L + 1) = 8 * Q * ((N - 1) / (8 * Q)) + 8 * Q := by
      dsimp [L]; rw [Nat.mul_add, Nat.mul_one]
    omega
  have hfin_Q : ∀ Q0 L0 dm0 : Nat, Q = Q0 → 2 * Q0 + Q0 / 4 + 2 = dm0 →
      20 ≤ L0 → L0 ≤ L →
      458 * (36 * (Q0 + 1) ^ 2) * (8 * Q0 * (L0 + 1)) ^ 14 * 3 ^ dm0 < 2 ^ L0 →
      458 * r * N ^ 14 * 3 ^ (2 * Q + Q / 4 + 2) < 2 ^ L := by
    intro Q0 L0 dm0 hQeq hdm hL20 hL0L hbase
    have hstep := tri_tier2_L_step_s21f Q0 L0 (36 * (Q0 + 1) ^ 2) dm0 hL20 hbase L hL0L
    have hr_le : r ≤ 36 * (Q0 + 1) ^ 2 := by rw [← hQeq]; exact Nat.le_of_lt hr_lt
    have hN_le : N ≤ 8 * Q0 * (L + 1) := by rw [← hQeq]; exact hN_ub
    have hl : 458 * r * N ^ 14 * 3 ^ dm0 ≤ 458 * (36 * (Q0 + 1) ^ 2) * (8 * Q0 * (L + 1)) ^ 14 * 3 ^ dm0 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 458 hr_le) (Nat.pow_le_pow_left hN_le 14))
    rw [hQeq, hdm]
    exact Nat.lt_of_le_of_lt hl hstep
  by_cases hQ81eq : Q = 81
  · have hN_ge : 374545 ≤ N := by omega
    have hL_ge : 578 ≤ L := by dsimp [L]; rw [hQ81eq]; exact (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
    exact hfin_Q 81 578 184 hQ81eq (by decide) (by decide) hL_ge
      (tri_tier2_smallQ_base_s21f 81 578 184 200 200 178 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · by_cases hQ82eq : Q = 82
    · have hN_ge : 383663 ≤ N := by
        have hr_num : 242064 ≤ r := by
          have : 36 * 82 ^ 2 = 242064 := by decide
          rw [← this, ← hQ82eq]; exact h36Q2
        omega
      have hL_ge : 584 ≤ L := by dsimp [L]; rw [hQ82eq]; exact (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
      exact hfin_Q 82 584 186 hQ82eq (by decide) (by decide) hL_ge
        (tri_tier2_smallQ_base_s21f 82 584 186 200 200 184 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    · by_cases hQ83eq : Q = 83
      · have hN_ge : 393078 ≤ N := by
          have hr_num : 248004 ≤ r := by
            have : 36 * 83 ^ 2 = 248004 := by decide
            rw [← this, ← hQ83eq]; exact h36Q2
          omega
        have hL_ge : 591 ≤ L := by dsimp [L]; rw [hQ83eq]; exact (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
        exact hfin_Q 83 591 188 hQ83eq (by decide) (by decide) hL_ge
          (tri_tier2_smallQ_base_s21f 83 591 188 200 200 191 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      · by_cases hQ84eq : Q = 84
        · have hN_ge : 402606 ≤ N := by
            have hr_num : 254016 ≤ r := by
              have : 36 * 84 ^ 2 = 254016 := by decide
              rw [← this, ← hQ84eq]; exact h36Q2
            omega
          have hL_ge : 599 ≤ L := by dsimp [L]; rw [hQ84eq]; exact (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
          exact hfin_Q 84 599 191 hQ84eq (by decide) (by decide) hL_ge
            (tri_tier2_smallQ_base_s21f 84 599 191 200 200 199 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        · by_cases hQ85eq : Q = 85
          · have hN_ge : 412249 ≤ N := by
              have hr_num : 260100 ≤ r := by
                have : 36 * 85 ^ 2 = 260100 := by decide
                rw [← this, ← hQ85eq]; exact h36Q2
              omega
            have hL_ge : 606 ≤ L := by dsimp [L]; rw [hQ85eq]; exact (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
            exact hfin_Q 85 606 193 hQ85eq (by decide) (by decide) hL_ge
              (tri_tier2_smallQ_base_s21f 85 606 193 200 200 206 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          · by_cases hQ86eq : Q = 86
            · have hN_ge : 422006 ≤ N := by
                have hr_num : 266256 ≤ r := by
                  have : 36 * 86 ^ 2 = 266256 := by decide
                  rw [← this, ← hQ86eq]; exact h36Q2
                omega
              have hL_ge : 613 ≤ L := by dsimp [L]; rw [hQ86eq]; exact (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
              exact hfin_Q 86 613 195 hQ86eq (by decide) (by decide) hL_ge
                (tri_tier2_smallQ_base_s21f 86 613 195 200 200 213 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            · by_cases hQ87eq : Q = 87
              · have hN_ge : 431877 ≤ N := by
                  have hr_num : 272484 ≤ r := by
                    have : 36 * 87 ^ 2 = 272484 := by decide
                    rw [← this, ← hQ87eq]; exact h36Q2
                  omega
                have hL_ge : 620 ≤ L := by dsimp [L]; rw [hQ87eq]; exact (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
                exact hfin_Q 87 620 197 hQ87eq (by decide) (by decide) hL_ge
                  (tri_tier2_smallQ_base_s21f 87 620 197 200 200 220 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              · have hQ88 : 88 ≤ Q := by omega
                have hL_ge : 7 * Q ≤ L := by
                  have hN_ge : 8 * Q * (7 * Q) + 1 ≤ N := by
                    have hmul : 8 * Q * (7 * Q) = 56 * (Q * Q) := by ac_rfl
                    have h1 : 665 * (8 * Q * (7 * Q) + 1) ≤ 1054 * (36 * Q ^ 2) := by
                      rw [hmul, Nat.pow_two Q]
                      have hq : 88 * Q ≤ Q * Q := Nat.mul_le_mul_right Q hQ88
                      have hq2 : 88 * 88 ≤ Q * Q := Nat.mul_le_mul hQ88 hQ88
                      omega
                    omega
                  dsimp [L]
                  exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; omega)
                have hbase_Q := tri_tier2_Q88_base_s21f Q hQ88
                have hstep_Q := tri_tier2_L_step_s21f Q (7 * Q) (36 * (Q + 1) ^ 2) (2 * Q + Q / 4 + 2)
                  (by omega) hbase_Q L hL_ge
                have hl : 458 * r * N ^ 14 * 3 ^ (2 * Q + Q / 4 + 2) ≤
                    458 * (36 * (Q + 1) ^ 2) * (8 * Q * (L + 1)) ^ 14 * 3 ^ (2 * Q + Q / 4 + 2) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 458 (Nat.le_of_lt hr_lt)) (Nat.pow_le_pow_left hN_ub 14))
                exact Nat.lt_of_le_of_lt hl hstep_Q

/-- **Theorem B5 (`theorem_familyB_tri_exclusion`, `E-FAM-7`, `(b)` `缩小 R`)**:
    For the triangle-wave Family B subfamily `F_B^{tri}` with `Q = ⌊√r / 6⌋`, `M = 4*Q`,
    `Dmax = ⌊Q/4⌋`, `Delta_tri = 2*Q + Dmax + 1`:
    1) **Existence, `k ≥ (1/50) r^{3/2}`, and Super-Polynomial Cardinality**: for `r ≥ 6,168` and `3^r < 2^N`,
       every perturbation `delta ∈ {0..Dmax}^{2Q}` produces a word `W ∈ F_B(4*Q, Phi; Delta_tri)` with
       `r^3 ≤ 2500 * (deltaCyc N r W)^2` (`deltaCyc ≥ (1/50) r^{3/2}`), and at `r ≥ 360,000` there are
       `(Dmax + 1)^(2*Q) ≥ r^(⌊√r⌋ + 1)` distinct such words;
    2) **Tier-1 Unconditional Exclusion (`r ≥ 6,168`, `r < 623,217,985` or `2*3^r ≤ 2^N`)**:
       no primitive cycle `(N, r, x0)` has `parityWord N x0 ∈ F_B(4*Q, Phi; Delta_tri)`;
    3) **Tier-2 Exclusion (`r ≥ 236,311` under `Log23IrrationalityMeasure 14 458`)**:
       no primitive cycle `(N, r, x0)` has `parityWord N x0 ∈ F_B(4*Q, Phi; Delta_tri)`. -/
theorem theorem_familyB_tri_exclusion (N r : Nat) (hr : 6168 ≤ r) (h3lt2 : 3 ^ r < 2 ^ N) :
    let Q := natSqrt r / 6
    let Dmax := Q / 4
    let Delta_tri := 2 * Q + Dmax + 1
    ((∀ delta : List Nat, (∀ i < 2 * Q, delta[i]?.getD 0 ≤ Dmax) →
        let W := triDeltaWord N r Q 1 delta
        InFamilyB N r (4 * Q) Delta_tri W ∧ W.length = N ∧ ones W = r ∧
          r ^ 3 ≤ 2500 * (deltaCyc N r W) ^ 2) ∧
      (360000 ≤ r →
        ∃ Ws : List (List Bool), Ws.Nodup ∧ Ws.length = (Dmax + 1) ^ (2 * Q) ∧
          r ^ (natSqrt r + 1) ≤ Ws.length ^ 12 ∧
          ∀ w ∈ Ws, InFamilyB N r (4 * Q) Delta_tri w ∧ w.length = N ∧ ones w = r)) ∧
    ((2 * 3 ^ r ≤ 2 ^ N ∨ r < 623217985) →
      ∀ x0 : Nat, iterT N x0 = x0 → oddCount N x0 = r →
        (∀ i j, i < j → j < N → iterT i x0 ≠ iterT j x0) →
        InFamilyB N r (4 * Q) Delta_tri (parityWord N x0) → False) ∧
    (Log23IrrationalityMeasure 14 458 → 236311 ≤ r →
      ∀ x0 : Nat, iterT N x0 = x0 → oddCount N x0 = r →
        (∀ i j, i < j → j < N → iterT i x0 ≠ iterT j x0) →
        InFamilyB N r (4 * Q) Delta_tri (parityWord N x0) → False) := by
  intro Q Dmax Delta_tri
  have hfeas := tri_canon_feas_s21f N r hr h3lt2
  have hgr := growth_lower_1054_665_s21f N r (by omega) h3lt2
  have hrN : r < N := by omega
  have hN2 : 2 ≤ N := by omega
  have hr1 : 1 ≤ r := by omega
  have hQ1 : 1 ≤ Q := by omega
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro delta hdel W
    have hs78 : 78 ≤ natSqrt r := le_natSqrt_iff_s21f.mpr (by omega)
    have htri := triangleFamily_deltaCyc_ge N r Q 1 Dmax delta hfeas.1 hQ1 hr1 hrN (by decide) hdel hfeas.2.2.2.2.1 hfeas.2.2.2.2.2
    have hD_eq : 2 * Q * 1 + Dmax + 1 = Delta_tri := by dsimp [Delta_tri]; omega
    rw [hD_eq] at htri
    rcases htri.1 with ⟨P, hW_eq, hdisc⟩
    have hlo := buildFamilyBWord_length_ones P
    rw [← hW_eq] at hlo
    have h25 := htri.2.2 ⟨hfeas.2.1, hfeas.2.2.1, by simpa using hfeas.2.2.2.1⟩
    have hsq_ge : r * (natSqrt r + 1) ≤ 50 * deltaCyc N r W := by
      have h3Delta : natSqrt r + 1 ≤ 3 * Delta_tri := by
        have hs_lt : natSqrt r < 6 * (Q + 1) := by dsimp [Q]; omega
        have hQ13 : 13 ≤ Q := by dsimp [Q]; omega
        have hD3 : 3 ≤ Dmax := by dsimp [Dmax]; omega
        dsimp [Delta_tri]; omega
      have hr2N : 3 * r ≤ 2 * N := by omega
      calc r * (natSqrt r + 1)
          ≤ r * (3 * Delta_tri) := Nat.mul_le_mul_left r h3Delta
        _ = (3 * r) * Delta_tri := by ac_rfl
        _ ≤ (2 * N) * Delta_tri := Nat.mul_le_mul_right Delta_tri hr2N
        _ = 2 * (N * Delta_tri) := by ac_rfl
        _ ≤ 2 * (25 * deltaCyc N r W) := Nat.mul_le_mul_left 2 h25
        _ = 50 * deltaCyc N r W := by ac_rfl
    have hpow_sq : r ^ 2 * (natSqrt r + 1) ^ 2 ≤ 2500 * (deltaCyc N r W) ^ 2 := by
      have hsq := Nat.mul_le_mul hsq_ge hsq_ge
      have hl : (r * (natSqrt r + 1)) * (r * (natSqrt r + 1)) = r ^ 2 * (natSqrt r + 1) ^ 2 := by
        rw [Nat.pow_two, Nat.pow_two]; ac_rfl
      have hr_sq : (50 * deltaCyc N r W) * (50 * deltaCyc N r W) = 2500 * (deltaCyc N r W) ^ 2 := by
        rw [Nat.pow_two]; ac_rfl
      rwa [hl, hr_sq] at hsq
    have hr3_le : r ^ 3 ≤ r ^ 2 * (natSqrt r + 1) ^ 2 := by
      have h1 : r ^ 3 = r ^ 2 * r := by rw [Nat.pow_succ]
      rw [h1]
      exact Nat.mul_le_mul_left _ (Nat.le_of_lt (natSqrt_spec r).2)
    exact ⟨⟨P, hW_eq, hdisc⟩, hlo.1, hlo.2, Nat.le_trans hr3_le hpow_sq⟩
  · intro hr360
    have hcard := triangleFamily_card_ge N r Q 1 Dmax hfeas.1 hQ1 hr1 hrN (by decide) hfeas.2.2.2.2.1 hfeas.2.2.2.2.2
    obtain ⟨Ws, hnd, hlen, hmem⟩ := hcard.1
    have hc12 := hcard.2.1 hr360
    have hD_eq : 2 * Q * 1 + Dmax + 1 = Delta_tri := by dsimp [Delta_tri]; omega
    refine ⟨Ws, hnd, hlen, ?_, fun w hw => by have hmw := hmem w hw; rwa [hD_eq] at hmw⟩
    rw [hlen, ← Nat.pow_mul]
    have h12 : 2 * Q * 12 = 24 * (natSqrt r / 6) := by dsimp [Q]; omega
    rwa [h12]
  · intro hbelow x0 hcyc hodd hprim hFamB
    let L := (N - 1) / (8 * Q)
    have hML : 2 * (4 * Q) * L < N := by
      have h8Q : 0 < 8 * Q := by dsimp [Q]; omega
      have hdm := Nat.div_add_mod (N - 1) (8 * Q)
      have h1 : 2 * (4 * Q) * L = 8 * Q * ((N - 1) / (8 * Q)) := by
        dsimp [L]; rw [Nat.mul_assoc 2 4 Q]
      omega
    have hL := tri_tier1_L_bound_s21f N r hr h3lt2
    exact (theorem_familyB_cde_unconditional_below N r (4 * Q) Delta_tri L x0 hN2 hr1 hrN hcyc hodd hprim hFamB).1
      hbelow hML (by simpa [Delta_tri, Q, Dmax, Nat.add_assoc] using hL)
  · intro hlog hr236 x0 hcyc hodd hprim hFamB
    let L := (N - 1) / (8 * Q)
    have hML : 2 * (4 * Q) * L < N := by
      have h8Q : 0 < 8 * Q := by dsimp [Q]; omega
      have hdm := Nat.div_add_mod (N - 1) (8 * Q)
      have h1 : 2 * (4 * Q) * L = 8 * Q * ((N - 1) / (8 * Q)) := by
        dsimp [L]; rw [Nat.mul_assoc 2 4 Q]
      omega
    have hL := tri_tier2_L_bound_s21f N r hr236 h3lt2
    exact theorem_familyB_cde_exclusion hlog N r (4 * Q) Delta_tri L x0 hN2 hr1 hrN hcyc hodd hprim hFamB
      hML (by simpa [Delta_tri, Q, Dmax, Nat.add_assoc] using hL)

private def unifNs_s21f (N M : Nat) : List Nat :=
  (List.range M).map fun j => N / M + if j < N % M then 1 else 0

private def unifT_s21f (N M k : Nat) : Nat :=
  k * (N / M) + Nat.min k (N % M)

private def unifRs_s21f (N r M : Nat) : List Nat :=
  (List.range M).map fun j => unifT_s21f N M (j + 1) * r / N - unifT_s21f N M j * r / N

private theorem unifT_mono_s21f (N M k1 k2 : Nat) (hk : k1 ≤ k2) :
    unifT_s21f N M k1 ≤ unifT_s21f N M k2 := by
  dsimp [unifT_s21f]
  have hm : Nat.min k1 (N % M) ≤ Nat.min k2 (N % M) :=
    Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) hk, Nat.min_le_right _ _⟩
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hk) hm

private theorem unifT_succ_s21f (N M j : Nat) :
    unifT_s21f N M (j + 1) = unifT_s21f N M j + (N / M + if j < N % M then 1 else 0) := by
  dsimp [unifT_s21f]
  rw [Nat.add_mul, Nat.one_mul]
  by_cases hrem : j < N % M
  · have hm1 : Nat.min j (N % M) = j := Nat.min_eq_left (by omega)
    have hm2 : Nat.min (j + 1) (N % M) = j + 1 := Nat.min_eq_left (by omega)
    simp only [hrem, ↓reduceIte, hm1, hm2]; omega
  · have hm1 : Nat.min j (N % M) = N % M := Nat.min_eq_right (by omega)
    have hm2 : Nat.min (j + 1) (N % M) = N % M := Nat.min_eq_right (by omega)
    simp only [hrem, ↓reduceIte, hm1, hm2]; omega

private theorem exists_unifFamilyB_s21f (N r M : Nat) (hM : 1 ≤ M) (hMN : M ≤ N) (hr : r ≤ N) :
    ∃ W : List Bool, InFamilyB N r M 1 W ∧ W.length = N ∧ ones W = r := by
  have hN1 : 1 ≤ N := Nat.le_trans hM hMN
  have hlenN : (unifNs_s21f N M).length = M := by simp [unifNs_s21f]
  have hlenR : (unifRs_s21f N r M).length = M := by simp [unifRs_s21f]
  have htakeN : ∀ k ≤ M, ((unifNs_s21f N M).take k).sum = unifT_s21f N M k := by
    intro k hk
    induction k with
    | zero => simp [unifT_s21f]
    | succ k ih =>
      rw [list_sum_take_succ_s21f _ k (by rw [hlenN]; exact Nat.lt_of_succ_le hk)]
      have hget : (unifNs_s21f N M)[k]'(by rw [hlenN]; exact Nat.lt_of_succ_le hk) =
          N / M + if k < N % M then 1 else 0 := by
        simp [unifNs_s21f]
      rw [hget, ih (by omega), unifT_succ_s21f]
  have hsumN : (unifNs_s21f N M).sum = N := by
    have htk : (unifNs_s21f N M).take M = unifNs_s21f N M :=
      List.take_of_length_le (Nat.le_of_eq hlenN)
    rw [← htk, htakeN M (Nat.le_refl _)]
    dsimp [unifT_s21f]
    have hrem : N % M < M := Nat.mod_lt N (by omega)
    have hm : M.min (N % M) = N % M := Nat.min_eq_right (Nat.le_of_lt hrem)
    rw [hm]
    exact Nat.div_add_mod N M
  have htakeR : ∀ k ≤ M, ((unifRs_s21f N r M).take k).sum = unifT_s21f N M k * r / N := by
    intro k hk
    induction k with
    | zero => simp [unifT_s21f]
    | succ k ih =>
      have hk' : k < M := Nat.lt_of_succ_le hk
      rw [list_sum_take_succ_s21f _ k (by rw [hlenR]; exact hk')]
      have hget : (unifRs_s21f N r M)[k]'(by rw [hlenR]; exact hk') =
          unifT_s21f N M (k + 1) * r / N - unifT_s21f N M k * r / N := by
        simp [unifRs_s21f]
      have hmono : unifT_s21f N M k * r / N ≤ unifT_s21f N M (k + 1) * r / N :=
        nat_div_le_div_right_s21f (Nat.mul_le_mul_right r (unifT_mono_s21f N M k (k + 1) (Nat.le_succ k)))
      rw [hget, ih (by omega)]
      omega
  have hsumR : (unifRs_s21f N r M).sum = r := by
    have htk : (unifRs_s21f N r M).take M = unifRs_s21f N r M :=
      List.take_of_length_le (Nat.le_of_eq hlenR)
    rw [← htk, htakeR M (Nat.le_refl _)]
    dsimp [unifT_s21f]
    have hrem : N % M < M := Nat.mod_lt N (by omega)
    have hm : M.min (N % M) = N % M := Nat.min_eq_right (Nat.le_of_lt hrem)
    rw [hm, Nat.div_add_mod N M]
    exact Nat.mul_div_right r hN1
  have hns_pos : ∀ j (hj : j < M), 1 ≤ (unifNs_s21f N M)[j]'(by rw [hlenN]; exact hj) := by
    intro j hj
    simp only [unifNs_s21f, List.getElem_map, List.getElem_range]
    have : 1 ≤ N / M := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.one_mul]; exact hMN)
    omega
  have hrs_le : ∀ j (hj : j < M),
      (unifRs_s21f N r M)[j]'(by rw [hlenR]; exact hj) ≤
        (unifNs_s21f N M)[j]'(by rw [hlenN]; exact hj) := by
    intro j hj
    simp only [unifRs_s21f, unifNs_s21f, List.getElem_map, List.getElem_range]
    let nj := N / M + if j < N % M then 1 else 0
    have htk1 : unifT_s21f N M (j + 1) = unifT_s21f N M j + nj := unifT_succ_s21f N M j
    rw [htk1, Nat.add_mul]
    have h1 : (unifT_s21f N M j * r + nj * r) / N ≤ unifT_s21f N M j * r / N + nj := by
      have hdiv_ub : unifT_s21f N M j * r < N * (unifT_s21f N M j * r / N + 1) := by
        have hdm := Nat.div_add_mod (unifT_s21f N M j * r) N
        have hmod := Nat.mod_lt (unifT_s21f N M j * r) hN1
        rw [Nat.mul_add, Nat.mul_one]; omega
      have hmul_nr : nj * r ≤ nj * N := Nat.mul_le_mul_left nj hr
      have htot : unifT_s21f N M j * r + nj * r < N * (unifT_s21f N M j * r / N + nj + 1) := by
        have hadd : N * (unifT_s21f N M j * r / N + 1) + nj * N = N * (unifT_s21f N M j * r / N + nj + 1) := by
          rw [Nat.mul_comm nj N, ← Nat.mul_add, Nat.add_assoc, Nat.add_comm 1 nj, ← Nat.add_assoc]
        omega
      apply Classical.byContradiction; intro hgt
      have hge := Nat.mul_le_mul_left N (by omega : unifT_s21f N M j * r / N + nj + 1 ≤ (unifT_s21f N M j * r + nj * r) / N)
      have hdm := Nat.div_add_mod (unifT_s21f N M j * r + nj * r) N
      omega
    exact Nat.sub_le_of_le_add (Nat.le_trans h1 (Nat.le_of_eq (Nat.add_comm _ _)))
  let P : SegmentPartition N r M :=
    { ns := unifNs_s21f N M
      rs := unifRs_s21f N r M
      hM := hM
      hlenN := hlenN
      hlenR := hlenR
      hns_pos := hns_pos
      hrs_le := hrs_le
      hsumN := hsumN
      hsumR := hsumR }
  have hdisc : segDiscrepancyBound N r M 1 P := by
    intro k1 k2 hk1 hk2
    have hbd : ∀ k ≤ M, (0 : Int) ≤ ((P.ns.take k).sum * r : Int) - (N * (P.rs.take k).sum : Int) ∧
        ((P.ns.take k).sum * r : Int) - (N * (P.rs.take k).sum : Int) ≤ (N : Int) - 1 := by
      intro k hk
      dsimp [P]
      rw [htakeN k hk, htakeR k hk]
      have hnat : N * (unifT_s21f N M k * r / N) ≤ unifT_s21f N M k * r ∧
          unifT_s21f N M k * r ≤ N * (unifT_s21f N M k * r / N) + (N - 1) := by
        have hdm := Nat.div_add_mod (unifT_s21f N M k * r) N
        have hmod := Nat.mod_lt (unifT_s21f N M k * r) hN1
        omega
      have hlo : (N : Int) * ((unifT_s21f N M k * r / N : Nat) : Int) ≤ (unifT_s21f N M k : Int) * (r : Int) := by
        have h := Int.ofNat_le.mpr hnat.1
        rwa [Int.ofNat_mul, Int.ofNat_mul] at h
      have hhi : (unifT_s21f N M k : Int) * (r : Int) ≤ (N : Int) * ((unifT_s21f N M k * r / N : Nat) : Int) + ((N : Int) - 1) := by
        have h := Int.ofNat_le.mpr hnat.2
        rw [Int.ofNat_add, Int.ofNat_mul, Int.ofNat_mul] at h
        have hN1_int : ((N - 1 : Nat) : Int) = (N : Int) - 1 := Int.ofNat_sub hN1
        rw [hN1_int] at h
        exact h
      have _ := hlo
      have _ := hhi
      omega
    have h1 := hbd k1 hk1
    have h2 := hbd k2 hk2
    have h1c : ((1 : Nat) : Int) = 1 := rfl
    rw [h1c, Int.mul_one]
    omega
  have hlo := buildFamilyBWord_length_ones P
  exact ⟨buildFamilyBWord P.ns P.rs, ⟨P, rfl, hdisc⟩, hlo.1, hlo.2⟩

private theorem pow_mul_eq_s21f (a b c n : Nat) (h : b * c = n) :
    (a ^ b) ^ c = a ^ n := by
  subst h; rw [Nat.pow_mul]

private theorem anchor_scale_lt_s21f (c1 c2 A B k m : Nat)
    (h1 : c1 * A < c2 * B) (h2 : c2 ^ k < m * c1 ^ k) (hB : 0 < B) :
    A ^ k < m * B ^ k := by
  have h1p : (c1 * A) ^ k ≤ (c2 * B) ^ k := Nat.pow_le_pow_left (Nat.le_of_lt h1) k
  rw [Nat.mul_pow, Nat.mul_pow] at h1p
  have hchain : c1 ^ k * A ^ k < c1 ^ k * (m * B ^ k) := by
    calc c1 ^ k * A ^ k ≤ c2 ^ k * B ^ k := h1p
      _ < (m * c1 ^ k) * B ^ k := Nat.mul_lt_mul_of_pos_right h2 (Nat.pow_pos hB)
      _ = c1 ^ k * (m * B ^ k) := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_left hchain

private theorem anchor_scale_le_s21f (c1 c2 A B k m : Nat) (hc1 : 0 < c1)
    (h1 : c1 * A ≤ c2 * B) (h2 : m * c2 ^ k ≤ c1 ^ k) :
    m * A ^ k ≤ B ^ k := by
  have h1p : (c1 * A) ^ k ≤ (c2 * B) ^ k := Nat.pow_le_pow_left h1 k
  rw [Nat.mul_pow, Nat.mul_pow] at h1p
  have hc1pos : 0 < c1 ^ k := Nat.pow_pos hc1
  have hchain : c1 ^ k * (m * A ^ k) ≤ c1 ^ k * B ^ k := by
    calc c1 ^ k * (m * A ^ k) = m * (c1 ^ k * A ^ k) := by ac_rfl
      _ ≤ m * (c2 ^ k * B ^ k) := Nat.mul_le_mul_left m h1p
      _ = (m * c2 ^ k) * B ^ k := by ac_rfl
      _ ≤ c1 ^ k * B ^ k := Nat.mul_le_mul_right (B ^ k) h2
  exact Nat.le_of_mul_le_mul_left hchain hc1pos

private theorem anchor_1585_1000_s21f : 3 ^ 1000 < 2 ^ 1585 ∧ 2 ^ 1585 < 2 * 3 ^ 1000 := by
  have h3_200 : 3 ^ 200 < 2 ^ 200 * 2 ^ 117 := by
    rw [← fastPow_eq_s21f 3 200 (by decide), ← fastPow_eq_s21f 2 200 (by decide),
      ← fastPow_eq_s21f 2 117 (by decide)]
    decide
  have h2_317 : 8 * (2 ^ 200 * 2 ^ 117) < 9 * 3 ^ 200 := by
    rw [← fastPow_eq_s21f 2 200 (by decide), ← fastPow_eq_s21f 2 117 (by decide),
      ← fastPow_eq_s21f 3 200 (by decide)]
    decide
  have hlo : 3 ^ 1000 < 2 ^ 1585 := by
    have h := nat_pow_lt_pow_left_s21f h3_200 (by decide : 0 < 5)
    rw [← pow_add2_eq_s21f 2 200 117 317 (by decide)] at h
    rw [pow_mul_eq_s21f 3 200 5 1000 (by decide), pow_mul_eq_s21f 2 317 5 1585 (by decide)] at h
    exact h
  have hhi : 2 ^ 1585 < 2 * 3 ^ 1000 := by
    have h := anchor_scale_lt_s21f 8 9 (2 ^ 200 * 2 ^ 117) (3 ^ 200) 5 2 h2_317
      (by decide) (Nat.pow_pos (by decide))
    rw [← pow_add2_eq_s21f 2 200 117 317 (by decide)] at h
    rw [pow_mul_eq_s21f 2 317 5 1585 (by decide), pow_mul_eq_s21f 3 200 5 1000 (by decide)] at h
    exact h
  exact ⟨hlo, hhi⟩

private theorem anchor_9510_6000_s21f : 3 ^ 6000 < 2 ^ 9510 ∧ 2 ^ 9510 < 2 * 3 ^ 6000 := by
  have h3_200 : 3 ^ 200 < 2 ^ 200 * 2 ^ 117 := by
    rw [← fastPow_eq_s21f 3 200 (by decide), ← fastPow_eq_s21f 2 200 (by decide),
      ← fastPow_eq_s21f 2 117 (by decide)]
    decide
  have h191_192 : 191 * (2 ^ 200 * 2 ^ 117) < 192 * 3 ^ 200 := by
    rw [← fastPow_eq_s21f 2 200 (by decide), ← fastPow_eq_s21f 2 117 (by decide),
      ← fastPow_eq_s21f 3 200 (by decide)]
    decide
  have h192_191 : 192 ^ 30 < 2 * 191 ^ 30 := by
    rw [← fastPow_eq_s21f 192 30 (by decide), ← fastPow_eq_s21f 191 30 (by decide)]; decide
  have hlo : 3 ^ 6000 < 2 ^ 9510 := by
    have h := nat_pow_lt_pow_left_s21f h3_200 (by decide : 0 < 30)
    rw [← pow_add2_eq_s21f 2 200 117 317 (by decide)] at h
    rw [pow_mul_eq_s21f 3 200 30 6000 (by decide), pow_mul_eq_s21f 2 317 30 9510 (by decide)] at h
    exact h
  have hhi : 2 ^ 9510 < 2 * 3 ^ 6000 := by
    have h := anchor_scale_lt_s21f 191 192 (2 ^ 200 * 2 ^ 117) (3 ^ 200) 30 2 h191_192
      h192_191 (Nat.pow_pos (by decide))
    rw [← pow_add2_eq_s21f 2 200 117 317 (by decide)] at h
    rw [pow_mul_eq_s21f 2 317 30 9510 (by decide), pow_mul_eq_s21f 3 200 30 6000 (by decide)] at h
    exact h
  exact ⟨hlo, hhi⟩

private theorem anchor_1600_1000_s21f : 2 * 3 ^ 1000 ≤ 2 ^ 1600 := by
  have h2_320 : 2 * 3 ^ 200 ≤ 2 ^ 200 * 2 ^ 120 := by
    rw [← fastPow_eq_s21f 3 200 (by decide), ← fastPow_eq_s21f 2 200 (by decide),
      ← fastPow_eq_s21f 2 120 (by decide)]
    decide
  have h := anchor_scale_le_s21f 2 1 (3 ^ 200) (2 ^ 200 * 2 ^ 120) 5 2 (by decide)
    (by simpa only [Nat.one_mul] using h2_320) (by decide)
  rw [← pow_add2_eq_s21f 2 200 120 320 (by decide)] at h
  rw [pow_mul_eq_s21f 3 200 5 1000 (by decide), pow_mul_eq_s21f 2 320 5 1600 (by decide)] at h
  exact h

private theorem anchor_2000_1260_s21f : 2 * 3 ^ 1260 ≤ 2 ^ 2000 := by
  have h126 : 10 * 3 ^ 126 ≤ 9 * 2 ^ 200 := by
    rw [← fastPow_eq_s21f 3 126 (by decide), ← fastPow_eq_s21f 2 200 (by decide)]; decide
  have h := anchor_scale_le_s21f 10 9 (3 ^ 126) (2 ^ 200) 10 2 (by decide) h126 (by decide)
  rw [pow_mul_eq_s21f 3 126 10 1260 (by decide), pow_mul_eq_s21f 2 200 10 2000 (by decide)] at h
  exact h

private theorem anchor_B_373_235_s21f :
    (3 ^ 235 < 2 ^ 373 ∧ 2 ^ 373 < 2 * 3 ^ 235) ∧
      (∀ x0, iterT 373 x0 = x0 → oddCount 373 x0 = 235 →
        (∀ i j, i < j → j < 373 → iterT i x0 ≠ iterT j x0) →
        InFamilyB 373 235 4 1 (parityWord 373 x0) → False) := by
  refine ⟨?_, ?_⟩
  · rw [pow_add2_eq_s21f 2 200 173 373 (by decide), ← fastPow_eq_s21f 3 235 (by decide),
      ← fastPow_eq_s21f 2 200 (by decide), ← fastPow_eq_s21f 2 173 (by decide)]; decide
  · intro x0 hc ho hp hf
    exact (theorem_familyB_cde_unconditional_below 373 235 4 1 44 x0 (by decide) (by decide) (by decide)
      hc ho hp hf).1 (Or.inr (by decide)) (by decide) (by decide)

private theorem anchor_B_634_400_s21f :
    (3 ^ 400 < 2 ^ 634 ∧ 2 ^ 634 < 2 * 3 ^ 400) ∧
      (∀ x0, iterT 634 x0 = x0 → oddCount 634 x0 = 400 →
        (∀ i j, i < j → j < 634 → iterT i x0 ≠ iterT j x0) →
        InFamilyB 634 400 8 1 (parityWord 634 x0) → False) := by
  refine ⟨?_, ?_⟩
  · rw [pow_add2_eq_s21f 3 200 200 400 (by decide), pow_add3_eq_s21f 2 200 200 234 634 (by decide),
      ← fastPow_eq_s21f 3 200 (by decide), ← fastPow_eq_s21f 2 200 (by decide),
      ← fastPow_eq_s21f 2 234 (by decide)]; decide
  · intro x0 hc ho hp hf
    have hL : (F_tier1_pw 400 + 1) * 400 * 3 ^ (1 + 1) < 2 ^ (21 + 1) := by
      have hF : F_tier1_pw 400 = 978 := by decide
      rw [hF]; decide
    exact (theorem_familyB_cde_unconditional_below 634 400 8 1 21 x0 (by decide) (by decide) (by decide)
      hc ho hp hf).2.1 (by decide) (by decide) hL

private theorem tri_anchor_helper_s21f (N r Q a Dmax Delta : Nat)
    (hN : 1 ≤ N) (hQ : 1 ≤ Q) (hr : 1 ≤ r) (hrN : r < N) (ha : 1 ≤ a)
    (hDelta : 2 * Q * a + Dmax + 1 = Delta)
    (hfeas1 : (a + Dmax + 1) * N ≤ (N / (4 * Q)) * r)
    (hfeas2 : (a + Dmax + 1) * N ≤ (N / (4 * Q)) * (N - r))
    (h10 : 10 ≤ Q) (hn0 : 8 ≤ N / (4 * Q)) (h4D : 4 * Dmax ≤ Q * a)
    (hsq : r * (natSqrt r + 1) ≤ 2 * (N * Delta))
    (hr3 : r ^ 3 ≤ r ^ 2 * (natSqrt r + 1) ^ 2) :
    let W := triDeltaWord N r Q a [];
    InFamilyB N r (4 * Q) Delta W ∧ W.length = N ∧ ones W = r ∧
      r ^ 3 ≤ 2500 * (deltaCyc N r W) ^ 2 := by
  intro W
  have htri := triangleFamily_deltaCyc_ge N r Q a Dmax [] hN hQ hr hrN ha
    (fun i hi => by simp) hfeas1 hfeas2
  rw [hDelta] at htri
  rcases htri.1 with ⟨P, hW_eq, hdisc⟩
  have hlo := buildFamilyBWord_length_ones P
  rw [← hW_eq] at hlo
  have h25 := htri.2.2 ⟨h10, hn0, h4D⟩
  have hsq_ge : r * (natSqrt r + 1) ≤ 50 * deltaCyc N r W := by
    dsimp [W]
    omega
  have hpow_sq : (r * (natSqrt r + 1)) ^ 2 ≤ (50 * deltaCyc N r W) ^ 2 :=
    Nat.pow_le_pow_left hsq_ge 2
  have hl : (r * (natSqrt r + 1)) ^ 2 = r ^ 2 * (natSqrt r + 1) ^ 2 := Nat.mul_pow _ _ _
  have h50 : (50 * deltaCyc N r W) ^ 2 = 2500 * (deltaCyc N r W) ^ 2 := by
    rw [Nat.mul_pow]
  rw [hl, h50] at hpow_sq
  exact ⟨⟨P, hW_eq, hdisc⟩, hlo.1, hlo.2, Nat.le_trans hr3 hpow_sq⟩

private theorem anchor_B_tri_9510_s21f :
    let W := triDeltaWord 9510 6000 12 1 [];
    InFamilyB 9510 6000 48 28 W ∧ W.length = 9510 ∧ ones W = 6000 ∧
      6000 ^ 3 ≤ 2500 * (deltaCyc 9510 6000 W) ^ 2 := by
  have hs6000 : natSqrt 6000 = 77 := by
    have hlo : 77 ≤ natSqrt 6000 := le_natSqrt_iff_s21f.mpr (by decide)
    have hhi : natSqrt 6000 < 78 := by
      apply Classical.byContradiction
      intro hge
      have h78 : 78 ≤ natSqrt 6000 := by omega
      have hsq : 78 ^ 2 ≤ (natSqrt 6000) ^ 2 := by
        rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul h78 h78
      have hsp := (natSqrt_spec 6000).1
      omega
    omega
  have hsq : 6000 * (natSqrt 6000 + 1) ≤ 2 * (9510 * 28) := by rw [hs6000]; decide
  have hr3 : 6000 ^ 3 ≤ 6000 ^ 2 * (natSqrt 6000 + 1) ^ 2 := by rw [hs6000]; decide
  exact tri_anchor_helper_s21f 9510 6000 12 1 3 28
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hsq hr3

private theorem anchor_B_380_235_s21f :
    2 * 3 ^ 235 ≤ 2 ^ 380 ∧
      (∀ x0, iterT 380 x0 = x0 → oddCount 380 x0 = 235 →
        (∀ i j, i < j → j < 380 → iterT i x0 ≠ iterT j x0) →
        InFamilyB 380 235 12 1 (parityWord 380 x0) → False) := by
  have h23 : 2 * 3 ^ 235 ≤ 2 ^ 380 := by
    rw [← fastPow_eq_s21f 3 235 (by decide), pow_add2_eq_s21f 2 200 180 380 (by decide),
      ← fastPow_eq_s21f 2 200 (by decide), ← fastPow_eq_s21f 2 180 (by decide)]; decide
  refine ⟨h23, fun x0 hc ho hp hf => ?_⟩
  exact (theorem_familyB_cde_unconditional_below 380 235 12 1 12 x0 (by decide) (by decide) (by decide)
    hc ho hp hf).2.2 h23 (by decide) (by decide)

private theorem anchor_B_640_400_s21f :
    2 * 3 ^ 400 ≤ 2 ^ 640 ∧
      (∀ x0, iterT 640 x0 = x0 → oddCount 640 x0 = 400 →
        (∀ i j, i < j → j < 640 → iterT i x0 ≠ iterT j x0) →
        InFamilyB 640 400 12 1 (parityWord 640 x0) → False) := by
  have h23 : 2 * 3 ^ 400 ≤ 2 ^ 640 := by
    rw [pow_add2_eq_s21f 3 200 200 400 (by decide), pow_add3_eq_s21f 2 200 200 240 640 (by decide),
      ← fastPow_eq_s21f 3 200 (by decide), ← fastPow_eq_s21f 2 200 (by decide),
      ← fastPow_eq_s21f 2 240 (by decide)]; decide
  refine ⟨h23, fun x0 hc ho hp hf => ?_⟩
  exact (theorem_familyB_cde_unconditional_below 640 400 12 1 12 x0 (by decide) (by decide) (by decide)
    hc ho hp hf).2.2 h23 (by decide) (by decide)

/-- **Non-Vacuous Family B `N ≥ 200` Anchors (`familyB_anchors_ge_200`, `E-FAM-8`, `H21.2`)**:
    Explicit verified anchors with `N ≥ 200` separating critical-band `N_0(r)` (`3^r < 2^N < 2*3^r`,
    Tier-1 piecewise/uniform) from `F = 1` large-`N` (`2*3^r ≤ 2^N`), together with the concrete
    `F_B^{tri}` `(9510, 6000)` critical-band anchor (`Q = 12, M = 48, Dmax = 3, L = 91`) and the
    Tier-2 `(2000, 1260)` anchor. Every anchor is proven non-empty and CDE-excluded. -/
theorem familyB_anchors_ge_200 :
    -- 1. Critical-band anchors (3^r < 2^N < 2 * 3^r):
    ((3 ^ 150 < 2 ^ 238 ∧ 2 ^ 238 < 2 * 3 ^ 150) ∧
      (∃ W, InFamilyB 238 150 4 1 W ∧ W.length = 238 ∧ ones W = 150) ∧
      (∀ x0, iterT 238 x0 = x0 → oddCount 238 x0 = 150 →
        (∀ i j, i < j → j < 238 → iterT i x0 ≠ iterT j x0) →
        InFamilyB 238 150 4 1 (parityWord 238 x0) → False)) ∧
    ((3 ^ 235 < 2 ^ 373 ∧ 2 ^ 373 < 2 * 3 ^ 235) ∧
      (∃ W, InFamilyB 373 235 4 1 W ∧ W.length = 373 ∧ ones W = 235) ∧
      (∀ x0, iterT 373 x0 = x0 → oddCount 373 x0 = 235 →
        (∀ i j, i < j → j < 373 → iterT i x0 ≠ iterT j x0) →
        InFamilyB 373 235 4 1 (parityWord 373 x0) → False)) ∧
    ((3 ^ 400 < 2 ^ 634 ∧ 2 ^ 634 < 2 * 3 ^ 400) ∧
      (∃ W, InFamilyB 634 400 8 1 W ∧ W.length = 634 ∧ ones W = 400) ∧
      (∀ x0, iterT 634 x0 = x0 → oddCount 634 x0 = 400 →
        (∀ i j, i < j → j < 634 → iterT i x0 ≠ iterT j x0) →
        InFamilyB 634 400 8 1 (parityWord 634 x0) → False)) ∧
    ((3 ^ 1000 < 2 ^ 1585 ∧ 2 ^ 1585 < 2 * 3 ^ 1000) ∧
      (∃ W, InFamilyB 1585 1000 12 1 W ∧ W.length = 1585 ∧ ones W = 1000) ∧
      (∀ x0, iterT 1585 x0 = x0 → oddCount 1585 x0 = 1000 →
        (∀ i j, i < j → j < 1585 → iterT i x0 ≠ iterT j x0) →
        InFamilyB 1585 1000 12 1 (parityWord 1585 x0) → False)) ∧
    ((3 ^ 6000 < 2 ^ 9510 ∧ 2 ^ 9510 < 2 * 3 ^ 6000) ∧
      (let W := triDeltaWord 9510 6000 12 1 [];
        InFamilyB 9510 6000 48 28 W ∧ W.length = 9510 ∧ ones W = 6000 ∧
          6000 ^ 3 ≤ 2500 * (deltaCyc 9510 6000 W) ^ 2) ∧
      (∀ x0, iterT 9510 x0 = x0 → oddCount 9510 x0 = 6000 →
        (∀ i j, i < j → j < 9510 → iterT i x0 ≠ iterT j x0) →
        InFamilyB 9510 6000 48 28 (parityWord 9510 x0) → False)) ∧
    -- 2. Large-N F = 1 anchors (2 * 3^r ≤ 2^N):
    (2 * 3 ^ 130 ≤ 2 ^ 211 ∧
      (∃ W, InFamilyB 211 130 8 1 W ∧ W.length = 211 ∧ ones W = 130) ∧
      (∀ x0, iterT 211 x0 = x0 → oddCount 211 x0 = 130 →
        (∀ i j, i < j → j < 211 → iterT i x0 ≠ iterT j x0) →
        InFamilyB 211 130 8 1 (parityWord 211 x0) → False)) ∧
    (2 * 3 ^ 150 ≤ 2 ^ 240 ∧
      (∃ W, InFamilyB 240 150 8 1 W ∧ W.length = 240 ∧ ones W = 150) ∧
      (∀ x0, iterT 240 x0 = x0 → oddCount 240 x0 = 150 →
        (∀ i j, i < j → j < 240 → iterT i x0 ≠ iterT j x0) →
        InFamilyB 240 150 8 1 (parityWord 240 x0) → False)) ∧
    (2 * 3 ^ 235 ≤ 2 ^ 380 ∧
      (∃ W, InFamilyB 380 235 12 1 W ∧ W.length = 380 ∧ ones W = 235) ∧
      (∀ x0, iterT 380 x0 = x0 → oddCount 380 x0 = 235 →
        (∀ i j, i < j → j < 380 → iterT i x0 ≠ iterT j x0) →
        InFamilyB 380 235 12 1 (parityWord 380 x0) → False)) ∧
    (2 * 3 ^ 400 ≤ 2 ^ 640 ∧
      (∃ W, InFamilyB 640 400 12 1 W ∧ W.length = 640 ∧ ones W = 400) ∧
      (∀ x0, iterT 640 x0 = x0 → oddCount 640 x0 = 400 →
        (∀ i j, i < j → j < 640 → iterT i x0 ≠ iterT j x0) →
        InFamilyB 640 400 12 1 (parityWord 640 x0) → False)) ∧
    (2 * 3 ^ 1000 ≤ 2 ^ 1600 ∧
      (∃ W, InFamilyB 1600 1000 12 1 W ∧ W.length = 1600 ∧ ones W = 1000) ∧
      (∀ x0, iterT 1600 x0 = x0 → oddCount 1600 x0 = 1000 →
        (∀ i j, i < j → j < 1600 → iterT i x0 ≠ iterT j x0) →
        InFamilyB 1600 1000 12 1 (parityWord 1600 x0) → False)) ∧
    -- 3. Tier-2 large-N anchor (2000, 1260):
    (2 * 3 ^ 1260 ≤ 2 ^ 2000 ∧
      (∃ W, InFamilyB 2000 1260 4 1 W ∧ W.length = 2000 ∧ ones W = 1260) ∧
      (Log23IrrationalityMeasure 14 458 →
        ∀ x0, iterT 2000 x0 = x0 → oddCount 2000 x0 = 1260 →
          (∀ i j, i < j → j < 2000 → iterT i x0 ≠ iterT j x0) →
          InFamilyB 2000 1260 4 1 (parityWord 2000 x0) → False)) := by
  refine ⟨⟨?_, exists_unifFamilyB_s21f 238 150 4 (by decide) (by decide) (by decide), ?_⟩,
    ⟨anchor_B_373_235_s21f.1, exists_unifFamilyB_s21f 373 235 4 (by decide) (by decide) (by decide), anchor_B_373_235_s21f.2⟩,
    ⟨anchor_B_634_400_s21f.1, exists_unifFamilyB_s21f 634 400 8 (by decide) (by decide) (by decide), anchor_B_634_400_s21f.2⟩,
    ⟨anchor_1585_1000_s21f, exists_unifFamilyB_s21f 1585 1000 12 (by decide) (by decide) (by decide), ?_⟩,
    ⟨anchor_9510_6000_s21f, anchor_B_tri_9510_s21f, ?_⟩,
    ⟨?_, exists_unifFamilyB_s21f 211 130 8 (by decide) (by decide) (by decide), ?_⟩,
    ⟨?_, exists_unifFamilyB_s21f 240 150 8 (by decide) (by decide) (by decide), ?_⟩,
    ⟨anchor_B_380_235_s21f.1, exists_unifFamilyB_s21f 380 235 12 (by decide) (by decide) (by decide), anchor_B_380_235_s21f.2⟩,
    ⟨anchor_B_640_400_s21f.1, exists_unifFamilyB_s21f 640 400 12 (by decide) (by decide) (by decide), anchor_B_640_400_s21f.2⟩,
    ⟨anchor_1600_1000_s21f, exists_unifFamilyB_s21f 1600 1000 12 (by decide) (by decide) (by decide), ?_⟩,
    ⟨anchor_2000_1260_s21f, exists_unifFamilyB_s21f 2000 1260 4 (by decide) (by decide) (by decide), ?_⟩⟩
  · rw [← fastPow_eq_s21f 3 150 (by decide), ← fastPow_eq_s21f 2 238 (by decide)]; decide
  · intro x0 hc ho hp hf
    have hL : (F_tier1_pw 150 + 1) * 150 * 3 ^ (1 + 1) < 2 ^ (20 + 1) := by
      have hF : F_tier1_pw 150 = 978 := by decide
      rw [hF]; decide
    exact (theorem_familyB_cde_unconditional_below 238 150 4 1 20 x0 (by decide) (by decide) (by decide)
      hc ho hp hf).2.1 (by decide) (by decide) hL
  · intro x0 hc ho hp hf
    exact (theorem_familyB_cde_unconditional_below 1585 1000 12 1 46 x0 (by decide) (by decide) (by decide)
      hc ho hp hf).1 (Or.inr (by decide)) (by decide) (by decide)
  · intro x0 hc ho hp hf
    exact (theorem_familyB_cde_unconditional_below 9510 6000 48 28 91 x0 (by decide) (by decide) (by decide)
      hc ho hp hf).1 (Or.inr (by decide)) (by decide) (by decide)
  · rw [← fastPow_eq_s21f 3 130 (by decide), ← fastPow_eq_s21f 2 211 (by decide)]; decide
  · intro x0 hc ho hp hf
    exact (theorem_familyB_cde_unconditional_below 211 130 8 1 11 x0 (by decide) (by decide) (by decide)
      hc ho hp hf).2.2 (by rw [← fastPow_eq_s21f 3 130 (by decide), ← fastPow_eq_s21f 2 211 (by decide)]; decide)
      (by decide) (by decide)
  · rw [← fastPow_eq_s21f 3 150 (by decide), ← fastPow_eq_s21f 2 240 (by decide)]; decide
  · intro x0 hc ho hp hf
    exact (theorem_familyB_cde_unconditional_below 240 150 8 1 11 x0 (by decide) (by decide) (by decide)
      hc ho hp hf).2.2 (by rw [← fastPow_eq_s21f 3 150 (by decide), ← fastPow_eq_s21f 2 240 (by decide)]; decide)
      (by decide) (by decide)
  · intro x0 hc ho hp hf
    exact (theorem_familyB_cde_unconditional_below 1600 1000 12 1 14 x0 (by decide) (by decide) (by decide)
      hc ho hp hf).2.2 anchor_1600_1000_s21f (by decide) (by decide)
  · intro hlog x0 hc ho hp hf
    exact theorem_familyB_cde_exclusion hlog 2000 1260 4 1 176 x0 (by decide) (by decide) (by decide)
      hc ho hp hf (by decide) (by decide)

/-! ## Section 5: No-Go #32 — Capability Ceiling, Counting Sparsity, & Z/2-Rational Witnesses (`S21-Omega-NoGo32`) -/

/-- Binomial coefficient `C(n, k)` in pure `Init` `Nat`. -/
def binCoeff : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => binCoeff n k + binCoeff n (k + 1)

private theorem binCoeff_zero_s21f (n : Nat) : binCoeff n 0 = 1 := by
  cases n <;> rfl

private theorem binCoeff_of_lt_s21f (n k : Nat) (h : n < k) : binCoeff n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [binCoeff, ih k' (by omega), ih (k' + 1) (by omega)]

private theorem binCoeff_self_s21f (n : Nat) : binCoeff n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [binCoeff, ih, binCoeff_of_lt_s21f n (n + 1) (Nat.lt_succ_self n)]

private theorem binCoeff_one_s21f (n : Nat) : binCoeff n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [binCoeff, binCoeff_zero_s21f, ih]
    omega

private theorem binCoeff_succ_step_s21f (n k : Nat) (hkn : k < n) :
    (k + 1) * binCoeff n (k + 1) = (n - k) * binCoeff n k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero =>
      rw [show (0 : Nat) + 1 = 1 from rfl]
      simp only [binCoeff_zero_s21f, binCoeff_one_s21f]
      omega
    | succ j =>
      have hj_lt : j < n := by omega
      have h1 := ih j hj_lt
      have h2 : (j + 2) * binCoeff n (j + 2) = (n - (j + 1)) * binCoeff n (j + 1) := by
        by_cases hj1 : j + 1 < n
        · exact ih (j + 1) hj1
        · have heq : j + 1 = n := by omega
          rw [show j + 2 = n + 1 from by omega, heq,
            binCoeff_of_lt_s21f n (n + 1) (Nat.lt_succ_self n), binCoeff_self_s21f]
          simp
      simp only [binCoeff]
      have ha1 : (j + 1 + 1) * (binCoeff n (j + 1) + binCoeff n (j + 1 + 1)) =
          (j + 1) * binCoeff n (j + 1) + binCoeff n (j + 1) + (j + 2) * binCoeff n (j + 2) := by
        rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]
      have ha2 : (n + 1 - (j + 1)) * (binCoeff n j + binCoeff n (j + 1)) =
          (n - j) * binCoeff n j + (n - j) * binCoeff n (j + 1) := by
        have : n + 1 - (j + 1) = n - j := by omega
        rw [this, Nat.mul_add]
      rw [ha1, ha2, h1, h2]
      have hcoef : binCoeff n (j + 1) + (n - (j + 1)) * binCoeff n (j + 1) =
          (n - j) * binCoeff n (j + 1) := by
        have hsub : n - j = 1 + (n - (j + 1)) := by omega
        conv => rhs; rw [hsub, Nat.add_mul, Nat.one_mul]
      omega

private theorem list_sum_append_s21f (l1 l2 : List Nat) : (l1 ++ l2).sum = l1.sum + l2.sum := by
  induction l1 with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

private theorem list_sum_singleton_s21f (x : Nat) : [x].sum = x := by simp

private theorem list_sum_range_succ_zero_s21f (m : Nat) (f : Nat → Nat) :
    ((List.range (m + 1)).map f).sum = f 0 + ((List.range m).map fun k => f (k + 1)).sum := by
  induction m with
  | zero => rw [show List.range 1 = [0] from rfl]; simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, list_sum_append_s21f, list_sum_singleton_s21f, ih]
    conv => rhs; rw [List.range_succ, List.map_append, List.map_singleton, list_sum_append_s21f, list_sum_singleton_s21f]
    omega

private theorem list_sum_mul_left_s21f (m c : Nat) (f : Nat → Nat) :
    ((List.range m).map fun k => c * f k).sum = c * ((List.range m).map f).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.range_succ, List.map_append, List.map_singleton, list_sum_append_s21f, list_sum_singleton_s21f,
      ih, Nat.mul_add]

private theorem list_sum_add_s21f (m : Nat) (f g : Nat → Nat) :
    ((List.range m).map fun k => f k + g k).sum =
      ((List.range m).map f).sum + ((List.range m).map g).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.range_succ, List.map_append, List.map_singleton, list_sum_append_s21f, list_sum_singleton_s21f, ih]
    omega

private theorem list_sum_range_le_s21f (m B : Nat) (f : Nat → Nat) (hf : ∀ k < m, f k ≤ B) :
    ((List.range m).map f).sum ≤ m * B := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, list_sum_append_s21f, list_sum_singleton_s21f]
    have h1 := ih (fun k hk => hf k (Nat.lt_succ_of_lt hk))
    have h2 := hf m (Nat.lt_succ_self m)
    rw [Nat.add_mul, Nat.one_mul]
    omega

private def binSum_s21f (n a b : Nat) : Nat :=
  ((List.range (n + 1)).map fun k => binCoeff n k * a ^ k * b ^ (n - k)).sum

private theorem binSum_eq_pow_s21f (n a b : Nat) : binSum_s21f n a b = (a + b) ^ n := by
  induction n with
  | zero => rw [binSum_s21f, show List.range 1 = [0] from rfl]; simp [binCoeff]
  | succ n ih =>
    dsimp [binSum_s21f] at ih ⊢
    rw [list_sum_range_succ_zero_s21f (n + 1)]
    have h0 : binCoeff (n + 1) 0 * a ^ 0 * b ^ (n + 1 - 0) =
        b * (binCoeff n 0 * a ^ 0 * b ^ (n - 0)) := by
      simp only [binCoeff_zero_s21f, Nat.pow_zero, Nat.one_mul, Nat.sub_zero, Nat.pow_succ]
      ac_rfl
    have hsplit : ((List.range (n + 1)).map fun k =>
        binCoeff (n + 1) (k + 1) * a ^ (k + 1) * b ^ (n + 1 - (k + 1))).sum =
        ((List.range (n + 1)).map fun k =>
          a * (binCoeff n k * a ^ k * b ^ (n - k)) +
          b * (binCoeff n (k + 1) * a ^ (k + 1) * b ^ (n - (k + 1)))).sum := by
      congr 1
      apply List.map_congr_left
      intro k hk
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
      simp only [binCoeff]
      have ha1 : binCoeff n k * a ^ (k + 1) * b ^ (n + 1 - (k + 1)) =
          a * (binCoeff n k * a ^ k * b ^ (n - k)) := by
        have hs : n + 1 - (k + 1) = n - k := by omega
        rw [hs, Nat.pow_succ a k]
        ac_rfl
      have ha2 : binCoeff n (k + 1) * a ^ (k + 1) * b ^ (n + 1 - (k + 1)) =
          b * (binCoeff n (k + 1) * a ^ (k + 1) * b ^ (n - (k + 1))) := by
        by_cases hkn : k = n
        · rw [hkn, binCoeff_of_lt_s21f n (n + 1) (Nat.lt_succ_self n)]
          simp
        · have hsub : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
          rw [hsub, Nat.pow_succ b (n - (k + 1))]
          ac_rfl
      rw [Nat.add_mul, Nat.add_mul, ha1, ha2]
    rw [h0, hsplit, list_sum_add_s21f, list_sum_mul_left_s21f, list_sum_mul_left_s21f, ih]
    have hshift : b * (binCoeff n 0 * a ^ 0 * b ^ (n - 0)) +
        b * ((List.range (n + 1)).map fun k => binCoeff n (k + 1) * a ^ (k + 1) * b ^ (n - (k + 1))).sum =
        b * (a + b) ^ n := by
      rw [← Nat.mul_add]
      congr 1
      have htail : ((List.range (n + 1)).map fun k => binCoeff n (k + 1) * a ^ (k + 1) * b ^ (n - (k + 1))).sum =
          ((List.range n).map fun k => binCoeff n (k + 1) * a ^ (k + 1) * b ^ (n - (k + 1))).sum := by
        rw [List.range_succ, List.map_append, List.map_singleton, list_sum_append_s21f, list_sum_singleton_s21f,
          binCoeff_of_lt_s21f n (n + 1) (Nat.lt_succ_self n)]
        simp
      rw [htail]
      conv => rhs; rw [← ih, list_sum_range_succ_zero_s21f n]
    rw [← Nat.add_assoc, Nat.add_comm (b * (binCoeff n 0 * a ^ 0 * b ^ (n - 0))), Nat.add_assoc,
      hshift, Nat.pow_succ (a + b) n, Nat.mul_comm ((a + b) ^ n) (a + b), Nat.add_mul]

private theorem binTerm_step_s21f (N r k : Nat) (hrN : r < N) (hk : k < N) :
    (k + 1) * (N - r) * (binCoeff N (k + 1) * r ^ (k + 1) * (N - r) ^ (N - (k + 1))) =
      (N - k) * r * (binCoeff N k * r ^ k * (N - r) ^ (N - k)) := by
  have _ := hrN
  have hbc := binCoeff_succ_step_s21f N k hk
  have hsub : N - k = (N - (k + 1)) + 1 := by omega
  have hl : (k + 1) * (N - r) * (binCoeff N (k + 1) * r ^ (k + 1) * (N - r) ^ (N - (k + 1))) =
      ((k + 1) * binCoeff N (k + 1)) * r ^ (k + 1) * (N - r) ^ (N - k) := by
    rw [hsub, Nat.pow_succ (N - r) (N - (k + 1))]
    ac_rfl
  have hrhs : (N - k) * r * (binCoeff N k * r ^ k * (N - r) ^ (N - k)) =
      ((N - k) * binCoeff N k) * r ^ (k + 1) * (N - r) ^ (N - k) := by
    rw [Nat.pow_succ r k]
    ac_rfl
  rw [hl, hrhs, hbc]

private theorem binTerm_le_peak_s21f (N r k : Nat) (hr : 1 ≤ r) (hrN : r < N) (hk : k ≤ N) :
    binCoeff N k * r ^ k * (N - r) ^ (N - k) ≤ binCoeff N r * r ^ r * (N - r) ^ (N - r) := by
  have _ := hr
  let T := fun j => binCoeff N j * r ^ j * (N - r) ^ (N - j)
  change T k ≤ T r
  by_cases hkr : k ≤ r
  · have hup : ∀ j, j < r → T j ≤ T (j + 1) := by
      intro j hj
      have hjN : j < N := Nat.lt_trans hj hrN
      have hst := binTerm_step_s21f N r j hrN hjN
      have hc1 : (j + 1) * (N - r) ≤ r * (N - r) := Nat.mul_le_mul_right (N - r) hj
      have hc2 : r * (N - r) ≤ (N - j) * r := by
        rw [Nat.mul_comm r (N - r)]
        exact Nat.mul_le_mul_right r (by omega)
      have hmul : (j + 1) * (N - r) * T j ≤ (j + 1) * (N - r) * T (j + 1) := by
        calc (j + 1) * (N - r) * T j ≤ (N - j) * r * T j := Nat.mul_le_mul_right _ (Nat.le_trans hc1 hc2)
          _ = (j + 1) * (N - r) * T (j + 1) := hst.symm
      exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (Nat.succ_pos j) (by omega))
    have hgen : ∀ d, k + d ≤ r → T k ≤ T (k + d) := by
      intro d
      induction d with
      | zero => intro _; exact Nat.le_refl _
      | succ d ih =>
        intro hd
        exact Nat.le_trans (ih (by omega)) (hup (k + d) (by omega))
    have h := hgen (r - k) (by omega)
    rwa [show k + (r - k) = r from by omega] at h
  · have hdown : ∀ j, r ≤ j → j < N → T (j + 1) ≤ T j := by
      intro j hj hjN
      have hst := binTerm_step_s21f N r j hrN hjN
      have hc1 : (N - j) * r ≤ (N - r) * r := Nat.mul_le_mul_right r (by omega)
      have hc2 : (N - r) * r ≤ (j + 1) * (N - r) := by
        rw [Nat.mul_comm (N - r) r]
        exact Nat.mul_le_mul_right (N - r) (by omega)
      have hmul : (j + 1) * (N - r) * T (j + 1) ≤ (j + 1) * (N - r) * T j := by
        calc (j + 1) * (N - r) * T (j + 1) = (N - j) * r * T j := hst
          _ ≤ (j + 1) * (N - r) * T j := Nat.mul_le_mul_right _ (Nat.le_trans hc1 hc2)
      exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (Nat.succ_pos j) (by omega))
    have hgen : ∀ d, r + d ≤ N → T (r + d) ≤ T r := by
      intro d
      induction d with
      | zero => intro _; exact Nat.le_refl _
      | succ d ih =>
        intro hd
        exact Nat.le_trans (hdown (r + d) (by omega) (by omega)) (ih (by omega))
    have h := hgen (k - r) (by omega)
    rwa [show r + (k - r) = k from by omega] at h

private theorem pow_le_binom_peak_s21f (N r : Nat) (hr : 1 ≤ r) (hrN : r < N) :
    N ^ N ≤ (N + 1) * binCoeff N r * r ^ r * (N - r) ^ (N - r) := by
  have hsum : N ^ N = binSum_s21f N r (N - r) := by
    rw [binSum_eq_pow_s21f, Nat.add_sub_of_le (Nat.le_of_lt hrN)]
  rw [hsum]
  dsimp [binSum_s21f]
  have hle := list_sum_range_le_s21f (N + 1) (binCoeff N r * r ^ r * (N - r) ^ (N - r))
    (fun k => binCoeff N k * r ^ k * (N - r) ^ (N - k))
    (fun k hk => binTerm_le_peak_s21f N r k hr hrN (Nat.lt_succ_iff.mp hk))
  simpa only [Nat.mul_assoc] using hle

/-- Binary bit-length of `n`: smallest `k` with `n < 2 ^ k` (`0` at `0`). -/
def bitLen_s21f : Nat → Nat
  | 0 => 0
  | n + 1 => bitLen_s21f ((n + 1) / 2) + 1
termination_by n => n
decreasing_by omega

/-- Ceiling base-2 logarithm `⌈log₂ N⌉` for `N ≥ 1` (`bitLen_s21f (N - 1)`). -/
def ceilLog2 (N : Nat) : Nat := bitLen_s21f (N - 1)

private theorem lt_pow_bitLen_s21f (n : Nat) : n < 2 ^ bitLen_s21f n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [bitLen_s21f]; decide
    | succ m =>
      have hdiv_lt : (m + 1) / 2 < m + 1 := by omega
      have ih1 := ih ((m + 1) / 2) hdiv_lt
      have hdm := Nat.div_add_mod (m + 1) 2
      have hmod := Nat.mod_lt (m + 1) (by decide : 0 < 2)
      have hstep : bitLen_s21f (m + 1) = bitLen_s21f ((m + 1) / 2) + 1 := by rw [bitLen_s21f]
      rw [hstep, Nat.pow_succ, Nat.mul_comm _ 2]
      omega

private theorem pow_bitLen_sub_le_s21f (n : Nat) (hn : 1 ≤ n) : 2 ^ (bitLen_s21f n - 1) ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => omega
    | succ m =>
      by_cases hm0 : m = 0
      · subst hm0; rw [bitLen_s21f, bitLen_s21f]; decide
      · have hdiv_pos : 1 ≤ (m + 1) / 2 := by omega
        have hdiv_lt : (m + 1) / 2 < m + 1 := by omega
        have ih1 := ih ((m + 1) / 2) hdiv_lt hdiv_pos
        have hstep : bitLen_s21f (m + 1) = bitLen_s21f ((m + 1) / 2) + 1 := by rw [bitLen_s21f]
        have hpos_bl : 1 ≤ bitLen_s21f ((m + 1) / 2) := by
          cases h : (m + 1) / 2 with
          | zero => omega
          | succ k => rw [bitLen_s21f]; omega
        rw [hstep, show bitLen_s21f ((m + 1) / 2) + 1 - 1 = (bitLen_s21f ((m + 1) / 2) - 1) + 1 from by omega,
          Nat.pow_succ, Nat.mul_comm _ 2]
        have hdm := Nat.div_add_mod (m + 1) 2
        omega

private theorem le_pow_ceilLog2_s21f (N : Nat) (hN : 1 ≤ N) : N ≤ 2 ^ ceilLog2 N := by
  have h := lt_pow_bitLen_s21f (N - 1)
  change N - 1 < 2 ^ ceilLog2 N at h
  omega

private theorem pow_ceilLog2_sub_lt_s21f (N : Nat) (hN : 2 ≤ N) : 2 ^ (ceilLog2 N - 1) < N := by
  have h := pow_bitLen_sub_le_s21f (N - 1) (by omega)
  change 2 ^ (ceilLog2 N - 1) ≤ N - 1 at h
  omega

/-- **Theorem O1 (`cde_capability_ceiling_param_B`, No-Go #32, Tier 1, `(c)`)**:
    Pure-`Nat` capability ceiling parameterized by `B : Nat` (no Tier 5 axiom in Lean).
    For any primitive integer `T`-cycle (`N ≥ 2`, `1 ≤ r < N`) satisfying `2^N ≤ B * (2^N - 3^r)`:
    1) **Relaxed CDE ceiling (`theorem_CDE_param` at `F = B`)**:
       `B * r * 3^(deficitMinus (parityWord N x0)) < 2^L → cycComplexity (parityWord N x0) L = N`;
    2) **Unrelaxed factor-2 cycle ceiling**:
       `B * r * 3^(deficitMinus (parityWord N x0)) < 2^(L + 1) → cycComplexity (parityWord N x0) L = N`. -/
theorem cde_capability_ceiling_param_B (N r B L : Nat) (x0 : Nat)
    (hN : 2 ≤ N) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hprim : ∀ i j, i < j → j < N → iterT i x0 ≠ iterT j x0)
    (hB : 2 ^ N ≤ B * (2 ^ N - 3 ^ r)) :
    (B * r * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ L →
      cycComplexity (parityWord N x0) L = N) ∧
    (B * r * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ (L + 1) →
      cycComplexity (parityWord N x0) L = N) := by
  have hN1 : 1 ≤ N := by omega
  have hpowN : 2 ^ N = 2 * 2 ^ (N - 1) := by
    have : N = (N - 1) + 1 := by omega
    conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
  have hB_half : 2 ^ (N - 1) ≤ B * (2 ^ N - 3 ^ r) := by
    have : 2 ^ (N - 1) ≤ 2 ^ N := by omega
    exact Nat.le_trans this hB
  refine ⟨fun hL => theorem_CDE_param N r x0 B L hN hr hrN hcyc hodd hprim hB_half hL, fun hL2 => ?_⟩
  let W := parityWord N x0
  have hW_len : W.length = N := parityWord_length N x0
  have hW_ones : ones W = r := by dsimp [W]; rw [ones_parityWord, hodd]
  have h3lt2 : 3 ^ r < 2 ^ N := hodd ▸ cycle_growth_bound hcyc (hodd ▸ hr)
  have hle_N : cycComplexity W L ≤ N := by
    have := cycComplexity_le_length W L; rwa [hW_len] at this
  apply Classical.byContradiction
  intro hne
  have hlt_N : cycComplexity W L < N := by dsimp [W] at hle_N hne ⊢; omega
  have hP : 2 ^ L ≤ cycleMax N x0 := lemma_P_pigeonhole N x0 hN1 hcyc hprim L hlt_N
  obtain ⟨jmax, _hjmax, hmax_eq⟩ := exists_iterT_eq_cycleMax_s21 N x0 hN1
  have hrot := (cycle_rotL_trajectory x0 N jmax hN1 hcyc).2
  rw [hodd, hmax_eq] at hrot
  have hC := lemma_C_deficit_bound W (by rw [hW_len]; exact hN1) (by rw [hW_len, hW_ones]; exact Nat.le_of_lt h3lt2) jmax
  rw [hW_len, hW_ones] at hC
  have hchain : 2 ^ (N - 1) * 2 ^ (L + 1) ≤ 2 ^ (N - 1) * (B * r * 3 ^ (deficitMinus W)) := by
    calc 2 ^ (N - 1) * 2 ^ (L + 1)
        = (2 * 2 ^ (N - 1)) * 2 ^ L := by rw [Nat.pow_succ]; ac_rfl
      _ = 2 ^ N * 2 ^ L := by rw [hpowN]
      _ ≤ (B * (2 ^ N - 3 ^ r)) * 2 ^ L := Nat.mul_le_mul_right _ hB
      _ = B * ((2 ^ N - 3 ^ r) * 2 ^ L) := by ac_rfl
      _ ≤ B * ((2 ^ N - 3 ^ r) * cycleMax N x0) := Nat.mul_le_mul_left B (Nat.mul_le_mul_left _ hP)
      _ = B * wordC (rotL jmax W) := by rw [hrot]
      _ ≤ B * (r * 2 ^ (N - 1) * 3 ^ (deficitMinus W)) := Nat.mul_le_mul_left B hC
      _ = 2 ^ (N - 1) * (B * r * 3 ^ (deficitMinus W)) := by ac_rfl
  have hle_L := Nat.le_of_mul_le_mul_left hchain (Nat.pow_pos (by decide))
  dsimp [W] at hle_L
  omega

private def upperPairs_s21f : Nat → List (Nat × Nat)
  | 0 => []
  | n + 1 => upperPairs_s21f n ++ (List.range n).map fun i => (i, n)

private theorem upperPairs_length_s21f (n : Nat) :
    (upperPairs_s21f n).length = n * (n - 1) / 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [upperPairs_s21f, List.length_append, List.length_map, List.length_range, ih]
    have hmul : (n + 1) * n = n * (n - 1) + 2 * n := by
      cases n with
      | zero => rfl
      | succ m =>
        rw [show m + 1 - 1 = m from rfl, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.add_mul, Nat.one_mul]
        omega
    rw [show n + 1 - 1 = n from rfl, hmul, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

private theorem mem_upperPairs_iff_s21f (n t1 t2 : Nat) :
    (t1, t2) ∈ upperPairs_s21f n ↔ t1 < t2 ∧ t2 < n := by
  induction n with
  | zero => simp [upperPairs_s21f]
  | succ n ih =>
    simp only [upperPairs_s21f, List.mem_append, List.mem_map, List.mem_range, ih]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨i, hi, heq⟩)
      · exact ⟨h1, Nat.lt_succ_of_lt h2⟩
      · rcases heq with ⟨rfl, rfl⟩; exact ⟨hi, Nat.lt_succ_self _⟩
    · rintro ⟨h12, h2n⟩
      by_cases h2 : t2 < n
      · exact Or.inl ⟨h12, h2⟩
      · have heq : t2 = n := by omega
        subst heq
        exact Or.inr ⟨t1, h12, rfl⟩

private def destIdx_s21f (L d : Nat) : Nat → Nat → Nat
  | 0, j => if L ≤ j then j - L else 0
  | fuel + 1, j => if j < L then destIdx_s21f L d fuel (j + d) else j - L

private theorem destIdx_lt_s21f (N L d fuel j : Nat) (hd : 1 ≤ d) (hL : d + L ≤ N)
    (hj : j < N) (hf : j < L → L ≤ j + fuel) :
    destIdx_s21f L d fuel j < N - L := by
  induction fuel generalizing j with
  | zero =>
    have hLj : L ≤ j := by
      by_cases h : j < L
      · have := hf h; omega
      · omega
    simp only [destIdx_s21f, hLj, ↓reduceIte]
    omega
  | succ fuel ih =>
    by_cases h : j < L
    · simp only [destIdx_s21f, h, ↓reduceIte]
      exact ih (j + d) (by omega) (fun _ => by have := hf h; omega)
    · simp only [destIdx_s21f, h, ↓reduceIte]
      omega

private theorem destIdx_ge_s21f (L d fuel j : Nat) (hLj : L ≤ j) :
    destIdx_s21f L d fuel j = j - L := by
  cases fuel with
  | zero => simp [destIdx_s21f, hLj]
  | succ f =>
    have hnot : ¬ (j < L) := by omega
    simp [destIdx_s21f, hnot]

private theorem destIdx_reconstruct_s21f (W' : List Bool) (N L d fuel j : Nat)
    (hN : W'.length = N) (hd : 1 ≤ d) (hL : d + L ≤ N)
    (hper : W'.take L = (rotL d W').take L)
    (hj : j < N) (hf : j < L → L ≤ j + fuel) :
    W'[j]'(by rw [hN]; exact hj) = (W'.drop L)[destIdx_s21f L d fuel j]?.getD false := by
  induction fuel generalizing j with
  | zero =>
    have hLj : L ≤ j := by
      by_cases h : j < L
      · have := hf h; omega
      · omega
    simp only [destIdx_s21f, hLj, ↓reduceIte]
    have hlt_drop : j - L < (W'.drop L).length := by rw [List.length_drop, hN]; omega
    rw [List.getElem?_eq_getElem hlt_drop, Option.getD_some, List.getElem_drop]
    congr 1; omega
  | succ fuel ih =>
    by_cases h : j < L
    · simp only [destIdx_s21f, h, ↓reduceIte]
      have h1 : W'[j]'(by rw [hN]; exact hj) = (W'.take L)[j]'(by rw [List.length_take, hN]; omega) := by
        rw [List.getElem_take]
      have h2 : ((rotL d W').take L)[j]'(by rw [List.length_take, rotL_length, hN]; omega) =
          (rotL d W')[j]'(by rw [rotL_length, hN]; exact hj) := by
        rw [List.getElem_take]
      have h3 : (rotL d W')[j]'(by rw [rotL_length, hN]; exact hj) =
          W'[(d + j) % W'.length]'(Nat.mod_lt _ (by rw [hN]; omega)) :=
        rotL_getElem d W' j (by rw [rotL_length, hN]; exact hj)
      have hmod : (j + d) % W'.length = j + d := by rw [hN]; exact Nat.mod_eq_of_lt (by omega)
      have heq_take : W'[j]'(by rw [hN]; exact hj) = W'[j + d]'(by rw [hN]; omega) := by
        rw [h1]
        have ht : (W'.take L)[j]'(by rw [List.length_take, hN]; omega) =
            ((rotL d W').take L)[j]'(by rw [List.length_take, rotL_length, hN]; omega) := by
          congr 1
        rw [ht, h2, h3, Nat.add_comm d j]
        congr 1
      rw [heq_take]
      exact ih (j + d) (by omega) (fun _ => by have := hf h; omega)
    · simp only [destIdx_s21f, h, ↓reduceIte]
      have hlt_drop : j - L < (W'.drop L).length := by rw [List.length_drop, hN]; omega
      rw [List.getElem?_eq_getElem hlt_drop, Option.getD_some, List.getElem_drop]
      congr 1; omega

private def reconstructPairWord_s21f (N L : Nat) (p : Nat × Nat) (x : List Bool) : List Bool :=
  let diff := p.2 - p.1
  let d := if 2 * diff ≤ N then diff else N - diff
  let s := if 2 * diff ≤ N then p.1 else p.2
  let s' := (N - s % N) % N
  rotL s' ((List.range N).map fun j => x[destIdx_s21f L d L j]?.getD false)

private theorem dup_imp_reconstruct_s21f (W : List Bool) (N L : Nat)
    (hN : W.length = N) (hL1 : 1 ≤ L) (h2L : 2 * L ≤ N)
    (hlt : cycComplexity W L < N) :
    ∃ p ∈ upperPairs_s21f N, ∃ x ∈ allBoolLists (N - L),
      W = reconstructPairWord_s21f N L p x ∧
      (let d := if 2 * (p.2 - p.1) ≤ N then p.2 - p.1 else N - (p.2 - p.1);
       1 ≤ d ∧ d + L ≤ N) := by
  have _ := hL1
  have hlt' : cycComplexity W L < W.length := by rw [hN]; exact hlt
  obtain ⟨t1, t2, ht12, ht2N, hwin⟩ := cycComplexity_lt_imp_dup W L hlt'
  rw [hN] at ht2N
  have hp_mem : (t1, t2) ∈ upperPairs_s21f N := (mem_upperPairs_iff_s21f N t1 t2).mpr ⟨ht12, ht2N⟩
  let diff := t2 - t1
  let d := if 2 * diff ≤ N then diff else N - diff
  let s := if 2 * diff ≤ N then t1 else t2
  let W' := rotL s W
  let x := W'.drop L
  have hd1 : 1 ≤ d := by dsimp [d, diff]; by_cases h : 2 * (t2 - t1) ≤ N <;> simp only [h, ↓reduceIte] <;> omega
  have hdL : d + L ≤ N := by
    dsimp [d, diff]; by_cases h : 2 * (t2 - t1) ≤ N <;> simp only [h, ↓reduceIte] <;> omega
  have hW'_len : W'.length = N := by rw [rotL_length, hN]
  have hx_len : x.length = N - L := by dsimp [x]; rw [List.length_drop, hW'_len]
  have hx_mem : x ∈ allBoolLists (N - L) := (allBoolLists_mem_iff (N - L) x).mpr hx_len
  have hper : W'.take L = (rotL d W').take L := by
    have hwin1 : cyclicWindow W L t1 = (rotL t1 W).take L := rfl
    have hwin2 : cyclicWindow W L t2 = (rotL t2 W).take L := rfl
    rw [hwin1, hwin2] at hwin
    dsimp [W']
    rw [rotL_add, ← rotL_mod (s + d) W]
    by_cases h : 2 * diff ≤ N
    · have hs : s = t1 := if_pos h
      have hd : d = t2 - t1 := if_pos h
      have hsd : (s + d) % W.length = t2 := by
        rw [hs, hd, show t1 + (t2 - t1) = t2 from by omega, hN]; exact Nat.mod_eq_of_lt ht2N
      rw [hsd, hs, hwin]
    · have hs : s = t2 := if_neg h
      have hd : d = N - (t2 - t1) := if_neg h
      have hsd : (s + d) % W.length = t1 := by
        rw [hs, hd, hN, show t2 + (N - (t2 - t1)) = t1 + N from by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hsd, hs, hwin]
  have hW'_eq : W' = (List.range N).map fun j => x[destIdx_s21f L d L j]?.getD false := by
    apply List.ext_getElem
    · rw [hW'_len, List.length_map, List.length_range]
    · intro j hj1 hj2
      rw [hW'_len] at hj1
      rw [List.getElem_map, List.getElem_range]
      exact destIdx_reconstruct_s21f W' N L d L j hW'_len hd1 hdL hper hj1 (fun _ => by omega)
  have hW_inv : W = rotL ((N - s % N) % N) W' := by
    let s' := (N - s % N) % N
    have hNpos : 0 < W.length := by rw [hN]; omega
    have hmod : (s + s') % W.length = 0 := by
      have hdiv := Nat.div_add_mod s N
      have hmod_lt := Nat.mod_lt s (by omega : 0 < N)
      by_cases hs0 : s % N = 0
      · have hs' : s' = 0 := by dsimp [s']; rw [hs0]; simp
        rw [hN, hs', Nat.add_zero]; exact hs0
      · have hs' : s' = N - s % N := by dsimp [s']; exact Nat.mod_eq_of_lt (by omega)
        rw [hN, hs']
        have hdm : s + (N - s % N) = (s / N + 1) * N := by
          rw [Nat.mul_comm (s / N + 1) N, Nat.mul_add, Nat.mul_one]; omega
        rw [hdm, Nat.mul_mod_left]
    dsimp [W']
    rw [rotL_add, ← rotL_mod (s + s') W, hmod, rotL_zero]
  refine ⟨(t1, t2), hp_mem, x, hx_mem, ?_, ⟨hd1, hdL⟩⟩
  dsimp [reconstructPairWord_s21f, d, s, diff]
  rw [← hW'_eq, ← hW_inv]

private theorem flatMap_length_bound_s21f {α β : Type _} (xs : List α) (f : α → List β) (B : Nat)
    (hB : ∀ a ∈ xs, (f a).length ≤ B) :
    (xs.flatMap f).length ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := hB a (List.mem_cons_self _ _)
    have h2 := ih (fun z hz => hB z (List.mem_cons_of_mem _ hz))
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- **Theorem O2 (`cde_counting_bound_all`, No-Go #32, Tier 1, `(c)`)**:
    Universal counting upper bound (`1 ≤ L`, `2 * L ≤ N`):
    among all `2^N` binary words of length `N`, the number of words with `cycComplexity W L < N`
    is at most `(N * (N - 1) / 2) * 2^(N - L)`. -/
theorem cde_counting_bound_all (N L : Nat) (hL : 1 ≤ L) (h2L : 2 * L ≤ N) :
    let bad := (allBoolLists N).filter fun W => decide (cycComplexity W L < N)
    bad.Nodup ∧ (∀ W, W ∈ bad ↔ W.length = N ∧ cycComplexity W L < N) ∧
      bad.length ≤ (N * (N - 1) / 2) * 2 ^ (N - L) := by
  intro bad
  have hnd : bad.Nodup := (allBoolLists_nodup N).filter _
  have hmem : ∀ W, W ∈ bad ↔ W.length = N ∧ cycComplexity W L < N := by
    intro W
    simp only [bad, List.mem_filter, allBoolLists_mem_iff, decide_eq_true_eq]
  let cand := (upperPairs_s21f N).flatMap fun p =>
    (allBoolLists (N - L)).map (reconstructPairWord_s21f N L p)
  have hsub : ∀ W ∈ bad, W ∈ cand := by
    intro W hW
    obtain ⟨hWN, hWcyc⟩ := (hmem W).mp hW
    obtain ⟨p, hp, x, hx, hWeq, _⟩ := dup_imp_reconstruct_s21f W N L hWN hL h2L hWcyc
    apply List.mem_flatMap.mpr
    exact ⟨p, hp, List.mem_map.mpr ⟨x, hx, hWeq.symm⟩⟩
  have hle_cand := nodup_length_le_of_subset bad cand hnd hsub
  have hcand_len : cand.length ≤ (N * (N - 1) / 2) * 2 ^ (N - L) := by
    have h1 := flatMap_length_bound_s21f (upperPairs_s21f N)
      (fun p => (allBoolLists (N - L)).map (reconstructPairWord_s21f N L p))
      (2 ^ (N - L))
      (fun p _ => Nat.le_of_eq (by rw [List.length_map, allBoolLists_length]))
    rwa [upperPairs_length_s21f] at h1
  exact ⟨hnd, hmem, Nat.le_trans hle_cand hcand_len⟩

private def weightedSum_s21f : List Nat → List Bool → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | m :: ms, b :: bs => (if b then m else 0) + weightedSum_s21f ms bs

private theorem list_filter_map_len_s21f {α β : Type _} (xs : List α) (g : α → β) (p : β → Bool) :
    ((xs.map g).filter p).length = (xs.filter (fun x => p (g x))).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.filter_cons]
    cases h : p (g x) <;> simp [ih]

private def listProd_s21f : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd_s21f xs

private theorem weighted_count_prod_le_s21f (ms : List Nat) (a b : Nat) :
    ∀ r : Nat,
      ((allBoolLists ms.length).filter fun x => decide (weightedSum_s21f ms x = r)).length *
        a ^ r * b ^ (ms.sum - r) ≤
        listProd_s21f (ms.map fun m => a ^ m + b ^ m) := by
  induction ms with
  | nil =>
    intro r
    cases r with
    | zero => simp [allBoolLists, weightedSum_s21f, listProd_s21f]
    | succ r' => simp [allBoolLists, weightedSum_s21f, listProd_s21f]
  | cons m ms ih =>
    intro r
    simp only [List.length_cons, List.sum_cons, List.map_cons, listProd_s21f]
    have hall : allBoolLists (ms.length + 1) =
        (allBoolLists ms.length).map (false :: ·) ++ (allBoolLists ms.length).map (true :: ·) := rfl
    rw [hall, List.filter_append, List.length_append, list_filter_map_len_s21f, list_filter_map_len_s21f]
    have hF_eq : ((allBoolLists ms.length).filter fun x => decide (weightedSum_s21f (m :: ms) (false :: x) = r)).length =
        ((allBoolLists ms.length).filter fun x => decide (weightedSum_s21f ms x = r)).length := by
      congr 1; apply List.filter_congr; intro x _; simp [weightedSum_s21f]
    have hT_eq : ((allBoolLists ms.length).filter fun x => decide (weightedSum_s21f (m :: ms) (true :: x) = r)).length =
        if m ≤ r then ((allBoolLists ms.length).filter fun x => decide (weightedSum_s21f ms x = r - m)).length else 0 := by
      by_cases hmr : m ≤ r
      · simp only [hmr, ↓reduceIte]
        congr 1; apply List.filter_congr; intro x _
        simp only [weightedSum_s21f, ↓reduceIte, decide_eq_decide]
        omega
      · simp only [hmr, ↓reduceIte]
        rw [List.length_eq_zero]
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro x hx
        simp only [List.mem_filter, weightedSum_s21f, ↓reduceIte, decide_eq_true_eq] at hx
        omega
    rw [hF_eq, hT_eq]
    let c0 := ((allBoolLists ms.length).filter fun x => decide (weightedSum_s21f ms x = r)).length
    have hb_term : c0 * a ^ r * b ^ (m + ms.sum - r) ≤
        b ^ m * listProd_s21f (ms.map fun x => a ^ x + b ^ x) := by
      by_cases hr_le : r ≤ ms.sum
      · have hsub : m + ms.sum - r = m + (ms.sum - r) := by omega
        rw [hsub, Nat.pow_add]
        calc c0 * a ^ r * (b ^ m * b ^ (ms.sum - r))
            = b ^ m * (c0 * a ^ r * b ^ (ms.sum - r)) := by ac_rfl
          _ ≤ b ^ m * listProd_s21f (ms.map fun x => a ^ x + b ^ x) := Nat.mul_le_mul_left _ (ih r)
      · have hc0_zero : c0 = 0 := by
          dsimp [c0]
          rw [List.length_eq_zero]
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro x hx
          simp only [List.mem_filter, decide_eq_true_eq] at hx
          have hws_le : ∀ (ls : List Nat) (bs : List Bool), weightedSum_s21f ls bs ≤ ls.sum := by
            intro ls bs
            induction ls generalizing bs with
            | nil => simp [weightedSum_s21f]
            | cons u us ihu =>
              cases bs with
              | nil => simp [weightedSum_s21f]
              | cons v vs =>
                simp only [weightedSum_s21f, List.sum_cons]
                have := ihu vs
                cases v <;> simp <;> omega
          have := hws_le ms x
          omega
        rw [hc0_zero]
        simp
    have ha_term : (if m ≤ r then ((allBoolLists ms.length).filter fun x => decide (weightedSum_s21f ms x = r - m)).length else 0) *
        a ^ r * b ^ (m + ms.sum - r) ≤
        a ^ m * listProd_s21f (ms.map fun x => a ^ x + b ^ x) := by
      by_cases hmr : m ≤ r
      · simp only [hmr, ↓reduceIte]
        have hr_eq : r = m + (r - m) := (Nat.add_sub_cancel' hmr).symm
        have hsub : m + ms.sum - r = ms.sum - (r - m) := by omega
        rw [hsub]
        conv => lhs; arg 1; arg 2; rw [hr_eq, Nat.pow_add]
        calc ((allBoolLists ms.length).filter fun x => decide (weightedSum_s21f ms x = r - m)).length *
              (a ^ m * a ^ (r - m)) * b ^ (ms.sum - (r - m))
            = a ^ m * (((allBoolLists ms.length).filter fun x => decide (weightedSum_s21f ms x = r - m)).length *
              a ^ (r - m) * b ^ (ms.sum - (r - m))) := by ac_rfl
          _ ≤ a ^ m * listProd_s21f (ms.map fun x => a ^ x + b ^ x) := Nat.mul_le_mul_left _ (ih (r - m))
      · simp [hmr]
    rw [Nat.add_mul _ _ (a ^ r), Nat.add_mul _ _ (b ^ (m + ms.sum - r))]
    calc c0 * a ^ r * b ^ (m + ms.sum - r) +
          (if m ≤ r then ((allBoolLists ms.length).filter fun x => decide (weightedSum_s21f ms x = r - m)).length else 0) *
            a ^ r * b ^ (m + ms.sum - r)
        ≤ b ^ m * listProd_s21f (ms.map fun x => a ^ x + b ^ x) +
          a ^ m * listProd_s21f (ms.map fun x => a ^ x + b ^ x) := Nat.add_le_add hb_term ha_term
      _ = (a ^ m + b ^ m) * listProd_s21f (ms.map fun x => a ^ x + b ^ x) := by rw [Nat.add_mul, Nat.add_comm]

private theorem list_sum_map_zero_s21f {α : Type _} (l : List α) :
    (l.map fun _ => (0 : Nat)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem list_filter_append_singleton_s21f {α : Type _} (xs : List α) (y : α) (p : α → Bool) :
    (xs ++ [y]).filter p = xs.filter p ++ if p y then [y] else [] := by
  rw [List.filter_append]
  cases hy : p y <;> simp [List.filter, hy]

private theorem list_sum_map_ite_add_s21f (K q0 : Nat) (g : Nat → Nat) (hq0 : q0 < K) :
    ((List.range K).map fun q => g q + if q = q0 then 1 else 0).sum =
      ((List.range K).map g).sum + 1 := by
  induction K with
  | zero => omega
  | succ K ih =>
    simp only [List.range_succ, List.map_append, List.map_singleton, list_sum_append_s21f, list_sum_singleton_s21f]
    by_cases hq : q0 < K
    · have hne : ¬ (K = q0) := by omega
      simp only [hne, ↓reduceIte, Nat.add_zero]
      rw [ih hq]
      omega
    · have heq : K = q0 := by omega
      subst heq
      have hsame : ((List.range K).map fun q => g q + if q = K then 1 else 0) = (List.range K).map g := by
        apply List.map_congr_left
        intro q hqm
        have hqK := List.mem_range.mp hqm
        have hne : ¬ (q = K) := by omega
        simp [hne]
      rw [hsame]
      simp only [↓reduceIte]
      omega

private theorem ones_map_dest_eq_weightedSum_s21f (N K : Nat) (f : Nat → Nat) (hf : ∀ j < N, f j < K)
    (x : List Bool) :
    let ms := (List.range K).map fun q => ((List.range N).filter fun j => decide (f j = q)).length
    ms.sum = N ∧
    ones ((List.range N).map fun j => x[f j]?.getD false) = weightedSum_s21f ms x := by
  intro ms
  have hsum_ms : ms.sum = N := by
    dsimp [ms]
    induction N with
    | zero =>
      have hzero : ((List.range K).map fun q => ((List.range 0).filter fun j => decide (f j = q)).length) =
          (List.range K).map fun _ => 0 := rfl
      rw [hzero, list_sum_map_zero_s21f]
    | succ N ih =>
      have hfN := ih (fun j hj => hf j (Nat.lt_succ_of_lt hj))
      have hstep : ((List.range K).map fun q => ((List.range (N + 1)).filter fun j => decide (f j = q)).length) =
          ((List.range K).map fun q =>
            ((List.range N).filter fun j => decide (f j = q)).length + if q = f N then 1 else 0) := by
        apply List.map_congr_left
        intro q _
        rw [List.range_succ, list_filter_append_singleton_s21f, List.length_append]
        by_cases hfq : f N = q
        · have hqf : q = f N := hfq.symm
          have hdec : decide (f N = q) = true := decide_eq_true hfq
          rw [hdec, if_pos rfl, if_pos hqf, List.length_singleton]
        · have hqf : ¬ (q = f N) := fun h => hfq h.symm
          have hdec : decide (f N = q) = false := by
            cases hd : decide (f N = q) with
            | false => rfl
            | true => exact absurd (of_decide_eq_true hd) hfq
          rw [hdec, if_neg Bool.false_ne_true, if_neg hqf, List.length_nil]
      rw [hstep, list_sum_map_ite_add_s21f K (f N) _ (hf N (Nat.lt_succ_self N)), hfN]
  have hlen_ms : ms.length = K := by simp [ms]
  have hones_eq : ones ((List.range N).map fun j => x[f j]?.getD false) = weightedSum_s21f ms x := by
    have hws_sum : ∀ (K' : Nat) (g : Nat → Nat),
        weightedSum_s21f ((List.range K').map g) x =
          ((List.range K').map fun q => if x[q]?.getD false then g q else 0).sum := by
      intro K' g
      induction K' generalizing x g with
      | zero => simp [weightedSum_s21f]
      | succ K' ih =>
        have hr0 : List.range (K' + 1) = 0 :: (List.range K').map (· + 1) := by
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            cases i with
            | zero => simp
            | succ i => simp
        rw [hr0, List.map_cons, List.map_cons, List.sum_cons]
        cases x with
        | nil =>
          simp only [weightedSum_s21f, List.getElem?_nil, Option.getD_none, Bool.false_eq_true, ↓reduceIte,
            Nat.zero_add]
          exact (list_sum_map_zero_s21f _).symm
        | cons b bs =>
          simp only [weightedSum_s21f, List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ]
          have hih := ih bs (fun q => g (q + 1))
          rw [List.map_map]
          have hc1 : (g ∘ (· + 1)) = (fun q => g (q + 1)) := rfl
          have hc2' : ((fun q => if (b :: bs)[q]?.getD false = true then g q else 0) ∘ (· + 1)) =
              (fun q => if bs[q]?.getD false = true then g (q + 1) else 0) := by
            funext q
            simp only [Function.comp_def, List.getElem?_cons_succ]
          rw [hc1, hih, List.map_map, hc2']
    rw [hws_sum]
    dsimp [ms]
    clear hlen_ms hsum_ms ms hws_sum
    induction N with
    | zero =>
      simp only [List.range_zero, List.map_nil, ones]
      have hzero : ((List.range K).map fun q => if x[q]?.getD false = true then (([] : List Nat).filter fun j => decide (f j = q)).length else 0) =
          (List.range K).map fun _ => 0 := by
        apply List.map_congr_left
        intro q _
        simp [List.filter]
      rw [hzero, list_sum_map_zero_s21f]
    | succ N ih =>
      have hfN := ih (fun j hj => hf j (Nat.lt_succ_of_lt hj))
      conv => lhs; rw [List.range_succ, List.map_append, List.map_singleton, ones_append]
      have hsingle : ones [x[f N]?.getD false] = if x[f N]?.getD false then 1 else 0 := by
        cases x[f N]?.getD false <;> rfl
      rw [hsingle, hfN]
      have hstep : ((List.range K).map fun q =>
          if x[q]?.getD false then ((List.range (N + 1)).filter fun j => decide (f j = q)).length else 0) =
          ((List.range K).map fun q =>
            (if x[q]?.getD false then ((List.range N).filter fun j => decide (f j = q)).length else 0) +
            if q = f N then (if x[f N]?.getD false then 1 else 0) else 0) := by
        apply List.map_congr_left
        intro q _
        rw [List.range_succ, list_filter_append_singleton_s21f, List.length_append]
        by_cases hfq : f N = q
        · have hqf : q = f N := hfq.symm
          have hdec : decide (f N = f N) = true := decide_eq_true rfl
          rw [hqf, hdec, if_pos rfl, if_pos rfl]
          cases x[f N]?.getD false <;> simp
        · have hqf : ¬ (q = f N) := fun h => hfq h.symm
          have hdec : decide (f N = q) = false := by
            cases hd : decide (f N = q) with
            | false => rfl
            | true => exact absurd (of_decide_eq_true hd) hfq
          rw [hdec, if_neg Bool.false_ne_true, if_neg hqf, List.length_nil]
          cases x[q]?.getD false <;> simp
      rw [hstep]
      by_cases hxN : x[f N]?.getD false
      · simp only [hxN, ↓reduceIte]
        exact (list_sum_map_ite_add_s21f K (f N) _ (hf N (Nat.lt_succ_self N))).symm
      · simp only [hxN, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        congr 1
        apply List.map_congr_left
        intro q _
        simp
  exact ⟨hsum_ms, hones_eq⟩

private theorem prod_pow_add_le_s21f (ms : List Nat) (N r M : Nat)
    (hr : r ≤ N) (hM : M = Nat.max r (N - r))
    (hpos : ∀ m ∈ ms, 1 ≤ m) :
    listProd_s21f (ms.map fun m => r ^ m + (N - r) ^ m) ≤ N ^ ms.length * M ^ (ms.sum - ms.length) := by
  induction ms with
  | nil => simp [listProd_s21f]
  | cons m ms ih =>
    have hm1 : 1 ≤ m := hpos m (List.mem_cons_self _ _)
    have hms1 : ∀ u ∈ ms, 1 ≤ u := fun u hu => hpos u (List.mem_cons_of_mem _ hu)
    have hms_le : ms.length ≤ ms.sum := by
      clear ih hpos hm1
      induction ms with
      | nil => simp
      | cons u us ihu =>
        simp only [List.length_cons, List.sum_cons]
        have hu1 := hms1 u (List.mem_cons_self _ _)
        have hus := ihu (fun z hz => hms1 z (List.mem_cons_of_mem _ hz))
        omega
    have hrM : r ≤ M := by rw [hM]; exact Nat.le_max_left _ _
    have hnrM : N - r ≤ M := by rw [hM]; exact Nat.le_max_right _ _
    have hsingle : r ^ m + (N - r) ^ m ≤ N * M ^ (m - 1) := by
      have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm1).symm
      conv => lhs; arg 1; rw [hm_eq, Nat.pow_succ, Nat.mul_comm _ r]
      conv => lhs; arg 2; rw [hm_eq, Nat.pow_succ, Nat.mul_comm _ (N - r)]
      have h1 : r * r ^ (m - 1) ≤ r * M ^ (m - 1) := Nat.mul_le_mul_left r (Nat.pow_le_pow_left hrM _)
      have h2 : (N - r) * (N - r) ^ (m - 1) ≤ (N - r) * M ^ (m - 1) :=
        Nat.mul_le_mul_left (N - r) (Nat.pow_le_pow_left hnrM _)
      have hadd := Nat.add_le_add h1 h2
      rwa [← Nat.add_mul, Nat.add_sub_of_le hr] at hadd
    simp only [List.map_cons, listProd_s21f, List.length_cons, List.sum_cons]
    have hsub_eq : m + ms.sum - (ms.length + 1) = (m - 1) + (ms.sum - ms.length) := by omega
    rw [hsub_eq, Nat.pow_succ N ms.length, Nat.pow_add M (m - 1) (ms.sum - ms.length)]
    calc (r ^ m + (N - r) ^ m) * listProd_s21f (ms.map fun x => r ^ x + (N - r) ^ x)
        ≤ (N * M ^ (m - 1)) * (N ^ ms.length * M ^ (ms.sum - ms.length)) :=
          Nat.mul_le_mul hsingle (ih hms1)
      _ = N ^ ms.length * N * (M ^ (m - 1) * M ^ (ms.sum - ms.length)) := by ac_rfl

private def pairDiff_s21f (N : Nat) (p : Nat × Nat) : Nat :=
  if 2 * (p.2 - p.1) ≤ N then p.2 - p.1 else N - (p.2 - p.1)

/-- **Theorem O3 (`cde_counting_bound_r`, No-Go #32, Tier 1, `(c)`)**:
    Fixed-Hamming-weight counting upper bound (`1 ≤ L`, `2 * L ≤ N`, `1 ≤ r < N`, `M = max r (N - r)`):
    `(badR.length) * N^L ≤ (N * (N - 1) / 2) * (N + 1) * binCoeff N r * M^L`. -/
theorem cde_counting_bound_r (N r L : Nat) (hL : 1 ≤ L) (h2L : 2 * L ≤ N) (hr : 1 ≤ r) (hrN : r < N) :
    let badR := (allBoolLists N).filter fun W => decide (ones W = r ∧ cycComplexity W L < N)
    let M := Nat.max r (N - r)
    badR.Nodup ∧ (∀ W, W ∈ badR ↔ W.length = N ∧ ones W = r ∧ cycComplexity W L < N) ∧
      badR.length * N ^ L ≤ (N * (N - 1) / 2) * (N + 1) * binCoeff N r * M ^ L := by
  intro badR M
  have hnd : badR.Nodup := (allBoolLists_nodup N).filter _
  have hmem : ∀ W, W ∈ badR ↔ W.length = N ∧ ones W = r ∧ cycComplexity W L < N := by
    intro W
    simp only [badR, List.mem_filter, allBoolLists_mem_iff, decide_eq_true_eq]
  let pairBucket : Nat × Nat → List (List Bool) := fun p =>
    if 1 ≤ pairDiff_s21f N p ∧ pairDiff_s21f N p + L ≤ N then
      ((allBoolLists (N - L)).filter fun x => decide (ones (reconstructPairWord_s21f N L p x) = r)).map
        (reconstructPairWord_s21f N L p)
    else []
  let cand := (upperPairs_s21f N).flatMap pairBucket
  have hsub : ∀ W ∈ badR, W ∈ cand := by
    intro W hW
    obtain ⟨hWN, hWr, hWcyc⟩ := (hmem W).mp hW
    obtain ⟨p, hp, x, hx, hWeq, hd⟩ := dup_imp_reconstruct_s21f W N L hWN hL h2L hWcyc
    have hd' : 1 ≤ pairDiff_s21f N p ∧ pairDiff_s21f N p + L ≤ N := hd
    apply List.mem_flatMap.mpr
    refine ⟨p, hp, ?_⟩
    dsimp [pairBucket]
    rw [if_pos hd']
    apply List.mem_map.mpr
    refine ⟨x, List.mem_filter.mpr ⟨hx, by rw [← hWeq]; exact decide_eq_true hWr⟩, hWeq.symm⟩
  have hle_cand := nodup_length_le_of_subset badR cand hnd hsub
  have hbucket_le : ∀ p ∈ upperPairs_s21f N, (pairBucket p).length * N ^ L ≤ (N + 1) * binCoeff N r * M ^ L := by
    intro p _hp
    dsimp [pairBucket]
    by_cases hd : 1 ≤ pairDiff_s21f N p ∧ pairDiff_s21f N p + L ≤ N
    · rw [if_pos hd, List.length_map]
      let d := pairDiff_s21f N p
      have hd1 : 1 ≤ d := hd.1
      have hdL : d + L ≤ N := hd.2
      let K := N - L
      let ms := (List.range K).map fun q => ((List.range N).filter fun j => decide (destIdx_s21f L d L j = q)).length
      have hfK : ∀ j < N, destIdx_s21f L d L j < K := fun j hj =>
        destIdx_lt_s21f N L d L j hd1 hdL hj (fun _ => by omega)
      have hms_len : ms.length = K := by simp [ms]
      have hms_sum : ms.sum = N := (ones_map_dest_eq_weightedSum_s21f N K (destIdx_s21f L d L) hfK []).1
      have hms_pos : ∀ m ∈ ms, 1 ≤ m := by
        intro m hm
        rcases List.mem_map.mp hm with ⟨q, hq_mem, rfl⟩
        have hqK : q < K := List.mem_range.mp hq_mem
        have hmem_Lq : L + q ∈ (List.range N).filter fun j => decide (destIdx_s21f L d L j = q) := by
          apply List.mem_filter.mpr
          refine ⟨List.mem_range.mpr (by omega), ?_⟩
          rw [destIdx_ge_s21f L d L (L + q) (by omega)]
          exact decide_eq_true (by omega)
        exact List.length_pos_of_mem hmem_Lq
      have hfilt_eq : ((allBoolLists K).filter fun x => decide (ones (reconstructPairWord_s21f N L p x) = r)) =
          (allBoolLists ms.length).filter fun x => decide (weightedSum_s21f ms x = r) := by
        rw [hms_len]
        apply List.filter_congr
        intro x _
        dsimp [reconstructPairWord_s21f]
        change decide (ones (rotL ((N - (if 2 * (p.2 - p.1) ≤ N then p.1 else p.2) % N) % N)
          ((List.range N).map fun j => x[destIdx_s21f L d L j]?.getD false)) = r) =
          decide (weightedSum_s21f ms x = r)
        rw [ones_rotL, (ones_map_dest_eq_weightedSum_s21f N K (destIdx_s21f L d L) hfK x).2]
      rw [hfilt_eq]
      have hwc := weighted_count_prod_le_s21f ms r (N - r) r
      rw [hms_sum] at hwc
      have hprod := prod_pow_add_le_s21f ms N r M (Nat.le_of_lt hrN) rfl hms_pos
      rw [hms_len, hms_sum] at hprod
      have hK_eq : K = N - L := rfl
      have hsub_K : N - K = L := by omega
      rw [hsub_K] at hprod
      have hcomb : ((allBoolLists ms.length).filter fun x => decide (weightedSum_s21f ms x = r)).length *
          r ^ r * (N - r) ^ (N - r) ≤ N ^ K * M ^ L := Nat.le_trans hwc hprod
      have hpeak := pow_le_binom_peak_s21f N r hr hrN
      have hN_split : N ^ N = N ^ K * N ^ L := by
        rw [← Nat.pow_add, show K + L = N from by omega]
      have hN_pos : 0 < N ^ N := Nat.pow_pos (by omega)
      have hmul : (((allBoolLists ms.length).filter fun x => decide (weightedSum_s21f ms x = r)).length * N ^ L) * N ^ N ≤
          ((N + 1) * binCoeff N r * M ^ L) * N ^ N := by
        let cnt := ((allBoolLists ms.length).filter fun x => decide (weightedSum_s21f ms x = r)).length
        calc (cnt * N ^ L) * N ^ N
            ≤ (cnt * N ^ L) * ((N + 1) * binCoeff N r * r ^ r * (N - r) ^ (N - r)) :=
              Nat.mul_le_mul_left _ hpeak
          _ = ((N + 1) * binCoeff N r * N ^ L) * (cnt * r ^ r * (N - r) ^ (N - r)) := by ac_rfl
          _ ≤ ((N + 1) * binCoeff N r * N ^ L) * (N ^ K * M ^ L) := Nat.mul_le_mul_left _ hcomb
          _ = ((N + 1) * binCoeff N r * M ^ L) * (N ^ K * N ^ L) := by ac_rfl
          _ = ((N + 1) * binCoeff N r * M ^ L) * N ^ N := by rw [hN_split]
      rw [Nat.mul_comm _ (N ^ N)] at hmul
      conv at hmul => rhs; rw [Nat.mul_comm _ (N ^ N)]
      exact Nat.le_of_mul_le_mul_left hmul hN_pos
    · rw [if_neg hd]; simp
  have hcand_len : cand.length * N ^ L ≤ (N * (N - 1) / 2) * (N + 1) * binCoeff N r * M ^ L := by
    have hsum_fm : ∀ (xs : List (Nat × Nat)) (B : Nat),
        (∀ p ∈ xs, (pairBucket p).length * N ^ L ≤ B) →
        (xs.flatMap pairBucket).length * N ^ L ≤ xs.length * B := by
      intro xs B hB
      induction xs with
      | nil => simp
      | cons p ps ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul]
        have h1 := hB p (List.mem_cons_self _ _)
        have h2 := ih (fun z hz => hB z (List.mem_cons_of_mem _ hz))
        rw [Nat.one_mul]
        omega
    have h1 := hsum_fm (upperPairs_s21f N) ((N + 1) * binCoeff N r * M ^ L) hbucket_le
    rw [upperPairs_length_s21f] at h1
    simpa only [Nat.mul_assoc] using h1
  exact ⟨hnd, hmem, Nat.le_trans (Nat.mul_le_mul_right (N ^ L) hle_cand) hcand_len⟩

private theorem ltyp_half_bound_s21f (k : Nat) (hk : 6 ≤ k) :
    4 * k + 4 ≤ 2 ^ (k - 1) + 1 := by
  have hgen : ∀ d : Nat, 4 * (6 + d) + 4 ≤ 2 ^ (6 + d - 1) + 1 := by
    intro d
    induction d with
    | zero => decide
    | succ d ih =>
      have hpow : 1 ≤ 2 ^ (6 + d - 1) := Nat.pow_pos (by decide)
      have hexp : 6 + (d + 1) - 1 = (6 + d - 1) + 1 := by omega
      rw [hexp, Nat.pow_succ, Nat.mul_comm _ 2]
      have h16 : 4 ≤ 2 ^ (6 + d - 1) := by omega
      omega
  have h := hgen (k - 6)
  rwa [show 6 + (k - 6) = k from by omega] at h

private theorem ltypStar_half_bound_s21f (k : Nat) (hk : 8 ≤ k) :
    14 * k ≤ 2 ^ (k - 1) + 1 := by
  have hgen : ∀ d : Nat, 14 * (8 + d) ≤ 2 ^ (8 + d - 1) + 1 := by
    intro d
    induction d with
    | zero => decide
    | succ d ih =>
      have hpow : 14 ≤ 2 ^ (8 + d - 1) := by
        have h1 := ih
        omega
      have hexp : 8 + (d + 1) - 1 = (8 + d - 1) + 1 := by omega
      rw [hexp, Nat.pow_succ, Nat.mul_comm _ 2]
      omega
  have h := hgen (k - 8)
  rwa [show 8 + (k - 8) = k from by omega] at h

/-- **Theorem O4 (`cde_typical_uniqueness_bounds`, No-Go #32, Tier 1, `E-FAM-9`, `(c)`)**:
    Sharp typical-uniqueness window scales (`L_typ = 2 * ceilLog2 N + 2` for `N ≥ 26`, and
    `L_typ** = 7 * ceilLog2 N` for `N ≥ 98`):
    1) **Universal typical scale (`N ≥ 26`)**: `2 * L_typ ≤ N`,
       `(N * (N - 1) / 2) * 8 < 2 ^ L_typ`, and `(badAll.length) * 8 < 2 ^ N`;
    2) **Fixed-`r` typical scale (`N ≥ 98`)**: `2 * L_typ** ≤ N`,
       `(N * (N - 1) / 2) * (N + 1) * (2 * N) * 2 ^ L_typ** ≤ 3 ^ L_typ**`,
       and for balanced `1 ≤ r < N` with `3 * max r (N - r) ≤ 2 * N`,
       `(badR.length) * (2 * N) ≤ binCoeff N r`. -/
theorem cde_typical_uniqueness_bounds :
    (∀ N : Nat, 26 ≤ N →
      let k := ceilLog2 N
      let L_typ := 2 * k + 2
      let badAll := (allBoolLists N).filter fun W => decide (cycComplexity W L_typ < N)
      1 ≤ L_typ ∧ 2 * L_typ ≤ N ∧
        (N * (N - 1) / 2) * 8 < 2 ^ L_typ ∧
        badAll.length * 8 < 2 ^ N) ∧
    (∀ N : Nat, 98 ≤ N →
      let k := ceilLog2 N
      let L_typ_star := 7 * k
      1 ≤ L_typ_star ∧ 2 * L_typ_star ≤ N ∧
        (N * (N - 1) / 2) * (N + 1) * (2 * N) * 2 ^ L_typ_star ≤ 3 ^ L_typ_star ∧
        (∀ r : Nat, 1 ≤ r → r < N → 3 * Nat.max r (N - r) ≤ 2 * N →
          let badR := (allBoolLists N).filter fun W => decide (ones W = r ∧ cycComplexity W L_typ_star < N)
          badR.length * (2 * N) ≤ binCoeff N r)) := by
  refine ⟨?_, ?_⟩
  · intro N hN k L_typ badAll
    have hNk : N ≤ 2 ^ k := le_pow_ceilLog2_s21f N (by omega)
    have hkN : 2 ^ (k - 1) < N := pow_ceilLog2_sub_lt_s21f N (by omega)
    have hk5 : 5 ≤ k := by
      by_cases h4 : k ≤ 4
      · have h2k : 2 ^ k ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) h4
        have : 2 ^ 4 = 16 := rfl
        omega
      · omega
    have h2L : 2 * L_typ ≤ N := by
      by_cases hk5eq : k = 5
      · dsimp [L_typ]; rw [hk5eq]; omega
      · have hk6 : 6 ≤ k := by omega
        have hb := ltyp_half_bound_s21f k hk6
        dsimp [L_typ]
        omega
    have hpow_lt : (N * (N - 1) / 2) * 8 < 2 ^ L_typ := by
      have hdiv_le : (N * (N - 1) / 2) * 8 ≤ 4 * (N * (N - 1)) := by
        have hdm := Nat.mul_div_le (N * (N - 1)) 2
        omega
      have h4N : 4 * (N * (N - 1)) < 4 * (2 ^ k * 2 ^ k) := by
        have hN_pos : 0 < N := by omega
        have hN1_lt : N - 1 < 2 ^ k := by omega
        have hsq : N * (N - 1) < 2 ^ k * 2 ^ k := by
          calc N * (N - 1) ≤ 2 ^ k * (N - 1) := Nat.mul_le_mul_right (N - 1) hNk
            _ < 2 ^ k * 2 ^ k := Nat.mul_lt_mul_of_pos_left hN1_lt (Nat.pow_pos (by decide))
        omega
      have h2L_eq : 4 * (2 ^ k * 2 ^ k) = 2 ^ L_typ := by
        dsimp [L_typ]
        rw [show 2 * k = k + k from by omega, Nat.pow_add 2 (k + k) 2,
          show (2 ^ 2 : Nat) = 4 from rfl, Nat.pow_add 2 k k]
        ac_rfl
      omega
    have hcnt := (cde_counting_bound_all N L_typ (by dsimp [L_typ]; omega) h2L).2.2
    have hbad : badAll.length * 8 < 2 ^ N := by
      have h_mul := Nat.mul_le_mul_right 8 hcnt
      have h1 : (N * (N - 1) / 2) * 2 ^ (N - L_typ) * 8 = ((N * (N - 1) / 2) * 8) * 2 ^ (N - L_typ) := by
        ac_rfl
      have h2 : ((N * (N - 1) / 2) * 8) * 2 ^ (N - L_typ) < 2 ^ L_typ * 2 ^ (N - L_typ) :=
        Nat.mul_lt_mul_of_pos_right hpow_lt (Nat.pow_pos (by decide))
      have h3 : 2 ^ L_typ * 2 ^ (N - L_typ) = 2 ^ N := by
        rw [← Nat.pow_add, Nat.add_sub_of_le (by omega : L_typ ≤ N)]
      calc badAll.length * 8
          ≤ (N * (N - 1) / 2) * 2 ^ (N - L_typ) * 8 := h_mul
        _ = ((N * (N - 1) / 2) * 8) * 2 ^ (N - L_typ) := h1
        _ < 2 ^ L_typ * 2 ^ (N - L_typ) := h2
        _ = 2 ^ N := h3
    exact ⟨by dsimp [L_typ]; omega, h2L, hpow_lt, hbad⟩
  · intro N hN k L_typ_star
    have hNk : N ≤ 2 ^ k := le_pow_ceilLog2_s21f N (by omega)
    have hkN : 2 ^ (k - 1) < N := pow_ceilLog2_sub_lt_s21f N (by omega)
    have hk7 : 7 ≤ k := by
      by_cases h6 : k ≤ 6
      · have h2k : 2 ^ k ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) h6
        have : 2 ^ 6 = 64 := rfl
        omega
      · omega
    have h2L : 2 * L_typ_star ≤ N := by
      by_cases hk7eq : k = 7
      · have hL7 : L_typ_star = 7 * 7 := by dsimp [L_typ_star]; exact congrArg (7 * ·) hk7eq
        rw [hL7]; omega
      · have hk8 : 8 ≤ k := by omega
        have hb := ltypStar_half_bound_s21f k hk8
        dsimp [L_typ_star]
        omega
    have hbound : (N * (N - 1) / 2) * (N + 1) * (2 * N) * 2 ^ L_typ_star ≤ 3 ^ L_typ_star := by
      have h2_div : (N * (N - 1) / 2) * (2 * N) ≤ N * (N - 1) * N := by
        have hdm := Nat.mul_div_le (N * (N - 1)) 2
        calc (N * (N - 1) / 2) * (2 * N) = (2 * (N * (N - 1) / 2)) * N := by ac_rfl
          _ ≤ (N * (N - 1)) * N := Nat.mul_le_mul_right N hdm
      have hN4 : (N - 1) * (N + 1) ≤ N * N := by
        have hN1 : 1 ≤ N := by omega
        have : (N - 1) * (N + 1) + 1 = N * N := by
          have hN_eq : N = (N - 1) + 1 := by omega
          conv => lhs; arg 1; rw [Nat.mul_add, Nat.mul_one]
          conv => rhs; arg 1; rw [hN_eq]
          rw [Nat.add_mul, Nat.one_mul]
          omega
        omega
      have hpoly : (N * (N - 1) / 2) * (N + 1) * (2 * N) ≤ (2 ^ k) ^ 4 := by
        have hN4_le : N * N * (N * N) ≤ (2 ^ k) ^ 4 := by
          have hsq : N * N ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul hNk hNk
          have h4 := Nat.mul_le_mul hsq hsq
          have heq : (2 ^ k * 2 ^ k) * (2 ^ k * 2 ^ k) = (2 ^ k) ^ 4 := by
            rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_one]; ac_rfl
          rwa [heq] at h4
        calc (N * (N - 1) / 2) * (N + 1) * (2 * N)
            = ((N * (N - 1) / 2) * (2 * N)) * (N + 1) := by ac_rfl
          _ ≤ (N * (N - 1) * N) * (N + 1) := Nat.mul_le_mul_right (N + 1) h2_div
          _ = N * N * ((N - 1) * (N + 1)) := by ac_rfl
          _ ≤ N * N * (N * N) := Nat.mul_le_mul_left (N * N) hN4
          _ ≤ (2 ^ k) ^ 4 := hN4_le
      have hpow_comp : (2 ^ k) ^ 4 * 2 ^ (7 * k) ≤ 3 ^ (7 * k) := by
        have hl : (2 ^ k) ^ 4 * 2 ^ (7 * k) = (2 ^ 11) ^ k := by
          rw [← Nat.pow_mul 2 k 4, ← Nat.pow_add, ← Nat.pow_mul 2 11 k]
          congr 1; omega
        have hrhs : 3 ^ (7 * k) = (3 ^ 7) ^ k := by
          rw [← Nat.pow_mul 3 7 k, Nat.mul_comm 7 k]
        rw [hl, hrhs]
        exact Nat.pow_le_pow_left (by decide : 2 ^ 11 ≤ 3 ^ 7) k
      calc (N * (N - 1) / 2) * (N + 1) * (2 * N) * 2 ^ L_typ_star
          ≤ (2 ^ k) ^ 4 * 2 ^ (7 * k) := Nat.mul_le_mul_right _ hpoly
        _ ≤ 3 ^ (7 * k) := hpow_comp
    refine ⟨by dsimp [L_typ_star]; omega, h2L, hbound, ?_⟩
    intro r hr1 hrN hbal badR
    have hcnt := (cde_counting_bound_r N r L_typ_star (by dsimp [L_typ_star]; omega) h2L hr1 hrN).2.2
    let M := Nat.max r (N - r)
    have h3M : (3 * M) ^ L_typ_star ≤ (2 * N) ^ L_typ_star := Nat.pow_le_pow_left hbal L_typ_star
    rw [Nat.mul_pow 3 M L_typ_star, Nat.mul_pow 2 N L_typ_star] at h3M
    have hpos : 0 < 3 ^ L_typ_star * N ^ L_typ_star :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))
    have hchain : (badR.length * (2 * N)) * (3 ^ L_typ_star * N ^ L_typ_star) ≤
        binCoeff N r * (3 ^ L_typ_star * N ^ L_typ_star) := by
      calc (badR.length * (2 * N)) * (3 ^ L_typ_star * N ^ L_typ_star)
          = (badR.length * N ^ L_typ_star) * (2 * N) * 3 ^ L_typ_star := by ac_rfl
        _ ≤ ((N * (N - 1) / 2) * (N + 1) * binCoeff N r * M ^ L_typ_star) * (2 * N) * 3 ^ L_typ_star :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcnt)
        _ = (N * (N - 1) / 2) * (N + 1) * (2 * N) * binCoeff N r * (3 ^ L_typ_star * M ^ L_typ_star) := by ac_rfl
        _ ≤ (N * (N - 1) / 2) * (N + 1) * (2 * N) * binCoeff N r * (2 ^ L_typ_star * N ^ L_typ_star) :=
            Nat.mul_le_mul_left _ h3M
        _ = ((N * (N - 1) / 2) * (N + 1) * (2 * N) * 2 ^ L_typ_star) * binCoeff N r * N ^ L_typ_star := by ac_rfl
        _ ≤ 3 ^ L_typ_star * binCoeff N r * N ^ L_typ_star :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hbound)
        _ = binCoeff N r * (3 ^ L_typ_star * N ^ L_typ_star) := by ac_rfl
    rw [Nat.mul_comm (badR.length * (2 * N)) _, Nat.mul_comm (binCoeff N r) _] at hchain
    exact Nat.le_of_mul_le_mul_left hchain hpos

private theorem cycComplexity_lt_of_dup_s21f (W : List Bool) (L t1 t2 : Nat)
    (ht12 : t1 < t2) (ht2 : t2 < W.length)
    (hdup : cyclicWindow W L t1 = cyclicWindow W L t2) :
    cycComplexity W L < W.length := by
  unfold cycComplexity
  have hinv := dedupWords_invariants (cyclicWindows W L)
  have hmem_t2 : cyclicWindow W L t2 ∈
      ((List.range W.length).erase t2).map (cyclicWindow W L) := by
    apply List.mem_map.mpr
    refine ⟨t1, ?_, hdup⟩
    exact (List.mem_erase_of_ne (by omega : t1 ≠ t2)).mpr (List.mem_range.mpr (by omega))
  let reduced := ((List.range W.length).erase t2).map (cyclicWindow W L)
  have hsub : ∀ z ∈ dedupWords (cyclicWindows W L), z ∈ reduced := by
    intro z hz
    rcases List.mem_map.mp ((hinv.2 z).mp hz) with ⟨s, hs_mem, rfl⟩
    have hs : s < W.length := List.mem_range.mp hs_mem
    by_cases hst2 : s = t2
    · rw [hst2]; exact hmem_t2
    · apply List.mem_map.mpr
      exact ⟨s, (List.mem_erase_of_ne hst2).mpr hs_mem, rfl⟩
  have hle := nodup_length_le_of_subset _ reduced hinv.1 hsub
  have hred_len : reduced.length = W.length - 1 := by
    dsimp [reduced]
    rw [List.length_map, List.length_erase_of_mem (List.mem_range.mpr ht2), List.length_range]
  omega

private theorem ones_dStar_take_le_set_s21f (N r idx s i : Nat)
    (hN : 1 ≤ N) (hr : r ≤ N) (hidx : idx < N) (hs : s < N) (hi : i ≤ N) :
    ones ((rotL s (dStar N r)).take i) ≤ ones ((rotL s ((dStar N r).set idx true)).take i) := by
  have _ := hr; have _ := hs
  let D := dStar N r
  let W := D.set idx true
  have hlenD : D.length = N := dStar_length N r
  have hlenW : W.length = N := by dsimp [W]; rw [List.length_set, hlenD]
  have hpt : ∀ j (hjD : j < D.length) (hjW : j < W.length),
      (D[j]'hjD = true → W[j]'hjW = true) := by
    intro j hjD hjW hDj
    dsimp [W]
    by_cases hj : j = idx
    · subst hj; rw [List.getElem_set_self]
    · rw [List.getElem_set_ne (Ne.symm hj)]; exact hDj
  have hrot_pt : ∀ k (hkD : k < (rotL s D).length) (hkW : k < (rotL s W).length),
      ((rotL s D)[k]'hkD = true → (rotL s W)[k]'hkW = true) := by
    intro k hkD hkW hDk
    rw [rotL_getElem s D k hkD] at hDk
    rw [rotL_getElem s W k hkW]
    have hltD : (s + k) % N < D.length := by rw [hlenD]; exact Nat.mod_lt _ hN
    have hltW : (s + k) % N < W.length := by rw [hlenW]; exact Nat.mod_lt _ hN
    have hmD : (s + k) % D.length = (s + k) % N := by rw [hlenD]
    have hmW : (s + k) % W.length = (s + k) % N := by rw [hlenW]
    have hDk' : D[(s + k) % N]'hltD = true := (getElem_congr_s21f _ _ hmD).symm.trans hDk
    exact (getElem_congr_s21f _ _ hmW).trans (hpt ((s + k) % N) hltD hltW hDk')
  have hlen_rotD : (rotL s D).length = N := by rw [rotL_length, hlenD]
  have hlen_rotW : (rotL s W).length = N := by rw [rotL_length, hlenW]
  have hgen : ∀ t ≤ N, ones ((rotL s D).take t) ≤ ones ((rotL s W).take t) := by
    intro t ht
    induction t with
    | zero => simp [ones]
    | succ t ih =>
      rw [ones_take_succ_s21f (rotL s D) t (by rw [hlen_rotD]; exact ht),
        ones_take_succ_s21f (rotL s W) t (by rw [hlen_rotW]; exact ht)]
      have ih1 := ih (by omega)
      by_cases hDt : (rotL s D)[t]'(by rw [hlen_rotD]; exact ht) = true
      · have hWt := hrot_pt t (by rw [hlen_rotD]; exact ht) (by rw [hlen_rotW]; exact ht) hDt
        simp only [hDt, hWt, ↓reduceIte]
        omega
      · simp only [hDt, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        omega
  exact hgen i hi

private theorem ones_set_true_of_false_s21f (l : List Bool) (idx : Nat) (hidx : idx < l.length)
    (hf : l[idx]'hidx = false) : ones (l.set idx true) = ones l + 1 := by
  induction l generalizing idx with
  | nil => simp at hidx
  | cons b bs ih =>
    cases idx with
    | zero =>
      simp only [List.getElem_cons_zero] at hf
      simp only [List.set_cons_zero, ones, hf]
    | succ j =>
      simp only [List.getElem_cons_succ] at hf
      rw [List.set_cons_succ]
      have hih := ih j (Nat.lt_of_succ_lt_succ hidx) hf
      cases b with
      | false =>
        change ones (bs.set j true) = ones bs + 1
        exact hih
      | true =>
        change ones (bs.set j true) + 1 = ones bs + 1 + 1
        omega

private theorem forall_lt_of_range_all_s21f (n : Nat) (p : Nat → Bool)
    (hall : (List.range n).all p = true) : ∀ k, k < n → p k = true := by
  intro k hk
  exact List.all_eq_true.mp hall k (List.mem_range.mpr hk)

private theorem cyclicWindow_getElem_s21f (W : List Bool) (L t k : Nat)
    (h : k < (cyclicWindow W L t).length) (hk : k < (rotL t W).length) :
    (cyclicWindow W L t)[k]'h = (rotL t W)[k]'hk := by
  simp only [cyclicWindow, List.getElem_take]

private theorem tenPositions_gt_half_getElem_s21f (N r j : Nat) (h2r : ¬ (2 * r ≤ N))
    (hj : j < (tenPositions N r).length) (hjm : j < N - r) :
    (tenPositions N r)[j]'hj = ((j + 1) * N + (N - r) - 1) / (N - r) - 2 := by
  have _ := hjm
  unfold tenPositions
  simp only [h2r, ↓reduceIte, List.getElem_map, List.getElem_range]

private theorem getElem_congr_any_s21f {α : Type _} {l : List α} {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) :
    l[i]'hi = l[j]'hj := by
  subst h; rfl

private theorem getElem_set_mod_ne_s21f (D : List Bool) (N idx x : Nat)
    (hD : D.length = N) (hidx : idx < N) (hx : x % N ≠ idx) (hN : 0 < N)
    (h1 : x % (D.set idx true).length < (D.set idx true).length)
    (h2 : x % N < D.length) :
    (D.set idx true)[x % (D.set idx true).length]'h1 = D[x % N]'h2 := by
  have _ := hidx
  have hm : x % (D.set idx true).length = x % N := by rw [List.length_set, hD]
  rw [getElem_congr_s21f _ _ hm]
  exact List.getElem_set_ne (Ne.symm hx) (by rw [List.length_set, hD]; exact Nat.mod_lt _ hN)

private theorem phiFamilyA_rotL_getElem_lt_s21f (N r t k : Nat) (e : List Bool)
    (htk : t + k < N) (hk : k < (rotL t (phiFamilyA N r e)).length) :
    (rotL t (phiFamilyA N r e))[k]'hk =
      (phiLookup (tenPositions N r) e (t + k)).getD
        ((dStar N r)[t + k]'(by rw [dStar_length]; exact htk)) := by
  have hlen : (phiFamilyA N r e).length = N := phiFamilyA_length N r e
  rw [rotL_getElem t (phiFamilyA N r e) k hk]
  have hm : (t + k) % (phiFamilyA N r e).length = t + k := by
    rw [hlen]; exact Nat.mod_eq_of_lt htk
  rw [getElem_congr_s21f _ _ hm]
  · simp only [phiFamilyA, List.getElem_map, List.getElem_range]
    rw [getElem?_pos (dStar N r) (t + k) (by rw [dStar_length]; exact htk)]
    rfl
  · rw [hlen]; exact htk

private theorem q2_witness_bounds_s21f :
    let W2 := (dStar 300 188).set 152 true
    (3 ^ 189 < 2 ^ 300 ∧ 2 ^ 300 < 2 * 3 ^ 189) ∧
      W2.length = 300 ∧ ones W2 = 189 ∧ deficitMinus W2 ≤ 2 ∧
      cycComplexity W2 224 < 300 ∧ 458 * 189 * 300 ^ 14 * 3 ^ 2 < 2 ^ 224 := by
  intro W2
  have h3_2 : 3 ^ 189 < 2 ^ 300 ∧ 2 ^ 300 < 2 * 3 ^ 189 := by
    rw [pow_add2_eq_s21f 2 200 100 300 (by decide),
      ← fastPow_eq_s21f 3 189 (by decide), ← fastPow_eq_s21f 2 200 (by decide),
      ← fastPow_eq_s21f 2 100 (by decide)]
    decide
  have hlen2 : W2.length = 300 := by dsimp [W2]; rw [List.length_set, dStar_length]
  have hd152 : (dStar 300 188)[152]'(by rw [dStar_length]; decide) = false := by
    rw [dStar_getElem_s21f 300 188 152 (by decide)]; decide
  have hone2 : ones W2 = 189 := by
    dsimp [W2]
    rw [ones_set_true_of_false_s21f (dStar 300 188) 152 (by rw [dStar_length]; decide) hd152,
      dStar_ones 300 188 (by decide) (by decide)]
  have hdef2 : deficitMinus W2 ≤ 2 := by
    apply deficitMinus_le_of_spec W2 (by rw [hlen2]; decide) 2
    intro s hs i hi
    rw [hlen2] at hs hi
    rw [hlen2, hone2]
    have hD1 := deficitMinus_spec (dStar 300 188) (by rw [dStar_length]; decide) s
      (by rw [dStar_length]; exact hs) i (by rw [dStar_length]; exact hi)
    have hD_eq := (deficit_dStar_eq_one 300 188 (by decide) (by decide)).1
    rw [dStar_length, dStar_ones 300 188 (by decide) (by decide), hD_eq] at hD1
    have hle := ones_dStar_take_le_set_s21f 300 188 152 s i (by decide) (by decide) (by decide) hs hi
    dsimp [W2] at hle ⊢
    omega
  have hdup2 : cyclicWindow W2 224 153 = cyclicWindow W2 224 228 := by
    have hd_per : ∀ j (hj : j < 300),
        (dStar 300 188)[j]'(by rw [dStar_length]; exact hj) =
        (dStar 300 188)[(j + 75) % 300]'(by rw [dStar_length]; exact Nat.mod_lt _ (by decide)) := by
      intro j hj
      let a := (j + 75) % 300
      let q := (j + 75) / 300
      have hdm : 300 * q + a = j + 75 := Nat.div_add_mod (j + 75) 300
      have hmul0 : a * 188 + 299 + 300 * (q * 188) = j * 188 + 299 + 300 * 47 := by
        have hlin : (300 * q + a) * 188 = (j + 75) * 188 := by rw [hdm]
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 300 q 188] at hlin
        omega
      have hmul1 : (a + 1) * 188 + 299 + 300 * (q * 188) = (j + 1) * 188 + 299 + 300 * 47 := by
        have hlin : (300 * q + a) * 188 = (j + 75) * 188 := by rw [hdm]
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 300 q 188] at hlin
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
        omega
      have hdiv0 : (a * 188 + 299) / 300 + q * 188 = (j * 188 + 299) / 300 + 47 := by
        have h1 := Nat.add_mul_div_left (a * 188 + 299) (q * 188) (by decide : 0 < 300)
        have h2 := Nat.add_mul_div_left (j * 188 + 299) 47 (by decide : 0 < 300)
        omega
      have hdiv1 : ((a + 1) * 188 + 299) / 300 + q * 188 = ((j + 1) * 188 + 299) / 300 + 47 := by
        have h1 := Nat.add_mul_div_left ((a + 1) * 188 + 299) (q * 188) (by decide : 0 < 300)
        have h2 := Nat.add_mul_div_left ((j + 1) * 188 + 299) 47 (by decide : 0 < 300)
        omega
      rw [dStar_getElem_s21f 300 188 j hj, dStar_getElem_s21f 300 188 a (Nat.mod_lt _ (by decide))]
      change decide ((j * 188 + 300 - 1) / 300 < ((j + 1) * 188 + 300 - 1) / 300) =
        decide ((a * 188 + 300 - 1) / 300 < ((a + 1) * 188 + 300 - 1) / 300)
      have hj0 : j * 188 + 300 - 1 = j * 188 + 299 := by omega
      have hj1 : (j + 1) * 188 + 300 - 1 = (j + 1) * 188 + 299 := by omega
      have ha0 : a * 188 + 300 - 1 = a * 188 + 299 := by omega
      have ha1 : (a + 1) * 188 + 300 - 1 = (a + 1) * 188 + 299 := by omega
      rw [hj0, hj1, ha0, ha1]
      exact decide_eq_decide.mpr (by omega)
    have hwin1 : (cyclicWindow W2 224 153).length = 224 := by
      rw [cyclicWindow, List.length_take, rotL_length, hlen2]; decide
    have hwin2 : (cyclicWindow W2 224 228).length = 224 := by
      rw [cyclicWindow, List.length_take, rotL_length, hlen2]; decide
    apply List.ext_getElem (by rw [hwin1, hwin2])
    intro k hk1 hk2
    rw [hwin1] at hk1
    rw [cyclicWindow_getElem_s21f W2 224 153 k _ (by rw [rotL_length, hlen2]; omega),
      cyclicWindow_getElem_s21f W2 224 228 k _ (by rw [rotL_length, hlen2]; omega)]
    rw [rotL_getElem 153 W2 k (by rw [rotL_length, hlen2]; omega),
      rotL_getElem 228 W2 k (by rw [rotL_length, hlen2]; omega)]
    have hne1 : (153 + k) % 300 ≠ 152 := by
      by_cases hlt : 153 + k < 300
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have hsub : 153 + k = (153 + k - 300) + 1 * 300 := by omega
        rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
    have hne2 : (228 + k) % 300 ≠ 152 := by
      by_cases hlt : 228 + k < 300
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have hsub : 228 + k = (228 + k - 300) + 1 * 300 := by omega
        rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
    have hmod_shift : ((153 + k) % 300 + 75) % 300 = (228 + k) % 300 := by
      have h := Nat.add_mod (153 + k) 75 300
      rw [Nat.mod_eq_of_lt (by decide : 75 < 300)] at h
      rw [← h, show 153 + k + 75 = 228 + k from by omega]
    have hW1 : W2[(153 + k) % W2.length]'(Nat.mod_lt _ (by rw [hlen2]; decide)) =
        (dStar 300 188)[(153 + k) % 300]'(by rw [dStar_length]; exact Nat.mod_lt _ (by decide)) :=
      getElem_set_mod_ne_s21f (dStar 300 188) 300 152 (153 + k) (dStar_length 300 188) (by decide) hne1 (by decide) _ _
    have hW2 : W2[(228 + k) % W2.length]'(Nat.mod_lt _ (by rw [hlen2]; decide)) =
        (dStar 300 188)[(228 + k) % 300]'(by rw [dStar_length]; exact Nat.mod_lt _ (by decide)) :=
      getElem_set_mod_ne_s21f (dStar 300 188) 300 152 (228 + k) (dStar_length 300 188) (by decide) hne2 (by decide) _ _
    rw [hW1, hW2, hd_per ((153 + k) % 300) (Nat.mod_lt _ (by decide))]
    exact getElem_congr_s21f _ _ hmod_shift
  have hcyc2 : cycComplexity W2 224 < 300 := by
    have h := cycComplexity_lt_of_dup_s21f W2 224 153 228 (by decide) (by rw [hlen2]; decide) hdup2
    rwa [hlen2] at h
  have hrhs2 : 458 * 189 * 300 ^ 14 * 3 ^ 2 < 2 ^ 224 := by
    rw [← fastPow_eq_s21f 300 14 (by decide), ← fastPow_eq_s21f 2 224 (by decide)]; decide
  exact ⟨h3_2, hlen2, hone2, hdef2, hcyc2, hrhs2⟩

private theorem q3_witness_bounds_s21f :
    let W3 := phiFamilyA 1000 629 (eP7 371)
    2 * 3 ^ 629 ≤ 2 ^ 1000 ∧
      W3.length = 1000 ∧ ones W3 = 629 ∧ deficitMinus W3 ≤ 2 ∧
      cycComplexity W3 22 < 1000 ∧ 629 * 3 ^ 2 < 2 ^ 22 ∧
      cycComplexity W3 199 < 1000 ∧ 458 * 629 * 1000 ^ 14 * 3 ^ 2 < 2 ^ 199 := by
  intro W3
  have ha := familyA_anchors_n1000_n5000.1
  have h23 : 2 * 3 ^ 629 ≤ 2 ^ 1000 := ha.2.2.1
  have hlen3 : W3.length = 1000 := ha.2.2.2.1
  have hone3 : ones W3 = 629 := ha.2.2.2.2.1
  have hdef3 : deficitMinus W3 ≤ 2 := ha.2.2.2.2.2.1
  have hcyc22 : cycComplexity W3 22 < 1000 := ha.2.2.2.2.2.2.2.1
  have hdup199 : cyclicWindow W3 199 187 = cyclicWindow W3 199 470 := by
    let ps := tenPositions 1000 629
    let e := eP7 371
    have hA := familyA_10_positions_disjoint 1000 629 (by decide) (by decide)
    have hm : Nat.min 629 (1000 - 629) = 371 := by decide
    have hps_len : ps.length = 371 := by dsimp [ps]; rw [tenPositions_length_s21f, hm]
    have hgap : ∀ j1 j2 (h1 : j1 < ps.length) (h2 : j2 < ps.length), j1 < j2 → ps[j1] + 2 ≤ ps[j2] := by
      intro j1 j2 h1 h2 hij
      exact hA.2.2.2.2.1 j1 j2 (by rw [hm, ← hps_len]; exact h1) (by rw [hm, ← hps_len]; exact h2) hij
    have he_len : e.length = 371 := eP7_length 371
    have hps_eq : ∀ j (hj : j < 371), ps[j]'(by rw [hps_len]; exact hj) = ((j + 1) * 1000 + 370) / 371 - 2 := by
      intro j hj
      exact tenPositions_gt_half_getElem_s21f 1000 629 j (by decide) (by rw [hps_len]; exact hj) (by omega)
    have hp68 : ps[68]'(by rw [hps_len]; decide) = 184 := by rw [hps_eq 68 (by decide)]
    have hp69 : ps[69]'(by rw [hps_len]; decide) = 187 := by rw [hps_eq 69 (by decide)]
    have hp142 : ps[142]'(by rw [hps_len]; decide) = 384 := by rw [hps_eq 142 (by decide)]
    have hp143 : ps[143]'(by rw [hps_len]; decide) = 387 := by rw [hps_eq 143 (by decide)]
    have hp173 : ps[173]'(by rw [hps_len]; decide) = 468 := by rw [hps_eq 173 (by decide)]
    have hp174 : ps[174]'(by rw [hps_len]; decide) = 470 := by rw [hps_eq 174 (by decide)]
    have hp247 : ps[247]'(by rw [hps_len]; decide) = 667 := by rw [hps_eq 247 (by decide)]
    have hp248 : ps[248]'(by rw [hps_len]; decide) = 670 := by rw [hps_eq 248 (by decide)]
    have hps_shift : ∀ u (hu : u < 74),
        ps[174 + u]'(by rw [hps_len]; omega) = ps[69 + u]'(by rw [hps_len]; omega) + 283 := by
      intro u hu
      rw [hps_eq (174 + u) (by omega), hps_eq (69 + u) (by omega)]
      have hchk := forall_lt_of_range_all_s21f 74
        (fun x => decide (((174 + x + 1) * 1000 + 370) / 371 - 2 = ((69 + x + 1) * 1000 + 370) / 371 - 2 + 283))
        (by decide) u hu
      exact of_decide_eq_true hchk
    have he_eq : ∀ u (hu : u < 74),
        e[174 + u]'(by rw [he_len]; omega) = e[69 + u]'(by rw [he_len]; omega) := by
      intro u hu
      have he_rw : e = repeatWord 53 P7Block := by
        dsimp [e, eP7]
        rw [List.append_nil]
      have hg1 : (repeatWord 53 P7Block)[174 + u]'(by rw [repeatWord_length_s21]; change 174 + u < 53 * 7; omega) =
          P7Block[(174 + u) % 7]'(Nat.mod_lt _ (by decide)) :=
        repeatWord_getElem_s21f 53 P7Block (by decide) (174 + u) (by change 174 + u < 53 * 7; omega)
      have hg2 : (repeatWord 53 P7Block)[69 + u]'(by rw [repeatWord_length_s21]; change 69 + u < 53 * 7; omega) =
          P7Block[(69 + u) % 7]'(Nat.mod_lt _ (by decide)) :=
        repeatWord_getElem_s21f 53 P7Block (by decide) (69 + u) (by change 69 + u < 53 * 7; omega)
      simp only [he_rw]
      rw [hg1, hg2]
      have hmod7 : (174 + u) % 7 = (69 + u) % 7 := by
        rw [show 174 + u = (69 + u) + 15 * 7 from by omega, Nat.add_mul_mod_self_right]
      exact getElem_congr_s21f _ _ hmod7
    have hwrap : ∀ k < 200, ((187 + k) * 629 + 999) % 1000 < 993 := by
      intro k hk
      exact of_decide_eq_true (forall_lt_of_range_all_s21f 200
        (fun x => decide (((187 + x) * 629 + 999) % 1000 < 993)) (by decide) k hk)
    have hd_shift : ∀ k (hk : k < 199),
        (dStar 1000 629)[187 + k]'(by rw [dStar_length]; omega) =
        (dStar 1000 629)[470 + k]'(by rw [dStar_length]; omega) := by
      intro k hk
      rw [dStar_getElem_s21f 1000 629 (187 + k) (by omega), dStar_getElem_s21f 1000 629 (470 + k) (by omega)]
      have hw0 := hwrap k (by omega)
      have hw1 := hwrap (k + 1) (by omega)
      have hdiv_step : ∀ x, x % 1000 < 993 → (x + 283 * 629) / 1000 = x / 1000 + 178 := by
        intro x hxm
        have hdm := Nat.div_add_mod x 1000
        have heq : x + 283 * 629 = (x % 1000 + 7) + (x / 1000 + 178) * 1000 := by omega
        rw [heq, Nat.add_mul_div_right _ _ (by decide : 0 < 1000), Nat.div_eq_of_lt (by omega : x % 1000 + 7 < 1000), Nat.zero_add]
      have h0 : ((470 + k) * 629 + 1000 - 1) / 1000 = ((187 + k) * 629 + 1000 - 1) / 1000 + 178 := by
        have hsub : (470 + k) * 629 + 1000 - 1 = ((187 + k) * 629 + 999) + 283 * 629 := by
          rw [show 470 + k = (187 + k) + 283 from by omega, Nat.add_mul]; omega
        rw [hsub, hdiv_step _ hw0, show (187 + k) * 629 + 1000 - 1 = (187 + k) * 629 + 999 from by omega]
      have h1 : ((470 + k + 1) * 629 + 1000 - 1) / 1000 = ((187 + k + 1) * 629 + 1000 - 1) / 1000 + 178 := by
        have hsub : (470 + k + 1) * 629 + 1000 - 1 = ((187 + (k + 1)) * 629 + 999) + 283 * 629 := by
          rw [show 470 + k + 1 = (187 + (k + 1)) + 283 from by omega, Nat.add_mul]; omega
        rw [hsub, hdiv_step _ hw1, show (187 + k + 1) * 629 + 1000 - 1 = (187 + (k + 1)) * 629 + 999 from by omega]
      rw [h0, h1]
      exact decide_eq_decide.mpr (by omega)
    have hwin1 : (cyclicWindow W3 199 187).length = 199 := by
      rw [cyclicWindow, List.length_take, rotL_length, hlen3]; decide
    have hwin2 : (cyclicWindow W3 199 470).length = 199 := by
      rw [cyclicWindow, List.length_take, rotL_length, hlen3]; decide
    apply List.ext_getElem (by rw [hwin1, hwin2])
    intro k hk1 hk2
    rw [hwin1] at hk1
    rw [cyclicWindow_getElem_s21f W3 199 187 k _ (by rw [rotL_length, hlen3]; omega),
      cyclicWindow_getElem_s21f W3 199 470 k _ (by rw [rotL_length, hlen3]; omega)]
    rw [phiFamilyA_rotL_getElem_lt_s21f 1000 629 187 k (eP7 371) (by omega) _,
      phiFamilyA_rotL_getElem_lt_s21f 1000 629 470 k (eP7 371) (by omega) _]
    change (phiLookup ps e (187 + k)).getD ((dStar 1000 629)[187 + k]'(by rw [dStar_length]; omega)) =
      (phiLookup ps e (470 + k)).getD ((dStar 1000 629)[470 + k]'(by rw [dStar_length]; omega))
    rw [hd_shift k hk1]
    have hpl1 := phiLookup_spec_s21f ps e (187 + k) hgap
    have hpl2 := phiLookup_spec_s21f ps e (470 + k) hgap
    have hj_bound1 : ∀ j (hj1 : j < ps.length) (hval : ps[j]'hj1 = 187 + k ∨ ps[j]'hj1 + 1 = 187 + k),
        69 ≤ j ∧ j < 69 + 74 := by
      intro j hj1 hval
      have hj_gt : 68 < j := by
        by_cases hle : j ≤ 68
        · have : ps[j]'hj1 ≤ 184 := by
            by_cases heq : j = 68
            · subst heq; exact Nat.le_of_eq hp68
            · have := hgap j 68 hj1 (by rw [hps_len]; decide) (by omega); omega
          omega
        · omega
      have hj_lt : j < 143 := by
        by_cases hge : 143 ≤ j
        · have : 387 ≤ ps[j]'hj1 := by
            by_cases heq : j = 143
            · subst heq; exact Nat.le_of_eq hp143.symm
            · have := hgap 143 j (by rw [hps_len]; decide) hj1 (by omega); omega
          omega
        · omega
      omega
    have hj_bound2 : ∀ j (hj1 : j < ps.length) (hval : ps[j]'hj1 = 470 + k ∨ ps[j]'hj1 + 1 = 470 + k),
        174 ≤ j ∧ j < 174 + 74 := by
      intro j hj1 hval
      have hj_gt : 173 < j := by
        by_cases hle : j ≤ 173
        · have : ps[j]'hj1 ≤ 468 := by
            by_cases heq : j = 173
            · subst heq; exact Nat.le_of_eq hp173
            · have := hgap j 173 hj1 (by rw [hps_len]; decide) (by omega); omega
          omega
        · omega
      have hj_lt : j < 248 := by
        by_cases hge : 248 ≤ j
        · have : 670 ≤ ps[j]'hj1 := by
            by_cases heq : j = 248
            · subst heq; exact Nat.le_of_eq hp248.symm
            · have := hgap 248 j (by rw [hps_len]; decide) hj1 (by omega); omega
          omega
        · omega
      omega
    have hiffF : phiLookup ps e (187 + k) = some false ↔ phiLookup ps e (470 + k) = some false := by
      rw [hpl1.1, hpl2.1]
      constructor
      · rintro ⟨j, hj1, hj2, hej, hjp⟩
        obtain ⟨hjlo, hjhi⟩ := hj_bound1 j hj1 (Or.inl hjp)
        let u := j - 69
        have hu : u < 74 := by omega
        have he1 := he_eq u hu
        have he2 : e[69 + u]'(by rw [he_len]; omega) = e[j]'hj2 :=
          getElem_congr_any_s21f (l := e) (by rw [he_len]; omega) hj2 (by omega)
        have hp1 := hps_shift u hu
        have hp2 : ps[69 + u]'(by rw [hps_len]; omega) = ps[j]'hj1 :=
          getElem_congr_any_s21f (l := ps) (by rw [hps_len]; omega) hj1 (by omega)
        refine ⟨174 + u, by rw [hps_len]; omega, by rw [he_len]; omega, he1.trans (he2.trans hej), by omega⟩
      · rintro ⟨j, hj1, hj2, hej, hjp⟩
        obtain ⟨hjlo, hjhi⟩ := hj_bound2 j hj1 (Or.inl hjp)
        let u := j - 174
        have hu : u < 74 := by omega
        have he1 := (he_eq u hu).symm
        have he2 : e[174 + u]'(by rw [he_len]; omega) = e[j]'hj2 :=
          getElem_congr_any_s21f (l := e) (by rw [he_len]; omega) hj2 (by omega)
        have hp1 := hps_shift u hu
        have hp2 : ps[174 + u]'(by rw [hps_len]; omega) = ps[j]'hj1 :=
          getElem_congr_any_s21f (l := ps) (by rw [hps_len]; omega) hj1 (by omega)
        refine ⟨69 + u, by rw [hps_len]; omega, by rw [he_len]; omega, he1.trans (he2.trans hej), by omega⟩
    have hiffT : phiLookup ps e (187 + k) = some true ↔ phiLookup ps e (470 + k) = some true := by
      rw [hpl1.2, hpl2.2]
      constructor
      · rintro ⟨j, hj1, hj2, hej, hjp⟩
        obtain ⟨hjlo, hjhi⟩ := hj_bound1 j hj1 (Or.inr hjp)
        let u := j - 69
        have hu : u < 74 := by omega
        have he1 := he_eq u hu
        have he2 : e[69 + u]'(by rw [he_len]; omega) = e[j]'hj2 :=
          getElem_congr_any_s21f (l := e) (by rw [he_len]; omega) hj2 (by omega)
        have hp1 := hps_shift u hu
        have hp2 : ps[69 + u]'(by rw [hps_len]; omega) = ps[j]'hj1 :=
          getElem_congr_any_s21f (l := ps) (by rw [hps_len]; omega) hj1 (by omega)
        refine ⟨174 + u, by rw [hps_len]; omega, by rw [he_len]; omega, he1.trans (he2.trans hej), by omega⟩
      · rintro ⟨j, hj1, hj2, hej, hjp⟩
        obtain ⟨hjlo, hjhi⟩ := hj_bound2 j hj1 (Or.inr hjp)
        let u := j - 174
        have hu : u < 74 := by omega
        have he1 := (he_eq u hu).symm
        have he2 : e[174 + u]'(by rw [he_len]; omega) = e[j]'hj2 :=
          getElem_congr_any_s21f (l := e) (by rw [he_len]; omega) hj2 (by omega)
        have hp1 := hps_shift u hu
        have hp2 : ps[174 + u]'(by rw [hps_len]; omega) = ps[j]'hj1 :=
          getElem_congr_any_s21f (l := ps) (by rw [hps_len]; omega) hj1 (by omega)
        refine ⟨69 + u, by rw [hps_len]; omega, by rw [he_len]; omega, he1.trans (he2.trans hej), by omega⟩
    have hopt : phiLookup ps e (187 + k) = phiLookup ps e (470 + k) := by
      cases h1 : phiLookup ps e (187 + k) with
      | none =>
        cases h2 : phiLookup ps e (470 + k) with
        | none => rfl
        | some b =>
          cases b
          · have := hiffF.mpr h2; rw [h1] at this; cases this
          · have := hiffT.mpr h2; rw [h1] at this; cases this
      | some b1 =>
        cases b1
        · exact (hiffF.mp h1).symm
        · exact (hiffT.mp h1).symm
    rw [hopt]
  have hcyc199 : cycComplexity W3 199 < 1000 := by
    have h := cycComplexity_lt_of_dup_s21f W3 199 187 470 (by decide) (by rw [hlen3]; decide) hdup199
    rwa [hlen3] at h
  have hr1 : 629 * 3 ^ 2 < 2 ^ 22 := by decide
  have hr2 : 458 * 629 * 1000 ^ 14 * 3 ^ 2 < 2 ^ 199 := by
    rw [← fastPow_eq_s21f 1000 14 (by decide), ← fastPow_eq_s21f 2 199 (by decide)]; decide
  exact ⟨h23, hlen3, hone3, hdef3, hcyc22, hr1, hcyc199, hr2⟩

/-- **Theorem O5 (`cde_rational_Z2_witnesses`, No-Go #32, Tier 1, `(c)`)**:
    Explicit `Z/2`-rational / synthetic non-primitive words satisfying `deficitMinus W ≤ 2`
    while violating `cycComplexity W L = N` inside CDE thresholds:
    - **`Q1 (36, 22)`**: `W1 = dStar 15 9 ++ [1,1,1,0,0,1] ++ dStar 15 9` (`2 * 3^22 ≤ 2^36`, `11 ∣ 2^36 - 3^22`,
      `∀ s < 36, 11 ∣ wordC (rotL s W1)`, `deficitMinus W1 ≤ 2`, `cycComplexity W1 8 < 36`,
      `22 * 3^2 < 2^8`, `cycComplexity W1 27 < 36`);
    - **`Q2 (300, 189)`**: `W2 = (dStar 300 188).set 152 true` (`3^189 < 2^300 < 2*3^189`,
      `deficitMinus W2 ≤ 2`, `cycComplexity W2 224 < 300`, `458 * 189 * 300^14 * 3^2 < 2^224`);
    - **`Q3 (1000, 629)`**: `W3 = phiFamilyA 1000 629 (eP7 371)` (`2 * 3^629 ≤ 2^1000`,
      `deficitMinus W3 ≤ 2`, `cycComplexity W3 22 < 1000`, `cycComplexity W3 199 < 1000`). -/
theorem cde_rational_Z2_witnesses :
    (let W1 := dStar 15 9 ++ [true, true, true, false, false, true] ++ dStar 15 9;
      (3 ^ 22 < 2 ^ 36 ∧ 2 * 3 ^ 22 ≤ 2 ^ 36) ∧
      11 ∣ (2 ^ 36 - 3 ^ 22) ∧ (∀ s < 36, 11 ∣ wordC (rotL s W1)) ∧
      W1.length = 36 ∧ ones W1 = 22 ∧ deficitMinus W1 ≤ 2 ∧
      cycComplexity W1 8 < 36 ∧ 22 * 3 ^ 2 < 2 ^ 8 ∧ cycComplexity W1 27 < 36) ∧
    (let W2 := (dStar 300 188).set 152 true;
      (3 ^ 189 < 2 ^ 300 ∧ 2 ^ 300 < 2 * 3 ^ 189) ∧
      W2.length = 300 ∧ ones W2 = 189 ∧ deficitMinus W2 ≤ 2 ∧
      cycComplexity W2 224 < 300 ∧ 458 * 189 * 300 ^ 14 * 3 ^ 2 < 2 ^ 224) ∧
    (let W3 := phiFamilyA 1000 629 (eP7 371);
      2 * 3 ^ 629 ≤ 2 ^ 1000 ∧
      W3.length = 1000 ∧ ones W3 = 629 ∧ deficitMinus W3 ≤ 2 ∧
      cycComplexity W3 22 < 1000 ∧ 629 * 3 ^ 2 < 2 ^ 22 ∧
      cycComplexity W3 199 < 1000 ∧ 458 * 629 * 1000 ^ 14 * 3 ^ 2 < 2 ^ 199) := by
  refine ⟨?_, q2_witness_bounds_s21f, q3_witness_bounds_s21f⟩
  intro W1
  let W1lit : List Bool :=
    [true, true, false, true, false, true, true, false, true, false, true, true, false, true, false,
     true, true, true, false, false, true,
     true, true, false, true, false, true, true, false, true, false, true, true, false, true, false]
  have hW1_eq : W1 = W1lit := by decide
  have h1 : 3 ^ 22 < 2 ^ 36 ∧ 2 * 3 ^ 22 ≤ 2 ^ 36 := by decide
  have hdiv : 11 ∣ (2 ^ 36 - 3 ^ 22) := by decide
  have hrot : ∀ s < 36, 11 ∣ wordC (rotL s W1) := by decide
  have hlen1 : W1.length = 36 := by decide
  have hone1 : ones W1 = 22 := by decide
  have hdef1 : deficitMinus W1 ≤ 2 := by
    apply deficitMinus_le_of_spec W1 (by rw [hlen1]; decide) 2
    intro s hs i hi
    rw [hlen1] at hs hi
    rw [hlen1, hone1, hW1_eq]
    have hall := forall_lt_of_range_all_s21f 36
      (fun s0 => (List.range 37).all fun i0 => decide (i0 * 22 ≤ 36 * (ones ((rotL s0 W1lit).take i0) + 2)))
      (by decide) s hs
    exact of_decide_eq_true (forall_lt_of_range_all_s21f 37
      (fun i0 => decide (i0 * 22 ≤ 36 * (ones ((rotL s W1lit).take i0) + 2))) hall i (by omega))
  have hdup8 : cyclicWindow W1 8 0 = cyclicWindow W1 8 5 := by decide
  have hcyc8 : cycComplexity W1 8 < 36 := by
    have h := cycComplexity_lt_of_dup_s21f W1 8 0 5 (by decide) (by rw [hlen1]; decide) hdup8
    rwa [hlen1] at h
  have hr8 : 22 * 3 ^ 2 < 2 ^ 8 := by decide
  have hdup27 : cyclicWindow W1 27 21 = cyclicWindow W1 27 26 := by decide
  have hcyc27 : cycComplexity W1 27 < 36 := by
    have h := cycComplexity_lt_of_dup_s21f W1 27 21 26 (by decide) (by rw [hlen1]; decide) hdup27
    rwa [hlen1] at h
  exact ⟨h1, hdiv, hrot, hlen1, hone1, hdef1, hcyc8, hr8, hcyc27⟩

/-- **No-Go #32 Bundle (`nogo32_cde_capability_ceiling_and_typical_obstruction`, Tier 1, `(c)`, `不缩小 R`)**:
    Joint obstruction explaining why CDE (`theorem_CDE_param`) cannot by itself exclude typical
    primitive cycles without stronger structural / arithmetic bounds:
    1) **Algebraic capability ceiling instantiated at `B = N` (NOT an exclusion premise; zero Tier 5 axiom)**:
       if `2^N ≤ N * (2^N - 3^r)` then `N * r * 3^(deficitMinus (parityWord N x0)) < 2^(L + 1)`
       forces `cycComplexity (parityWord N x0) L = N`;
    2) **Universal & fixed-`r` counting sparsity (`cde_counting_bound_all`, `cde_counting_bound_r`)**;
    3) **Typical uniqueness scales (`L_typ` for `N ≥ 26`, `L_typ**` for `N ≥ 98`, `E-FAM-9`)**:
       for `N ≥ 98` and balanced `r`, the non-maximal-complexity fraction is `< 1 / (2 * N)`;
    4) **`Z/2`-rational and synthetic parity-word obstructions (`Q1`, `Q2`, `Q3`)**. -/
theorem nogo32_cde_capability_ceiling_and_typical_obstruction :
    (∀ (N r L x0 : Nat), 2 ≤ N → 1 ≤ r → r < N →
      iterT N x0 = x0 → oddCount N x0 = r →
      (∀ i j, i < j → j < N → iterT i x0 ≠ iterT j x0) →
      2 ^ N ≤ N * (2 ^ N - 3 ^ r) →
      N * r * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ (L + 1) →
      cycComplexity (parityWord N x0) L = N) ∧
    (∀ (N L : Nat), 1 ≤ L → 2 * L ≤ N →
      ((allBoolLists N).filter fun W => decide (cycComplexity W L < N)).length ≤
        (N * (N - 1) / 2) * 2 ^ (N - L)) ∧
    (∀ (N r L : Nat), 1 ≤ L → 2 * L ≤ N → 1 ≤ r → r < N →
      ((allBoolLists N).filter fun W => decide (ones W = r ∧ cycComplexity W L < N)).length * N ^ L ≤
        (N * (N - 1) / 2) * (N + 1) * binCoeff N r * (Nat.max r (N - r)) ^ L) ∧
    ((∀ N : Nat, 26 ≤ N →
        let L_typ := 2 * ceilLog2 N + 2
        let badAll := (allBoolLists N).filter fun W => decide (cycComplexity W L_typ < N)
        2 * L_typ ≤ N ∧ badAll.length * 8 < 2 ^ N) ∧
      (∀ N : Nat, 98 ≤ N →
        let L_typ_star := 7 * ceilLog2 N
        2 * L_typ_star ≤ N ∧
          (∀ r : Nat, 1 ≤ r → r < N → 3 * Nat.max r (N - r) ≤ 2 * N →
            let badR := (allBoolLists N).filter fun W => decide (ones W = r ∧ cycComplexity W L_typ_star < N)
            badR.length * (2 * N) ≤ binCoeff N r))) ∧
    ((let W1 := dStar 15 9 ++ [true, true, true, false, false, true] ++ dStar 15 9;
        11 ∣ (2 ^ 36 - 3 ^ 22) ∧ (∀ s < 36, 11 ∣ wordC (rotL s W1)) ∧
        deficitMinus W1 ≤ 2 ∧ cycComplexity W1 8 < 36 ∧ cycComplexity W1 27 < 36) ∧
      (let W2 := (dStar 300 188).set 152 true;
        W2.length = 300 ∧ ones W2 = 189 ∧ deficitMinus W2 ≤ 2 ∧
        cycComplexity W2 224 < 300 ∧ 458 * 189 * 300 ^ 14 * 3 ^ 2 < 2 ^ 224) ∧
      (let W3 := phiFamilyA 1000 629 (eP7 371);
        W3.length = 1000 ∧ ones W3 = 629 ∧ deficitMinus W3 ≤ 2 ∧
        cycComplexity W3 22 < 1000 ∧ cycComplexity W3 199 < 1000 ∧
        458 * 629 * 1000 ^ 14 * 3 ^ 2 < 2 ^ 199)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro N r L x0 hN hr hrN hcyc hodd hprim hB hL2
    exact (cde_capability_ceiling_param_B N r N L x0 hN hr hrN hcyc hodd hprim hB).2 hL2
  · intro N L hL h2L
    exact (cde_counting_bound_all N L hL h2L).2.2
  · intro N r L hL h2L hr hrN
    exact (cde_counting_bound_r N r L hL h2L hr hrN).2.2
  · refine ⟨fun N hN => ?_, fun N hN => ?_⟩
    · have h := cde_typical_uniqueness_bounds.1 N hN
      exact ⟨h.2.1, h.2.2.2⟩
    · have h := cde_typical_uniqueness_bounds.2 N hN
      exact ⟨h.2.1, h.2.2.2⟩
  · refine ⟨?_, ?_, ?_⟩
    · have h1 := cde_rational_Z2_witnesses.1
      exact ⟨h1.2.1, h1.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2⟩
    · have h2 := cde_rational_Z2_witnesses.2.1
      exact ⟨h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2⟩
    · have h3 := cde_rational_Z2_witnesses.2.2
      exact ⟨h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2⟩












