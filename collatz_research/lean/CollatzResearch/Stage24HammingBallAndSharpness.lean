import CollatzResearch.Stage19ChristoffelExtremal
import CollatzResearch.Stage19Half2Results
import CollatzResearch.Stage20KnightReversal
import CollatzResearch.Stage20Half2Results
import CollatzResearch.Stage21ComplexityDeficit
import CollatzResearch.Stage21HighEntropyFamilies
import CollatzResearch.Stage23GenericNoGo
import CollatzResearch.Stage24SwapBallT5

/-!
# Stage 24: `Theorem T6` (`L^0` Hamming Ball), Two-Ball Incomparability, and `No-Go #38`
  (`Stage24HammingBallAndSharpness.lean`, Module #113)
Pure-`Init` Lean `v4.14.0` formalization (standard kernel axioms `{propext, Classical.choice, Quot.sound}` only;
complete kernel-checked proofs without placeholders or external libraries).
**Epistemic Lock**:
- The Collatz conjecture and Half II (No Nontrivial Positive-Integer Cycles) remain unproven.
- `Theorem T6` belongs strictly to the non-generic metric-ball `缩小 R` line permitted by
  `theory/51D_HALF2_GENERIC_FREEZE.md`, lying inside `No-Go #32`'s typical-word boundary
  (`h = O(r^{1/2})` vs typical `d_H = Θ(r)`). It does NOT lift the generic pointwise sweep freeze.
- `No-Go #38` (`nogo38_cde_metric_ball_exponent_sharpness`) proves even ideal Tier-5 (`B = N`) and
  `F = 1` CDE cannot improve the `k = O(r^{2/3})` or `h = O(r^{1/2})` metric-ball exponents.
-/
namespace CollatzResearch

/-! ## Section 0: Local Pure-`Init` Arithmetic & Word Helpers (`(d)`) -/
private theorem div_mono_s24 {a b c : Nat} (hc : 0 < c) (hab : a ≤ b) : a / c ≤ b / c := (Nat.le_div_iff_mul_le hc).mpr (Nat.le_trans (by rw [Nat.mul_comm]; exact Nat.mul_div_le a c) hab)
private theorem nat_div_lt_mul_succ_s24 (a c : Nat) (hc : 0 < c) : a < c * (a / c + 1) := by have h1 := Nat.div_add_mod a c; have h2 := Nat.mod_lt a hc; rw [Nat.mul_add, Nat.mul_one]; omega
private theorem pow_lt_pow_left_s24 {a b k : Nat} (hab : a < b) (hk : 1 ≤ k) : a ^ k < b ^ k := by
  by_cases ha0 : a = 0
  · subst ha0; rw [Nat.zero_pow (by omega)]; exact Nat.pow_pos (by omega)
  · induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simpa using hab
      | succ k' => have hih := ih (by omega); rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hih (by omega)) (Nat.mul_le_mul_left _ (by omega))
private theorem bitLen_mono_s24 {a b : Nat} (hab : a ≤ b) : bitLen a ≤ bitLen b := by
  by_cases ha : a = 0
  · subst ha; rw [(bitLen_spec 0).1.mp rfl]; exact Nat.zero_le _
  · have hsa := (bitLen_spec a).2 (by omega); have hsb := (bitLen_spec b).2 (by omega); apply Classical.byContradiction; intro hgt
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : bitLen b ≤ bitLen a - 1); omega
private theorem bitLen_eq_of_bounds_s24 {r m : Nat} (hm : 1 ≤ m) (hlo : 2 ^ (m - 1) ≤ r) (hhi : r < 2 ^ m) : bitLen r = m := by
  have hr1 : 1 ≤ r := Nat.le_trans (Nat.pow_pos (by decide)) hlo; have hs := (bitLen_spec r).2 hr1
  have he1 : m - 1 < bitLen r := by
    apply Classical.byContradiction; intro h
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : bitLen r ≤ m - 1); omega
  have he2 : bitLen r - 1 < m := by
    apply Classical.byContradiction; intro h
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : m ≤ bitLen r - 1); omega
  omega
private theorem bitLen_pred_pow2_s24 (m : Nat) (hm : 1 ≤ m) : bitLen (2 ^ m - 1) = m :=
  bitLen_eq_of_bounds_s24 hm (by
    have hpos : 1 ≤ 2 ^ (m - 1) := Nat.pow_pos (by decide)
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      have : m = (m - 1) + 1 := (by omega)
      conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
    omega) (by have : 1 ≤ 2 ^ m := Nat.pow_pos (by decide); omega)
private theorem natSqrt_mono_s24 {a b : Nat} (hab : a ≤ b) : natSqrt a ≤ natSqrt b := by
  have ha := (natSqrt_spec a).1; have hb := (natSqrt_spec b).2; apply Classical.byContradiction; intro hgt
  have hle : natSqrt b + 1 ≤ natSqrt a := (by omega); have hpow : (natSqrt b + 1) ^ 2 ≤ (natSqrt a) ^ 2 := (by rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hle hle); omega
private theorem le_natSqrt_iff_s24 {a n : Nat} : a ≤ natSqrt n ↔ a ^ 2 ≤ n := by
  constructor
  · intro h; have hsq := (natSqrt_spec n).1; have hmul : a ^ 2 ≤ (natSqrt n) ^ 2 := (by rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul h h); omega
  · intro h; have hsq := (natSqrt_spec n).2; apply Classical.byContradiction; intro hgt
    have hle : natSqrt n + 1 ≤ a := (by omega); have hpow : (natSqrt n + 1) ^ 2 ≤ a ^ 2 := (by rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hle hle); omega
private theorem sq_add_s24 (a b : Nat) : (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 := by rw [Nat.pow_two, Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm b a]; omega
private theorem nat_min_le_min_s24 {a b c d : Nat} (hac : a ≤ c) (hbd : b ≤ d) : Nat.min a b ≤ Nat.min c d := Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) hac, Nat.le_trans (Nat.min_le_right _ _) hbd⟩
private theorem nat_max_le_max_s24 {a b c d : Nat} (hac : a ≤ c) (hbd : b ≤ d) : Nat.max a b ≤ Nat.max c d := Nat.max_le.mpr ⟨Nat.le_trans hac (Nat.le_max_left _ _), Nat.le_trans hbd (Nat.le_max_right _ _)⟩
private theorem sq_le_sq_s24 {a b : Nat} (h : a ≤ b) : a ^ 2 ≤ b ^ 2 := by rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul h h
private theorem nat_max_min_eq_right_s24 (a b : Nat) (h1 : 1 ≤ b) (hb : b ≤ a) : Nat.max 1 (Nat.min a b) = b := by have hmin : Nat.min a b = b := Nat.le_antisymm (Nat.min_le_right _ _) (Nat.le_min.mpr ⟨hb, Nat.le_refl _⟩); rw [hmin]; exact Nat.le_antisymm (Nat.max_le.mpr ⟨h1, Nat.le_refl _⟩) (Nat.le_max_right _ _)
private theorem nat_max_min_eq_left_s24 (a b : Nat) (h1 : 1 ≤ a) (ha : a ≤ b) : Nat.max 1 (Nat.min a b) = a := by have hmin : Nat.min a b = a := Nat.le_antisymm (Nat.min_le_left _ _) (Nat.le_min.mpr ⟨Nat.le_refl _, ha⟩); rw [hmin]; exact Nat.le_antisymm (Nat.max_le.mpr ⟨h1, Nat.le_refl _⟩) (Nat.le_max_right _ _)
private theorem bitLen_ge_of_pow2_le_s24 {r k : Nat} (hr : 1 ≤ r) (hpow : 2 ^ k ≤ r) : k + 1 ≤ bitLen r := by
  have hlt := ((bitLen_spec r).2 (by omega)).2; apply Classical.byContradiction; intro h
  have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : bitLen r ≤ k); omega
private theorem bitLen_le_of_lt_pow2_s24 {r k : Nat} (hr : 1 ≤ r) (hlt : r < 2 ^ k) : bitLen r ≤ k := by
  have hge := ((bitLen_spec r).2 (by omega)).1; apply Classical.byContradiction; intro h
  have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : k ≤ bitLen r - 1); omega
private theorem repeatWord_length_s24 (q : Nat) (w : List Bool) : (repeatWord q w).length = q * w.length := by
  induction q with | zero => simp [repeatWord] | succ q ih => simp [repeatWord, List.length_append, ih, Nat.succ_mul, Nat.add_comm]
private theorem ones_repeatWord_s24 (q : Nat) (w : List Bool) : ones (repeatWord q w) = q * ones w := by
  induction q with | zero => simp [repeatWord, ones] | succ q ih => simp [repeatWord, ones_append, ih, Nat.succ_mul, Nat.add_comm]
private theorem repeatWord_getElem_s24 (q : Nat) (w : List Bool) (hw : 0 < w.length) (j : Nat) (hj : j < (repeatWord q w).length) : (repeatWord q w)[j]'hj = w[j % w.length]'(Nat.mod_lt j hw) := by
  induction q generalizing j with
  | zero => simp [repeatWord] at hj
  | succ q ih =>
    simp only [repeatWord] at hj ⊢; by_cases hjw : j < w.length
    · rw [List.getElem_append_left hjw]; congr 1; exact (Nat.mod_eq_of_lt hjw).symm
    · have hj_ge : w.length ≤ j := by omega
      rw [List.getElem_append_right hj_ge]; have hj' : j - w.length < (repeatWord q w).length := (by simp only [List.length_append] at hj; omega); rw [ih (j - w.length) hj']; congr 1; have hmod : (j - w.length + 1 * w.length) % w.length = (j - w.length) % w.length := Nat.add_mul_mod_self_right _ 1 w.length; rw [← hmod, Nat.one_mul, Nat.sub_add_cancel hj_ge]
private theorem rotL_repeatWord_s24 (s q : Nat) (w : List Bool) (hw : 0 < w.length) : rotL s (repeatWord q w) = repeatWord q (rotL (s % w.length) w) := by
  cases q with
  | zero => simp [repeatWord, rotL]
  | succ q' =>
    have hq_pos : 1 ≤ q' + 1 := (by omega); have hlen1 : (rotL s (repeatWord (q' + 1) w)).length = (q' + 1) * w.length := (by rw [rotL_length, repeatWord_length_s24]); have hlen2 : (repeatWord (q' + 1) (rotL (s % w.length) w)).length = (q' + 1) * w.length := (by rw [repeatWord_length_s24, rotL_length]); have hlen_rw : 0 < (rotL (s % w.length) w).length := (by rw [rotL_length]; exact hw)
    have hlen_rw0 : 0 < (repeatWord (q' + 1) w).length := (by rw [repeatWord_length_s24]; exact Nat.mul_pos hq_pos hw); apply List.ext_getElem (by omega)
    intro j hj1 hj2; rw [rotL_getElem s (repeatWord (q' + 1) w) j hj1]; have hmod_lt : (s + j) % (repeatWord (q' + 1) w).length < (repeatWord (q' + 1) w).length := Nat.mod_lt _ hlen_rw0; rw [repeatWord_getElem_s24 (q' + 1) w hw _ hmod_lt]; rw [repeatWord_getElem_s24 (q' + 1) (rotL (s % w.length) w) hlen_rw j hj2]; have hmod_lt2 : j % (rotL (s % w.length) w).length < (rotL (s % w.length) w).length := Nat.mod_lt _ hlen_rw
    rw [rotL_getElem (s % w.length) w _ hmod_lt2]; congr 1; rw [rotL_length, repeatWord_length_s24]
    have hmod_qp : ((s + j) % ((q' + 1) * w.length)) % w.length = (s + j) % w.length := by
      have hdiv := Nat.div_add_mod (s + j) ((q' + 1) * w.length)
      have heq : (s + j) % ((q' + 1) * w.length) +
          ((s + j) / ((q' + 1) * w.length) * (q' + 1)) * w.length = s + j := by
        rw [Nat.mul_assoc, Nat.mul_comm ((s + j) / ((q' + 1) * w.length)) ((q' + 1) * w.length)]; omega
      conv => rhs; rw [← heq]
      rw [Nat.add_mul_mod_self_right]
    rw [hmod_qp, Nat.add_mod s j w.length, Nat.add_mod (s % w.length) (j % w.length) w.length, Nat.mod_mod, Nat.mod_mod]
private theorem mul_sub_one_div_mul_s24 {q x y : Nat} (hq : 1 ≤ q) (hx : 1 ≤ x) (hy : 1 ≤ y) : (q * x - 1) / (q * y) = (x - 1) / y := by
  let k := (x - 1) / y; let rem := (x - 1) % y; have hdiv : x - 1 = k * y + rem := (by have := Nat.div_add_mod (x - 1) y; rw [Nat.mul_comm] at this; exact this.symm); have hrem : rem < y := Nat.mod_lt (x - 1) hy
  have hqx : q * x - 1 = k * (q * y) + (q * rem + (q - 1)) := by
    have hx1 : x = (x - 1) + 1 := (by omega); have hmul_k : q * (k * y) = k * (q * y) := (by ac_rfl); have hq_1 : q * (k * y + rem + 1) = q * (k * y) + q * rem + q := (by rw [Nat.mul_add, Nat.mul_add, Nat.mul_one])
    calc q * x - 1 = q * (k * y + rem + 1) - 1 := by rw [hx1, hdiv]
      _ = k * (q * y) + q * rem + q - 1 := by rw [hq_1, hmul_k]
      _ = k * (q * y) + (q * rem + (q - 1)) := by omega
  have hrem_lt : q * rem + (q - 1) < q * y := by
    have hle : q * rem ≤ q * (y - 1) := Nat.mul_le_mul_left q (by omega); have hy1 : y = (y - 1) + 1 := (by omega)
    have hmul_y : q * y = q * (y - 1) + q := by conv => lhs; rw [hy1, Nat.mul_add, Nat.mul_one]
    omega
  rw [hqx, Nat.add_comm (k * (q * y)), Nat.add_mul_div_right _ _ (Nat.mul_pos hq hy), Nat.div_eq_of_lt hrem_lt, Nat.zero_add]
theorem dStar_repeatWord_s24 (q p r' : Nat) (hq : 1 ≤ q) (hr' : 1 ≤ r') (hrp : r' ≤ p) : dStar (q * p) (q * r') = repeatWord q (dStar p r') := by
  have hp : 1 ≤ p := (by omega); have hlen1 : (dStar (q * p) (q * r')).length = q * p := dStar_length _ _; have hlen2 : (repeatWord q (dStar p r')).length = q * p := (by rw [repeatWord_length_s24, dStar_length]); apply List.ext_getElem (by omega)
  intro j hj1 hj2; have hj_qp : j < q * p := (by rwa [hlen1] at hj1); rw [repeatWord_getElem_s24 q (dStar p r') (by rw [dStar_length]; exact hp) j hj2]; simp only [dStar, List.getElem_map, List.getElem_range, dStar_length]; let a := j / p; let b := j % p; have hb_lt : b < p := Nat.mod_lt j hp; have hj_eq : j = a * p + b := (by have := Nat.div_add_mod j p; rw [Nat.mul_comm] at this; exact this.symm)
  have hdiv_step : ∀ c : Nat, ((a * p + c) * (q * r') + q * p - 1) / (q * p) = a * r' + (c * r' + p - 1) / p := by
    intro c; have hnum : (a * p + c) * (q * r') + q * p - 1 = q * (a * p * r' + c * r' + p) - 1 := (by have h1 : (a * p + c) * (q * r') = q * (a * p * r' + c * r') := (by rw [Nat.add_mul, Nat.mul_add]; ac_rfl); rw [h1, ← Nat.mul_add])
    rw [hnum, mul_sub_one_div_mul_s24 hq (by omega) hp]; have hsplit : a * p * r' + c * r' + p - 1 = (c * r' + p - 1) + (a * r') * p := (by have : a * p * r' = (a * r') * p := (by ac_rfl); omega); rw [hsplit, Nat.add_mul_div_right _ _ hp, Nat.add_comm]
  have h1 := hdiv_step b; have h2 := hdiv_step (b + 1); rw [← hj_eq] at h1; rw [show a * p + (b + 1) = j + 1 by omega] at h2; rw [h1, h2]; simp

/-! ## Section 1: Part I — `L^0` Hamming Ball Engine (`InHammingBall`, `(d)`) -/

/-- `h`-Hamming ball around the cyclic Christoffel orbit `rotL s (dStar N r)`. -/
def InHammingBall (h N r : Nat) (W : List Bool) : Prop := W.length = N ∧ ones W = r ∧ ∃ s : Nat, s < N ∧ hammingDist W (rotL s (dStar N r)) ≤ h
theorem InHammingBall.length_eq {h N r : Nat} {W : List Bool} (hnb : InHammingBall h N r W) : W.length = N := hnb.1
theorem InHammingBall.ones_eq {h N r : Nat} {W : List Bool} (hnb : InHammingBall h N r W) : ones W = r := hnb.2.1
theorem InHammingBall.mono {h1 h2 N r : Nat} {W : List Bool} (hle : h1 ≤ h2) (hnb : InHammingBall h1 N r W) : InHammingBall h2 N r W := ⟨hnb.1, hnb.2.1, let ⟨s, hs, hd⟩ := hnb.2.2; ⟨s, hs, Nat.le_trans hd hle⟩⟩
private theorem hammingDist_append_s24 (a1 a2 b1 b2 : List Bool) (hl : a1.length = b1.length) : hammingDist (a1 ++ a2) (b1 ++ b2) = hammingDist a1 b1 + hammingDist a2 b2 := by
  induction a1 generalizing b1 with
  | nil => have hb : b1 = [] := List.length_eq_zero.mp hl.symm; subst hb; simp [hammingDist]
  | cons x xs ih =>
    cases b1 with
    | nil => simp at hl
    | cons y ys => change (if x != y then 1 else 0) + hammingDist (xs ++ a2) (ys ++ b2) = (if x != y then 1 else 0) + hammingDist xs ys + hammingDist a2 b2; rw [ih ys (by simp at hl; exact hl), Nat.add_assoc]
private def diffTF : List Bool → List Bool → Nat
  | [], _ => 0 | _, [] => 0
  | x :: xs, y :: ys => (if x && !y then 1 else 0) + diffTF xs ys
private def diffFT : List Bool → List Bool → Nat
  | [], _ => 0 | _, [] => 0
  | x :: xs, y :: ys => (if !x && y then 1 else 0) + diffFT xs ys
private theorem diff_relations_s24 (u v : List Bool) (hl : u.length = v.length) : hammingDist u v = diffTF u v + diffFT u v ∧ ones u + diffFT u v = ones v + diffTF u v ∧ ones v ≤ ones u + diffFT u v := by
  induction u generalizing v with
  | nil => have hv : v = [] := List.length_eq_zero.mp hl.symm; subst hv; simp [hammingDist, diffTF, diffFT, ones]
  | cons x xs ih =>
    cases v with
    | nil => simp at hl
    | cons y ys => obtain ⟨h1, h2, h3⟩ := ih ys (by simp at hl; exact hl); cases x <;> cases y <;> simp [hammingDist, diffTF, diffFT, ones] at h1 h2 h3 ⊢ <;> omega
private theorem diffFT_take_le_s24 (u v : List Bool) (i : Nat) : diffFT (u.take i) (v.take i) ≤ diffFT u v := by
  induction u generalizing v i with
  | nil => simp [diffFT]
  | cons x xs ih =>
    cases v with
    | nil => cases i <;> simp [diffFT]
    | cons y ys =>
      cases i with
      | zero => simp [diffFT]
      | succ i => simp only [List.take_succ_cons, diffFT]; have := ih ys i; omega
private theorem diffFT_rotL_s24 (s : Nat) (u v : List Bool) (hl : u.length = v.length) : diffFT (rotL s u) (rotL s v) = diffFT u v := by
  have happ : ∀ a1 a2 b1 b2 : List Bool, a1.length = b1.length →
      diffFT (a1 ++ a2) (b1 ++ b2) = diffFT a1 b1 + diffFT a2 b2 := by
    intro a1 a2 b1 b2 hl1
    induction a1 generalizing b1 with
    | nil => have hb : b1 = [] := List.length_eq_zero.mp hl1.symm; subst hb; simp [diffFT]
    | cons x xs ih =>
      cases b1 with
      | nil => simp at hl1
      | cons y ys => change (if !x && y then 1 else 0) + diffFT (xs ++ a2) (ys ++ b2) = (if !x && y then 1 else 0) + diffFT xs ys + diffFT a2 b2; rw [ih ys (by simp at hl1; exact hl1), Nat.add_assoc]
  by_cases h0 : u.length = 0
  · have hu : u = [] := List.length_eq_zero.mp h0; have hv : v = [] := List.length_eq_zero.mp (by omega); subst hu; subst hv; simp [rotL, diffFT]
  · unfold rotL; have hv0 : v.length ≠ 0 := (by omega); simp only [h0, hv0, ↓reduceIte, ← hl]; let m := s % u.length; rw [happ _ _ _ _ (by simp [List.length_drop, hl]), Nat.add_comm, ← happ _ _ _ _ (by simp [List.length_take, hl]), List.take_append_drop, List.take_append_drop]

/-- Hamming distance between two equal-length binary words with equal `ones` is always even. -/
theorem hammingDist_even_of_same_ones (u v : List Bool) (hl : u.length = v.length) (ho : ones u = ones v) : hammingDist u v % 2 = 0 := by obtain ⟨h1, h2, _⟩ := diff_relations_s24 u v hl; have heq : diffTF u v = diffFT u v := (by omega); rw [h1, heq, show diffFT u v + diffFT u v = 2 * diffFT u v by omega, Nat.mul_mod_right]
/-- One-sided deficit bound inside the `h`-Hamming ball: `deficitMinus W ≤ 1 + h / 2`. -/
theorem deficitMinus_inHammingBall_le (h N r : Nat) (W : List Bool) (hnb : InHammingBall h N r W) : deficitMinus W ≤ 1 + h / 2 := by
  obtain ⟨hW_len, hW_ones, s, hsN, hdist⟩ := hnb; have hN : 1 ≤ N := (by omega); let v := rotL s (dStar N r); have hv_len : v.length = N := (by dsimp [v]; rw [rotL_length, dStar_length])
  have hrN : r ≤ N := (by rw [← hW_ones, ← hW_len]; exact ones_le_length W); have hv_ones : ones v = r := (by dsimp [v]; rw [ones_rotL, dStar_ones N r hN hrN]); have hlen_Wv : W.length = v.length := (by omega); obtain ⟨h1, h2, _⟩ := diff_relations_s24 W v hlen_Wv; have hdist' : hammingDist W v ≤ h := hdist; have hft2 : 2 * diffFT W v ≤ h := (by have : diffTF W v = diffFT W v := (by rw [hW_ones, hv_ones] at h2; omega); omega)
  have hft_le : diffFT W v ≤ h / 2 := (by omega); apply deficitMinus_le_of_spec W (by rw [hW_len]; exact hN) (1 + h / 2)
  intro t ht i hi; rw [hW_len] at ht hi; rw [hW_len, hW_ones]
  have hvt_ones : i * r ≤ N * (ones ((rotL t v).take i) + 1) := by
    rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
    · rw [hr0]; simp
    · by_cases hr_eq : r = N
      · have hrot_len : (rotL t v).length = N := by rw [rotL_length, hv_len]
        have hrot_ones : ones (rotL t v) = N := (by rw [ones_rotL, hv_ones, hr_eq]); have hdrop_le : ones ((rotL t v).drop i) ≤ ((rotL t v).drop i).length := ones_le_length _; have hlen_drop : ((rotL t v).drop i).length = N - i := (by rw [List.length_drop, hrot_len])
        have hsum_ones : ones ((rotL t v).take i) + ones ((rotL t v).drop i) = N := (by rw [← ones_append, List.take_append_drop, hrot_ones]); have htake_le : ones ((rotL t v).take i) ≤ i := (by have h1 := ones_le_length ((rotL t v).take i); rw [List.length_take, hrot_len, Nat.min_eq_left hi] at h1; exact h1)
        have hones_take_all : ones ((rotL t v).take i) = i := (by omega); rw [hones_take_all, hr_eq, Nat.mul_add, Nat.mul_one, Nat.mul_comm i N]; exact Nat.le_add_right _ _
      · have hdm := (deficit_dStar_eq_one N r hr_pos (by omega)).1; have hspec := deficitMinus_spec (dStar N r) (by rw [dStar_length]; exact hN) ((s + t) % N) (by rw [dStar_length]; exact Nat.mod_lt _ hN) i (by rw [dStar_length]; exact hi)
        rw [dStar_length, dStar_ones N r hN hrN, hdm] at hspec; have hrot_eq : rotL ((s + t) % N) (dStar N r) = rotL t v := (by dsimp [v]; rw [rotL_add, ← rotL_mod (s + t) (dStar N r), dStar_length, Nat.add_comm s t]); rwa [hrot_eq] at hspec
  have htake_len : ((rotL t W).take i).length = ((rotL t v).take i).length := (by simp [List.length_take, rotL_length, hlen_Wv]); have hdiff_take := (diff_relations_s24 ((rotL t W).take i) ((rotL t v).take i) htake_len).2.2
  have hft_take : diffFT ((rotL t W).take i) ((rotL t v).take i) ≤ h / 2 := by
    calc diffFT ((rotL t W).take i) ((rotL t v).take i)
        ≤ diffFT (rotL t W) (rotL t v) := diffFT_take_le_s24 _ _ i
      _ = diffFT W v := diffFT_rotL_s24 t W v hlen_Wv
      _ ≤ h / 2 := hft_le
  have hones_le : ones ((rotL t v).take i) ≤ ones ((rotL t W).take i) + h / 2 := (by omega); have hmul_le : N * (ones ((rotL t v).take i) + 1) ≤ N * (ones ((rotL t W).take i) + (1 + h / 2)) := Nat.mul_le_mul_left N (by omega); exact Nat.le_trans hvt_ones hmul_le
private theorem cyclicWindow_rotL_s24 (s t L : Nat) (d : List Bool) : cyclicWindow (rotL s d) L t = cyclicWindow d L (s + t) := by simp only [cyclicWindow, rotL_add]
private theorem cyclicWindow_ne_imp_diff_pos_s24 (W v : List Bool) (N L t : Nat) (hW : W.length = N) (hv : v.length = N) (hN : 1 ≤ N) (hLN : L ≤ N) (hne : cyclicWindow W L t ≠ cyclicWindow v L t) : ∃ j < L, W[(t + j) % N]? ≠ v[(t + j) % N]? := by
  apply Classical.byContradiction; intro hno; apply hne
  have hlen1 : (cyclicWindow W L t).length = L := (by simp [cyclicWindow, List.length_take, rotL_length, hW, Nat.min_eq_left hLN]); have hlen2 : (cyclicWindow v L t).length = L := (by simp [cyclicWindow, List.length_take, rotL_length, hv, Nat.min_eq_left hLN]); apply List.ext_getElem (by omega)
  intro j hj1 _; have hjL : j < L := (by omega); have hjN : j < N := Nat.lt_of_lt_of_le hjL hLN; simp only [cyclicWindow, List.getElem_take]; rw [rotL_getElem t W j (by rw [rotL_length, hW]; exact hjN), rotL_getElem t v j (by rw [rotL_length, hv]; exact hjN)]; apply Classical.byContradiction; intro hdiff; apply hno
  refine ⟨j, hjL, ?_⟩
  have h1 := List.getElem?_eq_getElem (by rw [hW]; exact Nat.mod_lt _ hN : (t + j) % N < W.length); have h2 := List.getElem?_eq_getElem (by rw [hv]; exact Nat.mod_lt _ hN : (t + j) % N < v.length); simp only [hW, hv] at hdiff; rw [h1, h2]; intro heq; exact hdiff (Option.some.inj heq)
private def diffIndicesAux : Nat → List Bool → List Bool → List Nat
  | _, [], _ => [] | _, _, [] => []
  | idx, x :: xs, y :: ys =>
    if x != y then idx :: diffIndicesAux (idx + 1) xs ys else diffIndicesAux (idx + 1) xs ys
private theorem diffIndicesAux_spec (off : Nat) (u v : List Bool) (hl : u.length = v.length) : (diffIndicesAux off u v).length = hammingDist u v ∧ ∀ p, p ∈ diffIndicesAux off u v ↔ ∃ i < u.length, p = off + i ∧ u[i]? ≠ v[i]? := by
  induction u generalizing off v with
  | nil => have hv : v = [] := List.length_eq_zero.mp hl.symm; subst hv; simp [diffIndicesAux, hammingDist]
  | cons x xs ih =>
    cases v with
    | nil => simp at hl
    | cons y ys =>
      obtain ⟨ih_len, ih_mem⟩ := ih (off + 1) ys (by simp at hl; exact hl); simp only [diffIndicesAux, hammingDist]; by_cases hxy : x != y
      · simp only [hxy, ↓reduceIte, List.length_cons]; refine ⟨by omega, fun p => ?_⟩
        rw [List.mem_cons, ih_mem p]; constructor
        · rintro (rfl | ⟨i, hi, hp, hne⟩)
          · refine ⟨0, by simp, by omega, ?_⟩
            simp only [List.getElem?_cons_zero]; intro h; exact (bne_iff_ne.mp hxy) (Option.some.inj h)
          · exact ⟨i + 1, by simp; omega, by omega, by simpa using hne⟩
        · rintro ⟨i, hi, hp, hne⟩
          cases i with
          | zero => left; omega
          | succ i' => right; exact ⟨i', by simp at hi; omega, by omega, by simpa using hne⟩
      · simp only [hxy, Bool.false_eq_true, ↓reduceIte]; have heq : x = y := (by cases x <;> cases y <;> simp_all); refine ⟨by omega, fun p => ?_⟩
        rw [ih_mem p]; constructor
        · rintro ⟨i, hi, hp, hne⟩; exact ⟨i + 1, by simp; omega, by omega, by simpa using hne⟩
        · rintro ⟨i, hi, hp, hne⟩
          cases i with | zero => simp [heq] at hne | succ i' => exact ⟨i', by simp at hi; omega, by omega, by simpa using hne⟩
/-- Cyclic factor complexity bound inside `InHammingBall`: `cycComplexity W L ≤ (h + 1) * L + 1`. -/
theorem cycComplexity_inHammingBall_le (h N r L : Nat) (W : List Bool) (hL : 1 ≤ L) (hLN : L ≤ N) (hr : 1 ≤ r) (hrN : r < N) (hnb : InHammingBall h N r W) : cycComplexity W L ≤ (h + 1) * L + 1 := by
  obtain ⟨hW_len, _, s, hsN, hdist⟩ := hnb; have hN : 1 ≤ N := (by omega); let v := rotL s (dStar N r); have hv_len : v.length = N := (by dsimp [v]; rw [rotL_length, dStar_length]); obtain ⟨ws, hws_len, hws_cov⟩ := (christoffel_factor_complexity_le_succ N r L hr hrN hL hLN).1; let badPos := diffIndicesAux 0 W v; have hbp := diffIndicesAux_spec 0 W v (by omega); have hdist' : hammingDist W v ≤ h := hdist
  have hbp_len : badPos.length ≤ h := (by dsimp [badPos]; omega); let fBad : Nat → List Nat := fun p => (List.range L).map fun j => (p + N - j) % N; let badTs : List Nat := badPos.flatMap fBad
  have hflat : ∀ xs : List Nat, (xs.flatMap fBad).length = xs.length * L := by
    intro xs; induction xs with
    | nil => simp
    | cons a rest ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]; have hfl : (fBad a).length = L := (by dsimp [fBad]; simp [List.length_map, List.length_range]); rw [hfl, Nat.succ_mul, Nat.add_comm]
  have hbadTs_len : badTs.length ≤ h * L := (by dsimp [badTs]; rw [hflat]; exact Nat.mul_le_mul_right L hbp_len); let allWs := ws ++ badTs.map (cyclicWindow W L); have hall_len : allWs.length ≤ (h + 1) * L + 1 := (by dsimp [allWs]; rw [List.length_append, List.length_map, Nat.add_mul, Nat.one_mul]; omega)
  have hcov : ∀ t < N, cyclicWindow W L t ∈ allWs := by
    intro t ht; by_cases hwin : cyclicWindow W L t = cyclicWindow v L t
    · apply List.mem_append_left; rw [hwin]
      dsimp [v]; rw [cyclicWindow_rotL_s24 s t L (dStar N r)]; exact hws_cov (s + t)
    · apply List.mem_append_right; apply List.mem_map.mpr; refine ⟨t, ?_, rfl⟩
      obtain ⟨j, hjL, hdiff⟩ := cyclicWindow_ne_imp_diff_pos_s24 W v N L t hW_len hv_len hN hLN hwin; let p := (t + j) % N; have hp_mem : p ∈ badPos := (by dsimp [badPos]; rw [(diffIndicesAux_spec 0 W v (by omega)).2 p]; exact ⟨p, by rw [hW_len]; exact Nat.mod_lt _ hN, by omega, hdiff⟩); apply List.mem_flatMap.mpr
      refine ⟨p, hp_mem, List.mem_map.mpr ⟨j, List.mem_range.mpr hjL, ?_⟩⟩
      dsimp [fBad]; have hdiv := Nat.div_add_mod (t + j) N
      have hdiv_le : (t + j) / N ≤ 1 := by
        apply Classical.byContradiction; intro hgt
        have h2N : 2 * N ≤ N * ((t + j) / N) := (by rw [Nat.mul_comm 2 N]; exact Nat.mul_le_mul_left N (by omega)); omega
      have hmod1 : (p + N - j) % N = ((p + N - j) + 1 * N) % N := (Nat.add_mul_mod_self_right _ 1 N).symm; have hp_lt : p < N := Nat.mod_lt _ hN; rcases Nat.eq_zero_or_pos ((t + j) / N) with hq0 | hq1
      · rw [hq0, Nat.mul_zero, Nat.zero_add] at hdiv; have heq_p : p = t + j := hdiv; have hsub_eq : p + N - j = t + 1 * N := (by omega); rw [hsub_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
      · have hq_eq : (t + j) / N = 1 := by omega
        rw [hq_eq, Nat.mul_one] at hdiv; have hsub_eq : p + N - j = t := (by dsimp [p]; omega); rw [hsub_eq, Nat.mod_eq_of_lt ht]
  have hinv := dedupWords_invariants (cyclicWindows W L)
  have hsub : ∀ z ∈ dedupWords (cyclicWindows W L), z ∈ allWs := fun z hz => by
    rcases List.mem_map.mp ((hinv.2 z).mp hz) with ⟨t, ht_mem, rfl⟩
    exact hcov t (hW_len ▸ List.mem_range.mp ht_mem)
  exact Nat.le_trans (nodup_length_le_of_subset _ allWs hinv.1 hsub) hall_len
private theorem hammingDist_repeatWord_same_s24 (q : Nat) (u v : List Bool) (hl : u.length = v.length) : hammingDist (repeatWord q u) (repeatWord q v) = q * hammingDist u v := by
  induction q with
  | zero => simp [repeatWord, hammingDist]
  | succ q ih => simp only [repeatWord]; rw [hammingDist_append_s24 _ _ _ _ hl, ih, Nat.succ_mul, Nat.add_comm]

/-- Scaled minimal-period reduction for `InHammingBall`. -/
theorem hammingBall_minimal_period_reduction_scaled (h q p r' : Nat) (W0 : List Bool) (hq : 1 ≤ q) (hp : 1 ≤ p) (hr' : 1 ≤ r') (_hr'p : r' < p) (hW0_len : W0.length = p) (hW0_ones : ones W0 = r') (hnb : InHammingBall h (q * p) (q * r') (repeatWord q W0)) : ∃ hp_rad : Nat, q * hp_rad ≤ h ∧ InHammingBall hp_rad p r' W0 := by
  obtain ⟨_, _, s, hs, hdist⟩ := hnb; rw [dStar_repeatWord_s24 q p r' hq hr' (by omega), rotL_repeatWord_s24 s q (dStar p r') (by rw [dStar_length]; exact hp)] at hdist; have hl : W0.length = (rotL (s % (dStar p r').length) (dStar p r')).length := (by rw [rotL_length, dStar_length, hW0_len]); rw [hammingDist_repeatWord_same_s24 q W0 _ hl, dStar_length] at hdist
  exact ⟨hammingDist W0 (rotL (s % p) (dStar p r')), hdist, ⟨hW0_len, hW0_ones, s % p, Nat.mod_lt s hp, Nat.le_refl _⟩⟩

/-! ## Section 2: Part I — `H_T6_T1`, `H_T6` Radius Functions, Scaling & `Theorem T6` -/
def M_T6_T1 (r : Nat) : Nat :=
  if r < 1636 then 14
  else if r < 47468 then 20
  else 21 + 12 * ((bitLen r + 18) / 19)
def H_T6_T1_raw (r : Nat) : Nat :=
  if r = 0 then 0
  else natSqrt (2 * r) - (M_T6_T1 r + (if r < 47468 then 2 else 14))
def H_T6_T1_mono (r : Nat) : Nat := if r < 2 ^ 7 then 0 else Nat.max (H_T6_T1_raw r) (H_T6_T1_raw (2 ^ (bitLen r - 1) - 1))
def H_T6_T1 (r : Nat) : Nat :=
  if r = 0 then 0
  else if r < 1636 then Nat.max 1 (Nat.min (H_T6_T1_mono r) (Nat.min (1 + r / 200) 35))
  else if r < 47468 then Nat.max 1 (Nat.min (H_T6_T1_mono r) (Nat.min (1 + r / 200) 261))
  else Nat.max 1 (Nat.min (H_T6_T1_mono r) (1 + r / 200))
def M_T6_T2 (r : Nat) : Nat := 16 + 12 * ((15 * bitLen r + 18) / 19)
def H_T6_T2_raw (r : Nat) : Nat := if r = 0 then 0 else natSqrt (2 * r) - (M_T6_T2 r + 14)
def H_T6_T2_mono (r : Nat) : Nat := if r < 2 ^ 13 then 0 else Nat.max (H_T6_T2_raw r) (H_T6_T2_raw (2 ^ (bitLen r - 1) - 1))
def H_T6 (r : Nat) : Nat :=
  if r = 0 then 0
  else if r < 623217985 then Nat.max 1 (Nat.min (H_T6_T1 r) (H_T6_T2_mono 623217985))
  else Nat.max 1 (Nat.min (H_T6_T2_mono r) (1 + r / 200))
private theorem pow2_19_lt_pow3_12_s24 : 2 ^ 19 < 3 ^ 12 := by decide
private theorem sqrt_dyad_step12_s24 (k : Nat) (hk : 13 ≤ k) : natSqrt (2 * (2 ^ k - 1)) + 12 ≤ natSqrt (2 * (2 ^ (k + 1) - 1)) := by
  have hpow13 : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk; have hs127 : 127 ≤ natSqrt (2 * (2 ^ k - 1)) := le_natSqrt_iff_s24.mpr (by omega)
  have hsq : (natSqrt (2 * (2 ^ k - 1)) + 12) ^ 2 ≤ 2 * (natSqrt (2 * (2 ^ k - 1))) ^ 2 + 2 := by
    have h1 : (natSqrt (2 * (2 ^ k - 1)) + 12) ^ 2 =
        (natSqrt (2 * (2 ^ k - 1))) ^ 2 + 24 * natSqrt (2 * (2 ^ k - 1)) + 144 := by rw [sq_add_s24]; omega
    have hss : 127 * natSqrt (2 * (2 ^ k - 1)) ≤ (natSqrt (2 * (2 ^ k - 1))) ^ 2 := (by rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ hs127); omega
  have h2pow : 2 * (2 ^ (k + 1) - 1) = 2 * (2 * (2 ^ k - 1)) + 2 := (by rw [Nat.pow_succ]; have : 1 ≤ 2 ^ k := Nat.pow_pos (by decide); omega); rw [le_natSqrt_iff_s24, h2pow]; have hs2 := (natSqrt_spec (2 * (2 ^ k - 1))).1; omega
private theorem H_T6_T1_raw_pow2_mono_ge16 {a b : Nat} (ha : 16 ≤ a) (hab : a ≤ b) : H_T6_T1_raw (2 ^ a - 1) ≤ H_T6_T1_raw (2 ^ b - 1) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq; exact Nat.le_refl _
    · apply Nat.le_trans (ih (by omega))
      have hb16 : 16 ≤ b := (by omega); have hs := sqrt_dyad_step12_s24 b (by omega); have hge47 : ∀ m, 16 ≤ m → 47468 ≤ 2 ^ m - 1 := fun m hm => (by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm; have h47 : 47468 ≤ 2 ^ 16 - 1 := (by decide); omega)
      have hM_diff : M_T6_T1 (2 ^ (b + 1) - 1) ≤ M_T6_T1 (2 ^ b - 1) + 12 := by
        unfold M_T6_T1; simp only [show ¬ (2 ^ b - 1 < 1636) by have := hge47 b hb16; omega, show ¬ (2 ^ (b + 1) - 1 < 1636) by have := hge47 (b + 1) (by omega); omega, show ¬ (2 ^ b - 1 < 47468) by have := hge47 b hb16; omega, show ¬ (2 ^ (b + 1) - 1 < 47468) by have := hge47 (b + 1) (by omega); omega, ↓reduceIte]
        rw [bitLen_pred_pow2_s24 b (by omega), bitLen_pred_pow2_s24 (b + 1) (by omega)]; have hd1 := Nat.div_add_mod (b + 18) 19; have hm1 := Nat.mod_lt (b + 18) (by decide : 0 < 19); have hd2 := Nat.div_add_mod (b + 1 + 18) 19; have hm2 := Nat.mod_lt (b + 1 + 18) (by decide : 0 < 19); omega
      unfold H_T6_T1_raw; simp only [show 2 ^ b - 1 ≠ 0 by have := hge47 b hb16; omega, show 2 ^ (b + 1) - 1 ≠ 0 by have := hge47 (b + 1) (by omega); omega, show ¬ (2 ^ b - 1 < 47468) by have := hge47 b hb16; omega, show ¬ (2 ^ (b + 1) - 1 < 47468) by have := hge47 (b + 1) (by omega); omega, ↓reduceIte]; omega
private theorem H_T6_T1_mono_ge47468 {a b : Nat} (ha : 47468 ≤ a) (hab : a ≤ b) : H_T6_T1_mono a ≤ H_T6_T1_mono b := by
  have hb : 47468 ≤ b := (by omega); have h27 : 2 ^ 7 ≤ 47468 := (by decide); unfold H_T6_T1_mono; simp only [show ¬ (a < 2 ^ 7) by omega, show ¬ (b < 2 ^ 7) by omega, ↓reduceIte]
  have hraw_same : ∀ x y : Nat, 47468 ≤ x → x ≤ y → bitLen x = bitLen y →
      H_T6_T1_raw x ≤ H_T6_T1_raw y := fun x y hx hxy hbl => by
    unfold H_T6_T1_raw M_T6_T1; simp only [show x ≠ 0 by omega, show y ≠ 0 by omega, show ¬ (x < 1636) by omega, show ¬ (y < 1636) by omega, show ¬ (x < 47468) by omega, show ¬ (y < 47468) by omega, ↓reduceIte, hbl]; exact Nat.sub_le_sub_right (natSqrt_mono_s24 (by omega)) _
  have hma : 16 ≤ bitLen a := by
    have := (bitLen_spec a).2 (by omega); apply Classical.byContradiction; intro hlt
    have : 2 ^ bitLen a ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega); have hlt47 : 2 ^ 15 < 47468 := (by decide); omega
  have hmab : bitLen a ≤ bitLen b := bitLen_mono_s24 hab
  have ha16_prev : H_T6_T1_raw (2 ^ (bitLen a - 1) - 1) ≤ H_T6_T1_raw a ∨ 17 ≤ bitLen a := by
    by_cases h16 : bitLen a = 16
    · left; rw [h16, show 16 - 1 = 15 by rfl]
      have h15 : H_T6_T1_raw (2 ^ 15 - 1) ≤ 255 := by
        have hs : natSqrt (2 * (2 ^ 15 - 1)) ≤ 255 := by
          apply Classical.byContradiction; intro hgt
          have : 256 ^ 2 ≤ 2 * (2 ^ 15 - 1) := le_natSqrt_iff_s24.mp (by omega); omega
        unfold H_T6_T1_raw; simp only [show 2 ^ 15 - 1 ≠ 0 by decide, ↓reduceIte]; omega
      have ha261 : 261 ≤ H_T6_T1_raw a := (by have hs : 308 ≤ natSqrt (2 * a) := le_natSqrt_iff_s24.mpr (by omega); unfold H_T6_T1_raw M_T6_T1; simp only [show a ≠ 0 by omega, show ¬ (a < 1636) by omega, show ¬ (a < 47468) by omega, ↓reduceIte, h16]; omega); omega
    · right; omega
  by_cases hmeq : bitLen a = bitLen b
  · refine Nat.max_le.mpr ⟨Nat.le_trans (hraw_same a b ha hab hmeq) (Nat.le_max_left _ _), ?_⟩
    rw [hmeq]; exact Nat.le_max_right _ _
  · have hmlt : bitLen a ≤ bitLen b - 1 := by omega
    have ha_le : a ≤ 2 ^ bitLen a - 1 := (by have := (bitLen_spec a).2 (by omega); omega); have h1 := Nat.le_trans (hraw_same a (2 ^ bitLen a - 1) ha ha_le (bitLen_pred_pow2_s24 (bitLen a) (by omega)).symm) (H_T6_T1_raw_pow2_mono_ge16 hma hmlt); refine Nat.max_le.mpr ⟨Nat.le_trans h1 (Nat.le_max_right _ _), ?_⟩
    rcases ha16_prev with hle_a | h17
    · exact Nat.le_trans hle_a (Nat.le_trans h1 (Nat.le_max_right _ _))
    · exact Nat.le_trans (H_T6_T1_raw_pow2_mono_ge16 (by omega : 16 ≤ bitLen a - 1) (by omega)) (Nat.le_max_right _ _)
private theorem H_T6_T2_raw_pow2_mono {a b : Nat} (ha : 13 ≤ a) (hab : a ≤ b) : H_T6_T2_raw (2 ^ a - 1) ≤ H_T6_T2_raw (2 ^ b - 1) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq; exact Nat.le_refl _
    · apply Nat.le_trans (ih (by omega))
      have hs := sqrt_dyad_step12_s24 b (by omega)
      have hM_diff : M_T6_T2 (2 ^ (b + 1) - 1) ≤ M_T6_T2 (2 ^ b - 1) + 12 := (by unfold M_T6_T2; rw [bitLen_pred_pow2_s24 b (by omega), bitLen_pred_pow2_s24 (b + 1) (by omega)]; have hd1 := Nat.div_add_mod (15 * b + 18) 19; have hm1 := Nat.mod_lt (15 * b + 18) (by decide : 0 < 19); have hd2 := Nat.div_add_mod (15 * (b + 1) + 18) 19; have hm2 := Nat.mod_lt (15 * (b + 1) + 18) (by decide : 0 < 19); omega)
      unfold H_T6_T2_raw; have hn1 : 2 ^ b - 1 ≠ 0 := (by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ b); omega); have hn2 : 2 ^ (b + 1) - 1 ≠ 0 := (by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ b + 1); omega); simp only [hn1, hn2, ↓reduceIte]; omega
private theorem H_T6_T2_mono_mono_s24 {a b : Nat} (hab : a ≤ b) : H_T6_T2_mono a ≤ H_T6_T2_mono b := by
  by_cases ha : a < 2 ^ 13
  · unfold H_T6_T2_mono; simp [ha]
  · have hb : ¬ (b < 2 ^ 13) := by omega
    unfold H_T6_T2_mono; simp only [ha, hb, ↓reduceIte]
    have hma : 14 ≤ bitLen a := by
      have := (bitLen_spec a).2 (by omega); apply Classical.byContradiction; intro hlt
      have : 2 ^ bitLen a ≤ 2 ^ 13 := Nat.pow_le_pow_right (by decide) (by omega); omega
    have hmab : bitLen a ≤ bitLen b := bitLen_mono_s24 hab
    have hraw_same : ∀ x y : Nat, x ≤ y → bitLen x = bitLen y → H_T6_T2_raw x ≤ H_T6_T2_raw y := fun x y hxy hbl => by
      by_cases hx0 : x = 0
      · subst hx0; unfold H_T6_T2_raw; simp
      · have hy0 : y ≠ 0 := by omega
        unfold H_T6_T2_raw M_T6_T2; simp only [hx0, hy0, ↓reduceIte, hbl]; exact Nat.sub_le_sub_right (natSqrt_mono_s24 (by omega)) _
    by_cases hmeq : bitLen a = bitLen b
    · refine Nat.max_le.mpr ⟨Nat.le_trans (hraw_same a b hab hmeq) (Nat.le_max_left _ _), ?_⟩
      rw [hmeq]; exact Nat.le_max_right _ _
    · have hmlt : bitLen a ≤ bitLen b - 1 := by omega
      have ha_le : a ≤ 2 ^ bitLen a - 1 := (by have := (bitLen_spec a).2 (by omega); omega); have h1 := Nat.le_trans (hraw_same a (2 ^ bitLen a - 1) ha_le (bitLen_pred_pow2_s24 (bitLen a) (by omega)).symm) (H_T6_T2_raw_pow2_mono (by omega : 13 ≤ bitLen a) hmlt)
      have h3 := H_T6_T2_raw_pow2_mono (by omega : 13 ≤ bitLen a - 1) (by omega : bitLen a - 1 ≤ bitLen b - 1); exact Nat.max_le.mpr ⟨Nat.le_trans h1 (Nat.le_max_right _ _), Nat.le_trans h3 (Nat.le_max_right _ _)⟩
private theorem H_T6_T1_eq_linear_below {r : Nat} (hr1 : 1 ≤ r) (hr47 : r < 47468) : H_T6_T1 r = 1 + r / 200 := by
  have hr0 : r ≠ 0 := (by omega); have h27 : 2 ^ 7 = 128 := (by decide); by_cases hr16 : r < 1636
  · unfold H_T6_T1; simp only [hr0, hr16, ↓reduceIte]; have hmin35 : Nat.min (1 + r / 200) 35 = 1 + r / 200 := Nat.le_antisymm (Nat.min_le_left _ _) (Nat.le_min.mpr ⟨Nat.le_refl _, by omega⟩); rw [hmin35]; by_cases hr200 : r < 200
    · have h1 : 1 + r / 200 = 1 := by omega
      rw [h1]; exact Nat.le_antisymm (Nat.max_le.mpr ⟨Nat.le_refl _, Nat.min_le_right _ _⟩) (Nat.le_max_left _ _)
    · have hr_not7 : ¬ (r < 2 ^ 7) := by omega
      have hsq : (17 + r / 200) ^ 2 ≤ 2 * r := by
        let x := r / 200; have hx8 : x ≤ 8 := (by dsimp [x]; omega); have hmul_x : x ^ 2 ≤ 8 * x := (by rw [Nat.pow_two]; exact Nat.mul_le_mul_right x hx8); have hexp : (17 + x) ^ 2 = x ^ 2 + 34 * x + 289 := (by rw [sq_add_s24 17 x]; omega); have hr_ge : 200 * x ≤ r := (by dsimp [x]; rw [Nat.mul_comm]; exact Nat.div_mul_le_self r 200); by_cases hx1 : x = 1
        · change (17 + x) ^ 2 ≤ 2 * r; rw [hx1]; omega
        · have hx2 : 2 ≤ x := by omega
          change (17 + x) ^ 2 ≤ 2 * r; omega
      have hs : 17 + r / 200 ≤ natSqrt (2 * r) := le_natSqrt_iff_s24.mpr hsq; have hraw : 1 + r / 200 ≤ H_T6_T1_raw r := (by unfold H_T6_T1_raw M_T6_T1; simp only [hr0, hr16, hr47, ↓reduceIte]; omega)
      have hmono : 1 + r / 200 ≤ H_T6_T1_mono r := (by unfold H_T6_T1_mono; simp only [hr_not7, ↓reduceIte]; exact Nat.le_trans hraw (Nat.le_max_left _ _)); exact nat_max_min_eq_right_s24 (H_T6_T1_mono r) (1 + r / 200) (by omega) hmono
  · unfold H_T6_T1; simp only [hr0, hr16, hr47, ↓reduceIte]; have hmin261 : Nat.min (1 + r / 200) 261 = 1 + r / 200 := Nat.le_antisymm (Nat.min_le_left _ _) (Nat.le_min.mpr ⟨Nat.le_refl _, by omega⟩); rw [hmin261]; have hr_not7 : ¬ (r < 2 ^ 7) := (by omega)
    have hsq : (23 + r / 200) ^ 2 ≤ 2 * r := by
      let x := r / 200; have hx8 : 8 ≤ x := (by dsimp [x]; omega); have hx237 : x ≤ 237 := (by dsimp [x]; omega); have hmul_x : x ^ 2 ≤ 237 * x := (by rw [Nat.pow_two]; exact Nat.mul_le_mul_right x hx237); have hexp : (23 + x) ^ 2 = x ^ 2 + 46 * x + 529 := (by rw [sq_add_s24 23 x]; omega); have hr_ge : 200 * x ≤ r := (by dsimp [x]; rw [Nat.mul_comm]; exact Nat.div_mul_le_self r 200); change (23 + x) ^ 2 ≤ 2 * r; omega
    have hs : 23 + r / 200 ≤ natSqrt (2 * r) := le_natSqrt_iff_s24.mpr hsq; have hraw : 1 + r / 200 ≤ H_T6_T1_raw r := (by unfold H_T6_T1_raw M_T6_T1; simp only [hr0, hr16, hr47, ↓reduceIte]; omega); have hmono : 1 + r / 200 ≤ H_T6_T1_mono r := (by unfold H_T6_T1_mono; simp only [hr_not7, ↓reduceIte]; exact Nat.le_trans hraw (Nat.le_max_left _ _)); exact nat_max_min_eq_right_s24 (H_T6_T1_mono r) (1 + r / 200) (by omega) hmono
private theorem H_T6_T1_raw_le_mono_s24 {r : Nat} (hr : 2 ^ 7 ≤ r) : H_T6_T1_raw r ≤ H_T6_T1_mono r := by unfold H_T6_T1_mono; simp only [show ¬ (r < 2 ^ 7) by omega, ↓reduceIte]; exact Nat.le_max_left _ _
private theorem H_T6_T1_raw_47468_ge_261 : 261 ≤ H_T6_T1_raw 47468 := by
  have hbl := bitLen_eq_of_bounds_s24 (by decide) (by decide) (by decide : 47468 < 2 ^ 16); have hs := le_natSqrt_iff_s24.mpr (by decide : 308 ^ 2 ≤ 2 * 47468); have hM : M_T6_T1 47468 = 33 := (by unfold M_T6_T1; simp only [show ¬ (47468 < 1636) by decide, show ¬ (47468 < 47468) by decide, ↓reduceIte, hbl])
  unfold H_T6_T1_raw; simp only [show (47468 : Nat) ≠ 0 by decide, show ¬ (47468 < 47468) by decide, ↓reduceIte, hM]; omega

/-- Monotonicity of `H_T6_T1`. -/
theorem H_T6_T1_mono_le {a b : Nat} (hab : a ≤ b) : H_T6_T1 a ≤ H_T6_T1 b := by
  by_cases ha0 : a = 0
  · subst ha0; unfold H_T6_T1; simp only [↓reduceIte]; exact Nat.zero_le _
  · have ha1 : 1 ≤ a := by omega
    have hb1 : 1 ≤ b := (by omega); have hb0 : b ≠ 0 := (by omega); by_cases hb47 : b < 47468
    · rw [H_T6_T1_eq_linear_below ha1 (by omega), H_T6_T1_eq_linear_below hb1 hb47]; exact Nat.add_le_add_left (div_mono_s24 (by decide) hab) 1
    · have hb_ge : 47468 ≤ b := by omega
      have hm_b : 261 ≤ H_T6_T1_mono b := (by have h47 : 261 ≤ H_T6_T1_mono 47468 := Nat.le_trans H_T6_T1_raw_47468_ge_261 (H_T6_T1_raw_le_mono_s24 (by decide)); exact Nat.le_trans h47 (H_T6_T1_mono_ge47468 (by decide) hb_ge)); have hdiv : 1 + a / 200 ≤ 1 + b / 200 := Nat.add_le_add_left (div_mono_s24 (by decide) hab) 1; by_cases ha47 : a < 47468
      · rw [H_T6_T1_eq_linear_below ha1 ha47]; unfold H_T6_T1; simp only [hb0, show ¬ (b < 1636) by omega, hb47, ↓reduceIte]; exact Nat.le_trans (Nat.le_min.mpr ⟨by omega, hdiv⟩) (Nat.le_max_right _ _)
      · have hm := H_T6_T1_mono_ge47468 (by omega) hab; unfold H_T6_T1; simp only [ha0, hb0, show ¬ (a < 1636) by omega, show ¬ (b < 1636) by omega, ha47, hb47, ↓reduceIte]; exact nat_max_le_max_s24 (Nat.le_refl _) (nat_min_le_min_s24 hm hdiv)
private theorem M_T6_T2_eq_of_bitLen_s24 (x m q v : Nat) (hx : bitLen x = m) (hq : (15 * m + 18) / 19 = q) (hv : 16 + 12 * q = v) : M_T6_T2 x = v := by unfold M_T6_T2; rw [hx, hq, hv]
private theorem H_T6_T2_raw_623217985_bounds : 34000 ≤ H_T6_T2_raw 623217985 ∧ H_T6_T2_raw 623217985 ≤ 1 + 623217985 / 200 := by
  have hbl := bitLen_eq_of_bounds_s24 (by omega) (by decide) (by decide : 623217985 < 2 ^ 30); have hdiv19 : (15 * 30 + 18) / 19 = 24 := (by rw [show 15 * 30 + 18 = 19 * 24 + 12 by omega, Nat.mul_add_div (by decide : 0 < 19), Nat.div_eq_of_lt (by decide : 12 < 19)]); have hM1 : M_T6_T2 623217985 = 304 := M_T6_T2_eq_of_bitLen_s24 623217985 30 24 304 hbl hdiv19 rfl
  have hs1 : natSqrt (2 * 623217985) ≤ 35306 := by
    apply Classical.byContradiction; intro hgt
    have h1 : 35307 ^ 2 ≤ 2 * 623217985 := le_natSqrt_iff_s24.mp (by omega); rw [Nat.pow_two] at h1; omega
  have hs2 : 35304 ≤ natSqrt (2 * 623217985) := (by apply le_natSqrt_iff_s24.mpr; rw [Nat.pow_two]; omega); have hlo : 34000 ≤ H_T6_T2_raw 623217985 := (by unfold H_T6_T2_raw; simp only [show (623217985 : Nat) ≠ 0 by omega, ↓reduceIte, hM1]; exact Nat.le_trans (by decide : 34000 ≤ 35304 - (304 + 14)) (Nat.sub_le_sub_right hs2 _))
  have hhi : H_T6_T2_raw 623217985 ≤ 1 + 623217985 / 200 := (by unfold H_T6_T2_raw; simp only [show (623217985 : Nat) ≠ 0 by omega, ↓reduceIte, hM1]; exact Nat.le_trans (Nat.sub_le_sub_right hs1 _) (by decide : 35306 - (304 + 14) ≤ 1 + 623217985 / 200)); exact ⟨hlo, hhi⟩
private theorem H_T6_T2_raw_pow2_29_bound : H_T6_T2_raw (2 ^ 29 - 1) ≤ 1 + 623217985 / 200 := by
  have hbp := bitLen_pred_pow2_s24 29 (by omega); have hdiv19 : (15 * 29 + 18) / 19 = 23 := (by rw [show 15 * 29 + 18 = 19 * 23 + 16 by omega, Nat.mul_add_div (by decide : 0 < 19), Nat.div_eq_of_lt (by decide : 16 < 19)]); have hM2 : M_T6_T2 (2 ^ 29 - 1) = 292 := M_T6_T2_eq_of_bitLen_s24 (2 ^ 29 - 1) 29 23 292 hbp hdiv19 rfl
  have hs3 : natSqrt (2 * (2 ^ 29 - 1)) ≤ 35306 := by
    apply Classical.byContradiction; intro hgt
    have h1 : 35307 ^ 2 ≤ 2 * (2 ^ 29 - 1) := le_natSqrt_iff_s24.mp (by omega); rw [Nat.pow_two] at h1; omega
  unfold H_T6_T2_raw; simp only [show 2 ^ 29 - 1 ≠ 0 by omega, ↓reduceIte, hM2]; exact Nat.le_trans (Nat.sub_le_sub_right hs3 _) (by decide : 35306 - (292 + 14) ≤ 1 + 623217985 / 200)
private theorem H_T6_T2_mono_623217985_bounds : 34000 ≤ H_T6_T2_mono 623217985 ∧ H_T6_T2_mono 623217985 ≤ 1 + 623217985 / 200 := by
  have hbl := bitLen_eq_of_bounds_s24 (by decide) (by decide) (by decide : 623217985 < 2 ^ 30); have hraw1 := H_T6_T2_raw_623217985_bounds; have hraw2 : H_T6_T2_raw (2 ^ (bitLen 623217985 - 1) - 1) ≤ 1 + 623217985 / 200 := (by rw [hbl, show 30 - 1 = 29 by rfl]; exact H_T6_T2_raw_pow2_29_bound)
  unfold H_T6_T2_mono; simp only [show ¬ (623217985 < 2 ^ 13) by decide, ↓reduceIte]; exact ⟨Nat.le_trans hraw1.1 (Nat.le_max_left _ _), Nat.max_le.mpr ⟨hraw1.2, hraw2⟩⟩

/-- Monotonicity of `H_T6`. -/
theorem H_T6_mono {a b : Nat} (hab : a ≤ b) : H_T6 a ≤ H_T6 b := by
  by_cases ha0 : a = 0
  · subst ha0; unfold H_T6; simp
  · have hb0 : b ≠ 0 := by omega
    by_cases ha_lt : a < 623217985 <;> by_cases hb_lt : b < 623217985
    · unfold H_T6; simp only [ha0, hb0, ha_lt, hb_lt, ↓reduceIte]; exact nat_max_le_max_s24 (Nat.le_refl _) (nat_min_le_min_s24 (H_T6_T1_mono_le hab) (Nat.le_refl _))
    · have hb_ge : 623217985 ≤ b := by omega
      have hcap := H_T6_T2_mono_623217985_bounds; have h1 := H_T6_T2_mono_mono_s24 hb_ge; have h2 := Nat.le_trans hcap.2 (Nat.add_le_add_left (div_mono_s24 (by decide : 0 < 200) hb_ge) 1); unfold H_T6; simp only [ha0, hb0, ha_lt, hb_lt, ↓reduceIte]; exact nat_max_le_max_s24 (Nat.le_refl _) (Nat.le_trans (Nat.min_le_right _ _) (Nat.le_min.mpr ⟨h1, h2⟩))
    · omega
    · unfold H_T6; simp only [ha0, hb0, ha_lt, hb_lt, ↓reduceIte]; exact nat_max_le_max_s24 (Nat.le_refl _) (nat_min_le_min_s24 (H_T6_T2_mono_mono_s24 hab) (Nat.add_le_add_left (div_mono_s24 (by decide : 0 < 200) hab) 1))
private theorem H_T6_T1_mono_le_sub2 {r : Nat} (hr : 47468 ≤ r) : H_T6_T1_mono r ≤ natSqrt (2 * r) - (M_T6_T1 r + 2) := by
  have hm16 : 16 ≤ bitLen r := by
    have := (bitLen_spec r).2 (by omega); apply Classical.byContradiction; intro hlt
    have : 2 ^ bitLen r ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega); have hlt47 : 2 ^ 15 < 47468 := (by decide); omega
  unfold H_T6_T1_mono; simp only [show ¬ (r < 2 ^ 7) by omega, ↓reduceIte]; apply Nat.max_le.mpr; constructor
  · unfold H_T6_T1_raw; simp only [show r ≠ 0 by omega, show ¬ (r < 47468) by omega, ↓reduceIte]; omega
  · by_cases hm16_eq : bitLen r = 16
    · rw [hm16_eq, show 16 - 1 = 15 by rfl]; have hs_r : 308 ≤ natSqrt (2 * r) := le_natSqrt_iff_s24.mpr (by omega)
      have hs15 : natSqrt (2 * (2 ^ 15 - 1)) ≤ 255 := by
        apply Classical.byContradiction; intro hgt
        have : 256 ^ 2 ≤ 2 * (2 ^ 15 - 1) := le_natSqrt_iff_s24.mp (by omega); have hno : ¬ (256 ^ 2 ≤ 2 * (2 ^ 15 - 1)) := (by decide); exact hno this
      have hraw15 : H_T6_T1_raw (2 ^ 15 - 1) ≤ 255 := (by unfold H_T6_T1_raw; simp only [show 2 ^ 15 - 1 ≠ 0 by decide, ↓reduceIte]; omega); have hM_r : M_T6_T1 r = 33 := (by unfold M_T6_T1; simp only [show ¬ (r < 1636) by omega, show ¬ (r < 47468) by omega, ↓reduceIte, hm16_eq])
      have hraw_r : 261 ≤ natSqrt (2 * r) - (M_T6_T1 r + 2) := (by rw [hM_r]; omega); exact Nat.le_trans (Nat.le_trans hraw15 (by decide : 255 ≤ 261)) hraw_r
    · have hm17 : 17 ≤ bitLen r := by omega
      have hpow16 : 47468 ≤ 2 ^ (bitLen r - 1) - 1 := (by have h1 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 16 ≤ bitLen r - 1); have h47 : 47468 ≤ 2 ^ 16 - 1 := (by decide); omega); have hp_le_r : 2 ^ (bitLen r - 1) - 1 ≤ r := (by have := ((bitLen_spec r).2 (by omega)).1; omega); have hs_le : natSqrt (2 * (2 ^ (bitLen r - 1) - 1)) ≤ natSqrt (2 * r) := natSqrt_mono_s24 (by omega)
      have hM_diff : M_T6_T1 r ≤ M_T6_T1 (2 ^ (bitLen r - 1) - 1) + 12 := by
        unfold M_T6_T1; simp only [show ¬ (r < 1636) by omega, show ¬ (r < 47468) by omega, show ¬ (2 ^ (bitLen r - 1) - 1 < 1636) by omega, show ¬ (2 ^ (bitLen r - 1) - 1 < 47468) by omega, ↓reduceIte]
        rw [bitLen_pred_pow2_s24 (bitLen r - 1) (by omega)]; have hd1 := Nat.div_add_mod (bitLen r - 1 + 18) 19; have hm1 := Nat.mod_lt (bitLen r - 1 + 18) (by decide : 0 < 19); have hd2 := Nat.div_add_mod (bitLen r + 18) 19; have hm2 := Nat.mod_lt (bitLen r + 18) (by decide : 0 < 19); omega
      unfold H_T6_T1_raw; simp only [show 2 ^ (bitLen r - 1) - 1 ≠ 0 by omega, show ¬ (2 ^ (bitLen r - 1) - 1 < 47468) by omega, ↓reduceIte]; omega
private theorem H_T6_T2_mono_le_sub2 {r : Nat} (hr : 623217985 ≤ r) : H_T6_T2_mono r ≤ natSqrt (2 * r) - (M_T6_T2 r + 2) := by
  have hm30 : 30 ≤ bitLen r := by
    have := (bitLen_spec r).2 (by omega); apply Classical.byContradiction; intro hlt
    have : 2 ^ bitLen r ≤ 2 ^ 29 := Nat.pow_le_pow_right (by decide) (by omega); have hlt623 : 2 ^ 29 < 623217985 := (by decide); omega
  have hp_le_r : 2 ^ (bitLen r - 1) - 1 ≤ r := (by have := ((bitLen_spec r).2 (by omega)).1; omega); have hs_le : natSqrt (2 * (2 ^ (bitLen r - 1) - 1)) ≤ natSqrt (2 * r) := natSqrt_mono_s24 (by omega)
  have hM_diff : M_T6_T2 r ≤ M_T6_T2 (2 ^ (bitLen r - 1) - 1) + 12 := (by unfold M_T6_T2; rw [bitLen_pred_pow2_s24 (bitLen r - 1) (by omega)]; have hd1 := Nat.div_add_mod (15 * (bitLen r - 1) + 18) 19; have hm1 := Nat.mod_lt (15 * (bitLen r - 1) + 18) (by decide : 0 < 19); have hd2 := Nat.div_add_mod (15 * bitLen r + 18) 19; have hm2 := Nat.mod_lt (15 * bitLen r + 18) (by decide : 0 < 19); omega)
  unfold H_T6_T2_mono H_T6_T2_raw; simp only [show ¬ (r < 2 ^ 13) by omega, show r ≠ 0 by omega, show 2 ^ (bitLen r - 1) - 1 ≠ 0 by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ bitLen r - 1); omega, ↓reduceIte]; exact Nat.max_le.mpr ⟨by omega, by omega⟩
private theorem H_T6_T2_ge_raw_s24 {r : Nat} (hr : 623217985 ≤ r) : H_T6_T2_raw r ≤ H_T6_T2_mono r := by have h13 : 2 ^ 13 ≤ 623217985 := (by decide); unfold H_T6_T2_mono; simp only [show ¬ (r < 2 ^ 13) by omega, ↓reduceIte]; exact Nat.le_max_left _ _
private theorem H_T6_T2_raw_sqrt_ratio {r B K : Nat} (hr : 623217985 ≤ r) (hB2 : 2 ≤ B) (hM : B * (M_T6_T2 r + 14) ≤ natSqrt (2 * r)) (hR0 : (B * B) * (K * (H_T6_T2_raw r + 1) ^ 2) ≤ 2 * ((B - 1) * (B - 1)) * 100 * (H_T6_T2_raw r) ^ 2) (hle_mono : H_T6_T2_raw r ≤ H_T6_T2_mono r) : K * r ≤ 100 * (H_T6 r) ^ 2 := by
  have hr0 : r ≠ 0 := (by omega); have hnot : ¬ (r < 623217985) := (by omega); have hM_le_s : M_T6_T2 r + 14 ≤ natSqrt (2 * r) := (by have : 1 * (M_T6_T2 r + 14) ≤ B * (M_T6_T2 r + 14) := Nat.mul_le_mul_right _ (by omega); omega)
  have hH_ge_s : (B - 1) * natSqrt (2 * r) ≤ B * H_T6_T2_raw r := by
    unfold H_T6_T2_raw; simp only [hr0, ↓reduceIte]; have hB1 : B = (B - 1) + 1 := (by omega)
    have h1 : B * natSqrt (2 * r) = (B - 1) * natSqrt (2 * r) + natSqrt (2 * r) := by
      conv => lhs; rw [hB1, Nat.add_mul, Nat.one_mul]
    have hsub : natSqrt (2 * r) - (M_T6_T2 r + 14) + (M_T6_T2 r + 14) = natSqrt (2 * r) := (by omega); have h2 : B * (natSqrt (2 * r) - (M_T6_T2 r + 14)) + B * (M_T6_T2 r + 14) = B * natSqrt (2 * r) := (by rw [← Nat.mul_add, hsub]); omega
  have hs2 := (natSqrt_spec (2 * r)).2; have hB1_lt : (B - 1) * (natSqrt (2 * r) + 1) ≤ B * (H_T6_T2_raw r + 1) := (by rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one]; omega)
  have hsq1 : ((B - 1) * (B - 1)) * (2 * r) ≤ (B * B) * (H_T6_T2_raw r + 1) ^ 2 := by
    have h1 : ((B - 1) * (B - 1)) * (2 * r) < ((B - 1) * (B - 1)) * (natSqrt (2 * r) + 1) ^ 2 := Nat.mul_lt_mul_of_pos_left hs2 (Nat.mul_pos (by omega) (by omega)); have h2 : ((B - 1) * (B - 1)) * (natSqrt (2 * r) + 1) ^ 2 = ((B - 1) * (natSqrt (2 * r) + 1)) ^ 2 := (by rw [Nat.mul_pow, Nat.pow_two, Nat.pow_two])
    have h3 : ((B - 1) * (natSqrt (2 * r) + 1)) ^ 2 ≤ (B * (H_T6_T2_raw r + 1)) ^ 2 := (by rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hB1_lt hB1_lt); have h4 : (B * (H_T6_T2_raw r + 1)) ^ 2 = (B * B) * (H_T6_T2_raw r + 1) ^ 2 := (by rw [Nat.mul_pow, Nat.pow_two]); omega
  have hraw_sq : K * r ≤ 100 * (H_T6_T2_raw r) ^ 2 := by
    have hm1 : ((B - 1) * (B - 1)) * (2 * (K * r)) ≤ 2 * ((B - 1) * (B - 1)) * 100 * (H_T6_T2_raw r) ^ 2 := by
      calc ((B - 1) * (B - 1)) * (2 * (K * r)) = K * (((B - 1) * (B - 1)) * (2 * r)) := by ac_rfl
        _ ≤ K * ((B * B) * (H_T6_T2_raw r + 1) ^ 2) := Nat.mul_le_mul_left K hsq1
        _ = (B * B) * (K * (H_T6_T2_raw r + 1) ^ 2) := by ac_rfl
        _ ≤ 2 * ((B - 1) * (B - 1)) * 100 * (H_T6_T2_raw r) ^ 2 := hR0
    have hpos : 0 < 2 * ((B - 1) * (B - 1)) := Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega))
    have hm2 : 2 * ((B - 1) * (B - 1)) * (K * r) ≤ 2 * ((B - 1) * (B - 1)) * (100 * (H_T6_T2_raw r) ^ 2) := by
      calc 2 * ((B - 1) * (B - 1)) * (K * r) = ((B - 1) * (B - 1)) * (2 * (K * r)) := by ac_rfl
        _ ≤ 2 * ((B - 1) * (B - 1)) * 100 * (H_T6_T2_raw r) ^ 2 := hm1
        _ = 2 * ((B - 1) * (B - 1)) * (100 * (H_T6_T2_raw r) ^ 2) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left hm2 hpos
  unfold H_T6; simp only [hr0, hnot, ↓reduceIte]; by_cases hcmp : H_T6_T2_mono r ≤ 1 + r / 200
  · have hmin : Nat.min (H_T6_T2_mono r) (1 + r / 200) = H_T6_T2_mono r :=
      Nat.le_antisymm (Nat.min_le_left _ _) (Nat.le_min.mpr ⟨Nat.le_refl _, hcmp⟩)
    rw [hmin]; have hle : H_T6_T2_raw r ≤ Nat.max 1 (H_T6_T2_mono r) := Nat.le_trans hle_mono (Nat.le_max_right _ _); have hsq : (H_T6_T2_raw r) ^ 2 ≤ (Nat.max 1 (H_T6_T2_mono r)) ^ 2 := (by rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hle hle); exact Nat.le_trans hraw_sq (Nat.mul_le_mul_left 100 hsq)
  · have hmin : Nat.min (H_T6_T2_mono r) (1 + r / 200) = 1 + r / 200 :=
      Nat.le_antisymm (Nat.min_le_right _ _) (Nat.le_min.mpr ⟨by omega, Nat.le_refl _⟩)
    rw [hmin]; have hr_le : r ≤ 200 * (1 + r / 200) := (by have := nat_div_lt_mul_succ_s24 r 200 (by decide); omega); have h200 : 400 ≤ 1 + r / 200 := (by omega); have hsq2 : 400 * (1 + r / 200) ≤ (1 + r / 200) ^ 2 := (by rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ h200)
    have hK_le : K ≤ 200 := by
      have hsq_inc : H_T6_T2_raw r ^ 2 ≤ (H_T6_T2_raw r + 1) ^ 2 := (by rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)); have h1 : (B * B) * (K * (H_T6_T2_raw r) ^ 2) ≤ (B * B) * (K * (H_T6_T2_raw r + 1) ^ 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsq_inc)
      have hpos : 0 < H_T6_T2_raw r ^ 2 := by
        apply Nat.pow_pos
        have hpos_s : 35304 ≤ natSqrt (2 * r) := le_natSqrt_iff_s24.mpr (by omega); have h2M : 2 * (M_T6_T2 r + 14) ≤ natSqrt (2 * r) := Nat.le_trans (Nat.mul_le_mul_right _ hB2) hM; unfold H_T6_T2_raw; simp only [hr0, ↓reduceIte]; omega
      have hB_le : (B - 1) * (B - 1) ≤ B * B := Nat.mul_le_mul (by omega) (by omega)
      have h2 : (B * B) * K * H_T6_T2_raw r ^ 2 ≤ (2 * (B * B) * 100) * H_T6_T2_raw r ^ 2 := (by have ha1 : (B * B) * K * H_T6_T2_raw r ^ 2 = (B * B) * (K * H_T6_T2_raw r ^ 2) := (by ac_rfl); have ha2 : 2 * ((B - 1) * (B - 1)) * 100 * H_T6_T2_raw r ^ 2 ≤ (2 * (B * B) * 100) * H_T6_T2_raw r ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 100 (Nat.mul_le_mul_left 2 hB_le)); omega)
      rw [Nat.mul_comm ((B * B) * K) _, Nat.mul_comm (2 * (B * B) * 100) _] at h2; have h3 := Nat.le_of_mul_le_mul_left h2 hpos; exact Nat.le_of_mul_le_mul_left (by omega : (B * B) * K ≤ (B * B) * 200) (Nat.mul_pos (by omega) (by omega))
    have hlin_sq : K * r ≤ 100 * (1 + r / 200) ^ 2 := (by have hkr1 : K * r ≤ 200 * (200 * (1 + r / 200)) := Nat.mul_le_mul hK_le hr_le; have h400 : 200 * 200 = 100 * 400 := (by decide); have hkr2 : 200 * (200 * (1 + r / 200)) = 100 * (400 * (1 + r / 200)) := (by rw [← Nat.mul_assoc, h400, Nat.mul_assoc]); have hkr3 : 100 * (400 * (1 + r / 200)) ≤ 100 * (1 + r / 200) ^ 2 := Nat.mul_le_mul_left 100 hsq2; omega)
    have hle : 1 + r / 200 ≤ Nat.max 1 (1 + r / 200) := Nat.le_max_right _ _; have hsq : (1 + r / 200) ^ 2 ≤ (Nat.max 1 (1 + r / 200)) ^ 2 := (by rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hle hle); exact Nat.le_trans hlin_sq (Nat.mul_le_mul_left 100 hsq)
private theorem exp_4_linear_sq_le_pow2_s24 (a b k0 : Nat) (hk0 : 1 ≤ k0) (hbase : 4 * (a * k0 + b) ^ 2 ≤ 2 ^ (k0 - 1)) (h3a : 3 * a ≤ a * k0 + b) : ∀ k : Nat, k0 ≤ k → 4 * (a * k + b) ^ 2 ≤ 2 ^ (k - 1) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases heq : k + 1 = k0
    · rw [heq]; exact hbase
    · have hk_ge : k0 ≤ k := by omega
      have ih1 := ih hk_ge; have h2e : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := (by rw [show k + 1 - 1 = (k - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm _ 2]); let x := a * k + b; have hstep_x : a * (k + 1) + b = x + a := (by dsimp [x]; rw [Nat.mul_add, Nat.mul_one]; omega); have hx_ge : a * k0 + b ≤ x := (by dsimp [x]; have := Nat.mul_le_mul_left a hk_ge; omega); have ha_le_x : a ≤ x := (by omega)
      have ha_sq : a ^ 2 ≤ a * x := (by rw [Nat.pow_two]; exact Nat.mul_le_mul_left a ha_le_x); have h3ax : (3 * a) * x ≤ x ^ 2 := (by rw [Nat.pow_two]; exact Nat.mul_le_mul_right x (by omega)); have h3ax_eq : (3 * a) * x = 2 * (x * a) + a * x := (by have h1 : (3 * a) * x = (2 + 1) * (a * x) := (by ac_rfl); rw [h1, Nat.add_mul, Nat.one_mul, Nat.mul_comm a x])
      have hexp : (x + a) ^ 2 = x ^ 2 + 2 * (x * a) + a ^ 2 := sq_add_s24 x a; have hsq : (x + a) ^ 2 ≤ 2 * x ^ 2 := (by omega); rw [hstep_x, h2e]; change 4 * (x + a) ^ 2 ≤ 2 * 2 ^ (k - 1)
      calc 4 * (x + a) ^ 2 ≤ 4 * (2 * x ^ 2) := Nat.mul_le_mul_left 4 hsq
        _ = 2 * (4 * x ^ 2) := by ac_rfl
        _ ≤ 2 * 2 ^ (k - 1) := Nat.mul_le_mul_left 2 ih1
private theorem M_T6_T2_linear_bound_s24 (r : Nat) : M_T6_T2 r + 14 ≤ 10 * bitLen r + 42 := by
  unfold M_T6_T2; have hd := Nat.div_mul_le_self (15 * bitLen r + 18) 19; rw [Nat.mul_comm] at hd; let q := (15 * bitLen r + 18) / 19
  have h19 : 19 * (12 * q) ≤ 19 * (10 * bitLen r + 12) := (by have h1 : 19 * (12 * q) = 12 * (19 * q) := (by ac_rfl); have h2 : 12 * (15 * bitLen r + 18) ≤ 19 * (10 * bitLen r + 12) := (by omega); omega); have hle : 12 * q ≤ 10 * bitLen r + 12 := Nat.le_of_mul_le_mul_left h19 (by decide); change 16 + 12 * q + 14 ≤ 10 * bitLen r + 42; omega

/-- Global `√r` lower bound for `H_T6 r` (Tier 1, `(d)`):
    1) `∀ r ≥ 1, r ≤ 200 * (H_T6 r)^2 ∧ 1 ≤ H_T6 r`;
    2) `∀ r ≥ 623217985, 196 * r ≤ 100 * (H_T6 r)^2`;
    3) `∀ r ≥ 2^40, 199 * r ≤ 100 * (H_T6 r)^2` (`H_T6(r) / √r → √2`). -/
private theorem T6_T2_margin_100_s24 {r : Nat} (hr : 623217985 ≤ r) : 100 * (M_T6_T2 r + 14) ≤ natSqrt (2 * r) := by
  by_cases hm32 : bitLen r ≤ 32
  · have hM_le : M_T6_T2 r + 14 ≤ 342 := by
      unfold M_T6_T2; have := div_mono_s24 (by decide : 0 < 19) (by omega : 15 * bitLen r + 18 ≤ 15 * 32 + 18); have hnum : (15 * 32 + 18) / 19 = 26 := (by decide); omega
    have := le_natSqrt_iff_s24.mpr (by omega : 35304 ^ 2 ≤ 2 * r); omega
  · by_cases hm40 : bitLen r ≤ 40
    · have hpow32 : 2 ^ 32 ≤ r := Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : 32 ≤ bitLen r - 1))
        ((bitLen_spec r).2 (by omega)).1
      have := le_natSqrt_iff_s24.mpr (by omega : 92681 ^ 2 ≤ 2 * r); have := M_T6_T2_linear_bound_s24 r; omega
    · have hpow := exp_4_linear_sq_le_pow2_s24 1000 4200 41 (by decide) (by decide) (by decide) (bitLen r) (by omega); have hb := ((bitLen_spec r).2 (by omega)).1; have hM_le := M_T6_T2_linear_bound_s24 r; exact le_natSqrt_iff_s24.mpr (Nat.le_trans (sq_le_sq_s24 (by omega : 100 * (M_T6_T2 r + 14) ≤ 1000 * bitLen r + 4200)) (by omega))
theorem H_T6_global_sqrt_lb : (∀ r : Nat, 1 ≤ r → r ≤ 200 * (H_T6 r) ^ 2 ∧ 1 ≤ H_T6 r) ∧ (∀ r : Nat, 623217985 ≤ r → 196 * r ≤ 100 * (H_T6 r) ^ 2) ∧ (∀ r : Nat, 2 ^ 40 ≤ r → 199 * r ≤ 100 * (H_T6 r) ^ 2) := by
  have hT2_lb : ∀ r : Nat, 623217985 ≤ r → 196 * r ≤ 100 * (H_T6 r) ^ 2 := fun r hr => by
    have h100 := T6_T2_margin_100_s24 hr; have hs35 : 35304 ≤ natSqrt (2 * r) := le_natSqrt_iff_s24.mpr (by omega); have hH_ge : 34000 ≤ H_T6_T2_raw r := (by have hM_div := (Nat.le_div_iff_mul_le (by decide : 0 < 100)).mpr (by rw [Nat.mul_comm]; exact h100); unfold H_T6_T2_raw; simp only [show r ≠ 0 by omega, ↓reduceIte]; omega)
    have hR0 : (100 * 100) * (196 * (H_T6_T2_raw r + 1) ^ 2) ≤ 2 * (99 * 99) * 100 * (H_T6_T2_raw r) ^ 2 := by
      have hHH : 34000 * H_T6_T2_raw r ≤ (H_T6_T2_raw r) ^ 2 := (by rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ hH_ge); have hsq : 10000 * (H_T6_T2_raw r + 1) ^ 2 ≤ 10001 * (H_T6_T2_raw r) ^ 2 := (by rw [sq_add_s24]; omega); have h4 := Nat.mul_le_mul_left 196 hsq; have hc1 : (100 * 100) * 196 = 196 * 10000 := (by decide); have hc2 : 2 * (99 * 99) * 100 = 1960200 := (by decide); rw [← Nat.mul_assoc, hc1, Nat.mul_assoc, hc2]
      calc 196 * (10000 * (H_T6_T2_raw r + 1) ^ 2) ≤ 196 * (10001 * (H_T6_T2_raw r) ^ 2) := h4
        _ = (196 * 10001) * (H_T6_T2_raw r) ^ 2 := by rw [← Nat.mul_assoc]
        _ ≤ 1960200 * (H_T6_T2_raw r) ^ 2 := Nat.mul_le_mul_right _ (by decide)
    exact H_T6_T2_raw_sqrt_ratio hr (by decide) h100 hR0 (H_T6_T2_ge_raw_s24 hr)
  refine ⟨?_, hT2_lb, ?_⟩
  · intro r hr1; have hge1 : 1 ≤ H_T6 r := (by unfold H_T6; simp only [show r ≠ 0 by omega, ↓reduceIte]; split <;> exact Nat.le_max_left _ _); refine ⟨?_, hge1⟩
    have hlin_sq : ∀ x : Nat, x ≤ 200 * (1 + x / 200) ^ 2 := fun x => (by have := nat_div_lt_mul_succ_s24 x 200 (by decide); have : 1 + x / 200 ≤ (1 + x / 200) ^ 2 := (by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)); omega); by_cases hr47 : r < 47468
    · have h34 := H_T6_T2_mono_623217985_bounds.1; have hH_eq : H_T6 r = 1 + r / 200 := (by unfold H_T6; simp only [show r ≠ 0 by omega, show r < 623217985 by omega, ↓reduceIte, H_T6_T1_eq_linear_below hr1 hr47]; exact nat_max_min_eq_left_s24 _ _ (by omega) (by omega)); rw [hH_eq]; exact hlin_sq r
    · by_cases hr623 : r < 623217985
      · have hm30 : bitLen r ≤ 30 := bitLen_le_of_lt_pow2_s24 hr1 (Nat.lt_of_lt_of_le hr623 (by decide)); have hM_le : M_T6_T1 r + 14 ≤ 59 := (by unfold M_T6_T1; simp only [show ¬ (r < 1636) by omega, hr47, ↓reduceIte]; have := div_mono_s24 (by decide : 0 < 19) (by omega : bitLen r + 18 ≤ 30 + 18); omega); have hs308 : 308 ≤ natSqrt (2 * r) := le_natSqrt_iff_s24.mpr (by omega)
        have hraw_lb : natSqrt (2 * r) - 59 ≤ H_T6_T1_mono r := (by have h1 : natSqrt (2 * r) - 59 ≤ H_T6_T1_raw r := (by unfold H_T6_T1_raw; simp only [show r ≠ 0 by omega, hr47, ↓reduceIte]; omega); have : 2 ^ 7 ≤ r := Nat.le_trans (by decide) (by omega : 47468 ≤ r); unfold H_T6_T1_mono; simp only [show ¬ (r < 2 ^ 7) by omega, ↓reduceIte]; exact Nat.le_trans h1 (Nat.le_max_left _ _))
        have hr_le_raw : r ≤ 200 * (natSqrt (2 * r) - 59) ^ 2 := (by have hs2 := (natSqrt_spec (2 * r)).2; have hsq := sq_le_sq_s24 (by omega : natSqrt (2 * r) + 1 ≤ 2 * (natSqrt (2 * r) - 59)); rw [Nat.mul_pow, show (2 : Nat) ^ 2 = 4 by decide] at hsq; omega)
        have hT1_sq : r ≤ 200 * (H_T6_T1 r) ^ 2 := by
          unfold H_T6_T1; simp only [show r ≠ 0 by omega, show ¬ (r < 1636) by omega, hr47, ↓reduceIte]; by_cases hcmp : H_T6_T1_mono r ≤ 1 + r / 200
          · rw [nat_max_min_eq_left_s24 _ _ (by omega) hcmp]; exact Nat.le_trans hr_le_raw (Nat.mul_le_mul_left 200 (sq_le_sq_s24 hraw_lb))
          · rw [nat_max_min_eq_right_s24 _ _ (by omega) (by omega)]; exact hlin_sq r
        have hcap := H_T6_T2_mono_623217985_bounds.1; have hr_le_cap : r ≤ 200 * (H_T6_T2_mono 623217985) ^ 2 := Nat.le_trans (by omega : r ≤ 200 * 34000 ^ 2) (Nat.mul_le_mul_left 200 (sq_le_sq_s24 hcap)); unfold H_T6; simp only [show r ≠ 0 by omega, hr623, ↓reduceIte]; by_cases hcmp : H_T6_T1 r ≤ H_T6_T2_mono 623217985
        · exact Nat.le_trans hT1_sq (Nat.mul_le_mul_left 200 (sq_le_sq_s24 (Nat.le_trans (Nat.le_min.mpr ⟨Nat.le_refl _, hcmp⟩) (Nat.le_max_right _ _))))
        · rw [nat_max_min_eq_right_s24 _ _ (by omega) (by omega)]; exact hr_le_cap
      · have h196 := hT2_lb r (by omega); omega
  · intro r hr40; have hr623 : 623217985 ≤ r := Nat.le_trans (by decide) hr40; have hm41 : 41 ≤ bitLen r := bitLen_ge_of_pow2_le_s24 (by omega) hr40; have hpow := exp_4_linear_sq_le_pow2_s24 10000 42000 41 (by decide) (by decide) (by decide) (bitLen r) hm41
    have hb := ((bitLen_spec r).2 (by omega)).1; have hM_le := M_T6_T2_linear_bound_s24 r; have h1000 : 1000 * (M_T6_T2 r + 14) ≤ natSqrt (2 * r) := le_natSqrt_iff_s24.mpr (Nat.le_trans (sq_le_sq_s24 (by omega : 1000 * (M_T6_T2 r + 14) ≤ 10000 * bitLen r + 42000)) (by omega))
    have hs40 : 1482910 ≤ natSqrt (2 * r) := le_natSqrt_iff_s24.mpr (Nat.le_trans (by decide : 1482910 ^ 2 ≤ 2 * 2 ^ 40) (by omega)); have hH_ge : 1400000 ≤ H_T6_T2_raw r := (by have := (Nat.le_div_iff_mul_le (by decide : 0 < 1000)).mpr (by rw [Nat.mul_comm]; exact h1000); unfold H_T6_T2_raw; simp only [show r ≠ 0 by omega, ↓reduceIte]; omega)
    have hR0 : (1000 * 1000) * (199 * (H_T6_T2_raw r + 1) ^ 2) ≤ 2 * (999 * 999) * 100 * (H_T6_T2_raw r) ^ 2 := by
      have hHH : 1400000 * H_T6_T2_raw r ≤ (H_T6_T2_raw r) ^ 2 := (by rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ hH_ge); have hsq : 10000 * (H_T6_T2_raw r + 1) ^ 2 ≤ 10001 * (H_T6_T2_raw r) ^ 2 := (by rw [sq_add_s24]; omega); have h4 := Nat.mul_le_mul_left 19900 hsq; have hc1 : (1000 * 1000) * 199 = 19900 * 10000 := (by decide)
      have hc2 : 2 * (999 * 999) * 100 = 199600200 := (by decide); rw [← Nat.mul_assoc, hc1, Nat.mul_assoc, hc2]
      calc 19900 * (10000 * (H_T6_T2_raw r + 1) ^ 2) ≤ 19900 * (10001 * (H_T6_T2_raw r) ^ 2) := h4
        _ = (19900 * 10001) * (H_T6_T2_raw r) ^ 2 := by rw [← Nat.mul_assoc]
        _ ≤ 199600200 * (H_T6_T2_raw r) ^ 2 := Nat.mul_le_mul_right _ (by decide)
    exact H_T6_T2_raw_sqrt_ratio hr623 (by decide) h1000 hR0 (H_T6_T2_ge_raw_s24 hr623)
private theorem lin_200_scale_s24 (q r' : Nat) (hq : 1 ≤ q) : 1 + (q * r') / 200 ≤ q * (1 + r' / 200) := by
  have hlt := nat_div_lt_mul_succ_s24 r' 200 (by decide); have hmul : q * r' < (q * (r' / 200) + q) * 200 := (by have h1 : q * r' < q * (200 * (r' / 200 + 1)) := Nat.mul_lt_mul_of_pos_left hlt hq; have h2 : q * (200 * (r' / 200 + 1)) = (q * (r' / 200) + q) * 200 := (by rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.add_mul]; ac_rfl); omega)
  have hdiv : (q * r') / 200 < q * (r' / 200) + q := (Nat.div_lt_iff_lt_mul (by decide : 0 < 200)).mpr hmul; rw [Nat.mul_add, Nat.mul_one]; omega
private theorem sqrt_scale_margin_s24 (q r' C : Nat) (hq : 2 ≤ q) (hC : 1 ≤ C) (h4C : 4 * C + 2 ≤ natSqrt (2 * r')) : natSqrt (2 * (q * r')) ≤ q * (natSqrt (2 * r') - C) := by
  let s := natSqrt (2 * r'); have hs2 := (natSqrt_spec (2 * r')).2; have hsC : C ≤ s := (by dsimp [s]; omega)
  have hdiff_sq : (s + 1) ^ 2 ≤ 2 * (s - C) ^ 2 := by
    have h1 : (s + 1) ^ 2 = s ^ 2 + 2 * s + 1 := (by rw [sq_add_s24]; omega)
    have h2 : (s - C) ^ 2 + 2 * ((s - C) * C) + C ^ 2 = s ^ 2 := by
      have : s = (s - C) + C := (by omega)
      conv => rhs; rw [this]; rw [sq_add_s24]
    have h3 : (s - C) * C + C * C = s * C := by
      have : s = (s - C) + C := (by omega)
      conv => rhs; rw [this, Nat.add_mul]
    have hC2 : 1 ≤ C ^ 2 := (by rw [Nat.pow_two]; exact Nat.mul_le_mul hC hC); have hs_mul : (4 * C + 2) * s ≤ s ^ 2 := (by rw [Nat.pow_two]; exact Nat.mul_le_mul_right s h4C)
    have hmul_eq : (4 * C + 2) * s = 4 * (s * C) + 2 * s := by
      rw [Nat.add_mul]; have : (4 * C) * s = 4 * (s * C) := by ac_rfl
      omega
    have hC_sq : C ^ 2 = C * C := Nat.pow_two C; omega
  have hq2 : 2 * q ≤ q * q := (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left q hq)
  have hq_sq : 2 * (q * r') < (q * (s - C)) ^ 2 := by
    have h1 : 2 * (q * r') = q * (2 * r') := (by ac_rfl); have h2 : q * (2 * r') < q * (s + 1) ^ 2 := Nat.mul_lt_mul_of_pos_left hs2 (by omega); have h3 : q * (s + 1) ^ 2 ≤ q * (2 * (s - C) ^ 2) := Nat.mul_le_mul_left q hdiff_sq; have h4 : q * (2 * (s - C) ^ 2) = (2 * q) * (s - C) ^ 2 := (by ac_rfl)
    have h5 : (2 * q) * (s - C) ^ 2 ≤ (q * q) * (s - C) ^ 2 := Nat.mul_le_mul_right _ hq2; have h6 : (q * q) * (s - C) ^ 2 = (q * (s - C)) ^ 2 := (by rw [Nat.mul_pow, Nat.pow_two, Nat.pow_two]); omega
  apply Classical.byContradiction; intro hgt
  have hle : q * (s - C) + 1 ≤ natSqrt (2 * (q * r')) := Nat.lt_of_not_le hgt; have hsq_le := le_natSqrt_iff_s24.mp hle; have hsq_gt : (q * (s - C)) ^ 2 < (q * (s - C) + 1) ^ 2 := (by have hpos_qsc : 0 < q * (s - C) := Nat.mul_pos (by omega) (by omega); rw [Nat.pow_two, Nat.pow_two]; exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega) hpos_qsc) (Nat.mul_le_mul_left _ (by omega)))
  change 2 * (q * r') < (q * (s - C)) ^ 2 at hq_sq; change (q * (s - C) + 1) ^ 2 ≤ 2 * (q * r') at hsq_le; omega
private theorem H_T6_T1_le_lin_s24 (x : Nat) (hx0 : x ≠ 0) : H_T6_T1 x ≤ 1 + x / 200 := by
  unfold H_T6_T1; simp only [hx0, ↓reduceIte]; split
  · exact Nat.max_le.mpr ⟨by omega, Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)⟩
  · split
    · exact Nat.max_le.mpr ⟨by omega, Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)⟩
    · exact Nat.max_le.mpr ⟨by omega, Nat.min_le_right _ _⟩
private theorem H_T6_T1_ge_one_s24 (x : Nat) (hx0 : x ≠ 0) : 1 ≤ H_T6_T1 x := by
  unfold H_T6_T1; simp only [hx0, ↓reduceIte]; split
  · exact Nat.le_max_left _ _
  · split <;> exact Nat.le_max_left _ _
private theorem H_T6_T1_mono_47468_ge_261 (r : Nat) (hr : 47468 ≤ r) : 261 ≤ H_T6_T1_mono r := by have h47m : 261 ≤ H_T6_T1_mono 47468 := Nat.le_trans H_T6_T1_raw_47468_ge_261 (H_T6_T1_raw_le_mono_s24 (by decide)); exact Nat.le_trans h47m (H_T6_T1_mono_ge47468 (by decide) hr)
/-- Non-primitive scaling for `H_T6_T1` (`q * r' < 623217985`). -/
theorem H_T6_T1_nonprimitive_scaling (q r' : Nat) (hq : 1 ≤ q) (hr' : 1 ≤ r') (hqr : q * r' < 623217985) : H_T6_T1 (q * r') ≤ q * H_T6_T1 r' := by
  by_cases hq1 : q = 1
  · subst hq1; simp
  · have hq2 : 2 ≤ q := by omega
    have hr'lt : r' < 623217985 := (by have := Nat.le_mul_of_pos_left r' hq; omega); have hqr0 : q * r' ≠ 0 := (by have := Nat.mul_pos hq hr'; omega); by_cases hr'47 : r' < 47468
    · rw [H_T6_T1_eq_linear_below hr' hr'47]; exact Nat.le_trans (H_T6_T1_le_lin_s24 (q * r') hqr0) (lin_200_scale_s24 q r' hq)
    · have hr'ge : 47468 ≤ r' := by omega
      have hqr_ge : 47468 ≤ q * r' := (by have := Nat.le_mul_of_pos_left r' hq; omega); have hqr_sqrt : H_T6_T1 (q * r') ≤ natSqrt (2 * (q * r')) := (by have := H_T6_T1_mono_le_sub2 hqr_ge; unfold H_T6_T1; simp only [hqr0, show ¬ (q * r' < 1636) by omega, show ¬ (q * r' < 47468) by omega, ↓reduceIte]; exact Nat.max_le.mpr ⟨le_natSqrt_iff_s24.mpr (by omega), Nat.le_trans (Nat.min_le_left _ _) (by omega)⟩)
      by_cases hlin : 1 + r' / 200 ≤ H_T6_T1_mono r'
      · have hT1 : H_T6_T1 r' = 1 + r' / 200 := by
          unfold H_T6_T1; simp only [show r' ≠ 0 by omega, show ¬ (r' < 1636) by omega, hr'47, ↓reduceIte]; exact nat_max_min_eq_right_s24 _ _ (by omega) hlin
        rw [hT1]; exact Nat.le_trans (H_T6_T1_le_lin_s24 (q * r') hqr0) (lin_200_scale_s24 q r' hq)
      · have h261 := H_T6_T1_mono_47468_ge_261 r' hr'ge; have hT1 : H_T6_T1 r' = H_T6_T1_mono r' := (by unfold H_T6_T1; simp only [show r' ≠ 0 by omega, show ¬ (r' < 1636) by omega, hr'47, ↓reduceIte]; exact nat_max_min_eq_left_s24 _ _ (by omega) (by omega))
        rw [hT1]; have hm30 : bitLen r' ≤ 30 := bitLen_le_of_lt_pow2_s24 hr' (Nat.lt_of_lt_of_le hr'lt (by decide)); have hM_le : M_T6_T1 r' + 14 ≤ 59 := (by unfold M_T6_T1; simp only [show ¬ (r' < 1636) by omega, hr'47, ↓reduceIte]; have := div_mono_s24 (by decide : 0 < 19) (by omega : bitLen r' + 18 ≤ 30 + 18); omega)
        have hs308 : 308 ≤ natSqrt (2 * r') := le_natSqrt_iff_s24.mpr (by omega); have hsc := sqrt_scale_margin_s24 q r' (M_T6_T1 r' + 14) hq2 (by omega) (by omega); have hraw_eq : natSqrt (2 * r') - (M_T6_T1 r' + 14) = H_T6_T1_raw r' := (by unfold H_T6_T1_raw; simp only [show r' ≠ 0 by omega, hr'47, ↓reduceIte])
        have h128 : 2 ^ 7 ≤ 47468 := (by decide); have hraw_le : H_T6_T1_raw r' ≤ H_T6_T1_mono r' := (by unfold H_T6_T1_mono; simp only [show ¬ (r' < 2 ^ 7) by omega, ↓reduceIte]; exact Nat.le_max_left _ _); rw [hraw_eq] at hsc; exact Nat.le_trans hqr_sqrt (Nat.le_trans hsc (Nat.mul_le_mul_left q hraw_le))

/-- Non-primitive scaling for `H_T6` (`∀ q ≥ 1, r' ≥ 1, H_T6 (q * r') ≤ q * H_T6 r'`). -/
theorem H_T6_nonprimitive_scaling (q r' : Nat) (hq : 1 ≤ q) (hr' : 1 ≤ r') : H_T6 (q * r') ≤ q * H_T6 r' := by
  by_cases hq1 : q = 1
  · subst hq1; simp
  · have hq2 : 2 ≤ q := by omega
    have hqr0 : q * r' ≠ 0 := (by have := Nat.mul_pos hq hr'; omega)
    have hT6_le_lin : ∀ x, x ≠ 0 → H_T6 x ≤ 1 + x / 200 := fun x hx0 => by
      unfold H_T6; simp only [hx0, ↓reduceIte]; split
      · exact Nat.max_le.mpr ⟨by omega, Nat.le_trans (Nat.min_le_left _ _) (H_T6_T1_le_lin_s24 x hx0)⟩
      · exact Nat.max_le.mpr ⟨by omega, Nat.min_le_right _ _⟩
    have hT6_le_sqrt : ∀ x, 47468 ≤ x → H_T6 x ≤ natSqrt (2 * x) := fun x hx => by
      have h1s : 1 ≤ natSqrt (2 * x) := le_natSqrt_iff_s24.mpr (by omega); unfold H_T6; simp only [show x ≠ 0 by omega, ↓reduceIte]; split
      · have := H_T6_T1_mono_le_sub2 hx; have hT1 : H_T6_T1 x ≤ natSqrt (2 * x) := (by unfold H_T6_T1; simp only [show x ≠ 0 by omega, show ¬ (x < 1636) by omega, show ¬ (x < 47468) by omega, ↓reduceIte]; exact Nat.max_le.mpr ⟨h1s, Nat.le_trans (Nat.min_le_left _ _) (by omega)⟩); exact Nat.max_le.mpr ⟨h1s, Nat.le_trans (Nat.min_le_left _ _) hT1⟩
      · have := H_T6_T2_mono_le_sub2 (r := x) (by omega); exact Nat.max_le.mpr ⟨h1s, Nat.le_trans (Nat.min_le_left _ _) (by omega)⟩
    have h34 := H_T6_T2_mono_623217985_bounds.1; by_cases hqr_lt : q * r' < 623217985
    · have hr'_lt : r' < 623217985 := by have := Nat.le_mul_of_pos_left r' hq; omega
      have hsc_t1 := H_T6_T1_nonprimitive_scaling q r' hq hr' hqr_lt; unfold H_T6; simp only [hqr0, show r' ≠ 0 by omega, hqr_lt, hr'_lt, ↓reduceIte]; by_cases hcap : H_T6_T1 r' ≤ H_T6_T2_mono 623217985
      · have h1 := H_T6_T1_ge_one_s24 r' (by omega); rw [nat_max_min_eq_left_s24 (H_T6_T1 r') (H_T6_T2_mono 623217985) h1 hcap]; exact Nat.max_le.mpr ⟨Nat.le_trans h1 (Nat.le_mul_of_pos_left _ hq), Nat.le_trans (Nat.min_le_left _ _) hsc_t1⟩
      · rw [nat_max_min_eq_right_s24 (H_T6_T1 r') (H_T6_T2_mono 623217985) (by omega) (by omega)]
        exact Nat.max_le.mpr ⟨Nat.le_trans (by omega : 1 ≤ H_T6_T2_mono 623217985) (Nat.le_mul_of_pos_left _ hq),
          Nat.le_trans (Nat.min_le_right _ _) (Nat.le_mul_of_pos_left _ hq)⟩
    · have hqr_ge : 623217985 ≤ q * r' := by omega
      by_cases hr'_lt : r' < 623217985
      · by_cases hr'47 : r' < 47468
        · have hlin : H_T6 r' = 1 + r' / 200 := by
            unfold H_T6; simp only [show r' ≠ 0 by omega, hr'_lt, ↓reduceIte, H_T6_T1_eq_linear_below hr' hr'47]; exact nat_max_min_eq_left_s24 _ _ (by omega) (by omega)
          rw [hlin]; exact Nat.le_trans (hT6_le_lin (q * r') hqr0) (lin_200_scale_s24 q r' hq)
        · have hr'ge : 47468 ≤ r' := by omega
          by_cases hcap : H_T6_T1 r' ≤ H_T6_T2_mono 623217985
          · have h1 := H_T6_T1_ge_one_s24 r' (by omega); have hT6_eq : H_T6 r' = H_T6_T1 r' := (by unfold H_T6; simp only [show r' ≠ 0 by omega, hr'_lt, ↓reduceIte]; exact nat_max_min_eq_left_s24 _ _ h1 hcap); rw [hT6_eq]; by_cases hlin : 1 + r' / 200 ≤ H_T6_T1_mono r'
            · have hT1_lin : H_T6_T1 r' = 1 + r' / 200 := by
                unfold H_T6_T1; simp only [show r' ≠ 0 by omega, show ¬ (r' < 1636) by omega, hr'47, ↓reduceIte]; exact nat_max_min_eq_right_s24 _ _ (by omega) hlin
              rw [hT1_lin]; exact Nat.le_trans (hT6_le_lin (q * r') hqr0) (lin_200_scale_s24 q r' hq)
            · have h261 := H_T6_T1_mono_47468_ge_261 r' hr'ge; have hT1_mono : H_T6_T1 r' = H_T6_T1_mono r' := (by unfold H_T6_T1; simp only [show r' ≠ 0 by omega, show ¬ (r' < 1636) by omega, hr'47, ↓reduceIte]; exact nat_max_min_eq_left_s24 _ _ (by omega) (by omega))
              rw [hT1_mono]; have hm30 : bitLen r' ≤ 30 := bitLen_le_of_lt_pow2_s24 hr' (Nat.lt_of_lt_of_le hr'_lt (by decide)); have hM_le : M_T6_T1 r' + 14 ≤ 59 := (by unfold M_T6_T1; simp only [show ¬ (r' < 1636) by omega, hr'47, ↓reduceIte]; have := div_mono_s24 (by decide : 0 < 19) (by omega : bitLen r' + 18 ≤ 30 + 18); omega)
              have hs308 : 308 ≤ natSqrt (2 * r') := le_natSqrt_iff_s24.mpr (by omega); have hsc := sqrt_scale_margin_s24 q r' (M_T6_T1 r' + 14) hq2 (by omega) (by omega); have hraw_eq : natSqrt (2 * r') - (M_T6_T1 r' + 14) = H_T6_T1_raw r' := (by unfold H_T6_T1_raw; simp only [show r' ≠ 0 by omega, hr'47, ↓reduceIte])
              have h128 : 2 ^ 7 ≤ 47468 := (by decide); have hraw_le : H_T6_T1_raw r' ≤ H_T6_T1_mono r' := (by unfold H_T6_T1_mono; simp only [show ¬ (r' < 2 ^ 7) by omega, ↓reduceIte]; exact Nat.le_max_left _ _); rw [hraw_eq] at hsc; exact Nat.le_trans (hT6_le_sqrt (q * r') (by omega)) (Nat.le_trans hsc (Nat.mul_le_mul_left q hraw_le))
          · have hT6_eq : H_T6 r' = H_T6_T2_mono 623217985 := by
              unfold H_T6; simp only [show r' ≠ 0 by omega, hr'_lt, ↓reduceIte]; exact nat_max_min_eq_right_s24 _ _ (by omega) (by omega)
            rw [hT6_eq]
            have hsq_cap : natSqrt (2 * (q * r')) ≤ q * H_T6_T2_mono 623217985 := by
              apply Classical.byContradiction; intro hgt
              have hsq1 := Nat.le_trans (sq_le_sq_s24 (by have := Nat.mul_le_mul_left q h34; omega : q * 34000 + 1 ≤ q * H_T6_T2_mono 623217985 + 1)) (le_natSqrt_iff_s24.mp (by omega : q * H_T6_T2_mono 623217985 + 1 ≤ natSqrt (2 * (q * r')))); have hq2' : 2 * q ≤ q ^ 2 := (by rw [Nat.pow_two]; exact Nat.mul_le_mul_right q hq2)
              have hq_sq2 : 2 * q * 623217985 < q ^ 2 * 34000 ^ 2 := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by decide : 623217985 < 34000 ^ 2) (by omega)) (Nat.mul_le_mul_right _ hq2')
              have hmul_lt : 2 * (q * r') < q ^ 2 * 34000 ^ 2 := (by rw [← Nat.mul_assoc]; exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hr'_lt (by omega)) hq_sq2); have hq34 := sq_le_sq_s24 (by omega : q * 34000 ≤ q * 34000 + 1); rw [Nat.mul_pow] at hq34; omega
            exact Nat.le_trans (hT6_le_sqrt (q * r') (by omega)) hsq_cap
      · have hr'ge : 623217985 ≤ r' := by omega
        by_cases hlin : 1 + r' / 200 ≤ H_T6_T2_mono r'
        · have hT6_lin : H_T6 r' = 1 + r' / 200 := by
            unfold H_T6; simp only [show r' ≠ 0 by omega, hr'_lt, ↓reduceIte]; exact nat_max_min_eq_right_s24 _ _ (by omega) hlin
          rw [hT6_lin]; exact Nat.le_trans (hT6_le_lin (q * r') hqr0) (lin_200_scale_s24 q r' hq)
        · have h34' : 34000 ≤ H_T6_T2_mono r' := Nat.le_trans h34 (H_T6_T2_mono_mono_s24 hr'ge); have hT2_mono : H_T6 r' = H_T6_T2_mono r' := (by unfold H_T6; simp only [show r' ≠ 0 by omega, hr'_lt, ↓reduceIte]; exact nat_max_min_eq_left_s24 _ _ (by omega) (by omega)); rw [hT2_mono]; have h100 := T6_T2_margin_100_s24 hr'ge; have hsc := sqrt_scale_margin_s24 q r' (M_T6_T2 r' + 14) hq2 (by omega) (by omega)
          have hraw_eq : natSqrt (2 * r') - (M_T6_T2 r' + 14) = H_T6_T2_raw r' := (by unfold H_T6_T2_raw; simp only [show r' ≠ 0 by omega, ↓reduceIte]); rw [hraw_eq] at hsc; exact Nat.le_trans (hT6_le_sqrt (q * r') (by omega)) (Nat.le_trans hsc (Nat.mul_le_mul_left q (H_T6_T2_ge_raw_s24 hr'ge)))
private theorem t6_L_and_comp_setup (hp p r' x0 : Nat) (hp2 : 2 ≤ hp) (hr' : 1 ≤ r') (hr'p : r' < p) (hcyc : iterT p x0 = x0) (hodd : oddCount p x0 = r') (hnb : InHammingBall hp p r' (parityWord p x0)) (hp_lin : hp ≤ 1 + r' / 200) : let L := (p - 2) / (hp + 1)
    1 ≤ L ∧ L ≤ p ∧ cycComplexity (parityWord p x0) L < p ∧
    3 ^ deficitMinus (parityWord p x0) ≤ 3 ^ (1 + hp / 2) := by
  intro L; have h3lt2 : 3 ^ r' < 2 ^ p := hodd ▸ cycle_growth_bound hcyc (hodd ▸ hr')
  have h3r_lt_2p : 3 * r' < 2 * p := by
    have h89 : 2 ^ (3 * r') < 2 ^ (2 * p) := by
      calc 2 ^ (3 * r') = 8 ^ r' := by rw [Nat.pow_mul]
        _ < 9 ^ r' := pow_lt_pow_left_s24 (by decide) hr'
        _ = (3 ^ r') ^ 2 := by rw [show (9 : Nat) = 3 ^ 2 by decide, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
        _ < (2 ^ p) ^ 2 := pow_lt_pow_left_s24 h3lt2 (by decide)
        _ = 2 ^ (2 * p) := by rw [← Nat.pow_mul, Nat.mul_comm]
    apply Classical.byContradiction; intro hge
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 * p ≤ 3 * r'); omega
  have hr200 : 200 ≤ r' := (by have := Nat.div_mul_le_self r' 200; rw [Nat.mul_comm] at this; omega); have hL1 : 1 ≤ L := (Nat.le_div_iff_mul_le (by omega : 0 < hp + 1)).mpr (by omega); have hLp : L ≤ p := (by have := Nat.div_le_self (p - 2) (hp + 1); dsimp [L]; omega)
  have hcomp_lt : cycComplexity (parityWord p x0) L < p := (by have hc := cycComplexity_inHammingBall_le hp p r' L (parityWord p x0) hL1 hLp hr' hr'p hnb; have hd := Nat.div_mul_le_self (p - 2) (hp + 1); rw [Nat.mul_comm] at hd; dsimp [L] at hc ⊢; omega); exact ⟨hL1, hLp, hcomp_lt, Nat.pow_le_pow_right (by decide) (deficitMinus_inHammingBall_le hp p r' _ hnb)⟩
private theorem t6_cde_trigger_core (hp p r' x0 M : Nat) (_hp2 : 2 ≤ hp) (hr' : 1 ≤ r') (hcyc : iterT p x0 = x0) (hodd : oddCount p x0 = r') (hsq_M : (hp + M + 2) ^ 2 ≤ 2 * r') (hM_pos : 1 ≤ M) (hL_bound : 2 ^ ((p - 2) / (hp + 1) + 1) < 3 ^ (M + 1 + hp / 2)) : False := by
  have h3lt2 : 3 ^ r' < 2 ^ p := hodd ▸ cycle_growth_bound hcyc (hodd ▸ hr'); let L := (p - 2) / (hp + 1); have hp_le_mul : p ≤ (hp + 1) * (L + 1) + 1 := (by have := nat_div_lt_mul_succ_s24 (p - 2) (hp + 1) (Nat.succ_pos hp); dsimp [L] at this ⊢; omega)
  have hexp_le : 1 + (hp + 1) * (M + 1 + hp / 2) ≤ r' := by
    have hmul : 2 * ((hp + 1) * (M + 1 + hp / 2)) ≤ (hp + 1) * (2 * M + 2 + hp) := (by rw [show 2 * ((hp + 1) * (M + 1 + hp / 2)) = (hp + 1) * (2 * (M + 1 + hp / 2)) by ac_rfl]; exact Nat.mul_le_mul_left (hp + 1) (by omega))
    have hexp1 : (hp + 1) * (2 * M + 2 + hp) = hp ^ 2 + (2 * M + 3) * hp + 2 * M + 2 := by
      calc (hp + 1) * (2 * M + 2 + hp)
          = (hp * (2 * M) + hp * 2 + hp ^ 2) + (2 * M + 2 + hp) := by rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.pow_two, Nat.one_mul]
        _ = hp ^ 2 + (2 * M * hp + 3 * hp) + 2 * M + 2 := by rw [Nat.mul_comm hp (2 * M), Nat.mul_comm hp 2]; omega
        _ = hp ^ 2 + (2 * M + 3) * hp + 2 * M + 2 := by rw [Nat.add_mul]
    have hexp2 : (hp + M + 2) ^ 2 = hp ^ 2 + (2 * M + 4) * hp + (M + 2) ^ 2 := by
      rw [show hp + M + 2 = hp + (M + 2) by omega, sq_add_s24 hp (M + 2)]
      rw [show 2 * (hp * (M + 2)) = (2 * M + 4) * hp by
        rw [Nat.mul_add, Nat.mul_comm hp M, Nat.mul_comm hp 2, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, show 2 * 2 = 4 by decide, Nat.add_mul]]
    have hM2 : 2 * M + 4 ≤ (M + 2) ^ 2 := by
      rw [sq_add_s24 M 2]; have : 1 ≤ M ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hM_pos hM_pos
      omega
    have := Nat.mul_le_mul_right hp (by omega : 2 * M + 3 ≤ 2 * M + 4); omega
  have hpow_bad : 2 ^ p < 3 ^ r' := by
    calc 2 ^ p ≤ 2 ^ (1 + (hp + 1) * (L + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 2 * (2 ^ (L + 1)) ^ (hp + 1) := by rw [Nat.pow_add, Nat.pow_one, Nat.mul_comm (hp + 1), Nat.pow_mul]
      _ < 2 * (3 ^ (M + 1 + hp / 2)) ^ (hp + 1) := Nat.mul_lt_mul_of_pos_left (pow_lt_pow_left_s24 hL_bound (Nat.succ_pos hp)) (by decide)
      _ = 2 * 3 ^ ((hp + 1) * (M + 1 + hp / 2)) := by rw [← Nat.pow_mul, Nat.mul_comm (M + 1 + hp / 2)]
      _ < 3 * 3 ^ ((hp + 1) * (M + 1 + hp / 2)) := by have := Nat.pow_pos (by decide : 0 < 3) (n := (hp + 1) * (M + 1 + hp / 2)); omega
      _ = 3 ^ (1 + (hp + 1) * (M + 1 + hp / 2)) := by rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm _ 3]
      _ ≤ 3 ^ r' := Nat.pow_le_pow_right (by decide) hexp_le
  omega
private theorem t6_primitive_le1_contra (hp p r' x0 : Nat) (hp1 : hp ≤ 1) (hr' : 1 ≤ r') (hr'p : r' < p) (hcyc : iterT p x0 = x0) (hodd : oddCount p x0 = r') (hmin : ∀ j < p, 2 ≤ iterT j x0) (hnb : InHammingBall hp p r' (parityWord p x0)) : False := by
  obtain ⟨_, _, s, hs, hdist⟩ := hnb; have heven := hammingDist_even_of_same_ones (parityWord p x0) (rotL s (dStar p r')) (by rw [parityWord_length, rotL_length, dStar_length]) (by rw [ones_parityWord, hodd, ones_rotL, dStar_ones p r' (by omega) (by omega)]); have h0 : hammingDist (parityWord p x0) (rotL s (dStar p r')) = 0 := (by omega)
  have heq : parityWord p x0 = rotL s (dStar p r') := by
    have aux : ∀ u v : List Bool, u.length = v.length → hammingDist u v = 0 → u = v := by
      intro u v hl hd; induction u generalizing v with
      | nil => exact (List.length_eq_zero.mp hl.symm).symm
      | cons x xs ih =>
        cases v with | nil => simp at hl | cons y ys =>
          simp only [hammingDist] at hd; have hxy : x = y := (by cases x <;> cases y <;> simp_all); subst hxy; congr 1; exact ih ys (by simp at hl; exact hl) (by omega)
    exact aux _ _ (by rw [parityWord_length, rotL_length, dStar_length]) h0
  exact knight_no_nontrivial_high_cycle_unconditional p r' x0 hr' hr'p hcyc hodd hmin ⟨s, hs, heq⟩
private theorem t6_primitive_t1 (hp p r' x0 : Nat) (hr' : 1 ≤ r') (hr'p : r' < p) (_hlt2r : p < 2 * r') (hcyc : iterT p x0 = x0) (hodd : oddCount p x0 = r') (hmin : ∀ j < p, 2 ≤ iterT j x0) (hprim : ∀ i j, i < j → j < p → iterT i x0 ≠ iterT j x0) (hnb : InHammingBall hp p r' (parityWord p x0)) (hr'_lt : r' < 623217985) (hh : hp ≤ H_T6_T1 r') : False := by
  by_cases hp1 : hp ≤ 1
  · exact t6_primitive_le1_contra hp p r' x0 hp1 hr' hr'p hcyc hodd hmin hnb
  · have hp2 : 2 ≤ hp := by omega
    have hr200 : 200 ≤ r' := by
      apply Classical.byContradiction; intro hlt
      have : H_T6_T1 r' = 1 := (by rw [H_T6_T1_eq_linear_below hr' (by omega)]; omega); omega
    have hp_lin : hp ≤ 1 + r' / 200 := Nat.le_trans hh (H_T6_T1_le_lin_s24 r' (by omega)); obtain ⟨hL1, hLp, hcomp_lt, h3def⟩ := t6_L_and_comp_setup hp p r' x0 hp2 hr' hr'p hcyc hodd hnb hp_lin; let L := (p - 2) / (hp + 1); change cycComplexity (parityWord p x0) L < p at hcomp_lt; by_cases hr47 : r' < 47468
    · have hnot_L : ¬ ((F_tier1_pw r' + 1) * r' * 3 ^ (deficitMinus (parityWord p x0)) < 2 ^ (L + 1)) := by
        intro hgt; have := theorem_CDE_unconditional_below_pw p r' x0 L (by omega) hr' hr'p hcyc hodd hprim hr'_lt hgt; omega
      have h2L : 2 ^ (L + 1) ≤ (F_tier1_pw r' + 1) * r' * 3 ^ (1 + hp / 2) := (by have := Nat.mul_le_mul_left ((F_tier1_pw r' + 1) * r') h3def; omega)
      have hsq_M : (hp + M_T6_T1 r' + 2) ^ 2 ≤ 2 * r' := by
        have hlin := H_T6_T1_eq_linear_below hr' hr47; rw [hlin] at hh
        have hM_le : hp + M_T6_T1 r' + 2 ≤ natSqrt (2 * r') := by
          let x := r' / 200; have hr_ge : 200 * x ≤ r' := (by dsimp [x]; rw [Nat.mul_comm]; exact Nat.div_mul_le_self r' 200); by_cases hr16 : r' < 1636
          · have hsq : (17 + x) ^ 2 ≤ 2 * r' := by
              have hmul : x ^ 2 ≤ 8 * x := (by rw [Nat.pow_two]; exact Nat.mul_le_mul_right x (by dsimp [x]; omega)); have hexp : (17 + x) ^ 2 = x ^ 2 + 34 * x + 289 := (by rw [sq_add_s24 17 x]; omega); by_cases hx1 : x = 1
              · change (17 + x) ^ 2 ≤ 2 * r'; rw [hx1]; omega
              · have hx2 : 2 ≤ x := by dsimp [x] at *; omega
                omega
            have := le_natSqrt_iff_s24.mpr hsq; unfold M_T6_T1; simp only [hr16, ↓reduceIte]; omega
          · have hsq : (23 + x) ^ 2 ≤ 2 * r' := by
              have hmul : x ^ 2 ≤ 237 * x := (by rw [Nat.pow_two]; exact Nat.mul_le_mul_right x (by dsimp [x]; omega)); have hexp : (23 + x) ^ 2 = x ^ 2 + 46 * x + 529 := (by rw [sq_add_s24 23 x]; omega); omega
            have := le_natSqrt_iff_s24.mpr hsq; unfold M_T6_T1; simp only [hr16, hr47, ↓reduceIte]; omega
        exact Nat.le_trans (sq_le_sq_s24 hM_le) (natSqrt_spec (2 * r')).1
      have hFr_lt : (F_tier1_pw r' + 1) * r' < 3 ^ M_T6_T1 r' := by
        unfold F_tier1_pw M_T6_T1; by_cases h2 : r' < 2
        · omega
        · by_cases h94 : r' < 94
          · omega
          · by_cases h971 : r' < 971
            · simp only [h2, h94, h971, show r' < 1636 by omega, ↓reduceIte]; omega
            · by_cases h1636 : r' < 1636 <;> simp only [h2, h94, h971, h1636, hr47, ↓reduceIte] <;> omega
      have hL_lt : 2 ^ (L + 1) < 3 ^ (M_T6_T1 r' + 1 + hp / 2) := by
        calc 2 ^ (L + 1) ≤ (F_tier1_pw r' + 1) * r' * 3 ^ (1 + hp / 2) := h2L
          _ < 3 ^ M_T6_T1 r' * 3 ^ (1 + hp / 2) := Nat.mul_lt_mul_of_pos_right hFr_lt (Nat.pow_pos (by decide))
          _ = 3 ^ (M_T6_T1 r' + 1 + hp / 2) := by rw [← Nat.pow_add, Nat.add_assoc]
      have hM1 : 1 ≤ M_T6_T1 r' := (by unfold M_T6_T1; split <;> (try split) <;> omega); exact t6_cde_trigger_core hp p r' x0 (M_T6_T1 r') hp2 hr' hcyc hodd hsq_M hM1 hL_lt
    · have hr'ge : 47468 ≤ r' := by omega
      have hnot_L : ¬ (4723957906 * r' * 3 ^ (deficitMinus (parityWord p x0)) < 2 ^ L) := (by intro hgt; have := theorem_CDE_unconditional_below p r' x0 L (by omega) hr' hr'p hcyc hodd hprim (Or.inr hr'_lt) hgt; omega)
      have h2L : 2 ^ (L + 1) ≤ 9447915812 * r' * 3 ^ (1 + hp / 2) := by
        have h1 : 2 ^ L ≤ 4723957906 * r' * 3 ^ (1 + hp / 2) := (by have := Nat.mul_le_mul_left (4723957906 * r') h3def; omega); rw [Nat.pow_succ, Nat.mul_comm _ 2]; have := Nat.mul_le_mul_left 2 h1
        rw [show 2 * (4723957906 * r' * 3 ^ (1 + hp / 2)) = 9447915812 * r' * 3 ^ (1 + hp / 2) by
          rw [← Nat.mul_assoc, ← Nat.mul_assoc, show 2 * 4723957906 = 9447915812 by decide]] at this
        exact this
      have hsq_M : (hp + M_T6_T1 r' + 2) ^ 2 ≤ 2 * r' := by
        have h261 := H_T6_T1_mono_47468_ge_261 r' hr'ge; have hT1_mono : hp ≤ H_T6_T1_mono r' := (by unfold H_T6_T1 at hh; simp only [show r' ≠ 0 by omega, show ¬ (r' < 1636) by omega, hr47, ↓reduceIte] at hh; exact Nat.le_trans hh (Nat.max_le.mpr ⟨by omega, Nat.min_le_left _ _⟩))
        have := Nat.le_trans hT1_mono (H_T6_T1_mono_le_sub2 hr'ge); exact Nat.le_trans (sq_le_sq_s24 (by omega : hp + M_T6_T1 r' + 2 ≤ natSqrt (2 * r'))) (natSqrt_spec (2 * r')).1
      have hFr_lt : 9447915812 * r' < 3 ^ M_T6_T1 r' := by
        let q := (bitLen r' + 18) / 19; have h19q : bitLen r' ≤ 19 * q := (by have := Nat.div_add_mod (bitLen r' + 18) 19; have := Nat.mod_lt (bitLen r' + 18) (by decide : 0 < 19); dsimp [q]; omega); have hq1 : 1 ≤ q := (by have := bitLen_ge_of_pow2_le_s24 hr' (by omega : 2 ^ 0 ≤ r'); dsimp [q]; omega)
        have hr_3 : r' < 3 ^ (12 * q) := by
          calc r' < 2 ^ bitLen r' := ((bitLen_spec r').2 hr').2
            _ ≤ 2 ^ (19 * q) := Nat.pow_le_pow_right (by decide) h19q
            _ = (2 ^ 19) ^ q := by rw [Nat.pow_mul]
            _ < (3 ^ 12) ^ q := pow_lt_pow_left_s24 pow2_19_lt_pow3_12_s24 hq1
            _ = 3 ^ (12 * q) := by rw [← Nat.pow_mul]
        have hM_eq : M_T6_T1 r' = 21 + 12 * q := (by unfold M_T6_T1; simp only [show ¬ (r' < 1636) by omega, hr47, ↓reduceIte]); rw [hM_eq, Nat.pow_add]; exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hr_3 (by decide)) (Nat.mul_le_mul_right _ (by decide : 9447915812 ≤ 3 ^ 21))
      have hL_lt : 2 ^ (L + 1) < 3 ^ (M_T6_T1 r' + 1 + hp / 2) := by
        calc 2 ^ (L + 1) ≤ 9447915812 * r' * 3 ^ (1 + hp / 2) := h2L
          _ < 3 ^ M_T6_T1 r' * 3 ^ (1 + hp / 2) := Nat.mul_lt_mul_of_pos_right hFr_lt (Nat.pow_pos (by decide))
          _ = 3 ^ (M_T6_T1 r' + 1 + hp / 2) := by rw [← Nat.pow_add, Nat.add_assoc]
      have hM1 : 1 ≤ M_T6_T1 r' := (by unfold M_T6_T1; simp only [show ¬ (r' < 1636) by omega, hr47, ↓reduceIte]; omega); exact t6_cde_trigger_core hp p r' x0 (M_T6_T1 r') hp2 hr' hcyc hodd hsq_M hM1 hL_lt
private theorem t6_primitive_t2 (hlog : Log23IrrationalityMeasure 14 458) (hp p r' x0 : Nat) (hr' : 1 ≤ r') (hr'p : r' < p) (_hlt2r : p < 2 * r') (hcyc : iterT p x0 = x0) (hodd : oddCount p x0 = r') (hmin : ∀ j < p, 2 ≤ iterT j x0) (hprim : ∀ i j, i < j → j < p → iterT i x0 ≠ iterT j x0) (hnb : InHammingBall hp p r' (parityWord p x0)) (hr'_ge : 623217985 ≤ r') (hh : hp ≤ H_T6 r') : False := by
  by_cases hp1 : hp ≤ 1
  · exact t6_primitive_le1_contra hp p r' x0 hp1 hr' hr'p hcyc hodd hmin hnb
  · have hp2 : 2 ≤ hp := by omega
    have h34 : 34000 ≤ H_T6_T2_mono r' := Nat.le_trans H_T6_T2_mono_623217985_bounds.1 (H_T6_T2_mono_mono_s24 hr'_ge); have hnot : ¬ (r' < 623217985) := (by omega)
    have hp_lin : hp ≤ 1 + r' / 200 := (by unfold H_T6 at hh; simp only [show r' ≠ 0 by omega, hnot, ↓reduceIte] at hh; exact Nat.le_trans hh (Nat.max_le.mpr ⟨by omega, Nat.min_le_right _ _⟩)); have hhp_mono : hp ≤ H_T6_T2_mono r' := (by unfold H_T6 at hh; simp only [show r' ≠ 0 by omega, hnot, ↓reduceIte] at hh; exact Nat.le_trans hh (Nat.max_le.mpr ⟨by omega, Nat.min_le_left _ _⟩))
    obtain ⟨hL1, hLp, hcomp_lt, h3def⟩ := t6_L_and_comp_setup hp p r' x0 hp2 hr' hr'p hcyc hodd hnb hp_lin; let L := (p - 2) / (hp + 1); change cycComplexity (parityWord p x0) L < p at hcomp_lt; have hnot_L : ¬ (458 * r' * p ^ 14 * 3 ^ (deficitMinus (parityWord p x0)) < 2 ^ L) := (by intro hgt; have := theorem_CDE_exclusion hlog p r' x0 L (by omega) hr' hr'p hcyc hodd hprim hgt; omega)
    have h2L : 2 ^ (L + 1) ≤ 916 * r' * p ^ 14 * 3 ^ (1 + hp / 2) := by
      have h1 : 2 ^ L ≤ 458 * r' * p ^ 14 * 3 ^ (1 + hp / 2) := (by have := Nat.mul_le_mul_left (458 * r' * p ^ 14) h3def; omega); rw [Nat.pow_succ, Nat.mul_comm _ 2]; have := Nat.mul_le_mul_left 2 h1
      rw [show 2 * (458 * r' * p ^ 14 * 3 ^ (1 + hp / 2)) = 916 * r' * p ^ 14 * 3 ^ (1 + hp / 2) by
        rw [← show 2 * 458 = 916 by decide]; ac_rfl] at this
      exact this
    have hsq_M : (hp + M_T6_T2 r' + 2) ^ 2 ≤ 2 * r' := (by have := Nat.le_trans hhp_mono (H_T6_T2_mono_le_sub2 hr'_ge); exact Nat.le_trans (sq_le_sq_s24 (by omega : hp + M_T6_T2 r' + 2 ≤ natSqrt (2 * r'))) (natSqrt_spec (2 * r')).1)
    have hFr_lt : 916 * r' * p ^ 14 < 3 ^ M_T6_T2 r' := by
      let m := bitLen r'; let q := (15 * m + 18) / 19; have hr_lt : r' < 2 ^ m := ((bitLen_spec r').2 hr').2; have hp_lt : p < 2 ^ (m + 1) := (by rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2]; omega); have hp14 : p ^ 14 ≤ 2 ^ (14 * m + 14) := (by have := Nat.pow_le_pow_left (Nat.le_of_lt hp_lt) 14; rwa [← Nat.pow_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm m 14] at this)
      have h2_le : 916 * r' * p ^ 14 ≤ 2 ^ (24 + 15 * m) := by
        calc 916 * r' * p ^ 14 ≤ 2 ^ 10 * 2 ^ m * 2 ^ (14 * m + 14) :=
            Nat.mul_le_mul (Nat.mul_le_mul (by decide : 916 ≤ 2 ^ 10) (Nat.le_of_lt hr_lt)) hp14
          _ = 2 ^ (24 + 15 * m) := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      have h19q : 15 * m ≤ 19 * q := (by have := Nat.div_add_mod (15 * m + 18) 19; have := Nat.mod_lt (15 * m + 18) (by decide : 0 < 19); dsimp [q]; omega); have hq1 : 1 ≤ q := (by have := bitLen_ge_of_pow2_le_s24 hr' (by omega : 2 ^ 0 ≤ r'); dsimp [q, m]; omega)
      have h2_3q : 2 ^ (15 * m) < 3 ^ (12 * q) := by
        calc 2 ^ (15 * m) ≤ 2 ^ (19 * q) := Nat.pow_le_pow_right (by decide) h19q
          _ = (2 ^ 19) ^ q := by rw [Nat.pow_mul]
          _ < (3 ^ 12) ^ q := pow_lt_pow_left_s24 pow2_19_lt_pow3_12_s24 hq1
          _ = 3 ^ (12 * q) := by rw [← Nat.pow_mul]
      have hM_eq : M_T6_T2 r' = 16 + 12 * q := (by unfold M_T6_T2; rfl); rw [hM_eq, Nat.pow_add]; have hstep := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h2_3q (by decide : 0 < 2 ^ 24)) (Nat.mul_le_mul_right _ (by decide : 2 ^ 24 ≤ 3 ^ 16)); rw [← Nat.pow_add] at hstep; omega
    have hL_lt : 2 ^ (L + 1) < 3 ^ (M_T6_T2 r' + 1 + hp / 2) := by
      calc 2 ^ (L + 1) ≤ 916 * r' * p ^ 14 * 3 ^ (1 + hp / 2) := h2L
        _ < 3 ^ M_T6_T2 r' * 3 ^ (1 + hp / 2) := Nat.mul_lt_mul_of_pos_right hFr_lt (Nat.pow_pos (by decide))
        _ = 3 ^ (M_T6_T2 r' + 1 + hp / 2) := by rw [← Nat.pow_add, Nat.add_assoc]
    exact t6_cde_trigger_core hp p r' x0 (M_T6_T2 r') hp2 hr' hcyc hodd hsq_M (by unfold M_T6_T2; omega) hL_lt

/-- **Theorem T6 Tier 1 (`theorem_T6_hamming_unconditional_below`, Tier 1, `(b)`, `缩小 R`)**:
    Unconditionally (zero `Log23IrrationalityMeasure`, zero Barina), whenever `2 * r ≤ N ∨ r < 623,217,985`,
    no nontrivial integer `T`-cycle (`1 ≤ r < N`, `∀ j < N, 2 ≤ iterT j x0`) lies in
    `InHammingBall (H_T6_T1 r) N r (parityWord N x0)`. -/
theorem theorem_T6_hamming_unconditional_below (h N r x0 : Nat) (hh : h ≤ H_T6_T1 r) (hr : 1 ≤ r) (hrN : r < N) (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r) (hmin : ∀ j < N, 2 ≤ iterT j x0) (hnb : InHammingBall h N r (parityWord N x0)) (hbelow : 2 * r ≤ N ∨ r < 623217985) : False := by
  rcases hbelow with h2r | hr_lt
  · exact cycle_ge_2r_exclusion N r x0 hr hrN h2r hcyc hodd hmin
  · obtain ⟨p, r', q, hr', hr'p, hq, hNq, hr_eq, hcp, hoddp, hprim, hpw_eq⟩ :=
      cycle_minimal_period_reduction_s21 N r x0 hr hrN hcyc hodd
    have hmin_p : ∀ j < p, 2 ≤ iterT j x0 := fun j hj =>
      hmin j (by rw [hNq]; exact Nat.lt_of_lt_of_le hj (Nat.le_mul_of_pos_left p hq))
    have hnb_rep : InHammingBall h (q * p) (q * r') (repeatWord q (parityWord p x0)) := (by rw [← hNq, ← hr_eq, ← hpw_eq]; exact hnb)
    obtain ⟨hp, hqhp, hnb_p⟩ := hammingBall_minimal_period_reduction_scaled h q p r' (parityWord p x0)
      hq (by omega) hr' hr'p (parityWord_length p x0) (ones_parityWord p x0 ▸ hoddp) hnb_rep
    have hr'_lt : r' < 623217985 := (by have := Nat.le_mul_of_pos_left r' hq; omega); have hhp_le : hp ≤ H_T6_T1 r' := (by have hsc := H_T6_T1_nonprimitive_scaling q r' hq hr' (by rw [← hr_eq]; exact hr_lt); have hmul : q * hp ≤ q * H_T6_T1 r' := Nat.le_trans hqhp (Nat.le_trans hh (by rw [hr_eq]; exact hsc)); exact Nat.le_of_mul_le_mul_left hmul hq); by_cases h2r' : 2 * r' ≤ p
    · exact cycle_ge_2r_exclusion p r' x0 hr' hr'p h2r' hcp hoddp hmin_p
    · exact t6_primitive_t1 hp p r' x0 hr' hr'p (by omega) hcp hoddp hmin_p hprim hnb_p hr'_lt hhp_le

/-- **Theorem T6 Tier 2 (`theorem_T6_hamming_ball_exclusion`, Tier 2 under `Log23IrrationalityMeasure 14 458`, `(b)`, `缩小 R`)**:
    Globally across all `1 ≤ r < N` (including `gcd(N, r) > 1`, zero `BarinaVerifiedUpTo`),
    no nontrivial integer `T`-cycle lies in `InHammingBall (H_T6 r) N r (parityWord N x0)`. -/
theorem theorem_T6_hamming_ball_exclusion (hlog : Log23IrrationalityMeasure 14 458) (h N r x0 : Nat) (hh : h ≤ H_T6 r) (hr : 1 ≤ r) (hrN : r < N) (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r) (hmin : ∀ j < N, 2 ≤ iterT j x0) (hnb : InHammingBall h N r (parityWord N x0)) : False := by
  obtain ⟨p, r', q, hr', hr'p, hq, hNq, hr_eq, hcp, hoddp, hprim, hpw_eq⟩ := cycle_minimal_period_reduction_s21 N r x0 hr hrN hcyc hodd
  have hmin_p : ∀ j < p, 2 ≤ iterT j x0 := fun j hj =>
    hmin j (by rw [hNq]; exact Nat.lt_of_lt_of_le hj (Nat.le_mul_of_pos_left p hq))
  have hnb_rep : InHammingBall h (q * p) (q * r') (repeatWord q (parityWord p x0)) := (by rw [← hNq, ← hr_eq, ← hpw_eq]; exact hnb)
  obtain ⟨hp, hqhp, hnb_p⟩ := hammingBall_minimal_period_reduction_scaled h q p r' (parityWord p x0)
    hq (by omega) hr' hr'p (parityWord_length p x0) (ones_parityWord p x0 ▸ hoddp) hnb_rep
  have hhp_le : hp ≤ H_T6 r' := (by have hsc := H_T6_nonprimitive_scaling q r' hq hr'; have hmul : q * hp ≤ q * H_T6 r' := Nat.le_trans hqhp (Nat.le_trans hh (by rw [hr_eq]; exact hsc)); exact Nat.le_of_mul_le_mul_left hmul hq); by_cases h2r' : 2 * r' ≤ p
  · exact cycle_ge_2r_exclusion p r' x0 hr' hr'p h2r' hcp hoddp hmin_p
  · by_cases hr'_lt : r' < 623217985
    · have hhp_t1 : hp ≤ H_T6_T1 r' := by
        have hT1_ge1 := H_T6_T1_ge_one_s24 r' (by omega); unfold H_T6 at hhp_le; simp only [show r' ≠ 0 by omega, hr'_lt, ↓reduceIte] at hhp_le; exact Nat.le_trans hhp_le (Nat.max_le.mpr ⟨hT1_ge1, Nat.min_le_left _ _⟩)
      exact t6_primitive_t1 hp p r' x0 hr' hr'p (by omega) hcp hoddp hmin_p hprim hnb_p hr'_lt hhp_t1
    · exact t6_primitive_t2 hlog hp p r' x0 hr' hr'p (by omega) hcp hoddp hmin_p hprim hnb_p (by omega) hhp_le

/-! ## Section 3: Part III — `No-Go #38`: Metric-Ball Exponent Sharpness -/
def u0_s24 : List Bool := [true, true, false, true, false]
private def m3_s24 : List Bool := [true, true, true, false, false]
private def z5_s24 : List Bool := [false, false, false, false, false]
private def o5_s24 : List Bool := [true, true, true, true, true]
private def L_s1_s24 : List Bool := [true, false, false, true, false]
private def L_01_s24 : List Bool := [true, true, false, false, false]
private def L_11_s24 : List Bool := [true, false, true, false, false]
private def R_s1_s24 : List Bool := [false, true, true, false, true]
private def R_01_s24 : List Bool := [false, false, true, true, true]
private def R_11_s24 : List Bool := [false, true, false, true, true]
private def L_sync_s24 : List Bool := L_s1_s24 ++ z5_s24
private def L_bit0_s24 : List Bool := L_01_s24 ++ z5_s24
private def L_bit1_s24 : List Bool := L_11_s24 ++ z5_s24
private def R_sync_s24 : List Bool := R_s1_s24 ++ o5_s24
private def R_bit0_s24 : List Bool := R_01_s24 ++ o5_s24
private def R_bit1_s24 : List Bool := R_11_s24 ++ o5_s24
private def encodeBits_s24 (bit0 bit1 : List Bool) (w j : Nat) : List Bool := (List.range w).flatMap (fun b => if (j / 2 ^ b) % 2 = 1 then bit1 else bit0)
private def L_group_s24 (w j : Nat) : List Bool := L_sync_s24 ++ encodeBits_s24 L_bit0_s24 L_bit1_s24 w j
private def R_group_s24 (w j : Nat) : List Bool := R_sync_s24 ++ encodeBits_s24 R_bit0_s24 R_bit1_s24 w j
private def reg1_L_s24 (g_cnt w : Nat) : List Bool := (List.range (2 * g_cnt)).flatMap (L_group_s24 w)
private def reg1_R_s24 (g_cnt w : Nat) : List Bool := (List.range (4 * g_cnt)).flatMap (R_group_s24 w)
private def reg2_pair_s24 (scale M i : Nat) : List Bool := m3_s24 ++ repeatWord (scale * (1 + i / M)) u0_s24 ++ m3_s24 ++ repeatWord (scale * (1 + 2 * M + i % M)) u0_s24
private def reg2_s24 (scale M : Nat) : List Bool := (List.range (M ^ 2)).flatMap (reg2_pair_s24 scale M)
def W_ext (scale M g_cnt w : Nat) : List Bool := reg1_L_s24 g_cnt w ++ reg1_R_s24 g_cnt w ++ reg2_s24 scale M
def W_ext_swap (M : Nat) : List Bool :=
  let w := Nat.max 2 (ceilLog2 (24 * M))
  W_ext 1 M ((4 * M) / (w + 1) + 1) w
def W_ext_ham (M : Nat) : List Bool :=
  let w := Nat.max 2 (ceilLog2 (16 * M ^ 2))
  W_ext M M ((4 * M ^ 2) / (w + 1) + 1) w
private theorem u0_eq_dStar53_s24 : u0_s24 = dStar 5 3 := by decide
private theorem lt_pow_bitLen_s24 (n : Nat) : n < 2 ^ bitLen_s21f n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [bitLen_s21f]; decide
    | succ m => have hdiv_lt : (m + 1) / 2 < m + 1 := (by omega); have ih1 := ih ((m + 1) / 2) hdiv_lt; have hstep : bitLen_s21f (m + 1) = bitLen_s21f ((m + 1) / 2) + 1 := (by rw [bitLen_s21f]); rw [hstep, Nat.pow_succ, Nat.mul_comm _ 2]; omega
private theorem le_pow_ceilLog2_s24 (N : Nat) (hN : 1 ≤ N) : N ≤ 2 ^ ceilLog2 N := by unfold ceilLog2; have := lt_pow_bitLen_s24 (N - 1); omega
private theorem bitLen_s21f_le_of_lt_pow2 (n k : Nat) (h : n < 2 ^ k) : bitLen_s21f n ≤ k := by
  induction k generalizing n with
  | zero => have hn0 : n = 0 := (by simp at h; exact h); subst hn0; rw [bitLen_s21f]; exact Nat.zero_le _
  | succ k ih =>
    cases n with
    | zero => rw [bitLen_s21f]; exact Nat.zero_le _
    | succ m => rw [bitLen_s21f]; have hdiv : (m + 1) / 2 < 2 ^ k := (by rw [Nat.pow_succ, Nat.mul_comm] at h; omega); exact Nat.succ_le_succ (ih ((m + 1) / 2) hdiv)
private theorem ceilLog2_le_of_le_pow2 (N k : Nat) (hN : 1 ≤ N) (h : N ≤ 2 ^ k) : ceilLog2 N ≤ k := bitLen_s21f_le_of_lt_pow2 (N - 1) k (by omega)
private theorem flatMap_const_len_s24 {α β : Type} (l : List α) (f : α → List β) (c : Nat) (hc : ∀ x ∈ l, (f x).length = c) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]; rw [hc a (by simp), ih (fun x hx => hc x (by simp [hx])), Nat.add_comm]
private theorem ones_flatMap_const_s24 {α : Type} (l : List α) (f : α → List Bool) (c : Nat) (hc : ∀ x ∈ l, ones (f x) = c) : ones (l.flatMap f) = l.length * c := by
  induction l with
  | nil => simp [ones]
  | cons a t ih => simp only [List.flatMap_cons, ones_append, List.length_cons, Nat.succ_mul]; rw [hc a (by simp), ih (fun x hx => hc x (by simp [hx])), Nat.add_comm]
private theorem encodeBits_len_s24 (bit0 bit1 : List Bool) (h0 : bit0.length = 10) (h1 : bit1.length = 10) (w j : Nat) : (encodeBits_s24 bit0 bit1 w j).length = 10 * w := by unfold encodeBits_s24; rw [flatMap_const_len_s24 _ _ 10 (fun b _ => by split <;> assumption), List.length_range, Nat.mul_comm]
private theorem ones_encodeBits_s24 (bit0 bit1 : List Bool) (c : Nat) (h0 : ones bit0 = c) (h1 : ones bit1 = c) (w j : Nat) : ones (encodeBits_s24 bit0 bit1 w j) = c * w := by unfold encodeBits_s24; rw [ones_flatMap_const_s24 _ _ c (fun b _ => by split <;> assumption), List.length_range, Nat.mul_comm]
private def pairBlocks_s24 (scale M i : Nat) : Nat := 2 + scale * (2 + 2 * M + i / M + i % M)
private def reg2_blocks_s24 (scale M : Nat) : Nat := ((List.range (M ^ 2)).map (pairBlocks_s24 scale M)).sum
private theorem list_sum_append_s24 (l1 l2 : List Nat) : (l1 ++ l2).sum = l1.sum + l2.sum := by
  induction l1 with | nil => simp | cons a t ih => simp [ih, Nat.add_assoc]
private theorem list_sum_map_rev_s24 (n : Nat) (f : Nat → Nat) : ((List.range n).map f).sum = ((List.range n).map (fun i => f (n - 1 - i))).sum := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    conv => lhs; rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    conv => rhs; rw [List.range_succ, List.map_append, list_sum_append_s24]
    simp only [List.map_singleton, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.sub_self, Nat.add_sub_cancel]; have hih := ih (fun i => f (i + 1))
    have hcongr : (List.range n).map (fun i => f (n - i)) =
        (List.range n).map (fun i => f (n - 1 - i + 1)) := by
      apply List.map_congr_left
      intro i hi; have hi' : i < n := List.mem_range.mp hi; congr 1; omega
    rw [hcongr]; have hcongr2 : (List.range n).map (f ∘ Nat.succ) = (List.range n).map (fun i => f (i + 1)) := rfl; rw [hcongr2, hih, Nat.add_comm]
private theorem two_mul_sum_pair_s24 (n : Nat) (f : Nat → Nat) : 2 * ((List.range n).map f).sum = ((List.range n).map (fun i => f i + f (n - 1 - i))).sum := by
  have hadd : ∀ l : List Nat, (l.map (fun i => f i + f (n - 1 - i))).sum =
      (l.map f).sum + (l.map (fun i => f (n - 1 - i))).sum := by
    intro l; induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  rw [hadd, ← list_sum_map_rev_s24]; omega
private theorem reg2_blocks_exact_s24 (scale M : Nat) (hM : 1 ≤ M) : reg2_blocks_s24 scale M = 2 * M ^ 2 + scale * M ^ 2 * (3 * M + 1) := by
  unfold reg2_blocks_s24 pairBlocks_s24
  have hsum : 2 * ((List.range (M ^ 2)).map (fun i => 2 + scale * (2 + 2 * M + i / M + i % M))).sum =
      2 * (2 * M ^ 2 + scale * M ^ 2 * (3 * M + 1)) := by
    rw [two_mul_sum_pair_s24]
    have hconst : ((List.range (M ^ 2)).map (fun i => (2 + scale * (2 + 2 * M + i / M + i % M)) +
        (2 + scale * (2 + 2 * M + (M ^ 2 - 1 - i) / M + (M ^ 2 - 1 - i) % M)))).sum =
        ((List.range (M ^ 2)).map (fun _ => 4 + scale * (6 * M + 2))).sum := by
      congr 1; apply List.map_congr_left; intro i hi
      have hi_lt : i < M * M := (by rw [← Nat.pow_two]; exact List.mem_range.mp hi); have hdiv := Nat.div_add_mod i M; have hmod_lt : i % M < M := Nat.mod_lt i hM
      have hq_lt : i / M < M := by
        apply Classical.byContradiction; intro hge
        have h1 : M * M ≤ M * (i / M) := Nat.mul_le_mul_left M (by omega); omega
      have hMM : M ^ 2 = M * (M - 1) + M := by
        rw [Nat.pow_two]; conv => lhs; arg 2; rw [show M = (M - 1) + 1 by omega]
        rw [Nat.mul_add, Nat.mul_one]
      have hq_sub : M * (i / M) + M * (M - 1 - i / M) = M * (M - 1) := (by rw [← Nat.mul_add, show i / M + (M - 1 - i / M) = M - 1 by omega]); have hcomp : M ^ 2 - 1 - i = M * (M - 1 - i / M) + (M - 1 - i % M) := (by omega)
      have hdm : (M ^ 2 - 1 - i) / M = M - 1 - i / M ∧ (M ^ 2 - 1 - i) % M = M - 1 - i % M := (by rw [hcomp, Nat.mul_add_div hM, Nat.mul_add_mod, Nat.div_eq_of_lt (by omega : M - 1 - i % M < M), Nat.mod_eq_of_lt (by omega : M - 1 - i % M < M), Nat.add_zero]; exact ⟨rfl, rfl⟩); rw [hdm.1, hdm.2]; have h3 : (2 + 2 * M + i / M + i % M) + (2 + 2 * M + (M - 1 - i / M) + (M - 1 - i % M)) = 6 * M + 2 := (by omega)
      have h4 : (2 + scale * (2 + 2 * M + i / M + i % M)) + (2 + scale * (2 + 2 * M + (M - 1 - i / M) + (M - 1 - i % M))) =
          4 + (scale * (2 + 2 * M + i / M + i % M) + scale * (2 + 2 * M + (M - 1 - i / M) + (M - 1 - i % M))) := by
        omega
      rw [h4, ← Nat.mul_add, h3]
    have hmap_c : ∀ l : List Nat, ∀ c : Nat, (l.map (fun _ => c)).sum = l.length * c := by
      intro l c; induction l with | nil => simp | cons a t ih => simp [ih, Nat.succ_mul, Nat.add_comm]
    rw [hconst, hmap_c, List.length_range]
    calc M ^ 2 * (4 + scale * (6 * M + 2))
        = M ^ 2 * 4 + M ^ 2 * (scale * (2 * (3 * M + 1))) := by
          rw [Nat.mul_add, show 6 * M + 2 = 2 * (3 * M + 1) by omega]
      _ = 2 * (2 * M ^ 2) + 2 * (scale * M ^ 2 * (3 * M + 1)) := by rw [show M ^ 2 * 4 = 2 * (2 * M ^ 2) by omega]; congr 1; ac_rfl
      _ = 2 * (2 * M ^ 2 + scale * M ^ 2 * (3 * M + 1)) := by rw [← Nat.mul_add]
  omega
private theorem mul4_assoc_s24 (a b c d : Nat) : (a * b) * (c * d) = (a * c) * (b * d) := by ac_rfl
private theorem reg2_pair_len_ones_s24 (scale M i : Nat) : (reg2_pair_s24 scale M i).length = 5 * pairBlocks_s24 scale M i ∧ ones (reg2_pair_s24 scale M i) = 3 * pairBlocks_s24 scale M i := by
  have hm3l : m3_s24.length = 5 := rfl; have hm3o : ones m3_s24 = 3 := rfl; have hu0l : u0_s24.length = 5 := rfl; have hu0o : ones u0_s24 = 3 := rfl
  have hsum_eq : scale * (1 + i / M) + scale * (1 + 2 * M + i % M) =
      scale * (2 + 2 * M + i / M + i % M) := by rw [← Nat.mul_add]; congr 1; omega
  unfold reg2_pair_s24 pairBlocks_s24; constructor
  · simp only [List.length_append, hm3l, repeatWord_length_s24, hu0l]; rw [Nat.mul_add 5, Nat.mul_comm (scale * (1 + i / M)) 5, Nat.mul_comm (scale * (1 + 2 * M + i % M)) 5]; rw [show 5 + 5 * (scale * (1 + i / M)) + 5 + 5 * (scale * (1 + 2 * M + i % M)) = 5 * 2 + 5 * (scale * (1 + i / M) + scale * (1 + 2 * M + i % M)) by rw [Nat.mul_add 5]; omega]; rw [hsum_eq, ← Nat.mul_add]
  · simp only [ones_append, hm3o, ones_repeatWord_s24, hu0o]; rw [Nat.mul_add 3, Nat.mul_comm (scale * (1 + i / M)) 3, Nat.mul_comm (scale * (1 + 2 * M + i % M)) 3]; rw [show 3 + 3 * (scale * (1 + i / M)) + 3 + 3 * (scale * (1 + 2 * M + i % M)) = 3 * 2 + 3 * (scale * (1 + i / M) + scale * (1 + 2 * M + i % M)) by rw [Nat.mul_add 3]; omega]; rw [hsum_eq, ← Nat.mul_add]
private theorem repeatWord_add_s24 (a b : Nat) (w : List Bool) : repeatWord (a + b) w = repeatWord a w ++ repeatWord b w := by
  induction a with
  | zero => simp [repeatWord]
  | succ a ih => rw [Nat.add_right_comm a 1 b]; simp only [repeatWord, ih, List.append_assoc]
private theorem repeatWord_mul_s24 (a b : Nat) (w : List Bool) : repeatWord (a * b) w = (List.range a).flatMap (fun _ => repeatWord b w) := by
  induction a with | zero => simp [repeatWord] | succ a ih => simp [List.range_succ, List.flatMap_append, repeatWord, repeatWord_add_s24, Nat.succ_mul, ih]
private theorem reg1_L_len_ones_s24 (g_cnt w : Nat) : (reg1_L_s24 g_cnt w).length = 20 * (g_cnt * (w + 1)) ∧ ones (reg1_L_s24 g_cnt w) = 4 * (g_cnt * (w + 1)) := by
  unfold reg1_L_s24 L_group_s24; constructor
  · rw [flatMap_const_len_s24 _ _ (10 * (w + 1)) (fun j _ => by
      rw [List.length_append, show L_sync_s24.length = 10 from rfl, encodeBits_len_s24 L_bit0_s24 L_bit1_s24 rfl rfl]; omega), List.length_range]
    exact mul4_assoc_s24 2 g_cnt 10 (w + 1)
  · rw [ones_flatMap_const_s24 _ _ (2 * (w + 1)) (fun j _ => by
      rw [ones_append, show ones L_sync_s24 = 2 from rfl, ones_encodeBits_s24 L_bit0_s24 L_bit1_s24 2 rfl rfl]; omega), List.length_range]
    exact mul4_assoc_s24 2 g_cnt 2 (w + 1)
private theorem reg1_R_len_ones_s24 (g_cnt w : Nat) : (reg1_R_s24 g_cnt w).length = 40 * (g_cnt * (w + 1)) ∧ ones (reg1_R_s24 g_cnt w) = 32 * (g_cnt * (w + 1)) := by
  unfold reg1_R_s24 R_group_s24; constructor
  · rw [flatMap_const_len_s24 _ _ (10 * (w + 1)) (fun j _ => by
      rw [List.length_append, show R_sync_s24.length = 10 from rfl, encodeBits_len_s24 R_bit0_s24 R_bit1_s24 rfl rfl]; omega), List.length_range]
    exact mul4_assoc_s24 4 g_cnt 10 (w + 1)
  · rw [ones_flatMap_const_s24 _ _ (8 * (w + 1)) (fun j _ => by
      rw [ones_append, show ones R_sync_s24 = 8 from rfl, ones_encodeBits_s24 R_bit0_s24 R_bit1_s24 8 rfl rfl]; omega), List.length_range]
    exact mul4_assoc_s24 4 g_cnt 8 (w + 1)
private theorem reg2_list_len_ones_s24 (scale M : Nat) (l : List Nat) : (l.flatMap (reg2_pair_s24 scale M)).length = 5 * (l.map (pairBlocks_s24 scale M)).sum ∧ ones (l.flatMap (reg2_pair_s24 scale M)) = 3 * (l.map (pairBlocks_s24 scale M)).sum := by
  induction l with
  | nil => simp [ones]
  | cons i t ih => simp only [List.flatMap_cons, List.length_append, ones_append, List.map_cons, List.sum_cons]; have hp := reg2_pair_len_ones_s24 scale M i; rw [hp.1, hp.2, ih.1, ih.2]; constructor <;> omega
private theorem reg2_len_ones_s24 (scale M : Nat) : (reg2_s24 scale M).length = 5 * reg2_blocks_s24 scale M ∧ ones (reg2_s24 scale M) = 3 * reg2_blocks_s24 scale M := reg2_list_len_ones_s24 scale M (List.range (M ^ 2))
private theorem W_ext_len_ones_s24 (scale M g_cnt w : Nat) : let t := 12 * g_cnt * (w + 1) + reg2_blocks_s24 scale M
    (W_ext scale M g_cnt w).length = 5 * t ∧ ones (W_ext scale M g_cnt w) = 3 * t := by
  have hL := reg1_L_len_ones_s24 g_cnt w; have hR := reg1_R_len_ones_s24 g_cnt w; have h2 := reg2_len_ones_s24 scale M; have hK : 12 * g_cnt * (w + 1) = 12 * (g_cnt * (w + 1)) := (by ac_rfl); unfold W_ext; simp only [List.length_append, ones_append, hL.1, hL.2, hR.1, hR.2, h2.1, h2.2, hK]; constructor <;> omega
private theorem deficitMinus_W_ext_ge_s24 (scale M g_cnt w : Nat) (hM : 1 ≤ M) : 8 * (g_cnt * (w + 1)) ≤ deficitMinus (W_ext scale M g_cnt w) := by
  have hlo := W_ext_len_ones_s24 scale M g_cnt w; have hK : 12 * g_cnt * (w + 1) = 12 * (g_cnt * (w + 1)) := Nat.mul_assoc 12 g_cnt (w + 1); have ht : 1 ≤ 12 * g_cnt * (w + 1) + reg2_blocks_s24 scale M := (by rw [reg2_blocks_exact_s24 scale M hM]; have : 1 ≤ M ^ 2 := Nat.pow_pos hM; omega)
  have hspec := deficitMinus_spec (W_ext scale M g_cnt w) (by omega) 0 (by omega) (20 * (g_cnt * (w + 1))) (by rw [hlo.1, hK]; omega); have hL := reg1_L_len_ones_s24 g_cnt w
  have htake : ((rotL 0 (W_ext scale M g_cnt w)).take (20 * (g_cnt * (w + 1)))) = reg1_L_s24 g_cnt w := (by rw [rotL_zero]; unfold W_ext; rw [List.take_append_of_le_length (by rw [List.length_append, hL.1]; omega), List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]); rw [htake, hL.2, hlo.1, hlo.2] at hspec
  have h1 : (5 * (12 * g_cnt * (w + 1) + reg2_blocks_s24 scale M)) * (12 * (g_cnt * (w + 1))) ≤
      (5 * (12 * g_cnt * (w + 1) + reg2_blocks_s24 scale M)) * (4 * (g_cnt * (w + 1)) + deficitMinus (W_ext scale M g_cnt w)) := by
    have h60 : (5 * (12 * g_cnt * (w + 1) + reg2_blocks_s24 scale M)) * (12 * (g_cnt * (w + 1))) =
        20 * (g_cnt * (w + 1)) * (3 * (12 * g_cnt * (w + 1) + reg2_blocks_s24 scale M)) := by
      calc _ = (5 * 12) * ((g_cnt * (w + 1)) * (12 * g_cnt * (w + 1) + reg2_blocks_s24 scale M)) := by ac_rfl
        _ = (20 * 3) * ((g_cnt * (w + 1)) * (12 * g_cnt * (w + 1) + reg2_blocks_s24 scale M)) := rfl
        _ = _ := by ac_rfl
    rw [h60]; exact hspec
  have h2 := Nat.le_of_mul_le_mul_left h1 (by omega); omega
private theorem hammingDist_self_s24 (u : List Bool) : hammingDist u u = 0 := by
  induction u with | nil => simp [hammingDist] | cons a t ih => simp [hammingDist, ih]
private theorem hammingDist_flatMap_le_s24 {α : Type} (l : List α) (f g : α → List Bool) (c : Nat) (hl : ∀ x ∈ l, (f x).length = (g x).length) (hd : ∀ x ∈ l, hammingDist (f x) (g x) ≤ c) : hammingDist (l.flatMap f) (l.flatMap g) ≤ l.length * c := by
  induction l with
  | nil => simp [hammingDist]
  | cons a t ih => simp only [List.flatMap_cons, List.length_cons, Nat.succ_mul]; rw [hammingDist_append_s24 _ _ _ _ (hl a (by simp))]; exact Nat.le_trans (Nat.add_le_add (hd a (by simp)) (ih (fun x hx => hl x (by simp [hx])) (fun x hx => hd x (by simp [hx])))) (by omega)
private theorem W_ext_hammingDist_le_s24 (scale M g_cnt w : Nat) : let t := 12 * g_cnt * (w + 1) + reg2_blocks_s24 scale M
    hammingDist (W_ext scale M g_cnt w) (repeatWord t u0_s24) ≤ 36 * (g_cnt * (w + 1)) + 4 * M ^ 2 := by
  intro t; have hm3d : hammingDist m3_s24 u0_s24 = 2 := (by decide); have h2u0 : repeatWord 2 u0_s24 = u0_s24 ++ u0_s24 := (by simp [repeatWord])
  have hgrp : ∀ sync bit0 bit1 : List Bool, sync.length = 10 → bit0.length = 10 → bit1.length = 10 →
      hammingDist sync (u0_s24 ++ u0_s24) ≤ 6 → hammingDist bit0 (u0_s24 ++ u0_s24) ≤ 6 →
      hammingDist bit1 (u0_s24 ++ u0_s24) ≤ 6 → ∀ j,
      hammingDist (sync ++ encodeBits_s24 bit0 bit1 w j) (repeatWord (2 * (w + 1)) u0_s24) ≤ 6 * (w + 1) := by
    intro sync bit0 bit1 hls hl0 hl1 hds hd0 hd1 j
    have henc : hammingDist (encodeBits_s24 bit0 bit1 w j) (repeatWord (2 * w) u0_s24) ≤ 6 * w := by
      have hrw : repeatWord (2 * w) u0_s24 = (List.range w).flatMap (fun _ => u0_s24 ++ u0_s24) := (by rw [Nat.mul_comm, repeatWord_mul_s24, h2u0]); rw [hrw]; unfold encodeBits_s24; have h1 := hammingDist_flatMap_le_s24 (List.range w) (fun b => if (j / 2 ^ b) % 2 = 1 then bit1 else bit0) (fun _ => u0_s24 ++ u0_s24) 6 (fun b _ => by dsimp only; split <;> simp [hl0, hl1, u0_s24]) (fun b _ => by dsimp only; split <;> assumption)
      rwa [List.length_range, Nat.mul_comm] at h1
    rw [show 2 * (w + 1) = 2 + 2 * w by omega, repeatWord_add_s24, h2u0, hammingDist_append_s24 _ _ _ _ (by simp [hls, u0_s24])]; omega
  have hLpart : hammingDist (reg1_L_s24 g_cnt w) (repeatWord (4 * g_cnt * (w + 1)) u0_s24) ≤ 12 * (g_cnt * (w + 1)) := by
    rw [Nat.mul_assoc 4 g_cnt (w + 1), show (4 : Nat) = 2 * 2 by rfl, ← mul4_assoc_s24 2 g_cnt 2 (w + 1), repeatWord_mul_s24]; unfold reg1_L_s24 L_group_s24
    have h1 := hammingDist_flatMap_le_s24 (List.range (2 * g_cnt)) (fun j => L_sync_s24 ++ encodeBits_s24 L_bit0_s24 L_bit1_s24 w j) (fun _ => repeatWord (2 * (w + 1)) u0_s24) (6 * (w + 1))
      (fun j _ => by rw [List.length_append, encodeBits_len_s24 L_bit0_s24 L_bit1_s24 rfl rfl, repeatWord_length_s24,
        show L_sync_s24.length = 10 from rfl, show u0_s24.length = 5 from rfl]; omega)
      (fun j _ => hgrp L_sync_s24 L_bit0_s24 L_bit1_s24 rfl rfl rfl (by decide) (by decide) (by decide) j)
    rwa [List.length_range, mul4_assoc_s24 2 g_cnt 6 (w + 1)] at h1
  have hRpart : hammingDist (reg1_R_s24 g_cnt w) (repeatWord (8 * g_cnt * (w + 1)) u0_s24) ≤ 24 * (g_cnt * (w + 1)) := by
    rw [Nat.mul_assoc 8 g_cnt (w + 1), show (8 : Nat) = 4 * 2 by rfl, ← mul4_assoc_s24 4 g_cnt 2 (w + 1), repeatWord_mul_s24]; unfold reg1_R_s24 R_group_s24
    have h1 := hammingDist_flatMap_le_s24 (List.range (4 * g_cnt)) (fun j => R_sync_s24 ++ encodeBits_s24 R_bit0_s24 R_bit1_s24 w j) (fun _ => repeatWord (2 * (w + 1)) u0_s24) (6 * (w + 1))
      (fun j _ => by rw [List.length_append, encodeBits_len_s24 R_bit0_s24 R_bit1_s24 rfl rfl, repeatWord_length_s24,
        show R_sync_s24.length = 10 from rfl, show u0_s24.length = 5 from rfl]; omega)
      (fun j _ => hgrp R_sync_s24 R_bit0_s24 R_bit1_s24 rfl rfl rfl (by decide) (by decide) (by decide) j)
    rwa [List.length_range, mul4_assoc_s24 4 g_cnt 6 (w + 1)] at h1
  have hreg2 : hammingDist (reg2_s24 scale M) (repeatWord (reg2_blocks_s24 scale M) u0_s24) ≤ 4 * M ^ 2 := by
    unfold reg2_s24 reg2_blocks_s24
    suffices h : ∀ l : List Nat,
        hammingDist (l.flatMap (reg2_pair_s24 scale M))
          (repeatWord (l.map (pairBlocks_s24 scale M)).sum u0_s24) ≤ 4 * l.length by
      have h1 := h (List.range (M ^ 2)); rwa [List.length_range] at h1
    intro l; induction l with
    | nil => simp [repeatWord, hammingDist]
    | cons i xs ih =>
      simp only [List.flatMap_cons, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ, repeatWord_add_s24]; have hpl : (reg2_pair_s24 scale M i).length = (repeatWord (pairBlocks_s24 scale M i) u0_s24).length := (by rw [(reg2_pair_len_ones_s24 scale M i).1, repeatWord_length_s24, show u0_s24.length = 5 from rfl, Nat.mul_comm]); rw [hammingDist_append_s24 _ _ _ _ hpl]
      have hpair_d : hammingDist (reg2_pair_s24 scale M i) (repeatWord (pairBlocks_s24 scale M i) u0_s24) ≤ 4 := by
        have hm3_seg : ∀ c, hammingDist (m3_s24 ++ repeatWord c u0_s24) (u0_s24 ++ repeatWord c u0_s24) = 2 := fun c => (by rw [hammingDist_append_s24 _ _ _ _ (by decide : m3_s24.length = u0_s24.length), hm3d, hammingDist_self_s24]); unfold reg2_pair_s24 pairBlocks_s24
        rw [show 2 + scale * (2 + 2 * M + i / M + i % M) = (1 + scale * (1 + i / M)) + (1 + scale * (1 + 2 * M + i % M)) by
              rw [show 2 + 2 * M + i / M + i % M = (1 + i / M) + (1 + 2 * M + i % M) by omega, Nat.mul_add]; omega,
            repeatWord_add_s24, show 1 + scale * (1 + i / M) = 1 + (scale * (1 + i / M)) from rfl,
            repeatWord_add_s24 1 _, repeatWord_add_s24 1 _, show repeatWord 1 u0_s24 = u0_s24 from by simp [repeatWord]]
        have hd_full : hammingDist ((m3_s24 ++ repeatWord (scale * (1 + i / M)) u0_s24) ++ (m3_s24 ++ repeatWord (scale * (1 + 2 * M + i % M)) u0_s24))
            ((u0_s24 ++ repeatWord (scale * (1 + i / M)) u0_s24) ++ (u0_s24 ++ repeatWord (scale * (1 + 2 * M + i % M)) u0_s24)) = 4 := by
          rw [hammingDist_append_s24 _ _ _ _ (by simp [m3_s24, u0_s24]), hm3_seg, hm3_seg]
        simpa [List.append_assoc] using Nat.le_of_eq hd_full
      omega
  have h12 : 12 * g_cnt * (w + 1) = 4 * g_cnt * (w + 1) + 8 * g_cnt * (w + 1) := (by rw [Nat.mul_assoc 12, Nat.mul_assoc 4, Nat.mul_assoc 8]; omega); have hK12 : 12 * g_cnt * (w + 1) = 12 * (g_cnt * (w + 1)) := Nat.mul_assoc 12 g_cnt (w + 1); have hK4 : 4 * g_cnt * (w + 1) = 4 * (g_cnt * (w + 1)) := Nat.mul_assoc 4 g_cnt (w + 1)
  have hreg1_len : (reg1_L_s24 g_cnt w ++ reg1_R_s24 g_cnt w).length = (repeatWord (12 * g_cnt * (w + 1)) u0_s24).length := (by have hL := reg1_L_len_ones_s24 g_cnt w; have hR := reg1_R_len_ones_s24 g_cnt w; simp [List.length_append, repeatWord_length_s24, hL.1, hR.1, show u0_s24.length = 5 from rfl, hK12]; omega)
  have hRL_len1 : (reg1_L_s24 g_cnt w).length = (repeatWord (4 * g_cnt * (w + 1)) u0_s24).length := (by rw [(reg1_L_len_ones_s24 g_cnt w).1, repeatWord_length_s24, show u0_s24.length = 5 from rfl, hK4, show (20 : Nat) = 4 * 5 by decide]; ac_rfl); unfold W_ext; dsimp [t]
  rw [repeatWord_add_s24 (12 * g_cnt * (w + 1)) (reg2_blocks_s24 scale M), hammingDist_append_s24 _ _ _ _ hreg1_len, h12, repeatWord_add_s24 (4 * g_cnt * (w + 1)) (8 * g_cnt * (w + 1)), hammingDist_append_s24 _ _ _ _ hRL_len1]; omega
private theorem oneIndices_append_s24 (A B : List Bool) : oneIndices (A ++ B) = oneIndices A ++ (oneIndices B).map (· + A.length) := by
  have h : ∀ off : Nat, oneIndicesAux off (A ++ B) =
      oneIndicesAux off A ++ oneIndicesAux (off + A.length) B := by
    intro off; induction A generalizing off with
    | nil => simp [oneIndicesAux]
    | cons a t ih =>
      simp only [List.cons_append, List.length_cons]; cases a
      · simp only [oneIndicesAux, ih (off + 1), show off + 1 + t.length = off + (t.length + 1) by omega]
      · simp only [oneIndicesAux, List.cons_append, ih (off + 1), show off + 1 + t.length = off + (t.length + 1) by omega]
  have hmap : ∀ off (X : List Bool), oneIndicesAux off X = (oneIndicesAux 0 X).map (· + off) := by
    intro off X
    suffices hs : ∀ k (X : List Bool), oneIndicesAux (k + off) X = (oneIndicesAux k X).map (· + off) by
      simpa using hs 0 X
    intro k X; induction X generalizing k with
    | nil => simp [oneIndicesAux]
    | cons x xs ih =>
      cases x
      · simp only [oneIndicesAux, show k + off + 1 = (k + 1) + off by omega, ih (k + 1)]
      · simp only [oneIndicesAux, List.map_cons, show k + off + 1 = (k + 1) + off by omega, ih (k + 1)]
  unfold oneIndices; rw [h 0, Nat.zero_add, hmap A.length B]
private theorem oneIndices_bounds_s24 (A : List Bool) : ∀ x ∈ oneIndices A, x < A.length := by
  have h : ∀ off (X : List Bool) x, x ∈ oneIndicesAux off X → off ≤ x ∧ x < off + X.length := by
    intro off X; induction X generalizing off with
    | nil => simp [oneIndicesAux]
    | cons a t ih =>
      intro x hx; cases a <;> simp only [oneIndicesAux, List.mem_cons] at hx
      · have := ih (off + 1) x hx; simp only [List.length_cons]; omega
      · rcases hx with rfl | hx
        · simp only [List.length_cons]; omega
        · have := ih (off + 1) x hx; simp only [List.length_cons]; omega
  intro x hx; have := (h 0 A x hx).2; omega
private theorem oneIndices_length_s24 (A : List Bool) : (oneIndices A).length = ones A := by
  have h : ∀ off (X : List Bool), (oneIndicesAux off X).length = ones X := by
    intro off X; induction X generalizing off with
    | nil => simp [oneIndicesAux, ones]
    | cons a t ih => cases a <;> simp [oneIndicesAux, ones, ih (off + 1)]
  exact h 0 A
private theorem l1DistNat_append_s24 (a1 a2 b1 b2 : List Nat) (hl : a1.length = b1.length) : l1DistNat (a1 ++ a2) (b1 ++ b2) = l1DistNat a1 b1 + l1DistNat a2 b2 := by
  induction a1 generalizing b1 with
  | nil => cases b1 with | nil => simp [l1DistNat] | cons _ _ => simp at hl
  | cons x xs ih =>
    cases b1 with
    | nil => simp at hl
    | cons y ys => change l1DistNat (x :: (xs ++ a2)) (y :: (ys ++ b2)) = _; simp only [l1DistNat, ih ys (by simp at hl; exact hl)]; omega
private theorem l1DistNat_map_add_s24 (X Y : List Nat) (c : Nat) : l1DistNat (X.map (· + c)) (Y.map (· + c)) = l1DistNat X Y := by
  induction X generalizing Y with
  | nil => cases Y <;> simp [l1DistNat]
  | cons x xs ih =>
    cases Y with
    | nil => simp [l1DistNat]
    | cons y ys =>
      simp only [List.map_cons, l1DistNat, ih ys]
      have hd : (if x + c ≤ y + c then y + c - (x + c) else x + c - (y + c)) =
          (if x ≤ y then y - x else x - y) := by by_cases h : x ≤ y <;> simp [h] <;> omega
      rw [hd]
private theorem l1DistNat_self_s24 (X : List Nat) : l1DistNat X X = 0 := by
  induction X with | nil => simp [l1DistNat] | cons a t ih => simp [l1DistNat, ih]
private theorem l1DistNat_box_s24 (X Y : List Nat) (a W : Nat) (hl : X.length = Y.length) (hX : ∀ x ∈ X, a ≤ x ∧ x < a + W) (hY : ∀ y ∈ Y, a ≤ y ∧ y < a + W) : l1DistNat X Y ≤ X.length * W := by
  induction X generalizing Y with
  | nil => cases Y with | nil => simp [l1DistNat] | cons _ _ => simp at hl
  | cons x xs ih =>
    cases Y with
    | nil => simp at hl
    | cons y ys => simp only [l1DistNat, List.length_cons, Nat.succ_mul]; have hx := hX x (by simp); have hy := hY y (by simp); have hd : (if x ≤ y then y - x else x - y) ≤ W := (by split <;> omega); have hrec := ih ys (by simp at hl; exact hl) (fun z hz => hX z (by simp [hz])) (fun z hz => hY z (by simp [hz])); omega
private theorem W_ext_l1Dist_le_s24 (scale M g_cnt w : Nat) : let K := g_cnt * (w + 1)
    let t := 12 * K + reg2_blocks_s24 scale M
    l1DistNat (oneIndices (W_ext scale M g_cnt w)) (oneIndices (repeatWord t u0_s24)) ≤ 1520 * K ^ 2 + 2 * M ^ 2 := by
  intro K t; have hu0o : ones u0_s24 = 3 := rfl; have hu0l : u0_s24.length = 5 := rfl; have hm3u0 : l1DistNat (oneIndices m3_s24) (oneIndices u0_s24) = 1 := (by decide)
  have hreg2_l1 : l1DistNat (oneIndices (reg2_s24 scale M)) (oneIndices (repeatWord (reg2_blocks_s24 scale M) u0_s24)) ≤ 2 * M ^ 2 := by
    unfold reg2_s24 reg2_blocks_s24
    suffices h : ∀ l : List Nat, l1DistNat (oneIndices (l.flatMap (reg2_pair_s24 scale M)))
        (oneIndices (repeatWord (l.map (pairBlocks_s24 scale M)).sum u0_s24)) ≤ 2 * l.length by
      have h1 := h (List.range (M ^ 2)); rwa [List.length_range] at h1
    intro l; induction l with
    | nil => simp [repeatWord, oneIndices, oneIndicesAux, l1DistNat]
    | cons i xs ih =>
      simp only [List.flatMap_cons, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ, repeatWord_add_s24]; have hpl : (reg2_pair_s24 scale M i).length = (repeatWord (pairBlocks_s24 scale M i) u0_s24).length := (by rw [(reg2_pair_len_ones_s24 scale M i).1, repeatWord_length_s24, hu0l, Nat.mul_comm])
      have hoil : (oneIndices (reg2_pair_s24 scale M i)).length = (oneIndices (repeatWord (pairBlocks_s24 scale M i) u0_s24)).length := (by rw [oneIndices_length_s24, oneIndices_length_s24, (reg2_pair_len_ones_s24 scale M i).2, ones_repeatWord_s24, hu0o, Nat.mul_comm]); rw [oneIndices_append_s24, oneIndices_append_s24, hpl, l1DistNat_append_s24 _ _ _ _ hoil, l1DistNat_map_add_s24]
      have hm3_seg : ∀ c, l1DistNat (oneIndices (m3_s24 ++ repeatWord c u0_s24)) (oneIndices (u0_s24 ++ repeatWord c u0_s24)) = 1 := fun c => (by rw [oneIndices_append_s24, oneIndices_append_s24, show m3_s24.length = u0_s24.length from rfl, l1DistNat_append_s24 _ _ _ _ (by simp [m3_s24, u0_s24, oneIndices, oneIndicesAux]), l1DistNat_map_add_s24, hm3u0, l1DistNat_self_s24])
      have hpair_l1 : l1DistNat (oneIndices (reg2_pair_s24 scale M i)) (oneIndices (repeatWord (pairBlocks_s24 scale M i) u0_s24)) = 2 := by
        unfold reg2_pair_s24 pairBlocks_s24
        rw [show 2 + scale * (2 + 2 * M + i / M + i % M) = (1 + scale * (1 + i / M)) + (1 + scale * (1 + 2 * M + i % M)) by
              rw [show 2 + 2 * M + i / M + i % M = (1 + i / M) + (1 + 2 * M + i % M) by omega, Nat.mul_add]; omega,
            repeatWord_add_s24, show 1 + scale * (1 + i / M) = 1 + (scale * (1 + i / M)) from rfl,
            repeatWord_add_s24 1 _, repeatWord_add_s24 1 _, show repeatWord 1 u0_s24 = u0_s24 from by simp [repeatWord]]
        have hassocL : ∀ a b c d : List Bool, a ++ b ++ c ++ d = (a ++ b) ++ (c ++ d) := (by intros; simp [List.append_assoc])
        rw [hassocL, oneIndices_append_s24 (m3_s24 ++ repeatWord (scale * (1 + i / M)) u0_s24) _, oneIndices_append_s24 (u0_s24 ++ repeatWord (scale * (1 + i / M)) u0_s24) _, show (m3_s24 ++ repeatWord (scale * (1 + i / M)) u0_s24).length = (u0_s24 ++ repeatWord (scale * (1 + i / M)) u0_s24).length by simp [m3_s24, u0_s24],
            l1DistNat_append_s24 _ _ _ _ (by simp [oneIndices_length_s24, ones_append, show ones m3_s24 = 3 from rfl, hu0o]),
            l1DistNat_map_add_s24, hm3_seg, hm3_seg]
      omega
  have hL := reg1_L_len_ones_s24 g_cnt w; have hR := reg1_R_len_ones_s24 g_cnt w; have hL_len : (reg1_L_s24 g_cnt w).length = 20 * K := hL.1; have hL_ones : ones (reg1_L_s24 g_cnt w) = 4 * K := hL.2; have hR_len : (reg1_R_s24 g_cnt w).length = 40 * K := hR.1; have hR_ones : ones (reg1_R_s24 g_cnt w) = 32 * K := hR.2; let D1 := repeatWord (4 * K) u0_s24; let D2 := repeatWord (8 * K) u0_s24
  have hD1_len : D1.length = 20 * K := (by dsimp [D1]; rw [repeatWord_length_s24, hu0l]; omega); have hD1_ones : ones D1 = 12 * K := (by dsimp [D1]; rw [ones_repeatWord_s24, hu0o]; omega); have hD2_len : D2.length = 40 * K := (by dsimp [D2]; rw [repeatWord_length_s24, hu0l]; omega); have hD2_ones : ones D2 = 24 * K := (by dsimp [D2]; rw [ones_repeatWord_s24, hu0o]; omega)
  have hreg1_l1 : l1DistNat (oneIndices (reg1_L_s24 g_cnt w ++ reg1_R_s24 g_cnt w)) (oneIndices (D1 ++ D2)) ≤ 1520 * K ^ 2 := by
    rw [oneIndices_append_s24, oneIndices_append_s24, hL_len, hD1_len]; let iL := oneIndices (reg1_L_s24 g_cnt w); let iR := (oneIndices (reg1_R_s24 g_cnt w)).map (· + 20 * K); let iD1 := oneIndices D1; let iD2 := (oneIndices D2).map (· + 20 * K); have hiL_len : iL.length = 4 * K := (by dsimp [iL]; rw [oneIndices_length_s24, hL_ones])
    have hiR_len : iR.length = 32 * K := (by dsimp [iR]; rw [List.length_map, oneIndices_length_s24, hR_ones]); have hiD1_len : iD1.length = 12 * K := (by dsimp [iD1]; rw [oneIndices_length_s24, hD1_ones]); have hiD2_len : iD2.length = 24 * K := (by dsimp [iD2]; rw [List.length_map, oneIndices_length_s24, hD2_ones]); change l1DistNat (iL ++ iR) (iD1 ++ iD2) ≤ 1520 * K ^ 2
    rw [← List.take_append_drop (8 * K) iR, ← List.take_append_drop (4 * K) iD1, ← List.append_assoc iL (iR.take (8 * K)) (iR.drop (8 * K))]; have h1l : iL.length = (iD1.take (4 * K)).length := (by rw [hiL_len, List.length_take, hiD1_len]; omega)
    have h2l : (iR.take (8 * K)).length = (iD1.drop (4 * K)).length := (by rw [List.length_take, hiR_len, List.length_drop, hiD1_len]; omega); rw [l1DistNat_append_s24 _ _ _ _ (by rw [List.length_append, List.length_append, h1l, h2l]), l1DistNat_append_s24 _ _ _ _ h1l]
    have hb1 : l1DistNat iL (iD1.take (4 * K)) ≤ 80 * (K * K) := (by have h := l1DistNat_box_s24 iL (iD1.take (4 * K)) 0 (20 * K) h1l (fun x hx => ⟨Nat.zero_le _, by rw [Nat.zero_add, ← hL_len]; exact oneIndices_bounds_s24 _ x hx⟩) (fun y hy => ⟨Nat.zero_le _, by rw [Nat.zero_add, ← hD1_len]; exact oneIndices_bounds_s24 _ y (List.mem_of_mem_take hy)⟩); rw [hiL_len] at h; rw [show (4 * K) * (20 * K) = 80 * (K * K) by ac_rfl] at h; exact h)
    have hb2 : l1DistNat (iR.take (8 * K)) (iD1.drop (4 * K)) ≤ 480 * (K * K) := by
      have h := l1DistNat_box_s24 (iR.take (8 * K)) (iD1.drop (4 * K)) 0 (60 * K) h2l (fun x hx => by obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hx); have := oneIndices_bounds_s24 _ z hz; omega) (fun y hy => by have := oneIndices_bounds_s24 _ y (List.mem_of_mem_drop hy); omega)
      rw [List.length_take, hiR_len, Nat.min_eq_left (by omega : 8 * K ≤ 32 * K), show (8 * K) * (60 * K) = 480 * (K * K) by ac_rfl] at h; exact h
    have hb3 : l1DistNat (iR.drop (8 * K)) iD2 ≤ 960 * (K * K) := by
      have h := l1DistNat_box_s24 (iR.drop (8 * K)) iD2 (20 * K) (40 * K) (by rw [List.length_drop, hiR_len, hiD2_len]; omega) (fun x hx => by obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (List.mem_of_mem_drop hx); have := oneIndices_bounds_s24 _ z hz; omega) (fun y hy => by obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy; have := oneIndices_bounds_s24 _ z hz; omega)
      rw [List.length_drop, hiR_len, show (32 * K - 8 * K) * (40 * K) = 960 * (K * K) by
        rw [show 32 * K - 8 * K = 24 * K by omega]; ac_rfl] at h; exact h
    rw [Nat.pow_two]; omega
  have h12 : 12 * K = 4 * K + 8 * K := (by omega); have hreg1_eq : (reg1_L_s24 g_cnt w ++ reg1_R_s24 g_cnt w).length = (D1 ++ D2).length := (by rw [List.length_append, List.length_append, hL_len, hR_len, hD1_len, hD2_len])
  have hreg1_oi : (oneIndices (reg1_L_s24 g_cnt w ++ reg1_R_s24 g_cnt w)).length = (oneIndices (D1 ++ D2)).length := (by simp [oneIndices_length_s24, ones_append, hL_ones, hR_ones, hD1_ones, hD2_ones]; omega); unfold W_ext; dsimp [t]
  rw [repeatWord_add_s24 (12 * K) (reg2_blocks_s24 scale M), h12, repeatWord_add_s24 (4 * K) (8 * K), oneIndices_append_s24 (reg1_L_s24 g_cnt w ++ reg1_R_s24 g_cnt w) (reg2_s24 scale M), oneIndices_append_s24 (D1 ++ D2) (repeatWord (reg2_blocks_s24 scale M) u0_s24), hreg1_eq, l1DistNat_append_s24 _ _ _ _ hreg1_oi, l1DistNat_map_add_s24]; omega
private def palette_s24 : List (List Bool) := [u0_s24, m3_s24, z5_s24, o5_s24, L_s1_s24, L_01_s24, L_11_s24, R_s1_s24, R_01_s24, R_11_s24]
private theorem pal_len5_s24 : ∀ b ∈ palette_s24, b.length = 5 := by decide
private theorem pal_L_sync_s24 : palette_s24.all (fun A => palette_s24.all (fun B => (List.range 5).all (fun off => !(decide (((A ++ B).drop off).take 5 = L_s1_s24) && decide (B.drop off = List.replicate (5 - off) false)) ||
      (decide (off = 0) && decide (A = L_s1_s24))))) = true := by decide
private theorem pal_z5_s24 : palette_s24.all (fun B => palette_s24.all (fun C => (List.range 5).all (fun off => !decide (((B ++ C).drop off).take 5 = z5_s24) ||
      decide (B.drop off = List.replicate (5 - off) false)))) = true := by decide
private theorem pal_R_sync_s24 : palette_s24.all (fun A => palette_s24.all (fun B => (List.range 5).all (fun off => !(decide (((A ++ B).drop off).take 5 = R_s1_s24) && decide (B.drop off = List.replicate (5 - off) true)) ||
      (decide (off = 0) && decide (A = R_s1_s24))))) = true := by decide
private theorem pal_o5_s24 : palette_s24.all (fun B => palette_s24.all (fun C => (List.range 5).all (fun off => !decide (((B ++ C).drop off).take 5 = o5_s24) ||
      decide (B.drop off = List.replicate (5 - off) true)))) = true := by decide
private def o9_z2_s24 : List Bool := List.replicate 9 true ++ [false, false]
private def fm3_s24 : List Bool := false :: m3_s24
private theorem pal_o9_z2_s24 : palette_s24.all (fun A => palette_s24.all (fun B => palette_s24.all (fun C => (List.range 5).all (fun off => !decide ((((A ++ B ++ C).drop off).take 11) = o9_z2_s24) || (decide (off = 4) && decide (B = o5_s24) && decide (C = m3_s24) || decide (off = 1) && decide (A = o5_s24) ||
       decide (B = o5_s24) && decide (C = L_s1_s24 || C = L_01_s24)))))) = true := by decide
private theorem pal_fm3_s24 : palette_s24.all (fun A => palette_s24.all (fun B => (List.range 5).all (fun off => !decide (((A ++ B).drop off).take 6 = fm3_s24) || (decide (off = 4) && decide (B = m3_s24) && decide (A ≠ o5_s24) ||
       decide (A = R_s1_s24 || A = R_01_s24 || A = R_11_s24) && decide (B ≠ o5_s24))))) = true := by decide
private theorem list_range_add_s24 (a b : Nat) : List.range (a + b) = List.range a ++ (List.range b).map (· + a) := by
  induction b with | zero => simp | succ b ih => rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, List.range_succ, List.map_append, ih, List.map_singleton, List.append_assoc, Nat.add_comm a b]
private theorem repeatWord_succ_right_s24 (n : Nat) (w : List Bool) : repeatWord (n + 1) w = repeatWord n w ++ w := by
  induction n with
  | zero => simp [repeatWord]
  | succ n ih => change w ++ repeatWord (n + 1) w = (w ++ repeatWord n w) ++ w; rw [ih, List.append_assoc]
private theorem flatMap_congr_s24 {α β : Type} (l : List α) (f g : α → List β) (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with | nil => rfl | cons a t ih => simp only [List.flatMap_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]
private theorem list_getElem_congr_idx_s24 {α : Type} (l : List α) {i j : Nat} (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by subst h; rfl
private theorem nat_div_le_of_le_denom_s24 {a b c : Nat} (hb : 0 < b) (hbc : b ≤ c) : a / c ≤ a / b := by
  apply Classical.byContradiction; intro h
  have h1 : a / b + 1 ≤ a / c := (by omega); have h2 : a < (a / b + 1) * b := (by have := Nat.div_add_mod a b; have := Nat.mod_lt a hb; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (a / b) b]; omega); have h3 : (a / c) * c ≤ a := Nat.div_mul_le_self a c; have h4 : (a / b + 1) * b ≤ (a / c) * c := Nat.mul_le_mul h1 hbc; omega
private theorem list_range_mul_s24 (a b : Nat) : List.range (a * b) = (List.range a).flatMap (fun i => (List.range b).map (· + i * b)) := by
  induction a with | zero => simp | succ a ih => simp [Nat.succ_mul, list_range_add_s24, List.range_succ, List.flatMap_append, ih]
private theorem flatMap_map_id_s24 {α β : Type} (l : List α) (f : α → List β) : (l.map f).flatMap id = l.flatMap f := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]
private theorem flatMap_flatMap_s24 {α β γ : Type} (l : List α) (f : α → List β) (g : β → List γ) : (l.flatMap f).flatMap g = l.flatMap (fun x => (f x).flatMap g) := by
  induction l with | nil => simp | cons _ _ ih => simp [List.flatMap_append, ih]
private def pairStart_s24 (scale M K : Nat) : Nat → Nat
  | 0 => 12 * K
  | i + 1 => pairStart_s24 scale M K i + pairBlocks_s24 scale M i
private theorem pairStart_reg2_end_s24 (scale M K n : Nat) : pairStart_s24 scale M K n = 12 * K + ((List.range n).map (pairBlocks_s24 scale M)).sum := by
  induction n with
  | zero => simp [pairStart_s24]
  | succ n ih => simp only [pairStart_s24, List.range_succ, List.map_append, list_sum_append_s24, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, ih]; omega
private def m3Idx_s24 (scale M K u : Nat) : Nat :=
  if u % 2 = 0 then pairStart_s24 scale M K (u / 2)
  else pairStart_s24 scale M K (u / 2) + 1 + scale * (1 + (u / 2) / M)
private theorem m3Idx_step_s24 (scale M K u : Nat) : m3Idx_s24 scale M K (u + 1) = m3Idx_s24 scale M K u + 1 + (if u % 2 = 0 then scale * (1 + (u / 2) / M) else scale * (1 + 2 * M + (u / 2) % M)) := by
  dsimp [m3Idx_s24]; by_cases hev : u % 2 = 0
  · simp only [hev, ↓reduceIte, show (u + 1) % 2 ≠ 0 by omega, show (u + 1) / 2 = u / 2 by omega]
  · simp only [hev, ↓reduceIte, show (u + 1) % 2 = 0 by omega, show (u + 1) / 2 = u / 2 + 1 by omega]; let i := u / 2; change pairStart_s24 scale M K (i + 1) = pairStart_s24 scale M K i + 1 + scale * (1 + i / M) + 1 + scale * (1 + 2 * M + i % M); simp only [pairStart_s24, pairBlocks_s24]
    rw [show 2 + scale * (2 + 2 * M + i / M + i % M) = 1 + scale * (1 + i / M) + 1 + scale * (1 + 2 * M + i % M) by
      rw [show 2 + 2 * M + i / M + i % M = (1 + i / M) + (1 + 2 * M + i % M) by omega, Nat.mul_add]; omega]
    omega
private theorem m3Idx_strict_mono_s24 (scale M K : Nat) {u v : Nat} (huv : u < v) : m3Idx_s24 scale M K u < m3Idx_s24 scale M K v := by
  induction huv with
  | refl => rw [m3Idx_step_s24]; omega
  | step _ ih => rw [m3Idx_step_s24]; omega
private def W_block_s24 (scale M g_cnt w k : Nat) : List Bool :=
  let K := g_cnt * (w + 1)
  if k < 4 * K then let j := k / (2 * (w + 1)); let o := k % (2 * (w + 1))
    if o % 2 = 1 then z5_s24 else if o = 0 then L_s1_s24
    else if (j / 2 ^ (o / 2 - 1)) % 2 = 1 then L_11_s24 else L_01_s24
  else if k < 12 * K then let k' := k - 4 * K; let j := k' / (2 * (w + 1)); let o := k' % (2 * (w + 1))
    if o % 2 = 1 then o5_s24 else if o = 0 then R_s1_s24
    else if (j / 2 ^ (o / 2 - 1)) % 2 = 1 then R_11_s24 else R_01_s24
  else if (List.range (2 * M ^ 2)).any (fun u => decide (k = m3Idx_s24 scale M K u)) then m3_s24
  else u0_s24
private theorem W_block_pal_s24 (scale M g_cnt w k : Nat) : W_block_s24 scale M g_cnt w k ∈ palette_s24 := by
  unfold W_block_s24; by_cases h1 : k < 4 * (g_cnt * (w + 1)) <;> simp only [h1, ↓reduceIte]
  · by_cases ha : k % (2 * (w + 1)) % 2 = 1 <;> simp only [ha, ↓reduceIte]
    · simp [palette_s24]
    · by_cases hb : k % (2 * (w + 1)) = 0 <;> simp only [hb, ↓reduceIte]
      · simp [palette_s24]
      · split <;> simp [palette_s24]
  · by_cases h2 : k < 12 * (g_cnt * (w + 1)) <;> simp only [h2, ↓reduceIte]
    · by_cases ha : (k - 4 * (g_cnt * (w + 1))) % (2 * (w + 1)) % 2 = 1 <;> simp only [ha, ↓reduceIte]
      · simp [palette_s24]
      · by_cases hb : (k - 4 * (g_cnt * (w + 1))) % (2 * (w + 1)) = 0 <;> simp only [hb, ↓reduceIte]
        · simp [palette_s24]
        · split <;> simp [palette_s24]
    · split <;> simp [palette_s24]
private theorem W_ext_eq_flatMap_W_block_s24 (scale M g_cnt w : Nat) : let t := 12 * g_cnt * (w + 1) + reg2_blocks_s24 scale M
    W_ext scale M g_cnt w = ((List.range t).map (W_block_s24 scale M g_cnt w)).flatMap id := by
  intro t; let K := g_cnt * (w + 1); have h12 : 12 * g_cnt * (w + 1) = 12 * K := Nat.mul_assoc _ _ _
  have hsplit : List.range t = List.range (4 * K) ++ (List.range (8 * K)).map (· + 4 * K) ++
      (List.range (reg2_blocks_s24 scale M)).map (· + 12 * K) := by
    dsimp [t]; rw [h12, show 12 * K = 4 * K + 8 * K by omega, list_range_add_s24 (4 * K + 8 * K), list_range_add_s24 (4 * K)]
  have hL : ((List.range (4 * K)).map (W_block_s24 scale M g_cnt w)).flatMap id = reg1_L_s24 g_cnt w := by
    have h4K : 4 * K = (2 * g_cnt) * (2 * (w + 1)) := (by dsimp [K]; rw [show (4 : Nat) = 2 * 2 from rfl]; ac_rfl); rw [h4K, list_range_mul_s24, flatMap_map_id_s24, flatMap_flatMap_s24]; unfold reg1_L_s24; apply flatMap_congr_s24; intro j hj
    rw [← flatMap_map_id_s24, List.map_map]; have hj_lt : j < 2 * g_cnt := List.mem_range.mp hj; have hj4 : j * (2 * (w + 1)) + 2 * (w + 1) ≤ 4 * (g_cnt * (w + 1)) := (by have h4 : 4 * (g_cnt * (w + 1)) = (2 * g_cnt) * (2 * (w + 1)) := (by rw [show (4 : Nat) = 2 * 2 from rfl]; ac_rfl); rw [h4, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega))
    have hblk_j : ∀ m ≤ w, ((List.range (2 + 2 * m)).map (fun o => W_block_s24 scale M g_cnt w (o + j * (2 * (w + 1))))).flatMap id =
        L_sync_s24 ++ encodeBits_s24 L_bit0_s24 L_bit1_s24 m j := fun m hm => by
      induction m with
      | zero =>
        simp only [Nat.mul_zero, Nat.add_zero, List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_singleton, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, id, List.append_nil]; have h0 : W_block_s24 scale M g_cnt w (0 + j * (2 * (w + 1))) = L_s1_s24 := (by unfold W_block_s24; rw [if_pos (by omega)]; simp [Nat.mul_div_left _ (by omega : 0 < 2 * (w + 1))])
        have h1 : W_block_s24 scale M g_cnt w (1 + j * (2 * (w + 1))) = z5_s24 := (by unfold W_block_s24; rw [if_pos (by omega)]; rw [Nat.add_comm 1, Nat.mul_comm j, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * (w + 1))]; simp); rw [h0, h1]; simp [L_sync_s24, encodeBits_s24]
      | succ m ih =>
        rw [show 2 + 2 * (m + 1) = (2 + 2 * m) + 2 by omega, list_range_add_s24, List.map_append, List.flatMap_append, ih (by omega)]; simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, id, List.append_nil]
        have hev : W_block_s24 scale M g_cnt w (2 + 2 * m + j * (2 * (w + 1))) = if (j / 2 ^ m) % 2 = 1 then L_11_s24 else L_01_s24 := by
          unfold W_block_s24; rw [if_pos (by omega)]; have hd : (2 + 2 * m + j * (2 * (w + 1))) / (2 * (w + 1)) = j := (by rw [Nat.add_comm, Nat.mul_comm j, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero])
          have hmo : (2 + 2 * m + j * (2 * (w + 1))) % (2 * (w + 1)) = 2 + 2 * m := (by rw [Nat.add_comm, Nat.mul_comm j, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]); rw [hd, hmo]; simp [show (2 + 2 * m) % 2 = 0 by omega, show (2 + 2 * m) ≠ 0 by omega, show (2 + 2 * m) / 2 - 1 = m by omega]
        have hod : W_block_s24 scale M g_cnt w (1 + (2 + 2 * m) + j * (2 * (w + 1))) = z5_s24 := (by unfold W_block_s24; rw [if_pos (by omega)]; rw [Nat.add_comm, Nat.mul_comm j, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; simp [show (1 + (2 + 2 * m)) % 2 = 1 by omega])
        rw [Nat.zero_add, hev, hod]; unfold encodeBits_s24; simp [List.range_succ, List.flatMap_append, L_group_s24, List.append_assoc]; split <;> simp [L_bit1_s24, L_bit0_s24]
    simpa [L_group_s24, show 2 * (w + 1) = 2 + 2 * w by omega, flatMap_map_id_s24] using hblk_j w (Nat.le_refl w)
  have hR : (((List.range (8 * K)).map (· + 4 * K)).map (W_block_s24 scale M g_cnt w)).flatMap id = reg1_R_s24 g_cnt w := by
    have h8K : 8 * K = (4 * g_cnt) * (2 * (w + 1)) := (by dsimp [K]; rw [show (8 : Nat) = 4 * 2 from rfl]; ac_rfl); rw [h8K, list_range_mul_s24, flatMap_map_id_s24, List.map_flatMap, flatMap_flatMap_s24]; unfold reg1_R_s24; apply flatMap_congr_s24; intro j hj
    have hj_lt : j < 4 * g_cnt := List.mem_range.mp hj; have hj8 : j * (2 * (w + 1)) + 2 * (w + 1) ≤ 8 * (g_cnt * (w + 1)) := (by have h8 : 8 * (g_cnt * (w + 1)) = (4 * g_cnt) * (2 * (w + 1)) := (by rw [show (8 : Nat) = 4 * 2 from rfl]; ac_rfl); rw [h8, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)); rw [← flatMap_map_id_s24, List.map_map, List.map_map]; simp only [Function.comp_def]
    have hblk_j : ∀ m ≤ w, ((List.range (2 + 2 * m)).map (fun o => W_block_s24 scale M g_cnt w (o + j * (2 * (w + 1)) + 4 * K))).flatMap id =
        R_sync_s24 ++ encodeBits_s24 R_bit0_s24 R_bit1_s24 m j := fun m hm => by
      induction m with
      | zero =>
        simp only [Nat.mul_zero, Nat.add_zero, List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_singleton, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, id, List.append_nil]
        have h0 : W_block_s24 scale M g_cnt w (0 + j * (2 * (w + 1)) + 4 * K) = R_s1_s24 := (by unfold W_block_s24; rw [if_neg (by dsimp [K]; omega), if_pos (by dsimp [K]; omega)]; simp [show 0 + j * (2 * (w + 1)) + 4 * K - 4 * K = j * (2 * (w + 1)) by omega, Nat.mul_div_left _ (by omega : 0 < 2 * (w + 1)), Nat.mul_mod_left])
        have h1 : W_block_s24 scale M g_cnt w (1 + j * (2 * (w + 1)) + 4 * K) = o5_s24 := (by unfold W_block_s24; dsimp; rw [if_neg (by dsimp [K]; omega), if_pos (by dsimp [K]; omega)]; rw [show 1 + j * (2 * (w + 1)) + 4 * (g_cnt * (w + 1)) - 4 * (g_cnt * (w + 1)) = (2 * (w + 1)) * j + 1 by rw [Nat.mul_comm j]; omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * (w + 1))]; simp)
        rw [h0, h1]; simp [R_sync_s24, encodeBits_s24]
      | succ m ih =>
        rw [show 2 + 2 * (m + 1) = (2 + 2 * m) + 2 by omega, list_range_add_s24, List.map_append, List.flatMap_append, ih (by omega)]; simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, id, List.append_nil]
        have hev : W_block_s24 scale M g_cnt w (2 + 2 * m + j * (2 * (w + 1)) + 4 * K) = if (j / 2 ^ m) % 2 = 1 then R_11_s24 else R_01_s24 := by
          unfold W_block_s24; dsimp; rw [if_neg (by dsimp [K]; omega), if_pos (by dsimp [K]; omega)]
          have hd : (2 + 2 * m + j * (2 * (w + 1)) + 4 * (g_cnt * (w + 1)) - 4 * (g_cnt * (w + 1))) / (2 * (w + 1)) = j := (by rw [show 2 + 2 * m + j * (2 * (w + 1)) + 4 * (g_cnt * (w + 1)) - 4 * (g_cnt * (w + 1)) = (2 * (w + 1)) * j + (2 + 2 * m) by rw [Nat.mul_comm j]; omega, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero])
          have hmo : (2 + 2 * m + j * (2 * (w + 1)) + 4 * (g_cnt * (w + 1)) - 4 * (g_cnt * (w + 1))) % (2 * (w + 1)) = 2 + 2 * m := (by rw [show 2 + 2 * m + j * (2 * (w + 1)) + 4 * (g_cnt * (w + 1)) - 4 * (g_cnt * (w + 1)) = (2 * (w + 1)) * j + (2 + 2 * m) by rw [Nat.mul_comm j]; omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)])
          rw [hd, hmo]; simp [show (2 + 2 * m) % 2 = 0 by omega, show (2 + 2 * m) ≠ 0 by omega, show (2 + 2 * m) / 2 - 1 = m by omega]
        have hod : W_block_s24 scale M g_cnt w (1 + (2 + 2 * m) + j * (2 * (w + 1)) + 4 * K) = o5_s24 := by
          unfold W_block_s24; dsimp; rw [if_neg (by dsimp [K]; omega), if_pos (by dsimp [K]; omega)]; rw [show 1 + (2 + 2 * m) + j * (2 * (w + 1)) + 4 * (g_cnt * (w + 1)) - 4 * (g_cnt * (w + 1)) = (2 * (w + 1)) * j + (1 + (2 + 2 * m)) by rw [Nat.mul_comm j]; omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 + (2 + 2 * m) < 2 * (w + 1))]; simp [show (1 + (2 + 2 * m)) % 2 = 1 by omega]
        rw [Nat.zero_add, hev, hod]; unfold encodeBits_s24; simp [List.range_succ, List.flatMap_append, R_group_s24, List.append_assoc]; split <;> simp [R_bit1_s24, R_bit0_s24]
    simpa [R_group_s24, show 2 * (w + 1) = 2 + 2 * w by omega, flatMap_map_id_s24] using hblk_j w (Nat.le_refl w)
  have h2 : (((List.range (reg2_blocks_s24 scale M)).map (· + 12 * K)).map (W_block_s24 scale M g_cnt w)).flatMap id = reg2_s24 scale M := by
    suffices hs : ∀ n ≤ M ^ 2, (((List.range ((List.range n).map (pairBlocks_s24 scale M)).sum).map (· + 12 * K)).map (W_block_s24 scale M g_cnt w)).flatMap id = (List.range n).flatMap (reg2_pair_s24 scale M) from hs (M ^ 2) (Nat.le_refl _)
    intro n hn; induction n with
    | zero => simp
    | succ n ih =>
      simp only [List.range_succ, List.map_append, list_sum_append_s24, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, List.flatMap_append, List.flatMap_singleton]; let S := ((List.range n).map (pairBlocks_s24 scale M)).sum; let E := scale * (1 + n / M); let O := scale * (1 + 2 * M + n % M)
      have hpb : pairBlocks_s24 scale M n = 1 + E + (1 + O) := by
        unfold pairBlocks_s24; dsimp [E, O]
        rw [show 2 + scale * (2 + 2 * M + n / M + n % M) = 1 + scale * (1 + n / M) + (1 + scale * (1 + 2 * M + n % M)) by
          rw [show 2 + 2 * M + n / M + n % M = (1 + n / M) + (1 + 2 * M + n % M) by omega, Nat.mul_add]; omega]
      rw [hpb, list_range_add_s24 S (1 + E + (1 + O)), List.map_append, List.map_append, List.flatMap_append, ih (by omega)]; congr 1
      have hval : ∀ k, 12 * K ≤ k → (W_block_s24 scale M g_cnt w k = if (∃ u < 2 * M ^ 2, k = m3Idx_s24 scale M K u) then m3_s24 else u0_s24) := fun k hk => by
        unfold W_block_s24; rw [if_neg (by omega), if_neg (by omega)]
        by_cases h : (List.range (2 * M ^ 2)).any (fun u => decide (k = m3Idx_s24 scale M K u)) = true
        · rw [if_pos h, if_pos (by obtain ⟨u, hu, heq⟩ := List.any_eq_true.mp h; exact ⟨u, List.mem_range.mp hu, of_decide_eq_true heq⟩)]
        · rw [if_neg h, if_neg (fun ⟨u, hu, heq⟩ => h (List.any_eq_true.mpr ⟨u, List.mem_range.mpr hu, decide_eq_true heq⟩))]
      have hm_eq : m3Idx_s24 scale M K (2 * n) = 12 * K + S := (by dsimp [m3Idx_s24, S]; simp [pairStart_reg2_end_s24]); have hm_mid : m3Idx_s24 scale M K (2 * n + 1) = 12 * K + S + 1 + E := (by rw [m3Idx_step_s24, hm_eq]; simp [E])
      have hm_next : m3Idx_s24 scale M K (2 * n + 2) = 12 * K + S + (1 + E + (1 + O)) := (by rw [m3Idx_step_s24, hm_mid]; simp [show (2 * n + 1) % 2 ≠ 0 by omega, show (2 * n + 1) / 2 = n by omega, O]; omega)
      have hnot_m : ∀ k, 12 * K + S < k → k < 12 * K + S + (1 + E + (1 + O)) → k ≠ 12 * K + S + 1 + E →
          ¬ (∃ u < 2 * M ^ 2, k = m3Idx_s24 scale M K u) := fun k hk1 hk2 hne ⟨u, _, hku⟩ => by
        subst hku; rcases Nat.lt_trichotomy u (2 * n) with h | rfl | h
        · have := m3Idx_strict_mono_s24 scale M K h; omega
        · omega
        · rcases Nat.eq_or_lt_of_le (by omega : 2 * n + 1 ≤ u) with rfl | h2
          · omega
          · rcases Nat.eq_or_lt_of_le (by omega : 2 * n + 2 ≤ u) with rfl | h3
            · omega
            · have := m3Idx_strict_mono_s24 scale M K h3; omega
      have hseg_u0 : ∀ start len, (∀ d < len, ¬ (∃ u < 2 * M ^ 2, start + d + 12 * K = m3Idx_s24 scale M K u)) →
          ((((List.range len).map (· + start)).map (· + 12 * K)).map (W_block_s24 scale M g_cnt w)).flatMap id = repeatWord len u0_s24 := by
        intro start len hno; induction len with
        | zero => simp [repeatWord]
        | succ len ihL => rw [List.range_succ, List.map_append, List.map_append, List.map_append, List.flatMap_append, ihL (fun d hd => hno d (by omega)), List.map_singleton, List.map_singleton, List.map_singleton, List.flatMap_cons, List.flatMap_nil, id, List.append_nil]; rw [hval _ (by omega), if_neg (by rw [Nat.add_comm len start]; exact hno len (Nat.lt_succ_self _))]; rw [repeatWord_succ_right_s24]
      rw [list_range_add_s24 (1 + E) (1 + O), list_range_add_s24 1 E, list_range_add_s24 1 O, show List.range 1 = [0] from rfl]; simp only [List.map_append, List.flatMap_append, List.map_singleton, List.flatMap_cons, List.flatMap_nil, id, List.append_nil]
      have hm0 : W_block_s24 scale M g_cnt w (0 + S + 12 * K) = m3_s24 := (by rw [hval _ (by omega), if_pos ⟨2 * n, by omega, by omega⟩]); have hm1 : W_block_s24 scale M g_cnt w (0 + (1 + E) + S + 12 * K) = m3_s24 := (by rw [hval _ (by omega), if_pos ⟨2 * n + 1, by omega, by omega⟩])
      rw [hm0, hm1]; have h1 : ((((List.range E).map (fun x => x + 1 + S)).map (· + 12 * K)).map (W_block_s24 scale M g_cnt w)).flatMap id = repeatWord E u0_s24 := (by simpa [Nat.add_assoc, Nat.add_comm 1 S] using hseg_u0 (S + 1) E (fun d hd => hnot_m _ (by omega) (by omega) (by omega)))
      have h2' : ((((List.range O).map (fun x => x + 1 + (S + (1 + E)))).map (· + 12 * K)).map (W_block_s24 scale M g_cnt w)).flatMap id = repeatWord O u0_s24 := (by simpa [Nat.add_assoc, Nat.add_comm 1 (S + (1 + E))] using hseg_u0 (S + (1 + E) + 1) O (fun d hd => hnot_m _ (by omega) (by omega) (by omega))); simp only [List.map_map, Function.comp_def, Nat.add_assoc] at h1 h2' ⊢
      have h2'' : (List.map (fun x => W_block_s24 scale M g_cnt w (x + (1 + (1 + (E + (S + 12 * K)))))) (List.range O)).flatMap id = repeatWord O u0_s24 := (by rw [← h2']; congr 2; funext x; congr 1; omega); rw [h1, h2'']; unfold reg2_pair_s24; simp [E, O, List.append_assoc]
  unfold W_ext; rw [hsplit]; simp only [List.map_append, List.flatMap_append, hL, hR, h2]
private theorem list_getElem_congr_s24 {α : Type} {l1 l2 : List α} {i1 i2 : Nat} (hl : l1 = l2) (hi : i1 = i2) (h1 : i1 < l1.length) (h2 : i2 < l2.length) : l1[i1]'h1 = l2[i2]'h2 := by subst hl; subst hi; rfl
private theorem flatMap_id_getElem_5_s24 (L0 : List (List Bool)) (hl : ∀ b ∈ L0, b.length = 5) (j : Nat) (hj : j < 5 * L0.length) : (L0.flatMap id)[j]'(by rw [flatMap_const_len_s24 _ id 5 hl]; omega) = (L0[j / 5]'(by omega))[j % 5]'(by rw [hl _ (List.getElem_mem (by omega))]; exact Nat.mod_lt j (by decide)) := by
  induction L0 generalizing j with
  | nil => simp at hj
  | cons a rest ih =>
    have ha : a.length = 5 := hl a (by simp); simp only [List.flatMap_cons, id]; by_cases hj5 : j < 5
    · rw [List.getElem_append_left (by omega)]; simp only [Nat.div_eq_of_lt hj5, Nat.mod_eq_of_lt hj5, List.getElem_cons_zero]
    · rw [List.getElem_append_right (by omega)]; have hj_sub : j - 5 < 5 * rest.length := (by have hlen_c : (a :: rest).length = rest.length + 1 := rfl; rw [hlen_c] at hj; omega); have hlen_r : (rest.flatMap id).length = 5 * rest.length := (by rw [flatMap_const_len_s24 _ id 5 (fun x hx => hl x (by simp [hx])), Nat.mul_comm]); have ih' := ih (fun x hx => hl x (by simp [hx])) (j - 5) hj_sub
      have hidx1 : (rest.flatMap id)[j - a.length]'(by rw [hlen_r]; omega) = (rest.flatMap id)[j - 5]'(by rw [hlen_r]; omega) := list_getElem_congr_idx_s24 _ _ _ (by omega)
      have hdiv_lt : (j - 5) / 5 < rest.length := (Nat.div_lt_iff_lt_mul (by decide : 0 < 5)).mpr (by rw [Nat.mul_comm]; exact hj_sub); have hlen_sub : (rest[(j - 5) / 5]'hdiv_lt).length = 5 := hl _ (List.mem_cons_of_mem a (List.getElem_mem hdiv_lt)); have hlen_sup : ((a :: rest)[j / 5]'(by omega)).length = 5 := hl _ (List.getElem_mem (by omega))
      have hidx2 : (rest[(j - 5) / 5]'hdiv_lt)[(j - 5) % 5]'(by rw [hlen_sub]; exact Nat.mod_lt _ (by decide)) =
          ((a :: rest)[j / 5]'(by omega))[j % 5]'(by rw [hlen_sup]; exact Nat.mod_lt j (by decide)) := by
        have hq : j / 5 = (j - 5) / 5 + 1 := (by omega); have hr : j % 5 = (j - 5) % 5 := (by omega); have hget : rest[(j - 5) / 5]'hdiv_lt = (a :: rest)[j / 5]'(by omega) := (by have : (a :: rest)[(j - 5) / 5 + 1]'(by omega) = rest[(j - 5) / 5]'hdiv_lt := rfl; rw [← this]; exact list_getElem_congr_idx_s24 (a :: rest) _ _ hq.symm); exact list_getElem_congr_s24 hget hr.symm _ _
      exact hidx1.trans (ih'.trans hidx2)
private theorem list_nat_eq_of_bits_s24 (w a b : Nat) (ha : a < 2 ^ w) (hb : b < 2 ^ w) (hbits : ∀ c < w, (a / 2 ^ c) % 2 = (b / 2 ^ c) % 2) : a = b := by
  induction w generalizing a b with
  | zero => simp at ha hb; omega
  | succ w ih =>
    have ha2 : a / 2 < 2 ^ w := (by rw [Nat.pow_succ, Nat.mul_comm] at ha; omega); have hb2 : b / 2 < 2 ^ w := (by rw [Nat.pow_succ, Nat.mul_comm] at hb; omega); have hlow : a % 2 = b % 2 := (by simpa using hbits 0 (Nat.succ_pos w))
    have hhi : a / 2 = b / 2 := ih (a / 2) (b / 2) ha2 hb2 (fun c hc => by
      have h := hbits (c + 1) (Nat.succ_lt_succ hc)
      rwa [Nat.pow_succ, Nat.mul_comm _ 2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h)
    omega
private def segAt_s24 (W : List Bool) (N : Nat) (hW : W.length = N) (hN : 1 ≤ N) (p len : Nat) : List Bool := (List.range len).map (fun i => W[(p + i) % N]'(by rw [hW]; exact Nat.mod_lt _ hN))
private theorem segAt_add_s24 (W : List Bool) (N : Nat) (hW : W.length = N) (hN : 1 ≤ N) (p a b : Nat) : segAt_s24 W N hW hN p (a + b) = segAt_s24 W N hW hN p a ++ segAt_s24 W N hW hN (p + a) b := by
  apply List.ext_getElem (by simp [segAt_s24])
  intro i hi1 _; simp only [segAt_s24] at hi1 ⊢; by_cases hia : i < a
  · rw [List.getElem_append_left (by simp; exact hia)]; simp [hia]
  · have hlen_a : (List.map (fun i => W[(p + i) % N]'(by rw [hW]; exact Nat.mod_lt _ hN)) (List.range a)).length = a := by simp
    rw [List.getElem_append_right (by rw [hlen_a]; omega)]; have hi_lt : i < a + b := (by simp at hi1; exact hi1); simp only [List.getElem_map, List.getElem_range]; exact list_getElem_congr_idx_s24 W _ _ (congrArg (· % N) (by rw [hlen_a]; omega))
private theorem segAt_mod_s24 (W : List Bool) (N : Nat) (hW : W.length = N) (hN : 1 ≤ N) (len a b : Nat) (hab : a % N = b % N) : segAt_s24 W N hW hN a len = segAt_s24 W N hW hN b len := by
  apply List.ext_getElem (by simp [segAt_s24]); intro i hi1 _
  simp only [segAt_s24, List.getElem_map, List.getElem_range]; congr 1; rw [Nat.add_mod a i, hab, ← Nat.add_mod b i]
private theorem mod_cancel_s24 (N : Nat) (x y c : Nat) (hc : c < N) (hxy : (x + c) % N = (y + c) % N) : x % N = y % N := by have := congrArg (fun z => (z + (N - c)) % N) hxy; simp only [Nat.mod_add_mod] at this; rwa [show x + c + (N - c) = x + 1 * N by omega, show y + c + (N - c) = y + 1 * N by omega, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at this
private theorem segAt_2blk_s24 (W : List Bool) (t : Nat) (hW : W.length = 5 * t) (ht : 1 ≤ t) (blk : Nat → List Bool) (hblen : ∀ k, (blk k).length = 5) (hbit : ∀ p, W[p % (5 * t)]'(by rw [hW]; exact Nat.mod_lt _ (by omega)) = (blk (p / 5))[p % 5]'(by rw [hblen _]; exact Nat.mod_lt _ (by decide))) (p len : Nat) (hlen : len ≤ 6) :
    segAt_s24 W (5 * t) hW (by omega) p len = ((blk (p / 5) ++ blk (p / 5 + 1)).drop (p % 5)).take len := by
  have hlenA := hblen (p / 5); have hlenB := hblen (p / 5 + 1); apply List.ext_getElem (by simp [segAt_s24, List.length_take, List.length_drop, hlenA, hlenB]; have := Nat.mod_lt p (by decide : 0 < 5); omega)
  intro i hi1 _; have hil : i < len := by simp [segAt_s24] at hi1; exact hi1
  simp only [segAt_s24, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop, hbit]; have hpr : p % 5 < 5 := Nat.mod_lt p (by decide); by_cases hc1 : p % 5 + i < 5
  · simp only [show (p + i) / 5 = p / 5 by omega, show (p + i) % 5 = p % 5 + i by omega]; rw [List.getElem_append_left (by omega)]
  · simp only [show (p + i) / 5 = p / 5 + 1 by omega, show (p + i) % 5 = p % 5 + i - 5 by omega]; rw [List.getElem_append_right (by omega)]; exact list_getElem_congr_idx_s24 (blk (p / 5 + 1)) _ _ (by omega)
private theorem segAt_3blk_s24 (W : List Bool) (t : Nat) (hW : W.length = 5 * t) (ht : 1 ≤ t) (blk : Nat → List Bool) (hblen : ∀ k, (blk k).length = 5) (hbit : ∀ p, W[p % (5 * t)]'(by rw [hW]; exact Nat.mod_lt _ (by omega)) = (blk (p / 5))[p % 5]'(by rw [hblen _]; exact Nat.mod_lt _ (by decide))) (p len : Nat) (hlen : len ≤ 11) :
    segAt_s24 W (5 * t) hW (by omega) p len = ((blk (p / 5) ++ blk (p / 5 + 1) ++ blk (p / 5 + 2)).drop (p % 5)).take len := by
  have hlenA := hblen (p / 5); have hlenB := hblen (p / 5 + 1); have hlenC := hblen (p / 5 + 2); apply List.ext_getElem (by simp [segAt_s24, List.length_take, List.length_drop, hlenA, hlenB, hlenC]; have := Nat.mod_lt p (by decide : 0 < 5); omega)
  intro i hi1 _; have hil : i < len := by simp [segAt_s24] at hi1; exact hi1
  simp only [segAt_s24, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop, hbit]; have hpr : p % 5 < 5 := Nat.mod_lt p (by decide); by_cases hc1 : p % 5 + i < 5
  · simp only [show (p + i) / 5 = p / 5 by omega, show (p + i) % 5 = p % 5 + i by omega]; rw [List.getElem_append_left (by simp [hlenA, hlenB]; omega), List.getElem_append_left (by omega)]
  · by_cases hc2 : p % 5 + i < 10
    · simp only [show (p + i) / 5 = p / 5 + 1 by omega, show (p + i) % 5 = p % 5 + i - 5 by omega]; rw [List.getElem_append_left (by simp [hlenA, hlenB]; omega), List.getElem_append_right (by omega)]; exact list_getElem_congr_idx_s24 (blk (p / 5 + 1)) _ _ (by omega)
    · simp only [show (p + i) / 5 = p / 5 + 2 by omega, show (p + i) % 5 = p % 5 + i - 10 by omega]; rw [List.getElem_append_right (by simp [hlenA, hlenB]; omega)]; exact list_getElem_congr_idx_s24 (blk (p / 5 + 2)) _ _ (by simp [hlenA, hlenB])
private theorem segAt_eq_of_cyclicWindow_s24 (W : List Bool) (N L_cut : Nat) (hW : W.length = N) (hN : 1 ≤ N) (hLN : L_cut ≤ N) (s1 s2 off len : Nat) (hwin : cyclicWindow W L_cut s1 = cyclicWindow W L_cut s2) (hle : off + len ≤ L_cut) : segAt_s24 W N hW hN (s1 + off) len = segAt_s24 W N hW hN (s2 + off) len := by
  apply List.ext_getElem (by simp [segAt_s24])
  intro i hi1 _; have hil : i < len := by simp [segAt_s24] at hi1; exact hi1
  simp only [segAt_s24, List.getElem_map, List.getElem_range]
  have hc : ∀ s, W[(s + off + i) % N]'(by rw [hW]; exact Nat.mod_lt _ hN) =
      (cyclicWindow W L_cut s)[off + i]'(by simp [cyclicWindow, List.length_take, rotL_length, hW, Nat.min_eq_left hLN]; omega) := fun s => by
    have hrl : off + i < (rotL s W).length := (by rw [rotL_length, hW]; omega); simp only [cyclicWindow, List.getElem_take, rotL_getElem s W (off + i) hrl, hW, Nat.add_assoc]
  rw [hc s1, hc s2]; exact list_getElem_congr_s24 hwin rfl _ _
private theorem ceil_div_mul_bounds_s24 (x d : Nat) (hd : 0 < d) : x ≤ ((x + d - 1) / d) * d ∧ ((x + d - 1) / d) * d < x + d := by have hm := Nat.div_add_mod (x + d - 1) d; have hr := Nat.mod_lt (x + d - 1) hd; rw [Nat.mul_comm d] at hm; omega
private theorem W_block_eq_sync_s24 (scale M g_cnt w k : Nat) (isL : Bool) (h : W_block_s24 scale M g_cnt w k = if isL then L_s1_s24 else R_s1_s24) : let K := g_cnt * (w + 1)
    let baseK := if isL then 0 else 4 * K
    let cnt := if isL then 2 * g_cnt else 4 * g_cnt
    baseK ≤ k ∧ k < baseK + 2 * cnt * (w + 1) ∧ (k - baseK) % (2 * (w + 1)) = 0 := by
  intro K baseK cnt; unfold W_block_s24 at h; dsimp at h; cases isL <;> dsimp at h ⊢
  · have h8K : 2 * (4 * g_cnt) * (w + 1) = 8 * K := by dsimp [K]; rw [show (8 : Nat) = 2 * 4 from rfl]; ac_rfl
    by_cases h1 : k < 4 * (g_cnt * (w + 1))
    · rw [if_pos h1] at h; repeat (first | exact absurd h (by decide) | split at h)
    · rw [if_neg h1] at h; by_cases h2 : k < 12 * (g_cnt * (w + 1))
      · rw [if_pos h2] at h; by_cases ho1 : (k - 4 * (g_cnt * (w + 1))) % (2 * (w + 1)) % 2 = 1
        · rw [if_pos ho1] at h; exact absurd h (by decide)
        · rw [if_neg ho1] at h; by_cases ho0 : (k - 4 * (g_cnt * (w + 1))) % (2 * (w + 1)) = 0
          · dsimp [baseK, cnt, K] at h1 h2 h8K ⊢; exact ⟨by omega, by omega, ho0⟩
          · rw [if_neg ho0] at h; split at h <;> exact absurd h (by decide)
      · rw [if_neg h2] at h; split at h <;> exact absurd h (by decide)
  · have h4K : 2 * (2 * g_cnt) * (w + 1) = 4 * K := by dsimp [K]; rw [show (4 : Nat) = 2 * 2 from rfl]; ac_rfl
    by_cases h1 : k < 4 * (g_cnt * (w + 1))
    · rw [if_pos h1] at h; by_cases ho1 : k % (2 * (w + 1)) % 2 = 1
      · rw [if_pos ho1] at h; exact absurd h (by decide)
      · rw [if_neg ho1] at h; by_cases ho0 : k % (2 * (w + 1)) = 0
        · dsimp [baseK, cnt, K] at h1 h4K ⊢; exact ⟨by omega, by omega, ho0⟩
        · rw [if_neg ho0] at h; split at h <;> exact absurd h (by decide)
    · rw [if_neg h1] at h; by_cases h2 : k < 12 * (g_cnt * (w + 1))
      · rw [if_pos h2] at h; repeat (first | exact absurd h (by decide) | split at h)
      · rw [if_neg h2] at h; split at h <;> exact absurd h (by decide)
private theorem min_nat_of_exists_s24 (P : Nat → Prop) (h : ∃ n, P n) : ∃ n, P n ∧ ∀ m < n, ¬ P m := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn generalizing P with
  | ind n ih =>
    by_cases hlt : ∃ m < n, P m
    · obtain ⟨m, hm, hpm⟩ := hlt; exact ih m hm P hpm
    · exact ⟨n, hn, fun m hm hp => hlt ⟨m, hm, hp⟩⟩
private theorem m3Idx_pair_step_inj_s24 (scale M K u0 q1 : Nat) (hscale : 1 ≤ scale) (hM : 20 ≤ M) (hu0 : u0 + 2 < 2 * M ^ 2) (hq1 : q1 + 2 < 2 * M ^ 2) (hg1 : m3Idx_s24 scale M K (u0 + 1) - m3Idx_s24 scale M K u0 = m3Idx_s24 scale M K (q1 + 1) - m3Idx_s24 scale M K q1) (hg2 : m3Idx_s24 scale M K (u0 + 2) - m3Idx_s24 scale M K (u0 + 1) = m3Idx_s24 scale M K (q1 + 2) - m3Idx_s24 scale M K (q1 + 1)) : u0 = q1 := by
  have hs_u0 := m3Idx_step_s24 scale M K u0; have hs_u1 := m3Idx_step_s24 scale M K (u0 + 1); have hs_q0 := m3Idx_step_s24 scale M K q1; have hs_q1 := m3Idx_step_s24 scale M K (q1 + 1); have hm0 := m3Idx_strict_mono_s24 scale M K (show u0 < u0 + 1 by omega); have hm1 := m3Idx_strict_mono_s24 scale M K (show u0 + 1 < u0 + 2 by omega)
  have hq0 := m3Idx_strict_mono_s24 scale M K (show q1 < q1 + 1 by omega); have hq1m := m3Idx_strict_mono_s24 scale M K (show q1 + 1 < q1 + 2 by omega); rw [show u0 + 1 + 1 = u0 + 2 by omega] at hs_u1; rw [show q1 + 1 + 1 = q1 + 2 by omega] at hs_q1
  have h_E_lt_O : ∀ a b, a < M ^ 2 → b < M ^ 2 → scale * (1 + a / M) < scale * (1 + 2 * M + b % M) := fun a b ha _ =>
    Nat.mul_lt_mul_of_pos_left (by have := (Nat.div_lt_iff_lt_mul (by omega : 0 < M)).mpr (by rw [← Nat.pow_two]; exact ha); omega) hscale
  have hpar_eq : u0 % 2 = q1 % 2 := by
    by_cases hu_ev : u0 % 2 = 0 <;> by_cases hq_ev : q1 % 2 = 0
    · simp [hu_ev, hq_ev]
    · exfalso; have := h_E_lt_O (u0 / 2) (q1 / 2) (by omega) (by omega); rw [if_pos hu_ev] at hs_u0; rw [if_neg hq_ev] at hs_q0; omega
    · exfalso; have := h_E_lt_O (q1 / 2) (u0 / 2) (by omega) (by omega); rw [if_neg hu_ev] at hs_u0; rw [if_pos hq_ev] at hs_q0; omega
    · have hu1 : u0 % 2 = 1 := by omega
      have hq1_1 : q1 % 2 = 1 := (by omega); exact hu1.trans hq1_1.symm
  by_cases hev : q1 % 2 = 0
  · have huev : u0 % 2 = 0 := by omega
    simp only [huev, ↓reduceIte, hev, show (u0 + 1) % 2 ≠ 0 by omega, show (q1 + 1) % 2 ≠ 0 by omega, show (u0 + 1) / 2 = u0 / 2 by omega, show (q1 + 1) / 2 = q1 / 2 by omega] at hs_u0 hs_u1 hs_q0 hs_q1
    have hdivM : (u0 / 2) / M = (q1 / 2) / M := (by have := Nat.eq_of_mul_eq_mul_left hscale (by omega : scale * (1 + (u0 / 2) / M) = scale * (1 + (q1 / 2) / M)); omega); have hmodM : (u0 / 2) % M = (q1 / 2) % M := (by have := Nat.eq_of_mul_eq_mul_left hscale (by omega : scale * (1 + 2 * M + (u0 / 2) % M) = scale * (1 + 2 * M + (q1 / 2) % M)); omega)
    have h1 := Nat.div_add_mod (u0 / 2) M; have h2 := Nat.div_add_mod (q1 / 2) M; rw [hdivM, hmodM] at h1; omega
  · have huo : u0 % 2 ≠ 0 := by omega
    simp only [huo, ↓reduceIte, hev, show (u0 + 1) % 2 = 0 by omega, show (q1 + 1) % 2 = 0 by omega, show (u0 + 1) / 2 = u0 / 2 + 1 by omega, show (q1 + 1) / 2 = q1 / 2 + 1 by omega] at hs_u0 hs_u1 hs_q0 hs_q1
    have hmodM : (u0 / 2) % M = (q1 / 2) % M := (by have := Nat.eq_of_mul_eq_mul_left hscale (by omega : scale * (1 + 2 * M + (u0 / 2) % M) = scale * (1 + 2 * M + (q1 / 2) % M)); omega); have hdivM1 : (u0 / 2 + 1) / M = (q1 / 2 + 1) / M := (by have := Nat.eq_of_mul_eq_mul_left hscale (by omega : scale * (1 + (u0 / 2 + 1) / M) = scale * (1 + (q1 / 2 + 1) / M)); omega)
    have hm1lt := Nat.mod_lt (u0 / 2) (by omega : 0 < M); have hm2lt := Nat.mod_lt (q1 / 2) (by omega : 0 < M); have h1 := Nat.div_add_mod (u0 / 2) M; have h2 := Nat.div_add_mod (q1 / 2) M
    have hdivM : (u0 / 2) / M = (q1 / 2) / M := by
      by_cases hwrap : (u0 / 2) % M + 1 < M
      · have d1 : (u0 / 2 + 1) / M = (u0 / 2) / M := by
          rw [show u0 / 2 + 1 = (u0 / 2 % M + 1) + M * (u0 / 2 / M) by omega, Nat.add_mul_div_left _ _ (by omega : 0 < M), Nat.div_eq_of_lt hwrap, Nat.zero_add]
        have d2 : (q1 / 2 + 1) / M = (q1 / 2) / M := (by rw [show q1 / 2 + 1 = (q1 / 2 % M + 1) + M * (q1 / 2 / M) by omega, Nat.add_mul_div_left _ _ (by omega : 0 < M), Nat.div_eq_of_lt (by omega : q1 / 2 % M + 1 < M), Nat.zero_add]); omega
      · have d1 : (u0 / 2 + 1) / M = (u0 / 2) / M + 1 := by
          rw [show u0 / 2 + 1 = M + M * (u0 / 2 / M) by omega, Nat.add_mul_div_left _ _ (by omega : 0 < M), Nat.div_self (by omega)]; omega
        have d2 : (q1 / 2 + 1) / M = (q1 / 2) / M + 1 := (by rw [show q1 / 2 + 1 = M + M * (q1 / 2 / M) by omega, Nat.add_mul_div_left _ _ (by omega : 0 < M), Nat.div_self (by omega)]; omega); omega
    rw [hdivM, hmodM] at h1; omega
private def t_ext_s24 (scale M g_cnt w : Nat) : Nat := 12 * (g_cnt * (w + 1)) + reg2_blocks_s24 scale M
private def blk_ext_s24 (scale M g_cnt w k : Nat) : List Bool := W_block_s24 scale M g_cnt w (k % t_ext_s24 scale M g_cnt w)
private theorem blk_ext_pal_s24 (scale M g_cnt w k : Nat) : blk_ext_s24 scale M g_cnt w k ∈ palette_s24 := W_block_pal_s24 scale M g_cnt w _
private theorem blk_ext_len_s24 (scale M g_cnt w k : Nat) : (blk_ext_s24 scale M g_cnt w k).length = 5 := pal_len5_s24 _ (blk_ext_pal_s24 scale M g_cnt w k)
private theorem blk_ext_lt_t_s24 (scale M g_cnt w k : Nat) (hk : k < t_ext_s24 scale M g_cnt w) : blk_ext_s24 scale M g_cnt w k = W_block_s24 scale M g_cnt w k := by simp [blk_ext_s24, Nat.mod_eq_of_lt hk]
private theorem W_ext_len_5t_s24 (scale M g_cnt w : Nat) : (W_ext scale M g_cnt w).length = 5 * t_ext_s24 scale M g_cnt w := by
  let t := t_ext_s24 scale M g_cnt w; let B := (List.range t).map (W_block_s24 scale M g_cnt w); have hW : W_ext scale M g_cnt w = B.flatMap id := (by dsimp [B, t, t_ext_s24]; rw [← Nat.mul_assoc]; exact W_ext_eq_flatMap_W_block_s24 scale M g_cnt w)
  have hBp : ∀ b ∈ B, b ∈ palette_s24 := fun b hb => (by obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb; exact W_block_pal_s24 scale M g_cnt w k); rw [hW, flatMap_const_len_s24 _ id 5 (fun b hb => pal_len5_s24 b (hBp b hb))]; simp [B, Nat.mul_comm]
private theorem W_ext_bit_s24 (scale M g_cnt w : Nat) (ht_ge : 1 ≤ t_ext_s24 scale M g_cnt w) :
    ∀ p : Nat, (W_ext scale M g_cnt w)[p % (5 * t_ext_s24 scale M g_cnt w)]'(by
        rw [W_ext_len_5t_s24]; exact Nat.mod_lt _ (by omega)) =
      (blk_ext_s24 scale M g_cnt w (p / 5))[p % 5]'(by rw [blk_ext_len_s24]; exact Nat.mod_lt _ (by decide)) := fun p => by
  let t := t_ext_s24 scale M g_cnt w; let B := (List.range t).map (W_block_s24 scale M g_cnt w); have ht_eq : B.length = t := (by simp [B])
  have hW_eq : W_ext scale M g_cnt w = B.flatMap id := (by dsimp [B, t, t_ext_s24]; rw [← Nat.mul_assoc]; exact W_ext_eq_flatMap_W_block_s24 scale M g_cnt w); have hB_pal : ∀ b ∈ B, b ∈ palette_s24 := fun b hb => (by obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb; exact W_block_pal_s24 scale M g_cnt w k)
  have hmod_lt : p % (5 * t) < 5 * B.length := (by rw [ht_eq]; exact Nat.mod_lt _ (by omega)); have hfg := flatMap_id_getElem_5_s24 B (fun b hb => pal_len5_s24 b (hB_pal b hb)) (p % (5 * t)) hmod_lt; have hm1 : p = ((p / (5 * t)) * t) * 5 + p % (5 * t) := (by have := (Nat.div_add_mod p (5 * t)).symm; rwa [show 5 * t * (p / (5 * t)) = ((p / (5 * t)) * t) * 5 by ac_rfl] at this)
  have hdiv5 : (p % (5 * t)) / 5 = (p / 5) % t := by
    have hd : p / 5 = (p % (5 * t)) / 5 + (p / (5 * t)) * t := by
      conv => lhs; rw [hm1, Nat.add_comm, Nat.add_mul_div_right _ _ (by decide : 0 < 5)]
    have hlt_t : (p % (5 * t)) / 5 < t := (Nat.div_lt_iff_lt_mul (by decide : 0 < 5)).mpr (by rw [Nat.mul_comm]; exact Nat.mod_lt _ (by omega)); rw [hd, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_t]
  have hmod5 : (p % (5 * t)) % 5 = p % 5 := by
    have : p % 5 = (p % (5 * t)) % 5 := by conv => lhs; rw [hm1, Nat.add_comm, Nat.add_mul_mod_self_right]
    exact this.symm
  have hBelem : B[(p / 5) % t]'(by rw [ht_eq]; exact Nat.mod_lt _ ht_ge) = blk_ext_s24 scale M g_cnt w (p / 5) := (by simp [B, blk_ext_s24, t]); simp only [hW_eq] at *; rw [hfg]; simp only [hdiv5, hmod5, hBelem]
private theorem W_ext_segAt_blk0_s24 (scale M g_cnt w : Nat) (ht_ge : 1 ≤ t_ext_s24 scale M g_cnt w) (k : Nat) : segAt_s24 (W_ext scale M g_cnt w) (5 * t_ext_s24 scale M g_cnt w) (W_ext_len_5t_s24 scale M g_cnt w) (by omega) (5 * k) 5 = blk_ext_s24 scale M g_cnt w k := by
  have hlenA := blk_ext_len_s24 scale M g_cnt w k; rw [segAt_2blk_s24 _ _ (W_ext_len_5t_s24 scale M g_cnt w) ht_ge (blk_ext_s24 scale M g_cnt w) (blk_ext_len_s24 scale M g_cnt w) (W_ext_bit_s24 scale M g_cnt w ht_ge) (5 * k) 5 (by decide), Nat.mul_div_right _ (by decide), Nat.mul_mod_right, List.drop_zero, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
private theorem W_ext_m3Idx_bound_s24 (scale M g_cnt w : Nat) (hM : 20 ≤ M) (hscale : 1 ≤ scale) : ∀ u, u < 2 * M ^ 2 → 12 * (g_cnt * (w + 1)) ≤ m3Idx_s24 scale M (g_cnt * (w + 1)) u ∧
      m3Idx_s24 scale M (g_cnt * (w + 1)) u < t_ext_s24 scale M g_cnt w - 1 := fun u hu => by
  have h12 : 12 * (g_cnt * (w + 1)) ≤ m3Idx_s24 scale M (g_cnt * (w + 1)) u := by
    rcases Nat.eq_or_lt_of_le (Nat.zero_le u) with rfl | hu1
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (by simpa [m3Idx_s24, pairStart_s24] using m3Idx_strict_mono_s24 scale M (g_cnt * (w + 1)) hu1)
  have hpn : pairStart_s24 scale M (g_cnt * (w + 1)) (M ^ 2) = t_ext_s24 scale M g_cnt w := (by rw [pairStart_reg2_end_s24]; rfl)
  have hlast : m3Idx_s24 scale M (g_cnt * (w + 1)) u ≤ m3Idx_s24 scale M (g_cnt * (w + 1)) (2 * M ^ 2 - 1) := by
    rcases Nat.eq_or_lt_of_le (by omega : u ≤ 2 * M ^ 2 - 1) with rfl | h
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (m3Idx_strict_mono_s24 scale M (g_cnt * (w + 1)) h)
  have hlt_t : m3Idx_s24 scale M (g_cnt * (w + 1)) (2 * M ^ 2 - 1) < t_ext_s24 scale M g_cnt w - 1 := by
    have hM2_pos : 1 ≤ M ^ 2 := Nat.pow_pos (by omega)
    have hp_last : t_ext_s24 scale M g_cnt w =
        pairStart_s24 scale M (g_cnt * (w + 1)) (M ^ 2 - 1) + pairBlocks_s24 scale M (M ^ 2 - 1) := by
      rw [← hpn, show M ^ 2 = (M ^ 2 - 1) + 1 by omega]; rfl
    dsimp [m3Idx_s24]; rw [if_neg (by omega : (2 * M ^ 2 - 1) % 2 ≠ 0), show (2 * M ^ 2 - 1) / 2 = M ^ 2 - 1 by omega]; unfold pairBlocks_s24 at hp_last; have hO : 1 ≤ scale * (1 + 2 * M + (M ^ 2 - 1) % M) := Nat.le_trans (by decide) (Nat.mul_le_mul hscale (by omega : 1 ≤ 1 + 2 * M + (M ^ 2 - 1) % M))
    rw [show 2 + scale * (2 + 2 * M + (M ^ 2 - 1) / M + (M ^ 2 - 1) % M) =
      1 + scale * (1 + (M ^ 2 - 1) / M) + 1 + scale * (1 + 2 * M + (M ^ 2 - 1) % M) by
        rw [show 2 + 2 * M + (M ^ 2 - 1) / M + (M ^ 2 - 1) % M = (1 + (M ^ 2 - 1) / M) + (1 + 2 * M + (M ^ 2 - 1) % M) by omega, Nat.mul_add]; omega] at hp_last
    omega
  exact ⟨h12, by omega⟩
private theorem W_ext_blk_last_s24 (scale M g_cnt w : Nat) (hM : 20 ≤ M) (hscale : 1 ≤ scale) : blk_ext_s24 scale M g_cnt w (t_ext_s24 scale M g_cnt w - 1) = u0_s24 := by
  have hreg2_ex := reg2_blocks_exact_s24 scale M (by omega); have hM2_pos : 1 ≤ M ^ 2 := Nat.pow_pos (by omega); have ht_ge : 1 ≤ t_ext_s24 scale M g_cnt w := (by unfold t_ext_s24; rw [hreg2_ex]; omega); rw [blk_ext_lt_t_s24 _ _ _ _ _ (by omega)]; unfold W_block_s24
  have ht_12K : 12 * (g_cnt * (w + 1)) ≤ t_ext_s24 scale M g_cnt w - 1 := (by unfold t_ext_s24; rw [hreg2_ex]; omega); simp only [show ¬ (t_ext_s24 scale M g_cnt w - 1 < 4 * (g_cnt * (w + 1))) by omega, show ¬ (t_ext_s24 scale M g_cnt w - 1 < 12 * (g_cnt * (w + 1))) by omega, ↓reduceIte]
  rw [if_neg]; intro h; obtain ⟨u, hu, heq⟩ := List.any_eq_true.mp h; have hm_b := (W_ext_m3Idx_bound_s24 scale M g_cnt w hM hscale u (List.mem_range.mp hu)).2; have := of_decide_eq_true heq; omega
private theorem W_ext_hsync_pin_s24 (scale M g_cnt w L_cut : Nat) (hM : 20 ≤ M) (hscale : 1 ≤ scale) (hw : 2 ≤ w) (hg : 4 * g_cnt ≤ 2 ^ w) (hK_ge : 4 * scale * M < g_cnt * (w + 1)) (hL1 : 20 * (w + 1) ≤ L_cut)
    (ht_ge : 1 ≤ t_ext_s24 scale M g_cnt w) (hLcut5 : L_cut ≤ 5 * t_ext_s24 scale M g_cnt w) (isL : Bool) (s1 s2 off : Nat) (hoff : off + 10 ≤ L_cut) (hwin : cyclicWindow (W_ext scale M g_cnt w) L_cut s1 = cyclicWindow (W_ext scale M g_cnt w) L_cut s2) (hpat : segAt_s24 (W_ext scale M g_cnt w) (5 * t_ext_s24 scale M g_cnt w) (W_ext_len_5t_s24 scale M g_cnt w) (by omega) (s1 + off) 10 =
      if isL then L_sync_s24 else R_sync_s24) : (s1 + off) % (5 * t_ext_s24 scale M g_cnt w) = (s2 + off) % (5 * t_ext_s24 scale M g_cnt w) := by
  let W := W_ext scale M g_cnt w; let K := g_cnt * (w + 1); let t := t_ext_s24 scale M g_cnt w; let blk := blk_ext_s24 scale M g_cnt w; let segAt := segAt_s24 W (5 * t) (W_ext_len_5t_s24 scale M g_cnt w) (by omega); have hW_len : W.length = 5 * t := W_ext_len_5t_s24 scale M g_cnt w
  have hblk_pal : ∀ k, blk k ∈ palette_s24 := blk_ext_pal_s24 scale M g_cnt w; have hblen : ∀ k, (blk k).length = 5 := blk_ext_len_s24 scale M g_cnt w; have hW_bit := W_ext_bit_s24 scale M g_cnt w ht_ge; have hseg_mod : ∀ len a b, a % (5 * t) = b % (5 * t) → segAt a len = segAt b len := fun len a b hab => segAt_mod_s24 W (5 * t) (W_ext_len_5t_s24 scale M g_cnt w) (by omega) len a b hab
  have hseg_win : ∀ off0 len0, off0 + len0 ≤ L_cut → segAt (s1 + off0) len0 = segAt (s2 + off0) len0 := fun off0 len0 hoff0 => segAt_eq_of_cyclicWindow_s24 W (5 * t) L_cut (W_ext_len_5t_s24 scale M g_cnt w) (by omega) hLcut5 s1 s2 off0 len0 hwin hoff0
  have hseg_blk0 : ∀ k, segAt (5 * k) 5 = blk k := W_ext_segAt_blk0_s24 scale M g_cnt w ht_ge; have hblk_lt_t : ∀ k, k < t → blk k = W_block_s24 scale M g_cnt w k := fun k hk => blk_ext_lt_t_s24 scale M g_cnt w k hk; have hblk_last : blk (t - 1) = u0_s24 := W_ext_blk_last_s24 scale M g_cnt w hM hscale; have hreg2_ex := reg2_blocks_exact_s24 scale M (by omega); have hM2_pos : 1 ≤ M ^ 2 := Nat.pow_pos (by omega)
  have hg1 : 1 ≤ g_cnt := Classical.byContradiction (fun h0 => by
    have hg0 : g_cnt = 0 := (by omega)
    subst hg0; simp at hK_ge)
  have hK1 : 1 ≤ K := (by dsimp [K]; exact Nat.mul_pos hg1 (by omega)); have h12Kt : 12 * K + 2 ≤ t := (by dsimp [t, t_ext_s24]; rw [hreg2_ex]; omega); let baseK := if isL then 0 else 4 * K; let cnt := if isL then 2 * g_cnt else 4 * g_cnt; let pat1 := if isL then L_s1_s24 else R_s1_s24; let pat2 := if isL then z5_s24 else o5_s24
  let bit1 := if isL then L_11_s24 else R_11_s24; let bit0 := if isL then L_01_s24 else R_01_s24; let pre0 := if isL then u0_s24 else z5_s24; let pre1 := if isL then z5_s24 else o5_s24; have hpat_2 : segAt (s2 + off) 10 = (if isL then L_sync_s24 else R_sync_s24) := (by rw [← hseg_win off 10 (by omega)]; exact hpat)
  have hpin1 : ∀ p, segAt p 10 = (if isL then L_sync_s24 else R_sync_s24) →
      ∃ g < cnt, p % (5 * t) = 5 * baseK + 10 * g * (w + 1) := fun p hp => by
    dsimp [segAt] at hp; rw [show (10 : Nat) = 5 + 5 by rfl, segAt_add_s24] at hp; have hpA : segAt p 5 = pat1 := (by have := congrArg (List.take 5) hp; cases isL <;> simpa [L_sync_s24, R_sync_s24, pat1, segAt, segAt_s24, show L_s1_s24.length = 5 from rfl, show R_s1_s24.length = 5 from rfl] using this)
    have hpB : segAt (p + 5) 5 = pat2 := (by have := congrArg (List.drop 5) hp; cases isL <;> simpa [L_sync_s24, R_sync_s24, pat2, segAt, segAt_s24, show L_s1_s24.length = 5 from rfl, show R_s1_s24.length = 5 from rfl] using this); dsimp [segAt] at hpA hpB; rw [segAt_2blk_s24 W t hW_len ht_ge blk hblen hW_bit p 5 (by decide)] at hpA
    rw [segAt_2blk_s24 W t hW_len ht_ge blk hblen hW_bit (p + 5) 5 (by decide), show (p + 5) / 5 = p / 5 + 1 by omega, show (p + 5) % 5 = p % 5 by omega] at hpB
    have hres : p % 5 = 0 ∧ blk (p / 5) = pat1 := by
      cases isL
      · have ho5_drop : (blk (p / 5 + 1)).drop (p % 5) = List.replicate (5 - p % 5) true := by
          have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp pal_o5_s24 _ (hblk_pal (p / 5 + 1))) _ (hblk_pal (p / 5 + 2))) (p % 5) (List.mem_range.mpr (Nat.mod_lt p (by decide))); simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h1; exact h1.resolve_left (by simp [pat2] at hpB; simp [hpB])
        have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp pal_R_sync_s24 _ (hblk_pal (p / 5))) _ (hblk_pal (p / 5 + 1))) (p % 5) (List.mem_range.mpr (Nat.mod_lt p (by decide))); simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_false_iff_not, decide_eq_true_eq] at h1; exact h1.resolve_left (by simp [pat1] at hpA; simp [hpA, ho5_drop])
      · have hz5_drop : (blk (p / 5 + 1)).drop (p % 5) = List.replicate (5 - p % 5) false := by
          have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp pal_z5_s24 _ (hblk_pal (p / 5 + 1))) _ (hblk_pal (p / 5 + 2))) (p % 5) (List.mem_range.mpr (Nat.mod_lt p (by decide))); simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h1; exact h1.resolve_left (by simp [pat2] at hpB; simp [hpB])
        have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp pal_L_sync_s24 _ (hblk_pal (p / 5))) _ (hblk_pal (p / 5 + 1))) (p % 5) (List.mem_range.mpr (Nat.mod_lt p (by decide))); simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_false_iff_not, decide_eq_true_eq] at h1; exact h1.resolve_left (by simp [pat1] at hpA; simp [hpA, hz5_drop])
    let k := (p / 5) % t; have hk_lt : k < t := Nat.mod_lt _ ht_ge; have hblk_k : W_block_s24 scale M g_cnt w k = if isL then L_s1_s24 else R_s1_s24 := (by rw [← hblk_lt_t k hk_lt]; dsimp [k, blk, blk_ext_s24]; rw [Nat.mod_mod]; exact hres.2)
    have hk_rng : baseK ≤ k ∧ k < baseK + 2 * cnt * (w + 1) ∧ (k - baseK) % (2 * (w + 1)) = 0 := (by simpa [baseK, cnt, K] using W_block_eq_sync_s24 scale M g_cnt w k isL hblk_k); let g := (k - baseK) / (2 * (w + 1))
    have hg_lt : g < cnt := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * (w + 1))).mpr (by
      have hkr := hk_rng.2.1; rw [show cnt * (2 * (w + 1)) = 2 * cnt * (w + 1) by ac_rfl]; omega)
    have hk_eq : k = baseK + 2 * g * (w + 1) := (by have hdiv : 2 * g * (w + 1) = k - baseK := (by have h := Nat.div_add_mod (k - baseK) (2 * (w + 1)); rw [hk_rng.2.2, Nat.add_zero] at h; dsimp [g]; rw [show 2 * ((k - baseK) / (2 * (w + 1))) * (w + 1) = 2 * (w + 1) * ((k - baseK) / (2 * (w + 1))) by ac_rfl]; exact h); have hkr := hk_rng.1; omega)
    have hp_mod : p % (5 * t) = 5 * k := by
      have hm1 : p = 5 * (p / 5) + p % 5 := (Nat.div_add_mod p 5).symm; rw [hres.1, Nat.add_zero] at hm1; have hm2 : p / 5 = (p / 5 / t) * t + k := (by rw [Nat.mul_comm]; exact (Nat.div_add_mod (p / 5) t).symm); rw [hm2, Nat.mul_add, show 5 * ((p / 5 / t) * t) = (p / 5 / t) * (5 * t) by ac_rfl, Nat.add_comm _ (5 * k)] at hm1; have hmod := congrArg (· % (5 * t)) hm1; dsimp only at hmod
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : 5 * k < 5 * t)] at hmod; exact hmod
    exact ⟨g, hg_lt, by rw [hp_mod, hk_eq, Nat.mul_add, Nat.mul_assoc 2 g, ← Nat.mul_assoc 5 2, show 5 * 2 = 10 from rfl, ← Nat.mul_assoc 10 g]⟩
  obtain ⟨g1, hg1_, hp1⟩ := hpin1 (s1 + off) (by simpa [segAt, W, t] using hpat); obtain ⟨g2, hg2, hp2⟩ := hpin1 (s2 + off) hpat_2
  have hbits_g : ∀ (base : Nat), base + 10 * (w + 1) ≤ L_cut → ∀ u1 u2, u1 < cnt → u2 < cnt → (s1 + base) % (5 * t) = 5 * baseK + 10 * u1 * (w + 1) →
      (s2 + base) % (5 * t) = 5 * baseK + 10 * u2 * (w + 1) → u1 = u2 := fun base hb1 u1 u2 hu1 hu2 hpu1 hpu2 => by
    have hcnt2 : cnt ≤ 4 * g_cnt := (by dsimp [cnt]; split <;> omega); apply list_nat_eq_of_bits_s24 w u1 u2 (by omega) (by omega); intro c hc
    have hseg_c := hseg_win (base + 10 * (c + 1)) 5 (by omega)
    have hval : ∀ s u, u < cnt → (s + base) % (5 * t) = 5 * baseK + 10 * u * (w + 1) →
        segAt (s + (base + 10 * (c + 1))) 5 = if (u / 2 ^ c) % 2 = 1 then bit1 else bit0 := fun s u hu hpu => by
      have heq_p : (s + (base + 10 * (c + 1))) % (5 * t) = (5 * (baseK + 2 * u * (w + 1) + 2 * (c + 1))) % (5 * t) := by
        have hadd := Nat.add_mod (s + base) (10 * (c + 1)) (5 * t); rw [hpu] at hadd; rw [← Nat.add_assoc, hadd, Nat.add_mod_mod]
        exact congrArg (· % (5 * t)) (by
          rw [Nat.mul_add 5, Nat.mul_add 5, show 5 * (2 * u * (w + 1)) = 10 * u * (w + 1) by rw [Nat.mul_assoc 2 u, ← Nat.mul_assoc 5 2, show 5 * 2 = 10 from rfl, ← Nat.mul_assoc 10 u], show 5 * (2 * (c + 1)) = 10 * (c + 1) by rw [← Nat.mul_assoc 5 2]])
      rw [hseg_mod 5 _ _ heq_p, hseg_blk0]; cases isL
      · dsimp [cnt, baseK, bit1, bit0] at hu hpu ⊢; have huc8 : 2 * u * (w + 1) + 2 * (c + 1) < 8 * K := (by have h1 : (u + 1) * (2 * (w + 1)) ≤ (4 * g_cnt) * (2 * (w + 1)) := Nat.mul_le_mul_right _ (by omega); rw [Nat.add_mul, Nat.one_mul, show (4 * g_cnt) * (2 * (w + 1)) = 8 * K by dsimp [K]; rw [show (8 : Nat) = 4 * 2 from rfl]; ac_rfl] at h1; have : u * (2 * (w + 1)) = 2 * u * (w + 1) := (by ac_rfl); omega)
        have hidx_t : 4 * K + 2 * u * (w + 1) + 2 * (c + 1) < t := (by dsimp [t, t_ext_s24]; rw [hreg2_ex]; omega); rw [hblk_lt_t _ hidx_t]; unfold W_block_s24; dsimp
        rw [show 4 * (g_cnt * (w + 1)) = 4 * K from rfl, show 12 * (g_cnt * (w + 1)) = 12 * K from rfl, if_neg (by omega), if_pos (by omega),
            show 4 * K + 2 * u * (w + 1) + 2 * (c + 1) - 4 * K = u * (2 * (w + 1)) + 2 * (c + 1) by
              rw [Nat.add_assoc (4 * K), Nat.add_sub_cancel_left]; ac_rfl,
            Nat.mul_comm u, Nat.mul_add_div (by omega), (Nat.div_eq_of_lt (by omega : 2 * (c + 1) < 2 * (w + 1))), Nat.add_zero,
            Nat.mul_add_mod, (Nat.mod_eq_of_lt (by omega : 2 * (c + 1) < 2 * (w + 1)))]
        simp [show (2 * (c + 1)) % 2 = 0 by omega, show (2 * (c + 1)) ≠ 0 by omega, show (2 * (c + 1)) / 2 - 1 = c by omega]
      · dsimp [cnt, baseK, bit1, bit0] at hu hpu ⊢; have huc4 : 2 * u * (w + 1) + 2 * (c + 1) < 4 * K := (by have h1 : (u + 1) * (2 * (w + 1)) ≤ (2 * g_cnt) * (2 * (w + 1)) := Nat.mul_le_mul_right _ (by omega); rw [Nat.add_mul, Nat.one_mul, show (2 * g_cnt) * (2 * (w + 1)) = 4 * K by dsimp [K]; rw [show (4 : Nat) = 2 * 2 from rfl]; ac_rfl] at h1; have : u * (2 * (w + 1)) = 2 * u * (w + 1) := (by ac_rfl); omega)
        have hidx_t : 0 + 2 * u * (w + 1) + 2 * (c + 1) < t := (by dsimp [t, t_ext_s24]; rw [hreg2_ex]; omega); rw [hblk_lt_t _ hidx_t]; unfold W_block_s24; dsimp
        rw [show 4 * (g_cnt * (w + 1)) = 4 * K from rfl, if_pos (by omega), show 0 + 2 * u * (w + 1) + 2 * (c + 1) = u * (2 * (w + 1)) + 2 * (c + 1) by ac_rfl, Nat.mul_comm u, Nat.mul_add_div (by omega), (Nat.div_eq_of_lt (by omega : 2 * (c + 1) < 2 * (w + 1))), Nat.add_zero, Nat.mul_add_mod, (Nat.mod_eq_of_lt (by omega : 2 * (c + 1) < 2 * (w + 1)))]
        simp [show (2 * (c + 1)) % 2 = 0 by omega, show (2 * (c + 1)) ≠ 0 by omega, show (2 * (c + 1)) / 2 - 1 = c by omega]
    rw [hval s1 u1 hu1 hpu1, hval s2 u2 hu2 hpu2] at hseg_c; by_cases h1 : (u1 / 2 ^ c) % 2 = 1 <;> by_cases h2 : (u2 / 2 ^ c) % 2 = 1 <;> simp [h1, h2] at hseg_c ⊢
    · exact absurd hseg_c (by cases isL <;> decide)
    · exact absurd hseg_c (by cases isL <;> decide)
    · have := Nat.mod_lt (u1 / 2 ^ c) (by decide : 0 < 2); have := Nat.mod_lt (u2 / 2 ^ c) (by decide : 0 < 2); omega
  by_cases hoff_fit : off + 10 * (w + 1) ≤ L_cut
  · rw [hp1, hp2, hbits_g off hoff_fit g1 g2 hg1_ hg2 hp1 hp2]
  · have hpre := hseg_win (off - 5) 5 (by omega)
    have hpred_val : ∀ s g, g < cnt → (s + off) % (5 * t) = 5 * baseK + 10 * g * (w + 1) →
        segAt (s + (off - 5)) 5 = if g = 0 then pre0 else pre1 := fun s g hg hpg => by
      have h5g : ∀ g0, 1 ≤ g0 → 5 ≤ 10 * g0 * (w + 1) := fun g0 hg0 => (by have : 1 * (10 * (w + 1)) ≤ g0 * (10 * (w + 1)) := Nat.mul_le_mul_right _ hg0; have h1 : g0 * (10 * (w + 1)) = 10 * g0 * (w + 1) := (by ac_rfl); omega); cases isL
      · dsimp [cnt, baseK, pre0, pre1] at hg hpg ⊢; have hgc8 : 2 * g * (w + 1) ≤ 8 * K := (by have : g * (2 * (w + 1)) ≤ (4 * g_cnt) * (2 * (w + 1)) := Nat.mul_le_mul_right _ (by omega); rw [show (4 * g_cnt) * (2 * (w + 1)) = 8 * K by dsimp [K]; rw [show (8 : Nat) = 4 * 2 from rfl]; ac_rfl] at this; have h1 : g * (2 * (w + 1)) = 2 * g * (w + 1) := (by ac_rfl); omega); by_cases hg0 : g = 0
        · subst hg0; have h4K1 : 1 ≤ 4 * K := (by omega); have h4Kt : 4 * K < t := (by omega)
          have heq_p : (s + (off - 5)) % (5 * t) = (5 * (4 * K - 1)) % (5 * t) := mod_cancel_s24 (5 * t) _ _ 5 (by omega) (by
            rw [show s + (off - 5) + 5 = s + off by omega, hpg, show 10 * 0 * (w + 1) = 0 from by simp, Nat.add_zero, show 5 * (4 * K - 1) + 5 = 5 * (4 * K) by omega, Nat.mod_eq_of_lt (by omega)])
          rw [hseg_mod 5 _ _ heq_p, hseg_blk0, hblk_lt_t _ (by omega)]; unfold W_block_s24; dsimp; rw [show 4 * (g_cnt * (w + 1)) = 4 * K from rfl]
          have h4Km : 4 * K - 1 = (2 * g_cnt - 1) * (2 * (w + 1)) + (2 * (w + 1) - 1) := by
            have hsub : (2 * g_cnt - 1) * (2 * (w + 1)) = 4 * K - 2 * (w + 1) := (by rw [Nat.mul_sub_right_distrib, Nat.one_mul, show (2 * g_cnt) * (2 * (w + 1)) = 4 * K by dsimp [K]; rw [show (4 : Nat) = 2 * 2 from rfl]; ac_rfl])
            have : 2 * (w + 1) ≤ 4 * K := (by have h1 : (2 * g_cnt) * (2 * (w + 1)) = 4 * K := (by dsimp [K]; rw [show (4 : Nat) = 2 * 2 from rfl]; ac_rfl); have h2 := Nat.mul_le_mul_right (2 * (w + 1)) (by omega : 1 ≤ 2 * g_cnt); omega); rw [hsub]; omega
          rw [if_pos (by omega), h4Km, Nat.mul_comm (2 * g_cnt - 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 2 * (w + 1) - 1 < 2 * (w + 1))]; simp [show (2 * (w + 1) - 1) % 2 = 1 by omega]
        · have h5p := h5g g (by omega); have hgw : 1 ≤ g * (w + 1) := Nat.mul_le_mul (by omega : 1 ≤ g) (by omega : 1 ≤ w + 1); have hidx_t : 4 * K + 2 * g * (w + 1) - 1 < t := (by dsimp [t, t_ext_s24]; rw [hreg2_ex]; omega)
          have hlt5 : 5 * (4 * K) + 10 * g * (w + 1) < 5 * t := (by have : 10 * g * (w + 1) = 5 * (2 * g * (w + 1)) := (by rw [← Nat.mul_assoc, show (10 : Nat) = 5 * 2 from rfl, Nat.mul_assoc 5 2, Nat.mul_assoc 5]); dsimp [t, t_ext_s24]; rw [hreg2_ex]; omega)
          have heq_p : (s + (off - 5)) % (5 * t) = (5 * (4 * K + 2 * g * (w + 1) - 1)) % (5 * t) := mod_cancel_s24 (5 * t) _ _ 5 (by omega) (by
            have hle1 : 1 ≤ 4 * K + 2 * g * (w + 1) := (by omega)
            rw [show s + (off - 5) + 5 = s + off by omega, hpg,
                show 5 * (4 * K + 2 * g * (w + 1) - 1) + 5 = 5 * (4 * K) + 10 * g * (w + 1) by
                  rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_add, show 5 * (2 * g * (w + 1)) = 10 * g * (w + 1) by rw [Nat.mul_assoc 2 g, ← Nat.mul_assoc 5 2, show 5 * 2 = 10 from rfl, ← Nat.mul_assoc 10 g]]; omega,
                Nat.mod_eq_of_lt hlt5])
          rw [hseg_mod 5 _ _ heq_p, hseg_blk0, hblk_lt_t _ hidx_t, if_neg hg0]; unfold W_block_s24; dsimp; rw [show 4 * (g_cnt * (w + 1)) = 4 * K from rfl, show 12 * (g_cnt * (w + 1)) = 12 * K from rfl]; have hsub : (g - 1) * (2 * (w + 1)) = 2 * g * (w + 1) - 2 * (w + 1) := (by rw [Nat.mul_sub_right_distrib, Nat.one_mul, show g * (2 * (w + 1)) = 2 * g * (w + 1) by ac_rfl])
          have h2w_le : 2 * (w + 1) ≤ 2 * g * (w + 1) := (by have h := Nat.mul_le_mul_right (2 * (w + 1)) (by omega : 1 ≤ g); rwa [Nat.one_mul, show g * (2 * (w + 1)) = 2 * g * (w + 1) by ac_rfl] at h)
          rw [if_neg (by omega), if_pos (by omega), show 4 * K + 2 * g * (w + 1) - 1 - 4 * K = (g - 1) * (2 * (w + 1)) + (2 * (w + 1) - 1) by rw [hsub]; omega, Nat.mul_comm (g - 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 2 * (w + 1) - 1 < 2 * (w + 1))]; simp [show (2 * (w + 1) - 1) % 2 = 1 by omega]
      · dsimp [cnt, baseK, pre0, pre1] at hg hpg ⊢; have hgc4 : 2 * g * (w + 1) ≤ 4 * K := (by have : g * (2 * (w + 1)) ≤ (2 * g_cnt) * (2 * (w + 1)) := Nat.mul_le_mul_right _ (by omega); rw [show (2 * g_cnt) * (2 * (w + 1)) = 4 * K by dsimp [K]; rw [show (4 : Nat) = 2 * 2 from rfl]; ac_rfl] at this; have h1 : g * (2 * (w + 1)) = 2 * g * (w + 1) := (by ac_rfl); omega); by_cases hg0 : g = 0
        · subst hg0
          have heq_p : (s + (off - 5)) % (5 * t) = (5 * (t - 1)) % (5 * t) := mod_cancel_s24 (5 * t) _ _ 5 (by omega) (by
            rw [show s + (off - 5) + 5 = s + off by omega, hpg, show 5 * (t - 1) + 5 = 5 * t by omega, Nat.mod_self]; simp)
          rw [hseg_mod 5 _ _ heq_p, hseg_blk0, hblk_last]; simp
        · have h5p := h5g g (by omega); have hgw : 1 ≤ g * (w + 1) := Nat.mul_le_mul (by omega : 1 ≤ g) (by omega : 1 ≤ w + 1); have hidx_t : 0 + 2 * g * (w + 1) - 1 < t := (by dsimp [t, t_ext_s24]; rw [hreg2_ex]; omega)
          have hlt5 : 5 * 0 + 10 * g * (w + 1) < 5 * t := (by have : 10 * g * (w + 1) = 5 * (2 * g * (w + 1)) := (by rw [← Nat.mul_assoc, show (10 : Nat) = 5 * 2 from rfl, Nat.mul_assoc 5 2, Nat.mul_assoc 5]); dsimp [t, t_ext_s24]; rw [hreg2_ex]; omega)
          have heq_p : (s + (off - 5)) % (5 * t) = (5 * (0 + 2 * g * (w + 1) - 1)) % (5 * t) := mod_cancel_s24 (5 * t) _ _ 5 (by omega) (by
            have hle1 : 1 ≤ 2 * g * (w + 1) := Nat.mul_le_mul (by omega : 1 ≤ 2 * g) (by omega : 1 ≤ w + 1)
            rw [show s + (off - 5) + 5 = s + off by omega, hpg,
                show 5 * (0 + 2 * g * (w + 1) - 1) + 5 = 5 * 0 + 10 * g * (w + 1) by
                  rw [Nat.zero_add, Nat.mul_sub_left_distrib, Nat.mul_one, show 5 * (2 * g * (w + 1)) = 10 * g * (w + 1) by rw [Nat.mul_assoc 2 g, ← Nat.mul_assoc 5 2, show 5 * 2 = 10 from rfl, ← Nat.mul_assoc 10 g]]; omega,
                Nat.mod_eq_of_lt hlt5])
          rw [hseg_mod 5 _ _ heq_p, hseg_blk0, hblk_lt_t _ hidx_t, if_neg hg0]; unfold W_block_s24; dsimp; rw [show 4 * (g_cnt * (w + 1)) = 4 * K from rfl]; have hsub : (g - 1) * (2 * (w + 1)) = 2 * g * (w + 1) - 2 * (w + 1) := (by rw [Nat.mul_sub_right_distrib, Nat.one_mul, show g * (2 * (w + 1)) = 2 * g * (w + 1) by ac_rfl])
          have h2w_le : 2 * (w + 1) ≤ 2 * g * (w + 1) := (by have h := Nat.mul_le_mul_right (2 * (w + 1)) (by omega : 1 ≤ g); rwa [Nat.one_mul, show g * (2 * (w + 1)) = 2 * g * (w + 1) by ac_rfl] at h); rw [if_pos (by omega), show 0 + 2 * g * (w + 1) - 1 = (g - 1) * (2 * (w + 1)) + (2 * (w + 1) - 1) by rw [hsub]; omega, Nat.mul_comm (g - 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 2 * (w + 1) - 1 < 2 * (w + 1))]
          simp [show (2 * (w + 1) - 1) % 2 = 1 by omega]
    rw [hpred_val s1 g1 hg1_ hp1, hpred_val s2 g2 hg2 hp2] at hpre; by_cases hg10 : g1 = 0 <;> by_cases hg20 : g2 = 0 <;> simp [hg10, hg20] at hpre
    · rw [hp1, hp2, hg10, hg20]
    · exact absurd hpre (by cases isL <;> decide)
    · exact absurd hpre (by cases isL <;> decide)
    · have hlt_5t : ∀ g0, g0 < cnt → 5 * baseK + 10 * g0 * (w + 1) < 5 * t := fun g0 hg0 => by
        cases isL <;> dsimp [cnt] at hg0 <;> dsimp [baseK, t, t_ext_s24] <;> rw [hreg2_ex]
        · have : g0 * (10 * (w + 1)) ≤ (4 * g_cnt) * (10 * (w + 1)) := Nat.mul_le_mul_right _ (by omega); have h1 : g0 * (10 * (w + 1)) = 10 * g0 * (w + 1) := (by ac_rfl); have h2 : (4 * g_cnt) * (10 * (w + 1)) = 40 * K := (by dsimp [K]; rw [show (40 : Nat) = 4 * 10 from rfl]; ac_rfl); omega
        · have : g0 * (10 * (w + 1)) ≤ (2 * g_cnt) * (10 * (w + 1)) := Nat.mul_le_mul_right _ (by omega); have h1 : g0 * (10 * (w + 1)) = 10 * g0 * (w + 1) := (by ac_rfl); have h2 : (2 * g_cnt) * (10 * (w + 1)) = 20 * K := (by dsimp [K]; rw [show (20 : Nat) = 2 * 10 from rfl]; ac_rfl); omega
      have h10w_lt_off : 10 * (w + 1) ≤ off := (by omega); have hg1_pos : 1 ≤ g1 := (by omega); have hg2_pos : 1 ≤ g2 := (by omega)
      have hbase1 := mod_cancel_s24 (5 * t) (s1 + (off - 10 * (w + 1))) (5 * baseK + 10 * (g1 - 1) * (w + 1)) (10 * (w + 1)) (by omega) (by
        rw [show s1 + (off - 10 * (w + 1)) + 10 * (w + 1) = s1 + off by omega,
            show 5 * baseK + 10 * (g1 - 1) * (w + 1) + 10 * (w + 1) = 5 * baseK + 10 * g1 * (w + 1) by
              rw [Nat.add_assoc, ← Nat.add_mul (10 * (g1 - 1)) 10 (w + 1), show 10 * (g1 - 1) + 10 = 10 * g1 by omega],
            hp1, Nat.mod_eq_of_lt (hlt_5t g1 hg1_)])
      have hbase2 := mod_cancel_s24 (5 * t) (s2 + (off - 10 * (w + 1))) (5 * baseK + 10 * (g2 - 1) * (w + 1)) (10 * (w + 1)) (by omega) (by
        rw [show s2 + (off - 10 * (w + 1)) + 10 * (w + 1) = s2 + off by omega,
            show 5 * baseK + 10 * (g2 - 1) * (w + 1) + 10 * (w + 1) = 5 * baseK + 10 * g2 * (w + 1) by
              rw [Nat.add_assoc, ← Nat.add_mul (10 * (g2 - 1)) 10 (w + 1), show 10 * (g2 - 1) + 10 = 10 * g2 by omega],
            hp2, Nat.mod_eq_of_lt (hlt_5t g2 hg2)])
      rw [Nat.mod_eq_of_lt (hlt_5t (g1 - 1) (by omega))] at hbase1; rw [Nat.mod_eq_of_lt (hlt_5t (g2 - 1) (by omega))] at hbase2; have hg_eq := hbits_g (off - 10 * (w + 1)) (by omega) (g1 - 1) (g2 - 1) (by omega) (by omega) hbase1 hbase2; rw [hp1, hp2, show g1 = g2 by omega]
private theorem W_ext_ho5_only_R_s24 (scale M g_cnt w q : Nat) : blk_ext_s24 scale M g_cnt w q = o5_s24 → 4 * (g_cnt * (w + 1)) ≤ q % t_ext_s24 scale M g_cnt w ∧ q % t_ext_s24 scale M g_cnt w < 12 * (g_cnt * (w + 1)) ∧
      ((q % t_ext_s24 scale M g_cnt w) - 4 * (g_cnt * (w + 1))) % 2 = 1 := fun hqo => by
  let K := g_cnt * (w + 1); let t := t_ext_s24 scale M g_cnt w; change 4 * K ≤ q % t ∧ q % t < 12 * K ∧ (q % t - 4 * K) % 2 = 1; have hbq : blk_ext_s24 scale M g_cnt w q = W_block_s24 scale M g_cnt w (q % t) := rfl; rw [hbq] at hqo; unfold W_block_s24 at hqo; dsimp at hqo
  rw [show 4 * (g_cnt * (w + 1)) = 4 * K from rfl, show 12 * (g_cnt * (w + 1)) = 12 * K from rfl] at hqo; by_cases h1 : q % t < 4 * K <;> simp only [h1, ↓reduceIte] at hqo
  · by_cases hodd : q % t % (2 * (w + 1)) % 2 = 1
    · rw [if_pos hodd] at hqo; exact absurd hqo (by decide)
    · rw [if_neg hodd] at hqo; by_cases hz : q % t % (2 * (w + 1)) = 0
      · rw [if_pos hz] at hqo; exact absurd hqo (by decide)
      · rw [if_neg hz] at hqo; split at hqo <;> exact absurd hqo (by decide)
  · by_cases h2 : q % t < 12 * K <;> simp only [h2, ↓reduceIte] at hqo
    · by_cases ho1 : (q % t - 4 * K) % (2 * (w + 1)) % 2 = 1
      · have hd := Nat.div_add_mod (q % t - 4 * K) (2 * (w + 1)); rw [show 2 * (w + 1) * ((q % t - 4 * K) / (2 * (w + 1))) = 2 * ((w + 1) * ((q % t - 4 * K) / (2 * (w + 1)))) by ac_rfl] at hd; exact ⟨by omega, h2, by omega⟩
      · by_cases ho0 : (q % t - 4 * K) % (2 * (w + 1)) = 0
        · simp only [ho1, ho0, ↓reduceIte] at hqo; exact absurd hqo (by decide)
        · simp only [ho1, ho0, ↓reduceIte] at hqo; split at hqo <;> exact absurd hqo (by decide)
    · split at hqo <;> exact absurd hqo (by decide)
private theorem W_ext_hm3_only_reg2_s24 (scale M g_cnt w q : Nat) : blk_ext_s24 scale M g_cnt w q = m3_s24 → 12 * (g_cnt * (w + 1)) ≤ q % t_ext_s24 scale M g_cnt w ∧
      ∃ u < 2 * M ^ 2, q % t_ext_s24 scale M g_cnt w = m3Idx_s24 scale M (g_cnt * (w + 1)) u := fun hqm => by
  let K := g_cnt * (w + 1); let t := t_ext_s24 scale M g_cnt w; change 12 * K ≤ q % t ∧ ∃ u < 2 * M ^ 2, q % t = m3Idx_s24 scale M K u; have hbq : blk_ext_s24 scale M g_cnt w q = W_block_s24 scale M g_cnt w (q % t) := rfl; rw [hbq] at hqm; unfold W_block_s24 at hqm; dsimp at hqm
  rw [show 4 * (g_cnt * (w + 1)) = 4 * K from rfl, show 12 * (g_cnt * (w + 1)) = 12 * K from rfl] at hqm; by_cases h1 : q % t < 4 * K <;> simp only [h1, ↓reduceIte] at hqm
  · by_cases hodd : q % t % (2 * (w + 1)) % 2 = 1
    · rw [if_pos hodd] at hqm; exact absurd hqm (by decide)
    · rw [if_neg hodd] at hqm; by_cases hz : q % t % (2 * (w + 1)) = 0
      · rw [if_pos hz] at hqm; exact absurd hqm (by decide)
      · rw [if_neg hz] at hqm; split at hqm <;> exact absurd hqm (by decide)
  · by_cases h2 : q % t < 12 * K <;> simp only [h2, ↓reduceIte] at hqm
    · by_cases hodd : (q % t - 4 * K) % (2 * (w + 1)) % 2 = 1
      · rw [if_pos hodd] at hqm; exact absurd hqm (by decide)
      · rw [if_neg hodd] at hqm; by_cases hz : (q % t - 4 * K) % (2 * (w + 1)) = 0
        · rw [if_pos hz] at hqm; exact absurd hqm (by decide)
        · rw [if_neg hz] at hqm; split at hqm <;> exact absurd hqm (by decide)
    · by_cases ha : (List.range (2 * M ^ 2)).any (fun u => decide (q % t = m3Idx_s24 scale M K u)) = true
      · obtain ⟨u, hu, heq⟩ := List.any_eq_true.mp ha; exact ⟨by omega, u, List.mem_range.mp hu, of_decide_eq_true heq⟩
      · rw [if_neg ha] at hqm; exact absurd hqm (by decide)
private theorem W_ext_hblk_R_even_next_s24 (scale M g_cnt w q : Nat) (ht_ge : 1 ≤ t_ext_s24 scale M g_cnt w) (h12K : 12 * (g_cnt * (w + 1)) ≤ t_ext_s24 scale M g_cnt w) : (blk_ext_s24 scale M g_cnt w q = R_s1_s24 ∨ blk_ext_s24 scale M g_cnt w q = R_01_s24 ∨ blk_ext_s24 scale M g_cnt w q = R_11_s24) →
    blk_ext_s24 scale M g_cnt w (q + 1) = o5_s24 := fun hqr => by
  let K := g_cnt * (w + 1); let t := t_ext_s24 scale M g_cnt w; have hk_lt : q % t < t := Nat.mod_lt _ ht_ge; have hbq : blk_ext_s24 scale M g_cnt w q = W_block_s24 scale M g_cnt w (q % t) := rfl; rw [hbq] at hqr; unfold W_block_s24 at hqr; dsimp at hqr; rw [show 4 * (g_cnt * (w + 1)) = 4 * K from rfl, show 12 * (g_cnt * (w + 1)) = 12 * K from rfl] at hqr
  have hev : 4 * K ≤ q % t ∧ q % t < 12 * K ∧ (q % t - 4 * K) % 2 = 0 := by
    by_cases h1 : q % t < 4 * K <;> simp only [h1, ↓reduceIte] at hqr
    · by_cases hodd : q % t % (2 * (w + 1)) % 2 = 1
      · rw [if_pos hodd] at hqr; rcases hqr with h | h | h <;> exact absurd h (by decide)
      · rw [if_neg hodd] at hqr; by_cases hz : q % t % (2 * (w + 1)) = 0
        · rw [if_pos hz] at hqr; rcases hqr with h | h | h <;> exact absurd h (by decide)
        · rw [if_neg hz] at hqr; split at hqr <;> rcases hqr with h | h | h <;> exact absurd h (by decide)
    · by_cases h2 : q % t < 12 * K <;> simp only [h2, ↓reduceIte] at hqr
      · by_cases ho1 : (q % t - 4 * K) % (2 * (w + 1)) % 2 = 1
        · rw [if_pos ho1] at hqr; rcases hqr with h | h | h <;> exact absurd h (by decide)
        · have hd := Nat.div_add_mod (q % t - 4 * K) (2 * (w + 1)); rw [show 2 * (w + 1) * ((q % t - 4 * K) / (2 * (w + 1))) = 2 * ((w + 1) * ((q % t - 4 * K) / (2 * (w + 1)))) by ac_rfl] at hd; exact ⟨by omega, h2, by omega⟩
      · split at hqr <;> rcases hqr with h | h | h <;> exact absurd h (by decide)
  have hlt1 : q % t + 1 < 12 * K := (by have hK42 : 4 * K = 2 * (2 * K) := (by omega); have hK12 : 12 * K = 2 * (6 * K) := (by omega); dsimp [K, t] at hev ⊢; omega); have hm1 : (q + 1) % t = q % t + 1 := (by rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < t), Nat.mod_eq_of_lt (by omega)]); change W_block_s24 scale M g_cnt w ((q + 1) % t) = o5_s24
  rw [hm1]; unfold W_block_s24; dsimp; rw [show 4 * (g_cnt * (w + 1)) = 4 * K from rfl, show 12 * (g_cnt * (w + 1)) = 12 * K from rfl, if_neg (by omega), if_pos hlt1]; have hev_mod : (q % t - 4 * K) % (2 * (w + 1)) % 2 = 0 := (by have hd := Nat.div_add_mod (q % t - 4 * K) (2 * (w + 1)); rw [show 2 * (w + 1) * ((q % t - 4 * K) / (2 * (w + 1))) = 2 * ((w + 1) * ((q % t - 4 * K) / (2 * (w + 1)))) by ac_rfl] at hd; omega)
  have hltw : (q % t - 4 * K) % (2 * (w + 1)) + 1 < 2 * (w + 1) := (by have := Nat.mod_lt (q % t - 4 * K) (by omega : 0 < 2 * (w + 1)); omega); have ho_succ : (q % t + 1 - 4 * K) % (2 * (w + 1)) % 2 = 1 := (by rw [show q % t + 1 - 4 * K = (q % t - 4 * K) + 1 by omega, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * (w + 1)), Nat.mod_eq_of_lt hltw]; omega)
  have ho_succ2 : (q % t + 1 - 4 * K) % 2 = 1 := (by omega); simp [ho_succ, ho_succ2]
private theorem W_ext_ho9_pin_s24 (scale M g_cnt w : Nat) (hM : 20 ≤ M) (hscale : 1 ≤ scale) (hK_ge : 4 * scale * M < g_cnt * (w + 1)) (ht_ge : 1 ≤ t_ext_s24 scale M g_cnt w) (p : Nat) (hp : segAt_s24 (W_ext scale M g_cnt w) (5 * t_ext_s24 scale M g_cnt w) (W_ext_len_5t_s24 scale M g_cnt w) (by omega) p 11 = o9_z2_s24) : p % (5 * t_ext_s24 scale M g_cnt w) = 60 * (g_cnt * (w + 1)) - 6 := by
  let _ := hscale; let W := W_ext scale M g_cnt w; let K := g_cnt * (w + 1); let t := t_ext_s24 scale M g_cnt w; let blk := blk_ext_s24 scale M g_cnt w; let segAt := segAt_s24 W (5 * t) (W_ext_len_5t_s24 scale M g_cnt w) (by omega)
  have hW_len : W.length = 5 * t := W_ext_len_5t_s24 scale M g_cnt w; have hblk_pal := blk_ext_pal_s24 scale M g_cnt w; have hblen := blk_ext_len_s24 scale M g_cnt w; have hW_bit := W_ext_bit_s24 scale M g_cnt w ht_ge; have hblk_lt_t := blk_ext_lt_t_s24 scale M g_cnt w; have hreg2_ex := reg2_blocks_exact_s24 scale M (by omega); have hM2_pos : 1 ≤ M ^ 2 := Nat.pow_pos (by omega)
  have hg1 : 1 ≤ g_cnt := Classical.byContradiction (fun h0 => by
    have hg0 : g_cnt = 0 := (by omega)
    subst hg0; simp at hK_ge)
  have ht12K : 12 * K + 2 ≤ t := (by dsimp [t, t_ext_s24]; rw [hreg2_ex]; omega); change p % (5 * t) = 60 * K - 6
  have h4o5 : segAt (p + 4) 5 = o5_s24 := (by have h1 : ((segAt p 11).drop 4).take 5 = segAt (p + 4) 5 := (by dsimp [segAt]; rw [show (11 : Nat) = 4 + (5 + 2) by rfl, segAt_add_s24, segAt_add_s24 _ _ _ _ (p + 4) 5 2]; simp [segAt_s24]); have hp' : segAt p 11 = o9_z2_s24 := hp; rw [hp'] at h1; simpa [o9_z2_s24, o5_s24] using h1.symm)
  dsimp [segAt] at hp; rw [segAt_3blk_s24 W t hW_len ht_ge blk hblen hW_bit p 11 (by decide)] at hp
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp pal_o9_z2_s24
    _ (hblk_pal (p / 5))) _ (hblk_pal (p / 5 + 1))) _ (hblk_pal (p / 5 + 2))) (p % 5) (List.mem_range.mpr (Nat.mod_lt p (by decide)))
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_false_iff_not, decide_eq_true_eq] at h1; rcases h1.resolve_left (by simpa [List.append_assoc] using hp) with h12 | ⟨ho5, hC⟩
  · cases h12 with
    | inl h12A =>
      have h1 := W_ext_ho5_only_R_s24 scale M g_cnt w (p / 5 + 1) h12A.1.2; have h2 := (W_ext_hm3_only_reg2_s24 scale M g_cnt w (p / 5 + 2) h12A.2).1; change 4 * K ≤ (p / 5 + 1) % t ∧ (p / 5 + 1) % t < 12 * K ∧ ((p / 5 + 1) % t - 4 * K) % 2 = 1 at h1; change 12 * K ≤ (p / 5 + 2) % t at h2; have ht_pos : 0 < t := ht_ge
      have hkp1 : (p / 5 + 1) % t = 12 * K - 1 := by
        have heq_m : (p / 5 + 2) % t = ((p / 5 + 1) % t + 1) % t := (by rw [show p / 5 + 2 = (p / 5 + 1) + 1 by omega, Nat.add_mod (p / 5 + 1) 1, Nat.mod_eq_of_lt (by omega : 1 < t)]); by_cases hw : (p / 5 + 1) % t + 1 < t
        · rw [Nat.mod_eq_of_lt hw] at heq_m; omega
        · have := Nat.mod_lt (p / 5 + 1) ht_pos; rw [show (p / 5 + 1) % t + 1 = t by omega, Nat.mod_self] at heq_m; omega
      have hkp : (p / 5) % t = 12 * K - 2 := by
        have hm1 : (p / 5 + 1) % t = ((p / 5) % t + 1) % t := (by rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < t)]); by_cases hw1 : (p / 5) % t + 1 < t
        · rw [Nat.mod_eq_of_lt hw1] at hm1; omega
        · have := Nat.mod_lt (p / 5) ht_pos; rw [show (p / 5) % t + 1 = t by omega, Nat.mod_self] at hm1; omega
      have hm1 : p = 5 * (p / 5) + p % 5 := (Nat.div_add_mod p 5).symm; rw [h12A.1.1] at hm1; have hm2 : p / 5 = (p / 5 / t) * t + (p / 5) % t := (by rw [Nat.mul_comm]; exact (Nat.div_add_mod (p / 5) t).symm); rw [hm2, hkp, Nat.mul_add, show 5 * ((p / 5 / t) * t) = (p / 5 / t) * (5 * t) by ac_rfl, Nat.add_assoc, show 5 * (12 * K - 2) + 4 = 60 * K - 6 by omega] at hm1
      rw [hm1, Nat.add_comm _ (60 * K - 6), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    | inr h12B =>
      have h1 := W_ext_ho5_only_R_s24 scale M g_cnt w (p / 5) h12B.2; dsimp [segAt] at h4o5; rw [segAt_2blk_s24 W t hW_len ht_ge blk hblen hW_bit (p + 4) 5 (by decide), show (p + 4) / 5 = p / 5 + 1 by omega, show (p + 4) % 5 = 0 by rw [Nat.add_mod, h12B.1], List.drop_zero, List.take_append_of_le_length (by rw [hblen]; exact Nat.le_refl _), List.take_of_length_le (by rw [hblen]; exact Nat.le_refl _)] at h4o5
      have h2 := W_ext_ho5_only_R_s24 scale M g_cnt w (p / 5 + 1) h4o5; change 4 * K ≤ (p / 5) % t ∧ (p / 5) % t < 12 * K ∧ ((p / 5) % t - 4 * K) % 2 = 1 at h1; change 4 * K ≤ (p / 5 + 1) % t ∧ (p / 5 + 1) % t < 12 * K ∧ ((p / 5 + 1) % t - 4 * K) % 2 = 1 at h2; rw [show (p / 5 + 1) % t = (p / 5) % t + 1 by rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < t), Nat.mod_eq_of_lt (by omega)]] at h2; omega
  · have h1 := W_ext_ho5_only_R_s24 scale M g_cnt w (p / 5 + 1) ho5; change 4 * K ≤ (p / 5 + 1) % t ∧ (p / 5 + 1) % t < 12 * K ∧ ((p / 5 + 1) % t - 4 * K) % 2 = 1 at h1
    have hm2 : (p / 5 + 2) % t = (p / 5 + 1) % t + 1 := (by rw [show p / 5 + 2 = (p / 5 + 1) + 1 by omega, Nat.add_mod (p / 5 + 1) 1, Nat.mod_eq_of_lt (by omega : 1 < t), Nat.mod_eq_of_lt (by omega)]); have h2_le : 4 * K ≤ (p / 5 + 2) % t ∧ (p / 5 + 2) % t ≤ 12 * K := (by omega)
    have hne_L : blk (p / 5 + 2) ≠ L_s1_s24 ∧ blk (p / 5 + 2) ≠ L_01_s24 := by
      have hblk2 : blk (p / 5 + 2) = W_block_s24 scale M g_cnt w ((p / 5 + 2) % t) := rfl; rw [hblk2]; unfold W_block_s24; dsimp; rw [show 4 * (g_cnt * (w + 1)) = 4 * K from rfl, show 12 * (g_cnt * (w + 1)) = 12 * K from rfl]; by_cases h12 : (p / 5 + 2) % t = 12 * K
      · rw [if_neg (by omega), if_neg (by omega)]; split <;> exact ⟨by decide, by decide⟩
      · rw [if_neg (by omega), if_pos (by omega)]; by_cases ho1 : ((p / 5 + 2) % t - 4 * K) % (2 * (w + 1)) % 2 = 1
        · rw [if_pos ho1]; exact ⟨by decide, by decide⟩
        · rw [if_neg ho1]; by_cases ho0 : ((p / 5 + 2) % t - 4 * K) % (2 * (w + 1)) = 0
          · rw [if_pos ho0]; exact ⟨by decide, by decide⟩
          · rw [if_neg ho0]; split <;> exact ⟨by decide, by decide⟩
    rcases hC with hc | hc
    · exact absurd hc hne_L.1
    · exact absurd hc hne_L.2
private theorem W_ext_hfm3_pin_s24 (scale M g_cnt w : Nat) (hM : 20 ≤ M) (hscale : 1 ≤ scale) (hK_ge : 4 * scale * M < g_cnt * (w + 1)) (ht_ge : 1 ≤ t_ext_s24 scale M g_cnt w) (p : Nat) (hp : segAt_s24 (W_ext scale M g_cnt w) (5 * t_ext_s24 scale M g_cnt w) (W_ext_len_5t_s24 scale M g_cnt w) (by omega) p 6 = fm3_s24) :
    ∃ u, 1 ≤ u ∧ u < 2 * M ^ 2 ∧ p % (5 * t_ext_s24 scale M g_cnt w) = 5 * m3Idx_s24 scale M (g_cnt * (w + 1)) u - 1 := by
  let W := W_ext scale M g_cnt w; let K := g_cnt * (w + 1); let t := t_ext_s24 scale M g_cnt w; let blk := blk_ext_s24 scale M g_cnt w; have hW_len : W.length = 5 * t := W_ext_len_5t_s24 scale M g_cnt w; have hblk_pal := blk_ext_pal_s24 scale M g_cnt w; have hblen := blk_ext_len_s24 scale M g_cnt w
  have hW_bit := W_ext_bit_s24 scale M g_cnt w ht_ge; have hreg2_ex := reg2_blocks_exact_s24 scale M (by omega); have hM2_pos : 1 ≤ M ^ 2 := Nat.pow_pos (by omega)
  have hg1 : 1 ≤ g_cnt := Classical.byContradiction (fun h0 => by
    have hg0 : g_cnt = 0 := (by omega)
    subst hg0; simp at hK_ge)
  have h12Kt : 12 * K ≤ t := (by dsimp [t, t_ext_s24]; rw [hreg2_ex]; omega); change ∃ u, 1 ≤ u ∧ u < 2 * M ^ 2 ∧ p % (5 * t) = 5 * m3Idx_s24 scale M K u - 1; rw [segAt_2blk_s24 W t hW_len ht_ge blk hblen hW_bit p 6 (by decide)] at hp
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp pal_fm3_s24
    _ (hblk_pal (p / 5))) _ (hblk_pal (p / 5 + 1))) (p % 5) (List.mem_range.mpr (Nat.mod_lt p (by decide)))
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_false_iff_not, decide_eq_true_eq] at h1; rcases h1.resolve_left (by simp [hp]) with ⟨⟨hr4, hm3⟩, hno5⟩ | ⟨hR, hno5B⟩
  · obtain ⟨_, u, hu, hkp1⟩ := W_ext_hm3_only_reg2_s24 scale M g_cnt w (p / 5 + 1) hm3; change (p / 5 + 1) % t = m3Idx_s24 scale M K u at hkp1
    have hu1 : 1 ≤ u := Classical.byContradiction fun h0 => by
      have hu0 : u = 0 := (by omega); subst hu0; rw [show m3Idx_s24 scale M K 0 = 12 * K from rfl] at hkp1; have ht_pos : 0 < t := ht_ge
      have hkp : (p / 5) % t = 12 * K - 1 := by
        have hm1 : (p / 5 + 1) % t = ((p / 5) % t + 1) % t := (by rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < t)]); rw [hkp1] at hm1; by_cases hw : (p / 5) % t + 1 < t
        · rw [Nat.mod_eq_of_lt hw] at hm1; omega
        · have : (p / 5) % t + 1 = t := by have := Nat.mod_lt (p / 5) ht_pos; omega
          rw [this, Nat.mod_self] at hm1; omega
      have ho5 : blk (p / 5) = o5_s24 := by
        have hbq : blk (p / 5) = W_block_s24 scale M g_cnt w ((p / 5) % t) := rfl; rw [hbq, hkp]; unfold W_block_s24; dsimp; rw [show 4 * (g_cnt * (w + 1)) = 4 * K from rfl, show 12 * (g_cnt * (w + 1)) = 12 * K from rfl]
        have hsub : (4 * g_cnt - 1) * (2 * (w + 1)) = 8 * K - 2 * (w + 1) := (by rw [Nat.mul_sub_right_distrib, Nat.one_mul, show (4 * g_cnt) * (2 * (w + 1)) = 8 * K by dsimp [K]; rw [show (8 : Nat) = 4 * 2 from rfl]; ac_rfl])
        have hle2 : 2 * (w + 1) ≤ 8 * K := (by have := Nat.mul_le_mul_right (2 * (w + 1)) (by omega : 1 ≤ 4 * g_cnt); have h1 : (4 * g_cnt) * (2 * (w + 1)) = 8 * K := (by dsimp [K]; rw [show (8 : Nat) = 4 * 2 from rfl]; ac_rfl); omega)
        rw [if_neg (by omega), if_pos (by omega), show 12 * K - 1 - 4 * K = (4 * g_cnt - 1) * (2 * (w + 1)) + (2 * (w + 1) - 1) by rw [hsub]; omega, Nat.mul_comm (4 * g_cnt - 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 2 * (w + 1) - 1 < 2 * (w + 1))]; simp [show (2 * (w + 1) - 1) % 2 = 1 by omega]
      exact hno5 ho5
    have hb := W_ext_m3Idx_bound_s24 scale M g_cnt w hM hscale u hu; change 12 * K ≤ m3Idx_s24 scale M K u ∧ m3Idx_s24 scale M K u < t - 1 at hb; have ht_pos : 0 < t := ht_ge
    have hkp : (p / 5) % t = m3Idx_s24 scale M K u - 1 := by
      have hm1 : m3Idx_s24 scale M K u = ((p / 5) % t + 1) % t := (by rw [← hkp1, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < t)]); by_cases hw : (p / 5) % t + 1 < t
      · rw [Nat.mod_eq_of_lt hw] at hm1; omega
      · have : (p / 5) % t + 1 = t := by have := Nat.mod_lt (p / 5) ht_pos; omega
        rw [this, Nat.mod_self] at hm1; omega
    have hm1 : p = 5 * (p / 5) + p % 5 := (Nat.div_add_mod p 5).symm; rw [hr4] at hm1; have hm2 : p / 5 = (p / 5 / t) * t + (p / 5) % t := (by rw [Nat.mul_comm]; exact (Nat.div_add_mod (p / 5) t).symm); rw [hm2, hkp, Nat.mul_add, show 5 * ((p / 5 / t) * t) = (p / 5 / t) * (5 * t) by ac_rfl, Nat.add_assoc, show 5 * (m3Idx_s24 scale M K u - 1) + 4 = 5 * m3Idx_s24 scale M K u - 1 by omega] at hm1
    exact ⟨u, hu1, hu, by rw [hm1, Nat.add_comm _ (5 * m3Idx_s24 scale M K u - 1), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]⟩
  · rcases hR with (h | h) | h
    · exact absurd (W_ext_hblk_R_even_next_s24 scale M g_cnt w (p / 5) ht_ge h12Kt (Or.inl h)) hno5B
    · exact absurd (W_ext_hblk_R_even_next_s24 scale M g_cnt w (p / 5) ht_ge h12Kt (Or.inr (Or.inl h))) hno5B
    · exact absurd (W_ext_hblk_R_even_next_s24 scale M g_cnt w (p / 5) ht_ge h12Kt (Or.inr (Or.inr h))) hno5B
private theorem W_ext_hfm3_at_idx_s24 (scale M g_cnt w : Nat) (hM : 20 ≤ M) (hscale : 1 ≤ scale) (ht_ge : 1 ≤ t_ext_s24 scale M g_cnt w) (u : Nat) (hu1 : 1 ≤ u) (hu : u < 2 * M ^ 2) : segAt_s24 (W_ext scale M g_cnt w) (5 * t_ext_s24 scale M g_cnt w) (W_ext_len_5t_s24 scale M g_cnt w) (by omega) (5 * m3Idx_s24 scale M (g_cnt * (w + 1)) u - 1) 6 = fm3_s24 := by
  let W := W_ext scale M g_cnt w; let K := g_cnt * (w + 1); let t := t_ext_s24 scale M g_cnt w; let blk := blk_ext_s24 scale M g_cnt w; change segAt_s24 W (5 * t) (W_ext_len_5t_s24 scale M g_cnt w) (by omega) (5 * m3Idx_s24 scale M K u - 1) 6 = fm3_s24; have hb := W_ext_m3Idx_bound_s24 scale M g_cnt w hM hscale u hu
  change 12 * K ≤ m3Idx_s24 scale M K u ∧ m3Idx_s24 scale M K u < t - 1 at hb; have h12 : 12 * K + 1 ≤ m3Idx_s24 scale M K u := Nat.succ_le_of_lt (by simpa [m3Idx_s24, pairStart_s24] using m3Idx_strict_mono_s24 scale M K hu1)
  have hm3 : blk (m3Idx_s24 scale M K u) = m3_s24 := (by dsimp [blk]; rw [blk_ext_lt_t_s24 scale M g_cnt w (m3Idx_s24 scale M K u) (by omega)]; unfold W_block_s24; dsimp; rw [show 4 * (g_cnt * (w + 1)) = 4 * K from rfl, show 12 * (g_cnt * (w + 1)) = 12 * K from rfl, if_neg (by omega), if_neg (by omega), if_pos (List.any_eq_true.mpr ⟨u, List.mem_range.mpr hu, decide_eq_true rfl⟩)])
  have hprev : blk (m3Idx_s24 scale M K u - 1) = u0_s24 := by
    dsimp [blk]; rw [blk_ext_lt_t_s24 scale M g_cnt w (m3Idx_s24 scale M K u - 1) (by omega)]; unfold W_block_s24; dsimp; rw [show 4 * (g_cnt * (w + 1)) = 4 * K from rfl, show 12 * (g_cnt * (w + 1)) = 12 * K from rfl, if_neg (by omega), if_neg (by omega), if_neg]
    intro ha; obtain ⟨v, _, heqv⟩ := List.any_eq_true.mp ha; have heq := of_decide_eq_true heqv; rw [show g_cnt * (w + 1) = K from rfl] at heq; rcases Nat.lt_trichotomy v u with hlt | rfl | hgt
    · rcases Nat.eq_or_lt_of_le (by omega : v + 1 ≤ u) with rfl | hlt'
      · rw [m3Idx_step_s24] at heq; have hs1 : 1 ≤ scale * (1 + v / 2 / M) := Nat.succ_le_of_lt (Nat.mul_pos hscale (Nat.add_pos_left Nat.zero_lt_one _)); have hs2 : 1 ≤ scale * (1 + 2 * M + v / 2 % M) := Nat.succ_le_of_lt (Nat.mul_pos hscale (Nat.add_pos_left (Nat.add_pos_left Nat.zero_lt_one _) _)); by_cases hpar : v % 2 = 0
        · rw [if_pos hpar] at heq; omega
        · rw [if_neg hpar] at heq; omega
      · have hm_lt := m3Idx_strict_mono_s24 scale M K hlt'; have hm_st : m3Idx_s24 scale M K v + 1 ≤ m3Idx_s24 scale M K (v + 1) := (by rw [m3Idx_step_s24]; exact Nat.le_add_right _ _); omega
    · omega
    · have hm_gt := m3Idx_strict_mono_s24 scale M K hgt; omega
  rw [segAt_2blk_s24 W t (W_ext_len_5t_s24 scale M g_cnt w) ht_ge blk (blk_ext_len_s24 scale M g_cnt w) (W_ext_bit_s24 scale M g_cnt w ht_ge) _ 6 (by decide), show (5 * m3Idx_s24 scale M K u - 1) / 5 = m3Idx_s24 scale M K u - 1 by omega, show (5 * m3Idx_s24 scale M K u - 1) % 5 = 4 by omega, show m3Idx_s24 scale M K u - 1 + 1 = m3Idx_s24 scale M K u by omega, hprev, hm3]; decide
private theorem W_ext_reg2_q1_s24 (scale M g_cnt w s1 : Nat) (hM : 20 ≤ M) (hscale : 1 ≤ scale) (hK_ge : 4 * scale * M < g_cnt * (w + 1)) (ht_ge : 1 ≤ t_ext_s24 scale M g_cnt w) (hs1 : 60 * (g_cnt * (w + 1)) - 5 ≤ s1) (hs1_hi : s1 < 5 * t_ext_s24 scale M g_cnt w - (45 * (scale * M) + 10)) : ∃ q1, 1 ≤ q1 ∧ q1 ≤ 2 * M ^ 2 - 3 ∧
      s1 ≤ 5 * m3Idx_s24 scale M (g_cnt * (w + 1)) q1 - 1 ∧ (∀ u, 1 ≤ u → s1 ≤ 5 * m3Idx_s24 scale M (g_cnt * (w + 1)) u - 1 → q1 ≤ u) ∧ (5 * m3Idx_s24 scale M (g_cnt * (w + 1)) (q1 + 2) - 1) - s1 ≤ 35 * (scale * M) + 15 := by
  let K := g_cnt * (w + 1); let t := t_ext_s24 scale M g_cnt w; let sm := scale * M; have hm3Idx_bound := W_ext_m3Idx_bound_s24 scale M g_cnt w hM hscale; have hreg2_ex := reg2_blocks_exact_s24 scale M (by omega); have hM2_pos : 1 ≤ M ^ 2 := Nat.pow_pos (by omega)
  have hK1 : 1 ≤ K := (by dsimp [K]; have := Nat.mul_le_mul hscale hM; omega); have hK_sm : 4 * sm < K := (by dsimp [sm, K]; rw [← Nat.mul_assoc 4 scale M]; exact hK_ge); have hsm : 20 ≤ sm := Nat.le_trans (by decide) (Nat.mul_le_mul hscale hM); have h2M2 : 4 ≤ 2 * M ^ 2 := (by have : 20 * 20 ≤ M ^ 2 := (by rw [Nat.pow_two]; exact Nat.mul_le_mul hM hM); omega)
  have hlast3 : s1 < 5 * m3Idx_s24 scale M K (2 * M ^ 2 - 3) - 1 := by
    have hs1' := m3Idx_step_s24 scale M K (2 * M ^ 2 - 3); have hs2' := m3Idx_step_s24 scale M K (2 * M ^ 2 - 2); have hpn : pairStart_s24 scale M K (M ^ 2) = t := (by rw [pairStart_reg2_end_s24]; rfl)
    have hm_last : m3Idx_s24 scale M K (2 * M ^ 2 - 1) = t - 1 - scale * (1 + 2 * M + (M ^ 2 - 1) % M) := by
      have hp_last : t = pairStart_s24 scale M K (M ^ 2 - 1) + pairBlocks_s24 scale M (M ^ 2 - 1) := (by rw [← hpn, show M ^ 2 = (M ^ 2 - 1) + 1 by omega]; rfl); unfold pairBlocks_s24 at hp_last; dsimp [m3Idx_s24]; simp only [show (2 * M ^ 2 - 1) % 2 ≠ 0 by omega, ↓reduceIte, show (2 * M ^ 2 - 1) / 2 = M ^ 2 - 1 by omega]
      rw [show 2 + scale * (2 + 2 * M + (M ^ 2 - 1) / M + (M ^ 2 - 1) % M) =
        1 + scale * (1 + (M ^ 2 - 1) / M) + 1 + scale * (1 + 2 * M + (M ^ 2 - 1) % M) by
          rw [show 2 + 2 * M + (M ^ 2 - 1) / M + (M ^ 2 - 1) % M = (1 + (M ^ 2 - 1) / M) + (1 + 2 * M + (M ^ 2 - 1) % M) by omega, Nat.mul_add]; omega] at hp_last
      omega
    have hm_le_last := Nat.le_of_lt (m3Idx_strict_mono_s24 scale M K (show 2 * M ^ 2 - 3 < 2 * M ^ 2 - 1 by omega)); have hq1 : ((2 * M ^ 2 - 3) / 2) / M < M := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [← Nat.pow_two]; omega)
    have hq2 : ((2 * M ^ 2 - 2) / 2) / M < M := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [← Nat.pow_two]; omega); have hr1 : ((2 * M ^ 2 - 3) / 2) % M < M := Nat.mod_lt _ (by omega); have hr2 : ((2 * M ^ 2 - 2) / 2) % M < M := Nat.mod_lt _ (by omega)
    have hlast_O : scale * (1 + 2 * M + (M ^ 2 - 1) % M) ≤ 3 * sm := (by have h := Nat.mul_le_mul_left scale (by have := Nat.mod_lt (M ^ 2 - 1) (by omega : 0 < M); omega : 1 + 2 * M + (M ^ 2 - 1) % M ≤ 3 * M); rwa [show scale * (3 * M) = 3 * sm by dsimp [sm]; ac_rfl] at h)
    have hgap_b : m3Idx_s24 scale M K (2 * M ^ 2 - 1) - m3Idx_s24 scale M K (2 * M ^ 2 - 3) ≤ 2 + 4 * sm := by
      rw [show (2 * M ^ 2 - 3) + 1 = 2 * M ^ 2 - 2 by omega, if_neg (by omega : ¬ (2 * M ^ 2 - 3) % 2 = 0)] at hs1'; rw [show (2 * M ^ 2 - 2) + 1 = 2 * M ^ 2 - 1 by omega, if_pos (by omega : (2 * M ^ 2 - 2) % 2 = 0)] at hs2'; have hb1 := Nat.mul_le_mul_left scale (by omega : 1 + 2 * M + ((2 * M ^ 2 - 3) / 2) % M ≤ 3 * M); have hb2 := Nat.mul_le_mul_left scale (by omega : 1 + ((2 * M ^ 2 - 2) / 2) / M ≤ M)
      rw [show scale * (3 * M) = 3 * sm by dsimp [sm]; ac_rfl] at hb1; change scale * (1 + ((2 * M ^ 2 - 2) / 2) / M) ≤ sm at hb2; omega
    have hlast_ge : 12 * K ≤ m3Idx_s24 scale M K (2 * M ^ 2 - 3) := (hm3Idx_bound (2 * M ^ 2 - 3) (by omega)).1; omega
  let ok := fun u => 1 ≤ u ∧ s1 ≤ 5 * m3Idx_s24 scale M K u - 1; have hex : ∃ u, ok u := ⟨2 * M ^ 2 - 3, by omega, by omega⟩; obtain ⟨q1, hq1_spec, hq1_min⟩ := min_nat_of_exists_s24 ok hex; have hq1_le : q1 ≤ 2 * M ^ 2 - 3 := Classical.byContradiction (fun hgt => hq1_min (2 * M ^ 2 - 3) (by omega) ⟨by omega, by omega⟩)
  have hbq0 := hm3Idx_bound q1 (by omega); have hbq1 := hm3Idx_bound (q1 + 1) (by omega); have hbq2 := hm3Idx_bound (q1 + 2) (by omega); have hm01 := Nat.le_of_lt (m3Idx_strict_mono_s24 scale M K (show q1 < q1 + 1 by omega)); have hm12 := Nat.le_of_lt (m3Idx_strict_mono_s24 scale M K (show q1 + 1 < q1 + 2 by omega))
  have hq1_le35 : (5 * m3Idx_s24 scale M K (q1 + 2) - 1) - s1 ≤ 35 * sm + 15 := by
    have hfirst : 5 * m3Idx_s24 scale M K q1 - 1 - s1 ≤ 15 * sm + 5 := by
      by_cases h1 : q1 = 1
      · rw [h1]; have hs0 := m3Idx_step_s24 scale M K 0; rw [show m3Idx_s24 scale M K 0 = 12 * K from rfl, show (0 : Nat) + 1 = 1 from rfl] at hs0; rw [if_pos rfl] at hs0; simp only [Nat.zero_div, Nat.add_zero, Nat.mul_one] at hs0; have hm_s1 : scale ≤ sm := (by have h := Nat.mul_le_mul_left scale (by omega : 1 ≤ M); rwa [Nat.mul_one] at h); omega
      · have hs_prev : 5 * m3Idx_s24 scale M K (q1 - 1) - 1 < s1 :=
          Classical.byContradiction (fun hge => hq1_min (q1 - 1) (by omega) ⟨by omega, by omega⟩)
        have hstep := m3Idx_step_s24 scale M K (q1 - 1); rw [show q1 - 1 + 1 = q1 by omega] at hstep; have hq_lt : ((q1 - 1) / 2) / M < M := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [← Nat.pow_two]; omega); have hm_lt : ((q1 - 1) / 2) % M < M := Nat.mod_lt _ (by omega)
        have hgap : m3Idx_s24 scale M K q1 - m3Idx_s24 scale M K (q1 - 1) ≤ 1 + 3 * sm := by
          by_cases hpar : (q1 - 1) % 2 = 0
          · rw [if_pos hpar] at hstep; have hm := Nat.mul_le_mul_left scale (by omega : 1 + ((q1 - 1) / 2) / M ≤ 3 * M); rw [show scale * (3 * M) = 3 * sm by dsimp [sm]; ac_rfl] at hm; omega
          · rw [if_neg hpar] at hstep; have hm := Nat.mul_le_mul_left scale (by omega : 1 + 2 * M + ((q1 - 1) / 2) % M ≤ 3 * M); rw [show scale * (3 * M) = 3 * sm by dsimp [sm]; ac_rfl] at hm; omega
        have hm_le := Nat.le_of_lt (m3Idx_strict_mono_s24 scale M K (show q1 - 1 < q1 by omega)); omega
    have hs1' := m3Idx_step_s24 scale M K q1; have hs2' := m3Idx_step_s24 scale M K (q1 + 1); rw [show (q1 + 1) + 1 = q1 + 2 by omega] at hs2'; have hq_lt1 : (q1 / 2) / M < M := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [← Nat.pow_two]; omega)
    have hm_lt1 : (q1 / 2) % M < M := Nat.mod_lt _ (by omega); have hq_lt2 : ((q1 + 1) / 2) / M < M := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [← Nat.pow_two]; omega); have hm_lt2 : ((q1 + 1) / 2) % M < M := Nat.mod_lt _ (by omega)
    have hgap2 : m3Idx_s24 scale M K (q1 + 2) - m3Idx_s24 scale M K q1 ≤ 2 + 4 * sm := by
      rw [hs2', hs1']; by_cases hev : q1 % 2 = 0
      · rw [if_pos hev, if_neg (by omega : ¬ (q1 + 1) % 2 = 0)]; have hg1 := Nat.mul_le_mul_left scale (by omega : 1 + (q1 / 2) / M ≤ M); have hg2 := Nat.mul_le_mul_left scale (by omega : 1 + 2 * M + ((q1 + 1) / 2) % M ≤ 3 * M); rw [show scale * (3 * M) = 3 * sm by dsimp [sm]; ac_rfl] at hg2; change scale * (1 + (q1 / 2) / M) ≤ sm at hg1; omega
      · rw [if_neg hev, if_pos (by omega : (q1 + 1) % 2 = 0)]; have hg1 := Nat.mul_le_mul_left scale (by omega : 1 + 2 * M + (q1 / 2) % M ≤ 3 * M); have hg2 := Nat.mul_le_mul_left scale (by omega : 1 + ((q1 + 1) / 2) / M ≤ M); rw [show scale * (3 * M) = 3 * sm by dsimp [sm]; ac_rfl] at hg1; change scale * (1 + ((q1 + 1) / 2) / M) ≤ sm at hg2; omega
    omega
  exact ⟨q1, hq1_spec.1, hq1_le, hq1_spec.2,
    fun u hu1 hsu => Classical.byContradiction (fun hlt => hq1_min u (by omega) ⟨hu1, hsu⟩), hq1_le35⟩
private theorem W_ext_reg2_nowrap_s24 (scale M g_cnt w s2 oa ob ua ub : Nat) (hM : 20 ≤ M) (hscale : 1 ≤ scale) (hK_ge : 4 * scale * M < g_cnt * (w + 1)) (ht_ge : 1 ≤ t_ext_s24 scale M g_cnt w) (hlt : oa < ob) (hdiff_lt : ob - oa < 60 * (g_cnt * (w + 1)))
    (hua : ua < 2 * M ^ 2) (hub : ub < 2 * M ^ 2) (hpa : (s2 + oa) % (5 * t_ext_s24 scale M g_cnt w) = 5 * m3Idx_s24 scale M (g_cnt * (w + 1)) ua - 1) (hpb : (s2 + ob) % (5 * t_ext_s24 scale M g_cnt w) = 5 * m3Idx_s24 scale M (g_cnt * (w + 1)) ub - 1) : ua < ub ∧ ob - oa = 5 * (m3Idx_s24 scale M (g_cnt * (w + 1)) ub - m3Idx_s24 scale M (g_cnt * (w + 1)) ua) := by
  let K := g_cnt * (w + 1); let t := t_ext_s24 scale M g_cnt w; have _ := hK_ge; have hreg2_ex := reg2_blocks_exact_s24 scale M (by omega); have hK1 : 1 ≤ K := (by dsimp [K]; have := Nat.mul_le_mul hscale hM; omega)
  have ht12K : 12 * K + 2 ≤ t := (by dsimp [t, t_ext_s24]; rw [hreg2_ex]; omega); have hm3Idx_bound := W_ext_m3Idx_bound_s24 scale M g_cnt w hM hscale; have hadd_mod : ((s2 + oa) % (5 * t) + (ob - oa)) % (5 * t) = (s2 + ob) % (5 * t) := (by rw [show s2 + ob = (s2 + oa) + (ob - oa) by omega, Nat.add_mod (s2 + oa), Nat.mod_eq_of_lt (by omega : ob - oa < 5 * t)])
  rw [show t_ext_s24 scale M g_cnt w = t from rfl, show g_cnt * (w + 1) = K from rfl] at hpa hpb; rw [hpa, hpb] at hadd_mod; have hma := hm3Idx_bound ua hua; have hmb := hm3Idx_bound ub hub; change 12 * K ≤ m3Idx_s24 scale M K ua ∧ m3Idx_s24 scale M K ua < t - 1 at hma; change 12 * K ≤ m3Idx_s24 scale M K ub ∧ m3Idx_s24 scale M K ub < t - 1 at hmb
  have hsum_lt : (5 * m3Idx_s24 scale M K ua - 1) + (ob - oa) < 5 * t := Classical.byContradiction (fun hge => by
    have hge' : 5 * t ≤ (5 * m3Idx_s24 scale M K ua - 1) + (ob - oa) := (by omega); have hsub_lt : (5 * m3Idx_s24 scale M K ua - 1) + (ob - oa) - 5 * t < 5 * t := (by omega)
    have hmod_sub : ((5 * m3Idx_s24 scale M K ua - 1) + (ob - oa)) % (5 * t) =
        (5 * m3Idx_s24 scale M K ua - 1) + (ob - oa) - 5 * t := by rw [Nat.mod_eq_sub_mod hge', Nat.mod_eq_of_lt hsub_lt]
    rw [hmod_sub] at hadd_mod; omega)
  rw [Nat.mod_eq_of_lt hsum_lt] at hadd_mod
  have hult : ua < ub := Classical.byContradiction (fun hge =>
    (Nat.eq_or_lt_of_le (by omega : ub ≤ ua)).elim (fun he => by subst he; omega) (fun hgt => absurd (m3Idx_strict_mono_s24 scale M K hgt) (by omega)))
  change ua < ub ∧ ob - oa = 5 * (m3Idx_s24 scale M K ub - m3Idx_s24 scale M K ua); exact ⟨hult, by omega⟩
private theorem W_ext_reg2_pin3_s24 (scale M g_cnt w L_cut s1 s2 q : Nat) (hM : 20 ≤ M) (hscale : 1 ≤ scale) (hK_ge : 4 * scale * M < g_cnt * (w + 1)) (ht_ge : 1 ≤ t_ext_s24 scale M g_cnt w) (hLcut5 : L_cut ≤ 5 * t_ext_s24 scale M g_cnt w) (hwin : cyclicWindow (W_ext scale M g_cnt w) L_cut s1 = cyclicWindow (W_ext scale M g_cnt w) L_cut s2)
    (hq1 : 1 ≤ q) (hq2 : q < 2 * M ^ 2) (hle : 5 * m3Idx_s24 scale M (g_cnt * (w + 1)) q - 1 - s1 + 6 ≤ L_cut) (hs1q : s1 ≤ 5 * m3Idx_s24 scale M (g_cnt * (w + 1)) q - 1) : ∃ u, 1 ≤ u ∧ u < 2 * M ^ 2 ∧ (s2 + (5 * m3Idx_s24 scale M (g_cnt * (w + 1)) q - 1 - s1)) % (5 * t_ext_s24 scale M g_cnt w) = 5 * m3Idx_s24 scale M (g_cnt * (w + 1)) u - 1 := by
  have hfm : segAt_s24 (W_ext scale M g_cnt w) (5 * t_ext_s24 scale M g_cnt w) (W_ext_len_5t_s24 scale M g_cnt w) (by omega)
      (s2 + (5 * m3Idx_s24 scale M (g_cnt * (w + 1)) q - 1 - s1)) 6 = fm3_s24 := by
    rw [← segAt_eq_of_cyclicWindow_s24 (W_ext scale M g_cnt w) (5 * t_ext_s24 scale M g_cnt w) L_cut (W_ext_len_5t_s24 scale M g_cnt w) (by omega) hLcut5 s1 s2 _ 6 hwin hle, show s1 + (5 * m3Idx_s24 scale M (g_cnt * (w + 1)) q - 1 - s1) = 5 * m3Idx_s24 scale M (g_cnt * (w + 1)) q - 1 by omega]; exact W_ext_hfm3_at_idx_s24 scale M g_cnt w hM hscale ht_ge q hq1 hq2
  exact W_ext_hfm3_pin_s24 scale M g_cnt w hM hscale hK_ge ht_ge _ hfm
private theorem W_ext_reg2_consec_s24 (scale M g_cnt w L_cut s1 s2 qa oa ob ua ub : Nat) (hM : 20 ≤ M) (hscale : 1 ≤ scale) (hK_ge : 4 * scale * M < g_cnt * (w + 1)) (ht_ge : 1 ≤ t_ext_s24 scale M g_cnt w) (hLcut5 : L_cut ≤ 5 * t_ext_s24 scale M g_cnt w) (hwin : cyclicWindow (W_ext scale M g_cnt w) L_cut s1 = cyclicWindow (W_ext scale M g_cnt w) L_cut s2)
    (hqa : qa + 1 < 2 * M ^ 2) (hoa_eq : oa = 5 * m3Idx_s24 scale M (g_cnt * (w + 1)) qa - 1 - s1) (hob_eq : ob = 5 * m3Idx_s24 scale M (g_cnt * (w + 1)) (qa + 1) - 1 - s1) (hs1_lt : s1 + ob < 5 * t_ext_s24 scale M g_cnt w) (hob : ob + 6 ≤ L_cut) (hlt : oa < ob) (hdiff_lt : ob - oa < 60 * (g_cnt * (w + 1)))
    (hua : ua < 2 * M ^ 2) (hub : ub < 2 * M ^ 2) (hpa : (s2 + oa) % (5 * t_ext_s24 scale M g_cnt w) = 5 * m3Idx_s24 scale M (g_cnt * (w + 1)) ua - 1) (hpb : (s2 + ob) % (5 * t_ext_s24 scale M g_cnt w) = 5 * m3Idx_s24 scale M (g_cnt * (w + 1)) ub - 1) : ub = ua + 1 := by
  let K := g_cnt * (w + 1); let t := t_ext_s24 scale M g_cnt w; have hm3Idx_bound := W_ext_m3Idx_bound_s24 scale M g_cnt w hM hscale; have hfm3_pin := W_ext_hfm3_pin_s24 scale M g_cnt w hM hscale hK_ge ht_ge; have hfm3_at_idx := W_ext_hfm3_at_idx_s24 scale M g_cnt w hM hscale ht_ge
  obtain ⟨hult, hdiff⟩ := W_ext_reg2_nowrap_s24 scale M g_cnt w s2 oa ob ua ub hM hscale hK_ge ht_ge hlt hdiff_lt hua hub hpa hpb; change (s2 + oa) % (5 * t) = 5 * m3Idx_s24 scale M K ua - 1 at hpa; change ob - oa = 5 * (m3Idx_s24 scale M K ub - m3Idx_s24 scale M K ua) at hdiff
  exact Classical.byContradiction (fun hne => by
    let ox := oa + 5 * (m3Idx_s24 scale M K (ua + 1) - m3Idx_s24 scale M K ua); have hlt1 := m3Idx_strict_mono_s24 scale M K (show ua < ua + 1 by omega); have hlt2 := m3Idx_strict_mono_s24 scale M K (by omega : ua + 1 < ub); have hma := hm3Idx_bound ua hua; have hm1b := hm3Idx_bound (ua + 1) (by omega); have hmb := hm3Idx_bound ub hub
    have hfb := hm3Idx_bound (qa + 1) hqa; change 12 * K ≤ m3Idx_s24 scale M K ua ∧ m3Idx_s24 scale M K ua < t - 1 at hma; change 12 * K ≤ m3Idx_s24 scale M K (ua + 1) ∧ m3Idx_s24 scale M K (ua + 1) < t - 1 at hm1b; change 12 * K ≤ m3Idx_s24 scale M K ub ∧ m3Idx_s24 scale M K ub < t - 1 at hmb
    change 12 * K ≤ m3Idx_s24 scale M K (qa + 1) ∧ m3Idx_s24 scale M K (qa + 1) < t - 1 at hfb; have hdx : 5 * (m3Idx_s24 scale M K (ua + 1) - m3Idx_s24 scale M K ua) < 5 * t := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_trans hm1b.2 (Nat.sub_lt ht_ge (by decide)))) (by decide)
    have hx_mod : (s2 + ox) % (5 * t) = (5 * m3Idx_s24 scale M K (ua + 1) - 1) % (5 * t) := (by have hadd : (s2 + ox) % (5 * t) = ((s2 + oa) % (5 * t) + 5 * (m3Idx_s24 scale M K (ua + 1) - m3Idx_s24 scale M K ua)) % (5 * t) := (by rw [show s2 + ox = (s2 + oa) + 5 * (m3Idx_s24 scale M K (ua + 1) - m3Idx_s24 scale M K ua) by dsimp [ox]; omega, Nat.add_mod (s2 + oa), Nat.mod_eq_of_lt hdx]); rw [hadd, hpa]; exact congrArg (· % (5 * t)) (by omega))
    have hox_le : ox + 6 ≤ L_cut := (by have : 5 * (m3Idx_s24 scale M K (ua + 1) - m3Idx_s24 scale M K ua) ≤ ob - oa := (by have := Nat.le_of_lt (Nat.lt_trans hlt1 hlt2); omega); dsimp [ox]; omega); have hfm_s2 := hfm3_at_idx (ua + 1) (by omega) (by omega)
    rw [← segAt_mod_s24 (W_ext scale M g_cnt w) (5 * t) (W_ext_len_5t_s24 scale M g_cnt w) (by omega) 6 (s2 + ox) (5 * m3Idx_s24 scale M K (ua + 1) - 1) hx_mod, ← segAt_eq_of_cyclicWindow_s24 (W_ext scale M g_cnt w) (5 * t) L_cut (W_ext_len_5t_s24 scale M g_cnt w) (by omega) hLcut5 s1 s2 ox 6 hwin hox_le] at hfm_s2
    obtain ⟨ux, _, _, hpx⟩ := hfm3_pin (s1 + ox) hfm_s2; change (s1 + ox) % (5 * t) = 5 * m3Idx_s24 scale M K ux - 1 at hpx; have hox_hi : ox < ob := (by dsimp [ox]; omega); rw [Nat.mod_eq_of_lt (by omega : s1 + ox < 5 * t)] at hpx
    have hox_lo : oa < ox := (by dsimp [ox]; omega); change oa = 5 * m3Idx_s24 scale M K qa - 1 - s1 at hoa_eq; change ob = 5 * m3Idx_s24 scale M K (qa + 1) - 1 - s1 at hob_eq; rcases Nat.lt_trichotomy ux qa with h | rfl | h
    · have := m3Idx_strict_mono_s24 scale M K h; omega
    · omega
    · rcases Nat.eq_or_lt_of_le (by omega : qa + 1 ≤ ux) with rfl | hgt
      · omega
      · have := m3Idx_strict_mono_s24 scale M K hgt; omega)
private theorem W_ext_reg2_u_eq_q_s24 (scale M K q1 u0 u1 u2 off0 off1 off2 s1 : Nat) (hscale : 1 ≤ scale) (hM : 20 ≤ M) (hq1_1 : 1 ≤ q1) (hq1_hi : q1 + 2 < 2 * M ^ 2) (hu0_hi : u0 + 2 < 2 * M ^ 2) (hs1q : s1 ≤ 5 * m3Idx_s24 scale M K q1 - 1)
    (hu1_eq : u1 = u0 + 1) (hu2_eq : u2 = u1 + 1) (hdiff01 : off1 - off0 = 5 * (m3Idx_s24 scale M K u1 - m3Idx_s24 scale M K u0)) (hdiff12 : off2 - off1 = 5 * (m3Idx_s24 scale M K u2 - m3Idx_s24 scale M K u1)) (hoff0_eq : off0 = 5 * m3Idx_s24 scale M K q1 - 1 - s1) (hoff1_eq : off1 = 5 * m3Idx_s24 scale M K (q1 + 1) - 1 - s1) (hoff2_eq : off2 = 5 * m3Idx_s24 scale M K (q1 + 2) - 1 - s1) : u0 = q1 := by
  have hm01 := Nat.le_of_lt (m3Idx_strict_mono_s24 scale M K (show q1 < q1 + 1 by omega)); have hm12 := Nat.le_of_lt (m3Idx_strict_mono_s24 scale M K (show q1 + 1 < q1 + 2 by omega)); have hu01_le := Nat.le_of_lt (m3Idx_strict_mono_s24 scale M K (show u0 < u0 + 1 by omega)); have hu12_le := Nat.le_of_lt (m3Idx_strict_mono_s24 scale M K (show u0 + 1 < u0 + 2 by omega))
  have h12K : 12 * K ≤ m3Idx_s24 scale M K q1 := (by have := m3Idx_strict_mono_s24 scale M K (show 0 < q1 by omega); rw [show m3Idx_s24 scale M K 0 = 12 * K from rfl] at this; exact Nat.le_of_lt this)
  have hq1_pos : 1 ≤ m3Idx_s24 scale M K q1 := by
    by_cases hK : K = 0
    · have := m3Idx_strict_mono_s24 scale M K (show 0 < q1 by omega); omega
    · omega
  have h5diff : ∀ a b, s1 ≤ 5 * a - 1 → 1 ≤ a → a ≤ b → (5 * b - 1 - s1) - (5 * a - 1 - s1) = 5 * (b - a) := fun _ _ _ _ _ => by omega
  have ho01 : off1 - off0 = 5 * (m3Idx_s24 scale M K (q1 + 1) - m3Idx_s24 scale M K q1) := (by rw [hoff1_eq, hoff0_eq]; exact h5diff _ _ hs1q hq1_pos hm01); have ho12 : off2 - off1 = 5 * (m3Idx_s24 scale M K (q1 + 2) - m3Idx_s24 scale M K (q1 + 1)) := (by rw [hoff2_eq, hoff1_eq]; exact h5diff _ _ (by omega) (by omega) hm12)
  have hg_eq1 : m3Idx_s24 scale M K (u0 + 1) - m3Idx_s24 scale M K u0 = m3Idx_s24 scale M K (q1 + 1) - m3Idx_s24 scale M K q1 := (by rw [hu1_eq, ho01] at hdiff01; omega); have hg_eq2 : m3Idx_s24 scale M K (u0 + 2) - m3Idx_s24 scale M K (u0 + 1) = m3Idx_s24 scale M K (q1 + 2) - m3Idx_s24 scale M K (q1 + 1) := (by rw [hu2_eq, hu1_eq, show u0 + 1 + 1 = u0 + 2 by omega, ho12] at hdiff12; omega)
  exact m3Idx_pair_step_inj_s24 scale M K u0 q1 hscale hM (by omega) (by omega) hg_eq1 hg_eq2
private theorem W_ext_hinj_reg2_s24 (scale M g_cnt w L_cut s1 s2 : Nat) (hM : 20 ≤ M) (hscale : 1 ≤ scale) (hK_ge : 4 * scale * M < g_cnt * (w + 1)) (hL2 : 45 * scale * M + 20 ≤ L_cut) (ht_ge : 1 ≤ t_ext_s24 scale M g_cnt w) (hLcut5 : L_cut ≤ 5 * t_ext_s24 scale M g_cnt w)
    (hs1 : 60 * (g_cnt * (w + 1)) - 5 ≤ s1) (hs1_hi : s1 < 5 * t_ext_s24 scale M g_cnt w - (45 * (scale * M) + 10)) (hs2t : s2 < 5 * t_ext_s24 scale M g_cnt w) (hwin : cyclicWindow (W_ext scale M g_cnt w) L_cut s1 = cyclicWindow (W_ext scale M g_cnt w) L_cut s2) (hmod_inj : ∀ off, (s1 + off) % (5 * t_ext_s24 scale M g_cnt w) = (s2 + off) % (5 * t_ext_s24 scale M g_cnt w) → False) : False := by
  let K := g_cnt * (w + 1); let t := t_ext_s24 scale M g_cnt w; let sm := scale * M; have _ := hs2t; have hm3Idx_bound := W_ext_m3Idx_bound_s24 scale M g_cnt w hM hscale; have hK1 : 1 ≤ K := (by dsimp [K]; have := Nat.mul_le_mul hscale hM; omega)
  have hK_sm : 4 * sm < K := (by dsimp [sm, K]; rw [← Nat.mul_assoc 4 scale M]; exact hK_ge); have hL_sm : 45 * sm + 20 ≤ L_cut := (by dsimp [sm]; rw [← Nat.mul_assoc 45 scale M]; exact hL2); have hsm : 20 ≤ sm := Nat.le_trans (by decide) (Nat.mul_le_mul hscale hM)
  have h2M2 : 4 ≤ 2 * M ^ 2 := (by have : 20 * 20 ≤ M ^ 2 := (by rw [Nat.pow_two]; exact Nat.mul_le_mul hM hM); omega); obtain ⟨q1, hq1_1, hq1_le, hq1_s1, _, hq1_le35⟩ := W_ext_reg2_q1_s24 scale M g_cnt w s1 hM hscale hK_ge ht_ge hs1 hs1_hi; change s1 ≤ 5 * m3Idx_s24 scale M K q1 - 1 at hq1_s1
  change (5 * m3Idx_s24 scale M K (q1 + 2) - 1) - s1 ≤ 35 * sm + 15 at hq1_le35; have hbq0 := hm3Idx_bound q1 (by omega); have hbq1 := hm3Idx_bound (q1 + 1) (by omega); have hbq2 := hm3Idx_bound (q1 + 2) (by omega); change 12 * K ≤ m3Idx_s24 scale M K q1 ∧ m3Idx_s24 scale M K q1 < t - 1 at hbq0; change 12 * K ≤ m3Idx_s24 scale M K (q1 + 1) ∧ m3Idx_s24 scale M K (q1 + 1) < t - 1 at hbq1
  change 12 * K ≤ m3Idx_s24 scale M K (q1 + 2) ∧ m3Idx_s24 scale M K (q1 + 2) < t - 1 at hbq2; have hm01 := Nat.le_of_lt (m3Idx_strict_mono_s24 scale M K (show q1 < q1 + 1 by omega)); have hm12 := Nat.le_of_lt (m3Idx_strict_mono_s24 scale M K (show q1 + 1 < q1 + 2 by omega)); have hq1_span : (5 * m3Idx_s24 scale M K (q1 + 2) - 1) + 6 - s1 ≤ L_cut := (by omega)
  let off0 := 5 * m3Idx_s24 scale M K q1 - 1 - s1; let off1 := 5 * m3Idx_s24 scale M K (q1 + 1) - 1 - s1; let off2 := 5 * m3Idx_s24 scale M K (q1 + 2) - 1 - s1; have h0a : 5 * m3Idx_s24 scale M (g_cnt * (w + 1)) q1 - 1 - s1 + 6 ≤ L_cut := (by change 5 * m3Idx_s24 scale M K q1 - 1 - s1 + 6 ≤ L_cut; omega)
  have h1a : 5 * m3Idx_s24 scale M (g_cnt * (w + 1)) (q1 + 1) - 1 - s1 + 6 ≤ L_cut := (by change 5 * m3Idx_s24 scale M K (q1 + 1) - 1 - s1 + 6 ≤ L_cut; omega); have h2a : 5 * m3Idx_s24 scale M (g_cnt * (w + 1)) (q1 + 2) - 1 - s1 + 6 ≤ L_cut := (by change 5 * m3Idx_s24 scale M K (q1 + 2) - 1 - s1 + 6 ≤ L_cut; omega)
  have h0b : s1 ≤ 5 * m3Idx_s24 scale M (g_cnt * (w + 1)) q1 - 1 := hq1_s1; have h1b : s1 ≤ 5 * m3Idx_s24 scale M (g_cnt * (w + 1)) (q1 + 1) - 1 := (by change s1 ≤ 5 * m3Idx_s24 scale M K (q1 + 1) - 1; omega)
  have h2b : s1 ≤ 5 * m3Idx_s24 scale M (g_cnt * (w + 1)) (q1 + 2) - 1 := (by change s1 ≤ 5 * m3Idx_s24 scale M K (q1 + 2) - 1; omega); obtain ⟨u0, hu01, hu0, hp0⟩ := W_ext_reg2_pin3_s24 scale M g_cnt w L_cut s1 s2 q1 hM hscale hK_ge ht_ge hLcut5 hwin hq1_1 (by omega) h0a h0b
  obtain ⟨u1, hu11, hu1, hp1⟩ := W_ext_reg2_pin3_s24 scale M g_cnt w L_cut s1 s2 (q1 + 1) hM hscale hK_ge ht_ge hLcut5 hwin (by omega) (by omega) h1a h1b; obtain ⟨u2, hu21, hu2, hp2⟩ := W_ext_reg2_pin3_s24 scale M g_cnt w L_cut s1 s2 (q1 + 2) hM hscale hK_ge ht_ge hLcut5 hwin (by omega) (by omega) h2a h2b; clear h0a h1a h2a h0b h1b h2b; change (s2 + off0) % (5 * t) = 5 * m3Idx_s24 scale M K u0 - 1 at hp0
  change (s2 + off1) % (5 * t) = 5 * m3Idx_s24 scale M K u1 - 1 at hp1; change (s2 + off2) % (5 * t) = 5 * m3Idx_s24 scale M K u2 - 1 at hp2
  have hsub_lt : ∀ s a b, s ≤ 5 * a - 1 → a < b → 5 * a - 1 - s < 5 * b - 1 - s := fun _ _ _ _ _ => by omega
  have hlt01 : off0 < off1 := hsub_lt s1 _ _ hq1_s1 (m3Idx_strict_mono_s24 scale M K (show q1 < q1 + 1 by omega)); have hlt12 : off1 < off2 := hsub_lt s1 _ _ (by omega) (m3Idx_strict_mono_s24 scale M K (show q1 + 1 < q1 + 2 by omega)); have h4K : 35 * sm + 15 < 60 * K := (by omega); have hoff2_le : off2 ≤ 35 * sm + 15 := (by dsimp [off2]; omega)
  obtain ⟨_, hdiff01⟩ := W_ext_reg2_nowrap_s24 scale M g_cnt w s2 off0 off1 u0 u1 hM hscale hK_ge ht_ge hlt01 (by omega) hu0 hu1 hp0 hp1; obtain ⟨_, hdiff12⟩ := W_ext_reg2_nowrap_s24 scale M g_cnt w s2 off1 off2 u1 u2 hM hscale hK_ge ht_ge hlt12 (by omega) hu1 hu2 hp1 hp2
  change off1 - off0 = 5 * (m3Idx_s24 scale M K u1 - m3Idx_s24 scale M K u0) at hdiff01; change off2 - off1 = 5 * (m3Idx_s24 scale M K u2 - m3Idx_s24 scale M K u1) at hdiff12; have hq1_hi : q1 + 2 < 2 * M ^ 2 := (by omega); have ho1_6 : off1 + 6 ≤ L_cut := (by dsimp [off1]; omega)
  have ho2_6 : off2 + 6 ≤ L_cut := (by dsimp [off2]; omega); have hs1_o1 : s1 + off1 < 5 * t := (by dsimp [off1]; omega); have hs1_o2 : s1 + off2 < 5 * t := (by dsimp [off2]; omega); have h1lt : off1 - off0 < 60 * K := (by omega)
  have h2lt : off2 - off1 < 60 * K := (by omega); have hu1_eq : u1 = u0 + 1 := W_ext_reg2_consec_s24 scale M g_cnt w L_cut s1 s2 q1 off0 off1 u0 u1 hM hscale hK_ge ht_ge hLcut5 hwin (by omega) rfl rfl hs1_o1 ho1_6 hlt01 h1lt hu0 hu1 hp0 hp1
  have hu2_eq : u2 = u1 + 1 := W_ext_reg2_consec_s24 scale M g_cnt w L_cut s1 s2 (q1 + 1) off1 off2 u1 u2 hM hscale hK_ge ht_ge hLcut5 hwin hq1_hi rfl rfl hs1_o2 ho2_6 hlt12 h2lt hu1 hu2 hp1 hp2; have hu0_hi : u0 + 2 < 2 * M ^ 2 := (by omega); clear hwin; have hu0_q1 : u0 = q1 := W_ext_reg2_u_eq_q_s24 scale M K q1 u0 u1 u2 off0 off1 off2 s1 hscale hM hq1_1 hq1_hi hu0_hi hq1_s1 hu1_eq hu2_eq hdiff01 hdiff12 rfl rfl rfl
  rw [hu0_q1] at hp0; have hlt5 : 5 * m3Idx_s24 scale M K q1 - 1 < 5 * t := (by omega)
  have h_fin : (s1 + off0) % (5 * t_ext_s24 scale M g_cnt w) = (s2 + off0) % (5 * t_ext_s24 scale M g_cnt w) := (by change (s2 + off0) % (5 * t) = 5 * m3Idx_s24 scale M K q1 - 1 at hp0; change (s1 + off0) % (5 * t) = (s2 + off0) % (5 * t); have h_eq1 : (s1 + off0) % (5 * t) = (5 * m3Idx_s24 scale M K q1 - 1) % (5 * t) := congrArg (· % (5 * t)) (by dsimp [off0]; exact Nat.add_sub_of_le hq1_s1); rw [h_eq1, Nat.mod_eq_of_lt hlt5, ← hp0])
  exact hmod_inj off0 h_fin
theorem cycComplexity_W_ext_eq_s24 (scale M g_cnt w L_cut : Nat) (hM : 20 ≤ M) (hscale : 1 ≤ scale) (hw : 2 ≤ w) (hg : 4 * g_cnt ≤ 2 ^ w) (hK_ge : 4 * scale * M < g_cnt * (w + 1)) (hL1 : 20 * (w + 1) ≤ L_cut) (hL2 : 45 * scale * M + 20 ≤ L_cut) (hLcut_len : L_cut ≤ (W_ext scale M g_cnt w).length) : let W := W_ext scale M g_cnt w
    (∀ L, L_cut ≤ L → cycComplexity W L = W.length) := by
  intro W L hLL; let K := g_cnt * (w + 1); let t := t_ext_s24 scale M g_cnt w; let blk := blk_ext_s24 scale M g_cnt w; have hreg2_ex := reg2_blocks_exact_s24 scale M (by omega); have hM2_pos : 1 ≤ M ^ 2 := Nat.pow_pos (by omega); have ht_ge : 1 ≤ t := (by dsimp [t, t_ext_s24]; rw [hreg2_ex]; omega); have hK1 : 1 ≤ K := (by dsimp [K]; omega); have hW_len : W.length = 5 * t := W_ext_len_5t_s24 scale M g_cnt w
  have hLcut5 : L_cut ≤ 5 * t := (by rw [← hW_len]; exact hLcut_len); let segAt := segAt_s24 W (5 * t) (W_ext_len_5t_s24 scale M g_cnt w) (by omega); have hblen := blk_ext_len_s24 scale M g_cnt w; have hW_bit := W_ext_bit_s24 scale M g_cnt w ht_ge
  have hseg_mod : ∀ len a b, a % (5 * t) = b % (5 * t) → segAt a len = segAt b len := fun len a b hab => segAt_mod_s24 W (5 * t) (W_ext_len_5t_s24 scale M g_cnt w) (by omega) len a b hab
  have hseg_win : ∀ s1 s2 off len, cyclicWindow W L_cut s1 = cyclicWindow W L_cut s2 →
      off + len ≤ L_cut → segAt (s1 + off) len = segAt (s2 + off) len :=
    fun s1 s2 off len hwin hoff => segAt_eq_of_cyclicWindow_s24 W (5 * t) L_cut (W_ext_len_5t_s24 scale M g_cnt w) (by omega) hLcut5 s1 s2 off len hwin hoff
  have hg1 : 1 ≤ g_cnt := Classical.byContradiction (fun h0 => by
    have hg0 : g_cnt = 0 := (by omega)
    subst hg0; simp at hK_ge)
  have hseg_blk0 : ∀ k, segAt (5 * k) 5 = blk k := W_ext_segAt_blk0_s24 scale M g_cnt w ht_ge; have hblk_lt_t : ∀ k, k < t → blk k = W_block_s24 scale M g_cnt w k := fun k hk => blk_ext_lt_t_s24 scale M g_cnt w k hk; have h12Kt : 12 * K + 2 ≤ t := (by dsimp [t, t_ext_s24]; rw [hreg2_ex]; omega); have hm3Idx_bound := W_ext_m3Idx_bound_s24 scale M g_cnt w hM hscale
  have hsync_pin := W_ext_hsync_pin_s24 scale M g_cnt w L_cut hM hscale hw hg hK_ge hL1 ht_ge hLcut5; have ho9_pin := W_ext_ho9_pin_s24 scale M g_cnt w hM hscale hK_ge ht_ge; have hfm3_pin := W_ext_hfm3_pin_s24 scale M g_cnt w hM hscale hK_ge ht_ge; have hfm3_at_idx := W_ext_hfm3_at_idx_s24 scale M g_cnt w hM hscale ht_ge
  have hinj : ∀ s1 s2, s1 < s2 → s2 < 5 * t → cyclicWindow W L_cut s1 ≠ cyclicWindow W L_cut s2 := fun s1 s2 hs12 hs2t hwin => by
    have hs1t : s1 < 5 * t := Nat.lt_trans hs12 hs2t
    have hmod_inj : ∀ off, (s1 + off) % (5 * t) = (s2 + off) % (5 * t) → False := fun off hmod => by
      have hadd1 : (s1 + off % (5 * t)) % (5 * t) = (s1 + off) % (5 * t) := (by rw [Nat.add_mod s1, Nat.mod_mod, ← Nat.add_mod s1]); have hadd2 : (s2 + off % (5 * t)) % (5 * t) = (s2 + off) % (5 * t) := (by rw [Nat.add_mod s2, Nat.mod_mod, ← Nat.add_mod s2])
      have hsame := mod_cancel_s24 (5 * t) s1 s2 (off % (5 * t)) (Nat.mod_lt _ (by omega)) ((hadd1.trans hmod).trans hadd2.symm); rw [Nat.mod_eq_of_lt hs1t, Nat.mod_eq_of_lt hs2t] at hsame; omega
    have hL_mod : ∀ off, off + 10 ≤ L_cut → segAt (s1 + off) 10 = L_sync_s24 → False := fun off hoff hL => hmod_inj off (hsync_pin true s1 s2 off hoff hwin hL); have hR_mod : ∀ off, off + 10 ≤ L_cut → segAt (s1 + off) 10 = R_sync_s24 → False := fun off hoff hR => hmod_inj off (hsync_pin false s1 s2 off hoff hwin hR)
    have hLsync_at : ∀ g < 2 * g_cnt, segAt (10 * g * (w + 1)) 10 = L_sync_s24 := fun g hg => by
      have hgl : 2 * g * (w + 1) + 1 < 4 * K := (by have h1 : (2 * g + 2) * (w + 1) ≤ (4 * g_cnt) * (w + 1) := Nat.mul_le_mul_right _ (by omega); have h2 : (2 * g + 2) * (w + 1) = 2 * g * (w + 1) + 2 * (w + 1) := (by rw [Nat.add_mul]); have h3 : (4 * g_cnt) * (w + 1) = 4 * K := (by dsimp [K]; ac_rfl); omega); dsimp [segAt]
      rw [show (10 : Nat) = 5 + 5 by rfl, segAt_add_s24, show 10 * g * (w + 1) = 5 * (2 * g * (w + 1)) by rw [show (10 : Nat) = 5 * 2 from rfl]; ac_rfl, show 5 * (2 * g * (w + 1)) + 5 = 5 * (2 * g * (w + 1) + 1) by omega]
      change segAt (5 * (2 * g * (w + 1))) 5 ++ segAt (5 * (2 * g * (w + 1) + 1)) 5 = L_sync_s24; rw [hseg_blk0, hseg_blk0, hblk_lt_t _ (by omega), hblk_lt_t _ (by omega)]; unfold W_block_s24; dsimp; rw [show 4 * (g_cnt * (w + 1)) = 4 * K from rfl, if_pos (by omega : 2 * g * (w + 1) < 4 * K), if_pos (by omega : 2 * g * (w + 1) + 1 < 4 * K)]
      rw [show 2 * g * (w + 1) = (2 * (w + 1)) * g by ac_rfl, Nat.mul_mod_right, show (2 * (w + 1)) * g + 1 = (2 * (w + 1)) * g + 1 from rfl, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * (w + 1))]; simp [L_sync_s24]
    have hRsync_at : ∀ g < 4 * g_cnt, segAt (20 * K + 10 * g * (w + 1)) 10 = R_sync_s24 := fun g hg => by
      have hgl : 4 * K + 2 * g * (w + 1) + 1 < 12 * K := (by have h1 : (2 * g + 2) * (w + 1) ≤ (8 * g_cnt) * (w + 1) := Nat.mul_le_mul_right _ (by omega); have h2 : (2 * g + 2) * (w + 1) = 2 * g * (w + 1) + 2 * (w + 1) := (by rw [Nat.add_mul]); have h3 : (8 * g_cnt) * (w + 1) = 8 * K := (by dsimp [K]; ac_rfl); omega); dsimp [segAt]
      rw [show (10 : Nat) = 5 + 5 by rfl, segAt_add_s24,
          show 20 * K + 10 * g * (w + 1) = 5 * (4 * K + 2 * g * (w + 1)) by
            rw [Nat.mul_add 5, show 5 * (4 * K) = 20 * K by ac_rfl, show 5 * (2 * g * (w + 1)) = 10 * g * (w + 1) by rw [Nat.mul_assoc 2 g, ← Nat.mul_assoc 5 2, show 5 * 2 = 10 from rfl, ← Nat.mul_assoc 10 g]],
          show 5 * (4 * K + 2 * g * (w + 1)) + 5 = 5 * (4 * K + 2 * g * (w + 1) + 1) by omega]
      change segAt (5 * (4 * K + 2 * g * (w + 1))) 5 ++ segAt (5 * (4 * K + 2 * g * (w + 1) + 1)) 5 = R_sync_s24; rw [hseg_blk0, hseg_blk0, hblk_lt_t _ (by omega), hblk_lt_t _ (by omega)]; unfold W_block_s24; dsimp; rw [show 4 * (g_cnt * (w + 1)) = 4 * K from rfl, show 12 * (g_cnt * (w + 1)) = 12 * K from rfl]
      rw [if_neg (by omega : ¬ 4 * K + 2 * g * (w + 1) < 4 * K), if_pos (by omega : 4 * K + 2 * g * (w + 1) < 12 * K), if_neg (by omega : ¬ 4 * K + 2 * g * (w + 1) + 1 < 4 * K), if_pos (by omega : 4 * K + 2 * g * (w + 1) + 1 < 12 * K)]
      rw [show 4 * K + 2 * g * (w + 1) - 4 * K = (2 * (w + 1)) * g by rw [Nat.add_sub_cancel_left]; ac_rfl, Nat.mul_mod_right, show 4 * K + 2 * g * (w + 1) + 1 - 4 * K = (2 * (w + 1)) * g + 1 by rw [Nat.add_assoc, Nat.add_sub_cancel_left]; ac_rfl, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * (w + 1))]; simp [R_sync_s24]
    by_cases hsL : s1 ≤ 20 * K - 10 * (w + 1)
    · let g := (s1 + 10 * (w + 1) - 1) / (10 * (w + 1)); have h20K : 20 * K = (2 * g_cnt) * (10 * (w + 1)) := (by dsimp [K]; rw [show (20 : Nat) = 2 * 10 from rfl]; ac_rfl); have h10K : 10 * (w + 1) ≤ 20 * K := (by have := Nat.mul_le_mul_right (10 * (w + 1)) (by omega : 1 ≤ 2 * g_cnt); rw [Nat.one_mul, ← h20K] at this; exact this)
      have hg_lt : g < 2 * g_cnt := (Nat.div_lt_iff_lt_mul (by omega : 0 < 10 * (w + 1))).mpr (by rw [← h20K]; omega); obtain ⟨hgb1, hgb2⟩ := ceil_div_mul_bounds_s24 s1 (10 * (w + 1)) (by omega); change s1 ≤ g * (10 * (w + 1)) at hgb1; change g * (10 * (w + 1)) < s1 + 10 * (w + 1) at hgb2; have hgm : 10 * g * (w + 1) = g * (10 * (w + 1)) := (by ac_rfl)
      exact hL_mod (10 * g * (w + 1) - s1) (by omega) (by rw [show s1 + (10 * g * (w + 1) - s1) = 10 * g * (w + 1) by omega]; exact hLsync_at g hg_lt)
    · by_cases hsLR : s1 < 20 * K
      · exact hR_mod (20 * K - s1) (by omega) (by rw [show s1 + (20 * K - s1) = 20 * K by omega]; simpa using hRsync_at 0 (by omega))
      · by_cases hsR : s1 ≤ 60 * K - 10 * (w + 1)
        · let s1' := s1 - 20 * K; let g := (s1' + 10 * (w + 1) - 1) / (10 * (w + 1)); have h40K : 40 * K = (4 * g_cnt) * (10 * (w + 1)) := (by dsimp [K]; rw [show (40 : Nat) = 4 * 10 from rfl]; ac_rfl); have h10K : 10 * (w + 1) ≤ 40 * K := (by have := Nat.mul_le_mul_right (10 * (w + 1)) (by omega : 1 ≤ 4 * g_cnt); rw [Nat.one_mul, ← h40K] at this; exact this)
          have hg_lt : g < 4 * g_cnt := (Nat.div_lt_iff_lt_mul (by omega : 0 < 10 * (w + 1))).mpr (by dsimp [s1']; rw [← h40K]; omega); obtain ⟨hgb1, hgb2⟩ := ceil_div_mul_bounds_s24 s1' (10 * (w + 1)) (by omega); change s1' ≤ g * (10 * (w + 1)) at hgb1; change g * (10 * (w + 1)) < s1' + 10 * (w + 1) at hgb2; have hgm : 10 * g * (w + 1) = g * (10 * (w + 1)) := (by ac_rfl)
          exact hR_mod (20 * K + 10 * g * (w + 1) - s1) (by dsimp [s1'] at *; omega) (by rw [show s1 + (20 * K + 10 * g * (w + 1) - s1) = 20 * K + 10 * g * (w + 1) by omega]; exact hRsync_at g hg_lt)
        · by_cases hsB : s1 ≤ 60 * K - 6
          · let off := 60 * K - 6 - s1; have h12Kt : 12 * K ≤ t := (by dsimp [t, t_ext_s24]; rw [hreg2_ex]; omega)
            have ho9_at : segAt (60 * K - 6) 11 = o9_z2_s24 := by
              dsimp [segAt]; rw [segAt_3blk_s24 W t hW_len ht_ge blk hblen hW_bit (60 * K - 6) 11 (by decide), show (60 * K - 6) / 5 = 12 * K - 2 by omega, show (60 * K - 6) % 5 = 4 by omega, show 12 * K - 2 + 1 = 12 * K - 1 by omega, show 12 * K - 2 + 2 = 12 * K by omega, hblk_lt_t _ (by omega), hblk_lt_t _ (by omega), hblk_lt_t _ (by omega)]
              have hsub8 : (4 * g_cnt - 1) * (2 * (w + 1)) = 8 * K - 2 * (w + 1) := (by rw [Nat.mul_sub_right_distrib, Nat.one_mul, show (4 * g_cnt) * (2 * (w + 1)) = 8 * K by dsimp [K]; rw [show (8 : Nat) = 4 * 2 from rfl]; ac_rfl])
              have hle2 : 2 * (w + 1) ≤ 8 * K := (by have := Nat.mul_le_mul_right (2 * (w + 1)) (by omega : 1 ≤ 4 * g_cnt); have h1 : (4 * g_cnt) * (2 * (w + 1)) = 8 * K := (by dsimp [K]; rw [show (8 : Nat) = 4 * 2 from rfl]; ac_rfl); omega)
              have ho5 : W_block_s24 scale M g_cnt w (12 * K - 1) = o5_s24 := by
                unfold W_block_s24; dsimp; rw [show 4 * (g_cnt * (w + 1)) = 4 * K from rfl, show 12 * (g_cnt * (w + 1)) = 12 * K from rfl]; rw [if_neg (by omega), if_pos (by omega), show 12 * K - 1 - 4 * K = (4 * g_cnt - 1) * (2 * (w + 1)) + (2 * (w + 1) - 1) by rw [hsub8]; omega, Nat.mul_comm (4 * g_cnt - 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 2 * (w + 1) - 1 < 2 * (w + 1))]
                simp [show (2 * (w + 1) - 1) % 2 = 1 by omega]
              have hm3 : W_block_s24 scale M g_cnt w (12 * K) = m3_s24 := (by unfold W_block_s24; dsimp; rw [show 4 * (g_cnt * (w + 1)) = 4 * K from rfl, show 12 * (g_cnt * (w + 1)) = 12 * K from rfl]; rw [if_neg (by omega), if_neg (by omega), if_pos (List.any_eq_true.mpr ⟨0, List.mem_range.mpr (by omega), decide_eq_true rfl⟩)])
              have hpre_t : (W_block_s24 scale M g_cnt w (12 * K - 2)).drop 4 = [true] := by
                unfold W_block_s24; dsimp; rw [show 4 * (g_cnt * (w + 1)) = 4 * K from rfl, show 12 * (g_cnt * (w + 1)) = 12 * K from rfl]; rw [if_neg (by omega), if_pos (by omega), show 12 * K - 2 - 4 * K = (4 * g_cnt - 1) * (2 * (w + 1)) + (2 * (w + 1) - 2) by rw [hsub8]; omega, Nat.mul_comm (4 * g_cnt - 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 2 * (w + 1) - 2 < 2 * (w + 1))]
                simp [show (2 * (w + 1) - 2) % 2 = 0 by omega, show (2 * (w + 1) - 2) ≠ 0 by omega]; split <;> decide
              have hlenA := pal_len5_s24 _ (W_block_pal_s24 scale M g_cnt w (12 * K - 2)); rw [ho5, hm3, List.append_assoc, List.drop_append_of_le_length (by omega), hpre_t]; decide
            have ho9_1 : segAt (s1 + off) 11 = o9_z2_s24 := (by rw [show s1 + off = 60 * K - 6 by omega]; exact ho9_at); have ho9_2 : segAt (s2 + off) 11 = o9_z2_s24 := (by rw [← hseg_win s1 s2 off 11 hwin (by omega), ho9_1]); exact hmod_inj off (by rw [ho9_pin (s1 + off) ho9_1, ho9_pin (s2 + off) ho9_2])
          · by_cases hsWrap : 5 * t - (45 * scale * M + 10) ≤ s1
            · exact hL_mod (5 * t - s1) (by omega) (by
                rw [hseg_mod 10 (s1 + (5 * t - s1)) 0 (by rw [show s1 + (5 * t - s1) = 1 * (5 * t) by omega, Nat.mul_mod_left, Nat.zero_mod])]
                simpa using hLsync_at 0 (by omega))
            · exact W_ext_hinj_reg2_s24 scale M g_cnt w L_cut s1 s2 hM hscale hK_ge hL2 ht_ge hLcut5 (by omega) (by rw [← Nat.mul_assoc 45 scale M]; omega) hs2t hwin hmod_inj
  apply Nat.le_antisymm (hW_len ▸ cycComplexity_le_length W L)
  exact Classical.byContradiction (fun hlt => by
    obtain ⟨t1, t2, ht12, ht2, hwin⟩ := cycComplexity_lt_imp_dup W L (by omega)
    exact hinj t1 t2 ht12 (hW_len ▸ ht2) (cyclicWindow_take_eq_of_le W hLL hwin))
private theorem foldl_min_le_init_s24 {α : Type} (l : List α) (g : α → Nat) (a : Nat) : l.foldl (fun acc x => Nat.min acc (g x)) a ≤ a := by
  induction l generalizing a with | nil => exact Nat.le_refl _ | cons x xs ih => exact Nat.le_trans (ih _) (Nat.min_le_left _ _)
private theorem foldl_min_le_mem_s24 {α : Type} (l : List α) (g : α → Nat) (a : Nat) {x : α} (hx : x ∈ l) : l.foldl (fun acc y => Nat.min acc (g y)) a ≤ g x := by
  induction l generalizing a with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.foldl_cons, List.mem_cons] at hx ⊢; rcases hx with rfl | hmem
    · exact Nat.le_trans (foldl_min_le_init_s24 ys g _) (Nat.min_le_right _ _)
    · exact ih (Nat.min a (g y)) hmem
private theorem deltaCyc_le_l1Dist_s24 (N r : Nat) (d : List Bool) (hN : 1 ≤ N) : deltaCyc N r d ≤ l1DistNat (oneIndices d) (oneIndices (dStar N r)) := by
  unfold deltaCyc; let rotsD := (List.range N).map fun s1 => oneIndices (rotL s1 d); let rotsS := (List.range N).map fun s2 => oneIndices (rotL s2 (dStar N r)); let f : Nat → List Nat → Nat := fun acc is1 => rotsS.foldl (fun acc2 is2 => Nat.min acc2 (l1DistNat is1 is2)) acc
  have hf_le : ∀ acc is1, f acc is1 ≤ acc := fun acc is1 => foldl_min_le_init_s24 rotsS _ acc; have hd_mem : oneIndices d ∈ rotsD := List.mem_map.mpr ⟨0, List.mem_range.mpr hN, by rw [rotL_zero]⟩; have hs_mem : oneIndices (dStar N r) ∈ rotsS := List.mem_map.mpr ⟨0, List.mem_range.mpr hN, by rw [rotL_zero]⟩
  suffices hgen : ∀ (l : List (List Nat)) (init : Nat), oneIndices d ∈ l →
      l.foldl f init ≤ l1DistNat (oneIndices d) (oneIndices (dStar N r)) from hgen rotsD (N * r) hd_mem
  intro l init hl; induction l generalizing init with
  | nil => simp at hl
  | cons a t ih =>
    simp only [List.foldl_cons, List.mem_cons] at hl ⊢; rcases hl with rfl | hmem
    · have hrec : ∀ (xs : List (List Nat)) (acc : Nat), xs.foldl f acc ≤ acc := fun xs acc => by
        induction xs generalizing acc with | nil => exact Nat.le_refl _ | cons b bs ihb => exact Nat.le_trans (ihb _) (hf_le _ _)
      exact Nat.le_trans (hrec t _) (foldl_min_le_mem_s24 rotsS _ init hs_mem)
    · exact ih (f init a) hmem
private theorem exp2_M_ge20_swap_s24 (M : Nat) (hM : 20 ≤ M) : 24 * M ≤ 2 ^ (M - 1) := by
  induction M with
  | zero => omega
  | succ M ih =>
    by_cases h20 : M + 1 = 20
    · rw [h20]; decide
    · have h1 := ih (by omega); rw [show M + 1 - 1 = (M - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm _ 2]; omega
private theorem exp2_M_ge20_ham_s24 (M : Nat) (hM : 20 ≤ M) : 16 * M ^ 2 ≤ 2 ^ (M - 1) := by
  induction M with
  | zero => omega
  | succ M ih =>
    by_cases h20 : M + 1 = 20
    · rw [h20]; decide
    · have h1 := ih (by omega)
      have hsq : (M + 1) ^ 2 ≤ 2 * M ^ 2 := by
        rw [sq_add_s24]; have : 20 * M ≤ M ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right M (by omega)
        omega
      rw [Nat.add_sub_cancel]
      have h2m : 2 ^ M = 2 * 2 ^ (M - 1) := by conv => lhs; rw [show M = (M - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      omega
private theorem pow2_45_X_20_lt_s24 (X K r : Nat) (hX : 20 ≤ X) (hK : 4 * X < K) (hr : 72000 ≤ r) : 2 ^ (45 * X + 20) < r * 3 ^ (8 * K) := by
  have h245 : 2 ^ 45 < 3 ^ 32 := (by decide); have h220 : 2 ^ 20 < 72000 * 3 ^ 8 := (by decide); have hp1 : (2 ^ 45) ^ X < (3 ^ 32) ^ X := pow_lt_pow_left_s24 h245 (by omega); have hp2 : 2 ^ 20 < r * 3 ^ 8 := Nat.lt_of_lt_of_le h220 (Nat.mul_le_mul_right _ hr)
  calc 2 ^ (45 * X + 20) = (2 ^ 45) ^ X * 2 ^ 20 := by rw [Nat.pow_add, Nat.pow_mul]
    _ < (3 ^ 32) ^ X * (r * 3 ^ 8) := Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hp1 (by decide)) (Nat.mul_lt_mul_of_pos_left hp2 (Nat.pow_pos (by decide)))
    _ = r * 3 ^ (32 * X + 8) := by rw [← Nat.pow_mul, Nat.mul_left_comm _ r, ← Nat.pow_add]
    _ ≤ r * 3 ^ (8 * K) := Nat.mul_le_mul_left r (Nat.pow_le_pow_right (by decide) (by omega))

/-- **No-Go #38 (`nogo38_cde_metric_ball_exponent_sharpness`, Tier 1, `(c)`)**:
    Even an ideal Tier-5 CDE engine (`F = 1`, `B = N`) cannot bypass the `O(r^{2/3})` swap
    exponent or `O(√r)` Hamming exponent: for every `M ≥ 20`, `W_ext_swap M` lies in
    `InSwapNeighborhood k N r` with `k ≤ 10^4 * r^{2/3}` and `W_ext_ham M` lies in
    `InHammingBall h N r` with `h ≤ 85 * √r`, while both achieve full cyclic complexity `N`
    at `L_cut` with `2^L_cut < r * 3^(deficitMinus W) ≤ N * r * 3^(deficitMinus W)`. -/
theorem nogo38_cde_metric_ball_exponent_sharpness (M : Nat) (hM : 20 ≤ M) : (let w := Nat.max 2 (ceilLog2 (24 * M))
     let L_cut := Nat.max (20 * (w + 1)) (45 * 1 * M + 20)
     let W := W_ext_swap M
     ∃ t N r k : Nat, N = 5 * t ∧ r = 3 * t ∧ 3 ^ r < 2 ^ N ∧ N < 2 * r ∧
       k ^ 3 ≤ 10 ^ 12 * r ^ 2 ∧ InSwapNeighborhood k N r W ∧ cycComplexity W L_cut = N ∧ ∀ L, cycComplexity W L < N → 2 ^ (L + 1) ≤ 2 ^ L_cut ∧ 2 ^ L_cut < r * 3 ^ deficitMinus W ∧ r * 3 ^ deficitMinus W ≤ N * r * 3 ^ deficitMinus W) ∧ (let w := Nat.max 2 (ceilLog2 (16 * M ^ 2))
     let L_cut := Nat.max (20 * (w + 1)) (45 * M * M + 20)
     let W := W_ext_ham M
     ∃ t N r h : Nat, N = 5 * t ∧ r = 3 * t ∧ 3 ^ r < 2 ^ N ∧ N < 2 * r ∧
       h ^ 2 ≤ 85 ^ 2 * r ∧ InHammingBall h N r W ∧ cycComplexity W L_cut = N ∧ ∀ L, cycComplexity W L < N → 2 ^ (L + 1) ≤ 2 ^ L_cut ∧ 2 ^ L_cut < r * 3 ^ deficitMinus W ∧ r * 3 ^ deficitMinus W ≤ N * r * 3 ^ deficitMinus W) := by
  have hcrit : ∀ t : Nat, 1 ≤ t → 3 ^ (3 * t) < 2 ^ (5 * t) ∧ 5 * t < 2 * (3 * t) := fun t ht => ⟨by rw [Nat.pow_mul 3 3 t, Nat.pow_mul 2 5 t]; exact pow_lt_pow_left_s24 (by decide : 3 ^ 3 < 2 ^ 5) ht, by omega⟩
  have hg_pow : ∀ A w : Nat, 2 ≤ A → 2 ≤ w → 4 * A ≤ 2 ^ w → 4 * (A / (w + 1) + 1) ≤ 2 ^ w := fun A w hA hw hAw => (by have hdiv : A / (w + 1) ≤ A / 3 := nat_div_le_of_le_denom_s24 (by decide) (by omega); have h3 : 3 * (A / 3) ≤ A := (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self A 3); omega); constructor
  · intro w L_cut W; let g_cnt := (4 * M) / (w + 1) + 1; let K := g_cnt * (w + 1); let t := 12 * K + reg2_blocks_s24 1 M; let N := 5 * t; let r := 3 * t; let k := 38002 * M ^ 2; have hce : ceilLog2 (24 * M) ≤ M - 1 := ceilLog2_le_of_le_pow2 (24 * M) (M - 1) (by omega) (exp2_M_ge20_swap_s24 M hM)
    have hw_ge2 : 2 ≤ w := Nat.le_max_left _ _; have hw1_le : w + 1 ≤ M := (by have h1 : w ≤ M - 1 := Nat.max_le.mpr ⟨by omega, hce⟩; omega); have h2w : 24 * M ≤ 2 ^ w := Nat.le_trans (le_pow_ceilLog2_s24 (24 * M) (by omega)) (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))
    have hK_lt : 4 * 1 * M < K := (by have := nat_div_lt_mul_succ_s24 (4 * M) (w + 1) (by omega); dsimp [K, g_cnt]; rw [Nat.mul_comm (w + 1)] at this; omega); have hK_le : K ≤ 5 * M := (by have := Nat.div_mul_le_self (4 * M) (w + 1); dsimp [K, g_cnt]; rw [Nat.add_mul, Nat.one_mul]; omega); have hL_eq : L_cut = 45 * M + 20 := (by dsimp [L_cut]; exact Nat.le_antisymm (Nat.max_le.mpr ⟨by omega, by omega⟩) (Nat.le_max_right _ _))
    have hreg2 := reg2_blocks_exact_s24 1 M (by omega); have hM3 : 8000 ≤ M ^ 3 := (by have := Nat.mul_le_mul (sq_le_sq_s24 hM) hM; rw [← Nat.pow_succ] at this; exact Nat.le_trans (by decide) this)
    have ht_ge : 3 * M ^ 3 ≤ t := (by dsimp [t]; rw [hreg2, Nat.one_mul, show M ^ 2 * (3 * M + 1) = 3 * M ^ 3 + M ^ 2 by rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm _ 3, ← Nat.pow_succ]]; omega); have hr_ge : 9 * M ^ 3 ≤ r := (by dsimp [r]; omega); have hr_72k : 72000 ≤ r := (by omega)
    have hk_bound : k ^ 3 ≤ 10 ^ 12 * r ^ 2 := by
      have h1 : k ^ 3 = 38002 ^ 3 * (M ^ 3) ^ 2 := (by dsimp [k]; rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm 2 3]); have h2 : (81 * 10 ^ 12) * (M ^ 3) ^ 2 ≤ 10 ^ 12 * r ^ 2 := (by rw [Nat.mul_comm 81, Nat.mul_assoc, show 81 * (M ^ 3) ^ 2 = (9 * M ^ 3) ^ 2 by rw [Nat.mul_pow, show (9 : Nat) ^ 2 = 81 by decide]]; exact Nat.mul_le_mul_left _ (sq_le_sq_s24 hr_ge))
      exact Nat.le_trans (by rw [h1]; exact Nat.mul_le_mul_right _ (by decide : 38002 ^ 3 ≤ 81 * 10 ^ 12)) h2
    have hlo := W_ext_len_ones_s24 1 M g_cnt w; have hW_len : W.length = N := (by dsimp [W, W_ext_swap, N, t, K]; rw [← Nat.mul_assoc 12]; exact hlo.1); have hW_ones : ones W = r := (by dsimp [W, W_ext_swap, r, t, K]; rw [← Nat.mul_assoc 12]; exact hlo.2)
    have hin_swap : InSwapNeighborhood k N r W := by
      apply deltaCyc_le_imp_inSwapNeighborhood k N r W (by omega) (by omega) (by omega) hW_len hW_ones
      refine Nat.le_trans (deltaCyc_le_l1Dist_s24 N r W (by omega)) ?_
      have hdstar : dStar N r = repeatWord t u0_s24 := (by rw [show N = t * 5 by dsimp [N]; omega, show r = t * 3 by dsimp [r]; omega, dStar_repeatWord_s24 t 5 3 (by omega) (by decide) (by decide), ← u0_eq_dStar53_s24])
      rw [hdstar]; have hl1 := W_ext_l1Dist_le_s24 1 M g_cnt w; have hK_sq : K ^ 2 ≤ 25 * M ^ 2 := (by have hsq : K ^ 2 ≤ (5 * M) ^ 2 := sq_le_sq_s24 hK_le; rw [Nat.mul_pow (5 : Nat) M 2, show (5 : Nat) ^ 2 = 25 by decide] at hsq; exact hsq); change l1DistNat (oneIndices (W_ext 1 M g_cnt w)) (oneIndices (repeatWord t u0_s24)) ≤ k; dsimp [t, K] at hl1 hK_sq ⊢; exact Nat.le_trans hl1 (by dsimp [k]; omega)
    have hcyc_full : ∀ L0, L_cut ≤ L0 → cycComplexity W L0 = N := fun L0 hLL => by
      have h := cycComplexity_W_ext_eq_s24 1 M g_cnt w L_cut hM (by decide) hw_ge2 (hg_pow (4 * M) w (by omega) hw_ge2 (by omega)) hK_lt (Nat.le_max_left _ _) (Nat.le_max_right _ _) (by change L_cut ≤ (W_ext 1 M g_cnt w).length; rw [show (W_ext 1 M g_cnt w).length = N from hW_len, hL_eq]; omega) L0 hLL
      have hW_len' : (W_ext 1 M g_cnt w).length = N := hW_len; change cycComplexity W L0 = (W_ext 1 M g_cnt w).length at h; rw [h, hW_len']
    refine ⟨t, N, r, k, rfl, rfl, (hcrit t (by omega)).1, (hcrit t (by omega)).2, hk_bound, hin_swap,
      hcyc_full L_cut (Nat.le_refl _), fun L hcomp => ?_⟩
    have hL_lt : L < L_cut := Classical.byContradiction (fun hge => absurd (hcyc_full L (by omega)) (by omega)); have hdef : 8 * K ≤ deficitMinus W := deficitMinus_W_ext_ge_s24 1 M g_cnt w (by omega); have hexp : 2 ^ L_cut < r * 3 ^ deficitMinus W := (by rw [hL_eq]; exact Nat.lt_of_lt_of_le (pow2_45_X_20_lt_s24 M K r hM (by omega) hr_72k) (Nat.mul_le_mul_left r (Nat.pow_le_pow_right (by decide) hdef)))
    refine ⟨Nat.pow_le_pow_right (by decide) (by omega), hexp, ?_⟩
    have hle_N : r * 3 ^ deficitMinus W ≤ N * (r * 3 ^ deficitMinus W) := Nat.le_mul_of_pos_left _ (by omega); rwa [← Nat.mul_assoc] at hle_N
  · intro w L_cut W; let g_cnt := (4 * M ^ 2) / (w + 1) + 1; let K := g_cnt * (w + 1); let t := 12 * K + reg2_blocks_s24 M M; let N := 5 * t; let r := 3 * t; let h := 184 * M ^ 2; have hM2 : 400 ≤ M ^ 2 := (by rw [Nat.pow_two]; exact Nat.mul_le_mul hM hM)
    have hM_le_M2 : M ≤ M ^ 2 := (by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)); have hce : ceilLog2 (16 * M ^ 2) ≤ M - 1 := ceilLog2_le_of_le_pow2 (16 * M ^ 2) (M - 1) (by omega) (exp2_M_ge20_ham_s24 M hM); have hw_ge2 : 2 ≤ w := Nat.le_max_left _ _; have hw1_le : w + 1 ≤ M := (by have h1 : w ≤ M - 1 := Nat.max_le.mpr ⟨by omega, hce⟩; omega)
    have h2w : 16 * M ^ 2 ≤ 2 ^ w := Nat.le_trans (le_pow_ceilLog2_s24 (16 * M ^ 2) (by omega)) (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)); have hK_lt2 : 4 * M ^ 2 < K := (by have := nat_div_lt_mul_succ_s24 (4 * M ^ 2) (w + 1) (by omega); dsimp [K, g_cnt]; rw [Nat.mul_comm (w + 1)] at this; omega)
    have hK_lt : 4 * M * M < K := (by rw [Nat.mul_assoc, ← Nat.pow_two]; exact hK_lt2); have hK_le : K ≤ 5 * M ^ 2 := (by have := Nat.div_mul_le_self (4 * M ^ 2) (w + 1); dsimp [K, g_cnt]; rw [Nat.add_mul, Nat.one_mul]; omega)
    have hL_eq : L_cut = 45 * M ^ 2 + 20 := (by dsimp [L_cut]; rw [show 45 * M * M + 20 = 45 * M ^ 2 + 20 by rw [Nat.pow_two]; ac_rfl]; exact Nat.le_antisymm (Nat.max_le.mpr ⟨by omega, by omega⟩) (Nat.le_max_right _ _)); have hreg2 := reg2_blocks_exact_s24 M M (by omega); have hM4 : M ^ 2 * M ^ 2 = M ^ 4 := (by rw [← Nat.pow_add])
    have hM3 : 3 * M ^ 4 ≤ M * M ^ 2 * (3 * M + 1) := (by rw [Nat.mul_add, Nat.mul_one]; have hmul : M * M ^ 2 * (3 * M) = 3 * (M ^ 2 * M ^ 2) := (by rw [Nat.mul_left_comm _ 3, show M * M ^ 2 * M = M ^ 2 * M ^ 2 by rw [Nat.pow_two]; ac_rfl]); rw [hmul, hM4]; omega)
    have hM2_le_M4 : M ^ 2 ≤ M ^ 4 := (by rw [← hM4]; exact Nat.le_mul_of_pos_left _ (by omega)); have ht_ge : 3 * M ^ 4 ≤ t := (by dsimp [t]; rw [hreg2]; omega); have hr_ge : 9 * M ^ 4 ≤ r := (by dsimp [r]; omega); have hr_72k : 72000 ≤ r := (by have h1 : 160000 ≤ M ^ 4 := (by rw [← hM4]; exact Nat.mul_le_mul hM2 hM2); omega)
    have hh_bound : h ^ 2 ≤ 85 ^ 2 * r := (by have h1 : h ^ 2 = 184 ^ 2 * M ^ 4 := (by dsimp [h]; rw [Nat.mul_pow, ← Nat.pow_mul]); have h2 : (85 ^ 2 * 9) * M ^ 4 ≤ 85 ^ 2 * r := (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hr_ge); exact Nat.le_trans (by rw [h1]; exact Nat.mul_le_mul_right _ (by decide : 184 ^ 2 ≤ 85 ^ 2 * 9)) h2)
    have hlo := W_ext_len_ones_s24 M M g_cnt w; have hW_len : W.length = N := (by dsimp [W, W_ext_ham, N, t, K]; rw [← Nat.mul_assoc 12]; exact hlo.1); have hW_ones : ones W = r := (by dsimp [W, W_ext_ham, r, t, K]; rw [← Nat.mul_assoc 12]; exact hlo.2)
    have hin_ham : InHammingBall h N r W := by
      refine ⟨hW_len, hW_ones, 0, by omega, ?_⟩
      have hdstar : rotL 0 (dStar N r) = repeatWord t u0_s24 := (by rw [rotL_zero, show N = t * 5 by dsimp [N]; omega, show r = t * 3 by dsimp [r]; omega, dStar_repeatWord_s24 t 5 3 (by omega) (by decide) (by decide), ← u0_eq_dStar53_s24])
      rw [hdstar]; have hhd := W_ext_hammingDist_le_s24 M M g_cnt w; dsimp only at hhd; rw [Nat.mul_assoc 12 g_cnt (w + 1)] at hhd; change hammingDist (W_ext M M g_cnt w) (repeatWord t u0_s24) ≤ 36 * K + 4 * M ^ 2 at hhd; change hammingDist (W_ext M M g_cnt w) (repeatWord t u0_s24) ≤ h; dsimp [h]; omega
    have hcyc_full : ∀ L0, L_cut ≤ L0 → cycComplexity W L0 = N := fun L0 hLL => by
      have h := cycComplexity_W_ext_eq_s24 M M g_cnt w L_cut hM (by omega) hw_ge2 (hg_pow (4 * M ^ 2) w (by omega) hw_ge2 (by omega)) hK_lt (Nat.le_max_left _ _) (Nat.le_max_right _ _) (by change L_cut ≤ (W_ext M M g_cnt w).length; rw [show (W_ext M M g_cnt w).length = N from hW_len, hL_eq]; omega) L0 hLL
      have hW_len' : (W_ext M M g_cnt w).length = N := hW_len; change cycComplexity W L0 = (W_ext M M g_cnt w).length at h; rw [h, hW_len']
    refine ⟨t, N, r, h, rfl, rfl, (hcrit t (by omega)).1, (hcrit t (by omega)).2, hh_bound, hin_ham,
      hcyc_full L_cut (Nat.le_refl _), fun L hcomp => ?_⟩
    have hL_lt : L < L_cut := Classical.byContradiction (fun hge => absurd (hcyc_full L (by omega)) (by omega)); have hdef : 8 * K ≤ deficitMinus W := deficitMinus_W_ext_ge_s24 M M g_cnt w (by omega); have hexp : 2 ^ L_cut < r * 3 ^ deficitMinus W := (by rw [hL_eq]; exact Nat.lt_of_lt_of_le (pow2_45_X_20_lt_s24 (M ^ 2) K r (by omega) hK_lt2 hr_72k) (Nat.mul_le_mul_left r (Nat.pow_le_pow_right (by decide) hdef)))
    refine ⟨Nat.pow_le_pow_right (by decide) (by omega), hexp, ?_⟩
    have hle_N : r * 3 ^ deficitMinus W ≤ N * (r * 3 ^ deficitMinus W) := Nat.le_mul_of_pos_left _ (by omega); rwa [← Nat.mul_assoc] at hle_N

/-! ## Section 4: Part II — Strict Two-Ball Incomparability (`T5` vs `T6`) -/
private def o4_s24 : List Bool := [true, true, true, true, false]
private theorem u0_len_s24 : u0_s24.length = 5 := rfl
private theorem z5_len_s24 : z5_s24.length = 5 := rfl
private theorem o4_len_s24 : o4_s24.length = 5 := rfl
private theorem m3_len_s24 : m3_s24.length = 5 := rfl
private theorem ones_u0_s24 : ones u0_s24 = 3 := rfl
private theorem ones_z5_s24 : ones z5_s24 = 0 := rfl
private theorem ones_o4_s24 : ones o4_s24 = 4 := rfl
private theorem ones_m3_s24 : ones m3_s24 = 3 := rfl
private theorem hd_z5_u0_s24 : hammingDist z5_s24 u0_s24 = 3 := by decide
private theorem hd_o4_u0_s24 : hammingDist o4_s24 u0_s24 = 1 := by decide
private theorem l1_m3_u0_s24 : l1DistNat (oneIndices m3_s24) (oneIndices u0_s24) = 1 := by decide
private theorem hd_m3_rotL_u0_s24 (j : Nat) (hj : j < 5) : 2 ≤ hammingDist m3_s24 (rotL j u0_s24) := (by decide : ∀ i ∈ List.range 5, 2 ≤ hammingDist m3_s24 (rotL i u0_s24)) j (List.mem_range.mpr hj)
private theorem hammingDist_repeatWord_diff_s24 (q : Nat) (u v : List Bool) (hl : u.length = v.length) : hammingDist (repeatWord q u) (repeatWord q v) = q * hammingDist u v := by
  induction q with | zero => simp [repeatWord, hammingDist] | succ q ih =>
    simp only [repeatWord, hammingDist_append_s24 _ _ _ _ hl, ih, Nat.succ_mul]; omega
private theorem l1DistNat_repeatWord_s24 (q : Nat) (u v : List Bool) (hl : u.length = v.length) (ho : ones u = ones v) : l1DistNat (oneIndices (repeatWord q u)) (oneIndices (repeatWord q v)) = q * l1DistNat (oneIndices u) (oneIndices v) := by
  induction q with | zero => simp [repeatWord, oneIndices, oneIndicesAux, l1DistNat] | succ q ih =>
    have hlen : (oneIndices u).length = (oneIndices v).length := (by rw [oneIndices_length_s24, oneIndices_length_s24, ho]); rw [repeatWord, repeatWord, oneIndices_append_s24, oneIndices_append_s24, l1DistNat_append_s24 _ _ _ _ hlen, ← hl, l1DistNat_map_add_s24, ih, Nat.succ_mul]; omega
private theorem ones_take_repeatWord_s24 (k m : Nat) (w : List Bool) (hk : k ≤ m) : ones ((repeatWord m w).take (k * w.length)) = k * ones w := by
  have hadd : repeatWord m w = repeatWord k w ++ repeatWord (m - k) w := (by rw [← repeatWord_add_s24, Nat.add_sub_cancel' hk]); have hlen : (repeatWord k w).length = k * w.length := repeatWord_length_s24 k w; rw [hadd, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega), ones_repeatWord_s24]
private theorem rotL_append_left_s24 (A B : List Bool) (hB : 0 < B.length) : rotL A.length (A ++ B) = B ++ A := by
  have hpos : A.length < (A ++ B).length := (by rw [List.length_append]; omega); unfold rotL; rw [if_neg (by omega), Nat.mod_eq_of_lt hpos]; dsimp only; rw [List.drop_append_of_le_length (Nat.le_refl _), List.drop_of_length_le (Nat.le_refl _), List.nil_append, List.take_append_of_le_length (Nat.le_refl _), List.take_of_length_le (Nat.le_refl _)]
private theorem ones_take_rotL_dStar_s24 (t k s : Nat) (hk : k ≤ t) : ones ((rotL s (dStar (5 * t) (3 * t))).take (5 * k)) = 3 * k := by
  by_cases ht0 : t = 0
  · subst ht0; rw [show k = 0 by omega]; simp [ones]
  · rw [show 5 * t = t * 5 by omega, show 3 * t = t * 3 by omega, dStar_repeatWord_s24 t 5 3 (by omega) (by decide) (by decide), ← u0_eq_dStar53_s24, rotL_repeatWord_s24 s t u0_s24 (by rw [u0_len_s24]; decide), u0_len_s24]
    have hlen : (rotL (s % 5) u0_s24).length = 5 := (by rw [rotL_length, u0_len_s24]); have hones : ones (rotL (s % 5) u0_s24) = 3 := (by rw [ones_rotL, ones_u0_s24]); rw [show 5 * k = k * (rotL (s % 5) u0_s24).length by rw [hlen]; omega, ones_take_repeatWord_s24 k t _ hk, hones]; omega
private def boolInt_p2_s24 (b : Bool) : Int := if b then 1 else 0
private def sumAbsNat_p2_s24 : Nat → (Nat → Int) → Nat | 0, _ => 0 | n + 1, f => sumAbsNat_p2_s24 n f + Int.natAbs (f n)
private theorem sumAbsNat_zero_p2_s24 (n : Nat) : sumAbsNat_p2_s24 n (fun _ => 0) = 0 := by
  induction n with | zero => rfl | succ n ih => simp [sumAbsNat_p2_s24, ih]
private theorem sumAbsNat_neg_p2_s24 (n : Nat) (f : Nat → Int) : sumAbsNat_p2_s24 n (fun e => -f e) = sumAbsNat_p2_s24 n f := by
  induction n with | zero => rfl | succ n ih => simp [sumAbsNat_p2_s24, ih, Int.natAbs_neg]
private theorem sumAbsNat_add_le_p2_s24 (n : Nat) (f g : Nat → Int) : sumAbsNat_p2_s24 n (fun e => f e + g e) ≤ sumAbsNat_p2_s24 n f + sumAbsNat_p2_s24 n g := by
  induction n with | zero => simp [sumAbsNat_p2_s24] | succ n ih =>
    simp only [sumAbsNat_p2_s24]; have h := Int.natAbs_add_le (f n) (g n); omega
private theorem sumAbsNat_sub_le_p2_s24 (n : Nat) (f g : Nat → Int) : sumAbsNat_p2_s24 n (fun e => f e - g e) ≤ sumAbsNat_p2_s24 n f + sumAbsNat_p2_s24 n g := by simpa [Int.sub_eq_add_neg, sumAbsNat_neg_p2_s24] using sumAbsNat_add_le_p2_s24 n f (fun e => -g e)
private theorem sumAbsNat_shift1_p2_s24 (N : Nat) (hN : 1 ≤ N) (g : Nat → Int) (hper : g N = g 0) : sumAbsNat_p2_s24 N (fun e => g (e + 1)) = sumAbsNat_p2_s24 N g := by
  have hshift : ∀ m, m < N → sumAbsNat_p2_s24 m (fun e => g (e + 1)) + Int.natAbs (g 0) = sumAbsNat_p2_s24 (m + 1) g := by
    intro m; induction m with
    | zero => intro _; simp [sumAbsNat_p2_s24]
    | succ m ih => intro hm; simp only [sumAbsNat_p2_s24] at *; have := ih (by omega); omega
  cases N with | zero => omega | succ N' =>
    have h1 := hshift N' (Nat.lt_succ_self N'); simp only [sumAbsNat_p2_s24] at h1 ⊢; rw [hper] at *; omega
private theorem sumAbsNat_rot_eq_p2_s24 (N c : Nat) (f : Nat → Int) (hper : ∀ e, f (e + N) = f e) (hN : 1 ≤ N) : sumAbsNat_p2_s24 N (fun e => f (e + c)) = sumAbsNat_p2_s24 N f := by
  induction c with | zero => simp | succ c ih =>
    have h1 : sumAbsNat_p2_s24 N (fun e => f (e + (c + 1))) = sumAbsNat_p2_s24 N (fun e => f ((e + 1) + c)) := (by congr 1; funext e; rw [← Nat.add_assoc, Nat.add_right_comm e c 1]); rw [h1, sumAbsNat_shift1_p2_s24 N hN (fun e => f (e + c)) (by dsimp; rw [Nat.add_comm N c, hper c, Nat.zero_add]), ih]
private theorem ones_take_succ_p2_s24 (w : List Bool) (n : Nat) (hn : n < w.length) : ones (w.take (n + 1)) = ones (w.take n) + (if w[n] then 1 else 0) := by
  induction w generalizing n with | nil => simp at hn | cons b rest ih =>
    cases n with | zero => cases b <;> simp [ones] | succ n' =>
      simp only [List.take_succ_cons, List.getElem_cons_succ]; cases b <;> simp only [ones] <;> rw [ih n' (by simp at hn; omega)] <;> omega
private theorem cyclicAdjSwap_flow_step_p2_s24 (u v : List Bool) (h : CyclicAdjSwap u v) (hu : 1 ≤ u.length) : ∃ phi : Nat → Int, (∀ e, phi (e + u.length) = phi e) ∧ (∀ e, phi ((e + 1) % u.length) - phi (e % u.length) = boolInt_p2_s24 (u[(e + 1) % u.length]!) - boolInt_p2_s24 (v[(e + 1) % u.length]!)) ∧ sumAbsNat_p2_s24 u.length phi ≤ 1 := by
  have hunit : ∀ (N j0 : Nat) (c : Int), j0 < N → Int.natAbs c ≤ 1 →
      ∃ phi : Nat → Int, (∀ e, phi (e + N) = phi e) ∧ (∀ e, phi e = if e % N = j0 then c else 0) ∧ sumAbsNat_p2_s24 N phi ≤ 1 := by
    intro N j0 c hj0 hc; refine ⟨fun e => if e % N = j0 then c else 0, fun e => by dsimp only; rw [Nat.add_mod_right], fun _ => rfl, ?_⟩
    have hrec : ∀ m, m ≤ N → sumAbsNat_p2_s24 m (fun e => if e % N = j0 then c else 0) = if j0 < m then Int.natAbs c else 0 := by
      intro m hm; induction m with | zero => simp [sumAbsNat_p2_s24] | succ m ihm =>
        simp only [sumAbsNat_p2_s24, ihm (by omega), Nat.mod_eq_of_lt (by omega : m < N)]; by_cases heq : m = j0
        · subst heq; simp [Nat.lt_succ_self, Nat.lt_irrefl]
        · by_cases hlt : j0 < m <;> simp [heq, hlt, show j0 < m + 1 ↔ j0 < m by omega]
    rw [hrec N (Nat.le_refl N), if_pos hj0]; exact hc
  have hget_int : ∀ (x y : Bool) (d1 d2 : List Bool) (t : Nat), t < (d1 ++ [x, y] ++ d2).length → (t < d1.length → (d1 ++ [x, y] ++ d2)[t]! = d1[t]!) ∧ (t = d1.length → (d1 ++ [x, y] ++ d2)[t]! = x) ∧
      (t = d1.length + 1 → (d1 ++ [x, y] ++ d2)[t]! = y) ∧ (d1.length + 2 ≤ t → (d1 ++ [x, y] ++ d2)[t]! = d2[t - (d1.length + 2)]!) := by
    intro x y d1 d2 t ht; simp only [List.append_assoc] at ht ⊢; refine ⟨fun hlt => ?_, fun h0 => ?_, fun h1 => ?_, fun hge => ?_⟩
    · rw [getElem!_pos (d1 ++ ([x, y] ++ d2)) t ht, List.getElem_append_left hlt, getElem!_pos d1 t hlt]
    · subst h0; rw [getElem!_pos (d1 ++ ([x, y] ++ d2)) d1.length ht]; simp [List.getElem_append_right]
    · subst h1; rw [getElem!_pos (d1 ++ ([x, y] ++ d2)) (d1.length + 1) ht]; simp [List.getElem_append_right, Nat.add_sub_cancel_left]
    · have htd2 : t - (d1.length + 2) < d2.length := by simp only [List.length_append, List.length_cons, List.length_nil] at ht; omega
      rw [getElem!_pos (d1 ++ ([x, y] ++ d2)) t ht, List.getElem_append_right (by omega), List.getElem_append_right (by simp; omega), getElem!_pos d2 _ htd2]; congr 1
  have hget_wrap : ∀ (x y : Bool) (w : List Bool) (t : Nat), t < ([x] ++ w ++ [y]).length →
      (t = 0 → ([x] ++ w ++ [y])[t]! = x) ∧ (t = w.length + 1 → ([x] ++ w ++ [y])[t]! = y) ∧ (t ≠ 0 → t ≠ w.length + 1 → ([x] ++ w ++ [y])[t]! = w[t - 1]!) := by
    intro x y w t ht; refine ⟨fun h0 => ?_, fun hp => ?_, fun hnz hnp => ?_⟩
    · subst h0; simp
    · subst hp; rw [getElem!_pos ([x] ++ w ++ [y]) (w.length + 1) ht, List.getElem_append_right (by simp)]; simp
    · have htw : t - 1 < w.length := by simp only [List.length_append, List.length_cons, List.length_nil] at ht; omega
      rw [getElem!_pos ([x] ++ w ++ [y]) t ht]; conv => lhs; arg 1; rw [List.append_assoc]
      rw [List.getElem_append_right (by simp; omega), List.getElem_append_left (by simp; omega), getElem!_pos w _ htw]; congr 1
  have h_interior_10 : ∀ d1 d2 : List Bool, ∃ phi : Nat → Int, (∀ e, phi (e + (d1 ++ [true, false] ++ d2).length) = phi e) ∧ (∀ e, phi ((e + 1) % (d1 ++ [true, false] ++ d2).length) - phi (e % (d1 ++ [true, false] ++ d2).length) = boolInt_p2_s24 ((d1 ++ [true, false] ++ d2)[(e + 1) % (d1 ++ [true, false] ++ d2).length]!) - boolInt_p2_s24 ((d1 ++ [false, true] ++ d2)[(e + 1) % (d1 ++ [true, false] ++ d2).length]!)) ∧
      sumAbsNat_p2_s24 (d1 ++ [true, false] ++ d2).length phi ≤ 1 := by
    intro d1 d2; let N := (d1 ++ [true, false] ++ d2).length; have hN_eq : N = d1.length + 2 + d2.length := (by dsimp [N]; simp [List.length_append]; omega); have hN_eq2 : (d1 ++ [false, true] ++ d2).length = N := (by dsimp [N]; simp [List.length_append]); obtain ⟨phi, hper, hval, hsum⟩ := hunit N d1.length 1 (by omega) (by decide)
    have hphi_mod : ∀ t, phi (t % N) = if t % N = d1.length then 1 else 0 := fun t => by rw [hval, Nat.mod_mod]
    refine ⟨phi, hper, fun e => ?_, hsum⟩; rw [hphi_mod (e + 1), hphi_mod e]
    have hmod_iff : ∀ t, t % N = d1.length → (t + 1) % N = d1.length + 1 := fun t ht => (by rw [Nat.add_mod, ht, Nat.mod_eq_of_lt (by omega : 1 < N), Nat.mod_eq_of_lt (by omega : d1.length + 1 < N)]); by_cases h1 : (e + 1) % N = d1.length
    · have h0 : e % N ≠ d1.length := fun h => by have := hmod_iff e h; omega
      rw [if_pos h1, if_neg h0, Int.sub_zero, h1, (hget_int true false d1 d2 d1.length (by omega)).2.1 rfl, (hget_int false true d1 d2 d1.length (by omega)).2.1 rfl]; decide
    · by_cases h0 : e % N = d1.length
      · have h1_eq := hmod_iff e h0; rw [if_neg h1, if_pos h0, Int.zero_sub, h1_eq, (hget_int true false d1 d2 (d1.length + 1) (by omega)).2.2.1 rfl, (hget_int false true d1 d2 (d1.length + 1) (by omega)).2.2.1 rfl]; decide
      · have h1_ne : (e + 1) % N ≠ d1.length + 1 := by
          intro heq; apply h0; have hadd := Nat.add_mod e 1 N; rw [heq, Nat.mod_eq_of_lt (by omega : 1 < N)] at hadd
          have he_lt := Nat.mod_lt e (by omega : 0 < N); by_cases hltN : e % N + 1 < N
          · rw [Nat.mod_eq_of_lt hltN] at hadd; omega
          · rw [show e % N + 1 = N by omega, Nat.mod_self] at hadd; omega
        rw [if_neg h1, if_neg h0, Int.sub_self]; let idx := (e + 1) % N; have hidx_lt : idx < N := Nat.mod_lt _ (by omega); have ga := hget_int true false d1 d2 idx (by omega); have gb := hget_int false true d1 d2 idx (by omega); by_cases hlt : idx < d1.length
        · rw [ga.1 hlt, gb.1 hlt]; omega
        · rw [ga.2.2.2 (by omega), gb.2.2.2 (by omega)]; omega
  have h_wrap_10 : ∀ w : List Bool, ∃ phi : Nat → Int, (∀ e, phi (e + ([true] ++ w ++ [false]).length) = phi e) ∧ (∀ e, phi ((e + 1) % ([true] ++ w ++ [false]).length) - phi (e % ([true] ++ w ++ [false]).length) = boolInt_p2_s24 (([true] ++ w ++ [false])[(e + 1) % ([true] ++ w ++ [false]).length]!) - boolInt_p2_s24 (([false] ++ w ++ [true])[(e + 1) % ([true] ++ w ++ [false]).length]!)) ∧
      sumAbsNat_p2_s24 ([true] ++ w ++ [false]).length phi ≤ 1 := by
    intro w; let N := ([true] ++ w ++ [false]).length; have hN_eq : N = w.length + 2 := (by dsimp [N]; simp [List.length_append]); have hN_eq2 : ([false] ++ w ++ [true]).length = N := (by dsimp [N]; simp [List.length_append]); obtain ⟨phi, hper, hval, hsum⟩ := hunit N (w.length + 1) (-1) (by omega) (by decide)
    have hphi_mod : ∀ t, phi (t % N) = if t % N = w.length + 1 then -1 else 0 := fun t => by rw [hval, Nat.mod_mod]
    refine ⟨phi, hper, fun e => ?_, hsum⟩; rw [hphi_mod (e + 1), hphi_mod e]
    have hmod0 : ∀ t, t % N = w.length + 1 → (t + 1) % N = 0 := fun t ht => by rw [Nat.add_mod, ht, Nat.mod_eq_of_lt (by omega : 1 < N), hN_eq]; simp
    by_cases h1 : (e + 1) % N = w.length + 1
    · have h0 : e % N ≠ w.length + 1 := fun h => by have := hmod0 e h; omega
      rw [if_pos h1, if_neg h0, Int.sub_zero, h1, (hget_wrap true false w (w.length + 1) (by omega)).2.1 rfl, (hget_wrap false true w (w.length + 1) (by omega)).2.1 rfl]; decide
    · by_cases h0 : e % N = w.length + 1
      · have hz := hmod0 e h0; rw [if_neg h1, if_pos h0, Int.zero_sub, hz, (hget_wrap true false w 0 (by omega)).1 rfl, (hget_wrap false true w 0 (by omega)).1 rfl]; decide
      · have hnz : (e + 1) % N ≠ 0 := by
          intro hz; apply h0; have hadd := Nat.add_mod e 1 N; rw [hz, Nat.mod_eq_of_lt (by omega : 1 < N)] at hadd
          have he_lt := Nat.mod_lt e (by omega : 0 < N); by_cases hltN : e % N + 1 < N
          · rw [Nat.mod_eq_of_lt hltN] at hadd; omega
          · omega
        rw [if_neg h1, if_neg h0, Int.sub_self]; let idx := (e + 1) % N; have hidx_lt : idx < N := Nat.mod_lt _ (by omega); rw [(hget_wrap true false w idx (by omega)).2.2 hnz h1, (hget_wrap false true w idx (by omega)).2.2 hnz h1]; omega
  have hlen_eq := h.length_eq
  cases h with
  | interior_10 d1 d2 => exact h_interior_10 d1 d2
  | interior_01 d1 d2 => obtain ⟨phi, hper, hcons, hsum⟩ := h_interior_10 d1 d2; exact ⟨fun e => -phi e, fun e => by dsimp only; rw [hlen_eq, hper], fun e => by dsimp only; have h1 := hcons e; rw [← hlen_eq] at h1; omega, by rw [hlen_eq, sumAbsNat_neg_p2_s24]; exact hsum⟩
  | wrap_10 w => exact h_wrap_10 w
  | wrap_01 w => obtain ⟨phi, hper, hcons, hsum⟩ := h_wrap_10 w; exact ⟨fun e => -phi e, fun e => by dsimp only; rw [hlen_eq, hper], fun e => by dsimp only; have h1 := hcons e; rw [← hlen_eq] at h1; omega, by rw [hlen_eq, sumAbsNat_neg_p2_s24]; exact hsum⟩
private theorem cyclicSwapSteps_cutSum_le_p2_s24 (k N n : Nat) (u v : List Bool) (hN : 1 ≤ N) (hu : u.length = N) (hn : n ≤ N) (hsteps : CyclicSwapSteps k u v) : sumAbsNat_p2_s24 N (fun e => (ones ((rotL e u).take n) : Int) - (ones ((rotL e v).take n) : Int)) ≤ 2 * k := by
  have hflow : ∀ (k0 : Nat) (a b : List Bool), 1 ≤ a.length → CyclicSwapSteps k0 a b →
      ∃ phi : Nat → Int, (∀ e, phi (e + a.length) = phi e) ∧ (∀ e, phi ((e + 1) % a.length) - phi (e % a.length) = boolInt_p2_s24 (a[(e + 1) % a.length]!) - boolInt_p2_s24 (b[(e + 1) % a.length]!)) ∧
        sumAbsNat_p2_s24 a.length phi ≤ k0 := by
    intro k0 a b ha hst; induction hst with
    | refl d => exact ⟨fun _ => 0, fun _ => rfl, fun _ => by simp, by rw [sumAbsNat_zero_p2_s24]; exact Nat.zero_le _⟩
    | @step k1 a1 b1 c1 hab hbc ih =>
      have hb : 1 ≤ b1.length := (by rw [← hab.length_eq]; exact ha); obtain ⟨phi1, hper1, hcons1, hsum1⟩ := cyclicAdjSwap_flow_step_p2_s24 a1 b1 hab ha; obtain ⟨phi2, hper2, hcons2, hsum2⟩ := ih hb; rw [← hab.length_eq] at hper2 hcons2 hsum2; refine ⟨fun e => phi1 e + phi2 e, fun e => by dsimp only; rw [hper1, hper2], fun e => ?_, ?_⟩
      · dsimp only; have h1 := hcons1 e; have h2 := hcons2 e; omega
      · exact Nat.le_trans (sumAbsNat_add_le_p2_s24 a1.length phi1 phi2) (by omega)
  have hv_len : v.length = N := (by rw [← hsteps.length_eq, hu]); obtain ⟨phi, hper, hcons, hsum⟩ := hflow k u v (by omega) hsteps; rw [hu] at hper hcons hsum
  have hphi_take : ∀ (m e : Nat), m ≤ N → phi ((e + m) % N) - phi (e % N) = (ones ((rotL (e + 1) u).take m) : Int) - (ones ((rotL (e + 1) v).take m) : Int) := by
    intro m; induction m with | zero => intro e _; simp [ones] | succ m ihm =>
      intro e hm; have ihm' := ihm e (by omega); have hst := hcons (e + m); have he1 : (e + m + 1) % N = (e + (m + 1)) % N := (by rw [Nat.add_assoc])
      have htu : ones ((rotL (e + 1) u).take (m + 1)) = ones ((rotL (e + 1) u).take m) + (if u[(e + m + 1) % N]! then 1 else 0) := (by have hl : m < (rotL (e + 1) u).length := (by rw [rotL_length, hu]; omega); rw [ones_take_succ_p2_s24 _ m hl, rotL_getElem (e + 1) u m hl, ← getElem!_pos u ((e + 1 + m) % u.length) (Nat.mod_lt _ (by omega)), hu, show e + 1 + m = e + m + 1 by omega])
      have htv : ones ((rotL (e + 1) v).take (m + 1)) = ones ((rotL (e + 1) v).take m) + (if v[(e + m + 1) % N]! then 1 else 0) := (by have hl : m < (rotL (e + 1) v).length := (by rw [rotL_length, hv_len]; omega); rw [ones_take_succ_p2_s24 _ m hl, rotL_getElem (e + 1) v m hl, ← getElem!_pos v ((e + 1 + m) % v.length) (Nat.mod_lt _ (by omega)), hv_len, show e + 1 + m = e + m + 1 by omega]); rw [he1] at hst
      have h1 : (↑(ones ((rotL (e + 1) u).take (m + 1))) : Int) = (↑(ones ((rotL (e + 1) u).take m)) : Int) + boolInt_p2_s24 u[(e + m + 1) % N]! := (by rw [htu]; cases u[(e + m + 1) % N]! <;> simp [boolInt_p2_s24] <;> omega)
      have h2 : (↑(ones ((rotL (e + 1) v).take (m + 1))) : Int) = (↑(ones ((rotL (e + 1) v).take m)) : Int) + boolInt_p2_s24 v[(e + m + 1) % N]! := (by rw [htv]; cases v[(e + m + 1) % N]! <;> simp [boolInt_p2_s24] <;> omega); rw [show e + (m + 1) = e + m + 1 by omega] at hst ⊢; rw [h1, h2]; omega
  have hper_mod : ∀ x, phi (x % N) = phi x := by
    intro x; have heq : (x / N) * N + x % N = x := by have := Nat.div_add_mod x N; rw [Nat.mul_comm] at this; exact this
    have hmul : ∀ q y, phi (q * N + y) = phi y := by
      intro q; induction q with | zero => intro y; simp | succ q ihq => intro y; rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N y, ← Nat.add_assoc, hper, ihq]
    conv => rhs; rw [← heq, hmul]
  have heq_f : ∀ e, (ones ((rotL (e + 1) u).take n) : Int) - (ones ((rotL (e + 1) v).take n) : Int) = phi (e + n) - phi e := fun e => (by have h := hphi_take n e hn; rw [hper_mod, hper_mod] at h; exact h.symm)
  have hshift_eq : sumAbsNat_p2_s24 N (fun e => (ones ((rotL e u).take n) : Int) - (ones ((rotL e v).take n) : Int)) =
      sumAbsNat_p2_s24 N (fun e => (ones ((rotL (e + 1) u).take n) : Int) - (ones ((rotL (e + 1) v).take n) : Int)) := by
    refine (sumAbsNat_shift1_p2_s24 N hN _ ?_).symm
    have hrNu : rotL N u = u := (by rw [← rotL_mod N u, hu, Nat.mod_self, rotL_zero]); have hrNv : rotL N v = v := (by rw [← rotL_mod N v, hv_len, Nat.mod_self, rotL_zero]); rw [hrNu, hrNv, rotL_zero, rotL_zero]
  rw [hshift_eq]
  have hcongr_sum : ∀ m (f g : Nat → Int), (∀ e, f e = g e) → sumAbsNat_p2_s24 m f = sumAbsNat_p2_s24 m g := by
    intro m f g hfg; induction m with | zero => rfl | succ m ih => simp only [sumAbsNat_p2_s24, ih, hfg]
  rw [hcongr_sum N _ _ heq_f]; have htri := sumAbsNat_sub_le_p2_s24 N (fun e => phi (e + n)) phi; rw [sumAbsNat_rot_eq_p2_s24 N n phi hper hN] at htri; omega
private theorem H_T6_12000_ge_61_s24 : 61 ≤ H_T6 12000 := by have ht1 : H_T6_T1 12000 = 61 := H_T6_T1_eq_linear_below (by decide) (by decide); have ht2 : 34000 ≤ H_T6_T2_mono 623217985 := H_T6_T2_mono_623217985_bounds.1; unfold H_T6; simp only [show (12000 : Nat) ≠ 0 by decide, show (12000 : Nat) < 623217985 by decide, ↓reduceIte, ht1]; exact Nat.le_trans (Nat.le_min.mpr ⟨Nat.le_refl _, by omega⟩) (Nat.le_max_right _ _)
private theorem H_T6_le_lin200_s24 (r : Nat) (hr : 1 ≤ r) : H_T6 r ≤ 1 + r / 200 := by
  by_cases hbig : r < 623217985
  · unfold H_T6; simp only [show r ≠ 0 by omega, hbig, ↓reduceIte]; exact Nat.max_le.mpr ⟨by omega, Nat.le_trans (Nat.min_le_left _ _) (H_T6_T1_le_lin_s24 r (by omega))⟩
  · unfold H_T6; simp only [show r ≠ 0 by omega, hbig, ↓reduceIte]; exact Nat.max_le.mpr ⟨by omega, Nat.min_le_right _ _⟩
private theorem H_T6_sq_le_2r_s24 (r : Nat) (hr : 12000 ≤ r) : (H_T6 r) ^ 2 ≤ 2 * r := by
  by_cases hr47 : r < 47468
  · have hle : H_T6 r ≤ 1 + r / 200 := H_T6_le_lin200_s24 r (by omega); let q := r / 200; have hq_lo : 60 ≤ q := (by dsimp [q]; omega); have hq_hi : q ≤ 237 := (by dsimp [q]; omega)
    have hq_sq : (q + 1) ^ 2 ≤ 400 * q := (by have h1 : (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 := (by rw [sq_add_s24]; omega); have h2 : q ^ 2 ≤ 237 * q := (by rw [Nat.pow_two]; exact Nat.mul_le_mul_right q hq_hi); omega); have hr_ge : 200 * q ≤ r := (by dsimp [q]; rw [Nat.mul_comm]; exact Nat.div_mul_le_self r 200); exact Nat.le_trans (sq_le_sq_s24 (by omega : H_T6 r ≤ q + 1)) (by omega)
  · by_cases hbig : r < 623217985
    · have hle_mono : H_T6 r ≤ H_T6_T1_mono r := by
        have ht1 : H_T6_T1 r ≤ H_T6_T1_mono r := (by unfold H_T6_T1; simp only [show r ≠ 0 by omega, show ¬ (r < 1636) by omega, hr47, ↓reduceIte]; have h1 := H_T6_T1_mono_47468_ge_261 r (by omega); exact Nat.max_le.mpr ⟨by omega, Nat.min_le_left _ _⟩)
        unfold H_T6; simp only [show r ≠ 0 by omega, hbig, ↓reduceIte]; have h1 := H_T6_T1_ge_one_s24 r (by omega); exact Nat.max_le.mpr ⟨by omega, Nat.le_trans (Nat.min_le_left _ _) ht1⟩
      have hsub := Nat.le_trans hle_mono (H_T6_T1_mono_le_sub2 (by omega)); exact Nat.le_trans (sq_le_sq_s24 (by omega : H_T6 r ≤ natSqrt (2 * r))) (natSqrt_spec (2 * r)).1
    · have hle_mono : H_T6 r ≤ H_T6_T2_mono r := by
        unfold H_T6; simp only [show r ≠ 0 by omega, hbig, ↓reduceIte]; have h2 := Nat.le_trans (by decide : 1 ≤ 34000) (Nat.le_trans H_T6_T2_mono_623217985_bounds.1 (H_T6_T2_mono_mono_s24 (by omega : 623217985 ≤ r))); exact Nat.max_le.mpr ⟨h2, Nat.min_le_left _ _⟩
      have hsub := Nat.le_trans hle_mono (H_T6_T2_mono_le_sub2 (by omega)); exact Nat.le_trans (sq_le_sq_s24 (by omega : H_T6 r ≤ natSqrt (2 * r))) (natSqrt_spec (2 * r)).1
private def K_closed_7_p2_s24 (r : Nat) : Nat := natSqrt (1054 * r / 665) - (8 * bitLen r + 15)
private theorem K_closed_mono_eq_p2_s24 (r : Nat) : K_closed_mono r = (if r < 2 ^ 15 then 0 else max (K_closed_7_p2_s24 r) (K_closed_7_p2_s24 (2 ^ (bitLen r - 1) - 1))) := rfl
private theorem K_T5_le_div50_s24 (r : Nat) (hr : 12000 ≤ r) : K_T5 r ≤ r / 50 := by
  have h10 : 10 ≤ r / 50 := (by omega); have h150 : r / 150 ≤ r / 50 := nat_div_le_of_le_denom_s24 (by decide) (by decide); have hsq50 : 2 * r ≤ (r / 50) ^ 2 := (by let q := r / 50; have hq : 240 ≤ q := (by dsimp [q]; omega); have hqq : 240 * q ≤ q ^ 2 := (by rw [Nat.pow_two]; exact Nat.mul_le_mul_right q hq); have hrl : r < 50 * (q + 1) := nat_div_lt_mul_succ_s24 r 50 (by decide); change 2 * r ≤ q ^ 2; omega)
  have hns : natSqrt (2 * r) ≤ r / 50 := Classical.byContradiction (fun hgt => by
    have h1 := le_natSqrt_iff_s24.mp (by omega : r / 50 + 1 ≤ natSqrt (2 * r)); have hlt_sq : (r / 50) ^ 2 < (r / 50 + 1) ^ 2 := (by rw [sq_add_s24]; omega)
    omega)
  have hkclosed : K_closed_mono r ≤ r / 50 := by
    rw [K_closed_mono_eq_p2_s24]; split
    · exact Nat.zero_le _
    · next hnot => have hp_le : 2 ^ (bitLen r - 1) - 1 ≤ r := (by have := ((bitLen_spec r).2 (by omega)).1; omega); exact Nat.le_trans (Nat.max_le.mpr ⟨by unfold K_closed_7_p2_s24; exact Nat.le_trans (Nat.sub_le _ _) (natSqrt_mono_s24 (by omega)), by unfold K_closed_7_p2_s24; exact Nat.le_trans (Nat.sub_le _ _) (natSqrt_mono_s24 (by omega))⟩) hns
  have hkfarey : K_Farey_s24 r ≤ r / 50 := by
    unfold K_Farey_s24; let m := r / 50 + 1
    have hlt : (19 * r + 5766) / 6 < (2 * m + 33) ^ 2 := by
      have hm_ge : 241 ≤ m := (by dsimp [m]; omega); have hrm : r < 50 * m := nat_div_lt_mul_succ_s24 r 50 (by decide); have hmm : 241 * m ≤ m ^ 2 := (by rw [Nat.pow_two]; exact Nat.mul_le_mul_right m hm_ge); have h4mm : 4 * (241 * m) ≤ 4 * m ^ 2 := Nat.mul_le_mul_left 4 hmm; have hexp : (2 * m + 33) ^ 2 = 4 * m ^ 2 + 132 * m + 1089 := (by rw [sq_add_s24, Nat.mul_pow, show (2 : Nat) ^ 2 = 4 by decide]; omega); omega
    have hns_lt : natSqrt ((19 * r + 5766) / 6) < 2 * m + 33 := Classical.byContradiction (fun hge => absurd (le_natSqrt_iff_s24.mp (by omega : 2 * m + 33 ≤ natSqrt ((19 * r + 5766) / 6))) (by omega)); omega
  by_cases hbig : r < 623217985
  · unfold K_T5; simp only [hbig, ↓reduceIte]; have ht1 : K_T5_T1 r ≤ r / 50 := (by unfold K_T5_T1; exact Nat.max_le.mpr ⟨h10, Nat.max_le.mpr ⟨hkfarey, Nat.le_trans (Nat.min_le_right _ _) h150⟩⟩); exact Nat.max_le.mpr ⟨h10, Nat.max_le.mpr ⟨hkfarey, Nat.max_le.mpr ⟨hkclosed, Nat.le_trans (Nat.min_le_left _ _) ht1⟩⟩⟩
  · unfold K_T5; simp only [hbig, ↓reduceIte]; exact Nat.max_le.mpr ⟨h10, Nat.max_le.mpr ⟨hkclosed, Nat.le_trans (Nat.min_le_right _ _) h150⟩⟩
private theorem K_T5_12000_ge_82_s24 (r : Nat) (hr : r = 12000) : 82 ≤ K_T5 r := by have hns : 197 ≤ natSqrt ((19 * r + 5766) / 6) := le_natSqrt_iff_s24.mpr (by subst hr; decide); have hf : 82 ≤ K_Farey_s24 r := (by unfold K_Farey_s24; omega); unfold K_T5; rw [if_pos (by omega)]; exact Nat.le_trans hf (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
private theorem K_T5_32600_ge_200_s24 (r R : Nat) (hr : r = 32600) (hR : R = 623217985) : 200 ≤ K_T5 r := by
  have hc_ge : 40 ≤ natCbrt (2 * r) := le_natCbrt_iff.mpr (by subst hr; decide); have hraw : 337 ≤ K_T5_T1_raw r := (by unfold K_T5_T1_raw; dsimp only; rw [if_neg (by omega)]; have hdiv := div_mono_s24 (by decide : 0 < 2) (sq_le_sq_s24 (by omega : 26 ≤ natCbrt (2 * r) - 14)); omega)
  have ht1 : 200 ≤ K_T5_T1 r := (by unfold K_T5_T1; exact Nat.le_trans (Nat.le_min.mpr ⟨by omega, by omega⟩) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))); have hbl : bitLen R = 30 := bitLen_eq_of_bounds_s24 (by decide) (by subst hR; decide) (by subst hR; decide); have hM : (M_T5_T2 R + 15) / 3 = 106 := (by unfold M_T5_T2; rw [hbl]); have hc2 : 1076 ≤ natCbrt (2 * R) := le_natCbrt_iff.mpr (by subst hR; decide)
  have ht2 : 200 ≤ K_T5_T2_mono R := (by unfold K_T5_T2_mono K_T5_T2_raw; rw [if_neg (by omega), if_neg (by omega), hM, if_neg (by omega)]; have hdiv := div_mono_s24 (by decide : 0 < 2) (sq_le_sq_s24 (by omega : 970 ≤ natCbrt (2 * R) - 106)); exact Nat.le_trans (by omega : 200 ≤ (natCbrt (2 * R) - 106) ^ 2 / 2 - 1) (Nat.le_max_left _ _))
  unfold K_T5; rw [if_pos (by omega)]; exact Nat.le_trans (by rw [← hR]; exact Nat.le_min.mpr ⟨ht1, ht2⟩) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
private theorem H_T6_lt_two_K_T5_s24 (r : Nat) (hr : 12000 ≤ r) : H_T6 r < 2 * K_T5 r := by
  have hk82 : 82 ≤ K_T5 r := Nat.le_trans (K_T5_12000_ge_82_s24 12000 rfl) (K_T5_mono hr); by_cases h1 : r < 32600
  · have hle : H_T6 r ≤ 163 := Nat.le_trans (H_T6_le_lin200_s24 r (by omega)) (by omega); omega
  · by_cases h2 : r < 62000
    · have hk200 : 200 ≤ K_T5 r := Nat.le_trans (K_T5_32600_ge_200_s24 32600 623217985 rfl rfl) (K_T5_mono (by omega)); have hle : H_T6 r ≤ 310 := Nat.le_trans (H_T6_le_lin200_s24 r (by omega)) (by omega); omega
    · have hr62 : 62000 ≤ r := by omega
      have hsq : (H_T6 r) ^ 2 ≤ 2 * r := H_T6_sq_le_2r_s24 r hr; have hr23 : r ^ 2 ≤ 400 * (K_T5 r + 1) ^ 3 := (kappa_T5_global_r23_lb.1 r (by omega)).1
      have hkap_le : 10 * (K_T5 r + 1) ^ 6 ≤ 11 * (K_T5 r) ^ 6 := by
        have hp6 := Nat.pow_le_pow_left (by omega : 82 * (K_T5 r + 1) ≤ 83 * K_T5 r) 6; rw [Nat.mul_pow, Nat.mul_pow] at hp6
        have hfin : 82 ^ 6 * (10 * (K_T5 r + 1) ^ 6) ≤ 82 ^ 6 * (11 * (K_T5 r) ^ 6) := calc
          82 ^ 6 * (10 * (K_T5 r + 1) ^ 6) = 10 * (82 ^ 6 * (K_T5 r + 1) ^ 6) := by ac_rfl
          _ ≤ 10 * (83 ^ 6 * (K_T5 r) ^ 6) := Nat.mul_le_mul_left 10 hp6
          _ = (10 * 83 ^ 6) * (K_T5 r) ^ 6 := by ac_rfl
          _ ≤ (11 * 82 ^ 6) * (K_T5 r) ^ 6 := Nat.mul_le_mul_right _ (by decide : 10 * 83 ^ 6 ≤ 11 * 82 ^ 6)
          _ = 82 ^ 6 * (11 * (K_T5 r) ^ 6) := by ac_rfl
        exact Nat.le_of_mul_le_mul_left hfin (by decide)
      have hH6 : (H_T6 r) ^ 6 ≤ 8 * r ^ 3 := (by have hp3 := Nat.pow_le_pow_left hsq 3; rwa [← Nat.pow_mul, Nat.mul_pow, show 2 ^ 3 = 8 by decide] at hp3); have hR4 : r ^ 4 ≤ 160000 * (K_T5 r + 1) ^ 6 := (by have hp2 := Nat.pow_le_pow_left hr23 2; rwa [← Nat.pow_mul, Nat.mul_pow, show 400 ^ 2 = 160000 by decide, ← Nat.pow_mul] at hp2)
      have h62r : 176000 * (8 * r ^ 3) < 23 * r ^ 4 := by
        have h23 := Nat.mul_le_mul_left 23 (by rw [show (4 : Nat) = 1 + 3 by decide, Nat.pow_add, Nat.pow_one]; exact Nat.mul_le_mul_right _ hr62 : 62000 * r ^ 3 ≤ r ^ 4); rw [← Nat.mul_assoc, show 23 * 62000 = 1426000 by decide] at h23; rw [← Nat.mul_assoc, show 176000 * 8 = 1408000 by decide]; exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by decide : 1408000 < 1426000) (Nat.pow_pos (by omega))) h23
      have hcmp : 176000 * (H_T6 r) ^ 6 < 176000 * (2 * K_T5 r) ^ 6 := calc
        176000 * (H_T6 r) ^ 6 ≤ 176000 * (8 * r ^ 3) := Nat.mul_le_mul_left _ hH6
        _ < 23 * r ^ 4 := h62r
        _ ≤ 23 * (160000 * (K_T5 r + 1) ^ 6) := Nat.mul_le_mul_left 23 hR4
        _ = 368000 * (10 * (K_T5 r + 1) ^ 6) := by rw [← Nat.mul_assoc, show 23 * 160000 = 368000 * 10 by decide, Nat.mul_assoc]
        _ ≤ 368000 * (11 * (K_T5 r) ^ 6) := Nat.mul_le_mul_left _ hkap_le
        _ ≤ 176000 * 64 * (K_T5 r) ^ 6 := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)
        _ = 176000 * (2 * K_T5 r) ^ 6 := by rw [Nat.mul_pow, show (2 : Nat) ^ 6 = 64 by decide]; ac_rfl
      have h6lt : (H_T6 r) ^ 6 < (2 * K_T5 r) ^ 6 := Nat.lt_of_mul_lt_mul_left hcmp; exact Classical.byContradiction (fun hge => absurd (Nat.pow_le_pow_left (by omega : 2 * K_T5 r ≤ H_T6 r) 6) (by omega))

/-- Part II (Direction A): Explicit `L^0` Hamming-ball family outside the `T5` swap ball. -/
theorem inHammingBall_not_inSwapNeighborhood_family (t : Nat) (ht : 4000 ≤ t) : let N := 5 * t; let r := 3 * t
    ∃ W : List Bool, W.length = N ∧ ones W = r ∧ InHammingBall (H_T6 r) N r W ∧ ¬ InSwapNeighborhood (K_T5 r) N r W := by
  intro N r; have hr_ge : 12000 ≤ r := by dsimp [r]; omega
  let m := H_T6 r / 6; let t1 := t / 2; have hm_ge : 10 ≤ m := (by have := Nat.le_trans H_T6_12000_ge_61_s24 (H_T6_mono hr_ge); dsimp [m]; omega); have hH_ub : H_T6 r ≤ 1 + r / 200 := H_T6_le_lin200_s24 r (by omega); have hm_le_t1 : m ≤ t1 := (by dsimp [m, t1, r] at *; omega)
  have hm3_le : 3 * m ≤ t - t1 := (by dsimp [m, t1, r] at *; omega); have hsum_t : m + (t1 - m) + 3 * m + (t - t1 - 3 * m) = t := (by omega); let W := repeatWord m z5_s24 ++ repeatWord (t1 - m) u0_s24 ++ repeatWord (3 * m) o4_s24 ++ repeatWord (t - t1 - 3 * m) u0_s24; have hW_len : W.length = N := (by dsimp [W, N]; simp only [List.length_append, repeatWord_length_s24, z5_len_s24, u0_len_s24, o4_len_s24]; omega)
  have hW_ones : ones W = r := (by dsimp [W, r]; simp only [ones_append, ones_repeatWord_s24, ones_z5_s24, ones_u0_s24, ones_o4_s24]; omega)
  have hin_ham : InHammingBall (H_T6 r) N r W := by
    refine ⟨hW_len, hW_ones, 0, by dsimp [N]; omega, ?_⟩
    have hdstar : rotL 0 (dStar N r) = repeatWord t u0_s24 := (by rw [rotL_zero, show N = t * 5 by dsimp [N]; omega, show r = t * 3 by dsimp [r]; omega, dStar_repeatWord_s24 t 5 3 (by omega) (by decide) (by decide), ← u0_eq_dStar53_s24])
    have hsplit : repeatWord t u0_s24 = repeatWord m u0_s24 ++ repeatWord (t1 - m) u0_s24 ++ repeatWord (3 * m) u0_s24 ++ repeatWord (t - t1 - 3 * m) u0_s24 := (by rw [← repeatWord_add_s24, ← repeatWord_add_s24, ← repeatWord_add_s24, hsum_t]); rw [hdstar, hsplit]; dsimp [W]
    rw [hammingDist_append_s24 _ _ _ _ (by simp [repeatWord_length_s24, u0_len_s24, o4_len_s24, z5_len_s24]), hammingDist_append_s24 _ _ _ _ (by simp [repeatWord_length_s24, u0_len_s24, z5_len_s24]), hammingDist_append_s24 _ _ _ _ (by simp [repeatWord_length_s24, u0_len_s24, z5_len_s24]), hammingDist_self_s24, hammingDist_self_s24, hammingDist_repeatWord_diff_s24 m z5_s24 u0_s24 (by rw [z5_len_s24, u0_len_s24]), hd_z5_u0_s24,
      hammingDist_repeatWord_diff_s24 (3 * m) o4_s24 u0_s24 (by rw [o4_len_s24, u0_len_s24]), hd_o4_u0_s24]
    dsimp [m]; omega
  refine ⟨W, hW_len, hW_ones, hin_ham, fun hswap => ?_⟩
  rcases hswap with ⟨s, _, k', hk', hsteps⟩
  have hcut := cyclicSwapSteps_cutSum_le_p2_s24 k' N (5 * t1) (rotL s (dStar N r)) W (by dsimp [N]; omega) (by rw [rotL_length, dStar_length]) (by dsimp [N, t1]; omega) hsteps
  have hones_W : ∀ q, t1 + 3 * m ≤ q → q < t → ones ((rotL (5 * q) W).take (5 * t1)) = 3 * t1 - 3 * m := by
    intro q hq1 hq2; let P := repeatWord m z5_s24 ++ repeatWord (t1 - m) u0_s24 ++ repeatWord (3 * m) o4_s24; let q' := q - (t1 + 3 * m); have hP_len : P.length = 5 * (t1 + 3 * m) := (by dsimp [P]; simp only [List.length_append, repeatWord_length_s24, z5_len_s24, u0_len_s24, o4_len_s24]; omega)
    have htail : repeatWord (t - t1 - 3 * m) u0_s24 = repeatWord q' u0_s24 ++ repeatWord (t - q) u0_s24 := (by rw [← repeatWord_add_s24]; congr 1; omega); have hW_split : W = (P ++ repeatWord q' u0_s24) ++ repeatWord (t - q) u0_s24 := (by dsimp [W, P]; rw [htail]; simp only [List.append_assoc])
    have hA_len : (P ++ repeatWord q' u0_s24).length = 5 * q := (by rw [List.length_append, hP_len, repeatWord_length_s24, u0_len_s24]; omega); have hB_pos : 0 < (repeatWord (t - q) u0_s24).length := (by rw [repeatWord_length_s24, u0_len_s24]; omega)
    have hrot : rotL (5 * q) W = repeatWord (t - q) u0_s24 ++ P ++ repeatWord q' u0_s24 := (by rw [hW_split, ← hA_len, rotL_append_left_s24 _ _ hB_pos]; simp only [List.append_assoc]); rw [hrot]; have hu0_split : repeatWord (t1 - m) u0_s24 = repeatWord (t1 - (t - q) - m) u0_s24 ++ repeatWord (t - q) u0_s24 := (by rw [← repeatWord_add_s24]; congr 1; omega)
    have hlen_pre : (repeatWord (t - q) u0_s24 ++ repeatWord m z5_s24 ++ repeatWord (t1 - (t - q) - m) u0_s24).length = 5 * t1 := (by simp only [List.length_append, repeatWord_length_s24, u0_len_s24, z5_len_s24]; omega)
    have hreas : repeatWord (t - q) u0_s24 ++ P ++ repeatWord q' u0_s24 = (repeatWord (t - q) u0_s24 ++ repeatWord m z5_s24 ++ repeatWord (t1 - (t - q) - m) u0_s24) ++
          (repeatWord (t - q) u0_s24 ++ repeatWord (3 * m) o4_s24 ++ repeatWord q' u0_s24) := by dsimp [P]; rw [hu0_split]; simp only [List.append_assoc]
    rw [hreas, ← hlen_pre, List.take_append_of_le_length (Nat.le_refl _), List.take_of_length_le (Nat.le_refl _)]; simp only [ones_append, ones_repeatWord_s24, ones_u0_s24, ones_z5_s24]; omega
  have hones_ds : ∀ e, ones ((rotL e (rotL s (dStar N r))).take (5 * t1)) = 3 * t1 := fun e => by rw [rotL_add]; exact ones_take_rotL_dStar_s24 t t1 (s + e) (by dsimp [t1]; omega)
  have hdiff_q : ∀ i, 5 * (t1 + 3 * m) ≤ i → i < N → (i % 5 = 0 → 3 * m ≤ Int.natAbs ((ones ((rotL i (rotL s (dStar N r))).take (5 * t1)) : Int) - (ones ((rotL i W).take (5 * t1)) : Int))) := fun i hi1 hi2 him => (by have hq_eq : 5 * (i / 5) = i := (by have := Nat.div_add_mod i 5; omega); rw [← hq_eq, hones_W (i / 5) (by omega) (by dsimp [N] at hi2; omega), hones_ds (5 * (i / 5))]; omega)
  have hblock_lb : ∀ n, 5 * (t1 + 3 * m) + 5 * n ≤ N → n * (3 * m) ≤ sumAbsNat_p2_s24 (5 * (t1 + 3 * m) + 5 * n)
      (fun e => (ones ((rotL e (rotL s (dStar N r))).take (5 * t1)) : Int) - (ones ((rotL e W).take (5 * t1)) : Int)) := by
    intro n; induction n with | zero => intro _; simp | succ n ih =>
      intro hn; have ih' := ih (by omega); have helem := hdiff_q (5 * (t1 + 3 * m) + 5 * n) (by omega) (by omega) (by omega); rw [show 5 * (t1 + 3 * m) + 5 * (n + 1) = (5 * (t1 + 3 * m) + 5 * n) + 5 by omega, Nat.succ_mul]; simp only [sumAbsNat_p2_s24]; omega
  have hlen_rem := hblock_lb (t - t1 - 3 * m) (by dsimp [N]; omega); have hN_eq : 5 * (t1 + 3 * m) + 5 * (t - t1 - 3 * m) = N := (by dsimp [N]; omega); rw [hN_eq] at hlen_rem
  have hbig : 2 * K_T5 r < (t - t1 - 3 * m) * (3 * m) := by
    have hk50 : K_T5 r ≤ r / 50 := K_T5_le_div50_s24 r hr_ge; have hm_ub : 6 * m ≤ 1 + (3 * t) / 200 := (by have hH_ub' : H_T6 r ≤ 1 + (3 * t) / 200 := hH_ub; dsimp [m]; omega); have h3m_ge : 30 ≤ 3 * m := (by omega); have h30_lb : 30 * (t - t1 - 3 * m) ≤ (t - t1 - 3 * m) * (3 * m) := (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ h3m_ge); dsimp [t1] at hk50 h30_lb ⊢; dsimp [r] at hk50 ⊢; omega
  omega

/-- Part II (Direction B): Explicit `T5` swap-ball family outside the `L^0` Hamming ball. -/
theorem inSwapNeighborhood_not_inHammingBall_family (t : Nat) (ht : 4000 ≤ t) : let N := 5 * t; let r := 3 * t
    ∃ W : List Bool, W.length = N ∧ ones W = r ∧ InSwapNeighborhood (K_T5 r) N r W ∧ ¬ InHammingBall (H_T6 r) N r W := by
  intro N r; have hr_ge : 12000 ≤ r := by dsimp [r]; omega
  let k := K_T5 r; have hk_ub : k ≤ r / 50 := K_T5_le_div50_s24 r hr_ge; have hk_le_t : k ≤ t := (by dsimp [k, r] at hk_ub ⊢; omega); let W := repeatWord k m3_s24 ++ repeatWord (t - k) u0_s24
  have hW_len : W.length = N := (by dsimp [W, N]; simp only [List.length_append, repeatWord_length_s24, m3_len_s24, u0_len_s24]; omega); have hW_ones : ones W = r := (by dsimp [W, r]; simp only [ones_append, ones_repeatWord_s24, ones_m3_s24, ones_u0_s24]; omega)
  have hdstar : dStar N r = repeatWord t u0_s24 := (by rw [show N = t * 5 by dsimp [N]; omega, show r = t * 3 by dsimp [r]; omega, dStar_repeatWord_s24 t 5 3 (by omega) (by decide) (by decide), ← u0_eq_dStar53_s24])
  have hin_swap : InSwapNeighborhood k N r W := by
    apply deltaCyc_le_imp_inSwapNeighborhood k N r W (by dsimp [N]; omega) (by omega) (by dsimp [N, r]; omega) hW_len hW_ones
    have hle := deltaCyc_le_l1Dist_s24 N r W (by dsimp [N]; omega); dsimp [W] at hle; have hds : dStar N r = repeatWord k u0_s24 ++ repeatWord (t - k) u0_s24 := (by rw [hdstar, ← repeatWord_add_s24, Nat.add_sub_cancel' hk_le_t])
    have hlen_oi : (oneIndices (repeatWord k m3_s24)).length = (oneIndices (repeatWord k u0_s24)).length := (by rw [oneIndices_length_s24, oneIndices_length_s24, ones_repeatWord_s24, ones_repeatWord_s24, ones_m3_s24, ones_u0_s24])
    rw [hds, oneIndices_append_s24, oneIndices_append_s24, l1DistNat_append_s24 _ _ _ _ hlen_oi, show (repeatWord k m3_s24).length = (repeatWord k u0_s24).length by simp [repeatWord_length_s24, m3_len_s24, u0_len_s24], l1DistNat_map_add_s24, l1DistNat_self_s24, l1DistNat_repeatWord_s24 k m3_s24 u0_s24 (by rw [m3_len_s24, u0_len_s24]) (by rw [ones_m3_s24, ones_u0_s24]), l1_m3_u0_s24] at hle
    change deltaCyc N r W ≤ k * 1 + 0 at hle; omega
  refine ⟨W, hW_len, hW_ones, hin_swap, fun hham => ?_⟩
  rcases hham with ⟨_, _, s, _, hhd⟩
  have hrot_ds : rotL s (dStar N r) = repeatWord k (rotL (s % 5) u0_s24) ++ repeatWord (t - k) (rotL (s % 5) u0_s24) := (by rw [hdstar, rotL_repeatWord_s24 s t u0_s24 (by rw [u0_len_s24]; decide), u0_len_s24, ← repeatWord_add_s24, Nat.add_sub_cancel' hk_le_t]); rw [hrot_ds] at hhd; dsimp [W] at hhd
  rw [hammingDist_append_s24 _ _ _ _ (by simp [repeatWord_length_s24, m3_len_s24, rotL_length, u0_len_s24]), hammingDist_repeatWord_diff_s24 k m3_s24 (rotL (s % 5) u0_s24) (by rw [m3_len_s24, rotL_length, u0_len_s24])] at hhd
  have h2k : 2 * k ≤ k * hammingDist m3_s24 (rotL (s % 5) u0_s24) := (by rw [Nat.mul_comm 2 k]; exact Nat.mul_le_mul_left k (hd_m3_rotL_u0_s24 (s % 5) (Nat.mod_lt s (by decide)))); have hlt := H_T6_lt_two_K_T5_s24 r hr_ge; omega

end CollatzResearch
