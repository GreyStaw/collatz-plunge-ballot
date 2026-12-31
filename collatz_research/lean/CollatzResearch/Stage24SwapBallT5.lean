import CollatzResearch.Stage19ChristoffelExtremal
import CollatzResearch.Stage19Half2Results
import CollatzResearch.Stage20Half2Results
import CollatzResearch.Stage21ComplexityDeficit

/-!
# Stage 24 Swap-Ball Exclusion `Theorem T5` (`Stage24SwapBallT5.lean`, Module #112)

Pure-`Init` Lean `v4.14.0` formalization of **Theorem T5 (`r^{2/3}` swap-ball exclusion)**
under the non-generic metric-ball `缩小 R` regime:

1. **Section 1 — Pure-`Nat` `natCbrt` & Local `*_s24` Arithmetic Helpers (`(d)`)**:
   - `natCbrt`, `natCbrt_spec`, `natCbrt_mono`, `le_natCbrt_iff`, `lt_natCbrt_of_lt_cube`.
   - Local `*_s24` copies of Stage 20 private helpers (`natSqrt_mono_s24`, `le_natSqrt_iff_s24`,
     `lt_natSqrt_of_lt_sq_s24`, `bitLen_mono_s24`, `bitLen_pred_pow2_s24`,
     `bitLen_eq_of_bounds_s24`, `K_Farey_s24`, `K_closed_mono_mono_s24`).
2. **Section 2 — Locked `T5` Radius Functions, Domination, `r^{2/3}` Bound, & Scaling (`(d)`)**:
   - `K_T5_T1_raw`, `K_T5_T1`, `M_T5_T2`, `K_T5_T2_raw`, `K_T5_T2_mono`, `K_T5`, `kappa_T5`.
   - `K_T5_T1_mono`, `K_T5_T2_mono_mono`, `K_T5_mono`, `kappa_T5_mono`.
   - `kappa_T4_le_kappa_T5`, `kappa_T5_global_r23_lb`,
     `K_T5_T1_nonprimitive_scaling`, `kappa_T5_nonprimitive_scaling`.
3. **Section 3 — Core `Theorem S4 + Theorem CDE` Engine (`(d)`)**:
   - `inSwapNeighborhood_imp_deltaCyc_le`, `deficitMinus_inSwapNeighborhood_sqrt_le`.
   - `t5_primitive_tier1_raw_exclusion`, `t5_primitive_tier2_mono_exclusion`.
4. **Section 4 — Flagship Theorems (`(b)`, `缩小 R`)**:
   - `theorem_T5_unconditional_below` (Tier 1, zero Rhin, zero Barina).
   - `theorem_T5_r23_swap_exclusion` (Tier 2 under `Log23IrrationalityMeasure 14 458`, zero Barina).

All proofs remain strictly inside the non-generic `缩小 R` slice (`k = O(r^{2/3})`): `T5` bypasses
`No-Go #29`'s `Size-Squeeze` (`2^{k+2}`) via `Theorem S4 + Lemma C` without contradicting
`No-Go #29`, and remains bounded by `No-Go #32` (does not cover typical `δ_cyc = Θ(r^{3/2})` words).
-/

namespace CollatzResearch

/-! ## Section 1: Pure-`Nat` `natCbrt` & Local `*_s24` Arithmetic Helpers (`(d)`) -/

/-- `(d)` Integer cube root `⌊n^{1/3}⌋` by binary shift-and-test recursion. -/
def natCbrt (n : Nat) : Nat :=
  if n = 0 then 0
  else
    let s := 2 * natCbrt (n / 8)
    if (s + 1) ^ 3 ≤ n then s + 1 else s
termination_by n

/-- `(d)` Exact specification of `natCbrt`: `(natCbrt n)^3 ≤ n < (natCbrt n + 1)^3`. -/
theorem natCbrt_spec (n : Nat) : (natCbrt n) ^ 3 ≤ n ∧ n < (natCbrt n + 1) ^ 3 := by
  by_cases hn : n = 0
  · subst hn; unfold natCbrt; simp
  · have hih := natCbrt_spec (n / 8)
    have hc_unfold : natCbrt n =
        let s := 2 * natCbrt (n / 8)
        if (s + 1) ^ 3 ≤ n then s + 1 else s := by
      conv => lhs; unfold natCbrt
      simp [hn]
    rw [hc_unfold]; dsimp only
    let a := natCbrt (n / 8)
    have ha1 : a ^ 3 ≤ n / 8 := hih.1
    have ha2 : n / 8 < (a + 1) ^ 3 := hih.2
    have h8a : (2 * a) ^ 3 = 8 * a ^ 3 := by rw [Nat.mul_pow, show (2 : Nat) ^ 3 = 8 by decide]
    have h8a1 : (2 * a + 2) ^ 3 = 8 * (a + 1) ^ 3 := by
      rw [show 2 * a + 2 = 2 * (a + 1) by omega, Nat.mul_pow, show (2 : Nat) ^ 3 = 8 by decide]
    have hs_le : (2 * a) ^ 3 ≤ n := by rw [h8a]; omega
    have hn_lt : n < (2 * a + 2) ^ 3 := by rw [h8a1]; omega
    split
    · rename_i hle; exact ⟨hle, by simpa [Nat.add_assoc] using hn_lt⟩
    · exact ⟨hs_le, by omega⟩
termination_by n

/-- `(d)` Monotonicity of `natCbrt`. -/
theorem natCbrt_mono {a b : Nat} (hab : a ≤ b) : natCbrt a ≤ natCbrt b := by
  have ha := (natCbrt_spec a).1; have hb := (natCbrt_spec b).2
  apply Classical.byContradiction; intro hgt
  have hpow : (natCbrt b + 1) ^ 3 ≤ (natCbrt a) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  omega

/-- `(d)` Equivalence `a ≤ natCbrt n ↔ a^3 ≤ n`. -/
theorem le_natCbrt_iff {a n : Nat} : a ≤ natCbrt n ↔ a ^ 3 ≤ n := by
  constructor
  · intro h; exact Nat.le_trans (Nat.pow_le_pow_left h 3) (natCbrt_spec n).1
  · intro h; have hb := (natCbrt_spec n).2
    apply Classical.byContradiction; intro hgt
    have hpow : (natCbrt n + 1) ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega

/-- `(d)` Strict upper bound: `n < a^3 → natCbrt n < a`. -/
theorem lt_natCbrt_of_lt_cube {a n : Nat} (h : n < a ^ 3) : natCbrt n < a := by
  apply Classical.byContradiction; intro hge
  have := le_natCbrt_iff.mp (by omega : a ≤ natCbrt n); omega

private theorem natSqrt_mono_s24 {a b : Nat} (hab : a ≤ b) : natSqrt a ≤ natSqrt b := by
  have ha := (natSqrt_spec a).1; have hb := (natSqrt_spec b).2
  apply Classical.byContradiction; intro hgt
  have := Nat.pow_le_pow_left (by omega : natSqrt b + 1 ≤ natSqrt a) 2; omega

private theorem le_natSqrt_iff_s24 {a n : Nat} : a ≤ natSqrt n ↔ a ^ 2 ≤ n := by
  constructor
  · intro h; exact Nat.le_trans (Nat.pow_le_pow_left h 2) (natSqrt_spec n).1
  · intro h; have hb := (natSqrt_spec n).2
    apply Classical.byContradiction; intro hgt
    have := Nat.pow_le_pow_left (by omega : natSqrt n + 1 ≤ a) 2; omega

private theorem lt_natSqrt_of_lt_sq_s24 {a n : Nat} (h : n < a ^ 2) : natSqrt n < a := by
  apply Classical.byContradiction; intro hge
  have := le_natSqrt_iff_s24.mp (by omega : a ≤ natSqrt n); omega

private theorem bitLen_mono_s24 {a b : Nat} (hab : a ≤ b) : bitLen a ≤ bitLen b := by
  by_cases ha : a = 0
  · subst ha; rw [(bitLen_spec 0).1.mp rfl]; exact Nat.zero_le _
  · have hsa := (bitLen_spec a).2 (by omega); have hsb := (bitLen_spec b).2 (by omega)
    apply Classical.byContradiction; intro hgt
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : bitLen b ≤ bitLen a - 1); omega

private theorem bitLen_pred_pow2_s24 (m : Nat) (hm : 1 ≤ m) : bitLen (2 ^ m - 1) = m := by
  have hpos : 1 ≤ 2 ^ m - 1 := by have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm; omega
  have hs := (bitLen_spec (2 ^ m - 1)).2 hpos
  apply Classical.byContradiction; intro hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : bitLen (2 ^ m - 1) ≤ m - 1)
    have hpow2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv => lhs; rw [show m = (m - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have h1 : 1 ≤ 2 ^ (m - 1) := Nat.pow_pos (by decide)
    omega
  · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : m ≤ bitLen (2 ^ m - 1) - 1); omega

private theorem bitLen_eq_of_bounds_s24 {r m : Nat} (hm : 1 ≤ m)
    (hlo : 2 ^ (m - 1) ≤ r) (hhi : r < 2 ^ m) : bitLen r = m := by
  have hr1 : 1 ≤ r := Nat.le_trans (Nat.pow_pos (by decide)) hlo
  have hs := (bitLen_spec r).2 hr1
  have he1 : m - 1 < bitLen r := by
    apply Classical.byContradiction; intro h
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : bitLen r ≤ m - 1); omega
  have he2 : bitLen r - 1 < m := by
    apply Classical.byContradiction; intro h
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : m ≤ bitLen r - 1); omega
  omega

private theorem bitLen_ge_of_pow_le_s24 {r m : Nat} (hm : 1 ≤ m) (hlo : 2 ^ (m - 1) ≤ r) :
    m ≤ bitLen r := by
  have hs := (bitLen_spec r).2 (Nat.le_trans (Nat.pow_pos (by decide)) hlo)
  apply Classical.byContradiction; intro hlt
  have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : bitLen r ≤ m - 1); omega

private theorem div_mono_s24 {a b c : Nat} (hc : 0 < c) (hab : a ≤ b) : a / c ≤ b / c := by
  refine (Nat.le_div_iff_mul_le hc).mpr ?_
  have h := Nat.mul_div_le a c; rw [Nat.mul_comm] at h; exact Nat.le_trans h hab

private theorem div2_le_of_le_mul2_s24 {a b : Nat} (h : a ≤ 2 * b) : a / 2 ≤ b :=
  Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by omega))

private theorem pow_lt_pow_left_s24 {a b k : Nat} (hab : a < b) (hk : 1 ≤ k) : a ^ k < b ^ k := by
  by_cases ha0 : a = 0
  · subst ha0; rw [Nat.zero_pow (by omega)]; exact Nat.pow_pos (by omega)
  · induction k with | zero => omega | succ k ih =>
      cases k with
      | zero => simpa using hab
      | succ k' =>
        rw [Nat.pow_succ, Nat.pow_succ]
        exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (ih (by omega)) (by omega))
          (Nat.mul_le_mul_left _ (by omega))

private theorem sq_add_s24 (x d : Nat) : (x + d) ^ 2 = x ^ 2 + 2 * d * x + d * d := by
  rw [Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm x d]
  have h2 : 2 * d * x = d * x + d * x := by rw [show (2 : Nat) = 1 + 1 by rfl, Nat.add_mul, Nat.one_mul, Nat.add_mul]
  omega

private theorem cube_add_s24 (x d : Nat) : (x + d) ^ 3 = x ^ 3 + 3 * d * x ^ 2 + 3 * d * d * x + d ^ 3 := by
  rw [Nat.pow_succ (x + d) 2, sq_add_s24 x d, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
  have hx3 : x ^ 2 * x = x ^ 3 := (Nat.pow_succ x 2).symm
  have hd3 : d * d * d = d ^ 3 := by rw [← Nat.pow_two d, ← Nat.pow_succ d 2]
  have hsq1 : 2 * d * x * x = 2 * d * x ^ 2 := by rw [Nat.pow_two]; ac_rfl
  have hsq2 : x ^ 2 * d + 2 * d * x ^ 2 = 3 * d * x ^ 2 := by
    rw [show x ^ 2 * d = d * x ^ 2 by ac_rfl, show 2 * d * x ^ 2 = (2 * d) * x ^ 2 by ac_rfl, ← Nat.add_mul, show d + 2 * d = 3 * d by omega]
  have hl1 : 2 * d * x * d + d * d * x = 3 * d * d * x := by
    rw [show 2 * d * x * d = (2 * (d * d)) * x by ac_rfl, show d * d * x = (1 * (d * d)) * x by ac_rfl, ← Nat.add_mul,
        show 2 * (d * d) + 1 * (d * d) = 3 * (d * d) by omega]; ac_rfl
  omega

private theorem mul_sq_le_cube_s24 {x k : Nat} (hk : k ≤ x) : k * x ^ 2 ≤ x ^ 3 := by
  rw [Nat.pow_succ x 2, Nat.mul_comm (x ^ 2) x]; exact Nat.mul_le_mul_right _ hk

private theorem nat_max_le_or_s24 {x y z : Nat} (h : x ≤ max y z) : x ≤ y ∨ x ≤ z := by
  rw [Nat.max_def] at h; by_cases hyz : y ≤ z
  · rw [if_pos hyz] at h; exact Or.inr h
  · rw [if_neg hyz] at h; exact Or.inl h

private theorem mul_le_sq_s24 {x k : Nat} (hk : k ≤ x) : k * x ≤ x ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ hk

private theorem nat_lin_sq_plus_s24 (c x d : Nat) : (c * x + d) ^ 2 = c * c * x ^ 2 + 2 * c * d * x + d * d := by
  rw [sq_add_s24 (c * x) d, Nat.mul_pow, Nat.pow_two c, show 2 * d * (c * x) = 2 * c * d * x by ac_rfl]

private theorem nat_quad_12_s24 (b d x : Nat) : (x + b) * (2 * x + d) = 2 * x ^ 2 + (2 * b + d) * x + b * d := by
  rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.add_mul]
  rw [show x * (2 * x) = 2 * (x * x) by ac_rfl, show b * (2 * x) = (2 * b) * x by ac_rfl, Nat.mul_comm x d]; omega

private theorem nat_quad_ab_s24 (a b c d x : Nat) : (a * x + b) * (c * x + d) = a * c * x ^ 2 + (a * d + b * c) * x + b * d := by
  rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]
  rw [show a * x * (c * x) = a * c * (x * x) by ac_rfl, show a * x * d = (a * d) * x by ac_rfl,
      show b * (c * x) = (b * c) * x by ac_rfl, Nat.add_mul]; omega

private theorem nat_div_lt_mul_succ_s24 (a c : Nat) (hc : 0 < c) : a < c * (a / c + 1) := by
  have h1 := Nat.div_add_mod a c; have h2 := Nat.mod_lt a hc; rw [Nat.mul_add, Nat.mul_one]; omega

/-- `(d)` Local copy of Stage 20 Farey radius `K_Farey`. -/
def K_Farey_s24 (r : Nat) : Nat := (natSqrt ((19 * r + 5766) / 6) - 33) / 2

private def K_closed_7_s24 (r : Nat) : Nat := natSqrt (1054 * r / 665) - (8 * bitLen r + 15)

private theorem K_trackX_eq_s24 (r : Nat) :
    K_trackX r = (if r < 623217985 then max 10 (max (K_Farey_s24 r) (K_closed_mono r)) else max 10 (K_closed_mono r)) := rfl

private theorem K_closed_mono_eq_s24 (r : Nat) :
    K_closed_mono r = (if r < 2 ^ 15 then 0 else max (K_closed_7_s24 r) (K_closed_7_s24 (2 ^ (bitLen r - 1) - 1))) := rfl

private theorem K_Farey_mono_s24 {a b : Nat} (hab : a ≤ b) : K_Farey_s24 a ≤ K_Farey_s24 b := by
  unfold K_Farey_s24; exact div_mono_s24 (by decide) (Nat.sub_le_sub_right (natSqrt_mono_s24 (div_mono_s24 (by decide) (by omega))) _)

private theorem K_Farey_spec_gt_s24 {r k : Nat} (hk : K_Farey_s24 r < k) : 19 * r < 12 * (k + 1) * (2 * k + 64) := by
  unfold K_Farey_s24 at hk; have hs_lt : natSqrt ((19 * r + 5766) / 6) < 2 * k + 33 := by omega
  have hlt_sq : (19 * r + 5766) / 6 < (2 * k + 33) ^ 2 := Nat.lt_of_lt_of_le (natSqrt_spec _).2 (Nat.pow_le_pow_left hs_lt 2)
  have hsq1 : (2 * k + 33) ^ 2 = 4 * k ^ 2 + 132 * k + 1089 := by rw [nat_lin_sq_plus_s24 2 k 33]
  have hsq2 : 12 * (k + 1) * (2 * k + 64) = 24 * k ^ 2 + 792 * k + 768 := by rw [Nat.mul_assoc 12, nat_quad_12_s24 1 64 k, Nat.mul_add, Nat.mul_add]; omega
  omega

private theorem K_Farey_spec_lt_of_ineq_s24 {r m : Nat} (hm : 1 ≤ m) (hlt : 19 * r < 12 * (m + 1) * (2 * m + 64)) : K_Farey_s24 r < m := by
  apply Classical.byContradiction; intro hge; unfold K_Farey_s24 at hge
  have hsq : (2 * m + 33) ^ 2 ≤ (19 * r + 5766) / 6 := le_natSqrt_iff_s24.mp (by omega)
  have hsq1 : (2 * m + 33) ^ 2 = 4 * m ^ 2 + 132 * m + 1089 := by rw [nat_lin_sq_plus_s24 2 m 33]
  have hsq2 : 12 * (m + 1) * (2 * m + 64) = 24 * m ^ 2 + 792 * m + 768 := by rw [Nat.mul_assoc 12, nat_quad_12_s24 1 64 m, Nat.mul_add, Nat.mul_add]; omega
  omega

private theorem K_Farey_spec_le_exact_s24 {r k : Nat} (_hk_pos : 1 ≤ k) (hk : k ≤ K_Farey_s24 r) : 12 * (k + 1) * (2 * k + 64) ≤ 19 * r := by
  unfold K_Farey_s24 at hk; have hsq : (2 * k + 33) ^ 2 ≤ (19 * r + 5766) / 6 := le_natSqrt_iff_s24.mp (by omega)
  have hsq1 : (2 * k + 33) ^ 2 = 4 * k ^ 2 + 132 * k + 1089 := by rw [nat_lin_sq_plus_s24 2 k 33]
  have hsq2 : 12 * (k + 1) * (2 * k + 64) = 24 * k ^ 2 + 792 * k + 768 := by rw [Nat.mul_assoc 12, nat_quad_12_s24 1 64 k, Nat.mul_add, Nat.mul_add]; omega
  have hdiv6 : 6 * ((19 * r + 5766) / 6) ≤ 19 * r + 5766 := Nat.mul_div_le (19 * r + 5766) 6
  have hmul6 : 6 * (2 * k + 33) ^ 2 = 24 * k ^ 2 + 792 * k + 6534 := by rw [hsq1, Nat.mul_add, Nat.mul_add]; omega
  omega

private theorem K_Farey_le_of_sq_s24 (r m : Nat) (h : (19 * r + 5766) / 6 < (2 * m + 33) ^ 2) : K_Farey_s24 r ≤ m - 1 := by
  unfold K_Farey_s24; have := lt_natSqrt_of_lt_sq_s24 h; omega

private theorem K_closed_mono_ge_of_sq_s24 (r m a : Nat) (hr : 2 ^ 15 ≤ r) (hbl : bitLen r = m) (hsq : a ^ 2 ≤ 1054 * r / 665) :
    a - (8 * m + 15) ≤ K_closed_mono r := by
  have ha : a ≤ natSqrt (1054 * r / 665) := le_natSqrt_iff_s24.mpr hsq
  rw [K_closed_mono_eq_s24, if_neg (by omega)]
  have h7 : a - (8 * m + 15) ≤ K_closed_7_s24 r := by unfold K_closed_7_s24; rw [hbl]; omega
  exact Nat.le_trans h7 (Nat.le_max_left _ _)

private theorem K_closed_mono_mono_s24 {a b : Nat} (hab : a ≤ b) : K_closed_mono a ≤ K_closed_mono b := by
  have hstep : ∀ k : Nat, 15 ≤ k → 8 * (k + 1) + 7 ≤ natSqrt (1054 * (2 ^ k - 1) / 665) →
      natSqrt (1054 * (2 ^ k - 1) / 665) + 8 ≤ natSqrt (1054 * (2 ^ (k + 1) - 1) / 665) := by
    intro k hk hs_ge; let s := natSqrt (1054 * (2 ^ k - 1) / 665); have hs20 : 20 ≤ s := by dsimp [s]; omega
    have hsq : (s + 8) ^ 2 ≤ 2 * s ^ 2 := by have hp1 := sq_add_s24 s 8; have hss := mul_le_sq_s24 hs20; omega
    have hA_le : 2 * (1054 * (2 ^ k - 1) / 665) ≤ 1054 * (2 ^ (k + 1) - 1) / 665 := by
      have hpow_pos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
      have h2pow : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by rw [Nat.pow_succ]; omega
      rw [h2pow]; have hq := Nat.div_mul_le_self (1054 * (2 ^ k - 1)) 665
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 665)).mpr (by omega)
    rw [le_natSqrt_iff_s24]; exact Nat.le_trans hsq (Nat.le_trans (Nat.mul_le_mul_left 2 (natSqrt_spec _).1) hA_le)
  have hmain : ∀ t : Nat, 8 * (t + 16) + 7 ≤ natSqrt (1054 * (2 ^ (t + 15) - 1) / 665) := by
    intro t; induction t with | zero => rw [le_natSqrt_iff_s24]; decide | succ t ih =>
      have := hstep (t + 15) (by omega) ih; rw [show t + 1 + 15 = (t + 15) + 1 by omega]; omega
  have hpow2_step : ∀ m : Nat, 16 ≤ m → K_closed_7_s24 (2 ^ (m - 1) - 1) ≤ K_closed_7_s24 (2 ^ m - 1) := by
    intro m hm
    have hm' : 8 * m + 7 ≤ natSqrt (1054 * (2 ^ (m - 1) - 1) / 665) := by
      rw [show m - 1 = (m - 16) + 15 by omega]; have := hmain (m - 16); rwa [show m - 16 + 16 = m by omega] at this
    have hs_step := hstep (m - 1) (by omega) (by rwa [show m - 1 + 1 = m by omega]); rw [show m - 1 + 1 = m by omega] at hs_step
    unfold K_closed_7_s24; rw [bitLen_pred_pow2_s24 (m - 1) (by omega), bitLen_pred_pow2_s24 m (by omega)]; omega
  have hpow2_mono : ∀ x y : Nat, 15 ≤ x → x ≤ y → K_closed_7_s24 (2 ^ x - 1) ≤ K_closed_7_s24 (2 ^ y - 1) := by
    intro x y hx hxy; induction y with | zero => omega | succ y ih =>
      by_cases heq : x = y + 1; · subst heq; exact Nat.le_refl _
      · exact Nat.le_trans (ih (by omega)) (hpow2_step (y + 1) (by omega))
  by_cases ha : a < 2 ^ 15
  · rw [K_closed_mono_eq_s24 a, if_pos ha]; exact Nat.zero_le _
  · have hb : ¬ (b < 2 ^ 15) := by omega
    rw [K_closed_mono_eq_s24 a, K_closed_mono_eq_s24 b, if_neg ha, if_neg hb]
    have ha1 : 1 ≤ a := by omega
    have hma : 16 ≤ bitLen a := bitLen_ge_of_pow_le_s24 (by omega) (by omega)
    have hmab : bitLen a ≤ bitLen b := bitLen_mono_s24 hab
    by_cases hmeq : bitLen a = bitLen b
    · have h7 : K_closed_7_s24 a ≤ K_closed_7_s24 b := by
        unfold K_closed_7_s24; rw [hmeq]; exact Nat.sub_le_sub_right (natSqrt_mono_s24 (div_mono_s24 (by decide) (by omega))) _
      rw [hmeq]; exact Nat.max_le.mpr ⟨Nat.le_trans h7 (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
    · have ha_le_pow : a ≤ 2 ^ bitLen a - 1 := by have := (bitLen_spec a).2 ha1; omega
      have h7a : K_closed_7_s24 a ≤ K_closed_7_s24 (2 ^ bitLen a - 1) := by
        unfold K_closed_7_s24; rw [bitLen_pred_pow2_s24 (bitLen a) (by omega)]
        exact Nat.sub_le_sub_right (natSqrt_mono_s24 (div_mono_s24 (by decide) (by omega))) _
      have h7_prev := hpow2_mono (bitLen a - 1) (bitLen a) (by omega) (by omega)
      have h7_up := hpow2_mono (bitLen a) (bitLen b - 1) (by omega) (by omega)
      exact Nat.max_le.mpr ⟨Nat.le_trans h7a (Nat.le_trans h7_up (Nat.le_max_right _ _)),
        Nat.le_trans h7_prev (Nat.le_trans h7_up (Nat.le_max_right _ _))⟩

/-! ## Section 2: Locked `T5` Radius Functions, Domination, `r^{2/3}` Bound, & Scaling (`(d)`) -/

/-- `(d)` Raw Tier-1 cubic radius `K_T5_T1_raw(r) = (natCbrt(2*r) - 14)^2 / 2 - 1`. -/
def K_T5_T1_raw (r : Nat) : Nat :=
  let c := natCbrt (2 * r)
  if c ≤ 14 then 0 else (c - 14) ^ 2 / 2 - 1

/-- `(d)` Monotone Tier-1 `T5` swap-ball radius `K_T5_T1(r)`. -/
def K_T5_T1 (r : Nat) : Nat :=
  max 10 (max (K_Farey_s24 r) (min (K_T5_T1_raw r) (r / 150)))

/-- `(d)` Tier-2 exponent envelope `M_T5_T2(r) = 16 + 12 * ((15 * bitLen r + 18) / 19)`. -/
def M_T5_T2 (r : Nat) : Nat := 16 + 12 * ((15 * bitLen r + 18) / 19)

/-- `(d)` Raw Tier-2 cubic radius `K_T5_T2_raw(r)`. -/
def K_T5_T2_raw (r : Nat) : Nat :=
  if r = 0 then 0
  else
    let A3 := (M_T5_T2 r + 15) / 3
    let c := natCbrt (2 * r)
    if c ≤ A3 then 0 else (c - A3) ^ 2 / 2 - 1

/-- `(d)` Monotone Tier-2 cubic radius `K_T5_T2_mono(r)`. -/
def K_T5_T2_mono (r : Nat) : Nat :=
  if r < 2 ^ 14 then 0
  else max (K_T5_T2_raw r) (K_T5_T2_raw (2 ^ (bitLen r - 1) - 1))

/-- `(d)` Stitched global `T5` swap-ball exclusion radius `K_T5(r)`. -/
def K_T5 (r : Nat) : Nat :=
  if r < 623217985 then
    max 10 (max (K_Farey_s24 r) (max (K_closed_mono r)
      (min (K_T5_T1 r) (K_T5_T2_mono 623217985))))
  else
    max 10 (max (K_closed_mono r) (min (K_T5_T2_mono r) (r / 150)))

/-- `(d)` Effective cyclic-swap radius `kappa_T5(r) = K_T5(r) + 1`. -/
def kappa_T5 (r : Nat) : Nat := K_T5 r + 1

private theorem K_T5_T1_raw_mono {a b : Nat} (hab : a ≤ b) :
    K_T5_T1_raw a ≤ K_T5_T1_raw b := by
  unfold K_T5_T1_raw; have hc := natCbrt_mono (by omega : 2 * a ≤ 2 * b)
  by_cases ha : natCbrt (2 * a) ≤ 14
  · simp [ha]
  · rw [if_neg ha, if_neg (by omega)]
    exact Nat.sub_le_sub_right (div_mono_s24 (by decide) (Nat.pow_le_pow_left (by omega) 2)) 1

/-- `(d)` Monotonicity of `K_T5_T1`. -/
theorem K_T5_T1_mono {a b : Nat} (hab : a ≤ b) : K_T5_T1 a ≤ K_T5_T1 b := by
  unfold K_T5_T1
  refine Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans ?_ (Nat.le_max_right _ _)⟩
  refine Nat.max_le.mpr ⟨Nat.le_trans (K_Farey_mono_s24 hab) (Nat.le_max_left _ _), ?_⟩
  exact Nat.le_trans (Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) (K_T5_T1_raw_mono hab),
    Nat.le_trans (Nat.min_le_right _ _) (div_mono_s24 (by decide) hab)⟩) (Nat.le_max_right _ _)

private theorem M_T5_T2_step_le (m : Nat) :
    M_T5_T2 (2 ^ (m + 1) - 1) ≤ M_T5_T2 (2 ^ m - 1) + 12 := by
  unfold M_T5_T2
  by_cases hm0 : m = 0
  · subst hm0; rw [bitLen_pred_pow2_s24 1 (by decide)]; simp [(bitLen_spec 0).1.mp rfl]
  · rw [bitLen_pred_pow2_s24 (m + 1) (by omega), bitLen_pred_pow2_s24 m (by omega)]
    have hq_lt := nat_div_lt_mul_succ_s24 (15 * m + 18) 19 (by decide)
    have hq1 : (15 * (m + 1) + 18) / 19 < (15 * m + 18) / 19 + 2 :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 19)).mpr (by omega)
    omega

private theorem K_T5_T2_raw_pow2_step (m : Nat) (hm : 14 ≤ m) :
    K_T5_T2_raw (2 ^ m - 1) ≤ K_T5_T2_raw (2 ^ (m + 1) - 1) := by
  let c := natCbrt (2 * (2 ^ m - 1))
  have hc16 : 16 ≤ c := by
    rw [le_natCbrt_iff]
    have h14 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm
    have h16 : 16 ^ 3 ≤ 2 * (2 ^ 14 - 1) := by decide
    omega
  have hc_step : c + 4 ≤ natCbrt (2 * (2 ^ (m + 1) - 1)) := by
    rw [le_natCbrt_iff]
    have hc3 := (natCbrt_spec (2 * (2 ^ m - 1))).1
    have hcube : (c + 4) ^ 3 ≤ 2 * c ^ 3 := by
      have hexp := cube_add_s24 c 4
      rw [show 3 * 4 = 12 by decide, show 12 * 4 = 48 by decide, show (4 : Nat) ^ 3 = 64 by decide] at hexp
      have hc2 := mul_le_sq_s24 hc16; have hc3 := mul_sq_le_cube_s24 hc16; omega
    have h2p : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by
      have : 1 ≤ 2 ^ m := Nat.pow_pos (by decide); rw [Nat.pow_succ]; omega
    have hcube' : (c + 4) ^ 3 ≤ 4 * (2 ^ m - 1) := by dsimp [c] at *; omega
    rw [h2p]; omega
  have hM := M_T5_T2_step_le m
  have hne1 : 2 ^ m - 1 ≠ 0 := by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm; omega
  have hne2 : 2 ^ (m + 1) - 1 ≠ 0 := by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 14 ≤ m + 1); omega
  unfold K_T5_T2_raw; simp only [hne1, hne2, ↓reduceIte]
  split
  · exact Nat.zero_le _
  · rename_i hle
    have hc_eq : natCbrt (2 * (2 ^ m - 1)) = c := rfl
    rw [if_neg (by rw [hc_eq] at hle; omega)]
    exact Nat.sub_le_sub_right (div_mono_s24 (by decide) (Nat.pow_le_pow_left (by omega) 2)) 1

/-- `(d)` Monotonicity of `K_T5_T2_mono`. -/
theorem K_T5_T2_mono_mono {a b : Nat} (hab : a ≤ b) : K_T5_T2_mono a ≤ K_T5_T2_mono b := by
  have hpow2_mono : ∀ x y : Nat, 14 ≤ x → x ≤ y →
      K_T5_T2_raw (2 ^ x - 1) ≤ K_T5_T2_raw (2 ^ y - 1) := by
    intro x y hx hxy; induction y with | zero => omega | succ y ih =>
      by_cases heq : x = y + 1
      · subst heq; exact Nat.le_refl _
      · exact Nat.le_trans (ih (by omega)) (K_T5_T2_raw_pow2_step y (by omega))
  by_cases ha : a < 2 ^ 14
  · unfold K_T5_T2_mono; simp [ha]
  · have hb : ¬ (b < 2 ^ 14) := by omega
    unfold K_T5_T2_mono; simp only [ha, hb, ↓reduceIte]
    have ha1 : 1 ≤ a := by omega
    have hma : 15 ≤ bitLen a := bitLen_ge_of_pow_le_s24 (by omega) (by omega)
    have hmab : bitLen a ≤ bitLen b := bitLen_mono_s24 hab
    have hsame : ∀ x y : Nat, 1 ≤ x → x ≤ y → bitLen x = bitLen y → K_T5_T2_raw x ≤ K_T5_T2_raw y := by
      intro x y hx hxy hbl
      unfold K_T5_T2_raw; simp only [show x ≠ 0 by omega, show y ≠ 0 by omega, ↓reduceIte]
      have hM : M_T5_T2 x = M_T5_T2 y := by unfold M_T5_T2; rw [hbl]
      rw [hM]; have hc := natCbrt_mono (by omega : 2 * x ≤ 2 * y)
      split
      · exact Nat.zero_le _
      · rw [if_neg (by omega)]
        exact Nat.sub_le_sub_right (div_mono_s24 (by decide) (Nat.pow_le_pow_left (by omega) 2)) 1
    by_cases hmeq : bitLen a = bitLen b
    · have hr := hsame a b ha1 hab hmeq; rw [hmeq]
      exact Nat.max_le.mpr ⟨Nat.le_trans hr (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
    · have ha_le_pow : a ≤ 2 ^ bitLen a - 1 := by have := (bitLen_spec a).2 ha1; omega
      have hbl_pow := (bitLen_pred_pow2_s24 (bitLen a) (by omega)).symm
      have hra := hsame a (2 ^ bitLen a - 1) ha1 ha_le_pow hbl_pow
      have hr_prev := hpow2_mono (bitLen a - 1) (bitLen a) (by omega) (by omega)
      have hr_up := hpow2_mono (bitLen a) (bitLen b - 1) (by omega) (by omega)
      exact Nat.max_le.mpr ⟨Nat.le_trans hra (Nat.le_trans hr_up (Nat.le_max_right _ _)),
        Nat.le_trans hr_prev (Nat.le_trans hr_up (Nat.le_max_right _ _))⟩

private theorem K_T5_T2_mono_bounds_aux_s24 {r : Nat} (hr : 2 ^ 14 ≤ r)
    (h1 : 470449 ≤ K_T5_T2_raw r ∧ K_T5_T2_raw r ≤ 470450)
    (h2 : K_T5_T2_raw (2 ^ (bitLen r - 1) - 1) ≤ 470450) :
    470449 ≤ K_T5_T2_mono r ∧ K_T5_T2_mono r ≤ 470450 := by
  unfold K_T5_T2_mono; rw [if_neg (by omega)]
  exact ⟨Nat.le_trans h1.1 (Nat.le_max_left _ _), Nat.max_le.mpr ⟨h1.2, h2⟩⟩

private theorem K_T5_T2_raw_bounds_s24 (r : Nat) (hr : 1 ≤ r) (m A3 c_lo c_hi lo hi : Nat)
    (hbl : bitLen r = m) (hA : (16 + 12 * ((15 * m + 18) / 19) + 15) / 3 = A3)
    (hclo : c_lo ^ 3 ≤ 2 * r) (hchi : 2 * r < c_hi ^ 3)
    (hA_lt : A3 < c_lo) (hlo : lo ≤ (c_lo - A3) ^ 2 / 2 - 1) (hhi : (c_hi - 1 - A3) ^ 2 / 2 - 1 ≤ hi) :
    lo ≤ K_T5_T2_raw r ∧ K_T5_T2_raw r ≤ hi := by
  have hc1 := le_natCbrt_iff.mpr hclo
  have hc2 := lt_natCbrt_of_lt_cube hchi
  have hM : (M_T5_T2 r + 15) / 3 = A3 := by unfold M_T5_T2; rw [hbl, hA]
  unfold K_T5_T2_raw; rw [if_neg (by omega)]; dsimp only; rw [hM, if_neg (by omega)]
  have hsub_lo := Nat.pow_le_pow_left (by omega : c_lo - A3 ≤ natCbrt (2 * r) - A3) 2
  have hsub_hi := Nat.pow_le_pow_left (by omega : natCbrt (2 * r) - A3 ≤ c_hi - 1 - A3) 2
  have hd_lo := div_mono_s24 (by decide : 0 < 2) hsub_lo
  have hd_hi := div_mono_s24 (by decide : 0 < 2) hsub_hi
  omega

private theorem K_T5_T2_raw_le_of_lt_s24 (r : Nat) (hr : 1 ≤ r) (m A3 c_hi hi : Nat)
    (hbl : bitLen r = m) (hA : (16 + 12 * ((15 * m + 18) / 19) + 15) / 3 = A3)
    (hchi : 2 * r < c_hi ^ 3) (hhi : (c_hi - 1 - A3) ^ 2 / 2 - 1 ≤ hi) :
    K_T5_T2_raw r ≤ hi := by
  have hc2 := lt_natCbrt_of_lt_cube hchi
  have hM : (M_T5_T2 r + 15) / 3 = A3 := by unfold M_T5_T2; rw [hbl, hA]
  unfold K_T5_T2_raw; rw [if_neg (by omega)]; dsimp only; rw [hM]
  split
  · exact Nat.zero_le _
  · have hsub := Nat.pow_le_pow_left (by omega : natCbrt (2 * r) - A3 ≤ c_hi - 1 - A3) 2
    have hd := div_mono_s24 (by decide : 0 < 2) hsub; omega

private theorem K_T5_T2_mono_623217985_bounds :
    470449 ≤ K_T5_T2_mono 623217985 ∧ K_T5_T2_mono 623217985 ≤ 470450 := by
  have hbl : bitLen 623217985 = 30 := bitLen_eq_of_bounds_s24 (by decide) (by decide) (by decide)
  have hblp : bitLen (2 ^ 29 - 1) = 29 := bitLen_pred_pow2_s24 29 (by decide)
  have h1 := K_T5_T2_raw_bounds_s24 623217985 (by decide) 30 106 1076 1077 470449 470450
    hbl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 := K_T5_T2_raw_le_of_lt_s24 (2 ^ 29 - 1) (by decide) 29 102 1024 470450
    hblp (by decide) (by decide) (by decide)
  have h2' : K_T5_T2_raw (2 ^ (bitLen 623217985 - 1) - 1) ≤ 470450 := by
    rw [hbl, show 30 - 1 = 29 by rfl]; exact h2
  exact K_T5_T2_mono_bounds_aux_s24 (by decide) h1 h2'

private theorem K_Farey_623217984_le_K_closed_623217985 :
    K_Farey_s24 623217984 ≤ K_closed_mono 623217985 := by
  have hkf : K_Farey_s24 623217984 ≤ 22195 := K_Farey_le_of_sq_s24 623217984 22196 (by decide)
  have hbl : bitLen 623217985 = 30 := bitLen_eq_of_bounds_s24 (by decide) (by decide) (by decide)
  have hcm := K_closed_mono_ge_of_sq_s24 623217985 30 31428 (by decide) hbl (by decide)
  omega

/-- `(d)` Monotonicity of `K_T5`. -/
theorem K_T5_mono {a b : Nat} (hab : a ≤ b) : K_T5 a ≤ K_T5 b := by
  have hlt : ∀ x y : Nat, x ≤ y → y < 623217985 → K_T5 x ≤ K_T5 y := by
    intro x y hxy hy; unfold K_T5; simp only [show x < 623217985 by omega, hy, ↓reduceIte]
    refine Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans ?_ (Nat.le_max_right _ _)⟩
    refine Nat.max_le.mpr ⟨Nat.le_trans (K_Farey_mono_s24 hxy) (Nat.le_max_left _ _), Nat.le_trans ?_ (Nat.le_max_right _ _)⟩
    refine Nat.max_le.mpr ⟨Nat.le_trans (K_closed_mono_mono_s24 hxy) (Nat.le_max_left _ _), Nat.le_trans ?_ (Nat.le_max_right _ _)⟩
    exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) (K_T5_T1_mono hxy), Nat.min_le_right _ _⟩
  have hge : ∀ x y : Nat, 623217985 ≤ x → x ≤ y → K_T5 x ≤ K_T5 y := by
    intro x y hx hxy; unfold K_T5; simp only [show ¬ (x < 623217985) by omega, show ¬ (y < 623217985) by omega, ↓reduceIte]
    refine Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans ?_ (Nat.le_max_right _ _)⟩
    refine Nat.max_le.mpr ⟨Nat.le_trans (K_closed_mono_mono_s24 hxy) (Nat.le_max_left _ _), Nat.le_trans ?_ (Nat.le_max_right _ _)⟩
    exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) (K_T5_T2_mono_mono hxy),
      Nat.le_trans (Nat.min_le_right _ _) (div_mono_s24 (by decide) hxy)⟩
  by_cases ha : a < 623217985 <;> by_cases hb : b < 623217985
  · exact hlt a b hab hb
  · have h1 := hlt a 623217984 (by omega) (by decide)
    have h3 := hge 623217985 b (by omega) (by omega)
    have h2 : K_T5 623217984 ≤ K_T5 623217985 := by
      unfold K_T5
      simp only [show (623217984 : Nat) < 623217985 by decide,
          show ¬ ((623217985 : Nat) < 623217985) by decide, ↓reduceIte]
      have hkf : K_Farey_s24 623217984 ≤
          max (K_closed_mono 623217985) (min (K_T5_T2_mono 623217985) (623217985 / 150)) :=
        Nat.le_trans K_Farey_623217984_le_K_closed_623217985 (Nat.le_max_left _ _)
      have hcm : K_closed_mono 623217984 ≤
          max (K_closed_mono 623217985) (min (K_T5_T2_mono 623217985) (623217985 / 150)) :=
        Nat.le_trans (K_closed_mono_mono_s24 (by decide : 623217984 ≤ 623217985)) (Nat.le_max_left _ _)
      have ht2_le : K_T5_T2_mono 623217985 ≤ 623217985 / 150 := by
        have := K_T5_T2_mono_623217985_bounds.2; omega
      have hmin_le : min (K_T5_T1 623217984) (K_T5_T2_mono 623217985) ≤
          max (K_closed_mono 623217985) (min (K_T5_T2_mono 623217985) (623217985 / 150)) :=
        Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.le_min.mpr ⟨Nat.le_refl _, ht2_le⟩) (Nat.le_max_right _ _))
      exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.max_le.mpr ⟨hkf, Nat.max_le.mpr ⟨hcm, hmin_le⟩⟩) (Nat.le_max_right _ _)⟩
    exact Nat.le_trans h1 (Nat.le_trans h2 h3)
  · omega
  · exact hge a b (by omega) hab

/-- `(d)` Monotonicity of `kappa_T5`. -/
theorem kappa_T5_mono {a b : Nat} (hab : a ≤ b) : kappa_T5 a ≤ kappa_T5 b :=
  Nat.succ_le_succ (K_T5_mono hab)

/-- `(d)` `T5` pointwise dominates `T4` (`kappa_trackX r ≤ kappa_T5 r` for all `r`). -/
theorem kappa_T4_le_kappa_T5 (r : Nat) : kappa_trackX r ≤ kappa_T5 r := by
  unfold kappa_trackX kappa_T5; apply Nat.succ_le_succ; rw [K_trackX_eq_s24]; unfold K_T5; split
  · exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)⟩) (Nat.le_max_right _ _)⟩
  · exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)⟩

private theorem kappa_T5_ge_11 (r : Nat) : 11 ≤ kappa_T5 r := by
  unfold kappa_T5 K_T5; split <;> exact Nat.succ_le_succ (Nat.le_max_left _ _)

private theorem K_Farey_lt_kappa_T5 (r : Nat) (hr : r < 623217985) : K_Farey_s24 r < kappa_T5 r := by
  unfold kappa_T5 K_T5; simp only [hr, ↓reduceIte]
  have : K_Farey_s24 r ≤ max 10 (max (K_Farey_s24 r)
      (max (K_closed_mono r) (min (K_T5_T1 r) (K_T5_T2_mono 623217985)))) :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  omega

private theorem K_closed_mono_le_K_trackX (r : Nat) : K_closed_mono r ≤ K_trackX r := by
  rw [K_trackX_eq_s24]; split
  · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  · exact Nat.le_max_right _ _

private theorem ten_A3_le_cbrt_tier2 (r : Nat) (hr : 623217985 ≤ r) :
    10 * ((M_T5_T2 r + 15) / 3 + 1) ≤ natCbrt (2 * r) := by
  have hm30 : 30 ≤ bitLen r := by
    have h29 : 2 ^ 29 < 623217985 := by decide
    exact bitLen_ge_of_pow_le_s24 (by decide) (by omega)
  by_cases hm30_eq : bitLen r = 30
  · have hM : M_T5_T2 r = 304 := by unfold M_T5_T2; rw [hm30_eq]
    have h1070 : (1070 : Nat) ^ 3 ≤ 2 * 623217985 := by decide
    rw [hM]; exact le_natCbrt_iff.mpr (by omega)
  · have hpow_step : ∀ t : Nat,
        (10 * ((16 + 12 * ((15 * (t + 31) + 18) / 19) + 15) / 3 + 1)) ^ 3 ≤ 2 ^ (t + 31) := by
      intro t; induction t with | zero => decide | succ t ih =>
        let A := (16 + 12 * ((15 * (t + 31) + 18) / 19) + 15) / 3 + 1
        let A' := (16 + 12 * ((15 * (t + 1 + 31) + 18) / 19) + 15) / 3 + 1
        have hA_ge : 111 ≤ A := by
          have : 24 ≤ (15 * (t + 31) + 18) / 19 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
          dsimp [A]; omega
        have hq_lt := nat_div_lt_mul_succ_s24 (15 * (t + 31) + 18) 19 (by decide)
        have hq1 : (15 * (t + 1 + 31) + 18) / 19 < (15 * (t + 31) + 18) / 19 + 2 :=
          (Nat.div_lt_iff_lt_mul (by decide : 0 < 19)).mpr (by omega)
        have hA_step : A' ≤ A + 4 := by dsimp [A, A'] at *; omega
        have hcube : (10 * A + 40) ^ 3 ≤ 2 * (10 * A) ^ 3 := by
          let x := 10 * A; have hx : 1110 ≤ x := by dsimp [x]; omega
          have hexp := cube_add_s24 x 40
          rw [show 3 * 40 = 120 by decide, show 120 * 40 = 4800 by decide, show (40 : Nat) ^ 3 = 64000 by decide] at hexp
          have h5x2 : 4800 * x + 64000 ≤ 5 * x ^ 2 :=
            Nat.le_trans (by omega : 4800 * x + 64000 ≤ 5 * (1110 * x)) (Nat.mul_le_mul_left 5 (mul_le_sq_s24 hx))
          have h125 : 125 * x ^ 2 ≤ x ^ 3 :=
            Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 125 ≤ 1110)) (mul_sq_le_cube_s24 hx)
          calc (x + 40) ^ 3 = x ^ 3 + (120 * x ^ 2 + (4800 * x + 64000)) := by rw [hexp]; omega
            _ ≤ x ^ 3 + (120 * x ^ 2 + 5 * x ^ 2) := Nat.add_le_add_left (Nat.add_le_add_left h5x2 _) _
            _ ≤ 2 * x ^ 3 := by omega
        have h2e : 2 ^ (t + 1 + 31) = 2 * 2 ^ (t + 31) := by
          rw [show t + 1 + 31 = (t + 31) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        rw [h2e]
        exact Nat.le_trans (Nat.pow_le_pow_left (by omega) 3) (Nat.le_trans hcube (Nat.mul_le_mul_left 2 ih))
    have h2m : 2 ^ bitLen r ≤ 2 * r := by
      have hb := ((bitLen_spec r).2 (by omega)).1
      have hpow : 2 ^ bitLen r = 2 * 2 ^ (bitLen r - 1) := by
        conv => lhs; rw [show bitLen r = (bitLen r - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      omega
    have hmain := hpow_step (bitLen r - 31)
    rw [show bitLen r - 31 + 31 = bitLen r by omega] at hmain
    rw [le_natCbrt_iff]; unfold M_T5_T2; exact Nat.le_trans hmain h2m

private theorem K_T5_T2_raw_lb_of_4KA3 {r K : Nat} (hr : 1 ≤ r)
    (hKA : 4 * K * ((M_T5_T2 r + 15) / 3 + 1) ≤ natCbrt (2 * r)) (hK : 10 ≤ K) :
    (K - 1) ^ 3 * r ^ 2 ≤ 2 * K ^ 3 * (K_T5_T2_raw r + 1) ^ 3 := by
  let A := (M_T5_T2 r + 15) / 3; let c := natCbrt (2 * r)
  have hM16 : 16 ≤ M_T5_T2 r := by unfold M_T5_T2; omega
  have hA1 : 1 ≤ A := by dsimp [A]; omega
  have hc_ge : 4 * K * (A + 1) ≤ c := hKA
  have h4KA : 4 * K * (A + 1) = 3 * K * A + K * A + 4 * K := by
    rw [Nat.mul_add, Nat.mul_one, show 4 * K = 3 * K + K by omega, Nat.add_mul]
  have h3KA : 3 * K * (A + 1) = 3 * K * A + 3 * K := by rw [Nat.mul_add, Nat.mul_one]
  have hKA_le : A ≤ K * A := Nat.le_mul_of_pos_left A (by omega)
  have hca_ge : 3 * K * (A + 1) ≤ c - A := by omega
  have hca_6K : 6 * K ≤ c - A := by
    have : 3 * K * 2 ≤ 3 * K * (A + 1) := Nat.mul_le_mul_left _ (by omega); omega
  have hraw : (c - A) ^ 2 / 2 ≤ K_T5_T2_raw r + 1 := by
    unfold K_T5_T2_raw; rw [if_neg (by omega), if_neg (by dsimp [A, c] at *; omega)]
    have h2ge : 2 ≤ (c - A) ^ 2 := Nat.le_trans (by decide) (Nat.pow_le_pow_left (by omega : 2 ≤ c - A) 2)
    have : 1 ≤ (c - A) ^ 2 / 2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr h2ge
    dsimp [A, c]; omega
  let k := K_T5_T2_raw r + 1
  have hk_ge_K : K ≤ k := by
    have h36 := Nat.pow_le_pow_left hca_6K 2; rw [Nat.mul_pow] at h36
    have : 18 * K ^ 2 ≤ (c - A) ^ 2 / 2 := by omega
    have hK_sq : K ≤ K ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right K (by omega)
    omega
  have hc_lin : (4 * K - 1) * (c + 1) ≤ 4 * K * (c - A) := by
    have h1 : 4 * K * (c - A) + 4 * K * A = 4 * K * c := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have h2 : (4 * K - 1) * (c + 1) + 1 * (c + 1) = 4 * K * (c + 1) := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have h3 : 4 * K * (c + 1) = 4 * K * c + 4 * K := by rw [Nat.mul_add, Nat.mul_one]
    have h4 : 4 * K * (A + 1) = 4 * K * A + 4 * K := by rw [Nat.mul_add, Nat.mul_one]
    rw [Nat.one_mul] at h2; omega
  have hsq_lin := Nat.pow_le_pow_left hc_lin 2
  rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, show (4 : Nat) ^ 2 = 16 by decide] at hsq_lin
  have hdiv2 : (c - A) ^ 2 ≤ 2 * k + 1 := by
    have := nat_div_lt_mul_succ_s24 ((c - A) ^ 2) 2 (by decide); omega
  have h16k : (4 * K - 1) ^ 2 * (c + 1) ^ 2 ≤ 16 * K ^ 2 * (2 * k + 1) :=
    Nat.le_trans hsq_lin (Nat.mul_le_mul_left _ hdiv2)
  have hmid : 16 * K * (K - 1) * (2 * k + 1) ≤ 2 * k * (4 * K - 1) ^ 2 := by
    have h1 : (4 * K - 1) ^ 2 + 2 * (4 * K - 1) + 1 = (4 * K) ^ 2 := by
      have hs := sq_add_s24 (4 * K - 1) 1
      rw [Nat.sub_add_cancel (by omega : 1 ≤ 4 * K), Nat.mul_one, Nat.one_mul] at hs; omega
    rw [Nat.mul_pow, show (4 : Nat) ^ 2 = 16 by decide] at h1
    have hK2 : 16 * K * (K - 1) + 16 * K = 16 * K ^ 2 := by
      calc 16 * K * (K - 1) + 16 * K = 16 * K * ((K - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = 16 * K * K := by rw [Nat.sub_add_cancel (by omega)]
        _ = 16 * K ^ 2 := by rw [Nat.pow_two]; ac_rfl
    have hdiff : 16 * K * (K - 1) ≤ 2 * k * (8 * K + 1) := by
      have h1' := Nat.mul_le_mul_right (8 * K + 1) hk_ge_K
      have h2' : 8 * K * (K - 1) ≤ K * (8 * K + 1) := by
        have := Nat.mul_le_mul_left (8 * K) (by omega : K - 1 ≤ K)
        have : 8 * K * K ≤ K * (8 * K + 1) := by rw [show 8 * K * K = K * (8 * K) by ac_rfl]; exact Nat.mul_le_mul_left K (by omega)
        omega
      calc 16 * K * (K - 1) = 2 * (8 * K * (K - 1)) := by rw [show (16 : Nat) = 2 * 8 by decide]; ac_rfl
        _ ≤ 2 * (k * (8 * K + 1)) := Nat.mul_le_mul_left 2 (Nat.le_trans h2' h1')
        _ = 2 * k * (8 * K + 1) := by ac_rfl
    have hrel : (4 * K - 1) ^ 2 = 16 * K * (K - 1) + (8 * K + 1) := by omega
    calc 16 * K * (K - 1) * (2 * k + 1)
        = 2 * k * (16 * K * (K - 1)) + 16 * K * (K - 1) := by rw [Nat.mul_add (16 * K * (K - 1)) (2 * k) 1, Nat.mul_one]; ac_rfl
      _ ≤ 2 * k * (16 * K * (K - 1)) + 2 * k * (8 * K + 1) := Nat.add_le_add_left hdiff _
      _ = 2 * k * (4 * K - 1) ^ 2 := by rw [← Nat.mul_add (2 * k) (16 * K * (K - 1)) (8 * K + 1), ← hrel]
  have hcancel : (4 * K - 1) ^ 2 * ((K - 1) * (c + 1) ^ 2) ≤ (4 * K - 1) ^ 2 * (2 * K * k) := by
    calc (4 * K - 1) ^ 2 * ((K - 1) * (c + 1) ^ 2) = (K - 1) * ((4 * K - 1) ^ 2 * (c + 1) ^ 2) := by ac_rfl
      _ ≤ (K - 1) * (16 * K ^ 2 * (2 * k + 1)) := Nat.mul_le_mul_left _ h16k
      _ = K * (16 * K * (K - 1) * (2 * k + 1)) := by rw [Nat.pow_two]; ac_rfl
      _ ≤ K * (2 * k * (4 * K - 1) ^ 2) := Nat.mul_le_mul_left K hmid
      _ = (4 * K - 1) ^ 2 * (2 * K * k) := by ac_rfl
  have hlin_fin := Nat.le_of_mul_le_mul_left hcancel (Nat.pow_pos (by omega : 0 < 4 * K - 1))
  have hcb := Nat.pow_le_pow_left hlin_fin 3
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_pow, Nat.mul_pow, show (2 : Nat) ^ 3 = 8 by decide] at hcb
  have hc1_cb : 4 * r ^ 2 < (c + 1) ^ 6 := by
    have h2 := pow_lt_pow_left_s24 (natCbrt_spec (2 * r)).2 (by decide : 1 ≤ 2)
    rw [Nat.mul_pow, show (2 : Nat) ^ 2 = 4 by decide, ← Nat.pow_mul] at h2; exact h2
  have h4 : 4 * ((K - 1) ^ 3 * r ^ 2) ≤ 4 * (2 * K ^ 3 * k ^ 3) := by
    calc 4 * ((K - 1) ^ 3 * r ^ 2) = (K - 1) ^ 3 * (4 * r ^ 2) := by ac_rfl
      _ ≤ (K - 1) ^ 3 * (c + 1) ^ 6 := Nat.mul_le_mul_left _ (Nat.le_of_lt hc1_cb)
      _ ≤ 8 * K ^ 3 * k ^ 3 := hcb
      _ = 4 * (2 * K ^ 3 * k ^ 3) := by rw [show (8 : Nat) = 4 * 2 by decide]; ac_rfl
  exact Nat.le_of_mul_le_mul_left h4 (by decide)

private theorem K_T5_r23_of_ge_623217985 {r : Nat} (hr : 623217985 ≤ r) : r ^ 2 ≤ 4 * (kappa_T5 r) ^ 3 := by
  have hnot : ¬ (r < 623217985) := by omega
  have hmin_le : min (K_T5_T2_mono r) (r / 150) + 1 ≤ kappa_T5 r := by
    unfold kappa_T5 K_T5; simp only [hnot, ↓reduceIte]; exact Nat.succ_le_succ (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  by_cases hdiv : r / 150 ≤ K_T5_T2_mono r
  · rw [Nat.min_eq_right hdiv] at hmin_le
    have hmul : r < 150 * kappa_T5 r := by have := nat_div_lt_mul_succ_s24 r 150 (by decide); omega
    have hcube := Nat.pow_le_pow_left (Nat.le_of_lt hmul) 3
    have hr3 : 150 ^ 3 * r ^ 2 ≤ 4 * r ^ 3 := by
      have : 150 ^ 3 ≤ 4 * 623217985 := by decide
      rw [Nat.pow_succ r 2, Nat.mul_comm (r ^ 2) r, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right (r ^ 2) (by omega)
    have hfin : 150 ^ 3 * r ^ 2 ≤ 150 ^ 3 * (4 * (kappa_T5 r) ^ 3) := calc
      150 ^ 3 * r ^ 2 ≤ 4 * r ^ 3 := hr3
      _ ≤ 4 * (150 * kappa_T5 r) ^ 3 := Nat.mul_le_mul_left 4 hcube
      _ = 150 ^ 3 * (4 * (kappa_T5 r) ^ 3) := by rw [Nat.mul_pow]; ac_rfl
    exact Nat.le_of_mul_le_mul_left hfin (by decide)
  · rw [Nat.min_eq_left (by omega : K_T5_T2_mono r ≤ r / 150)] at hmin_le
    have hraw_le : K_T5_T2_raw r ≤ K_T5_T2_mono r := by unfold K_T5_T2_mono; rw [if_neg (by omega)]; exact Nat.le_max_left _ _
    have hk_ge : K_T5_T2_raw r + 1 ≤ kappa_T5 r := by omega
    let A := (M_T5_T2 r + 15) / 3; let c := natCbrt (2 * r); have hc_ge : 10 * (A + 1) ≤ c := ten_A3_le_cbrt_tier2 r hr
    have h29_lt : 2 ^ 29 < 623217985 := by decide
    have hm30 : 30 ≤ bitLen r := bitLen_ge_of_pow_le_s24 (by decide) (by omega)
    have hA106 : 106 ≤ A := by have : 24 ≤ (15 * bitLen r + 18) / 19 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega); dsimp [A]; unfold M_T5_T2; omega
    have hraw : (c - A) ^ 2 / 2 ≤ K_T5_T2_raw r + 1 := by
      unfold K_T5_T2_raw; rw [if_neg (by omega), if_neg (by dsimp [A, c] at *; omega)]
      have h2ge : 2 ≤ (c - A) ^ 2 := Nat.le_trans (by decide) (Nat.pow_le_pow_left (by omega : 2 ≤ c - A) 2)
      have : 1 ≤ (c - A) ^ 2 / 2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr h2ge; dsimp [A, c]; omega
    have hkap_ge : 4000 ≤ kappa_T5 r := by
      have h1 : 963 ^ 2 ≤ (c - A) ^ 2 := Nat.pow_le_pow_left (by omega : 963 ≤ c - A) 2
      have h963 : 8000 ≤ 963 ^ 2 := by decide
      omega
    have hlin : 9 * (c + 1) ≤ 10 * (c - A) := by
      have : 10 * (c - A) + 10 * A = 10 * c := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      omega
    have hsq := Nat.pow_le_pow_left hlin 2; rw [Nat.mul_pow, Nat.mul_pow] at hsq
    have hdiv2 : (c - A) ^ 2 ≤ 2 * (kappa_T5 r) + 1 := by have := nat_div_lt_mul_succ_s24 ((c - A) ^ 2) 2 (by decide); omega
    have hsq_k : 81 * (c + 1) ^ 2 ≤ 201 * kappa_T5 r := by have : 100 * (c - A) ^ 2 ≤ 100 * (2 * kappa_T5 r + 1) := Nat.mul_le_mul_left 100 hdiv2; omega
    have hcb_k := Nat.pow_le_pow_left hsq_k 3; rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_pow] at hcb_k
    have hc1_cb : 4 * r ^ 2 < (c + 1) ^ 6 := by
      have h2 := pow_lt_pow_left_s24 (natCbrt_spec (2 * r)).2 (by decide : 1 ≤ 2); rw [Nat.mul_pow, show (2 : Nat) ^ 2 = 4 by decide, ← Nat.pow_mul] at h2; exact h2
    have hconst : 201 ^ 3 ≤ 4 * (4 * 81 ^ 3) := by decide
    have hfin : 4 * 81 ^ 3 * r ^ 2 ≤ 4 * 81 ^ 3 * (4 * (kappa_T5 r) ^ 3) := calc
      4 * 81 ^ 3 * r ^ 2 = 81 ^ 3 * (4 * r ^ 2) := by ac_rfl
      _ ≤ 81 ^ 3 * (c + 1) ^ 6 := Nat.mul_le_mul_left _ (Nat.le_of_lt hc1_cb)
      _ ≤ 201 ^ 3 * (kappa_T5 r) ^ 3 := hcb_k
      _ ≤ (4 * (4 * 81 ^ 3)) * (kappa_T5 r) ^ 3 := Nat.mul_le_mul_right _ hconst
      _ = 4 * 81 ^ 3 * (4 * (kappa_T5 r) ^ 3) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left hfin (by decide)

private def fareySmallCheck_s24 (k : Nat) : Bool := let rMax := (12 * (k + 1) * (2 * k + 64) - 1) / 19; rMax * rMax ≤ 400 * k ^ 3

private theorem fareySmallCheck_all_s24 : ∀ k : Nat, 11 ≤ k → k ≤ 82 → fareySmallCheck_s24 k = true := by
  have hlist : (List.range 83).all (fun k => decide (k < 11) || fareySmallCheck_s24 k) = true := by decide
  intro k hk11 hk82; have hmem := List.all_eq_true.mp hlist k (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hmem; rcases hmem with hlt | hok <;> first | omega | exact hok

private theorem pow2_le_of_56_s24 {a e : Nat} (ha : a ≤ 2 ^ 56) (he : 56 ≤ e) : a ≤ 2 ^ e :=
  Nat.le_trans ha (Nat.pow_le_pow_right (by decide) he)

/-- `(d)` Global `r^{2/3}` lower bound and asymptotic convergence toward `2^{-1/3} r^{2/3}`. -/
theorem kappa_T5_global_r23_lb :
    (∀ r : Nat, 1 ≤ r → r ^ 2 ≤ 400 * (kappa_T5 r) ^ 3 ∧ 11 ≤ kappa_T5 r) ∧
    (∀ r : Nat, 2 ^ 30 ≤ r → r ^ 2 ≤ 4 * (kappa_T5 r) ^ 3) ∧
    (∀ K : Nat, 10 ≤ K → ∃ R₀ : Nat, ∀ r : Nat, R₀ ≤ r →
      (K - 1) ^ 3 * r ^ 2 ≤ 2 * K ^ 3 * (kappa_T5 r) ^ 3) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr; refine ⟨?_, kappa_T5_ge_11 r⟩
    by_cases hbig : 623217985 ≤ r
    · exact Nat.le_trans (K_T5_r23_of_ge_623217985 hbig) (Nat.mul_le_mul_right _ (by decide : 4 ≤ 400))
    · have hr_lt : r < 623217985 := by omega
      by_cases h12k : r < 12000
      · let k := kappa_T5 r; have hk11 : 11 ≤ k := kappa_T5_ge_11 r
        by_cases hk83 : 83 ≤ k
        · exact Nat.le_trans (Nat.pow_le_pow_left (by omega : r ≤ 12000) 2)
            (Nat.le_trans (by decide : 12000 ^ 2 ≤ 400 * 83 ^ 3) (Nat.mul_le_mul_left 400 (Nat.pow_le_pow_left hk83 3)))
        · have hkf := K_Farey_spec_gt_s24 (K_Farey_lt_kappa_T5 r hr_lt)
          have hrmax : r ≤ (12 * (k + 1) * (2 * k + 64) - 1) / 19 :=
            (Nat.le_div_iff_mul_le (by decide : 0 < 19)).mpr (by dsimp [k] at hkf ⊢; omega)
          have hsq : ((12 * (k + 1) * (2 * k + 64) - 1) / 19) ^ 2 ≤ 400 * k ^ 3 := by
            rw [Nat.pow_two]; exact fareySmallCheck_all_s24 k hk11 (by omega) |> of_decide_eq_true
          exact Nat.le_trans (Nat.pow_le_pow_left hrmax 2) hsq
      · have hr_ge12k : 12000 ≤ r := by omega
        have hk_min : min (K_T5_T1 r) (K_T5_T2_mono 623217985) + 1 ≤ kappa_T5 r := by
          unfold kappa_T5 K_T5; simp only [hr_lt, ↓reduceIte]
          exact Nat.succ_le_succ (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
        by_cases ht2 : K_T5_T2_mono 623217985 ≤ K_T5_T1 r
        · have h470 : 470450 ≤ kappa_T5 r := by
            have := K_T5_T2_mono_623217985_bounds.1; rw [Nat.min_eq_right ht2] at hk_min; omega
          exact Nat.le_trans (Nat.pow_le_pow_left (by omega : r ≤ 623217984) 2)
            (Nat.le_trans (by decide : 623217984 ^ 2 ≤ 400 * 470450 ^ 3)
              (Nat.mul_le_mul_left 400 (Nat.pow_le_pow_left h470 3)))
        · rw [Nat.min_eq_left (by omega : K_T5_T1 r ≤ K_T5_T2_mono 623217985)] at hk_min
          have hmin_t1 : min (K_T5_T1_raw r) (r / 150) + 1 ≤ K_T5_T1 r + 1 := by
            unfold K_T5_T1; exact Nat.succ_le_succ (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
          by_cases hdiv : r / 150 ≤ K_T5_T1_raw r
          · rw [Nat.min_eq_right hdiv] at hmin_t1
            have hmul : r < 150 * kappa_T5 r := by have := nat_div_lt_mul_succ_s24 r 150 (by decide); omega
            have hcube := Nat.pow_le_pow_left (Nat.le_of_lt hmul) 3
            have hr3 : 150 ^ 3 * r ^ 2 ≤ 400 * r ^ 3 := by
              have : 150 ^ 3 ≤ 400 * 12000 := by decide
              rw [Nat.pow_succ r 2, Nat.mul_comm (r ^ 2) r, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right (r ^ 2) (by omega)
            have hfin : 150 ^ 3 * r ^ 2 ≤ 150 ^ 3 * (400 * (kappa_T5 r) ^ 3) := by
              calc 150 ^ 3 * r ^ 2 ≤ 400 * r ^ 3 := hr3
                _ ≤ 400 * (150 * kappa_T5 r) ^ 3 := Nat.mul_le_mul_left 400 hcube
                _ = 150 ^ 3 * (400 * (kappa_T5 r) ^ 3) := by rw [Nat.mul_pow]; ac_rfl
            exact Nat.le_of_mul_le_mul_left hfin (by decide)
          · rw [Nat.min_eq_left (by omega : K_T5_T1_raw r ≤ r / 150)] at hmin_t1
            let c := natCbrt (2 * r)
            have hc28 : 28 ≤ c := le_natCbrt_iff.mpr (by omega : 28 ^ 3 ≤ 2 * r)
            have hk_ge_raw : (c - 14) ^ 2 / 2 ≤ kappa_T5 r := by
              unfold K_T5_T1_raw at hmin_t1; dsimp only at hmin_t1; rw [if_neg (by omega)] at hmin_t1
              have h2ge : 2 ≤ (c - 14) ^ 2 := Nat.le_trans (by decide) (Nat.pow_le_pow_left (by omega : 2 ≤ c - 14) 2)
              have : 1 ≤ (c - 14) ^ 2 / 2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr h2ge
              dsimp [c]; omega
            have hlin : 7 * (c + 1) ≤ 15 * (c - 14) := by omega
            have hsq := Nat.pow_le_pow_left hlin 2; rw [Nat.mul_pow, Nat.mul_pow] at hsq
            have hdiv2 : (c - 14) ^ 2 ≤ 2 * kappa_T5 r + 1 := by
              have := nat_div_lt_mul_succ_s24 ((c - 14) ^ 2) 2 (by decide); omega
            have h98 : 98 ≤ kappa_T5 r := by
              have : 14 ^ 2 ≤ (c - 14) ^ 2 := Nat.pow_le_pow_left (by omega : 14 ≤ c - 14) 2; omega
            have hsq_k : 99 * (7 ^ 2 * (c + 1) ^ 2) ≤ 15 ^ 2 * (200 * kappa_T5 r) := by
              have : 15 ^ 2 * (c - 14) ^ 2 ≤ 15 ^ 2 * (2 * kappa_T5 r + 1) := Nat.mul_le_mul_left _ hdiv2; omega
            have hcb_k := Nat.pow_le_pow_left hsq_k 3
            have hc1_cb : 4 * r ^ 2 < (c + 1) ^ 6 := by
              have h2 := pow_lt_pow_left_s24 (natCbrt_spec (2 * r)).2 (by decide : 1 ≤ 2)
              rw [Nat.mul_pow, show (2 : Nat) ^ 2 = 4 by decide, ← Nat.pow_mul] at h2; exact h2
            have hconst : (15 ^ 2) ^ 3 * 200 ^ 3 ≤ 400 * (4 * 99 ^ 3 * (7 ^ 2) ^ 3) := by decide
            have hL_eq : (99 * (7 ^ 2 * (c + 1) ^ 2)) ^ 3 = 99 ^ 3 * (7 ^ 2) ^ 3 * (c + 1) ^ 6 := by
              rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul (c + 1) 2 3, ← Nat.mul_assoc]
            have hR_eq : (15 ^ 2 * (200 * kappa_T5 r)) ^ 3 = (15 ^ 2) ^ 3 * 200 ^ 3 * (kappa_T5 r) ^ 3 := by
              rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_assoc]
            rw [hL_eq, hR_eq] at hcb_k
            have hfin : 4 * 99 ^ 3 * (7 ^ 2) ^ 3 * r ^ 2 ≤ 4 * 99 ^ 3 * (7 ^ 2) ^ 3 * (400 * (kappa_T5 r) ^ 3) := by
              calc 4 * 99 ^ 3 * (7 ^ 2) ^ 3 * r ^ 2 = 99 ^ 3 * (7 ^ 2) ^ 3 * (4 * r ^ 2) := by ac_rfl
                _ ≤ 99 ^ 3 * (7 ^ 2) ^ 3 * (c + 1) ^ 6 := Nat.mul_le_mul_left _ (Nat.le_of_lt hc1_cb)
                _ ≤ (15 ^ 2) ^ 3 * 200 ^ 3 * (kappa_T5 r) ^ 3 := hcb_k
                _ ≤ (400 * (4 * 99 ^ 3 * (7 ^ 2) ^ 3)) * (kappa_T5 r) ^ 3 := Nat.mul_le_mul_right _ hconst
                _ = 4 * 99 ^ 3 * (7 ^ 2) ^ 3 * (400 * (kappa_T5 r) ^ 3) := by ac_rfl
            exact Nat.le_of_mul_le_mul_left hfin (by decide)
  · intro r hr; exact K_T5_r23_of_ge_623217985 (Nat.le_trans (by decide : 623217985 ≤ 2 ^ 30) hr)
  · intro K hK; refine ⟨2 ^ (100 * K), fun r hr => ?_⟩
    have hm_ge : 100 * K + 1 ≤ bitLen r := bitLen_ge_of_pow_le_s24 (by omega) hr
    have hr623 : 623217985 ≤ r := Nat.le_trans (by decide : 623217985 ≤ 2 ^ 30)
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : 30 ≤ 100 * K)) hr)
    have hKA : 4 * K * ((M_T5_T2 r + 15) / 3 + 1) ≤ natCbrt (2 * r) := by
      have hpow_m : ∀ t : Nat, (4 * K * (4 * (t + 100 * K + 1) + 17)) ^ 3 ≤ 2 ^ (t + 100 * K + 1) := by
        intro t; induction t with
        | zero =>
          have hlin_k : ∀ d : Nat, (4 * (d + 10) * (4 * (100 * (d + 10) + 1) + 17)) ^ 3 ≤ 2 ^ (100 * (d + 10) + 1) := by
            intro d; induction d with
            | zero => apply pow2_le_of_56_s24 <;> decide
            | succ d ih =>
              let y := 4 * (d + 10) * (4 * (100 * (d + 10) + 1) + 17)
              let y' := 4 * (d + 1 + 10) * (4 * (100 * (d + 1 + 10) + 1) + 17)
              have hy4 : y' ≤ 4 * y := by
                have h1 : 4 * (d + 1 + 10) ≤ 2 * (4 * (d + 10)) := by omega
                have h2 : 4 * (100 * (d + 1 + 10) + 1) + 17 ≤ 2 * (4 * (100 * (d + 10) + 1) + 17) := by omega
                calc y' ≤ (2 * (4 * (d + 10))) * (2 * (4 * (100 * (d + 10) + 1) + 17)) := Nat.mul_le_mul h1 h2
                  _ = 4 * y := by dsimp [y]; rw [show (4 : Nat) = 2 * 2 by decide]; ac_rfl
              have hcube : y' ^ 3 ≤ 2 ^ 100 * y ^ 3 := by
                have h3 := Nat.pow_le_pow_left hy4 3; rw [Nat.mul_pow 4 y 3, show (4 : Nat) ^ 3 = 64 by decide] at h3
                have h64 : 64 ≤ 2 ^ 100 := Nat.le_trans (by decide : 64 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by decide) (by decide))
                exact Nat.le_trans h3 (Nat.mul_le_mul_right _ h64)
              have h2s : 2 ^ (100 * (d + 1 + 10) + 1) = 2 ^ 100 * 2 ^ (100 * (d + 10) + 1) := by
                rw [show 100 * (d + 1 + 10) + 1 = 100 + (100 * (d + 10) + 1) by omega, Nat.pow_add]
              rw [h2s]; exact Nat.le_trans hcube (Nat.mul_le_mul_left _ ih)
          have h := hlin_k (K - 10)
          rw [show K - 10 + 10 = K by omega] at h; simpa [Nat.zero_add] using h
        | succ t ih =>
          let x := 4 * K * (4 * (t + 100 * K + 1) + 17)
          let x' := 4 * K * (4 * (t + 1 + 100 * K + 1) + 17)
          have hx' : x' = x + 16 * K := by
            dsimp [x, x']; rw [show 4 * (t + 1 + 100 * K + 1) + 17 = (4 * (t + 100 * K + 1) + 17) + 4 by omega, Nat.mul_add]
            rw [show 4 * K * 4 = 16 * K by ac_rfl]
          have h16k : 100 * (16 * K) ≤ x := by
            have hmul := Nat.mul_le_mul_left (4 * K) (by omega : 1600 ≤ 4 * (t + 100 * K + 1) + 17)
            dsimp [x]; omega
          have hcube2 : x' ^ 3 ≤ 2 * x ^ 3 := by
            have hp3 := Nat.pow_le_pow_left (by omega : 100 * x' ≤ 101 * x) 3
            rw [Nat.mul_pow (100 : Nat) x' 3, Nat.mul_pow (101 : Nat) x 3] at hp3
            have h101 : 101 ^ 3 ≤ 2 * 100 ^ 3 := by decide
            have hfin : 100 ^ 3 * x' ^ 3 ≤ 100 ^ 3 * (2 * x ^ 3) :=
              Nat.le_trans hp3 (by rw [show 100 ^ 3 * (2 * x ^ 3) = (2 * 100 ^ 3) * x ^ 3 by ac_rfl]; exact Nat.mul_le_mul_right _ h101)
            exact Nat.le_of_mul_le_mul_left hfin (by decide)
          have h2e : 2 ^ (t + 1 + 100 * K + 1) = 2 * 2 ^ (t + 100 * K + 1) := by
            rw [show t + 1 + 100 * K + 1 = (t + 100 * K + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
          rw [h2e]; exact Nat.le_trans hcube2 (Nat.mul_le_mul_left 2 ih)
      have hmain := hpow_m (bitLen r - (100 * K + 1))
      rw [show bitLen r - (100 * K + 1) + 100 * K + 1 = bitLen r by omega] at hmain
      have hM : M_T5_T2 r ≤ 10 * bitLen r + 32 := by
        unfold M_T5_T2; have := Nat.mul_div_le (15 * bitLen r + 18) 19; omega
      have hA_le : (M_T5_T2 r + 15) / 3 + 1 ≤ 4 * bitLen r + 17 := by omega
      have h2m : 2 ^ bitLen r ≤ 2 * r := by
        have hb := ((bitLen_spec r).2 (by omega)).1
        have hpow : 2 ^ bitLen r = 2 * 2 ^ (bitLen r - 1) := by
          conv => lhs; rw [show bitLen r = (bitLen r - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        omega
      rw [le_natCbrt_iff]
      exact Nat.le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left (4 * K) hA_le) 3) (Nat.le_trans hmain h2m)
    have hraw_lb := K_T5_T2_raw_lb_of_4KA3 (by omega) hKA hK
    have hmin_le : min (K_T5_T2_mono r) (r / 150) + 1 ≤ kappa_T5 r := by
      unfold kappa_T5 K_T5; simp only [show ¬ (r < 623217985) by omega, ↓reduceIte]
      exact Nat.succ_le_succ (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    by_cases hdiv : r / 150 ≤ K_T5_T2_mono r
    · rw [Nat.min_eq_right hdiv] at hmin_le
      have hmul : r < 150 * kappa_T5 r := by have := nat_div_lt_mul_succ_s24 r 150 (by decide); omega
      have hcube := Nat.pow_le_pow_left (Nat.le_of_lt hmul) 3
      have h150_c : 150 ^ 3 ≤ 2 * 623217985 := by decide
      have h150 : 150 ^ 3 ≤ 2 * r := by omega
      have hfin : 150 ^ 3 * ((K - 1) ^ 3 * r ^ 2) ≤ 150 ^ 3 * (2 * K ^ 3 * (kappa_T5 r) ^ 3) := by
        calc 150 ^ 3 * ((K - 1) ^ 3 * r ^ 2) = (150 ^ 3 * r ^ 2) * (K - 1) ^ 3 := by ac_rfl
          _ ≤ (2 * r * r ^ 2) * K ^ 3 :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ h150) (Nat.pow_le_pow_left (by omega) 3)
          _ = 2 * K ^ 3 * r ^ 3 := by rw [Nat.pow_succ r 2, Nat.mul_comm (r ^ 2) r]; ac_rfl
          _ ≤ 2 * K ^ 3 * (150 * kappa_T5 r) ^ 3 := Nat.mul_le_mul_left _ hcube
          _ = 150 ^ 3 * (2 * K ^ 3 * (kappa_T5 r) ^ 3) := by rw [Nat.mul_pow]; ac_rfl
      exact Nat.le_of_mul_le_mul_left hfin (by decide)
    · rw [Nat.min_eq_left (by omega : K_T5_T2_mono r ≤ r / 150)] at hmin_le
      have hraw : K_T5_T2_raw r ≤ K_T5_T2_mono r := by
        unfold K_T5_T2_mono; rw [if_neg (by omega)]; exact Nat.le_max_left _ _
      exact Nat.le_trans hraw_lb (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3))

private theorem quad_farey_scale_s24 (q x : Nat) (hq : 2 ≤ q) (hx : 11 ≤ x) :
    q * (12 * (x + 1) * (2 * x + 64)) ≤ 12 * (q * x + 1) * (2 * (q * x) + 64) := by
  have h1 : 12 * (x + 1) * (2 * x + 64) = 24 * x ^ 2 + 792 * x + 768 := by
    rw [Nat.mul_assoc 12, nat_quad_12_s24 1 64 x, Nat.mul_add, Nat.mul_add]; omega
  have hlhs : q * (12 * (x + 1) * (2 * x + 64)) = 24 * (q * x ^ 2) + 792 * (q * x) + 768 * q := by
    rw [h1, Nat.mul_add, Nat.mul_add,
        show q * (24 * x ^ 2) = 24 * (q * x ^ 2) by ac_rfl,
        show q * (792 * x) = 792 * (q * x) by ac_rfl, show q * 768 = 768 * q by ac_rfl]
  have hrhs : 12 * (q * x + 1) * (2 * (q * x) + 64) = 24 * (q * q * x ^ 2) + 792 * (q * x) + 768 := by
    rw [Nat.mul_assoc 12, show 2 * (q * x) = (2 * q) * x by ac_rfl,
        nat_quad_ab_s24 q 1 (2 * q) 64 x, Nat.mul_add, Nat.mul_add,
        show 12 * (q * (2 * q) * x ^ 2) = 24 * (q * q * x ^ 2) by
          have ht : q * (2 * q) * x ^ 2 = 2 * (q * q * x ^ 2) := by ac_rfl
          rw [ht, ← Nat.mul_assoc 12 2],
        show 12 * ((q * 64 + 1 * (2 * q)) * x) = 792 * (q * x) by
          rw [show q * 64 + 1 * (2 * q) = 66 * q by omega]; ac_rfl]
  have hxx : 121 ≤ x ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hx hx
  have hq_sub : q * x ^ 2 + 121 * q * (q - 1) ≤ q * q * x ^ 2 := by
    have hmul_le := Nat.mul_le_mul_right (q * (q - 1)) hxx
    have h_eq : q * x ^ 2 + x ^ 2 * (q * (q - 1)) = q * q * x ^ 2 := by
      calc q * x ^ 2 + x ^ 2 * (q * (q - 1)) = (q + q * (q - 1)) * x ^ 2 := by
            rw [Nat.add_mul, Nat.mul_comm (x ^ 2) (q * (q - 1))]
        _ = q * (1 + (q - 1)) * x ^ 2 := by rw [Nat.mul_add, Nat.mul_one]
        _ = q * q * x ^ 2 := by rw [show 1 + (q - 1) = q by omega]
    have : 121 * q * (q - 1) = 121 * (q * (q - 1)) := by ac_rfl
    omega
  have h121 : 121 * q ≤ 121 * q * (q - 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h24_sub := Nat.mul_le_mul_left 24 hq_sub
  rw [hlhs, hrhs]; omega

private theorem div150_scale_s24 (q r' : Nat) (hq : 1 ≤ q) : (q * r') / 150 + 1 ≤ q * (r' / 150 + 1) := by
  have hlt := nat_div_lt_mul_succ_s24 r' 150 (by decide)
  have hq_lt : q * r' < q * (r' / 150 + 1) * 150 := calc
    q * r' < q * (150 * (r' / 150 + 1)) := Nat.mul_lt_mul_of_pos_left hlt hq
    _ = q * (r' / 150 + 1) * 150 := by ac_rfl
  exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 150)).mpr hq_lt

private theorem r_div150_le_T1_small_s24 (r' : Nat) (hr' : 1 ≤ r') (hlt : r' < 42592) :
    r' / 150 ≤ max 10 (max (K_Farey_s24 r') (K_T5_T1_raw r')) := by
  by_cases h1650 : r' < 1650
  · exact Nat.le_trans (by omega : r' / 150 ≤ 10) (Nat.le_max_left _ _)
  · by_cases h12k : r' < 12000
    · let a := r' / 150; have ha79 : a ≤ 79 := by dsimp [a]; omega
      have har : 150 * a ≤ r' := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self r' 150
      have hsq : (2 * a + 33) ^ 2 ≤ (19 * r' + 5766) / 6 := by
        rw [Nat.le_div_iff_mul_le (by decide : 0 < 6)]
        have hexp : 6 * (2 * a + 33) ^ 2 = 24 * a ^ 2 + 792 * a + 6534 := by rw [nat_lin_sq_plus_s24 2 a 33]; omega
        have h24 : 24 * a ^ 2 ≤ 24 * 79 * a := by
          rw [Nat.pow_two]; calc 24 * (a * a) ≤ 24 * (79 * a) := Nat.mul_le_mul_left 24 (Nat.mul_le_mul_right a ha79)
            _ = 24 * 79 * a := by ac_rfl
        have ha_ge : 768 ≤ 162 * a := by dsimp [a]; omega
        omega
      have hkf : a ≤ K_Farey_s24 r' := by unfold K_Farey_s24; have := le_natSqrt_iff_s24.mpr hsq; omega
      exact Nat.le_trans hkf (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    · let c := natCbrt (2 * r')
      have hc28 : 28 ≤ c := le_natCbrt_iff.mpr (by omega : 28 ^ 3 ≤ 2 * r')
      have hc43 : c ≤ 43 := Nat.le_of_lt_succ (lt_natCbrt_of_lt_cube (by omega : 2 * r' < 44 ^ 3))
      have hchk : (List.range 44).all (fun x => decide (x < 28) || decide ((x + 1) ^ 3 ≤ 150 * ((x - 14) ^ 2 - 2))) = true := by decide
      have hmem := List.all_eq_true.mp hchk c (List.mem_range.mpr (by omega)); simp only [Bool.or_eq_true, decide_eq_true_eq] at hmem
      have hcub : (c + 1) ^ 3 ≤ 150 * ((c - 14) ^ 2 - 2) := by rcases hmem with h28 | hok <;> first | omega | exact hok
      have hdiv_le : r' / 150 ≤ (c - 14) ^ 2 / 2 - 1 := by have h1 : 2 * r' < 150 * ((c - 14) ^ 2 - 2) := Nat.lt_of_lt_of_le (natCbrt_spec (2 * r')).2 hcub; omega
      have hraw : r' / 150 ≤ K_T5_T1_raw r' := by unfold K_T5_T1_raw; dsimp only; rw [if_neg (by omega)]; exact hdiv_le
      exact Nat.le_trans hraw (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))

private def bsearchCubeA_s24 (q u : Nat) : Nat → Nat → Nat → Nat
  | 0, _, hi => hi
  | fuel + 1, lo, hi => let mid := (lo + hi) / 2; if q * (u + 15) ^ 3 ≤ (mid + 15) ^ 3 then bsearchCubeA_s24 q u fuel lo mid else bsearchCubeA_s24 q u fuel (mid + 1) hi

private theorem cubeScaleSmallCheck_s24 :
    ∀ q u : Nat, 2 ≤ q → q ≤ 11 → 30 ≤ u → u ≤ 122 →
      let a := bsearchCubeA_s24 q u 9 0 512; q * (u + 15) ^ 3 ≤ (a + 15) ^ 3 ∧ a ^ 2 ≤ q * (u ^ 2 - 1) := by
  have hchk : (List.range 12).all (fun q => decide (q < 2) || (List.range 123).all (fun u => decide (u < 30) ||
      (let a := bsearchCubeA_s24 q u 9 0 512; decide (q * (u + 15) ^ 3 ≤ (a + 15) ^ 3 ∧ a ^ 2 ≤ q * (u ^ 2 - 1))))) = true := by decide
  intro q u hq2 hq11 hu30 hu122
  have hm1 := List.all_eq_true.mp hchk q (List.mem_range.mpr (by omega)); simp only [Bool.or_eq_true, decide_eq_true_eq] at hm1
  rcases hm1 with h2 | hm2
  · omega
  · have hm3 := List.all_eq_true.mp hm2 u (List.mem_range.mpr (by omega)); simp only [Bool.or_eq_true, decide_eq_true_eq] at hm3
    rcases hm3 with h30 | hok <;> first | omega | exact hok

private theorem cube_scale_general_s24 {q u A s : Nat} (hq : 2 ≤ q) (hA : 14 ≤ A)
    (_hu_pos : 1 ≤ u) (hs_spec : q * (u ^ 2 - 1) < (s + 1) ^ 2)
    (hquad : 10000 * (u + A + 1) ^ 2 ≤ 12599 * (u ^ 2 - 1)) :
    q * (u + A + 1) ^ 3 ≤ (s + A + 1) ^ 3 := by
  have h1 : 10000 * q * (u + A + 1) ^ 2 < 12599 * (s + 1) ^ 2 := by
    calc 10000 * q * (u + A + 1) ^ 2 = q * (10000 * (u + A + 1) ^ 2) := by ac_rfl
      _ ≤ q * (12599 * (u ^ 2 - 1)) := Nat.mul_le_mul_left q hquad
      _ = 12599 * (q * (u ^ 2 - 1)) := by ac_rfl
      _ < 12599 * (s + 1) ^ 2 := Nat.mul_lt_mul_of_pos_left hs_spec (by decide)
  have h3 := Nat.pow_le_pow_left (Nat.le_of_lt h1) 3
  rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h3
  have hcb_const : 12599 ^ 3 ≤ 2 * 10000 ^ 3 := by decide
  have hq_ge : 10000 ^ 3 * 2 * q ^ 2 ≤ 10000 ^ 3 * q ^ 3 := by
    have : 2 * q ^ 2 ≤ q ^ 3 := by rw [Nat.pow_succ q 2, Nat.mul_comm (q ^ 2) q]; exact Nat.mul_le_mul_right (q ^ 2) hq
    rw [show 10000 ^ 3 * 2 * q ^ 2 = 10000 ^ 3 * (2 * q ^ 2) by ac_rfl]; exact Nat.mul_le_mul_left _ this
  have h6 : (2 * 10000 ^ 3) * (q * (u + A + 1) ^ 3) ^ 2 ≤ (2 * 10000 ^ 3) * (s + 1) ^ 6 := by
    calc (2 * 10000 ^ 3) * (q * (u + A + 1) ^ 3) ^ 2
        = (10000 ^ 3 * 2 * q ^ 2) * (u + A + 1) ^ 6 := by rw [Nat.mul_pow, ← Nat.pow_mul]; ac_rfl
      _ ≤ (10000 ^ 3 * q ^ 3) * (u + A + 1) ^ 6 := Nat.mul_le_mul_right _ hq_ge
      _ ≤ 12599 ^ 3 * (s + 1) ^ 6 := h3
      _ ≤ (2 * 10000 ^ 3) * (s + 1) ^ 6 := Nat.mul_le_mul_right _ hcb_const
  have h6' : (q * (u + A + 1) ^ 3) ^ 2 ≤ ((s + 1) ^ 3) ^ 2 := by
    have h := Nat.le_of_mul_le_mul_left h6 (by decide); rwa [← Nat.pow_mul]
  have h3_s1 : q * (u + A + 1) ^ 3 ≤ (s + 1) ^ 3 := by
    apply Classical.byContradiction; intro hgt
    have := pow_lt_pow_left_s24 (by omega : (s + 1) ^ 3 < q * (u + A + 1) ^ 3) (by decide : 1 ≤ 2); omega
  exact Nat.le_trans h3_s1 (Nat.pow_le_pow_left (by omega) 3)

private theorem K_T5_T1_raw_scale_ge_42592 {q r' : Nat} (hq : 2 ≤ q) (hr' : 42592 ≤ r') :
    K_T5_T1_raw (q * r') + 1 ≤ q * (K_T5_T1_raw r' + 1) := by
  let c := natCbrt (2 * r')
  have hc44 : 44 ≤ c := le_natCbrt_iff.mpr (by omega : 44 ^ 3 ≤ 2 * r')
  let u := c - 14; have hu30 : 30 ≤ u := by dsimp [u]; omega
  have hraw : K_T5_T1_raw r' + 1 = u ^ 2 / 2 := by
    unfold K_T5_T1_raw; dsimp only; rw [if_neg (by omega)]
    have h2ge : 2 ≤ u ^ 2 := Nat.le_trans (by decide) (Nat.pow_le_pow_left (by omega : 2 ≤ u) 2)
    have h1d : 1 ≤ u ^ 2 / 2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr h2ge
    dsimp [u, c] at h1d ⊢; omega
  let x := K_T5_T1_raw r' + 1
  have hu_le : u ^ 2 - 1 ≤ 2 * x := by
    have := nat_div_lt_mul_succ_s24 (u ^ 2) 2 (by decide); dsimp [x]; rw [hraw]; omega
  let s := natSqrt (2 * q * x)
  have hs_spec : q * (u ^ 2 - 1) < (s + 1) ^ 2 := by
    have h1 : q * (u ^ 2 - 1) ≤ 2 * q * x := by
      calc q * (u ^ 2 - 1) ≤ q * (2 * x) := Nat.mul_le_mul_left q hu_le
        _ = 2 * q * x := by ac_rfl
    exact Nat.lt_of_le_of_lt h1 (natSqrt_spec (2 * q * x)).2
  have hcube_bound : q * (u + 15) ^ 3 ≤ (s + 15) ^ 3 := by
    by_cases hu123 : 123 ≤ u
    · have hquad : 10000 * (u + 14 + 1) ^ 2 ≤ 12599 * (u ^ 2 - 1) := by
        have h1 := sq_add_s24 u 15; have h2 := mul_le_sq_s24 hu123
        have h3 : 15129 ≤ u ^ 2 := Nat.le_trans (by decide) (Nat.pow_le_pow_left hu123 2)
        have h300k : 300000 * u ≤ 2440 * u ^ 2 := by
          calc 300000 * u ≤ (2440 * 123) * u := Nat.mul_le_mul_right u (by decide)
            _ = 2440 * (123 * u) := by ac_rfl
            _ ≤ 2440 * u ^ 2 := Nat.mul_le_mul_left 2440 h2
        rw [show u + 14 + 1 = u + 15 by omega, h1]; omega
      simpa [Nat.add_assoc] using cube_scale_general_s24 hq (by decide) (by omega) hs_spec hquad
    · by_cases hq12 : 12 ≤ q
      · have hquad : 11 * (u + 15) ^ 2 ≤ 25 * (u ^ 2 - 1) := by
          have h1 := sq_add_s24 u 15; have h2 := mul_le_sq_s24 hu30
          have h3 : 900 ≤ u ^ 2 := Nat.le_trans (by decide) (Nat.pow_le_pow_left hu30 2)
          rw [h1]; omega
        have h1 : 11 * q * (u + 15) ^ 2 < 25 * (s + 1) ^ 2 := by
          calc 11 * q * (u + 15) ^ 2 = q * (11 * (u + 15) ^ 2) := by ac_rfl
            _ ≤ q * (25 * (u ^ 2 - 1)) := Nat.mul_le_mul_left q hquad
            _ = 25 * (q * (u ^ 2 - 1)) := by ac_rfl
            _ < 25 * (s + 1) ^ 2 := Nat.mul_lt_mul_of_pos_left hs_spec (by decide)
        have h3 := Nat.pow_le_pow_left (Nat.le_of_lt h1) 3
        rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h3
        have hconst : 25 ^ 3 ≤ 11 ^ 3 * 12 := by decide
        have hq_ge : 11 ^ 3 * 12 * q ^ 2 ≤ 11 ^ 3 * q ^ 3 := by
          have : 12 * q ^ 2 ≤ q ^ 3 := by rw [Nat.pow_succ q 2, Nat.mul_comm (q ^ 2) q]; exact Nat.mul_le_mul_right (q ^ 2) hq12
          rw [show 11 ^ 3 * 12 * q ^ 2 = 11 ^ 3 * (12 * q ^ 2) by ac_rfl]; exact Nat.mul_le_mul_left _ this
        have h6 : 25 ^ 3 * (q * (u + 15) ^ 3) ^ 2 ≤ 25 ^ 3 * (s + 1) ^ 6 := by
          calc 25 ^ 3 * (q * (u + 15) ^ 3) ^ 2 = 25 ^ 3 * q ^ 2 * (u + 15) ^ 6 := by rw [Nat.mul_pow, ← Nat.pow_mul]; ac_rfl
            _ ≤ (11 ^ 3 * 12) * q ^ 2 * (u + 15) ^ 6 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hconst)
            _ = (11 ^ 3 * 12 * q ^ 2) * (u + 15) ^ 6 := by ac_rfl
            _ ≤ (11 ^ 3 * q ^ 3) * (u + 15) ^ 6 := Nat.mul_le_mul_right _ hq_ge
            _ ≤ 25 ^ 3 * (s + 1) ^ 6 := h3
        have h6' : (q * (u + 15) ^ 3) ^ 2 ≤ ((s + 1) ^ 3) ^ 2 := by
          have h := Nat.le_of_mul_le_mul_left h6 (by decide); rwa [← Nat.pow_mul]
        have h3_s1 : q * (u + 15) ^ 3 ≤ (s + 1) ^ 3 := by
          apply Classical.byContradiction; intro hgt
          have := pow_lt_pow_left_s24 (by omega : (s + 1) ^ 3 < q * (u + 15) ^ 3) (by decide : 1 ≤ 2); omega
        exact Nat.le_trans h3_s1 (Nat.pow_le_pow_left (by omega) 3)
      · have hchk := cubeScaleSmallCheck_s24 q u hq (by omega) hu30 (by omega)
        have ha_le : bsearchCubeA_s24 q u 9 0 512 ≤ s := by
          apply Classical.byContradiction; intro hgt
          have : (s + 1) ^ 2 ≤ (bsearchCubeA_s24 q u 9 0 512) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          have := hchk.2; omega
        exact Nat.le_trans hchk.1 (Nat.pow_le_pow_left (by omega) 3)
  have h2qr : 2 * (q * r') < (s + 15) ^ 3 := by
    have hr_lt : 2 * r' < (u + 15) ^ 3 := by rw [show u + 15 = c + 1 by dsimp [u]; omega]; exact (natCbrt_spec (2 * r')).2
    calc 2 * (q * r') = q * (2 * r') := by ac_rfl
      _ < q * (u + 15) ^ 3 := Nat.mul_lt_mul_of_pos_left hr_lt (by omega)
      _ ≤ (s + 15) ^ 3 := hcube_bound
  have hcq : natCbrt (2 * (q * r')) ≤ s + 14 := Nat.le_of_lt_succ (lt_natCbrt_of_lt_cube h2qr)
  by_cases h14 : natCbrt (2 * (q * r')) ≤ 14
  · unfold K_T5_T1_raw; dsimp only; rw [if_pos h14]; have hx1 : 1 ≤ x := by dsimp [x]; rw [hraw]; omega
    exact Nat.le_trans (by omega : 1 ≤ q) (Nat.le_mul_of_pos_right q hx1)
  · have hc_mono : 44 ≤ natCbrt (2 * (q * r')) := Nat.le_trans hc44 (natCbrt_mono (by rw [show 2 * (q * r') = q * (2 * r') by ac_rfl]; exact Nat.le_mul_of_pos_left _ (by omega)))
    have h2ge : 2 ≤ (natCbrt (2 * (q * r')) - 14) ^ 2 := Nat.le_trans (by decide) (Nat.pow_le_pow_left (by omega : 2 ≤ natCbrt (2 * (q * r')) - 14) 2)
    have h1d : 1 ≤ (natCbrt (2 * (q * r')) - 14) ^ 2 / 2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr h2ge
    have hsq_cq := Nat.pow_le_pow_left (by omega : natCbrt (2 * (q * r')) - 14 ≤ s) 2
    have hs2 : s ^ 2 ≤ 2 * (q * x) := by rw [← Nat.mul_assoc]; exact (natSqrt_spec (2 * q * x)).1
    have hdiv := div2_le_of_le_mul2_s24 (Nat.le_trans hsq_cq hs2)
    have hlhs : K_T5_T1_raw (q * r') + 1 = (natCbrt (2 * (q * r')) - 14) ^ 2 / 2 := by
      unfold K_T5_T1_raw; dsimp only; rw [if_neg h14]; omega
    rw [hlhs]; exact hdiv

/-- `(d)` Nonprimitive scaling for Tier 1 `K_T5_T1`: `K_T5_T1(q * r') + 1 ≤ q * (K_T5_T1 r' + 1)`. -/
theorem K_T5_T1_nonprimitive_scaling (q r' : Nat) (hq : 1 ≤ q) (hr' : 1 ≤ r')
    (_hqr : q * r' < 623217985) : K_T5_T1 (q * r') + 1 ≤ q * (K_T5_T1 r' + 1) := by
  by_cases hq1 : q = 1
  · subst hq1; simp
  · have hq2 : 2 ≤ q := by omega
    let x := K_T5_T1 r' + 1
    have hx11 : 11 ≤ x := by have : 10 ≤ K_T5_T1 r' := (by unfold K_T5_T1; exact Nat.le_max_left _ _); dsimp [x]; omega
    have hkf_lt : K_Farey_s24 r' < x := by
      have : K_Farey_s24 r' ≤ K_T5_T1 r' := by unfold K_T5_T1; exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      dsimp [x]; omega
    have hkf_qr : K_Farey_s24 (q * r') + 1 ≤ q * x := by
      have hkf := K_Farey_spec_gt_s24 hkf_lt
      have hmul : 19 * (q * r') < q * (12 * (x + 1) * (2 * x + 64)) := by
        rw [show 19 * (q * r') = q * (19 * r') by ac_rfl]; exact Nat.mul_lt_mul_of_pos_left hkf (by omega)
      have := K_Farey_spec_lt_of_ineq_s24 (Nat.mul_pos (by omega) (by omega))
        (Nat.lt_of_lt_of_le hmul (quad_farey_scale_s24 q x hq2 hx11)); omega
    have hmin_qr : min (K_T5_T1_raw (q * r')) ((q * r') / 150) + 1 ≤ q * x := by
      by_cases hr42 : r' < 42592
      · have hr_le := r_div150_le_T1_small_s24 r' hr' hr42
        have hr_le_T1 : r' / 150 ≤ K_T5_T1 r' := by
          unfold K_T5_T1
          rcases nat_max_le_or_s24 hr_le with h10 | hrest
          · exact Nat.le_trans h10 (Nat.le_max_left _ _)
          · rcases nat_max_le_or_s24 hrest with hkf | hraw
            · exact Nat.le_trans hkf (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
            · exact Nat.le_trans (Nat.le_min.mpr ⟨hraw, Nat.le_refl _⟩) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        exact Nat.le_trans (Nat.succ_le_succ (Nat.min_le_right _ _))
          (Nat.le_trans (div150_scale_s24 q r' hq) (Nat.mul_le_mul_left q (by dsimp [x]; omega)))
      · have hr42_ge : 42592 ≤ r' := by omega
        by_cases hdiv : r' / 150 ≤ K_T5_T1_raw r'
        · have hmin : min (K_T5_T1_raw r') (r' / 150) = r' / 150 := Nat.min_eq_right hdiv
          have hr_le_T1 : r' / 150 ≤ K_T5_T1 r' := by
            unfold K_T5_T1; exact Nat.le_trans (Nat.le_of_eq hmin.symm) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
          exact Nat.le_trans (Nat.succ_le_succ (Nat.min_le_right _ _))
            (Nat.le_trans (div150_scale_s24 q r' hq) (Nat.mul_le_mul_left q (by dsimp [x]; omega)))
        · have hr_le_T1 : K_T5_T1_raw r' ≤ K_T5_T1 r' := by
            unfold K_T5_T1
            exact Nat.le_trans (Nat.le_min.mpr ⟨Nat.le_refl _, by omega⟩) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
          exact Nat.le_trans (Nat.succ_le_succ (Nat.min_le_left _ _))
            (Nat.le_trans (K_T5_T1_raw_scale_ge_42592 hq2 hr42_ge) (Nat.mul_le_mul_left q (by dsimp [x]; omega)))
    have h11 : 11 ≤ q * x := Nat.le_trans (by omega : 11 ≤ q * 11) (Nat.mul_le_mul_left q hx11)
    have hm : K_T5_T1 (q * r') ≤ q * x - 1 := by
      unfold K_T5_T1; exact Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega, by omega⟩⟩
    dsimp [x] at hm h11; omega

private theorem K_T5_T2_mono_le_T1_raw {r : Nat} (hr : 623217985 ≤ r) :
    K_T5_T2_mono r ≤ K_T5_T1_raw r := by
  unfold K_T5_T2_mono; rw [if_neg (by omega)]
  have h29_lt : 2 ^ 29 < 623217985 := by decide
  have hbl30 : 30 ≤ bitLen r := bitLen_ge_of_pow_le_s24 (by decide) (by omega)
  have hraw_le : ∀ R : Nat, R ≤ r → 2 ^ 28 ≤ R → K_T5_T2_raw R ≤ K_T5_T1_raw r := by
    intro R hRr hR28
    have hblR : 29 ≤ bitLen R := bitLen_ge_of_pow_le_s24 (by decide) hR28
    have hM : 292 ≤ M_T5_T2 R := by
      unfold M_T5_T2
      have : 23 ≤ (15 * bitLen R + 18) / 19 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
      omega
    unfold K_T5_T2_raw K_T5_T1_raw; rw [if_neg (by omega)]; dsimp only
    have hcR := natCbrt_mono (by omega : 2 * R ≤ 2 * r)
    by_cases hle : natCbrt (2 * R) ≤ (M_T5_T2 R + 15) / 3
    · rw [if_pos hle]; exact Nat.zero_le _
    · rw [if_neg hle, if_neg (by omega)]
      exact Nat.sub_le_sub_right (div_mono_s24 (by decide) (Nat.pow_le_pow_left (by omega) 2)) 1
  have h28 : 2 ^ 28 ≤ 2 ^ (bitLen r - 1) - 1 := by
    have : 2 ^ 29 ≤ 2 ^ (bitLen r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h28_29 : 2 ^ 28 + 1 ≤ 2 ^ 29 := by decide
    omega
  exact Nat.max_le.mpr ⟨hraw_le r (Nat.le_refl r) (by omega),
    hraw_le _ (by have := ((bitLen_spec r).2 (by omega)).1; omega) h28⟩

private theorem K_T5_T2_mono_scaling {q r' : Nat} (hq : 2 ≤ q) (hr' : 623217985 ≤ r') :
    K_T5_T2_mono (q * r') + 1 ≤ q * (K_T5_T2_mono r' + 1) := by
  have hqr_pos : 1 ≤ q * r' := Nat.mul_pos (by omega) (by omega)
  have hbl_r'_pos : 1 ≤ bitLen r' := by
    apply Classical.byContradiction; intro h0
    have h0' : bitLen r' = 0 := by omega
    have := ((bitLen_spec r').2 (by omega)).2; rw [h0'] at this; omega
  have hbl_qr : bitLen r' + 1 ≤ bitLen (q * r') := by
    have hb1 := ((bitLen_spec r').2 (by omega)).1
    have hb2 := ((bitLen_spec (q * r')).2 hqr_pos).2
    have h2pow : 2 ^ bitLen r' = 2 * 2 ^ (bitLen r' - 1) := by
      conv => lhs; rw [show bitLen r' = (bitLen r' - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hpow_le : 2 ^ bitLen r' ≤ q * r' := by
      have : 2 * r' ≤ q * r' := Nat.mul_le_mul_right r' hq; omega
    apply Classical.byContradiction; intro hlt
    have : 2 ^ bitLen (q * r') ≤ 2 ^ bitLen r' := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  let A := (M_T5_T2 r' + 15) / 3
  have hmono_ub : K_T5_T2_mono (q * r') ≤
      (if natCbrt (2 * (q * r')) ≤ A then 0 else (natCbrt (2 * (q * r')) - A) ^ 2 / 2 - 1) := by
    have hge14 : ¬ (q * r' < 2 ^ 14) := by
      have : 2 ^ 14 ≤ 623217985 := by decide
      have : r' ≤ q * r' := Nat.le_mul_of_pos_left r' (by omega); omega
    unfold K_T5_T2_mono; rw [if_neg hge14]
    have hbound : ∀ R : Nat, R ≤ q * r' → bitLen r' ≤ bitLen R →
        K_T5_T2_raw R ≤ (if natCbrt (2 * (q * r')) ≤ A then 0 else (natCbrt (2 * (q * r')) - A) ^ 2 / 2 - 1) := by
      intro R hRr hblR
      have hR0 : R ≠ 0 := by intro hz; subst hz; rw [(bitLen_spec 0).1.mp rfl] at hblR; omega
      have hM : M_T5_T2 r' ≤ M_T5_T2 R := by
        unfold M_T5_T2
        have := div_mono_s24 (by decide : 0 < 19) (by omega : 15 * bitLen r' + 18 ≤ 15 * bitLen R + 18)
        omega
      have hc_le := natCbrt_mono (by omega : 2 * R ≤ 2 * (q * r'))
      unfold K_T5_T2_raw; rw [if_neg hR0]; dsimp only
      split
      · exact Nat.zero_le _
      · rename_i hnot; rw [if_neg (by dsimp [A] at *; omega)]
        exact Nat.sub_le_sub_right (div_mono_s24 (by decide) (Nat.pow_le_pow_left (by dsimp [A] at *; omega) 2)) 1
    have hbl_pred : bitLen r' ≤ bitLen (2 ^ (bitLen (q * r') - 1) - 1) := by
      rw [bitLen_pred_pow2_s24 (bitLen (q * r') - 1) (by omega)]; omega
    have hpred_le : 2 ^ (bitLen (q * r') - 1) - 1 ≤ q * r' := by
      have := ((bitLen_spec (q * r')).2 hqr_pos).1; omega
    exact Nat.max_le.mpr ⟨hbound (q * r') (Nat.le_refl _) (by omega), hbound _ hpred_le hbl_pred⟩
  let c := natCbrt (2 * r')
  have hten := ten_A3_le_cbrt_tier2 r' hr'
  have hA106 : 106 ≤ A := by
    have h29_lt : 2 ^ 29 < 623217985 := by decide
    have hbl30 : 30 ≤ bitLen r' := bitLen_ge_of_pow_le_s24 (by decide) (by omega)
    have : 24 ≤ (15 * bitLen r' + 18) / 19 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
    dsimp [A]; unfold M_T5_T2; omega
  let u := c - A
  have hu_ge : 963 ≤ u := by dsimp [u, c, A] at *; omega
  have hx_eq : K_T5_T2_raw r' + 1 = u ^ 2 / 2 := by
    unfold K_T5_T2_raw; rw [if_neg (by omega)]; dsimp only; rw [if_neg (by dsimp [A, c] at *; omega)]
    have h2ge : 2 ≤ u ^ 2 := Nat.le_trans (by decide) (Nat.pow_le_pow_left (by omega : 2 ≤ u) 2)
    have h1d : 1 ≤ u ^ 2 / 2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr h2ge
    dsimp [u, A, c] at h1d ⊢; omega
  let x := K_T5_T2_raw r' + 1
  have hu_le : u ^ 2 - 1 ≤ 2 * x := by
    have := nat_div_lt_mul_succ_s24 (u ^ 2) 2 (by decide); dsimp [x]; rw [hx_eq]; omega
  let s := natSqrt (2 * q * x)
  have hs_spec : q * (u ^ 2 - 1) < (s + 1) ^ 2 := by
    have h1 : q * (u ^ 2 - 1) ≤ 2 * q * x := by
      calc q * (u ^ 2 - 1) ≤ q * (2 * x) := Nat.mul_le_mul_left q hu_le
        _ = 2 * q * x := by ac_rfl
    exact Nat.lt_of_le_of_lt h1 (natSqrt_spec (2 * q * x)).2
  have hquad : 10000 * (u + A + 1) ^ 2 ≤ 12599 * (u ^ 2 - 1) := by
    rw [show u + A = c by dsimp [u]; omega]
    have hlin : 9 * (c + 1) ≤ 10 * u := by dsimp [u, c, A] at *; omega
    have hsq := Nat.pow_le_pow_left hlin 2
    rw [Nat.mul_pow, Nat.mul_pow, show (9 : Nat) ^ 2 = 81 by decide, show (10 : Nat) ^ 2 = 100 by decide] at hsq
    have hu963 : 1000 ≤ u ^ 2 := Nat.le_trans (by decide) (Nat.pow_le_pow_left hu_ge 2)
    have h81 : 81 * (10000 * (c + 1) ^ 2) ≤ 81 * (12599 * (u ^ 2 - 1)) := by
      have : 10000 * (81 * (c + 1) ^ 2) ≤ 10000 * (100 * u ^ 2) := Nat.mul_le_mul_left 10000 hsq
      omega
    exact Nat.le_of_mul_le_mul_left h81 (by decide)
  have hcube_bound := cube_scale_general_s24 hq (by omega) (by omega) hs_spec hquad
  have h2qr : 2 * (q * r') < (s + A + 1) ^ 3 := by
    have hr_lt : 2 * r' < (u + A + 1) ^ 3 := by rw [show u + A + 1 = c + 1 by dsimp [u]; omega]; exact (natCbrt_spec (2 * r')).2
    calc 2 * (q * r') = q * (2 * r') := by ac_rfl
      _ < q * (u + A + 1) ^ 3 := Nat.mul_lt_mul_of_pos_left hr_lt (by omega)
      _ ≤ (s + A + 1) ^ 3 := hcube_bound
  have hcq : natCbrt (2 * (q * r')) ≤ s + A := Nat.le_of_lt_succ (lt_natCbrt_of_lt_cube h2qr)
  have hub_qx : K_T5_T2_mono (q * r') + 1 ≤ q * x := by
    by_cases hle : natCbrt (2 * (q * r')) ≤ A
    · rw [if_pos hle] at hmono_ub
      have hu2 : 2 ≤ u ^ 2 := Nat.le_trans (by decide) (Nat.pow_le_pow_left (by omega : 2 ≤ u) 2)
      have hx1 : 1 ≤ x := by dsimp [x]; rw [hx_eq]; omega
      exact Nat.le_trans (by omega : K_T5_T2_mono (q * r') + 1 ≤ q * 1) (Nat.mul_le_mul_left q hx1)
    · rw [if_neg hle] at hmono_ub
      have hc_mono : c ≤ natCbrt (2 * (q * r')) := natCbrt_mono (by rw [show 2 * (q * r') = q * (2 * r') by ac_rfl]; exact Nat.le_mul_of_pos_left _ (by omega))
      have h2ge : 2 ≤ (natCbrt (2 * (q * r')) - A) ^ 2 :=
        Nat.le_trans (by decide) (Nat.pow_le_pow_left (by omega : 2 ≤ natCbrt (2 * (q * r')) - A) 2)
      have h1d : 1 ≤ (natCbrt (2 * (q * r')) - A) ^ 2 / 2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr h2ge
      have hsq_cq := Nat.pow_le_pow_left (by omega : natCbrt (2 * (q * r')) - A ≤ s) 2
      have hs2 : s ^ 2 ≤ 2 * (q * x) := by rw [← Nat.mul_assoc]; exact (natSqrt_spec (2 * q * x)).1
      have hdiv := div2_le_of_le_mul2_s24 (Nat.le_trans hsq_cq hs2); omega
  have hx_le_mono : x ≤ K_T5_T2_mono r' + 1 := by
    dsimp [x]; unfold K_T5_T2_mono; rw [if_neg (by omega)]; exact Nat.succ_le_succ (Nat.le_max_left _ _)
  exact Nat.le_trans hub_qx (Nat.mul_le_mul_left q hx_le_mono)

private theorem kappa_T5_np_small_farey_s24 (q r' : Nat) (hq : 1 ≤ q) (hq2 : 2 ≤ q)
    (hr'_lt : r' < 623217985) (h1_kap : 1 ≤ q * kappa_T5 r') :
    K_Farey_s24 (q * r') + 1 ≤ q * kappa_T5 r' := by
  have hkf := K_Farey_spec_gt_s24 (K_Farey_lt_kappa_T5 r' hr'_lt)
  have hmul : 19 * (q * r') < q * (12 * (kappa_T5 r' + 1) * (2 * kappa_T5 r' + 64)) := by
    rw [show 19 * (q * r') = q * (19 * r') by ac_rfl]; exact Nat.mul_lt_mul_of_pos_left hkf hq
  exact K_Farey_spec_lt_of_ineq_s24 h1_kap
    (Nat.lt_of_lt_of_le hmul (quad_farey_scale_s24 q (kappa_T5 r') hq2 (kappa_T5_ge_11 r')))

private theorem min_scale_aux_s24 (q a1 b1 a2 b2 K : Nat)
    (hq : 1 ≤ q) (h1 : a1 + 1 ≤ q * (a2 + 1)) (h2 : b1 ≤ b2) (hmin : min a2 b2 + 1 ≤ K) :
    min a1 b1 + 1 ≤ q * K := by
  by_cases hb : b2 ≤ a2
  · rw [Nat.min_eq_right hb] at hmin
    exact Nat.le_trans (Nat.succ_le_succ (Nat.le_trans (Nat.min_le_right _ _) h2))
      (Nat.le_trans (Nat.le_mul_of_pos_left _ hq) (Nat.mul_le_mul_left q hmin))
  · have ha : a2 ≤ b2 := Nat.le_of_not_ge hb
    rw [Nat.min_eq_left ha] at hmin
    exact Nat.le_trans (Nat.succ_le_succ (Nat.min_le_left _ _))
      (Nat.le_trans h1 (Nat.mul_le_mul_left q hmin))

private theorem kappa_T5_np_small_min_s24 (q r' : Nat) (hq : 1 ≤ q) (hr' : 1 ≤ r')
    (hr'_lt : r' < 623217985) (hqr_lt : q * r' < 623217985) :
    min (K_T5_T1 (q * r')) (K_T5_T2_mono 623217985) + 1 ≤ q * kappa_T5 r' := by
  have hmin_r : min (K_T5_T1 r') (K_T5_T2_mono 623217985) + 1 ≤ kappa_T5 r' := by
    unfold kappa_T5 K_T5; simp only [hr'_lt, ↓reduceIte]
    exact Nat.succ_le_succ (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  exact min_scale_aux_s24 q _ _ _ _ _ hq (K_T5_T1_nonprimitive_scaling q r' hq hr' hqr_lt) (Nat.le_refl _) hmin_r

private theorem kappa_T5_np_small_s24 (q r' : Nat) (hq : 1 ≤ q) (hq2 : 2 ≤ q) (hr' : 1 ≤ r')
    (hqr_lt : q * r' < 623217985) (hcm_qr : K_closed_mono (q * r') + 1 ≤ q * kappa_T5 r')
    (h11_qr : 11 ≤ q * kappa_T5 r') : kappa_T5 (q * r') ≤ q * kappa_T5 r' := by
  have hr'_lt : r' < 623217985 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left r' hq) hqr_lt
  have h1_kap : 1 ≤ q * kappa_T5 r' := Nat.le_trans (by decide : 1 ≤ 11) h11_qr
  have hkf_qr := kappa_T5_np_small_farey_s24 q r' hq hq2 hr'_lt h1_kap
  have hmin_qr := kappa_T5_np_small_min_s24 q r' hq hr' hr'_lt hqr_lt
  have hhm : K_T5 (q * r') ≤ q * kappa_T5 r' - 1 := by
    unfold K_T5; rw [if_pos hqr_lt]
    exact Nat.max_le.mpr ⟨Nat.le_sub_one_of_lt h11_qr, Nat.max_le.mpr ⟨Nat.le_sub_one_of_lt hkf_qr,
      Nat.max_le.mpr ⟨Nat.le_sub_one_of_lt hcm_qr, Nat.le_sub_one_of_lt hmin_qr⟩⟩⟩
  exact (Nat.le_sub_iff_add_le h1_kap).mp hhm

private theorem kappa_T5_np_large_s24 (q r' : Nat) (hq : 1 ≤ q) (hq2 : 2 ≤ q) (hr' : 1 ≤ r')
    (hqr_ge : 623217985 ≤ q * r') (hcm_qr : K_closed_mono (q * r') + 1 ≤ q * kappa_T5 r')
    (h11_qr : 11 ≤ q * kappa_T5 r') : kappa_T5 (q * r') ≤ q * kappa_T5 r' := by
  have hmin_qr : min (K_T5_T2_mono (q * r')) ((q * r') / 150) + 1 ≤ q * kappa_T5 r' := by
    by_cases hr'_lt : r' < 623217985
    · have hmin_r : min (K_T5_T1 r') (K_T5_T2_mono 623217985) + 1 ≤ kappa_T5 r' := by
        unfold kappa_T5 K_T5; simp only [hr'_lt, ↓reduceIte]
        exact Nat.succ_le_succ (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
      by_cases hr42 : r' < 42592
      · have hr_le := r_div150_le_T1_small_s24 r' hr' hr42
        have h1_le : r' / 150 ≤ K_T5_T1 r' := by
          unfold K_T5_T1
          rcases nat_max_le_or_s24 hr_le with h10 | hrest
          · exact Nat.le_trans h10 (Nat.le_max_left _ _)
          · rcases nat_max_le_or_s24 hrest with hkf | hraw
            · exact Nat.le_trans hkf (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
            · exact Nat.le_trans (Nat.le_min.mpr ⟨hraw, Nat.le_refl _⟩) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        have h2_le : r' / 150 ≤ K_T5_T2_mono 623217985 := by have := K_T5_T2_mono_623217985_bounds.1; omega
        have hmin_div : r' / 150 + 1 ≤ kappa_T5 r' := by have := Nat.le_min.mpr ⟨h1_le, h2_le⟩; omega
        exact Nat.le_trans (Nat.succ_le_succ (Nat.min_le_right _ _)) (Nat.le_trans (div150_scale_s24 q r' hq) (Nat.mul_le_mul_left q hmin_div))
      · have hr42_ge : 42592 ≤ r' := by omega
        by_cases ht2 : K_T5_T2_mono 623217985 ≤ K_T5_T1 r'
        · rw [Nat.min_eq_right ht2] at hmin_r
          have hqr_c := Nat.mul_le_mul_left q (by omega : r' ≤ 623217985)
          exact Nat.le_trans (Nat.succ_le_succ (Nat.min_le_left _ _))
            (Nat.le_trans (Nat.succ_le_succ (K_T5_T2_mono_mono hqr_c))
              (Nat.le_trans (K_T5_T2_mono_scaling hq2 (Nat.le_refl 623217985)) (Nat.mul_le_mul_left q hmin_r)))
        · rw [Nat.min_eq_left (by omega : K_T5_T1 r' ≤ K_T5_T2_mono 623217985)] at hmin_r
          by_cases hdiv : r' / 150 ≤ K_T5_T1_raw r'
          · have hmin : min (K_T5_T1_raw r') (r' / 150) = r' / 150 := Nat.min_eq_right hdiv
            have h1 : r' / 150 ≤ K_T5_T1 r' := by
              unfold K_T5_T1; exact Nat.le_trans (Nat.le_of_eq hmin.symm) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
            exact Nat.le_trans (Nat.succ_le_succ (Nat.min_le_right _ _)) (Nat.le_trans (div150_scale_s24 q r' hq) (Nat.mul_le_mul_left q (by omega)))
          · have h1 : K_T5_T1_raw r' ≤ K_T5_T1 r' := by
              unfold K_T5_T1
              exact Nat.le_trans (Nat.le_min.mpr ⟨Nat.le_refl _, by omega⟩) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
            exact Nat.le_trans (Nat.succ_le_succ (Nat.min_le_left _ _))
              (Nat.le_trans (Nat.succ_le_succ (K_T5_T2_mono_le_T1_raw hqr_ge))
                (Nat.le_trans (K_T5_T1_raw_scale_ge_42592 hq2 hr42_ge) (Nat.mul_le_mul_left q (by omega))))
    · have hr'_ge : 623217985 ≤ r' := by omega
      have hmin_r : min (K_T5_T2_mono r') (r' / 150) + 1 ≤ kappa_T5 r' := by
        unfold kappa_T5 K_T5; simp only [show ¬ (r' < 623217985) by omega, ↓reduceIte]
        exact Nat.succ_le_succ (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      by_cases hdiv : r' / 150 ≤ K_T5_T2_mono r'
      · rw [Nat.min_eq_right hdiv] at hmin_r
        exact Nat.le_trans (Nat.succ_le_succ (Nat.min_le_right _ _)) (Nat.le_trans (div150_scale_s24 q r' hq) (Nat.mul_le_mul_left q hmin_r))
      · rw [Nat.min_eq_left (by omega : K_T5_T2_mono r' ≤ r' / 150)] at hmin_r
        exact Nat.le_trans (Nat.succ_le_succ (Nat.min_le_left _ _)) (Nat.le_trans (K_T5_T2_mono_scaling hq2 hr'_ge) (Nat.mul_le_mul_left q hmin_r))
  have hhm : K_T5 (q * r') ≤ q * kappa_T5 r' - 1 := by
    unfold K_T5; rw [if_neg (by omega)]; exact Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega, by omega⟩⟩
  exact (Nat.le_sub_iff_add_le (by omega : 1 ≤ q * kappa_T5 r')).mp hhm

/-- `(d)` Global nonprimitive scaling for `kappa_T5`: `kappa_T5 (q * r') ≤ q * kappa_T5 r'`. -/
theorem kappa_T5_nonprimitive_scaling (q r' : Nat) (hq : 1 ≤ q) (hr' : 1 ≤ r') :
    kappa_T5 (q * r') ≤ q * kappa_T5 r' := by
  by_cases hq1 : q = 1
  · subst hq1; simp
  · have hq2 : 2 ≤ q := by omega
    have hcm_qr : K_closed_mono (q * r') + 1 ≤ q * kappa_T5 r' :=
      Nat.le_trans (Nat.succ_le_succ (K_closed_mono_le_K_trackX (q * r')))
        (Nat.le_trans (kappa_nonprimitive_scaling q r' hq2 hr') (Nat.mul_le_mul_left q (kappa_T4_le_kappa_T5 r')))
    have h11_qr : 11 ≤ q * kappa_T5 r' := Nat.le_trans (by omega : 11 ≤ q * 11) (Nat.mul_le_mul_left q (kappa_T5_ge_11 r'))
    by_cases hqr_lt : q * r' < 623217985
    · exact kappa_T5_np_small_s24 q r' hq hq2 hr' hqr_lt hcm_qr h11_qr
    · exact kappa_T5_np_large_s24 q r' hq hq2 hr' (by omega) hcm_qr h11_qr

/-! ## Section 3: Core `Theorem S4 + Theorem CDE` Engine (`(d)`) -/

private def boolInt_s24 (b : Bool) : Int := if b then 1 else 0

private def sumAbsNat_s24 (n : Nat) (f : Nat → Int) : Nat :=
  match n with | 0 => 0 | k + 1 => sumAbsNat_s24 k f + Int.natAbs (f k)

private theorem sumAbsNat_zero_s24 (n : Nat) : sumAbsNat_s24 n (fun _ => 0) = 0 := by
  induction n with | zero => rfl | succ n ih => simp [sumAbsNat_s24, ih]

private theorem sumAbsNat_add_le_s24 (n : Nat) (f g : Nat → Int) :
    sumAbsNat_s24 n (fun t => f t + g t) ≤ sumAbsNat_s24 n f + sumAbsNat_s24 n g := by
  induction n with | zero => simp [sumAbsNat_s24] | succ n ih =>
    simp only [sumAbsNat_s24]; have : Int.natAbs (f n + g n) ≤ Int.natAbs (f n) + Int.natAbs (g n) := by omega
    omega

private theorem sumAbsNat_neg_s24 (n : Nat) (f : Nat → Int) :
    sumAbsNat_s24 n (fun t => - f t) = sumAbsNat_s24 n f := by
  induction n with | zero => simp [sumAbsNat_s24] | succ n ih => simp only [sumAbsNat_s24, ih, Int.natAbs_neg]

private theorem cyclicAdjSwap_flow_step_s24 (u v : List Bool) (h : CyclicAdjSwap u v)
    (hu : 1 ≤ u.length) :
    ∃ phi : Nat → Int,
      (∀ e, phi (e + u.length) = phi e) ∧
      (∀ e, phi ((e + 1) % u.length) - phi (e % u.length) =
        boolInt_s24 (u[(e + 1) % u.length]!) - boolInt_s24 (v[(e + 1) % u.length]!)) ∧
      sumAbsNat_s24 u.length phi ≤ 1 := by
  have hunit : ∀ (N j0 : Nat) (c : Int), j0 < N → Int.natAbs c ≤ 1 →
      ∃ phi : Nat → Int, (∀ e, phi (e + N) = phi e) ∧
        (∀ e, phi (e % N) = (if e % N = j0 then c else 0)) ∧ sumAbsNat_s24 N phi ≤ 1 := by
    intro N j0 c hj0 hc
    refine ⟨fun e => if e % N = j0 then c else 0, fun e => by simp [Nat.add_mod_right],
      fun e => by dsimp only; rw [Nat.mod_mod], ?_⟩
    have hrec : ∀ m, m ≤ N →
        sumAbsNat_s24 m (fun e => if e % N = j0 then c else 0) = if j0 < m then Int.natAbs c else 0 := by
      intro m hm; induction m with | zero => simp [sumAbsNat_s24] | succ m ihm =>
        simp only [sumAbsNat_s24, ihm (by omega), Nat.mod_eq_of_lt (by omega : m < N)]
        by_cases heq : m = j0
        · subst heq; simp [Nat.lt_succ_self, Nat.lt_irrefl]
        · by_cases hlt : j0 < m <;> simp [heq, hlt, show j0 < m + 1 ↔ j0 < m by omega]
    rw [hrec N (Nat.le_refl N), if_pos hj0]; exact hc
  have hget_int : ∀ (x y : Bool) (d1 d2 : List Bool) (t : Nat), t < (d1 ++ [x, y] ++ d2).length →
      (t < d1.length → (d1 ++ [x, y] ++ d2)[t]! = d1[t]!) ∧
      (t = d1.length → (d1 ++ [x, y] ++ d2)[t]! = x) ∧
      (t = d1.length + 1 → (d1 ++ [x, y] ++ d2)[t]! = y) ∧
      (d1.length + 2 ≤ t → (d1 ++ [x, y] ++ d2)[t]! = d2[t - (d1.length + 2)]!) := by
    intro x y d1 d2 t ht
    simp only [List.append_assoc] at ht ⊢
    refine ⟨fun hlt => ?_, fun h0 => ?_, fun h1 => ?_, fun hge => ?_⟩
    · rw [getElem!_pos (d1 ++ ([x, y] ++ d2)) t ht, List.getElem_append_left hlt, getElem!_pos d1 t hlt]
    · subst h0; rw [getElem!_pos (d1 ++ ([x, y] ++ d2)) d1.length ht]; simp [List.getElem_append_right]
    · subst h1; rw [getElem!_pos (d1 ++ ([x, y] ++ d2)) (d1.length + 1) ht]; simp [List.getElem_append_right, Nat.add_sub_cancel_left]
    · have htd2 : t - (d1.length + 2) < d2.length := by simp only [List.length_append, List.length_cons, List.length_nil] at ht; omega
      rw [getElem!_pos (d1 ++ ([x, y] ++ d2)) t ht, List.getElem_append_right (by omega),
          List.getElem_append_right (by simp; omega), getElem!_pos d2 _ htd2]; congr 1
  have hget_wrap : ∀ (x y : Bool) (w : List Bool) (t : Nat), t < ([x] ++ w ++ [y]).length →
      (t = 0 → ([x] ++ w ++ [y])[t]! = x) ∧ (t = w.length + 1 → ([x] ++ w ++ [y])[t]! = y) ∧
      (t ≠ 0 → t ≠ w.length + 1 → ([x] ++ w ++ [y])[t]! = w[t - 1]!) := by
    intro x y w t ht; refine ⟨fun h0 => ?_, fun hp => ?_, fun hnz hnp => ?_⟩
    · subst h0; simp
    · subst hp; rw [getElem!_pos ([x] ++ w ++ [y]) (w.length + 1) ht, List.getElem_append_right (by simp)]; simp
    · have htw : t - 1 < w.length := by simp only [List.length_append, List.length_cons, List.length_nil] at ht; omega
      rw [getElem!_pos ([x] ++ w ++ [y]) t ht]; conv => lhs; arg 1; rw [List.append_assoc]
      rw [List.getElem_append_right (by simp; omega), List.getElem_append_left (by simp; omega), getElem!_pos w _ htw]
      congr 1
  have h_interior_10 : ∀ d1 d2 : List Bool, ∃ phi : Nat → Int,
      (∀ e, phi (e + (d1 ++ [true, false] ++ d2).length) = phi e) ∧
      (∀ e, phi ((e + 1) % (d1 ++ [true, false] ++ d2).length) - phi (e % (d1 ++ [true, false] ++ d2).length) =
        boolInt_s24 ((d1 ++ [true, false] ++ d2)[(e + 1) % (d1 ++ [true, false] ++ d2).length]!) -
        boolInt_s24 ((d1 ++ [false, true] ++ d2)[(e + 1) % (d1 ++ [true, false] ++ d2).length]!)) ∧
      sumAbsNat_s24 (d1 ++ [true, false] ++ d2).length phi ≤ 1 := by
    intro d1 d2; let N := (d1 ++ [true, false] ++ d2).length
    have hN_eq : N = d1.length + 2 + d2.length := by dsimp [N]; simp [List.length_append]; omega
    have hN_eq2 : (d1 ++ [false, true] ++ d2).length = N := by dsimp [N]; simp [List.length_append]
    obtain ⟨phi, hper, hval, hsum⟩ := hunit N d1.length 1 (by omega) (by decide)
    refine ⟨phi, hper, fun e => ?_, hsum⟩; rw [hval, hval]
    have hmod_iff : ∀ t, t % N = d1.length → (t + 1) % N = d1.length + 1 := by
      intro t ht; rw [Nat.add_mod, ht, Nat.mod_eq_of_lt (by omega : 1 < N), Nat.mod_eq_of_lt (by omega : d1.length + 1 < N)]
    by_cases h1 : (e + 1) % N = d1.length
    · have h0 : e % N ≠ d1.length := fun h => by have := hmod_iff e h; omega
      simp only [h1, h0, ↓reduceIte, Int.sub_zero]
      rw [(hget_int true false d1 d2 d1.length (by omega)).2.1 rfl, (hget_int false true d1 d2 d1.length (by omega)).2.1 rfl]; decide
    · by_cases h0 : e % N = d1.length
      · have h1_eq := hmod_iff e h0; simp only [h1, h0, ↓reduceIte, Int.zero_sub]
        rw [h1_eq, (hget_int true false d1 d2 (d1.length + 1) (by omega)).2.2.1 rfl, (hget_int false true d1 d2 (d1.length + 1) (by omega)).2.2.1 rfl]; decide
      · have h1_ne : (e + 1) % N ≠ d1.length + 1 := by
          intro heq; apply h0; have hadd := Nat.add_mod e 1 N
          rw [heq, Nat.mod_eq_of_lt (by omega : 1 < N)] at hadd
          have he_lt := Nat.mod_lt e (by omega : 0 < N)
          by_cases hltN : e % N + 1 < N
          · rw [Nat.mod_eq_of_lt hltN] at hadd; omega
          · rw [show e % N + 1 = N by omega, Nat.mod_self] at hadd; omega
        simp only [h1, h0, ↓reduceIte, Int.sub_self]; let idx := (e + 1) % N; have hidx_lt : idx < N := Nat.mod_lt _ (by omega)
        have ga := hget_int true false d1 d2 idx (by omega); have gb := hget_int false true d1 d2 idx (by omega)
        by_cases hlt : idx < d1.length
        · rw [ga.1 hlt, gb.1 hlt]; omega
        · rw [ga.2.2.2 (by omega), gb.2.2.2 (by omega)]; omega
  have h_wrap_10 : ∀ w : List Bool, ∃ phi : Nat → Int,
      (∀ e, phi (e + ([true] ++ w ++ [false]).length) = phi e) ∧
      (∀ e, phi ((e + 1) % ([true] ++ w ++ [false]).length) - phi (e % ([true] ++ w ++ [false]).length) =
        boolInt_s24 (([true] ++ w ++ [false])[(e + 1) % ([true] ++ w ++ [false]).length]!) -
        boolInt_s24 (([false] ++ w ++ [true])[(e + 1) % ([true] ++ w ++ [false]).length]!)) ∧
      sumAbsNat_s24 ([true] ++ w ++ [false]).length phi ≤ 1 := by
    intro w; let N := ([true] ++ w ++ [false]).length
    have hN_eq : N = w.length + 2 := by dsimp [N]; simp [List.length_append]
    have hN_eq2 : ([false] ++ w ++ [true]).length = N := by dsimp [N]; simp [List.length_append]
    obtain ⟨phi, hper, hval, hsum⟩ := hunit N (w.length + 1) (-1) (by omega) (by decide)
    refine ⟨phi, hper, fun e => ?_, hsum⟩; rw [hval, hval]
    have hmod0 : ∀ t, t % N = w.length + 1 → (t + 1) % N = 0 := by
      intro t ht; rw [Nat.add_mod, ht, Nat.mod_eq_of_lt (by omega : 1 < N), hN_eq]; simp
    by_cases h1 : (e + 1) % N = w.length + 1
    · have h0 : e % N ≠ w.length + 1 := fun h => by have := hmod0 e h; omega
      simp only [h1, h0, ↓reduceIte, Int.sub_zero]
      rw [(hget_wrap true false w (w.length + 1) (by omega)).2.1 rfl, (hget_wrap false true w (w.length + 1) (by omega)).2.1 rfl]; decide
    · by_cases h0 : e % N = w.length + 1
      · have hz := hmod0 e h0; simp only [h1, h0, ↓reduceIte, hz, show (0 : Nat) ≠ w.length + 1 by omega]
        rw [(hget_wrap true false w 0 (by omega)).1 rfl, (hget_wrap false true w 0 (by omega)).1 rfl]; decide
      · have hnz : (e + 1) % N ≠ 0 := by
          intro hz; apply h0; have hadd := Nat.add_mod e 1 N; rw [hz, Nat.mod_eq_of_lt (by omega : 1 < N)] at hadd
          have he_lt := Nat.mod_lt e (by omega : 0 < N)
          by_cases hltN : e % N + 1 < N
          · rw [Nat.mod_eq_of_lt hltN] at hadd; omega
          · omega
        simp only [h1, h0, ↓reduceIte, Int.sub_self]; let idx := (e + 1) % N; have hidx_lt : idx < N := Nat.mod_lt _ (by omega)
        rw [(hget_wrap true false w idx (by omega)).2.2 hnz h1, (hget_wrap false true w idx (by omega)).2.2 hnz h1]; omega
  have hlen_eq := h.length_eq
  cases h with
  | interior_10 d1 d2 => exact h_interior_10 d1 d2
  | interior_01 d1 d2 =>
    obtain ⟨phi, hper, hcons, hsum⟩ := h_interior_10 d1 d2
    exact ⟨fun e => -phi e, fun e => by dsimp only; rw [hlen_eq, hper],
      fun e => by dsimp only; have h1 := hcons e; rw [← hlen_eq] at h1; omega, by rw [hlen_eq, sumAbsNat_neg_s24]; exact hsum⟩
  | wrap_10 w => exact h_wrap_10 w
  | wrap_01 w =>
    obtain ⟨phi, hper, hcons, hsum⟩ := h_wrap_10 w
    exact ⟨fun e => -phi e, fun e => by dsimp only; rw [hlen_eq, hper],
      fun e => by dsimp only; have h1 := hcons e; rw [← hlen_eq] at h1; omega, by rw [hlen_eq, sumAbsNat_neg_s24]; exact hsum⟩

private theorem cyclicSwapSteps_exists_flow_s24 (k : Nat) (u v : List Bool)
    (hu : 1 ≤ u.length) (h : CyclicSwapSteps k u v) :
    ∃ phi : Nat → Int, (∀ e, phi (e + u.length) = phi e) ∧
      (∀ e, phi ((e + 1) % u.length) - phi (e % u.length) =
        boolInt_s24 (u[(e + 1) % u.length]!) - boolInt_s24 (v[(e + 1) % u.length]!)) ∧
      sumAbsNat_s24 u.length phi ≤ k := by
  induction h with
  | refl u => exact ⟨fun _ => 0, fun _ => rfl, fun _ => by simp, by rw [sumAbsNat_zero_s24]; exact Nat.zero_le _⟩
  | @step k a b c hab hbc ih =>
    have hb : 1 ≤ b.length := by rw [← hab.length_eq]; exact hu
    obtain ⟨phi1, hper1, hcons1, hsum1⟩ := cyclicAdjSwap_flow_step_s24 a b hab hu
    obtain ⟨phi2, hper2, hcons2, hsum2⟩ := ih hb
    rw [← hab.length_eq] at hper2 hcons2 hsum2
    refine ⟨fun e => phi1 e + phi2 e, fun e => by dsimp only; rw [hper1, hper2], fun e => ?_, ?_⟩
    · dsimp only; have h1 := hcons1 e; have h2 := hcons2 e; omega
    · exact Nat.le_trans (sumAbsNat_add_le_s24 a.length phi1 phi2) (by omega)

private def countPredNat_s24 (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countPredNat_s24 P n + (if P n then 1 else 0)

private theorem countPredNat_split_s24 (P : Nat → Bool) (n : Nat) :
    countPredNat_s24 P n + countPredNat_s24 (fun t => !P t) n = n := by
  induction n with | zero => rfl | succ n ih =>
    simp only [countPredNat_s24]; by_cases hp : P n = true <;> simp [hp] <;> omega

private theorem countPredNat_mono_s24 (P Q : Nat → Bool) (hPQ : ∀ t, P t = true → Q t = true) :
    ∀ n : Nat, countPredNat_s24 P n ≤ countPredNat_s24 Q n := by
  intro n; induction n with | zero => exact Nat.le_refl 0 | succ n ih =>
    simp only [countPredNat_s24]; by_cases hp : P n = true
    · simp only [hp, hPQ n hp, ↓reduceIte]; omega
    · have hp_f : P n = false := by cases h : P n <;> simp_all
      simp only [hp_f, Bool.false_eq_true, ↓reduceIte]; by_cases hq : Q n = true <;> simp [hq] <;> omega

private theorem countPredNat_eq_zero_s24 (P : Nat → Bool) (n : Nat) (h : ∀ t < n, P t = false) :
    countPredNat_s24 P n = 0 := by
  induction n with | zero => rfl | succ n ih =>
    simp only [countPredNat_s24, ih (fun t ht => h t (Nat.lt_succ_of_lt ht)), h n (Nat.lt_succ_self n), Bool.false_eq_true, ↓reduceIte]

private theorem exists_min_pred_le_s24 (f : Nat → Int) (P : Nat → Bool) :
    ∀ n : Nat, (∃ t < n, P t = true) → ∃ j0 < n, P j0 = true ∧ ∀ t < n, P t = true → f j0 ≤ f t := by
  intro n hex; induction n with | zero => obtain ⟨t, ht, _⟩ := hex; omega | succ n ih =>
    by_cases hex_prev : ∃ t < n, P t = true
    · obtain ⟨j0, hj0_lt, hj0_p, hj0_min⟩ := ih hex_prev; by_cases hpn : P n = true
      · by_cases hle : f n ≤ f j0
        · exact ⟨n, Nat.lt_succ_self n, hpn, fun t ht hpt => if htn : t = n then by subst htn; exact Int.le_refl _ else Int.le_trans hle (hj0_min t (by omega) hpt)⟩
        · exact ⟨j0, Nat.lt_succ_of_lt hj0_lt, hj0_p, fun t ht hpt => if htn : t = n then by subst htn; omega else hj0_min t (by omega) hpt⟩
      · exact ⟨j0, Nat.lt_succ_of_lt hj0_lt, hj0_p, fun t ht hpt => if htn : t = n then by subst htn; simp [hpn] at hpt else hj0_min t (by omega) hpt⟩
    · obtain ⟨t, ht, hpt⟩ := hex; have htn : t = n := Classical.byContradiction fun hne => hex_prev ⟨t, by omega, hpt⟩
      subst htn; refine ⟨t, Nat.lt_succ_self t, hpt, fun s hs hps => if hst : s = t then by subst hst; exact Int.le_refl _ else False.elim (hex_prev ⟨s, by omega, hps⟩)⟩

private theorem exists_median_shift_le_s24 (p : Nat) (hp : 1 ≤ p) (phi : Nat → Int) :
    ∃ j0 : Nat, j0 < p ∧ sumAbsNat_s24 p (fun t => phi t - phi j0) ≤ sumAbsNat_s24 p phi := by
  let cNeg := countPredNat_s24 (fun t => decide (phi t < 0)) p; let cNonneg := countPredNat_s24 (fun t => decide (0 ≤ phi t)) p
  let cPos := countPredNat_s24 (fun t => decide (0 < phi t)) p; let cNonpos := countPredNat_s24 (fun t => decide (phi t ≤ 0)) p
  have hsp1 : cNeg + cNonneg = p := by
    have h := countPredNat_split_s24 (fun t => decide (phi t < 0)) p
    have hinv : (fun t => !decide (phi t < 0)) = (fun t => decide (0 ≤ phi t)) := by funext t; by_cases ht : phi t < 0 <;> simp [ht] <;> omega
    rwa [hinv] at h
  have hsp2 : cPos + cNonpos = p := by
    have h := countPredNat_split_s24 (fun t => decide (0 < phi t)) p
    have hinv : (fun t => !decide (0 < phi t)) = (fun t => decide (phi t ≤ 0)) := by funext t; by_cases ht : 0 < phi t <;> simp [ht] <;> omega
    rwa [hinv] at h
  by_cases hneg_le : cNeg ≤ cNonneg
  · have hex : ∃ t < p, decide (0 ≤ phi t) = true := Classical.byContradiction fun hnone => by
      have h0 := countPredNat_eq_zero_s24 (fun t => decide (0 ≤ phi t)) p (fun t ht => Bool.eq_false_iff.mpr fun h => hnone ⟨t, ht, h⟩)
      change cNonneg = 0 at h0; omega
    obtain ⟨j0, hj0_lt, hj0_nn, hj0_min⟩ := exists_min_pred_le_s24 phi (fun t => decide (0 ≤ phi t)) p hex
    have hj0_nn' : 0 ≤ phi j0 := by simpa using hj0_nn
    let M := phi j0
    have hstep : ∀ n : Nat, n ≤ p →
        sumAbsNat_s24 n (fun t => phi t - M) + Int.natAbs M * countPredNat_s24 (fun t => decide (0 ≤ phi t)) n ≤
        sumAbsNat_s24 n phi + Int.natAbs M * countPredNat_s24 (fun t => decide (phi t < 0)) n := by
      intro n hn; induction n with | zero => simp [sumAbsNat_s24, countPredNat_s24] | succ m ihm =>
        have ih' := ihm (by omega); simp only [sumAbsNat_s24, countPredNat_s24]; by_cases hm_nn : 0 ≤ phi m
        · have hM_le := hj0_min m (by omega) (by simpa using hm_nn)
          simp only [decide_eq_true hm_nn, decide_eq_false (by omega : ¬ (phi m < 0)), ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
          have habs : Int.natAbs (phi m - M) + Int.natAbs M = Int.natAbs (phi m) := by omega
          rw [Nat.mul_add, Nat.mul_one]; omega
        · simp only [decide_eq_false hm_nn, decide_eq_true (by omega : phi m < 0), ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
          have habs : Int.natAbs (phi m - M) = Int.natAbs (phi m) + Int.natAbs M := by omega
          rw [Nat.mul_add, Nat.mul_one]; omega
    have hfin := hstep p (Nat.le_refl p); have hmul := Nat.mul_le_mul_left (Int.natAbs M) hneg_le
    refine ⟨j0, hj0_lt, ?_⟩; change sumAbsNat_s24 p (fun t => phi t - M) ≤ sumAbsNat_s24 p phi
    change sumAbsNat_s24 p (fun t => phi t - M) + Int.natAbs M * cNonneg ≤ sumAbsNat_s24 p phi + Int.natAbs M * cNeg at hfin; omega
  · have hpos_le : cPos ≤ cNonpos := by
      have := countPredNat_mono_s24 (fun t => decide (0 < phi t)) (fun t => decide (0 ≤ phi t)) (fun t ht => by simp at ht ⊢; omega) p
      have := countPredNat_mono_s24 (fun t => decide (phi t < 0)) (fun t => decide (phi t ≤ 0)) (fun t ht => by simp at ht ⊢; omega) p; omega
    have hex : ∃ t < p, decide (phi t ≤ 0) = true := Classical.byContradiction fun hnone => by
      have h0 := countPredNat_eq_zero_s24 (fun t => decide (phi t ≤ 0)) p (fun t ht => Bool.eq_false_iff.mpr fun h => hnone ⟨t, ht, h⟩)
      change cNonpos = 0 at h0; omega
    obtain ⟨j0, hj0_lt, hj0_np, hj0_max⟩ := exists_min_pred_le_s24 (fun t => -phi t) (fun t => decide (phi t ≤ 0)) p hex
    have hj0_np' : phi j0 ≤ 0 := by simpa using hj0_np
    let M := phi j0
    have hstep : ∀ n : Nat, n ≤ p →
        sumAbsNat_s24 n (fun t => phi t - M) + Int.natAbs M * countPredNat_s24 (fun t => decide (phi t ≤ 0)) n ≤
        sumAbsNat_s24 n phi + Int.natAbs M * countPredNat_s24 (fun t => decide (0 < phi t)) n := by
      intro n hn; induction n with | zero => simp [sumAbsNat_s24, countPredNat_s24] | succ m ihm =>
        have ih' := ihm (by omega); simp only [sumAbsNat_s24, countPredNat_s24]; by_cases hm_np : phi m ≤ 0
        · have hle_M := hj0_max m (by omega) (by simpa using hm_np)
          simp only [decide_eq_true hm_np, decide_eq_false (by omega : ¬ (0 < phi m)), ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
          have habs : Int.natAbs (phi m - M) + Int.natAbs M = Int.natAbs (phi m) := by omega
          rw [Nat.mul_add, Nat.mul_one]; omega
        · simp only [decide_eq_false hm_np, decide_eq_true (by omega : 0 < phi m), ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
          have habs : Int.natAbs (phi m - M) = Int.natAbs (phi m) + Int.natAbs M := by omega
          rw [Nat.mul_add, Nat.mul_one]; omega
    have hfin := hstep p (Nat.le_refl p); have hmul := Nat.mul_le_mul_left (Int.natAbs M) hpos_le
    refine ⟨j0, hj0_lt, ?_⟩; change sumAbsNat_s24 p (fun t => phi t - M) ≤ sumAbsNat_s24 p phi
    change sumAbsNat_s24 p (fun t => phi t - M) + Int.natAbs M * cNonpos ≤ sumAbsNat_s24 p phi + Int.natAbs M * cPos at hfin; omega

private theorem sumAbsNat_rot_eq_s24 (p off : Nat) (f : Nat → Int) (hper : ∀ e, f (e + p) = f e) (hp : 1 ≤ p) :
    sumAbsNat_s24 p (fun t => f (off + t)) = sumAbsNat_s24 p f := by
  have hper_mod : ∀ e, f (e % p) = f e := by
    intro e; have heq : (e / p) * p + e % p = e := by have := Nat.div_add_mod e p; rw [Nat.mul_comm] at this; exact this
    have hmul : ∀ q x, f (q * p + x) = f x := by
      intro q; induction q with | zero => intro x; simp | succ q ih =>
        intro x; rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm p x, ← Nat.add_assoc, hper, ih]
    conv => rhs; rw [← heq, hmul]
  let o := off % p; have ho : o < p := Nat.mod_lt off hp
  have hsplit2 : ∀ (g : Nat → Int) a b, sumAbsNat_s24 (a + b) g = sumAbsNat_s24 a g + sumAbsNat_s24 b (fun t => g (a + t)) := by
    intro g a b; induction b with | zero => simp [sumAbsNat_s24] | succ b ih =>
      change sumAbsNat_s24 (a + b) g + Int.natAbs (g (a + b)) = sumAbsNat_s24 a g + (sumAbsNat_s24 b (fun t => g (a + t)) + Int.natAbs (g (a + b)))
      rw [ih, Nat.add_assoc]
  have hp_eq1 : sumAbsNat_s24 p f = sumAbsNat_s24 o f + sumAbsNat_s24 (p - o) (fun t => f (o + t)) := by
    conv => lhs; rw [show p = o + (p - o) by omega, hsplit2 f o (p - o)]
  have hcongr : ∀ m (g1 g2 : Nat → Int), (∀ t < m, g1 t = g2 t) → sumAbsNat_s24 m g1 = sumAbsNat_s24 m g2 := by
    intro m g1 g2 hg; induction m with | zero => rfl | succ m ih =>
      simp only [sumAbsNat_s24, ih (fun t ht => hg t (Nat.lt_succ_of_lt ht)), hg m (Nat.lt_succ_self m)]
  have hshift : sumAbsNat_s24 o f = sumAbsNat_s24 o (fun t => f (p + t)) :=
    hcongr o f (fun t => f (p + t)) fun t _ => by dsimp only; rw [Nat.add_comm p t, hper t]
  have hrhs : sumAbsNat_s24 p (fun t => f (off + t)) =
      sumAbsNat_s24 (p - o) (fun t => f (o + t)) + sumAbsNat_s24 o (fun t => f (p + t)) := by
    have h1 : sumAbsNat_s24 p (fun t => f (off + t)) = sumAbsNat_s24 p (fun t => f (o + t)) := by
      apply hcongr p; intro t _; rw [← hper_mod (off + t), ← hper_mod (o + t), Nat.add_mod off t p, Nat.add_mod o t p, show o % p = off % p from Nat.mod_mod off p]
    rw [h1]; conv => lhs; rw [show p = (p - o) + o by omega, hsplit2 (fun t => f (o + t)) (p - o) o]
    congr 1; exact hcongr o _ _ fun t _ => by congr 1; omega
  rw [hrhs, ← hshift, hp_eq1, Nat.add_comm]

private def sumMNat_s24 (n : Nat) (f : Nat → Nat) : Nat :=
  match n with | 0 => 0 | k + 1 => sumMNat_s24 k f + f k

private theorem sumMNat_comm_s24 (a b : Nat) (f : Nat → Nat → Nat) :
    sumMNat_s24 a (fun t => sumMNat_s24 b (fun m => f m t)) =
    sumMNat_s24 b (fun m => sumMNat_s24 a (fun t => f m t)) := by
  induction a with
  | zero => simp only [sumMNat_s24]; induction b with | zero => rfl | succ b ihb => simp only [sumMNat_s24, ← ihb, Nat.add_zero]
  | succ a iha =>
    simp only [sumMNat_s24, iha]
    have hadd : ∀ k (g1 g2 : Nat → Nat), sumMNat_s24 k g1 + sumMNat_s24 k g2 = sumMNat_s24 k (fun m => g1 m + g2 m) := by
      intro k g1 g2; induction k with | zero => rfl | succ k ihk => simp only [sumMNat_s24, ← ihk]; omega
    exact hadd b _ _

private theorem ones_take_succ_s24 (w : List Bool) (n : Nat) (hn : n < w.length) :
    ones (w.take (n + 1)) = ones (w.take n) + (if w[n] then 1 else 0) := by
  induction w generalizing n with | nil => simp at hn | cons b rest ih =>
    cases n with | zero => cases b <;> simp [ones] | succ n' =>
      simp only [List.take_succ_cons, List.getElem_cons_succ]
      cases b <;> simp only [ones] <;> rw [ih n' (by simp at hn; omega)] <;> omega

private theorem ones_take_le_s24 (w : List Bool) (k : Nat) : ones (w.take k) ≤ ones w := by
  induction w generalizing k with | nil => simp [ones] | cons b rest ih =>
    cases k with | zero => simp [ones] | succ k' =>
      simp only [List.take_succ_cons, ones]; have := ih k'; cases b <;> simp [ones] <;> omega

private theorem oneIndices_take_lt_iff_s24 (w : List Bool) (m t : Nat) (hm : m < (oneIndices w).length) :
    m < ones (w.take (t + 1)) ↔ (oneIndices w)[m]! ≤ t := by
  obtain ⟨hlen, _hget, htake0, htake1⟩ := oneIndices_take_spec w m hm
  have hmono' : ∀ a b, a ≤ b → ones (w.take a) ≤ ones (w.take b) := by
    intro a b hab; induction b with
    | zero => rw [show a = 0 by omega]; exact Nat.le_refl _
    | succ b ihb =>
      by_cases ha : a = b + 1
      · subst ha; exact Nat.le_refl _
      · by_cases hbw : b < w.length
        · rw [ones_take_succ_s24 w b hbw]
          have := ihb (by omega)
          cases w[b] <;> simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero] <;> omega
        · rw [List.take_of_length_le (by omega : w.length ≤ b + 1)]; exact ones_take_le_s24 w a
  rw [getElem!_pos (oneIndices w) m hm]
  constructor
  · intro hmlt; apply Classical.byContradiction; intro hgt
    have hpref : w.take (t + 1) = (w.take (oneIndices w)[m]).take (t + 1) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    have hle1 := ones_take_le_s24 (w.take (oneIndices w)[m]) (t + 1)
    rw [← hpref, htake0] at hle1; omega
  · intro hle; have := hmono' ((oneIndices w)[m] + 1) (t + 1) (by omega); omega

private theorem sum_take_diff_eq_l1Dist_s24 (u v : List Bool)
    (hl : u.length = v.length) (ho : ones u = ones v) :
    sumAbsNat_s24 u.length (fun t => (ones (u.take (t + 1)) : Int) - (ones (v.take (t + 1)) : Int)) =
      l1DistNat (oneIndices u) (oneIndices v) := by
  let p := u.length; let r := ones u
  have hiu_len : (oneIndices u).length = r := oneIndices_length u
  have hiv_len : (oneIndices v).length = r := by rw [oneIndices_length, ← ho]
  let ind : Nat → Nat → Nat := fun m t => if ((oneIndices u)[m]! ≤ t ↔ ¬ ((oneIndices v)[m]! ≤ t)) then 1 else 0
  have hcount_lt : ∀ n z, z ≤ n → sumMNat_s24 n (fun m => if m < z then 1 else 0) = z := by
    intro n; induction n with | zero => intro z hz; simp [sumMNat_s24]; omega | succ n ih =>
      intro z hz; simp only [sumMNat_s24]; by_cases hzn : z ≤ n
      · rw [if_neg (by omega), ih z hzn, Nat.add_zero]
      · have hze : z = n + 1 := by omega
        subst hze
        have hc : ∀ k, k ≤ n → sumMNat_s24 k (fun m => if m < n + 1 then 1 else 0) = sumMNat_s24 k (fun m => if m < n then 1 else 0) := by
          intro k hk; induction k with | zero => rfl | succ k ihk => simp only [sumMNat_s24, ihk (by omega), show k < n by omega, show k < n + 1 by omega]
        rw [if_pos (Nat.lt_succ_self n), hc n (Nat.le_refl n), ih n (Nat.le_refl n)]
  have hcount_le : ∀ n z, z ≤ n → sumMNat_s24 n (fun t => if z ≤ t then 1 else 0) = n - z := by
    intro n; induction n with | zero => intro z hz; simp [sumMNat_s24] | succ n ih =>
      intro z hz; simp only [sumMNat_s24]; by_cases hzn : z ≤ n
      · rw [if_pos hzn, ih z hzn]; omega
      · have hze : z = n + 1 := by omega
        subst hze
        have hz0 : ∀ k, k ≤ n → sumMNat_s24 k (fun t => if n + 1 ≤ t then 1 else 0) = 0 := by
          intro k hk; induction k with | zero => rfl | succ k ihk => simp only [sumMNat_s24, ihk (by omega), if_neg (by omega : ¬ (n + 1 ≤ k))]
        rw [if_neg (by omega), hz0 n (Nat.le_refl n)]; omega
  have hdiff_ind : ∀ (n x y : Nat), x ≤ n → y ≤ n →
      Int.natAbs ((x : Int) - (y : Int)) = sumMNat_s24 n (fun m => if (m < x ↔ ¬ m < y) then 1 else 0) := by
    intro n x y hx hy
    have hsplit : ∀ k, sumMNat_s24 k (fun m => if (m < x ↔ ¬ m < y) then 1 else 0) +
        2 * sumMNat_s24 k (fun m => if (m < x ∧ m < y) then 1 else 0) =
        sumMNat_s24 k (fun m => if m < x then 1 else 0) + sumMNat_s24 k (fun m => if m < y then 1 else 0) := by
      intro k; induction k with | zero => rfl | succ k ihk =>
        dsimp only [sumMNat_s24]; by_cases hkx : k < x <;> by_cases hky : k < y
        · rw [if_neg (by simp [hkx, hky]), if_pos ⟨hkx, hky⟩, if_pos hkx, if_pos hky]; omega
        · rw [if_pos (by simp [hkx, hky]), if_neg (by omega), if_pos hkx, if_neg hky]; omega
        · rw [if_pos (by simp [hkx, hky]), if_neg (by omega), if_neg hkx, if_pos hky]; omega
        · rw [if_neg (by simp [hkx, hky]), if_neg (by omega), if_neg hkx, if_neg hky]; omega
    have hmin_eq : sumMNat_s24 n (fun m => if (m < x ∧ m < y) then 1 else 0) = sumMNat_s24 n (fun m => if m < min x y then 1 else 0) := by
      have hc : ∀ k, sumMNat_s24 k (fun m => if (m < x ∧ m < y) then 1 else 0) = sumMNat_s24 k (fun m => if m < min x y then 1 else 0) := by
        intro k; induction k with | zero => rfl | succ k ihk => simp only [sumMNat_s24, ihk]; congr 1; simp only [Nat.lt_min]
      exact hc n
    have hsp := hsplit n; rw [hmin_eq, hcount_lt n x hx, hcount_lt n y hy, hcount_lt n (min x y) (by omega)] at hsp; omega
  have hrow_t : ∀ t < p, Int.natAbs ((ones (u.take (t + 1)) : Int) - (ones (v.take (t + 1)) : Int)) = sumMNat_s24 r (fun m => ind m t) := by
    intro t _ht; rw [hdiff_ind r _ _ (ones_take_le_s24 u (t + 1)) (by dsimp [r]; rw [ho]; exact ones_take_le_s24 v (t + 1))]
    have hc : ∀ k, k ≤ r → sumMNat_s24 k (fun m => if (m < ones (u.take (t + 1)) ↔ ¬ m < ones (v.take (t + 1))) then 1 else 0) = sumMNat_s24 k (fun m => ind m t) := by
      intro k hk; induction k with | zero => rfl | succ k ihk =>
        simp only [sumMNat_s24, ihk (by omega)]; congr 1
        dsimp [ind]; simp only [oneIndices_take_lt_iff_s24 u k t (by omega), oneIndices_take_lt_iff_s24 v k t (by omega)]
    exact hc r (Nat.le_refl r)
  have hcol_m : ∀ m < r, sumMNat_s24 p (fun t => ind m t) =
      (if (oneIndices u)[m]! ≤ (oneIndices v)[m]! then (oneIndices v)[m]! - (oneIndices u)[m]! else (oneIndices u)[m]! - (oneIndices v)[m]!) := by
    intro m hm; let a := (oneIndices u)[m]!; let b := (oneIndices v)[m]!
    have hsplit : ∀ k, sumMNat_s24 k (fun t => if (a ≤ t ↔ ¬ b ≤ t) then 1 else 0) +
        2 * sumMNat_s24 k (fun t => if (a ≤ t ∧ b ≤ t) then 1 else 0) =
        sumMNat_s24 k (fun t => if a ≤ t then 1 else 0) + sumMNat_s24 k (fun t => if b ≤ t then 1 else 0) := by
      intro k; induction k with | zero => rfl | succ k ihk =>
        dsimp only [sumMNat_s24]; by_cases hka : a ≤ k <;> by_cases hkb : b ≤ k
        · rw [if_neg (by simp [hka, hkb]), if_pos ⟨hka, hkb⟩, if_pos hka, if_pos hkb]; omega
        · rw [if_pos (by simp [hka, hkb]), if_neg (by omega), if_pos hka, if_neg hkb]; omega
        · rw [if_pos (by simp [hka, hkb]), if_neg (by omega), if_neg hka, if_pos hkb]; omega
        · rw [if_neg (by simp [hka, hkb]), if_neg (by omega), if_neg hka, if_neg hkb]; omega
    have hmax_eq : sumMNat_s24 p (fun t => if (a ≤ t ∧ b ≤ t) then 1 else 0) = sumMNat_s24 p (fun t => if max a b ≤ t then 1 else 0) := by
      have hc : ∀ k, sumMNat_s24 k (fun t => if (a ≤ t ∧ b ≤ t) then 1 else 0) = sumMNat_s24 k (fun t => if max a b ≤ t then 1 else 0) := by
        intro k; induction k with | zero => rfl | succ k ihk => simp only [sumMNat_s24, ihk]; congr 1; simp only [Nat.max_le]
      exact hc p
    have ha_le : a ≤ p := by dsimp [a]; rw [getElem!_pos (oneIndices u) m (by omega)]; exact Nat.le_of_lt (oneIndices_take_spec u m (by omega)).1
    have hb_le : b ≤ p := by dsimp [b]; rw [getElem!_pos (oneIndices v) m (by omega)]; have := (oneIndices_take_spec v m (by omega)).1; omega
    have hsp := hsplit p; rw [hmax_eq, hcount_le p a ha_le, hcount_le p b hb_le, hcount_le p (max a b) (by omega)] at hsp
    change sumMNat_s24 p (fun t => if (a ≤ t ↔ ¬ b ≤ t) then 1 else 0) = if a ≤ b then b - a else a - b
    by_cases hab : a ≤ b
    · have hmab : max a b = b := Nat.max_eq_right hab; rw [hmab] at hsp; rw [if_pos hab]; omega
    · have hmab : max a b = a := Nat.max_eq_left (by omega); rw [hmab] at hsp; rw [if_neg hab]; omega
  have hLHS : sumAbsNat_s24 p (fun t => (ones (u.take (t + 1)) : Int) - (ones (v.take (t + 1)) : Int)) =
      sumMNat_s24 p (fun t => sumMNat_s24 r (fun m => ind m t)) := by
    have hrec : ∀ k, k ≤ p → sumAbsNat_s24 k (fun t => (ones (u.take (t + 1)) : Int) - (ones (v.take (t + 1)) : Int)) =
        sumMNat_s24 k (fun t => sumMNat_s24 r (fun m => ind m t)) := by
      intro k hk; induction k with | zero => rfl | succ k ihk => simp only [sumAbsNat_s24, sumMNat_s24, ihk (by omega), hrow_t k (by omega)]
    exact hrec p (Nat.le_refl p)
  have hRHS : sumMNat_s24 r (fun m => sumMNat_s24 p (fun t => ind m t)) = l1DistNat (oneIndices u) (oneIndices v) := by
    have hl1_take : ∀ (xs ys : List Nat) (k : Nat), k < xs.length → k < ys.length →
        l1DistNat (xs.take (k + 1)) (ys.take (k + 1)) = l1DistNat (xs.take k) (ys.take k) +
          (if xs[k]! ≤ ys[k]! then ys[k]! - xs[k]! else xs[k]! - ys[k]!) := by
      intro xs; induction xs with | nil => intro ys k hk _; simp at hk | cons x xs' ihx =>
        intro ys k hkx hky; cases ys with | nil => simp at hky | cons y ys' =>
          cases k with | zero => simp [l1DistNat] | succ k' =>
            simp only [List.take_succ_cons, l1DistNat]
            have hgx : (x :: xs')[k' + 1]! = xs'[k']! := by rw [getElem!_pos (x :: xs') (k' + 1) hkx, List.getElem_cons_succ, getElem!_pos xs' k' (by simp at hkx; omega)]
            have hgy : (y :: ys')[k' + 1]! = ys'[k']! := by rw [getElem!_pos (y :: ys') (k' + 1) hky, List.getElem_cons_succ, getElem!_pos ys' k' (by simp at hky; omega)]
            rw [hgx, hgy, ihx ys' k' (by simp at hkx; omega) (by simp at hky; omega)]; omega
    have hrec : ∀ k, k ≤ r → sumMNat_s24 k (fun m => sumMNat_s24 p (fun t => ind m t)) = l1DistNat ((oneIndices u).take k) ((oneIndices v).take k) := by
      intro k hk; induction k with | zero => simp [sumMNat_s24, l1DistNat] | succ k ihk =>
        simp only [sumMNat_s24, ihk (by omega), hcol_m k (by omega)]; rw [hl1_take (oneIndices u) (oneIndices v) k (by omega) (by omega)]
    have hfin := hrec r (Nat.le_refl r); rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at hfin; exact hfin
  rw [hLHS, sumMNat_comm_s24 p r ind, hRHS]

private theorem deltaCyc_le_l1Dist_rotL_s24 (p r' : Nat) (w : List Bool) (s1 s2 : Nat)
    (hs1 : s1 < p) (hs2 : s2 < p) :
    deltaCyc p r' w ≤ l1DistNat (oneIndices (rotL s1 w)) (oneIndices (rotL s2 (dStar p r'))) := by
  dsimp only [deltaCyc]; let ds := dStar p r'
  let rotsD := (List.range p).map fun s => oneIndices (rotL s w); let rotsS := (List.range p).map fun s => oneIndices (rotL s ds)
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

/-- `(d)` Swap-neighborhood membership bounds cyclic adjacent-swap L1 distance `deltaCyc N r d ≤ k`. -/
theorem inSwapNeighborhood_imp_deltaCyc_le (k N r : Nat) (d : List Bool)
    (hN : 1 ≤ N) (_hr : 1 ≤ r) (_hrN : r < N)
    (hd_len : d.length = N) (hd_ones : ones d = r)
    (hnb : InSwapNeighborhood k N r d) :
    deltaCyc N r d ≤ k := by
  rcases hnb with ⟨s, hs, k', hk', hsteps⟩
  let u0 := rotL s (dStar N r)
  have hu0_len : u0.length = N := by rw [rotL_length, dStar_length]
  have hu0_ones : ones u0 = r := by rw [ones_rotL, dStar_ones N r hN (by omega)]
  obtain ⟨phi, hper, hcons, hsum⟩ := cyclicSwapSteps_exists_flow_s24 k' u0 d (by rw [hu0_len]; exact hN) hsteps
  rw [hu0_len] at hper hcons hsum
  have hphi_take : ∀ (n e : Nat), n ≤ N →
      phi ((e + n) % N) - phi (e % N) =
        (ones ((rotL (e + 1) u0).take n) : Int) - (ones ((rotL (e + 1) d).take n) : Int) := by
    intro n; induction n with | zero => intro e _; simp [ones] | succ n ihn =>
      intro e hn; have ihn' := ihn e (by omega); have hst := hcons (e + n)
      have he1 : (e + n + 1) % N = (e + (n + 1)) % N := by rw [Nat.add_assoc]
      have htake_u : ones ((rotL (e + 1) u0).take (n + 1)) =
          ones ((rotL (e + 1) u0).take n) + (if u0[(e + n + 1) % N]! then 1 else 0) := by
        have hl : n < (rotL (e + 1) u0).length := by rw [rotL_length, hu0_len]; omega
        rw [ones_take_succ_s24 _ n hl, rotL_getElem (e + 1) u0 n hl,
            ← getElem!_pos u0 ((e + 1 + n) % u0.length) (Nat.mod_lt _ (by omega)), hu0_len,
            show e + 1 + n = e + n + 1 by omega]
      have htake_d : ones ((rotL (e + 1) d).take (n + 1)) =
          ones ((rotL (e + 1) d).take n) + (if d[(e + n + 1) % N]! then 1 else 0) := by
        have hl : n < (rotL (e + 1) d).length := by rw [rotL_length, hd_len]; omega
        rw [ones_take_succ_s24 _ n hl, rotL_getElem (e + 1) d n hl,
            ← getElem!_pos d ((e + 1 + n) % d.length) (Nat.mod_lt _ (by omega)), hd_len,
            show e + 1 + n = e + n + 1 by omega]
      rw [he1] at hst; rw [htake_u, htake_d]
      have hcu : (↑(if u0[(e + n + 1) % N]! then (1 : Nat) else 0) : Int) = boolInt_s24 u0[(e + n + 1) % N]! := by
        cases u0[(e + n + 1) % N]! <;> rfl
      have hcd : (↑(if d[(e + n + 1) % N]! then (1 : Nat) else 0) : Int) = boolInt_s24 d[(e + n + 1) % N]! := by
        cases d[(e + n + 1) % N]! <;> rfl
      have hadd_int : ∀ a b : Nat, ((a + b : Nat) : Int) = (a : Int) + (b : Int) := fun a b => by omega
      rw [hadd_int _ _, hadd_int _ _, hcu, hcd]
      rw [show e + (n + 1) = e + n + 1 by omega] at hst ⊢; omega
  have hper_mod : ∀ x, phi (x % N) = phi x := by
    intro x; have heq : (x / N) * N + x % N = x := by have := Nat.div_add_mod x N; rw [Nat.mul_comm] at this; exact this
    have hmul : ∀ m y, phi (m * N + y) = phi y := by
      intro m; induction m with | zero => intro y; simp | succ m ihm =>
        intro y; rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N y, ← Nat.add_assoc, hper, ihm]
    conv => rhs; rw [← heq, hmul]
  obtain ⟨j0, hj0_lt, hj0_le⟩ := exists_median_shift_le_s24 N hN phi
  let psi : Nat → Int := fun t => phi t - phi j0
  have hpsi_rot : sumAbsNat_s24 N (fun t => psi (j0 + 1 + t)) ≤ sumAbsNat_s24 N phi := by
    rw [sumAbsNat_rot_eq_s24 N (j0 + 1) psi (fun e => by dsimp [psi]; rw [hper]) hN]; exact hj0_le
  let u1 := rotL (j0 + 1) u0; let d1 := rotL (j0 + 1) d
  have hpsi_take : ∀ t < N, psi (j0 + 1 + t) = (ones (u1.take (t + 1)) : Int) - (ones (d1.take (t + 1)) : Int) := by
    intro t ht; have h := hphi_take (t + 1) j0 (by omega); rw [hper_mod, hper_mod] at h
    dsimp [psi, u1, d1]; rwa [show j0 + (t + 1) = j0 + 1 + t by omega] at h
  have hsum_take : sumAbsNat_s24 N (fun t => (ones (u1.take (t + 1)) : Int) - (ones (d1.take (t + 1)) : Int)) ≤
      sumAbsNat_s24 N phi := by
    have hrec : ∀ m, m ≤ N → sumAbsNat_s24 m (fun t => (ones (u1.take (t + 1)) : Int) - (ones (d1.take (t + 1)) : Int)) =
        sumAbsNat_s24 m (fun t => psi (j0 + 1 + t)) := by
      intro m hm; induction m with | zero => rfl | succ m ihm =>
        simp only [sumAbsNat_s24, ihm (by omega), hpsi_take m (by omega)]
    rw [hrec N (Nat.le_refl N)]; exact hpsi_rot
  have hl_eq : u1.length = d1.length := by simp [u1, d1, rotL_length, hu0_len, hd_len]
  have ho_eq : ones u1 = ones d1 := by simp [u1, d1, ones_rotL, hu0_ones, hd_ones]
  have hl1_le : l1DistNat (oneIndices u1) (oneIndices d1) ≤ k := by
    have hsum_eq := sum_take_diff_eq_l1Dist_s24 u1 d1 hl_eq ho_eq
    rw [rotL_length, hu0_len] at hsum_eq; omega
  have hu1_rot : u1 = rotL ((s + (j0 + 1)) % N) (dStar N r) := by
    dsimp [u1, u0]; rw [rotL_add, ← rotL_mod (s + (j0 + 1)) (dStar N r), dStar_length]
  have hd1_rot : d1 = rotL ((j0 + 1) % N) d := by
    dsimp [d1]; rw [← rotL_mod (j0 + 1) d, hd_len]
  have hsymm : ∀ (xs ys : List Nat), l1DistNat xs ys = l1DistNat ys xs := by
    intro xs; induction xs with | nil => intro ys; cases ys <;> simp [l1DistNat] | cons x xs ih =>
      intro ys; cases ys with | nil => simp [l1DistNat] | cons y ys =>
        simp only [l1DistNat, ih ys]; by_cases hxy : x ≤ y <;> by_cases hyx : y ≤ x <;> simp [hxy, hyx] <;> omega
  have hdc := deltaCyc_le_l1Dist_rotL_s24 N r d ((j0 + 1) % N) ((s + (j0 + 1)) % N)
    (Nat.mod_lt _ hN) (Nat.mod_lt _ hN)
  rw [← hd1_rot, ← hu1_rot, hsymm (oneIndices d1) (oneIndices u1)] at hdc
  exact Nat.le_trans hdc hl1_le

/-- `(d)` Theorem S4 deficit bound on `InSwapNeighborhood`: `deficitMinus d ≤ 1 + natSqrt (2 * k)`. -/
theorem deficitMinus_inSwapNeighborhood_sqrt_le (k N r : Nat) (d : List Bool)
    (hr : 1 ≤ r) (hrN : r < N) (hnb : InSwapNeighborhood k N r d) :
    deficitMinus d ≤ 1 + natSqrt (2 * k) := by
  have hN : 1 ≤ N := by omega
  have hlen : d.length = N := hnb.length_eq
  have hones : ones d = r := hnb.ones_eq hN (by omega)
  have hdelta := inSwapNeighborhood_imp_deltaCyc_le k N r d hN hr hrN hlen hones hnb
  have hsq := deficitMinus_sq_le_two_deltaCyc d (by rw [hones]; exact hr) (by rw [hones, hlen]; exact hrN)
  rw [hlen, hones] at hsq
  have hsqrt := le_natSqrt_iff_s24.mpr (Nat.le_trans hsq (Nat.mul_le_mul_left 2 hdelta))
  omega

private theorem t5_cubic_cde_core_s24 {k p r' M A3 : Nat}
    (hr' : 1 ≤ r') (_hlt2r : p < 2 * r') (h3lt2 : 3 ^ r' < 2 ^ p)
    (hM_bound : M + 1 ≤ 3 * A3) (hA3_le : A3 < natCbrt (2 * r'))
    (hk11 : 11 ≤ k) (hk_raw : k ≤ (natCbrt (2 * r') - A3) ^ 2 / 2 - 1) :
    (2 * k + 3 ≤ p) ∧ (∀ L : Nat, L = (p - 1) / (k + 1) - 1 →
      1 ≤ L ∧ L ≤ p ∧ p ≤ (k + 1) * (L + 2) ∧ (k + 1) * (M + 1 + natSqrt (2 * k)) ≤ r') := by
  let c := natCbrt (2 * r'); let u := c - A3
  have hk_div : 2 * (k + 1) ≤ u ^ 2 := by
    have h2ge : 2 ≤ u ^ 2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp (by change 1 ≤ (natCbrt (2 * r') - A3) ^ 2 / 2; omega)
    have : k + 1 ≤ u ^ 2 / 2 := by dsimp [u, c]; omega
    have := Nat.div_mul_le_self (u ^ 2) 2; omega
  have hs_lt : natSqrt (2 * k) < u := lt_natSqrt_of_lt_sq_s24 (by omega : 2 * k < u ^ 2)
  have hc3 : c ^ 3 ≤ 2 * r' := (natCbrt_spec (2 * r')).1
  have h3r_lt_2p : 3 * r' < 2 * p := by
    have h89 : 2 ^ (3 * r') < 2 ^ (2 * p) := calc
      2 ^ (3 * r') = 8 ^ r' := by rw [Nat.pow_mul]
      _ < 9 ^ r' := pow_lt_pow_left_s24 (by decide) hr'
      _ = (3 ^ r') ^ 2 := by rw [show (9 : Nat) = 3 ^ 2 by decide, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
      _ < (2 ^ p) ^ 2 := pow_lt_pow_left_s24 h3lt2 (by decide : 1 ≤ 2)
      _ = 2 ^ (2 * p) := by rw [← Nat.pow_mul, Nat.mul_comm]
    exact Classical.byContradiction fun hge => by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 * p ≤ 3 * r'); omega
  have hp_ge : 2 * k + 3 ≤ p := by
    have hu5 : 5 ≤ u := Classical.byContradiction fun hlt => by
      have hle4 : u ^ 2 ≤ 4 ^ 2 := Nat.pow_le_pow_left (by omega : u ≤ 4) 2
      have h4sq : (4 : Nat) ^ 2 = 16 := by decide
      omega
    have hc_ge : 5 ≤ c := by dsimp [u] at hu5; omega
    have hu3 : 5 * u ^ 2 ≤ c ^ 3 := by
      have h1 := mul_sq_le_cube_s24 hc_ge; have h2 := Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left (by dsimp [u]; omega : u ≤ c) 2); omega
    have : 10 * (k + 1) ≤ 2 * r' := by omega
    omega
  refine ⟨hp_ge, fun L hL => ?_⟩; subst hL
  have hL1 : 1 ≤ (p - 1) / (k + 1) - 1 := by have := (Nat.le_div_iff_mul_le (by omega : 0 < k + 1)).mpr (by omega : 2 * (k + 1) ≤ p - 1); omega
  have hLp : (p - 1) / (k + 1) - 1 ≤ p := by have := Nat.div_le_self (p - 1) (k + 1); omega
  have hp_mul : p ≤ (k + 1) * ((p - 1) / (k + 1) - 1 + 2) := by
    have := nat_div_lt_mul_succ_s24 (p - 1) (k + 1) (Nat.succ_pos k)
    rw [show (p - 1) / (k + 1) - 1 + 2 = (p - 1) / (k + 1) + 1 by omega]; omega
  have hexp_le : (k + 1) * (M + 1 + natSqrt (2 * k)) ≤ r' := by
    have h2 : 2 * ((k + 1) * (M + 1 + natSqrt (2 * k))) ≤ u ^ 2 * (u + 3 * A3) := calc
      2 * ((k + 1) * (M + 1 + natSqrt (2 * k))) = (2 * (k + 1)) * (M + 1 + natSqrt (2 * k)) := by ac_rfl
      _ ≤ u ^ 2 * (u + 3 * A3) := Nat.mul_le_mul hk_div (by omega)
    have h3 : u ^ 2 * (u + 3 * A3) ≤ (u + A3) ^ 3 := by
      have hexp := cube_add_s24 u A3
      have hl : u ^ 2 * (u + 3 * A3) = u ^ 3 + 3 * A3 * u ^ 2 := by rw [Nat.mul_add, Nat.pow_succ u 2, Nat.mul_comm (u ^ 2) u]; ac_rfl
      rw [hexp, hl]; omega
    rw [show u + A3 = c by dsimp [u]; omega] at h3; omega
  exact ⟨hL1, hLp, hp_mul, hexp_le⟩

/-- `(d)` Tier-1 primitive `CDE + S4` exclusion for `kp ≤ K_T5_T1_raw r'` (`r' < 623,217,985`). -/
private theorem t5_primitive_tier1_raw_exclusion (kp p r' x0 : Nat)
    (hr' : 1 ≤ r') (hr'p : r' < p) (hlt2r : p < 2 * r') (hcyc : iterT p x0 = x0) (hodd : oddCount p x0 = r')
    (hprim : ∀ i j, i < j → j < p → iterT i x0 ≠ iterT j x0) (hnb : InSwapNeighborhood kp p r' (parityWord p x0))
    (hr'_lt : r' < 623217985) (hk11 : 11 ≤ kp) (hk_raw : kp ≤ K_T5_T1_raw r') : False := by
  have h3lt2 : 3 ^ r' < 2 ^ p := hodd ▸ cycle_growth_bound hcyc (hodd ▸ hr')
  have h14_lt : 14 < natCbrt (2 * r') := Classical.byContradiction fun hle => by
    unfold K_T5_T1_raw at hk_raw; rw [if_pos (by omega)] at hk_raw; omega
  have hk_raw' : kp ≤ (natCbrt (2 * r') - 14) ^ 2 / 2 - 1 := by unfold K_T5_T1_raw at hk_raw; rw [if_neg (by omega)] at hk_raw; exact hk_raw
  obtain ⟨hp_ge, hL_props⟩ := t5_cubic_cde_core_s24 hr' hlt2r h3lt2 (by decide : 40 + 1 ≤ 3 * 14) h14_lt hk11 hk_raw'
  let L := (p - 1) / (kp + 1) - 1; obtain ⟨hL1, hLp, hp_mul, hexp_le⟩ := hL_props L rfl
  have hcomp_lt : cycComplexity (parityWord p x0) L < p := by
    have hcomp := cycComplexity_inSwapNeighborhood_le kp p r' L (parityWord p x0) hr' hr'p hnb hL1 hLp
    have hdiv : (kp + 1) * ((p - 1) / (kp + 1)) ≤ p - 1 := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self (p - 1) (kp + 1)
    rw [show L + 1 = (p - 1) / (kp + 1) by dsimp [L]; omega] at hcomp; omega
  have hnot_L : ¬ (4723957906 * r' * 3 ^ (deficitMinus (parityWord p x0)) < 2 ^ L) := fun hgt => by
    have := theorem_CDE_unconditional_below p r' x0 L (by omega) hr' hr'p hcyc hodd hprim (Or.inr hr'_lt) hgt; omega
  have hdef := deficitMinus_inSwapNeighborhood_sqrt_le kp p r' (parityWord p x0) hr' hr'p hnb
  have h2L_le : 2 ^ L ≤ 4723957906 * r' * 3 ^ (1 + natSqrt (2 * kp)) := by
    have := Nat.mul_le_mul_left (4723957906 * r') (Nat.pow_le_pow_right (by decide : 1 ≤ 3) hdef); omega
  have h4_base : 4 * (4723957906 * r') < 3 ^ 40 := by
    have h623 : 4 * (4723957906 * 623217984) < 3 ^ 40 := by decide
    have hle := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left 4723957906 (by omega : r' ≤ 623217984)); omega
  have h2_L2 : 2 ^ (L + 2) < 3 ^ (40 + 1 + natSqrt (2 * kp)) := by
    rw [Nat.pow_add, Nat.pow_two, Nat.mul_comm (2 ^ L) 4]
    calc 4 * 2 ^ L ≤ 4 * (4723957906 * r' * 3 ^ (1 + natSqrt (2 * kp))) := Nat.mul_le_mul_left 4 h2L_le
      _ = (4 * (4723957906 * r')) * 3 ^ (1 + natSqrt (2 * kp)) := by ac_rfl
      _ < 3 ^ 40 * 3 ^ (1 + natSqrt (2 * kp)) := Nat.mul_lt_mul_of_pos_right h4_base (Nat.pow_pos (by decide))
      _ = 3 ^ (40 + 1 + natSqrt (2 * kp)) := by rw [← Nat.pow_add, Nat.add_assoc]
  have hpow_bad : 2 ^ p < 3 ^ r' := calc
    2 ^ p ≤ 2 ^ ((kp + 1) * (L + 2)) := Nat.pow_le_pow_right (by decide) hp_mul
    _ = (2 ^ (L + 2)) ^ (kp + 1) := by rw [Nat.mul_comm, Nat.pow_mul]
    _ < (3 ^ (40 + 1 + natSqrt (2 * kp))) ^ (kp + 1) := pow_lt_pow_left_s24 h2_L2 (Nat.succ_pos kp)
    _ = 3 ^ ((kp + 1) * (40 + 1 + natSqrt (2 * kp))) := by rw [← Nat.pow_mul, Nat.mul_comm]
    _ ≤ 3 ^ r' := Nat.pow_le_pow_right (by decide) hexp_le
  omega

/-- `(d)` Tier-2 primitive `CDE + S4` exclusion for `kp ≤ K_T5_T2_mono r'` (`623,217,985 ≤ r'`). -/
private theorem t5_primitive_tier2_mono_exclusion (hlog : Log23IrrationalityMeasure 14 458) (kp p r' x0 : Nat)
    (hr' : 1 ≤ r') (hr'p : r' < p) (hlt2r : p < 2 * r') (hcyc : iterT p x0 = x0) (hodd : oddCount p x0 = r')
    (hprim : ∀ i j, i < j → j < p → iterT i x0 ≠ iterT j x0) (hnb : InSwapNeighborhood kp p r' (parityWord p x0))
    (hr'_ge : 623217985 ≤ r') (hk11 : 11 ≤ kp) (hk_t2 : kp ≤ K_T5_T2_mono r') : False := by
  have h3lt2 : 3 ^ r' < 2 ^ p := hodd ▸ cycle_growth_bound hcyc (hodd ▸ hr')
  have h29_lt : 2 ^ 29 < 623217985 := by decide
  have hm30 : 30 ≤ bitLen r' := bitLen_ge_of_pow_le_s24 (by decide) (by omega)
  unfold K_T5_T2_mono at hk_t2; rw [if_neg (by omega)] at hk_t2
  have hcore : ∀ R : Nat, R ≤ r' → bitLen r' ≤ bitLen R + 1 → 2 ^ 29 - 1 ≤ R → kp ≤ K_T5_T2_raw R → False := by
    intro R hRr hbl_diff hR29 hk_raw
    have h28_29 : 2 ^ 28 < 2 ^ 29 - 1 := by decide
    have h29_1 : 1 ≤ 2 ^ 29 - 1 := by decide
    have hR_pos : 1 ≤ R := by omega
    have hblR : 29 ≤ bitLen R := bitLen_ge_of_pow_le_s24 (by decide) (by omega)
    have hM_step : M_T5_T2 r' ≤ M_T5_T2 R + 12 := by
      unfold M_T5_T2; have hq_lt := nat_div_lt_mul_succ_s24 (15 * bitLen R + 18) 19 (by decide)
      have hqr : (15 * bitLen r' + 18) / 19 < (15 * bitLen R + 18) / 19 + 2 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 19)).mpr (by omega)
      omega
    let A3 := (M_T5_T2 R + 15) / 3
    have hM_bound : M_T5_T2 r' + 1 ≤ 3 * A3 := by dsimp [A3]; omega
    have hA3_lt : A3 < natCbrt (2 * R) := Classical.byContradiction fun hle => by
      unfold K_T5_T2_raw at hk_raw; rw [if_neg (by omega)] at hk_raw; dsimp only at hk_raw
      change kp ≤ (if natCbrt (2 * R) ≤ A3 then 0 else (natCbrt (2 * R) - A3) ^ 2 / 2 - 1) at hk_raw; rw [if_pos (by omega)] at hk_raw; omega
    have hA3_lt_r : A3 < natCbrt (2 * r') := Nat.lt_of_lt_of_le hA3_lt (natCbrt_mono (by omega))
    have hk_raw' : kp ≤ (natCbrt (2 * r') - A3) ^ 2 / 2 - 1 := by
      unfold K_T5_T2_raw at hk_raw; rw [if_neg (by omega)] at hk_raw; dsimp only at hk_raw
      change kp ≤ (if natCbrt (2 * R) ≤ A3 then 0 else (natCbrt (2 * R) - A3) ^ 2 / 2 - 1) at hk_raw; rw [if_neg (by omega)] at hk_raw
      have hcR := natCbrt_mono (by omega : 2 * R ≤ 2 * r')
      have hsub := Nat.pow_le_pow_left (by omega : natCbrt (2 * R) - A3 ≤ natCbrt (2 * r') - A3) 2
      have hdiv := div_mono_s24 (by decide : 0 < 2) hsub; omega
    obtain ⟨hp_ge, hL_props⟩ := t5_cubic_cde_core_s24 hr' hlt2r h3lt2 hM_bound hA3_lt_r hk11 hk_raw'
    let L := (p - 1) / (kp + 1) - 1; obtain ⟨hL1, hLp, hp_mul, hexp_le⟩ := hL_props L rfl
    have hcomp_lt : cycComplexity (parityWord p x0) L < p := by
      have hcomp := cycComplexity_inSwapNeighborhood_le kp p r' L (parityWord p x0) hr' hr'p hnb hL1 hLp
      have hdiv : (kp + 1) * ((p - 1) / (kp + 1)) ≤ p - 1 := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self (p - 1) (kp + 1)
      rw [show L + 1 = (p - 1) / (kp + 1) by dsimp [L]; omega] at hcomp; omega
    have hnot_L : ¬ (458 * r' * p ^ 14 * 3 ^ (deficitMinus (parityWord p x0)) < 2 ^ L) := fun hgt => by
      have := theorem_CDE_exclusion hlog p r' x0 L (by omega) hr' hr'p hcyc hodd hprim hgt; omega
    have hdef := deficitMinus_inSwapNeighborhood_sqrt_le kp p r' (parityWord p x0) hr' hr'p hnb
    have h2L_le : 2 ^ L ≤ 458 * r' * p ^ 14 * 3 ^ (1 + natSqrt (2 * kp)) := by
      have := Nat.mul_le_mul_left (458 * r' * p ^ 14) (Nat.pow_le_pow_right (by decide : 1 ≤ 3) hdef); omega
    let m := bitLen r'; have hr_lt_2m : r' < 2 ^ m := ((bitLen_spec r').2 hr').2
    have hp_lt_2m1 : p < 2 ^ (m + 1) := by
      have : 2 * r' < 2 * 2 ^ m := by omega
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2]; omega
    have hp14 : p ^ 14 ≤ 2 ^ (14 * m + 14) := by
      have h1 := Nat.pow_le_pow_left (Nat.le_of_lt hp_lt_2m1) 14; rwa [← Nat.pow_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm m 14] at h1
    have h4_base : 4 * (458 * r' * p ^ 14) ≤ 2 ^ (25 + 15 * m) := by
      have h458 : 4 * 458 ≤ 2 ^ 11 := by decide
      calc 4 * (458 * r' * p ^ 14) = (4 * 458) * r' * p ^ 14 := by ac_rfl
        _ ≤ 2 ^ 11 * 2 ^ m * 2 ^ (14 * m + 14) := Nat.mul_le_mul (Nat.mul_le_mul h458 (Nat.le_of_lt hr_lt_2m)) hp14
        _ = 2 ^ (25 + 15 * m) := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    let q := (15 * m + 18) / 19
    have h19q : 15 * m ≤ 19 * q := by
      have hdiv := Nat.div_add_mod (15 * m + 18) 19; have hmod := Nat.mod_lt (15 * m + 18) (by decide : 0 < 19); dsimp [q]; omega
    have h2_M : 2 ^ (25 + 15 * m) < 3 ^ M_T5_T2 r' := by
      have h25_16 : 2 ^ 25 < 3 ^ 16 := by decide
      have hpow_q : (2 ^ 19) ^ q ≤ (3 ^ 12) ^ q := Nat.pow_le_pow_left (by decide) q
      unfold M_T5_T2; change 2 ^ (25 + 15 * m) < 3 ^ (16 + 12 * q)
      calc 2 ^ (25 + 15 * m) ≤ 2 ^ (25 + 19 * q) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 2 ^ 25 * (2 ^ 19) ^ q := by rw [Nat.pow_add, Nat.pow_mul]
        _ < 3 ^ 16 * (3 ^ 12) ^ q := Nat.mul_lt_mul_of_lt_of_le h25_16 hpow_q (Nat.pow_pos (by decide))
        _ = 3 ^ (16 + 12 * q) := by rw [← Nat.pow_mul, ← Nat.pow_add]
    have h2_L2 : 2 ^ (L + 2) < 3 ^ (M_T5_T2 r' + 1 + natSqrt (2 * kp)) := by
      rw [Nat.pow_add, Nat.pow_two, Nat.mul_comm (2 ^ L) 4]
      calc 4 * 2 ^ L ≤ 4 * (458 * r' * p ^ 14 * 3 ^ (1 + natSqrt (2 * kp))) := Nat.mul_le_mul_left 4 h2L_le
        _ = (4 * (458 * r' * p ^ 14)) * 3 ^ (1 + natSqrt (2 * kp)) := by ac_rfl
        _ ≤ 2 ^ (25 + 15 * m) * 3 ^ (1 + natSqrt (2 * kp)) := Nat.mul_le_mul_right _ h4_base
        _ < 3 ^ M_T5_T2 r' * 3 ^ (1 + natSqrt (2 * kp)) := Nat.mul_lt_mul_of_pos_right h2_M (Nat.pow_pos (by decide))
        _ = 3 ^ (M_T5_T2 r' + 1 + natSqrt (2 * kp)) := by rw [← Nat.pow_add, Nat.add_assoc]
    have hpow_bad : 2 ^ p < 3 ^ r' := calc
      2 ^ p ≤ 2 ^ ((kp + 1) * (L + 2)) := Nat.pow_le_pow_right (by decide) hp_mul
      _ = (2 ^ (L + 2)) ^ (kp + 1) := by rw [Nat.mul_comm, Nat.pow_mul]
      _ < (3 ^ (M_T5_T2 r' + 1 + natSqrt (2 * kp))) ^ (kp + 1) := pow_lt_pow_left_s24 h2_L2 (Nat.succ_pos kp)
      _ = 3 ^ ((kp + 1) * (M_T5_T2 r' + 1 + natSqrt (2 * kp))) := by rw [← Nat.pow_mul, Nat.mul_comm]
      _ ≤ 3 ^ r' := Nat.pow_le_pow_right (by decide) hexp_le
    omega
  rcases nat_max_le_or_s24 hk_t2 with hraw | hprev
  · have h29_623 : 2 ^ 29 - 1 < 623217985 := by decide
    exact hcore r' (Nat.le_refl r') (by omega) (by omega) hraw
  · have hpred_le : 2 ^ (bitLen r' - 1) - 1 ≤ r' := by have := ((bitLen_spec r').2 hr').1; omega
    have hbl_pred := bitLen_pred_pow2_s24 (bitLen r' - 1) (by omega)
    have h29 : 2 ^ 29 - 1 ≤ 2 ^ (bitLen r' - 1) - 1 := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 29 ≤ bitLen r' - 1); omega
    exact hcore (2 ^ (bitLen r' - 1) - 1) hpred_le (by rw [hbl_pred]; omega) h29 hprev

/-! ## Section 4: Flagship Theorems (`(b)`, `缩小 R`) -/

/-- **Theorem T5 Tier 1 (`theorem_T5_unconditional_below`, Tier 1, `(b)`, `缩小 R`)**:
    Unconditionally (zero `Log23IrrationalityMeasure`, zero Barina `< 2^68`), whenever
    `2 * r ≤ N ∨ r < 623,217,985`, there exists NO nontrivial positive-integer `T`-cycle
    (`∀ j < N, 2 ≤ iterT j x0`) whose parity word lies in `InSwapNeighborhood k N r`
    for any `k ≤ K_T5_T1 r` (`κ_{T5,T1}(623,217,984) = 563,922`, `25.41x` over Tier-1 Farey).
    Bypasses `No-Go #29`'s `Size-Squeeze` (`2^{k+2}`) via `Theorem S4 + Lemma C` without
    contradicting `No-Go #29`, and remains inside the non-generic `缩小 R` boundary of
    `No-Go #32` (does not cover typical `δ_cyc = Θ(r^{3/2})` words). -/
theorem theorem_T5_unconditional_below
    (k N r x0 : Nat) (hk : k ≤ K_T5_T1 r) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hnb : InSwapNeighborhood k N r (parityWord N x0))
    (hbelow : 2 * r ≤ N ∨ r < 623217985) : False := by
  rcases hbelow with h2r | hr_lt
  · exact cycle_ge_2r_exclusion N r x0 hr hrN h2r hcyc hodd hmin
  · obtain ⟨p, r', q, kp, hr', hr'p, hq, _hNq, hr_eq, hqkp, hcp, hoddp, hminp, hprim, hnbp⟩ :=
      neighborhood_cycle_minimal_period_reduction_scaled k N r x0 hr hrN hcyc hodd hmin hnb
    by_cases h2r' : 2 * r' ≤ p
    · exact cycle_ge_2r_exclusion p r' x0 hr' hr'p h2r' hcp hoddp hminp
    · have hlt2r : p < 2 * r' := by omega
      have hr'_lt : r' < 623217985 := by have := Nat.le_mul_of_pos_left r' hq; omega
      have hkp_le : kp ≤ K_T5_T1 r' := by
        by_cases hq1 : q = 1
        · subst hq1; rw [Nat.one_mul] at hqkp hr_eq; rw [← hr_eq]; omega
        · have hsc := K_T5_T1_nonprimitive_scaling q r' hq hr' (by rw [← hr_eq]; exact hr_lt)
          have hqkp_lt : q * kp < q * (K_T5_T1 r' + 1) := by rw [← hr_eq] at hsc; omega
          apply Classical.byContradiction; intro hgt
          have hmul := Nat.mul_le_mul_left q (by omega : K_T5_T1 r' + 1 ≤ kp); omega
      by_cases hkp10 : kp ≤ 10
      · exact theorem_T3_unconditional_below kp p r' x0 hkp10 hr' hr'p hcp hoddp hminp hnbp (Or.inr hr'_lt)
      · have hkp11 : 11 ≤ kp := by omega
        unfold K_T5_T1 at hkp_le
        rcases nat_max_le_or_s24 hkp_le with h10 | hrest
        · omega
        · rcases nat_max_le_or_s24 hrest with hkf | hmin_t1
          · exact theorem_T4_unconditional_below kp p r' x0 hr' hr'p hcp hoddp hminp hnbp
              (Or.inr ⟨hr'_lt, Or.inr (K_Farey_spec_le_exact_s24 (by omega) hkf)⟩)
          · exact t5_primitive_tier1_raw_exclusion kp p r' x0 hr' hr'p hlt2r hcp hoddp hprim hnbp
              hr'_lt hkp11 (Nat.le_trans hmin_t1 (Nat.min_le_left _ _))

/-- **Theorem T5 (`theorem_T5_r23_swap_exclusion`, Tier 2 under `Log23IrrationalityMeasure 14 458`, `(b)`, `缩小 R`)**:
    Globally across all integers `1 ≤ r < N` (covering both `gcd(N, r) = 1` and `gcd(N, r) > 1`,
    zero Barina `< 2^68`), there exists NO nontrivial positive-integer `T`-cycle
    (`∀ j < N, 2 ≤ iterT j x0`) in `InSwapNeighborhood k N r (parityWord N x0)` for any
    `k ≤ K_T5 r` (where `kappa_T5 r = K_T5 r + 1 ≥ kappa_trackX r` and `kappa_T5 r / r^{2/3} → 2^{-1/3}`).
    Bypasses `No-Go #29`'s `Size-Squeeze` (`2^{k+2}`) via `Theorem S4 + Lemma C` without
    contradicting `No-Go #29`, and remains strictly bounded by `No-Go #32` (does not cover
    typical `δ_cyc = Θ(r^{3/2})` words). -/
theorem theorem_T5_r23_swap_exclusion
    (hlog : Log23IrrationalityMeasure 14 458)
    (k N r x0 : Nat) (hk : k ≤ K_T5 r) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hnb : InSwapNeighborhood k N r (parityWord N x0)) : False := by
  obtain ⟨p, r', q, kp, hr', hr'p, hq, _hNq, hr_eq, hqkp, hcp, hoddp, hminp, hprim, hnbp⟩ :=
    neighborhood_cycle_minimal_period_reduction_scaled k N r x0 hr hrN hcyc hodd hmin hnb
  by_cases h2r' : 2 * r' ≤ p
  · exact cycle_ge_2r_exclusion p r' x0 hr' hr'p h2r' hcp hoddp hminp
  · have hlt2r : p < 2 * r' := by omega
    have hkp_le : kp ≤ K_T5 r' := by
      by_cases hq1 : q = 1
      · subst hq1; rw [Nat.one_mul] at hqkp hr_eq; rw [← hr_eq]; omega
      · have hsc := kappa_T5_nonprimitive_scaling q r' hq hr'
        have hkap_r : K_T5 r + 1 = kappa_T5 (q * r') := by rw [hr_eq]; rfl
        have hkap_r' : kappa_T5 r' = K_T5 r' + 1 := rfl
        have : q * kp ≤ K_T5 r := Nat.le_trans hqkp hk
        have hqkp_lt : q * kp < q * (K_T5 r' + 1) := by rw [← hkap_r']; omega
        apply Classical.byContradiction; intro hgt
        have hmul := Nat.mul_le_mul_left q (by omega : K_T5 r' + 1 ≤ kp); omega
    by_cases hkp10 : kp ≤ 10
    · exact theorem_T3_neighborhood_exclusion hlog kp p r' x0 hkp10 hr' hr'p hcp hoddp hminp hnbp
    · have hkp11 : 11 ≤ kp := by omega
      by_cases hr'_lt : r' < 623217985
      · unfold K_T5 at hkp_le; rw [if_pos hr'_lt] at hkp_le
        rcases nat_max_le_or_s24 hkp_le with h10 | hrest1
        · omega
        · rcases nat_max_le_or_s24 hrest1 with hkf | hrest2
          · exact theorem_T4_unconditional_below kp p r' x0 hr' hr'p hcp hoddp hminp hnbp
              (Or.inr ⟨hr'_lt, Or.inr (K_Farey_spec_le_exact_s24 (by omega) hkf)⟩)
          · rcases nat_max_le_or_s24 hrest2 with hcm | hmin_t
            · exact theorem_T4_growing_neighborhood_exclusion hlog kp p r' x0
                (Nat.le_trans hcm (K_closed_mono_le_K_trackX r')) hr' hr'p hcp hoddp hminp hnbp
            · exact theorem_T5_unconditional_below kp p r' x0
                (Nat.le_trans hmin_t (Nat.min_le_left _ _)) hr' hr'p hcp hoddp hminp hnbp (Or.inr hr'_lt)
      · have hr'_ge : 623217985 ≤ r' := by omega
        unfold K_T5 at hkp_le; rw [if_neg hr'_lt] at hkp_le
        rcases nat_max_le_or_s24 hkp_le with h10 | hrest1
        · omega
        · rcases nat_max_le_or_s24 hrest1 with hcm | hmin_t
          · exact theorem_T4_growing_neighborhood_exclusion hlog kp p r' x0
              (Nat.le_trans hcm (K_closed_mono_le_K_trackX r')) hr' hr'p hcp hoddp hminp hnbp
          · exact t5_primitive_tier2_mono_exclusion hlog kp p r' x0 hr' hr'p hlt2r hcp hoddp hprim hnbp
              hr'_ge hkp11 (Nat.le_trans hmin_t (Nat.min_le_left _ _))

end CollatzResearch
