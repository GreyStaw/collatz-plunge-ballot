import CollatzResearch.SupercriticalAndPolylogShannonExclusion
import CollatzResearch.MultiEpochInEKTowerAndSharpCorrectionEnvelope
import CollatzResearch.ConstantRPullbackTowerAndDivergentTail

/-!
# Stage 5 — Module 71 (`S5-C2`): Constructive `bitPack` Bijection, Single-Scale Barrier, Cross-Scale Visits & Honest `B ≥ 1` No-Go

Pure `Init` Lean `v4.14.0` formalization (zero Mathlib, zero `sorryAx`, zero `native_decide`):
1. **`S5-C2a.1`**: `solve3xAdd2EqMod`, `unbitPack`, `bitPack_zero_bijection_lt_pow2`.
2. **`S5-C2a.2`**: `binom`, `heavyWords_general_binomial_lower_bound`,
   `single_scale_heavyWords_incompressibility_barrier`.
3. **`S5-C2b.1`**: `lowBandVisits`, `visitCount`, `visits_distinct_bitPack_and_contraction_excess`.
4. **`S5-C2b.2`**: `polylog_threshold_step_mono`, `cross_scale_visits_and_truncation_tower_constraints`.
-/

namespace CollatzResearch

-- ============================================================================
-- Section 0: Shared Pure-Nat List / Parity / Power Helpers
-- ============================================================================

private theorem mem_heavyWords_iff_s5c2 (L s w : Nat) :
    w ∈ HeavyWords L s ↔ w < 2 ^ L ∧ s ≤ hammingWeight w := by
  unfold HeavyWords
  rw [List.mem_filter, List.mem_range]
  simp

private theorem filter_length_lt_of_mem_s5c2 {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (a : α), a ∈ xs → p a = false → (xs.filter p).length < xs.length := by
  intro xs
  induction xs with
  | nil => intro _ hmem _; simp at hmem
  | cons x xs ih =>
    intro a hmem hpa
    have hle : (xs.filter p).length ≤ xs.length := by
      clear ih hmem hpa a
      induction xs with
      | nil => simp
      | cons y ys ihy =>
        simp only [List.filter_cons]
        cases hpy : p y
        · simp only [hpy, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
        · simp only [hpy, ↓reduceIte, List.length_cons]; omega
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp only [List.filter_cons, hpa, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
    · have hlt := ih a htl hpa
      simp only [List.filter_cons]
      cases hpx : p x
      · simp only [hpx, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
      · simp only [hpx, ↓reduceIte, List.length_cons]; omega

private theorem mem_filter_of_mem_s5c2 {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (a : α), a ∈ xs → p a = true → a ∈ xs.filter p := by
  intro xs
  induction xs with
  | nil => intro _ hmem _; simp at hmem
  | cons x xs ih =>
    intro a hmem hpa
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp [List.filter_cons, hpa]
    · simp only [List.filter_cons]
      cases p x
      · exact ih a htl hpa
      · exact List.mem_cons_of_mem _ (ih a htl hpa)

private theorem nodup_filter_s5c2 {α : Type} (p : α → Bool) :
    ∀ {xs : List α}, xs.Nodup → (xs.filter p).Nodup := by
  intro xs hnd
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.Nodup, List.pairwise_cons] at hnd
    have htl := ih hnd.2
    simp only [List.filter_cons]
    cases hpx : p x
    · simp only [hpx, Bool.false_eq_true, ↓reduceIte]; exact htl
    · simp only [hpx, ↓reduceIte]
      rw [List.Nodup, List.pairwise_cons]
      refine ⟨fun y hy heq => ?_, htl⟩
      rw [List.mem_filter] at hy
      exact hnd.1 y hy.1 heq

private theorem nodup_map_of_inj_on_s5c2 {α β : Type} (f : α → β) :
    ∀ {xs : List α}, xs.Nodup →
      (∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) →
      (xs.map f).Nodup := by
  intro xs hnd hinj
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.Nodup] at *
    rw [List.pairwise_cons] at hnd
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨fun y hy heq => ?_, ih hnd.2 (fun a ha b hb =>
      hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
    rcases List.mem_map.mp hy with ⟨x', hx', rfl⟩
    exact hnd.1 x' hx' (hinj x (List.mem_cons_self _ _) x' (List.mem_cons_of_mem _ hx') heq)

private theorem nodup_append_s5c2 {α : Type} :
    ∀ {xs ys : List α}, xs.Nodup → ys.Nodup → (∀ x ∈ xs, x ∉ ys) → (xs ++ ys).Nodup := by
  intro xs ys hxs hys hdisj
  induction xs with
  | nil => simpa using hys
  | cons x xs ih =>
    rw [List.Nodup, List.pairwise_cons] at hxs
    rw [List.cons_append, List.Nodup, List.pairwise_cons]
    refine ⟨fun y hy heq => ?_, ih hxs.2 (fun z hz => hdisj z (List.mem_cons_of_mem x hz))⟩
    rcases List.mem_append.mp hy with hy1 | hy2
    · exact hxs.1 y hy1 heq
    · exact hdisj x (List.mem_cons_self x xs) (by simpa [heq] using hy2)

private theorem nodup_flatten_map_s5c2 {α β : Type} (f : α → List β) :
    ∀ {xs : List α}, xs.Nodup →
      (∀ x ∈ xs, (f x).Nodup) →
      (∀ x y : α, x ∈ xs → y ∈ xs → x ≠ y → ∀ z : β, z ∈ f x → z ∉ f y) →
      (xs.map f).flatten.Nodup := by
  intro xs hnd hfx hdisj
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.Nodup, List.pairwise_cons] at hnd
    simp only [List.map_cons, List.flatten_cons]
    apply nodup_append_s5c2
    · exact hfx x (List.mem_cons_self _ _)
    · exact ih hnd.2 (fun y hy => hfx y (List.mem_cons_of_mem _ hy))
        (fun a b ha hb => hdisj a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb))
    · intro z hz hz_flat
      rcases List.mem_flatten.mp hz_flat with ⟨l, hl, hzl⟩
      rcases List.mem_map.mp hl with ⟨y, hy, rfl⟩
      have hne : x ≠ y := hnd.1 y hy
      exact hdisj x y (List.mem_cons_self _ _) (List.mem_cons_of_mem _ hy) hne z hz hzl

private theorem length_flatten_map_const_s5c2 {α β : Type} (xs : List α) (f : α → List β) (k : Nat)
    (hk : ∀ x ∈ xs, (f x).length = k) :
    (xs.map f).flatten.length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    rw [hk x (List.mem_cons_self _ _), ih (fun y hy => hk y (List.mem_cons_of_mem _ hy))]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm k]

private theorem nodup_subset_length_le_s5c2 :
    ∀ (xs ys : List Nat), xs.Nodup → (∀ x : Nat, x ∈ xs → x ∈ ys) → xs.length ≤ ys.length := by
  intro xs
  induction xs with
  | nil => intro ys _ _; simp
  | cons x xs ih =>
    intro ys hnd hsub
    rw [List.Nodup, List.pairwise_cons] at hnd
    have hx_mem : x ∈ ys := hsub x (List.mem_cons_self _ _)
    let p : Nat → Bool := fun y => !decide (y = x)
    let ys' := ys.filter p
    have hlt_len : ys'.length < ys.length :=
      filter_length_lt_of_mem_s5c2 p ys x hx_mem (by simp [p])
    have hsub' : ∀ z : Nat, z ∈ xs → z ∈ ys' := by
      intro z hz
      have hne : x ≠ z := hnd.1 z hz
      have hpt : p z = true := by simp [p, Ne.symm hne]
      exact mem_filter_of_mem_s5c2 p ys z (hsub z (List.mem_cons_of_mem _ hz)) hpt
    have hle := ih ys' hnd.2 hsub'
    simp only [List.length_cons]
    omega

private theorem pow3_odd_s5c2 (s : Nat) : 3 ^ s % 2 = 1 := by
  induction s with
  | zero => decide
  | succ s ih => rw [Nat.pow_succ]; omega

private theorem euclid_pow2_dvd_s5c2 : ∀ (L S z : Nat), 2 ^ L ∣ 3 ^ S * z → 2 ^ L ∣ z := by
  intro L
  induction L with
  | zero => intro _ z _; exact Nat.one_dvd z
  | succ L ih =>
    intro S z hdvd
    rcases hdvd with ⟨q, hq⟩
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ L) 2] at hq
    have hmod : (3 ^ S * z) % 2 = 0 := by rw [hq, Nat.mul_assoc]; omega
    have h3odd := pow3_odd_s5c2 S
    have hz_even : z % 2 = 0 := by
      have hm := Nat.mul_mod (3 ^ S) z 2
      rw [hmod, h3odd, Nat.one_mul] at hm
      omega
    have hz2 : z = 2 * (z / 2) := by omega
    rw [hz2, Nat.mul_left_comm (3 ^ S) 2 (z / 2), Nat.mul_assoc 2 (2 ^ L) q] at hq
    have hL_eq : 2 ^ L * q = 3 ^ S * (z / 2) := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hq.symm
    obtain ⟨r, hr⟩ := ih S (z / 2) ⟨q, hL_eq.symm⟩
    refine ⟨r, ?_⟩
    rw [hz2, hr, Nat.pow_succ, Nat.mul_comm (2 ^ L) 2, Nat.mul_assoc]

private theorem bitPack_eq_imp_parity_eq_two_s5c2 :
    ∀ L t₁ n₁ t₂ n₂ : Nat,
      bitPack L t₁ n₁ = bitPack L t₂ n₂ →
      ∀ j : Nat, j < L → parity (t₁ + j) n₁ = parity (t₂ + j) n₂ := by
  intro L
  induction L with
  | zero => intro _ _ _ _ _ j hj; omega
  | succ L ih =>
    intro t₁ n₁ t₂ n₂ hpack j hj
    simp only [bitPack] at hpack
    have hp1 : parity t₁ n₁ < 2 := by unfold parity; omega
    have hp2 : parity t₂ n₂ < 2 := by unfold parity; omega
    have hp_eq : parity t₁ n₁ = parity t₂ n₂ := by omega
    have htail_eq : bitPack L (t₁ + 1) n₁ = bitPack L (t₂ + 1) n₂ := by omega
    cases j with
    | zero => simpa using hp_eq
    | succ j' =>
      have hj' : j' < L := by omega
      have h1 : t₁ + (j' + 1) = (t₁ + 1) + j' := by omega
      have h2 : t₂ + (j' + 1) = (t₂ + 1) + j' := by omega
      rw [h1, h2]
      exact ih (t₁ + 1) n₁ (t₂ + 1) n₂ htail_eq j' hj'

private theorem iterT_eq_of_parity_window_two_s5c2 {n₁ n₂ t₁ t₂ L : Nat}
    (hlt1 : iterT t₁ n₁ < 2 ^ L) (hlt2 : iterT t₂ n₂ < 2 ^ L)
    (hpar : ∀ j : Nat, j < L → parity (t₁ + j) n₁ = parity (t₂ + j) n₂) :
    iterT t₂ n₂ = iterT t₁ n₁ := by
  let x := iterT t₁ n₁
  let y := iterT t₂ n₂
  have hpar_xy : ∀ j : Nat, j < L → parity j x = parity j y := by
    intro j hj
    dsimp only [x, y]
    unfold parity
    rw [← iterT_add t₁ j n₁, ← iterT_add t₂ j n₂]
    exact hpar j hj
  obtain ⟨hS, hC⟩ := oddCount_and_correction_eq_of_parity_eq L x y hpar_xy
  have hid1 := trajectory_identity L x
  have hid2 := trajectory_identity L y
  rw [hS, hC] at hid1
  have h2L_pos : 0 < 2 ^ L := Nat.pow_pos (by decide)
  rcases Nat.lt_or_ge x y with hxy | hyx
  · have h2le : 2 ^ L * iterT L x ≤ 2 ^ L * iterT L y := by
      have hmul : 3 ^ oddCount L y * x ≤ 3 ^ oddCount L y * y :=
        Nat.mul_le_mul_left _ (Nat.le_of_lt hxy)
      omega
    have hL_le : iterT L x ≤ iterT L y := Nat.le_of_mul_le_mul_left h2le h2L_pos
    have hdiff_eq : 2 ^ L * (iterT L y - iterT L x) = 3 ^ oddCount L y * (y - x) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
      omega
    have hdvd : 2 ^ L ∣ y - x :=
      euclid_pow2_dvd_s5c2 L (oddCount L y) (y - x) ⟨iterT L y - iterT L x, hdiff_eq.symm⟩
    have hsub_zero : y - x = 0 := by
      rcases hdvd with ⟨q, hq⟩
      cases q with
      | zero => simpa using hq
      | succ q' =>
        have h1 : 2 ^ L ≤ 2 ^ L * (q' + 1) := Nat.le_mul_of_pos_right (2 ^ L) (by omega)
        omega
    dsimp only [x, y] at hxy hsub_zero
    omega
  · have h2le : 2 ^ L * iterT L y ≤ 2 ^ L * iterT L x := by
      have hmul : 3 ^ oddCount L y * y ≤ 3 ^ oddCount L y * x :=
        Nat.mul_le_mul_left _ hyx
      omega
    have hL_le : iterT L y ≤ iterT L x := Nat.le_of_mul_le_mul_left h2le h2L_pos
    have hdiff_eq : 2 ^ L * (iterT L x - iterT L y) = 3 ^ oddCount L y * (x - y) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
      omega
    have hdvd : 2 ^ L ∣ x - y :=
      euclid_pow2_dvd_s5c2 L (oddCount L y) (x - y) ⟨iterT L x - iterT L y, hdiff_eq.symm⟩
    have hsub_zero : x - y = 0 := by
      rcases hdvd with ⟨q, hq⟩
      cases q with
      | zero => simpa using hq
      | succ q' =>
        have h1 : 2 ^ L ≤ 2 ^ L * (q' + 1) := Nat.le_mul_of_pos_right (2 ^ L) (by omega)
        omega
    dsimp only [x, y] at hyx hsub_zero
    omega

private theorem le_of_mul_le_mul_right_s5c2 {a b c : Nat} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b :=
  Nat.le_of_mul_le_mul_left (by rw [Nat.mul_comm c a, Nat.mul_comm c b]; exact h) hc

private theorem pow_lt_pow_left_s5c2 {a b q : Nat} (hab : a < b) (hq : 1 ≤ q) : a ^ q < b ^ q := by
  by_cases ha0 : a = 0
  · subst ha0
    have hq_eq : q = (q - 1) + 1 := by omega
    rw [hq_eq, Nat.pow_succ 0, Nat.mul_zero]
    exact Nat.pow_pos (Nat.zero_lt_of_lt hab)
  · induction q with
    | zero => omega
    | succ q ih =>
      cases q with
      | zero => simpa using hab
      | succ q' =>
        have hih := ih (by omega)
        rw [Nat.pow_succ a (q' + 1), Nat.pow_succ b (q' + 1)]
        have hpos : 0 < b ^ (q' + 1) := Nat.pow_pos (by omega)
        have h1 : a ^ (q' + 1) * a < b ^ (q' + 1) * a :=
          Nat.mul_lt_mul_of_pos_right hih (by omega)
        have h2 : b ^ (q' + 1) * a < b ^ (q' + 1) * b :=
          Nat.mul_lt_mul_of_pos_left hab hpos
        exact Nat.lt_trans h1 h2

-- ============================================================================
-- Section 1: S5-C2a.1 — Constructive 2-Adic Local Surjectivity & Bijection
-- ============================================================================

/-- Pure-`Nat` Hensel solver finding unique `x < 2^M` with `(3 * x + 2) % 2^M = m % 2^M`. -/
def solve3xAdd2EqMod (M m : Nat) : Nat :=
  match M with
  | 0 => 0
  | M + 1 =>
    let x0 := solve3xAdd2EqMod M m
    if (3 * x0 + 2) % 2 ^ (M + 1) = m % 2 ^ (M + 1) then x0 else x0 + 2 ^ M

/-- Explicit constructive inverse of `bitPack L 0` on `{0 .. 2^L - 1}`. -/
def unbitPack (L w : Nat) : Nat :=
  match L with
  | 0 => 0
  | L + 1 =>
    let m := unbitPack L (w / 2)
    if w % 2 = 0 then 2 * m else 2 * solve3xAdd2EqMod L m + 1

private theorem bitPack_shift (L t n : Nat) :
    bitPack L (t + 1) n = bitPack L t (T n) := by
  induction L generalizing t n with
  | zero => simp [bitPack]
  | succ L ih =>
    simp only [bitPack]
    have hp : parity (t + 1) n = parity t (T n) := by
      unfold parity
      have heq : iterT (t + 1) n = iterT t (T n) := by
        rw [Nat.add_comm t 1, iterT_add 1 t n]
        rfl
      rw [heq]
    rw [hp, ih (t + 1) n]

private theorem bitPack_zero_periodic (L n m : Nat) :
    bitPack L 0 (n + m * 2 ^ L) = bitPack L 0 n := by
  induction L generalizing n m with
  | zero => simp [bitPack]
  | succ L ih =>
    simp only [bitPack]
    have h2L : 2 ^ (L + 1) = 2 ^ L * 2 := by rw [Nat.pow_succ]
    have hp : parity 0 (n + m * 2 ^ (L + 1)) = parity 0 n := by
      unfold parity
      simp only [iterT]
      rw [h2L]
      have hmul : m * (2 ^ L * 2) = (m * 2 ^ L) * 2 := by ac_rfl
      omega
    have hstep : T (n + m * 2 ^ (L + 1)) = T n + (m * 3 ^ oddCount 1 n) * 2 ^ L := by
      have hid := (iterT_add_mul_pow2 1 (m * 2 ^ L) n).2
      have heq1 : ∀ x : Nat, iterT 1 x = T x := fun x => rfl
      have h2eq : (m * 2 ^ L) * 2 ^ 1 = m * 2 ^ (L + 1) := by
        rw [Nat.pow_one, Nat.pow_succ]; ac_rfl
      rw [heq1, heq1, h2eq] at hid
      have hR : m * 2 ^ L * 3 ^ oddCount 1 n = m * 3 ^ oddCount 1 n * 2 ^ L := by ac_rfl
      rwa [hR] at hid
    rw [hp, bitPack_shift L 0 (n + m * 2 ^ (L + 1)), bitPack_shift L 0 n, hstep, ih]

private theorem bitPack_zero_mod_pow2 (L a b : Nat) (hmod : a % 2 ^ L = b % 2 ^ L) :
    bitPack L 0 a = bitPack L 0 b := by
  have ha : a = a % 2 ^ L + (a / 2 ^ L) * 2 ^ L := by
    have h := Nat.div_add_mod a (2 ^ L); rw [Nat.mul_comm] at h; omega
  have hb : b = b % 2 ^ L + (b / 2 ^ L) * 2 ^ L := by
    have h := Nat.div_add_mod b (2 ^ L); rw [Nat.mul_comm] at h; omega
  have ha_bp : bitPack L 0 a = bitPack L 0 (a % 2 ^ L) := by
    have h := bitPack_zero_periodic L (a % 2 ^ L) (a / 2 ^ L)
    rwa [← ha] at h
  have hb_bp : bitPack L 0 b = bitPack L 0 (b % 2 ^ L) := by
    have h := bitPack_zero_periodic L (b % 2 ^ L) (b / 2 ^ L)
    rwa [← hb] at h
  rw [ha_bp, hb_bp, hmod]

private theorem mod_two_mul_pow2_split (r q P : Nat) (hr : r < P) :
    (r + q * P) % (2 * P) = r + (q % 2) * P := by
  have hq : q = 2 * (q / 2) + q % 2 := by omega
  have hsplit : r + q * P = (r + (q % 2) * P) + (q / 2) * (2 * P) := by
    calc r + q * P
        = r + (2 * (q / 2) + q % 2) * P := congrArg (fun t => r + t * P) hq
      _ = r + ((q / 2) * (2 * P) + (q % 2) * P) := by rw [Nat.add_mul]; ac_rfl
      _ = (r + (q % 2) * P) + (q / 2) * (2 * P) := by omega
  have hlt : r + (q % 2) * P < 2 * P := by
    rcases (by omega : q % 2 = 0 ∨ q % 2 = 1) with h0 | h1
    · rw [h0]; omega
    · rw [h1]; omega
  rw [hsplit, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

private theorem solve3xAdd2EqMod_spec (M m : Nat) :
    solve3xAdd2EqMod M m < 2 ^ M ∧ (3 * solve3xAdd2EqMod M m + 2) % 2 ^ M = m % 2 ^ M := by
  induction M with
  | zero => simp [solve3xAdd2EqMod, Nat.mod_one]
  | succ M ih =>
    rcases ih with ⟨hlt, hmod⟩
    let x0 := solve3xAdd2EqMod M m
    have hx0_lt : x0 < 2 ^ M := hlt
    have hx0_mod : (3 * x0 + 2) % 2 ^ M = m % 2 ^ M := hmod
    simp only [solve3xAdd2EqMod]
    change (if (3 * x0 + 2) % 2 ^ (M + 1) = m % 2 ^ (M + 1) then x0 else x0 + 2 ^ M) < 2 ^ (M + 1) ∧
      (3 * (if (3 * x0 + 2) % 2 ^ (M + 1) = m % 2 ^ (M + 1) then x0 else x0 + 2 ^ M) + 2) % 2 ^ (M + 1) =
        m % 2 ^ (M + 1)
    by_cases heq : (3 * x0 + 2) % 2 ^ (M + 1) = m % 2 ^ (M + 1)
    · rw [if_pos heq]
      refine ⟨by rw [Nat.pow_succ]; omega, heq⟩
    · rw [if_neg heq]
      refine ⟨by rw [Nat.pow_succ]; omega, ?_⟩
      have hpow_pos : 0 < 2 ^ M := Nat.pow_pos (by decide)
      have h2M1 : 2 ^ (M + 1) = 2 * 2 ^ M := by rw [Nat.pow_succ, Nat.mul_comm]
      let a := 3 * x0 + 2
      have ha_eq : a = a % 2 ^ M + (a / 2 ^ M) * 2 ^ M := by
        have h := Nat.div_add_mod a (2 ^ M); rw [Nat.mul_comm] at h; omega
      have hm_eq : m = m % 2 ^ M + (m / 2 ^ M) * 2 ^ M := by
        have h := Nat.div_add_mod m (2 ^ M); rw [Nat.mul_comm] at h; omega
      have ha_mod : a % (2 * 2 ^ M) = a % 2 ^ M + ((a / 2 ^ M) % 2) * 2 ^ M := by
        have h := mod_two_mul_pow2_split (a % 2 ^ M) (a / 2 ^ M) (2 ^ M) (Nat.mod_lt a hpow_pos)
        rwa [← ha_eq] at h
      have hm_mod : m % (2 * 2 ^ M) = m % 2 ^ M + ((m / 2 ^ M) % 2) * 2 ^ M := by
        have h := mod_two_mul_pow2_split (m % 2 ^ M) (m / 2 ^ M) (2 ^ M) (Nat.mod_lt m hpow_pos)
        rwa [← hm_eq] at h
      have hbit_ne : (a / 2 ^ M) % 2 ≠ (m / 2 ^ M) % 2 := by
        intro hbit_eq
        apply heq
        rw [h2M1, ha_mod, hm_mod, hx0_mod, hbit_eq]
      have ha3_eq : 3 * (x0 + 2 ^ M) + 2 = a % 2 ^ M + (a / 2 ^ M + 3) * 2 ^ M := by
        dsimp [a]
        calc 3 * (x0 + 2 ^ M) + 2
            = (3 * x0 + 2) + 3 * 2 ^ M := by omega
          _ = ((3 * x0 + 2) % 2 ^ M + ((3 * x0 + 2) / 2 ^ M) * 2 ^ M) + 3 * 2 ^ M := by
              rw [← ha_eq]
          _ = (3 * x0 + 2) % 2 ^ M + ((3 * x0 + 2) / 2 ^ M + 3) * 2 ^ M := by
              rw [Nat.add_mul]; omega
      have ha3_mod : (3 * (x0 + 2 ^ M) + 2) % (2 * 2 ^ M) =
          a % 2 ^ M + ((a / 2 ^ M + 3) % 2) * 2 ^ M := by
        rw [ha3_eq]
        exact mod_two_mul_pow2_split (a % 2 ^ M) (a / 2 ^ M + 3) (2 ^ M) (Nat.mod_lt a hpow_pos)
      have hbit_flip : (a / 2 ^ M + 3) % 2 = (m / 2 ^ M) % 2 := by omega
      rw [h2M1, ha3_mod, hm_mod, hx0_mod, hbit_flip]

private theorem unbitPack_spec (L w : Nat) (hw : w < 2 ^ L) :
    unbitPack L w < 2 ^ L ∧ bitPack L 0 (unbitPack L w) = w := by
  induction L generalizing w with
  | zero =>
    have hw0 : w = 0 := by simp at hw; omega
    subst hw0
    simp [unbitPack, bitPack]
  | succ L ih =>
    have hdiv_lt : w / 2 < 2 ^ L := by
      rw [Nat.pow_succ] at hw
      omega
    obtain ⟨hm_lt, hm_bp⟩ := ih (w / 2) hdiv_lt
    let m := unbitPack L (w / 2)
    simp only [unbitPack]
    change (if w % 2 = 0 then 2 * m else 2 * solve3xAdd2EqMod L m + 1) < 2 ^ (L + 1) ∧
      bitPack (L + 1) 0 (if w % 2 = 0 then 2 * m else 2 * solve3xAdd2EqMod L m + 1) = w
    by_cases hmod : w % 2 = 0
    · rw [if_pos hmod]
      have hlt : 2 * m < 2 ^ (L + 1) := by rw [Nat.pow_succ]; omega
      refine ⟨hlt, ?_⟩
      simp only [bitPack]
      have hp0 : parity 0 (2 * m) = 0 := by
        unfold parity; simp [iterT]
      have hT : T (2 * m) = m := by
        unfold T
        have hev : (2 * m) % 2 = 0 := by omega
        rw [if_pos hev]
        omega
      rw [hp0, bitPack_shift L 0 (2 * m), hT, hm_bp]
      omega
    · rw [if_neg hmod]
      have hsol := solve3xAdd2EqMod_spec L m
      have hlt : 2 * solve3xAdd2EqMod L m + 1 < 2 ^ (L + 1) := by
        rw [Nat.pow_succ]; omega
      refine ⟨hlt, ?_⟩
      simp only [bitPack]
      have hp1 : parity 0 (2 * solve3xAdd2EqMod L m + 1) = 1 := by
        unfold parity; simp [iterT]; omega
      have hT : T (2 * solve3xAdd2EqMod L m + 1) = 3 * solve3xAdd2EqMod L m + 2 := by
        unfold T
        have hodd : (2 * solve3xAdd2EqMod L m + 1) % 2 ≠ 0 := by omega
        rw [if_neg hodd]
        omega
      rw [hp1, bitPack_shift L 0 (2 * solve3xAdd2EqMod L m + 1), hT]
      rw [bitPack_zero_mod_pow2 L (3 * solve3xAdd2EqMod L m + 2) m hsol.2, hm_bp]
      omega

private theorem bitPack_zero_inj (L n₁ n₂ : Nat)
    (hn1 : n₁ < 2 ^ L) (hn2 : n₂ < 2 ^ L) (heq : bitPack L 0 n₁ = bitPack L 0 n₂) :
    n₁ = n₂ := by
  have h1 : iterT 0 n₁ < 2 ^ L := by simpa [iterT] using hn1
  have h2 : iterT 0 n₂ < 2 ^ L := by simpa [iterT] using hn2
  have hpar : ∀ j : Nat, j < L → parity (0 + j) n₁ = parity (0 + j) n₂ :=
    bitPack_eq_imp_parity_eq_two_s5c2 L 0 n₁ 0 n₂ heq
  have hres := iterT_eq_of_parity_window_two_s5c2 h1 h2 hpar
  simpa [iterT] using hres.symm

private theorem bitPack_zero_zero (L : Nat) : bitPack L 0 0 = 0 := by
  induction L with
  | zero => simp [bitPack]
  | succ L ih =>
    simp only [bitPack]
    have hp : parity 0 0 = 0 := by decide
    have hT : T 0 = 0 := by decide
    rw [hp, bitPack_shift L 0 0, hT, ih]

/-- **S5-C2a.1 (Bernstein 2-Adic Local Surjectivity & Bijection)**:
    For every `L : Nat`:
    1. (`Periodicity`): `∀ n m : Nat, bitPack L 0 (n + m * 2 ^ L) = bitPack L 0 n`.
    2. (`Bounds & Exact Roundtrips`):
       - `∀ w : Nat, w < 2 ^ L → unbitPack L w < 2 ^ L ∧ bitPack L 0 (unbitPack L w) = w`;
       - `∀ n : Nat, n < 2 ^ L → unbitPack L (bitPack L 0 n) = n`.
    3. (`Bijectivity`): `bitPack L 0` is injective on `{0 .. 2^L - 1}`,
       and for `1 ≤ s`, every `w ∈ HeavyWords L s` is realized by a unique `1 ≤ n < 2 ^ L`. -/
theorem bitPack_zero_bijection_lt_pow2 (L : Nat) :
    (∀ n m : Nat, bitPack L 0 (n + m * 2 ^ L) = bitPack L 0 n) ∧
    (∀ w : Nat, w < 2 ^ L → unbitPack L w < 2 ^ L ∧ bitPack L 0 (unbitPack L w) = w) ∧
    (∀ n : Nat, n < 2 ^ L → unbitPack L (bitPack L 0 n) = n) ∧
    (∀ n₁ n₂ : Nat, n₁ < 2 ^ L → n₂ < 2 ^ L → bitPack L 0 n₁ = bitPack L 0 n₂ → n₁ = n₂) ∧
    (∀ s w : Nat, 1 ≤ s → w ∈ HeavyWords L s →
      ∃ n : Nat, 1 ≤ n ∧ n < 2 ^ L ∧ bitPack L 0 n = w) := by
  refine ⟨bitPack_zero_periodic L, unbitPack_spec L, ?_, bitPack_zero_inj L, ?_⟩
  · intro n hn
    have hbp_lt : bitPack L 0 n < 2 ^ L := bitPack_lt_pow2 L 0 n
    have hsp := unbitPack_spec L (bitPack L 0 n) hbp_lt
    exact bitPack_zero_inj L (unbitPack L (bitPack L 0 n)) n hsp.1 hn hsp.2
  · intro s w hs hw
    rw [mem_heavyWords_iff_s5c2] at hw
    rcases hw with ⟨hw_lt, hw_wt⟩
    have hsp := unbitPack_spec L w hw_lt
    have hw_ne0 : w ≠ 0 := by
      intro hw0
      subst hw0
      simp [hammingWeight_zero] at hw_wt
      omega
    have hn_ne0 : unbitPack L w ≠ 0 := by
      intro hn0
      have hbp := hsp.2
      rw [hn0, bitPack_zero_zero] at hbp
      exact hw_ne0 hbp.symm
    exact ⟨unbitPack L w, by omega, hsp.1, hsp.2⟩

-- ============================================================================
-- Section 2: S5-C2a.2 — Exact Binomial Lower Bound & Single-Scale Barrier
-- ============================================================================

/-- Pure-`Nat` binomial coefficient. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

private theorem binom_step (n k : Nat) :
    (k + 1) * binom n (k + 1) = (n - k) * binom n k := by
  induction n generalizing k with
  | zero =>
    simp [binom]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [binom, Nat.one_mul, Nat.sub_zero]
      have h1 := ih 0
      simp only [binom, Nat.one_mul, Nat.sub_zero] at h1
      omega
    | succ k' =>
      simp only [binom]
      have ih1 := ih k'
      have ih2 := ih (k' + 1)
      by_cases hkn : k' + 1 ≤ n
      · have hsub1 : n - k' = (n - (k' + 1)) + 1 := by omega
        have hsub2 : n + 1 - (k' + 1) = n - k' := by omega
        rw [hsub2]
        have hadd1 : (k' + 2) * (binom n (k' + 1) + binom n (k' + 2)) =
            (k' + 1) * binom n (k' + 1) + binom n (k' + 1) + (k' + 2) * binom n (k' + 2) := by
          rw [Nat.mul_add]
          have : (k' + 2) * binom n (k' + 1) = (k' + 1) * binom n (k' + 1) + binom n (k' + 1) := by
            rw [Nat.add_mul (k' + 1) 1 (binom n (k' + 1)), Nat.one_mul]
          omega
        have hadd2 : ((n - (k' + 1)) + 1) * binom n (k' + 1) =
            (n - (k' + 1)) * binom n (k' + 1) + binom n (k' + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        calc (k' + 2) * (binom n (k' + 1) + binom n (k' + 2))
            = (k' + 1) * binom n (k' + 1) + binom n (k' + 1) + (k' + 2) * binom n (k' + 2) := hadd1
          _ = (n - k') * binom n k' + binom n (k' + 1) + (n - (k' + 1)) * binom n (k' + 1) := by
              rw [ih1, ih2]
          _ = (n - k') * binom n k' + ((n - (k' + 1)) + 1) * binom n (k' + 1) := by
              rw [hadd2]; omega
          _ = (n - k') * binom n k' + (n - k') * binom n (k' + 1) := by rw [← hsub1]
          _ = (n - k') * (binom n k' + binom n (k' + 1)) := by rw [Nat.mul_add]
      · have hn_le : n ≤ k' := by omega
        have hsub0 : n - k' = 0 := by omega
        have hsub1 : n - (k' + 1) = 0 := by omega
        have hsub2 : n + 1 - (k' + 1) = 0 := by omega
        rw [hsub0, Nat.zero_mul] at ih1
        rw [hsub1, Nat.zero_mul] at ih2
        have hb1 : binom n (k' + 1) = 0 := by
          rcases Nat.mul_eq_zero.mp ih1 with h | h
          · omega
          · exact h
        have hb2 : binom n (k' + 2) = 0 := by
          rcases Nat.mul_eq_zero.mp ih2 with h | h
          · omega
          · exact h
        rw [hb1, hb2, hsub2]; simp

private theorem sumUpTo_shift (f : Nat → Nat) (M : Nat) :
    sumUpTo (fun k => f (k + 1)) M + f 0 = sumUpTo f (M + 1) := by
  induction M with
  | zero => simp [sumUpTo]
  | succ M ih =>
    have h1 : sumUpTo (fun k => f (k + 1)) (M + 1) =
        sumUpTo (fun k => f (k + 1)) M + f (M + 1) := rfl
    have h2 : sumUpTo f (M + 2) = sumUpTo f (M + 1) + f (M + 1) := rfl
    rw [h1, h2]
    omega

private theorem sumUpTo_add_s5c2 (f g : Nat → Nat) (N : Nat) :
    sumUpTo (fun u => f u + g u) N = sumUpTo f N + sumUpTo g N := by
  induction N with
  | zero => simp [sumUpTo]
  | succ N ih => simp only [sumUpTo, ih]; omega

private theorem sumUpTo_mul_left_s5c2 (c : Nat) (f : Nat → Nat) (N : Nat) :
    c * sumUpTo f N = sumUpTo (fun u => c * f u) N := by
  induction N with
  | zero => simp [sumUpTo]
  | succ N ih => simp only [sumUpTo, Nat.mul_add, ih]

private theorem sumUpTo_congr_s5c2 (f g : Nat → Nat) (N : Nat)
    (h : ∀ u : Nat, u < N → f u = g u) : sumUpTo f N = sumUpTo g N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [sumUpTo]
    rw [ih (fun u hu => h u (by omega)), h N (by omega)]

private theorem binomial_theorem_sumUpTo (a b L : Nat) :
    sumUpTo (fun k => binom L k * a ^ (L - k) * b ^ k) (L + 1) = (a + b) ^ L := by
  induction L with
  | zero =>
    simp [sumUpTo, binom]
  | succ L ih =>
    have hzero : binom L (L + 1) = 0 := by
      have h := binom_step L L
      simp only [Nat.sub_self, Nat.zero_mul] at h
      rcases Nat.mul_eq_zero.mp h with h1 | h2
      · omega
      · exact h2
    have hstart : sumUpTo (fun k => binom (L + 1) k * a ^ (L + 1 - k) * b ^ k) (L + 2) =
        a ^ (L + 1) + sumUpTo (fun k => binom (L + 1) (k + 1) * a ^ (L - k) * b ^ (k + 1)) (L + 1) := by
      rw [← sumUpTo_shift (fun k => binom (L + 1) k * a ^ (L + 1 - k) * b ^ k) (L + 1)]
      have hterm0 : binom (L + 1) 0 * a ^ (L + 1 - 0) * b ^ 0 = a ^ (L + 1) := by
        simp [binom]
      have hc : sumUpTo (fun k => binom (L + 1) (k + 1) * a ^ (L + 1 - (k + 1)) * b ^ (k + 1)) (L + 1) =
          sumUpTo (fun k => binom (L + 1) (k + 1) * a ^ (L - k) * b ^ (k + 1)) (L + 1) := by
        apply sumUpTo_congr_s5c2
        intro k _
        have : L + 1 - (k + 1) = L - k := by omega
        rw [this]
      rw [hterm0, hc]
      omega
    have hsplit : sumUpTo (fun k => binom (L + 1) (k + 1) * a ^ (L - k) * b ^ (k + 1)) (L + 1) =
        sumUpTo (fun k => binom L k * a ^ (L - k) * b ^ (k + 1)) (L + 1) +
        sumUpTo (fun k => binom L (k + 1) * a ^ (L - k) * b ^ (k + 1)) (L + 1) := by
      rw [← sumUpTo_add_s5c2]
      apply sumUpTo_congr_s5c2
      intro k _
      simp only [binom, Nat.add_mul]
    have hpart1 : sumUpTo (fun k => binom L k * a ^ (L - k) * b ^ (k + 1)) (L + 1) =
        b * sumUpTo (fun k => binom L k * a ^ (L - k) * b ^ k) (L + 1) := by
      rw [sumUpTo_mul_left_s5c2]
      apply sumUpTo_congr_s5c2
      intro k _
      rw [Nat.pow_succ b k]; ac_rfl
    have hpart2_drop :
        sumUpTo (fun k => binom L (k + 1) * a ^ (L - k) * b ^ (k + 1)) (L + 1) =
        sumUpTo (fun k => binom L (k + 1) * a ^ (L - k) * b ^ (k + 1)) L := by
      have : sumUpTo (fun k => binom L (k + 1) * a ^ (L - k) * b ^ (k + 1)) (L + 1) =
          sumUpTo (fun k => binom L (k + 1) * a ^ (L - k) * b ^ (k + 1)) L +
          binom L (L + 1) * a ^ (L - L) * b ^ (L + 1) := rfl
      rw [this, hzero, Nat.zero_mul, Nat.zero_mul, Nat.add_zero]
    have hpart2_mul :
        sumUpTo (fun k => binom L (k + 1) * a ^ (L - k) * b ^ (k + 1)) L + a ^ (L + 1) =
        a * sumUpTo (fun k => binom L k * a ^ (L - k) * b ^ k) (L + 1) := by
      have hc : sumUpTo (fun k => binom L (k + 1) * a ^ (L - k) * b ^ (k + 1)) L =
          a * sumUpTo (fun k => binom L (k + 1) * a ^ (L - (k + 1)) * b ^ (k + 1)) L := by
        rw [sumUpTo_mul_left_s5c2]
        apply sumUpTo_congr_s5c2
        intro k hk
        have hsub : L - k = (L - (k + 1)) + 1 := by omega
        rw [hsub, Nat.pow_succ a (L - (k + 1))]
        ac_rfl
      rw [hc]
      have hs := sumUpTo_shift (fun k => binom L k * a ^ (L - k) * b ^ k) L
      have hm := Nat.mul_le_mul_left a (Nat.le_refl (sumUpTo (fun k => binom L k * a ^ (L - k) * b ^ k) (L + 1)))
      have hterm0 : binom L 0 * a ^ (L - 0) * b ^ 0 = a ^ L := by simp [binom]
      rw [← hs, hterm0, Nat.mul_add]
      have ha1 : a * a ^ L = a ^ (L + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [ha1]
    rw [hstart, hsplit, hpart1, hpart2_drop]
    have hsum_eq : a ^ (L + 1) +
        (b * sumUpTo (fun k => binom L k * a ^ (L - k) * b ^ k) (L + 1) +
          sumUpTo (fun k => binom L (k + 1) * a ^ (L - k) * b ^ (k + 1)) L) =
        (sumUpTo (fun k => binom L (k + 1) * a ^ (L - k) * b ^ (k + 1)) L + a ^ (L + 1)) +
        b * sumUpTo (fun k => binom L k * a ^ (L - k) * b ^ k) (L + 1) := by omega
    rw [hsum_eq, hpart2_mul, ih, ← Nat.add_mul, Nat.pow_succ (a + b) L, Nat.mul_comm ((a + b) ^ L) (a + b)]

private theorem exactWeightWords_length_eq_binom (L k : Nat) :
    ((List.range (2 ^ L)).filter (fun w => decide (hammingWeight w = k))).length = binom L k := by
  have hfilter_eq : ∀ (p : Nat → Bool) (N : Nat),
      ((List.range N).filter p).length = sumUpTo (fun w => if p w then 1 else 0) N := by
    intro p N
    induction N with
    | zero => simp [sumUpTo]
    | succ N ih =>
      rw [List.range_succ, List.filter_append, List.length_append, sumUpTo, ih]
      cases hp : p N <;> simp [hp]
  have hsum_double : ∀ (g : Nat → Nat) (N : Nat),
      sumUpTo g (2 * N) = sumUpTo (fun u => g (2 * u) + g (2 * u + 1)) N := by
    intro g N
    induction N with
    | zero => simp [sumUpTo]
    | succ N ih =>
      have h2 : 2 * (N + 1) = (2 * N + 1) + 1 := by omega
      rw [h2, sumUpTo, sumUpTo, sumUpTo, ih]
      omega
  have hsum_add : ∀ (f g : Nat → Nat) (N : Nat),
      sumUpTo (fun u => f u + g u) N = sumUpTo f N + sumUpTo g N := by
    intro f g N
    induction N with
    | zero => simp [sumUpTo]
    | succ N ih => simp only [sumUpTo, ih]; omega
  have hsum_congr : ∀ (f g : Nat → Nat) (N : Nat),
      (∀ u : Nat, u < N → f u = g u) → sumUpTo f N = sumUpTo g N := by
    intro f g N h
    induction N with
    | zero => rfl
    | succ N ih =>
      simp only [sumUpTo]
      rw [ih (fun u hu => h u (by omega)), h N (by omega)]
  induction L generalizing k with
  | zero =>
    cases k with
    | zero => simp [binom, List.range_succ, hammingWeight_zero]
    | succ k' => simp [binom, List.range_succ, hammingWeight_zero]
  | succ L ih =>
    cases k with
    | zero =>
      rw [hfilter_eq, Nat.pow_succ 2 L, Nat.mul_comm (2 ^ L) 2, hsum_double]
      have hc : sumUpTo (fun u =>
          (if decide (hammingWeight (2 * u) = 0) then 1 else 0) +
          (if decide (hammingWeight (2 * u + 1) = 0) then 1 else 0)) (2 ^ L) =
          sumUpTo (fun u => if decide (hammingWeight u = 0) then 1 else 0) (2 ^ L) := by
        apply hsum_congr
        intro u _
        rw [hammingWeight_two_mul, hammingWeight_two_mul_add_one]
        by_cases h0 : hammingWeight u = 0 <;> simp [h0]
      rw [hc, ← hfilter_eq, ih 0]
      simp [binom]
    | succ k' =>
      rw [hfilter_eq, Nat.pow_succ 2 L, Nat.mul_comm (2 ^ L) 2, hsum_double]
      have hc : sumUpTo (fun u =>
          (if decide (hammingWeight (2 * u) = k' + 1) then 1 else 0) +
          (if decide (hammingWeight (2 * u + 1) = k' + 1) then 1 else 0)) (2 ^ L) =
          sumUpTo (fun u =>
            (if decide (hammingWeight u = k' + 1) then 1 else 0) +
            (if decide (hammingWeight u = k') then 1 else 0)) (2 ^ L) := by
        apply hsum_congr
        intro u _
        rw [hammingWeight_two_mul, hammingWeight_two_mul_add_one]
        by_cases h1 : hammingWeight u = k' + 1 <;> by_cases h2 : hammingWeight u = k' <;>
          simp [h1, h2] <;> omega
      rw [hc, hsum_add, ← hfilter_eq, ← hfilter_eq, ih (k' + 1), ih k', binom]
      omega

private theorem hammingWeight_add_mul_pow2 (s b rest : Nat) (hb : b < 2 ^ s) :
    hammingWeight (b + 2 ^ s * rest) = hammingWeight b + hammingWeight rest := by
  induction s generalizing b with
  | zero =>
    have hb0 : b = 0 := by simp at hb; omega
    subst hb0
    simp [hammingWeight_zero]
  | succ s ih =>
    let q := b / 2
    have hdiv : q < 2 ^ s := by dsimp [q]; rw [Nat.pow_succ] at hb; omega
    have hih := ih q hdiv
    by_cases hmod : b % 2 = 0
    · have hb2 : b = 2 * q := by dsimp [q]; omega
      have heq : b + 2 ^ (s + 1) * rest = 2 * (q + 2 ^ s * rest) := by
        rw [hb2, Nat.pow_succ, Nat.mul_add]
        ac_rfl
      have hwb : hammingWeight b = hammingWeight q := by
        have h := hammingWeight_two_mul q; rwa [← hb2] at h
      rw [heq, hammingWeight_two_mul, hih, hwb]
    · have hb2 : b = 2 * q + 1 := by dsimp [q]; omega
      have heq : b + 2 ^ (s + 1) * rest = 2 * (q + 2 ^ s * rest) + 1 := by
        rw [hb2, Nat.pow_succ]
        have h1 : 2 * (q + 2 ^ s * rest) = 2 * q + 2 ^ s * 2 * rest := by
          rw [Nat.mul_add]; ac_rfl
        omega
      have hwb : hammingWeight b = hammingWeight q + 1 := by
        have h := hammingWeight_two_mul_add_one q; rwa [← hb2] at h
      rw [heq, hammingWeight_two_mul_add_one, hih, hwb]
      omega

private def heavyBlocksGen (r s : Nat) : Nat → List Nat
  | 0 => [0]
  | q + 1 => ((HeavyWords s r).map (fun b => (heavyBlocksGen r s q).map (fun rest => b + 2 ^ s * rest))).flatten

private theorem heavyBlocksGen_spec (r s q : Nat) :
    (heavyBlocksGen r s q).length = (HeavyWords s r).length ^ q ∧
    (heavyBlocksGen r s q).Nodup ∧
    (∀ w ∈ heavyBlocksGen r s q, w ∈ HeavyWords (s * q) (r * q)) := by
  induction q with
  | zero =>
    refine ⟨by simp [heavyBlocksGen], by simp [heavyBlocksGen], ?_⟩
    intro w hw
    simp only [heavyBlocksGen, List.mem_singleton] at hw
    subst hw
    rw [mem_heavyWords_iff_s5c2]
    simp [hammingWeight_zero]
  | succ q ih =>
    rcases ih with ⟨hlen, hnd, hmem⟩
    have hhw_nd : (HeavyWords s r).Nodup :=
      nodup_filter_s5c2 _ (List.nodup_range (n := 2 ^ s))
    have hlen_map : ∀ b ∈ HeavyWords s r,
        ((heavyBlocksGen r s q).map (fun rest => b + 2 ^ s * rest)).length =
          (HeavyWords s r).length ^ q := by
      intro b _
      rw [List.length_map, hlen]
    have hlen' : (heavyBlocksGen r s (q + 1)).length = (HeavyWords s r).length ^ (q + 1) := by
      simp only [heavyBlocksGen]
      rw [length_flatten_map_const_s5c2 _ _ _ hlen_map, Nat.pow_succ, Nat.mul_comm]
    have hnd_in : ∀ b ∈ HeavyWords s r,
        ((heavyBlocksGen r s q).map (fun rest => b + 2 ^ s * rest)).Nodup := by
      intro b _
      apply nodup_map_of_inj_on_s5c2 (fun rest => b + 2 ^ s * rest) hnd
      intro x _ y _ hxy
      have hpow : 0 < 2 ^ s := Nat.pow_pos (by decide)
      have : 2 ^ s * x = 2 ^ s * y := by omega
      exact Nat.eq_of_mul_eq_mul_left hpow this
    have hdisj : ∀ b₁ b₂ : Nat, b₁ ∈ HeavyWords s r → b₂ ∈ HeavyWords s r → b₁ ≠ b₂ →
        ∀ z : Nat,
          z ∈ (heavyBlocksGen r s q).map (fun rest => b₁ + 2 ^ s * rest) →
          z ∉ (heavyBlocksGen r s q).map (fun rest => b₂ + 2 ^ s * rest) := by
      intro b₁ b₂ hb1 hb2 hne z hz1 hz2
      rw [mem_heavyWords_iff_s5c2] at hb1 hb2
      rcases List.mem_map.mp hz1 with ⟨r₁, _, rfl⟩
      rcases List.mem_map.mp hz2 with ⟨r₂, _, heq⟩
      have h1 : (b₁ + 2 ^ s * r₁) % 2 ^ s = b₁ := by
        rw [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb1.1]
      have h2 : (b₂ + 2 ^ s * r₂) % 2 ^ s = b₂ := by
        rw [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb2.1]
      have hb_eq : b₁ = b₂ := by rw [← h1, ← h2, heq]
      exact hne hb_eq
    have hnd' : (heavyBlocksGen r s (q + 1)).Nodup := by
      simp only [heavyBlocksGen]
      exact nodup_flatten_map_s5c2 _ hhw_nd hnd_in hdisj
    have hmem' : ∀ w ∈ heavyBlocksGen r s (q + 1), w ∈ HeavyWords (s * (q + 1)) (r * (q + 1)) := by
      intro w hw
      simp only [heavyBlocksGen, List.mem_flatten] at hw
      rcases hw with ⟨l, hl, hwl⟩
      rcases List.mem_map.mp hl with ⟨b, hb, rfl⟩
      rcases List.mem_map.mp hwl with ⟨rest, hrest, rfl⟩
      rw [mem_heavyWords_iff_s5c2] at hb
      have hrest' := (mem_heavyWords_iff_s5c2 (s * q) (r * q) rest).mp (hmem rest hrest)
      rw [mem_heavyWords_iff_s5c2]
      refine ⟨?_, ?_⟩
      · have hsq : s * (q + 1) = s + s * q := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
        rw [hsq, Nat.pow_add 2 s (s * q)]
        have h1 : b + 2 ^ s * rest ≤ (2 ^ s - 1) + 2 ^ s * (2 ^ (s * q) - 1) := by
          have : 2 ^ s * rest ≤ 2 ^ s * (2 ^ (s * q) - 1) :=
            Nat.mul_le_mul_left (2 ^ s) (by omega)
          omega
        have h2 : (2 ^ s - 1) + 2 ^ s * (2 ^ (s * q) - 1) < 2 ^ s * 2 ^ (s * q) := by
          have hpos1 : 1 ≤ 2 ^ s := Nat.pow_pos (by decide)
          have hpos2 : 1 ≤ 2 ^ (s * q) := Nat.pow_pos (by decide)
          rw [Nat.mul_sub_left_distrib, Nat.mul_one]
          have : 2 ^ s ≤ 2 ^ s * 2 ^ (s * q) := Nat.le_mul_of_pos_right _ hpos2
          omega
        exact Nat.lt_of_le_of_lt h1 h2
      · rw [hammingWeight_add_mul_pow2 s b rest hb.1, Nat.mul_add, Nat.mul_one]
        omega
    exact ⟨hlen', hnd', hmem'⟩

/-- **S5-C2a.2a (General `(r/s)` Exact Pure-`Nat` Binomial Lower Bound)**:
    For all `1 ≤ r`, `r < s`, and `q : Nat`:
    1. `(HeavyWords s r).length ^ q ≤ (HeavyWords (s * q) (r * q)).length`.
    2. `(s ^ s) ^ q ≤ (s * q + 1) * ((s - r) ^ (s - r) * r ^ r) ^ q * (HeavyWords (s * q) (r * q)).length`. -/
theorem heavyWords_general_binomial_lower_bound (r s q : Nat) (hr : 1 ≤ r) (hrs : r < s) :
    (HeavyWords s r).length ^ q ≤ (HeavyWords (s * q) (r * q)).length ∧
    (s ^ s) ^ q ≤ (s * q + 1) * ((s - r) ^ (s - r) * r ^ r) ^ q * (HeavyWords (s * q) (r * q)).length := by
  have hblk := heavyBlocksGen_spec r s q
  have hpart1 : (HeavyWords s r).length ^ q ≤ (HeavyWords (s * q) (r * q)).length := by
    rw [← hblk.1]
    exact nodup_subset_length_le_s5c2 (heavyBlocksGen r s q) (HeavyWords (s * q) (r * q))
      hblk.2.1 hblk.2.2
  refine ⟨hpart1, ?_⟩
  let L := s * q
  let k0 := r * q
  let a := s - r
  let b := r
  let T : Nat → Nat := fun k => binom L k * a ^ (L - k) * b ^ k
  have hab : a + b = s := by dsimp [a, b]; omega
  have ha_pos : 1 ≤ a := by dsimp [a]; omega
  have hb_pos : 1 ≤ b := hr
  have hk0_le : k0 ≤ L := Nat.mul_le_mul_right q (by omega)
  have hstep_up : ∀ k : Nat, k < k0 → T k ≤ T (k + 1) := by
    intro k hlt
    have hL_lt : k < L := by omega
    have hmul_eq : (k + 1) * a * T (k + 1) = (L - k) * b * T k := by
      have hsub : L - k = (L - (k + 1)) + 1 := by omega
      have h1 : (k + 1) * a * T (k + 1) =
          ((k + 1) * binom L (k + 1)) * a ^ (L - (k + 1) + 1) * b ^ (k + 1) := by
        dsimp [T]
        rw [Nat.pow_succ a (L - (k + 1))]
        ac_rfl
      have h2 : (L - k) * b * T k =
          ((L - k) * binom L k) * a ^ (L - k) * b ^ (k + 1) := by
        dsimp [T]
        rw [Nat.pow_succ b k]
        ac_rfl
      rw [h1, h2, ← hsub, binom_step]
    have hcmp : (k + 1) * a ≤ (L - k) * b := by
      have h1 : k + 1 ≤ r * q := hlt
      have h2 : (k + 1) * (s - r) ≤ r * q * (s - r) := Nat.mul_le_mul_right (s - r) h1
      have h3 : (s * q - r * q) * r = r * q * (s - r) := by
        rw [← Nat.mul_sub_right_distrib]; ac_rfl
      have h4 : (s * q - r * q) * r ≤ (s * q - k) * r :=
        Nat.mul_le_mul_right r (by dsimp [k0] at hlt; omega)
      dsimp [a, b, L]; omega
    have hle : (k + 1) * a * T k ≤ (k + 1) * a * T (k + 1) := by
      rw [hmul_eq]
      exact Nat.mul_le_mul_right (T k) hcmp
    exact Nat.le_of_mul_le_mul_left hle (Nat.mul_pos (by omega) ha_pos)
  have hstep_dn : ∀ k : Nat, k0 ≤ k → k < L → T (k + 1) ≤ T k := by
    intro k hk hlt
    have hmul_eq : (k + 1) * a * T (k + 1) = (L - k) * b * T k := by
      have hsub : L - k = (L - (k + 1)) + 1 := by omega
      have h1 : (k + 1) * a * T (k + 1) =
          ((k + 1) * binom L (k + 1)) * a ^ (L - (k + 1) + 1) * b ^ (k + 1) := by
        dsimp [T]
        rw [Nat.pow_succ a (L - (k + 1))]
        ac_rfl
      have h2 : (L - k) * b * T k =
          ((L - k) * binom L k) * a ^ (L - k) * b ^ (k + 1) := by
        dsimp [T]
        rw [Nat.pow_succ b k]
        ac_rfl
      rw [h1, h2, ← hsub, binom_step]
    have hcmp : (L - k) * b ≤ (k + 1) * a := by
      have h1 : L - k ≤ s * q - r * q := by dsimp [L, k0] at hk ⊢; omega
      have h2 : (L - k) * r ≤ (s * q - r * q) * r := Nat.mul_le_mul_right r h1
      have h3 : (s * q - r * q) * r = r * q * (s - r) := by
        rw [← Nat.mul_sub_right_distrib]; ac_rfl
      have h4 : r * q * (s - r) ≤ (k + 1) * (s - r) :=
        Nat.mul_le_mul_right (s - r) (by dsimp [k0] at hk; omega)
      dsimp [a, b]; omega
    have hle : (k + 1) * a * T (k + 1) ≤ (k + 1) * a * T k := by
      rw [hmul_eq]
      exact Nat.mul_le_mul_right (T k) hcmp
    exact Nat.le_of_mul_le_mul_left hle (Nat.mul_pos (by omega) ha_pos)
  have hmax : ∀ k : Nat, k ≤ L → T k ≤ T k0 := by
    intro k hkL
    rcases Nat.lt_or_ge k k0 with hlt | hge
    · have hdown : ∀ d : Nat, d ≤ k0 → T (k0 - d) ≤ T k0 := by
        intro d hd
        induction d with
        | zero => simp
        | succ d ihd =>
          have hst := hstep_up (k0 - (d + 1)) (by omega)
          have heq : k0 - (d + 1) + 1 = k0 - d := by omega
          rw [heq] at hst
          exact Nat.le_trans hst (ihd (by omega))
      have heq : k0 - (k0 - k) = k := by omega
      have h := hdown (k0 - k) (by omega)
      rwa [heq] at h
    · have hup : ∀ d : Nat, k0 + d ≤ L → T (k0 + d) ≤ T k0 := by
        intro d hd
        induction d with
        | zero => simp
        | succ d ihd =>
          have hst := hstep_dn (k0 + d) (by omega) (by omega)
          have heq : k0 + (d + 1) = k0 + d + 1 := by omega
          rw [heq]
          exact Nat.le_trans hst (ihd (by omega))
      have heq : k0 + (k - k0) = k := by omega
      have h := hup (k - k0) (by omega)
      rwa [heq] at h
  have hsum_le : sumUpTo T (L + 1) ≤ (L + 1) * T k0 := by
    have hgen : ∀ M : Nat, M ≤ L + 1 → sumUpTo T M ≤ M * T k0 := by
      intro M hML
      induction M with
      | zero => simp [sumUpTo]
      | succ M ihM =>
        simp only [sumUpTo]
        have hM := ihM (by omega)
        have hTM := hmax M (by omega)
        rw [Nat.add_mul, Nat.one_mul]
        omega
    exact hgen (L + 1) (Nat.le_refl _)
  have hss : (s ^ s) ^ q = (a + b) ^ L := by
    rw [hab, ← Nat.pow_mul s s q]
  rw [hss, ← binomial_theorem_sumUpTo a b L]
  have hbin_le : binom L k0 ≤ (HeavyWords L k0).length := by
    rw [← exactWeightWords_length_eq_binom L k0]
    let ex := (List.range (2 ^ L)).filter (fun w => decide (hammingWeight w = k0))
    have hex_nd : ex.Nodup := nodup_filter_s5c2 _ (List.nodup_range (n := 2 ^ L))
    have hex_sub : ∀ w ∈ ex, w ∈ HeavyWords L k0 := by
      intro w hw
      dsimp [ex] at hw
      rw [List.mem_filter, List.mem_range] at hw
      rw [mem_heavyWords_iff_s5c2]
      refine ⟨hw.1, ?_⟩
      have heq : hammingWeight w = k0 := by simpa using hw.2
      omega
    exact nodup_subset_length_le_s5c2 ex (HeavyWords L k0) hex_nd hex_sub
  have hT_eq : T k0 = binom L k0 * ((s - r) ^ (s - r) * r ^ r) ^ q := by
    dsimp [T, a, b, L, k0]
    have hsub : s * q - r * q = (s - r) * q := by rw [Nat.mul_sub_right_distrib]
    rw [hsub, Nat.mul_pow, ← Nat.pow_mul (s - r) (s - r) q, ← Nat.pow_mul r r q]
    ac_rfl
  have hfin : (L + 1) * T k0 ≤ (s * q + 1) * ((s - r) ^ (s - r) * r ^ r) ^ q * (HeavyWords L k0).length := by
    rw [hT_eq]
    have hm := Nat.mul_le_mul_left ((L + 1) * ((s - r) ^ (s - r) * r ^ r) ^ q) hbin_le
    have hL1 : (L + 1) * (binom L k0 * ((s - r) ^ (s - r) * r ^ r) ^ q) =
        (L + 1) * ((s - r) ^ (s - r) * r ^ r) ^ q * binom L k0 := by ac_rfl
    rw [hL1]
    exact hm
  exact Nat.le_trans hsum_le hfin

/-- **S5-C2a.2b (Single-Scale `HeavyWords` Incompressibility Meta-Theorem)**:
    1. Any `Nodup` single-scale filter `S` retaining all heavy words realized by `1 ≤ n < 2^(s*q)`
       satisfies `(HeavyWords (s * q) (r * q)).length ≤ S.length`.
    2. At `(r, s) = (5, 8)`, `93 ^ q ≤ S.length`, breaking `B ≥ 1` pigeonhole at every scale.
    3. For general `(r, s, B)` with `2 ^ s * ((s - r)^(s - r) * r^r)^(B + 1) < (s^s)^(B + 1)`,
       for all sufficiently large `q`, `2 ^ (s * q + 1) < ((HeavyWords (s * q) (r * q)).length + 1) ^ (B + 1)`. -/
theorem single_scale_heavyWords_incompressibility_barrier :
    (∀ (r s q : Nat) (S : List Nat), 1 ≤ r → r ≤ s → 1 ≤ q → S.Nodup →
      (∀ n : Nat, 1 ≤ n → n < 2 ^ (s * q) → r * q ≤ oddCount (s * q) n →
        bitPack (s * q) 0 n ∈ S) →
      (HeavyWords (s * q) (r * q)).length ≤ S.length) ∧
    (∀ (q B M₁ n : Nat) (S : List Nat), 1 ≤ q → 1 ≤ B → 1 ≤ M₁ → 1 ≤ n → S.Nodup →
      (∀ x : Nat, 1 ≤ x → x < 2 ^ (8 * q) → 5 * q ≤ oddCount (8 * q) x →
        bitPack (8 * q) 0 x ∈ S) →
      93 ^ q ≤ S.length ∧
      2 ^ (8 * q + 1) < (S.length + 1) ^ (B + 1) ∧
      (S.length + 1) ^ (B + 1) < M₁ * (S.length + 1) ^ B * (2 * n + S.length) ∧
      (2 ≤ B → 2 ^ (8 * q) < (S.length + 1) ^ B)) ∧
    (∀ r s B : Nat, 1 ≤ r → r < s →
      2 ^ s * ((s - r) ^ (s - r) * r ^ r) ^ (B + 1) < (s ^ s) ^ (B + 1) →
      ∃ q₀ : Nat, ∀ q : Nat, q₀ ≤ q →
        2 ^ (s * q + 1) < ((HeavyWords (s * q) (r * q)).length + 1) ^ (B + 1)) := by
  have hpart1 : ∀ (r s q : Nat) (S : List Nat), 1 ≤ r → r ≤ s → 1 ≤ q → S.Nodup →
      (∀ n : Nat, 1 ≤ n → n < 2 ^ (s * q) → r * q ≤ oddCount (s * q) n →
        bitPack (s * q) 0 n ∈ S) →
      (HeavyWords (s * q) (r * q)).length ≤ S.length := by
    intro r s q S hr hrs hq _ hcov
    have hhw_nd : (HeavyWords (s * q) (r * q)).Nodup :=
      nodup_filter_s5c2 _ (List.nodup_range (n := 2 ^ (s * q)))
    have hsub : ∀ w : Nat, w ∈ HeavyWords (s * q) (r * q) → w ∈ S := by
      intro w hw
      have h1sq : 1 ≤ r * q := Nat.mul_pos hr hq
      obtain ⟨n, hn1, hnlt, hbp⟩ := (bitPack_zero_bijection_lt_pow2 (s * q)).2.2.2.2 (r * q) w h1sq hw
      have hw_spec := (mem_heavyWords_iff_s5c2 (s * q) (r * q) w).mp hw
      have hoc : r * q ≤ oddCount (s * q) n := by
        have hwt := hammingWeight_bitPack_eq_oddCount (s * q) 0 n
        simp only [iterT] at hwt
        rw [hbp] at hwt
        omega
      rw [← hbp]
      exact hcov n hn1 hnlt hoc
    exact nodup_subset_length_le_s5c2 (HeavyWords (s * q) (r * q)) S hhw_nd hsub
  refine ⟨hpart1, ?_, ?_⟩
  · intro q B M₁ n S hq hB hM1 hn hS_nd hcov
    have hP_le : (HeavyWords (8 * q) (5 * q)).length ≤ S.length :=
      hpart1 5 8 q S (by decide) (by decide) hq hS_nd hcov
    have hobs := poly_deviation_heavyWords_phase_transition_obstruction
    have h93 : 93 ^ q ≤ (HeavyWords (8 * q) (5 * q)).length := (hobs.2.2.1 q).2.1
    have h93S : 93 ^ q ≤ S.length := Nat.le_trans h93 hP_le
    refine ⟨h93S, ?_, ?_, ?_⟩
    · have h2lt := (hobs.2.2.2.1 q B M₁ n hq hB hM1 hn).1
      have hpow : ((HeavyWords (8 * q) (5 * q)).length + 1) ^ (B + 1) ≤ (S.length + 1) ^ (B + 1) :=
        Nat.pow_le_pow_left (by omega) (B + 1)
      exact Nat.lt_of_lt_of_le h2lt hpow
    · have hlt1 : S.length + 1 < 2 * n + S.length := by omega
      have hpos : 0 < (S.length + 1) ^ B := Nat.pow_pos (by omega)
      have hmul1 : (S.length + 1) ^ B * (S.length + 1) < (S.length + 1) ^ B * (2 * n + S.length) :=
        Nat.mul_lt_mul_of_pos_left hlt1 hpos
      have hmul2 : (S.length + 1) ^ B * (2 * n + S.length) ≤
          M₁ * (S.length + 1) ^ B * (2 * n + S.length) := by
        have h1 : 1 * ((S.length + 1) ^ B * (2 * n + S.length)) ≤
            M₁ * ((S.length + 1) ^ B * (2 * n + S.length)) := Nat.mul_le_mul_right _ hM1
        have hR : M₁ * ((S.length + 1) ^ B * (2 * n + S.length)) =
            M₁ * (S.length + 1) ^ B * (2 * n + S.length) := by ac_rfl
        omega
      rw [Nat.pow_succ (S.length + 1) B]
      exact Nat.lt_of_lt_of_le hmul1 hmul2
    · intro hB2
      have h2lt := hobs.2.2.2.2 q B hq hB2
      have hpow : ((HeavyWords (8 * q) (5 * q)).length + 1) ^ B ≤ (S.length + 1) ^ B :=
        Nat.pow_le_pow_left (by omega) B
      exact Nat.lt_of_lt_of_le h2lt hpow
  · intro r s B hr hrs hgap
    let A := (s - r) ^ (s - r) * r ^ r
    let C := 2 ^ s * A ^ (B + 1)
    let D := (s ^ s) ^ (B + 1)
    have hA_pos : 1 ≤ A := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    have hC_pos : 1 ≤ C := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hA_pos)
    have hCD : C + 1 ≤ D := hgap
    let m₀ := 2 * (2 * s * (B + 2) + 1) ^ (B + 1) * C ^ (B + 2) + 1
    refine ⟨(B + 2) * m₀, fun q hq_ge => ?_⟩
    let m := q / (B + 2)
    have hm_ge : m₀ ≤ m := by
      dsimp [m]
      have hdiv := Nat.div_add_mod q (B + 2)
      have hmod := Nat.mod_lt q (by omega : 0 < B + 2)
      by_cases hlt : q / (B + 2) < m₀
      · exfalso
        have hmul : (B + 2) * (q / (B + 2)) + (B + 2) ≤ (B + 2) * m₀ := by
          have := Nat.mul_le_mul_left (B + 2) (by omega : q / (B + 2) + 1 ≤ m₀)
          rw [Nat.mul_add, Nat.mul_one] at this
          exact this
        omega
      · omega
    have hm_pos : 1 ≤ m := by
      have hm₀_pos : 1 ≤ m₀ := by dsimp [m₀]; omega
      omega
    have hq_lt_2m : q < 2 * (B + 2) * m := by
      have hmod_lt : q % (B + 2) < B + 2 := Nat.mod_lt q (by omega)
      have hdiv : (B + 2) * m + q % (B + 2) = q := Nat.div_add_mod q (B + 2)
      have hBm : B + 2 ≤ (B + 2) * m := Nat.le_mul_of_pos_right _ hm_pos
      have h2Bm : (B + 2) * m + (B + 2) * m = 2 * (B + 2) * m := by
        rw [← Nat.two_mul, Nat.mul_assoc]
      omega
    have hsq1_le : s * q + 1 ≤ (2 * s * (B + 2) + 1) * m := by
      have h1 : s * q + 1 ≤ s * (2 * (B + 2) * m) + 1 := by
        have := Nat.mul_le_mul_left s (Nat.le_of_lt hq_lt_2m); omega
      have h2 : s * (2 * (B + 2) * m) + 1 ≤ (2 * s * (B + 2) + 1) * m := by
        have h3 : s * (2 * (B + 2) * m) = (2 * s * (B + 2)) * m := by ac_rfl
        rw [h3, Nat.add_mul, Nat.one_mul]
        omega
      exact Nat.le_trans h1 h2
    have hdom_m : 2 * (s * q + 1) ^ (B + 1) * C ^ (B + 2) < m ^ (B + 2) := by
      have hpow_sq := Nat.pow_le_pow_left hsq1_le (B + 1)
      rw [Nat.mul_pow] at hpow_sq
      have h1 : 2 * (s * q + 1) ^ (B + 1) * C ^ (B + 2) ≤
          2 * ((2 * s * (B + 2) + 1) ^ (B + 1) * m ^ (B + 1)) * C ^ (B + 2) := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hpow_sq)
      have h2 : 2 * ((2 * s * (B + 2) + 1) ^ (B + 1) * m ^ (B + 1)) * C ^ (B + 2) <
          m₀ * m ^ (B + 1) := by
        have hL : 2 * ((2 * s * (B + 2) + 1) ^ (B + 1) * m ^ (B + 1)) * C ^ (B + 2) =
            (2 * (2 * s * (B + 2) + 1) ^ (B + 1) * C ^ (B + 2)) * m ^ (B + 1) := by ac_rfl
        rw [hL]
        have hm0_lt : 2 * (2 * s * (B + 2) + 1) ^ (B + 1) * C ^ (B + 2) < m₀ := by
          dsimp [m₀]; omega
        exact Nat.mul_lt_mul_of_pos_right hm0_lt (Nat.pow_pos hm_pos)
      have h3 : m₀ * m ^ (B + 1) ≤ m ^ (B + 2) := by
        rw [Nat.pow_succ m (B + 1), Nat.mul_comm (m ^ (B + 1)) m]
        exact Nat.mul_le_mul_right _ hm_ge
      exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le h2 h3)
    have hC_dom : m ^ (B + 2) * C ^ q ≤ C ^ (B + 2) * D ^ q := by
      have hbase := Nat.pow_le_pow_left (pow_succ_linear_dominates C m) (B + 2)
      rw [Nat.mul_pow m (C ^ m) (B + 2), Nat.mul_pow C ((C + 1) ^ m) (B + 2),
        ← Nat.pow_mul C m (B + 2), ← Nat.pow_mul (C + 1) m (B + 2)] at hbase
      let rem := q - m * (B + 2)
      have hq_split : q = m * (B + 2) + rem := by
        dsimp [rem, m]
        have h := Nat.div_add_mod q (B + 2)
        rw [Nat.mul_comm] at h
        omega
      have hrem_le : C ^ rem ≤ (C + 1) ^ rem := Nat.pow_le_pow_left (by omega) rem
      have hmul := Nat.mul_le_mul hbase hrem_le
      have hL : (m ^ (B + 2) * C ^ (m * (B + 2))) * C ^ rem = m ^ (B + 2) * C ^ q := by
        rw [Nat.mul_assoc, ← Nat.pow_add C (m * (B + 2)) rem, ← hq_split]
      have hR : (C ^ (B + 2) * (C + 1) ^ (m * (B + 2))) * (C + 1) ^ rem =
          C ^ (B + 2) * (C + 1) ^ q := by
        rw [Nat.mul_assoc, ← Nat.pow_add (C + 1) (m * (B + 2)) rem, ← hq_split]
      have hCD_q : C ^ (B + 2) * (C + 1) ^ q ≤ C ^ (B + 2) * D ^ q :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hCD q)
      rw [hL, hR] at hmul
      exact Nat.le_trans hmul hCD_q
    have hpoly_lt : 2 * (s * q + 1) ^ (B + 1) * C ^ q < D ^ q := by
      have h1 : C ^ (B + 2) * (2 * (s * q + 1) ^ (B + 1) * C ^ q) < C ^ (B + 2) * D ^ q := by
        have hL : C ^ (B + 2) * (2 * (s * q + 1) ^ (B + 1) * C ^ q) =
            (2 * (s * q + 1) ^ (B + 1) * C ^ (B + 2)) * C ^ q := by ac_rfl
        rw [hL]
        exact Nat.lt_of_lt_of_le
          (Nat.mul_lt_mul_of_pos_right hdom_m (Nat.pow_pos hC_pos)) hC_dom
      exact Nat.lt_of_mul_lt_mul_left h1
    let P := (HeavyWords (s * q) (r * q)).length
    have hbin := (heavyWords_general_binomial_lower_bound r s q hr hrs).2
    have hbin_pow : D ^ q ≤ (s * q + 1) ^ (B + 1) * (A ^ (B + 1)) ^ q * P ^ (B + 1) := by
      have hp := Nat.pow_le_pow_left hbin (B + 1)
      rw [← Nat.pow_mul (s ^ s) q (B + 1), Nat.mul_comm q (B + 1), Nat.pow_mul (s ^ s) (B + 1) q] at hp
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul A q (B + 1), Nat.mul_comm q (B + 1),
        Nat.pow_mul A (B + 1) q] at hp
      exact hp
    have hC_split : 2 * (s * q + 1) ^ (B + 1) * C ^ q =
        2 ^ (s * q + 1) * ((s * q + 1) ^ (B + 1) * (A ^ (B + 1)) ^ q) := by
      dsimp [C]
      rw [Nat.mul_pow, ← Nat.pow_mul 2 s q, Nat.pow_succ 2 (s * q)]
      ac_rfl
    have hP_gt : 2 ^ (s * q + 1) < P ^ (B + 1) := by
      have hfull : 2 ^ (s * q + 1) * ((s * q + 1) ^ (B + 1) * (A ^ (B + 1)) ^ q) <
          P ^ (B + 1) * ((s * q + 1) ^ (B + 1) * (A ^ (B + 1)) ^ q) := by
        rw [← hC_split]
        have hR : P ^ (B + 1) * ((s * q + 1) ^ (B + 1) * (A ^ (B + 1)) ^ q) =
            (s * q + 1) ^ (B + 1) * (A ^ (B + 1)) ^ q * P ^ (B + 1) := by ac_rfl
        rw [hR]
        exact Nat.lt_of_lt_of_le hpoly_lt hbin_pow
      exact Nat.lt_of_mul_lt_mul_right hfull
    exact Nat.lt_of_lt_of_le hP_gt (Nat.pow_le_pow_left (by omega : P ≤ P + 1) (B + 1))

-- ============================================================================
-- Section 3: S5-C2b.1 — Multi-Scale `lowBandVisits` Distinctness & Excess
-- ============================================================================

/-- List of visit times `t < N` where the trajectory `iterT t n₀` lies in `< M`. -/
def lowBandVisits (n₀ M N : Nat) : List Nat :=
  (List.range N).filter (fun t => decide (iterT t n₀ < M))

/-- Count of visits `t < N` with `iterT t n₀ < M`. -/
def visitCount (n₀ M N : Nat) : Nat :=
  (lowBandVisits n₀ M N).length

/-- **S5-C2b.1 (Multi-Scale Low-Band Visit Distinctness & Zero-Surplus Contraction Excess)**:
    For every `1 ≤ n₀` and `1 ≤ M`:
    1. If `¬ EventuallyPeriodicParity n₀`, then any two distinct times `t₁ < t₂` with
       `iterT t₁ n₀ < M` and `iterT t₂ n₀ < M` have distinct `(len2 M)`-bit windows,
       so `∀ N : Nat, visitCount n₀ M N ≤ 2 ^ (len2 M)`.
    2. For every `q, N : Nat`, if `¬ EventuallyPeriodicParity n₀`, letting `V := lowBandVisits n₀ (2^(8*q)) N`
       and `Vc := V.filter (fun t => decide (oddCount (8*q) (iterT t n₀) < 5*q))`, we have
       `V.length ≤ (HeavyWords (8*q) (5*q)).length + Vc.length` and every `t ∈ Vc` satisfies
       exponential contraction `256^q * (iterT (t + 8*q) n₀ + 1) ≤ 243^q * (iterT t n₀ + 8^q)`. -/
theorem visits_distinct_bitPack_and_contraction_excess
    {n₀ M : Nat} (hn₀ : 1 ≤ n₀) (hM : 1 ≤ M) :
    (¬ EventuallyPeriodicParity n₀ →
      (∀ t₁ t₂ : Nat, t₁ < t₂ → iterT t₁ n₀ < M → iterT t₂ n₀ < M →
        bitPack (len2 M) t₁ n₀ ≠ bitPack (len2 M) t₂ n₀) ∧
      (∀ N : Nat, visitCount n₀ M N ≤ 2 ^ (len2 M))) ∧
    (∀ q N : Nat, ¬ EventuallyPeriodicParity n₀ →
      let V := lowBandVisits n₀ (2 ^ (8 * q)) N
      let Vc := V.filter (fun t => decide (oddCount (8 * q) (iterT t n₀) < 5 * q))
      V.length ≤ (HeavyWords (8 * q) (5 * q)).length + Vc.length ∧
      (∀ t ∈ Vc, oddCount (8 * q) (iterT t n₀) < 5 * q ∧
        256 ^ q * (iterT (t + 8 * q) n₀ + 1) ≤ 243 ^ q * (iterT t n₀ + 8 ^ q))) := by
  have hM_lt : M < 2 ^ len2 M := (pow2_len2_bounds hM).2.2
  refine ⟨fun haper => ?_, fun q N haper => ?_⟩
  · have hdist : ∀ t₁ t₂ : Nat, t₁ < t₂ → iterT t₁ n₀ < M → iterT t₂ n₀ < M →
        bitPack (len2 M) t₁ n₀ ≠ bitPack (len2 M) t₂ n₀ := by
      intro t₁ t₂ ht12 ht1 ht2 hpack
      apply haper
      have heq : iterT t₂ n₀ = iterT t₁ n₀ :=
        iterT_eq_of_parity_window_two_s5c2 (Nat.lt_trans ht1 hM_lt) (Nat.lt_trans ht2 hM_lt)
          (bitPack_eq_imp_parity_eq_two_s5c2 (len2 M) t₁ n₀ t₂ n₀ hpack)
      have hp_eq : t₁ + (t₂ - t₁) = t₂ := by omega
      exact (evPer_parity_iff_evPer_orbit n₀).mpr ⟨t₁, t₂ - t₁, by omega, by rw [hp_eq]; exact heq⟩
    refine ⟨hdist, fun N => ?_⟩
    let V := lowBandVisits n₀ M N
    have hV_nd : V.Nodup := nodup_filter_s5c2 _ (List.nodup_range (n := N))
    let mapped := V.map (fun t => bitPack (len2 M) t n₀)
    have hmap_nd : mapped.Nodup := by
      apply nodup_map_of_inj_on_s5c2 (fun t => bitPack (len2 M) t n₀) hV_nd
      intro t₁ ht₁ t₂ ht₂ hpack
      dsimp [V, lowBandVisits] at ht₁ ht₂
      rw [List.mem_filter] at ht₁ ht₂
      have h1 : iterT t₁ n₀ < M := by simpa using ht₁.2
      have h2 : iterT t₂ n₀ < M := by simpa using ht₂.2
      rcases Nat.lt_trichotomy t₁ t₂ with hlt | rfl | hgt
      · exact False.elim (hdist t₁ t₂ hlt h1 h2 hpack)
      · rfl
      · exact False.elim (hdist t₂ t₁ hgt h2 h1 hpack.symm)
    have hmap_sub : ∀ w ∈ mapped, w ∈ List.range (2 ^ len2 M) := by
      intro w hw
      rcases List.mem_map.mp hw with ⟨t, _, rfl⟩
      rw [List.mem_range]
      exact bitPack_lt_pow2 (len2 M) t n₀
    have hle := nodup_subset_length_le_s5c2 mapped (List.range (2 ^ len2 M)) hmap_nd hmap_sub
    rw [List.length_map, List.length_range] at hle
    exact hle
  · let V := lowBandVisits n₀ (2 ^ (8 * q)) N
    let p : Nat → Bool := fun t => decide (oddCount (8 * q) (iterT t n₀) < 5 * q)
    let Vc := V.filter p
    let Vh := V.filter (fun t => !p t)
    have hsplit : Vc.length + Vh.length = V.length := by
      have h : ∀ xs : List Nat, (xs.filter p).length + (xs.filter (fun t => !p t)).length = xs.length := by
        intro xs
        induction xs with
        | nil => simp
        | cons x xs ih =>
          simp only [List.filter_cons, List.length_cons]
          cases hpx : p x <;> simp [hpx] <;> omega
      exact h V
    have hVh_nd : Vh.Nodup :=
      nodup_filter_s5c2 _ (nodup_filter_s5c2 _ (List.nodup_range (n := N)))
    have hdist_pow : ∀ t₁ t₂ : Nat, t₁ < t₂ → iterT t₁ n₀ < 2 ^ (8 * q) →
        iterT t₂ n₀ < 2 ^ (8 * q) → bitPack (8 * q) t₁ n₀ ≠ bitPack (8 * q) t₂ n₀ := by
      intro t₁ t₂ ht12 ht1 ht2 hpack
      apply haper
      have heq : iterT t₂ n₀ = iterT t₁ n₀ :=
        iterT_eq_of_parity_window_two_s5c2 ht1 ht2
          (bitPack_eq_imp_parity_eq_two_s5c2 (8 * q) t₁ n₀ t₂ n₀ hpack)
      have hp_eq : t₁ + (t₂ - t₁) = t₂ := by omega
      exact (evPer_parity_iff_evPer_orbit n₀).mpr ⟨t₁, t₂ - t₁, by omega, by rw [hp_eq]; exact heq⟩
    let mapped := Vh.map (fun t => bitPack (8 * q) t n₀)
    have hmap_nd : mapped.Nodup := by
      apply nodup_map_of_inj_on_s5c2 (fun t => bitPack (8 * q) t n₀) hVh_nd
      intro t₁ ht₁ t₂ ht₂ hpack
      dsimp [Vh, V, lowBandVisits] at ht₁ ht₂
      rw [List.mem_filter, List.mem_filter] at ht₁ ht₂
      have h1 : iterT t₁ n₀ < 2 ^ (8 * q) := by simpa using ht₁.1.2
      have h2 : iterT t₂ n₀ < 2 ^ (8 * q) := by simpa using ht₂.1.2
      rcases Nat.lt_trichotomy t₁ t₂ with hlt | rfl | hgt
      · exact False.elim (hdist_pow t₁ t₂ hlt h1 h2 hpack)
      · rfl
      · exact False.elim (hdist_pow t₂ t₁ hgt h2 h1 hpack.symm)
    have hmap_sub : ∀ w ∈ mapped, w ∈ HeavyWords (8 * q) (5 * q) := by
      intro w hw
      rcases List.mem_map.mp hw with ⟨t, ht, rfl⟩
      dsimp [Vh] at ht
      rw [List.mem_filter] at ht
      have hpf : p t = false := by simpa using ht.2
      have hoc_ge : 5 * q ≤ oddCount (8 * q) (iterT t n₀) := by
        dsimp [p] at hpf
        by_cases hlt : oddCount (8 * q) (iterT t n₀) < 5 * q
        · have ht_true : decide (oddCount (8 * q) (iterT t n₀) < 5 * q) = true := decide_eq_true hlt
          rw [ht_true] at hpf
          contradiction
        · omega
      rw [mem_heavyWords_iff_s5c2]
      refine ⟨bitPack_lt_pow2 (8 * q) t n₀, ?_⟩
      rw [hammingWeight_bitPack_eq_oddCount]
      exact hoc_ge
    have hVh_le : Vh.length ≤ (HeavyWords (8 * q) (5 * q)).length := by
      have hle := nodup_subset_length_le_s5c2 mapped (HeavyWords (8 * q) (5 * q)) hmap_nd hmap_sub
      rwa [List.length_map] at hle
    have hlen_V : V.length ≤ (HeavyWords (8 * q) (5 * q)).length + Vc.length := by
      omega
    refine ⟨hlen_V, fun t ht => ?_⟩
    have ht_filt : t ∈ V.filter p := ht
    rw [List.mem_filter] at ht_filt
    have hoc_lt : oddCount (8 * q) (iterT t n₀) < 5 * q := by simpa [p] using ht_filt.2
    refine ⟨hoc_lt, ?_⟩
    let S := oddCount (8 * q) (iterT t n₀)
    have hS_le : S ≤ 5 * q := by dsimp [S]; omega
    have henv := (iterT_sharp_pow32_envelope (8 * q) (iterT_pos t hn₀)).2.1
    have hstep_eq : iterT (8 * q) (iterT t n₀) = iterT (t + 8 * q) n₀ := by
      rw [← iterT_add t (8 * q) n₀]
    rw [hstep_eq] at henv
    have h256 : 2 ^ (8 * q) = 256 ^ q := by
      have h : 2 ^ 8 = 256 := by decide
      rw [Nat.pow_mul, h]
    have h243 : 3 ^ (5 * q) = 243 ^ q := by
      have h : 3 ^ 5 = 243 := by decide
      rw [Nat.pow_mul, h]
    have h8 : 2 ^ (3 * q) = 8 ^ q := by
      have h : 2 ^ 3 = 8 := by decide
      rw [Nat.pow_mul, h]
    have h3S_le : 3 ^ S ≤ 243 ^ q := by
      rw [← h243]
      exact Nat.pow_le_pow_right (by decide : 0 < 3) hS_le
    have hcorr_le : 3 ^ S * 2 ^ (8 * q - S) ≤ 243 ^ q * 8 ^ q := by
      have hexp : 8 * q - S = (5 * q - S) + 3 * q := by omega
      rw [hexp, Nat.pow_add 2 (5 * q - S) (3 * q), h8]
      have h2le3 : 2 ^ (5 * q - S) ≤ 3 ^ (5 * q - S) :=
        Nat.pow_le_pow_left (by decide : 2 ≤ 3) _
      have hmul : 3 ^ S * (2 ^ (5 * q - S) * 8 ^ q) ≤ 3 ^ S * (3 ^ (5 * q - S) * 8 ^ q) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2le3)
      have hR : 3 ^ S * (3 ^ (5 * q - S) * 8 ^ q) = 243 ^ q * 8 ^ q := by
        have hadd : S + (5 * q - S) = 5 * q := by omega
        rw [← Nat.mul_assoc, ← Nat.pow_add 3 S (5 * q - S), hadd, h243]
      exact Nat.le_trans hmul (by rw [hR]; exact Nat.le_refl _)
    rw [← h256]
    calc 2 ^ (8 * q) * (iterT (t + 8 * q) n₀ + 1)
        ≤ 3 ^ S * (iterT t n₀ + 2 ^ (8 * q - S)) := henv
      _ = 3 ^ S * iterT t n₀ + 3 ^ S * 2 ^ (8 * q - S) := Nat.mul_add _ _ _
      _ ≤ 243 ^ q * iterT t n₀ + 243 ^ q * 8 ^ q :=
          Nat.add_le_add (Nat.mul_le_mul_right _ h3S_le) hcorr_le
      _ = 243 ^ q * (iterT t n₀ + 8 ^ q) := (Nat.mul_add _ _ _).symm

-- ============================================================================
-- Section 4: S5-C2b.2 — `B ≥ 1` Visit Cap, Revisit Closure & Tower Lock
-- ============================================================================

/-- **Pure-`Nat` Step Lemma (`q → q + 1`) for `S5-C2b.2` Part 1**:
    Whenever `1 ≤ q` and `42 * B₂ ≤ q`, we have
    `243 * (8 * (q + 1) + 1) ^ B₂ ≤ 256 * (8 * q + 1) ^ B₂`. -/
theorem polylog_threshold_step_mono {q B₂ : Nat}
    (hq : 1 ≤ q) (h42 : 42 * B₂ ≤ q) :
    243 * (8 * (q + 1) + 1) ^ B₂ ≤ 256 * (8 * q + 1) ^ B₂ := by
  have hB2_le : B₂ ≤ q := by omega
  have hdiff_pos : 0 < q - B₂ := by omega
  have hbern := nat_pow_add_one_mul_sub_le q B₂ hB2_le
  have h1 : 243 * (q + 1) ^ B₂ * (q - B₂) ≤ (243 * q) * q ^ B₂ := by
    calc 243 * (q + 1) ^ B₂ * (q - B₂)
        = 243 * ((q + 1) ^ B₂ * (q - B₂)) := by ac_rfl
      _ ≤ 243 * q ^ (B₂ + 1) := Nat.mul_le_mul_left 243 hbern
      _ = (243 * q) * q ^ B₂ := by rw [Nat.pow_succ q B₂]; ac_rfl
  have h243_le : 243 * q ≤ 256 * (q - B₂) := by
    rw [Nat.mul_sub_left_distrib]
    have h256B : 256 * B₂ ≤ 13 * q := by omega
    omega
  have h2 : (243 * q) * q ^ B₂ ≤ (256 * q ^ B₂) * (q - B₂) := by
    calc (243 * q) * q ^ B₂
        ≤ 256 * (q - B₂) * q ^ B₂ := Nat.mul_le_mul_right (q ^ B₂) h243_le
      _ = (256 * q ^ B₂) * (q - B₂) := by ac_rfl
  have hqB : 243 * (q + 1) ^ B₂ ≤ 256 * q ^ B₂ :=
    le_of_mul_le_mul_right_s5c2 (Nat.le_trans h1 h2) hdiff_pos
  have hlin : (8 * (q + 1) + 1) * q ≤ (8 * q + 1) * (q + 1) := by
    calc (8 * (q + 1) + 1) * q
        = (8 * q + 8 + 1) * q := by rw [Nat.mul_add, Nat.mul_one]
      _ = 8 * q * q + 9 * q := by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      _ ≤ 8 * q * q + 9 * q + 1 := by omega
      _ = (8 * q + 1) * (q + 1) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]; omega
  have hpow := Nat.pow_le_pow_left hlin B₂
  rw [Nat.mul_pow, Nat.mul_pow] at hpow
  have h3 : 243 * (8 * (q + 1) + 1) ^ B₂ * q ^ B₂ ≤
      (256 * (8 * q + 1) ^ B₂) * q ^ B₂ := by
    calc 243 * (8 * (q + 1) + 1) ^ B₂ * q ^ B₂
        = 243 * ((8 * (q + 1) + 1) ^ B₂ * q ^ B₂) := by ac_rfl
      _ ≤ 243 * ((8 * q + 1) ^ B₂ * (q + 1) ^ B₂) := Nat.mul_le_mul_left 243 hpow
      _ = (8 * q + 1) ^ B₂ * (243 * (q + 1) ^ B₂) := by ac_rfl
      _ ≤ (8 * q + 1) ^ B₂ * (256 * q ^ B₂) := Nat.mul_le_mul_left _ hqB
      _ = (256 * (8 * q + 1) ^ B₂) * q ^ B₂ := by ac_rfl
  exact le_of_mul_le_mul_right_s5c2 h3 (Nat.pow_pos hq)

private theorem pow2_mul_pow243_le_pow256_s5c2 (r : Nat) :
    2 ^ r * 243 ^ (14 * r) ≤ 256 ^ (14 * r) := by
  have hbase : 2 * 243 ^ 14 ≤ 256 ^ 14 := by
    have h7 : 10 * 243 ^ 7 ≤ 7 * 256 ^ 7 := by decide
    have hsq : (10 * 243 ^ 7) * (10 * 243 ^ 7) ≤ (7 * 256 ^ 7) * (7 * 256 ^ 7) :=
      Nat.mul_le_mul h7 h7
    have h100 : 100 * 243 ^ 14 = (10 * 243 ^ 7) * (10 * 243 ^ 7) := by
      change (10 * 10) * 243 ^ (7 + 7) = (10 * 243 ^ 7) * (10 * 243 ^ 7)
      rw [Nat.pow_add]
    have h49 : 49 * 256 ^ 14 = (7 * 256 ^ 7) * (7 * 256 ^ 7) := by
      change (7 * 7) * 256 ^ (7 + 7) = (7 * 256 ^ 7) * (7 * 256 ^ 7)
      rw [Nat.pow_add]
    rw [← h100, ← h49] at hsq
    have h2 : 2 * 243 ^ 14 ≤ 100 * 243 ^ 14 := Nat.mul_le_mul_right _ (by decide)
    have hdiv : 2 * 243 ^ 14 ≤ 49 * 256 ^ 14 := Nat.le_trans h2 hsq
    omega
  have hpow := Nat.pow_le_pow_left hbase r
  rw [Nat.mul_pow, ← Nat.pow_mul 243 14 r, ← Nat.pow_mul 256 14 r] at hpow
  exact hpow

private theorem polylogR0_lower_bound_base (M₂ B₂ : Nat) (hM2 : 1 ≤ M₂) :
    let r₀ := polylogR0 1 1 M₂ 0 B₂
    let q₀ := 14 * r₀
    14 ≤ q₀ ∧ 42 * B₂ ≤ q₀ ∧ M₂ * (8 * q₀ + 1) ^ B₂ * 243 ^ q₀ ≤ 256 ^ q₀ := by
  let M := max 1 M₂
  let B := max 0 B₂
  let r₁ := max 1 (3 * B)
  let A := 2 * 1 * M * (112 * r₁ + 1) ^ B
  let s := len2 A
  let r₀ := r₁ + 3 * s
  let q₀ := 14 * r₀
  have hr1_pos : 1 ≤ r₁ := Nat.le_max_left 1 (3 * B)
  have h3B_le : 3 * B ≤ r₁ := Nat.le_max_right 1 (3 * B)
  have hA_pos : 1 ≤ A := by
    have hpow : 1 ≤ (112 * r₁ + 1) ^ B := Nat.pow_pos (by omega)
    dsimp [A, M]
    exact Nat.mul_pos (by omega) hpow
  have hA_lt : A < 2 ^ s := (pow2_len2_bounds hA_pos).2.2
  have hstep1 : ∀ r : Nat, 1 ≤ r → 3 * B ≤ r →
      2 * (112 * (r + 1) + 1) ^ B ≤ 3 * (112 * r + 1) ^ B := by
    intro r hr h3B
    have hlin : (112 * (r + 1) + 1) * r ≤ (112 * r + 1) * (r + 1) := by
      calc (112 * (r + 1) + 1) * r
          = (112 * r + 112 + 1) * r := by rw [Nat.mul_add, Nat.mul_one]
        _ = (112 * r) * r + 113 * r := by
            rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
        _ ≤ (112 * r) * r + 113 * r + 1 := by omega
        _ = (112 * r + 1) * (r + 1) := by
            rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]; omega
    have hpow := Nat.pow_le_pow_left hlin B
    rw [Nat.mul_pow, Nat.mul_pow] at hpow
    have htwo := two_mul_pow_add_one_le_three_mul_pow r B hr h3B
    have hm1 : 2 * (112 * (r + 1) + 1) ^ B * r ^ B ≤
        (112 * r + 1) ^ B * (2 * (r + 1) ^ B) := by
      have hL : 2 * (112 * (r + 1) + 1) ^ B * r ^ B =
          2 * ((112 * (r + 1) + 1) ^ B * r ^ B) := by ac_rfl
      have hR : (112 * r + 1) ^ B * (2 * (r + 1) ^ B) =
          2 * ((112 * r + 1) ^ B * (r + 1) ^ B) := by ac_rfl
      rw [hL, hR]
      exact Nat.mul_le_mul_left 2 hpow
    have hm2 : (112 * r + 1) ^ B * (2 * (r + 1) ^ B) ≤
        (112 * r + 1) ^ B * (3 * r ^ B) := Nat.mul_le_mul_left _ htwo
    have hm3 : (112 * r + 1) ^ B * (3 * r ^ B) = (3 * (112 * r + 1) ^ B) * r ^ B := by ac_rfl
    exact le_of_mul_le_mul_right_s5c2 (Nat.le_trans hm1 (by rw [← hm3]; exact hm2)) (Nat.pow_pos hr)
  have hstep3 : ∀ r : Nat, 1 ≤ r → 3 * B ≤ r →
      8 * (112 * (r + 3) + 1) ^ B ≤ 27 * (112 * r + 1) ^ B := by
    intro r hr h3B
    let x₀ := (112 * r + 1) ^ B
    let x₁ := (112 * (r + 1) + 1) ^ B
    let x₂ := (112 * (r + 2) + 1) ^ B
    let x₃ := (112 * (r + 3) + 1) ^ B
    have h1 : 2 * x₃ ≤ 3 * x₂ := by
      have heq : r + 3 = (r + 2) + 1 := by omega
      dsimp [x₃, x₂]; rw [heq]; exact hstep1 (r + 2) (by omega) (by omega)
    have h2 : 2 * x₂ ≤ 3 * x₁ := by
      have heq : r + 2 = (r + 1) + 1 := by omega
      dsimp [x₂, x₁]; rw [heq]; exact hstep1 (r + 1) (by omega) (by omega)
    have h3 : 2 * x₁ ≤ 3 * x₀ := hstep1 r hr h3B
    change 8 * x₃ ≤ 27 * x₀
    omega
  have hind : ∀ t : Nat, 8 ^ t * (112 * (r₁ + 3 * t) + 1) ^ B ≤ 27 ^ t * (112 * r₁ + 1) ^ B := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hst := hstep3 (r₁ + 3 * t) (by omega) (by omega)
      have heq : r₁ + 3 * (t + 1) = (r₁ + 3 * t) + 3 := by omega
      rw [heq, Nat.pow_succ 8 t]
      have hL : 8 ^ t * 8 * (112 * (r₁ + 3 * t + 3) + 1) ^ B =
          8 ^ t * (8 * (112 * (r₁ + 3 * t + 3) + 1) ^ B) := by ac_rfl
      have hm1 : 8 ^ t * (8 * (112 * (r₁ + 3 * t + 3) + 1) ^ B) ≤
          8 ^ t * (27 * (112 * (r₁ + 3 * t) + 1) ^ B) := Nat.mul_le_mul_left (8 ^ t) hst
      have hM : 8 ^ t * (27 * (112 * (r₁ + 3 * t) + 1) ^ B) =
          27 * (8 ^ t * (112 * (r₁ + 3 * t) + 1) ^ B) := by ac_rfl
      have hm2 : 27 * (8 ^ t * (112 * (r₁ + 3 * t) + 1) ^ B) ≤
          27 * (27 ^ t * (112 * r₁ + 1) ^ B) := Nat.mul_le_mul_left 27 ih
      have hR : 27 * (27 ^ t * (112 * r₁ + 1) ^ B) = 27 ^ (t + 1) * (112 * r₁ + 1) ^ B := by
        rw [Nat.pow_succ 27 t]; ac_rfl
      rw [hL]
      exact Nat.le_trans hm1 (by rw [hM]; exact Nat.le_trans hm2 (by rw [hR]; exact Nat.le_refl _))
  have hmaster : 2 * 1 * M * (112 * r₀ + 1) ^ B < 2 ^ r₀ := by
    have h8s := Nat.mul_le_mul_left (2 * 1 * M) (hind s)
    have hL : 2 * 1 * M * (8 ^ s * (112 * r₀ + 1) ^ B) =
        8 ^ s * (2 * 1 * M * (112 * r₀ + 1) ^ B) := by dsimp [r₀]; ac_rfl
    have hR : 2 * 1 * M * (27 ^ s * (112 * r₁ + 1) ^ B) = 27 ^ s * A := by dsimp [A]; ac_rfl
    have hlt27 : 27 ^ s * A < 27 ^ s * 2 ^ s :=
      Nat.mul_lt_mul_of_pos_left hA_lt (Nat.pow_pos (by decide))
    have h54 : 27 ^ s * 2 ^ s ≤ 64 ^ s := by
      rw [← Nat.mul_pow 27 2 s]
      exact Nat.pow_le_pow_left (by decide : 27 * 2 ≤ 64) s
    have h64 : 64 ^ s ≤ 8 ^ s * 2 ^ r₀ := by
      have h64_eq : 64 ^ s = 8 ^ s * 2 ^ (3 * s) := by
        have h64_8 : (64 : Nat) = 8 * 2 ^ 3 := by decide
        rw [h64_8, Nat.mul_pow, ← Nat.pow_mul 2 3 s]
      have hpow_r0 : 2 ^ (3 * s) ≤ 2 ^ r₀ :=
        Nat.pow_le_pow_right (by decide) (by dsimp [r₀]; omega)
      rw [h64_eq]
      exact Nat.mul_le_mul_left (8 ^ s) hpow_r0
    have hfull : 8 ^ s * (2 * 1 * M * (112 * r₀ + 1) ^ B) < 8 ^ s * 2 ^ r₀ := by
      rw [← hL]
      exact Nat.lt_of_le_of_lt (by rw [← hR]; exact h8s) (Nat.lt_of_lt_of_le hlt27 (Nat.le_trans h54 h64))
    exact Nat.lt_of_mul_lt_mul_left hfull
  have hr0_eq : polylogR0 1 1 M₂ 0 B₂ = r₀ := rfl
  rw [hr0_eq]
  refine ⟨by dsimp [q₀, r₀]; omega, by dsimp [q₀, r₀, B] at h3B_le ⊢; omega, ?_⟩
  have h8q_eq : 8 * q₀ + 1 = 112 * r₀ + 1 := by dsimp [q₀]; omega
  have hM2_le : M₂ * (8 * q₀ + 1) ^ B₂ ≤ 2 ^ r₀ := by
    rw [h8q_eq]
    have h1 : M₂ * (112 * r₀ + 1) ^ B₂ ≤ 2 * 1 * M * (112 * r₀ + 1) ^ B := by
      have hB_eq : B = B₂ := by dsimp [B]; omega
      have hM_le : M₂ ≤ M := Nat.le_max_right 1 M₂
      rw [hB_eq]
      have h2m : M₂ ≤ 2 * 1 * M := by omega
      exact Nat.mul_le_mul_right _ h2m
    exact Nat.le_of_lt (Nat.lt_of_le_of_lt h1 hmaster)
  exact Nat.le_trans (Nat.mul_le_mul_right (243 ^ q₀) hM2_le) (pow2_mul_pow243_le_pow256_s5c2 r₀)

private theorem visits_bound_of_lower_surplus {n₀ M₂ B₂ q N : Nat}
    (hn₀ : 1 ≤ n₀) (haper : ¬ EventuallyPeriodicParity n₀)
    (hlo : ∀ t m : Nat, 2 ^ m ≤ M₂ * (m + 1) ^ B₂ * 3 ^ oddCount m (iterT t n₀))
    (h243 : M₂ * (8 * q + 1) ^ B₂ * 243 ^ q ≤ 256 ^ q) :
    visitCount n₀ (2 ^ (8 * q)) N ≤ (HeavyWords (8 * q) (5 * q)).length := by
  have h2pow : 1 ≤ 2 ^ (8 * q) := Nat.pow_pos (by decide)
  have hv := (visits_distinct_bitPack_and_contraction_excess hn₀ h2pow).2 q N haper
  let V := lowBandVisits n₀ (2 ^ (8 * q)) N
  let Vc := V.filter (fun t => decide (oddCount (8 * q) (iterT t n₀) < 5 * q))
  have hVc_empty : Vc = [] := by
    cases hlist : Vc with
    | nil => rfl
    | cons t ts =>
      exfalso
      have ht_mem : t ∈ Vc := by rw [hlist]; exact List.mem_cons_self _ _
      have hoc_lt : oddCount (8 * q) (iterT t n₀) < 5 * q := (hv.2 t ht_mem).1
      have h3_lt : 3 ^ oddCount (8 * q) (iterT t n₀) < 243 ^ q := by
        have h243_eq : 243 ^ q = 3 ^ (5 * q) := by
          have h : 243 = 3 ^ 5 := by decide
          rw [h, ← Nat.pow_mul]
        rw [h243_eq]
        let m := oddCount (8 * q) (iterT t n₀)
        let d := 5 * q - m
        have hm_eq : 5 * q = m + d := by dsimp [m, d]; omega
        have hd1 : 1 ≤ d := by dsimp [m, d]; omega
        have h3d : 1 < 3 ^ d := by
          have h31 : 3 ^ 1 ≤ 3 ^ d := Nat.pow_le_pow_right (by decide) hd1
          omega
        rw [hm_eq, Nat.pow_add 3 m d]
        simpa using Nat.mul_lt_mul_of_pos_left h3d (Nat.pow_pos (by decide) : 0 < 3 ^ m)
      have hM_pos : 0 < M₂ * (8 * q + 1) ^ B₂ := by
        have h2pos : 0 < 2 ^ (8 * q) := Nat.pow_pos (by decide)
        have hlo_0 := hlo t (8 * q)
        cases hMB : M₂ * (8 * q + 1) ^ B₂ with
        | zero => rw [hMB, Nat.zero_mul] at hlo_0; omega
        | succ k => omega
      have hmul := Nat.mul_lt_mul_of_pos_left h3_lt hM_pos
      have h256_eq : 256 ^ q = 2 ^ (8 * q) := by
        have h : 256 = 2 ^ 8 := by decide
        rw [h, ← Nat.pow_mul]
      have hcontr := Nat.lt_of_le_of_lt (hlo t (8 * q)) (Nat.lt_of_lt_of_le hmul h243)
      rw [h256_eq] at hcontr
      omega
  have hVc_len : Vc.length = 0 := by rw [hVc_empty]; rfl
  have hlen : V.length ≤ (HeavyWords (8 * q) (5 * q)).length + Vc.length := hv.1
  rw [hVc_len, Nat.add_zero] at hlen
  exact hlen

private theorem epochTotalTime_strict_mono {n₀ : Nat} (horb : IsOrbitMinimum n₀) :
    ∀ k₁ k₂ : Nat, k₁ < k₂ → epochTotalTime k₁ n₀ < epochTotalTime k₂ n₀ := by
  have hstep_pos : ∀ k : Nat, 1 ≤ epochStep (epochNode k n₀) := by
    intro k
    have h2_le : 2 ≤ epochNode k n₀ := Nat.le_trans horb.1 (by
      rw [epochNode_eq_iterT]
      exact horb.2 (epochTotalTime k n₀))
    have hlen : 2 ≤ len2 (epochNode k n₀) := by
      have hlt := (pow2_len2_bounds (by omega : 1 ≤ epochNode k n₀)).2.2
      by_cases h1 : len2 (epochNode k n₀) ≤ 1
      · have hpow : 2 ^ len2 (epochNode k n₀) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) h1
        omega
      · omega
    unfold epochStep
    omega
  have hsucc : ∀ k : Nat, epochTotalTime k n₀ < epochTotalTime (k + 1) n₀ := by
    intro k
    simp only [epochTotalTime]
    have hs := hstep_pos k
    omega
  intro k₁ k₂ hlt
  induction k₂ with
  | zero => omega
  | succ k₂ ih =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | rfl
    · exact Nat.lt_trans (ih hlt') (hsucc k₂)
    · exact hsucc k₁

/-- **S5-C2b.2 (Cross-Scale `B ≥ 1` Low-Band Visit Cap, Revisit Closure, & `n₀ < 2^{K_j}` Tower Lock)**:
    1. (`B ≥ 1` Lifetime Visit Cap, `∀ q ≥ q₀`): Under `1 ≤ n₀`, `1 ≤ M₂`, and `B ≥ 1` lower surplus,
       there exists `q₀ ≥ 1` such that for EVERY `q ≥ q₀`: `M₂ * (8*q + 1)^B₂ * 243^q ≤ 256^q`
       and either `EventuallyPeriodicParity n₀` or `∀ N, visitCount n₀ (2^(8*q)) N ≤ (HeavyWords (8*q) (5*q)).length`.
    2. (`B ≥ 1` Closure under Scattered Low-Band Revisits): If `(HeavyWords (8*q) (5*q)).length < visitCount n₀ (2^(8*q)) N`
       for some `q` with `M₂ * (8*q + 1)^B₂ * 243^q ≤ 256^q`, then `EventuallyPeriodicParity n₀`.
    3. (`Global n₀ < 2^{K_j} Preimage Non-Reentry & Epoch Escape`):
       (a) Under `IsOrbitMinimum n₀`, `¬ EventuallyPeriodicParity n₀`, `2 ≤ j`, `InEK Kj n₀`:
           `n₀ < 2^Kj` and `∀ t ≥ 1, iterT t n₀ < 2^Kj → bitPack Kj t n₀ ≠ bitPack Kj 0 n₀`.
       (b) Under `IsOrbitMinimum n₀`, `¬ EventuallyPeriodicParity n₀`, and `B ≥ 1` lower surplus,
           any `Nodup` list `J` of epoch indices with `epochNode j n₀ < 2^(8*q)` has `J.length ≤ (HeavyWords (8*q) (5*q)).length`.
       (c) Under `IsTailMinimum n₀`, `2 ≤ j`, `InEK Kj n₀`:
           `n₀ < 2^Kj` and `∀ t ≥ 1, iterT t n₀ < 2^Kj → bitPack Kj t n₀ ≠ bitPack Kj 0 n₀`. -/
theorem cross_scale_visits_and_truncation_tower_constraints :
    (∀ n₀ M₂ B₂ : Nat, 1 ≤ n₀ → 1 ≤ M₂ →
      (∀ t m : Nat, 2 ^ m ≤ M₂ * (m + 1) ^ B₂ * 3 ^ oddCount m (iterT t n₀)) →
      ∃ q₀ : Nat, 1 ≤ q₀ ∧
        ∀ q : Nat, q₀ ≤ q →
          M₂ * (8 * q + 1) ^ B₂ * 243 ^ q ≤ 256 ^ q ∧
          (EventuallyPeriodicParity n₀ ∨
            ∀ N : Nat, visitCount n₀ (2 ^ (8 * q)) N ≤ (HeavyWords (8 * q) (5 * q)).length)) ∧
    (∀ n₀ M₂ B₂ q N : Nat, 1 ≤ n₀ → 1 ≤ M₂ →
      (∀ t m : Nat, 2 ^ m ≤ M₂ * (m + 1) ^ B₂ * 3 ^ oddCount m (iterT t n₀)) →
      M₂ * (8 * q + 1) ^ B₂ * 243 ^ q ≤ 256 ^ q →
      (HeavyWords (8 * q) (5 * q)).length < visitCount n₀ (2 ^ (8 * q)) N →
      EventuallyPeriodicParity n₀) ∧
    (∀ j n₀ : Nat, 2 ≤ j → IsOrbitMinimum n₀ → ¬ EventuallyPeriodicParity n₀ →
      InEK (epochTotalTime j n₀) n₀ →
      let Kj := epochTotalTime j n₀
      n₀ < 2 ^ Kj ∧
      (∀ t : Nat, 1 ≤ t → iterT t n₀ < 2 ^ Kj → bitPack Kj t n₀ ≠ bitPack Kj 0 n₀)) ∧
    (∀ n₀ M₂ B₂ q : Nat, ∀ J : List Nat,
      IsOrbitMinimum n₀ → ¬ EventuallyPeriodicParity n₀ → 1 ≤ M₂ →
      (∀ t m : Nat, 2 ^ m ≤ M₂ * (m + 1) ^ B₂ * 3 ^ oddCount m (iterT t n₀)) →
      M₂ * (8 * q + 1) ^ B₂ * 243 ^ q ≤ 256 ^ q →
      J.Nodup → (∀ j ∈ J, epochNode j n₀ < 2 ^ (8 * q)) →
      J.length ≤ (HeavyWords (8 * q) (5 * q)).length) ∧
    (∀ j n₀ : Nat, 2 ≤ j → IsTailMinimum n₀ → InEK (epochTotalTime j n₀) n₀ →
      let Kj := epochTotalTime j n₀
      n₀ < 2 ^ Kj ∧
      (∀ t : Nat, 1 ≤ t → iterT t n₀ < 2 ^ Kj → bitPack Kj t n₀ ≠ bitPack Kj 0 n₀)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n₀ M₂ B₂ hn₀ hM2 hlo
    let q₀ := 14 * polylogR0 1 1 M₂ 0 B₂
    have hbase := polylogR0_lower_bound_base M₂ B₂ hM2
    have hq₀_14 : 14 ≤ q₀ := hbase.1
    have h42_q₀ : 42 * B₂ ≤ q₀ := hbase.2.1
    have hq₀_bound : M₂ * (8 * q₀ + 1) ^ B₂ * 243 ^ q₀ ≤ 256 ^ q₀ := hbase.2.2
    have hall_ge : ∀ d : Nat, M₂ * (8 * (q₀ + d) + 1) ^ B₂ * 243 ^ (q₀ + d) ≤ 256 ^ (q₀ + d) := by
      intro d
      induction d with
      | zero => simpa using hq₀_bound
      | succ d ih =>
        have hstep := polylog_threshold_step_mono (by omega : 1 ≤ q₀ + d) (by omega : 42 * B₂ ≤ q₀ + d)
        have heq : q₀ + (d + 1) = (q₀ + d) + 1 := by omega
        rw [heq, Nat.pow_succ 243, Nat.pow_succ 256]
        calc M₂ * (8 * (q₀ + d + 1) + 1) ^ B₂ * (243 ^ (q₀ + d) * 243)
            = M₂ * (243 * (8 * (q₀ + d + 1) + 1) ^ B₂) * 243 ^ (q₀ + d) := by ac_rfl
          _ ≤ M₂ * (256 * (8 * (q₀ + d) + 1) ^ B₂) * 243 ^ (q₀ + d) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left M₂ hstep)
          _ = 256 * (M₂ * (8 * (q₀ + d) + 1) ^ B₂ * 243 ^ (q₀ + d)) := by ac_rfl
          _ ≤ 256 * 256 ^ (q₀ + d) := Nat.mul_le_mul_left 256 ih
          _ = 256 ^ (q₀ + d) * 256 := Nat.mul_comm _ _
    refine ⟨q₀, by omega, fun q hq_ge => ?_⟩
    have h243 : M₂ * (8 * q + 1) ^ B₂ * 243 ^ q ≤ 256 ^ q := by
      have heq : q₀ + (q - q₀) = q := by omega
      rw [← heq]
      exact hall_ge (q - q₀)
    refine ⟨h243, ?_⟩
    by_cases hev : EventuallyPeriodicParity n₀
    · exact Or.inl hev
    · exact Or.inr (fun N => visits_bound_of_lower_surplus hn₀ hev hlo h243)
  · intro n₀ M₂ B₂ q N hn₀ _ hlo h243 hlt
    exact Classical.byContradiction fun haper =>
      Nat.not_le_of_gt hlt (visits_bound_of_lower_surplus hn₀ haper hlo h243)
  · intro j n₀ hj horb haper hIn
    let Kj := epochTotalTime j n₀
    have htw := (epoch_cocycle_recursion_and_truncation_tower horb hIn).2 j (by omega) (Nat.le_refl j)
    have hn_lt : n₀ < 2 ^ Kj := (htw.2.2.2.2.2 hj).2.1
    refine ⟨hn_lt, fun t ht1 ht_lt hpack => ?_⟩
    apply haper
    have h0_lt : iterT 0 n₀ < 2 ^ Kj := by simpa [iterT] using hn_lt
    have heq : iterT t n₀ = iterT 0 n₀ :=
      iterT_eq_of_parity_window_two_s5c2 h0_lt ht_lt
        (bitPack_eq_imp_parity_eq_two_s5c2 Kj 0 n₀ t n₀ hpack.symm)
    have h0p : 0 + t = t := Nat.zero_add t
    exact (evPer_parity_iff_evPer_orbit n₀).mpr ⟨0, t, ht1, by rw [h0p]; exact heq⟩
  · intro n₀ M₂ B₂ q J horb haper _ hlo h243 hJ_nd hJ_lt
    have hn₀ : 1 ≤ n₀ := by have := horb.1; omega
    let N := 1 + J.foldr (fun j acc => max (epochTotalTime j n₀) acc) 0
    have hfold_le : ∀ j ∈ J, epochTotalTime j n₀ < N := by
      intro j hj
      have hle : ∀ (xs : List Nat) (x : Nat), x ∈ xs →
          epochTotalTime x n₀ ≤ xs.foldr (fun y acc => max (epochTotalTime y n₀) acc) 0 := by
        intro xs x hx
        induction xs with
        | nil => simp at hx
        | cons y ys ih =>
          rcases List.mem_cons.mp hx with rfl | htl
          · simp [List.foldr]; exact Nat.le_max_left _ _
          · simp [List.foldr]; exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)
      have h1 := hle J j hj
      dsimp [N]
      omega
    let mapped := J.map (fun j => epochTotalTime j n₀)
    have hmap_nd : mapped.Nodup := by
      apply nodup_map_of_inj_on_s5c2 (fun j => epochTotalTime j n₀) hJ_nd
      intro j₁ _ j₂ _ heq
      rcases Nat.lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · have h := epochTotalTime_strict_mono horb j₁ j₂ hlt; omega
      · rfl
      · have h := epochTotalTime_strict_mono horb j₂ j₁ hgt; omega
    have hmap_sub : ∀ t ∈ mapped, t ∈ lowBandVisits n₀ (2 ^ (8 * q)) N := by
      intro t ht
      rcases List.mem_map.mp ht with ⟨j, hj, rfl⟩
      unfold lowBandVisits
      rw [List.mem_filter, List.mem_range]
      refine ⟨hfold_le j hj, ?_⟩
      apply decide_eq_true
      rw [← epochNode_eq_iterT]
      exact hJ_lt j hj
    have hJ_le_vis : J.length ≤ visitCount n₀ (2 ^ (8 * q)) N := by
      have hle := nodup_subset_length_le_s5c2 mapped (lowBandVisits n₀ (2 ^ (8 * q)) N) hmap_nd hmap_sub
      rwa [List.length_map] at hle
    exact Nat.le_trans hJ_le_vis (visits_bound_of_lower_surplus hn₀ haper hlo h243)
  · intro j n₀ hj htm hIn
    have horb : IsOrbitMinimum n₀ := tail_minimum_is_orbit_minimum htm
    let Kj := epochTotalTime j n₀
    have htw := (epoch_cocycle_recursion_and_truncation_tower horb hIn).2 j (by omega) (Nat.le_refl j)
    have hn_lt : n₀ < 2 ^ Kj := (htw.2.2.2.2.2 hj).2.1
    refine ⟨hn_lt, fun t ht1 ht_lt hpack => ?_⟩
    have h0_lt : iterT 0 n₀ < 2 ^ Kj := by simpa [iterT] using hn_lt
    have heq : iterT t n₀ = n₀ :=
      iterT_eq_of_parity_window_two_s5c2 h0_lt ht_lt
        (bitPack_eq_imp_parity_eq_two_s5c2 Kj 0 n₀ t n₀ hpack.symm)
    have hgt := htm.2 t ht1
    omega

-- ============================================================================
-- Section 5: S5-C2b.3 — Honest Cross-Scale `B ≥ 1` Unclosability No-Go
-- ============================================================================

/-- Prefix sum of `m` bits starting at `t` in an abstract binary sequence `b : Nat → Nat`. -/
def seqSum (b : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, t => seqSum b m t + b (t + m)

/-- `L`-bit window integer packing `bitPackSeq L t b = ∑_{j < L} b (t + j) * 2 ^ j`. -/
def bitPackSeq (L t : Nat) (b : Nat → Nat) : Nat :=
  match L with
  | 0 => 0
  | L + 1 => b t + 2 * bitPackSeq L (t + 1) b

/-- Eventual periodicity predicate for an abstract sequence `b : Nat → Nat`. -/
def EventuallyPeriodicSeq (b : Nat → Nat) : Prop :=
  ∃ N p : Nat, 1 ≤ p ∧ ∀ k : Nat, b (N + p + k) = b (N + k)

/-- Repeat two-bit chunk `[a, c]` `n` times. -/
def repeatPair : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n + 1, a, c => a :: c :: repeatPair n a c

/-- Repaired 64-bit `SYNC` block: exact length `64`, exact weight `41` (`is41 = true`) or `40` (`is41 = false`).
    Starts and ends with `1`, unique `00000` at indices `1..5`, zero other `000` occurrences. -/
def syncBlock (is41 : Bool) : List Nat :=
  if is41 then
    [1, 0, 0, 0, 0, 0, 1] ++ repeatPair 18 0 1 ++ repeatPair 10 1 1 ++ [1]
  else
    [1, 0, 0, 0, 0, 0, 1] ++ repeatPair 19 0 1 ++ repeatPair 9 1 1 ++ [1]

/-- Combinadic unranking of `r < binom n k` into a `Bool` list of length `n` with `k` `true`s. -/
def unrankComb : Nat → Nat → Nat → List Bool
  | 0, _, _ => []
  | n + 1, 0, _ => false :: unrankComb n 0 0
  | n + 1, k + 1, r =>
    let c := binom n k
    if r < c then true :: unrankComb n k r
    else false :: unrankComb n (k + 1) (r - c)

/-- Exact inverse combinadic ranking on `bs` with `k` `true`s. -/
def rankComb : Nat → List Bool → Nat
  | _, [] => 0
  | k, b :: bs =>
    if b then rankComb (k - 1) bs
    else (if 1 ≤ k then binom bs.length (k - 1) else 0) + rankComb k bs

/-- Encode `32` chunks (`true => [1,1]`, `false => [0,1]` or `[1,0]` from `low`). -/
def chunksToBits : List Bool → Nat → List Nat
  | [], _ => []
  | true :: bs, low => 1 :: 1 :: chunksToBits bs low
  | false :: bs, low =>
    (if low % 2 = 0 then [0, 1] else [1, 0]) ++ chunksToBits bs (low / 2)

/-- Encode `val47 < 2 ^ 47` into a 64-bit payload block of exact weight `41` (`is41 = true`) or `40` (`is41 = false`). -/
def payloadBlock (is41 : Bool) (val47 : Nat) : List Nat :=
  let k := if is41 then 9 else 8
  let rem := 32 - k
  let low := val47 % 2 ^ rem
  let rank := val47 / 2 ^ rem
  chunksToBits (unrankComb 32 k rank) low

/-- Number of 46-bit payload blocks in record `R_j` (`j ≥ 1`). -/
def recBlocks (j : Nat) : Nat :=
  max 1 ((len2 j + 45) / 46)

/-- Control bit at reverse offset `ctrlOffset := m_j - 1 - d` (scanning backwards from `SYNC_{j+1}`):
    `0 :: 1^k ++ [0] ++ (LSB-first k bits of m_j)` padded with `0`s for `ctrlOffset ≥ 2 * k + 2`. -/
def recCtrlBit (mj ctrlOffset : Nat) : Nat :=
  let km := len2 mj
  if ctrlOffset = 0 then 0
  else if ctrlOffset ≤ km then 1
  else if ctrlOffset = km + 1 then 0
  else if ctrlOffset ≤ 2 * km + 1 then (mj / 2 ^ (ctrlOffset - (km + 2))) % 2
  else 0

/-- 47-bit payload value of block `d` (`0 ≤ d < m_j`) in record `R_j`. -/
def recVal47 (j d : Nat) : Nat :=
  let mj := recBlocks j
  let data46 := (j / 2 ^ (46 * d)) % 2 ^ 46
  let ctrl := recCtrlBit mj (mj - 1 - d)
  ctrl * 2 ^ 46 + data46

/-- Structural state for generating block `blk` (`blk = 0` emits `1^{64}`). -/
structure BlockState where
  scur : Nat
  j : Nat
  posInRec : Nat
  bits : List Nat

def initBlockState : BlockState :=
  { scur := 64, j := 1, posInRec := 0, bits := List.replicate 64 1 }

def stepBlock (blk : Nat) (st : BlockState) : BlockState :=
  let is41 := decide (3 ^ (st.scur + 40) ≤ 2 ^ (64 * (blk + 2) + 37))
  let w := if is41 then 41 else 40
  if st.posInRec = 0 then
    { scur := st.scur + w, j := st.j, posInRec := 1, bits := syncBlock is41 }
  else
    let d := st.posInRec - 1
    let mj := recBlocks st.j
    let blkBits := payloadBlock is41 (recVal47 st.j d)
    if st.posInRec < mj then
      { scur := st.scur + w, j := st.j, posInRec := st.posInRec + 1, bits := blkBits }
    else
      { scur := st.scur + w, j := st.j + 1, posInRec := 0, bits := blkBits }

def stateAt : Nat → BlockState
  | 0 => initBlockState
  | blk + 1 => stepBlock blk (stateAt blk)

/-- Explicit computable No-Go witness `(witnessX, witnessB)`. -/
def witnessB (t : Nat) : Nat :=
  (stateAt (t / 64)).bits.getD (t % 64) 0

def witnessX (t : Nat) : Nat :=
  (t + 1) ^ 2

private def countTrue : List Bool → Nat
  | [] => 0
  | true :: bs => countTrue bs + 1
  | false :: bs => countTrue bs

private theorem binom_val_32_8 : binom 32 8 = 10518300 := by
  have hb0 : binom 32 0 = 1 := rfl
  have hb1 : binom 32 1 = 32 := by
    have h := binom_step 32 0; rw [hb0] at h
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 1) (by simpa using h)
  have hb2 : binom 32 2 = 496 := by
    have h := binom_step 32 1; rw [hb1] at h
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by simpa using h)
  have hb3 : binom 32 3 = 4960 := by
    have h := binom_step 32 2; rw [hb2] at h
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) (by simpa using h)
  have hb4 : binom 32 4 = 35960 := by
    have h := binom_step 32 3; rw [hb3] at h
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) (by simpa using h)
  have hb5 : binom 32 5 = 201376 := by
    have h := binom_step 32 4; rw [hb4] at h
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) (by simpa using h)
  have hb6 : binom 32 6 = 906192 := by
    have h := binom_step 32 5; rw [hb5] at h
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6) (by simpa using h)
  have hb7 : binom 32 7 = 3365856 := by
    have h := binom_step 32 6; rw [hb6] at h
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7) (by simpa using h)
  have h := binom_step 32 7; rw [hb7] at h
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) (by simpa using h)

private theorem binom_val_32_9 : binom 32 9 = 28048800 := by
  have h8 := binom_val_32_8
  have h := binom_step 32 8; rw [h8] at h
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 9) (by simpa using h)

private theorem pow2_47_le_payload_cap :
    2 ^ 47 ≤ binom 32 8 * 2 ^ 24 ∧ 2 ^ 47 ≤ binom 32 9 * 2 ^ 23 := by
  rw [binom_val_32_8, binom_val_32_9]
  decide

private theorem binom_eq_zero_of_lt : ∀ n k : Nat, n < k → binom n k = 0 := by
  intro n
  induction n with
  | zero => intro k hk; cases k with | zero => omega | succ k' => simp [binom]
  | succ n ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k' =>
      simp only [binom]
      rw [ih k' (by omega), ih (k' + 1) (by omega)]

private theorem unrankComb_spec :
    ∀ n k r : Nat, k ≤ n → r < binom n k →
      (unrankComb n k r).length = n ∧
      countTrue (unrankComb n k r) = k ∧
      rankComb k (unrankComb n k r) = r := by
  intro n
  induction n with
  | zero =>
    intro k r hk hr
    have hk0 : k = 0 := by omega
    subst hk0
    simp [binom] at hr
    have hr0 : r = 0 := by omega
    subst hr0
    simp [unrankComb, countTrue, rankComb]
  | succ n ih =>
    intro k r hk hr
    cases k with
    | zero =>
      simp [binom] at hr
      have hr0 : r = 0 := by omega
      subst hr0
      have ih0 := ih 0 0 (by omega) (by simp [binom])
      simp [unrankComb, countTrue, rankComb, ih0.1, ih0.2.1, ih0.2.2]
    | succ k' =>
      simp only [unrankComb]
      by_cases hlt : r < binom n k'
      · rw [if_pos hlt]
        have hkn : k' ≤ n := by omega
        have ih1 := ih k' r hkn hlt
        refine ⟨by simp [ih1.1], by simp [countTrue, ih1.2.1], ?_⟩
        simp [rankComb, ih1.2.2]
      · rw [if_neg hlt]
        have hbin : binom (n + 1) (k' + 1) = binom n k' + binom n (k' + 1) := rfl
        have hpos : 0 < binom n (k' + 1) := by omega
        have hk1_le : k' + 1 ≤ n := by
          by_cases hgt : n < k' + 1
          · have hb0 := binom_eq_zero_of_lt n (k' + 1) hgt
            omega
          · omega
        have ih2 := ih (k' + 1) (r - binom n k') hk1_le (by omega)
        refine ⟨by simp [ih2.1], by simp [countTrue, ih2.2.1], ?_⟩
        simp [rankComb, ih2.1, ih2.2.2]
        omega

private def decodeChunks : List Nat → List Bool × Nat
  | 1 :: 1 :: rest =>
    let res := decodeChunks rest
    (true :: res.1, res.2)
  | 0 :: 1 :: rest =>
    let res := decodeChunks rest
    (false :: res.1, 2 * res.2)
  | 1 :: 0 :: rest =>
    let res := decodeChunks rest
    (false :: res.1, 2 * res.2 + 1)
  | _ => ([], 0)

private def listSum_s5c2 : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum_s5c2 xs

private theorem listSum_append_s5c2 (xs ys : List Nat) :
    listSum_s5c2 (xs ++ ys) = listSum_s5c2 xs + listSum_s5c2 ys := by
  induction xs with
  | nil => simp [listSum_s5c2]
  | cons x xs ih => simp [listSum_s5c2, ih]; omega

private theorem listSum_eq_sum_s5c2 (xs : List Nat) : listSum_s5c2 xs = xs.sum := by
  induction xs with
  | nil => simp [listSum_s5c2]
  | cons x xs ih => simp [listSum_s5c2, List.sum_cons, ih]

private theorem chunksToBits_spec (bs : List Bool) (low : Nat) :
    (chunksToBits bs low).length = 2 * bs.length ∧
    (chunksToBits bs low).sum = bs.length + countTrue bs ∧
    (∀ i : Nat, i < (chunksToBits bs low).length →
      (chunksToBits bs low).getD i 0 = 0 ∨ (chunksToBits bs low).getD i 0 = 1) ∧
    (∀ k : Nat, k < bs.length →
      (chunksToBits bs low).getD (2 * k) 0 = 1 ∨ (chunksToBits bs low).getD (2 * k + 1) 0 = 1) ∧
    (low < 2 ^ (bs.length - countTrue bs) → decodeChunks (chunksToBits bs low) = (bs, low)) := by
  induction bs generalizing low with
  | nil =>
    refine ⟨by simp [chunksToBits], by simp [chunksToBits, countTrue], ?_, ?_, ?_⟩
    · intro i hi; simp [chunksToBits] at hi
    · intro k hk; simp at hk
    · intro hlt
      simp at hlt
      have h0 : low = 0 := by omega
      subst h0
      simp [chunksToBits, decodeChunks]
  | cons b bs ih =>
    have hct_le : countTrue bs ≤ bs.length := by
      clear ih low b
      induction bs with
      | nil => simp [countTrue]
      | cons x xs ihx => cases x <;> simp [countTrue] <;> omega
    cases b with
    | true =>
      have ihs := ih low
      refine ⟨by simp [chunksToBits, ihs.1]; omega,
        by simp [chunksToBits, countTrue, List.sum_cons, ihs.2.1]; omega, ?_, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => simp [chunksToBits]
        | succ i' =>
          cases i' with
          | zero => simp [chunksToBits]
          | succ i'' =>
            have hlt : i'' < (chunksToBits bs low).length := by
              simp [chunksToBits] at hi; omega
            simpa [chunksToBits] using ihs.2.2.1 i'' hlt
      · intro k hk
        cases k with
        | zero => simp [chunksToBits]
        | succ k' =>
          have hlt : k' < bs.length := by simp at hk; omega
          have h2 : 2 * (k' + 1) = (2 * k') + 2 := by omega
          have h21 : 2 * (k' + 1) + 1 = (2 * k' + 1) + 2 := by omega
          simpa [chunksToBits, h2, h21] using ihs.2.2.2.1 k' hlt
      · intro hlt
        simp only [List.length_cons, countTrue] at hlt
        have hsub : bs.length + 1 - (countTrue bs + 1) = bs.length - countTrue bs := by omega
        rw [hsub] at hlt
        have hdec := ihs.2.2.2.2 hlt
        simp only [chunksToBits, decodeChunks, hdec]
    | false =>
      have ihs := ih (low / 2)
      have hlen_pair : (if low % 2 = 0 then [0, 1] else [1, 0]).length = 2 := by
        by_cases h : low % 2 = 0 <;> simp [h]
      have hsum_pair : (if low % 2 = 0 then [0, 1] else [1, 0]).sum = 1 := by
        by_cases h : low % 2 = 0 <;> simp [h]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [chunksToBits, List.length_append, hlen_pair, ihs.1, List.length_cons]
        omega
      · rw [chunksToBits, ← listSum_eq_sum_s5c2, listSum_append_s5c2, listSum_eq_sum_s5c2, listSum_eq_sum_s5c2,
          hsum_pair, ihs.2.1]
        simp [countTrue]
        omega
      · intro i hi
        by_cases hmod : low % 2 = 0
        · simp only [chunksToBits, hmod, ↓reduceIte, List.cons_append, List.nil_append] at hi ⊢
          cases i with
          | zero => simp
          | succ i' =>
            cases i' with
            | zero => simp
            | succ i'' =>
              have hlt : i'' < (chunksToBits bs (low / 2)).length := by simp at hi; omega
              simpa using ihs.2.2.1 i'' hlt
        · simp only [chunksToBits, hmod, ↓reduceIte, List.cons_append, List.nil_append] at hi ⊢
          cases i with
          | zero => simp
          | succ i' =>
            cases i' with
            | zero => simp
            | succ i'' =>
              have hlt : i'' < (chunksToBits bs (low / 2)).length := by simp at hi; omega
              simpa using ihs.2.2.1 i'' hlt
      · intro k hk
        cases k with
        | zero =>
          by_cases hmod : low % 2 = 0 <;> simp [chunksToBits, hmod]
        | succ k' =>
          have hlt : k' < bs.length := by simp at hk; omega
          have h2 : 2 * (k' + 1) = (2 * k') + 2 := by omega
          have h21 : 2 * (k' + 1) + 1 = (2 * k' + 1) + 2 := by omega
          by_cases hmod : low % 2 = 0 <;>
            simpa [chunksToBits, hmod, h2, h21] using ihs.2.2.2.1 k' hlt
      · intro hlt
        simp only [List.length_cons, countTrue] at hlt
        have hsub : bs.length + 1 - countTrue bs = (bs.length - countTrue bs) + 1 := by omega
        rw [hsub, Nat.pow_succ] at hlt
        have hdiv_lt : low / 2 < 2 ^ (bs.length - countTrue bs) := by omega
        have hdec := ihs.2.2.2.2 hdiv_lt
        by_cases hmod : low % 2 = 0
        · simp only [chunksToBits, hmod, ↓reduceIte, List.cons_append, List.nil_append, decodeChunks, hdec]
          have : 2 * (low / 2) = low := by omega
          rw [this]
        · simp only [chunksToBits, hmod, ↓reduceIte, List.cons_append, List.nil_append, decodeChunks, hdec]
          have : 2 * (low / 2) + 1 = low := by omega
          rw [this]

private def decodePayloadAuto (bits : List Nat) : Nat :=
  let is41 := decide (bits.sum = 41)
  let k := if is41 then 9 else 8
  let res := decodeChunks bits
  rankComb k res.1 * 2 ^ (32 - k) + res.2

private theorem payloadBlock_spec (is41 : Bool) (val47 : Nat) (hval : val47 < 2 ^ 47) :
    (payloadBlock is41 val47).length = 64 ∧
    (payloadBlock is41 val47).sum = (if is41 then 41 else 40) ∧
    (∀ i : Nat, i < 64 → (payloadBlock is41 val47).getD i 0 = 0 ∨ (payloadBlock is41 val47).getD i 0 = 1) ∧
    (∀ k : Nat, k < 32 → (payloadBlock is41 val47).getD (2 * k) 0 = 1 ∨
      (payloadBlock is41 val47).getD (2 * k + 1) 0 = 1) ∧
    decodePayloadAuto (payloadBlock is41 val47) = val47 := by
  let k := if is41 then 9 else 8
  let rem := 32 - k
  let low := val47 % 2 ^ rem
  let rank := val47 / 2 ^ rem
  have hk_le : k ≤ 32 := by cases is41 <;> dsimp [k] <;> decide
  have hrank_lt : rank < binom 32 k := by
    have hcap := pow2_47_le_payload_cap
    cases is41
    · have hk8 : k = 8 := rfl
      have hrem24 : rem = 24 := rfl
      have hdiv_lt : val47 / 2 ^ 24 < binom 32 8 := by
        have h1 : val47 < 2 ^ 23 * 2 ^ 24 := by
          have : 2 ^ 47 = 2 ^ 23 * 2 ^ 24 := by rw [← Nat.pow_add]
          omega
        have h2 : val47 / 2 ^ 24 < 2 ^ 23 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm] at h1; exact h1)
        have h23 : 2 ^ 23 ≤ binom 32 8 := by rw [binom_val_32_8]; decide
        omega
      simpa [rank, rem, k] using hdiv_lt
    · have hk9 : k = 9 := rfl
      have hrem23 : rem = 23 := rfl
      have hdiv_lt : val47 / 2 ^ 23 < binom 32 9 := by
        have h1 : val47 < 2 ^ 24 * 2 ^ 23 := by
          have : 2 ^ 47 = 2 ^ 24 * 2 ^ 23 := by rw [← Nat.pow_add]
          omega
        have h2 : val47 / 2 ^ 23 < 2 ^ 24 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm] at h1; exact h1)
        have h24 : 2 ^ 24 ≤ binom 32 9 := by rw [binom_val_32_9]; decide
        omega
      simpa [rank, rem, k] using hdiv_lt
  have hur := unrankComb_spec 32 k rank hk_le hrank_lt
  have hlow_lt : low < 2 ^ (32 - k) := Nat.mod_lt val47 (Nat.pow_pos (by decide))
  have hlow_lt' : low < 2 ^ ((unrankComb 32 k rank).length - countTrue (unrankComb 32 k rank)) := by
    rw [hur.1, hur.2.1]; exact hlow_lt
  have hcb := chunksToBits_spec (unrankComb 32 k rank) low
  have hlen : (payloadBlock is41 val47).length = 64 := by
    change (chunksToBits (unrankComb 32 k rank) low).length = 64
    rw [hcb.1, hur.1]
  have hsum : (payloadBlock is41 val47).sum = (if is41 then 41 else 40) := by
    change (chunksToBits (unrankComb 32 k rank) low).sum = (if is41 then 41 else 40)
    rw [hcb.2.1, hur.1, hur.2.1]
    cases is41 <;> decide
  refine ⟨hlen, hsum, ?_, ?_, ?_⟩
  · intro i hi
    change (chunksToBits (unrankComb 32 k rank) low).getD i 0 = 0 ∨
      (chunksToBits (unrankComb 32 k rank) low).getD i 0 = 1
    exact hcb.2.2.1 i (by rw [hcb.1, hur.1]; exact hi)
  · intro j hj
    change (chunksToBits (unrankComb 32 k rank) low).getD (2 * j) 0 = 1 ∨
      (chunksToBits (unrankComb 32 k rank) low).getD (2 * j + 1) 0 = 1
    exact hcb.2.2.2.1 j (by rw [hur.1]; exact hj)
  · unfold decodePayloadAuto
    rw [hsum]
    have his : decide ((if is41 then 41 else 40) = 41) = is41 := by cases is41 <;> decide
    rw [his]
    change rankComb k (decodeChunks (chunksToBits (unrankComb 32 k rank) low)).1 * 2 ^ (32 - k) +
        (decodeChunks (chunksToBits (unrankComb 32 k rank) low)).2 = val47
    rw [hcb.2.2.2.2 hlow_lt', hur.2.2]
    dsimp [rank, low, rem]
    have hdiv := Nat.div_add_mod val47 (2 ^ (32 - k))
    rw [Nat.mul_comm] at hdiv
    exact hdiv

private theorem syncBlock_spec (is41 : Bool) :
    (syncBlock is41).length = 64 ∧
    (syncBlock is41).sum = (if is41 then 41 else 40) ∧
    (∀ i : Nat, i < 64 → (syncBlock is41).getD i 0 = 0 ∨ (syncBlock is41).getD i 0 = 1) ∧
    (syncBlock is41).getD 0 0 = 1 ∧ (syncBlock is41).getD 6 0 = 1 ∧ (syncBlock is41).getD 63 0 = 1 ∧
    (∀ i : Nat, i < 5 → (syncBlock is41).getD (i + 1) 0 = 0) ∧
    (∀ k : Nat, 3 ≤ k → k < 32 → (syncBlock is41).getD (2 * k) 0 = 1) := by
  cases is41
  · refine ⟨by decide, by decide, ?_, by decide, by decide, by decide, ?_, ?_⟩
    · intro i hi
      have hm : i ∈ List.range 64 := List.mem_range.mpr hi
      exact (by decide : ∀ x ∈ List.range 64,
        (syncBlock false).getD x 0 = 0 ∨ (syncBlock false).getD x 0 = 1) i hm
    · intro i hi
      have hm : i ∈ List.range 5 := List.mem_range.mpr hi
      exact (by decide : ∀ x ∈ List.range 5, (syncBlock false).getD (x + 1) 0 = 0) i hm
    · intro k hk3 hk32
      have hm : k ∈ List.range 32 := List.mem_range.mpr hk32
      exact (by decide : ∀ x ∈ List.range 32, 3 ≤ x → (syncBlock false).getD (2 * x) 0 = 1) k hm hk3
  · refine ⟨by decide, by decide, ?_, by decide, by decide, by decide, ?_, ?_⟩
    · intro i hi
      have hm : i ∈ List.range 64 := List.mem_range.mpr hi
      exact (by decide : ∀ x ∈ List.range 64,
        (syncBlock true).getD x 0 = 0 ∨ (syncBlock true).getD x 0 = 1) i hm
    · intro i hi
      have hm : i ∈ List.range 5 := List.mem_range.mpr hi
      exact (by decide : ∀ x ∈ List.range 5, (syncBlock true).getD (x + 1) 0 = 0) i hm
    · intro k hk3 hk32
      have hm : k ∈ List.range 32 := List.mem_range.mpr hk32
      exact (by decide : ∀ x ∈ List.range 32, 3 ≤ x → (syncBlock true).getD (2 * x) 0 = 1) k hm hk3

private theorem recVal47_lt (j d : Nat) : recVal47 j d < 2 ^ 47 := by
  unfold recVal47 recCtrlBit
  have hdata : (j / 2 ^ (46 * d)) % 2 ^ 46 < 2 ^ 46 := Nat.mod_lt _ (Nat.pow_pos (by decide))
  let ctrl :=
    if recBlocks j - 1 - d = 0 then 0
    else if recBlocks j - 1 - d ≤ len2 (recBlocks j) then 1
    else if recBlocks j - 1 - d = len2 (recBlocks j) + 1 then 0
    else if recBlocks j - 1 - d ≤ 2 * len2 (recBlocks j) + 1 then
      (recBlocks j / 2 ^ (recBlocks j - 1 - d - (len2 (recBlocks j) + 2))) % 2
    else 0
  have hctrl : ctrl ≤ 1 := by
    dsimp [ctrl]
    split <;> try omega
    split <;> try omega
    split <;> try omega
    split <;> omega
  have h47 : 2 ^ 47 = 2 * 2 ^ 46 := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [h47]
  change ctrl * 2 ^ 46 + (j / 2 ^ (46 * d)) % 2 ^ 46 < 2 * 2 ^ 46
  rcases (by omega : ctrl = 0 ∨ ctrl = 1) with h0 | h1
  · rw [h0]; omega
  · rw [h1]; omega

private theorem pow2_mod3_ne_zero (k : Nat) : 2 ^ k % 3 = 1 ∨ 2 ^ k % 3 = 2 := by
  induction k with
  | zero => left; decide
  | succ k ih =>
    rw [Nat.pow_succ]
    rcases ih with h | h <;> omega

private theorem stepBlock_bits_zero (blk : Nat) (st : BlockState) (h0 : st.posInRec = 0) :
    (stepBlock blk st).bits = syncBlock (decide (3 ^ (st.scur + 40) ≤ 2 ^ (64 * (blk + 2) + 37))) := by
  unfold stepBlock; rw [if_pos h0]

private theorem stepBlock_bits_pos (blk : Nat) (st : BlockState) (h0 : st.posInRec ≠ 0) :
    (stepBlock blk st).bits =
      payloadBlock (decide (3 ^ (st.scur + 40) ≤ 2 ^ (64 * (blk + 2) + 37))) (recVal47 st.j (st.posInRec - 1)) := by
  unfold stepBlock; rw [if_neg h0]
  by_cases hlt : st.posInRec < recBlocks st.j
  · rw [if_pos hlt]
  · rw [if_neg hlt]

private theorem stepBlock_scur (blk : Nat) (st : BlockState) :
    (stepBlock blk st).scur =
      st.scur + (if decide (3 ^ (st.scur + 40) ≤ 2 ^ (64 * (blk + 2) + 37)) then 41 else 40) := by
  unfold stepBlock
  by_cases h0 : st.posInRec = 0
  · rw [if_pos h0]
  · rw [if_neg h0]
    by_cases hlt : st.posInRec < recBlocks st.j
    · rw [if_pos hlt]
    · rw [if_neg hlt]

private theorem stepBlock_j_pos_lt (blk : Nat) (st : BlockState)
    (h0 : st.posInRec ≠ 0) (hlt : st.posInRec < recBlocks st.j) :
    (stepBlock blk st).j = st.j ∧ (stepBlock blk st).posInRec = st.posInRec + 1 := by
  unfold stepBlock; rw [if_neg h0, if_pos hlt]; exact ⟨rfl, rfl⟩

private theorem stepBlock_j_pos_ge (blk : Nat) (st : BlockState)
    (h0 : st.posInRec ≠ 0) (hge : ¬ st.posInRec < recBlocks st.j) :
    (stepBlock blk st).j = st.j + 1 ∧ (stepBlock blk st).posInRec = 0 := by
  unfold stepBlock; rw [if_neg h0, if_neg hge]; exact ⟨rfl, rfl⟩

private theorem stepBlock_j_zero (blk : Nat) (st : BlockState) (h0 : st.posInRec = 0) :
    (stepBlock blk st).j = st.j ∧ (stepBlock blk st).posInRec = 1 := by
  unfold stepBlock; rw [if_pos h0]; exact ⟨rfl, rfl⟩

private theorem seqSum_getD_64 (xs : List Nat) (hlen : xs.length = 64) :
    seqSum (fun i => xs.getD i 0) 64 0 = xs.sum := by
  have hgen : ∀ k : Nat, k ≤ xs.length →
      seqSum (fun i => xs.getD i 0) k 0 = (xs.take k).sum := by
    intro k hk
    induction k with
    | zero => simp [seqSum]
    | succ k ihk =>
      have hlt : k < xs.length := by omega
      have htake : xs.take (k + 1) = xs.take k ++ [xs.getD k 0] := by
        clear ihk hk hlen
        induction xs generalizing k with
        | nil => simp at hlt
        | cons y ys ihy =>
          cases k with
          | zero => simp [List.getD]
          | succ k' =>
            simp only [List.take_succ_cons, List.cons_append]
            congr 1
            exact ihy k' (by simp at hlt; omega)
      rw [seqSum, ihk (by omega), htake, Nat.zero_add]
      rw [← listSum_eq_sum_s5c2 (List.take k xs ++ [xs.getD k 0]),
        listSum_append_s5c2, listSum_eq_sum_s5c2, listSum_eq_sum_s5c2]
      simp
  have h64 := hgen 64 (by rw [hlen]; exact Nat.le_refl _)
  have htake64 : List.take 64 xs = xs := by
    rw [← hlen]; exact List.take_length (l := xs)
  rwa [htake64] at h64

private theorem stateAt_step_bits_scur (blk : Nat) :
    (stateAt (blk + 1)).bits.length = 64 ∧
    (∀ i : Nat, i < 64 → (stateAt (blk + 1)).bits.getD i 0 = 0 ∨ (stateAt (blk + 1)).bits.getD i 0 = 1) ∧
    (stateAt (blk + 1)).bits.sum =
      (if 3 ^ ((stateAt blk).scur + 40) ≤ 2 ^ (64 * (blk + 2) + 37) then 41 else 40) ∧
    (40 ≤ (stateAt (blk + 1)).bits.sum ∧ (stateAt (blk + 1)).bits.sum ≤ 41) ∧
    (stateAt (blk + 1)).scur = (stateAt blk).scur + (stateAt (blk + 1)).bits.sum := by
  have hlen : (stateAt (blk + 1)).bits.length = 64 := by
    change (stepBlock blk (stateAt blk)).bits.length = 64
    by_cases h0 : (stateAt blk).posInRec = 0
    · rw [stepBlock_bits_zero blk (stateAt blk) h0]
      exact (syncBlock_spec _).1
    · rw [stepBlock_bits_pos blk (stateAt blk) h0]
      exact (payloadBlock_spec _ _ (recVal47_lt _ _)).1
  have hbits : ∀ i : Nat, i < 64 →
      (stateAt (blk + 1)).bits.getD i 0 = 0 ∨ (stateAt (blk + 1)).bits.getD i 0 = 1 := by
    change ∀ i < 64, (stepBlock blk (stateAt blk)).bits.getD i 0 = 0 ∨
      (stepBlock blk (stateAt blk)).bits.getD i 0 = 1
    by_cases h0 : (stateAt blk).posInRec = 0
    · rw [stepBlock_bits_zero blk (stateAt blk) h0]
      exact (syncBlock_spec _).2.2.1
    · rw [stepBlock_bits_pos blk (stateAt blk) h0]
      exact (payloadBlock_spec _ _ (recVal47_lt _ _)).2.2.1
  have hsum_dec : (stateAt (blk + 1)).bits.sum =
      (if decide (3 ^ ((stateAt blk).scur + 40) ≤ 2 ^ (64 * (blk + 2) + 37)) then 41 else 40) := by
    change (stepBlock blk (stateAt blk)).bits.sum = _
    by_cases h0 : (stateAt blk).posInRec = 0
    · rw [stepBlock_bits_zero blk (stateAt blk) h0]
      exact (syncBlock_spec _).2.1
    · rw [stepBlock_bits_pos blk (stateAt blk) h0]
      exact (payloadBlock_spec _ _ (recVal47_lt _ _)).2.1
  have hsum_ite : (stateAt (blk + 1)).bits.sum =
      (if 3 ^ ((stateAt blk).scur + 40) ≤ 2 ^ (64 * (blk + 2) + 37) then 41 else 40) := by
    rw [hsum_dec]
    by_cases hc : 3 ^ ((stateAt blk).scur + 40) ≤ 2 ^ (64 * (blk + 2) + 37)
    · rw [decide_eq_true hc, if_pos hc]; rfl
    · rw [decide_eq_false hc, if_neg hc]; rfl
  have hbounds : 40 ≤ (stateAt (blk + 1)).bits.sum ∧ (stateAt (blk + 1)).bits.sum ≤ 41 := by
    rw [hsum_ite]
    split <;> omega
  have hscur : (stateAt (blk + 1)).scur = (stateAt blk).scur + (stateAt (blk + 1)).bits.sum := by
    change (stepBlock blk (stateAt blk)).scur = (stateAt blk).scur + (stateAt (blk + 1)).bits.sum
    rw [stepBlock_scur blk (stateAt blk), hsum_dec]
  exact ⟨hlen, hbits, hsum_ite, hbounds, hscur⟩

private theorem stateAt_bits_bounds (blk : Nat) :
    (stateAt blk).bits.length = 64 ∧
    (∀ i : Nat, i < 64 → (stateAt blk).bits.getD i 0 = 0 ∨ (stateAt blk).bits.getD i 0 = 1) ∧
    (1 ≤ blk → 40 ≤ (stateAt blk).bits.sum ∧ (stateAt blk).bits.sum ≤ 41) := by
  cases blk with
  | zero =>
    refine ⟨by decide, ?_, by intro h; omega⟩
    intro i hi
    have hm : i ∈ List.range 64 := List.mem_range.mpr hi
    exact (by decide : ∀ x ∈ List.range 64,
      initBlockState.bits.getD x 0 = 0 ∨ initBlockState.bits.getD x 0 = 1) i hm
  | succ blk' =>
    have hs := stateAt_step_bits_scur blk'
    exact ⟨hs.1, hs.2.1, fun _ => hs.2.2.2.1⟩

private theorem stateAt_j_pos_bounds (blk : Nat) :
    1 ≤ (stateAt blk).j ∧ (stateAt blk).posInRec ≤ recBlocks (stateAt blk).j := by
  induction blk with
  | zero =>
    have hpos0 : (stateAt 0).posInRec ≤ recBlocks (stateAt 0).j := by
      change 0 ≤ recBlocks 1; omega
    exact ⟨by decide, hpos0⟩
  | succ blk ih =>
    rcases ih with ⟨hj1, hpos_le⟩
    change 1 ≤ (stepBlock blk (stateAt blk)).j ∧
      (stepBlock blk (stateAt blk)).posInRec ≤ recBlocks (stepBlock blk (stateAt blk)).j
    by_cases h0 : (stateAt blk).posInRec = 0
    · obtain ⟨hj_eq, hp_eq⟩ := stepBlock_j_zero blk (stateAt blk) h0
      rw [hj_eq, hp_eq]
      refine ⟨hj1, ?_⟩
      unfold recBlocks
      exact Nat.le_max_left 1 _
    · by_cases hlt : (stateAt blk).posInRec < recBlocks (stateAt blk).j
      · obtain ⟨hj_eq, hp_eq⟩ := stepBlock_j_pos_lt blk (stateAt blk) h0 hlt
        rw [hj_eq, hp_eq]
        exact ⟨hj1, by omega⟩
      · obtain ⟨hj_eq, hp_eq⟩ := stepBlock_j_pos_ge blk (stateAt blk) h0 hlt
        rw [hj_eq, hp_eq]
        exact ⟨by omega, Nat.zero_le _⟩

private theorem witnessB_zero_or_one (t : Nat) : witnessB t = 0 ∨ witnessB t = 1 := by
  unfold witnessB
  exact (stateAt_bits_bounds (t / 64)).2.1 (t % 64) (Nat.mod_lt t (by decide))

private theorem seqSum_add (b : Nat → Nat) (a c t : Nat) :
    seqSum b (a + c) t = seqSum b a t + seqSum b c (t + a) := by
  induction c with
  | zero => simp [seqSum]
  | succ c ih =>
    have h1 : a + (c + 1) = (a + c) + 1 := by omega
    rw [h1, seqSum, seqSum, ih]
    have h2 : t + (a + c) = t + a + c := by omega
    rw [h2]; omega

private theorem seqSum_le_len (b : Nat → Nat) (hb : ∀ u, b u = 0 ∨ b u = 1) (m t : Nat) :
    seqSum b m t ≤ m := by
  induction m with
  | zero => simp [seqSum]
  | succ m ih =>
    simp only [seqSum]
    have hbm : b (t + m) ≤ 1 := by rcases hb (t + m) with h | h <;> omega
    omega

private theorem witnessB_block_sum (blk : Nat) :
    seqSum witnessB 64 (64 * blk) = (stateAt blk).bits.sum := by
  have hgen : ∀ k : Nat, k ≤ 64 →
      seqSum witnessB k (64 * blk) =
      seqSum (fun i => (stateAt blk).bits.getD i 0) k 0 := by
    intro k hk
    induction k with
    | zero => simp [seqSum]
    | succ k ihk =>
      simp only [seqSum, ihk (by omega), Nat.zero_add]
      unfold witnessB
      have hdiv : (64 * blk + k) / 64 = blk := by
        have h1 : 64 * blk + k = k + 64 * blk := by omega
        rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 64), Nat.div_eq_of_lt (by omega)]
        omega
      have hmod : (64 * blk + k) % 64 = k := by
        have h1 : 64 * blk + k = k + 64 * blk := by omega
        rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [hdiv, hmod]
  rw [hgen 64 (Nat.le_refl _)]
  exact seqSum_getD_64 _ (stateAt_bits_bounds blk).1

private theorem mul_lt_mul_pos_s5c2 {a b c d : Nat} (h1 : a < b) (h2 : c < d)
    (hc : 0 < c) (hb : 0 < b) : a * c < b * d :=
  Nat.lt_trans (Nat.mul_lt_mul_of_pos_right h1 hc) (Nat.mul_lt_mul_of_pos_left h2 hb)

private theorem scur_step_sandwich (s k : Nat)
    (hlo : 2 ^ k < 3 ^ s) (hhi : 3 ^ s < 3 * 2 ^ k) :
    let w := if 3 ^ (s + 40) ≤ 2 ^ (k + 64) then 41 else 40
    2 ^ (k + 64) < 3 ^ (s + w) ∧ 3 ^ (s + w) < 3 * 2 ^ (k + 64) := by
  have h40_lt : 3 ^ 40 < 2 ^ 64 := by decide
  have h2_lt41 : 2 ^ 64 < 3 ^ 41 := by decide
  intro w
  dsimp only [w]
  by_cases h41 : 3 ^ (s + 40) ≤ 2 ^ (k + 64)
  · rw [if_pos h41, Nat.pow_add 2 k 64]
    have hlo' : 2 ^ k * 2 ^ 64 < 3 ^ (s + 41) := by
      rw [Nat.pow_add 3 s 41]
      exact mul_lt_mul_pos_s5c2 hlo h2_lt41 (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    have h41' : 3 ^ (s + 40) ≤ 2 ^ k * 2 ^ 64 := by
      rw [← Nat.pow_add 2 k 64]
      exact h41
    have hhi' : 3 ^ (s + 41) < 3 * (2 ^ k * 2 ^ 64) := by
      have hle : 3 ^ (s + 41) ≤ 3 * (2 ^ k * 2 ^ 64) := by
        rw [Nat.pow_succ 3 (s + 40), Nat.mul_comm]
        exact Nat.mul_le_mul_left 3 h41'
      have hne : 3 ^ (s + 41) ≠ 3 * (2 ^ k * 2 ^ 64) := by
        intro heq
        have h3s : 3 ^ (s + 41) = 3 * 3 ^ (s + 40) := by
          rw [Nat.pow_succ, Nat.mul_comm]
        rw [h3s] at heq
        have hdiv : 3 ^ (s + 40) = 2 ^ k * 2 ^ 64 :=
          Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) heq
        rw [← Nat.pow_add 2 k 64] at hdiv
        have hmod3 : 3 ^ (s + 40) % 3 = 0 := by
          have h3p : 3 ^ (s + 40) = 3 * 3 ^ (s + 39) := by
            have hex : s + 40 = (s + 39) + 1 := by omega
            rw [hex, Nat.pow_succ, Nat.mul_comm]
          rw [h3p, Nat.mul_mod_right]
        have h2m := pow2_mod3_ne_zero (k + 64)
        rw [← hdiv, hmod3] at h2m
        rcases h2m with h | h <;> exact absurd h (by decide)
      exact Nat.lt_of_le_of_ne hle hne
    exact ⟨hlo', hhi'⟩
  · rw [if_neg h41, Nat.pow_add 2 k 64]
    have hlo' : 2 ^ k * 2 ^ 64 < 3 ^ (s + 40) := by
      rw [← Nat.pow_add 2 k 64]
      exact Nat.lt_of_not_ge h41
    have hhi' : 3 ^ (s + 40) < 3 * (2 ^ k * 2 ^ 64) := by
      rw [Nat.pow_add 3 s 40]
      have h1 : 3 ^ s * 3 ^ 40 < (3 * 2 ^ k) * 2 ^ 64 :=
        mul_lt_mul_pos_s5c2 hhi h40_lt (Nat.pow_pos (by decide)) (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
      rwa [Nat.mul_assoc] at h1
    exact ⟨hlo', hhi'⟩

private theorem stateAt_scur_bounds (blk : Nat) :
    2 ^ (64 * (blk + 1) + 37) < 3 ^ (stateAt blk).scur ∧
    3 ^ (stateAt blk).scur < 3 * 2 ^ (64 * (blk + 1) + 37) ∧
    seqSum witnessB (64 * (blk + 1)) 0 = (stateAt blk).scur := by
  induction blk with
  | zero =>
    have hseq : seqSum witnessB 64 0 = (stateAt 0).scur := by
      have hb := witnessB_block_sum 0
      rw [Nat.mul_zero] at hb
      rw [hb]
      decide
    exact ⟨by decide, by decide, hseq⟩
  | succ blk ih =>
    rcases ih with ⟨hlo, hhi, hseq⟩
    have hst := stateAt_step_bits_scur blk
    have hsum_ite := hst.2.2.1
    have hscur_eq := hst.2.2.2.2
    have hsand := scur_step_sandwich (stateAt blk).scur (64 * (blk + 1) + 37) hlo hhi
    have hexp : 64 * (blk + 1) + 37 + 64 = 64 * (blk + 2) + 37 := by omega
    rw [hexp] at hsand
    have hsand' : 2 ^ (64 * (blk + 2) + 37) < 3 ^ (stateAt (blk + 1)).scur ∧
        3 ^ (stateAt (blk + 1)).scur < 3 * 2 ^ (64 * (blk + 2) + 37) := by
      rw [hscur_eq, hsum_ite]
      exact hsand
    have hseq' : seqSum witnessB (64 * (blk + 2)) 0 = (stateAt (blk + 1)).scur := by
      have h64_eq : 64 * (blk + 2) = 64 * (blk + 1) + 64 := by omega
      rw [h64_eq, seqSum_add, Nat.zero_add, hseq, witnessB_block_sum (blk + 1), ← hscur_eq]
    exact ⟨hsand'.1, hsand'.2, hseq'⟩

private theorem witnessB_subblock_zeros_le_24 (blk i len : Nat) (hblk : 1 ≤ blk) (hhi : i + len ≤ 64) :
    len ≤ seqSum witnessB len (64 * blk + i) + 24 := by
  have hfull := witnessB_block_sum blk
  have hsum_ge40 : 40 ≤ (stateAt blk).bits.sum := (stateAt_bits_bounds blk).2.2 hblk |>.1
  have hsplit : seqSum witnessB 64 (64 * blk) =
      seqSum witnessB i (64 * blk) + seqSum witnessB len (64 * blk + i) +
      seqSum witnessB (64 - (i + len)) (64 * blk + i + len) := by
    have h1 := seqSum_add witnessB (i + len) (64 - (i + len)) (64 * blk)
    have h64 : i + len + (64 - (i + len)) = 64 := by omega
    rw [h64] at h1
    have h2 := seqSum_add witnessB i len (64 * blk)
    have h3 : 64 * blk + (i + len) = 64 * blk + i + len := by omega
    rw [h1, h2, h3]
  have hle1 := seqSum_le_len witnessB witnessB_zero_or_one i (64 * blk)
  have hle2 := seqSum_le_len witnessB witnessB_zero_or_one (64 - (i + len)) (64 * blk + i + len)
  omega

private theorem witnessB_subblock_sum_le_41 (blk i len : Nat) (hblk : 1 ≤ blk) (hhi : i + len ≤ 64) :
    seqSum witnessB len (64 * blk + i) ≤ 41 := by
  have hfull := witnessB_block_sum blk
  have hsum_le41 : (stateAt blk).bits.sum ≤ 41 := (stateAt_bits_bounds blk).2.2 hblk |>.2
  have hsplit : seqSum witnessB 64 (64 * blk) =
      seqSum witnessB i (64 * blk) + seqSum witnessB len (64 * blk + i) +
      seqSum witnessB (64 - (i + len)) (64 * blk + i + len) := by
    have h1 := seqSum_add witnessB (i + len) (64 - (i + len)) (64 * blk)
    have h64 : i + len + (64 - (i + len)) = 64 := by omega
    rw [h64] at h1
    have h2 := seqSum_add witnessB i len (64 * blk)
    have h3 : 64 * blk + (i + len) = 64 * blk + i + len := by omega
    rw [h1, h2, h3]
  omega

private theorem witnessB_inEK (k : Nat) (hk : 1 ≤ k) :
    2 ^ k < 3 ^ seqSum witnessB k 0 := by
  by_cases hk64 : k ≤ 64
  · have hblk0 : ∀ t < 64, witnessB t = 1 := by
      intro t ht
      unfold witnessB
      have hdiv : t / 64 = 0 := Nat.div_eq_of_lt ht
      have hmod : t % 64 = t := Nat.mod_eq_of_lt ht
      rw [hdiv, hmod]
      have hm : t ∈ List.range 64 := List.mem_range.mpr ht
      exact (by decide : ∀ x ∈ List.range 64, initBlockState.bits.getD x 0 = 1) t hm
    have hseq : seqSum witnessB k 0 = k := by
      have hgen : ∀ m : Nat, m ≤ 64 → seqSum witnessB m 0 = m := by
        intro m hm
        induction m with
        | zero => simp [seqSum]
        | succ m ihm =>
          simp only [seqSum, ihm (by omega), Nat.zero_add, hblk0 m (by omega)]
      exact hgen k hk64
    rw [hseq]
    exact pow_lt_pow_left_s5c2 (by decide : 2 < 3) hk
  · let q := k / 64
    let r := k % 64
    have hq1 : 1 ≤ q := by dsimp [q]; omega
    have hr64 : r < 64 := Nat.mod_lt k (by decide)
    have hkq : k = 64 * q + r := by
      have h := Nat.div_add_mod k 64; exact h.symm
    have hsand := stateAt_scur_bounds (q - 1)
    have hq_eq : q - 1 + 1 = q := by omega
    rw [hq_eq] at hsand
    have hpref_zeros := witnessB_subblock_zeros_le_24 q 0 r hq1 (by omega)
    rw [Nat.add_zero] at hpref_zeros
    have hsplit := seqSum_add witnessB (64 * q) r 0
    rw [Nat.zero_add, ← hkq] at hsplit
    have h1 : 2 ^ k ≤ 2 ^ (64 * q + 24) * 2 ^ seqSum witnessB r (64 * q) := by
      have hexp : k ≤ 64 * q + 24 + seqSum witnessB r (64 * q) := by
        dsimp [q, r] at hkq hpref_zeros ⊢
        omega
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
      rwa [Nat.pow_add] at hpow
    have h2 : 2 ^ (64 * q + 24) < 3 ^ seqSum witnessB (64 * q) 0 := by
      have hlt : 2 ^ (64 * q + 24) < 2 ^ (64 * q + 37) := by
        rw [Nat.pow_add 2 (64 * q) 24, Nat.pow_add 2 (64 * q) 37]
        exact Nat.mul_lt_mul_of_pos_left (by decide : 2 ^ 24 < 2 ^ 37) (Nat.pow_pos (by decide))
      exact Nat.lt_trans hlt (by rw [hsand.2.2]; exact hsand.1)
    have h3 : 2 ^ seqSum witnessB r (64 * q) ≤ 3 ^ seqSum witnessB r (64 * q) :=
      Nat.pow_le_pow_left (by decide : 2 ≤ 3) _
    have hmul : 2 ^ (64 * q + 24) * 2 ^ seqSum witnessB r (64 * q) <
        3 ^ seqSum witnessB (64 * q) 0 * 3 ^ seqSum witnessB r (64 * q) := by
      have hA : 2 ^ (64 * q + 24) * 2 ^ seqSum witnessB r (64 * q) <
          3 ^ seqSum witnessB (64 * q) 0 * 2 ^ seqSum witnessB r (64 * q) :=
        Nat.mul_lt_mul_of_pos_right h2 (Nat.pow_pos (by decide))
      have hB : 3 ^ seqSum witnessB (64 * q) 0 * 2 ^ seqSum witnessB r (64 * q) ≤
          3 ^ seqSum witnessB (64 * q) 0 * 3 ^ seqSum witnessB r (64 * q) :=
        Nat.mul_le_mul_left _ h3
      exact Nat.lt_of_lt_of_le hA hB
    rw [hsplit, Nat.pow_add 3]
    exact Nat.lt_of_le_of_lt h1 hmul

private theorem witnessB_B0_bounds (t m : Nat) :
    2 ^ m ≤ 2 ^ 128 * 3 ^ seqSum witnessB m t ∧
    3 ^ seqSum witnessB m t ≤ 3 ^ 192 * 2 ^ m := by
  cases m with
  | zero => simp [seqSum]
  | succ m' =>
    let m := m' + 1
    let k₁ := t / 64
    let k₂ := (t + m) / 64
    by_cases hsame : k₁ = k₂
    · have hm63 : m ≤ 63 := by
        have h1 : t = 64 * k₁ + t % 64 := (Nat.div_add_mod t 64).symm
        have h2 : t + m = 64 * k₂ + (t + m) % 64 := (Nat.div_add_mod (t + m) 64).symm
        have hmod1 : t % 64 < 64 := Nat.mod_lt t (by decide)
        have hmod2 : (t + m) % 64 < 64 := Nat.mod_lt (t + m) (by decide)
        omega
      have hS_le : seqSum witnessB m t ≤ 63 :=
        Nat.le_trans (seqSum_le_len witnessB witnessB_zero_or_one m t) hm63
      refine ⟨?_, ?_⟩
      · have h1 : 2 ^ m ≤ 2 ^ 128 := Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : 2 ^ 128 ≤ 2 ^ 128 * 3 ^ seqSum witnessB m t :=
          Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
        exact Nat.le_trans h1 h2
      · have h1 : 3 ^ seqSum witnessB m t ≤ 3 ^ 192 :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : 3 ^ 192 ≤ 3 ^ 192 * 2 ^ m :=
          Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
        exact Nat.le_trans h1 h2
    · have hk12 : k₁ < k₂ := by
        have h1 : 64 * k₁ + t % 64 = t := Nat.div_add_mod t 64
        have h2 : 64 * k₂ + (t + m) % 64 = t + m := Nat.div_add_mod (t + m) 64
        have hm1 : t % 64 < 64 := Nat.mod_lt t (by decide)
        have hm2 : (t + m) % 64 < 64 := Nat.mod_lt (t + m) (by decide)
        dsimp [k₁, k₂] at hsame ⊢
        omega
      let u := 64 * (k₁ + 1)
      let v := 64 * k₂
      have hu_ge : t ≤ u := by
        have h1 : t = 64 * k₁ + t % 64 := (Nat.div_add_mod t 64).symm
        have hmod : t % 64 < 64 := Nat.mod_lt t (by decide)
        dsimp [u]; omega
      have huv : u ≤ v := by dsimp [u, v]; omega
      have hv_le : v ≤ t + m := by
        have h2 : t + m = 64 * k₂ + (t + m) % 64 := (Nat.div_add_mod (t + m) 64).symm
        dsimp [v]; omega
      let len1 := u - t
      let lenMid := v - u
      let len2v := t + m - v
      have hlen_sum : len1 + lenMid + len2v = m := by dsimp [len1, lenMid, len2v]; omega
      let S1 := seqSum witnessB len1 t
      let SM := seqSum witnessB lenMid u
      let S2 := seqSum witnessB len2v v
      have hS_split : seqSum witnessB m t = S1 + SM + S2 := by
        have ha := seqSum_add witnessB (len1 + lenMid) len2v t
        have hb := seqSum_add witnessB len1 lenMid t
        have h1 : len1 + lenMid + len2v = m := hlen_sum
        have h2 : t + len1 = u := by dsimp [len1]; omega
        have h3 : t + (len1 + lenMid) = v := by dsimp [len1, lenMid]; omega
        rw [h1] at ha
        rw [h2] at hb
        rw [h3] at ha
        rw [ha, hb]
      have hsand_u := stateAt_scur_bounds k₁
      have hsand_v := stateAt_scur_bounds (k₂ - 1)
      have hk2_eq : k₂ - 1 + 1 = k₂ := by omega
      rw [hk2_eq] at hsand_v
      have hS_uv : seqSum witnessB v 0 = seqSum witnessB u 0 + SM := by
        have h := seqSum_add witnessB u lenMid 0
        have hu0 : u + lenMid = v := by dsimp [lenMid]; omega
        rwa [Nat.zero_add, hu0] at h
      have hmid_lo : 2 ^ lenMid < 3 * 3 ^ SM := by
        have h1 : 3 ^ seqSum witnessB u 0 * 2 ^ lenMid <
            3 * 2 ^ (64 * (k₁ + 1) + 37) * 2 ^ lenMid :=
          Nat.mul_lt_mul_of_pos_right (by rw [hsand_u.2.2]; exact hsand_u.2.1) (Nat.pow_pos (by decide))
        have h2 : 3 * 2 ^ (64 * (k₁ + 1) + 37) * 2 ^ lenMid = 3 * 2 ^ (64 * k₂ + 37) := by
          have hexp : 64 * (k₁ + 1) + 37 + lenMid = 64 * k₂ + 37 := by dsimp [lenMid, u, v]; omega
          rw [Nat.mul_assoc, ← Nat.pow_add 2, hexp]
        have h3 : 3 * 2 ^ (64 * k₂ + 37) < 3 * (3 ^ seqSum witnessB u 0 * 3 ^ SM) := by
          have h3a : 3 * 2 ^ (64 * k₂ + 37) < 3 * 3 ^ seqSum witnessB v 0 :=
            Nat.mul_lt_mul_of_pos_left (by rw [hsand_v.2.2]; exact hsand_v.1) (by decide)
          rwa [hS_uv, Nat.pow_add 3] at h3a
        have hlt : 3 ^ seqSum witnessB u 0 * 2 ^ lenMid < 3 * (3 ^ seqSum witnessB u 0 * 3 ^ SM) :=
          Nat.lt_trans h1 (by rw [h2]; exact h3)
        have hR : 3 * (3 ^ seqSum witnessB u 0 * 3 ^ SM) = 3 ^ seqSum witnessB u 0 * (3 * 3 ^ SM) := by ac_rfl
        rw [hR] at hlt
        exact Nat.lt_of_mul_lt_mul_left hlt
      have hmid_hi : 3 ^ SM < 3 * 2 ^ lenMid := by
        have h1 : 2 ^ (64 * (k₁ + 1) + 37) * 3 ^ SM < 3 ^ seqSum witnessB u 0 * 3 ^ SM :=
          Nat.mul_lt_mul_of_pos_right (by rw [hsand_u.2.2]; exact hsand_u.1) (Nat.pow_pos (by decide))
        have h2 : 3 ^ seqSum witnessB u 0 * 3 ^ SM = 3 ^ seqSum witnessB v 0 := by
          rw [hS_uv, Nat.pow_add]
        have h3 : 3 ^ seqSum witnessB v 0 < 3 * 2 ^ (64 * k₂ + 37) := by
          rw [hsand_v.2.2]; exact hsand_v.2.1
        have h4 : 3 * 2 ^ (64 * k₂ + 37) = 2 ^ (64 * (k₁ + 1) + 37) * (3 * 2 ^ lenMid) := by
          have hexp : 64 * (k₁ + 1) + 37 + lenMid = 64 * k₂ + 37 := by dsimp [lenMid, u, v]; omega
          rw [← hexp, Nat.pow_add 2 (64 * (k₁ + 1) + 37) lenMid,
            Nat.mul_left_comm 3 (2 ^ (64 * (k₁ + 1) + 37)) (2 ^ lenMid)]
        have hlt := Nat.lt_trans h1 (by rw [h2]; exact h3)
        rw [h4] at hlt
        exact Nat.lt_of_mul_lt_mul_left hlt
      have hzero1 : len1 ≤ S1 + 24 := by
        by_cases hk1_0 : k₁ = 0
        · have hsub : t + len1 ≤ 64 := by dsimp [len1, u]; omega
          have hblk0 : ∀ x < 64, witnessB x = 1 := by
            intro x hx; unfold witnessB
            rw [Nat.div_eq_of_lt hx, Nat.mod_eq_of_lt hx]
            have hm : x ∈ List.range 64 := List.mem_range.mpr hx
            exact (by decide : ∀ y ∈ List.range 64, initBlockState.bits.getD y 0 = 1) x hm
          have hS1_eq : S1 = len1 := by
            have hgen : ∀ l : Nat, l ≤ len1 → seqSum witnessB l t = l := by
              intro l hl
              induction l with
              | zero => rfl
              | succ l ihl =>
                have hstep : seqSum witnessB (l + 1) t = seqSum witnessB l t + witnessB (t + l) := rfl
                have hx : t + l < 64 := by omega
                rw [hstep, ihl (by omega), hblk0 (t + l) hx]
            exact hgen len1 (Nat.le_refl _)
          omega
        · have h1 : t = 64 * k₁ + t % 64 := (Nat.div_add_mod t 64).symm
          have hlen1_eq : len1 = 64 - t % 64 := by dsimp [len1, u]; omega
          have hw := witnessB_subblock_zeros_le_24 k₁ (t % 64) len1 (by omega) (by omega)
          have ht_eq : 64 * k₁ + t % 64 = t := by omega
          rwa [ht_eq] at hw
      have hzero2 : len2v ≤ S2 + 24 := by
        have hlen2_le : len2v ≤ 64 := by
          have h2 : t + m = 64 * k₂ + (t + m) % 64 := (Nat.div_add_mod (t + m) 64).symm
          have hmod : (t + m) % 64 < 64 := Nat.mod_lt (t + m) (by decide)
          dsimp [len2v, v]; omega
        have hw := witnessB_subblock_zeros_le_24 k₂ 0 len2v (by omega) (by omega)
        rwa [Nat.add_zero] at hw
      have hS1_le : S1 ≤ 64 := by
        have hlen1_le : len1 ≤ 64 := by
          have h1 : t = 64 * k₁ + t % 64 := (Nat.div_add_mod t 64).symm
          dsimp [len1, u]; omega
        exact Nat.le_trans (seqSum_le_len witnessB witnessB_zero_or_one len1 t) hlen1_le
      have hS2_le : S2 ≤ 41 := by
        have hlen2_le : len2v ≤ 64 := by
          have h2 : t + m = 64 * k₂ + (t + m) % 64 := (Nat.div_add_mod (t + m) 64).symm
          have hmod : (t + m) % 64 < 64 := Nat.mod_lt (t + m) (by decide)
          dsimp [len2v, v]; omega
        exact witnessB_subblock_sum_le_41 k₂ 0 len2v (by omega) (by omega)
      refine ⟨?_, ?_⟩
      · have hexp : m ≤ lenMid + S1 + S2 + 48 := by omega
        have hp1 : 2 ^ m ≤ 2 ^ 48 * 2 ^ lenMid * 2 ^ (S1 + S2) := by
          have h := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
          rw [Nat.pow_add 2 (lenMid + S1 + S2) 48, Nat.add_assoc lenMid S1 S2,
            Nat.pow_add 2 lenMid (S1 + S2)] at h
          have hR : 2 ^ lenMid * 2 ^ (S1 + S2) * 2 ^ 48 = 2 ^ 48 * 2 ^ lenMid * 2 ^ (S1 + S2) := by ac_rfl
          omega
        have hlt2 : 2 ^ 48 * 2 ^ lenMid * 2 ^ (S1 + S2) < 2 ^ 48 * (3 * 3 ^ SM) * 3 ^ (S1 + S2) := by
          have hA : 2 ^ 48 * 2 ^ lenMid < 2 ^ 48 * (3 * 3 ^ SM) :=
            Nat.mul_lt_mul_of_pos_left hmid_lo (Nat.pow_pos (by decide))
          have hB := Nat.mul_lt_mul_of_pos_right hA (Nat.pow_pos (by decide) : 0 < 2 ^ (S1 + S2))
          have hC : 2 ^ 48 * (3 * 3 ^ SM) * 2 ^ (S1 + S2) ≤ 2 ^ 48 * (3 * 3 ^ SM) * 3 ^ (S1 + S2) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)
          exact Nat.lt_of_lt_of_le hB hC
        have h3_le : 2 ^ 48 * (3 * 3 ^ SM) * 3 ^ (S1 + S2) ≤ 2 ^ 128 * 3 ^ seqSum witnessB m t := by
          have h48_3 : 2 ^ 48 * 3 ≤ 2 ^ 128 := by decide
          have hR : 2 ^ 48 * (3 * 3 ^ SM) * 3 ^ (S1 + S2) = (2 ^ 48 * 3) * 3 ^ seqSum witnessB m t := by
            rw [hS_split, Nat.pow_add 3 (S1 + SM) S2, Nat.pow_add 3 S1 SM, Nat.pow_add 3 S1 S2]
            ac_rfl
          rw [hR]
          exact Nat.mul_le_mul_right _ h48_3
        exact Nat.le_trans hp1 (Nat.le_trans (Nat.le_of_lt hlt2) h3_le)
      · have hS12 : S1 + S2 ≤ 105 := by omega
        have h1 : 3 ^ seqSum witnessB m t = 3 ^ (S1 + S2) * 3 ^ SM := by
          rw [hS_split, Nat.pow_add 3 (S1 + SM) S2, Nat.pow_add 3 S1 SM, Nat.pow_add 3 S1 S2]
          ac_rfl
        have h2 : 3 ^ (S1 + S2) * 3 ^ SM < 3 ^ (S1 + S2) * (3 * 2 ^ lenMid) :=
          Nat.mul_lt_mul_of_pos_left hmid_hi (Nat.pow_pos (by decide))
        have h3 : 3 ^ (S1 + S2) * (3 * 2 ^ lenMid) ≤ 3 ^ 192 * 2 ^ m := by
          have h106 : 3 ^ (S1 + S2) * 3 ≤ 3 ^ 192 := by
            rw [← Nat.pow_succ]
            exact Nat.pow_le_pow_right (by decide) (by omega)
          have hlen_le : lenMid ≤ m := by omega
          have h2m : 2 ^ lenMid ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hlen_le
          have hL : 3 ^ (S1 + S2) * (3 * 2 ^ lenMid) = (3 ^ (S1 + S2) * 3) * 2 ^ lenMid := by ac_rfl
          rw [hL]
          exact Nat.mul_le_mul h106 h2m
        rw [h1]
        exact Nat.le_of_lt (Nat.lt_of_lt_of_le h2 h3)

def syncBlockIdx : Nat → Nat
  | 0 => 1
  | j + 1 => syncBlockIdx j + 1 + recBlocks (j + 1)

private theorem recBlocks_pos (j : Nat) : 1 ≤ recBlocks j := by
  unfold recBlocks; exact Nat.le_max_left 1 _

private theorem syncBlockIdx_lower_bound (j : Nat) : 1 + 2 * j ≤ syncBlockIdx j := by
  induction j with
  | zero => simp [syncBlockIdx]
  | succ j ih =>
    simp only [syncBlockIdx]
    have h1 := recBlocks_pos (j + 1)
    omega

private theorem syncBlockIdx_strict_mono {j₁ j₂ : Nat} (h : j₁ < j₂) :
    syncBlockIdx j₁ < syncBlockIdx j₂ := by
  have hle : ∀ d : Nat, syncBlockIdx j₁ + 2 * d ≤ syncBlockIdx (j₁ + d) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 : j₁ + (d + 1) = (j₁ + d) + 1 := by omega
      rw [h1, syncBlockIdx]
      have hr := recBlocks_pos (j₁ + d + 1)
      omega
  have hsub : j₂ = j₁ + (j₂ - j₁) := by omega
  have hge : 1 ≤ j₂ - j₁ := by omega
  have h1 := hle (j₂ - j₁)
  rw [← hsub] at h1
  omega

private theorem stateAt_syncBlock_structure (j : Nat) :
    (stateAt (syncBlockIdx j - 1)).j = j + 1 ∧
    (stateAt (syncBlockIdx j - 1)).posInRec = 0 ∧
    (∀ d : Nat, d < recBlocks (j + 1) →
      (stateAt (syncBlockIdx j + d)).j = j + 1 ∧
      (stateAt (syncBlockIdx j + d)).posInRec = d + 1) := by
  induction j with
  | zero =>
    have h0 : (stateAt (syncBlockIdx 0 - 1)).j = 1 ∧ (stateAt (syncBlockIdx 0 - 1)).posInRec = 0 := by
      exact ⟨rfl, rfl⟩
    refine ⟨h0.1, h0.2, ?_⟩
    intro d hd
    induction d with
    | zero =>
      change (stepBlock 0 (stateAt 0)).j = 1 ∧ (stepBlock 0 (stateAt 0)).posInRec = 1
      exact stepBlock_j_zero 0 (stateAt 0) rfl
    | succ d ihd =>
      have ih_prev := ihd (by omega)
      have hlt : (stateAt (syncBlockIdx 0 + d)).posInRec < recBlocks (stateAt (syncBlockIdx 0 + d)).j := by
        rw [ih_prev.1, ih_prev.2]; omega
      have hne : (stateAt (syncBlockIdx 0 + d)).posInRec ≠ 0 := by rw [ih_prev.2]; omega
      have hstep := stepBlock_j_pos_lt (syncBlockIdx 0 + d) (stateAt (syncBlockIdx 0 + d)) hne hlt
      rw [ih_prev.1, ih_prev.2] at hstep
      have hblk : syncBlockIdx 0 + (d + 1) = (syncBlockIdx 0 + d) + 1 := by omega
      rw [hblk]
      exact hstep
  | succ j ih =>
    rcases ih with ⟨_, _, ih_d⟩
    have hm_pos := recBlocks_pos (j + 1)
    have hlast := ih_d (recBlocks (j + 1) - 1) (by omega)
    have hstep_idx : syncBlockIdx (j + 1) - 1 = (syncBlockIdx j + (recBlocks (j + 1) - 1)) + 1 := by
      simp only [syncBlockIdx]; omega
    have hne : (stateAt (syncBlockIdx j + (recBlocks (j + 1) - 1))).posInRec ≠ 0 := by
      rw [hlast.2]; omega
    have hge : ¬ (stateAt (syncBlockIdx j + (recBlocks (j + 1) - 1))).posInRec <
        recBlocks (stateAt (syncBlockIdx j + (recBlocks (j + 1) - 1))).j := by
      rw [hlast.1, hlast.2]; omega
    have hpre := stepBlock_j_pos_ge (syncBlockIdx j + (recBlocks (j + 1) - 1))
      (stateAt (syncBlockIdx j + (recBlocks (j + 1) - 1))) hne hge
    rw [hlast.1] at hpre
    have hsync_pre : (stateAt (syncBlockIdx (j + 1) - 1)).j = j + 2 ∧
        (stateAt (syncBlockIdx (j + 1) - 1)).posInRec = 0 := by
      rw [hstep_idx]
      exact hpre
    refine ⟨hsync_pre.1, hsync_pre.2, ?_⟩
    intro d hd
    induction d with
    | zero =>
      have h1 : syncBlockIdx (j + 1) + 0 = (syncBlockIdx (j + 1) - 1) + 1 := by
        simp only [syncBlockIdx]; omega
      rw [h1]
      have hs := stepBlock_j_zero (syncBlockIdx (j + 1) - 1) (stateAt (syncBlockIdx (j + 1) - 1)) hsync_pre.2
      rw [hsync_pre.1] at hs
      exact hs
    | succ d ihd =>
      have ih_prev := ihd (by omega)
      have hlt : (stateAt (syncBlockIdx (j + 1) + d)).posInRec <
          recBlocks (stateAt (syncBlockIdx (j + 1) + d)).j := by
        rw [ih_prev.1, ih_prev.2]; omega
      have hne' : (stateAt (syncBlockIdx (j + 1) + d)).posInRec ≠ 0 := by rw [ih_prev.2]; omega
      have hstep := stepBlock_j_pos_lt (syncBlockIdx (j + 1) + d) (stateAt (syncBlockIdx (j + 1) + d)) hne' hlt
      rw [ih_prev.1, ih_prev.2] at hstep
      have hblk : syncBlockIdx (j + 1) + (d + 1) = (syncBlockIdx (j + 1) + d) + 1 := by omega
      rw [hblk]
      exact hstep

private theorem stateAt_is_syncBlock (j : Nat) :
    ∃ is41 : Bool, (stateAt (syncBlockIdx j)).bits = syncBlock is41 := by
  have h1 : syncBlockIdx j = (syncBlockIdx j - 1) + 1 := by
    have hb := syncBlockIdx_lower_bound j; omega
  have hst := stateAt_syncBlock_structure j
  exact ⟨_, by
    rw [h1]
    exact stepBlock_bits_zero (syncBlockIdx j - 1) (stateAt (syncBlockIdx j - 1)) hst.2.1⟩

private theorem stateAt_is_payloadBlock (j d : Nat) (hd : d < recBlocks (j + 1)) :
    ∃ is41 : Bool, (stateAt (syncBlockIdx j + 1 + d)).bits = payloadBlock is41 (recVal47 (j + 1) d) := by
  have hst := (stateAt_syncBlock_structure j).2.2 d hd
  have hne : (stateAt (syncBlockIdx j + d)).posInRec ≠ 0 := by rw [hst.2]; omega
  have hblk : syncBlockIdx j + 1 + d = (syncBlockIdx j + d) + 1 := by omega
  exact ⟨_, by
    rw [hblk]
    change (stepBlock (syncBlockIdx j + d) (stateAt (syncBlockIdx j + d))).bits = _
    rw [stepBlock_bits_pos (syncBlockIdx j + d) (stateAt (syncBlockIdx j + d)) hne, hst.1, hst.2]
    rfl⟩

private theorem block_classification (blk : Nat) (hblk : 1 ≤ blk) :
    (∃ j : Nat, blk = syncBlockIdx j) ∨
    (∃ j d : Nat, d < recBlocks (j + 1) ∧ blk = syncBlockIdx j + 1 + d) := by
  induction blk with
  | zero => omega
  | succ blk ih =>
    by_cases hb0 : blk = 0
    · subst hb0; left; exact ⟨0, rfl⟩
    · rcases ih (by omega) with ⟨j, rfl⟩ | ⟨j, d, hd, rfl⟩
      · right; exact ⟨j, 0, recBlocks_pos (j + 1), by omega⟩
      · by_cases hd1 : d + 1 < recBlocks (j + 1)
        · right; exact ⟨j, d + 1, hd1, by omega⟩
        · left; refine ⟨j + 1, ?_⟩
          simp only [syncBlockIdx]; omega

private theorem syncBlockIdx_disjoint_payload {j₁ j₂ d : Nat} (hd : d < recBlocks (j₂ + 1)) :
    syncBlockIdx j₁ ≠ syncBlockIdx j₂ + 1 + d := by
  intro heq
  by_cases hle : j₁ ≤ j₂
  · by_cases heqj : j₁ = j₂
    · subst heqj; omega
    · have hlt := syncBlockIdx_strict_mono (by omega : j₁ < j₂)
      omega
  · have hlt := syncBlockIdx_strict_mono (by omega : j₂ + 1 ≤ j₁ |> fun _ => j₂ < j₁)
    have hle1 : syncBlockIdx (j₂ + 1) ≤ syncBlockIdx j₁ := by
      by_cases he : j₂ + 1 = j₁
      · rw [he]; exact Nat.le_refl _
      · exact Nat.le_of_lt (syncBlockIdx_strict_mono (by omega))
    simp only [syncBlockIdx] at hle1
    omega

private theorem witnessB_block_getD (blk i : Nat) (hi : i < 64) :
    witnessB (64 * blk + i) = (stateAt blk).bits.getD i 0 := by
  unfold witnessB
  have h1 : 64 * blk + i = i + 64 * blk := by omega
  have hdiv : (64 * blk + i) / 64 = blk := by
    rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 64), Nat.div_eq_of_lt hi]; omega
  have hmod : (64 * blk + i) % 64 = i := by
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  rw [hdiv, hmod]

private theorem stateAt_boundary_bits (blk : Nat) :
    ((stateAt blk).bits.getD 62 0 = 1 ∨ (stateAt blk).bits.getD 63 0 = 1) ∧
    ((stateAt blk).bits.getD 0 0 = 1 ∨ (stateAt blk).bits.getD 1 0 = 1) := by
  cases blk with
  | zero =>
    exact ⟨Or.inl (by decide), Or.inl (by decide)⟩
  | succ blk' =>
    rcases block_classification (blk' + 1) (by omega) with ⟨j, heq⟩ | ⟨j, d, hd, heq⟩
    · obtain ⟨is41, hbits⟩ := stateAt_is_syncBlock j
      rw [← heq] at hbits
      have hs := syncBlock_spec is41
      rw [hbits]
      exact ⟨Or.inr hs.2.2.2.2.2.1, Or.inl hs.2.2.2.1⟩
    · obtain ⟨is41, hbits⟩ := stateAt_is_payloadBlock j d hd
      rw [← heq] at hbits
      have hp := payloadBlock_spec is41 (recVal47 (j + 1) d) (recVal47_lt _ _)
      rw [hbits]
      exact ⟨hp.2.2.2.1 31 (by decide), hp.2.2.2.1 0 (by decide)⟩

private theorem no_five_zeros_iff_sync (u : Nat) :
    (witnessB (u + 1) = 0 ∧ witnessB (u + 2) = 0 ∧ witnessB (u + 3) = 0 ∧
     witnessB (u + 4) = 0 ∧ witnessB (u + 5) = 0) ↔
    (∃ j : Nat, u = 64 * syncBlockIdx j) := by
  constructor
  · intro ⟨hz1, hz2, hz3, hz4, hz5⟩
    let q := (u + 1) / 64
    let r := (u + 1) % 64
    have hqr : u + 1 = 64 * q + r := (Nat.div_add_mod (u + 1) 64).symm
    have hr64 : r < 64 := Nat.mod_lt (u + 1) (by decide)
    have hbit : ∀ k : Nat, r + k < 64 → k ≤ 4 → (stateAt q).bits.getD (r + k) 0 = 0 := by
      intro k hk hle4
      have heq : u + 1 + k = 64 * q + (r + k) := by omega
      rw [← witnessB_block_getD q (r + k) hk, ← heq]
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl
      · exact hz1
      · exact hz2
      · exact hz3
      · exact hz4
      · exact hz5
    by_cases hr59 : r ≤ 59
    · by_cases hq0 : q = 0
      · have h1 : (stateAt 0).bits.getD r 0 = 1 :=
          (by decide : ∀ x ∈ List.range 64, initBlockState.bits.getD x 0 = 1) r (List.mem_range.mpr hr64)
        have hz := hbit 0 (by omega) (by omega)
        rw [hq0, Nat.add_zero, h1] at hz
        omega
      · rcases block_classification q (by omega) with ⟨j, hqj⟩ | ⟨j, d, hd, hqd⟩
        · obtain ⟨is41, hbits⟩ := stateAt_is_syncBlock j
          rw [← hqj] at hbits
          have hs := syncBlock_spec is41
          by_cases hr0 : r = 0
          · have hz := hbit 0 (by omega) (by omega)
            rw [hr0, Nat.add_zero, hbits, hs.2.2.2.1] at hz
            omega
          · by_cases hr1 : r = 1
            · refine ⟨j, ?_⟩
              omega
            · by_cases hr5 : r ≤ 5
              · have hk6 : 6 - r ≤ 4 := by omega
                have hz := hbit (6 - r) (by omega) hk6
                have hadd : r + (6 - r) = 6 := by omega
                rw [hadd, hbits, hs.2.2.2.2.1] at hz
                omega
              · by_cases hev : r % 2 = 0
                · have hk : 3 ≤ r / 2 ∧ r / 2 < 32 := by omega
                  have h2k : 2 * (r / 2) = r := by omega
                  have hz := hbit 0 (by omega) (by omega)
                  rw [Nat.add_zero, ← h2k, hbits, hs.2.2.2.2.2.2.2 (r / 2) hk.1 hk.2] at hz
                  omega
                · have hk : 3 ≤ (r + 1) / 2 ∧ (r + 1) / 2 < 32 := by omega
                  have h2k : 2 * ((r + 1) / 2) = r + 1 := by omega
                  have hz := hbit 1 (by omega) (by omega)
                  rw [← h2k, hbits, hs.2.2.2.2.2.2.2 ((r + 1) / 2) hk.1 hk.2] at hz
                  omega
        · obtain ⟨is41, hbits⟩ := stateAt_is_payloadBlock j d hd
          rw [← hqd] at hbits
          have hp := payloadBlock_spec is41 (recVal47 (j + 1) d) (recVal47_lt _ _)
          by_cases hev : r % 2 = 0
          · have hk : r / 2 < 32 := by omega
            have h2k : 2 * (r / 2) = r := by omega
            have hpair := hp.2.2.2.1 (r / 2) hk
            rw [← hbits, h2k] at hpair
            rcases hpair with h0 | h1
            · have hz := hbit 0 (by omega) (by omega)
              rw [Nat.add_zero] at hz; omega
            · have hz := hbit 1 (by omega) (by omega); omega
          · have hk : (r + 1) / 2 < 32 := by omega
            have h2k : 2 * ((r + 1) / 2) = r + 1 := by omega
            have hpair := hp.2.2.2.1 ((r + 1) / 2) hk
            rw [← hbits, h2k] at hpair
            rcases hpair with h1 | h2
            · have hz := hbit 1 (by omega) (by omega); omega
            · have hz := hbit 2 (by omega) (by omega)
              have h12 : r + 1 + 1 = r + 2 := by omega
              rw [h12] at h2; omega
    · by_cases hr62 : r ≤ 62
      · have hbd := (stateAt_boundary_bits q).1
        have h62 : (stateAt q).bits.getD 62 0 = 0 := by
          have hz := hbit (62 - r) (by omega) (by omega)
          have hadd : r + (62 - r) = 62 := by omega
          rwa [hadd] at hz
        have h63 : (stateAt q).bits.getD 63 0 = 0 := by
          have hz := hbit (63 - r) (by omega) (by omega)
          have hadd : r + (63 - r) = 63 := by omega
          rwa [hadd] at hz
        rcases hbd with h | h <;> omega
      · have hr63 : r = 63 := by omega
        have hbd := (stateAt_boundary_bits (q + 1)).2
        have h0 : (stateAt (q + 1)).bits.getD 0 0 = 0 := by
          have heq : u + 2 = 64 * (q + 1) + 0 := by omega
          rw [← witnessB_block_getD (q + 1) 0 (by decide), ← heq]
          exact hz2
        have h1 : (stateAt (q + 1)).bits.getD 1 0 = 0 := by
          have heq : u + 3 = 64 * (q + 1) + 1 := by omega
          rw [← witnessB_block_getD (q + 1) 1 (by decide), ← heq]
          exact hz3
        rcases hbd with h | h <;> omega
  · rintro ⟨j, rfl⟩
    obtain ⟨is41, hbits⟩ := stateAt_is_syncBlock j
    have hs := syncBlock_spec is41
    have hget : ∀ k : Nat, k < 5 → witnessB (64 * syncBlockIdx j + (k + 1)) = 0 := by
      intro k hk
      rw [witnessB_block_getD (syncBlockIdx j) (k + 1) (by omega), hbits]
      exact hs.2.2.2.2.2.2.1 k hk
    exact ⟨hget 0 (by decide), hget 1 (by decide), hget 2 (by decide), hget 3 (by decide), hget 4 (by decide)⟩

private theorem bitPackSeq_bit (L t i : Nat) (b : Nat → Nat)
    (hb : ∀ u : Nat, b u = 0 ∨ b u = 1) (hi : i < L) :
    (bitPackSeq L t b / 2 ^ i) % 2 = b (t + i) := by
  induction L generalizing t i with
  | zero => omega
  | succ L ih =>
    cases i with
    | zero =>
      simp only [bitPackSeq, Nat.pow_zero, Nat.div_one, Nat.add_zero]
      rcases hb t with h | h <;> simp [h]
    | succ i' =>
      simp only [bitPackSeq]
      have hdiv2 : (b t + 2 * bitPackSeq L (t + 1) b) / 2 = bitPackSeq L (t + 1) b := by
        rcases hb t with h | h <;> rw [h] <;> omega
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ i') 2, ← Nat.div_div_eq_div_mul, hdiv2]
      have hih := ih (t + 1) i' (by omega)
      have hadd : t + 1 + i' = t + (i' + 1) := by omega
      rwa [hadd] at hih

def windowBit (w i : Nat) : Nat :=
  (w / 2 ^ i) % 2

def windowBlock (w off : Nat) : List Nat :=
  (List.range 64).map (fun i => windowBit w (off + i))

def findSyncOffsets (L w : Nat) : List Nat :=
  (List.range (L - 63)).filter (fun u =>
    decide (windowBit w (u + 1) = 0 ∧ windowBit w (u + 2) = 0 ∧
            windowBit w (u + 3) = 0 ∧ windowBit w (u + 4) = 0 ∧ windowBit w (u + 5) = 0))

def reassembleChunks (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => f 0 + 2 ^ 46 * reassembleChunks (fun i => f (i + 1)) n

def countCtrlOnes (f : Nat → Nat) (idx : Nat) : Nat → Nat
  | 0 => 0
  | fuel + 1 => if f idx = 1 then 1 + countCtrlOnes f (idx + 1) fuel else 0

def reassembleBits (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => f 0 + 2 * reassembleBits (fun i => f (i + 1)) n

def decodeWindow (L w : Nat) : Nat :=
  match findSyncOffsets L w with
  | [] => 0
  | s₁ :: s₂ :: _ =>
    let mj := (s₂ - s₁) / 64 - 1
    let j := reassembleChunks (fun d => decodePayloadAuto (windowBlock w (s₁ + 64 * (d + 1))) % 2 ^ 46) mj
    64 * syncBlockIdx (j - 1) - s₁
  | [s] =>
    let a := s / 64
    let b := (L - (s + 64)) / 64
    let ctrl := fun i => decodePayloadAuto (windowBlock w (s - 64 * (i + 1))) / 2 ^ 46
    let km := countCtrlOnes ctrl 1 (a - 1)
    let mj := reassembleBits (fun r => ctrl (km + 2 + r)) km
    let a' := min a mj
    let start := mj - a'
    let jHi := reassembleChunks
      (fun r => decodePayloadAuto (windowBlock w (s - 64 * (mj - (start + r)))) % 2 ^ 46) a'
    let j1Lo := reassembleChunks (fun d => decodePayloadAuto (windowBlock w (s + 64 * (d + 1))) % 2 ^ 46) b
    let jLo := (j1Lo + 2 ^ (46 * b) - 1) % 2 ^ (46 * b)
    let B := mj - a'
    let j := jHi * 2 ^ (46 * B) + jLo % 2 ^ (46 * B)
    64 * syncBlockIdx j - s

private theorem list_range_map_getD (xs : List Nat) (hlen : xs.length = 64) :
    (List.range 64).map (fun i => xs.getD i 0) = xs := by
  have hgen : ∀ k : Nat, k ≤ xs.length →
      (List.range k).map (fun i => xs.getD i 0) = xs.take k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hlt : k < xs.length := by omega
      have htake : xs.take (k + 1) = xs.take k ++ [xs.getD k 0] := by
        clear ih hk hlen
        induction xs generalizing k with
        | nil => simp at hlt
        | cons y ys ihy =>
          cases k with
          | zero => simp [List.getD]
          | succ k' =>
            simp only [List.take_succ_cons, List.cons_append]
            congr 1
            exact ihy k' (by simp at hlt; omega)
      rw [List.range_succ, List.map_append, List.map_singleton, ih (by omega), htake]
  have h := hgen 64 (by rw [hlen]; exact Nat.le_refl _)
  have htake64 : xs.take 64 = xs := by rw [← hlen]; exact List.take_length (l := xs)
  rwa [htake64] at h

private theorem windowBlock_bitPackSeq_eq (L t off blk : Nat)
    (hoff : off + 64 ≤ L) (htoff : t + off = 64 * blk) :
    windowBlock (bitPackSeq L t witnessB) off = (stateAt blk).bits := by
  unfold windowBlock
  have hmap : (List.range 64).map (fun i => windowBit (bitPackSeq L t witnessB) (off + i)) =
      (List.range 64).map (fun i => (stateAt blk).bits.getD i 0) := by
    apply List.map_congr_left
    intro i hi
    have hi64 : i < 64 := List.mem_range.mp hi
    unfold windowBit
    rw [bitPackSeq_bit L t (off + i) witnessB witnessB_zero_or_one (by omega)]
    have hidx : t + (off + i) = 64 * blk + i := by omega
    rw [hidx, witnessB_block_getD blk i hi64]
  rw [hmap]
  exact list_range_map_getD _ (stateAt_bits_bounds blk).1

private theorem decodePayload_at_block (L t off j d : Nat)
    (hoff : off + 64 ≤ L) (hd : d < recBlocks (j + 1))
    (htoff : t + off = 64 * (syncBlockIdx j + 1 + d)) :
    decodePayloadAuto (windowBlock (bitPackSeq L t witnessB) off) = recVal47 (j + 1) d := by
  rw [windowBlock_bitPackSeq_eq L t off (syncBlockIdx j + 1 + d) hoff htoff]
  obtain ⟨is41, hbits⟩ := stateAt_is_payloadBlock j d hd
  rw [hbits]
  exact (payloadBlock_spec is41 (recVal47 (j + 1) d) (recVal47_lt _ _)).2.2.2.2

private theorem reassembleChunks_eq_mod (n count : Nat) :
    reassembleChunks (fun d => (n / 2 ^ (46 * d)) % 2 ^ 46) count = n % 2 ^ (46 * count) := by
  induction count generalizing n with
  | zero =>
    simp [reassembleChunks, Nat.mod_one]
  | succ count ih =>
    simp only [reassembleChunks]
    have hfun : (fun i => (n / 2 ^ (46 * (i + 1))) % 2 ^ 46) =
        (fun i => ((n / 2 ^ 46) / 2 ^ (46 * i)) % 2 ^ 46) := by
      funext i
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm (2 ^ (46 * i)) (2 ^ 46), Nat.div_div_eq_div_mul]
    rw [hfun, ih (n / 2 ^ 46)]
    have hpow : 2 ^ (46 * (count + 1)) = 2 ^ 46 * 2 ^ (46 * count) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    rw [hpow]
    have hmod_lt : n % 2 ^ 46 < 2 ^ 46 := Nat.mod_lt n (Nat.pow_pos (by decide))
    have hmod_lt2 : (n / 2 ^ 46) % 2 ^ (46 * count) < 2 ^ (46 * count) :=
      Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hfull : n = (2 ^ 46 * 2 ^ (46 * count)) * (n / 2 ^ 46 / 2 ^ (46 * count)) +
        (n % 2 ^ 46 + 2 ^ 46 * ((n / 2 ^ 46) % 2 ^ (46 * count))) := by
      have h0 : n = 2 ^ 46 * (n / 2 ^ 46) + n % 2 ^ 46 := (Nat.div_add_mod n (2 ^ 46)).symm
      have h1 : n / 2 ^ 46 = 2 ^ (46 * count) * (n / 2 ^ 46 / 2 ^ (46 * count)) +
          (n / 2 ^ 46) % 2 ^ (46 * count) := (Nat.div_add_mod (n / 2 ^ 46) (2 ^ (46 * count))).symm
      rw [h1, Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc,
        Nat.add_comm (2 ^ 46 * ((n / 2 ^ 46) % 2 ^ (46 * count))) (n % 2 ^ 46)] at h0
      exact h0
    have hbound : n % 2 ^ 46 + 2 ^ 46 * ((n / 2 ^ 46) % 2 ^ (46 * count)) <
        2 ^ 46 * 2 ^ (46 * count) := by
      have h1 : (n / 2 ^ 46) % 2 ^ (46 * count) + 1 ≤ 2 ^ (46 * count) := hmod_lt2
      have h2 : 2 ^ 46 * ((n / 2 ^ 46) % 2 ^ (46 * count) + 1) ≤ 2 ^ 46 * 2 ^ (46 * count) :=
        Nat.mul_le_mul_left _ h1
      rw [Nat.mul_add, Nat.mul_one] at h2
      omega
    have hmod_eq : n % (2 ^ 46 * 2 ^ (46 * count)) =
        n % 2 ^ 46 + 2 ^ 46 * ((n / 2 ^ 46) % 2 ^ (46 * count)) := by
      have hc := congrArg (· % (2 ^ 46 * 2 ^ (46 * count))) hfull
      dsimp only at hc
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hbound] at hc
      exact hc
    simpa [Nat.mul_zero, Nat.div_one] using hmod_eq.symm

private theorem reassembleChunks_shift_eq_mod (n start count : Nat) :
    reassembleChunks (fun r => (n / 2 ^ (46 * (start + r))) % 2 ^ 46) count =
      (n / 2 ^ (46 * start)) % 2 ^ (46 * count) := by
  have hfun : (fun r => (n / 2 ^ (46 * (start + r))) % 2 ^ 46) =
      (fun r => ((n / 2 ^ (46 * start)) / 2 ^ (46 * r)) % 2 ^ 46) := by
    funext r
    rw [Nat.mul_add, Nat.pow_add, Nat.div_div_eq_div_mul]
  rw [hfun]
  exact reassembleChunks_eq_mod (n / 2 ^ (46 * start)) count

private theorem reassembleBits_eq_mod (m count : Nat) :
    reassembleBits (fun r => (m / 2 ^ r) % 2) count = m % 2 ^ count := by
  induction count generalizing m with
  | zero => simp [reassembleBits, Nat.mod_one]
  | succ count ih =>
    simp only [reassembleBits]
    have hfun : (fun i => (m / 2 ^ (i + 1)) % 2) = (fun i => ((m / 2) / 2 ^ i) % 2) := by
      funext i
      rw [Nat.add_comm i 1, Nat.pow_add, Nat.pow_one, Nat.div_div_eq_div_mul]
    rw [hfun, ih (m / 2), Nat.pow_succ, Nat.mul_comm (2 ^ count) 2]
    have hrem : m % 2 + 2 * ((m / 2) % 2 ^ count) < 2 * 2 ^ count := by
      have h1 : m % 2 < 2 := Nat.mod_lt m (by decide)
      have h2 : (m / 2) % 2 ^ count < 2 ^ count := Nat.mod_lt _ (Nat.pow_pos (by decide))
      have h3 : 2 * ((m / 2) % 2 ^ count + 1) ≤ 2 * 2 ^ count := Nat.mul_le_mul_left 2 h2
      rw [Nat.mul_add, Nat.mul_one] at h3
      omega
    have hfull : m = (2 * 2 ^ count) * (m / 2 / 2 ^ count) + (m % 2 + 2 * ((m / 2) % 2 ^ count)) := by
      have h0 : m = 2 * (m / 2) + m % 2 := (Nat.div_add_mod m 2).symm
      have h1 : m / 2 = 2 ^ count * (m / 2 / 2 ^ count) + (m / 2) % 2 ^ count :=
        (Nat.div_add_mod (m / 2) (2 ^ count)).symm
      rw [h1, Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc,
        Nat.add_comm (2 * ((m / 2) % 2 ^ count)) (m % 2)] at h0
      exact h0
    have hmod_eq : m % (2 * 2 ^ count) = m % 2 + 2 * ((m / 2) % 2 ^ count) := by
      have hc := congrArg (· % (2 * 2 ^ count)) hfull
      dsimp only at hc
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem] at hc
      exact hc
    simpa [Nat.pow_zero, Nat.div_one] using hmod_eq.symm

private theorem reassembleChunks_congr (f g : Nat → Nat) (count : Nat)
    (h : ∀ i : Nat, i < count → f i = g i) :
    reassembleChunks f count = reassembleChunks g count := by
  induction count generalizing f g with
  | zero => rfl
  | succ count ih =>
    simp only [reassembleChunks]
    rw [h 0 (by omega), ih (fun i => f (i + 1)) (fun i => g (i + 1)) (fun i hi => h (i + 1) (by omega))]

private theorem reassembleBits_congr (f g : Nat → Nat) (count : Nat)
    (h : ∀ i : Nat, i < count → f i = g i) :
    reassembleBits f count = reassembleBits g count := by
  induction count generalizing f g with
  | zero => rfl
  | succ count ih =>
    simp only [reassembleBits]
    rw [h 0 (by omega), ih (fun i => f (i + 1)) (fun i => g (i + 1)) (fun i hi => h (i + 1) (by omega))]

private theorem countCtrlOnes_recCtrlBit (m a : Nat) (hm : 1 ≤ m) (ha : 2 * len2 m + 2 ≤ a) :
    countCtrlOnes (recCtrlBit m) 1 (a - 1) = len2 m := by
  let km := len2 m
  have hkm_pos : 1 ≤ km := (pow2_len2_bounds hm).1
  have hgen : ∀ idx fuel : Nat, 1 ≤ idx → idx ≤ km + 1 → km + 1 - idx ≤ fuel →
      countCtrlOnes (recCtrlBit m) idx fuel = km + 1 - idx := by
    intro idx fuel
    induction fuel generalizing idx with
    | zero =>
      intro _ _ hle
      have heq : idx = km + 1 := by omega
      subst heq
      simp [countCtrlOnes]
    | succ fuel ih =>
      intro hidx1 hidx_le hle
      by_cases hlast : idx = km + 1
      · subst hlast
        have hzero : recCtrlBit m (km + 1) = 0 := by
          unfold recCtrlBit
          have h1 : ¬ (km + 1 = 0) := by omega
          have h2 : ¬ (km + 1 ≤ km) := by omega
          rw [if_neg h1, if_neg h2, if_pos rfl]
        simp only [countCtrlOnes, hzero]
        rw [if_neg (by decide)]
        omega
      · have hone : recCtrlBit m idx = 1 := by
          unfold recCtrlBit
          have h1 : idx ≠ 0 := by omega
          have h2 : idx ≤ km := by omega
          rw [if_neg h1, if_pos h2]
        simp only [countCtrlOnes, hone, ↓reduceIte]
        have hih := ih (idx + 1) (by omega) (by omega) (by omega)
        rw [hih]; omega
  have h := hgen 1 (a - 1) (by omega) (by omega) (by omega)
  omega

private theorem len2_le_of_lt_pow2 (n k : Nat) (h : n < 2 ^ k) : len2 n ≤ k := by
  induction k generalizing n with
  | zero =>
    have hn0 : n = 0 := by simp at h; omega
    subst hn0; simp [len2]
  | succ k ih =>
    cases n with
    | zero => simp [len2]
    | succ m =>
      have hdiv : (m + 1) / 2 < 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm] at h; omega
      have hlen : len2 (m + 1) = 1 + len2 ((m + 1) / 2) := by rw [len2]
      have hk := ih ((m + 1) / 2) hdiv
      omega

private theorem recBlocks_bit_cap (j : Nat) (hj : 1 ≤ j) : j < 2 ^ (46 * recBlocks j) := by
  have hlt := (pow2_len2_bounds hj).2.2
  have hexp : len2 j ≤ 46 * recBlocks j := by
    unfold recBlocks
    have h1 : (len2 j + 45) / 46 ≤ max 1 ((len2 j + 45) / 46) := Nat.le_max_right _ _
    omega
  exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hexp)

private theorem m_44_budget (M : Nat) (hM : 44 ≤ M) :
    128 * len2 M + 336 ≤ 28 * M := by
  have hstrong : ∀ N M : Nat, M ≤ N → 44 ≤ M → 128 * len2 M + 336 ≤ 28 * M := by
    intro N
    induction N with
    | zero => intro M _ hM; omega
    | succ N ih =>
      intro M hMN hM
      by_cases h128 : M < 128
      · have hlen : len2 M ≤ 7 := len2_le_of_lt_pow2 M 7 (by
          have h2 : (128 : Nat) = 2 ^ 7 := by decide
          omega)
        omega
      · have hhalf : 44 ≤ M / 2 := by omega
        have ihh := ih (M / 2) (by omega) hhalf
        have hlen : len2 M = 1 + len2 (M / 2) := by
          cases M with | zero => omega | succ m => rw [len2]
        rw [hlen]
        omega
  exact hstrong M M (Nat.le_refl M) hM

private theorem add_lt_pow2_half (L : Nat) (hL : 4000 ≤ L) : L + 64 < 2 ^ (L / 2 + 1) := by
  have h12 : 12 + 64 < 2 ^ (12 / 2 + 1) := by decide
  have hge : ∀ k : Nat, 6 ≤ k → 2 * k + 65 < 2 ^ (k + 1) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk6 : k + 1 = 6
      · rw [hk6]; decide
      · have ihk := ih (by omega)
        rw [Nat.pow_succ, Nat.mul_comm _ 2]
        omega
  have hk6 : 6 ≤ L / 2 := by omega
  have hbound := hge (L / 2) hk6
  omega

private theorem countCtrlOnes_congr (f g : Nat → Nat) (idx fuel : Nat)
    (h : ∀ i : Nat, idx ≤ i → i < idx + fuel → f i = g i) :
    countCtrlOnes f idx fuel = countCtrlOnes g idx fuel := by
  induction fuel generalizing idx with
  | zero => rfl
  | succ fuel ih =>
    simp only [countCtrlOnes]
    rw [h idx (Nat.le_refl idx) (by omega)]
    split
    · rw [ih (idx + 1) (fun i hi1 hi2 => h i (by omega) (by omega))]
    · rfl

private theorem pairwise_filter_s5c2 {α : Type} (R : α → α → Prop) (p : α → Bool) (xs : List α)
    (hp : List.Pairwise R xs) : List.Pairwise R (xs.filter p) := by
  induction hp with
  | nil => simp
  | @cons a l ha _ ih =>
    simp only [List.filter_cons]
    split
    · exact List.pairwise_cons.mpr ⟨fun y hy => ha y (List.mem_filter.mp hy).1, ih⟩
    · exact ih

private theorem pairwise_range_lt (n : Nat) : List.Pairwise (· < ·) (List.range n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ]
    have ha : ∀ x ∈ List.range n, ∀ y ∈ [n], x < y := by
      intro x hx y hy
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
      subst hy
      exact List.mem_range.mp hx
    exact List.pairwise_append.mpr ⟨ih, List.pairwise_singleton _ _, ha⟩

private theorem no_mem_between_consec (ys : List Nat) (hp : List.Pairwise (· < ·) ys)
    {a b : Nat} {rest : List Nat} (heq : ys = a :: b :: rest)
    {u : Nat} (ha : a < u) (hb : u < b) : u ∉ ys := by
  subst heq
  intro hm
  rcases List.mem_cons.mp hm with rfl | hm1
  · omega
  · rcases List.mem_cons.mp hm1 with rfl | hm2
    · omega
    · have hbr := (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1 u hm2
      omega

private theorem findSyncOffsets_mem_iff (L t u : Nat) (hL : 64 ≤ L) :
    u ∈ findSyncOffsets L (bitPackSeq L t witnessB) ↔
      u < L - 63 ∧ ∃ j : Nat, t + u = 64 * syncBlockIdx j := by
  unfold findSyncOffsets
  rw [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hu, hdec⟩
    have hprop := of_decide_eq_true hdec
    have h5 : ∀ k : Nat, 1 ≤ k → k ≤ 5 → witnessB (t + u + k) = 0 := by
      intro k hk1 hk5
      have hlt : u + k < L := by omega
      have hbit := bitPackSeq_bit L t (u + k) witnessB witnessB_zero_or_one hlt
      unfold windowBit at hprop
      have heq : t + u + k = t + (u + k) := by omega
      rw [heq, ← hbit]
      rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl | rfl
      · exact hprop.1
      · exact hprop.2.1
      · exact hprop.2.2.1
      · exact hprop.2.2.2.1
      · exact hprop.2.2.2.2
    exact ⟨hu, (no_five_zeros_iff_sync (t + u)).mp
      ⟨h5 1 (by omega) (by omega), h5 2 (by omega) (by omega), h5 3 (by omega) (by omega),
       h5 4 (by omega) (by omega), h5 5 (by omega) (by omega)⟩⟩
  · rintro ⟨hu, hj⟩
    refine ⟨hu, decide_eq_true ?_⟩
    have h5 := (no_five_zeros_iff_sync (t + u)).mpr hj
    have hwin : ∀ k : Nat, 1 ≤ k → k ≤ 5 →
        windowBit (bitPackSeq L t witnessB) (u + k) = witnessB (t + u + k) := by
      intro k hk1 hk5
      unfold windowBit
      rw [bitPackSeq_bit L t (u + k) witnessB witnessB_zero_or_one (by omega)]
      have heq : t + (u + k) = t + u + k := by omega
      rw [heq]
    rw [hwin 1 (by omega) (by omega), hwin 2 (by omega) (by omega),
        hwin 3 (by omega) (by omega), hwin 4 (by omega) (by omega),
        hwin 5 (by omega) (by omega)]
    exact h5

private theorem witnessX_lt_pow2_half (L t : Nat) (ht : witnessX t < 2 ^ L) :
    t + 1 < 2 ^ (L / 2 + 1) := by
  unfold witnessX at ht
  by_cases hge : 2 ^ (L / 2 + 1) ≤ t + 1
  · have hsq : (2 ^ (L / 2 + 1)) ^ 2 ≤ (t + 1) ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two]
      exact Nat.mul_le_mul hge hge
    have hpow : (2 ^ (L / 2 + 1)) ^ 2 = 2 ^ (2 * (L / 2 + 1)) := by
      rw [Nat.pow_two, ← Nat.pow_add, Nat.two_mul]
    have hL_lt : 2 ^ L ≤ 2 ^ (2 * (L / 2 + 1)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · omega

private theorem j_lt_pow2_half_sub5 (L t j : Nat) (hL : 4000 ≤ L) (ht : witnessX t < 2 ^ L)
    (hj : 64 * syncBlockIdx j < t + L) :
    j + 1 < 2 ^ (L / 2 - 5) := by
  have hlb := syncBlockIdx_lower_bound j
  have ht1 := witnessX_lt_pow2_half L t ht
  have hL64 := add_lt_pow2_half L hL
  have h128 : 2 ^ 7 * (j + 1) < 2 ^ (L / 2 + 2) := by
    have hpow7 : (2 ^ 7 : Nat) = 128 := by decide
    rw [hpow7]
    have h64_1 : 128 * (j + 1) ≤ 64 + 64 * (1 + 2 * j) := by omega
    have h64_2 : 64 * (1 + 2 * j) ≤ 64 * syncBlockIdx j := Nat.mul_le_mul_left 64 hlb
    have hpow2 : 2 ^ (L / 2 + 2) = 2 * 2 ^ (L / 2 + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    omega
  have hexp : 2 ^ (L / 2 + 2) = 2 ^ 7 * 2 ^ (L / 2 - 5) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [hexp] at h128
  exact Nat.lt_of_mul_lt_mul_left h128

private theorem div_le_of_le_s5c2 {a b c : Nat} (h : a ≤ b) : a / c ≤ b / c := by
  cases c with
  | zero => simp
  | succ c' =>
    have hmul : (a / (c' + 1)) * (c' + 1) ≤ b := Nat.le_trans (Nat.div_mul_le_self a (c' + 1)) h
    have hlt : (a / (c' + 1)) * (c' + 1) < (b / (c' + 1) + 1) * (c' + 1) := by
      have hdiv := Nat.div_add_mod b (c' + 1)
      have hmod := Nat.mod_lt b (by omega : 0 < c' + 1)
      rw [Nat.mul_comm (c' + 1)] at hdiv
      rw [Nat.add_mul, Nat.one_mul]
      omega
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hlt)

private theorem recBlocks_succ_le_budget (L t j : Nat) (hL : 4000 ≤ L) (ht : witnessX t < 2 ^ L)
    (hj : 64 * syncBlockIdx j < t + L) :
    recBlocks (j + 1) ≤ (L / 2 + 40) / 46 := by
  have hj1 := j_lt_pow2_half_sub5 L t j hL ht hj
  have hlen : len2 (j + 1) ≤ L / 2 - 5 := len2_le_of_lt_pow2 (j + 1) (L / 2 - 5) hj1
  unfold recBlocks
  have hdiv1 : (len2 (j + 1) + 45) / 46 ≤ (L / 2 + 40) / 46 :=
    div_le_of_le_s5c2 (by omega)
  have h1_le : 1 ≤ (L / 2 + 40) / 46 := by omega
  omega

private theorem budget_cap_L (L : Nat) (hL : 4000 ≤ L) :
    let M := (L / 2 + 40) / 46
    44 ≤ M ∧
    64 * (1 + M) ≤ L - 128 ∧
    64 * (2 * len2 M + 3) + 64 * (1 + M) ≤ L := by
  intro M
  have hM44 : 44 ≤ M := by dsimp [M]; omega
  have h92 : 92 * M ≤ L + 80 := by
    have h46 : M * 46 ≤ L / 2 + 40 := Nat.div_mul_le_self (L / 2 + 40) 46
    omega
  have hcap1 : 64 * (1 + M) ≤ L - 128 := by
    have hmul : 92 * (64 * (1 + M)) ≤ 92 * (L - 128) := by omega
    exact Nat.le_of_mul_le_mul_left hmul (by decide : 0 < 92)
  have h44 := m_44_budget M hM44
  have hcap2 : 64 * (2 * len2 M + 3) + 64 * (1 + M) ≤ L := by omega
  exact ⟨hM44, hcap1, hcap2⟩

private theorem exists_sync_in_window (L t : Nat) (hL : 4000 ≤ L) (ht : witnessX t < 2 ^ L) :
    ∃ u : Nat, u ∈ findSyncOffsets L (bitPackSeq L t witnessB) := by
  by_cases ht64 : t ≤ 64
  · refine ⟨64 - t, (findSyncOffsets_mem_iff L t (64 - t) (by omega)).2 ⟨by omega, 0, ?_⟩⟩
    simp [syncBlockIdx]; omega
  · let blk := t / 64
    have hblk1 : 1 ≤ blk := by dsimp [blk]; omega
    have ht_eq : 64 * blk + t % 64 = t := Nat.div_add_mod t 64
    have htmod : t % 64 < 64 := Nat.mod_lt t (by decide)
    rcases block_classification blk hblk1 with ⟨j, hbj⟩ | ⟨j, d, hd, hbd⟩
    · by_cases hmod0 : t % 64 = 0
      · refine ⟨0, (findSyncOffsets_mem_iff L t 0 (by omega)).2 ⟨by omega, j, ?_⟩⟩
        rw [← hbj]; omega
      · let u := 64 * syncBlockIdx (j + 1) - t
        have hj_lt : 64 * syncBlockIdx j < t + L := by rw [← hbj]; omega
        have hrb := recBlocks_succ_le_budget L t j hL ht hj_lt
        have hcap := (budget_cap_L L hL).2.1
        have hu_lt : u < L - 63 := by
          dsimp [u]; simp only [syncBlockIdx]
          have h1 : 64 * syncBlockIdx j ≤ t := by rw [← hbj]; omega
          omega
        refine ⟨u, (findSyncOffsets_mem_iff L t u (by omega)).2 ⟨hu_lt, j + 1, ?_⟩⟩
        dsimp [u]; simp only [syncBlockIdx]
        have h1 : 64 * syncBlockIdx j ≤ t := by rw [← hbj]; omega
        omega
    · let u := 64 * syncBlockIdx (j + 1) - t
      have hj_lt : 64 * syncBlockIdx j < t + L := by
        have h1 : syncBlockIdx j ≤ blk := by rw [hbd]; omega
        have h2 : 64 * syncBlockIdx j ≤ t := by
          have : 64 * syncBlockIdx j ≤ 64 * blk := Nat.mul_le_mul_left 64 h1
          omega
        omega
      have hrb := recBlocks_succ_le_budget L t j hL ht hj_lt
      have hcap := (budget_cap_L L hL).2.1
      have htu : t < 64 * syncBlockIdx (j + 1) := by
        simp only [syncBlockIdx]
        have h1 : blk + 1 ≤ syncBlockIdx j + 1 + recBlocks (j + 1) := by rw [hbd]; omega
        omega
      have h1 : 64 * syncBlockIdx j ≤ t := by
        have hle : syncBlockIdx j ≤ blk := by rw [hbd]; omega
        have : 64 * syncBlockIdx j ≤ 64 * blk := Nat.mul_le_mul_left 64 hle
        omega
      have hu_lt : u < L - 63 := by
        dsimp [u]; simp only [syncBlockIdx]; omega
      refine ⟨u, (findSyncOffsets_mem_iff L t u (by omega)).2 ⟨hu_lt, j + 1, ?_⟩⟩
      dsimp [u]; omega

private theorem decodeWindow_bitPackSeq_eq (L t : Nat) (hL : 4000 ≤ L) (ht : witnessX t < 2 ^ L) :
    decodeWindow L (bitPackSeq L t witnessB) = t := by
  let w := bitPackSeq L t witnessB
  have hpw : List.Pairwise (· < ·) (findSyncOffsets L w) :=
    pairwise_filter_s5c2 (· < ·) _ (List.range (L - 63)) (pairwise_range_lt (L - 63))
  have hmem_iff := fun u => findSyncOffsets_mem_iff L t u (by omega)
  unfold decodeWindow
  cases hsy : findSyncOffsets L w with
  | nil =>
    exfalso
    obtain ⟨u, hu⟩ := exists_sync_in_window L t hL ht
    change u ∈ findSyncOffsets L w at hu
    rw [hsy] at hu
    simp at hu
  | cons s₁ rest =>
    cases rest with
    | cons s₂ tail =>
      have hs₁_mem : s₁ ∈ findSyncOffsets L w := by rw [hsy]; exact List.mem_cons_self _ _
      have hs₂_mem : s₂ ∈ findSyncOffsets L w := by rw [hsy]; exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)
      obtain ⟨hs₁_lt, j₁, hj₁⟩ := (hmem_iff s₁).1 hs₁_mem
      obtain ⟨hs₂_lt, j₂, hj₂⟩ := (hmem_iff s₂).1 hs₂_mem
      have hs12 : s₁ < s₂ := (List.pairwise_cons.mp (by rw [hsy] at hpw; exact hpw)).1 s₂
        (List.mem_cons_self _ _)
      have hj12 : j₁ < j₂ := by
        by_cases hle : j₂ ≤ j₁
        · by_cases heq : j₁ = j₂
          · subst heq; omega
          · have hst := syncBlockIdx_strict_mono (by omega : j₂ < j₁)
            omega
        · omega
      have hj_succ : j₂ = j₁ + 1 := by
        by_cases hgt : j₁ + 1 < j₂
        · exfalso
          have hm1 := syncBlockIdx_strict_mono (by omega : j₁ < j₁ + 1)
          have hm2 := syncBlockIdx_strict_mono hgt
          let u' := 64 * syncBlockIdx (j₁ + 1) - t
          have hu_gt : s₁ < u' := by dsimp [u']; omega
          have hu_lt : u' < s₂ := by dsimp [u']; omega
          have hu_mem : u' ∈ findSyncOffsets L w := (hmem_iff u').2 ⟨by omega, j₁ + 1, by dsimp [u']; omega⟩
          exact no_mem_between_consec (findSyncOffsets L w) hpw hsy hu_gt hu_lt hu_mem
        · omega
      subst hj_succ
      have hs21 : s₂ - s₁ = 64 * (1 + recBlocks (j₁ + 1)) := by
        simp only [syncBlockIdx] at hj₂
        omega
      have hmj : (s₂ - s₁) / 64 - 1 = recBlocks (j₁ + 1) := by
        rw [hs21, Nat.mul_comm 64 _, Nat.mul_div_cancel _ (by decide : 0 < 64)]
        omega
      dsimp only
      rw [hmj]
      have hchunks : reassembleChunks
          (fun d => decodePayloadAuto (windowBlock w (s₁ + 64 * (d + 1))) % 2 ^ 46)
          (recBlocks (j₁ + 1)) = j₁ + 1 := by
        have hcongr : reassembleChunks
            (fun d => decodePayloadAuto (windowBlock w (s₁ + 64 * (d + 1))) % 2 ^ 46)
            (recBlocks (j₁ + 1)) =
            reassembleChunks (fun d => ((j₁ + 1) / 2 ^ (46 * d)) % 2 ^ 46)
            (recBlocks (j₁ + 1)) := by
          apply reassembleChunks_congr
          intro d hd
          have hoff : s₁ + 64 * (d + 1) + 64 ≤ L := by
            have h1 : 64 * (d + 1) + 64 ≤ 64 * (1 + recBlocks (j₁ + 1)) := by
              have : d + 2 ≤ 1 + recBlocks (j₁ + 1) := by omega
              have hmul := Nat.mul_le_mul_left 64 this
              omega
            omega
          have htoff : t + (s₁ + 64 * (d + 1)) = 64 * (syncBlockIdx j₁ + 1 + d) := by
            omega
          rw [decodePayload_at_block L t (s₁ + 64 * (d + 1)) j₁ d hoff hd htoff]
          unfold recVal47
          dsimp only
          have hmod_lt : ((j₁ + 1) / 2 ^ (46 * d)) % 2 ^ 46 < 2 ^ 46 :=
            Nat.mod_lt _ (Nat.pow_pos (by decide))
          rw [Nat.mul_comm _ (2 ^ 46), Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_lt]
        rw [hcongr, reassembleChunks_eq_mod]
        exact Nat.mod_eq_of_lt (recBlocks_bit_cap (j₁ + 1) (by omega))
      rw [hchunks]
      simp only [Nat.add_sub_cancel]
      omega
    | nil =>
      have hs_mem : s₁ ∈ findSyncOffsets L w := by rw [hsy]; exact List.mem_cons_self _ _
      obtain ⟨hs_lt, j, hj⟩ := (hmem_iff s₁).1 hs_mem
      have hj_pos : 1 ≤ j := by
        by_cases hj0 : j = 0
        · subst hj0
          have hts64 : t + s₁ = 64 := by simpa [syncBlockIdx] using hj
          let u' := 64 * syncBlockIdx 1 - t
          have hlen1 : len2 1 = 1 := by rw [len2]; simp [len2]
          have hrec1 : recBlocks 1 = 1 := by unfold recBlocks; rw [hlen1]; decide
          have hsync1 : syncBlockIdx 1 = 3 := by simp only [syncBlockIdx, hrec1]
          have hu'_eq : u' = 192 - t := by dsimp [u']; rw [hsync1]
          have hu'_lt : u' < L - 63 := by omega
          have hu'_mem : u' ∈ findSyncOffsets L w := (hmem_iff u').2 ⟨hu'_lt, 1, by dsimp [u']; omega⟩
          rw [hsy] at hu'_mem
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu'_mem
          omega
        · omega
      let j' := j - 1
      have hj_eq : j = j' + 1 := by omega
      have hsync_step : syncBlockIdx j = syncBlockIdx j' + 1 + recBlocks j := by
        rw [hj_eq, syncBlockIdx]
      have hprev_lt_t : 64 * syncBlockIdx j' < t := by
        by_cases hle : t ≤ 64 * syncBlockIdx j'
        · exfalso
          let u' := 64 * syncBlockIdx j' - t
          have hm := syncBlockIdx_strict_mono (by omega : j' < j)
          have hu'_lt : u' < s₁ := by dsimp [u']; omega
          have hu'_mem : u' ∈ findSyncOffsets L w := (hmem_iff u').2 ⟨by omega, j', by dsimp [u']; omega⟩
          rw [hsy] at hu'_mem
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu'_mem
          omega
        · omega
      have hnext_ge : t + L - 63 ≤ 64 * syncBlockIdx (j + 1) := by
        by_cases hlt : 64 * syncBlockIdx (j + 1) < t + L - 63
        · exfalso
          let u' := 64 * syncBlockIdx (j + 1) - t
          have hm := syncBlockIdx_strict_mono (by omega : j < j + 1)
          have hu'_gt : s₁ < u' := by dsimp [u']; omega
          have hu'_lt : u' < L - 63 := by dsimp [u']; omega
          have hu'_mem : u' ∈ findSyncOffsets L w := (hmem_iff u').2 ⟨hu'_lt, j + 1, by dsimp [u']; omega⟩
          rw [hsy] at hu'_mem
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu'_mem
          omega
        · omega
      let M := (L / 2 + 40) / 46
      have hj_b1 : 64 * syncBlockIdx j' < t + L := by omega
      have hj_b2 : 64 * syncBlockIdx j < t + L := by omega
      have hmj_le : recBlocks j ≤ M := by
        have h := recBlocks_succ_le_budget L t j' hL ht hj_b1
        rwa [← hj_eq] at h
      have hmj1_le : recBlocks (j + 1) ≤ M := recBlocks_succ_le_budget L t j hL ht hj_b2
      have hcap := budget_cap_L L hL
      have hcap1 : 64 * (1 + M) ≤ L - 128 := hcap.2.1
      have hcap2 : 64 * (2 * len2 M + 3) + 64 * (1 + M) ≤ L := hcap.2.2
      have hs_lo : L ≤ s₁ + 63 + 64 * (1 + M) := by
        have hnext_step : syncBlockIdx (j + 1) = syncBlockIdx j + 1 + recBlocks (j + 1) := rfl
        have h1 : 64 * (1 + recBlocks (j + 1)) ≤ 64 * (1 + M) := Nat.mul_le_mul_left 64 (by omega)
        omega
      have hs_hi : s₁ < 64 * (1 + recBlocks j) := by
        have h1 : 64 * syncBlockIdx j = 64 * syncBlockIdx j' + 64 * (1 + recBlocks j) := by
          rw [hsync_step]; omega
        omega
      let a := s₁ / 64
      let b := (L - (s₁ + 64)) / 64
      have ha_le_mj : a ≤ recBlocks j := by
        dsimp [a]
        have h1 : s₁ < 64 * (recBlocks j + 1) := by omega
        exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul h1)
      have ha_ctrl : 2 * len2 (recBlocks j) + 2 ≤ a := by
        have hlen_le : len2 (recBlocks j) ≤ len2 M := len2_mono hmj_le
        have h64a : 64 * (2 * len2 M + 2) ≤ s₁ := by omega
        have hdiv : 2 * len2 M + 2 ≤ s₁ / 64 := by
          have h1 : 2 * len2 M + 2 = (2 * len2 M + 2) * 64 / 64 := by
            rw [Nat.mul_div_cancel _ (by decide : 0 < 64)]
          rw [h1, Nat.mul_comm _ 64]
          exact div_le_of_le_s5c2 h64a
        dsimp [a]
        omega
      have ha_pos : 1 ≤ a := by omega
      have hb_pos : 1 ≤ b := by
        dsimp [b]
        have h1 : 64 ≤ L - (s₁ + 64) := by omega
        have h2 : 1 = 64 / 64 := by decide
        rw [h2]
        exact div_le_of_le_s5c2 h1
      have hb_le_mj1 : b ≤ recBlocks (j + 1) := by
        dsimp [b]
        have hnext_step : syncBlockIdx (j + 1) = syncBlockIdx j + 1 + recBlocks (j + 1) := rfl
        have h1 : L - (s₁ + 64) < 64 * (recBlocks (j + 1) + 1) := by omega
        exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul h1)
      have hmj_le_ab : recBlocks j ≤ a + b := by
        have ha_rem : s₁ < 64 * a + 64 := by
          have h1 := Nat.div_add_mod s₁ 64
          have h2 := Nat.mod_lt s₁ (by decide : 0 < 64)
          dsimp [a]; omega
        have hb_rem : L - (s₁ + 64) < 64 * b + 64 := by
          have h1 := Nat.div_add_mod (L - (s₁ + 64)) 64
          have h2 := Nat.mod_lt (L - (s₁ + 64)) (by decide : 0 < 64)
          dsimp [b]; omega
        have h64ab : 64 * M ≤ 64 * (a + b) := by omega
        exact Nat.le_trans hmj_le (Nat.le_of_mul_le_mul_left h64ab (by decide : 0 < 64))
      have hctrl_eq : ∀ i : Nat, i < a →
          decodePayloadAuto (windowBlock w (s₁ - 64 * (i + 1))) / 2 ^ 46 = recCtrlBit (recBlocks j) i := by
        intro i hi
        have hoff : s₁ - 64 * (i + 1) + 64 ≤ L := by
          have h64i : 64 * (i + 1) ≤ 64 * a := Nat.mul_le_mul_left 64 (by omega)
          have h64a : 64 * a ≤ s₁ := Nat.mul_div_le s₁ 64
          omega
        let d := recBlocks j - 1 - i
        have hd : d < recBlocks j := by
          have h1 := recBlocks_pos j
          dsimp [d]; omega
        have hd' : d < recBlocks (j' + 1) := by rwa [← hj_eq]
        have htoff : t + (s₁ - 64 * (i + 1)) = 64 * (syncBlockIdx j' + 1 + d) := by
          have h64i : 64 * (i + 1) ≤ 64 * a := Nat.mul_le_mul_left 64 (by omega)
          have h64a : 64 * a ≤ s₁ := Nat.mul_div_le s₁ 64
          have hj_sync : 64 * syncBlockIdx j = 64 * (syncBlockIdx j' + 1 + recBlocks j) := by
            rw [hsync_step]
          dsimp [d]
          omega
        rw [decodePayload_at_block L t (s₁ - 64 * (i + 1)) j' d hoff hd' htoff, ← hj_eq]
        unfold recVal47
        dsimp only
        have hctrl_rev : recBlocks j - 1 - d = i := by
          dsimp [d]; omega
        rw [hctrl_rev]
        have hmod_lt : (j / 2 ^ (46 * d)) % 2 ^ 46 < 2 ^ 46 :=
          Nat.mod_lt _ (Nat.pow_pos (by decide))
        rw [Nat.mul_comm (recCtrlBit (recBlocks j) i) (2 ^ 46), Nat.add_comm,
          Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hmod_lt]
        omega
      dsimp only
      let ctrl := fun i => decodePayloadAuto (windowBlock w (s₁ - 64 * (i + 1))) / 2 ^ 46
      have hkm : countCtrlOnes ctrl 1 (a - 1) = len2 (recBlocks j) := by
        have hc : countCtrlOnes ctrl 1 (a - 1) = countCtrlOnes (recCtrlBit (recBlocks j)) 1 (a - 1) :=
          countCtrlOnes_congr ctrl (recCtrlBit (recBlocks j)) 1 (a - 1)
            (fun i hi1 hi2 => hctrl_eq i (by omega))
        rw [hc]
        exact countCtrlOnes_recCtrlBit (recBlocks j) a (recBlocks_pos j) ha_ctrl
      have hmj_dec : reassembleBits (fun r => ctrl (countCtrlOnes ctrl 1 (a - 1) + 2 + r))
          (countCtrlOnes ctrl 1 (a - 1)) = recBlocks j := by
        rw [hkm]
        have hcongr : reassembleBits (fun r => ctrl (len2 (recBlocks j) + 2 + r)) (len2 (recBlocks j)) =
            reassembleBits (fun r => (recBlocks j / 2 ^ r) % 2) (len2 (recBlocks j)) := by
          apply reassembleBits_congr
          intro r hr
          have hi_lt : len2 (recBlocks j) + 2 + r < a := by omega
          dsimp only [ctrl]
          rw [hctrl_eq _ hi_lt]
          unfold recCtrlBit
          have h1 : ¬ (len2 (recBlocks j) + 2 + r = 0) := by omega
          have h2 : ¬ (len2 (recBlocks j) + 2 + r ≤ len2 (recBlocks j)) := by omega
          have h3 : ¬ (len2 (recBlocks j) + 2 + r = len2 (recBlocks j) + 1) := by omega
          have h4 : len2 (recBlocks j) + 2 + r ≤ 2 * len2 (recBlocks j) + 1 := by omega
          rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
          have hsub : len2 (recBlocks j) + 2 + r - (len2 (recBlocks j) + 2) = r := by omega
          rw [hsub]
        rw [hcongr, reassembleBits_eq_mod]
        exact Nat.mod_eq_of_lt (pow2_len2_bounds (recBlocks_pos j)).2.2
      dsimp only [w, ctrl] at hmj_dec
      change _ = recBlocks j at hmj_dec
      rw [hmj_dec]
      have ha_min : min a (recBlocks j) = a := Nat.min_eq_left ha_le_mj
      rw [ha_min]
      have hjHi : reassembleChunks (fun r =>
          decodePayloadAuto (windowBlock w (s₁ - 64 * (recBlocks j - (recBlocks j - a + r)))) % 2 ^ 46) a =
          j / 2 ^ (46 * (recBlocks j - a)) := by
        have hcongr : reassembleChunks (fun r =>
            decodePayloadAuto (windowBlock w (s₁ - 64 * (recBlocks j - (recBlocks j - a + r)))) % 2 ^ 46) a =
            reassembleChunks (fun r => (j / 2 ^ (46 * (recBlocks j - a + r))) % 2 ^ 46) a := by
          apply reassembleChunks_congr
          intro r hr
          let d := recBlocks j - a + r
          have hd : d < recBlocks j := by dsimp [d]; omega
          have hd' : d < recBlocks (j' + 1) := by rwa [← hj_eq]
          have hsub_eq : recBlocks j - (recBlocks j - a + r) = a - r := by omega
          have hoff : s₁ - 64 * (a - r) + 64 ≤ L := by
            have h1 : 1 ≤ a - r := by omega
            have h64ar : 64 * (a - r) ≤ 64 * a := Nat.mul_le_mul_left 64 (by omega)
            have h64a : 64 * a ≤ s₁ := Nat.mul_div_le s₁ 64
            omega
          have htoff : t + (s₁ - 64 * (a - r)) = 64 * (syncBlockIdx j' + 1 + d) := by
            have h1 : 1 ≤ a - r := by omega
            have h64ar : 64 * (a - r) ≤ 64 * a := Nat.mul_le_mul_left 64 (by omega)
            have h64a : 64 * a ≤ s₁ := Nat.mul_div_le s₁ 64
            have hj_sync : 64 * syncBlockIdx j = 64 * (syncBlockIdx j' + 1 + recBlocks j) := by
              rw [hsync_step]
            dsimp [d]
            omega
          rw [hsub_eq, decodePayload_at_block L t (s₁ - 64 * (a - r)) j' d hoff hd' htoff, ← hj_eq]
          unfold recVal47
          dsimp only
          have hmod_lt : (j / 2 ^ (46 * d)) % 2 ^ 46 < 2 ^ 46 :=
            Nat.mod_lt _ (Nat.pow_pos (by decide))
          rw [Nat.mul_comm _ (2 ^ 46), Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_lt]
        rw [hcongr, reassembleChunks_shift_eq_mod]
        have hj_cap : j < 2 ^ (46 * recBlocks j) := recBlocks_bit_cap j hj_pos
        have hexp_eq : 46 * (recBlocks j - a) + 46 * a = 46 * recBlocks j := by omega
        have hj_div_lt : j / 2 ^ (46 * (recBlocks j - a)) < 2 ^ (46 * a) := by
          apply Nat.div_lt_of_lt_mul
          rw [← Nat.pow_add, hexp_eq]
          exact hj_cap
        exact Nat.mod_eq_of_lt hj_div_lt
      have hj1Lo : reassembleChunks (fun d =>
          decodePayloadAuto (windowBlock w (s₁ + 64 * (d + 1))) % 2 ^ 46) b =
          (j + 1) % 2 ^ (46 * b) := by
        have hcongr : reassembleChunks (fun d =>
            decodePayloadAuto (windowBlock w (s₁ + 64 * (d + 1))) % 2 ^ 46) b =
            reassembleChunks (fun d => ((j + 1) / 2 ^ (46 * d)) % 2 ^ 46) b := by
          apply reassembleChunks_congr
          intro d hd
          have hd' : d < recBlocks (j + 1) := Nat.lt_of_lt_of_le hd hb_le_mj1
          have hoff : s₁ + 64 * (d + 1) + 64 ≤ L := by
            have h64b : 64 * b ≤ L - (s₁ + 64) := Nat.mul_div_le (L - (s₁ + 64)) 64
            have h1 : 64 * (d + 1) + 64 ≤ 64 * b + 64 := by
              have : d + 2 ≤ b + 1 := by omega
              have hmul := Nat.mul_le_mul_left 64 this
              omega
            omega
          have htoff : t + (s₁ + 64 * (d + 1)) = 64 * (syncBlockIdx j + 1 + d) := by omega
          rw [decodePayload_at_block L t (s₁ + 64 * (d + 1)) j d hoff hd' htoff]
          unfold recVal47
          dsimp only
          have hmod_lt : ((j + 1) / 2 ^ (46 * d)) % 2 ^ 46 < 2 ^ 46 :=
            Nat.mod_lt _ (Nat.pow_pos (by decide))
          rw [Nat.mul_comm _ (2 ^ 46), Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_lt]
        rw [hcongr, reassembleChunks_eq_mod]
      have hjLo_eq : ((j + 1) % 2 ^ (46 * b) + 2 ^ (46 * b) - 1) % 2 ^ (46 * b) = j % 2 ^ (46 * b) := by
        have hpow_pos : 1 ≤ 2 ^ (46 * b) := Nat.pow_pos (by decide)
        by_cases hrem : j % 2 ^ (46 * b) + 1 < 2 ^ (46 * b)
        · have h1 : (j + 1) % 2 ^ (46 * b) = j % 2 ^ (46 * b) + 1 := by
            have hd := Nat.div_add_mod j (2 ^ (46 * b))
            have hadd : j + 1 = 2 ^ (46 * b) * (j / 2 ^ (46 * b)) + (j % 2 ^ (46 * b) + 1) := by omega
            have hc := congrArg (· % 2 ^ (46 * b)) hadd
            dsimp only at hc
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem] at hc
            exact hc
          rw [h1]
          have h2 : j % 2 ^ (46 * b) + 1 + 2 ^ (46 * b) - 1 = 2 ^ (46 * b) * 1 + j % 2 ^ (46 * b) := by omega
          rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt j hpow_pos)]
        · have heq : j % 2 ^ (46 * b) + 1 = 2 ^ (46 * b) := by
            have hlt := Nat.mod_lt j hpow_pos
            omega
          have h1 : (j + 1) % 2 ^ (46 * b) = 0 := by
            have hd := Nat.div_add_mod j (2 ^ (46 * b))
            have hadd : j + 1 = 2 ^ (46 * b) * (j / 2 ^ (46 * b) + 1) + 0 := by
              rw [Nat.mul_add, Nat.mul_one]; omega
            have hc := congrArg (· % 2 ^ (46 * b)) hadd
            dsimp only at hc
            rw [Nat.mul_add_mod] at hc
            simpa using hc
          rw [h1, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          omega
      dsimp only [w] at hjHi hj1Lo
      rw [hjHi, hj1Lo, hjLo_eq]
      have hB_le : recBlocks j - a ≤ b := by omega
      have hmod_sub : (j % 2 ^ (46 * b)) % 2 ^ (46 * (recBlocks j - a)) =
          j % 2 ^ (46 * (recBlocks j - a)) := by
        have hexp : 46 * b = 46 * (recBlocks j - a) + 46 * (b - (recBlocks j - a)) := by omega
        rw [hexp, Nat.pow_add]
        have hdiv := Nat.div_add_mod j (2 ^ (46 * (recBlocks j - a)) * 2 ^ (46 * (b - (recBlocks j - a))))
        have hq : j = 2 ^ (46 * (recBlocks j - a)) *
            (2 ^ (46 * (b - (recBlocks j - a))) *
              (j / (2 ^ (46 * (recBlocks j - a)) * 2 ^ (46 * (b - (recBlocks j - a)))))) +
            j % (2 ^ (46 * (recBlocks j - a)) * 2 ^ (46 * (b - (recBlocks j - a)))) := by
          rw [← Nat.mul_assoc]
          exact hdiv.symm
        have hc := congrArg (· % 2 ^ (46 * (recBlocks j - a))) hq
        dsimp only at hc
        rw [Nat.mul_add_mod] at hc
        exact hc.symm
      rw [hmod_sub]
      have hj_reasm : j / 2 ^ (46 * (recBlocks j - a)) * 2 ^ (46 * (recBlocks j - a)) +
          j % 2 ^ (46 * (recBlocks j - a)) = j := by
        rw [Nat.mul_comm]
        exact Nat.div_add_mod j _
      rw [hj_reasm]
      omega

private theorem bitPackSeq_eq_of_pointwise (L t₁ t₂ : Nat) (b : Nat → Nat)
    (h : ∀ k : Nat, k < L → b (t₁ + k) = b (t₂ + k)) :
    bitPackSeq L t₁ b = bitPackSeq L t₂ b := by
  induction L generalizing t₁ t₂ with
  | zero => rfl
  | succ L ih =>
    simp only [bitPackSeq]
    have h0 := h 0 (by omega)
    simp only [Nat.add_zero] at h0
    have htl := ih (t₁ + 1) (t₂ + 1) (fun k hk => by
      have hk1 := h (k + 1) (by omega)
      have ha1 : t₁ + 1 + k = t₁ + (k + 1) := by omega
      have ha2 : t₂ + 1 + k = t₂ + (k + 1) := by omega
      rwa [ha1, ha2])
    rw [h0, htl]

/-- **S5-C2b.3: Honest Cross-Scale `B ≥ 1` Unclosability No-Go** (`revised_drafts.md`).
    Existence of `(x, b)` satisfying ALL abstract `E_K`, all-scale bounded-`B₀`, `B = 1`
    polynomial orbit-growth, window-injectivity (`L ≥ 4000`), and all-`K ≥ 1` base bounds
    with non-eventual-periodicity (`¬ EventuallyPeriodicSeq b`). -/
theorem abstract_cross_scale_B_ge_1_unclosability_nogo :
    ∃ (x b : Nat → Nat),
      (∀ t : Nat, b t = 0 ∨ b t = 1) ∧
      x 0 = 1 ∧
      (∀ t : Nat, (t + 1) ^ 2 ≤ x t) ∧
      (∀ k : Nat, 1 ≤ k → 2 ^ k < 3 ^ seqSum b k 0) ∧
      (∃ M₁ M₂ : Nat, 1 ≤ M₁ ∧ 1 ≤ M₂ ∧
        ∀ t m : Nat,
          2 ^ m ≤ M₂ * 3 ^ seqSum b m t ∧
          3 ^ seqSum b m t ≤ M₁ * 2 ^ m) ∧
      (∃ M₁' : Nat, 1 ≤ M₁' ∧
        ∀ t : Nat, 2 * x t ≤ M₁' * (t + 1) ^ 1 * (2 * x 0 + t)) ∧
      (∀ L t₁ t₂ : Nat, 4000 ≤ L → t₁ < t₂ →
        x t₁ < 2 ^ L → x t₂ < 2 ^ L →
        bitPackSeq L t₁ b ≠ bitPackSeq L t₂ b) ∧
      (∀ K : Nat, 1 ≤ K → x 0 < 2 ^ K) ∧
      ¬ EventuallyPeriodicSeq b := by
  refine ⟨witnessX, witnessB, witnessB_zero_or_one, rfl, ?_, witnessB_inEK, ?_, ?_, ?_, ?_, ?_⟩
  · intro t; exact Nat.le_refl _
  · refine ⟨3 ^ 192, 2 ^ 128, Nat.pow_pos (by decide), Nat.pow_pos (by decide), witnessB_B0_bounds⟩
  · refine ⟨2, by decide, ?_⟩
    intro t
    unfold witnessX
    have h0 : witnessX 0 = 1 := rfl
    have hL : 2 * (t + 1) ^ 2 = 2 * ((t + 1) * (t + 1)) := by rw [Nat.pow_two]
    have hR : 2 * (t + 1) ^ 1 * (2 * 1 + t) = 2 * ((t + 1) * (t + 2)) := by
      rw [Nat.pow_one]; ac_rfl
    rw [hL, hR]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (t + 1) (by omega))
  · intro L t₁ t₂ hL hlt ht₁ ht₂ heq
    have hd₁ := decodeWindow_bitPackSeq_eq L t₁ hL ht₁
    have hd₂ := decodeWindow_bitPackSeq_eq L t₂ hL ht₂
    rw [heq, hd₂] at hd₁
    omega
  · intro K hK
    change 1 < 2 ^ K
    have h2 : 2 ^ 1 ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hK
    omega
  · rintro ⟨N, p, hp1, hper⟩
    let L := max 4000 (len2 (witnessX (N + p)) + 1)
    have hL4000 : 4000 ≤ L := Nat.le_max_left _ _
    have hX1_pos : 1 ≤ witnessX (N + p) := by
      unfold witnessX; exact Nat.pow_pos (by omega)
    have hX2_lt : witnessX (N + p) < 2 ^ L := by
      have hlen := (pow2_len2_bounds hX1_pos).2.2
      have hle : len2 (witnessX (N + p)) ≤ L := Nat.le_trans (Nat.le_succ _) (Nat.le_max_right _ _)
      exact Nat.lt_of_lt_of_le hlen (Nat.pow_le_pow_right (by decide) hle)
    have hX1_lt : witnessX N < 2 ^ L := by
      have hmono : witnessX N ≤ witnessX (N + p) := by
        unfold witnessX; rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
      exact Nat.lt_of_le_of_lt hmono hX2_lt
    have hpack_eq : bitPackSeq L N witnessB = bitPackSeq L (N + p) witnessB :=
      bitPackSeq_eq_of_pointwise L N (N + p) witnessB (fun k _ => (hper k).symm)
    have hneq : bitPackSeq L N witnessB ≠ bitPackSeq L (N + p) witnessB := by
      intro heq
      have hd₁ := decodeWindow_bitPackSeq_eq L N hL4000 hX1_lt
      have hd₂ := decodeWindow_bitPackSeq_eq L (N + p) hL4000 hX2_lt
      rw [heq, hd₂] at hd₁
      omega
    exact hneq hpack_eq

end CollatzResearch

