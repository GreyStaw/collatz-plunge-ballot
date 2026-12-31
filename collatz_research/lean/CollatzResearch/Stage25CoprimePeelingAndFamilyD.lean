import CollatzResearch.UnconditionalCycleObstructions
import CollatzResearch.CyclePrefixObstructions
import CollatzResearch.Stage19ChristoffelExtremal
import CollatzResearch.Stage21ComplexityDeficit
import CollatzResearch.Stage21HighEntropyFamilies
import CollatzResearch.Stage23GenericDensity
import CollatzResearch.Stage23GenericNoGo
import CollatzResearch.Stage24HammingBallAndSharpness
import CollatzResearch.Half1Reduction

/-!
# Stage 25: Coprime Common-Prefix Peeling (`0.27N`/`0.24N`), Linear-Deficit High-Entropy Family `F_D`,
  Large-Block / Iterated Morphisms, and Official `No-Go #39` (`Stage25CoprimePeelingAndFamilyD.lean`, Module #116)

Pure-`Init` Lean `v4.14.0` formalization (zero `Mathlib`, zero `sorry`, zero `axiom`,
zero `native_decide`; axioms strictly within `{propext, Classical.choice, Quot.sound}`).

**Epistemic Lock (`theory/51D_HALF2_GENERIC_FREEZE.md`)**:
- The Collatz conjecture and Half II (No Nontrivial Positive-Integer Cycles) remain unproven.
- All positive exclusion theorems in this module belong strictly to the non-generic structured-slice
  `缩小 R` line permitted by `theory/51D_HALF2_GENERIC_FREEZE.md` inside `No-Go #39`'s sharp peeling
  horizon (`0.26N`–`0.27N`). None covers typical high-entropy words or lifts the generic pointwise freeze.
-/

namespace CollatzResearch

/-! ## Part I: Full-Library Definition Equivalence Bridge (`(d)`) -/

theorem uco_ones_eq (w : List Bool) : UnconditionalCycleObstructions.ones w = ones w := by
  induction w with
  | nil => rfl
  | cons b ws ih => cases b <;> simp [UnconditionalCycleObstructions.ones, ones, ih, Nat.add_comm]

private theorem wordCAux_eq_uco_s25 (acc pow2 : Nat) (w : List Bool) :
    wordCAux acc pow2 w = 3 ^ ones w * acc + pow2 * UnconditionalCycleObstructions.wordC w := by
  induction w generalizing acc pow2 with
  | nil => simp [wordCAux, ones, UnconditionalCycleObstructions.wordC]
  | cons b ws ih =>
    cases b with
    | false =>
      simp only [wordCAux, ones, UnconditionalCycleObstructions.wordC]; rw [ih acc (2 * pow2)]
      have h : 2 * pow2 * UnconditionalCycleObstructions.wordC ws =
          pow2 * (2 * UnconditionalCycleObstructions.wordC ws) := by ac_rfl
      rw [h]
    | true =>
      simp only [wordCAux, ones, UnconditionalCycleObstructions.wordC]
      rw [ih (3 * acc + pow2) (2 * pow2), uco_ones_eq ws, Nat.pow_succ, Nat.mul_add]
      have h1 : 3 ^ ones ws * (3 * acc) = 3 ^ ones ws * 3 * acc := by ac_rfl
      have h2 : 3 ^ ones ws * pow2 + 2 * pow2 * UnconditionalCycleObstructions.wordC ws =
          pow2 * (3 ^ ones ws + 2 * UnconditionalCycleObstructions.wordC ws) := by
        rw [Nat.mul_add]; congr 1 <;> ac_rfl
      omega

theorem uco_wordC_eq (w : List Bool) : UnconditionalCycleObstructions.wordC w = wordC w := by
  unfold wordC; rw [wordCAux_eq_uco_s25 0 1 w]; simp

theorem uco_parityWord_eq (k n : Nat) : UnconditionalCycleObstructions.parityWord k n = parityWord k n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold UnconditionalCycleObstructions.parityWord at ih ⊢
    rw [List.range_succ, List.map_append, List.map_singleton, ih, parityWord]

theorem uco_rotL_eq (s : Nat) (d : List Bool) : UnconditionalCycleObstructions.rotL s d = rotL s d := by
  cases d <;> rfl

theorem uco_repeatWord_eq (q : Nat) (w : List Bool) : UnconditionalCycleObstructions.repeatWord q w = repeatWord q w := by
  induction q with | zero => rfl | succ q ih => simp [UnconditionalCycleObstructions.repeatWord, repeatWord, ih]

theorem uco_dStar_eq (N r : Nat) : UnconditionalCycleObstructions.dStar N r = dStar N r := rfl

theorem uco_hammingDist_eq (u v : List Bool) : UnconditionalCycleObstructions.hammingDist u v = hammingDist u v := by
  induction u generalizing v with
  | nil => cases v <;> rfl
  | cons a us ih =>
    cases v with
    | nil => rfl
    | cons b vs =>
      simp only [UnconditionalCycleObstructions.hammingDist, hammingDist, ih vs]
      cases a <;> cases b <;> rfl

/-! ## Part II: Sharp Linear Repeated-Factor Exclusions (`0.27 N` Balanced & `0.24 N` All-`1`) -/

private theorem pow_le_pow_left_s25 {a b : Nat} (h : a ≤ b) (k : Nat) : a ^ k ≤ b ^ k := by
  induction k with | zero => exact Nat.le_refl 1 | succ k ih => rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul ih h

private theorem pow_lt_pow_left_s25 {a b : Nat} (h : a < b) {k : Nat} (hk : 1 ≤ k) : a ^ k < b ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa using h
    | succ k' =>
      rw [Nat.pow_succ, Nat.pow_succ]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt h))
        (Nat.mul_lt_mul_of_pos_right (ih (by omega)) (by omega))

private theorem le_of_pow_le_pow_s25 {a b k : Nat} (hk : 1 ≤ k) (h : a ^ k ≤ b ^ k) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exfalso; have := pow_lt_pow_left_s25 (by omega : b < a) hk; omega

private def fastPow_s25 (a : Nat) : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ => 1
  | fuel + 1, n =>
    let h := fastPow_s25 a fuel (n / 2)
    if n % 2 = 0 then h * h else a * h * h

private theorem fastPow_eq_s25 (a : Nat) : ∀ (fuel n : Nat), n ≤ fuel → fastPow_s25 a fuel n = a ^ n
  | _, 0, _ => by simp [fastPow_s25]
  | 0, _ + 1, h => by omega
  | fuel + 1, n + 1, h => by
    dsimp only [fastPow_s25]; rw [fastPow_eq_s25 a fuel ((n + 1) / 2) (by omega)]
    by_cases he : (n + 1) % 2 = 0
    · simp only [he, ↓reduceIte, ← Nat.pow_add]; congr 1; omega
    · simp only [he, ↓reduceIte]
      have hp : a * a ^ ((n + 1) / 2) * a ^ ((n + 1) / 2) = a ^ ((n + 1) / 2 + (n + 1) / 2 + 1) := by
        rw [Nat.mul_assoc, ← Nat.pow_add, Nat.mul_comm, ← Nat.pow_succ]
      rw [hp]; congr 1; omega

private theorem pow3_mul_le_pow2_of_conv_s25 {u v N r : Nat}
    (huv : u ≤ v) (hconv : 3 ^ u ≤ 2 ^ v) (h3lt2 : 3 ^ r < 2 ^ N) :
    3 ^ (v * r) ≤ 2 ^ (v * r) * 2 ^ ((v - u) * N) := by
  have h1 : 3 ^ (u * r) ≤ 2 ^ (v * r) := by rw [Nat.pow_mul, Nat.pow_mul]; exact pow_le_pow_left_s25 hconv r
  have h2 : 3 ^ ((v - u) * r) ≤ 2 ^ ((v - u) * N) := by
    rw [Nat.mul_comm (v - u) r, Nat.mul_comm (v - u) N, Nat.pow_mul, Nat.pow_mul]
    exact pow_le_pow_left_s25 (Nat.le_of_lt h3lt2) (v - u)
  conv => lhs; rw [show v * r = u * r + (v - u) * r by rw [← Nat.add_mul, Nat.add_sub_of_le huv], Nat.pow_add]
  exact Nat.mul_le_mul h1 h2

private theorem conv_94_149_s25 : 3 ^ 94 ≤ 2 ^ 149 := by
  have h1 := fastPow_eq_s25 3 94 94 (Nat.le_refl _)
  have h2 := fastPow_eq_s25 2 149 149 (Nat.le_refl _)
  have hchk : fastPow_s25 3 94 94 ≤ fastPow_s25 2 149 149 := by decide
  rw [← h1, ← h2]; exact hchk

private theorem conv_17_27_s25 : 3 ^ 17 ≤ 2 ^ 27 := by decide

private theorem conv_pow_1027_lt_648_s25 {N : Nat} (hN : 1 ≤ N) : 2 ^ (1027 * N) < 3 ^ (648 * N) := by
  have h84 : 2 ^ 84 < 3 ^ 53 := by
    have h1 := fastPow_eq_s25 2 84 84 (Nat.le_refl _)
    have h2 := fastPow_eq_s25 3 53 53 (Nat.le_refl _)
    have hchk : fastPow_s25 2 84 84 < fastPow_s25 3 53 53 := by decide
    rw [← h1, ← h2]; exact hchk
  have h19 : 2 ^ 19 < 3 ^ 12 := by decide
  have ha : 2 ^ (84 * (12 * N)) < 3 ^ (53 * (12 * N)) := by
    rw [Nat.pow_mul 2 84 (12 * N), Nat.pow_mul 3 53 (12 * N)]
    exact pow_lt_pow_left_s25 h84 (k := 12 * N) (by omega)
  have hb : 2 ^ (19 * N) < 3 ^ (12 * N) := by
    rw [Nat.pow_mul, Nat.pow_mul]; exact pow_lt_pow_left_s25 h19 hN
  have he1 : 1027 * N = 84 * (12 * N) + 19 * N := by rw [← Nat.mul_assoc 84 12 N]; omega
  have he2 : 648 * N = 53 * (12 * N) + 12 * N := by rw [← Nat.mul_assoc 53 12 N]; omega
  rw [he1, he2, Nat.pow_add, Nat.pow_add]
  exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_right ha (Nat.pow_pos (by decide)))
    (Nat.mul_lt_mul_of_pos_left hb (Nat.pow_pos (by decide)))

private theorem pow_pow_le_pow_s25 {a b c d : Nat} (ha : 1 ≤ a) (h : b * c ≤ d) :
    (a ^ b) ^ c ≤ a ^ d := by
  rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right ha h

private theorem F_T1_cube_lt_pow2_100_s25 : 9447915812 ^ 3 < 2 ^ 100 := by
  have h1 := fastPow_eq_s25 9447915812 3 3 (Nat.le_refl _)
  have h2 := fastPow_eq_s25 2 100 100 (Nat.le_refl _)
  have hchk : fastPow_s25 9447915812 3 3 < fastPow_s25 2 100 100 := by decide
  rw [← h1, ← h2]; exact hchk

private theorem rhin_F_pow_lt_pow2_s25 {N k e M : Nat} (hN : 1 ≤ N) (he : 1 ≤ e)
    (hlt : N < 2 ^ k) (hM : (9 + 14 * k) * e ≤ M) :
    (458 * N ^ 14 + 1) ^ e < 2 ^ M := by
  have h1 : N ^ 14 < (2 ^ k) ^ 14 := pow_lt_pow_left_s25 hlt (by decide)
  have h2 : 458 * N ^ 14 + 1 ≤ 2 ^ 9 * N ^ 14 := by
    rw [show (2 : Nat) ^ 9 = 512 from rfl]
    have : 1 ≤ N ^ 14 := Nat.pow_pos (by omega); omega
  have h3 : 2 ^ 9 * N ^ 14 < 2 ^ 9 * (2 ^ k) ^ 14 := Nat.mul_lt_mul_of_pos_left h1 (by decide)
  rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm k 14] at h3
  have hlt1 : 458 * N ^ 14 + 1 < 2 ^ (9 + 14 * k) := Nat.lt_of_le_of_lt h2 h3
  exact Nat.lt_of_lt_of_le (pow_lt_pow_left_s25 hlt1 he) (pow_pow_le_pow_s25 (by decide) hM)

/-- Half-exponent lower bound under Rhin for ALL `N ≥ 17`, reusing Stage 23 `G1_v2_half_bound_17_to_681`. -/
theorem denom_ge_pow3_half_rhin (hlog : Log23IrrationalityMeasure 14 458)
    {N r : Nat} (hN : 17 ≤ N) (hr : 1 ≤ r) (hrN : r < N) (h3lt2 : 3 ^ r < 2 ^ N) :
    3 ^ ((N + 1) / 2) ≤ 2 ^ N - 3 ^ r := by
  by_cases h681 : N ≤ 681
  · exact G1_v2_half_bound_17_to_681 N r hN h681 hr hrN h3lt2
  · have hrhin := hlog.2 N r (by omega) hr h3lt2
    have h2N : 2 ^ N ≤ (458 * N ^ 14 + 1) * (2 ^ N - 3 ^ r) := by
      have hadd := Nat.sub_add_cancel (Nat.le_of_lt h3lt2); rw [Nat.add_mul, Nat.one_mul]; omega
    have hbase682 : (458 * 682 ^ 14 + 1) * 3 ^ ((682 + 1) / 2) < 2 ^ 682 := by
      have h1 := fastPow_eq_s25 682 14 14 (Nat.le_refl _)
      have h2 := fastPow_eq_s25 3 341 341 (Nat.le_refl _)
      have h3 := fastPow_eq_s25 2 682 682 (Nat.le_refl _)
      have hchk : (458 * fastPow_s25 682 14 14 + 1) * fastPow_s25 3 341 341 < fastPow_s25 2 682 682 := by decide
      rw [show (682 + 1) / 2 = 341 from rfl, ← h1, ← h2, ← h3]; exact hchk
    have hbase683 : (458 * 683 ^ 14 + 1) * 3 ^ ((683 + 1) / 2) < 2 ^ 683 := by
      have h1 := fastPow_eq_s25 683 14 14 (Nat.le_refl _)
      have h2 := fastPow_eq_s25 3 342 342 (Nat.le_refl _)
      have h3 := fastPow_eq_s25 2 683 683 (Nat.le_refl _)
      have hchk : (458 * fastPow_s25 683 14 14 + 1) * fastPow_s25 3 342 342 < fastPow_s25 2 683 683 := by decide
      rw [show (683 + 1) / 2 = 342 from rfl, ← h1, ← h2, ← h3]; exact hchk
    have hpoly : ∀ M : Nat, 128 ≤ M → 3 * (458 * (M + 2) ^ 14 + 1) ≤ 4 * (458 * M ^ 14 + 1) := by
      intro M hM
      have hpow : (64 * (M + 2)) ^ 14 ≤ (65 * M) ^ 14 := pow_le_pow_left_s25 (by omega) 14
      rw [Nat.mul_pow, Nat.mul_pow] at hpow
      have hconst : 3 * 65 ^ 14 ≤ 4 * 64 ^ 14 := by decide
      have hle : 64 ^ 14 * (3 * (M + 2) ^ 14) ≤ 64 ^ 14 * (4 * M ^ 14) := by
        calc 64 ^ 14 * (3 * (M + 2) ^ 14) = 3 * (64 ^ 14 * (M + 2) ^ 14) := by ac_rfl
          _ ≤ 3 * (65 ^ 14 * M ^ 14) := Nat.mul_le_mul_left 3 hpow
          _ = (3 * 65 ^ 14) * M ^ 14 := (Nat.mul_assoc _ _ _).symm
          _ ≤ (4 * 64 ^ 14) * M ^ 14 := Nat.mul_le_mul_right _ hconst
          _ = 64 ^ 14 * (4 * M ^ 14) := by ac_rfl
      have h34 : 3 * (M + 2) ^ 14 ≤ 4 * M ^ 14 := Nat.le_of_mul_le_mul_left hle (Nat.pow_pos (by decide))
      omega
    have hind : ∀ k : Nat, (458 * (682 + k) ^ 14 + 1) * 3 ^ ((682 + k + 1) / 2) < 2 ^ (682 + k) := by
      intro k; induction k using Nat.strongRecOn with
      | ind k ih =>
        match k with
        | 0 => rw [show 682 + 0 = 682 from rfl]; exact hbase682
        | 1 => rw [show 682 + 1 = 683 from rfl]; exact hbase683
        | m + 2 =>
          have ihm := ih m (by omega); have hp := hpoly (682 + m) (by omega)
          have hexp1 : (682 + (m + 2) + 1) / 2 = (682 + m + 1) / 2 + 1 := by omega
          have hexp2 : 682 + (m + 2) = (682 + m) + 2 := by omega
          rw [hexp1, hexp2, Nat.pow_succ 3 _, Nat.pow_succ 2 _, Nat.pow_succ 2 _]
          have hl : (458 * (682 + m + 2) ^ 14 + 1) * (3 ^ ((682 + m + 1) / 2) * 3) =
              (3 * (458 * (682 + m + 2) ^ 14 + 1)) * 3 ^ ((682 + m + 1) / 2) := by
            rw [Nat.mul_comm (3 ^ ((682 + m + 1) / 2)) 3, Nat.mul_left_comm, ← Nat.mul_assoc]
          have hmid : (3 * (458 * (682 + m + 2) ^ 14 + 1)) * 3 ^ ((682 + m + 1) / 2) ≤
              (4 * (458 * (682 + m) ^ 14 + 1)) * 3 ^ ((682 + m + 1) / 2) :=
            Nat.mul_le_mul_right _ hp
          have hr : (4 * (458 * (682 + m) ^ 14 + 1)) * 3 ^ ((682 + m + 1) / 2) =
              4 * ((458 * (682 + m) ^ 14 + 1) * 3 ^ ((682 + m + 1) / 2)) :=
            Nat.mul_assoc 4 _ _
          have hlt : 4 * ((458 * (682 + m) ^ 14 + 1) * 3 ^ ((682 + m + 1) / 2)) <
              4 * 2 ^ (682 + m) := Nat.mul_lt_mul_of_pos_left ihm (by decide)
          have h2eq : 4 * 2 ^ (682 + m) = 2 ^ (682 + m) * 2 * 2 := by
            rw [Nat.mul_assoc, show (2 : Nat) * 2 = 4 from rfl, Nat.mul_comm]
          rw [hl]; rw [hr] at hmid; rw [← h2eq]; exact Nat.lt_of_le_of_lt hmid hlt
    have hk := hind (N - 682); rw [show 682 + (N - 682) = N by omega] at hk
    exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hk h2N))

theorem sharp_half_period_unconditional_17_to_681 {N x0 s t p : Nat}
    (hN17 : 17 ≤ N) (hN681 : N ≤ 681) (hcyc : iterT N x0 = x0) (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hne : iterT s x0 ≠ iterT t x0) (hp : p ≤ N) (hp_half : N ≤ 2 * p)
    (hag : ∀ i < p, (UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.parityWord N x0)).getD i false =
                    (UnconditionalCycleObstructions.rotL t (UnconditionalCycleObstructions.parityWord N x0)).getD i false) :
    False := by
  have hprops := UnconditionalCycleObstructions.nontrivial_cycle_denom_props (by omega) hcyc hmin
  have hD_lo := G1_v2_half_bound_17_to_681 N (oddCount N x0) hN17 hN681 hprops.2.1 hprops.2.2.1 hprops.2.2.2.1
  have hD_hi := (CyclePrefixObstructions.cycle_no_long_common_prefix_of_ne (by omega) hcyc hmin hne hp hag).2.2.2.1
  have hle : 3 ^ (N - p) ≤ 3 ^ ((N + 1) / 2) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem sharp_half_period_rhin_all_N_ge_17 (hlog : Log23IrrationalityMeasure 14 458)
    {N x0 s t p : Nat} (hN17 : 17 ≤ N) (hcyc : iterT N x0 = x0) (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hne : iterT s x0 ≠ iterT t x0) (hp : p ≤ N) (hp_half : N ≤ 2 * p)
    (hag : ∀ i < p, (UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.parityWord N x0)).getD i false =
                    (UnconditionalCycleObstructions.rotL t (UnconditionalCycleObstructions.parityWord N x0)).getD i false) :
    False := by
  have hprops := UnconditionalCycleObstructions.nontrivial_cycle_denom_props (by omega) hcyc hmin
  have hD_lo := denom_ge_pow3_half_rhin hlog hN17 hprops.2.1 hprops.2.2.1 hprops.2.2.2.1
  have hD_hi := (CyclePrefixObstructions.cycle_no_long_common_prefix_of_ne (by omega) hcyc hmin hne hp hag).2.2.2.1
  have hle : 3 ^ (N - p) ≤ 3 ^ ((N + 1) / 2) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem balanced_sharp_pow149_le_s25 {N r p w : Nat}
    (hN : 1 ≤ N) (_hp : p ≤ N) (hrN : r ≤ N) (hwm : w ≤ N - p)
    (hbal : w * N ≤ (N - p) * r) (h3lt2 : 3 ^ r < 2 ^ N) :
    (2 ^ (N - p - w) * 3 ^ w) ^ 149 ≤ 2 ^ (204 * (N - p)) := by
  have hstep1 : (2 ^ (N - p - w) * 3 ^ w) ^ N ≤ (2 ^ (N - r) * 3 ^ r) ^ (N - p) := by
    have hmul : (2 ^ (N - p - w) * 3 ^ w) ^ N * 2 ^ ((N - p) * r) ≤
        (2 ^ (N - r) * 3 ^ r) ^ (N - p) * 2 ^ ((N - p) * r) := by
      have hlhs : (2 ^ (N - p - w) * 3 ^ w) ^ N * 2 ^ ((N - p) * r) =
          2 ^ ((N - p) * N) * (3 ^ (w * N) * 2 ^ ((N - p) * r - w * N)) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
        have he1 : (N - p - w) * N + (N - p) * r = (N - p) * N + ((N - p) * r - w * N) := by
          have : (N - p - w) * N + w * N = (N - p) * N := by rw [← Nat.add_mul, Nat.sub_add_cancel hwm]
          omega
        calc 2 ^ ((N - p - w) * N) * 3 ^ (w * N) * 2 ^ ((N - p) * r)
          _ = 2 ^ ((N - p - w) * N + (N - p) * r) * 3 ^ (w * N) := by rw [Nat.pow_add]; ac_rfl
          _ = 2 ^ ((N - p) * N) * (3 ^ (w * N) * 2 ^ ((N - p) * r - w * N)) := by rw [he1, Nat.pow_add]; ac_rfl
      have hrhs : (2 ^ (N - r) * 3 ^ r) ^ (N - p) * 2 ^ ((N - p) * r) =
          2 ^ ((N - p) * N) * 3 ^ ((N - p) * r) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
        have he2 : (N - r) * (N - p) + (N - p) * r = (N - p) * N := by
          rw [Nat.mul_comm (N - p) r, ← Nat.add_mul, Nat.sub_add_cancel hrN, Nat.mul_comm]
        calc 2 ^ ((N - r) * (N - p)) * 3 ^ (r * (N - p)) * 2 ^ ((N - p) * r)
          _ = 2 ^ ((N - r) * (N - p) + (N - p) * r) * 3 ^ (r * (N - p)) := by rw [Nat.pow_add]; ac_rfl
          _ = 2 ^ ((N - p) * N) * 3 ^ ((N - p) * r) := by rw [he2, Nat.mul_comm r (N - p)]
      rw [hlhs, hrhs]; apply Nat.mul_le_mul_left
      calc 3 ^ (w * N) * 2 ^ ((N - p) * r - w * N)
        _ ≤ 3 ^ (w * N) * 3 ^ ((N - p) * r - w * N) := Nat.mul_le_mul_left _ (pow_le_pow_left_s25 (by decide) _)
        _ = 3 ^ ((N - p) * r) := by rw [← Nat.pow_add, Nat.add_sub_of_le hbal]
    rw [Nat.mul_comm _ (2 ^ ((N - p) * r)), Nat.mul_comm _ (2 ^ ((N - p) * r))] at hmul
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide))
  have hstep2 : (2 ^ (N - r) * 3 ^ r) ^ 149 ≤ 2 ^ (204 * N) := by
    have hconv := pow3_mul_le_pow2_of_conv_s25 (by decide : 94 ≤ 149) conv_94_149_s25 h3lt2
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm r 149]
    have hadd : (N - r) * 149 + 149 * r = 149 * N := by
      rw [Nat.mul_comm 149 r, ← Nat.add_mul, Nat.sub_add_cancel hrN, Nat.mul_comm]
    calc 2 ^ ((N - r) * 149) * 3 ^ (149 * r)
      _ ≤ 2 ^ ((N - r) * 149) * (2 ^ (149 * r) * 2 ^ (55 * N)) := Nat.mul_le_mul_left _ hconv
      _ = 2 ^ (204 * N) := by rw [← Nat.mul_assoc, ← Nat.pow_add, hadd, ← Nat.pow_add, ← Nat.add_mul]
  have hpowN : ((2 ^ (N - p - w) * 3 ^ w) ^ 149) ^ N ≤ (2 ^ (204 * (N - p))) ^ N := by
    calc ((2 ^ (N - p - w) * 3 ^ w) ^ 149) ^ N
      _ = ((2 ^ (N - p - w) * 3 ^ w) ^ N) ^ 149 := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm 149 N]
      _ ≤ ((2 ^ (N - r) * 3 ^ r) ^ (N - p)) ^ 149 := pow_le_pow_left_s25 hstep1 149
      _ = ((2 ^ (N - r) * 3 ^ r) ^ 149) ^ (N - p) := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (N - p) 149]
      _ ≤ (2 ^ (204 * N)) ^ (N - p) := pow_le_pow_left_s25 hstep2 (N - p)
      _ = (2 ^ (204 * (N - p))) ^ N := by rw [← Nat.pow_mul, ← Nat.pow_mul]; congr 1; ac_rfl
  exact le_of_pow_le_pow_s25 hN hpowN

theorem sharp_balanced_027N_of_mult {N x0 s t p F : Nat}
    (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hne : iterT s x0 ≠ iterT t x0) (hp : p ≤ N) (hp27 : 27 * N ≤ 100 * p)
    (hag : ∀ i < p, (UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.parityWord N x0)).getD i false =
                    (UnconditionalCycleObstructions.rotL t (UnconditionalCycleObstructions.parityWord N x0)).getD i false)
    (hbal : UnconditionalCycleObstructions.ones ((UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.parityWord N x0)).drop p) * N ≤ (N - p) * oddCount N x0)
    (hF : 2 ^ N ≤ F * (2 ^ N - 3 ^ oddCount N x0)) (hF_lt : F ^ 149 < 2 ^ ((8 * N) / 100)) : False := by
  have hprops := UnconditionalCycleObstructions.nontrivial_cycle_denom_props hN hcyc hmin
  have hres := CyclePrefixObstructions.cycle_no_long_common_prefix_of_ne hN hcyc hmin hne hp hag
  let w := UnconditionalCycleObstructions.ones ((UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.parityWord N x0)).drop p)
  let D := 2 ^ N - 3 ^ oddCount N x0
  have hD_lt : D < 2 ^ (N - p - w) * 3 ^ w := by
    have h1 : 2 ^ (N - p - w) - 1 < 2 ^ (N - p - w) := by have := Nat.pow_pos (a := 2) (n := N - p - w) (by decide); omega
    exact Nat.lt_of_le_of_lt hres.2.2.1 (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      (Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by decide))))
  have hbal149 := balanced_sharp_pow149_le_s25 hN hp (Nat.le_of_lt hprops.2.2.1) (Nat.le_of_lt hres.2.1) hbal hprops.2.2.2.1
  have hexp : (8 * N) / 100 + 204 * (N - p) ≤ 149 * N := by
    have h1 : 100 * ((8 * N) / 100) ≤ 8 * N := by have := Nat.div_add_mod (8 * N) 100; omega
    have h2 : 204 * (N - p) + 204 * p = 204 * N := by rw [← Nat.mul_add, Nat.sub_add_cancel hp]
    omega
  have hlt : (2 ^ N) ^ 149 < (2 ^ N) ^ 149 := by
    calc (2 ^ N) ^ 149 ≤ (F * D) ^ 149 := pow_le_pow_left_s25 hF 149
      _ = F ^ 149 * D ^ 149 := Nat.mul_pow _ _ 149
      _ ≤ F ^ 149 * 2 ^ (204 * (N - p)) :=
          Nat.mul_le_mul_left _ (Nat.le_trans (pow_le_pow_left_s25 (Nat.le_of_lt hD_lt) 149) hbal149)
      _ < 2 ^ ((8 * N) / 100) * 2 ^ (204 * (N - p)) := Nat.mul_lt_mul_of_pos_right hF_lt (Nat.pow_pos (by decide))
      _ = 2 ^ ((8 * N) / 100 + 204 * (N - p)) := (Nat.pow_add _ _ _).symm
      _ ≤ 2 ^ (149 * N) := Nat.pow_le_pow_right (by decide) hexp
      _ = (2 ^ N) ^ 149 := by rw [← Nat.pow_mul, Nat.mul_comm 149 N]
  exact Nat.lt_irrefl _ hlt

theorem sharp_all_ones_024N_of_mult {N x0 s t p F : Nat}
    (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hne : iterT s x0 ≠ iterT t x0) (hp : p ≤ N) (hp24 : 24 * N ≤ 100 * p)
    (hag : ∀ i < p, (UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.parityWord N x0)).getD i false =
                    (UnconditionalCycleObstructions.rotL t (UnconditionalCycleObstructions.parityWord N x0)).getD i false)
    (hall1 : UnconditionalCycleObstructions.ones ((UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.parityWord N x0)).take p) = p)
    (hF : 2 ^ N ≤ F * (2 ^ N - 3 ^ oddCount N x0)) (hF_lt : F ^ 100 < 2 ^ N) : False := by
  have hprops := UnconditionalCycleObstructions.nontrivial_cycle_denom_props hN hcyc hmin
  have hres := CyclePrefixObstructions.cycle_no_long_common_prefix_of_ne hN hcyc hmin hne hp hag
  let W := UnconditionalCycleObstructions.parityWord N x0
  let r := oddCount N x0
  let w := UnconditionalCycleObstructions.ones ((UnconditionalCycleObstructions.rotL s W).drop p)
  let D := 2 ^ N - 3 ^ r
  have hw_eq : w + p = r := by
    have hsplit : UnconditionalCycleObstructions.ones ((UnconditionalCycleObstructions.rotL s W).take p) +
        UnconditionalCycleObstructions.ones ((UnconditionalCycleObstructions.rotL s W).drop p) =
        UnconditionalCycleObstructions.ones (UnconditionalCycleObstructions.rotL s W) := by
      rw [← UnconditionalCycleObstructions.ones_append, List.take_append_drop]
    have hrot : UnconditionalCycleObstructions.ones (UnconditionalCycleObstructions.rotL s W) = r := by
      rw [UnconditionalCycleObstructions.ones_rotL, UnconditionalCycleObstructions.ones_parityWord]
    dsimp only [W, r, w] at hsplit hrot ⊢; rw [hall1, hrot] at hsplit; omega
  have hD_lt : D < 2 ^ (N - r) * 3 ^ w := by
    have heq : N - p - w = N - r := by omega
    have h1 : 2 ^ (N - r) - 1 < 2 ^ (N - r) := by have := Nat.pow_pos (a := 2) (n := N - r) (by decide); omega
    have hle := hres.2.2.1; rw [heq] at hle
    exact Nat.lt_of_le_of_lt hle (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      (Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by decide))))
  have hstep27 : (2 ^ (N - r) * 3 ^ w) ^ 27 * 3 ^ (27 * p) ≤ 2 ^ (27 * N) * 2 ^ (10 * N) := by
    have hconv := pow3_mul_le_pow2_of_conv_s25 (by decide : 17 ≤ 27) conv_17_27_s25 hprops.2.2.2.1
    have hadd1 : 27 * w + 27 * p = 27 * r := by rw [← Nat.mul_add, hw_eq]
    have hadd2 : (N - r) * 27 + 27 * r = 27 * N := by
      rw [Nat.mul_comm 27 r, ← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hprops.2.2.1), Nat.mul_comm]
    calc (2 ^ (N - r) * 3 ^ w) ^ 27 * 3 ^ (27 * p)
      _ = 2 ^ ((N - r) * 27) * 3 ^ (27 * r) := by
          rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm w 27, Nat.mul_assoc, ← Nat.pow_add, hadd1]
      _ ≤ 2 ^ ((N - r) * 27) * (2 ^ (27 * r) * 2 ^ (10 * N)) := Nat.mul_le_mul_left _ hconv
      _ = 2 ^ (27 * N) * 2 ^ (10 * N) := by rw [← Nat.mul_assoc, ← Nat.pow_add, hadd2]
  have hF2700 : (F ^ 100) ^ 27 < 2 ^ (27 * N) := by
    have h := pow_lt_pow_left_s25 hF_lt (by decide : 1 ≤ 27)
    rw [← Nat.pow_mul 2 N 27, Nat.mul_comm N 27] at h; exact h
  have hF_2_lt_3 : (F ^ 100) ^ 27 * 2 ^ (1000 * N) < 3 ^ (2700 * p) := by
    have hexp_p : 648 * N ≤ 2700 * p := by omega
    calc (F ^ 100) ^ 27 * 2 ^ (1000 * N)
      _ < 2 ^ (27 * N) * 2 ^ (1000 * N) := Nat.mul_lt_mul_of_pos_right hF2700 (Nat.pow_pos (by decide))
      _ = 2 ^ (1027 * N) := by rw [← Nat.pow_add, ← Nat.add_mul]
      _ < 3 ^ (648 * N) := conv_pow_1027_lt_648_s25 hN
      _ ≤ 3 ^ (2700 * p) := Nat.pow_le_pow_right (by decide) hexp_p
  have hD2700 : (D ^ 27) ^ 100 * 3 ^ (2700 * p) ≤ 2 ^ (2700 * N) * 2 ^ (1000 * N) := by
    have h := pow_le_pow_left_s25 (Nat.le_trans (Nat.mul_le_mul_right _ (pow_le_pow_left_s25 (Nat.le_of_lt hD_lt) 27)) hstep27) 100
    rw [Nat.mul_pow, ← Nat.pow_mul 3 (27 * p) 100, Nat.mul_pow, ← Nat.pow_mul 2 (27 * N) 100, ← Nat.pow_mul 2 (10 * N) 100] at h
    rw [show 27 * p * 100 = 2700 * p by omega,
        show 27 * N * 100 = 2700 * N by omega, show 10 * N * 100 = 1000 * N by omega] at h
    exact h
  have hFD_eq : ((F * D) ^ 27) ^ 100 = (F ^ 100) ^ 27 * (D ^ 27) ^ 100 := by
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul F 27 100, Nat.mul_comm 27 100, Nat.pow_mul F 100 27]
  have h2N_eq : ((2 ^ N) ^ 27) ^ 100 = 2 ^ (2700 * N) := by
    rw [← Nat.pow_mul 2 N 27, ← Nat.pow_mul 2 (N * 27) 100, show N * 27 * 100 = 2700 * N by omega]
  have hlt_final : 2 ^ (2700 * N) * 3 ^ (2700 * p) < 2 ^ (2700 * N) * 3 ^ (2700 * p) := by
    calc 2 ^ (2700 * N) * 3 ^ (2700 * p)
      _ = ((2 ^ N) ^ 27) ^ 100 * 3 ^ (2700 * p) := by rw [h2N_eq]
      _ ≤ ((F * D) ^ 27) ^ 100 * 3 ^ (2700 * p) :=
          Nat.mul_le_mul_right _ (pow_le_pow_left_s25 (pow_le_pow_left_s25 hF 27) 100)
      _ = (F ^ 100) ^ 27 * ((D ^ 27) ^ 100 * 3 ^ (2700 * p)) := by rw [hFD_eq, Nat.mul_assoc]
      _ ≤ (F ^ 100) ^ 27 * (2 ^ (2700 * N) * 2 ^ (1000 * N)) := Nat.mul_le_mul_left _ hD2700
      _ = 2 ^ (2700 * N) * ((F ^ 100) ^ 27 * 2 ^ (1000 * N)) := by ac_rfl
      _ < 2 ^ (2700 * N) * 3 ^ (2700 * p) := Nat.mul_lt_mul_of_pos_left hF_2_lt_3 (Nat.pow_pos (by decide))
  exact Nat.lt_irrefl _ hlt_final

private theorem tier1_bal_F_bound_s25 {N : Nat} (hN : 62500 ≤ N) : 9447915812 ^ 149 < 2 ^ ((8 * N) / 100) := by
  have h1 : 9447915812 ^ 149 ≤ (9447915812 ^ 3) ^ 50 := by
    rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) (by decide)
  have h2 : (9447915812 ^ 3) ^ 50 < (2 ^ 100) ^ 50 := pow_lt_pow_left_s25 F_T1_cube_lt_pow2_100_s25 (by decide)
  have h3 : (2 ^ 100) ^ 50 ≤ 2 ^ ((8 * N) / 100) := pow_pow_le_pow_s25 (by decide) (by omega)
  exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le h2 h3)

private theorem tier2_bal_F_bound_s25 {N : Nat} (hN : 600000 ≤ N) : (458 * N ^ 14 + 1) ^ 149 < 2 ^ ((8 * N) / 100) := by
  have hstep : ∀ k : Nat, 21 ≤ k → 100 * ((9 + 14 * k) * 149) + 100 ≤ 8 * 2 ^ (k - 1) := by
    intro k hk; induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk20 : k = 20
      · subst hk20; decide
      · have hih := ih (by omega)
        have hp : 2 ^ k = 2 * 2 ^ (k - 1) := by
          calc 2 ^ k = 2 ^ ((k - 1) + 1) := congrArg (2 ^ ·) (by omega)
            _ = 2 ^ (k - 1) * 2 := Nat.pow_succ 2 (k - 1)
            _ = 2 * 2 ^ (k - 1) := Nat.mul_comm _ 2
        rw [show k + 1 - 1 = k by omega, hp]; omega
  by_cases hlt20 : N < 2 ^ 20
  · exact rhin_F_pow_lt_pow2_s25 (by omega) (by decide) hlt20 (by omega)
  · let k := bitLen N; have hs := (bitLen_spec N).2 (by omega)
    have hk21 : 21 ≤ k := by
      by_cases h : k ≤ 20
      · exfalso; have h2k : 2 ^ k ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) h
        have hNlt : N < 2 ^ k := hs.2; omega
      · omega
    have hst := hstep k hk21; have hlo : 8 * 2 ^ (k - 1) ≤ 8 * N := Nat.mul_le_mul_left 8 hs.1
    exact rhin_F_pow_lt_pow2_s25 (by omega) (by decide) hs.2 (by omega)

private theorem tier1_ones_F_bound_s25 {N : Nat} (hN : 3350 ≤ N) : 9447915812 ^ 100 < 2 ^ N := by
  have h99_eq : 9447915812 ^ 99 = (9447915812 ^ 3) ^ 33 := by rw [← Nat.pow_mul]
  have h99 : (9447915812 ^ 3) ^ 33 < (2 ^ 100) ^ 33 := pow_lt_pow_left_s25 F_T1_cube_lt_pow2_100_s25 (by decide)
  have h100 : (9447915812 ^ 3) ^ 33 * 9447915812 < (2 ^ 100) ^ 33 * 2 ^ 34 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_right h99 (by decide))
      (Nat.mul_lt_mul_of_pos_left (by decide : 9447915812 < 2 ^ 34) (Nat.pow_pos (Nat.pow_pos (by decide))))
  have hle : (2 ^ 100) ^ 33 * 2 ^ 34 ≤ 2 ^ N := by
    have ha : (2 ^ 100) ^ 33 ≤ 2 ^ (N - 34) := pow_pow_le_pow_s25 (by decide) (by omega)
    calc (2 ^ 100) ^ 33 * 2 ^ 34 ≤ 2 ^ (N - 34) * 2 ^ 34 := Nat.mul_le_mul_right _ ha
      _ = 2 ^ N := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  rw [Nat.pow_succ 9447915812 99, h99_eq]
  exact Nat.lt_of_lt_of_le h100 hle

private theorem tier2_ones_F_bound_s25 {N : Nat} (hN : 24000 ≤ N) : (458 * N ^ 14 + 1) ^ 100 < 2 ^ N := by
  have hstep : ∀ k : Nat, 16 ≤ k → (9 + 14 * k) * 100 ≤ 2 ^ (k - 1) := by
    intro k hk; induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk15 : k = 15
      · subst hk15; decide
      · have hih := ih (by omega)
        have hp : 2 ^ k = 2 * 2 ^ (k - 1) := by
          calc 2 ^ k = 2 ^ ((k - 1) + 1) := congrArg (2 ^ ·) (by omega)
            _ = 2 ^ (k - 1) * 2 := Nat.pow_succ 2 (k - 1)
            _ = 2 * 2 ^ (k - 1) := Nat.mul_comm _ 2
        rw [show k + 1 - 1 = k by omega, hp]; omega
  by_cases hlt15 : N < 2 ^ 15
  · exact rhin_F_pow_lt_pow2_s25 (by omega) (by decide) hlt15 (by omega)
  · let k := bitLen N; have hs := (bitLen_spec N).2 (by omega)
    have hk16 : 16 ≤ k := by
      by_cases h : k ≤ 15
      · exfalso; have h2k : 2 ^ k ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) h
        have hNlt : N < 2 ^ k := hs.2; omega
      · omega
    exact rhin_F_pow_lt_pow2_s25 (by omega) (by decide) hs.2 (Nat.le_trans (hstep k hk16) hs.1)

/-- **Theorem II.1 (Tier 1 Balanced `0.27 N` & All-`1` `0.24 N` Repeated-Factor Exclusion, zero Rhin)** -/
theorem sharp_linear_repeated_factor_tier1 {N x0 s t p : Nat}
    (hcyc : iterT N x0 = x0) (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hne : iterT s x0 ≠ iterT t x0) (hp : p ≤ N)
    (hag : ∀ i < p, (UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.parityWord N x0)).getD i false =
                    (UnconditionalCycleObstructions.rotL t (UnconditionalCycleObstructions.parityWord N x0)).getD i false)
    (hcase :
      (17 ≤ N ∧ N ≤ 681 ∧ N ≤ 2 * p) ∨
      (oddCount N x0 < 623217985 ∧ 62500 ≤ N ∧ 27 * N ≤ 100 * p ∧
        UnconditionalCycleObstructions.ones ((UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.parityWord N x0)).drop p) * N ≤ (N - p) * oddCount N x0) ∨
      (oddCount N x0 < 623217985 ∧ 3350 ≤ N ∧ 24 * N ≤ 100 * p ∧
        UnconditionalCycleObstructions.ones ((UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.parityWord N x0)).take p) = p)) :
    False := by
  rcases hcase with ⟨h17, h681, hhalf⟩ | ⟨hrR, hN62, hp27, hbal⟩ | ⟨hrR, hN33, hp24, hall1⟩
  · exact sharp_half_period_unconditional_17_to_681 h17 h681 hcyc hmin hne hp hhalf hag
  · have hprops := UnconditionalCycleObstructions.nontrivial_cycle_denom_props (by omega) hcyc hmin
    exact sharp_balanced_027N_of_mult (by omega) hcyc hmin hne hp hp27 hag hbal
      (tier1_denom_lower_623217985 hprops.2.1 hrR hprops.2.2.2.1).2 (tier1_bal_F_bound_s25 hN62)
  · have hprops := UnconditionalCycleObstructions.nontrivial_cycle_denom_props (by omega) hcyc hmin
    exact sharp_all_ones_024N_of_mult (by omega) hcyc hmin hne hp hp24 hag hall1
      (tier1_denom_lower_623217985 hprops.2.1 hrR hprops.2.2.2.1).2 (tier1_ones_F_bound_s25 hN33)

/-- **Theorem II.2 (Global Balanced `0.27 N` & All-`1` `0.24 N` Exclusion, `MainResults #86`, `(b)` `缩小 R`)** -/
theorem sharp_linear_repeated_factor_exclusion (hlog : Log23IrrationalityMeasure 14 458)
    {N x0 s t p : Nat} (hcyc : iterT N x0 = x0) (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hne : iterT s x0 ≠ iterT t x0) (hp : p ≤ N)
    (hag : ∀ i < p, (UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.parityWord N x0)).getD i false =
                    (UnconditionalCycleObstructions.rotL t (UnconditionalCycleObstructions.parityWord N x0)).getD i false)
    (hcase :
      (17 ≤ N ∧ N ≤ 2 * p) ∨
      (62500 ≤ N ∧ 27 * N ≤ 100 * p ∧
        UnconditionalCycleObstructions.ones ((UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.parityWord N x0)).drop p) * N ≤ (N - p) * oddCount N x0) ∨
      (3350 ≤ N ∧ 24 * N ≤ 100 * p ∧
        UnconditionalCycleObstructions.ones ((UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.parityWord N x0)).take p) = p)) :
    False := by
  rcases hcase with ⟨h17, hhalf⟩ | ⟨hN62, hp27, hbal⟩ | ⟨hN33, hp24, hall1⟩
  · exact sharp_half_period_rhin_all_N_ge_17 hlog h17 hcyc hmin hne hp hhalf hag
  · by_cases hrR : oddCount N x0 < 623217985
    · exact sharp_linear_repeated_factor_tier1 hcyc hmin hne hp hag (Or.inr (Or.inl ⟨hrR, hN62, hp27, hbal⟩))
    · have hprops := UnconditionalCycleObstructions.nontrivial_cycle_denom_props (by omega) hcyc hmin
      have hrhin := hlog.2 N (oddCount N x0) (by omega) hprops.2.1 hprops.2.2.2.1
      have hF : 2 ^ N ≤ (458 * N ^ 14 + 1) * (2 ^ N - 3 ^ oddCount N x0) := by
        have := Nat.sub_add_cancel (Nat.le_of_lt hprops.2.2.2.1); rw [Nat.add_mul, Nat.one_mul]; omega
      exact sharp_balanced_027N_of_mult (by omega) hcyc hmin hne hp hp27 hag hbal hF
        (tier2_bal_F_bound_s25 (by have := hprops.2.2.1; omega))
  · by_cases hrR : oddCount N x0 < 623217985
    · exact sharp_linear_repeated_factor_tier1 hcyc hmin hne hp hag (Or.inr (Or.inr ⟨hrR, hN33, hp24, hall1⟩))
    · have hprops := UnconditionalCycleObstructions.nontrivial_cycle_denom_props (by omega) hcyc hmin
      have hrhin := hlog.2 N (oddCount N x0) (by omega) hprops.2.1 hprops.2.2.2.1
      have hF : 2 ^ N ≤ (458 * N ^ 14 + 1) * (2 ^ N - 3 ^ oddCount N x0) := by
        have := Nat.sub_add_cancel (Nat.le_of_lt hprops.2.2.2.1); rw [Nat.add_mul, Nat.one_mul]; omega
      exact sharp_all_ones_024N_of_mult (by omega) hcyc hmin hne hp hp24 hag hall1 hF
        (tier2_ones_F_bound_s25 (by have := hprops.2.2.1; omega))

/-! ## Part III: Coprime (`gcd = 1`) Linear-Deficit High-Entropy Family `F_D` (`MainResults #87`) -/

def block6W5 (c : Nat) : List Bool :=
  match c with
  | 0 => [true, true, true, true, false, true]
  | 1 => [true, true, true, false, true, true]
  | 2 => [true, true, false, true, true, true]
  | _ => [true, false, true, true, true, true]

def block6W5List : Nat → List (List Bool)
  | 0 => [[]]
  | m + 1 =>
    (block6W5List m).map (block6W5 0 ++ ·) ++ (block6W5List m).map (block6W5 1 ++ ·) ++
    (block6W5List m).map (block6W5 2 ++ ·) ++ (block6W5List m).map (block6W5 3 ++ ·)

def buildFamilyDWord (t : Nat) (A B C : List Bool) : List Bool :=
  List.replicate (30 * t + 22) true ++ [false, false] ++ A ++
  ([false, false] ++ List.replicate 9 true ++ [false, false]) ++ B ++
  ([false, false] ++ List.replicate 10 true ++ [false, false]) ++ C ++
  (List.replicate (12 * t + 6) false ++ [true] ++ List.replicate (12 * t + 6) false ++
   [true, true] ++ List.replicate (13 * t + 5) false)

def familyD (t : Nat) : List (List Bool) :=
  let ws := block6W5List (3 * t)
  (ws.map fun A => (ws.map fun B => ws.map fun C => buildFamilyDWord t A B C).flatten).flatten

private def famDBit (t : Nat) (A B C : List Bool) (j : Nat) : Bool :=
  if j < 30 * t + 22 then true
  else if j < 30 * t + 24 then false
  else if j < 48 * t + 24 then A.getD (j - (30 * t + 24)) false
  else if j < 48 * t + 26 then false
  else if j < 48 * t + 35 then true
  else if j < 48 * t + 37 then false
  else if j < 66 * t + 37 then B.getD (j - (48 * t + 37)) false
  else if j < 66 * t + 39 then false
  else if j < 66 * t + 49 then true
  else if j < 66 * t + 51 then false
  else if j < 84 * t + 51 then C.getD (j - (66 * t + 51)) false
  else if j < 96 * t + 57 then false
  else if j = 96 * t + 57 then true
  else if j < 108 * t + 64 then false
  else if j < 108 * t + 66 then true
  else false

private theorem famDBit_M1 {t A B C j} (h : j < 30 * t + 22) : famDBit t A B C j = true := by
  unfold famDBit; simp only [h, ↓reduceIte]
private theorem famDBit_sep1 {t A B C j} (h1 : 30 * t + 22 ≤ j) (h2 : j < 30 * t + 24) : famDBit t A B C j = false := by
  unfold famDBit; simp only [show ¬(j < 30 * t + 22) by omega, h2, ↓reduceIte]
private theorem famDBit_A {t A B C j} (h1 : 30 * t + 24 ≤ j) (h2 : j < 48 * t + 24) : famDBit t A B C j = A.getD (j - (30 * t + 24)) false := by
  unfold famDBit; simp only [show ¬(j < 30 * t + 22) by omega, show ¬(j < 30 * t + 24) by omega, h2, ↓reduceIte]
private theorem famDBit_sep2a {t A B C j} (h1 : 48 * t + 24 ≤ j) (h2 : j < 48 * t + 26) : famDBit t A B C j = false := by
  unfold famDBit; simp only [show ¬(j < 30 * t + 22) by omega, show ¬(j < 30 * t + 24) by omega, show ¬(j < 48 * t + 24) by omega, h2, ↓reduceIte]
private theorem famDBit_M2 {t A B C j} (h1 : 48 * t + 26 ≤ j) (h2 : j < 48 * t + 35) : famDBit t A B C j = true := by
  unfold famDBit; simp only [show ¬(j < 30 * t + 22) by omega, show ¬(j < 30 * t + 24) by omega, show ¬(j < 48 * t + 24) by omega, show ¬(j < 48 * t + 26) by omega, h2, ↓reduceIte]
private theorem famDBit_sep2b {t A B C j} (h1 : 48 * t + 35 ≤ j) (h2 : j < 48 * t + 37) : famDBit t A B C j = false := by
  unfold famDBit; simp only [show ¬(j < 30 * t + 22) by omega, show ¬(j < 30 * t + 24) by omega, show ¬(j < 48 * t + 24) by omega, show ¬(j < 48 * t + 26) by omega, show ¬(j < 48 * t + 35) by omega, h2, ↓reduceIte]
private theorem famDBit_B {t A B C j} (h1 : 48 * t + 37 ≤ j) (h2 : j < 66 * t + 37) : famDBit t A B C j = B.getD (j - (48 * t + 37)) false := by
  unfold famDBit; simp only [show ¬(j < 30 * t + 22) by omega, show ¬(j < 30 * t + 24) by omega, show ¬(j < 48 * t + 24) by omega, show ¬(j < 48 * t + 26) by omega, show ¬(j < 48 * t + 35) by omega, show ¬(j < 48 * t + 37) by omega, h2, ↓reduceIte]
private theorem famDBit_sep3a {t A B C j} (h1 : 66 * t + 37 ≤ j) (h2 : j < 66 * t + 39) : famDBit t A B C j = false := by
  unfold famDBit; simp only [show ¬(j < 30 * t + 22) by omega, show ¬(j < 30 * t + 24) by omega, show ¬(j < 48 * t + 24) by omega, show ¬(j < 48 * t + 26) by omega, show ¬(j < 48 * t + 35) by omega, show ¬(j < 48 * t + 37) by omega, show ¬(j < 66 * t + 37) by omega, h2, ↓reduceIte]
private theorem famDBit_M3 {t A B C j} (h1 : 66 * t + 39 ≤ j) (h2 : j < 66 * t + 49) : famDBit t A B C j = true := by
  unfold famDBit; simp only [show ¬(j < 30 * t + 22) by omega, show ¬(j < 30 * t + 24) by omega, show ¬(j < 48 * t + 24) by omega, show ¬(j < 48 * t + 26) by omega, show ¬(j < 48 * t + 35) by omega, show ¬(j < 48 * t + 37) by omega, show ¬(j < 66 * t + 37) by omega, show ¬(j < 66 * t + 39) by omega, h2, ↓reduceIte]
private theorem famDBit_sep3b {t A B C j} (h1 : 66 * t + 49 ≤ j) (h2 : j < 66 * t + 51) : famDBit t A B C j = false := by
  unfold famDBit; simp only [show ¬(j < 30 * t + 22) by omega, show ¬(j < 30 * t + 24) by omega, show ¬(j < 48 * t + 24) by omega, show ¬(j < 48 * t + 26) by omega, show ¬(j < 48 * t + 35) by omega, show ¬(j < 48 * t + 37) by omega, show ¬(j < 66 * t + 37) by omega, show ¬(j < 66 * t + 39) by omega, show ¬(j < 66 * t + 49) by omega, h2, ↓reduceIte]
private theorem famDBit_C {t A B C j} (h1 : 66 * t + 51 ≤ j) (h2 : j < 84 * t + 51) : famDBit t A B C j = C.getD (j - (66 * t + 51)) false := by
  unfold famDBit; simp only [show ¬(j < 30 * t + 22) by omega, show ¬(j < 30 * t + 24) by omega, show ¬(j < 48 * t + 24) by omega, show ¬(j < 48 * t + 26) by omega, show ¬(j < 48 * t + 35) by omega, show ¬(j < 48 * t + 37) by omega, show ¬(j < 66 * t + 37) by omega, show ¬(j < 66 * t + 39) by omega, show ¬(j < 66 * t + 49) by omega, show ¬(j < 66 * t + 51) by omega, h2, ↓reduceIte]
private theorem famDBit_Z1 {t A B C j} (h1 : 84 * t + 51 ≤ j) (h2 : j < 96 * t + 57) : famDBit t A B C j = false := by
  unfold famDBit; simp only [show ¬(j < 30 * t + 22) by omega, show ¬(j < 30 * t + 24) by omega, show ¬(j < 48 * t + 24) by omega, show ¬(j < 48 * t + 26) by omega, show ¬(j < 48 * t + 35) by omega, show ¬(j < 48 * t + 37) by omega, show ¬(j < 66 * t + 37) by omega, show ¬(j < 66 * t + 39) by omega, show ¬(j < 66 * t + 49) by omega, show ¬(j < 66 * t + 51) by omega, show ¬(j < 84 * t + 51) by omega, h2, ↓reduceIte]
private theorem famDBit_z1 {t A B C j} (h : j = 96 * t + 57) : famDBit t A B C j = true := by
  subst h; unfold famDBit
  simp only [show ¬(96 * t + 57 < 30 * t + 22) by omega, show ¬(96 * t + 57 < 30 * t + 24) by omega,
    show ¬(96 * t + 57 < 48 * t + 24) by omega, show ¬(96 * t + 57 < 48 * t + 26) by omega,
    show ¬(96 * t + 57 < 48 * t + 35) by omega, show ¬(96 * t + 57 < 48 * t + 37) by omega,
    show ¬(96 * t + 57 < 66 * t + 37) by omega, show ¬(96 * t + 57 < 66 * t + 39) by omega,
    show ¬(96 * t + 57 < 66 * t + 49) by omega, show ¬(96 * t + 57 < 66 * t + 51) by omega,
    show ¬(96 * t + 57 < 84 * t + 51) by omega, show ¬(96 * t + 57 < 96 * t + 57) by omega, ↓reduceIte]
private theorem famDBit_Z2 {t A B C j} (h1 : 96 * t + 58 ≤ j) (h2 : j < 108 * t + 64) : famDBit t A B C j = false := by
  unfold famDBit; simp only [show ¬(j < 30 * t + 22) by omega, show ¬(j < 30 * t + 24) by omega, show ¬(j < 48 * t + 24) by omega, show ¬(j < 48 * t + 26) by omega, show ¬(j < 48 * t + 35) by omega, show ¬(j < 48 * t + 37) by omega, show ¬(j < 66 * t + 37) by omega, show ¬(j < 66 * t + 39) by omega, show ¬(j < 66 * t + 49) by omega, show ¬(j < 66 * t + 51) by omega, show ¬(j < 84 * t + 51) by omega, show ¬(j < 96 * t + 57) by omega, show ¬(j = 96 * t + 57) by omega, h2, ↓reduceIte]
private theorem famDBit_z2 {t A B C j} (h1 : 108 * t + 64 ≤ j) (h2 : j < 108 * t + 66) : famDBit t A B C j = true := by
  unfold famDBit; simp only [show ¬(j < 30 * t + 22) by omega, show ¬(j < 30 * t + 24) by omega, show ¬(j < 48 * t + 24) by omega, show ¬(j < 48 * t + 26) by omega, show ¬(j < 48 * t + 35) by omega, show ¬(j < 48 * t + 37) by omega, show ¬(j < 66 * t + 37) by omega, show ¬(j < 66 * t + 39) by omega, show ¬(j < 66 * t + 49) by omega, show ¬(j < 66 * t + 51) by omega, show ¬(j < 84 * t + 51) by omega, show ¬(j < 96 * t + 57) by omega, show ¬(j = 96 * t + 57) by omega, show ¬(j < 108 * t + 64) by omega, h2, ↓reduceIte]
private theorem famDBit_Z3 {t A B C j} (h1 : 108 * t + 66 ≤ j) : famDBit t A B C j = false := by
  unfold famDBit; simp only [show ¬(j < 30 * t + 22) by omega, show ¬(j < 30 * t + 24) by omega, show ¬(j < 48 * t + 24) by omega, show ¬(j < 48 * t + 26) by omega, show ¬(j < 48 * t + 35) by omega, show ¬(j < 48 * t + 37) by omega, show ¬(j < 66 * t + 37) by omega, show ¬(j < 66 * t + 39) by omega, show ¬(j < 66 * t + 49) by omega, show ¬(j < 66 * t + 51) by omega, show ¬(j < 84 * t + 51) by omega, show ¬(j < 96 * t + 57) by omega, show ¬(j = 96 * t + 57) by omega, show ¬(j < 108 * t + 64) by omega, show ¬(j < 108 * t + 66) by omega, ↓reduceIte]
private theorem famDBit_Z_true_eq {t A B C j} (hZ : 84 * t + 51 ≤ j) (htr : famDBit t A B C j = true) :
    j = 96 * t + 57 ∨ j = 108 * t + 64 ∨ j = 108 * t + 65 := by
  by_cases c1 : j < 96 * t + 57; · rw [famDBit_Z1 hZ c1] at htr; exact Bool.noConfusion htr
  by_cases c2 : j = 96 * t + 57; · exact Or.inl c2
  by_cases c3 : j < 108 * t + 64; · rw [famDBit_Z2 (by omega) c3] at htr; exact Bool.noConfusion htr
  by_cases c4 : j < 108 * t + 66; · omega
  rw [famDBit_Z3 (by omega)] at htr; exact Bool.noConfusion htr

private theorem listNodup_append_s25 {α : Type} {l1 l2 : List α}
    (h1 : UnconditionalCycleObstructions.ListNodup l1) (h2 : UnconditionalCycleObstructions.ListNodup l2)
    (hdisj : ∀ x, x ∈ l1 → x ∉ l2) : UnconditionalCycleObstructions.ListNodup (l1 ++ l2) := by
  induction l1 with
  | nil => exact h2
  | cons a tl ih =>
    refine ⟨fun hm => (List.mem_append.mp hm).elim h1.1 (hdisj a (List.mem_cons_self a tl)),
            ih h1.2 (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩

private theorem listNodup_map_inj_s25 {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y)
    {l : List α} (h : UnconditionalCycleObstructions.ListNodup l) : UnconditionalCycleObstructions.ListNodup (l.map f) := by
  induction l with
  | nil => trivial
  | cons a tl ih =>
    refine ⟨fun hm => by rcases List.mem_map.mp hm with ⟨b, hb, hf⟩; rw [hinj b a hf] at hb; exact h.1 hb, ih h.2⟩

private theorem list_flatten_len_const_s25 {α : Type} (m : Nat) :
    ∀ ls : List (List α), (∀ l ∈ ls, l.length = m) → ls.flatten.length = ls.length * m
  | [], _ => by simp
  | l :: ls, h => by
    simp only [List.flatten_cons, List.length_append, List.length_cons, h l (List.mem_cons_self _ _),
      list_flatten_len_const_s25 m ls (fun x hx => h x (List.mem_cons_of_mem _ hx)), Nat.succ_mul]; omega

private theorem listNodup_flatten_s25 {α : Type} :
    ∀ ls : List (List α), (∀ l ∈ ls, UnconditionalCycleObstructions.ListNodup l) →
      (∀ (i j : Nat) (hi : i < ls.length) (hj : j < ls.length), i ≠ j → ∀ x, x ∈ ls[i]'hi → x ∉ ls[j]'hj) →
      UnconditionalCycleObstructions.ListNodup ls.flatten
  | [], _, _ => trivial
  | l :: rest, hnd, hdisj => by
    simp only [List.flatten_cons]
    apply listNodup_append_s25 (hnd l (List.mem_cons_self _ _))
    · apply listNodup_flatten_s25 rest (fun x hx => hnd x (List.mem_cons_of_mem _ hx))
      intro i j hi hj hij x hx1 hx2
      exact hdisj (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega) x hx1 hx2
    · intro x hxl hxr
      rcases List.mem_flatten.mp hxr with ⟨l', hl'mem, hxl'⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hl'mem
      exact hdisj 0 (j + 1) (by simp) (by simp; omega) (by omega) x hxl hxl'

private theorem listNodup_getElem_inj_s25 {α : Type} :
    ∀ (l : List α), UnconditionalCycleObstructions.ListNodup l →
      ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length), l[i]'hi = l[j]'hj → i = j
  | [], _, _, _, hi, _, _ => by simp at hi
  | _ :: _, _, 0, 0, _, _, _ => rfl
  | _ :: xs, hnd, 0, j + 1, _, hj, heq => by
    exfalso; have hm : xs[j]'(by simp at hj; omega) ∈ xs := List.getElem_mem _
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq; rw [← heq] at hm; exact hnd.1 hm
  | _ :: xs, hnd, i + 1, 0, hi, _, heq => by
    exfalso; have hm : xs[i]'(by simp at hi; omega) ∈ xs := List.getElem_mem _
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq; rw [heq] at hm; exact hnd.1 hm
  | _ :: xs, hnd, i + 1, j + 1, hi, hj, heq => by
    simp only [List.getElem_cons_succ] at heq
    exact congrArg Nat.succ (listNodup_getElem_inj_s25 xs hnd.2 i j (by simp at hi; omega) (by simp at hj; omega) heq)

private theorem getD_append_s25 (u v : List Bool) (i : Nat) :
    (u ++ v).getD i false = if i < u.length then u.getD i false else v.getD (i - u.length) false := by
  induction u generalizing i with
  | nil => simp [List.getD]
  | cons _ us ih =>
    cases i with
    | zero => simp [List.getD]
    | succ i =>
      simp only [List.cons_append, List.getD_cons_succ, List.length_cons, ih i]
      by_cases h : i < us.length <;> simp [h, show i + 1 < us.length + 1 ↔ i < us.length by omega,
        show i + 1 - (us.length + 1) = i - us.length by omega]

private theorem getD_replicate_s25 (n : Nat) (b : Bool) (i : Nat) (hi : i < n) :
    (List.replicate n b).getD i false = b := by
  induction n generalizing i with
  | zero => omega
  | succ n ih => cases i with | zero => rfl | succ i => exact ih i (by omega)

private theorem getD_eq_getElem_s25 {α : Type} (l : List α) (i : Nat) (d : α) (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  induction l generalizing i with
  | nil => simp at hi
  | cons _ tl ih => cases i with | zero => rfl | succ i => exact ih i (by simp at hi; omega)

private theorem getD_eq_default_s25 {α : Type} (l : List α) (i : Nat) (d : α) (hi : l.length ≤ i) :
    l.getD i d = d := by
  induction l generalizing i with
  | nil => rfl
  | cons _ tl ih => cases i with | zero => simp at hi | succ i => exact ih i (by simp at hi; omega)

private theorem block6W5_ne_append_s25 {c1 c2 : Nat} (hc1 : c1 < 4) (hc2 : c2 < 4) (hne : c1 ≠ c2)
    (u v : List Bool) : block6W5 c1 ++ u ≠ block6W5 c2 ++ v := by
  intro h; have h1 := congrArg (List.take 6) h
  have hc1' : c1 = 0 ∨ c1 = 1 ∨ c1 = 2 ∨ c1 = 3 := by omega
  have hc2' : c2 = 0 ∨ c2 = 1 ∨ c2 = 2 ∨ c2 = 3 := by omega
  rcases hc1' with rfl | rfl | rfl | rfl <;> rcases hc2' with rfl | rfl | rfl | rfl <;>
  first | exact hne rfl | (simp [block6W5] at h1)

private theorem block6W5_props_s25 (c : Nat) :
    (block6W5 c).length = 6 ∧ ones (block6W5 c) = 5 ∧
    (block6W5 c).getD 0 false = true ∧ (block6W5 c).getD 5 false = true ∧
    (∀ j < 5, (block6W5 c).getD j false = true ∨ (block6W5 c).getD (j + 1) false = true) ∧
    (∃ j, 1 ≤ j ∧ j ≤ 4 ∧ (block6W5 c).getD j false = false) := by
  match c with
  | 0 => exact ⟨rfl, rfl, rfl, rfl, (fun j hj => by
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> decide), ⟨4, by decide⟩⟩
  | 1 => exact ⟨rfl, rfl, rfl, rfl, (fun j hj => by
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> decide), ⟨3, by decide⟩⟩
  | 2 => exact ⟨rfl, rfl, rfl, rfl, (fun j hj => by
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> decide), ⟨2, by decide⟩⟩
  | _ + 3 => exact ⟨rfl, rfl, rfl, rfl, (fun j hj => by
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [block6W5]), ⟨1, by simp [block6W5]⟩⟩

private theorem block6W5List_props_s25 (m : Nat) :
    (block6W5List m).length = 2 ^ (2 * m) ∧
    UnconditionalCycleObstructions.ListNodup (block6W5List m) ∧
    ∀ X ∈ block6W5List m,
      X.length = 6 * m ∧ ones X = 5 * m ∧
      (∀ i < 6 * m, X.getD i false = false → 1 ≤ i % 6 ∧ i % 6 ≤ 4) ∧
      (∀ i, i + 1 < 6 * m → X.getD i false = true ∨ X.getD (i + 1) false = true) ∧
      (∀ q < m, ∃ j, 1 ≤ j ∧ j ≤ 4 ∧ X.getD (6 * q + j) false = false) := by
  induction m with
  | zero =>
    refine ⟨rfl, ⟨(fun h => nomatch h), trivial⟩, fun X hX => ?_⟩
    cases hX with
    | head => exact ⟨rfl, rfl, fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩
    | tail _ h => exact nomatch h
  | succ m ih =>
    rcases ih with ⟨hlen, hnd, hmem⟩
    refine ⟨by simp only [block6W5List, List.length_append, List.length_map, hlen,
              show 2 * (m + 1) = 2 * m + 2 by omega, Nat.pow_add]; omega, ?_, ?_⟩
    · have hnd_c : ∀ c, UnconditionalCycleObstructions.ListNodup ((block6W5List m).map (block6W5 c ++ ·)) :=
        fun c => listNodup_map_inj_s25 (fun _ _ h => (List.append_right_inj (block6W5 c)).mp h) hnd
      have hdisj_c : ∀ c1 c2, c1 < 4 → c2 < 4 → c1 ≠ c2 →
          ∀ x, x ∈ (block6W5List m).map (block6W5 c1 ++ ·) → x ∉ (block6W5List m).map (block6W5 c2 ++ ·) := by
        intro c1 c2 hc1 hc2 hne x hx1 hx2
        rcases List.mem_map.mp hx1 with ⟨u, _, rfl⟩; rcases List.mem_map.mp hx2 with ⟨v, _, hv⟩
        exact block6W5_ne_append_s25 hc1 hc2 hne u v hv.symm
      apply listNodup_append_s25
      · apply listNodup_append_s25
        · exact listNodup_append_s25 (hnd_c 0) (hnd_c 1) (hdisj_c 0 1 (by decide) (by decide) (by decide))
        · exact hnd_c 2
        · intro x hx1 hx2; rcases List.mem_append.mp hx1 with h0 | h1
          · exact hdisj_c 0 2 (by decide) (by decide) (by decide) x h0 hx2
          · exact hdisj_c 1 2 (by decide) (by decide) (by decide) x h1 hx2
      · exact hnd_c 3
      · intro x hx1 hx2; rcases List.mem_append.mp hx1 with h01 | h2
        · rcases List.mem_append.mp h01 with h0 | h1
          · exact hdisj_c 0 3 (by decide) (by decide) (by decide) x h0 hx2
          · exact hdisj_c 1 3 (by decide) (by decide) (by decide) x h1 hx2
        · exact hdisj_c 2 3 (by decide) (by decide) (by decide) x h2 hx2
    · intro X hX
      have hblk : ∃ c, ∃ u ∈ block6W5List m, X = block6W5 c ++ u := by
        simp only [block6W5List, List.mem_append, List.mem_map] at hX
        rcases hX with ((⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩
        · exact ⟨0, u, hu, rfl⟩
        · exact ⟨1, u, hu, rfl⟩
        · exact ⟨2, u, hu, rfl⟩
        · exact ⟨3, u, hu, rfl⟩
      rcases hblk with ⟨c, u, hu, rfl⟩
      rcases block6W5_props_s25 c with ⟨hclen, hcones, hc0, hc5, hcnoadj, hczer⟩
      rcases hmem u hu with ⟨hulen, huones, huint, hunoadj, huzer⟩
      refine ⟨by rw [List.length_append, hclen, hulen]; omega, by rw [ones_append, hcones, huones]; omega, ?_, ?_, ?_⟩
      · intro i hi hz; rw [getD_append_s25, hclen] at hz
        by_cases hi6 : i < 6
        · simp only [hi6, ↓reduceIte] at hz; rw [Nat.mod_eq_of_lt hi6]
          by_cases h0 : i = 0; · subst h0; rw [hc0] at hz; exact Bool.noConfusion hz
          · by_cases h5 : i = 5; · subst h5; rw [hc5] at hz; exact Bool.noConfusion hz
            · omega
        · simp only [hi6, ↓reduceIte] at hz
          have hmod : i % 6 = (i - 6) % 6 := by
            calc i % 6 = ((i - 6) + 1 * 6) % 6 := congrArg (· % 6) (by omega)
              _ = (i - 6) % 6 := Nat.add_mul_mod_self_right (i - 6) 1 6
          rw [hmod]; exact huint (i - 6) (by omega) hz
      · intro i hi; rw [getD_append_s25, getD_append_s25, hclen]
        by_cases hi5 : i < 5
        · simp only [show i < 6 by omega, show i + 1 < 6 by omega, ↓reduceIte]; exact hcnoadj i hi5
        · by_cases hi5eq : i = 5
          · subst hi5eq; left; simp only [show (5 : Nat) < 6 by decide, ↓reduceIte]; exact hc5
          · simp only [show ¬ (i < 6) by omega, show ¬ (i + 1 < 6) by omega, ↓reduceIte,
              show i + 1 - 6 = (i - 6) + 1 by omega]; exact hunoadj (i - 6) (by omega)
      · intro q hq; cases q with
        | zero =>
          rcases hczer with ⟨j, hj1, hj4, hjf⟩
          exact ⟨j, hj1, hj4, by rw [getD_append_s25, hclen]; simp only [Nat.mul_zero, Nat.zero_add, show j < 6 by omega, ↓reduceIte]; exact hjf⟩
        | succ q' =>
          rcases huzer q' (by omega) with ⟨j, hj1, hj4, hjf⟩
          exact ⟨j, hj1, hj4, by rw [getD_append_s25, hclen]; simp only [show ¬ (6 * (q' + 1) + j < 6) by omega, ↓reduceIte, show 6 * (q' + 1) + j - 6 = 6 * q' + j by omega]; exact hjf⟩

private theorem block6W5_no_9_ones_s25 {m : Nat} {X : List Bool} (hX : X ∈ block6W5List m)
    {i : Nat} (hi : i + 9 ≤ 6 * m) : ∃ k < 9, X.getD (i + k) false = false := by
  have hzer := (block6W5List_props_s25 m).2.2 X hX |>.2.2.2.2
  have hdiv := Nat.div_add_mod i 6; have hrlt := Nat.mod_lt i (by decide : 0 < 6)
  by_cases hr1 : i % 6 ≤ 1
  · rcases hzer (i / 6) (by omega) with ⟨j, hj1, hj4, hjf⟩
    exact ⟨6 * (i / 6) + j - i, by omega, by rw [show i + (6 * (i / 6) + j - i) = 6 * (i / 6) + j by omega]; exact hjf⟩
  · rcases hzer (i / 6 + 1) (by omega) with ⟨j, hj1, hj4, hjf⟩
    exact ⟨6 * (i / 6 + 1) + j - i, by omega, by rw [show i + (6 * (i / 6 + 1) + j - i) = 6 * (i / 6 + 1) + j by omega]; exact hjf⟩

private theorem familyD_getD_eq_famDBit_s25 {t : Nat} {A B C : List Bool}
    (hA : A.length = 18 * t) (hB : B.length = 18 * t) (hC : C.length = 18 * t) (j : Nat) :
    (buildFamilyDWord t A B C).getD j false = famDBit t A B C j := by
  have h2f : ∀ k < 2, ([false, false]).getD k false = false := fun k hk =>
    match k, hk with | 0, _ => rfl | 1, _ => rfl | _ + 2, h => by omega
  have h2t : ∀ k < 2, ([true, true]).getD k false = true := fun k hk =>
    match k, hk with | 0, _ => rfl | 1, _ => rfl | _ + 2, h => by omega
  unfold buildFamilyDWord famDBit; simp only [List.append_assoc]
  rw [getD_append_s25]; simp only [List.length_replicate]
  by_cases c1 : j < 30 * t + 22; · simp only [c1, ↓reduceIte]; exact getD_replicate_s25 _ _ _ c1
  simp only [c1, ↓reduceIte]; rw [getD_append_s25]; simp only [List.length_cons, List.length_nil]
  by_cases c2 : j < 30 * t + 24; · simp only [c2, show j - (30 * t + 22) < 2 by omega, ↓reduceIte]; exact h2f _ (by omega)
  simp only [c2, show ¬ (j - (30 * t + 22) < 2) by omega, ↓reduceIte]; rw [getD_append_s25, hA]
  by_cases c3 : j < 48 * t + 24
  · simp only [c3, show j - (30 * t + 22) - 2 < 18 * t by omega, ↓reduceIte]
    rw [show j - (30 * t + 22) - 2 = j - (30 * t + 24) by omega]
  simp only [c3, show ¬ (j - (30 * t + 22) - 2 < 18 * t) by omega, ↓reduceIte]; rw [getD_append_s25]; simp only [List.length_cons, List.length_nil]
  by_cases c4 : j < 48 * t + 26; · simp only [c4, show j - (30 * t + 22) - 2 - 18 * t < 2 by omega, ↓reduceIte]; exact h2f _ (by omega)
  simp only [c4, show ¬ (j - (30 * t + 22) - 2 - 18 * t < 2) by omega, ↓reduceIte]; rw [getD_append_s25]; simp only [List.length_replicate]
  by_cases c5 : j < 48 * t + 35; · simp only [c5, show j - (30 * t + 22) - 2 - 18 * t - 2 < 9 by omega, ↓reduceIte]; exact getD_replicate_s25 _ _ _ (by omega)
  simp only [c5, show ¬ (j - (30 * t + 22) - 2 - 18 * t - 2 < 9) by omega, ↓reduceIte]; rw [getD_append_s25]; simp only [List.length_cons, List.length_nil]
  by_cases c6 : j < 48 * t + 37; · simp only [c6, show j - (30 * t + 22) - 2 - 18 * t - 2 - 9 < 2 by omega, ↓reduceIte]; exact h2f _ (by omega)
  simp only [c6, show ¬ (j - (30 * t + 22) - 2 - 18 * t - 2 - 9 < 2) by omega, ↓reduceIte]; rw [getD_append_s25, hB]
  by_cases c7 : j < 66 * t + 37
  · simp only [c7, show j - (30 * t + 22) - 2 - 18 * t - 2 - 9 - 2 < 18 * t by omega, ↓reduceIte]
    rw [show j - (30 * t + 22) - 2 - 18 * t - 2 - 9 - 2 = j - (48 * t + 37) by omega]
  simp only [c7, show ¬ (j - (30 * t + 22) - 2 - 18 * t - 2 - 9 - 2 < 18 * t) by omega, ↓reduceIte]; rw [getD_append_s25]; simp only [List.length_cons, List.length_nil]
  by_cases c8 : j < 66 * t + 39; · simp only [c8, show j - (30 * t + 22) - 2 - 18 * t - 2 - 9 - 2 - 18 * t < 2 by omega, ↓reduceIte]; exact h2f _ (by omega)
  simp only [c8, show ¬ (j - (30 * t + 22) - 2 - 18 * t - 2 - 9 - 2 - 18 * t < 2) by omega, ↓reduceIte]; rw [getD_append_s25]; simp only [List.length_replicate]
  by_cases c9 : j < 66 * t + 49; · simp only [c9, show j - (30 * t + 22) - 2 - 18 * t - 2 - 9 - 2 - 18 * t - 2 < 10 by omega, ↓reduceIte]; exact getD_replicate_s25 _ _ _ (by omega)
  simp only [c9, show ¬ (j - (30 * t + 22) - 2 - 18 * t - 2 - 9 - 2 - 18 * t - 2 < 10) by omega, ↓reduceIte]; rw [getD_append_s25]; simp only [List.length_cons, List.length_nil]
  by_cases c10 : j < 66 * t + 51; · simp only [c10, show j - (30 * t + 22) - 2 - 18 * t - 2 - 9 - 2 - 18 * t - 2 - 10 < 2 by omega, ↓reduceIte]; exact h2f _ (by omega)
  simp only [c10, show ¬ (j - (30 * t + 22) - 2 - 18 * t - 2 - 9 - 2 - 18 * t - 2 - 10 < 2) by omega, ↓reduceIte]; rw [getD_append_s25, hC]
  by_cases c11 : j < 84 * t + 51
  · simp only [c11, show j - (30 * t + 22) - 2 - 18 * t - 2 - 9 - 2 - 18 * t - 2 - 10 - 2 < 18 * t by omega, ↓reduceIte]
    rw [show j - (30 * t + 22) - 2 - 18 * t - 2 - 9 - 2 - 18 * t - 2 - 10 - 2 = j - (66 * t + 51) by omega]
  simp only [c11, show ¬ (j - (30 * t + 22) - 2 - 18 * t - 2 - 9 - 2 - 18 * t - 2 - 10 - 2 < 18 * t) by omega, ↓reduceIte]
  rw [getD_append_s25]; simp only [List.length_replicate]
  by_cases c12 : j < 96 * t + 57; · simp only [c12, show j - (30 * t + 22) - 2 - 18 * t - 2 - 9 - 2 - 18 * t - 2 - 10 - 2 - 18 * t < 12 * t + 6 by omega, ↓reduceIte]; exact getD_replicate_s25 _ _ _ (by omega)
  simp only [c12, show ¬ (j - (30 * t + 22) - 2 - 18 * t - 2 - 9 - 2 - 18 * t - 2 - 10 - 2 - 18 * t < 12 * t + 6) by omega, ↓reduceIte]
  rw [getD_append_s25]; simp only [List.length_cons, List.length_nil]
  by_cases c13 : j = 96 * t + 57
  · simp only [c13, show 96 * t + 57 - (30 * t + 22) - 2 - 18 * t - 2 - 9 - 2 - 18 * t - 2 - 10 - 2 - 18 * t - (12 * t + 6) = 0 by omega, ↓reduceIte]; rfl
  simp only [c13, show ¬ (j - (30 * t + 22) - 2 - 18 * t - 2 - 9 - 2 - 18 * t - 2 - 10 - 2 - 18 * t - (12 * t + 6) < 1) by omega, ↓reduceIte]
  rw [getD_append_s25]; simp only [List.length_replicate]
  by_cases c14 : j < 108 * t + 64
  · simp only [c14, show j - (30 * t + 22) - 2 - 18 * t - 2 - 9 - 2 - 18 * t - 2 - 10 - 2 - 18 * t - (12 * t + 6) - 1 < 12 * t + 6 by omega, ↓reduceIte]; exact getD_replicate_s25 _ _ _ (by omega)
  simp only [c14, show ¬ (j - (30 * t + 22) - 2 - 18 * t - 2 - 9 - 2 - 18 * t - 2 - 10 - 2 - 18 * t - (12 * t + 6) - 1 < 12 * t + 6) by omega, ↓reduceIte]
  rw [getD_append_s25]; simp only [List.length_cons, List.length_nil]
  by_cases c15 : j < 108 * t + 66
  · simp only [c15, show j - (30 * t + 22) - 2 - 18 * t - 2 - 9 - 2 - 18 * t - 2 - 10 - 2 - 18 * t - (12 * t + 6) - 1 - (12 * t + 6) < 2 by omega, ↓reduceIte]; exact h2t _ (by omega)
  simp only [c15, show ¬ (j - (30 * t + 22) - 2 - 18 * t - 2 - 9 - 2 - 18 * t - 2 - 10 - 2 - 18 * t - (12 * t + 6) - 1 - (12 * t + 6) < 2) by omega, ↓reduceIte]
  by_cases c16 : j < 121 * t + 71
  · exact getD_replicate_s25 _ _ _ (by omega)
  · exact getD_eq_default_s25 _ _ _ (by rw [List.length_replicate]; omega)

private theorem gcd_121t71_75t44_s25 (t : Nat) : Nat.gcd (121 * t + 71) (75 * t + 44) = 1 := by
  let d := Nat.gcd (121 * t + 71) (75 * t + 44)
  rcases Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_mul_left _ 75) with ⟨q1, hq1⟩
  rcases Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.dvd_mul_left _ 121) with ⟨q2, hq2⟩
  exact Nat.eq_one_of_dvd_one ⟨q1 - q2, by rw [Nat.mul_sub_left_distrib, ← hq1, ← hq2]; omega⟩

private theorem pow3_75t44_lt_pow2_121t71_s25 (t : Nat) : 3 ^ (75 * t + 44) < 2 ^ (121 * t + 71) := by
  have h75 : 3 ^ 75 < 2 ^ 121 := by
    rw [← fastPow_eq_s25 3 75 75 (Nat.le_refl _), ← fastPow_eq_s25 2 121 121 (Nat.le_refl _)]; decide
  have h44 : 3 ^ 44 < 2 ^ 71 := by
    rw [← fastPow_eq_s25 3 44 44 (Nat.le_refl _), ← fastPow_eq_s25 2 71 71 (Nat.le_refl _)]; decide
  rw [Nat.pow_add, Nat.pow_add, Nat.pow_mul, Nat.pow_mul]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (pow_le_pow_left_s25 (Nat.le_of_lt h75) t))
    (Nat.mul_lt_mul_of_pos_left h44 (Nat.pow_pos (by decide)))

private theorem familyD_run9_loc_s25 {t : Nat} (ht : 1 ≤ t) {A B C : List Bool}
    (hA : A ∈ block6W5List (3 * t)) (hB : B ∈ block6W5List (3 * t)) (hC : C ∈ block6W5List (3 * t))
    {x : Nat} (hx : x < 121 * t + 71)
    (hrun : ∀ k < 9, famDBit t A B C ((x + k) % (121 * t + 71)) = true) :
    x + 8 < 30 * t + 22 ∨ x = 48 * t + 26 ∨ x = 66 * t + 39 ∨ x = 66 * t + 40 := by
  let N := 121 * t + 71
  have hit : ∀ j, x ≤ j → j < x + 9 → j < N → famDBit t A B C j = false → False := by
    intro j hj1 hj2 hjN hfj
    have htr := hrun (j - x) (by omega)
    rw [show (x + (j - x)) % N = j by rw [show x + (j - x) = j by omega]; exact Nat.mod_eq_of_lt hjN, hfj] at htr
    exact Bool.noConfusion htr
  by_cases h1 : x + 8 < 30 * t + 22; · exact Or.inl h1
  by_cases h2 : x ≤ 30 * t + 22; · exfalso; exact hit (30 * t + 22) (by omega) (by omega) (by omega) (famDBit_sep1 (by omega) (by omega))
  by_cases h2b : x = 30 * t + 23; · exfalso; exact hit (30 * t + 23) (by omega) (by omega) (by omega) (famDBit_sep1 (by omega) (by omega))
  by_cases h3 : x + 9 ≤ 48 * t + 24
  · exfalso; obtain ⟨k, hk, hfk⟩ := block6W5_no_9_ones_s25 hA (i := x - (30 * t + 24)) (by omega)
    exact hit (x + k) (by omega) (by omega) (by omega) (by rw [famDBit_A (by omega) (by omega), show x + k - (30 * t + 24) = x - (30 * t + 24) + k by omega]; exact hfk)
  by_cases h4 : x ≤ 48 * t + 24; · exfalso; exact hit (48 * t + 24) (by omega) (by omega) (by omega) (famDBit_sep2a (by omega) (by omega))
  by_cases h4b : x = 48 * t + 25; · exfalso; exact hit (48 * t + 25) (by omega) (by omega) (by omega) (famDBit_sep2a (by omega) (by omega))
  by_cases h5 : x = 48 * t + 26; · exact Or.inr (Or.inl h5)
  by_cases h6 : x ≤ 48 * t + 35; · exfalso; exact hit (48 * t + 35) (by omega) (by omega) (by omega) (famDBit_sep2b (by omega) (by omega))
  by_cases h6b : x = 48 * t + 36; · exfalso; exact hit (48 * t + 36) (by omega) (by omega) (by omega) (famDBit_sep2b (by omega) (by omega))
  by_cases h7 : x + 9 ≤ 66 * t + 37
  · exfalso; obtain ⟨k, hk, hfk⟩ := block6W5_no_9_ones_s25 hB (i := x - (48 * t + 37)) (by omega)
    exact hit (x + k) (by omega) (by omega) (by omega) (by rw [famDBit_B (by omega) (by omega), show x + k - (48 * t + 37) = x - (48 * t + 37) + k by omega]; exact hfk)
  by_cases h8 : x ≤ 66 * t + 37; · exfalso; exact hit (66 * t + 37) (by omega) (by omega) (by omega) (famDBit_sep3a (by omega) (by omega))
  by_cases h8b : x = 66 * t + 38; · exfalso; exact hit (66 * t + 38) (by omega) (by omega) (by omega) (famDBit_sep3a (by omega) (by omega))
  by_cases h9a : x = 66 * t + 39; · exact Or.inr (Or.inr (Or.inl h9a))
  by_cases h9b : x = 66 * t + 40; · exact Or.inr (Or.inr (Or.inr h9b))
  by_cases h10 : x ≤ 66 * t + 49; · exfalso; exact hit (66 * t + 49) (by omega) (by omega) (by omega) (famDBit_sep3b (by omega) (by omega))
  by_cases h10b : x = 66 * t + 50; · exfalso; exact hit (66 * t + 50) (by omega) (by omega) (by omega) (famDBit_sep3b (by omega) (by omega))
  by_cases h11 : x + 9 ≤ 84 * t + 51
  · exfalso; obtain ⟨k, hk, hfk⟩ := block6W5_no_9_ones_s25 hC (i := x - (66 * t + 51)) (by omega)
    exact hit (x + k) (by omega) (by omega) (by omega) (by rw [famDBit_C (by omega) (by omega), show x + k - (66 * t + 51) = x - (66 * t + 51) + k by omega]; exact hfk)
  exfalso
  by_cases h12 : x ≤ 84 * t + 51; · exact hit (84 * t + 51) (by omega) (by omega) (by omega) (famDBit_Z1 (by omega) (by omega))
  by_cases h13 : x < 96 * t + 57; · exact hit x (by omega) (by omega) (by omega) (famDBit_Z1 (by omega) h13)
  by_cases h14 : x = 96 * t + 57; · exact hit (96 * t + 58) (by omega) (by omega) (by omega) (famDBit_Z2 (by omega) (by omega))
  by_cases h15 : x < 108 * t + 64; · exact hit x (by omega) (by omega) (by omega) (famDBit_Z2 (by omega) h15)
  by_cases h16 : x < 108 * t + 66; · exact hit (108 * t + 66) (by omega) (by omega) (by omega) (famDBit_Z3 (by omega))
  exact hit x (by omega) (by omega) (by omega) (famDBit_Z3 (by omega))

private theorem familyD_zero3_in_Z_s25 {t : Nat} (ht : 1 ≤ t) {A B C : List Bool}
    (hA : A ∈ block6W5List (3 * t)) (hB : B ∈ block6W5List (3 * t)) (hC : C ∈ block6W5List (3 * t))
    {x : Nat} (hx : x < 121 * t + 71)
    (hz0 : famDBit t A B C (x % (121 * t + 71)) = false)
    (hz1 : famDBit t A B C ((x + 1) % (121 * t + 71)) = false)
    (hz2 : famDBit t A B C ((x + 2) % (121 * t + 71)) = false) : 84 * t + 51 ≤ x := by
  by_cases hZ : 84 * t + 51 ≤ x
  · exact hZ
  · exfalso
    rw [Nat.mod_eq_of_lt hx] at hz0; rw [Nat.mod_eq_of_lt (by omega)] at hz1; rw [Nat.mod_eq_of_lt (by omega)] at hz2
    have hAp := (block6W5List_props_s25 (3 * t)).2.2 A hA
    have hBp := (block6W5List_props_s25 (3 * t)).2.2 B hB
    have hCp := (block6W5List_props_s25 (3 * t)).2.2 C hC
    have h0_true : ∀ X ∈ block6W5List (3 * t), X.getD 0 false = true := fun X hX => by
      have h := (block6W5List_props_s25 (3 * t)).2.2 X hX |>.2.2.1 0 (by omega)
      cases hv : X.getD 0 false
      · exfalso; have := h hv; omega
      · rfl
    have hchk : ∀ j, j < 84 * t + 51 → famDBit t A B C j = false →
        j = 30 * t + 22 ∨ j = 30 * t + 23 ∨ (30 * t + 24 < j ∧ j < 48 * t + 23) ∨
        j = 48 * t + 24 ∨ j = 48 * t + 25 ∨ j = 48 * t + 35 ∨ j = 48 * t + 36 ∨
        (48 * t + 37 < j ∧ j < 66 * t + 36) ∨
        j = 66 * t + 37 ∨ j = 66 * t + 38 ∨ j = 66 * t + 49 ∨ j = 66 * t + 50 ∨
        (66 * t + 51 < j ∧ j < 84 * t + 50) := by
      intro j hj hfj
      by_cases c1 : j < 30 * t + 22; · rw [famDBit_M1 c1] at hfj; exact Bool.noConfusion hfj
      by_cases c2 : j < 30 * t + 24; · omega
      by_cases c3 : j < 48 * t + 24; · rw [famDBit_A (by omega) c3] at hfj; have := hAp.2.2.1 (j - (30 * t + 24)) (by omega) hfj; omega
      by_cases c4 : j < 48 * t + 26; · omega
      by_cases c5 : j < 48 * t + 35; · rw [famDBit_M2 (by omega) c5] at hfj; exact Bool.noConfusion hfj
      by_cases c6 : j < 48 * t + 37; · omega
      by_cases c7 : j < 66 * t + 37; · rw [famDBit_B (by omega) c7] at hfj; have := hBp.2.2.1 (j - (48 * t + 37)) (by omega) hfj; omega
      by_cases c8 : j < 66 * t + 39; · omega
      by_cases c9 : j < 66 * t + 49; · rw [famDBit_M3 (by omega) c9] at hfj; exact Bool.noConfusion hfj
      by_cases c10 : j < 66 * t + 51; · omega
      rw [famDBit_C (by omega) hj] at hfj; have := hCp.2.2.1 (j - (66 * t + 51)) (by omega) hfj; omega
    have h0 := hchk x (by omega) hz0
    have h1 := hchk (x + 1) (by omega) hz1
    have hno_adj_blk : ∀ (X : List Bool) (off : Nat), X ∈ block6W5List (3 * t) →
        off < x → x + 1 < off + 18 * t → X.getD (x - off) false = false → X.getD (x + 1 - off) false = false → False := by
      intro X off hX h1' h2' fx0 fx1
      have hna := (block6W5List_props_s25 (3 * t)).2.2 X hX |>.2.2.2.1 (x - off) (by omega)
      rw [show x + 1 - off = x - off + 1 by omega] at fx1
      rcases hna with h | h
      · rw [h] at fx0; exact Bool.noConfusion fx0
      · rw [h] at fx1; exact Bool.noConfusion fx1
    rcases h0 with rfl | rfl | ⟨_, _⟩ | rfl | rfl | rfl | rfl | ⟨_, _⟩ | rfl | rfl | rfl | rfl | ⟨_, _⟩
    · rw [show 30 * t + 22 + 2 = 30 * t + 24 by omega, famDBit_A (by omega) (by omega), show 30 * t + 24 - (30 * t + 24) = 0 by omega, h0_true A hA] at hz2; exact Bool.noConfusion hz2
    · omega
    · rw [famDBit_A (by omega) (by omega)] at hz0 hz1; exact hno_adj_blk A (30 * t + 24) hA (by omega) (by omega) hz0 hz1
    · rw [show 48 * t + 24 + 2 = 48 * t + 26 by omega, famDBit_M2 (by omega) (by omega)] at hz2; exact Bool.noConfusion hz2
    · omega
    · rw [show 48 * t + 35 + 2 = 48 * t + 37 by omega, famDBit_B (by omega) (by omega), show 48 * t + 37 - (48 * t + 37) = 0 by omega, h0_true B hB] at hz2; exact Bool.noConfusion hz2
    · omega
    · rw [famDBit_B (by omega) (by omega)] at hz0 hz1; exact hno_adj_blk B (48 * t + 37) hB (by omega) (by omega) hz0 hz1
    · rw [show 66 * t + 37 + 2 = 66 * t + 39 by omega, famDBit_M3 (by omega) (by omega)] at hz2; exact Bool.noConfusion hz2
    · omega
    · rw [show 66 * t + 49 + 2 = 66 * t + 51 by omega, famDBit_C (by omega) (by omega), show 66 * t + 51 - (66 * t + 51) = 0 by omega, h0_true C hC] at hz2; exact Bool.noConfusion hz2
    · omega
    · rw [famDBit_C (by omega) (by omega)] at hz0 hz1; exact hno_adj_blk C (66 * t + 51) hC (by omega) (by omega) hz0 hz1

private theorem familyD_cycComplexity_full_s25 {t : Nat} (ht : 1 ≤ t) {A B C : List Bool}
    (hA : A ∈ block6W5List (3 * t)) (hB : B ∈ block6W5List (3 * t)) (hC : C ∈ block6W5List (3 * t)) :
    cycComplexity (buildFamilyDWord t A B C) (31 * t + 40) = 121 * t + 71 := by
  let W := buildFamilyDWord t A B C; let N := 121 * t + 71; let L := 31 * t + 40
  have hAl : A.length = 18 * t := by have := ((block6W5List_props_s25 (3 * t)).2.2 A hA).1; omega
  have hBl : B.length = 18 * t := by have := ((block6W5List_props_s25 (3 * t)).2.2 B hB).1; omega
  have hCl : C.length = 18 * t := by have := ((block6W5List_props_s25 (3 * t)).2.2 C hC).1; omega
  have hWlen : W.length = N := by
    simp only [W, buildFamilyDWord, List.length_append, List.length_replicate, List.length_cons, List.length_nil, hAl, hBl, hCl, N]; omega
  have hbit : ∀ j, W.getD j false = famDBit t A B C j := familyD_getD_eq_famDBit_s25 hAl hBl hCl
  have hle : cycComplexity W L ≤ N := by rw [← hWlen]; exact cycComplexity_le_length W L
  by_cases hlt : cycComplexity W L < N
  · exfalso
    obtain ⟨s1, s2, hs12, hs2, heq⟩ := cycComplexity_lt_imp_dup W L (by rw [hWlen]; exact hlt)
    rw [hWlen] at hs2
    have hs1 : s1 < N := by omega
    have hne : s1 ≠ s2 := by omega
    have hwin_eq : ∀ u < L, famDBit t A B C ((s1 + u) % N) = famDBit t A B C ((s2 + u) % N) := by
      intro u hu; rw [← hbit, ← hbit]
      have h1 : (cyclicWindow W L s1).getD u false = (cyclicWindow W L s2).getD u false :=
        congrArg (fun l => l.getD u false) heq
      have hg : ∀ s, (cyclicWindow W L s).getD u false = W.getD ((s + u) % N) false := fun s => by
        have hlc : (cyclicWindow W L s).length = L := by
          simp [cyclicWindow, List.length_take, rotL_length, hWlen, Nat.min_eq_left (by omega : L ≤ N)]
        rw [getD_eq_getElem_s25 _ _ _ (by rw [hlc]; exact hu),
            getD_eq_getElem_s25 _ _ _ (by rw [hWlen]; exact Nat.mod_lt _ (by omega))]
        simp only [cyclicWindow, List.getElem_take]
        rw [rotL_getElem s W u (by rw [rotL_length, hWlen]; omega)]
        simp only [hWlen]
      rwa [hg s1, hg s2] at h1
    have hmod_cancel : ∀ u p, (s1 + u) % N = p → (s2 + u) % N = p → s1 = s2 := by
      intro u p h1 h2
      have huN : (s1 + u % N) % N = (s2 + u % N) % N := by
        rw [Nat.add_mod s1 (u % N), Nat.mod_mod, ← Nat.add_mod, Nat.add_mod s2 (u % N), Nat.mod_mod, ← Nat.add_mod, h1, h2]
      have hult : u % N < N := Nat.mod_lt u (by omega)
      have hred : ∀ s < N, (s + u % N) % N = if s + u % N < N then s + u % N else s + u % N - N := fun s hs => by
        by_cases h : s + u % N < N
        · simp only [h, ↓reduceIte]; exact Nat.mod_eq_of_lt h
        · simp only [h, ↓reduceIte]
          calc (s + u % N) % N = ((s + u % N - N) + 1 * N) % N := congrArg (· % N) (by omega)
            _ = (s + u % N - N) % N := Nat.add_mul_mod_self_right _ _ _
            _ = s + u % N - N := Nat.mod_eq_of_lt (by omega)
      rw [hred s1 hs1, hred s2 hs2] at huN
      by_cases c1 : s1 + u % N < N <;> by_cases c2 : s2 + u % N < N <;> simp only [c1, c2, ↓reduceIte] at huN <;> omega
    have hadd_mod : ∀ a b c, ((a + b) % N + c) % N = (a + (b + c)) % N := fun a b c => by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hmod_wrap : ∀ a b, a = b + N → b < N → a % N = b := fun a b hab hb => by
      calc a % N = (b + 1 * N) % N := congrArg (· % N) (by omega)
        _ = b % N := Nat.add_mul_mod_self_right b 1 N
        _ = b := Nat.mod_eq_of_lt hb
    by_cases r1 : s1 ≤ 30 * t + 11
    · let u := 30 * t + 11 - s1; let x := (s2 + u) % N
      have hrun11 : ∀ k < 11, famDBit t A B C ((x + k) % N) = true := fun k hk => by
        rw [hadd_mod, ← hwin_eq (u + k) (by omega), show (s1 + (u + k)) % N = 30 * t + 11 + k by
          rw [show s1 + (u + k) = 30 * t + 11 + k by omega]; exact Nat.mod_eq_of_lt (by omega)]
        exact famDBit_M1 (by omega)
      have hf11 : famDBit t A B C ((x + 11) % N) = false := by
        rw [hadd_mod, ← hwin_eq (u + 11) (by omega), show (s1 + (u + 11)) % N = 30 * t + 22 by
          rw [show s1 + (u + 11) = 30 * t + 22 by omega]; exact Nat.mod_eq_of_lt (by omega)]
        exact famDBit_sep1 (by omega) (by omega)
      have hx_eq : x = 30 * t + 11 := by
        have hloc := familyD_run9_loc_s25 ht hA hB hC (x := x) (Nat.mod_lt _ (by omega)) (fun k hk => hrun11 k (by omega))
        rcases hloc with hM1 | hM2 | hM3a | hM3b
        · change x + 8 < 30 * t + 22 at hM1
          by_cases hlt11 : x + 11 < 30 * t + 22
          · rw [Nat.mod_eq_of_lt (by omega), famDBit_M1 hlt11] at hf11; exact Bool.noConfusion hf11
          · by_cases hgt11 : 30 * t + 11 < x
            · have htr := hrun11 (30 * t + 22 - x) (by omega)
              rw [show (x + (30 * t + 22 - x)) % N = 30 * t + 22 by rw [show x + (30 * t + 22 - x) = 30 * t + 22 by omega]; exact Nat.mod_eq_of_lt (by omega),
                  famDBit_sep1 (by omega) (by omega)] at htr; exact Bool.noConfusion htr
            · omega
        · change x = 48 * t + 26 at hM2; have htr := hrun11 9 (by decide); rw [hM2, Nat.mod_eq_of_lt (by omega), famDBit_sep2b (by omega) (by omega)] at htr; exact Bool.noConfusion htr
        · change x = 66 * t + 39 at hM3a; have htr := hrun11 10 (by decide); rw [hM3a, Nat.mod_eq_of_lt (by omega), famDBit_sep3b (by omega) (by omega)] at htr; exact Bool.noConfusion htr
        · change x = 66 * t + 40 at hM3b; have htr := hrun11 9 (by decide); rw [hM3b, Nat.mod_eq_of_lt (by omega), famDBit_sep3b (by omega) (by omega)] at htr; exact Bool.noConfusion htr
      exact hne (hmod_cancel u (30 * t + 11) (by rw [show s1 + u = 30 * t + 11 by omega]; exact Nat.mod_eq_of_lt (by omega)) hx_eq)
    · by_cases r2 : s1 ≤ 48 * t + 25
      · let u := 48 * t + 25 - s1; let x := (s2 + u) % N
        have hx_lt : x < N := Nat.mod_lt _ (by omega)
        have hrun9 : ∀ k < 9, famDBit t A B C (((x + 1) % N + k) % N) = true := fun k hk => by
          rw [hadd_mod, hadd_mod, ← hwin_eq (u + (1 + k)) (by omega), show (s1 + (u + (1 + k))) % N = 48 * t + 26 + k by
            rw [show s1 + (u + (1 + k)) = 48 * t + 26 + k by omega]; exact Nat.mod_eq_of_lt (by omega)]
          exact famDBit_M2 (by omega) (by omega)
        have hf0 : famDBit t A B C x = false := by
          rw [show x = (s2 + u) % N from rfl, ← hwin_eq u (by omega), show (s1 + u) % N = 48 * t + 25 by
            rw [show s1 + u = 48 * t + 25 by omega]; exact Nat.mod_eq_of_lt (by omega)]
          exact famDBit_sep2a (by omega) (by omega)
        have hf10 : famDBit t A B C ((x + 10) % N) = false := by
          rw [hadd_mod, ← hwin_eq (u + 10) (by omega), show (s1 + (u + 10)) % N = 48 * t + 35 by
            rw [show s1 + (u + 10) = 48 * t + 35 by omega]; exact Nat.mod_eq_of_lt (by omega)]
          exact famDBit_sep2b (by omega) (by omega)
        have hx_eq : x = 48 * t + 25 := by
          rcases familyD_run9_loc_s25 ht hA hB hC (Nat.mod_lt _ (by omega)) hrun9 with hM1 | hM2 | hM3a | hM3b
          · by_cases hx0 : x + 1 = N
            · rw [hmod_wrap (x + 10) 9 (by omega) (by omega), famDBit_M1 (by omega)] at hf10; exact Bool.noConfusion hf10
            · change (x + 1) % N + 8 < 30 * t + 22 at hM1
              rw [Nat.mod_eq_of_lt (by omega)] at hM1; rw [famDBit_M1 (by omega)] at hf0; exact Bool.noConfusion hf0
          · change (x + 1) % N = 48 * t + 26 at hM2
            by_cases hx0 : x + 1 = N; · rw [hx0, Nat.mod_self] at hM2; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at hM2; omega
          · change (x + 1) % N = 66 * t + 39 at hM3a
            have h1 : (x + 10) % N = 66 * t + 48 := by
              calc (x + 10) % N = (x + (1 + 9)) % N := congrArg (· % N) (by omega)
                _ = ((x + 1) % N + 9) % N := (hadd_mod x 1 9).symm
                _ = (66 * t + 39 + 9) % N := by rw [hM3a]
                _ = 66 * t + 48 := Nat.mod_eq_of_lt (by omega)
            rw [h1, famDBit_M3 (by omega) (by omega)] at hf10; exact Bool.noConfusion hf10
          · change (x + 1) % N = 66 * t + 40 at hM3b
            by_cases hx0 : x + 1 = N; · rw [hx0, Nat.mod_self] at hM3b; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at hM3b; rw [famDBit_M3 (by omega) (by omega)] at hf0; exact Bool.noConfusion hf0
        exact hne (hmod_cancel u (48 * t + 25) (by rw [show s1 + u = 48 * t + 25 by omega]; exact Nat.mod_eq_of_lt (by omega)) hx_eq)
      · by_cases r3 : s1 ≤ 66 * t + 38
        · let u := 66 * t + 38 - s1; let x := (s2 + u) % N
          have hx_lt : x < N := Nat.mod_lt _ (by omega)
          have hrun10 : ∀ k < 10, famDBit t A B C (((x + 1) % N + k) % N) = true := fun k hk => by
            rw [hadd_mod, hadd_mod, ← hwin_eq (u + (1 + k)) (by omega), show (s1 + (u + (1 + k))) % N = 66 * t + 39 + k by
              rw [show s1 + (u + (1 + k)) = 66 * t + 39 + k by omega]; exact Nat.mod_eq_of_lt (by omega)]
            exact famDBit_M3 (by omega) (by omega)
          have hf0 : famDBit t A B C x = false := by
            rw [show x = (s2 + u) % N from rfl, ← hwin_eq u (by omega), show (s1 + u) % N = 66 * t + 38 by
              rw [show s1 + u = 66 * t + 38 by omega]; exact Nat.mod_eq_of_lt (by omega)]
            exact famDBit_sep3a (by omega) (by omega)
          have hf11 : famDBit t A B C ((x + 11) % N) = false := by
            rw [hadd_mod, ← hwin_eq (u + 11) (by omega), show (s1 + (u + 11)) % N = 66 * t + 49 by
              rw [show s1 + (u + 11) = 66 * t + 49 by omega]; exact Nat.mod_eq_of_lt (by omega)]
            exact famDBit_sep3b (by omega) (by omega)
          have hx_eq : x = 66 * t + 38 := by
            rcases familyD_run9_loc_s25 ht hA hB hC (Nat.mod_lt _ (by omega)) (fun k hk => hrun10 k (by omega)) with hM1 | hM2 | hM3a | hM3b
            · by_cases hx0 : x + 1 = N
              · rw [hmod_wrap (x + 11) 10 (by omega) (by omega), famDBit_M1 (by omega)] at hf11; exact Bool.noConfusion hf11
              · change (x + 1) % N + 8 < 30 * t + 22 at hM1
                rw [Nat.mod_eq_of_lt (by omega)] at hM1; rw [famDBit_M1 (by omega)] at hf0; exact Bool.noConfusion hf0
            · change (x + 1) % N = 48 * t + 26 at hM2
              have htr := hrun10 9 (by decide); rw [hM2, Nat.mod_eq_of_lt (by omega), famDBit_sep2b (by omega) (by omega)] at htr; exact Bool.noConfusion htr
            · change (x + 1) % N = 66 * t + 39 at hM3a
              by_cases hx0 : x + 1 = N; · rw [hx0, Nat.mod_self] at hM3a; omega
              · rw [Nat.mod_eq_of_lt (by omega)] at hM3a; omega
            · change (x + 1) % N = 66 * t + 40 at hM3b
              have htr := hrun10 9 (by decide); rw [hM3b, Nat.mod_eq_of_lt (by omega), famDBit_sep3b (by omega) (by omega)] at htr; exact Bool.noConfusion htr
          exact hne (hmod_cancel u (66 * t + 38) (by rw [show s1 + u = 66 * t + 38 by omega]; exact Nat.mod_eq_of_lt (by omega)) hx_eq)
        · by_cases r4 : s1 ≤ 96 * t + 54
          · let u := 96 * t + 54 - s1; let x := (s2 + u) % N
            have hx_lt : x < N := Nat.mod_lt _ (by omega)
            have hgu : ∀ k < 7, famDBit t A B C ((x + k) % N) = famDBit t A B C (96 * t + 54 + k) := fun k hk => by
              rw [hadd_mod, ← hwin_eq (u + k) (by omega), show (s1 + (u + k)) % N = 96 * t + 54 + k by
                rw [show s1 + (u + k) = 96 * t + 54 + k by omega]; exact Nat.mod_eq_of_lt (by omega)]
            have hz0 : famDBit t A B C (x % N) = false := by rw [show x % N = (x + 0) % N by simp, hgu 0 (by decide)]; exact famDBit_Z1 (by omega) (by omega)
            have hz1 : famDBit t A B C ((x + 1) % N) = false := by rw [hgu 1 (by decide)]; exact famDBit_Z1 (by omega) (by omega)
            have hz2 : famDBit t A B C ((x + 2) % N) = false := by rw [hgu 2 (by decide)]; exact famDBit_Z1 (by omega) (by omega)
            have ht3 : famDBit t A B C ((x + 3) % N) = true := by rw [hgu 3 (by decide)]; exact famDBit_z1 (by omega)
            have hz4 : famDBit t A B C ((x + 4) % N) = false := by rw [hgu 4 (by decide)]; exact famDBit_Z2 (by omega) (by omega)
            have hZ := familyD_zero3_in_Z_s25 ht hA hB hC hx_lt hz0 hz1 hz2
            have hx_eq : x = 96 * t + 54 := by
              by_cases hw : x + 3 < N
              · rw [Nat.mod_eq_of_lt hw] at ht3
                rcases famDBit_Z_true_eq (by omega) ht3 with h57 | h64 | h65
                · omega
                · rw [Nat.mod_eq_of_lt (by omega), famDBit_z2 (by omega) (by omega)] at hz4; exact Bool.noConfusion hz4
                · rw [Nat.mod_eq_of_lt (by omega), famDBit_z2 (by omega) (by omega)] at hz2; exact Bool.noConfusion hz2
              · rw [hmod_wrap (x + 4) (x + 4 - N) (by omega) (by omega), famDBit_M1 (by omega)] at hz4; exact Bool.noConfusion hz4
            exact hne (hmod_cancel u (96 * t + 54) (by rw [show s1 + u = 96 * t + 54 by omega]; exact Nat.mod_eq_of_lt (by omega)) hx_eq)
          · by_cases r5 : s1 ≤ 108 * t + 61
            · let u := 108 * t + 61 - s1; let x := (s2 + u) % N
              have hx_lt : x < N := Nat.mod_lt _ (by omega)
              have hgu : ∀ k < 8, famDBit t A B C ((x + k) % N) = famDBit t A B C (108 * t + 61 + k) := fun k hk => by
                rw [hadd_mod, ← hwin_eq (u + k) (by omega), show (s1 + (u + k)) % N = 108 * t + 61 + k by
                  rw [show s1 + (u + k) = 108 * t + 61 + k by omega]; exact Nat.mod_eq_of_lt (by omega)]
              have hz0 : famDBit t A B C (x % N) = false := by rw [show x % N = (x + 0) % N by simp, hgu 0 (by decide)]; exact famDBit_Z2 (by omega) (by omega)
              have hz1 : famDBit t A B C ((x + 1) % N) = false := by rw [hgu 1 (by decide)]; exact famDBit_Z2 (by omega) (by omega)
              have hz2 : famDBit t A B C ((x + 2) % N) = false := by rw [hgu 2 (by decide)]; exact famDBit_Z2 (by omega) (by omega)
              have ht3 : famDBit t A B C ((x + 3) % N) = true := by rw [hgu 3 (by decide)]; exact famDBit_z2 (by omega) (by omega)
              have ht4 : famDBit t A B C ((x + 4) % N) = true := by rw [hgu 4 (by decide)]; exact famDBit_z2 (by omega) (by omega)
              have hz5 : famDBit t A B C ((x + 5) % N) = false := by rw [hgu 5 (by decide)]; exact famDBit_Z3 (by omega)
              have hZ := familyD_zero3_in_Z_s25 ht hA hB hC hx_lt hz0 hz1 hz2
              have hx_eq : x = 108 * t + 61 := by
                by_cases hw : x + 4 < N
                · rw [Nat.mod_eq_of_lt (by omega)] at ht3; rw [Nat.mod_eq_of_lt hw] at ht4
                  rcases famDBit_Z_true_eq (by omega) ht3 with h57 | h64 | h65 <;>
                    rcases famDBit_Z_true_eq (by omega) ht4 with h57' | h64' | h65' <;> omega
                · rw [hmod_wrap (x + 5) (x + 5 - N) (by omega) (by omega), famDBit_M1 (by omega)] at hz5; exact Bool.noConfusion hz5
              exact hne (hmod_cancel u (108 * t + 61) (by rw [show s1 + u = 108 * t + 61 by omega]; exact Nat.mod_eq_of_lt (by omega)) hx_eq)
            · let u := (N - 1) - s1; let x := (s2 + u) % N
              have hx_lt : x < N := Nat.mod_lt _ (by omega)
              have hrun11 : ∀ k < 11, famDBit t A B C (((x + 1) % N + k) % N) = true := fun k hk => by
                rw [hadd_mod, hadd_mod, ← hwin_eq (u + (1 + k)) (by omega), hmod_wrap (s1 + (u + (1 + k))) k (by omega) (by omega)]
                exact famDBit_M1 (by omega)
              have hf0 : famDBit t A B C x = false := by
                rw [show x = (s2 + u) % N from rfl, ← hwin_eq u (by omega), show (s1 + u) % N = N - 1 by
                  rw [show s1 + u = N - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)]
                exact famDBit_Z3 (by omega)
              have hx_eq : x = N - 1 := by
                rcases familyD_run9_loc_s25 ht hA hB hC (Nat.mod_lt _ (by omega)) (fun k hk => hrun11 k (by omega)) with hM1 | hM2 | hM3a | hM3b
                · by_cases htop : x + 1 = N; · omega
                  · change (x + 1) % N + 8 < 30 * t + 22 at hM1
                    rw [Nat.mod_eq_of_lt (by omega)] at hM1; rw [famDBit_M1 (by omega)] at hf0; exact Bool.noConfusion hf0
                · change (x + 1) % N = 48 * t + 26 at hM2
                  have htr := hrun11 9 (by decide); rw [hM2, Nat.mod_eq_of_lt (by omega), famDBit_sep2b (by omega) (by omega)] at htr; exact Bool.noConfusion htr
                · change (x + 1) % N = 66 * t + 39 at hM3a
                  have htr := hrun11 10 (by decide); rw [hM3a, Nat.mod_eq_of_lt (by omega), famDBit_sep3b (by omega) (by omega)] at htr; exact Bool.noConfusion htr
                · change (x + 1) % N = 66 * t + 40 at hM3b
                  have htr := hrun11 9 (by decide); rw [hM3b, Nat.mod_eq_of_lt (by omega), famDBit_sep3b (by omega) (by omega)] at htr; exact Bool.noConfusion htr
              exact hne (hmod_cancel u (N - 1) (by rw [show s1 + u = N - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)) hx_eq)
  · dsimp only [W, N, L] at hle hlt; omega

private theorem familyD_deficit_ge_22t_s25 {t : Nat} (_ht : 1 ≤ t) {A B C : List Bool}
    (hA : A ∈ block6W5List (3 * t)) (hB : B ∈ block6W5List (3 * t)) (hC : C ∈ block6W5List (3 * t)) :
    22 * t ≤ deficitMinus (buildFamilyDWord t A B C) := by
  let W := buildFamilyDWord t A B C
  have hAp := (block6W5List_props_s25 (3 * t)).2.2 A hA
  have hBp := (block6W5List_props_s25 (3 * t)).2.2 B hB
  have hCp := (block6W5List_props_s25 (3 * t)).2.2 C hC
  have hAl : A.length = 18 * t := by omega
  have hBl : B.length = 18 * t := by omega
  have hCl : C.length = 18 * t := by omega
  have hWlen : W.length = 121 * t + 71 := by
    simp only [W, buildFamilyDWord, List.length_append, List.length_replicate, List.length_cons, List.length_nil, hAl, hBl, hCl]; omega
  have h00 : ones [false, false] = 0 := rfl
  have h1 : ones [true] = 1 := rfl
  have h11 : ones [true, true] = 2 := rfl
  have hWones : ones W = 75 * t + 44 := by
    simp only [W, buildFamilyDWord, ones_append, ones_replicate_true, ones_replicate_false, h00, h1, h11, hAp.2.1, hBp.2.1, hCp.2.1]; omega
  let P := List.replicate (30 * t + 22) true ++ [false, false] ++ A ++
      ([false, false] ++ List.replicate 9 true ++ [false, false]) ++ B ++
      ([false, false] ++ List.replicate 10 true ++ [false, false]) ++ C
  let Z := List.replicate (12 * t + 6) false ++ [true] ++
      List.replicate (12 * t + 6) false ++ [true, true] ++ List.replicate (13 * t + 5) false
  have hPlen : P.length = 84 * t + 51 := by
    simp only [P, List.length_append, List.length_replicate, List.length_cons, List.length_nil, hAl, hBl, hCl]; omega
  have hZlen : Z.length = 37 * t + 20 := by
    simp only [Z, List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
  have hZones : ones Z = 3 := by
    simp only [Z, ones_append, ones_replicate_false, h1, h11]
  have hrot : rotL (84 * t + 51) W = Z ++ P := by
    rw [← uco_rotL_eq, show W = P ++ Z from rfl, ← hPlen, UnconditionalCycleObstructions.rotL_append_left]
  have htake : (rotL (84 * t + 51) W).take (37 * t + 20) = Z := by
    rw [hrot, ← hZlen, List.take_append_of_le_length (Nat.le_refl _), List.take_of_length_le (Nat.le_refl _)]
  have hspec := deficitMinus_spec W (by omega) (84 * t + 51) (by omega) (37 * t + 20) (by omega)
  rw [hWlen, hWones, htake, hZones] at hspec
  by_cases hlt : deficitMinus W < 22 * t
  · exfalso
    have hle : (121 * t + 71) * (3 + deficitMinus W) ≤ (121 * t + 71) * (22 * t + 2) := Nat.mul_le_mul_left _ (by omega)
    have e1 : (121 * t + 71) * (22 * t + 2) = 2662 * (t * t) + 1804 * t + 142 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, show 121 * t * (22 * t) = 2662 * (t * t) by ac_rfl]; omega
    have e2 : (37 * t + 20) * (75 * t + 44) = 2775 * (t * t) + 3128 * t + 880 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, show 37 * t * (75 * t) = 2775 * (t * t) by ac_rfl]; omega
    rw [e1] at hle; rw [e2] at hspec; omega
  · dsimp only [W] at hlt; omega

private theorem cycle_unrotate_s25 {N x0 s : Nat} {W : List Bool}
    (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hpw : UnconditionalCycleObstructions.parityWord N x0 = UnconditionalCycleObstructions.rotL s W) :
    ∃ x1, iterT N x1 = x1 ∧ UnconditionalCycleObstructions.parityWord N x1 = W ∧ ∀ j < N, 2 ≤ iterT j x1 := by
  have hWlen : W.length = N := by
    have := congrArg List.length hpw
    rw [UnconditionalCycleObstructions.parityWord_length, UnconditionalCycleObstructions.rotL_length] at this
    exact this.symm
  let s' := (N - s % N) % N
  let x1 := iterT s' x0
  refine ⟨x1, UnconditionalCycleObstructions.iterT_cycle_shift hcyc s', ?_, ?_⟩
  · dsimp only [x1]
    rw [← UnconditionalCycleObstructions.parityWord_cycle_rotL hN hcyc s', hpw, UnconditionalCycleObstructions.rotL_add]
    have hsum : (s + s') % N = 0 := by
      dsimp only [s']; have hlt := Nat.mod_lt s (by omega : 0 < N)
      by_cases h0 : s % N = 0
      · rw [Nat.add_mod, h0, Nat.sub_zero, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.zero_mod]
      · rw [Nat.add_mod, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : N - s % N < N),
            show s % N + (N - s % N) = N by omega, Nat.mod_self]
    rw [← UnconditionalCycleObstructions.rotL_mod, hWlen, hsum, UnconditionalCycleObstructions.rotL_zero]
  · intro j _
    have hq' : ∀ m : Nat, iterT (N * m) x0 = x0 := by
      intro m; induction m with
      | zero => simp [iterT]
      | succ m ih => rw [Nat.mul_succ, UnconditionalCycleObstructions.iterT_add, ih, hcyc]
    have hshift : iterT j x1 = iterT ((s' + j) % N) x0 := by
      dsimp only [x1]; rw [← UnconditionalCycleObstructions.iterT_add]
      have hdiv := Nat.div_add_mod (s' + j) N
      conv => lhs; rw [← hdiv, UnconditionalCycleObstructions.iterT_add, hq' ((s' + j) / N)]
    rw [hshift]; exact hmin _ (Nat.mod_lt _ (by omega))

private theorem familyD_prefix_setup_s25 {t x0 s : Nat} {A B C : List Bool}
    (ht : 1 ≤ t) (hAl : A.length = 18 * t) (hBl : B.length = 18 * t) (hCl : C.length = 18 * t)
    (hcyc : iterT (121 * t + 71) x0 = x0) (hmin : ∀ j < 121 * t + 71, 2 ≤ iterT j x0)
    (hpw : parityWord (121 * t + 71) x0 = rotL s (buildFamilyDWord t A B C)) :
    ∃ x1, iterT (121 * t + 71) x1 = x1 ∧ (∀ j < 121 * t + 71, 2 ≤ iterT j x1) ∧
      UnconditionalCycleObstructions.parityWord (121 * t + 71) x1 = buildFamilyDWord t A B C ∧
      iterT 0 x1 ≠ iterT 1 x1 ∧
      (∀ i < 30 * t + 21,
        (UnconditionalCycleObstructions.rotL 0 (UnconditionalCycleObstructions.parityWord (121 * t + 71) x1)).getD i false =
        (UnconditionalCycleObstructions.rotL 1 (UnconditionalCycleObstructions.parityWord (121 * t + 71) x1)).getD i false) ∧
      UnconditionalCycleObstructions.ones ((UnconditionalCycleObstructions.rotL 0 (UnconditionalCycleObstructions.parityWord (121 * t + 71) x1)).take (30 * t + 21)) = 30 * t + 21 := by
  let N := 121 * t + 71; let W := buildFamilyDWord t A B C
  have hWlen : W.length = N := by
    simp only [W, buildFamilyDWord, List.length_append, List.length_replicate, List.length_cons, List.length_nil, hAl, hBl, hCl, N]; omega
  rw [← uco_parityWord_eq, ← uco_rotL_eq] at hpw
  obtain ⟨x1, hcyc1, hpw1, hmin1⟩ := cycle_unrotate_s25 (by omega) hcyc hmin hpw
  have hbit := familyD_getD_eq_famDBit_s25 hAl hBl hCl
  have hrot1_getD : ∀ i < N, (UnconditionalCycleObstructions.rotL 1 W).getD i false = W.getD ((1 + i) % N) false := by
    intro i hi
    rw [uco_rotL_eq, getD_eq_getElem_s25 _ _ _ (by rw [rotL_length, hWlen]; exact hi),
        rotL_getElem 1 W i (by rw [rotL_length, hWlen]; exact hi),
        getD_eq_getElem_s25 _ _ _ (by rw [hWlen]; exact Nat.mod_lt _ (by omega))]
    simp only [hWlen]
  refine ⟨x1, hcyc1, hmin1, hpw1, ?_, ?_, ?_⟩
  · intro heq
    have hrot := (CyclePrefixObstructions.cycle_rotL_eq_iff_iterT_eq (by omega) hcyc1 hmin1).mpr heq
    rw [hpw1, UnconditionalCycleObstructions.rotL_zero] at hrot
    have h21 : W.getD (30 * t + 21) false = (UnconditionalCycleObstructions.rotL 1 W).getD (30 * t + 21) false :=
      congrArg (fun l => l.getD (30 * t + 21) false) hrot
    have hL1 : W.getD (30 * t + 21) false = true := by rw [hbit]; exact famDBit_M1 (by omega)
    have hR1 : (UnconditionalCycleObstructions.rotL 1 W).getD (30 * t + 21) false = false := by
      rw [hrot1_getD (30 * t + 21) (by omega), Nat.mod_eq_of_lt (by omega), hbit]
      exact famDBit_sep1 (by omega) (by omega)
    rw [hL1, hR1] at h21; exact Bool.noConfusion h21
  · intro i hi; rw [hpw1, UnconditionalCycleObstructions.rotL_zero]
    change W.getD i false = (UnconditionalCycleObstructions.rotL 1 W).getD i false
    rw [hrot1_getD i (by omega), Nat.mod_eq_of_lt (by omega), hbit i, hbit (1 + i),
        famDBit_M1 (by omega), famDBit_M1 (by omega)]
  · rw [hpw1, UnconditionalCycleObstructions.rotL_zero]
    have htake : W.take (30 * t + 21) = List.replicate (30 * t + 21) true := by
      dsimp only [W, buildFamilyDWord]; simp only [List.append_assoc]
      rw [List.take_append_of_le_length (by rw [List.length_replicate]; omega), List.take_replicate, Nat.min_eq_left (by omega)]
    rw [htake, UnconditionalCycleObstructions.ones_replicate_true]

/-- **Theorem III (`theorem_coprime_linear_deficit_familyD_exclusion`, `MainResults #87`, `(b)` `缩小 R`)** -/
theorem theorem_coprime_linear_deficit_familyD_exclusion (t : Nat) (ht : 1 ≤ t) :
    let N := 121 * t + 71
    let r := 75 * t + 44
    UnconditionalCycleObstructions.ListNodup (familyD t) ∧
    (familyD t).length = 2 ^ (18 * t) ∧
    (15 ≤ t → 2 ^ (N / 7) ≤ (familyD t).length) ∧
    Nat.gcd N r = 1 ∧ 3 ^ r < 2 ^ N ∧ N < 2 * r ∧
    ∀ W ∈ familyD t,
      W.length = N ∧ ones W = r ∧ 22 * t ≤ deficitMinus W ∧ cycComplexity W (31 * t + 40) = N ∧
      (15 ≤ t → ∀ L, cycComplexity W L < N → 2 ^ L < r * 3 ^ deficitMinus W) ∧
      (28 ≤ t → ∀ (x0 s : Nat), iterT N x0 = x0 → (∀ j < N, 2 ≤ iterT j x0) →
        r < 623217985 → parityWord N x0 ≠ rotL s W) ∧
      (28 ≤ t → Log23IrrationalityMeasure 14 458 → ∀ (x0 s : Nat),
        iterT N x0 = x0 → (∀ j < N, 2 ≤ iterT j x0) → parityWord N x0 ≠ rotL s W) := by
  intro N r
  rcases block6W5List_props_s25 (3 * t) with ⟨hblen, hbnd, hbmem⟩
  let ws := block6W5List (3 * t)
  have hbuild_inj : ∀ A1 B1 C1 A2 B2 C2, A1 ∈ ws → B1 ∈ ws → C1 ∈ ws → A2 ∈ ws → B2 ∈ ws → C2 ∈ ws →
      buildFamilyDWord t A1 B1 C1 = buildFamilyDWord t A2 B2 C2 → A1 = A2 ∧ B1 = B2 ∧ C1 = C2 := by
    intro A1 B1 C1 A2 B2 C2 hA1 hB1 hC1 hA2 hB2 hC2 heq
    dsimp only [buildFamilyDWord] at heq; simp only [List.append_assoc] at heq
    have h2 := (List.append_right_inj [false, false]).mp ((List.append_right_inj (List.replicate (30 * t + 22) true)).mp heq)
    rcases List.append_inj h2 ((hbmem A1 hA1).1.trans (hbmem A2 hA2).1.symm) with ⟨rfl, h3⟩
    have h4 := (List.append_right_inj ([false, false] ++ List.replicate 9 true ++ [false, false])).mp (by simpa [List.append_assoc] using h3)
    rcases List.append_inj h4 ((hbmem B1 hB1).1.trans (hbmem B2 hB2).1.symm) with ⟨rfl, h5⟩
    have h6 := (List.append_right_inj ([false, false] ++ List.replicate 10 true ++ [false, false])).mp (by simpa [List.append_assoc] using h5)
    exact ⟨rfl, rfl, h6⟩
  have hfam_len : (familyD t).length = 2 ^ (18 * t) := by
    have hmid : ∀ A ∈ ws, ((ws.map fun B => ws.map fun C => buildFamilyDWord t A B C).flatten).length = 2 ^ (12 * t) := fun A _ => by
      have hfc := list_flatten_len_const_s25 (2 ^ (6 * t)) (ws.map fun B => ws.map fun C => buildFamilyDWord t A B C)
        (fun l hl => by rcases List.mem_map.mp hl with ⟨_, _, rfl⟩; rw [List.length_map, hblen]; congr 1; omega)
      rw [hfc, List.length_map, hblen, show 2 * (3 * t) = 6 * t by omega, ← Nat.pow_add]; congr 1; omega
    dsimp only [familyD]
    have hfc := list_flatten_len_const_s25 (2 ^ (12 * t))
      (ws.map fun A => (ws.map fun B => ws.map fun C => buildFamilyDWord t A B C).flatten)
      (fun l hl => by rcases List.mem_map.mp hl with ⟨A, hA, rfl⟩; exact hmid A hA)
    rw [hfc, List.length_map, hblen, show 2 * (3 * t) = 6 * t by omega, ← Nat.pow_add]; congr 1; omega
  have hfam_nd : UnconditionalCycleObstructions.ListNodup (familyD t) := by
    dsimp only [familyD]; apply listNodup_flatten_s25
    · intro l hl; rcases List.mem_map.mp hl with ⟨A, hA, rfl⟩
      apply listNodup_flatten_s25
      · intro l2 hl2; rcases List.mem_map.mp hl2 with ⟨B, _, rfl⟩
        apply listNodup_map_inj_s25 (fun C1 C2 heq => by
          dsimp only [buildFamilyDWord] at heq; simp only [List.append_assoc] at heq
          have h3 := (List.append_right_inj A).mp ((List.append_right_inj [false, false]).mp ((List.append_right_inj _).mp heq))
          have h5 := (List.append_right_inj B).mp ((List.append_right_inj ([false, false] ++ List.replicate 9 true ++ [false, false])).mp (by simpa [List.append_assoc] using h3))
          exact (List.append_right_inj ([false, false] ++ List.replicate 10 true ++ [false, false])).mp (by simpa [List.append_assoc] using h5)) hbnd
      · intro i j hi hj hij W hWi hWj
        rw [List.length_map] at hi hj; rw [List.getElem_map] at hWi hWj
        rcases List.mem_map.mp hWi with ⟨C1, hC1, hW1⟩; rcases List.mem_map.mp hWj with ⟨C2, hC2, hW2⟩
        exact hij (listNodup_getElem_inj_s25 ws hbnd i j hi hj
          (hbuild_inj A (ws[i]'hi) C1 A (ws[j]'hj) C2 hA (List.getElem_mem hi) hC1 hA (List.getElem_mem hj) hC2 (hW1.trans hW2.symm)).2.1)
    · intro i j hi hj hij W hWi hWj
      rw [List.length_map] at hi hj; rw [List.getElem_map] at hWi hWj
      rcases List.mem_flatten.mp hWi with ⟨li, hli, hW1⟩; rcases List.mem_map.mp hli with ⟨B1, hB1, rfl⟩; rcases List.mem_map.mp hW1 with ⟨C1, hC1, hW1eq⟩
      rcases List.mem_flatten.mp hWj with ⟨lj, hlj, hW2⟩; rcases List.mem_map.mp hlj with ⟨B2, hB2, rfl⟩; rcases List.mem_map.mp hW2 with ⟨C2, hC2, hW2eq⟩
      exact hij (listNodup_getElem_inj_s25 ws hbnd i j hi hj
        (hbuild_inj (ws[i]'hi) B1 C1 (ws[j]'hj) B2 C2 (List.getElem_mem hi) hB1 hC1 (List.getElem_mem hj) hB2 hC2 (hW1eq.trans hW2eq.symm)).1)
  refine ⟨hfam_nd, hfam_len, fun ht15 => by rw [hfam_len]; exact Nat.pow_le_pow_right (by decide) (by omega),
          gcd_121t71_75t44_s25 t, pow3_75t44_lt_pow2_121t71_s25 t, by omega, ?_⟩
  intro W hW
  rcases List.mem_flatten.mp hW with ⟨l1, hl1, hW1⟩; rcases List.mem_map.mp hl1 with ⟨A, hA, rfl⟩
  rcases List.mem_flatten.mp hW1 with ⟨l2, hl2, hW2⟩; rcases List.mem_map.mp hl2 with ⟨B, hB, rfl⟩
  rcases List.mem_map.mp hW2 with ⟨C, hC, rfl⟩
  have hAl : A.length = 18 * t := by have := (hbmem A hA).1; omega
  have hBl : B.length = 18 * t := by have := (hbmem B hB).1; omega
  have hCl : C.length = 18 * t := by have := (hbmem C hC).1; omega
  have hWlen : (buildFamilyDWord t A B C).length = N := by
    simp only [buildFamilyDWord, List.length_append, List.length_replicate, List.length_cons, List.length_nil, hAl, hBl, hCl, N]; omega
  have h00 : ones [false, false] = 0 := rfl
  have h1 : ones [true] = 1 := rfl
  have h11 : ones [true, true] = 2 := rfl
  have hWones : ones (buildFamilyDWord t A B C) = r := by
    simp only [buildFamilyDWord, ones_append, ones_replicate_true, ones_replicate_false, h00, h1, h11,
      (hbmem A hA).2.1, (hbmem B hB).2.1, (hbmem C hC).2.1, r]; omega
  have hdef := familyD_deficit_ge_22t_s25 ht hA hB hC
  have hcyc_full := familyD_cycComplexity_full_s25 ht hA hB hC
  refine ⟨hWlen, hWones, hdef, hcyc_full, ?_, ?_, ?_⟩
  · intro ht15 L hL_lt
    have hL_lt_cut : L < 31 * t + 40 := by
      by_cases hge : 31 * t + 40 ≤ L
      · exfalso
        obtain ⟨t1, t2, ht12, ht2, hdup⟩ := cycComplexity_lt_imp_dup _ L (by rw [hWlen]; exact hL_lt)
        rw [hWlen] at ht2
        exact no_collision_of_cycComplexity_eq _ hWlen hcyc_full L hge [t1, t2]
          (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> omega) t1 (by simp) t2 (by simp) (by omega) hdup
      · omega
    have h2_34 : 2 ^ 34 < 3 ^ 22 := by
      rw [← fastPow_eq_s25 2 34 34 (Nat.le_refl _), ← fastPow_eq_s25 3 22 22 (Nat.le_refl _)]; decide
    have h2_lt_3 : 2 ^ L < 3 ^ (22 * t) := by
      calc 2 ^ L ≤ 2 ^ (34 * t) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = (2 ^ 34) ^ t := Nat.pow_mul 2 34 t
        _ < (3 ^ 22) ^ t := pow_lt_pow_left_s25 h2_34 ht
        _ = 3 ^ (22 * t) := (Nat.pow_mul 3 22 t).symm
    have h3_le : 3 ^ (22 * t) ≤ r * 3 ^ deficitMinus (buildFamilyDWord t A B C) :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide) hdef)
        (by have := Nat.mul_le_mul_right (3 ^ deficitMinus (buildFamilyDWord t A B C)) (by omega : 1 ≤ r); omega)
    exact Nat.lt_of_lt_of_le h2_lt_3 h3_le
  · intro ht28 x0 s hcyc hmin hrR hpw
    obtain ⟨x1, hcyc1, hmin1, hpw1, hne01, hag, hall1⟩ := familyD_prefix_setup_s25 ht hAl hBl hCl hcyc hmin hpw
    have hodd1 : oddCount N x1 = r := by rw [← UnconditionalCycleObstructions.ones_parityWord, hpw1, uco_ones_eq, hWones]
    exact sharp_linear_repeated_factor_tier1 hcyc1 hmin1 hne01 (by omega) hag
      (Or.inr (Or.inr ⟨by rw [hodd1]; exact hrR, by omega, by omega, hall1⟩))
  · intro ht28 hlog x0 s hcyc hmin hpw
    obtain ⟨x1, hcyc1, hmin1, _, hne01, hag, hall1⟩ := familyD_prefix_setup_s25 ht hAl hBl hCl hcyc hmin hpw
    exact sharp_linear_repeated_factor_exclusion hlog hcyc1 hmin1 hne01 (by omega) hag
      (Or.inr (Or.inr ⟨by omega, by omega, hall1⟩))

/-! ## Part IV: Large-Block Morphisms & Iterated Morphism Chains (`MainResults #88`, `(b)` `缩小 R`) -/

def applyMorphChain : List (List Bool × List Bool) → List Bool → List Bool
  | [], w => w
  | (u, v) :: rest, w => UnconditionalCycleObstructions.applyMorph u v (applyMorphChain rest w)

def composeMorphChain : List (List Bool × List Bool) → List Bool × List Bool
  | [] => ([true], [false])
  | (u, v) :: rest =>
    let (u', v') := composeMorphChain rest
    (UnconditionalCycleObstructions.applyMorph u v u', UnconditionalCycleObstructions.applyMorph u v v')

private theorem applyMorph_id_s25 (w : List Bool) : UnconditionalCycleObstructions.applyMorph [true] [false] w = w := by
  induction w with | nil => rfl | cons b ws ih => cases b <;> simp [UnconditionalCycleObstructions.applyMorph, ih]

private theorem applyMorph_comp_s25 (u1 v1 u2 v2 w : List Bool) :
    UnconditionalCycleObstructions.applyMorph u1 v1 (UnconditionalCycleObstructions.applyMorph u2 v2 w) =
      UnconditionalCycleObstructions.applyMorph (UnconditionalCycleObstructions.applyMorph u1 v1 u2)
        (UnconditionalCycleObstructions.applyMorph u1 v1 v2) w := by
  induction w with
  | nil => rfl
  | cons b ws ih => cases b <;> simp [UnconditionalCycleObstructions.applyMorph, UnconditionalCycleObstructions.applyMorph_append, ih]

theorem applyMorphChain_eq_compose (chain : List (List Bool × List Bool)) (w : List Bool) :
    applyMorphChain chain w = UnconditionalCycleObstructions.applyMorph (composeMorphChain chain).1 (composeMorphChain chain).2 w := by
  induction chain with
  | nil => simpa [applyMorphChain, composeMorphChain] using (applyMorph_id_s25 w).symm
  | cons p rest ih => rcases p with ⟨u, v⟩; simp only [applyMorphChain, composeMorphChain, ih, applyMorph_comp_s25]

theorem morphic_large_block_exclusion_of_denom_gt {N x0 n m q s : Nat} {u v : List Bool}
    (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hm : 1 ≤ m) (hmn : m < n) (hcop : Nat.gcd n m = 1) (hq : 1 ≤ q) (hcomm_ne : u ++ v ≠ v ++ u)
    (hD_gt :
      let V := UnconditionalCycleObstructions.applyMorph u v (UnconditionalCycleObstructions.dStar n m)
      (2 ^ (u.length + v.length - (UnconditionalCycleObstructions.ones u + UnconditionalCycleObstructions.ones v)) - 1) *
        (3 ^ (UnconditionalCycleObstructions.ones u + UnconditionalCycleObstructions.ones v) -
         2 ^ (UnconditionalCycleObstructions.ones u + UnconditionalCycleObstructions.ones v)) <
      2 ^ V.length - 3 ^ UnconditionalCycleObstructions.ones V) :
    UnconditionalCycleObstructions.parityWord N x0 ≠
      UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.repeatWord q
        (UnconditionalCycleObstructions.applyMorph u v (UnconditionalCycleObstructions.dStar n m))) := by
  intro hpw
  let V := UnconditionalCycleObstructions.applyMorph u v (UnconditionalCycleObstructions.dStar n m)
  have hres := UnconditionalCycleObstructions.morphic_christoffel_commutator_dvd hN hcyc hmin hm hmn hcop hq hpw
  dsimp only at hres
  have hlen_uv : (u ++ v).length = (v ++ u).length := by simp [Nat.add_comm]
  have hones_uv : UnconditionalCycleObstructions.ones (u ++ v) = UnconditionalCycleObstructions.ones (v ++ u) := by
    simp [UnconditionalCycleObstructions.ones_append, Nat.add_comm]
  have hC_ne : UnconditionalCycleObstructions.wordC (u ++ v) ≠ UnconditionalCycleObstructions.wordC (v ++ u) :=
    fun hC => hcomm_ne (UnconditionalCycleObstructions.wordC_inj_fixed_weight (u ++ v) (v ++ u) hlen_uv hones_uv hC)
  have hdiff_pos : 0 < UnconditionalCycleObstructions.natAbsDiff (UnconditionalCycleObstructions.wordC (u ++ v))
      (UnconditionalCycleObstructions.wordC (v ++ u)) := by unfold UnconditionalCycleObstructions.natAbsDiff; split <;> omega
  have habs : (UnconditionalCycleObstructions.commutatorGamma u v).natAbs =
      UnconditionalCycleObstructions.natAbsDiff (UnconditionalCycleObstructions.wordC (u ++ v))
        (UnconditionalCycleObstructions.wordC (v ++ u)) := by
    unfold UnconditionalCycleObstructions.commutatorGamma UnconditionalCycleObstructions.natAbsDiff
    by_cases hle : UnconditionalCycleObstructions.wordC (u ++ v) ≤ UnconditionalCycleObstructions.wordC (v ++ u)
    · simp only [hle, ↓reduceIte]; omega
    · simp only [hle, ↓reduceIte]; omega
  have hD_dvd_nat : (2 ^ V.length - 3 ^ UnconditionalCycleObstructions.ones V) ∣
      UnconditionalCycleObstructions.natAbsDiff (UnconditionalCycleObstructions.wordC (u ++ v))
        (UnconditionalCycleObstructions.wordC (v ++ u)) := by
    rw [← habs]; exact hres.2.2.2.2.2.2.2.1
  have hD_le := Nat.le_of_dvd hdiff_pos hD_dvd_nat
  have hsharp := CyclePrefixObstructions.wordC_diff_sharp_bound hlen_uv hones_uv
  simp only [List.length_append, UnconditionalCycleObstructions.ones_append] at hsharp
  dsimp only [V] at hD_gt hD_le; omega

def chain2LayerTier1 : List (List Bool × List Bool) :=
  [([true, true, false], [false, true, false]), ([true, true, false], [true, false])]

def chain2LayerLargeBlock : List (List Bool × List Bool) :=
  [([true, true, false, true], [false, false, true]), ([true, true, false], [false, true, false])]

private theorem sharp_lt_pow3_s25 {m w : Nat} (hw : w ≤ m) :
    (2 ^ (m - w) - 1) * (3 ^ w - 2 ^ w) < 3 ^ m := by
  by_cases h0 : w = 0; · subst h0; simp; exact Nat.pow_pos (by decide)
  by_cases htop : w = m; · subst htop; simp; exact Nat.pow_pos (by decide)
  have h1 : 2 ^ (m - w) - 1 < 2 ^ (m - w) := by have := Nat.pow_pos (a := 2) (n := m - w) (by decide); omega
  calc (2 ^ (m - w) - 1) * (3 ^ w - 2 ^ w)
    _ ≤ (2 ^ (m - w) - 1) * 3 ^ w := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ < 2 ^ (m - w) * 3 ^ w := Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by decide))
    _ ≤ 3 ^ (m - w) * 3 ^ w := Nat.mul_le_mul_right _ (pow_le_pow_left_s25 (by decide) _)
    _ = 3 ^ m := by rw [← Nat.pow_add, Nat.sub_add_cancel hw]

/-- **Theorem IV (`theorem_large_block_and_iterated_morphism_exclusion`, `MainResults #88`, `(b)` `缩小 R`)** -/
theorem theorem_large_block_and_iterated_morphism_exclusion :
    (∀ (N x0 n m q s : Nat) (u v : List Bool),
      1 ≤ N → iterT N x0 = x0 → (∀ j < N, 2 ≤ iterT j x0) →
      1 ≤ m → m < n → Nat.gcd n m = 1 → 1 ≤ q → u ++ v ≠ v ++ u →
      let V := UnconditionalCycleObstructions.applyMorph u v (UnconditionalCycleObstructions.dStar n m)
      17 ≤ V.length → V.length ≤ 681 → 2 * (u.length + v.length) ≤ V.length + 1 →
      UnconditionalCycleObstructions.parityWord N x0 ≠ UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.repeatWord q V)) ∧
    (Log23IrrationalityMeasure 14 458 →
      ∀ (N x0 n m q s : Nat) (u v : List Bool),
      1 ≤ N → iterT N x0 = x0 → (∀ j < N, 2 ≤ iterT j x0) →
      1 ≤ m → m < n → Nat.gcd n m = 1 → 1 ≤ q → u ++ v ≠ v ++ u →
      let V := UnconditionalCycleObstructions.applyMorph u v (UnconditionalCycleObstructions.dStar n m)
      17 ≤ V.length → 2 * (u.length + v.length) ≤ V.length + 1 →
      UnconditionalCycleObstructions.parityWord N x0 ≠ UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.repeatWord q V)) ∧
    (∀ (chain : List (List Bool × List Bool)) (N x0 n m : Nat),
      1 ≤ N → iterT N x0 = x0 → (∀ j < N, 2 ≤ iterT j x0) →
      1 ≤ m → m < n → Nat.gcd n m = 1 →
      UnconditionalCycleObstructions.parityWord N x0 = applyMorphChain chain (UnconditionalCycleObstructions.dStar n m) →
      ((2 ^ N - 3 ^ oddCount N x0 : Nat) : Int) ∣
        UnconditionalCycleObstructions.commutatorGamma (composeMorphChain chain).1 (composeMorphChain chain).2) ∧
    (∀ (N x0 n m q s : Nat),
      1 ≤ N → iterT N x0 = x0 → (∀ j < N, 2 ≤ iterT j x0) →
      1 ≤ m → m < n → Nat.gcd n m = 1 → 1 ≤ q →
      UnconditionalCycleObstructions.parityWord N x0 ≠
        UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.repeatWord q
          (applyMorphChain chain2LayerTier1 (UnconditionalCycleObstructions.dStar n m)))) ∧
    ((UnconditionalCycleObstructions.commutatorGamma
        (composeMorphChain chain2LayerLargeBlock).1 (composeMorphChain chain2LayerLargeBlock).2).natAbs = 3 ^ 5 * 13621 ∧
      13621 = 53 * 257 ∧ Nat.gcd 13621 6 = 1 ∧
      ∀ (N x0 n m q s : Nat),
        1 ≤ N → iterT N x0 = x0 → (∀ j < N, 2 ≤ iterT j x0) →
        1 ≤ m → m < n → Nat.gcd n m = 1 → 4 ≤ n → 1 ≤ q →
        (n ≤ 61 ∨ Log23IrrationalityMeasure 14 458) →
        UnconditionalCycleObstructions.parityWord N x0 ≠
          UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.repeatWord q
            (applyMorphChain chain2LayerLargeBlock (UnconditionalCycleObstructions.dStar n m)))) := by
  have hhalf_helper : ∀ (N x0 n m q s : Nat) (u v : List Bool),
      1 ≤ N → iterT N x0 = x0 → (∀ j < N, 2 ≤ iterT j x0) →
      1 ≤ m → m < n → Nat.gcd n m = 1 → 1 ≤ q → u ++ v ≠ v ++ u →
      let V := UnconditionalCycleObstructions.applyMorph u v (UnconditionalCycleObstructions.dStar n m)
      17 ≤ V.length → 2 * (u.length + v.length) ≤ V.length + 1 →
      (V.length ≤ 681 ∨ Log23IrrationalityMeasure 14 458) →
      UnconditionalCycleObstructions.parityWord N x0 ≠ UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.repeatWord q V) := by
    intro N x0 n m q s u v hN hcyc hmin hm hmn hcop hq hne V hV17 h2uv hor hpw
    have hres := UnconditionalCycleObstructions.morphic_christoffel_commutator_dvd hN hcyc hmin hm hmn hcop hq hpw
    dsimp only at hres
    rcases hres.2.2.2.2.2.2.2.2.2 with ⟨x2, hcyc2, hpw2, hmin2⟩
    have hprops := UnconditionalCycleObstructions.nontrivial_cycle_denom_props (by omega) hcyc2 hmin2
    have hodd : oddCount V.length x2 = UnconditionalCycleObstructions.ones V := by rw [← UnconditionalCycleObstructions.ones_parityWord, hpw2]
    rw [hodd] at hprops
    have hD_lo : 3 ^ ((V.length + 1) / 2) ≤ 2 ^ V.length - 3 ^ UnconditionalCycleObstructions.ones V := by
      rcases hor with h681 | hlog
      · exact G1_v2_half_bound_17_to_681 V.length (UnconditionalCycleObstructions.ones V) hV17 h681 hprops.2.1 hprops.2.2.1 hprops.2.2.2.1
      · exact denom_ge_pow3_half_rhin hlog hV17 hprops.2.1 hprops.2.2.1 hprops.2.2.2.1
    have hw_le : UnconditionalCycleObstructions.ones u + UnconditionalCycleObstructions.ones v ≤ u.length + v.length := by
      have := UnconditionalCycleObstructions.ones_le_length u; have := UnconditionalCycleObstructions.ones_le_length v; omega
    exact morphic_large_block_exclusion_of_denom_gt hN hcyc hmin hm hmn hcop hq hne
      (Nat.lt_of_lt_of_le (sharp_lt_pow3_s25 hw_le) (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hD_lo)) hpw
  refine ⟨fun N x0 n m q s u v hN hcyc hmin hm hmn hcop hq hne h17 h681 h2uv =>
            hhalf_helper N x0 n m q s u v hN hcyc hmin hm hmn hcop hq hne h17 h2uv (Or.inl h681),
          fun hlog N x0 n m q s u v hN hcyc hmin hm hmn hcop hq hne h17 h2uv =>
            hhalf_helper N x0 n m q s u v hN hcyc hmin hm hmn hcop hq hne h17 h2uv (Or.inr hlog),
          fun chain N x0 n m hN hcyc hmin hm hmn hcop hpw => by
            rw [applyMorphChain_eq_compose] at hpw; exact CyclePrefixObstructions.morphic_from_common_prefix hN hcyc hmin hm hmn hcop hpw,
          fun N x0 n m q s hN hcyc hmin hm hmn hcop hq => by
            rw [applyMorphChain_eq_compose]
            exact UnconditionalCycleObstructions.morphic_christoffel_no_cycle_of_23part_le_100
              (i := 3) (j := 6) (K := 1) hN hcyc hmin hm hmn hcop hq (by decide) (by decide) (by decide),
          by decide, by decide, by decide, ?_⟩
  intro N x0 n m q s hN hcyc hmin hm hmn hcop hn4 hq hor
  rw [applyMorphChain_eq_compose]
  let U := (composeMorphChain chain2LayerLargeBlock).1
  let V0 := (composeMorphChain chain2LayerLargeBlock).2
  have hUlen : U.length = 11 := by decide
  have hV0len : V0.length = 10 := by decide
  have hVlen : (UnconditionalCycleObstructions.applyMorph U V0 (UnconditionalCycleObstructions.dStar n m)).length =
      11 * m + 10 * (n - m) := by
    rw [UnconditionalCycleObstructions.applyMorph_length, UnconditionalCycleObstructions.dStar_length,
        UnconditionalCycleObstructions.ones_dStar hm hmn, hUlen, hV0len]; ac_rfl
  exact hhalf_helper N x0 n m q s U V0 hN hcyc hmin hm hmn hcop hq (by decide) (by omega) (by omega)
    (hor.elim (fun hn61 => Or.inl (by omega)) Or.inr)

/-! ## Part V: Official `No-Go #39` — Common-Prefix Peeling Horizon (`MainResults #89`, Tier 1 `(c)`) -/

theorem sharp_bound_overflow_at_026N {N p w : Nat}
    (hN : 263 ≤ N) (hp : 100 * p ≤ 26 * N) (hw_lo : 62 * (N - p) ≤ 100 * w) (hw_hi : w < N - p) :
    2 ^ N < (2 ^ (N - p - w) - 1) * (3 ^ w - 2 ^ w) := by
  have h19 : 2 ^ 19 < 3 ^ 12 := by decide
  have hpow2_half : 2 ^ (N - p - w) = 2 * 2 ^ (N - p - w - 1) := by
    calc 2 ^ (N - p - w) = 2 ^ ((N - p - w - 1) + 1) := congrArg (2 ^ ·) (by omega)
      _ = 2 ^ (N - p - w - 1) * 2 := Nat.pow_succ 2 _
      _ = 2 * 2 ^ (N - p - w - 1) := Nat.mul_comm _ 2
  have hhalf1 : 2 ^ (N - p - w - 1) ≤ 2 ^ (N - p - w) - 1 := by
    have := Nat.pow_pos (a := 2) (n := N - p - w - 1) (by decide); omega
  have hhalf2 : 3 ^ w ≤ 2 * (3 ^ w - 2 ^ w) := by
    have h23 : ∀ m, 2 ≤ m → 2 * 2 ^ m ≤ 3 ^ m := by
      intro m hm; induction m with
      | zero => omega
      | succ k ih =>
        by_cases hk1 : k = 1; · subst hk1; decide
        · have hih := ih (by omega); rw [Nat.pow_succ 2 k, Nat.pow_succ 3 k]; omega
    have := h23 w (by omega); omega
  have hexp : 12 * (N + 2) ≤ 12 * (N - p - w) + 19 * w := by
    have h1 : 100 * (N - p) ≥ 74 * N := by omega
    have h3 : 10000 * (12 * (N - p) + 7 * w) ≥ 1634 * (74 * N) := by
      have := Nat.mul_le_mul_left 1634 h1; omega
    have h4 : 12 * (N - p - w) + 19 * w = 12 * (N - p) + 7 * w := by omega
    omega
  have h2_12 : (2 ^ (N + 2)) ^ 12 < (2 ^ (N - p - w) * 3 ^ w) ^ 12 := by
    have h3_12 : 2 ^ (19 * w) < 3 ^ (12 * w) := by
      rw [Nat.pow_mul, Nat.pow_mul]; exact pow_lt_pow_left_s25 h19 (by omega)
    calc (2 ^ (N + 2)) ^ 12 = 2 ^ (12 * (N + 2)) := by rw [← Nat.pow_mul, Nat.mul_comm (N + 2) 12]
      _ ≤ 2 ^ (12 * (N - p - w) + 19 * w) := Nat.pow_le_pow_right (by decide) hexp
      _ = 2 ^ (12 * (N - p - w)) * 2 ^ (19 * w) := Nat.pow_add _ _ _
      _ < 2 ^ (12 * (N - p - w)) * 3 ^ (12 * w) := Nat.mul_lt_mul_of_pos_left h3_12 (Nat.pow_pos (by decide))
      _ = (2 ^ (N - p - w) * 3 ^ w) ^ 12 := by rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (N - p - w) 12, Nat.mul_comm w 12]
  have hstrict : 2 ^ (N + 2) < 2 ^ (N - p - w) * 3 ^ w := by
    by_cases hge : 2 ^ (N - p - w) * 3 ^ w ≤ 2 ^ (N + 2)
    · exfalso; have := pow_le_pow_left_s25 hge 12; omega
    · omega
  have hmul4 : 4 * 2 ^ N < 4 * ((2 ^ (N - p - w) - 1) * (3 ^ w - 2 ^ w)) := by
    calc 4 * 2 ^ N = 2 ^ (N + 2) := by rw [Nat.pow_succ, Nat.pow_succ]; omega
      _ < 2 ^ (N - p - w) * 3 ^ w := hstrict
      _ = 2 * (2 ^ (N - p - w - 1) * 3 ^ w) := by rw [hpow2_half, Nat.mul_assoc]
      _ ≤ 2 * ((2 ^ (N - p - w) - 1) * 3 ^ w) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hhalf1)
      _ = (2 ^ (N - p - w) - 1) * (2 * 3 ^ w) := by ac_rfl
      _ ≤ (2 ^ (N - p - w) - 1) * (4 * (3 ^ w - 2 ^ w)) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 * ((2 ^ (N - p - w) - 1) * (3 ^ w - 2 ^ w)) := by ac_rfl
  omega

theorem sharp_bound_overflow_50t_exact {t : Nat} (ht : 1 ≤ t) :
    100 * (13 * t) = 26 * (50 * t) ∧
    2 ^ (50 * t) < (2 ^ (50 * t - 13 * t - 23 * t) - 1) * (3 ^ (23 * t) - 2 ^ (23 * t)) := by
  refine ⟨by omega, ?_⟩
  rw [show 50 * t - 13 * t - 23 * t = 14 * t by omega]
  have hbase : 2 ^ 50 < (2 ^ 14 - 1) * (3 ^ 23 - 2 ^ 23) := by
    rw [← fastPow_eq_s25 2 50 50 (Nat.le_refl _), ← fastPow_eq_s25 3 23 23 (Nat.le_refl _),
        ← fastPow_eq_s25 2 23 23 (Nat.le_refl _)]; decide
  have hsub_pow : ∀ (x y k : Nat), y ≤ x → 1 ≤ k → (x - y) ^ k ≤ x ^ k - y ^ k := by
    intro x y k hyx hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hle1 : (x - y) ^ k + y ^ k ≤ x ^ k := by
          have := ih (by omega); have := pow_le_pow_left_s25 hyx k; omega
        have h1 : (x - y) ^ (k + 1) + y ^ (k + 1) ≤ x ^ (k + 1) := by
          rw [Nat.pow_succ (x - y), Nat.pow_succ y, Nat.pow_succ x]
          have h2 : (x - y) ^ k * (x - y) + (x - y) ^ k * y = (x - y) ^ k * x := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hyx]
          have h3 : (x - y) ^ k * x + y ^ k * x ≤ x ^ k * x := by
            rw [← Nat.add_mul]; exact Nat.mul_le_mul_right x hle1
          have h4 : y ^ k * y ≤ y ^ k * x := Nat.mul_le_mul_left _ hyx
          omega
        omega
  have h1 : (2 ^ 14 - 1) ^ t ≤ 2 ^ (14 * t) - 1 := by
    have := hsub_pow (2 ^ 14) 1 t (by decide) ht; rw [Nat.one_pow, ← Nat.pow_mul] at this; exact this
  have h2 : (3 ^ 23 - 2 ^ 23) ^ t ≤ 3 ^ (23 * t) - 2 ^ (23 * t) := by
    have h23 : 2 ^ 23 ≤ 3 ^ 23 := pow_le_pow_left_s25 (by decide) 23
    have := hsub_pow (3 ^ 23) (2 ^ 23) t h23 ht; rw [← Nat.pow_mul, ← Nat.pow_mul] at this; exact this
  calc 2 ^ (50 * t) = (2 ^ 50) ^ t := Nat.pow_mul 2 50 t
    _ < ((2 ^ 14 - 1) * (3 ^ 23 - 2 ^ 23)) ^ t := pow_lt_pow_left_s25 hbase ht
    _ = (2 ^ 14 - 1) ^ t * (3 ^ 23 - 2 ^ 23) ^ t := Nat.mul_pow _ _ t
    _ ≤ (2 ^ (14 * t) - 1) * (3 ^ (23 * t) - 2 ^ (23 * t)) := Nat.mul_le_mul h1 h2

/-- **Official `No-Go #39` (`nogo39_common_prefix_peeling_horizon`, Tier 1, Novelty `(c)`, `MainResults #89`)** -/
theorem nogo39_common_prefix_peeling_horizon :
    (∀ t : Nat, 1 ≤ t →
      (CyclePrefixObstructions.criticalCommonPrefixWords (10 * t) (3 * t)).length * 105 ^ t ≤
        50 * t ^ 2 * 64 ^ t * (CyclePrefixObstructions.criticalBandWords (10 * t)).length ∧
      (CyclePrefixObstructions.criticalCommonPrefixWords (10 * t) (6 * t)).length * 105 ^ t ≤
        50 * t ^ 2 * 8 ^ t * (CyclePrefixObstructions.criticalBandWords (10 * t)).length) ∧
    (∀ t : Nat, 21 ≤ t →
      ∃ W : List Bool, W ∈ CyclePrefixObstructions.criticalBandWords (10 * t) ∧
        W ∉ CyclePrefixObstructions.criticalCommonPrefixWords (10 * t) (3 * t) ∧
        ∀ s s' p : Nat, s < s' → s' < 10 * t →
          UnconditionalCycleObstructions.rotL s W ≠ UnconditionalCycleObstructions.rotL s' W → p ≤ 10 * t →
          (∀ i < p, (UnconditionalCycleObstructions.rotL s W).getD i false =
                    (UnconditionalCycleObstructions.rotL s' W).getD i false) →
          p < 3 * t ∧ 2 ^ (10 * t) - 3 ^ UnconditionalCycleObstructions.ones W < 3 ^ (10 * t - p)) ∧
    (∀ N p w : Nat, 263 ≤ N → 100 * p ≤ 26 * N → 62 * (N - p) ≤ 100 * w → w < N - p →
      2 ^ N < (2 ^ (N - p - w) - 1) * (3 ^ w - 2 ^ w)) ∧
    (∀ t : Nat, 1 ≤ t →
      2 ^ (50 * t) < (2 ^ (50 * t - 13 * t - 23 * t) - 1) * (3 ^ (23 * t) - 2 ^ (23 * t))) ∧
    (∀ W : List Bool, 1 ≤ UnconditionalCycleObstructions.ones W →
      3 ^ UnconditionalCycleObstructions.ones W < 2 ^ W.length →
      let D := 2 ^ W.length - 3 ^ UnconditionalCycleObstructions.ones W
      let g := Nat.gcd D (UnconditionalCycleObstructions.wordC W)
      let d := D / g
      let x0 := UnconditionalCycleObstructions.wordC W / g
      1 ≤ d ∧ d % 2 = 1 ∧ 1 ≤ x0 ∧ CyclePrefixObstructions.iterTd d W.length x0 = x0) ∧
    (CyclePrefixObstructions.iterTInt 11 (-17) = -17 ∧
      3 ^ UnconditionalCycleObstructions.ones CyclePrefixObstructions.W17 - 2 ^ CyclePrefixObstructions.W17.length = 139 ∧
      CyclePrefixObstructions.W17 ∉ CyclePrefixObstructions.commonPrefixWords 11 5) ∧
    (∀ N : Nat, 98 ≤ N →
      let L_typ_star := 7 * ceilLog2 N
      ∀ r : Nat, 1 ≤ r → r < N → 3 * Nat.max r (N - r) ≤ 2 * N →
        let badR := (allBoolLists N).filter fun W => decide (ones W = r ∧ cycComplexity W L_typ_star < N)
        badR.length * (2 * N) ≤ binCoeff N r ∧
        ∀ W ∈ allBoolLists N, ones W = r → W ∉ badR →
          ∀ L : Nat, L_typ_star ≤ L → ∀ t1 < N, ∀ t2 < N, t1 ≠ t2 →
            cyclicWindow W L t1 ≠ cyclicWindow W L t2) := by
  refine ⟨fun t ht => CyclePrefixObstructions.criticalCommonPrefix_exp_thin_in_critBand_10t ht,
          fun t ht => ?_,
          fun N p w hN hp hw1 hw2 => sharp_bound_overflow_at_026N hN hp hw1 hw2,
          fun t ht => (sharp_bound_overflow_50t_exact ht).2,
          fun W ho h3 => ?_, ?_, fun N hN r hr1 hrN hbal => ?_⟩
  · obtain ⟨W, h1, h2, _, _, _, h6⟩ := CyclePrefixObstructions.method_ceiling_outside_C_exists ht
    exact ⟨W, h1, h2, fun s s' p hss' hs'N hne hp hag =>
      ⟨(h6 s s' p hss' hs'N hne hp hag).1, (h6 s s' p hss' hs'N hne hp hag).2.1⟩⟩
  · have h := CyclePrefixObstructions.counterexample_model_3n_plus_d_cycle ho h3
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1⟩
  · have h := CyclePrefixObstructions.counterexample_model_signed_3n_plus_1_neg17
    exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.2.2⟩
  · have h := (nogo32_low_valley_closure_balanced N hN).2.2 r hr1 hrN hbal
    exact ⟨h.1, fun W hWm hWr hnb L hL t1 ht1 t2 ht2 hne =>
      h.2 W hWm hWr hnb L hL [t1, t2]
        (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption) t1 (by simp) t2 (by simp) hne⟩

end CollatzResearch
