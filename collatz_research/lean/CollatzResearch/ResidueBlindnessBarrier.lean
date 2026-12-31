import CollatzResearch.Core
import CollatzResearch.MinimalObstruction
import CollatzResearch.Half1Reduction
import CollatzResearch.WaveCocycleLTE
import CollatzResearch.ExceptionalSetStructure

namespace CollatzResearch

/-!
# Module 81: Residue-Blindness Barrier (Track C)

Pure-`Init` Lean 4 formalization of the residue-blindness barrier for Collatz components:
- **`ComponentClosed S`**: positive integers closed under forward `T`, doubling `2 * n`, and
  odd predecessor `(2 * n - 1) / 3` when `n % 3 = 2`.
- **`ComponentOfOne`**: `{n ≥ 1 | ReachesOne n}`, verified to be nonempty and `ComponentClosed`.
- **Unconditional CRT Joint Congruence Density**: every nonempty `ComponentClosed S` hits every
  residue class modulo `2 ^ k * 3 ^ K` (including non-unit classes modulo `3 ^ K`!) infinitely
  often (`N ≤ n`), using `oddCount` parity normalization and `two_primitive_root_pow3`.
- **Residue-Blindness Meta-Barrier**: `ExceptionalSet` (if nonempty) and `ComponentOfOne` have
  the exact same `2 ^ k * 3 ^ K` congruence profile, so any property `Φ : (Nat → Prop) → Prop`
  depending solely on `HasPow2Pow3Profile` (or on `2 ^ k` and unit `3 ^ K` residue classes) and
  holding on `ComponentOfOne` also holds on any nonempty `ExceptionalSet`.
-/

/-! ## Definitions & Basic Helpers -/

/-- A predicate on `Nat` is component-closed if it consists of positive integers and is closed
under `T`, `2 * n`, and the odd predecessor `(2 * n - 1) / 3` when `n % 3 = 2`. -/
def ComponentClosed (S : Nat → Prop) : Prop :=
  (∀ n : Nat, S n → 1 ≤ n) ∧
  (∀ n : Nat, S n → S (T n)) ∧
  (∀ n : Nat, S n → S (2 * n)) ∧
  (∀ n : Nat, S n → n % 3 = 2 → S ((2 * n - 1) / 3))

/-- The Collatz component of `1`: positive integers reaching `1` under `iterT`. -/
def ComponentOfOne (n : Nat) : Prop :=
  1 ≤ n ∧ ReachesOne n

/-- `S` intersects the residue class `r (mod M)`. -/
def HasResidueClass (S : Nat → Prop) (M r : Nat) : Prop :=
  ∃ n : Nat, S n ∧ n % M = r % M

/-- `S` intersects the joint residue class `r (mod 2^k * 3^K)`. -/
def HasPow2Pow3Profile (S : Nat → Prop) (k K r : Nat) : Prop :=
  ∃ n : Nat, S n ∧ n % (2 ^ k * 3 ^ K) = r % (2 ^ k * 3 ^ K)

private theorem lt_pow2' (k : Nat) : k < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

private theorem pow2_mod3_ne_zero' (k : Nat) : 2 ^ k % 3 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

private theorem pow_mod_eq_one' {a m : Nat} (hm : 1 < m) (ha : a % m = 1) (t : Nat) :
    a ^ t % m = 1 := by
  induction t with
  | zero => exact Nat.mod_eq_of_lt hm
  | succ t ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih, ha, Nat.one_mul, Nat.mod_eq_of_lt hm]

private theorem dvd_sub_of_mod_eq' {a b M : Nat} (hM : 0 < M) (ha : a ≤ b)
    (hmod : a % M = b % M) : M ∣ b - a := by
  have ha_eq : a = M * (a / M) + a % M := by
    simpa [Nat.mul_comm] using (Nat.div_add_mod a M).symm
  have hb_eq : b = M * (b / M) + b % M := by
    simpa [Nat.mul_comm] using (Nat.div_add_mod b M).symm
  have hdiv_le : a / M ≤ b / M := by
    have hmul_le : M * (a / M) ≤ M * (b / M) := by omega
    exact Nat.le_of_mul_le_mul_left hmul_le hM
  refine ⟨b / M - a / M, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

private theorem pow3_dvd_of_dvd_mul_coprime3' {q : Nat} (hq : q % 3 ≠ 0) :
    ∀ (v y : Nat), 3 ^ v ∣ y * q → 3 ^ v ∣ y := by
  intro v
  induction v with
  | zero => intro y _; exact Nat.one_dvd y
  | succ v ih =>
    intro y h
    have hy3 : y % 3 = 0 := by
      rcases h with ⟨k, hk⟩
      have h0 : (y * q) % 3 = 0 := by
        rw [hk, Nat.pow_succ]
        have : 3 ^ v * 3 * k = 3 * (3 ^ v * k) := by ac_rfl
        rw [this]; omega
      have hmod : (y * q) % 3 = ((y % 3) * (q % 3)) % 3 := Nat.mul_mod y q 3
      have hqc : q % 3 = 1 ∨ q % 3 = 2 := by omega
      rcases hqc with h1 | h2
      · rw [h1] at hmod; omega
      · rw [h2] at hmod; omega
    have hy_eq : y = 3 * (y / 3) := by omega
    have hnext : 3 ^ v ∣ (y / 3) * q := by
      rcases h with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [hy_eq, Nat.pow_succ] at hk
      have hL : 3 * (y / 3) * q = 3 * ((y / 3) * q) := by ac_rfl
      have hR : 3 ^ v * 3 * k = 3 * (3 ^ v * k) := by ac_rfl
      rw [hL, hR] at hk
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hk
    rcases ih (y / 3) hnext with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [hy_eq, ht, Nat.pow_succ]
    ac_rfl

private theorem pow2_mul_pow3_dvd_of_dvd_and_dvd :
    ∀ k K d : Nat, 2 ^ k ∣ d → 3 ^ K ∣ d → 2 ^ k * 3 ^ K ∣ d := by
  intro k
  induction k with
  | zero =>
    intro K d _ h3
    simpa using h3
  | succ k ih =>
    intro K d h2 h3
    have h2_even : d % 2 = 0 := by
      rcases h2 with ⟨q, hq⟩
      have h1 : d = 2 * (2 ^ k * q) := by
        rw [hq, Nat.pow_succ]
        ac_rfl
      rw [h1]
      omega
    have hd_eq : d = (d / 2) * 2 := by omega
    have h2_half : 2 ^ k ∣ d / 2 := by
      rcases h2 with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      rw [Nat.pow_succ] at hq
      have h2d : 2 * (d / 2) = d := by omega
      have h1 : 2 * (d / 2) = 2 * (2 ^ k * q) := by
        rw [h2d, hq]
        ac_rfl
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h1
    have h3_half : 3 ^ K ∣ d / 2 := by
      rw [hd_eq] at h3
      exact pow3_dvd_of_dvd_mul_coprime3' (by decide : 2 % 3 ≠ 0) K (d / 2) h3
    rcases ih K (d / 2) h2_half h3_half with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    rw [Nat.pow_succ]
    have h_assoc : 2 ^ k * 2 * 3 ^ K * q = (2 ^ k * 3 ^ K * q) * 2 := by ac_rfl
    rw [h_assoc, ← hq]
    exact hd_eq

private theorem oddCount_pow2 (k : Nat) : oddCount (k + 1) (2 ^ k) = 1 := by
  induction k with
  | zero => simp [oddCount, parity, iterT]
  | succ k ih =>
    rw [oddCount_succ_left]
    have hpar : 2 ^ (k + 1) % 2 = 0 := by
      rw [Nat.pow_succ]
      omega
    have hT : T (2 ^ (k + 1)) = 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]
      exact T_even (2 ^ k)
    rw [hpar, hT, ih]

/-! ## Core Component Lemmas & Instances -/

theorem componentClosed_iff_T {S : Nat → Prop} (hS : ComponentClosed S)
    {n : Nat} (_hn : 1 ≤ n) : S n ↔ S (T n) := by
  constructor
  · exact hS.2.1 n
  · intro hTn
    by_cases hev : n % 2 = 0
    · have hTeq : T n = n / 2 := by
        unfold T
        simp [hev]
      have hmul : 2 * T n = n := by rw [hTeq]; omega
      rw [← hmul]
      exact hS.2.2.1 (T n) hTn
    · have hodd : n % 2 = 1 := by omega
      have hdecomp : n = 2 * (n / 2) + 1 := by omega
      have hTeq : T n = 3 * (n / 2) + 2 := by
        unfold T
        have hne : n % 2 ≠ 0 := by omega
        simp [hne]
        omega
      have hmod3 : T n % 3 = 2 := by omega
      have hpred : (2 * T n - 1) / 3 = n := by omega
      rw [← hpred]
      exact hS.2.2.2 (T n) hTn hmod3

theorem componentClosed_iterT_iff {S : Nat → Prop} (hS : ComponentClosed S)
    (k : Nat) {n : Nat} (hn : 1 ≤ n) : S n ↔ S (iterT k n) := by
  induction k generalizing n with
  | zero => simp [iterT]
  | succ k ih =>
    rw [iterT]
    exact (componentClosed_iff_T hS hn).trans (ih (T_pos hn))

theorem componentClosed_exceptionalSet : ComponentClosed ExceptionalSet := by
  refine ⟨fun _ h => h.1, ?_, ?_, ?_⟩
  · intro n hn
    exact (exceptionalSet_T_iff hn.1).mp hn
  · intro n hn
    exact exceptionalSet_two_mul hn
  · intro n hn hmod
    exact exceptionalSet_pred_odd hmod hn

theorem componentClosed_componentOfOne : ComponentClosed ComponentOfOne := by
  refine ⟨fun _ h => h.1, ?_, ?_, ?_⟩
  · rintro n ⟨hn, hr⟩
    exact ⟨T_pos hn, (reachesOne_iff_T n).mp hr⟩
  · rintro n ⟨hn, hr⟩
    refine ⟨by omega, (reachesOne_iff_T (2 * n)).mpr ?_⟩
    rw [T_even]
    exact hr
  · rintro n ⟨hn, hr⟩ hmod
    let q := (2 * n - 1) / 3
    have h3q : 3 * q = 2 * n - 1 := by dsimp only [q]; omega
    have hq_pos : 1 ≤ q := by dsimp only [q]; omega
    have hq_odd : q % 2 = 1 := by omega
    have hTq : T q = n := by
      unfold T
      have hne : q % 2 ≠ 0 := by omega
      simp [hne]
      omega
    refine ⟨hq_pos, (reachesOne_iff_T q).mpr ?_⟩
    rw [hTq]
    exact hr

theorem componentOfOne_nonempty : ∃ n : Nat, ComponentOfOne n :=
  ⟨1, Nat.le_refl 1, 0, rfl⟩

private theorem componentClosed_pow2_mul {S : Nat → Prop} (hS : ComponentClosed S)
    {n : Nat} (j : Nat) (hn : S n) : S (2 ^ j * n) := by
  induction j with
  | zero => simpa using hn
  | succ j ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc]
    exact hS.2.2.1 (2 ^ j * n) ih

private theorem componentClosed_exists_coprime3 {S : Nat → Prop}
    (hS : ComponentClosed S) (hSne : ∃ n : Nat, S n) :
    ∃ a : Nat, S a ∧ a % 3 ≠ 0 := by
  have h_odd : ∀ n : Nat, S n → ∃ m : Nat, S m ∧ m % 2 = 1 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases hpar : n % 2 = 1
      · exact ⟨n, hn, hpar⟩
      · have hn_pos : 1 ≤ n := hS.1 n hn
        have hn_even : n % 2 = 0 := by omega
        have hlt : n / 2 < n := by omega
        have hTeq : T n = n / 2 := by
          unfold T
          simp [hn_even]
        have hST : S (n / 2) := by
          rw [← hTeq]
          exact hS.2.1 n hn
        exact ih (n / 2) hlt hST
  obtain ⟨n₀, hn₀⟩ := hSne
  obtain ⟨m, hmS, hm_odd⟩ := h_odd n₀ hn₀
  exact ⟨T m, hS.2.1 m hmS, T_mod3_ne_zero_of_odd hm_odd⟩

/-! ## Generalized Congruence Density & CRT Joint Modulus `2^k * 3^K` -/

theorem componentClosed_pow3_unit_dense {S : Nat → Prop}
    (hS : ComponentClosed S) (hSne : ∃ n : Nat, S n) :
    ∀ K u N : Nat, u % 3 ≠ 0 → ∃ n : Nat, N ≤ n ∧ S n ∧ n % 3 ^ K = u % 3 ^ K := by
  obtain ⟨a, haS, ha3⟩ := componentClosed_exists_coprime3 hS hSne
  have ha_pos : 1 ≤ a := hS.1 a haS
  intro K u N hu
  cases K with
  | zero =>
    refine ⟨2 ^ N * a, ?_, componentClosed_pow2_mul hS N haS, ?_⟩
    · have hN : N < 2 ^ N := lt_pow2' N
      have ha_le : 2 ^ N ≤ 2 ^ N * a := Nat.le_mul_of_pos_right _ ha_pos
      omega
    · simp [Nat.pow_zero, Nat.mod_one]
  | succ K' =>
    let K := K' + 1
    let P := 2 * 3 ^ K'
    have hP_ge2 : 2 ≤ P := by
      have : 1 ≤ 3 ^ K' := Nat.pow_pos (by decide)
      dsimp only [P]; omega
    have h3K_gt1 : 1 < 3 ^ K := by
      have : 1 ≤ 3 ^ K' := Nat.pow_pos (by decide)
      change 1 < 3 ^ (K' + 1)
      rw [Nat.pow_succ]
      omega
    have hlte : 3 ^ K ∣ 2 ^ P - 1 :=
      (lte_3_pow2_even_iff K' (3 ^ K') (Nat.pow_pos (by decide))).mpr (Nat.dvd_refl _)
    have h2P_mod : 2 ^ P % 3 ^ K = 1 := by
      rcases hlte with ⟨q, hq⟩
      have hpos : 1 ≤ 2 ^ P := Nat.pow_pos (by decide)
      have h2P : 2 ^ P = 3 ^ K * q + 1 := by omega
      rw [h2P, Nat.mul_add_mod, Nat.mod_eq_of_lt h3K_gt1]
    obtain ⟨j₁, hj₁_lt, hj₁_mod⟩ := two_primitive_root_pow3 K (by omega) a ha3
    obtain ⟨j₂, hj₂_lt, hj₂_mod⟩ := two_primitive_root_pow3 K (by omega) u hu
    have hj₁_ltP : j₁ < P := by simpa [K, P] using hj₁_lt
    have hj₂_ltP : j₂ < P := by simpa [K, P] using hj₂_lt
    let t := N + 1
    let j := t * P + j₂ - j₁
    have hj₁_le_tP : j₁ ≤ t * P := by
      have h1 : P ≤ t * P := Nat.le_mul_of_pos_left P (by omega)
      omega
    have hj_add : j + j₁ = t * P + j₂ := by
      dsimp only [j]; omega
    have hN_le_j : N ≤ j := by
      have h1 : N * P ≤ t * P - P := by
        dsimp only [t]
        rw [Nat.succ_mul]
        omega
      have h2 : N * 2 ≤ N * P := Nat.mul_le_mul_left N hP_ge2
      dsimp only [j]
      omega
    let n := 2 ^ j * a
    refine ⟨n, ?_, componentClosed_pow2_mul hS j haS, ?_⟩
    · have hj_lt_pow : j < 2 ^ j := lt_pow2' j
      have hpow_le : 2 ^ j ≤ 2 ^ j * a := Nat.le_mul_of_pos_right _ ha_pos
      dsimp only [n]
      omega
    · have hmod_mul : n % 3 ^ K = ((2 ^ j % 3 ^ K) * (a % 3 ^ K)) % 3 ^ K :=
        Nat.mul_mod (2 ^ j) a (3 ^ K)
      rw [hmod_mul, ← hj₁_mod, ← Nat.mul_mod, ← Nat.pow_add, hj_add, Nat.pow_add,
          Nat.mul_comm t P, Nat.pow_mul]
      rw [Nat.mul_mod, pow_mod_eq_one' h3K_gt1 h2P_mod t, Nat.one_mul, Nat.mod_mod, hj₂_mod]

theorem componentClosed_pow2_dense {S : Nat → Prop}
    (hS : ComponentClosed S) (hSne : ∃ n : Nat, S n) :
    ∀ k r N : Nat, ∃ n : Nat, N ≤ n ∧ S n ∧ n % 2 ^ k = r % 2 ^ k := by
  intro k r N
  let r₀ := r % 2 ^ k
  let x₀ := iterT k r₀
  let S' := oddCount k r₀
  by_cases hS0 : S' = 0
  · obtain ⟨a, haS, _⟩ := componentClosed_exists_coprime3 hS hSne
    have ha_pos : 1 ≤ a := hS.1 a haS
    have hdvd : 2 ^ k ∣ r₀ := oddCount_eq_zero_imp_pow2_dvd k r₀ hS0
    have hr₀_lt : r₀ < 2 ^ k := Nat.mod_lt r (Nat.pow_pos (by decide))
    have hr₀_zero : r₀ = 0 := by
      rcases hdvd with ⟨q, hq⟩
      cases q with
      | zero => simpa using hq
      | succ q' =>
        have : 2 ^ k ≤ 2 ^ k * (q' + 1) := Nat.le_mul_of_pos_right _ (by omega)
        omega
    let y := 2 ^ N * a
    have hyS : S y := componentClosed_pow2_mul hS N haS
    let n := 2 ^ k * y
    refine ⟨n, ?_, componentClosed_pow2_mul hS k hyS, ?_⟩
    · have hN : N < 2 ^ N := lt_pow2' N
      have hy_ge : N ≤ y := by
        have : 2 ^ N ≤ 2 ^ N * a := Nat.le_mul_of_pos_right _ ha_pos
        dsimp only [y]; omega
      have h2k_pos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
      have hn_ge : y ≤ n := Nat.le_mul_of_pos_left y h2k_pos
      omega
    · have hr_mod : r % 2 ^ k = 0 := hr₀_zero
      rw [hr_mod]
      exact Nat.mul_mod_right (2 ^ k) y
  · have hS_pos : 1 ≤ S' := by omega
    have hx₀3 : x₀ % 3 ≠ 0 := iterT_mod3_ne_zero_of_oddCount_pos k r₀ hS_pos
    let B := x₀ + (N + 1) * 3 ^ S'
    obtain ⟨y, hy_ge, hyS, hy_mod⟩ := componentClosed_pow3_unit_dense hS hSne S' x₀ B hx₀3
    have hx₀_le_y : x₀ ≤ y := by dsimp only [B] at hy_ge; omega
    have hdvd : 3 ^ S' ∣ y - x₀ :=
      dvd_sub_of_mod_eq' (Nat.pow_pos (by decide)) hx₀_le_y hy_mod.symm
    let m := (y - x₀) / 3 ^ S'
    have hmul_eq : m * 3 ^ S' = y - x₀ := Nat.div_mul_cancel hdvd
    have hm_ge : N + 1 ≤ m := by
      have hmul_le : 3 ^ S' * (N + 1) ≤ 3 ^ S' * m := by
        rw [Nat.mul_comm (3 ^ S') (N + 1), Nat.mul_comm (3 ^ S') m, hmul_eq]
        dsimp only [B] at hy_ge
        omega
      exact Nat.le_of_mul_le_mul_left hmul_le (Nat.pow_pos (by decide))
    let n := r₀ + m * 2 ^ k
    have h2k_pos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
    have hm_le : m ≤ m * 2 ^ k := Nat.le_mul_of_pos_right m h2k_pos
    have hn_ge : N ≤ n := by dsimp only [n]; omega
    have hn_pos : 1 ≤ n := by dsimp only [n]; omega
    have hiter : iterT k n = y := by
      have hid := (iterT_add_mul_pow2 k m r₀).2
      dsimp only [n]
      rw [hid]
      change x₀ + m * 3 ^ S' = y
      rw [hmul_eq]
      omega
    have hnS : S n := (componentClosed_iterT_iff hS k hn_pos).mpr (by rw [hiter]; exact hyS)
    refine ⟨n, hn_ge, hnS, ?_⟩
    dsimp only [n, r₀]
    rw [Nat.add_mul_mod_self_right, Nat.mod_mod]

private theorem mod_eq_of_add_mul_mod_mul {x₀ m m₀ A B : Nat}
    (hA : 0 < A) (hB : 0 < B)
    (heq : (x₀ + m * A) % (B * A) = (x₀ + m₀ * A) % (B * A)) :
    m % B = m₀ % B := by
  have hBA : 0 < B * A := Nat.mul_pos hB hA
  by_cases hle : m ≤ m₀
  · have hleA : m * A ≤ m₀ * A := Nat.mul_le_mul_right A hle
    have hdvd : B * A ∣ (x₀ + m₀ * A) - (x₀ + m * A) :=
      dvd_sub_of_mod_eq' hBA (by omega) heq
    have hsub : (x₀ + m₀ * A) - (x₀ + m * A) = (m₀ - m) * A := by
      rw [Nat.mul_sub_right_distrib]
      omega
    rw [hsub] at hdvd
    rcases hdvd with ⟨q, hq⟩
    have hq' : (m₀ - m) * A = (B * q) * A := by
      rw [hq]
      ac_rfl
    have hdiv : m₀ - m = B * q := Nat.eq_of_mul_eq_mul_right hA hq'
    have hm₀_eq : m₀ = m + B * q := by omega
    rw [hm₀_eq, Nat.add_mul_mod_self_left]
  · have hle' : m₀ ≤ m := by omega
    have hleA : m₀ * A ≤ m * A := Nat.mul_le_mul_right A hle'
    have hdvd : B * A ∣ (x₀ + m * A) - (x₀ + m₀ * A) :=
      dvd_sub_of_mod_eq' hBA (by omega) heq.symm
    have hsub : (x₀ + m * A) - (x₀ + m₀ * A) = (m - m₀) * A := by
      rw [Nat.mul_sub_right_distrib]
      omega
    rw [hsub] at hdvd
    rcases hdvd with ⟨q, hq⟩
    have hq' : (m - m₀) * A = (B * q) * A := by
      rw [hq]
      ac_rfl
    have hdiv : m - m₀ = B * q := Nat.eq_of_mul_eq_mul_right hA hq'
    have hm_eq : m = m₀ + B * q := by omega
    rw [hm_eq, Nat.add_mul_mod_self_left]

private theorem componentClosed_joint_congruence_normalized
    {S : Nat → Prop} (hS : ComponentClosed S) (hSne : ∃ n : Nat, S n)
    (k' K r' u N : Nat) (hS'_pos : 1 ≤ oddCount k' r') :
    ∃ n : Nat, N ≤ n ∧ S n ∧ n % 2 ^ k' = r' % 2 ^ k' ∧ n % 3 ^ K = u % 3 ^ K := by
  let S' := oddCount k' r'
  let x₀ := iterT k' r'
  have hx₀3 : x₀ % 3 ≠ 0 := iterT_mod3_ne_zero_of_oddCount_pos k' r' hS'_pos
  cases K with
  | zero =>
    let B := x₀ + (N + 1) * 3 ^ S'
    obtain ⟨y, hy_ge, hyS, hy_mod⟩ := componentClosed_pow3_unit_dense hS hSne S' x₀ B hx₀3
    have hx₀_le_y : x₀ ≤ y := by dsimp only [B] at hy_ge; omega
    have hdvd : 3 ^ S' ∣ y - x₀ :=
      dvd_sub_of_mod_eq' (Nat.pow_pos (by decide)) hx₀_le_y hy_mod.symm
    let m := (y - x₀) / 3 ^ S'
    have hmul_eq : m * 3 ^ S' = y - x₀ := Nat.div_mul_cancel hdvd
    have hm_ge : N + 1 ≤ m := by
      have hmul_le : 3 ^ S' * (N + 1) ≤ 3 ^ S' * m := by
        rw [Nat.mul_comm (3 ^ S') (N + 1), Nat.mul_comm (3 ^ S') m, hmul_eq]
        dsimp only [B] at hy_ge
        omega
      exact Nat.le_of_mul_le_mul_left hmul_le (Nat.pow_pos (by decide))
    let n := r' + m * 2 ^ k'
    have h2k_pos : 1 ≤ 2 ^ k' := Nat.pow_pos (by decide)
    have hm_le : m ≤ m * 2 ^ k' := Nat.le_mul_of_pos_right m h2k_pos
    have hn_ge : N ≤ n := by dsimp only [n]; omega
    have hn_pos : 1 ≤ n := by dsimp only [n]; omega
    have hiter : iterT k' n = y := by
      have hid := (iterT_add_mul_pow2 k' m r').2
      dsimp only [n]
      rw [hid]
      change x₀ + m * 3 ^ S' = y
      rw [hmul_eq]
      omega
    have hnS : S n := (componentClosed_iterT_iff hS k' hn_pos).mpr (by rw [hiter]; exact hyS)
    refine ⟨n, hn_ge, hnS, ?_, ?_⟩
    · dsimp only [n]; rw [Nat.add_mul_mod_self_right]
    · simp [Nat.pow_zero, Nat.mod_one]
  | succ K' =>
    let K := K' + 1
    let P := 2 * 3 ^ K'
    have hP_pos : 1 ≤ P := by
      have : 1 ≤ 3 ^ K' := Nat.pow_pos (by decide)
      dsimp only [P]; omega
    have h3K_pos : 0 < 3 ^ K := Nat.pow_pos (by decide)
    have h3K_gt1 : 1 < 3 ^ K := by
      have : 1 ≤ 3 ^ K' := Nat.pow_pos (by decide)
      change 1 < 3 ^ (K' + 1)
      rw [Nat.pow_succ]
      omega
    have hlte : 3 ^ K ∣ 2 ^ P - 1 :=
      (lte_3_pow2_even_iff K' (3 ^ K') (Nat.pow_pos (by decide))).mpr (Nat.dvd_refl _)
    have h2P_mod : 2 ^ P % 3 ^ K = 1 := by
      rcases hlte with ⟨q, hq⟩
      have hpos : 1 ≤ 2 ^ P := Nat.pow_pos (by decide)
      have h2P : 2 ^ P = 3 ^ K * q + 1 := by omega
      rw [h2P, Nat.mul_add_mod, Nat.mod_eq_of_lt h3K_gt1]
    let t := k' + 1
    have hk_le_tP : k' ≤ t * P := by
      have ht_le : t ≤ t * P := Nat.le_mul_of_pos_right t hP_pos
      dsimp only [t] at *
      omega
    let inv2k := 2 ^ (t * P - k')
    have hinv_mod : (inv2k * 2 ^ k') % 3 ^ K = 1 := by
      have hexp : t * P - k' + k' = t * P := Nat.sub_add_cancel hk_le_tP
      dsimp only [inv2k]
      rw [← Nat.pow_add, hexp, Nat.mul_comm t P, Nat.pow_mul]
      exact pow_mod_eq_one' h3K_gt1 h2P_mod t
    let d := u % 3 ^ K + 3 ^ K - r' % 3 ^ K
    have hr_lt : r' % 3 ^ K < 3 ^ K := Nat.mod_lt r' h3K_pos
    have hd_add : r' % 3 ^ K + d = u % 3 ^ K + 3 ^ K := by
      dsimp only [d]; omega
    let m₀ := (d * inv2k) % 3 ^ K
    have hm₀_mod : (r' + m₀ * 2 ^ k') % 3 ^ K = u % 3 ^ K := by
      have hstep1 : (m₀ * 2 ^ k') % 3 ^ K = d % 3 ^ K := by
        dsimp only [m₀]
        rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod d (inv2k * 2 ^ k') (3 ^ K),
            hinv_mod, Nat.mul_one, Nat.mod_mod]
      rw [Nat.add_mod, hstep1, Nat.add_mod_mod, hd_add, Nat.add_mod_right, Nat.mod_mod]
    let v := x₀ + m₀ * 3 ^ S'
    have hv3 : v % 3 ≠ 0 := by
      have h3_dvd : 3 ∣ 3 ^ S' := by
        refine ⟨3 ^ (S' - 1), ?_⟩
        cases hS'_eq : S' with
        | zero => omega
        | succ s => simp [Nat.pow_succ, Nat.mul_comm]
      rcases h3_dvd with ⟨q, hq⟩
      have hv_eq : v = x₀ + (m₀ * q) * 3 := by
        dsimp only [v]
        rw [hq]
        ac_rfl
      rw [hv_eq, Nat.add_mul_mod_self_right]
      exact hx₀3
    let B := x₀ + (N + 1) * 3 ^ S'
    obtain ⟨y, hy_ge, hyS, hy_mod⟩ := componentClosed_pow3_unit_dense hS hSne (K + S') v B hv3
    have h3S_dvd_3KS : 3 ^ S' ∣ 3 ^ (K + S') := by
      refine ⟨3 ^ K, ?_⟩
      rw [Nat.pow_add, Nat.mul_comm]
    have hy_mod_S : y % 3 ^ S' = v % 3 ^ S' := by
      have h1 := Nat.mod_mod_of_dvd y h3S_dvd_3KS
      have h2 := Nat.mod_mod_of_dvd v h3S_dvd_3KS
      rw [← h1, ← h2, hy_mod]
    have hv_mod_S : v % 3 ^ S' = x₀ % 3 ^ S' := by
      dsimp only [v]
      exact Nat.add_mul_mod_self_right x₀ m₀ (3 ^ S')
    have hx₀_le_y : x₀ ≤ y := by dsimp only [B] at hy_ge; omega
    have hdvd_y : 3 ^ S' ∣ y - x₀ :=
      dvd_sub_of_mod_eq' (Nat.pow_pos (by decide)) hx₀_le_y (by rw [hy_mod_S, hv_mod_S])
    let m := (y - x₀) / 3 ^ S'
    have hmul_eq : m * 3 ^ S' = y - x₀ := Nat.div_mul_cancel hdvd_y
    have hy_eq : y = x₀ + m * 3 ^ S' := by omega
    have hm_ge : N + 1 ≤ m := by
      have hmul_le : 3 ^ S' * (N + 1) ≤ 3 ^ S' * m := by
        rw [Nat.mul_comm (3 ^ S') (N + 1), Nat.mul_comm (3 ^ S') m, hmul_eq]
        dsimp only [B] at hy_ge
        omega
      exact Nat.le_of_mul_le_mul_left hmul_le (Nat.pow_pos (by decide))
    have hm_mod : m % 3 ^ K = m₀ % 3 ^ K := by
      rw [hy_eq, Nat.pow_add] at hy_mod
      exact mod_eq_of_add_mul_mod_mul (Nat.pow_pos (by decide)) h3K_pos hy_mod
    let n := r' + m * 2 ^ k'
    have h2k_pos : 1 ≤ 2 ^ k' := Nat.pow_pos (by decide)
    have hm_le : m ≤ m * 2 ^ k' := Nat.le_mul_of_pos_right m h2k_pos
    have hn_ge : N ≤ n := by dsimp only [n]; omega
    have hn_pos : 1 ≤ n := by dsimp only [n]; omega
    have hiter : iterT k' n = y := by
      have hid := (iterT_add_mul_pow2 k' m r').2
      dsimp only [n]
      rw [hid]
      exact hy_eq.symm
    have hnS : S n := (componentClosed_iterT_iff hS k' hn_pos).mpr (by rw [hiter]; exact hyS)
    refine ⟨n, hn_ge, hnS, ?_, ?_⟩
    · dsimp only [n]; rw [Nat.add_mul_mod_self_right]
    · dsimp only [n]
      rw [Nat.add_mod, Nat.mul_mod m (2 ^ k') (3 ^ K), hm_mod, ← Nat.mul_mod m₀ (2 ^ k') (3 ^ K),
          ← Nat.add_mod, hm₀_mod]

theorem componentClosed_joint_congruence_dense {S : Nat → Prop}
    (hS : ComponentClosed S) (hSne : ∃ n : Nat, S n) :
    ∀ k K r u N : Nat, ∃ n : Nat, N ≤ n ∧ S n ∧ n % 2 ^ k = r % 2 ^ k ∧ n % 3 ^ K = u % 3 ^ K := by
  intro k K r u N
  let r₀ := r % 2 ^ k
  by_cases hS0 : oddCount k r₀ = 0
  · have hdvd : 2 ^ k ∣ r₀ := oddCount_eq_zero_imp_pow2_dvd k r₀ hS0
    have hr₀_lt : r₀ < 2 ^ k := Nat.mod_lt r (Nat.pow_pos (by decide))
    have hr₀_zero : r₀ = 0 := by
      rcases hdvd with ⟨q, hq⟩
      cases q with
      | zero => simpa using hq
      | succ q' =>
        have : 2 ^ k ≤ 2 ^ k * (q' + 1) := Nat.le_mul_of_pos_right _ (by omega)
        omega
    have hodd_pow : 1 ≤ oddCount (k + 1) (2 ^ k) := by
      rw [oddCount_pow2]
      exact Nat.le_refl 1
    obtain ⟨n, hn_ge, hnS, hn2, hn3⟩ :=
      componentClosed_joint_congruence_normalized hS hSne (k + 1) K (2 ^ k) u N hodd_pow
    refine ⟨n, hn_ge, hnS, ?_, hn3⟩
    have hdvd2 : 2 ^ k ∣ 2 ^ (k + 1) := ⟨2, Nat.pow_succ 2 k⟩
    have hn_mod_k : n % 2 ^ k = (2 ^ k) % 2 ^ k := by
      have h1 := Nat.mod_mod_of_dvd n hdvd2
      have h2 := Nat.mod_mod_of_dvd (2 ^ k) hdvd2
      rw [← h1, ← h2, hn2]
    rw [hn_mod_k, Nat.mod_self]
    exact hr₀_zero.symm
  · have hS'_pos : 1 ≤ oddCount k r₀ := by omega
    obtain ⟨n, hn_ge, hnS, hn2, hn3⟩ :=
      componentClosed_joint_congruence_normalized hS hSne k K r₀ u N hS'_pos
    refine ⟨n, hn_ge, hnS, ?_, hn3⟩
    dsimp only [r₀] at hn2
    rw [hn2, Nat.mod_mod]

theorem componentClosed_mod_pow2_mul_pow3_dense {S : Nat → Prop}
    (hS : ComponentClosed S) (hSne : ∃ n : Nat, S n) :
    ∀ k K target N : Nat,
      ∃ n : Nat, N ≤ n ∧ S n ∧ n % (2 ^ k * 3 ^ K) = target % (2 ^ k * 3 ^ K) := by
  intro k K target N
  obtain ⟨n, hn_ge, hnS, hn2, hn3⟩ :=
    componentClosed_joint_congruence_dense hS hSne k K target target (max N target)
  have hN_le : N ≤ n := Nat.le_trans (Nat.le_max_left N target) hn_ge
  have ht_le : target ≤ n := Nat.le_trans (Nat.le_max_right N target) hn_ge
  have hdvd2 : 2 ^ k ∣ n - target :=
    dvd_sub_of_mod_eq' (Nat.pow_pos (by decide)) ht_le hn2.symm
  have hdvd3 : 3 ^ K ∣ n - target :=
    dvd_sub_of_mod_eq' (Nat.pow_pos (by decide)) ht_le hn3.symm
  have hdvd_prod : 2 ^ k * 3 ^ K ∣ n - target :=
    pow2_mul_pow3_dvd_of_dvd_and_dvd k K (n - target) hdvd2 hdvd3
  rcases hdvd_prod with ⟨q, hq⟩
  have hn_eq : n = target + q * (2 ^ k * 3 ^ K) := by
    rw [Nat.mul_comm] at hq
    omega
  refine ⟨n, hN_le, hnS, ?_⟩
  rw [hn_eq, Nat.add_mul_mod_self_right]

/-! ## Residue-Blindness Meta-Theorems -/

theorem exceptionalSet_and_componentOfOne_same_congruence_profile
    (hE : ∃ n : Nat, ExceptionalSet n) :
    (∀ k K target N : Nat,
      (∃ n : Nat, N ≤ n ∧ ExceptionalSet n ∧ n % (2 ^ k * 3 ^ K) = target % (2 ^ k * 3 ^ K)) ∧
      (∃ n : Nat, N ≤ n ∧ ComponentOfOne n ∧ n % (2 ^ k * 3 ^ K) = target % (2 ^ k * 3 ^ K))) ∧
    (∀ k r N : Nat,
      (∃ n : Nat, N ≤ n ∧ ExceptionalSet n ∧ n % 2 ^ k = r % 2 ^ k) ∧
      (∃ n : Nat, N ≤ n ∧ ComponentOfOne n ∧ n % 2 ^ k = r % 2 ^ k)) ∧
    (∀ K u N : Nat, u % 3 ≠ 0 →
      (∃ n : Nat, N ≤ n ∧ ExceptionalSet n ∧ n % 3 ^ K = u % 3 ^ K) ∧
      (∃ n : Nat, N ≤ n ∧ ComponentOfOne n ∧ n % 3 ^ K = u % 3 ^ K)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k K target N
    exact ⟨componentClosed_mod_pow2_mul_pow3_dense componentClosed_exceptionalSet hE k K target N,
           componentClosed_mod_pow2_mul_pow3_dense componentClosed_componentOfOne componentOfOne_nonempty k K target N⟩
  · intro k r N
    exact ⟨componentClosed_pow2_dense componentClosed_exceptionalSet hE k r N,
           componentClosed_pow2_dense componentClosed_componentOfOne componentOfOne_nonempty k r N⟩
  · intro K u N hu
    exact ⟨componentClosed_pow3_unit_dense componentClosed_exceptionalSet hE K u N hu,
           componentClosed_pow3_unit_dense componentClosed_componentOfOne componentOfOne_nonempty K u N hu⟩

theorem exceptionalSet_pow2_pow3_profile_iff_componentOfOne
    (hE : ∃ n : Nat, ExceptionalSet n) :
    ∀ k K r : Nat,
      HasPow2Pow3Profile ExceptionalSet k K r ↔ HasPow2Pow3Profile ComponentOfOne k K r := by
  intro k K r
  constructor
  · intro _
    obtain ⟨n, _, hn, hmod⟩ :=
      componentClosed_mod_pow2_mul_pow3_dense componentClosed_componentOfOne componentOfOne_nonempty k K r 0
    exact ⟨n, hn, hmod⟩
  · intro _
    obtain ⟨n, _, hn, hmod⟩ :=
      componentClosed_mod_pow2_mul_pow3_dense componentClosed_exceptionalSet hE k K r 0
    exact ⟨n, hn, hmod⟩

theorem residue_blindness_meta_barrier
    (Φ : (Nat → Prop) → Prop)
    (hInv : ∀ S₁ S₂ : Nat → Prop,
      (∀ k K r : Nat, HasPow2Pow3Profile S₁ k K r ↔ HasPow2Pow3Profile S₂ k K r) →
      Φ S₁ → Φ S₂)
    (hOne : Φ ComponentOfOne) :
    (∃ n : Nat, ExceptionalSet n) → Φ ExceptionalSet := by
  intro hE
  exact hInv ComponentOfOne ExceptionalSet
    (fun k K r => (exceptionalSet_pow2_pow3_profile_iff_componentOfOne hE k K r).symm)
    hOne

theorem residue_blindness_meta_barrier_split
    (Φ : (Nat → Prop) → Prop)
    (hInv : ∀ S₁ S₂ : Nat → Prop,
      (∀ k r : Nat, HasResidueClass S₁ (2 ^ k) r ↔ HasResidueClass S₂ (2 ^ k) r) →
      (∀ K u : Nat, u % 3 ≠ 0 → (HasResidueClass S₁ (3 ^ K) u ↔ HasResidueClass S₂ (3 ^ K) u)) →
      Φ S₁ → Φ S₂)
    (hOne : Φ ComponentOfOne) :
    (∃ n : Nat, ExceptionalSet n) → Φ ExceptionalSet := by
  intro hE
  apply hInv ComponentOfOne ExceptionalSet
  · intro k r
    constructor
    · intro _
      obtain ⟨n, _, hn, hmod⟩ := componentClosed_pow2_dense componentClosed_exceptionalSet hE k r 0
      exact ⟨n, hn, hmod⟩
    · intro _
      obtain ⟨n, _, hn, hmod⟩ := componentClosed_pow2_dense componentClosed_componentOfOne componentOfOne_nonempty k r 0
      exact ⟨n, hn, hmod⟩
  · intro K u hu
    constructor
    · intro _
      obtain ⟨n, _, hn, hmod⟩ := componentClosed_pow3_unit_dense componentClosed_exceptionalSet hE K u 0 hu
      exact ⟨n, hn, hmod⟩
    · intro _
      obtain ⟨n, _, hn, hmod⟩ := componentClosed_pow3_unit_dense componentClosed_componentOfOne componentOfOne_nonempty K u 0 hu
      exact ⟨n, hn, hmod⟩
  · exact hOne

end CollatzResearch
