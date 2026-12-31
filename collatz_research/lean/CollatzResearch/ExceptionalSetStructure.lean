import CollatzResearch.Core
import CollatzResearch.MinimalObstruction
import CollatzResearch.Half1Reduction
import CollatzResearch.WaveCocycleLTE
import CollatzResearch.HalfDecomposition

namespace CollatzResearch

/-!
# Module 80: Exceptional Set Structure (Track A)

Pure-`Init` Lean 4 formalization of the structural properties of any nonempty
Collatz exceptional set `ExceptionalSet n := 1 ≤ n ∧ ¬ ReachesOne n`:
- **A1 (F1 Closure)**: `ExceptionalSet` is closed under `T`, `2 * n`, and `(2 * n - 1) / 3` (when `n % 3 = 2`).
- **A2 (Good Root)**: Any nonempty `ExceptionalSet` contains an aperiodic root `a` with `a % 3 ≠ 0`.
- **A3 (3-adic Unit Density, F3)**: `two_primitive_root_pow3` via `lte_3_pow2_even_iff` + `unitIdx` +
  `pigeonhole_inj_surj`, yielding `exceptionalSet_pow3_unit_dense`.
- **A4 (2-adic Density, F3)**: `exceptionalSet_pow2_dense` via `iterT_add_mul_pow2` and A3.
- **A5 (Non-Isolation Binary Branching Count, F2)**: `branchNode` / `branchList` give `2^L`
  pairwise distinct elements `≤ 22^L * a` in `ExceptionalSet`.
- **Master Theorem**: `exceptional_set_not_isolated`.
-/

/-- The Collatz exceptional set: positive integers whose `T`-orbit never reaches `1`. -/
def ExceptionalSet (n : Nat) : Prop :=
  1 ≤ n ∧ ¬ ReachesOne n

/-! ## Basic Arithmetic & Iteration Helpers -/

private theorem iterT_add (a b n : Nat) : iterT (a + b) n = iterT b (iterT a n) := by
  induction a generalizing n with
  | zero => simp [iterT]
  | succ a ih =>
    rw [Nat.succ_add, iterT, iterT, ih]

private theorem iterT_pow2_mul (j c : Nat) : iterT j (2 ^ j * c) = c := by
  induction j with
  | zero => simp [iterT]
  | succ j ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc, iterT, T_even]
    exact ih

private theorem lt_pow2 (k : Nat) : k < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

private theorem pow2_mod3_ne_zero (k : Nat) : 2 ^ k % 3 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

private theorem pow3_dvd_sub_of_mod_eq {a b K : Nat} (ha : a ≤ b)
    (hmod : a % 3 ^ K = b % 3 ^ K) : 3 ^ K ∣ b - a := by
  have ha_eq : a = 3 ^ K * (a / 3 ^ K) + a % 3 ^ K := by
    simpa [Nat.mul_comm] using (Nat.div_add_mod a (3 ^ K)).symm
  have hb_eq : b = 3 ^ K * (b / 3 ^ K) + b % 3 ^ K := by
    simpa [Nat.mul_comm] using (Nat.div_add_mod b (3 ^ K)).symm
  have hdiv_le : a / 3 ^ K ≤ b / 3 ^ K := by
    have hmul_le : 3 ^ K * (a / 3 ^ K) ≤ 3 ^ K * (b / 3 ^ K) := by omega
    exact Nat.le_of_mul_le_mul_left hmul_le (Nat.pow_pos (by decide))
  refine ⟨b / 3 ^ K - a / 3 ^ K, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

private theorem pow3_dvd_of_dvd_mul_coprime3 {q : Nat} (hq : q % 3 ≠ 0) :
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

/-! ## A1 — Closure (`F1`) -/

theorem reachesOne_iff_T (n : Nat) : ReachesOne n ↔ ReachesOne (T n) := by
  constructor
  · intro h
    simpa [iterT] using reachesOne_iterT (j := 1) h
  · intro h
    exact reachesOne_of_iterT (j := 1) (by simpa [iterT] using h)

theorem not_reachesOne_iff_T {n : Nat} (_hn : 1 ≤ n) : ¬ ReachesOne n ↔ ¬ ReachesOne (T n) :=
  not_congr (reachesOne_iff_T n)

theorem not_reachesOne_two_mul {n : Nat} (h : ¬ ReachesOne n) : ¬ ReachesOne (2 * n) := by
  intro hreach
  have hT : ReachesOne (T (2 * n)) := (reachesOne_iff_T (2 * n)).mp hreach
  rw [T_even] at hT
  exact h hT

theorem not_reachesOne_pred_odd {n : Nat} (hmod : n % 3 = 2) (h : ¬ ReachesOne n) :
    ¬ ReachesOne ((2 * n - 1) / 3) := by
  intro hreach
  let q := (2 * n - 1) / 3
  have h3q : 3 * q = 2 * n - 1 := by dsimp only [q]; omega
  have hq_odd : q % 2 = 1 := by omega
  have hTq : T q = n := by
    unfold T
    have hne : q % 2 ≠ 0 := by omega
    simp [hne]
    omega
  have hn_reach : ReachesOne n := by
    rw [← hTq]
    exact (reachesOne_iff_T q).mp hreach
  exact h hn_reach

theorem exceptionalSet_T_iff {n : Nat} (hn : 1 ≤ n) :
    ExceptionalSet n ↔ ExceptionalSet (T n) := by
  constructor
  · rintro ⟨_, hno⟩
    exact ⟨T_pos hn, (not_reachesOne_iff_T hn).mp hno⟩
  · rintro ⟨_, hno⟩
    exact ⟨hn, (not_reachesOne_iff_T hn).mpr hno⟩

theorem exceptionalSet_two_mul {n : Nat} (h : ExceptionalSet n) :
    ExceptionalSet (2 * n) :=
  ⟨by have := h.1; omega, not_reachesOne_two_mul h.2⟩

theorem exceptionalSet_pred_odd {n : Nat} (hmod : n % 3 = 2) (h : ExceptionalSet n) :
    ExceptionalSet ((2 * n - 1) / 3) :=
  ⟨by have := h.1; omega, not_reachesOne_pred_odd hmod h.2⟩

theorem exceptionalSet_pow2_mul {n : Nat} (j : Nat) (h : ExceptionalSet n) :
    ExceptionalSet (2 ^ j * n) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc]
    exact exceptionalSet_two_mul ih

/-! ## A4 Helper Lemmas (Parity Shift, Mod 3 Non-Vanishing, Zero Odd-Count) -/

theorem oddCount_succ_left (k x : Nat) :
    oddCount (k + 1) x = x % 2 + oddCount k (T x) := by
  induction k generalizing x with
  | zero => simp [oddCount, parity, iterT]
  | succ k ih =>
    have hpar_shift : parity (k + 1) x = parity k (T x) := rfl
    unfold oddCount
    rw [ih x, hpar_shift, Nat.add_assoc]

theorem T_mod3_ne_zero_of_odd {x : Nat} (hx : x % 2 = 1) : T x % 3 ≠ 0 := by
  have hs := step_identity x
  rw [hx, Nat.pow_one] at hs
  omega

theorem T_mod3_ne_zero_of_mod3_ne_zero {x : Nat} (hx : x % 3 ≠ 0) : T x % 3 ≠ 0 := by
  by_cases hev : x % 2 = 0
  · have hs := step_identity x
    simp [hev] at hs
    omega
  · exact T_mod3_ne_zero_of_odd (by omega)

private theorem iterT_mod3_ne_zero_of_mod3_ne_zero (k x : Nat) (hx : x % 3 ≠ 0) :
    iterT k x % 3 ≠ 0 := by
  induction k generalizing x with
  | zero => simpa [iterT] using hx
  | succ k ih =>
    rw [iterT]
    exact ih (T x) (T_mod3_ne_zero_of_mod3_ne_zero hx)

theorem iterT_mod3_ne_zero_of_oddCount_pos (k x : Nat) (hS : 1 ≤ oddCount k x) :
    iterT k x % 3 ≠ 0 := by
  induction k generalizing x with
  | zero => simp [oddCount] at hS
  | succ k ih =>
    rw [iterT]
    rw [oddCount_succ_left] at hS
    by_cases htail : oddCount k (T x) = 0
    · have hx_odd : x % 2 = 1 := by omega
      exact iterT_mod3_ne_zero_of_mod3_ne_zero k (T x) (T_mod3_ne_zero_of_odd hx_odd)
    · exact ih (T x) (by omega)

theorem oddCount_eq_zero_imp_pow2_dvd (k x : Nat) (hS : oddCount k x = 0) :
    2 ^ k ∣ x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [oddCount_succ_left] at hS
    have hx_even : x % 2 = 0 := by omega
    have htail : oddCount k (T x) = 0 := by omega
    have hTx : T x = x / 2 := by
      unfold T
      simp [hx_even]
    rw [hTx] at htail
    rcases ih (x / 2) htail with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hx_eq : x = 2 * (x / 2) := by omega
    rw [hx_eq, hq, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]

/-! ## A2 — Good Root -/

theorem exists_good_root_of_exceptionalSet_nonempty
    (hE : ∃ n : Nat, ExceptionalSet n) :
    ∃ a : Nat, ExceptionalSet a ∧ a % 3 ≠ 0 ∧ ∀ p : Nat, 1 ≤ p → iterT p a ≠ a := by
  have h_odd : ∀ n : Nat, ExceptionalSet n → ∃ m : Nat, ExceptionalSet m ∧ m % 2 = 1 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases hpar : n % 2 = 1
      · exact ⟨n, hn, hpar⟩
      · have hn_even : n % 2 = 0 := by omega
        have hn_ne1 : n ≠ 1 := by
          intro h1
          subst h1
          exact hn.2 ⟨0, rfl⟩
        have hlt : n / 2 < n := by have := hn.1; omega
        have hT_eq : T n = n / 2 := by
          unfold T
          simp [hn_even]
        have hTE : ExceptionalSet (n / 2) := by
          rw [← hT_eq]
          exact (exceptionalSet_T_iff hn.1).mp hn
        exact ih (n / 2) hlt hTE
  obtain ⟨n₀, hn₀⟩ := hE
  obtain ⟨m, hmE, hm_odd⟩ := h_odd n₀ hn₀
  let c := T m
  have hcE : ExceptionalSet c := (exceptionalSet_T_iff hmE.1).mp hmE
  have hc3 : c % 3 ≠ 0 := T_mod3_ne_zero_of_odd hm_odd
  by_cases hper : ∀ p : Nat, 1 ≤ p → iterT p c ≠ c
  · exact ⟨c, hcE, hc3, hper⟩
  · have hex_per : ∃ p : Nat, 1 ≤ p ∧ iterT p c = c := by
      apply Classical.byContradiction
      intro hno
      apply hper
      intro p hp heq
      exact hno ⟨p, hp, heq⟩
    obtain ⟨p, hp_pos, hp_eq⟩ := hex_per
    have hfold : ∀ q r : Nat, iterT (q * p + r) c = iterT r c := by
      intro q
      induction q with
      | zero => intro r; simp
      | succ q ih =>
        intro r
        have hadd : (q + 1) * p + r = p + (q * p + r) := by
          rw [Nat.succ_mul]; omega
        rw [hadd, iterT_add, hp_eq]
        exact ih r
    have hmax_prefix : ∀ L : Nat, ∃ B : Nat, ∀ k : Nat, k < L → iterT k c ≤ B := by
      intro L
      induction L with
      | zero => exact ⟨0, fun _ hk => by omega⟩
      | succ L ih =>
        obtain ⟨B, hB⟩ := ih
        refine ⟨max B (iterT L c), fun k hk => ?_⟩
        by_cases hkL : k = L
        · subst hkL; exact Nat.le_max_right _ _
        · exact Nat.le_trans (hB k (by omega)) (Nat.le_max_left _ _)
    obtain ⟨M, hM⟩ := hmax_prefix p
    have hbound : ∀ k : Nat, iterT k c ≤ M := by
      intro k
      have hk_eq : k = (k / p) * p + k % p := by
        simpa [Nat.mul_comm] using (Nat.div_add_mod k p).symm
      rw [hk_eq, hfold]
      exact hM (k % p) (Nat.mod_lt k (by omega))
    let j := M + 1
    let a := 2 ^ j * c
    have haE : ExceptionalSet a := exceptionalSet_pow2_mul j hcE
    have ha3 : a % 3 ≠ 0 := by
      have h2j := pow2_mod3_ne_zero j
      have hmod : (2 ^ j * c) % 3 = ((2 ^ j % 3) * (c % 3)) % 3 := Nat.mul_mod _ _ 3
      have h1 : 2 ^ j % 3 = 1 ∨ 2 ^ j % 3 = 2 := by omega
      have h2 : c % 3 = 1 ∨ c % 3 = 2 := by omega
      rcases h1 with h1' | h1' <;> rcases h2 with h2' | h2' <;>
        (rw [h1', h2'] at hmod; omega)
    refine ⟨a, haE, ha3, ?_⟩
    intro q hq heq_a
    have hiter_mul : ∀ t : Nat, iterT (t * q) a = a := by
      intro t
      induction t with
      | zero => simp [iterT]
      | succ t ih =>
        rw [Nat.succ_mul, iterT_add, ih, heq_a]
    have hjq : iterT (j * q) a = a := hiter_mul j
    have hj_le_jq : j ≤ j * q := Nat.le_mul_of_pos_right j (by omega)
    have hsplit : j * q = j + (j * q - j) := by omega
    rw [hsplit, iterT_add, iterT_pow2_mul] at hjq
    have hle_M : a ≤ M := by
      rw [← hjq]
      exact hbound (j * q - j)
    have hM_lt_a : M < a := by
      have hj_lt : j < 2 ^ j := lt_pow2 j
      have hpow_le : 2 ^ j ≤ 2 ^ j * c := Nat.le_mul_of_pos_right _ hcE.1
      dsimp only [j, a] at *
      omega
    omega

/-! ## A3 — `two_primitive_root_pow3` & 3-adic Unit Density -/

private theorem pigeonhole_nat (M : Nat) :
    ∀ f : Nat → Nat, (∀ i, i ≤ M → f i < M) →
      ∃ i j, i < j ∧ j ≤ M ∧ f i = f j := by
  induction M with
  | zero =>
    intro f hf
    have := hf 0 (Nat.le_refl 0)
    omega
  | succ M ih =>
    intro f hf
    by_cases hhit : ∃ a, a ≤ M + 1 ∧ f a = M
    · rcases hhit with ⟨a, ha_le, hfa⟩
      by_cases hhit2 : ∃ b, b ≤ M + 1 ∧ b ≠ a ∧ f b = M
      · rcases hhit2 with ⟨b, hb_le, hne, hfb⟩
        by_cases hlt : a < b
        · exact ⟨a, b, hlt, hb_le, by rw [hfa, hfb]⟩
        · exact ⟨b, a, by omega, ha_le, by rw [hfb, hfa]⟩
      · let g : Nat → Nat := fun i => if i < a then f i else f (i + 1)
        have hg : ∀ i, i ≤ M → g i < M := by
          intro i hi
          simp only [g]
          by_cases hia : i < a
          · simp only [hia, ite_true]
            have hlt := hf i (by omega)
            have hne : f i ≠ M := fun heq => hhit2 ⟨i, by omega, by omega, heq⟩
            omega
          · simp only [hia, ite_false]
            have hlt := hf (i + 1) (by omega)
            have hne : f (i + 1) ≠ M := fun heq => hhit2 ⟨i + 1, by omega, by omega, heq⟩
            omega
        obtain ⟨i, j, hij, hj_le, hgeq⟩ := ih g hg
        let pi := if i < a then i else i + 1
        let pj := if j < a then j else j + 1
        refine ⟨pi, pj, ?_, ?_, ?_⟩
        · simp only [pi, pj]
          split <;> split <;> omega
        · simp only [pj]
          split <;> omega
        · simp only [pi, pj]
          by_cases hia : i < a <;> by_cases hja : j < a <;>
            simp [g, hia, hja] at hgeq ⊢ <;> exact hgeq
    · have hf' : ∀ i, i ≤ M → f i < M := by
        intro i hi
        have hlt := hf i (by omega)
        have hne : f i ≠ M := fun heq => hhit ⟨i, by omega, heq⟩
        omega
      obtain ⟨i, j, hij, hj_le, heq⟩ := ih f hf'
      exact ⟨i, j, hij, by omega, heq⟩

private theorem pigeonhole_inj_surj (M : Nat) (hM : 1 ≤ M) (g : Nat → Nat)
    (hbound : ∀ j, j < M → g j < M)
    (hinj : ∀ i j, i < M → j < M → g i = g j → i = j) :
    ∀ y, y < M → ∃ j, j < M ∧ g j = y := by
  intro y hy
  apply Classical.byContradiction
  intro hmiss
  have hne : ∀ j, j < M → g j ≠ y := fun j hj heq => hmiss ⟨j, hj, heq⟩
  cases M with
  | zero => omega
  | succ M' =>
    cases M' with
    | zero =>
      have hg0 := hbound 0 (by omega)
      have hne0 := hne 0 (by omega)
      omega
    | succ M'' =>
      let h : Nat → Nat := fun j => if g j < y then g j else g j - 1
      have hh : ∀ j, j ≤ M'' + 1 → h j < M'' + 1 := by
        intro j hj
        have hlt := hbound j (by omega)
        have hneq := hne j (by omega)
        dsimp only [h]
        split <;> omega
      obtain ⟨i, j, hij, hj_le, heq⟩ := pigeonhole_nat (M'' + 1) h hh
      have hgi_ne : g i ≠ y := hne i (by omega)
      have hgj_ne : g j ≠ y := hne j (by omega)
      have hgeq : g i = g j := by
        dsimp only [h] at heq
        by_cases hi_lt : g i < y <;> by_cases hj_lt : g j < y
        · simp [hi_lt, hj_lt] at heq; exact heq
        · simp [hi_lt, hj_lt] at heq; omega
        · simp [hi_lt, hj_lt] at heq; omega
        · simp [hi_lt, hj_lt] at heq; omega
      have hij_eq := hinj i j (by omega) (by omega) hgeq
      omega

/-- Explicit bijection from `{x < 3^K | x % 3 ≠ 0}` onto `[0, 2 * 3^(K - 1))`. -/
def unitIdx (x : Nat) : Nat :=
  2 * (x / 3) + (x % 3 - 1)

private theorem unitIdx_lt {x K : Nat} (hK : 1 ≤ K) (hx_lt : x < 3 ^ K) (_hx3 : x % 3 ≠ 0) :
    unitIdx x < 2 * 3 ^ (K - 1) := by
  have h3K : 3 ^ K = 3 * 3 ^ (K - 1) := by
    cases K with
    | zero => omega
    | succ k => simp [Nat.pow_succ, Nat.mul_comm]
  rw [h3K] at hx_lt
  unfold unitIdx
  omega

private theorem unitIdx_inj {x y : Nat} (hx3 : x % 3 ≠ 0) (hy3 : y % 3 ≠ 0)
    (heq : unitIdx x = unitIdx y) : x = y := by
  unfold unitIdx at heq
  omega

private theorem mod_pow3_mod3 {K : Nat} (hK : 1 ≤ K) (x : Nat) :
    (x % 3 ^ K) % 3 = x % 3 := by
  have hdvd : 3 ∣ 3 ^ K := by
    refine ⟨3 ^ (K - 1), ?_⟩
    cases K with
    | zero => omega
    | succ k => simp [Nat.pow_succ, Nat.mul_comm]
  exact Nat.mod_mod_of_dvd x hdvd

private theorem pow2_mod3_eq_one_iff_even (d : Nat) :
    2 ^ d % 3 = 1 ↔ d % 2 = 0 := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    cases d with
    | zero => decide
    | succ d' =>
      cases d' with
      | zero => decide
      | succ d'' =>
        have hstep : 2 ^ (d'' + 2) = 4 * 2 ^ d'' := by
          rw [Nat.pow_succ, Nat.pow_succ]; omega
        rw [hstep]
        have hih := ih d'' (by omega)
        have hmod : (4 * 2 ^ d'') % 3 = 2 ^ d'' % 3 := by omega
        rw [hmod, hih]
        omega

theorem two_primitive_root_pow3 (K : Nat) (hK : 1 ≤ K) (u : Nat) (hu : u % 3 ≠ 0) :
    ∃ j : Nat, j < 2 * 3 ^ (K - 1) ∧ 2 ^ j % 3 ^ K = u % 3 ^ K := by
  let M := 2 * 3 ^ (K - 1)
  have hM_pos : 1 ≤ M := by
    have : 1 ≤ 3 ^ (K - 1) := Nat.pow_pos (by decide)
    dsimp only [M]; omega
  have hpow_inj : ∀ a b : Nat, a < M → b < M →
      2 ^ a % 3 ^ K = 2 ^ b % 3 ^ K → a = b := by
    suffices hlt_contra : ∀ a b : Nat, a < b → b < M →
        2 ^ a % 3 ^ K = 2 ^ b % 3 ^ K → False by
      intro a b ha hb heq
      by_cases hab : a = b
      · exact hab
      · by_cases hlt : a < b
        · exact False.elim (hlt_contra a b hlt hb heq)
        · exact False.elim (hlt_contra b a (by omega) ha heq.symm)
    intro a b hab hb heq
    have hle_pow : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    have hdvd_sub : 3 ^ K ∣ 2 ^ b - 2 ^ a := pow3_dvd_sub_of_mod_eq hle_pow heq
    have hsub_eq : 2 ^ b - 2 ^ a = (2 ^ (b - a) - 1) * 2 ^ a := by
      have hpow_eq : 2 ^ b = 2 ^ (b - a) * 2 ^ a := by
        rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hab)]
      have hpos : 1 ≤ 2 ^ (b - a) := Nat.pow_pos (by decide)
      rw [hpow_eq, Nat.mul_sub_right_distrib, Nat.one_mul]
    rw [hsub_eq] at hdvd_sub
    have hdvd_diff : 3 ^ K ∣ 2 ^ (b - a) - 1 :=
      pow3_dvd_of_dvd_mul_coprime3 (pow2_mod3_ne_zero a) K (2 ^ (b - a) - 1) hdvd_sub
    have h3_dvd : 3 ∣ 2 ^ (b - a) - 1 := by
      have hd3K : 3 ∣ 3 ^ K := by
        refine ⟨3 ^ (K - 1), ?_⟩
        cases K with
        | zero => omega
        | succ k => simp [Nat.pow_succ, Nat.mul_comm]
      exact Nat.dvd_trans hd3K hdvd_diff
    have h2ba_pos : 1 ≤ 2 ^ (b - a) := Nat.pow_pos (by decide)
    have hmod1 : 2 ^ (b - a) % 3 = 1 := by
      rcases h3_dvd with ⟨q, hq⟩
      omega
    have heven : (b - a) % 2 = 0 := (pow2_mod3_eq_one_iff_even (b - a)).mp hmod1
    let t := (b - a) / 2
    have hba_eq : b - a = 2 * t := by dsimp only [t]; omega
    have ht_pos : 1 ≤ t := by dsimp only [t]; omega
    have ht_lt : t < 3 ^ (K - 1) := by dsimp only [t, M] at *; omega
    have hK_eq : K = (K - 1) + 1 := by omega
    rw [hK_eq, hba_eq] at hdvd_diff
    have ht_dvd : 3 ^ (K - 1) ∣ t := (lte_3_pow2_even_iff (K - 1) t ht_pos).mp hdvd_diff
    have hle_t : 3 ^ (K - 1) ≤ t := Nat.le_of_dvd ht_pos ht_dvd
    omega
  let g : Nat → Nat := fun j => unitIdx (2 ^ j % 3 ^ K)
  have h3K_pos : 0 < 3 ^ K := Nat.pow_pos (by decide)
  have hg_bound : ∀ j, j < M → g j < M := by
    intro j _
    dsimp only [g]
    apply unitIdx_lt hK (Nat.mod_lt _ h3K_pos)
    rw [mod_pow3_mod3 hK]
    exact pow2_mod3_ne_zero j
  have hg_inj : ∀ i j, i < M → j < M → g i = g j → i = j := by
    intro i j hi hj heq
    have hi3 : (2 ^ i % 3 ^ K) % 3 ≠ 0 := by rw [mod_pow3_mod3 hK]; exact pow2_mod3_ne_zero i
    have hj3 : (2 ^ j % 3 ^ K) % 3 ≠ 0 := by rw [mod_pow3_mod3 hK]; exact pow2_mod3_ne_zero j
    exact hpow_inj i j hi hj (unitIdx_inj hi3 hj3 heq)
  let y := unitIdx (u % 3 ^ K)
  have hu3' : (u % 3 ^ K) % 3 ≠ 0 := by rw [mod_pow3_mod3 hK]; exact hu
  have hy_lt : y < M := unitIdx_lt hK (Nat.mod_lt u h3K_pos) hu3'
  obtain ⟨j, hj_lt, hj_eq⟩ := pigeonhole_inj_surj M hM_pos g hg_bound hg_inj y hy_lt
  have hj3 : (2 ^ j % 3 ^ K) % 3 ≠ 0 := by rw [mod_pow3_mod3 hK]; exact pow2_mod3_ne_zero j
  exact ⟨j, hj_lt, unitIdx_inj hj3 hu3' hj_eq⟩

private theorem pow_mod_eq_one {a m : Nat} (hm : 1 < m) (ha : a % m = 1) (t : Nat) :
    a ^ t % m = 1 := by
  induction t with
  | zero => exact Nat.mod_eq_of_lt hm
  | succ t ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih, ha, Nat.one_mul, Nat.mod_eq_of_lt hm]

theorem exceptionalSet_pow3_unit_dense
    (hE : ∃ n : Nat, ExceptionalSet n) :
    ∀ K u N : Nat, u % 3 ≠ 0 → ∃ n : Nat, N ≤ n ∧ ExceptionalSet n ∧ n % 3 ^ K = u % 3 ^ K := by
  obtain ⟨a, haE, ha3, _⟩ := exists_good_root_of_exceptionalSet_nonempty hE
  intro K u N hu
  cases K with
  | zero =>
    refine ⟨2 ^ N * a, ?_, exceptionalSet_pow2_mul N haE, ?_⟩
    · have hN : N < 2 ^ N := lt_pow2 N
      have ha_le : 2 ^ N ≤ 2 ^ N * a := Nat.le_mul_of_pos_right _ haE.1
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
    have hlte : 3 ^ K ∣ 2 ^ P - 1 := by
      have h1 : 3 ^ (K' + 1) ∣ 2 ^ (2 * 3 ^ K') - 1 :=
        (lte_3_pow2_even_iff K' (3 ^ K') (Nat.pow_pos (by decide))).mpr (Nat.dvd_refl _)
      exact h1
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
    refine ⟨n, ?_, exceptionalSet_pow2_mul j haE, ?_⟩
    · have hj_lt_pow : j < 2 ^ j := lt_pow2 j
      have hpow_le : 2 ^ j ≤ 2 ^ j * a := Nat.le_mul_of_pos_right _ haE.1
      dsimp only [n]
      omega
    · have hmod_mul : n % 3 ^ K = ((2 ^ j % 3 ^ K) * (a % 3 ^ K)) % 3 ^ K :=
        Nat.mul_mod (2 ^ j) a (3 ^ K)
      rw [hmod_mul, ← hj₁_mod, ← Nat.mul_mod, ← Nat.pow_add, hj_add, Nat.pow_add,
          Nat.mul_comm t P, Nat.pow_mul]
      rw [Nat.mul_mod, pow_mod_eq_one h3K_gt1 h2P_mod t, Nat.one_mul, Nat.mod_mod, hj₂_mod]

/-! ## A4 — 2-adic Density -/

theorem exceptionalSet_pow2_dense
    (hE : ∃ n : Nat, ExceptionalSet n) :
    ∀ k r N : Nat, ∃ n : Nat, N ≤ n ∧ ExceptionalSet n ∧ n % 2 ^ k = r % 2 ^ k := by
  intro k r N
  let r₀ := r % 2 ^ k
  let x₀ := iterT k r₀
  let S := oddCount k r₀
  by_cases hS0 : S = 0
  · obtain ⟨a, haE, _, _⟩ := exists_good_root_of_exceptionalSet_nonempty hE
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
    have hyE : ExceptionalSet y := exceptionalSet_pow2_mul N haE
    let n := 2 ^ k * y
    refine ⟨n, ?_, exceptionalSet_pow2_mul k hyE, ?_⟩
    · have hN : N < 2 ^ N := lt_pow2 N
      have hy_ge : N ≤ y := by
        have : 2 ^ N ≤ 2 ^ N * a := Nat.le_mul_of_pos_right _ haE.1
        dsimp only [y]; omega
      have h2k_pos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
      have hn_ge : y ≤ n := Nat.le_mul_of_pos_left y h2k_pos
      omega
    · have hr_mod : r % 2 ^ k = 0 := hr₀_zero
      rw [hr_mod]
      exact Nat.mul_mod_right (2 ^ k) y
  · have hS_pos : 1 ≤ S := by omega
    have hx₀3 : x₀ % 3 ≠ 0 := iterT_mod3_ne_zero_of_oddCount_pos k r₀ hS_pos
    let B := x₀ + (N + 1) * 3 ^ S
    obtain ⟨y, hy_ge, hyE, hy_mod⟩ := exceptionalSet_pow3_unit_dense hE S x₀ B hx₀3
    have hx₀_le_y : x₀ ≤ y := by dsimp only [B] at hy_ge; omega
    have hdvd : 3 ^ S ∣ y - x₀ := pow3_dvd_sub_of_mod_eq hx₀_le_y hy_mod.symm
    let m := (y - x₀) / 3 ^ S
    have hmul_eq : m * 3 ^ S = y - x₀ := Nat.div_mul_cancel hdvd
    have hm_ge : N + 1 ≤ m := by
      have hmul_le : 3 ^ S * (N + 1) ≤ 3 ^ S * m := by
        rw [Nat.mul_comm (3 ^ S) (N + 1), Nat.mul_comm (3 ^ S) m, hmul_eq]
        dsimp only [B] at hy_ge
        omega
      exact Nat.le_of_mul_le_mul_left hmul_le (Nat.pow_pos (by decide))
    let n := r₀ + m * 2 ^ k
    have hn_ge : N ≤ n := by
      have h2k_pos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
      have hm_le : m ≤ m * 2 ^ k := Nat.le_mul_of_pos_right m h2k_pos
      dsimp only [n]
      omega
    have hn_pos : 1 ≤ n := by
      have h2k_pos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
      have hm_le : m ≤ m * 2 ^ k := Nat.le_mul_of_pos_right m h2k_pos
      dsimp only [n]
      omega
    have hiter : iterT k n = y := by
      have hid := (iterT_add_mul_pow2 k m r₀).2
      dsimp only [n]
      rw [hid]
      change x₀ + m * 3 ^ S = y
      rw [hmul_eq]
      omega
    have hn_no : ¬ ReachesOne n := by
      intro hreach
      have hy_reach := reachesOne_iterT (j := k) hreach
      rw [hiter] at hy_reach
      exact hyE.2 hy_reach
    refine ⟨n, hn_ge, ⟨hn_pos, hn_no⟩, ?_⟩
    dsimp only [n, r₀]
    rw [Nat.add_mul_mod_self_right, Nat.mod_mod]

/-! ## A5 — Non-Isolation Binary Branching Count (`F2`) -/

def branchJ0 (m : Nat) : Nat :=
  if m % 3 = 2 then 0 else 1

def branchP (m : Nat) : Nat :=
  (2 ^ (branchJ0 m + 1) * m - 1) / 3

def branchChild0 (m : Nat) : Nat :=
  let p := branchP m
  if p % 3 = 0 then 4 * p + 1 else p

def branchChild1 (m : Nat) : Nat :=
  let p := branchP m
  if p % 3 = 2 then 16 * p + 5 else if p % 3 = 1 then 4 * p + 1 else 16 * p + 5

def branchNode (a : Nat) : Nat → Nat → Nat
  | 0, _ => a
  | L + 1, idx =>
    if idx % 2 = 0 then branchChild0 (branchNode a L (idx / 2))
    else branchChild1 (branchNode a L (idx / 2))

def branchList (a : Nat) : Nat → List Nat
  | 0 => [a]
  | L + 1 => (branchList a L).map branchChild0 ++ (branchList a L).map branchChild1

private theorem branchP_spec {m : Nat} (hm : 1 ≤ m) (hm3 : m % 3 ≠ 0) :
    let p := branchP m
    1 ≤ p ∧ p % 2 = 1 ∧ 3 * p + 1 = 2 ^ (branchJ0 m + 1) * m ∧ 3 * p ≤ 4 * m - 1 := by
  by_cases hm2 : m % 3 = 2
  · have hj0 : branchJ0 m = 0 := by unfold branchJ0; simp [hm2]
    have hp : branchP m = (2 * m - 1) / 3 := by unfold branchP; simp [hj0]
    have hdiv3 : (2 * m - 1) % 3 = 0 := by omega
    have h3p : 3 * branchP m = 2 * m - 1 := by rw [hp]; omega
    rw [hj0]
    refine ⟨by omega, by omega, by omega, by omega⟩
  · have hm1 : m % 3 = 1 := by omega
    have hj0 : branchJ0 m = 1 := by unfold branchJ0; simp [hm2]
    have hp : branchP m = (4 * m - 1) / 3 := by unfold branchP; simp [hj0]
    have hdiv3 : (4 * m - 1) % 3 = 0 := by omega
    have h3p : 3 * branchP m = 4 * m - 1 := by rw [hp]; omega
    rw [hj0]
    refine ⟨by omega, by omega, by omega, by omega⟩

private theorem branchP_iter {m : Nat} (hm : 1 ≤ m) (hm3 : m % 3 ≠ 0) :
    let p := branchP m
    let j0 := branchJ0 m
    iterT (j0 + 1) p = m ∧ (∀ j, 1 ≤ j → j < j0 + 1 → iterT j p % 2 = 0) := by
  obtain ⟨hp_pos, hp_odd, h3p_eq, _⟩ := branchP_spec hm hm3
  by_cases hm2 : m % 3 = 2
  · have hj0 : branchJ0 m = 0 := by unfold branchJ0; simp [hm2]
    rw [hj0]
    have hTp : T (branchP m) = m := by
      unfold T
      have hne : branchP m % 2 ≠ 0 := by omega
      simp [hne]
      rw [hj0] at h3p_eq
      omega
    refine ⟨by simpa [iterT] using hTp, fun j hj1 hj2 => by omega⟩
  · have hj0 : branchJ0 m = 1 := by unfold branchJ0; simp [hm2]
    rw [hj0]
    have hTp : T (branchP m) = 2 * m := by
      unfold T
      have hne : branchP m % 2 ≠ 0 := by omega
      simp [hne]
      rw [hj0] at h3p_eq
      omega
    have hT2p : T (T (branchP m)) = m := by
      rw [hTp, T_even]
    refine ⟨by simpa [iterT] using hT2p, ?_⟩
    intro j hj1 hj2
    have hj_eq : j = 1 := by omega
    subst hj_eq
    change T (branchP m) % 2 = 0
    rw [hTp]
    omega

private theorem branch_4p1_iter {m : Nat} (hm : 1 ≤ m) (hm3 : m % 3 ≠ 0) :
    let p := branchP m
    let j0 := branchJ0 m
    iterT (j0 + 3) (4 * p + 1) = m ∧ (∀ j, 1 ≤ j → j < j0 + 3 → iterT j (4 * p + 1) % 2 = 0) := by
  obtain ⟨_, hp_odd, h3p_eq, _⟩ := branchP_spec hm hm3
  let p := branchP m
  have h1 : T (4 * p + 1) = 6 * p + 2 := by
    have : 4 * p + 1 = 2 * (2 * p) + 1 := by omega
    rw [this, T_odd]; omega
  have h2 : T (6 * p + 2) = 3 * p + 1 := by
    have : 6 * p + 2 = 2 * (3 * p + 1) := by omega
    rw [this, T_even]
  have hiter2 : iterT 2 (4 * p + 1) = 2 ^ (branchJ0 m + 1) * m := by
    change T (T (4 * p + 1)) = _
    rw [h1, h2]
    exact h3p_eq
  by_cases hm2 : m % 3 = 2
  · have hj0 : branchJ0 m = 0 := by unfold branchJ0; simp [hm2]
    rw [hj0] at hiter2 ⊢
    have h3 : T (2 ^ (0 + 1) * m) = m := by simpa using T_even m
    have hiter3 : iterT 3 (4 * p + 1) = m := by
      have : (3 : Nat) = 2 + 1 := rfl
      rw [this, iterT_add, hiter2]
      exact h3
    refine ⟨hiter3, ?_⟩
    intro j hj1 hj3
    have hj_cases : j = 1 ∨ j = 2 := by omega
    rcases hj_cases with rfl | rfl
    · change T (4 * p + 1) % 2 = 0; rw [h1]; omega
    · change iterT 2 (4 * p + 1) % 2 = 0; rw [hiter2]; omega
  · have hj0 : branchJ0 m = 1 := by unfold branchJ0; simp [hm2]
    rw [hj0] at hiter2 ⊢
    have h3 : T (2 ^ (1 + 1) * m) = 2 * m := by
      have : 2 ^ (1 + 1) * m = 2 * (2 * m) := by omega
      rw [this, T_even]
    have h4 : T (2 * m) = m := T_even m
    have hiter4 : iterT 4 (4 * p + 1) = m := by
      have : (4 : Nat) = 2 + 2 := rfl
      rw [this, iterT_add, hiter2]
      change T (T (2 ^ (1 + 1) * m)) = m
      rw [h3, h4]
    refine ⟨hiter4, ?_⟩
    intro j hj1 hj4
    have hj_cases : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj_cases with rfl | rfl | rfl
    · change T (4 * p + 1) % 2 = 0; rw [h1]; omega
    · change iterT 2 (4 * p + 1) % 2 = 0; rw [hiter2]; omega
    · have : (3 : Nat) = 2 + 1 := rfl
      rw [this, iterT_add, hiter2]
      change T (2 ^ (1 + 1) * m) % 2 = 0
      rw [h3]; omega

private theorem branch_16p5_iter {m : Nat} (hm : 1 ≤ m) (hm3 : m % 3 ≠ 0) :
    let p := branchP m
    let j0 := branchJ0 m
    iterT (j0 + 5) (16 * p + 5) = m ∧ (∀ j, 1 ≤ j → j < j0 + 5 → iterT j (16 * p + 5) % 2 = 0) := by
  obtain ⟨_, _, h3p_eq, _⟩ := branchP_spec hm hm3
  let p := branchP m
  have h1 : T (16 * p + 5) = 24 * p + 8 := by
    have : 16 * p + 5 = 2 * (8 * p + 2) + 1 := by omega
    rw [this, T_odd]; omega
  have h2 : T (24 * p + 8) = 12 * p + 4 := by
    have : 24 * p + 8 = 2 * (12 * p + 4) := by omega
    rw [this, T_even]
  have h3 : T (12 * p + 4) = 6 * p + 2 := by
    have : 12 * p + 4 = 2 * (6 * p + 2) := by omega
    rw [this, T_even]
  have h4 : T (6 * p + 2) = 3 * p + 1 := by
    have : 6 * p + 2 = 2 * (3 * p + 1) := by omega
    rw [this, T_even]
  have hiter4 : iterT 4 (16 * p + 5) = 2 ^ (branchJ0 m + 1) * m := by
    change T (T (T (T (16 * p + 5)))) = _
    rw [h1, h2, h3, h4]
    exact h3p_eq
  by_cases hm2 : m % 3 = 2
  · have hj0 : branchJ0 m = 0 := by unfold branchJ0; simp [hm2]
    rw [hj0] at hiter4 ⊢
    have h5 : T (2 ^ (0 + 1) * m) = m := by simpa using T_even m
    have hiter5 : iterT 5 (16 * p + 5) = m := by
      have : (5 : Nat) = 4 + 1 := rfl
      rw [this, iterT_add, hiter4]
      exact h5
    refine ⟨hiter5, ?_⟩
    intro j hj1 hj5
    have hj_cases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases hj_cases with rfl | rfl | rfl | rfl
    · change T (16 * p + 5) % 2 = 0; rw [h1]; omega
    · change T (T (16 * p + 5)) % 2 = 0; rw [h1, h2]; omega
    · change T (T (T (16 * p + 5))) % 2 = 0; rw [h1, h2, h3]; omega
    · change iterT 4 (16 * p + 5) % 2 = 0; rw [hiter4]; omega
  · have hj0 : branchJ0 m = 1 := by unfold branchJ0; simp [hm2]
    rw [hj0] at hiter4 ⊢
    have h5 : T (2 ^ (1 + 1) * m) = 2 * m := by
      have : 2 ^ (1 + 1) * m = 2 * (2 * m) := by omega
      rw [this, T_even]
    have h6 : T (2 * m) = m := T_even m
    have hiter6 : iterT 6 (16 * p + 5) = m := by
      have : (6 : Nat) = 4 + 2 := rfl
      rw [this, iterT_add, hiter4]
      change T (T (2 ^ (1 + 1) * m)) = m
      rw [h5, h6]
    refine ⟨hiter6, ?_⟩
    intro j hj1 hj6
    have hj_cases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases hj_cases with rfl | rfl | rfl | rfl | rfl
    · change T (16 * p + 5) % 2 = 0; rw [h1]; omega
    · change T (T (16 * p + 5)) % 2 = 0; rw [h1, h2]; omega
    · change T (T (T (16 * p + 5))) % 2 = 0; rw [h1, h2, h3]; omega
    · change iterT 4 (16 * p + 5) % 2 = 0; rw [hiter4]; omega
    · have : (5 : Nat) = 4 + 1 := rfl
      rw [this, iterT_add, hiter4]
      change T (2 ^ (1 + 1) * m) % 2 = 0
      rw [h5]; omega

private theorem branchChildren_lt {m : Nat} (hm : 1 ≤ m) (hm3 : m % 3 ≠ 0) :
    branchChild0 m < branchChild1 m := by
  obtain ⟨hp_pos, _, _, _⟩ := branchP_spec hm hm3
  unfold branchChild0 branchChild1
  by_cases h0 : branchP m % 3 = 0
  · rw [if_pos h0, if_neg (by omega), if_neg (by omega)]
    omega
  · by_cases h2 : branchP m % 3 = 2
    · rw [if_neg h0, if_pos h2]
      omega
    · have h1 : branchP m % 3 = 1 := by omega
      rw [if_neg h0, if_neg h2, if_pos h1]
      omega

private theorem branchChild0_props {m : Nat} (hm : 1 ≤ m) (hm3 : m % 3 ≠ 0) :
    let q := branchChild0 m
    1 ≤ q ∧ q % 2 = 1 ∧ q % 3 ≠ 0 ∧ q ≤ 22 * m ∧
    ∃ s : Nat, 1 ≤ s ∧ iterT s q = m ∧ ∀ j : Nat, 1 ≤ j → j < s → iterT j q % 2 = 0 := by
  obtain ⟨hp_pos, hp_odd, _, h3p_le⟩ := branchP_spec hm hm3
  unfold branchChild0
  by_cases h0 : branchP m % 3 = 0
  · rw [if_pos h0]
    obtain ⟨hiter, hev⟩ := branch_4p1_iter hm hm3
    refine ⟨by omega, by omega, by omega, by omega, branchJ0 m + 3, by omega, hiter, hev⟩
  · rw [if_neg h0]
    obtain ⟨hiter, hev⟩ := branchP_iter hm hm3
    refine ⟨hp_pos, hp_odd, h0, by omega, branchJ0 m + 1, by omega, hiter, hev⟩

private theorem branchChild1_props {m : Nat} (hm : 1 ≤ m) (hm3 : m % 3 ≠ 0) :
    let q := branchChild1 m
    1 ≤ q ∧ q % 2 = 1 ∧ q % 3 ≠ 0 ∧ q ≤ 22 * m ∧
    ∃ s : Nat, 1 ≤ s ∧ iterT s q = m ∧ ∀ j : Nat, 1 ≤ j → j < s → iterT j q % 2 = 0 := by
  obtain ⟨hp_pos, _, _, h3p_le⟩ := branchP_spec hm hm3
  unfold branchChild1
  by_cases h2 : branchP m % 3 = 2
  · rw [if_pos h2]
    obtain ⟨hiter, hev⟩ := branch_16p5_iter hm hm3
    refine ⟨by omega, by omega, by omega, by omega, branchJ0 m + 5, by omega, hiter, hev⟩
  · by_cases h1 : branchP m % 3 = 1
    · rw [if_neg h2, if_pos h1]
      obtain ⟨hiter, hev⟩ := branch_4p1_iter hm hm3
      refine ⟨by omega, by omega, by omega, by omega, branchJ0 m + 3, by omega, hiter, hev⟩
    · rw [if_neg h2, if_neg h1]
      obtain ⟨hiter, hev⟩ := branch_16p5_iter hm hm3
      refine ⟨by omega, by omega, by omega, by omega, branchJ0 m + 5, by omega, hiter, hev⟩

private theorem first_odd_iter_unique {q s₁ m₁ s₂ m₂ : Nat}
    (hs₁ : 1 ≤ s₁) (heq₁ : iterT s₁ q = m₁) (hm₁ : m₁ % 2 = 1)
    (heven₁ : ∀ j, 1 ≤ j → j < s₁ → iterT j q % 2 = 0)
    (hs₂ : 1 ≤ s₂) (heq₂ : iterT s₂ q = m₂) (hm₂ : m₂ % 2 = 1)
    (heven₂ : ∀ j, 1 ≤ j → j < s₂ → iterT j q % 2 = 0) :
    m₁ = m₂ := by
  by_cases hlt : s₁ < s₂
  · have h0 := heven₂ s₁ hs₁ hlt
    rw [heq₁] at h0
    omega
  · by_cases hgt : s₂ < s₁
    · have h0 := heven₁ s₂ hs₂ hgt
      rw [heq₂] at h0
      omega
    · have hs_eq : s₁ = s₂ := by omega
      rw [← heq₁, hs_eq, heq₂]

private theorem branchChildren_odd_parent_inj {m₁ m₂ : Nat} {b₁ b₂ : Bool}
    (hm₁ : 1 ≤ m₁) (hm₁_odd : m₁ % 2 = 1) (hm₁3 : m₁ % 3 ≠ 0)
    (hm₂ : 1 ≤ m₂) (hm₂_odd : m₂ % 2 = 1) (hm₂3 : m₂ % 3 ≠ 0)
    (heq : (if b₁ then branchChild0 m₁ else branchChild1 m₁) =
           (if b₂ then branchChild0 m₂ else branchChild1 m₂)) :
    m₁ = m₂ ∧ b₁ = b₂ := by
  have hprops₁ : ∃ s₁, 1 ≤ s₁ ∧ iterT s₁ (if b₁ then branchChild0 m₁ else branchChild1 m₁) = m₁ ∧
      ∀ j, 1 ≤ j → j < s₁ → iterT j (if b₁ then branchChild0 m₁ else branchChild1 m₁) % 2 = 0 := by
    cases b₁
    · exact (branchChild1_props hm₁ hm₁3).2.2.2.2
    · exact (branchChild0_props hm₁ hm₁3).2.2.2.2
  have hprops₂ : ∃ s₂, 1 ≤ s₂ ∧ iterT s₂ (if b₂ then branchChild0 m₂ else branchChild1 m₂) = m₂ ∧
      ∀ j, 1 ≤ j → j < s₂ → iterT j (if b₂ then branchChild0 m₂ else branchChild1 m₂) % 2 = 0 := by
    cases b₂
    · exact (branchChild1_props hm₂ hm₂3).2.2.2.2
    · exact (branchChild0_props hm₂ hm₂3).2.2.2.2
  rcases hprops₁ with ⟨s₁, hs₁, heq₁, hev₁⟩
  rcases hprops₂ with ⟨s₂, hs₂, heq₂, hev₂⟩
  rw [heq] at heq₁ hev₁
  have hm_eq : m₁ = m₂ :=
    first_odd_iter_unique hs₁ heq₁ hm₁_odd hev₁ hs₂ heq₂ hm₂_odd hev₂
  refine ⟨hm_eq, ?_⟩
  subst hm_eq
  have hlt := branchChildren_lt hm₁ hm₁3
  cases b₁ <;> cases b₂ <;> simp at heq ⊢
  · exact absurd heq (Nat.ne_of_gt hlt)
  · exact absurd heq (Nat.ne_of_lt hlt)

private theorem branchNode_invariants {a : Nat} (haE : ExceptionalSet a) (ha3 : a % 3 ≠ 0) :
    ∀ L idx : Nat, idx < 2 ^ L →
      ExceptionalSet (branchNode a L idx) ∧
      branchNode a L idx % 3 ≠ 0 ∧
      branchNode a L idx ≤ 22 ^ L * a ∧
      (1 ≤ L → branchNode a L idx % 2 = 1) := by
  intro L
  induction L with
  | zero =>
    intro idx _
    simp only [branchNode, Nat.pow_zero, Nat.one_mul]
    exact ⟨haE, ha3, Nat.le_refl a, fun h => by omega⟩
  | succ L ih =>
    intro idx hidx
    have hidx2 : idx / 2 < 2 ^ L := by
      rw [Nat.pow_succ] at hidx
      omega
    obtain ⟨hmE, hm3, hm_le, _⟩ := ih (idx / 2) hidx2
    have hpow_le : 22 * branchNode a L (idx / 2) ≤ 22 ^ (L + 1) * a := by
      have h1 : 22 * branchNode a L (idx / 2) ≤ 22 * (22 ^ L * a) := Nat.mul_le_mul_left 22 hm_le
      have h2 : 22 * (22 ^ L * a) = 22 ^ (L + 1) * a := by
        rw [Nat.pow_succ, Nat.mul_comm (22 ^ L) 22, Nat.mul_assoc]
      omega
    unfold branchNode
    by_cases hpar : idx % 2 = 0
    · simp only [hpar, ite_true]
      obtain ⟨hq_pos, hq_odd, hq3, hq_le, s, _, hiter, _⟩ := branchChild0_props hmE.1 hm3
      have hq_no : ¬ ReachesOne (branchChild0 (branchNode a L (idx / 2))) := by
        intro hreach
        have := reachesOne_iterT (j := s) hreach
        rw [hiter] at this
        exact hmE.2 this
      exact ⟨⟨hq_pos, hq_no⟩, hq3, Nat.le_trans hq_le hpow_le, fun _ => hq_odd⟩
    · simp only [hpar, ite_false]
      obtain ⟨hq_pos, hq_odd, hq3, hq_le, s, _, hiter, _⟩ := branchChild1_props hmE.1 hm3
      have hq_no : ¬ ReachesOne (branchChild1 (branchNode a L (idx / 2))) := by
        intro hreach
        have := reachesOne_iterT (j := s) hreach
        rw [hiter] at this
        exact hmE.2 this
      exact ⟨⟨hq_pos, hq_no⟩, hq3, Nat.le_trans hq_le hpow_le, fun _ => hq_odd⟩

theorem exceptionalSet_binary_branching_map
    {a : Nat} (haE : ExceptionalSet a) (ha3 : a % 3 ≠ 0) (L : Nat) :
    (∀ idx : Nat, idx < 2 ^ L →
      ExceptionalSet (branchNode a L idx) ∧ branchNode a L idx ≤ 22 ^ L * a) ∧
    (∀ i j : Nat, i < 2 ^ L → j < 2 ^ L →
      branchNode a L i = branchNode a L j → i = j) := by
  constructor
  · intro idx hidx
    obtain ⟨hE, _, hle, _⟩ := branchNode_invariants haE ha3 L idx hidx
    exact ⟨hE, hle⟩
  · induction L with
    | zero =>
      intro i j hi hj _
      simp only [Nat.pow_zero] at hi hj
      omega
    | succ L ih =>
      intro i j hi hj heq
      have hi2 : i / 2 < 2 ^ L := by rw [Nat.pow_succ] at hi; omega
      have hj2 : j / 2 < 2 ^ L := by rw [Nat.pow_succ] at hj; omega
      cases L with
      | zero =>
        have hi0 : i / 2 = 0 := by simp at hi2; omega
        have hj0 : j / 2 = 0 := by simp at hj2; omega
        unfold branchNode at heq
        rw [hi0, hj0] at heq
        simp only [branchNode] at heq
        have hlt := branchChildren_lt haE.1 ha3
        by_cases hpi : i % 2 = 0 <;> by_cases hpj : j % 2 = 0
        · omega
        · simp [hpi, hpj] at heq; omega
        · simp [hpi, hpj] at heq; omega
        · omega
      | succ L' =>
        obtain ⟨hm₁E, hm₁3, _, hm₁_odd⟩ := branchNode_invariants haE ha3 (L' + 1) (i / 2) hi2
        obtain ⟨hm₂E, hm₂3, _, hm₂_odd⟩ := branchNode_invariants haE ha3 (L' + 1) (j / 2) hj2
        have h1 : 1 ≤ L' + 1 := by omega
        unfold branchNode at heq
        have heq_bool :
            (if decide (i % 2 = 0) then branchChild0 (branchNode a (L' + 1) (i / 2))
             else branchChild1 (branchNode a (L' + 1) (i / 2))) =
            (if decide (j % 2 = 0) then branchChild0 (branchNode a (L' + 1) (j / 2))
             else branchChild1 (branchNode a (L' + 1) (j / 2))) := by
          simpa using heq
        obtain ⟨hparent_eq, hbool_eq⟩ := branchChildren_odd_parent_inj
          hm₁E.1 (hm₁_odd h1) hm₁3 hm₂E.1 (hm₂_odd h1) hm₂3 heq_bool
        have hdiv_eq : i / 2 = j / 2 := ih (i / 2) (j / 2) hi2 hj2 hparent_eq
        have hmod_eq : (i % 2 = 0) ↔ (j % 2 = 0) := by
          have := congrArg (fun b => b = true) hbool_eq
          simpa [decide_eq_true_eq] using this
        omega

private theorem list_nodup_map_on {xs : List Nat} {f : Nat → Nat} {P : Nat → Prop}
    (hnd : xs.Nodup) (hP : ∀ x ∈ xs, P x)
    (hinj : ∀ x y, P x → P y → f x = f y → x = y) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    rw [List.Nodup, List.pairwise_cons] at hnd
    rw [List.map_cons, List.Nodup, List.pairwise_cons]
    refine ⟨?_, ih hnd.2 (fun x hx => hP x (List.mem_cons_of_mem a hx))⟩
    intro b hb heq
    rw [List.mem_map] at hb
    rcases hb with ⟨y, hy_mem, rfl⟩
    have haP : P a := hP a (List.mem_cons_self _ _)
    have hyP : P y := hP y (List.mem_cons_of_mem a hy_mem)
    have hay : a = y := hinj a y haP hyP heq
    subst hay
    exact hnd.1 a hy_mem rfl

private theorem list_nodup_append {xs ys : List Nat}
    (hxs : xs.Nodup) (hys : ys.Nodup) (hdisj : ∀ x ∈ xs, x ∉ ys) :
    (xs ++ ys).Nodup := by
  induction xs with
  | nil => simpa using hys
  | cons a rest ih =>
    rw [List.Nodup, List.pairwise_cons] at hxs
    rw [List.cons_append, List.Nodup, List.pairwise_cons]
    refine ⟨?_, ih hxs.2 (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩
    intro b hb
    rw [List.mem_append] at hb
    rcases hb with hb_rest | hb_ys
    · exact hxs.1 b hb_rest
    · intro heq
      subst heq
      exact hdisj a (List.mem_cons_self _ _) hb_ys

private theorem branchList_props {a : Nat} (haE : ExceptionalSet a) (ha3 : a % 3 ≠ 0) :
    ∀ L : Nat,
      (branchList a L).length = 2 ^ L ∧
      (branchList a L).Nodup ∧
      ∀ n ∈ branchList a L,
        ExceptionalSet n ∧ n % 3 ≠ 0 ∧ n ≤ 22 ^ L * a ∧ (1 ≤ L → n % 2 = 1) := by
  intro L
  induction L with
  | zero =>
    refine ⟨by simp [branchList], ?_, ?_⟩
    · simp [branchList, List.Nodup]
    · intro n hn
      simp only [branchList, List.mem_singleton] at hn
      subst hn
      exact ⟨haE, ha3, by simp, fun h => by omega⟩
  | succ L ih =>
    obtain ⟨hlen, hnd, hall⟩ := ih
    let xs := branchList a L
    have hlen' : (branchList a (L + 1)).length = 2 ^ (L + 1) := by
      change (xs.map branchChild0 ++ xs.map branchChild1).length = 2 ^ (L + 1)
      rw [List.length_append, List.length_map, List.length_map, hlen, Nat.pow_succ]
      omega
    have hall' : ∀ n ∈ branchList a (L + 1),
        ExceptionalSet n ∧ n % 3 ≠ 0 ∧ n ≤ 22 ^ (L + 1) * a ∧ (1 ≤ L + 1 → n % 2 = 1) := by
      intro n hn
      change n ∈ xs.map branchChild0 ++ xs.map branchChild1 at hn
      rw [List.mem_append, List.mem_map, List.mem_map] at hn
      rcases hn with ⟨m, hm_mem, rfl⟩ | ⟨m, hm_mem, rfl⟩
      · obtain ⟨hmE, hm3, hm_le, _⟩ := hall m hm_mem
        obtain ⟨hq_pos, hq_odd, hq3, hq_le, s, _, hiter, _⟩ := branchChild0_props hmE.1 hm3
        have hq_no : ¬ ReachesOne (branchChild0 m) := by
          intro hreach
          have := reachesOne_iterT (j := s) hreach
          rw [hiter] at this
          exact hmE.2 this
        have hpow_le : branchChild0 m ≤ 22 ^ (L + 1) * a := by
          have h1 : 22 * m ≤ 22 * (22 ^ L * a) := Nat.mul_le_mul_left 22 hm_le
          have h2 : 22 * (22 ^ L * a) = 22 ^ (L + 1) * a := by
            rw [Nat.pow_succ, Nat.mul_comm (22 ^ L) 22, Nat.mul_assoc]
          omega
        exact ⟨⟨hq_pos, hq_no⟩, hq3, hpow_le, fun _ => hq_odd⟩
      · obtain ⟨hmE, hm3, hm_le, _⟩ := hall m hm_mem
        obtain ⟨hq_pos, hq_odd, hq3, hq_le, s, _, hiter, _⟩ := branchChild1_props hmE.1 hm3
        have hq_no : ¬ ReachesOne (branchChild1 m) := by
          intro hreach
          have := reachesOne_iterT (j := s) hreach
          rw [hiter] at this
          exact hmE.2 this
        have hpow_le : branchChild1 m ≤ 22 ^ (L + 1) * a := by
          have h1 : 22 * m ≤ 22 * (22 ^ L * a) := Nat.mul_le_mul_left 22 hm_le
          have h2 : 22 * (22 ^ L * a) = 22 ^ (L + 1) * a := by
            rw [Nat.pow_succ, Nat.mul_comm (22 ^ L) 22, Nat.mul_assoc]
          omega
        exact ⟨⟨hq_pos, hq_no⟩, hq3, hpow_le, fun _ => hq_odd⟩
    have hnd' : (branchList a (L + 1)).Nodup := by
      cases L with
      | zero =>
        change ([a].map branchChild0 ++ [a].map branchChild1).Nodup
        have hlt := branchChildren_lt haE.1 ha3
        simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
        rw [List.Nodup, List.pairwise_cons]
        exact ⟨by simp; omega, by simp⟩
      | succ L' =>
        let P : Nat → Prop := fun m => 1 ≤ m ∧ m % 2 = 1 ∧ m % 3 ≠ 0
        have hP : ∀ m ∈ xs, P m := by
          intro m hm
          obtain ⟨hmE, hm3, _, hm_odd⟩ := hall m hm
          exact ⟨hmE.1, hm_odd (by omega), hm3⟩
        have hinj0 : ∀ m₁ m₂, P m₁ → P m₂ → branchChild0 m₁ = branchChild0 m₂ → m₁ = m₂ := by
          intro m₁ m₂ ⟨h1a, h1b, h1c⟩ ⟨h2a, h2b, h2c⟩ heq
          exact (branchChildren_odd_parent_inj (b₁ := true) (b₂ := true)
            h1a h1b h1c h2a h2b h2c (by simpa using heq)).1
        have hinj1 : ∀ m₁ m₂, P m₁ → P m₂ → branchChild1 m₁ = branchChild1 m₂ → m₁ = m₂ := by
          intro m₁ m₂ ⟨h1a, h1b, h1c⟩ ⟨h2a, h2b, h2c⟩ heq
          exact (branchChildren_odd_parent_inj (b₁ := false) (b₂ := false)
            h1a h1b h1c h2a h2b h2c (by simpa using heq)).1
        have hnd0 : (xs.map branchChild0).Nodup := list_nodup_map_on hnd hP hinj0
        have hnd1 : (xs.map branchChild1).Nodup := list_nodup_map_on hnd hP hinj1
        have hdisj : ∀ x ∈ xs.map branchChild0, x ∉ xs.map branchChild1 := by
          intro x hx0 hx1
          rw [List.mem_map] at hx0 hx1
          rcases hx0 with ⟨m₁, hm₁, rfl⟩
          rcases hx1 with ⟨m₂, hm₂, heq⟩
          obtain ⟨h1a, h1b, h1c⟩ := hP m₁ hm₁
          obtain ⟨h2a, h2b, h2c⟩ := hP m₂ hm₂
          have hpair := branchChildren_odd_parent_inj (b₁ := false) (b₂ := true)
            h2a h2b h2c h1a h1b h1c (by simpa using heq)
          simp at hpair
        exact list_nodup_append hnd0 hnd1 hdisj
    exact ⟨hlen', hnd', hall'⟩

theorem exceptionalSet_binary_branching_count
    {a : Nat} (haE : ExceptionalSet a) (ha3 : a % 3 ≠ 0) (L x : Nat)
    (hx : 22 ^ L * a ≤ x) :
    ∃ xs : List Nat, xs.length = 2 ^ L ∧ xs.Nodup ∧ ∀ n ∈ xs, ExceptionalSet n ∧ n ≤ x := by
  obtain ⟨hlen, hnd, hall⟩ := branchList_props haE ha3 L
  refine ⟨branchList a L, hlen, hnd, ?_⟩
  intro n hn
  obtain ⟨hnE, _, hn_le, _⟩ := hall n hn
  exact ⟨hnE, Nat.le_trans hn_le hx⟩

/-! ## Master Theorem (`exceptional_set_not_isolated`) -/

theorem exceptional_set_not_isolated (hE : ∃ n : Nat, ExceptionalSet n) :
    (∀ K u N : Nat, u % 3 ≠ 0 → ∃ n : Nat, N ≤ n ∧ ExceptionalSet n ∧ n % 3 ^ K = u % 3 ^ K) ∧
    (∀ k r N : Nat, ∃ n : Nat, N ≤ n ∧ ExceptionalSet n ∧ n % 2 ^ k = r % 2 ^ k) ∧
    (∃ a : Nat, ExceptionalSet a ∧ a % 3 ≠ 0 ∧ (∀ p : Nat, 1 ≤ p → iterT p a ≠ a) ∧
      ∀ L x : Nat, 22 ^ L * a ≤ x →
        ∃ xs : List Nat, xs.length = 2 ^ L ∧ xs.Nodup ∧ ∀ n ∈ xs, ExceptionalSet n ∧ n ≤ x) := by
  refine ⟨exceptionalSet_pow3_unit_dense hE, exceptionalSet_pow2_dense hE, ?_⟩
  obtain ⟨a, haE, ha3, haper⟩ := exists_good_root_of_exceptionalSet_nonempty hE
  refine ⟨a, haE, ha3, haper, ?_⟩
  intro L x hx
  exact exceptionalSet_binary_branching_count haE ha3 L x hx

end CollatzResearch
