import CollatzResearch.Core
import CollatzResearch.MinimalObstruction
import CollatzResearch.Half1Reduction
import CollatzResearch.HalfDecomposition
import CollatzResearch.BoundedSurplusInEKImpossibility
import CollatzResearch.BitPackBijectionAndCrossScaleNoGo
import CollatzResearch.ExceptionalSetStructure
import CollatzResearch.ResidueBlindnessBarrier

/-!
# Stage 10 — Track A: Seed Localization (`SeedLocalization.lean`)

Pure `Init` Lean `v4.14.0` formalization (zero Mathlib, zero `sorryAx`, zero `native_decide`,
zero large-range enumeration):
- Public wrappers `tail_step_prod_le_pub` and `bernoulli_two_mul_pow_le`.
- **A1**: `collatz_iff_every_componentClosed_contains_one` (set-level equivalence).
- **A2**: `NeverBelow`, `collatz_iff_no_neverBelow_ge_two`.
- **A3**: `IsMinExceptional`, `exists_min_exceptional`, `min_exceptional_constraints`.
- **A4**: `survivingResidues`, `min_exceptional_residue_localized`.
- **A5**: `allBinaryVecs`, `vecSum`, `binary_vecs_weight_sum`, `ceil5Div8`,
  `survivingResidues_length_eq_heavyWords`, `survivingResidues_markov_bound`,
  `survivingResidues_geometric_bound`.
- **Master Theorem**: `exceptional_min_localized`.
-/

namespace CollatzResearch

/-! ## Local Helpers (Pure `Init`) -/

private theorem le_of_mul_le_mul_right_sl {a b c : Nat} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b :=
  Nat.le_of_mul_le_mul_left (by rw [Nat.mul_comm c a, Nat.mul_comm c b]; exact h) hc

private theorem nat_exists_least_sl (P : Nat → Prop) (hEx : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, m < n → ¬ P m := by
  obtain ⟨N, hN⟩ := hEx
  induction N using Nat.strongRecOn with
  | ind N ih =>
    cases Classical.em (∃ m, m < N ∧ P m) with
    | inl hlt =>
      rcases hlt with ⟨m, hm, hPm⟩
      exact ih m hm hPm
    | inr hnone =>
      exact ⟨N, hN, fun m hm hPm => hnone ⟨m, hm, hPm⟩⟩

private theorem pow_lt_pow_left_sl {a b q : Nat} (hab : a < b) (hq : 1 ≤ q) : a ^ q < b ^ q := by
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

private theorem pow_lt_pow_right_sl {x a b : Nat} (hx : 1 < x) (hab : a < b) : x ^ a < x ^ b := by
  have hxpos : 0 < x := by omega
  have hle : a + 1 ≤ b := hab
  have h1 : x ^ a < x ^ (a + 1) := by
    rw [Nat.pow_succ]
    have hpow : 0 < x ^ a := Nat.pow_pos hxpos
    have hmul : x ^ a * 1 < x ^ a * x := Nat.mul_lt_mul_of_pos_left hx hpow
    simpa [Nat.mul_one] using hmul
  have h2 : x ^ (a + 1) ≤ x ^ b := Nat.pow_le_pow_right hxpos hle
  exact Nat.lt_of_lt_of_le h1 h2

/-! ## Public Multiplicative Tail & Bernoulli Wrappers -/

/-- Public re-proof of the multiplicative tail growth bound for any `NeverBelow` seed `n`. -/
theorem tail_step_prod_le_pub {n : Nat} (hge : ∀ j : Nat, n ≤ iterT j n) (k : Nat) :
    2 ^ k * n ^ (oddCount k n) * iterT k n ≤ (3 * n + 1) ^ (oddCount k n) * n := by
  induction k with
  | zero =>
    simp [iterT, oddCount]
  | succ k ih =>
    rw [iterT_succ_right]
    have hstep := step_identity (iterT k n)
    unfold oddCount
    by_cases hp : parity k n = 0
    · have hmod : iterT k n % 2 = 0 := hp
      simp only [hp, Nat.add_zero]
      simp only [hmod, Nat.pow_zero, Nat.one_mul, Nat.add_zero] at hstep
      have hL : 2 ^ (k + 1) * n ^ oddCount k n * T (iterT k n) =
          2 ^ k * n ^ oddCount k n * (2 * T (iterT k n)) := by
        rw [Nat.pow_succ]; ac_rfl
      rw [hL, hstep]
      exact ih
    · have hp1 : parity k n = 1 := by unfold parity at hp ⊢; omega
      have hmod : iterT k n % 2 = 1 := hp1
      simp only [hp1]
      simp only [hmod, Nat.pow_one] at hstep
      have hxk : n ≤ iterT k n := hge k
      have hlin : n * (3 * iterT k n + 1) ≤ (3 * n + 1) * iterT k n := by
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
        have hcomm : n * (3 * iterT k n) = 3 * n * iterT k n := by ac_rfl
        rw [hcomm]
        omega
      have hL : 2 ^ (k + 1) * n ^ (oddCount k n + 1) * T (iterT k n) =
          (2 ^ k * n ^ oddCount k n) * (n * (2 * T (iterT k n))) := by
        rw [Nat.pow_succ, Nat.pow_succ]; ac_rfl
      rw [hL, hstep]
      have h1 : (2 ^ k * n ^ oddCount k n) * (n * (3 * iterT k n + 1)) ≤
          (2 ^ k * n ^ oddCount k n) * ((3 * n + 1) * iterT k n) :=
        Nat.mul_le_mul_left _ hlin
      have h2 : (2 ^ k * n ^ oddCount k n) * ((3 * n + 1) * iterT k n) =
          (3 * n + 1) * (2 ^ k * n ^ oddCount k n * iterT k n) := by ac_rfl
      have h3 : (3 * n + 1) * (2 ^ k * n ^ oddCount k n * iterT k n) ≤
          (3 * n + 1) * ((3 * n + 1) ^ oddCount k n * n) :=
        Nat.mul_le_mul_left _ ih
      have h4 : (3 * n + 1) * ((3 * n + 1) ^ oddCount k n * n) =
          (3 * n + 1) ^ (oddCount k n + 1) * n := by
        rw [Nat.pow_succ]; ac_rfl
      exact Nat.le_trans h1 (by rw [h2]; exact Nat.le_trans h3 (by rw [h4]; exact Nat.le_refl _))

/-- Pure-`Nat` Bernoulli bound: `(3*c + 1)^S ≤ 2 * (3*c)^S` whenever `1 ≤ c` and `S ≤ c`. -/
theorem bernoulli_two_mul_pow_le {c S : Nat} (hc : 1 ≤ c) (hS : S ≤ c) :
    (3 * c + 1) ^ S ≤ 2 * (3 * c) ^ S := by
  have hb := bernoulli_nat_upper c S (by omega)
  have h2c_le : 2 * c ≤ 3 * c - S := by omega
  have hL : (3 * c + 1) ^ S * (2 * c) ≤ (3 * c + 1) ^ S * (3 * c - S) :=
    Nat.mul_le_mul_left _ h2c_le
  have hR_eq : 3 ^ S * c ^ S * (3 * c) = 3 * (3 * c) ^ S * c := by
    rw [Nat.mul_pow]; ac_rfl
  have hR_le : 3 * (3 * c) ^ S * c ≤ 4 * (3 * c) ^ S * c := by
    have h34 : 3 ≤ 4 := by decide
    exact Nat.mul_le_mul_right c (Nat.mul_le_mul_right ((3 * c) ^ S) h34)
  have hR_factor : 4 * (3 * c) ^ S * c = (2 * (3 * c) ^ S) * (2 * c) := by
    have h4 : (4 : Nat) = 2 * 2 := by decide
    rw [h4]; ac_rfl
  have hfull : (3 * c + 1) ^ S * (2 * c) ≤ (2 * (3 * c) ^ S) * (2 * c) := by
    calc (3 * c + 1) ^ S * (2 * c)
        ≤ (3 * c + 1) ^ S * (3 * c - S) := hL
      _ ≤ 3 ^ S * c ^ S * (3 * c) := hb
      _ = 3 * (3 * c) ^ S * c := hR_eq
      _ ≤ 4 * (3 * c) ^ S * c := hR_le
      _ = (2 * (3 * c) ^ S) * (2 * c) := hR_factor
  exact le_of_mul_le_mul_right_sl hfull (by omega)

/-! ## A1 — Set-Level Equivalence -/

/-- **A1**: Collatz holds iff every nonempty `ComponentClosed` set contains `1`. -/
theorem collatz_iff_every_componentClosed_contains_one :
    CollatzConjecture ↔ ∀ S : Nat → Prop, ComponentClosed S → (∃ n : Nat, S n) → S 1 := by
  constructor
  · intro hcol S hS ⟨n, hn⟩
    have hn_pos : 1 ≤ n := hS.1 n hn
    obtain ⟨k, hk⟩ := hcol n hn_pos
    have hiff := componentClosed_iterT_iff hS k hn_pos
    rw [hk] at hiff
    exact hiff.mp hn
  · intro h n hn
    apply Classical.byContradiction
    intro hno
    have hEx : ExceptionalSet n := ⟨hn, hno⟩
    have h1 : ExceptionalSet 1 := h ExceptionalSet componentClosed_exceptionalSet ⟨n, hEx⟩
    exact h1.2 ⟨0, rfl⟩

/-! ## A2 — `NeverBelow` Equivalence -/

/-- A seed `n` never drops strictly below itself along its forward `T`-orbit. -/
def NeverBelow (n : Nat) : Prop :=
  ∀ t : Nat, n ≤ iterT t n

private theorem iterT_add_sl (a b n : Nat) : iterT (a + b) n = iterT b (iterT a n) := by
  induction a generalizing n with
  | zero => simp [iterT]
  | succ a ih =>
    rw [Nat.succ_add, iterT, iterT, ih]

/-- **A2**: Collatz holds iff no integer `s ≥ 2` is `NeverBelow`. -/
theorem collatz_iff_no_neverBelow_ge_two :
    CollatzConjecture ↔ ∀ s : Nat, 2 ≤ s → ¬ NeverBelow s := by
  constructor
  · intro hcol s hs hnb
    obtain ⟨k, hk⟩ := hcol s (by omega)
    have hle := hnb k
    rw [hk] at hle
    omega
  · intro hno n hn
    apply Classical.byContradiction
    intro hnoReach
    let InOrb : Nat → Prop := fun m => ∃ t : Nat, iterT t n = m
    have hEx : ∃ m, InOrb m := ⟨n, 0, rfl⟩
    obtain ⟨s, ⟨t₀, ht₀⟩, hleast⟩ := nat_exists_least_sl InOrb hEx
    have hs_pos : 1 ≤ s := by
      rw [← ht₀]
      exact iterT_pos t₀ hn
    have hs_ne1 : s ≠ 1 := by
      intro h1
      apply hnoReach
      refine ⟨t₀, ?_⟩
      rw [ht₀, h1]
    have hs_ge2 : 2 ≤ s := by omega
    have hnb : NeverBelow s := by
      intro k
      have hk_in : InOrb (iterT k s) := by
        refine ⟨t₀ + k, ?_⟩
        rw [iterT_add_sl, ht₀]
      apply Classical.byContradiction
      intro hlt
      exact hleast (iterT k s) (by omega) hk_in
    exact hno s hs_ge2 hnb

/-! ## A3 — Minimum Exceptional Element Constraints -/

/-- `c` is the minimum element of `ExceptionalSet`. -/
def IsMinExceptional (c : Nat) : Prop :=
  ExceptionalSet c ∧ ∀ m : Nat, m < c → ¬ ExceptionalSet m

/-- Any nonempty `ExceptionalSet` has a minimum element `c`. -/
theorem exists_min_exceptional (hE : ∃ n : Nat, ExceptionalSet n) :
    ∃ c : Nat, IsMinExceptional c :=
  nat_exists_least_sl ExceptionalSet hE

private theorem isMinCounterexample_of_isMinExceptional {c : Nat}
    (hc : IsMinExceptional c) : IsMinCounterexample c := by
  refine ⟨hc.1.1, hc.1.2, fun m hm1 hmc => ?_⟩
  apply Classical.byContradiction
  intro hno
  exact hc.2 m hmc ⟨hm1, hno⟩

/-- **A3**: Minimum-element constraints on `c = min ExceptionalSet`. -/
theorem min_exceptional_constraints {c : Nat} (hc : IsMinExceptional c) :
    NeverBelow c ∧
    c % 2 = 1 ∧
    c % 4 = 3 ∧
    c % 3 ≠ 2 ∧
    ∀ y : Nat, ExceptionalSet y → y % 3 = 2 → 3 * c + 1 ≤ 2 * y := by
  have hce : IsMinCounterexample c := isMinCounterexample_of_isMinExceptional hc
  have hmod4 : c % 4 = 3 := min_ce_mod4 hce
  have hmod2 : c % 2 = 1 := by omega
  have hmod3 : c % 3 ≠ 2 := min_ce_not_2mod3 hce
  have hnb : NeverBelow c := by
    intro t
    have htE : ExceptionalSet (iterT t c) :=
      (componentClosed_iterT_iff componentClosed_exceptionalSet t hc.1.1).mp hc.1
    apply Classical.byContradiction
    intro hlt
    exact hc.2 (iterT t c) (by omega) htE
  refine ⟨hnb, hmod2, hmod4, hmod3, ?_⟩
  intro y hy hy_mod
  have hpredE : ExceptionalSet ((2 * y - 1) / 3) := exceptionalSet_pred_odd hy_mod hy
  have hle : c ≤ (2 * y - 1) / 3 := by
    apply Classical.byContradiction
    intro hlt
    exact hc.2 ((2 * y - 1) / 3) (by omega) hpredE
  have hy_pos : 1 ≤ y := hy.1
  omega

/-! ## A4 — Residue Localization Modulo `2^k` -/

/-- Surviving residues modulo `2^k`: `{r < 2^k | 5 * (k - 1) ≤ 8 * oddCount k r}`. -/
def survivingResidues (k : Nat) : List Nat :=
  (List.range (2 ^ k)).filter (fun r => decide (5 * (k - 1) ≤ 8 * oddCount k r))

/-- **A4**: For `1 ≤ k ≤ c`, the minimum exceptional element `c` satisfies
    `c % 2^k ∈ survivingResidues k`. -/
theorem min_exceptional_residue_localized {c k : Nat}
    (hc : IsMinExceptional c) (hk1 : 1 ≤ k) (hkc : k ≤ c) :
    c % 2 ^ k ∈ survivingResidues k := by
  have hcons := min_exceptional_constraints hc
  have hnb : NeverBelow c := hcons.1
  have hc_pos : 1 ≤ c := hc.1.1
  have hprod := tail_step_prod_le_pub hnb k
  have hle_c : 2 ^ k * c ^ (oddCount k c) * c ≤ 2 ^ k * c ^ (oddCount k c) * iterT k c :=
    Nat.mul_le_mul_left _ (hnb k)
  have h1 : 2 ^ k * c ^ (oddCount k c) * c ≤ (3 * c + 1) ^ (oddCount k c) * c :=
    Nat.le_trans hle_c hprod
  have h2 : 2 ^ k * c ^ (oddCount k c) ≤ (3 * c + 1) ^ (oddCount k c) :=
    le_of_mul_le_mul_right_sl h1 (by omega)
  have hSk : oddCount k c ≤ k := oddCount_le k c
  have hbern := bernoulli_two_mul_pow_le hc_pos (by omega : oddCount k c ≤ c)
  have h3 : 2 ^ k * c ^ (oddCount k c) ≤ (2 * 3 ^ (oddCount k c)) * c ^ (oddCount k c) := by
    have hr : 2 * (3 * c) ^ (oddCount k c) = (2 * 3 ^ (oddCount k c)) * c ^ (oddCount k c) := by
      rw [Nat.mul_pow]; ac_rfl
    rw [← hr]
    exact Nat.le_trans h2 hbern
  have hpowc_pos : 0 < c ^ (oddCount k c) := Nat.pow_pos (by omega)
  have h4 : 2 ^ k ≤ 2 * 3 ^ (oddCount k c) := le_of_mul_le_mul_right_sl h3 hpowc_pos
  have hk_eq : k = (k - 1) + 1 := by omega
  have h5 : 2 * 2 ^ (k - 1) ≤ 2 * 3 ^ (oddCount k c) := by
    have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv => lhs; rw [hk_eq, Nat.pow_succ, Nat.mul_comm]
    rwa [← h2k]
  have h6 : 2 ^ (k - 1) ≤ 3 ^ (oddCount k c) :=
    Nat.le_of_mul_le_mul_left h5 (by decide : 0 < 2)
  have h8pow : 2 ^ (8 * (k - 1)) ≤ 3 ^ (8 * oddCount k c) := by
    have hpow := Nat.pow_le_pow_left h6 8
    rwa [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (k - 1) 8, Nat.mul_comm (oddCount k c) 8] at hpow
  have hcount : 5 * (k - 1) ≤ 8 * oddCount k c := by
    apply Classical.byContradiction
    intro hlt_not
    have hlt : 8 * oddCount k c < 5 * (k - 1) := by omega
    have hk_sub_pos : 1 ≤ k - 1 := by omega
    have h3lt : 3 ^ (8 * oddCount k c) < 3 ^ (5 * (k - 1)) :=
      pow_lt_pow_right_sl (by decide : 1 < 3) hlt
    have h35 : 3 ^ (5 * (k - 1)) = 243 ^ (k - 1) := by
      rw [Nat.pow_mul]
    have h28 : 2 ^ (8 * (k - 1)) = 256 ^ (k - 1) := by
      rw [Nat.pow_mul]
    have h243_256 : 243 ^ (k - 1) < 256 ^ (k - 1) :=
      pow_lt_pow_left_sl (by decide : 243 < 256) hk_sub_pos
    omega
  have hc_decomp : c = c % 2 ^ k + (c / 2 ^ k) * 2 ^ k := by
    have hdiv := Nat.div_add_mod c (2 ^ k)
    rw [Nat.mul_comm] at hdiv
    omega
  have hpar : ∀ j, j < k → parity j c = parity j (c % 2 ^ k) := by
    intro j hj
    have hadd := (iterT_add_mul_pow2 k (c / 2 ^ k) (c % 2 ^ k)).1 j hj
    rwa [← hc_decomp] at hadd
  have hodd_eq : oddCount k c = oddCount k (c % 2 ^ k) :=
    (oddCount_and_correction_eq_of_parity_eq k c (c % 2 ^ k) hpar).1
  have hmod_lt : c % 2 ^ k < 2 ^ k := Nat.mod_lt c (Nat.pow_pos (by decide))
  unfold survivingResidues
  rw [List.mem_filter, List.mem_range]
  refine ⟨hmod_lt, ?_⟩
  rw [← hodd_eq]
  exact decide_eq_true hcount

/-! ## A5 — Exact `{0, 1}^k` Identity, `bitPack` Bijection, Markov & Geometric Decay -/

/-- All binary vectors of length `k` over `{0, 1}`. -/
def allBinaryVecs : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 => (allBinaryVecs k).map (0 :: ·) ++ (allBinaryVecs k).map (1 :: ·)

/-- Sum of entries of a `List Nat` (Hamming weight for binary vectors). -/
def vecSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + vecSum xs

private theorem vecSum_le_of_mem_allBinaryVecs (k : Nat) :
    ∀ v ∈ allBinaryVecs k, vecSum v ≤ k := by
  induction k with
  | zero =>
    intro v hv
    simp [allBinaryVecs] at hv
    subst hv
    simp [vecSum]
  | succ k ih =>
    intro v hv
    simp only [allBinaryVecs, List.mem_append, List.mem_map] at hv
    rcases hv with ⟨v', hv', rfl⟩ | ⟨v', hv', rfl⟩
    · have := ih v' hv'
      simp [vecSum]; omega
    · have := ih v' hv'
      simp [vecSum]; omega

private theorem list_sum_append_nat (xs ys : List Nat) :
    (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.sum_cons, ih, Nat.add_assoc]

private theorem list_map_sum_append (xs ys : List (List Nat)) (f : List Nat → Nat) :
    ((xs ++ ys).map f).sum = (xs.map f).sum + (ys.map f).sum := by
  rw [List.map_append, list_sum_append_nat]

private theorem list_map_sum_congr {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x = g x) :
    (xs.map f).sum = (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h x (List.mem_cons_self _ _), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem list_map_sum_mul_left {α : Type} (c : Nat) (xs : List α) (f : α → Nat) :
    (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

/-- **A5a**: Exact `{0,1}^k` binomial weight identity by list induction:
    `∑_{v ∈ {0,1}^k} 5^{|v|} · 3^{k - |v|} = 8^k`. -/
theorem binary_vecs_weight_sum (k : Nat) :
    ((allBinaryVecs k).map (fun v => 5 ^ (vecSum v) * 3 ^ (k - vecSum v))).sum = 8 ^ k := by
  induction k with
  | zero =>
    simp [allBinaryVecs, vecSum]
  | succ k ih =>
    simp only [allBinaryVecs]
    rw [list_map_sum_append, List.map_map, List.map_map]
    have h0 :
        ((allBinaryVecs k).map ((fun v => 5 ^ vecSum v * 3 ^ (k + 1 - vecSum v)) ∘ (0 :: ·))).sum =
        3 * ((allBinaryVecs k).map (fun v => 5 ^ vecSum v * 3 ^ (k - vecSum v))).sum := by
      rw [← list_map_sum_mul_left]
      apply list_map_sum_congr
      intro v hv
      have hle := vecSum_le_of_mem_allBinaryVecs k v hv
      simp only [Function.comp_apply, vecSum, Nat.zero_add]
      have hsub : k + 1 - vecSum v = (k - vecSum v) + 1 := by omega
      rw [hsub, Nat.pow_succ 3 (k - vecSum v)]
      ac_rfl
    have h1 :
        ((allBinaryVecs k).map ((fun v => 5 ^ vecSum v * 3 ^ (k + 1 - vecSum v)) ∘ (1 :: ·))).sum =
        5 * ((allBinaryVecs k).map (fun v => 5 ^ vecSum v * 3 ^ (k - vecSum v))).sum := by
      rw [← list_map_sum_mul_left]
      apply list_map_sum_congr
      intro v hv
      have hle := vecSum_le_of_mem_allBinaryVecs k v hv
      simp only [Function.comp_apply, vecSum]
      have hsub : k + 1 - (1 + vecSum v) = k - vecSum v := by omega
      rw [hsub, Nat.add_comm 1 (vecSum v), Nat.pow_succ 5 (vecSum v)]
      ac_rfl
    rw [h0, h1, ih, ← Nat.add_mul, Nat.pow_succ, Nat.mul_comm (8 ^ k) 8]

/-- Ceiling of `5 * (k - 1) / 8` in pure `Nat`. -/
def ceil5Div8 (k : Nat) : Nat :=
  (5 * (k - 1) + 7) / 8

private theorem le_mul_eight_iff_ceil5Div8_le (k s : Nat) :
    5 * (k - 1) ≤ 8 * s ↔ ceil5Div8 k ≤ s := by
  unfold ceil5Div8
  omega

private theorem mem_heavyWords_iff_sl (L s w : Nat) :
    w ∈ HeavyWords L s ↔ w < 2 ^ L ∧ s ≤ hammingWeight w := by
  unfold HeavyWords
  rw [List.mem_filter, List.mem_range]
  simp

private theorem mem_survivingResidues_iff (k r : Nat) :
    r ∈ survivingResidues k ↔ r < 2 ^ k ∧ 5 * (k - 1) ≤ 8 * oddCount k r := by
  unfold survivingResidues
  rw [List.mem_filter, List.mem_range]
  simp

private theorem nodup_filter_sl {α : Type} (p : α → Bool) :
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

private theorem nodup_map_of_inj_on_sl {α β : Type} (f : α → β) :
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

private theorem filter_length_lt_of_mem_sl {α : Type} (p : α → Bool) :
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

private theorem mem_filter_of_mem_sl {α : Type} (p : α → Bool) :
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

private theorem nodup_subset_length_le_sl :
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
      filter_length_lt_of_mem_sl p ys x hx_mem (by simp [p])
    have hsub' : ∀ z : Nat, z ∈ xs → z ∈ ys' := by
      intro z hz
      have hne : x ≠ z := hnd.1 z hz
      have hpt : p z = true := by simp [p, Ne.symm hne]
      exact mem_filter_of_mem_sl p ys z (hsub z (List.mem_cons_of_mem _ hz)) hpt
    have hle := ih ys' hnd.2 hsub'
    simp only [List.length_cons]
    omega

/-- **A5b**: Exact bijection via `bitPack k 0` / `unbitPack k` identifies `survivingResidues k`
    with `HeavyWords k (ceil5Div8 k)`, preserving cardinality. -/
theorem survivingResidues_length_eq_heavyWords (k : Nat) :
    (survivingResidues k).length = (HeavyWords k (ceil5Div8 k)).length := by
  have hbij := bitPack_zero_bijection_lt_pow2 k
  have hnodup_range : (List.range (2 ^ k)).Nodup := List.nodup_range (2 ^ k)
  have hnodup_surv : (survivingResidues k).Nodup := nodup_filter_sl _ hnodup_range
  have hnodup_heavy : (HeavyWords k (ceil5Div8 k)).Nodup := nodup_filter_sl _ hnodup_range
  have hle1 : (survivingResidues k).length ≤ (HeavyWords k (ceil5Div8 k)).length := by
    let mapped := (survivingResidues k).map (bitPack k 0)
    have hnodup_map : mapped.Nodup := by
      apply nodup_map_of_inj_on_sl (bitPack k 0) hnodup_surv
      intro x hx y hy hxy
      rw [mem_survivingResidues_iff] at hx hy
      exact hbij.2.2.2.1 x y hx.1 hy.1 hxy
    have hsub : ∀ w, w ∈ mapped → w ∈ HeavyWords k (ceil5Div8 k) := by
      intro w hw
      rcases List.mem_map.mp hw with ⟨r, hr, rfl⟩
      rw [mem_survivingResidues_iff] at hr
      rw [mem_heavyWords_iff_sl]
      refine ⟨bitPack_lt_pow2 k 0 r, ?_⟩
      have hhw : hammingWeight (bitPack k 0 r) = oddCount k r := by
        simpa [iterT] using hammingWeight_bitPack_eq_oddCount k 0 r
      rw [hhw]
      exact (le_mul_eight_iff_ceil5Div8_le k (oddCount k r)).mp hr.2
    have hlen := nodup_subset_length_le_sl mapped (HeavyWords k (ceil5Div8 k)) hnodup_map hsub
    simpa [mapped, List.length_map] using hlen
  have hle2 : (HeavyWords k (ceil5Div8 k)).length ≤ (survivingResidues k).length := by
    let mapped := (HeavyWords k (ceil5Div8 k)).map (unbitPack k)
    have hnodup_map : mapped.Nodup := by
      apply nodup_map_of_inj_on_sl (unbitPack k) hnodup_heavy
      intro w₁ hw1 w₂ hw2 heq
      rw [mem_heavyWords_iff_sl] at hw1 hw2
      have hs1 := (hbij.2.1 w₁ hw1.1).2
      have hs2 := (hbij.2.1 w₂ hw2.1).2
      rw [← hs1, ← hs2, heq]
    have hsub : ∀ r, r ∈ mapped → r ∈ survivingResidues k := by
      intro r hr
      rcases List.mem_map.mp hr with ⟨w, hw, rfl⟩
      rw [mem_heavyWords_iff_sl] at hw
      have hspec := hbij.2.1 w hw.1
      rw [mem_survivingResidues_iff]
      refine ⟨hspec.1, ?_⟩
      have hhw : oddCount k (unbitPack k w) = hammingWeight w := by
        have h1 : hammingWeight (bitPack k 0 (unbitPack k w)) = oddCount k (unbitPack k w) := by
          simpa [iterT] using hammingWeight_bitPack_eq_oddCount k 0 (unbitPack k w)
        rw [hspec.2] at h1
        exact h1.symm
      rw [hhw]
      exact (le_mul_eight_iff_ceil5Div8_le k (hammingWeight w)).mpr hw.2
    have hlen := nodup_subset_length_le_sl mapped (survivingResidues k) hnodup_map hsub
    simpa [mapped, List.length_map] using hlen
  omega

private theorem filter_length_mul_le_sumUpTo_sl (p : Nat → Bool) (f : Nat → Nat) (C N : Nat)
    (h : ∀ w : Nat, w < N → p w = true → C ≤ f w) :
    C * ((List.range N).filter p).length ≤ sumUpTo f N := by
  induction N with
  | zero =>
    simp [sumUpTo]
  | succ N ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    have ih' := ih (fun w hw => h w (by omega))
    simp only [sumUpTo]
    cases hp : p N
    · have hlen0 : ([N].filter p).length = 0 := by simp [List.filter_cons, hp]
      rw [hlen0, Nat.add_zero]
      omega
    · have hlen1 : ([N].filter p).length = 1 := by simp [List.filter_cons, hp]
      rw [hlen1, Nat.mul_add, Nat.mul_one]
      have hN := h N (by omega) hp
      omega

private theorem sumUpTo_congr_sl (f g : Nat → Nat) (N : Nat)
    (h : ∀ u : Nat, u < N → f u = g u) : sumUpTo f N = sumUpTo g N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [sumUpTo]
    rw [ih (fun u hu => h u (by omega)), h N (by omega)]

/-- Direct link between `allBinaryVecs k` sum and `sumUpTo` over `2 ^ k`. -/
theorem binary_vecs_weight_sum_eq_sumUpTo (k : Nat) :
    ((allBinaryVecs k).map (fun v => 5 ^ (vecSum v) * 3 ^ (k - vecSum v))).sum =
      sumUpTo (fun w => 5 ^ hammingWeight w * 3 ^ (k - hammingWeight w)) (2 ^ k) := by
  have hcongr :
      sumUpTo (fun w => 5 ^ hammingWeight w * 3 ^ (k - hammingWeight w)) (2 ^ k) =
      sumUpTo (fun w => 3 ^ (k - hammingWeight w) * 5 ^ hammingWeight w) (2 ^ k) := by
    apply sumUpTo_congr_sl
    intro w _
    exact Nat.mul_comm _ _
  rw [binary_vecs_weight_sum k, hcongr, binomial_weight_sum 3 5 k]

/-- **A5c**: Markov bound on surviving residues:
    `#R_k · 5^{ceil5Div8 k} · 3^{k - ceil5Div8 k} ≤ 8^k`. -/
theorem survivingResidues_markov_bound (k : Nat) :
    (survivingResidues k).length * 5 ^ (ceil5Div8 k) * 3 ^ (k - ceil5Div8 k) ≤ 8 ^ k := by
  rw [survivingResidues_length_eq_heavyWords k]
  let s₀ := ceil5Div8 k
  have hsum_eq :
      sumUpTo (fun w => 5 ^ hammingWeight w * 3 ^ (k - hammingWeight w)) (2 ^ k) = 8 ^ k := by
    have hcongr :
        sumUpTo (fun w => 5 ^ hammingWeight w * 3 ^ (k - hammingWeight w)) (2 ^ k) =
        sumUpTo (fun w => 3 ^ (k - hammingWeight w) * 5 ^ hammingWeight w) (2 ^ k) := by
      apply sumUpTo_congr_sl
      intro w _
      exact Nat.mul_comm _ _
    rw [hcongr, binomial_weight_sum 3 5 k]
  have hmarkov :
      (5 ^ s₀ * 3 ^ (k - s₀)) * (HeavyWords k s₀).length ≤
      sumUpTo (fun w => 5 ^ hammingWeight w * 3 ^ (k - hammingWeight w)) (2 ^ k) := by
    unfold HeavyWords
    apply filter_length_mul_le_sumUpTo_sl
    intro w hw hp
    have hs : s₀ ≤ hammingWeight w := by simpa using hp
    have hle : hammingWeight w ≤ k := hammingWeight_le_of_lt_pow2 k w hw
    let d := hammingWeight w - s₀
    have h5_eq : hammingWeight w = s₀ + d := by dsimp [d]; omega
    have h3_eq : k - s₀ = (k - hammingWeight w) + d := by dsimp [d]; omega
    calc 5 ^ s₀ * 3 ^ (k - s₀)
        = 5 ^ s₀ * 3 ^ ((k - hammingWeight w) + d) := by rw [h3_eq]
      _ = 5 ^ s₀ * (3 ^ (k - hammingWeight w) * 3 ^ d) := by rw [Nat.pow_add]
      _ ≤ 5 ^ s₀ * (3 ^ (k - hammingWeight w) * 5 ^ d) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) d))
      _ = (5 ^ s₀ * 5 ^ d) * 3 ^ (k - hammingWeight w) := by ac_rfl
      _ = 5 ^ hammingWeight w * 3 ^ (k - hammingWeight w) := by rw [← Nat.pow_add, ← h5_eq]
  rw [hsum_eq] at hmarkov
  have hcomm : (HeavyWords k s₀).length * 5 ^ s₀ * 3 ^ (k - s₀) =
      (5 ^ s₀ * 3 ^ (k - s₀)) * (HeavyWords k s₀).length := by ac_rfl
  rw [hcomm]
  exact hmarkov

private theorem remainder_scale_bound (k : Nat) :
    8 ^ (k % 8) * (5 ^ 5 * 3 ^ 3) ^ (k / 8) ≤
    2 * 2 ^ (k % 8) * (5 ^ ceil5Div8 k * 3 ^ (k - ceil5Div8 k)) := by
  let q := k / 8
  let r := k % 8
  have hk_eq : k = 8 * q + r := by
    dsimp [q, r]
    have h := Nat.div_add_mod k 8
    omega
  have hr_lt : r < 8 := Nat.mod_lt k (by decide)
  have hpow_q : (5 ^ 5 * 3 ^ 3) ^ q = 5 ^ (5 * q) * 3 ^ (3 * q) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
  rw [show k / 8 = q from rfl, show k % 8 = r from rfl, hpow_q]
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7) with
    hr0 | hr1 | hr2 | hr3 | hr4 | hr5 | hr6 | hr7
  · -- r = 0
    rw [hr0]
    by_cases hq0 : q = 0
    · have hk0 : k = 0 := by omega
      rw [hq0, hk0]
      simp [ceil5Div8]
    · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
      have hk_eq0 : k = 8 * q := by omega
      have hceil : ceil5Div8 k = 5 * q := by
        unfold ceil5Div8
        have : 5 * (k - 1) + 7 = 8 * (5 * q) + 2 := by omega
        omega
      have hrem : k - ceil5Div8 k = 3 * q := by omega
      rw [hrem, hceil]
      simp only [Nat.pow_zero, Nat.one_mul, Nat.mul_one]
      have h2x : ∀ x : Nat, x ≤ 2 * x := fun x => by omega
      exact h2x _
  · -- r = 1
    rw [hr1]
    have hceil : ceil5Div8 k = 5 * q := by
      unfold ceil5Div8; omega
    have hrem : k - ceil5Div8 k = 3 * q + 1 := by omega
    rw [hrem, hceil, Nat.pow_succ 3 (3 * q)]
    have hL' : 8 ^ 1 * (5 ^ (5 * q) * 3 ^ (3 * q)) = 8 * (5 ^ (5 * q) * 3 ^ (3 * q)) := by
      simp
    have hR : 2 * 2 ^ 1 * (5 ^ (5 * q) * (3 ^ (3 * q) * 3)) = 12 * (5 ^ (5 * q) * 3 ^ (3 * q)) := by
      have : 2 * 2 ^ 1 * 3 = 12 := by decide
      calc 2 * 2 ^ 1 * (5 ^ (5 * q) * (3 ^ (3 * q) * 3))
          = (2 * 2 ^ 1 * 3) * (5 ^ (5 * q) * 3 ^ (3 * q)) := by ac_rfl
        _ = 12 * (5 ^ (5 * q) * 3 ^ (3 * q)) := by rw [this]
    rw [hL', hR]
    exact Nat.mul_le_mul_right _ (by decide)
  · -- r = 2
    rw [hr2]
    have hceil : ceil5Div8 k = 5 * q + 1 := by
      unfold ceil5Div8; omega
    have hrem : k - ceil5Div8 k = 3 * q + 1 := by omega
    rw [hrem, hceil, Nat.pow_succ 5 (5 * q), Nat.pow_succ 3 (3 * q)]
    have hL : 8 ^ 2 * (5 ^ (5 * q) * 3 ^ (3 * q)) = 64 * (5 ^ (5 * q) * 3 ^ (3 * q)) := by
      have : (8 ^ 2 : Nat) = 64 := by decide
      rw [this]
    have hR : 2 * 2 ^ 2 * (5 ^ (5 * q) * 5 * (3 ^ (3 * q) * 3)) = 120 * (5 ^ (5 * q) * 3 ^ (3 * q)) := by
      have : 2 * 2 ^ 2 * 5 * 3 = 120 := by decide
      calc 2 * 2 ^ 2 * (5 ^ (5 * q) * 5 * (3 ^ (3 * q) * 3))
          = (2 * 2 ^ 2 * 5 * 3) * (5 ^ (5 * q) * 3 ^ (3 * q)) := by ac_rfl
        _ = 120 * (5 ^ (5 * q) * 3 ^ (3 * q)) := by rw [this]
    rw [hL, hR]
    exact Nat.mul_le_mul_right _ (by decide)
  · -- r = 3
    rw [hr3]
    have hceil : ceil5Div8 k = 5 * q + 2 := by
      unfold ceil5Div8; omega
    have hrem : k - ceil5Div8 k = 3 * q + 1 := by omega
    rw [hrem, hceil, Nat.pow_add 5 (5 * q) 2, Nat.pow_succ 3 (3 * q)]
    have hL : 8 ^ 3 * (5 ^ (5 * q) * 3 ^ (3 * q)) = 512 * (5 ^ (5 * q) * 3 ^ (3 * q)) := by
      have : (8 ^ 3 : Nat) = 512 := by decide
      rw [this]
    have hR : 2 * 2 ^ 3 * (5 ^ (5 * q) * 5 ^ 2 * (3 ^ (3 * q) * 3)) = 1200 * (5 ^ (5 * q) * 3 ^ (3 * q)) := by
      have : 2 * 2 ^ 3 * 5 ^ 2 * 3 = 1200 := by decide
      calc 2 * 2 ^ 3 * (5 ^ (5 * q) * 5 ^ 2 * (3 ^ (3 * q) * 3))
          = (2 * 2 ^ 3 * 5 ^ 2 * 3) * (5 ^ (5 * q) * 3 ^ (3 * q)) := by ac_rfl
        _ = 1200 * (5 ^ (5 * q) * 3 ^ (3 * q)) := by rw [this]
    rw [hL, hR]
    exact Nat.mul_le_mul_right _ (by decide)
  · -- r = 4
    rw [hr4]
    have hceil : ceil5Div8 k = 5 * q + 2 := by
      unfold ceil5Div8; omega
    have hrem : k - ceil5Div8 k = 3 * q + 2 := by omega
    rw [hrem, hceil, Nat.pow_add 5 (5 * q) 2, Nat.pow_add 3 (3 * q) 2]
    have hL : 8 ^ 4 * (5 ^ (5 * q) * 3 ^ (3 * q)) = 4096 * (5 ^ (5 * q) * 3 ^ (3 * q)) := by
      have : (8 ^ 4 : Nat) = 4096 := by decide
      rw [this]
    have hR : 2 * 2 ^ 4 * (5 ^ (5 * q) * 5 ^ 2 * (3 ^ (3 * q) * 3 ^ 2)) =
        7200 * (5 ^ (5 * q) * 3 ^ (3 * q)) := by
      have : 2 * 2 ^ 4 * 5 ^ 2 * 3 ^ 2 = 7200 := by decide
      calc 2 * 2 ^ 4 * (5 ^ (5 * q) * 5 ^ 2 * (3 ^ (3 * q) * 3 ^ 2))
          = (2 * 2 ^ 4 * 5 ^ 2 * 3 ^ 2) * (5 ^ (5 * q) * 3 ^ (3 * q)) := by ac_rfl
        _ = 7200 * (5 ^ (5 * q) * 3 ^ (3 * q)) := by rw [this]
    rw [hL, hR]
    exact Nat.mul_le_mul_right _ (by decide)
  · -- r = 5
    rw [hr5]
    have hceil : ceil5Div8 k = 5 * q + 3 := by
      unfold ceil5Div8; omega
    have hrem : k - ceil5Div8 k = 3 * q + 2 := by omega
    rw [hrem, hceil, Nat.pow_add 5 (5 * q) 3, Nat.pow_add 3 (3 * q) 2]
    have hL : 8 ^ 5 * (5 ^ (5 * q) * 3 ^ (3 * q)) = 32768 * (5 ^ (5 * q) * 3 ^ (3 * q)) := by
      have : (8 ^ 5 : Nat) = 32768 := by decide
      rw [this]
    have hR : 2 * 2 ^ 5 * (5 ^ (5 * q) * 5 ^ 3 * (3 ^ (3 * q) * 3 ^ 2)) =
        72000 * (5 ^ (5 * q) * 3 ^ (3 * q)) := by
      have : 2 * 2 ^ 5 * 5 ^ 3 * 3 ^ 2 = 72000 := by decide
      calc 2 * 2 ^ 5 * (5 ^ (5 * q) * 5 ^ 3 * (3 ^ (3 * q) * 3 ^ 2))
          = (2 * 2 ^ 5 * 5 ^ 3 * 3 ^ 2) * (5 ^ (5 * q) * 3 ^ (3 * q)) := by ac_rfl
        _ = 72000 * (5 ^ (5 * q) * 3 ^ (3 * q)) := by rw [this]
    rw [hL, hR]
    exact Nat.mul_le_mul_right _ (by decide)
  · -- r = 6
    rw [hr6]
    have hceil : ceil5Div8 k = 5 * q + 4 := by
      unfold ceil5Div8; omega
    have hrem : k - ceil5Div8 k = 3 * q + 2 := by omega
    rw [hrem, hceil, Nat.pow_add 5 (5 * q) 4, Nat.pow_add 3 (3 * q) 2]
    have hL : 8 ^ 6 * (5 ^ (5 * q) * 3 ^ (3 * q)) = 262144 * (5 ^ (5 * q) * 3 ^ (3 * q)) := by
      have : (8 ^ 6 : Nat) = 262144 := by decide
      rw [this]
    have hR : 2 * 2 ^ 6 * (5 ^ (5 * q) * 5 ^ 4 * (3 ^ (3 * q) * 3 ^ 2)) =
        720000 * (5 ^ (5 * q) * 3 ^ (3 * q)) := by
      have : 2 * 2 ^ 6 * 5 ^ 4 * 3 ^ 2 = 720000 := by decide
      calc 2 * 2 ^ 6 * (5 ^ (5 * q) * 5 ^ 4 * (3 ^ (3 * q) * 3 ^ 2))
          = (2 * 2 ^ 6 * 5 ^ 4 * 3 ^ 2) * (5 ^ (5 * q) * 3 ^ (3 * q)) := by ac_rfl
        _ = 720000 * (5 ^ (5 * q) * 3 ^ (3 * q)) := by rw [this]
    rw [hL, hR]
    exact Nat.mul_le_mul_right _ (by decide)
  · -- r = 7
    rw [hr7]
    have hceil : ceil5Div8 k = 5 * q + 4 := by
      unfold ceil5Div8; omega
    have hrem : k - ceil5Div8 k = 3 * q + 3 := by omega
    rw [hrem, hceil, Nat.pow_add 5 (5 * q) 4, Nat.pow_add 3 (3 * q) 3]
    have hL : 8 ^ 7 * (5 ^ (5 * q) * 3 ^ (3 * q)) = 2097152 * (5 ^ (5 * q) * 3 ^ (3 * q)) := by
      have : (8 ^ 7 : Nat) = 2097152 := by decide
      rw [this]
    have hR : 2 * 2 ^ 7 * (5 ^ (5 * q) * 5 ^ 4 * (3 ^ (3 * q) * 3 ^ 3)) =
        4320000 * (5 ^ (5 * q) * 3 ^ (3 * q)) := by
      have : 2 * 2 ^ 7 * 5 ^ 4 * 3 ^ 3 = 4320000 := by decide
      calc 2 * 2 ^ 7 * (5 ^ (5 * q) * 5 ^ 4 * (3 ^ (3 * q) * 3 ^ 3))
          = (2 * 2 ^ 7 * 5 ^ 4 * 3 ^ 3) * (5 ^ (5 * q) * 3 ^ (3 * q)) := by ac_rfl
        _ = 4320000 * (5 ^ (5 * q) * 3 ^ (3 * q)) := by rw [this]
    rw [hL, hR]
    exact Nat.mul_le_mul_right _ (by decide)

/-- **A5d**: Exact geometric density decay bound (`C = 2`, all `k : Nat`):
    `#R_k · 21600000^{k / 8} ≤ 2 · 2^k · 16777216^{k / 8}`. -/
theorem survivingResidues_geometric_bound (k : Nat) :
    (survivingResidues k).length * 21600000 ^ (k / 8) ≤ 2 * 2 ^ k * 16777216 ^ (k / 8) := by
  let L := (survivingResidues k).length
  let q := k / 8
  let r := k % 8
  have hk_eq : k = 8 * q + r := by
    dsimp [q, r]
    have h := Nat.div_add_mod k 8
    omega
  have h216 : (21600000 : Nat) = (5 ^ 5 * 3 ^ 3) * 2 ^ 8 := by decide
  have h167 : (16777216 : Nat) = 8 ^ 8 := by decide
  have h2k : 2 ^ k = 2 ^ r * (2 ^ 8) ^ q := by
    rw [hk_eq, Nat.pow_add, Nat.pow_mul, Nat.mul_comm]
  have h8k : 8 ^ k = 8 ^ r * 16777216 ^ q := by
    rw [hk_eq, Nat.pow_add, Nat.pow_mul, ← h167, Nat.mul_comm]
  have hrem := remainder_scale_bound k
  have hmul :
      (L * (2 ^ 8) ^ q) * (8 ^ r * (5 ^ 5 * 3 ^ 3) ^ q) ≤
      (L * (2 ^ 8) ^ q) * (2 * 2 ^ r * (5 ^ ceil5Div8 k * 3 ^ (k - ceil5Div8 k))) :=
    Nat.mul_le_mul_left _ hrem
  have hmarkov := survivingResidues_markov_bound k
  have hmarkov' :
      (2 * (2 ^ r * (2 ^ 8) ^ q)) * (L * 5 ^ ceil5Div8 k * 3 ^ (k - ceil5Div8 k)) ≤
      (2 * (2 ^ r * (2 ^ 8) ^ q)) * 8 ^ k :=
    Nat.mul_le_mul_left _ hmarkov
  have hL_eq :
      (L * (2 ^ 8) ^ q) * (8 ^ r * (5 ^ 5 * 3 ^ 3) ^ q) =
      (L * 21600000 ^ q) * 8 ^ r := by
    rw [h216, Nat.mul_pow (5 ^ 5 * 3 ^ 3) (2 ^ 8) q]; ac_rfl
  have hM_eq :
      (L * (2 ^ 8) ^ q) * (2 * 2 ^ r * (5 ^ ceil5Div8 k * 3 ^ (k - ceil5Div8 k))) =
      (2 * (2 ^ r * (2 ^ 8) ^ q)) * (L * 5 ^ ceil5Div8 k * 3 ^ (k - ceil5Div8 k)) := by
    ac_rfl
  have hR_eq :
      (2 * (2 ^ r * (2 ^ 8) ^ q)) * 8 ^ k =
      (2 * 2 ^ k * 16777216 ^ q) * 8 ^ r := by
    rw [← h2k, h8k]; ac_rfl
  have hcombined : (L * 21600000 ^ q) * 8 ^ r ≤ (2 * 2 ^ k * 16777216 ^ q) * 8 ^ r := by
    rw [← hL_eq, ← hR_eq]
    exact Nat.le_trans hmul (by rw [hM_eq]; exact hmarkov')
  exact le_of_mul_le_mul_right_sl hcombined (Nat.pow_pos (by decide))

/-! ## Master Theorem — `exceptional_min_localized` -/

/-- **Master Theorem (Track A — Seed Localization)**:
    Any nonempty `ExceptionalSet` has a minimum element `c` satisfying:
    - **A3**: `IsMinExceptional c`, `NeverBelow c`, `c % 2 = 1`, `c % 4 = 3`, `c % 3 ≠ 2`,
      and `∀ y, ExceptionalSet y → y % 3 = 2 → 3 * c + 1 ≤ 2 * y`;
    - **A4**: `∀ 1 ≤ k ≤ c, c % 2^k ∈ survivingResidues k`;
    - **A5**: Markov bound and exact geometric density decay `C = 2` for `#R_k`. -/
theorem exceptional_min_localized (hE : ∃ n : Nat, ExceptionalSet n) :
    ∃ c : Nat,
      IsMinExceptional c ∧
      NeverBelow c ∧
      c % 2 = 1 ∧
      c % 4 = 3 ∧
      c % 3 ≠ 2 ∧
      (∀ y : Nat, ExceptionalSet y → y % 3 = 2 → 3 * c + 1 ≤ 2 * y) ∧
      (∀ k : Nat, 1 ≤ k → k ≤ c → c % 2 ^ k ∈ survivingResidues k) ∧
      (∀ k : Nat, (survivingResidues k).length * 5 ^ (ceil5Div8 k) * 3 ^ (k - ceil5Div8 k) ≤ 8 ^ k) ∧
      (∀ k : Nat, (survivingResidues k).length * 21600000 ^ (k / 8) ≤ 2 * 2 ^ k * 16777216 ^ (k / 8)) := by
  obtain ⟨c, hc⟩ := exists_min_exceptional hE
  obtain ⟨hnb, hm2, hm4, hm3, hpred⟩ := min_exceptional_constraints hc
  refine ⟨c, hc, hnb, hm2, hm4, hm3, hpred, ?_, ?_, ?_⟩
  · intro k hk1 hkc
    exact min_exceptional_residue_localized hc hk1 hkc
  · exact survivingResidues_markov_bound
  · exact survivingResidues_geometric_bound

end CollatzResearch
