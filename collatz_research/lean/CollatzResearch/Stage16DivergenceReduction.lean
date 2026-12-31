import CollatzResearch.Core
import CollatzResearch.Bernstein
import CollatzResearch.MinimalObstruction
import CollatzResearch.HalfDecomposition
import CollatzResearch.Half1Reduction
import CollatzResearch.ExceptionalSetStructure
import CollatzResearch.SymmetryObstruction

/-!
# Stage 16 Phase 0 & Track B1: Pure Half I Divergence Reduction (`Stage16DivergenceReduction.lean`)

Pure-`Init` Lean `v4.14.0` formalization (zero Mathlib, zero `sorry`, zero custom axioms)
of the Phase 0 Half I (`E_div = ∅`) reduction blueprint (`44_0_HALF1_FOUNDATION.md`) and
the Track B1 multi-step upward macro-tree lower-bound upgrade (`44B1_UPWARD_TREE_LOWER.md`):

1. **`P0-Thm-1.1`**: `(P2) → (P1)` (`bounded_of_bounded_strict_tail_seeds`, `eDiv_empty_of_finite_sigma_gt`).
2. **`P0-Lem-1.2-1.3-Thm-1.4`**: Cycle-basin finiteness of `Σ_∞^>`, `(P1) ↔ (P2)` under bounded cycles,
   cycle minimum congruences (`c_min % 4 = 3`, `c_min % 3 ≠ 0`), Cases A/B/C explicit pre-periodic
   predecessors (`mod 3 = 2`, `mod 9 = 4`, `k ≤ 3` impossibility for `1, 7 mod 9`, `10 mod 81`,
   `205 mod 2187`), and Theorem 1.4 3-adic obstruction via `TZ`/`iterTZ`.
3. **`P0-Thm-2.1`**: `3/2`-dense tail-minimum tower `{m_j}` on `E_div`, all-scale root localization
   `a' ∈ [Y, 3Y/2 - 1]`, and `3n - 1` `{1, 5, 17}` contrast (`A_Y^- = ∅` for `Y ≥ 18`).
4. **`P0-Lem-3.1-Cor-3.2-Thm-3.3-3.4`**: `upChild0`/`upChild1` upward invariants, `NeverBelowY`
   preservation and `Nodup` (explicitly enforcing `Odd m ∧ 3 ≤ m`), symmetric `upBranchList`
   (`43^9 / 2^49`), asymmetric `upBranchBudget` (`43^11 * N(B)^49 ≥ (B+1)^11`), and
   `eDiv_empty_of_sparse_A_Y` reduction.
5. **`B1-Thm-B1`**: Multi-step upward macro-tree pure-`Nat` Minkowski Collatz–Wielandt theorem
   `cw_certificate_sound` + verified `K = 5, β_up = 29/50 = 0.58` certificate (`certK5_valid`).
-/

namespace CollatzResearch

/-! ## Local Pure-`Init` Arithmetic & List Helpers -/

private theorem iterT_add_s16 (a b n : Nat) : iterT (a + b) n = iterT b (iterT a n) := by
  induction a generalizing n with
  | zero => simp [iterT]
  | succ a ih =>
    rw [Nat.succ_add, iterT, iterT, ih]

private theorem iterTMinus_add_s16 (a b n : Nat) :
    iterTMinus (a + b) n = iterTMinus b (iterTMinus a n) := by
  induction a generalizing n with
  | zero => simp [iterTMinus]
  | succ a ih =>
    rw [Nat.succ_add, iterTMinus, iterTMinus, ih]

private theorem nat_exists_least_s16 (P : Nat → Prop) (hEx : ∃ n, P n) :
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

private theorem le_of_mul_le_mul_right_s16 {a b c : Nat} (h : a * c ≤ b * c) (hc : 0 < c) :
    a ≤ b :=
  Nat.le_of_mul_le_mul_left (by rw [Nat.mul_comm c a, Nat.mul_comm c b]; exact h) hc

private theorem pow_le_pow_cancel_left_s16 {a b q : Nat} (hq : 1 ≤ q) (h : a ^ q ≤ b ^ q) :
    a ≤ b := by
  apply Classical.byContradiction
  intro hnot
  have hlt : b < a := by omega
  have hpow_lt : b ^ q < a ^ q := by
    cases q with
    | zero => omega
    | succ q' =>
      clear hq h hnot
      induction q' with
      | zero => simpa using hlt
      | succ q'' ih =>
        rw [Nat.pow_succ b (q'' + 1), Nat.pow_succ a (q'' + 1)]
        have hb0 : 0 < a ^ (q'' + 1) := Nat.pow_pos (by omega)
        have h1 : b ^ (q'' + 1) * b ≤ a ^ (q'' + 1) * b :=
          Nat.mul_le_mul_right b (Nat.le_of_lt ih)
        have h2 : a ^ (q'' + 1) * b < a ^ (q'' + 1) * a :=
          Nat.mul_lt_mul_of_pos_left hlt hb0
        exact Nat.lt_of_le_of_lt h1 h2
  omega

private theorem list_nodup_append_s16 {xs ys : List Nat}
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

private theorem list_nodup_map_on_s16 {xs : List Nat} {f : Nat → Nat} {P : Nat → Prop}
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

/-! ## Section 1: `P0-Thm-1.1` (`(P2) → (P1)`) -/

/-- Non-strict infinite-stopping-time seeds `Σ_∞ := {n ≥ 1 | ∀ k ≥ 1, n ≤ T^k(n)}`. -/
def SigmaInf (n : Nat) : Prop :=
  1 ≤ n ∧ ∀ k : Nat, 1 ≤ k → n ≤ iterT k n

/-- Strict infinite-stopping-time seeds `Σ_∞^> := {n ≥ 1 | ∀ k ≥ 1, n < T^k(n)}`. -/
def SigmaInfStrict (n : Nat) : Prop :=
  1 ≤ n ∧ ∀ k : Nat, 1 ≤ k → n < iterT k n

/-- `(P1)` (Half I): every `n ≥ 1` has a bounded forward `T`-orbit. -/
def Half1P1 : Prop :=
  ∀ n : Nat, 1 ≤ n → BoundedOrbit n

/-- `(P2)`: `Σ_∞^>` is bounded above (equivalently finite). -/
def Half1P2 : Prop :=
  ∃ M : Nat, ∀ n : Nat, M ≤ n → ¬ SigmaInfStrict n

/-- Divergent component `E_div := {n ≥ 1 | ¬ BoundedOrbit n}`. -/
def InEDiv (n : Nat) : Prop :=
  1 ≤ n ∧ ¬ BoundedOrbit n

/-- `E_div = ∅`. -/
def EDivEmpty : Prop :=
  ∀ n : Nat, ¬ InEDiv n

theorem half1P1_iff_eDivEmpty : Half1P1 ↔ EDivEmpty := by
  constructor
  · intro hP1 n ⟨hn, hno⟩
    exact hno (hP1 n hn)
  · intro hE n hn
    apply Classical.byContradiction
    intro hno
    exact hE n ⟨hn, hno⟩

theorem half1P1_iff_evPer_all :
    Half1P1 ↔ ∀ n : Nat, 1 ≤ n → EventuallyPeriodicOrbit n := by
  constructor
  · intro h n hn
    exact (bounded_iff_evPer_orbit n).mp (h n hn)
  · intro h n hn
    exact (bounded_iff_evPer_orbit n).mpr (h n hn)

/-- **`P0-Thm-1.1` (`(P2) → (P1)`, bounded-orbit form)**:
    If `Σ_∞^>` is bounded above, then every `n ≥ 1` has a bounded orbit. -/
theorem bounded_of_bounded_strict_tail_seeds (hP2 : Half1P2) : Half1P1 := by
  rcases hP2 with ⟨M, hM⟩
  intro n hn
  rw [bounded_iff_evPer_orbit]
  apply Classical.byContradiction
  intro hno
  obtain ⟨n₀, hn₀_ge, hn₀_min⟩ := exists_tail_minimum_ge hno (max M 1)
  have hgeM : M ≤ n₀ := Nat.le_trans (Nat.le_max_left M 1) hn₀_ge
  have hge1 : 1 ≤ n₀ := Nat.le_trans (Nat.le_max_right M 1) hn₀_ge
  exact hM n₀ hgeM ⟨hge1, hn₀_min⟩

/-- **`P0-Thm-1.1` (`(P2) → (P1)`, `E_div = ∅` form)**. -/
theorem eDiv_empty_of_finite_sigma_gt (hP2 : Half1P2) : EDivEmpty :=
  half1P1_iff_eDivEmpty.mp (bounded_of_bounded_strict_tail_seeds hP2)

/-! ## Section 2: `P0-Lem-1.2-1.3-Thm-1.4` (Cycle Basins, Mod-9 Cases & 3-Adic Obstruction) -/

/-- A nontrivial pure cycle minimum `cMin ≥ 2` of period `p ≥ 1`. -/
def IsCycleMin (cMin p : Nat) : Prop :=
  2 ≤ cMin ∧ 1 ≤ p ∧ iterT p cMin = cMin ∧ ∀ k : Nat, cMin ≤ iterT k cMin

/-- Preimage basin `Pred*(cMin)` of a cycle passing through `cMin`. -/
def InCycleBasin (cMin n : Nat) : Prop :=
  1 ≤ n ∧ ∃ t : Nat, iterT t n = cMin

/-- **`P0-Lem-1.2` (1a)**: No periodic point belongs to `Σ_∞^>`. -/
theorem cycleMin_not_sigmaInfStrict {cMin p : Nat} (hp : 1 ≤ p) (hcyc : iterT p cMin = cMin) :
    ¬ SigmaInfStrict cMin := by
  intro ⟨_, hgt⟩
  have := hgt p hp
  rw [hcyc] at this
  omega

/-- **`P0-Lem-1.2` (1b)**: Every `n ∈ Σ_∞^> ∩ Pred*(γ)` satisfies `n < c_min` (finite subset). -/
theorem cycleBasin_sigmaInfStrict_lt {cMin p n : Nat}
    (hc : IsCycleMin cMin p) (hbas : InCycleBasin cMin n) (hs : SigmaInfStrict n) :
    n < cMin := by
  rcases hbas with ⟨_, t, ht⟩
  cases t with
  | zero =>
    simp [iterT] at ht
    subst ht
    exact False.elim (cycleMin_not_sigmaInfStrict hc.2.1 hc.2.2.1 hs)
  | succ t' =>
    have hlt := hs.2 (t' + 1) (by omega)
    rw [ht] at hlt
    exact hlt

/-- **`P0-Lem-1.2` (3)**: Under `(P1)` and boundedness of cycle minima, `(P2)` holds. -/
theorem p1_implies_p2_of_bounded_cycles (hP1 : Half1P1)
    (hBdd : ∃ C : Nat, ∀ cMin p : Nat, IsCycleMin cMin p → cMin ≤ C) :
    Half1P2 := by
  rcases hBdd with ⟨C, hC⟩
  refine ⟨C + 1, fun n hn hs => ?_⟩
  have hev := (bounded_iff_evPer_orbit n).mp (hP1 n hs.1)
  rcases hev with ⟨N, p, hp, hper⟩
  have hfold : ∀ q r : Nat, iterT (N + q * p + r) n = iterT (N + r) n := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      have h1 : N + (q + 1) * p + r = (N + p) + (q * p + r) := by rw [Nat.succ_mul]; omega
      have h2 : N + q * p + r = N + (q * p + r) := by omega
      rw [h1, iterT_add_s16, hper, ← iterT_add_s16, ← h2]
      exact ih r
  let InCyc : Nat → Prop := fun v => ∃ j : Nat, j < p ∧ iterT (N + j) n = v
  have hEx : ∃ v, InCyc v := ⟨iterT N n, 0, hp, by simp⟩
  obtain ⟨cMin, ⟨j₀, hj₀, hceq⟩, hleast⟩ := nat_exists_least_s16 InCyc hEx
  have hcMin_pos : 1 ≤ cMin := by rw [← hceq]; exact iterT_pos (N + j₀) hs.1
  have hcyc : iterT p cMin = cMin := by
    rw [← hceq, ← iterT_add_s16]
    have h1 : N + j₀ + p = N + 1 * p + j₀ := by omega
    rw [h1, hfold 1 j₀]
  have hmin_all : ∀ k : Nat, cMin ≤ iterT k cMin := by
    intro k
    rw [← hceq, ← iterT_add_s16]
    have hk_eq : N + j₀ + k = N + ((j₀ + k) / p) * p + ((j₀ + k) % p) := by
      have hdiv := Nat.div_add_mod (j₀ + k) p
      rw [Nat.mul_comm] at hdiv
      omega
    rw [hk_eq, hfold]
    apply Classical.byContradiction
    intro hlt
    exact hleast _ (by omega) ⟨(j₀ + k) % p, Nat.mod_lt _ hp, rfl⟩
  by_cases hc1 : cMin = 1
  · have hhit1 : iterT (N + j₀) n = 1 := by rw [hceq, hc1]
    cases hNj : N + j₀ with
    | zero =>
      rw [hNj] at hhit1
      simp only [iterT] at hhit1
      have h2 := hs.2 2 (by decide)
      have h1_2 : iterT 2 1 = 1 := by decide
      rw [hhit1, h1_2] at h2
      omega
    | succ m =>
      rw [hNj] at hhit1
      have hlt := hs.2 (m + 1) (by omega)
      rw [hhit1] at hlt
      omega
  · have hcMin_ge2 : 2 ≤ cMin := by omega
    have hIsCyc : IsCycleMin cMin p := ⟨hcMin_ge2, hp, hcyc, hmin_all⟩
    have hleC := hC cMin p hIsCyc
    have hbas : InCycleBasin cMin n := ⟨hs.1, N + j₀, hceq⟩
    have hlt_c := cycleBasin_sigmaInfStrict_lt hIsCyc hbas hs
    omega

/-- **`P0-Lem-1.2` (2)**: `(P1) ∧ ¬(P2)` forces arbitrarily large cycle minima. -/
theorem p1_and_not_p2_implies_unbounded_cycles (hP1 : Half1P1) (hnotP2 : ¬ Half1P2) :
    ∀ C : Nat, ∃ cMin p : Nat, IsCycleMin cMin p ∧ C < cMin := by
  intro C
  apply Classical.byContradiction
  intro hnone
  apply hnotP2
  apply p1_implies_p2_of_bounded_cycles hP1
  refine ⟨C, fun cMin p hc => ?_⟩
  apply Classical.byContradiction
  intro hgt
  exact hnone ⟨cMin, p, hc, by omega⟩

/-- **`P0-Lem-1.3`**: Any nontrivial cycle minimum `cMin ≥ 2` satisfies `cMin % 4 = 3`. -/
theorem cycleMin_mod4_eq_three {cMin p : Nat} (hc : IsCycleMin cMin p) : cMin % 4 = 3 := by
  rcases hc with ⟨hc2, _, _, hmin⟩
  by_cases hev : cMin % 2 = 0
  · have hT : T cMin = cMin / 2 := by unfold T; simp [hev]
    have hle := hmin 1
    change cMin ≤ T cMin at hle
    rw [hT] at hle
    omega
  · by_cases hm4 : cMin % 4 = 1
    · let q := cMin / 4
      have h1 : T cMin = 6 * q + 2 := by
        unfold T
        simp [hev]
        omega
      have h2 : T (T cMin) = 3 * q + 1 := by
        rw [h1]
        unfold T
        have hev2 : (6 * q + 2) % 2 = 0 := by omega
        simp [hev2]
        omega
      have hle := hmin 2
      change cMin ≤ T (T cMin) at hle
      rw [h2] at hle
      omega
    · omega

/-- **`P0-Lem-1.3`**: Any nontrivial cycle minimum `cMin ≥ 2` satisfies `cMin % 3 ≠ 0`. -/
theorem cycleMin_mod3_ne_zero {cMin p : Nat} (hc : IsCycleMin cMin p) : cMin % 3 ≠ 0 := by
  have hm4 := cycleMin_mod4_eq_three hc
  rcases hc with ⟨_, hp, hcyc, _⟩
  have hodd : cMin % 2 = 1 := by omega
  have hT3 : T cMin % 3 ≠ 0 := T_mod3_ne_zero_of_odd hodd
  have hp_eq : p = 1 + (p - 1) := by omega
  rw [hp_eq, iterT_add_s16] at hcyc
  have hiter3 : ∀ k x : Nat, x % 3 ≠ 0 → iterT k x % 3 ≠ 0 := by
    intro k
    induction k with
    | zero => intro x hx; simpa [iterT] using hx
    | succ k ih =>
      intro x hx
      rw [iterT]
      exact ih (T x) (T_mod3_ne_zero_of_mod3_ne_zero hx)
  have hres := hiter3 (p - 1) (iterT 1 cMin) (by simpa [iterT] using hT3)
  rwa [hcyc] at hres

/-- Helper: if `iterT d n = cMin` and `∀ j, 1 ≤ j → j ≤ d → n < iterT j n`,
    and `IsCycleMin cMin p`, then `SigmaInfStrict n`. -/
private theorem sigmaInfStrict_of_enters_cycleMin {cMin p n d : Nat}
    (hc : IsCycleMin cMin p) (hn1 : 1 ≤ n) (hn_lt : n < cMin)
    (hd : iterT d n = cMin) (hprefix : ∀ j : Nat, 1 ≤ j → j ≤ d → n < iterT j n) :
    SigmaInfStrict n := by
  refine ⟨hn1, fun k hk1 => ?_⟩
  by_cases hkd : k ≤ d
  · exact hprefix k hk1 hkd
  · have hsplit : k = d + (k - d) := by omega
    rw [hsplit, iterT_add_s16, hd]
    exact Nat.lt_of_lt_of_le hn_lt (hc.2.2.2 (k - d))

/-- **Case A (`c_min ≡ 2 (mod 3)`)**: `n = (2*c_min - 1)/3 < c_min` enters `γ` at step 1 and lies in `Σ_∞^>`. -/
theorem cycleMin_caseA_mod3_eq_two {cMin p : Nat}
    (hc : IsCycleMin cMin p) (hmod : cMin % 3 = 2) :
    let n := (2 * cMin - 1) / 3
    1 ≤ n ∧ n % 2 = 1 ∧ n < cMin ∧ T n = cMin ∧ SigmaInfStrict n := by
  have hc2 := hc.1
  let n := (2 * cMin - 1) / 3
  have h3n : 3 * n = 2 * cMin - 1 := by dsimp [n]; omega
  have hn1 : 1 ≤ n := by omega
  have hn_odd : n % 2 = 1 := by omega
  have hn_lt : n < cMin := by omega
  have hTn : T n = cMin := by
    unfold T
    have hne : n % 2 ≠ 0 := by omega
    simp [hne]
    omega
  have hsig : SigmaInfStrict n := by
    have hiter1 : iterT 1 n = cMin := hTn
    refine sigmaInfStrict_of_enters_cycleMin hc hn1 hn_lt hiter1 ?_
    intro j hj1 hjle
    have hj_eq : j = 1 := by omega
    subst hj_eq
    simpa [iterT, hTn] using hn_lt
  exact ⟨hn1, hn_odd, hn_lt, hTn, hsig⟩

/-- **Case B (`c_min ≡ 4 (mod 9)`)**: `n = (8*c_min - 5)/9 < c_min` enters `γ` at step 3 and lies in `Σ_∞^>`. -/
theorem cycleMin_caseB_mod9_eq_four {cMin p : Nat}
    (hc : IsCycleMin cMin p) (hmod : cMin % 9 = 4) :
    let n := (8 * cMin - 5) / 9
    1 ≤ n ∧ n % 2 = 1 ∧ n < cMin ∧ iterT 3 n = cMin ∧ SigmaInfStrict n := by
  have hc2 := hc.1
  let t := cMin / 9
  have hc_eq : cMin = 9 * t + 4 := by dsimp [t]; omega
  let n := (8 * cMin - 5) / 9
  have hn_eq : n = 8 * t + 3 := by dsimp [n, t]; omega
  have hn1 : 1 ≤ n := by omega
  have hn_odd : n % 2 = 1 := by omega
  have hn_lt : n < cMin := by omega
  have hT1 : T n = 12 * t + 5 := by
    unfold T
    have hne : n % 2 ≠ 0 := by omega
    simp [hne]
    omega
  have hT2 : T (12 * t + 5) = 18 * t + 8 := by
    unfold T
    have hne : (12 * t + 5) % 2 ≠ 0 := by omega
    simp [hne]
    omega
  have hT3 : T (18 * t + 8) = cMin := by
    unfold T
    have hev : (18 * t + 8) % 2 = 0 := by omega
    simp [hev]
    omega
  have hiter3 : iterT 3 n = cMin := by
    simp [iterT, hT1, hT2, hT3]
  have hsig : SigmaInfStrict n := by
    refine sigmaInfStrict_of_enters_cycleMin hc hn1 hn_lt hiter3 ?_
    intro j hj1 hj3
    have hj_cases : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj_cases with rfl | rfl | rfl
    · change n < T n; rw [hT1]; omega
    · change n < T (T n); rw [hT1, hT2]; omega
    · rw [hiter3]; exact hn_lt
  exact ⟨hn1, hn_odd, hn_lt, hiter3, hsig⟩

/-- **Case C.1 (`k ≤ 3` impossibility for `c_min ≡ 1, 7 (mod 9)`)**:
    For ANY `1 ≤ n < c_min` and `1 ≤ k ≤ 3`, `T^k(n) ≠ c_min` when `c_min % 9 ∈ {1, 7}`. -/
theorem k_le_3_preimage_lt_impossible_mod9_1_7 {cMin n k : Nat}
    (hn1 : 1 ≤ n) (hnlt : n < cMin) (hmod : cMin % 9 = 1 ∨ cMin % 9 = 7)
    (hk1 : 1 ≤ k) (hk3 : k ≤ 3) :
    iterT k n ≠ cMin := by
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · -- k = 1
    change T n ≠ cMin
    unfold T
    split <;> omega
  · -- k = 2
    change T (T n) ≠ cMin
    unfold T
    by_cases h0 : n % 2 = 0
    · simp only [h0, ite_true]
      by_cases h1 : (n / 2) % 2 = 0 <;> simp only [h1, ite_true, ite_false] <;> omega
    · simp only [h0, ite_false]
      by_cases h1 : ((3 * n + 1) / 2) % 2 = 0 <;> simp only [h1, ite_true, ite_false] <;> omega
  · -- k = 3
    change T (T (T n)) ≠ cMin
    unfold T
    by_cases h0 : n % 2 = 0
    · simp only [h0, ite_true]
      by_cases h1 : (n / 2) % 2 = 0
      · simp only [h1, ite_true]
        by_cases h2 : (n / 2 / 2) % 2 = 0 <;> simp only [h2, ite_true, ite_false] <;> omega
      · simp only [h1, ite_false]
        by_cases h2 : ((3 * (n / 2) + 1) / 2) % 2 = 0 <;>
          simp only [h2, ite_true, ite_false] <;> omega
    · simp only [h0, ite_false]
      by_cases h1 : ((3 * n + 1) / 2) % 2 = 0
      · simp only [h1, ite_true]
        by_cases h2 : (((3 * n + 1) / 2) / 2) % 2 = 0 <;>
          simp only [h2, ite_true, ite_false] <;> omega
      · simp only [h1, ite_false]
        by_cases h2 : ((3 * ((3 * n + 1) / 2) + 1) / 2) % 2 = 0 <;>
          simp only [h2, ite_true, ite_false] <;> omega

/-- **Case C.2a (`10 mod 81`, `(k, S) = (6, 4)`)**:
    Explicit pre-periodic predecessor `n = (64*c_min - 73)/81 < c_min` in `Σ_∞^>`. -/
theorem cycleMin_caseC_mod81_eq_10 {cMin p : Nat}
    (hc : IsCycleMin cMin p) (hmod : cMin % 81 = 10) :
    let n := (64 * cMin - 73) / 81
    1 ≤ n ∧ n % 2 = 1 ∧ n < cMin ∧ iterT 6 n = cMin ∧
    (∀ j : Nat, 1 ≤ j → j ≤ 6 → n < iterT j n) ∧ SigmaInfStrict n := by
  let t := cMin / 81
  have hc_eq : cMin = 81 * t + 10 := by dsimp [t]; omega
  let n := (64 * cMin - 73) / 81
  have hn_eq : n = 64 * t + 7 := by dsimp [n, t]; omega
  have hn1 : 1 ≤ n := by omega
  have hn_odd : n % 2 = 1 := by omega
  have hn_lt : n < cMin := by omega
  have h1 : T n = 96 * t + 11 := by unfold T; simp [show n % 2 ≠ 0 by omega]; omega
  have h2 : T (96 * t + 11) = 144 * t + 17 := by
    unfold T; simp [show (96 * t + 11) % 2 ≠ 0 by omega]; omega
  have h3 : T (144 * t + 17) = 216 * t + 26 := by
    unfold T; simp [show (144 * t + 17) % 2 ≠ 0 by omega]; omega
  have h4 : T (216 * t + 26) = 108 * t + 13 := by
    unfold T; simp [show (216 * t + 26) % 2 = 0 by omega]; omega
  have h5 : T (108 * t + 13) = 162 * t + 20 := by
    unfold T; simp [show (108 * t + 13) % 2 ≠ 0 by omega]; omega
  have h6 : T (162 * t + 20) = cMin := by
    unfold T; simp [show (162 * t + 20) % 2 = 0 by omega]; omega
  have hiter6 : iterT 6 n = cMin := by
    simp [iterT, h1, h2, h3, h4, h5, h6]
  have hpref : ∀ j : Nat, 1 ≤ j → j ≤ 6 → n < iterT j n := by
    intro j hj1 hj6
    have hj_cases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
    rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · change n < T n; rw [h1]; omega
    · change n < T (T n); rw [h1, h2]; omega
    · change n < T (T (T n)); rw [h1, h2, h3]; omega
    · change n < T (T (T (T n))); rw [h1, h2, h3, h4]; omega
    · change n < T (T (T (T (T n)))); rw [h1, h2, h3, h4, h5]; omega
    · rw [hiter6]; exact hn_lt
  exact ⟨hn1, hn_odd, hn_lt, hiter6, hpref,
    sigmaInfStrict_of_enters_cycleMin hc hn1 hn_lt hiter6 hpref⟩

/-- **Case C.2b (`205 mod 2187`, `(k, S) = (11, 7)`)**:
    Explicit pre-periodic predecessor `n = (2048*c_min - 2123)/2187 < c_min` in `Σ_∞^>`. -/
theorem cycleMin_caseC_mod2187_eq_205 {cMin p : Nat}
    (hc : IsCycleMin cMin p) (hmod : cMin % 2187 = 205) :
    let n := (2048 * cMin - 2123) / 2187
    1 ≤ n ∧ n % 2 = 1 ∧ n < cMin ∧ iterT 11 n = cMin ∧
    (∀ j : Nat, 1 ≤ j → j ≤ 11 → n < iterT j n) ∧ SigmaInfStrict n := by
  let t := cMin / 2187
  have hc_eq : cMin = 2187 * t + 205 := by dsimp [t]; omega
  let n := (2048 * cMin - 2123) / 2187
  have hn_eq : n = 2048 * t + 191 := by dsimp [n, t]; omega
  have hn1 : 1 ≤ n := by omega
  have hn_odd : n % 2 = 1 := by omega
  have hn_lt : n < cMin := by omega
  have h1 : T n = 3072 * t + 287 := by unfold T; simp [show n % 2 ≠ 0 by omega]; omega
  have h2 : T (3072 * t + 287) = 4608 * t + 431 := by
    unfold T; simp [show (3072 * t + 287) % 2 ≠ 0 by omega]; omega
  have h3 : T (4608 * t + 431) = 6912 * t + 647 := by
    unfold T; simp [show (4608 * t + 431) % 2 ≠ 0 by omega]; omega
  have h4 : T (6912 * t + 647) = 10368 * t + 971 := by
    unfold T; simp [show (6912 * t + 647) % 2 ≠ 0 by omega]; omega
  have h5 : T (10368 * t + 971) = 15552 * t + 1457 := by
    unfold T; simp [show (10368 * t + 971) % 2 ≠ 0 by omega]; omega
  have h6 : T (15552 * t + 1457) = 23328 * t + 2186 := by
    unfold T; simp [show (15552 * t + 1457) % 2 ≠ 0 by omega]; omega
  have h7 : T (23328 * t + 2186) = 11664 * t + 1093 := by
    unfold T; simp [show (23328 * t + 2186) % 2 = 0 by omega]; omega
  have h8 : T (11664 * t + 1093) = 17496 * t + 1640 := by
    unfold T; simp [show (11664 * t + 1093) % 2 ≠ 0 by omega]; omega
  have h9 : T (17496 * t + 1640) = 8748 * t + 820 := by
    unfold T; simp [show (17496 * t + 1640) % 2 = 0 by omega]; omega
  have h10 : T (8748 * t + 820) = 4374 * t + 410 := by
    unfold T; simp [show (8748 * t + 820) % 2 = 0 by omega]; omega
  have h11 : T (4374 * t + 410) = cMin := by
    unfold T; simp [show (4374 * t + 410) % 2 = 0 by omega]; omega
  have hiter11 : iterT 11 n = cMin := by
    simp [iterT, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  have hpref : ∀ j : Nat, 1 ≤ j → j ≤ 11 → n < iterT j n := by
    intro j hj1 hj11
    have hj_cases :
        j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨
        j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by omega
    rcases hj_cases with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change n < T n; rw [h1]; omega
    · change n < T (T n); rw [h1, h2]; omega
    · change n < T (T (T n)); rw [h1, h2, h3]; omega
    · change n < T (T (T (T n))); rw [h1, h2, h3, h4]; omega
    · change n < T (T (T (T (T n)))); rw [h1, h2, h3, h4, h5]; omega
    · change n < T (T (T (T (T (T n))))); rw [h1, h2, h3, h4, h5, h6]; omega
    · change n < T (T (T (T (T (T (T n)))))); rw [h1, h2, h3, h4, h5, h6, h7]; omega
    · change n < T (T (T (T (T (T (T (T n))))))); rw [h1, h2, h3, h4, h5, h6, h7, h8]; omega
    · change n < T (T (T (T (T (T (T (T (T n)))))))); rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]; omega
    · change n < T (T (T (T (T (T (T (T (T (T n)))))))));
      rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]; omega
    · rw [hiter11]; exact hn_lt
  exact ⟨hn1, hn_odd, hn_lt, hiter11, hpref,
    sigmaInfStrict_of_enters_cycleMin hc hn1 hn_lt hiter11 hpref⟩

/-! ### `P0-Thm-1.4`: Exact 3-Adic Obstruction via `TZ` / `iterTZ` -/

/-- Parity bit on `ℤ`: `0` if even, `1` if odd. -/
def parityZ (k : Nat) (z : Int) : Nat :=
  if iterTZ k z % 2 = 0 then 0 else 1

/-- Odd-step count on `ℤ`. -/
def oddCountZ : Nat → Int → Nat
  | 0, _ => 0
  | k + 1, z => oddCountZ k z + parityZ k z

/-- Correction sum on `ℤ`. -/
def correctionTermZ : Nat → Int → Nat
  | 0, _ => 0
  | k + 1, z =>
    if parityZ k z = 0 then correctionTermZ k z
    else 3 * correctionTermZ k z + 2 ^ k

theorem TZ_le_zero {z : Int} (hz : z ≤ 0) : TZ z ≤ 0 := by
  unfold TZ
  split <;> omega

theorem iterTZ_le_zero (k : Nat) {z : Int} (hz : z ≤ 0) : iterTZ k z ≤ 0 := by
  induction k generalizing z with
  | zero => exact hz
  | succ k ih => exact ih (TZ_le_zero hz)

theorem TZ_of_nat (n : Nat) : TZ (n : Int) = (T n : Int) := by
  unfold TZ T
  by_cases h : n % 2 = 0
  · have hZ : (n : Int) % 2 = 0 := by omega
    simp [h, hZ]
  · have hZ : (n : Int) % 2 ≠ 0 := by omega
    simp [h, hZ]

theorem iterTZ_of_nat (k n : Nat) : iterTZ k (n : Int) = (iterT k n : Int) := by
  induction k generalizing n with
  | zero => simp [iterTZ, iterT]
  | succ k ih =>
    simp only [iterTZ, iterT, TZ_of_nat]
    exact ih (T n)

private theorem parityZ_of_nat (k n : Nat) : parityZ k (n : Int) = parity k n := by
  unfold parityZ parity
  rw [iterTZ_of_nat]
  by_cases h : iterT k n % 2 = 0
  · have hZ : (iterT k n : Int) % 2 = 0 := by omega
    simp [h, hZ]
  · have hZ : (iterT k n : Int) % 2 ≠ 0 := by omega
    simp [h, hZ]
    omega

private theorem oddCountZ_of_nat (k n : Nat) : oddCountZ k (n : Int) = oddCount k n := by
  induction k with
  | zero => simp [oddCountZ, oddCount]
  | succ k ih => simp [oddCountZ, oddCount, ih, parityZ_of_nat]

private theorem oddCountZ_succ_left (k : Nat) (z : Int) :
    oddCountZ (k + 1) z = parityZ 0 z + oddCountZ k (TZ z) := by
  induction k generalizing z with
  | zero => simp [oddCountZ, parityZ, iterTZ]
  | succ k ih =>
    have hpar_shift : parityZ (k + 1) z = parityZ k (TZ z) := rfl
    unfold oddCountZ
    rw [ih z, hpar_shift, Nat.add_assoc]

private theorem iterTZ_succ_right (k : Nat) (z : Int) :
    iterTZ (k + 1) z = TZ (iterTZ k z) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih => simpa [iterTZ] using ih (TZ z)

private theorem step_identity_Z (z : Int) :
    2 * TZ z = (3 ^ (if z % 2 = 0 then 0 else 1) : Int) * z + (if z % 2 = 0 then 0 else 1) := by
  unfold TZ
  by_cases h : z % 2 = 0
  · simp [h]; omega
  · simp [h]; omega

private theorem int_pow_add (a : Int) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, show a ^ 0 = 1 from rfl, Int.mul_one]
  | succ n ih => rw [← Nat.add_assoc, Int.pow_succ, ih, Int.pow_succ, Int.mul_assoc]

theorem trajectory_identity_Z (k : Nat) (z : Int) :
    (2 ^ k : Int) * iterTZ k z =
      (3 ^ oddCountZ k z : Int) * z + (correctionTermZ k z : Int) := by
  induction k with
  | zero => simp [iterTZ, oddCountZ, correctionTermZ]
  | succ k ih =>
    rw [iterTZ_succ_right]
    have hstep := step_identity_Z (iterTZ k z)
    have hpow2 : (2 ^ (k + 1) : Int) * TZ (iterTZ k z) = (2 ^ k : Int) * (2 * TZ (iterTZ k z)) := by
      rw [Int.pow_succ]; rw [Int.mul_assoc]
    rw [hpow2, hstep]
    unfold oddCountZ correctionTermZ
    by_cases hp : parityZ k z = 0
    · have hmod : iterTZ k z % 2 = 0 := by
        unfold parityZ at hp
        by_cases hm : iterTZ k z % 2 = 0
        · exact hm
        · simp [hm] at hp
      simp [hp, hmod]
      exact ih
    · have hmod : iterTZ k z % 2 ≠ 0 := by
        unfold parityZ at hp
        by_cases hm : iterTZ k z % 2 = 0
        · simp [hm] at hp
        · exact hm
      have hp1 : parityZ k z = 1 := by
        unfold parityZ; simp [hmod]
      have hite : (if parityZ k z = 0 then correctionTermZ k z else 3 * correctionTermZ k z + 2 ^ k) =
          3 * correctionTermZ k z + 2 ^ k := by simp [hp]
      rw [hite]
      simp only [hp, hp1, hmod, ite_false, show (3 : Int) ^ 1 = 3 by decide]
      have h3 : (2 ^ k : Int) * (3 * iterTZ k z + 1) =
          3 * ((2 ^ k : Int) * iterTZ k z) + (2 ^ k : Int) := by
        rw [Int.mul_add, Int.mul_one]
        have : (2 ^ k : Int) * (3 * iterTZ k z) = 3 * ((2 ^ k : Int) * iterTZ k z) := by
          rw [← Int.mul_assoc, Int.mul_comm (2 ^ k : Int) 3, Int.mul_assoc]
        rw [this]
      rw [h3, ih]
      have hcomm : 3 * ((3 ^ oddCountZ k z : Int) * z + (correctionTermZ k z : Int)) + (2 ^ k : Int) =
          (3 ^ (oddCountZ k z + 1) : Int) * z + (3 * (correctionTermZ k z : Int) + (2 ^ k : Int)) := by
        rw [Int.mul_add, Int.pow_succ]
        have h3z : 3 * ((3 ^ oddCountZ k z : Int) * z) = (3 ^ oddCountZ k z : Int) * 3 * z := by
          rw [← Int.mul_assoc, Int.mul_comm 3 (3 ^ oddCountZ k z : Int)]
        rw [h3z, Int.add_assoc]
      push_cast
      exact hcomm

private theorem correctionTermZ_pos_of_odd {k : Nat} {z : Int} (hS : 1 ≤ oddCountZ k z) :
    1 ≤ correctionTermZ k z := by
  induction k with
  | zero => simp [oddCountZ] at hS
  | succ k ih =>
    unfold oddCountZ at hS
    unfold correctionTermZ
    by_cases hp : parityZ k z = 0
    · simp [hp] at hS ⊢; exact ih hS
    · simp [hp]
      have h2pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
      omega

private theorem oddCountZ_eq_of_parity_eq (k : Nat) (x y : Int)
    (hpar : ∀ j, j < k → parityZ j x = parityZ j y) :
    oddCountZ k x = oddCountZ k y := by
  induction k with
  | zero => simp [oddCountZ]
  | succ k ih =>
    simp only [oddCountZ]
    rw [ih (fun j hj => hpar j (by omega)), hpar k (by omega)]

/-- Exact `ℤ`-extension of `iterT_add_mul_pow2`:
    `iterTZ d (x + m * 2^d) = iterTZ d x + m * 3^(oddCountZ d x)`. -/
theorem iterTZ_add_mul_pow2 (d : Nat) :
    ∀ (m x : Int),
      (∀ j, j < d → parityZ j (x + m * (2 ^ d : Int)) = parityZ j x) ∧
      iterTZ d (x + m * (2 ^ d : Int)) = iterTZ d x + m * (3 ^ oddCountZ d x : Int) := by
  induction d with
  | zero =>
    intro m x
    exact ⟨fun _ hj => by omega, by simp [iterTZ, oddCountZ]⟩
  | succ d ihd =>
    intro m x
    have h2 : m * (2 ^ (d + 1) : Int) = 2 * (m * (2 ^ d : Int)) := by
      rw [Int.pow_succ, ← Int.mul_assoc, Int.mul_comm (m * (2 ^ d : Int)) 2]
    have hmod : (x + m * (2 ^ (d + 1) : Int)) % 2 = x % 2 := by
      rw [h2]; omega
    let p0 : Nat := if x % 2 = 0 then 0 else 1
    have hTstep : TZ (x + m * (2 ^ (d + 1) : Int)) =
        TZ x + (m * (3 ^ p0 : Int)) * (2 ^ d : Int) := by
      unfold TZ
      rw [hmod]
      by_cases hx : x % 2 = 0
      · have hp0 : p0 = 0 := by dsimp [p0]; simp [hx]
        simp only [hx, ite_true, hp0, show (3 : Int) ^ 0 = 1 by decide, Int.mul_one]
        rw [h2]
        have hdiv := Int.add_mul_ediv_left x (m * (2 ^ d : Int)) (by decide : (2 : Int) ≠ 0)
        simpa [Int.mul_comm 2 (m * (2 ^ d : Int))] using hdiv
      · have hp0 : p0 = 1 := by dsimp [p0]; simp [hx]
        simp only [hx, ite_false, hp0, show (3 : Int) ^ 1 = 3 by decide]
        have h3 : 3 * (x + m * (2 ^ (d + 1) : Int)) + 1 =
            (3 * x + 1) + 2 * (m * 3 * (2 ^ d : Int)) := by
          rw [h2, Int.mul_add]
          have : 3 * (2 * (m * (2 ^ d : Int))) = 2 * (m * 3 * (2 ^ d : Int)) := by
            rw [← Int.mul_assoc, Int.mul_comm 3 2, Int.mul_assoc, ← Int.mul_assoc 3 m,
              Int.mul_comm 3 m, Int.mul_assoc]
          rw [this]; omega
        rw [h3]
        have hdiv := Int.add_mul_ediv_left (3 * x + 1) (m * 3 * (2 ^ d : Int)) (by decide : (2 : Int) ≠ 0)
        simpa [Int.mul_comm 2 (m * 3 * (2 ^ d : Int))] using hdiv
    have htail := ihd (m * (3 ^ p0 : Int)) (TZ x)
    have hp0_eq : parityZ 0 x = p0 := rfl
    have hodd_shift : oddCountZ (d + 1) x = p0 + oddCountZ d (TZ x) := by
      rw [oddCountZ_succ_left, hp0_eq]
    constructor
    · intro j hj
      cases j with
      | zero =>
        unfold parityZ
        simp only [iterTZ, hmod]
      | succ j' =>
        have hp1 : parityZ (j' + 1) (x + m * (2 ^ (d + 1) : Int)) =
            parityZ j' (TZ (x + m * (2 ^ (d + 1) : Int))) := rfl
        have hp2 : parityZ (j' + 1) x = parityZ j' (TZ x) := rfl
        rw [hp1, hp2, hTstep]
        exact htail.1 j' (by omega)
    · rw [iterTZ, hTstep, htail.2, iterTZ, hodd_shift, int_pow_add]
      rw [← Int.mul_assoc, Int.mul_assoc m (3 ^ p0 : Int) (3 ^ oddCountZ d (TZ x) : Int)]

private theorem small_1_to_6_never_7 (x k : Nat) (hx1 : 1 ≤ x) (hx6 : x ≤ 6) :
    iterT k x ≠ 7 := by
  have hclosed : ∀ y : Nat, (y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 8) →
      T y = 1 ∨ T y = 2 ∨ T y = 3 ∨ T y = 4 ∨ T y = 5 ∨ T y = 6 ∨ T y = 8 := by
    intro y hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hinv : ∀ j y : Nat,
      (y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 8) →
      iterT j y = 1 ∨ iterT j y = 2 ∨ iterT j y = 3 ∨ iterT j y = 4 ∨
      iterT j y = 5 ∨ iterT j y = 6 ∨ iterT j y = 8 := by
    intro j
    induction j with
    | zero => intro y hy; simpa [iterT] using hy
    | succ j ih => intro y hy; rw [iterT]; exact ih (T y) (hclosed y hy)
  have hx_in : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 8 := by omega
  have hres := hinv k x hx_in
  rcases hres with h | h | h | h | h | h | h <;> omega

/-- **`P0-Thm-1.4` (Exact 3-Adic Obstruction at `c_0 ∈ {1, 7}`)**:
    If `c_min ≡ c_0 (mod 3^S)` with `c_0 ∈ {1, 7}`, `S ≥ 1`, and `2^k < 3^S`,
    then no `n ≥ 1` satisfies `T^k(n) = c_min` with `S_k(n) = S`. -/
theorem thm_1_4_three_adic_obstruction {cMin c0 S k n : Nat}
    (hc0 : c0 = 1 ∨ c0 = 7) (hS : 1 ≤ S) (h23 : 2 ^ k < 3 ^ S)
    (hmod : cMin % 3 ^ S = c0) (_hn : 1 ≤ n) (hSn : oddCount k n = S) :
    iterT k n ≠ cMin := by
  intro hiter
  have h3S_gt7 : 7 < 3 ^ S ∨ (S = 1 ∧ c0 = 1) := by
    by_cases hS1 : S = 1
    · have h2k_lt3 : 2 ^ k < 3 := by simpa [hS1] using h23
      have hk0 : k = 0 ∨ k = 1 := by
        cases k with
        | zero => left; rfl
        | succ k' =>
          cases k' with
          | zero => right; rfl
          | succ k'' =>
            have h1 : 1 ≤ 2 ^ k'' := Nat.pow_pos (by decide)
            have h4 : 4 ≤ 2 ^ (k'' + 2) := by
              rw [Nat.pow_succ, Nat.pow_succ]; omega
            omega
      have hSk : S ≤ k := by rw [← hSn]; exact oddCount_le k n
      have hk1 : k = 1 := by omega
      have hS_eq : oddCount 1 n = 1 := by rw [hk1] at hSn; rw [hSn, hS1]
      have hn_odd : n % 2 = 1 := by
        have : parity 0 n = 1 := by simpa [oddCount] using hS_eq
        unfold parity iterT at this
        exact this
      have hTn : iterT 1 n = T n := rfl
      rw [hk1, hTn] at hiter
      have hTmod : T n % 3 = 2 := by
        have hstep := step_identity n
        rw [hn_odd, Nat.pow_one] at hstep
        omega
      rw [← hiter, hS1, Nat.pow_one] at hmod
      rcases hc0 with rfl | rfl <;> omega
    · left
      have hS2 : 2 ≤ S := by omega
      have : 3 ^ 2 ≤ 3 ^ S := Nat.pow_le_pow_right (by decide) hS2
      have h9 : 3 ^ 2 = 9 := by decide
      omega
  have hcMin_eq : cMin = c0 + 3 ^ S * (cMin / 3 ^ S) := by
    have hc0_lt : c0 < 3 ^ S := by
      rcases h3S_gt7 with h7 | ⟨rfl, rfl⟩
      · rcases hc0 with rfl | rfl <;> omega
      · decide
    have hdiv := Nat.div_add_mod cMin (3 ^ S)
    rw [hmod] at hdiv
    omega
  let m : Nat := cMin / 3 ^ S
  let n0 : Int := (n : Int) - (m : Int) * (2 ^ k : Int)
  have hn_decomp : (n : Int) = n0 + (m : Int) * (2 ^ k : Int) := by dsimp [n0]; omega
  have hlift := iterTZ_add_mul_pow2 k (m : Int) n0
  have hpar_eq : ∀ j, j < k → parityZ j (n : Int) = parityZ j n0 := by
    intro j hj
    rw [hn_decomp]
    exact hlift.1 j hj
  have hS_n0 : oddCountZ k n0 = S := by
    rw [← hSn, ← oddCountZ_of_nat k n]
    exact (oddCountZ_eq_of_parity_eq k (n : Int) n0 hpar_eq).symm
  have hiter_n0 : iterTZ k n0 = (c0 : Int) := by
    have h1 : iterTZ k (n : Int) = iterTZ k n0 + (m : Int) * (3 ^ oddCountZ k n0 : Int) := by
      rw [hn_decomp]; exact hlift.2
    have hm_mul : (cMin : Int) = (c0 : Int) + (m : Int) * (3 ^ S : Int) := by
      have hcm : cMin = c0 + m * 3 ^ S := by
        dsimp [m]; rw [Nat.mul_comm]; exact hcMin_eq
      exact_mod_cast hcm
    rw [iterTZ_of_nat, hiter, hS_n0, hm_mul] at h1
    omega
  by_cases hn0_le0 : n0 ≤ 0
  · have hle0 := iterTZ_le_zero k hn0_le0
    rw [hiter_n0] at hle0
    rcases hc0 with rfl | rfl <;> omega
  · by_cases hn0_lt : n0 < (c0 : Int)
    · let n0Nat := n0.toNat
      have hn0_eq : (n0Nat : Int) = n0 := by dsimp [n0Nat]; omega
      have hn0_nat1 : 1 ≤ n0Nat := by omega
      have hiter_nat : iterT k n0Nat = c0 := by
        have hZ : (iterT k n0Nat : Int) = (c0 : Int) := by
          rw [← iterTZ_of_nat, hn0_eq, hiter_n0]
        omega
      rcases hc0 with rfl | rfl
      · omega
      · exact small_1_to_6_never_7 n0Nat k hn0_nat1 (by omega) hiter_nat
    · have hc0_le_n0 : (c0 : Int) ≤ n0 := by omega
      have hid := trajectory_identity_Z k n0
      rw [hiter_n0, hS_n0] at hid
      have hC_pos : 1 ≤ correctionTermZ k n0 :=
        correctionTermZ_pos_of_odd (by rw [hS_n0]; exact hS)
      have hc0_pos : (1 : Int) ≤ (c0 : Int) := by rcases hc0 with rfl | rfl <;> omega
      have h23_int : (2 ^ k : Int) < (3 ^ S : Int) := by exact_mod_cast h23
      have h3S_nonneg : (0 : Int) ≤ (3 ^ S : Int) := by exact_mod_cast Nat.zero_le (3 ^ S)
      have hm1 : (3 ^ S : Int) * (c0 : Int) ≤ (3 ^ S : Int) * n0 :=
        Int.mul_le_mul_of_nonneg_left hc0_le_n0 h3S_nonneg
      have hm2 : (2 ^ k : Int) * (c0 : Int) < (3 ^ S : Int) * (c0 : Int) :=
        Int.mul_lt_mul_of_pos_right h23_int (by omega)
      omega

/-! ## Section 3: `P0-Thm-2.1` (`3/2`-Dense Tail-Minimum Tower & `3n - 1` Contrast) -/

/-- Minimum-height set membership `A_Y := {n | ∀ t, Y ≤ T^t(n)}`. -/
def NeverBelowY (Y n : Nat) : Prop :=
  ∀ t : Nat, Y ≤ iterT t n

private theorem iterT_mod3_ne_zero_of_odd_start {x : Nat} (hx : x % 2 = 1) :
    ∀ k : Nat, 1 ≤ k → iterT k x % 3 ≠ 0 := by
  intro k hk
  have h1 : T x % 3 ≠ 0 := T_mod3_ne_zero_of_odd hx
  have hk_eq : k = 1 + (k - 1) := by omega
  rw [hk_eq, iterT_add_s16]
  have hstep : ∀ j y : Nat, y % 3 ≠ 0 → iterT j y % 3 ≠ 0 := by
    intro j
    induction j with
    | zero => intro y hy; simpa [iterT] using hy
    | succ j ih => intro y hy; rw [iterT]; exact ih (T y) (T_mod3_ne_zero_of_mod3_ne_zero hy)
  exact hstep (k - 1) (iterT 1 x) (by simpa [iterT] using h1)

theorem strict_tail_min_mod4 {x : Nat} (hx : SigmaInfStrict x) :
    x % 4 = 3 ∧ 3 ≤ x ∧ x % 2 = 1 := by
  have hx1 := hx.1
  by_cases hev : x % 2 = 0
  · have hT : T x = x / 2 := by unfold T; simp [hev]
    have hlt := hx.2 1 (by decide)
    change x < T x at hlt
    rw [hT] at hlt
    omega
  · by_cases hm4 : x % 4 = 1
    · by_cases hx1_eq : x = 1
      · subst hx1_eq
        have hlt := hx.2 2 (by decide)
        have h2 : iterT 2 1 = 1 := by decide
        rw [h2] at hlt
        omega
      · let q := x / 4
        have h1 : T x = 6 * q + 2 := by unfold T; simp [hev]; omega
        have h2 : T (T x) = 3 * q + 1 := by
          rw [h1]; unfold T
          have : (6 * q + 2) % 2 = 0 := by omega
          simp [this]; omega
        have hlt := hx.2 2 (by decide)
        change x < T (T x) at hlt
        rw [h2] at hlt
        omega
    · refine ⟨by omega, by omega, by omega⟩

private theorem next_tail_min_of_eDiv {x : Nat} (hx_div : InEDiv x) (hx_sig : SigmaInfStrict x) :
    ∃ m' : Nat,
      InEDiv m' ∧
      m' % 4 = 3 ∧
      3 ≤ m' ∧
      m' % 3 ≠ 0 ∧
      SigmaInfStrict m' ∧
      x < m' ∧
      2 * m' ≤ 3 * x + 1 := by
  have hno : ¬ EventuallyPeriodicOrbit x := fun hev =>
    hx_div.2 ((bounded_iff_evPer_orbit x).mpr hev)
  let InFwd : Nat → Prop := fun v => ∃ k : Nat, 1 ≤ k ∧ iterT k x = v
  have hEx : ∃ v, InFwd v := ⟨T x, 1, Nat.le_refl 1, rfl⟩
  obtain ⟨m', ⟨k₀, hk₀_pos, hk₀_eq⟩, hleast⟩ := nat_exists_least_s16 InFwd hEx
  have hm'_pos : 1 ≤ m' := by rw [← hk₀_eq]; exact iterT_pos k₀ hx_div.1
  have hm'_no : ¬ BoundedOrbit m' := by
    intro hbdd
    apply hx_div.2
    rw [bounded_iff_evPer_orbit] at hbdd ⊢
    rcases hbdd with ⟨N, p, hp, hper⟩
    refine ⟨k₀ + N, p, hp, ?_⟩
    have h1 : k₀ + N + p = k₀ + (N + p) := by omega
    rw [h1, iterT_add_s16 k₀ (N + p) x, iterT_add_s16 k₀ N x, hk₀_eq, hper]
  have hm'_sig : SigmaInfStrict m' := by
    refine ⟨hm'_pos, fun j hj1 => ?_⟩
    have hj_in : InFwd (iterT j m') := ⟨k₀ + j, by omega, by rw [iterT_add_s16, hk₀_eq]⟩
    have hle : m' ≤ iterT j m' := by
      apply Classical.byContradiction
      intro hlt
      exact hleast _ (by omega) hj_in
    by_cases heq : m' = iterT j m'
    · exfalso
      apply hno
      refine ⟨k₀, j, hj1, ?_⟩
      rw [iterT_add_s16, hk₀_eq]
      exact heq.symm
    · omega
  have hm4 := strict_tail_min_mod4 hm'_sig
  have hx_mod := strict_tail_min_mod4 hx_sig
  have hm'_3 : m' % 3 ≠ 0 := by
    rw [← hk₀_eq]
    exact iterT_mod3_ne_zero_of_odd_start hx_mod.2.2 k₀ hk₀_pos
  have hx_lt_m' : x < m' := by rw [← hk₀_eq]; exact hx_sig.2 k₀ hk₀_pos
  have hm'_le_T : m' ≤ T x := by
    apply Classical.byContradiction
    intro hgt
    exact hleast (T x) (by omega) ⟨1, Nat.le_refl 1, rfl⟩
  have h2T : 2 * T x = 3 * x + 1 := by
    have hst := step_identity x
    rw [hx_mod.2.2, Nat.pow_one] at hst
    exact hst
  exact ⟨m', ⟨hm'_pos, hm'_no⟩, hm4.1, hm4.2.1, hm'_3, hm'_sig, hx_lt_m', by omega⟩

/-- **`P0-Thm-2.1` (1): `3/2`-dense tail-minimum tower `{m_j}` on `E_div`**. -/
theorem tail_min_tower_of_eDiv {n_div : Nat} (hdiv : InEDiv n_div) :
    ∃ m : Nat → Nat, ∀ j : Nat,
      InEDiv (m j) ∧
      m j % 4 = 3 ∧
      3 ≤ m j ∧
      m j % 3 ≠ 0 ∧
      SigmaInfStrict (m j) ∧
      m j < m (j + 1) ∧
      2 * m (j + 1) ≤ 3 * m j + 1 := by
  have hno : ¬ EventuallyPeriodicOrbit n_div := fun hev =>
    hdiv.2 ((bounded_iff_evPer_orbit n_div).mpr hev)
  let InOrb : Nat → Prop := fun v => ∃ k : Nat, iterT k n_div = v
  have hEx : ∃ v, InOrb v := ⟨n_div, 0, rfl⟩
  obtain ⟨m0', ⟨k0, hk0_eq⟩, hleast⟩ := nat_exists_least_s16 InOrb hEx
  have hm0'_pos : 1 ≤ m0' := by rw [← hk0_eq]; exact iterT_pos k0 hdiv.1
  have hm0'_no : ¬ BoundedOrbit m0' := by
    intro hbdd
    apply hdiv.2
    rw [bounded_iff_evPer_orbit] at hbdd ⊢
    rcases hbdd with ⟨N, p, hp, hper⟩
    refine ⟨k0 + N, p, hp, ?_⟩
    have h1 : k0 + N + p = k0 + (N + p) := by omega
    rw [h1, iterT_add_s16 k0 (N + p) n_div, iterT_add_s16 k0 N n_div, hk0_eq, hper]
  have hm0'_sig : SigmaInfStrict m0' := by
    refine ⟨hm0'_pos, fun j hj1 => ?_⟩
    have hj_in : InOrb (iterT j m0') := ⟨k0 + j, by rw [iterT_add_s16, hk0_eq]⟩
    have hle : m0' ≤ iterT j m0' := by
      apply Classical.byContradiction
      intro hlt
      exact hleast _ (by omega) hj_in
    by_cases heq : m0' = iterT j m0'
    · exfalso
      apply hno
      refine ⟨k0, j, hj1, ?_⟩
      rw [iterT_add_s16, hk0_eq]
      exact heq.symm
    · omega
  obtain ⟨m0, hm0_div, hm0_mod4, hm0_ge3, hm0_mod3, hm0_sig, _, _⟩ :=
    next_tail_min_of_eDiv ⟨hm0'_pos, hm0'_no⟩ hm0'_sig
  let GoodNode := { x : Nat // InEDiv x ∧ SigmaInfStrict x }
  let stepFn : GoodNode →
      { y : Nat // (InEDiv y ∧ SigmaInfStrict y) ∧
        y % 4 = 3 ∧ 3 ≤ y ∧ y % 3 ≠ 0 } :=
    fun cur =>
      let w := next_tail_min_of_eDiv cur.2.1 cur.2.2
      let y := Classical.choose w
      let hy := Classical.choose_spec w
      ⟨y, ⟨hy.1, hy.2.2.2.2.1⟩, hy.2.1, hy.2.2.1, hy.2.2.2.1⟩
  let seq : Nat → GoodNode :=
    Nat.rec ⟨m0, hm0_div, hm0_sig⟩ (fun _ cur =>
      let res := stepFn cur
      ⟨res.1, res.2.1⟩)
  refine ⟨fun j => (seq j).1, fun j => ?_⟩
  have hcur : ∀ i : Nat,
      InEDiv (seq i).1 ∧ (seq i).1 % 4 = 3 ∧ 3 ≤ (seq i).1 ∧
      (seq i).1 % 3 ≠ 0 ∧ SigmaInfStrict (seq i).1 := by
    intro i
    cases i with
    | zero =>
      exact ⟨hm0_div, hm0_mod4, hm0_ge3, hm0_mod3, hm0_sig⟩
    | succ i' =>
      let res := stepFn (seq i')
      exact ⟨res.2.1.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2, res.2.1.2⟩
  have hc := hcur j
  have hnext_spec := Classical.choose_spec (next_tail_min_of_eDiv (seq j).2.1 (seq j).2.2)
  have hnext_eq : (seq (j + 1)).1 =
      Classical.choose (next_tail_min_of_eDiv (seq j).2.1 (seq j).2.2) := rfl
  have hlt : (seq j).1 < (seq (j + 1)).1 := by rw [hnext_eq]; exact hnext_spec.2.2.2.2.2.1
  have hbound : 2 * (seq (j + 1)).1 ≤ 3 * (seq j).1 + 1 := by
    rw [hnext_eq]; exact hnext_spec.2.2.2.2.2.2
  exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, hlt, hbound⟩

/-- **`P0-Thm-2.1` (2a): All-scale root localization from any `3/2`-dense tower**. -/
theorem tower_all_scale_root_localization {m : Nat → Nat}
    (hm : ∀ j : Nat,
      m j % 4 = 3 ∧ 3 ≤ m j ∧ m j % 3 ≠ 0 ∧ SigmaInfStrict (m j) ∧
      m j < m (j + 1) ∧ 2 * m (j + 1) ≤ 3 * m j + 1) :
    ∀ Y : Nat, m 0 ≤ Y → ∃ a' : Nat,
      Y ≤ a' ∧
      a' ≤ 3 * Y / 2 - 1 ∧
      2 * a' ≤ 3 * Y + 1 ∧
      a' % 4 = 3 ∧
      3 ≤ a' ∧
      a' % 3 ≠ 0 ∧
      SigmaInfStrict a' ∧
      NeverBelowY Y a' := by
  intro Y hY
  have hm_ge : ∀ j : Nat, m 0 + j ≤ m j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hlt := (hm j).2.2.2.2.1
      omega
  have hEx : ∃ j : Nat, Y ≤ m j := ⟨Y, by have := hm_ge Y; omega⟩
  obtain ⟨J, hJ_ge, hJ_least⟩ := nat_exists_least_s16 (fun j => Y ≤ m j) hEx
  have hJ_props := hm J
  have hnb : NeverBelowY Y (m J) := by
    intro t
    cases t with
    | zero => simpa [iterT] using hJ_ge
    | succ t' =>
      have hgt := hJ_props.2.2.2.1.2 (t' + 1) (by omega)
      omega
  have ha'_upper : m J ≤ 3 * Y / 2 - 1 ∧ 2 * m J ≤ 3 * Y + 1 := by
    cases J with
    | zero =>
      have h3 : 3 ≤ Y := by have := (hm 0).2.1; omega
      have h1 : m 0 ≤ Y := by omega
      omega
    | succ J' =>
      have hlt_prev : m J' < Y := by
        apply Classical.byContradiction
        intro hge
        exact hJ_least J' (by omega) (by omega)
      have hstep := (hm J').2.2.2.2.2
      omega
  exact ⟨m J, hJ_ge, ha'_upper.1, ha'_upper.2, hJ_props.1, hJ_props.2.1,
    hJ_props.2.2.1, hJ_props.2.2.2.1, hnb⟩

/-- **`P0-Thm-2.1` (2b): Direct all-scale root localization from `InEDiv n_div`**. -/
theorem eDiv_all_scale_root_localization {n_div : Nat} (hdiv : InEDiv n_div) :
    ∃ m0 : Nat, 3 ≤ m0 ∧ ∀ Y : Nat, m0 ≤ Y → ∃ a' : Nat,
      Y ≤ a' ∧
      a' ≤ 3 * Y / 2 - 1 ∧
      2 * a' ≤ 3 * Y + 1 ∧
      a' % 4 = 3 ∧
      3 ≤ a' ∧
      a' % 3 ≠ 0 ∧
      SigmaInfStrict a' ∧
      NeverBelowY Y a' := by
  obtain ⟨m, hm⟩ := tail_min_tower_of_eDiv hdiv
  refine ⟨m 0, (hm 0).2.2.1, ?_⟩
  exact tower_all_scale_root_localization (fun j =>
    ⟨(hm j).2.1, (hm j).2.2.1, (hm j).2.2.2.1, (hm j).2.2.2.2.1,
     (hm j).2.2.2.2.2.1, (hm j).2.2.2.2.2.2⟩)

/-! ### `3n - 1` `{1, 5, 17}` Contrast (`A_Y^- = ∅` on `C_1^- ∪ C_5^- ∪ C_17^-` for `Y ≥ 18`) -/

/-- `3n - 1` minimum-height predicate `A_Y^-`. -/
def NeverBelowYMinus (Y n : Nat) : Prop :=
  ∀ t : Nat, Y ≤ iterTMinus t n

/-- `3n - 1` cycle-basin membership `Pred_-^*(c)`. -/
def InCycleBasinMinus (c n : Nat) : Prop :=
  ∃ t : Nat, iterTMinus t n = c

theorem TMinus_cycle_1 : iterTMinus 1 1 = 1 := by decide

/-- **`P0-Thm-2.1` Contrast**: For all `Y ≥ 18`, `A_Y^- ∩ (C_1^- ∪ C_5^- ∪ C_{17}^-) = ∅`. -/
theorem A_Y_minus_disjoint_1_5_17 {Y n : Nat} (hY : 18 ≤ Y)
    (hbas : InCycleBasinMinus 1 n ∨ InCycleBasinMinus 5 n ∨ InCycleBasinMinus 17 n) :
    ¬ NeverBelowYMinus Y n := by
  intro hnb
  rcases hbas with ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩
  · have := hnb t; rw [ht] at this; omega
  · have := hnb t; rw [ht] at this; omega
  · have := hnb t; rw [ht] at this; omega

private def inClosedS16 (y : Nat) : Bool :=
  y <= 16 && y != 9 && y != 13 && y != 15

private theorem small_1_to_16_never_17_minus (x k : Nat) (_hx1 : 1 ≤ x) (hx16 : x ≤ 16) :
    iterTMinus k x ≠ 17 := by
  have h4 : ∀ y : Nat, y ≤ 16 → inClosedS16 (iterTMinus 4 y) = true := by
    have hall : ((List.range 17).all fun y => inClosedS16 (iterTMinus 4 y)) = true := by decide
    rw [List.all_eq_true] at hall
    intro y hy
    exact hall y (List.mem_range.mpr (by omega))
  have hclosed : ∀ y : Nat, inClosedS16 y = true → inClosedS16 (TMinus y) = true := by
    have hall : ((List.range 17).all fun y =>
        if inClosedS16 y then inClosedS16 (TMinus y) else true) = true := by decide
    rw [List.all_eq_true] at hall
    intro y hy
    have hy16 : y ≤ 16 := by
      unfold inClosedS16 at hy
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hy
      exact hy.1.1.1
    have hmem := hall y (List.mem_range.mpr (by omega))
    simp [hy] at hmem
    exact hmem
  by_cases hk4 : k < 4
  · have hlt4 : ∀ y j : Nat, y ≤ 16 → j < 4 → iterTMinus j y ≠ 17 := by
      have hall : ((List.range 17).all fun y =>
          (List.range 4).all fun j => decide (iterTMinus j y != 17)) = true := by decide
      rw [List.all_eq_true] at hall
      intro y j hy hj
      have h1 := hall y (List.mem_range.mpr (by omega))
      rw [List.all_eq_true] at h1
      have h2 := h1 j (List.mem_range.mpr hj)
      simpa using h2
    exact hlt4 x k hx16 hk4
  · have hk_split : k = 4 + (k - 4) := by omega
    rw [hk_split, iterTMinus_add_s16]
    have hinv : ∀ d z : Nat, inClosedS16 z = true → inClosedS16 (iterTMinus d z) = true := by
      intro d
      induction d with
      | zero => intro z hz; exact hz
      | succ d ih => intro z hz; rw [iterTMinus]; exact ih (TMinus z) (hclosed z hz)
    have hres := hinv (k - 4) (iterTMinus 4 x) (h4 x hx16)
    unfold inClosedS16 at hres
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hres
    omega

private theorem small_1_to_4_never_5_minus (x k : Nat) (_hx1 : 1 ≤ x) (hx4 : x ≤ 4) :
    iterTMinus k x ≠ 5 := by
  have hclosed4 : ∀ y : Nat, y ≤ 4 → TMinus y ≤ 4 := by
    have hall : ((List.range 5).all fun y => decide (TMinus y ≤ 4)) = true := by decide
    rw [List.all_eq_true] at hall
    intro y hy
    simpa using hall y (List.mem_range.mpr (by omega))
  have hinv : ∀ d y : Nat, y ≤ 4 → iterTMinus d y ≤ 4 := by
    intro d
    induction d with
    | zero => intro y hy; exact hy
    | succ d ih => intro y hy; rw [iterTMinus]; exact ih (TMinus y) (hclosed4 y hy)
  have := hinv k x hx4
  omega

/-- **`P0-Thm-2.1` Contrast**: No `n ≥ 1` in `C_1^- ∪ C_5^- ∪ C_{17}^-` belongs to `Σ_∞^{>,-}`. -/
theorem sigmaInfStrictMinus_empty_on_1_5_17 {n : Nat} (hn : 1 ≤ n)
    (hbas : InCycleBasinMinus 1 n ∨ InCycleBasinMinus 5 n ∨ InCycleBasinMinus 17 n) :
    ¬ (∀ k : Nat, 1 ≤ k → n < iterTMinus k n) := by
  intro hgt
  rcases hbas with ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩
  · cases t with
    | zero =>
      simp [iterTMinus] at ht
      subst ht
      have h1 := hgt 1 (by decide)
      rw [TMinus_cycle_1] at h1
      omega
    | succ t' =>
      have h := hgt (t' + 1) (by omega)
      rw [ht] at h
      omega
  · by_cases hn5 : 5 ≤ n
    · cases t with
      | zero =>
        simp [iterTMinus] at ht
        subst ht
        have h3 := hgt 3 (by decide)
        rw [TMinus_cycle_5] at h3
        omega
      | succ t' =>
        have h := hgt (t' + 1) (by omega)
        rw [ht] at h
        omega
    · exact small_1_to_4_never_5_minus n t hn (by omega) ht
  · by_cases hn17 : 17 ≤ n
    · cases t with
      | zero =>
        simp [iterTMinus] at ht
        subst ht
        have h11 := hgt 11 (by decide)
        rw [TMinus_cycle_17] at h11
        omega
      | succ t' =>
        have h := hgt (t' + 1) (by omega)
        rw [ht] at h
        omega
    · exact small_1_to_16_never_17_minus n t hn (by omega) ht

/-! ## Section 4: `P0-Lem-3.1-Cor-3.2-Thm-3.3-3.4` (Upward Predecessor Tree & `E_div = ∅` Reduction) -/

/-- Upward-only branching child 0: avoids downward `(2m-1)/3` when `m ≡ 2 (mod 3)`. -/
def upChild0 (m : Nat) : Nat :=
  let p := branchP m
  if m % 3 = 2 then
    if p % 3 = 2 then 16 * p + 5 else 4 * p + 1
  else
    if p % 3 = 0 then 4 * p + 1 else p

/-- Upward-only branching child 1: selects the larger `3 ∤ q` upward child. -/
def upChild1 (m : Nat) : Nat :=
  let p := branchP m
  if m % 3 = 2 then
    if p % 3 = 0 then 16 * p + 5 else 64 * p + 21
  else
    if p % 3 = 1 then 4 * p + 1 else 16 * p + 5

private theorem up_branchP_spec {m : Nat} (hm : 2 ≤ m) (hm3 : m % 3 ≠ 0) :
    let p := branchP m
    1 ≤ p ∧ p % 2 = 1 ∧ 3 * p + 1 = 2 ^ (branchJ0 m + 1) * m ∧
    (m % 3 = 1 → 3 * p = 4 * m - 1 ∧ m < p) ∧
    (m % 3 = 2 → 3 * p = 2 * m - 1) := by
  by_cases hm2 : m % 3 = 2
  · have hj0 : branchJ0 m = 0 := by unfold branchJ0; simp [hm2]
    have hp : branchP m = (2 * m - 1) / 3 := by unfold branchP; simp [hj0]
    have h3p : 3 * branchP m = 2 * m - 1 := by rw [hp]; omega
    rw [hj0]
    refine ⟨by omega, by omega, by omega, fun h1 => by omega, fun _ => h3p⟩
  · have hm1 : m % 3 = 1 := by omega
    have hj0 : branchJ0 m = 1 := by unfold branchJ0; simp [hm2]
    have hp : branchP m = (4 * m - 1) / 3 := by unfold branchP; simp [hj0]
    have h3p : 3 * branchP m = 4 * m - 1 := by rw [hp]; omega
    rw [hj0]
    refine ⟨by omega, by omega, by omega, fun _ => ⟨h3p, by omega⟩, fun h2 => by omega⟩

private theorem up_p_iter {m : Nat} (hm : 2 ≤ m) (hm3 : m % 3 ≠ 0) (hm1 : m % 3 = 1) :
    let p := branchP m
    iterT 2 p = m ∧ iterT 1 p % 2 = 0 ∧ (∀ j, j < 2 → m < iterT j p) := by
  obtain ⟨_, _, h3p_eq, hmod1, _⟩ := up_branchP_spec hm hm3
  obtain ⟨_, hm_lt_p⟩ := hmod1 hm1
  have hj0 : branchJ0 m = 1 := by unfold branchJ0; simp [hm1]
  rw [hj0] at h3p_eq
  let p := branchP m
  have h1 : T p = 2 * m := by
    unfold T
    have hne : p % 2 ≠ 0 := by
      have := (up_branchP_spec hm hm3).2.1; omega
    simp [hne]
    omega
  have h2 : T (2 * m) = m := T_even m
  refine ⟨by simp [iterT, h1, h2], by simp [iterT, h1], ?_⟩
  intro j hj
  have hjc : j = 0 ∨ j = 1 := by omega
  rcases hjc with rfl | rfl
  · simpa [iterT] using hm_lt_p
  · simp [iterT, h1]; omega

private theorem up_4p1_iter {m : Nat} (hm : 2 ≤ m) (hm3 : m % 3 ≠ 0) :
    let p := branchP m
    let s := branchJ0 m + 3
    iterT s (4 * p + 1) = m ∧ (∀ j, 1 ≤ j → j < s → iterT j (4 * p + 1) % 2 = 0) ∧
    (∀ j, j < s → m < iterT j (4 * p + 1)) := by
  obtain ⟨hp_pos, _, h3p_eq, hmod1, hmod2⟩ := up_branchP_spec hm hm3
  let p := branchP m
  have h1 : T (4 * p + 1) = 6 * p + 2 := by
    have : 4 * p + 1 = 2 * (2 * p) + 1 := by omega
    rw [this, T_odd]; omega
  have h2 : T (6 * p + 2) = 3 * p + 1 := by
    have : 6 * p + 2 = 2 * (3 * p + 1) := by omega
    rw [this, T_even]
  have hiter2 : iterT 2 (4 * p + 1) = 2 ^ (branchJ0 m + 1) * m := by
    change T (T (4 * p + 1)) = _; rw [h1, h2]; exact h3p_eq
  by_cases hm2 : m % 3 = 2
  · have hj0 : branchJ0 m = 0 := by unfold branchJ0; simp [hm2]
    have h3p := hmod2 hm2
    rw [hj0] at hiter2 ⊢
    have hiter3 : iterT 3 (4 * p + 1) = m := by
      have : (3 : Nat) = 2 + 1 := rfl
      rw [this, iterT_add_s16, hiter2]
      simpa using T_even m
    refine ⟨hiter3, ?_, ?_⟩
    · intro j hj1 hj3
      rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
      · change T (4 * p + 1) % 2 = 0; rw [h1]; omega
      · change iterT 2 (4 * p + 1) % 2 = 0; rw [hiter2]; omega
    · intro j hj3
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · simp [iterT]; omega
      · change m < T (4 * p + 1); rw [h1]; omega
      · rw [hiter2]; omega
  · have hm1 : m % 3 = 1 := by omega
    have hj0 : branchJ0 m = 1 := by unfold branchJ0; simp [hm2]
    have h3p := (hmod1 hm1).1
    rw [hj0] at hiter2 ⊢
    have h3 : T (2 ^ (1 + 1) * m) = 2 * m := by
      have : 2 ^ (1 + 1) * m = 2 * (2 * m) := by omega
      rw [this, T_even]
    have hiter4 : iterT 4 (4 * p + 1) = m := by
      have : (4 : Nat) = 2 + 2 := rfl
      rw [this, iterT_add_s16, hiter2]
      change T (T (2 ^ (1 + 1) * m)) = m
      rw [h3, T_even]
    refine ⟨hiter4, ?_, ?_⟩
    · intro j hj1 hj4
      rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl
      · change T (4 * p + 1) % 2 = 0; rw [h1]; omega
      · change iterT 2 (4 * p + 1) % 2 = 0; rw [hiter2]; omega
      · have : (3 : Nat) = 2 + 1 := rfl
        rw [this, iterT_add_s16, hiter2]
        change T (2 ^ (1 + 1) * m) % 2 = 0; rw [h3]; omega
    · intro j hj4
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
      · simp [iterT]; omega
      · change m < T (4 * p + 1); rw [h1]; omega
      · rw [hiter2]; omega
      · have : (3 : Nat) = 2 + 1 := rfl
        rw [this, iterT_add_s16, hiter2]
        change m < T (2 ^ (1 + 1) * m); rw [h3]; omega

private theorem up_16p5_iter {m : Nat} (hm : 2 ≤ m) (hm3 : m % 3 ≠ 0) :
    let p := branchP m
    let s := branchJ0 m + 5
    iterT s (16 * p + 5) = m ∧ (∀ j, 1 ≤ j → j < s → iterT j (16 * p + 5) % 2 = 0) ∧
    (∀ j, j < s → m < iterT j (16 * p + 5)) := by
  obtain ⟨hp_pos, _, h3p_eq, hmod1, hmod2⟩ := up_branchP_spec hm hm3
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
    change T (T (T (T (16 * p + 5)))) = _; rw [h1, h2, h3, h4]; exact h3p_eq
  by_cases hm2 : m % 3 = 2
  · have hj0 : branchJ0 m = 0 := by unfold branchJ0; simp [hm2]
    have h3p := hmod2 hm2
    rw [hj0] at hiter4 ⊢
    have hiter5 : iterT 5 (16 * p + 5) = m := by
      have : (5 : Nat) = 4 + 1 := rfl
      rw [this, iterT_add_s16, hiter4]
      simpa using T_even m
    refine ⟨hiter5, ?_, ?_⟩
    · intro j hj1 hj5
      rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl
      · change T (16 * p + 5) % 2 = 0; rw [h1]; omega
      · change T (T (16 * p + 5)) % 2 = 0; rw [h1, h2]; omega
      · change T (T (T (16 * p + 5))) % 2 = 0; rw [h1, h2, h3]; omega
      · rw [hiter4]; omega
    · intro j hj5
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
      · simp [iterT]; omega
      · change m < T (16 * p + 5); rw [h1]; omega
      · change m < T (T (16 * p + 5)); rw [h1, h2]; omega
      · change m < T (T (T (16 * p + 5))); rw [h1, h2, h3]; omega
      · rw [hiter4]; omega
  · have hm1 : m % 3 = 1 := by omega
    have hj0 : branchJ0 m = 1 := by unfold branchJ0; simp [hm2]
    have h3p := (hmod1 hm1).1
    rw [hj0] at hiter4 ⊢
    have h5 : T (2 ^ (1 + 1) * m) = 2 * m := by
      have : 2 ^ (1 + 1) * m = 2 * (2 * m) := by omega
      rw [this, T_even]
    have hiter6 : iterT 6 (16 * p + 5) = m := by
      have : (6 : Nat) = 4 + 2 := rfl
      rw [this, iterT_add_s16, hiter4]
      change T (T (2 ^ (1 + 1) * m)) = m; rw [h5, T_even]
    refine ⟨hiter6, ?_, ?_⟩
    · intro j hj1 hj6
      rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
        rfl | rfl | rfl | rfl | rfl
      · change T (16 * p + 5) % 2 = 0; rw [h1]; omega
      · change T (T (16 * p + 5)) % 2 = 0; rw [h1, h2]; omega
      · change T (T (T (16 * p + 5))) % 2 = 0; rw [h1, h2, h3]; omega
      · rw [hiter4]; omega
      · have : (5 : Nat) = 4 + 1 := rfl
        rw [this, iterT_add_s16, hiter4]
        change T (2 ^ (1 + 1) * m) % 2 = 0; rw [h5]; omega
    · intro j hj6
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · simp [iterT]; omega
      · change m < T (16 * p + 5); rw [h1]; omega
      · change m < T (T (16 * p + 5)); rw [h1, h2]; omega
      · change m < T (T (T (16 * p + 5))); rw [h1, h2, h3]; omega
      · rw [hiter4]; omega
      · have : (5 : Nat) = 4 + 1 := rfl
        rw [this, iterT_add_s16, hiter4]
        change m < T (2 ^ (1 + 1) * m); rw [h5]; omega

private theorem up_64p21_iter {m : Nat} (hm : 2 ≤ m) (hm3 : m % 3 ≠ 0) (hm2 : m % 3 = 2) :
    let p := branchP m
    iterT 7 (64 * p + 21) = m ∧ (∀ j, 1 ≤ j → j < 7 → iterT j (64 * p + 21) % 2 = 0) ∧
    (∀ j, j < 7 → m < iterT j (64 * p + 21)) := by
  obtain ⟨hp_pos, _, h3p_eq, _, hmod2⟩ := up_branchP_spec hm hm3
  have h3p := hmod2 hm2
  have hj0 : branchJ0 m = 0 := by unfold branchJ0; simp [hm2]
  rw [hj0] at h3p_eq
  let p := branchP m
  have h1 : T (64 * p + 21) = 96 * p + 32 := by
    have : 64 * p + 21 = 2 * (32 * p + 10) + 1 := by omega
    rw [this, T_odd]; omega
  have h2 : T (96 * p + 32) = 48 * p + 16 := by
    have : 96 * p + 32 = 2 * (48 * p + 16) := by omega
    rw [this, T_even]
  have h3 : T (48 * p + 16) = 24 * p + 8 := by
    have : 48 * p + 16 = 2 * (24 * p + 8) := by omega
    rw [this, T_even]
  have h4 : T (24 * p + 8) = 12 * p + 4 := by
    have : 24 * p + 8 = 2 * (12 * p + 4) := by omega
    rw [this, T_even]
  have h5 : T (12 * p + 4) = 6 * p + 2 := by
    have : 12 * p + 4 = 2 * (6 * p + 2) := by omega
    rw [this, T_even]
  have h6 : T (6 * p + 2) = 3 * p + 1 := by
    have : 6 * p + 2 = 2 * (3 * p + 1) := by omega
    rw [this, T_even]
  have hiter6 : iterT 6 (64 * p + 21) = 2 * m := by
    change T (T (T (T (T (T (64 * p + 21)))))) = _
    rw [h1, h2, h3, h4, h5, h6]
    simpa using h3p_eq
  have hiter7 : iterT 7 (64 * p + 21) = m := by
    have : (7 : Nat) = 6 + 1 := rfl
    rw [this, iterT_add_s16, hiter6]
    exact T_even m
  refine ⟨hiter7, ?_, ?_⟩
  · intro j hj1 hj7
    rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · change T (64 * p + 21) % 2 = 0; rw [h1]; omega
    · change T (T (64 * p + 21)) % 2 = 0; rw [h1, h2]; omega
    · change T (T (T (64 * p + 21))) % 2 = 0; rw [h1, h2, h3]; omega
    · change T (T (T (T (64 * p + 21)))) % 2 = 0; rw [h1, h2, h3, h4]; omega
    · change T (T (T (T (T (64 * p + 21))))) % 2 = 0; rw [h1, h2, h3, h4, h5]; omega
    · rw [hiter6]; omega
  · intro j hj7
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [iterT]; omega
    · change m < T (64 * p + 21); rw [h1]; omega
    · change m < T (T (64 * p + 21)); rw [h1, h2]; omega
    · change m < T (T (T (64 * p + 21))); rw [h1, h2, h3]; omega
    · change m < T (T (T (T (64 * p + 21)))); rw [h1, h2, h3, h4]; omega
    · change m < T (T (T (T (T (64 * p + 21))))); rw [h1, h2, h3, h4, h5]; omega
    · rw [hiter6]; omega

/-- **`P0-Lem-3.1` (1–2): Exact upward branching invariants in pure `Nat`**. -/
theorem upChild_invariants {m : Nat} (hm : 2 ≤ m) (hm3 : m % 3 ≠ 0) :
    m < upChild0 m ∧
    upChild0 m < upChild1 m ∧
    upChild0 m % 2 = 1 ∧
    upChild1 m % 2 = 1 ∧
    upChild0 m % 3 ≠ 0 ∧
    upChild1 m % 3 ≠ 0 ∧
    upChild0 m ≤ 11 * m ∧
    upChild1 m ≤ 43 * m ∧
    (m % 3 = 1 → upChild0 m ≤ 6 * m ∧ upChild1 m ≤ 22 * m) := by
  obtain ⟨hp_pos, hp_odd, _, hmod1, hmod2⟩ := up_branchP_spec hm hm3
  unfold upChild0 upChild1
  dsimp only
  by_cases hm2 : m % 3 = 2
  · have h3p := hmod2 hm2
    simp only [hm2, ite_true]
    split <;> split <;> refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, fun h1 => by omega⟩
  · have hm1 : m % 3 = 1 := by omega
    obtain ⟨h3p, hm_lt_p⟩ := hmod1 hm1
    simp only [hm2, ite_false]
    split <;> split <;> refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, fun _ => ⟨by omega, by omega⟩⟩

/-- **`P0-Lem-3.1` (3): Strictly upward intermediate orbit to `m`**. -/
theorem upChild_forward_orbit {m : Nat} (hm : 2 ≤ m) (hm3 : m % 3 ≠ 0) (b : Bool) :
    let q := if b then upChild0 m else upChild1 m
    ∃ s : Nat, 1 ≤ s ∧ iterT s q = m ∧
      (∀ j : Nat, 1 ≤ j → j < s → iterT j q % 2 = 0) ∧
      (∀ j : Nat, j < s → m < iterT j q) := by
  cases b
  · -- b = false => upChild1 m
    unfold upChild1
    by_cases hm2 : m % 3 = 2
    · simp only [hm2, ite_true]
      by_cases hp0 : branchP m % 3 = 0
      · simp only [hp0, ite_true]
        obtain ⟨hi, hev, hgt⟩ := up_16p5_iter hm hm3
        exact ⟨branchJ0 m + 5, by omega, hi, hev, hgt⟩
      · simp only [hp0, ite_false]
        obtain ⟨hi, hev, hgt⟩ := up_64p21_iter hm hm3 hm2
        exact ⟨7, by decide, hi, hev, hgt⟩
    · simp only [hm2, ite_false]
      by_cases hp1 : branchP m % 3 = 1
      · simp only [hp1, ite_true]
        obtain ⟨hi, hev, hgt⟩ := up_4p1_iter hm hm3
        exact ⟨branchJ0 m + 3, by omega, hi, hev, hgt⟩
      · simp only [hp1, ite_false]
        obtain ⟨hi, hev, hgt⟩ := up_16p5_iter hm hm3
        exact ⟨branchJ0 m + 5, by omega, hi, hev, hgt⟩
  · -- b = true => upChild0 m
    unfold upChild0
    by_cases hm2 : m % 3 = 2
    · simp only [hm2, ite_true]
      by_cases hp2 : branchP m % 3 = 2
      · simp only [hp2, ite_true]
        obtain ⟨hi, hev, hgt⟩ := up_16p5_iter hm hm3
        exact ⟨branchJ0 m + 5, by omega, hi, hev, hgt⟩
      · simp only [hp2, ite_false]
        obtain ⟨hi, hev, hgt⟩ := up_4p1_iter hm hm3
        exact ⟨branchJ0 m + 3, by omega, hi, hev, hgt⟩
    · have hm1 : m % 3 = 1 := by omega
      simp only [hm2, ite_false]
      by_cases hp0 : branchP m % 3 = 0
      · simp only [hp0, ite_true]
        obtain ⟨hi, hev, hgt⟩ := up_4p1_iter hm hm3
        exact ⟨branchJ0 m + 3, by omega, hi, hev, hgt⟩
      · simp only [hp0, ite_false]
        obtain ⟨hi, hev1, hgt⟩ := up_p_iter hm hm3 hm1
        refine ⟨2, by decide, hi, ?_, hgt⟩
        intro j hj1 hj2
        have : j = 1 := by omega
        subst this; exact hev1

/-- **`P0-Cor-3.2` (1): `NeverBelowY Y` preservation under `upChild0` / `upChild1`**. -/
theorem upChild_neverBelowY {Y m : Nat} (hm : 2 ≤ m) (hm3 : m % 3 ≠ 0)
    (hnb : NeverBelowY Y m) (b : Bool) :
    NeverBelowY Y (if b then upChild0 m else upChild1 m) := by
  obtain ⟨s, _, hiter, _, hgt⟩ := upChild_forward_orbit hm hm3 b
  intro t
  by_cases hts : t < s
  · have h1 := hgt t hts
    have hm_ge := hnb 0
    simp [iterT] at hm_ge
    omega
  · have hsplit : t = s + (t - s) := by omega
    rw [hsplit, iterT_add_s16, hiter]
    exact hnb (t - s)

private theorem first_odd_iter_unique_s16 {q s₁ m₁ s₂ m₂ : Nat}
    (hs₁ : 1 ≤ s₁) (heq₁ : iterT s₁ q = m₁) (hm₁ : m₁ % 2 = 1)
    (heven₁ : ∀ j, 1 ≤ j → j < s₁ → iterT j q % 2 = 0)
    (hs₂ : 1 ≤ s₂) (heq₂ : iterT s₂ q = m₂) (hm₂ : m₂ % 2 = 1)
    (heven₂ : ∀ j, 1 ≤ j → j < s₂ → iterT j q % 2 = 0) :
    m₁ = m₂ := by
  by_cases hlt : s₁ < s₂
  · have h0 := heven₂ s₁ hs₁ hlt; rw [heq₁] at h0; omega
  · by_cases hgt : s₂ < s₁
    · have h0 := heven₁ s₂ hs₂ hgt; rw [heq₂] at h0; omega
    · have hs_eq : s₁ = s₂ := by omega
      rw [← heq₁, hs_eq, heq₂]

/-- **`P0-Cor-3.2` (2): Unique parent & branch injectivity (explicitly requiring odd `m ≥ 3`)**. -/
theorem upChild_odd_parent_inj {m₁ m₂ : Nat} {b₁ b₂ : Bool}
    (hm₁ : 3 ≤ m₁) (hm₁_odd : m₁ % 2 = 1) (hm₁3 : m₁ % 3 ≠ 0)
    (hm₂ : 3 ≤ m₂) (hm₂_odd : m₂ % 2 = 1) (hm₂3 : m₂ % 3 ≠ 0)
    (heq : (if b₁ then upChild0 m₁ else upChild1 m₁) =
           (if b₂ then upChild0 m₂ else upChild1 m₂)) :
    m₁ = m₂ ∧ b₁ = b₂ := by
  obtain ⟨s₁, hs₁, heq₁, hev₁, _⟩ := upChild_forward_orbit (by omega) hm₁3 b₁
  obtain ⟨s₂, hs₂, heq₂, hev₂, _⟩ := upChild_forward_orbit (by omega) hm₂3 b₂
  rw [heq] at heq₁ hev₁
  have hm_eq := first_odd_iter_unique_s16 hs₁ heq₁ hm₁_odd hev₁ hs₂ heq₂ hm₂_odd hev₂
  refine ⟨hm_eq, ?_⟩
  subst hm_eq
  have hlt := (upChild_invariants (by omega) hm₁3).2.1
  cases b₁ <;> cases b₂ <;> simp at heq ⊢
  · exact absurd heq (Nat.ne_of_gt hlt)
  · exact absurd heq (Nat.ne_of_lt hlt)

/-- Symmetric depth-`L` upward predecessor list. -/
def upBranchList (a : Nat) : Nat → List Nat
  | 0 => [a]
  | L + 1 => (upBranchList a L).map upChild0 ++ (upBranchList a L).map upChild1

/-- **`P0-Thm-3.3` (1a): Exact invariants of `upBranchList a L` (`2^L` distinct elements `≤ 43^L * a` in `A_Y`)**. -/
theorem upBranchList_props {Y a : Nat}
    (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (ha3 : a % 3 ≠ 0) (hnb : NeverBelowY Y a) :
    ∀ L : Nat,
      (upBranchList a L).length = 2 ^ L ∧
      (upBranchList a L).Nodup ∧
      ∀ n ∈ upBranchList a L,
        NeverBelowY Y n ∧ 3 ≤ n ∧ n % 2 = 1 ∧ n % 3 ≠ 0 ∧ n ≤ 43 ^ L * a := by
  intro L
  induction L with
  | zero =>
    refine ⟨by simp [upBranchList], by simp [upBranchList, List.Nodup], ?_⟩
    intro n hn
    simp only [upBranchList, List.mem_singleton] at hn
    subst hn
    exact ⟨hnb, ha, ha_odd, ha3, by simp⟩
  | succ L ih =>
    obtain ⟨hlen, hnd, hall⟩ := ih
    let xs := upBranchList a L
    have hlen' : (upBranchList a (L + 1)).length = 2 ^ (L + 1) := by
      change (xs.map upChild0 ++ xs.map upChild1).length = 2 ^ (L + 1)
      rw [List.length_append, List.length_map, List.length_map, hlen, Nat.pow_succ]
      omega
    have hall' : ∀ n ∈ upBranchList a (L + 1),
        NeverBelowY Y n ∧ 3 ≤ n ∧ n % 2 = 1 ∧ n % 3 ≠ 0 ∧ n ≤ 43 ^ (L + 1) * a := by
      intro n hn
      change n ∈ xs.map upChild0 ++ xs.map upChild1 at hn
      rw [List.mem_append, List.mem_map, List.mem_map] at hn
      rcases hn with ⟨m, hm_mem, rfl⟩ | ⟨m, hm_mem, rfl⟩
      · obtain ⟨hm_nb, hm3_ge, hm_odd, hm3, hm_le⟩ := hall m hm_mem
        have hinv := upChild_invariants (by omega) hm3
        have hnb0 := upChild_neverBelowY (by omega) hm3 hm_nb true
        have hpow_le : upChild0 m ≤ 43 ^ (L + 1) * a := by
          have h1 : 43 * m ≤ 43 * (43 ^ L * a) := Nat.mul_le_mul_left 43 hm_le
          have h2 : 43 * (43 ^ L * a) = 43 ^ (L + 1) * a := by
            rw [Nat.pow_succ, Nat.mul_comm (43 ^ L) 43, Nat.mul_assoc]
          omega
        exact ⟨hnb0, by omega, hinv.2.2.1, hinv.2.2.2.2.1, hpow_le⟩
      · obtain ⟨hm_nb, hm3_ge, hm_odd, hm3, hm_le⟩ := hall m hm_mem
        have hinv := upChild_invariants (by omega) hm3
        have hnb1 := upChild_neverBelowY (by omega) hm3 hm_nb false
        have hpow_le : upChild1 m ≤ 43 ^ (L + 1) * a := by
          have h1 : 43 * m ≤ 43 * (43 ^ L * a) := Nat.mul_le_mul_left 43 hm_le
          have h2 : 43 * (43 ^ L * a) = 43 ^ (L + 1) * a := by
            rw [Nat.pow_succ, Nat.mul_comm (43 ^ L) 43, Nat.mul_assoc]
          omega
        exact ⟨hnb1, by omega, hinv.2.2.2.1, hinv.2.2.2.2.2.1, hpow_le⟩
    have hnd' : (upBranchList a (L + 1)).Nodup := by
      let P : Nat → Prop := fun m => 3 ≤ m ∧ m % 2 = 1 ∧ m % 3 ≠ 0
      have hP : ∀ m ∈ xs, P m := fun m hm =>
        let h := hall m hm; ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩
      have hinj0 : ∀ m₁ m₂, P m₁ → P m₂ → upChild0 m₁ = upChild0 m₂ → m₁ = m₂ := by
        intro m₁ m₂ ⟨h1a, h1b, h1c⟩ ⟨h2a, h2b, h2c⟩ heq
        exact (upChild_odd_parent_inj (b₁ := true) (b₂ := true)
          h1a h1b h1c h2a h2b h2c (by simpa using heq)).1
      have hinj1 : ∀ m₁ m₂, P m₁ → P m₂ → upChild1 m₁ = upChild1 m₂ → m₁ = m₂ := by
        intro m₁ m₂ ⟨h1a, h1b, h1c⟩ ⟨h2a, h2b, h2c⟩ heq
        exact (upChild_odd_parent_inj (b₁ := false) (b₂ := false)
          h1a h1b h1c h2a h2b h2c (by simpa using heq)).1
      have hnd0 : (xs.map upChild0).Nodup := list_nodup_map_on_s16 hnd hP hinj0
      have hnd1 : (xs.map upChild1).Nodup := list_nodup_map_on_s16 hnd hP hinj1
      have hdisj : ∀ x ∈ xs.map upChild0, x ∉ xs.map upChild1 := by
        intro x hx0 hx1
        rw [List.mem_map] at hx0 hx1
        rcases hx0 with ⟨m₁, hm₁, rfl⟩
        rcases hx1 with ⟨m₂, hm₂, heq⟩
        obtain ⟨h1a, h1b, h1c⟩ := hP m₁ hm₁
        obtain ⟨h2a, h2b, h2c⟩ := hP m₂ hm₂
        have hpair := upChild_odd_parent_inj (b₁ := false) (b₂ := true)
          h2a h2b h2c h1a h1b h1c (by simpa using heq)
        simp at hpair
      exact list_nodup_append_s16 hnd0 hnd1 hdisj
    exact ⟨hlen', hnd', hall'⟩

/-- **`P0-Thm-3.3` (1b): Symmetric `2^L` lower bound on `A_Y ∩ [1, x]` from `InEDiv n_div`**. -/
theorem upward_symmetric_nat_lower_bound {n_div : Nat} (hdiv : InEDiv n_div) :
    ∃ m0 : Nat, 3 ≤ m0 ∧ ∀ Y L x : Nat, m0 ≤ Y → 43 ^ L * (3 * Y) ≤ 2 * x →
      ∃ xs : List Nat, xs.length = 2 ^ L ∧ xs.Nodup ∧
        ∀ n ∈ xs, NeverBelowY Y n ∧ 1 ≤ n ∧ n ≤ x := by
  obtain ⟨m0, hm0_ge3, hloc⟩ := eDiv_all_scale_root_localization hdiv
  refine ⟨m0, hm0_ge3, fun Y L x hY hx => ?_⟩
  obtain ⟨a', ha'_ge, _, ha'_2le, ha'_mod4, ha'_ge3, ha'_mod3, _, ha'_nb⟩ := hloc Y hY
  have ha'_odd : a' % 2 = 1 := by omega
  obtain ⟨hlen, hnd, hall⟩ := upBranchList_props ha'_ge3 ha'_odd ha'_mod3 ha'_nb L
  refine ⟨upBranchList a' L, hlen, hnd, fun n hn => ?_⟩
  obtain ⟨hn_nb, hn3, _, _, hn_le⟩ := hall n hn
  have h1 : 43 ^ L * (2 * a') ≤ 43 ^ L * (3 * Y) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : 2 * (43 ^ L * a') = 43 ^ L * (2 * a') := by ac_rfl
  exact ⟨hn_nb, by omega, by omega⟩

private theorem pow2_49_gt_pow43_9 : 43 ^ 9 < 2 ^ 49 := by decide

private theorem exists_max_pow43_le (A B : Nat) (hA : 1 ≤ A) (hAB : A ≤ B) :
    ∃ L : Nat, 43 ^ L * A ≤ B ∧ B < 43 ^ (L + 1) * A := by
  have hEx : ∃ L : Nat, B < 43 ^ (L + 1) * A := by
    have hpow_ge : ∀ L : Nat, L + 1 ≤ 43 ^ L := by
      intro L
      induction L with
      | zero => simp
      | succ L ih => rw [Nat.pow_succ]; omega
    refine ⟨B, ?_⟩
    have h1 := hpow_ge (B + 1)
    have h2 : B + 1 ≤ 43 ^ (B + 1) * 1 := by omega
    have h3 : 43 ^ (B + 1) * 1 ≤ 43 ^ (B + 1) * A := Nat.mul_le_mul_left _ hA
    omega
  obtain ⟨L, hL_lt, hL_least⟩ := nat_exists_least_s16 (fun L => B < 43 ^ (L + 1) * A) hEx
  refine ⟨L, ?_, hL_lt⟩
  cases L with
  | zero => simpa using hAB
  | succ L' =>
    have hnot := hL_least L' (by omega)
    omega

/-- **`P0-Thm-3.3` (1c): Pure-`Nat` symmetric `(2 * x)^9 ≤ (2 * |xs|)^49 * (3 * Y)^9` lower bound**. -/
theorem upward_symmetric_49_9_bound {n_div : Nat} (hdiv : InEDiv n_div) :
    ∃ m0 : Nat, 3 ≤ m0 ∧ ∀ Y x : Nat, m0 ≤ Y → 3 * Y ≤ 2 * x →
      ∃ xs : List Nat, xs.Nodup ∧ (∀ n ∈ xs, NeverBelowY Y n ∧ 1 ≤ n ∧ n ≤ x) ∧
        (2 * x) ^ 9 ≤ (2 * xs.length) ^ 49 * (3 * Y) ^ 9 := by
  obtain ⟨m0, hm0_ge3, hsym⟩ := upward_symmetric_nat_lower_bound hdiv
  refine ⟨m0, hm0_ge3, fun Y x hY hx => ?_⟩
  have h3Y_pos : 1 ≤ 3 * Y := by omega
  obtain ⟨L, hL_le, hL_gt⟩ := exists_max_pow43_le (3 * Y) (2 * x) h3Y_pos hx
  obtain ⟨xs, hlen, hnd, hall⟩ := hsym Y L x hY hL_le
  refine ⟨xs, hnd, hall, ?_⟩
  have hpow9 : (2 * x) ^ 9 ≤ (43 ^ (L + 1) * (3 * Y)) ^ 9 :=
    Nat.pow_le_pow_left (Nat.le_of_lt hL_gt) 9
  have h43_2 : 43 ^ (9 * (L + 1)) ≤ 2 ^ (49 * (L + 1)) := by
    rw [Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_of_lt pow2_49_gt_pow43_9) (L + 1)
  have h2_eq : 2 * xs.length = 2 ^ (L + 1) := by
    rw [hlen, Nat.pow_succ, Nat.mul_comm]
  have hmul : (43 ^ (L + 1) * (3 * Y)) ^ 9 = 43 ^ (9 * (L + 1)) * (3 * Y) ^ 9 := by
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (L + 1) 9]
  have hmul2 : (2 * xs.length) ^ 49 * (3 * Y) ^ 9 = 2 ^ (49 * (L + 1)) * (3 * Y) ^ 9 := by
    rw [h2_eq, ← Nat.pow_mul, Nat.mul_comm (L + 1) 49]
  rw [hmul] at hpow9
  rw [hmul2]
  exact Nat.le_trans hpow9 (Nat.mul_le_mul_right ((3 * Y) ^ 9) h43_2)

/-- Adaptive-budget upward predecessor list `upBranchBudget m B` (`11` and `43`). -/
def upBranchBudget (m B : Nat) : List Nat :=
  if B = 0 then []
  else if B < 43 then [m]
  else upBranchBudget (upChild0 m) (B / 11) ++ upBranchBudget (upChild1 m) (B / 43)
termination_by B
decreasing_by
  · exact Nat.div_lt_self (by omega) (by decide)
  · exact Nat.div_lt_self (by omega) (by decide)

/-- Strong reachability predicate `ReachUpFrom r z`: `z` reaches `r` while staying strictly `> r`. -/
private def ReachUpFrom (r z : Nat) : Prop :=
  ∃ s : Nat, iterT s z = r ∧ ∀ j : Nat, j < s → r < iterT j z

private theorem reachUpFrom_refl (r : Nat) : ReachUpFrom r r :=
  ⟨0, rfl, fun _ h => by omega⟩

private theorem reachUpFrom_step {m c z s_c : Nat}
    (hm_lt : m < c) (hc_iter : iterT s_c c = m) (hc_gt : ∀ j, j < s_c → m < iterT j c)
    (hz : ReachUpFrom c z) : ReachUpFrom m z := by
  rcases hz with ⟨s_z, hz_iter, hz_gt⟩
  refine ⟨s_z + s_c, by rw [iterT_add_s16, hz_iter, hc_iter], fun j hj => ?_⟩
  by_cases hjz : j < s_z
  · exact Nat.lt_trans hm_lt (hz_gt j hjz)
  · have hsplit : j = s_z + (j - s_z) := by omega
    rw [hsplit, iterT_add_s16, hz_iter]
    exact hc_gt (j - s_z) (by omega)

private theorem reachUpFrom_disjoint_upChildren {m z : Nat}
    (hm : 2 ≤ m) (hm3 : m % 3 ≠ 0)
    (h0 : ReachUpFrom (upChild0 m) z) (h1 : ReachUpFrom (upChild1 m) z) : False := by
  have hinv := upChild_invariants hm hm3
  have hm_lt_c0 : m < upChild0 m := hinv.1
  have hc0_lt_c1 : upChild0 m < upChild1 m := hinv.2.1
  have hc0_odd : upChild0 m % 2 = 1 := hinv.2.2.1
  obtain ⟨s₁, hs₁, hc1_iter, hc1_ev, _⟩ := upChild_forward_orbit hm hm3 false
  change iterT s₁ (upChild1 m) = m at hc1_iter
  change ∀ j, 1 ≤ j → j < s₁ → iterT j (upChild1 m) % 2 = 0 at hc1_ev
  rcases h0 with ⟨t₀, ht₀_eq, ht₀_gt⟩
  rcases h1 with ⟨t₁, ht₁_eq, ht₁_gt⟩
  by_cases hle : t₀ ≤ t₁
  · by_cases heq : t₀ = t₁
    · subst heq; rw [ht₀_eq] at ht₁_eq; omega
    · have hgt := ht₁_gt t₀ (by omega)
      rw [ht₀_eq] at hgt
      omega
  · have ht₁_lt : t₁ < t₀ := by omega
    let d := t₀ - t₁
    have hd_pos : 1 ≤ d := by omega
    have hiter_d : iterT d (upChild1 m) = upChild0 m := by
      have hsplit : t₀ = t₁ + d := by omega
      rw [hsplit, iterT_add_s16, ht₁_eq] at ht₀_eq
      exact ht₀_eq
    by_cases hds : d < s₁
    · have hev := hc1_ev d hd_pos hds
      rw [hiter_d] at hev
      omega
    · by_cases hdeq : d = s₁
      · subst hdeq; rw [hc1_iter] at hiter_d; omega
      · have hlt_t0 : t₁ + s₁ < t₀ := by omega
        have hgt := ht₀_gt (t₁ + s₁) hlt_t0
        rw [iterT_add_s16, ht₁_eq, hc1_iter] at hgt
        omega

/-- **`P0-Thm-3.3` (2a): `upBranchBudget m B` is `Nodup`, preserves `NeverBelowY Y`, and stays `≤ B * m`**. -/
theorem upBranchBudget_props {Y : Nat} :
    ∀ B m : Nat, 1 ≤ B → 3 ≤ m → m % 2 = 1 → m % 3 ≠ 0 → NeverBelowY Y m →
      (upBranchBudget m B).Nodup ∧
      ∀ n ∈ upBranchBudget m B,
        NeverBelowY Y n ∧ 3 ≤ n ∧ n % 2 = 1 ∧ n % 3 ≠ 0 ∧ n ≤ B * m ∧ ReachUpFrom m n := by
  intro B
  induction B using Nat.strongRecOn with
  | ind B ih =>
    intro m hB hm3 hm_odd hm_mod3 hnb
    by_cases hB43 : B < 43
    · have hB0 : B ≠ 0 := by omega
      have hdef : upBranchBudget m B = [m] := by
        rw [upBranchBudget]; simp [hB0, hB43]
      rw [hdef]
      refine ⟨by simp [List.Nodup], fun n hn => ?_⟩
      simp only [List.mem_singleton] at hn
      subst hn
      have h1n : n ≤ B * n := Nat.le_mul_of_pos_left n (by omega)
      exact ⟨hnb, hm3, hm_odd, hm_mod3, h1n, reachUpFrom_refl n⟩
    · have hB0 : B ≠ 0 := by omega
      have hdef : upBranchBudget m B =
          upBranchBudget (upChild0 m) (B / 11) ++ upBranchBudget (upChild1 m) (B / 43) := by
        rw [upBranchBudget]; simp [hB0, hB43]
      rw [hdef]
      have hB11_pos : 1 ≤ B / 11 := by omega
      have hB43_pos : 1 ≤ B / 43 := by omega
      have hB11_lt : B / 11 < B := Nat.div_lt_self (by omega) (by decide)
      have hB43_lt : B / 43 < B := Nat.div_lt_self (by omega) (by decide)
      obtain ⟨hm_c0, hc0_c1, hc0_odd, hc1_odd, hc0_3, hc1_3, hc0_11, hc1_43, _⟩ :=
        upChild_invariants (by omega) hm_mod3
      have hnb0 := upChild_neverBelowY (by omega) hm_mod3 hnb true
      have hnb1 := upChild_neverBelowY (by omega) hm_mod3 hnb false
      have ih0 := ih (B / 11) hB11_lt (upChild0 m) hB11_pos (by omega) hc0_odd hc0_3 hnb0
      have ih1 := ih (B / 43) hB43_lt (upChild1 m) hB43_pos (by omega) hc1_odd hc1_3 hnb1
      obtain ⟨s₀, _, hc0_iter, _, hc0_gt⟩ := upChild_forward_orbit (by omega) hm_mod3 true
      obtain ⟨s₁, _, hc1_iter, _, hc1_gt⟩ := upChild_forward_orbit (by omega) hm_mod3 false
      have hdisj : ∀ z ∈ upBranchBudget (upChild0 m) (B / 11),
          z ∉ upBranchBudget (upChild1 m) (B / 43) := by
        intro z hz0 hz1
        have hr0 := (ih0.2 z hz0).2.2.2.2.2
        have hr1 := (ih1.2 z hz1).2.2.2.2.2
        exact reachUpFrom_disjoint_upChildren (by omega) hm_mod3 hr0 hr1
      refine ⟨list_nodup_append_s16 ih0.1 ih1.1 hdisj, fun n hn => ?_⟩
      rw [List.mem_append] at hn
      rcases hn with hn0 | hn1
      · obtain ⟨hn_nb, hn3, hn_odd, hn_mod3, hn_le, hn_reach⟩ := ih0.2 n hn0
        have hmul_le : (B / 11) * upChild0 m ≤ B * m := by
          have h1 : (B / 11) * upChild0 m ≤ (B / 11) * (11 * m) := Nat.mul_le_mul_left _ hc0_11
          have h2 : (B / 11) * (11 * m) = ((B / 11) * 11) * m := by ac_rfl
          have h3 : (B / 11) * 11 ≤ B := by omega
          exact Nat.le_trans h1 (by rw [h2]; exact Nat.mul_le_mul_right m h3)
        exact ⟨hn_nb, hn3, hn_odd, hn_mod3, Nat.le_trans hn_le hmul_le,
          reachUpFrom_step hm_c0 hc0_iter hc0_gt hn_reach⟩
      · obtain ⟨hn_nb, hn3, hn_odd, hn_mod3, hn_le, hn_reach⟩ := ih1.2 n hn1
        have hmul_le : (B / 43) * upChild1 m ≤ B * m := by
          have h1 : (B / 43) * upChild1 m ≤ (B / 43) * (43 * m) := Nat.mul_le_mul_left _ hc1_43
          have h2 : (B / 43) * (43 * m) = ((B / 43) * 43) * m := by ac_rfl
          have h3 : (B / 43) * 43 ≤ B := by omega
          exact Nat.le_trans h1 (by rw [h2]; exact Nat.mul_le_mul_right m h3)
        exact ⟨hn_nb, hn3, hn_odd, hn_mod3, Nat.le_trans hn_le hmul_le,
          reachUpFrom_step (Nat.lt_trans hm_c0 hc0_c1) hc1_iter hc1_gt hn_reach⟩

/-! ### General Pure-`Nat` List Minkowski Lemma (`prodTuples`) -/

private def prodTuples : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, _ => [(1, 1)]
  | j + 1, xs =>
    xs.flatMap fun p => (prodTuples j xs).map fun q => (p.1 * q.1, p.2 * q.2)

private theorem list_sum_append_s16 (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.sum_cons, ih, Nat.add_assoc]

private theorem list_map_sum_mul_left_s16 {α : Type} (c : Nat) (xs : List α) (f : α → Nat) :
    (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private theorem list_map_sum_mul_right_s16 {α : Type} (c : Nat) (xs : List α) (f : α → Nat) :
    (xs.map (fun x => f x * c)).sum = (xs.map f).sum * c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]

private theorem prodTuples_fst_sum (j : Nat) (xs : List (Nat × Nat)) :
    ((prodTuples j xs).map Prod.fst).sum = (xs.map Prod.fst).sum ^ j := by
  induction j with
  | zero => simp [prodTuples]
  | succ j ih =>
    have hflat : ∀ (ys : List (Nat × Nat)),
        ((ys.flatMap fun p => (prodTuples j xs).map fun q => (p.1 * q.1, p.2 * q.2)).map Prod.fst).sum =
        (ys.map Prod.fst).sum * ((prodTuples j xs).map Prod.fst).sum := by
      intro ys
      induction ys with
      | nil => simp
      | cons y ys ihy =>
        simp only [List.flatMap_cons, List.map_append, list_sum_append_s16, List.map_cons,
          List.sum_cons, List.map_map, Function.comp_def, Nat.add_mul]
        have hhead : ((prodTuples j xs).map (fun q => y.1 * q.1)).sum =
            y.1 * ((prodTuples j xs).map Prod.fst).sum :=
          list_map_sum_mul_left_s16 y.1 (prodTuples j xs) Prod.fst
        rw [hhead, ihy]
    simp only [prodTuples]
    rw [hflat xs, ih, Nat.pow_succ, Nat.mul_comm]

private theorem prodTuples_snd_sum (j : Nat) (xs : List (Nat × Nat)) :
    ((prodTuples j xs).map Prod.snd).sum = (xs.map Prod.snd).sum ^ j := by
  induction j with
  | zero => simp [prodTuples]
  | succ j ih =>
    have hflat : ∀ (ys : List (Nat × Nat)),
        ((ys.flatMap fun p => (prodTuples j xs).map fun q => (p.1 * q.1, p.2 * q.2)).map Prod.snd).sum =
        (ys.map Prod.snd).sum * ((prodTuples j xs).map Prod.snd).sum := by
      intro ys
      induction ys with
      | nil => simp
      | cons y ys ihy =>
        simp only [List.flatMap_cons, List.map_append, list_sum_append_s16, List.map_cons,
          List.sum_cons, List.map_map, Function.comp_def, Nat.add_mul]
        have hhead : ((prodTuples j xs).map (fun q => y.2 * q.2)).sum =
            y.2 * ((prodTuples j xs).map Prod.snd).sum :=
          list_map_sum_mul_left_s16 y.2 (prodTuples j xs) Prod.snd
        rw [hhead, ihy]
    simp only [prodTuples]
    rw [hflat xs, ih, Nat.pow_succ, Nat.mul_comm]

private theorem prodTuples_mem_pow_ineq (C B q : Nat) (xs : List (Nat × Nat))
    (hxs : ∀ p ∈ xs, B * p.2 ^ q ≤ C * p.1 ^ q) :
    ∀ j : Nat, ∀ pq ∈ prodTuples j xs, B ^ j * pq.2 ^ q ≤ C ^ j * pq.1 ^ q := by
  intro j
  induction j with
  | zero =>
    intro pq hpq
    simp only [prodTuples, List.mem_singleton] at hpq
    subst hpq
    simp
  | succ j ih =>
    intro pq hpq
    simp only [prodTuples, List.mem_flatMap, List.mem_map] at hpq
    rcases hpq with ⟨p, hp, r, hr, rfl⟩
    have h1 := hxs p hp
    have h2 := ih r hr
    have hmul := Nat.mul_le_mul h1 h2
    have hL : (B * p.2 ^ q) * (B ^ j * r.2 ^ q) = B ^ (j + 1) * (p.2 * r.2) ^ q := by
      rw [Nat.pow_succ, Nat.mul_pow]; ac_rfl
    have hR : (C * p.1 ^ q) * (C ^ j * r.1 ^ q) = C ^ (j + 1) * (p.1 * r.1) ^ q := by
      rw [Nat.pow_succ, Nat.mul_pow]; ac_rfl
    rw [hL, hR] at hmul
    exact hmul

private theorem list_sum_le_of_pointwise {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := h x (List.mem_cons_self _ _)
    have htl := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

/-- **Pure-`Nat` List Minkowski Theorem**:
    If `B * v^q ≤ C * n^q` for every `(n, v) ∈ xs`, and `1 ≤ q`, then
    `B * (∑ v)^q ≤ C * (∑ n)^q`. -/
theorem minkowski_list_pow {C B q : Nat} (hq : 1 ≤ q) (xs : List (Nat × Nat))
    (hxs : ∀ p ∈ xs, B * p.2 ^ q ≤ C * p.1 ^ q) :
    B * (xs.map Prod.snd).sum ^ q ≤ C * (xs.map Prod.fst).sum ^ q := by
  have hmem := prodTuples_mem_pow_ineq C B q xs hxs q
  have hpt : ∀ pq ∈ prodTuples q xs, B * pq.2 ≤ C * pq.1 := by
    intro pq hpq
    have hpow := hmem pq hpq
    rw [← Nat.mul_pow, ← Nat.mul_pow] at hpow
    exact pow_le_pow_cancel_left_s16 hq hpow
  have hsum := list_sum_le_of_pointwise (prodTuples q xs)
    (fun pq => B * pq.2) (fun pq => C * pq.1) hpt
  rw [list_map_sum_mul_left_s16 B (prodTuples q xs) Prod.snd,
      list_map_sum_mul_left_s16 C (prodTuples q xs) Prod.fst,
      prodTuples_snd_sum q xs, prodTuples_fst_sum q xs] at hsum
  exact hsum

private theorem pow11_583_le : 583 ^ 49 * 11 ^ 11 ≤ 1000 ^ 49 := by decide
private theorem pow11_429_le : 429 ^ 49 * 43 ^ 11 ≤ 1000 ^ 49 := by decide

/-- **`P0-Thm-3.3` (2b): Pure-`Nat` asymmetric `(11, 43)` budget bound:
    `43^11 * N(B)^49 ≥ (B + 1)^11` for all `B ≥ 1`**. -/
theorem upBranchBudget_nat_bound (m B : Nat) (hB : 1 ≤ B) :
    (B + 1) ^ 11 ≤ 43 ^ 11 * (upBranchBudget m B).length ^ 49 := by
  induction B using Nat.strongRecOn generalizing m with
  | ind B ih =>
    by_cases hB43 : B < 43
    · have hB0 : B ≠ 0 := by omega
      have hdef : upBranchBudget m B = [m] := by rw [upBranchBudget]; simp [hB0, hB43]
      rw [hdef]
      simp only [List.length_singleton, Nat.one_pow, Nat.mul_one]
      exact Nat.pow_le_pow_left (by omega) 11
    · have hB0 : B ≠ 0 := by omega
      have hdef : upBranchBudget m B =
          upBranchBudget (upChild0 m) (B / 11) ++ upBranchBudget (upChild1 m) (B / 43) := by
        rw [upBranchBudget]; simp [hB0, hB43]
      rw [hdef, List.length_append]
      have hB11_pos : 1 ≤ B / 11 := by omega
      have hB43_pos : 1 ≤ B / 43 := by omega
      have ih0 := ih (B / 11) (Nat.div_lt_self (by omega) (by decide)) (upChild0 m) hB11_pos
      have ih1 := ih (B / 43) (Nat.div_lt_self (by omega) (by decide)) (upChild1 m) hB43_pos
      have hdiv11 : B + 1 ≤ 11 * (B / 11 + 1) := by omega
      have hdiv43 : B + 1 ≤ 43 * (B / 43 + 1) := by omega
      have hstep0 : (B + 1) ^ 11 * 583 ^ 49 ≤
          43 ^ 11 * 1000 ^ 49 * (upBranchBudget (upChild0 m) (B / 11)).length ^ 49 := by
        have hp1 : (B + 1) ^ 11 ≤ 11 ^ 11 * (B / 11 + 1) ^ 11 := by
          rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hdiv11 11
        have hp2 : (B + 1) ^ 11 * 583 ^ 49 ≤
            (11 ^ 11 * 583 ^ 49) * (B / 11 + 1) ^ 11 := by
          have := Nat.mul_le_mul_right (583 ^ 49) hp1
          have hre : (11 ^ 11 * (B / 11 + 1) ^ 11) * 583 ^ 49 =
              (11 ^ 11 * 583 ^ 49) * (B / 11 + 1) ^ 11 := by ac_rfl
          rwa [hre] at this
        have hp3 : (11 ^ 11 * 583 ^ 49) * (B / 11 + 1) ^ 11 ≤
            1000 ^ 49 * (43 ^ 11 * (upBranchBudget (upChild0 m) (B / 11)).length ^ 49) := by
          apply Nat.mul_le_mul
          · rw [Nat.mul_comm]; exact pow11_583_le
          · exact ih0
        have hre2 : 1000 ^ 49 * (43 ^ 11 * (upBranchBudget (upChild0 m) (B / 11)).length ^ 49) =
            43 ^ 11 * 1000 ^ 49 * (upBranchBudget (upChild0 m) (B / 11)).length ^ 49 := by ac_rfl
        exact Nat.le_trans hp2 (by rw [← hre2]; exact hp3)
      have hstep1 : (B + 1) ^ 11 * 429 ^ 49 ≤
          43 ^ 11 * 1000 ^ 49 * (upBranchBudget (upChild1 m) (B / 43)).length ^ 49 := by
        have hp1 : (B + 1) ^ 11 ≤ 43 ^ 11 * (B / 43 + 1) ^ 11 := by
          rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hdiv43 11
        have hp2 : (B + 1) ^ 11 * 429 ^ 49 ≤
            (43 ^ 11 * 429 ^ 49) * (B / 43 + 1) ^ 11 := by
          have := Nat.mul_le_mul_right (429 ^ 49) hp1
          have hre : (43 ^ 11 * (B / 43 + 1) ^ 11) * 429 ^ 49 =
              (43 ^ 11 * 429 ^ 49) * (B / 43 + 1) ^ 11 := by ac_rfl
          rwa [hre] at this
        have hp3 : (43 ^ 11 * 429 ^ 49) * (B / 43 + 1) ^ 11 ≤
            1000 ^ 49 * (43 ^ 11 * (upBranchBudget (upChild1 m) (B / 43)).length ^ 49) := by
          apply Nat.mul_le_mul
          · rw [Nat.mul_comm]; exact pow11_429_le
          · exact ih1
        have hre2 : 1000 ^ 49 * (43 ^ 11 * (upBranchBudget (upChild1 m) (B / 43)).length ^ 49) =
            43 ^ 11 * 1000 ^ 49 * (upBranchBudget (upChild1 m) (B / 43)).length ^ 49 := by ac_rfl
        exact Nat.le_trans hp2 (by rw [← hre2]; exact hp3)
      let N0 := (upBranchBudget (upChild0 m) (B / 11)).length
      let N1 := (upBranchBudget (upChild1 m) (B / 43)).length
      have hmink := minkowski_list_pow (C := 43 ^ 11 * 1000 ^ 49) (B := (B + 1) ^ 11) (q := 49)
        (by decide) [(N0, 583), (N1, 429)] (by
          intro p hp
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · exact hstep0
          · exact hstep1)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hmink
      have h1000 : 1000 ^ 49 ≤ (583 + 429) ^ 49 := Nat.pow_le_pow_left (by decide) 49
      have hL : (B + 1) ^ 11 * 1000 ^ 49 ≤ (B + 1) ^ 11 * (583 + 429) ^ 49 :=
        Nat.mul_le_mul_left _ h1000
      have hcomb : (B + 1) ^ 11 * 1000 ^ 49 ≤ 43 ^ 11 * (N0 + N1) ^ 49 * 1000 ^ 49 := by
        have hre : 43 ^ 11 * 1000 ^ 49 * (N0 + N1) ^ 49 =
            43 ^ 11 * (N0 + N1) ^ 49 * 1000 ^ 49 := by ac_rfl
        rw [← hre]
        exact Nat.le_trans hL hmink
      exact le_of_mul_le_mul_right_s16 hcomb (Nat.pow_pos (by decide))

/-- **`P0-Thm-3.3` (2c): All-scale asymmetric `(11, 43)` pure-`Nat` lower bound on `A_Y ∩ [1, x]`**. -/
theorem upward_asymmetric_nat_lower_bound {n_div : Nat} (hdiv : InEDiv n_div) :
    ∃ m0 : Nat, 3 ≤ m0 ∧ ∀ Y x : Nat, m0 ≤ Y → 3 * Y ≤ 2 * x →
      ∃ xs : List Nat, xs.Nodup ∧ (∀ n ∈ xs, NeverBelowY Y n ∧ 1 ≤ n ∧ n ≤ x) ∧
        (2 * x) ^ 11 ≤ 43 ^ 11 * xs.length ^ 49 * (3 * Y) ^ 11 := by
  obtain ⟨m0, hm0_ge3, hloc⟩ := eDiv_all_scale_root_localization hdiv
  refine ⟨m0, hm0_ge3, fun Y x hY hx => ?_⟩
  obtain ⟨a', ha'_ge, _, ha'_2le, ha'_mod4, ha'_ge3, ha'_mod3, _, ha'_nb⟩ := hloc Y hY
  have ha'_odd : a' % 2 = 1 := by omega
  have ha'_le_x : a' ≤ x := by omega
  let B := x / a'
  have hB_pos : 1 ≤ B := by
    dsimp [B]
    by_cases h0 : x / a' = 0
    · have hdiv : a' * (x / a') + x % a' = x := Nat.div_add_mod x a'
      have hmod := Nat.mod_lt x (by omega : 0 < a')
      rw [h0, Nat.mul_zero, Nat.zero_add] at hdiv
      omega
    · exact Nat.pos_of_ne_zero h0
  obtain ⟨hnd, hall⟩ := upBranchBudget_props B a' hB_pos ha'_ge3 ha'_odd ha'_mod3 ha'_nb
  have hB_bound := upBranchBudget_nat_bound a' B hB_pos
  refine ⟨upBranchBudget a' B, hnd, fun n hn => ?_, ?_⟩
  · obtain ⟨hn_nb, hn3, _, _, hn_le, _⟩ := hall n hn
    have hBa : B * a' ≤ x := Nat.div_mul_le_self x a'
    exact ⟨hn_nb, by omega, Nat.le_trans hn_le hBa⟩
  · have hdiv_lt : x < (B + 1) * a' := by
      dsimp [B]
      have := Nat.div_add_mod x a'
      have hmod_lt := Nat.mod_lt x (by omega : 0 < a')
      rw [Nat.mul_comm a' (x / a')] at this
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have h2x_le : 2 * x ≤ (B + 1) * (3 * Y) := by
      have h1 : 2 * x < (B + 1) * (2 * a') := by
        have h2 : (B + 1) * (2 * a') = 2 * ((B + 1) * a') := by ac_rfl
        omega
      have h2 : (B + 1) * (2 * a') ≤ (B + 1) * (3 * Y) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    have hp1 : (2 * x) ^ 11 ≤ (B + 1) ^ 11 * (3 * Y) ^ 11 := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left h2x_le 11
    have hp2 : (B + 1) ^ 11 * (3 * Y) ^ 11 ≤
        (43 ^ 11 * (upBranchBudget a' B).length ^ 49) * (3 * Y) ^ 11 :=
      Nat.mul_le_mul_right _ hB_bound
    exact Nat.le_trans hp1 hp2

/-- **`P0-Thm-3.4` (General): All-scale reduction of `E_div = ∅` from any sparse upper bound on `A_{f(x)} ∩ [1, x]`**. -/
theorem eDiv_empty_of_sparse_A_Y_gen {p q C_scale : Nat}
    (_hp : 1 ≤ p) (_hq : 1 ≤ q) (_hCs : 1 ≤ C_scale)
    (hLower : ∀ n_div : Nat, InEDiv n_div →
      ∃ m0 c_num c_den : Nat, 3 ≤ m0 ∧ 1 ≤ c_num ∧ 1 ≤ c_den ∧
        ∀ Y x : Nat, m0 ≤ Y → C_scale * Y ≤ 2 * x →
          ∃ xs : List Nat, xs.Nodup ∧ (∀ n ∈ xs, NeverBelowY Y n ∧ 1 ≤ n ∧ n ≤ x) ∧
            c_num * x ^ p ≤ c_den * xs.length ^ q * Y ^ p)
    (f : Nat → Nat)
    (hf_inf : ∀ M : Nat, ∃ X0 : Nat, ∀ x : Nat, X0 ≤ x → M ≤ f x)
    (hf_ceil : ∃ X1 : Nat, ∀ x : Nat, X1 ≤ x → C_scale * f x ≤ 2 * x)
    (hf_sparse : ∀ c_num c_den : Nat, 1 ≤ c_num → 1 ≤ c_den →
      ∃ X2 : Nat, ∀ x : Nat, X2 ≤ x →
        ∀ xs : List Nat, xs.Nodup → (∀ n ∈ xs, NeverBelowY (f x) n ∧ 1 ≤ n ∧ n ≤ x) →
          c_den * xs.length ^ q * (f x) ^ p < c_num * x ^ p) :
    EDivEmpty := by
  intro n_div hdiv
  obtain ⟨m0, c_num, c_den, _, hc_num, hc_den, hlow⟩ := hLower n_div hdiv
  obtain ⟨X0, hX0⟩ := hf_inf m0
  obtain ⟨X1, hX1⟩ := hf_ceil
  obtain ⟨X2, hX2⟩ := hf_sparse c_num c_den hc_num hc_den
  let x := max X0 (max X1 X2)
  have hx0 : X0 ≤ x := Nat.le_max_left _ _
  have hx1 : X1 ≤ x := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hx2 : X2 ≤ x := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  obtain ⟨xs, hnd, hall, hlow_bd⟩ := hlow (f x) x (hX0 x hx0) (hX1 x hx1)
  have hup_bd := hX2 x hx2 xs hnd hall
  omega

/-- **`P0-Thm-3.4` (Phase 0 Specialization, exponent `11/49`)**:
    If `f(x) → ∞`, `3 * f(x) ≤ 2 * x` eventually, and `#(A_{f(x)} ∩ [1, x]) = o((x / f(x))^{11/49})`,
    then `E_div = ∅`. -/
theorem eDiv_empty_of_sparse_A_Y (f : Nat → Nat)
    (hf_inf : ∀ M : Nat, ∃ X0 : Nat, ∀ x : Nat, X0 ≤ x → M ≤ f x)
    (hf_ceil : ∃ X1 : Nat, ∀ x : Nat, X1 ≤ x → 3 * f x ≤ 2 * x)
    (hf_sparse : ∀ c_num c_den : Nat, 1 ≤ c_num → 1 ≤ c_den →
      ∃ X2 : Nat, ∀ x : Nat, X2 ≤ x →
        ∀ xs : List Nat, xs.Nodup → (∀ n ∈ xs, NeverBelowY (f x) n ∧ 1 ≤ n ∧ n ≤ x) →
          c_den * xs.length ^ 49 * (f x) ^ 11 < c_num * x ^ 11) :
    EDivEmpty := by
  refine eDiv_empty_of_sparse_A_Y_gen (p := 11) (q := 49) (C_scale := 3)
    (by decide) (by decide) (by decide) ?_ f hf_inf hf_ceil hf_sparse
  intro n_div hdiv
  obtain ⟨m0, hm0, hbd⟩ := upward_asymmetric_nat_lower_bound hdiv
  refine ⟨m0, 2 ^ 11, 43 ^ 11 * 3 ^ 11, hm0, by decide, by decide, fun Y x hY hx => ?_⟩
  obtain ⟨xs, hnd, hall, hnat⟩ := hbd Y x hY hx
  refine ⟨xs, hnd, hall, ?_⟩
  have hL : 2 ^ 11 * x ^ 11 = (2 * x) ^ 11 := by rw [Nat.mul_pow]
  have hR : 43 ^ 11 * 3 ^ 11 * xs.length ^ 49 * Y ^ 11 =
      43 ^ 11 * xs.length ^ 49 * (3 * Y) ^ 11 := by
    rw [Nat.mul_pow]; ac_rfl
  rw [hL, hR]
  exact hnat

/-! ## Section 5: `B1-Thm-B1` (Multi-Step Upward Macro-Tree Collatz–Wielandt Theorem) -/

/-- Inverse of `unitIdx`: maps `i ∈ [0, 2 * 3^(K-1))` to `r ∈ (ℤ/3^K ℤ)^×`. -/
def invUnitIdx (i : Nat) : Nat :=
  3 * (i / 2) + (i % 2 + 1)

theorem unitIdx_invUnitIdx (i : Nat) : unitIdx (invUnitIdx i) = i := by
  unfold unitIdx invUnitIdx
  omega

theorem invUnitIdx_unitIdx {r : Nat} (hr : r % 3 ≠ 0) : invUnitIdx (unitIdx r) = r := by
  unfold unitIdx invUnitIdx
  omega

theorem invUnitIdx_mod3_ne_zero (i : Nat) : invUnitIdx i % 3 ≠ 0 := by
  unfold invUnitIdx
  omega

theorem invUnitIdx_lt {i K : Nat} (hK : 1 ≤ K) (hi : i < 2 * 3 ^ (K - 1)) :
    invUnitIdx i < 3 ^ K := by
  have h3K : 3 ^ K = 3 * 3 ^ (K - 1) := by
    cases K with
    | zero => omega
    | succ k => simp [Nat.pow_succ, Nat.mul_comm]
  unfold invUnitIdx
  omega

theorem unitIdx_lt_bound {r K : Nat} (hK : 1 ≤ K) (hr_lt : r < 3 ^ K) (_hr3 : r % 3 ≠ 0) :
    unitIdx r < 2 * 3 ^ (K - 1) := by
  have h3K : 3 ^ K = 3 * 3 ^ (K - 1) := by
    cases K with
    | zero => omega
    | succ k => simp [Nat.pow_succ, Nat.mul_comm]
  unfold unitIdx
  omega

/-- Macro-edge in a prefix-free upward predecessor macro-tree. -/
structure MacroEdge where
  steps : List Nat
  uIdx  : Nat

/-- Pure-`Nat` Collatz–Wielandt certificate over `(ℤ/3^K ℤ)^×`. -/
structure CWCert where
  K       : Nat
  p       : Nat
  q       : Nat
  minM    : Nat
  kappa   : Nat
  bThresh : Nat
  prec    : Nat
  weights : List Nat
  uTable  : List (Nat × Nat × Nat)
  trees   : List (List MacroEdge)

/-- Prefix check on `List Nat`. -/
def isPrefixNat : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a == b && isPrefixNat as bs

private theorem isPrefixNat_refl (xs : List Nat) : isPrefixNat xs xs = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [isPrefixNat, ih]

private theorem isPrefixNat_append_right (xs ys : List Nat) :
    isPrefixNat xs (xs ++ ys) = true := by
  induction xs with
  | nil => simp [isPrefixNat]
  | cons x xs ih => simp [isPrefixNat, ih]

private theorem isPrefixNat_append_of_prefix {xs ys zs : List Nat}
    (h : isPrefixNat xs ys = true) : isPrefixNat xs (ys ++ zs) = true := by
  induction xs generalizing ys with
  | nil => simp [isPrefixNat]
  | cons x xs ih =>
    cases ys with
    | nil => simp [isPrefixNat] at h
    | cons y ys =>
      simp only [isPrefixNat, Bool.and_eq_true, beq_iff_eq] at h ⊢
      exact ⟨h.1, ih h.2⟩

/-- Pairwise prefix-freeness check on `List (List Nat)`. -/
def noPrefixPairs : List (List Nat) → Bool
  | [] => true
  | p :: ps => ps.all (fun q => !(isPrefixNat p q) && !(isPrefixNat q p)) && noPrefixPairs ps

private theorem noPrefixPairs_spec {ps : List (List Nat)} (h : noPrefixPairs ps = true) :
    ps.Nodup ∧ ∀ a ∈ ps, ∀ b ∈ ps, a ≠ b → isPrefixNat a b = false := by
  induction ps with
  | nil => exact ⟨by simp [List.Nodup], fun _ h => by simp at h⟩
  | cons p ps ih =>
    unfold noPrefixPairs at h
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hpair, hrest⟩ := h
    obtain ⟨hnd_ps, hdisj_ps⟩ := ih hrest
    have hp_not_mem : p ∉ ps := by
      intro hmem
      have hp1 := (hpair p hmem).1
      rw [isPrefixNat_refl] at hp1
      simp at hp1
    have hnd : (p :: ps).Nodup := by
      rw [List.Nodup, List.pairwise_cons]
      exact ⟨fun y hy heq => by subst heq; exact hp_not_mem hy, hnd_ps⟩
    refine ⟨hnd, fun a ha b hb hne => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha_ps <;>
      rcases List.mem_cons.mp hb with rfl | hb_ps
    · exact False.elim (hne rfl)
    · exact (hpair b hb_ps).1
    · exact (hpair a ha_ps).2
    · exact hdisj_ps a ha_ps b hb_ps hne

/-- Step-by-step algebraic verifier for a macro-edge starting from residue `rCur`. -/
def stepCheckGo (K minM : Nat) (rCur curS curD curC : Nat) :
    List Nat → Option (Nat × Nat × Nat × Nat)
  | [] => some (curS, curD, curC, rCur)
  | s :: rest =>
    if s == 0 then none else
    let newS := curS + s
    let newD := curD + 1
    let newC := curC * (2 ^ s) + 3 ^ curD
    let p2 := 2 ^ newS
    let p3 := 3 ^ newD
    if p3 < p2 && newC < (p2 - p3) * minM && (rCur * 2 ^ s) % 3 == 1 then
      let nxt := ((rCur * 2 ^ s - 1) / 3) % (3 ^ (K - newD))
      if nxt % 3 != 0 then stepCheckGo K minM nxt newS newD newC rest else none
    else none

/-- Entrypoint for `stepCheckGo` from `(0, 0, 0)`. -/
def stepCheck (K minM rStart : Nat) (steps : List Nat) :
    Option (Nat × Nat × Nat × Nat) :=
  stepCheckGo K minM rStart 0 0 0 steps

/-- Minimum weight across all `3^d` lifts congruent to `rNext (mod 3^(K - d))`. -/
def minLiftWGo (remMod rNext : Nat) (weights : List Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | l + 1, acc =>
    let idx := unitIdx (rNext + l * remMod)
    let w := weights.getD idx 0
    let acc' := if acc == 0 then w else Nat.min acc w
    minLiftWGo remMod rNext weights l acc'

/-- Edge weight helper matching `checkTreeEdges`. -/
def edgeWeight (c : CWCert) (r : Nat) (e : MacroEdge) : Nat :=
  match stepCheck c.K c.minM r e.steps with
  | none => 0
  | some (_sTot, d, _, rNext) =>
    match c.uTable[e.uIdx]? with
    | none => 0
    | some (_, _, uVal) =>
      minLiftWGo (3 ^ (c.K - d)) rNext c.weights (3 ^ d) 0 * uVal

/-- Edge loop checker for a single state tree. -/
def checkTreeEdges (c : CWCert) (r wR : Nat) : List MacroEdge → Nat → Bool
  | [], acc => wR * c.prec <= acc
  | e :: rest, acc =>
    if e.steps.isEmpty || e.steps.length >= c.K then false else
    match stepCheck c.K c.minM r e.steps with
    | none => false
    | some (sTot, d, _, rNext) =>
      let den := 3 ^ d
      let num := 2 ^ sTot
      match c.uTable[e.uIdx]? with
      | none => false
      | some (uDen, uNum2, uVal) =>
        if uDen != den || uNum2 != num then false else
        if !(num - 1 <= c.kappa * (num - den) && num <= c.bThresh * den) then false else
        let mw := minLiftWGo (3 ^ (c.K - d)) rNext c.weights (3 ^ d) 0
        if mw == 0 then false else
        checkTreeEdges c r wR rest (acc + mw * uVal)

/-- State-level CW tree verifier. -/
def checkTree (c : CWCert) (i : Nat) (edges : List MacroEdge) : Bool :=
  let r := invUnitIdx i
  let wR := c.weights.getD i 0
  if edges.isEmpty || !noPrefixPairs (edges.map (·.steps)) then false else
  checkTreeEdges c r wR edges 0

/-- Full pure-`Nat` Collatz–Wielandt certificate verifier. -/
def isValidCW (c : CWCert) : Bool :=
  1 <= c.K && 1 <= c.p && 1 <= c.q && 3 <= c.minM &&
  1 <= c.kappa && 2 <= c.bThresh && 1 <= c.prec &&
  c.weights.length == 2 * 3 ^ (c.K - 1) &&
  c.trees.length == 2 * 3 ^ (c.K - 1) &&
  c.weights.all (fun w => 1 <= w) &&
  c.uTable.all (fun (den, num, uVal) =>
    1 <= den && den < num && 1 <= uVal && uVal ^ c.q * num ^ c.p <= c.prec ^ c.q * den ^ c.p) &&
  (List.range c.trees.length).all (fun i => checkTree c i (c.trees.getD i []))

/-- Apply backward macro-edge `(s_1, ..., s_d)` starting at `m`. -/
def applyMacroEdge (m : Nat) : List Nat → Nat
  | [] => m
  | s :: rest => applyMacroEdge ((2 ^ s * m - 1) / 3) rest

/-- Multi-step upward-only adaptive-budget macro-tree. -/
def upMacroTreeBudget (c : CWCert) (m B : Nat) : List Nat :=
  if B = 0 then []
  else if B < c.bThresh then [m]
  else
    let i := unitIdx (m % 3 ^ c.K)
    let edges := c.trees.getD i []
    edges.flatMap fun e =>
      let childB := (B * 3 ^ e.steps.length) / 2 ^ e.steps.sum
      if childB < B then
        upMacroTreeBudget c (applyMacroEdge m e.steps) childB
      else []
termination_by B
decreasing_by
  exact ‹childB < B›

private theorem iterT_pow2_drop (a b y : Nat) :
    iterT a (2 ^ (a + b) * y) = 2 ^ b * y := by
  induction a generalizing b y with
  | zero => simp [iterT]
  | succ a ih =>
    have h1 : 2 ^ (a + 1 + b) * y = 2 * (2 ^ (a + b) * y) := by
      rw [show a + 1 + b = (a + b) + 1 by omega, Nat.pow_succ]; ac_rfl
    rw [iterT, h1, T_even]
    exact ih b y

private theorem iterT_backward_step {s m_cur m_next m0 : Nat}
    (hs : 1 ≤ s) (hm_odd : m_cur % 2 = 1) (h3 : 3 * m_next + 1 = 2 ^ s * m_cur)
    (_hm0 : 1 ≤ m0) (hm0_le : m0 ≤ m_cur) :
    m_next % 2 = 1 ∧
    iterT s m_next = m_cur ∧
    ∀ j : Nat, 1 ≤ j → j < s → iterT j m_next % 2 = 0 ∧ m0 < iterT j m_next := by
  have h2s_even : (2 ^ s * m_cur) % 2 = 0 := by
    have hsplit : s = (s - 1) + 1 := by omega
    rw [hsplit, Nat.pow_succ]
    have hmul : 2 ^ (s - 1) * 2 * m_cur = 2 * (2 ^ (s - 1) * m_cur) := by ac_rfl
    rw [hmul]; omega
  have hnext_odd : m_next % 2 = 1 := by omega
  have hT1 : T m_next = 2 ^ (s - 1) * m_cur := by
    unfold T
    have hne : m_next % 2 ≠ 0 := by omega
    simp only [hne, ite_false]
    have hpow : 2 ^ s * m_cur = 2 * (2 ^ (s - 1) * m_cur) := by
      have hsplit : s = (s - 1) + 1 := by omega
      conv => lhs; rw [hsplit, Nat.pow_succ]
      ac_rfl
    rw [h3, hpow]
    exact Nat.mul_div_right _ (by decide : 0 < 2)
  have hiter_j : ∀ j : Nat, 1 ≤ j → j ≤ s → iterT j m_next = 2 ^ (s - j) * m_cur := by
    intro j hj1 hjs
    have hj_eq : j = 1 + (j - 1) := by omega
    rw [hj_eq, iterT_add_s16]
    change iterT (j - 1) (T m_next) = 2 ^ (s - (1 + (j - 1))) * m_cur
    have hss : s - (1 + (j - 1)) = s - j := by omega
    rw [hss, hT1]
    have hs1 : s - 1 = (j - 1) + (s - j) := by omega
    rw [hs1]
    exact iterT_pow2_drop (j - 1) (s - j) m_cur
  refine ⟨hnext_odd, ?_, ?_⟩
  · have := hiter_j s hs (Nat.le_refl s)
    simpa using this
  · intro j hj1 hjs
    rw [hiter_j j hj1 (by omega)]
    have hpow_ge2 : 2 ≤ 2 ^ (s - j) := by
      have h1 : s - j = (s - j - 1) + 1 := by omega
      have h2 : 1 ≤ 2 ^ (s - j - 1) := Nat.pow_pos (by decide)
      conv => rhs; rw [h1, Nat.pow_succ]
      omega
    have hpow_ev : (2 ^ (s - j) * m_cur) % 2 = 0 := by
      have h1 : s - j = (s - j - 1) + 1 := by omega
      conv => lhs; lhs; lhs; rw [h1, Nat.pow_succ]
      have hmul : 2 ^ (s - j - 1) * 2 * m_cur = 2 * (2 ^ (s - j - 1) * m_cur) := by ac_rfl
      rw [hmul]; omega
    refine ⟨hpow_ev, ?_⟩
    have hmul : 2 * m_cur ≤ 2 ^ (s - j) * m_cur := Nat.mul_le_mul_right m_cur hpow_ge2
    omega

private theorem mod_pow3_of_le {a b x : Nat} (hab : a ≤ b) :
    (x % 3 ^ b) % 3 ^ a = x % 3 ^ a := by
  have hdvd : 3 ^ a ∣ 3 ^ b := by
    refine ⟨3 ^ (b - a), ?_⟩
    rw [← Nat.pow_add, Nat.add_sub_cancel' hab]
  exact Nat.mod_mod_of_dvd x hdvd

private theorem stepCheckGo_spec {K minM : Nat} (hminM : 3 ≤ minM) :
    ∀ (steps : List Nat) (m0 mCur rCur curS curD curC sTot dTot cTot rNext : Nat),
      curD + steps.length < K →
      minM ≤ m0 →
      m0 ≤ mCur →
      mCur % 3 ^ (K - curD) = rCur →
      rCur % 3 ≠ 0 →
      mCur % 2 = 1 →
      3 ^ curD * mCur + curC = 2 ^ curS * m0 →
      stepCheckGo K minM rCur curS curD curC steps = some (sTot, dTot, cTot, rNext) →
      let z := applyMacroEdge mCur steps
      sTot = curS + steps.sum ∧
      dTot = curD + steps.length ∧
      3 ^ dTot * z + cTot = 2 ^ sTot * m0 ∧
      z % 3 ^ (K - dTot) = rNext ∧
      rNext % 3 ≠ 0 ∧
      z % 3 ≠ 0 ∧
      z % 2 = 1 ∧
      iterT (sTot - curS) z = mCur ∧
      (1 ≤ steps.length →
        m0 < z ∧ ∀ j : Nat, j < sTot - curS → m0 < iterT j z) := by
  intro steps
  induction steps with
  | nil =>
    intro m0 mCur rCur curS curD curC sTot dTot cTot rNext
      hK hm0 hm0_le hmod hr3 hm_odd heq hsc
    simp only [stepCheckGo, Option.some.injEq, Prod.mk.injEq] at hsc
    rcases hsc with ⟨rfl, rfl, rfl, rfl⟩
    have hK1 : 1 ≤ K - curD := by simp at hK; omega
    have hm_3 : mCur % 3 ≠ 0 := by
      have h1 : (mCur % 3 ^ (K - curD)) % 3 = mCur % 3 := by
        have hdvd : 3 ∣ 3 ^ (K - curD) := by
          refine ⟨3 ^ (K - curD - 1), ?_⟩
          have hsplit : K - curD = (K - curD - 1) + 1 := by omega
          conv => lhs; rw [hsplit, Nat.pow_succ, Nat.mul_comm]
        exact Nat.mod_mod_of_dvd mCur hdvd
      rw [hmod] at h1
      omega
    refine ⟨by simp, by simp, heq, hmod, hr3, hm_3, hm_odd, by simp [applyMacroEdge, iterT], ?_⟩
    intro hlen; simp at hlen
  | cons s rest ih =>
    intro m0 mCur rCur curS curD curC sTot dTot cTot rNext
      hK hm0 hm0_le hmod hr3 hm_odd heq hsc
    unfold stepCheckGo at hsc
    by_cases hs0 : s == 0
    · simp [hs0] at hsc
    · have hs_pos : 1 ≤ s := by
        have : s ≠ 0 := by intro h; subst h; simp at hs0
        omega
      simp only [hs0, Bool.false_eq_true, ↓reduceIte] at hsc
      let newS := curS + s
      let newD := curD + 1
      let newC := curC * 2 ^ s + 3 ^ curD
      let p2 := 2 ^ newS
      let p3 := 3 ^ newD
      by_cases hcond : (p3 < p2 && newC < (p2 - p3) * minM && (rCur * 2 ^ s) % 3 == 1) = true
      · simp only [hcond, ↓reduceIte] at hsc
        let nxt := ((rCur * 2 ^ s - 1) / 3) % 3 ^ (K - newD)
        by_cases hnxt3 : (nxt % 3 != 0) = true
        · simp only [hnxt3, ↓reduceIte] at hsc
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
          obtain ⟨⟨hp3_lt_p2, hnewC_lt⟩, hr2s_mod3⟩ := hcond
          have hnxt_mod3 : nxt % 3 ≠ 0 := by simpa using hnxt3
          have hK_curD : 1 ≤ K - curD := by simp at hK; omega
          have hmCur_mod3 : mCur % 3 = rCur % 3 := by
            have hdvd : 3 ∣ 3 ^ (K - curD) := by
              refine ⟨3 ^ (K - curD - 1), ?_⟩
              have hsplit : K - curD = (K - curD - 1) + 1 := by omega
              conv => lhs; rw [hsplit, Nat.pow_succ, Nat.mul_comm]
            rw [← hmod]
            exact (Nat.mod_mod_of_dvd mCur hdvd).symm
          have hm2s_mod3 : (2 ^ s * mCur) % 3 = 1 := by
            have h1 : (2 ^ s * mCur) % 3 = ((2 ^ s % 3) * (mCur % 3)) % 3 := Nat.mul_mod _ _ 3
            have h2 : (rCur * 2 ^ s) % 3 = ((rCur % 3) * (2 ^ s % 3)) % 3 := Nat.mul_mod _ _ 3
            rw [hmCur_mod3, Nat.mul_comm (2 ^ s % 3) (rCur % 3), ← h2, hr2s_mod3] at h1
            exact h1
          let mNext := (2 ^ s * mCur - 1) / 3
          have hmNext_eq : 3 * mNext + 1 = 2 ^ s * mCur := by
            dsimp [mNext]
            have hpos : 1 ≤ 2 ^ s * mCur := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
            omega
          have hnew_eq : 3 ^ newD * mNext + newC = 2 ^ newS * m0 := by
            dsimp [newD, newC, newS]
            have h1 : 3 ^ (curD + 1) * mNext + (curC * 2 ^ s + 3 ^ curD) =
                3 ^ curD * (3 * mNext + 1) + curC * 2 ^ s := by
              rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one]; ac_rfl
            have h2 : 3 ^ curD * (3 * mNext + 1) + curC * 2 ^ s =
                2 ^ s * (3 ^ curD * mCur + curC) := by
              rw [hmNext_eq, Nat.mul_add]; ac_rfl
            have h3 : 2 ^ s * (3 ^ curD * mCur + curC) = 2 ^ (curS + s) * m0 := by
              rw [heq, Nat.pow_add]; ac_rfl
            exact h1.trans (h2.trans h3)
          have hm0_lt_mNext : m0 < mNext := by
            have h3p_lt : 3 ^ newD * m0 + newC < 3 ^ newD * m0 + (p2 - p3) * minM :=
              Nat.add_lt_add_left hnewC_lt _
            have hmin_le : (p2 - p3) * minM ≤ (p2 - p3) * m0 :=
              Nat.mul_le_mul_left _ hm0
            have hsub_eq : 3 ^ newD * m0 + (p2 - p3) * m0 = 2 ^ newS * m0 := by
              dsimp [p2, p3]
              rw [← Nat.add_mul, Nat.add_sub_cancel' (Nat.le_of_lt hp3_lt_p2)]
            have hlt_mul : 3 ^ newD * m0 < 3 ^ newD * mNext := by
              omega
            exact Nat.lt_of_mul_lt_mul_left hlt_mul
          have hmNext_mod : mNext % 3 ^ (K - newD) = nxt := by
            have hK_split : K - curD = (K - newD) + 1 := by
              dsimp [newD]; simp only [List.length_cons] at hK; omega
            let q := mCur / 3 ^ (K - curD)
            have hmCur_eq : mCur = rCur + q * 3 ^ (K - curD) := by
              have hdiv := Nat.div_add_mod mCur (3 ^ (K - curD))
              rw [hmod, Nat.mul_comm] at hdiv
              change q * 3 ^ (K - curD) + rCur = mCur at hdiv
              omega
            have hr2s_pos : 1 ≤ rCur * 2 ^ s := by omega
            have hdiv3_r : 3 * ((rCur * 2 ^ s - 1) / 3) = rCur * 2 ^ s - 1 := by omega
            have hpow_split : 3 ^ (K - curD) = 3 * 3 ^ (K - newD) := by
              conv => lhs; rw [hK_split, Nat.pow_succ, Nat.mul_comm]
            have hmNext_3 : 3 * mNext = 3 * ((rCur * 2 ^ s - 1) / 3 + q * 2 ^ s * 3 ^ (K - newD)) := by
              have hA : 2 ^ s * mCur - 1 = (rCur * 2 ^ s - 1) + 3 * (q * 2 ^ s * 3 ^ (K - newD)) := by
                rw [hmCur_eq, Nat.mul_add, hpow_split]
                have hB : 2 ^ s * rCur = rCur * 2 ^ s := by ac_rfl
                have hC : 2 ^ s * (q * (3 * 3 ^ (K - newD))) =
                    3 * (q * 2 ^ s * 3 ^ (K - newD)) := by ac_rfl
                rw [hB, hC]
                omega
              omega
            have hmNext_eq2 : mNext = (rCur * 2 ^ s - 1) / 3 + (q * 2 ^ s) * 3 ^ (K - newD) :=
              Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hmNext_3
            dsimp [nxt]
            rw [hmNext_eq2, Nat.add_mul_mod_self_right]
          obtain ⟨hmNext_odd, hmNext_iter, hmNext_mid⟩ :=
            iterT_backward_step hs_pos hm_odd hmNext_eq (by omega) hm0_le
          have hih := ih m0 mNext nxt newS newD newC sTot dTot cTot rNext
            (by dsimp [newD]; simp only [List.length_cons] at hK; omega)
            hm0 (Nat.le_of_lt hm0_lt_mNext) hmNext_mod hnxt_mod3 hmNext_odd hnew_eq hsc
          obtain ⟨hsTot, hdTot, h3d_eq, hz_mod, hrN_3, hz_3, hz_odd, hz_iter, hz_mid⟩ := hih
          have hz_def : applyMacroEdge mCur (s :: rest) = applyMacroEdge mNext rest := rfl
          refine ⟨by dsimp [newS] at hsTot; simp only [List.sum_cons]; omega,
            by dsimp [newD] at hdTot; simp only [List.length_cons]; omega,
            h3d_eq, hz_mod, hrN_3, hz_3, hz_odd, ?_, ?_⟩
          · rw [hz_def]
            have hsplit : sTot - curS = (sTot - newS) + s := by
              dsimp [newS] at hsTot ⊢; omega
            rw [hsplit, iterT_add_s16, hz_iter, hmNext_iter]
          · intro _
            cases rest with
            | nil =>
              have hs_eq : sTot = newS := by
                dsimp [newS] at hsTot
                have h0 : ([] : List Nat).sum = 0 := rfl
                omega
              have hz_eq : applyMacroEdge mCur [s] = mNext := rfl
              rw [hz_eq]
              refine ⟨hm0_lt_mNext, fun j hj => ?_⟩
              have hj_lt_s : j < s := by dsimp [newS] at hs_eq; omega
              cases j with
              | zero => simpa [iterT] using hm0_lt_mNext
              | succ j' => exact (hmNext_mid (j' + 1) (by omega) hj_lt_s).2
            | cons s2 rest2 =>
              have hlen_pos : 1 ≤ (s2 :: rest2).length := by simp
              obtain ⟨hm0_lt_z, hmid_rest⟩ := hz_mid hlen_pos
              refine ⟨hm0_lt_z, fun j hj => ?_⟩
              rw [hz_def]
              by_cases hj_rest : j < sTot - newS
              · exact hmid_rest j hj_rest
              · have hsplit : j = (sTot - newS) + (j - (sTot - newS)) := by omega
                rw [hsplit, iterT_add_s16, hz_iter]
                have hj_lt_s : j - (sTot - newS) < s := by dsimp [newS] at hsTot; omega
                cases hdiff : j - (sTot - newS) with
                | zero => simpa [iterT] using hm0_lt_mNext
                | succ k => exact (hmNext_mid (k + 1) (by omega) (by omega)).2
        · simp [hnxt3] at hsc
      · simp [hcond] at hsc

private theorem stepCheckGo_append (K minM r curS curD curC : Nat) (xs ys : List Nat) :
    stepCheckGo K minM r curS curD curC (xs ++ ys) =
      (stepCheckGo K minM r curS curD curC xs).bind
        (fun (s', d', C', r') => stepCheckGo K minM r' s' d' C' ys) := by
  induction xs generalizing r curS curD curC with
  | nil =>
    rw [List.nil_append]
    simp [stepCheckGo]
  | cons s xs ih =>
    rw [List.cons_append]
    conv => lhs; unfold stepCheckGo
    conv => rhs; arg 1; unfold stepCheckGo
    by_cases hs0 : s == 0
    · simp [hs0]
    · simp only [hs0, Bool.false_eq_true, ↓reduceIte]
      by_cases hcond : (3 ^ (curD + 1) < 2 ^ (curS + s) &&
          curC * 2 ^ s + 3 ^ curD < (2 ^ (curS + s) - 3 ^ (curD + 1)) * minM &&
          (r * 2 ^ s) % 3 == 1) = true
      · simp only [hcond, ↓reduceIte]
        by_cases hnxt : ((((r * 2 ^ s - 1) / 3) % 3 ^ (K - (curD + 1))) % 3 != 0) = true
        · simp only [hnxt, ↓reduceIte]
          exact ih (((r * 2 ^ s - 1) / 3) % 3 ^ (K - (curD + 1))) (curS + s) (curD + 1)
            (curC * 2 ^ s + 3 ^ curD)
        · simp [hnxt]
      · simp [hcond]

private theorem applyMacroEdge_append (m : Nat) (xs ys : List Nat) :
    applyMacroEdge m (xs ++ ys) = applyMacroEdge (applyMacroEdge m xs) ys := by
  induction xs generalizing m with
  | nil => simp [applyMacroEdge]
  | cons s xs ih => simp [applyMacroEdge, ih]

private theorem list_split_last_s16 {α : Type} :
    ∀ xs : List α, 1 ≤ xs.length → ∃ xs' : List α, ∃ x : α, xs = xs' ++ [x] ∧ xs'.length + 1 = xs.length
  | [], h => by simp at h
  | [x], _ => ⟨[], x, rfl, rfl⟩
  | x :: y :: rest, _ => by
    obtain ⟨ys, last, heq, hlen⟩ := list_split_last_s16 (y :: rest) (by simp)
    refine ⟨x :: ys, last, ?_, ?_⟩
    · rw [List.cons_append, heq]
    · simp only [List.length_cons] at hlen ⊢; omega

private theorem macroEdge_unique_parse_aux {K minM m : Nat}
    (hminM : 3 ≤ minM) (hm0 : minM ≤ m) (hm_odd : m % 2 = 1) (hm3 : m % 3 ≠ 0) :
    ∀ (n : Nat) (e₁ e₂ : List Nat) (t : Nat),
      e₁.length ≤ n →
      1 ≤ e₁.length → e₁.length < K →
      1 ≤ e₂.length → e₂.length < K →
      (∃ r₁ s₁ d₁ c₁, stepCheck K minM (m % 3 ^ K) e₁ = some (s₁, d₁, c₁, r₁) ∧ t < s₁) →
      (∃ r₂ s₂ d₂ c₂, stepCheck K minM (m % 3 ^ K) e₂ = some (s₂, d₂, c₂, r₂)) →
      iterT t (applyMacroEdge m e₁) = applyMacroEdge m e₂ →
      (t = 0 → e₁ = e₂) ∧ (0 < t → isPrefixNat e₂ e₁ = true) := by
  intro n
  induction n with
  | zero =>
    intro e₁ _ _ hn_le he₁_pos
    omega
  | succ n ih =>
    intro e₁ e₂ t hn_le he₁_pos he₁_K he₂_pos he₂_K hs₁ hs₂ hiter
    rcases hs₁ with ⟨r₁, s₁, d₁, c₁, hsc₁, ht_lt⟩
    rcases hs₂ with ⟨r₂, s₂, d₂, c₂, hsc₂⟩
    have hK_pos : 1 ≤ K := by omega
    have hr_mod3 : (m % 3 ^ K) % 3 ≠ 0 := by
      have : (m % 3 ^ K) % 3 = m % 3 := mod_pow3_of_le hK_pos
      omega
    have hspec₁ := stepCheckGo_spec hminM e₁ m m (m % 3 ^ K) 0 0 0 s₁ d₁ c₁ r₁
      (by omega) hm0 (Nat.le_refl m) rfl hr_mod3 hm_odd (by simp) hsc₁
    have hspec₂ := stepCheckGo_spec hminM e₂ m m (m % 3 ^ K) 0 0 0 s₂ d₂ c₂ r₂
      (by omega) hm0 (Nat.le_refl m) rfl hr_mod3 hm_odd (by simp) hsc₂
    obtain ⟨e₁', a₁, he₁_eq, he₁'_len_eq⟩ := list_split_last_s16 e₁ he₁_pos
    have hbind₁ := stepCheckGo_append K minM (m % 3 ^ K) 0 0 0 e₁' [a₁]
    rw [← he₁_eq] at hbind₁
    rw [show stepCheck K minM (m % 3 ^ K) e₁ =
        stepCheckGo K minM (m % 3 ^ K) 0 0 0 e₁ from rfl] at hsc₁
    rw [hbind₁] at hsc₁
    cases hsc₁' : stepCheckGo K minM (m % 3 ^ K) 0 0 0 e₁' with
    | none => simp [hsc₁'] at hsc₁
    | some v₁' =>
      rcases v₁' with ⟨s₁', d₁', c₁', r₁'⟩
      simp only [hsc₁', Option.bind_some] at hsc₁
      have hspec₁' := stepCheckGo_spec hminM e₁' m m (m % 3 ^ K) 0 0 0 s₁' d₁' c₁' r₁'
        (by omega) hm0 (Nat.le_refl m) rfl hr_mod3 hm_odd (by simp) hsc₁'
      let y₁ := applyMacroEdge m e₁'
      let x₁ := applyMacroEdge m e₁
      have hx₁_def : x₁ = (2 ^ a₁ * y₁ - 1) / 3 := by
        dsimp [x₁, y₁]; rw [he₁_eq, applyMacroEdge_append]; rfl
      have hsc_last₁ : stepCheckGo K minM r₁' s₁' d₁' c₁' [a₁] = some (s₁, d₁, c₁, r₁) := hsc₁
      have ha₁_pos : 1 ≤ a₁ := by
        unfold stepCheckGo at hsc_last₁
        by_cases ha0 : a₁ == 0
        · simp [ha0] at hsc_last₁
        · have : a₁ ≠ 0 := by intro h; rw [h] at ha0; simp at ha0
          omega
      have hx₁_step : 3 * x₁ + 1 = 2 ^ a₁ * y₁ := by
        unfold stepCheckGo at hsc_last₁
        by_cases ha0 : a₁ == 0
        · simp [ha0] at hsc_last₁
        · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at hsc_last₁
          split at hsc_last₁
          · rename_i hcond
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
            have hr2a : (r₁' * 2 ^ a₁) % 3 = 1 := hcond.2
            have hK1' : 1 ≤ K - d₁' := by omega
            have hy₁_mod3 : y₁ % 3 = r₁' % 3 := by
              have h1 := mod_pow3_of_le hK1' (x := y₁)
              rw [hspec₁'.2.2.2.1] at h1
              exact h1.symm
            have h2a_y1 : (2 ^ a₁ * y₁) % 3 = 1 := by
              have h1 : (2 ^ a₁ * y₁) % 3 = ((2 ^ a₁ % 3) * (y₁ % 3)) % 3 := Nat.mul_mod _ _ 3
              have h2 : (r₁' * 2 ^ a₁) % 3 = ((r₁' % 3) * (2 ^ a₁ % 3)) % 3 := Nat.mul_mod _ _ 3
              rw [hy₁_mod3, Nat.mul_comm (2 ^ a₁ % 3) (r₁' % 3), ← h2, hr2a] at h1
              exact h1
            change 3 * x₁ + 1 = 2 ^ a₁ * y₁
            rw [hx₁_def]
            omega
          · simp at hsc_last₁
      have hy₁_ge : m ≤ y₁ := by
        cases he₁'_nil : e₁' with
        | nil => simp [y₁, applyMacroEdge, he₁'_nil]
        | cons _ _ =>
          have hlen1' : 1 ≤ e₁'.length := by rw [he₁'_nil]; simp
          exact Nat.le_of_lt (hspec₁'.2.2.2.2.2.2.2.2 hlen1').1
      obtain ⟨_, hx₁_iter, hx₁_mid⟩ :=
        iterT_backward_step ha₁_pos hspec₁'.2.2.2.2.2.2.1 hx₁_step (by omega) hy₁_ge
      have hs₁_sum : s₁ = s₁' + a₁ := by
        have h1 : s₁ = e₁.sum := by simpa using hspec₁.1
        have h2 : s₁' = e₁'.sum := by simpa using hspec₁'.1
        rw [he₁_eq, list_sum_append_s16] at h1
        simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at h1
        omega
      by_cases ht0 : t = 0
      · subst ht0
        simp only [iterT] at hiter
        refine ⟨fun _ => ?_, fun h => by omega⟩
        obtain ⟨e₂', a₂, he₂_eq, he₂'_len_eq⟩ := list_split_last_s16 e₂ he₂_pos
        have hbind₂ := stepCheckGo_append K minM (m % 3 ^ K) 0 0 0 e₂' [a₂]
        rw [← he₂_eq] at hbind₂
        rw [show stepCheck K minM (m % 3 ^ K) e₂ =
            stepCheckGo K minM (m % 3 ^ K) 0 0 0 e₂ from rfl] at hsc₂
        rw [hbind₂] at hsc₂
        cases hsc₂' : stepCheckGo K minM (m % 3 ^ K) 0 0 0 e₂' with
        | none => simp [hsc₂'] at hsc₂
        | some v₂' =>
          rcases v₂' with ⟨s₂', d₂', c₂', r₂'⟩
          simp only [hsc₂', Option.bind_some] at hsc₂
          have hspec₂' := stepCheckGo_spec hminM e₂' m m (m % 3 ^ K) 0 0 0 s₂' d₂' c₂' r₂'
            (by omega) hm0 (Nat.le_refl m) rfl hr_mod3 hm_odd (by simp) hsc₂'
          let y₂ := applyMacroEdge m e₂'
          let x₂ := applyMacroEdge m e₂
          have hx₂_def : x₂ = (2 ^ a₂ * y₂ - 1) / 3 := by
            dsimp [x₂, y₂]; rw [he₂_eq, applyMacroEdge_append]; rfl
          have hsc_last₂ : stepCheckGo K minM r₂' s₂' d₂' c₂' [a₂] = some (s₂, d₂, c₂, r₂) := hsc₂
          have ha₂_pos : 1 ≤ a₂ := by
            unfold stepCheckGo at hsc_last₂
            by_cases ha0 : a₂ == 0
            · simp [ha0] at hsc_last₂
            · have : a₂ ≠ 0 := by intro h; rw [h] at ha0; simp at ha0
              omega
          have hx₂_step : 3 * x₂ + 1 = 2 ^ a₂ * y₂ := by
            unfold stepCheckGo at hsc_last₂
            by_cases ha0 : a₂ == 0
            · simp [ha0] at hsc_last₂
            · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at hsc_last₂
              split at hsc_last₂
              · rename_i hcond
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
                have hr2a : (r₂' * 2 ^ a₂) % 3 = 1 := hcond.2
                have hK2' : 1 ≤ K - d₂' := by omega
                have hy₂_mod3 : y₂ % 3 = r₂' % 3 := by
                  have h1 := mod_pow3_of_le hK2' (x := y₂)
                  rw [hspec₂'.2.2.2.1] at h1
                  exact h1.symm
                have h2a_y2 : (2 ^ a₂ * y₂) % 3 = 1 := by
                  have h1 : (2 ^ a₂ * y₂) % 3 = ((2 ^ a₂ % 3) * (y₂ % 3)) % 3 := Nat.mul_mod _ _ 3
                  have h2 : (r₂' * 2 ^ a₂) % 3 = ((r₂' % 3) * (2 ^ a₂ % 3)) % 3 := Nat.mul_mod _ _ 3
                  rw [hy₂_mod3, Nat.mul_comm (2 ^ a₂ % 3) (r₂' % 3), ← h2, hr2a] at h1
                  exact h1
                change 3 * x₂ + 1 = 2 ^ a₂ * y₂
                rw [hx₂_def]
                omega
              · simp at hsc_last₂
          have hy₂_ge : m ≤ y₂ := by
            cases he₂'_nil : e₂' with
            | nil => simp [y₂, applyMacroEdge, he₂'_nil]
            | cons _ _ =>
              have hlen2' : 1 ≤ e₂'.length := by rw [he₂'_nil]; simp
              exact Nat.le_of_lt (hspec₂'.2.2.2.2.2.2.2.2 hlen2').1
          obtain ⟨_, hx₂_iter, hx₂_mid⟩ :=
            iterT_backward_step ha₂_pos hspec₂'.2.2.2.2.2.2.1 hx₂_step (by omega) hy₂_ge
          have hx_eq : x₁ = x₂ := hiter
          have hy_eq : y₁ = y₂ := first_odd_iter_unique_s16 ha₁_pos hx₁_iter hspec₁'.2.2.2.2.2.2.1
            (fun j hj1 hja => (hx₁_mid j hj1 hja).1)
            ha₂_pos (by rw [← hx_eq] at hx₂_iter; exact hx₂_iter) hspec₂'.2.2.2.2.2.2.1
            (fun j hj1 hja => by rw [← hx_eq] at hx₂_mid; exact (hx₂_mid j hj1 hja).1)
          have ha_eq : a₁ = a₂ := by
            by_cases hlt : a₁ < a₂
            · have hev := (hx₂_mid a₁ ha₁_pos hlt).1
              rw [← hx_eq, hx₁_iter] at hev
              have := hspec₁'.2.2.2.2.2.2.1; omega
            · by_cases hgt : a₂ < a₁
              · have hev := (hx₁_mid a₂ ha₂_pos hgt).1
                rw [hx_eq, hx₂_iter] at hev
                have := hspec₂'.2.2.2.2.2.2.1; omega
              · omega
          cases he₁'_nil : e₁' with
          | nil =>
            cases he₂'_nil : e₂' with
            | nil => rw [he₁_eq, he₂_eq, he₁'_nil, he₂'_nil, ha_eq]
            | cons _ _ =>
              have hlen2' : 1 ≤ e₂'.length := by rw [he₂'_nil]; simp
              have hlt2 := (hspec₂'.2.2.2.2.2.2.2.2 hlen2').1
              have hy1_m : y₁ = m := by simp [y₁, applyMacroEdge, he₁'_nil]
              change m < y₂ at hlt2
              rw [← hy_eq, hy1_m] at hlt2
              omega
          | cons _ _ =>
            cases he₂'_nil : e₂' with
            | nil =>
              have hlen1' : 1 ≤ e₁'.length := by rw [he₁'_nil]; simp
              have hlt1 := (hspec₁'.2.2.2.2.2.2.2.2 hlen1').1
              have hy2_m : y₂ = m := by simp [y₂, applyMacroEdge, he₂'_nil]
              change m < y₁ at hlt1
              rw [hy_eq, hy2_m] at hlt1
              omega
            | cons _ _ =>
              have he₁'_len : e₁'.length ≤ n := by omega
              have he₁'_pos : 1 ≤ e₁'.length := by rw [he₁'_nil]; simp
              have he₂'_pos : 1 ≤ e₂'.length := by rw [he₂'_nil]; simp
              have hs₁'_pos : 0 < s₁' := by
                have := hspec₁'.1
                cases he₁'_c : e₁' with
                | nil => simp [he₁'_c] at he₁'_nil
                | cons s0 _ =>
                  have hs0_pos : 1 ≤ s0 := by
                    rw [he₁'_c] at hsc₁'
                    unfold stepCheckGo at hsc₁'
                    by_cases h0 : s0 == 0
                    · simp [h0] at hsc₁'
                    · have : s0 ≠ 0 := by intro h; rw [h] at h0; simp at h0
                      omega
                  rw [he₁'_c] at this
                  simp only [Nat.zero_add, List.sum_cons] at this
                  omega
              have he'_eq := (ih e₁' e₂' 0 he₁'_len he₁'_pos (by omega) he₂'_pos (by omega)
                ⟨r₁', s₁', d₁', c₁', hsc₁', hs₁'_pos⟩ ⟨r₂', s₂', d₂', c₂', hsc₂'⟩
                (by simpa [iterT] using hy_eq)).1 rfl
              rw [he₁_eq, he₂_eq, he'_eq, ha_eq]
      · refine ⟨fun h => by omega, fun ht_pos => ?_⟩
        have ha₁_le_t : a₁ ≤ t := by
          apply Classical.byContradiction
          intro hlt
          have hev := (hx₁_mid t ht_pos (by omega)).1
          change iterT t x₁ % 2 = 0 at hev
          rw [hiter] at hev
          have hx2_odd := hspec₂.2.2.2.2.2.2.1
          omega
        have ht_sub_lt : t - a₁ < s₁' := by omega
        cases he₁'_nil : e₁' with
        | nil =>
          have hs1'_0 : s₁' = 0 := by have := hspec₁'.1; simp [he₁'_nil] at this; omega
          omega
        | cons _ _ =>
          have he₁'_pos : 1 ≤ e₁'.length := by rw [he₁'_nil]; simp
          have he₁'_len : e₁'.length ≤ n := by omega
          have hiter_sub : iterT (t - a₁) y₁ = applyMacroEdge m e₂ := by
            have hsplit : t = a₁ + (t - a₁) := by omega
            change iterT t x₁ = applyMacroEdge m e₂ at hiter
            rw [hsplit, iterT_add_s16, hx₁_iter] at hiter
            exact hiter
          have hih_sub := ih e₁' e₂ (t - a₁) he₁'_len he₁'_pos (by omega) he₂_pos he₂_K
            ⟨r₁', s₁', d₁', c₁', hsc₁', ht_sub_lt⟩ ⟨r₂, s₂, d₂, c₂, hsc₂⟩
            hiter_sub
          by_cases hta : t - a₁ = 0
          · have he'_eq := hih_sub.1 hta
            rw [he₁_eq, he'_eq]
            exact isPrefixNat_append_right e₂ [a₁]
          · have hpref := hih_sub.2 (by omega)
            rw [he₁_eq]
            exact isPrefixNat_append_of_prefix hpref

private theorem list_all_getD_s16 {α : Type} (xs : List α) (p : α → Bool) (d : α)
    (h : xs.all p = true) : ∀ i : Nat, i < xs.length → p (xs.getD i d) = true := by
  intro i hi
  rw [List.all_eq_true] at h
  have hmem : xs.getD i d ∈ xs := by
    induction xs generalizing i with
    | nil => simp at hi
    | cons x ys ih =>
      cases i with
      | zero => simp [List.getD]
      | succ i' =>
        simp only [List.getD_cons_succ]
        exact List.mem_cons_of_mem x (ih (fun _ hmem => h _ (List.mem_cons_of_mem x hmem)) i'
          (by simp at hi; omega))
  exact h _ hmem

private theorem minLiftWGo_spec (remMod rNext : Nat) (weights : List Nat)
    (hw_pos : ∀ j : Nat, j < weights.length → 1 ≤ weights.getD j 0) :
    ∀ l : Nat, (∀ j : Nat, j < l → unitIdx (rNext + j * remMod) < weights.length) →
      ∀ acc : Nat,
        (1 ≤ acc → 1 ≤ minLiftWGo remMod rNext weights l acc ∧
          minLiftWGo remMod rNext weights l acc ≤ acc) ∧
        (1 ≤ l → ∀ l₀ : Nat, l₀ < l →
          1 ≤ minLiftWGo remMod rNext weights l acc ∧
          minLiftWGo remMod rNext weights l acc ≤ weights.getD (unitIdx (rNext + l₀ * remMod)) 0) := by
  intro l
  induction l with
  | zero =>
    intro _ acc
    exact ⟨fun h => ⟨h, Nat.le_refl acc⟩, fun h => by omega⟩
  | succ l ih =>
    intro hlt acc
    let idx := unitIdx (rNext + l * remMod)
    let w := weights.getD idx 0
    let acc' := if acc == 0 then w else Nat.min acc w
    have hdef : minLiftWGo remMod rNext weights (l + 1) acc =
        minLiftWGo remMod rNext weights l acc' := rfl
    rw [hdef]
    have hidx_lt : idx < weights.length := hlt l (by omega)
    have hw_ge1 : 1 ≤ w := hw_pos idx hidx_lt
    have hlt' : ∀ j : Nat, j < l → unitIdx (rNext + j * remMod) < weights.length :=
      fun j hj => hlt j (by omega)
    have ih' := ih hlt' acc'
    constructor
    · intro hacc
      have hacc'_pos : 1 ≤ acc' := by
        dsimp [acc']; simp only [beq_iff_eq]
        by_cases h0 : acc = 0
        · simp only [h0, ↓reduceIte]; exact hw_ge1
        · simp only [h0, ↓reduceIte]; exact Nat.le_min.mpr ⟨by omega, hw_ge1⟩
      have hacc'_le : acc' ≤ acc := by
        dsimp [acc']; simp only [beq_iff_eq]
        by_cases h0 : acc = 0
        · omega
        · simp only [h0, ↓reduceIte]; exact Nat.min_le_left _ _
      exact ⟨(ih'.1 hacc'_pos).1, Nat.le_trans (ih'.1 hacc'_pos).2 hacc'_le⟩
    · intro _ l₀ hl₀
      have hacc'_pos : 1 ≤ acc' := by
        dsimp [acc']; simp only [beq_iff_eq]
        by_cases h0 : acc = 0
        · simp only [h0, ↓reduceIte]; exact hw_ge1
        · simp only [h0, ↓reduceIte]; exact Nat.le_min.mpr ⟨by omega, hw_ge1⟩
      have hmin_ge1 := (ih'.1 hacc'_pos).1
      have hmin_le_acc' := (ih'.1 hacc'_pos).2
      by_cases hl_eq : l₀ = l
      · subst hl_eq
        have hacc'_le_w : acc' ≤ w := by
          dsimp [acc']; simp only [beq_iff_eq]
          by_cases h0 : acc = 0
          · simp only [h0, ↓reduceIte, Nat.le_refl]
          · simp only [h0, ↓reduceIte]; exact Nat.min_le_right _ _
        exact ⟨hmin_ge1, Nat.le_trans hmin_le_acc' hacc'_le_w⟩
      · exact ih'.2 (by omega) l₀ (by omega)

private theorem checkTreeEdges_spec (c : CWCert) (r wR : Nat) :
    ∀ (edges : List MacroEdge) (acc : Nat),
      checkTreeEdges c r wR edges acc = true →
      wR * c.prec ≤ acc + (edges.map (edgeWeight c r)).sum ∧
      ∀ e ∈ edges,
        1 ≤ e.steps.length ∧ e.steps.length < c.K ∧
        ∃ sTot d cTot rNext uVal,
          stepCheck c.K c.minM r e.steps = some (sTot, d, cTot, rNext) ∧
          c.uTable[e.uIdx]? = some (3 ^ d, 2 ^ sTot, uVal) ∧
          2 ^ sTot - 1 ≤ c.kappa * (2 ^ sTot - 3 ^ d) ∧
          2 ^ sTot ≤ c.bThresh * 3 ^ d ∧
          1 ≤ minLiftWGo (3 ^ (c.K - d)) rNext c.weights (3 ^ d) 0 ∧
          edgeWeight c r e = minLiftWGo (3 ^ (c.K - d)) rNext c.weights (3 ^ d) 0 * uVal := by
  intro edges
  induction edges with
  | nil =>
    intro acc h
    simp only [checkTreeEdges, decide_eq_true_eq] at h
    exact ⟨by simp [h], fun _ hm => by simp at hm⟩
  | cons e rest ih =>
    intro acc h
    unfold checkTreeEdges at h
    by_cases he : (e.steps.isEmpty || e.steps.length >= c.K) = true
    · simp [he] at h
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
      have he_len1 : 1 ≤ e.steps.length := by
        cases hsteps : e.steps with
        | nil => simp [hsteps] at he
        | cons _ _ => simp
      have he_lenK : e.steps.length < c.K := by
        simp only [Bool.or_eq_true, List.isEmpty_iff, decide_eq_true_eq, not_or] at he
        omega
      cases hsc : stepCheck c.K c.minM r e.steps with
      | none => simp [hsc] at h
      | some v =>
        rcases v with ⟨sTot, d, cTot, rNext⟩
        simp only [hsc] at h
        cases hu : c.uTable[e.uIdx]? with
        | none => simp [hu] at h
        | some uv =>
          rcases uv with ⟨uDen, uNum2, uVal⟩
          simp only [hu] at h
          by_cases hmatch : (uDen != 3 ^ d || uNum2 != 2 ^ sTot) = true
          · simp [hmatch] at h
          · simp only [hmatch, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hkb : (!(2 ^ sTot - 1 <= c.kappa * (2 ^ sTot - 3 ^ d) &&
                2 ^ sTot <= c.bThresh * 3 ^ d)) = true
            · simp [hkb] at h
            · simp only [hkb, Bool.false_eq_true, ↓reduceIte] at h
              let mw := minLiftWGo (3 ^ (c.K - d)) rNext c.weights (3 ^ d) 0
              by_cases hmw : (mw == 0) = true
              · simp [hmw] at h
              · simp only [hmw, Bool.false_eq_true, ↓reduceIte] at h
                obtain ⟨hsum, hrest⟩ := ih (acc + mw * uVal) h
                have hew : edgeWeight c r e = mw * uVal := by
                  unfold edgeWeight; simp [hsc, hu, mw]
                have hm_eq : uDen = 3 ^ d ∧ uNum2 = 2 ^ sTot := by
                  by_cases h1 : uDen = 3 ^ d <;> by_cases h2 : uNum2 = 2 ^ sTot <;> simp_all
                have hkb_eq : 2 ^ sTot - 1 ≤ c.kappa * (2 ^ sTot - 3 ^ d) ∧
                    2 ^ sTot ≤ c.bThresh * 3 ^ d := by
                  by_cases hb1 : 2 ^ sTot - 1 ≤ c.kappa * (2 ^ sTot - 3 ^ d) <;>
                    by_cases hb2 : 2 ^ sTot ≤ c.bThresh * 3 ^ d <;> simp_all
                have hmw_pos : 1 ≤ mw := by
                  have : mw ≠ 0 := by intro h0; rw [h0] at hmw; simp at hmw
                  omega
                refine ⟨?_, fun e' he' => ?_⟩
                · simp only [List.map_cons, List.sum_cons]
                  rw [hew]; omega
                · rcases List.mem_cons.mp he' with rfl | he'_rest
                  · refine ⟨he_len1, he_lenK, sTot, d, cTot, rNext, uVal, hsc, ?_,
                      hkb_eq.1, hkb_eq.2, hmw_pos, hew⟩
                    rw [← hm_eq.1, ← hm_eq.2]; exact hu
                  · exact hrest e' he'_rest

private theorem list_nodup_flatMap_s16 {α : Type} (xs : List α) (f : α → List Nat)
    (hnd_xs : xs.Nodup)
    (hnd_f : ∀ x ∈ xs, (f x).Nodup)
    (hdisj : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ∀ z ∈ f x, z ∉ f y) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.Nodup, List.pairwise_cons] at hnd_xs
    simp only [List.flatMap_cons]
    refine list_nodup_append_s16 (hnd_f x (List.mem_cons_self _ _))
      (ih hnd_xs.2 (fun y hy => hnd_f y (List.mem_cons_of_mem _ hy))
        (fun a ha b hb hab => hdisj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) hab)) ?_
    intro z hz hmem
    rw [List.mem_flatMap] at hmem
    rcases hmem with ⟨y, hy_mem, hzy⟩
    have hxy : x ≠ y := hnd_xs.1 y hy_mem
    exact hdisj x (List.mem_cons_self _ _) y (List.mem_cons_of_mem _ hy_mem) hxy z hz hzy

private theorem list_nodup_of_map_nodup_s16 {α β : Type} (f : α → β) (xs : List α)
    (h : (xs.map f).Nodup) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.Nodup, List.pairwise_cons] at h
    rw [List.Nodup, List.pairwise_cons]
    exact ⟨fun y hy heq => by subst heq; exact h.1 (f x) (List.mem_map_of_mem f hy) rfl, ih h.2⟩

/-- **`B1-Thm-B1` (General Soundness Theorem)**:
    Every valid pure-`Nat` Collatz–Wielandt certificate `c` yields a duplicate-free list
    `upMacroTreeBudget c m B` inside `A_Y ∩ [1, B * m]` satisfying the Minkowski bound
    `w_{m mod 3^K}^q * (B + κ)^p ≤ K_0 * |upMacroTreeBudget c m B|^q`. -/
theorem cw_certificate_sound (c : CWCert) (hvalid : isValidCW c = true) :
    let wMax := c.weights.foldl Nat.max 1
    let K0 := wMax ^ c.q * (c.bThresh + c.kappa) ^ c.p
    ∀ Y B m : Nat, 1 ≤ B → c.minM ≤ m → m % 2 = 1 → m % 3 ≠ 0 → NeverBelowY Y m →
      (upMacroTreeBudget c m B).Nodup ∧
      (∀ z ∈ upMacroTreeBudget c m B,
        NeverBelowY Y z ∧ c.minM ≤ z ∧ z % 2 = 1 ∧ z % 3 ≠ 0 ∧ z ≤ B * m ∧ ReachUpFrom m z) ∧
      c.weights.getD (unitIdx (m % 3 ^ c.K)) 0 ^ c.q * (B + c.kappa) ^ c.p ≤
        K0 * (upMacroTreeBudget c m B).length ^ c.q := by
  unfold isValidCW at hvalid
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvalid
  rcases hvalid with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hK1, hp1⟩, hq1⟩, hminM3⟩, hkap1⟩, hbth2⟩, hprec1⟩, hw_len⟩, ht_len⟩, hw_all⟩, hu_all⟩,
      htrees_all⟩
  have hw_pos : ∀ j : Nat, j < c.weights.length → 1 ≤ c.weights.getD j 0 := by
    intro j hj
    have := list_all_getD_s16 c.weights (fun w => decide (1 ≤ w)) 0 hw_all j hj
    exact decide_eq_true_eq.mp this
  have hw_le_max : ∀ j : Nat, c.weights.getD j 0 ≤ c.weights.foldl Nat.max 1 := by
    have hfold : ∀ (xs : List Nat) (init x : Nat), x ∈ xs → x ≤ xs.foldl Nat.max init := by
      intro xs
      induction xs with
      | nil => intro _ _ h; simp at h
      | cons y ys ih =>
        intro init x hx
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hx with rfl | hys
        · have hle : x ≤ Nat.max init x := Nat.le_max_right _ _
          have hinit_le : ∀ (zs : List Nat) (a : Nat), a ≤ zs.foldl Nat.max a := by
            intro zs
            induction zs with
            | nil => intro a; exact Nat.le_refl _
            | cons z zs ihz =>
              intro a; simp only [List.foldl_cons]
              exact Nat.le_trans (Nat.le_max_left a z) (ihz _)
          exact Nat.le_trans hle (hinit_le ys _)
        · exact ih (Nat.max init y) x hys
    have hget_mem : ∀ (xs : List Nat) (j : Nat), j < xs.length → xs.getD j 0 ∈ xs := by
      intro xs
      induction xs with
      | nil => intro _ hj; simp at hj
      | cons x xs ih =>
        intro j hj
        cases j with
        | zero => simp [List.getD]
        | succ j' =>
          simp only [List.getD_cons_succ]
          exact List.mem_cons_of_mem _ (ih j' (by simp at hj; omega))
    have hget_zero : ∀ (xs : List Nat) (j : Nat), ¬ j < xs.length → xs.getD j 0 = 0 := by
      intro xs
      induction xs with
      | nil => intro _ _; simp [List.getD]
      | cons x xs ih =>
        intro j hj
        cases j with
        | zero => simp at hj
        | succ j' =>
          simp only [List.getD_cons_succ]
          exact ih j' (by simp at hj; omega)
    intro j
    by_cases hj : j < c.weights.length
    · exact hfold c.weights 1 _ (hget_mem c.weights j hj)
    · rw [hget_zero c.weights j hj]; exact Nat.zero_le _
  have list_getElem?_mem_s16 :
      ∀ (xs : List (Nat × Nat × Nat)) (i : Nat) (a : Nat × Nat × Nat), xs[i]? = some a → a ∈ xs := by
    intro xs
    induction xs with
    | nil => intro _ _ h; simp at h
    | cons x xs ih =>
      intro i a h
      cases i with
      | zero => simp at h; subst h; exact List.mem_cons_self _ _
      | succ i' => simp at h; exact List.mem_cons_of_mem x (ih i' a h)
  have hu_spec : ∀ (idx den num uVal : Nat),
      c.uTable[idx]? = some (den, num, uVal) →
      1 ≤ den ∧ den < num ∧ 1 ≤ uVal ∧ uVal ^ c.q * num ^ c.p ≤ c.prec ^ c.q * den ^ c.p := by
    intro idx den num uVal hget
    rw [List.all_eq_true] at hu_all
    have hmem : (den, num, uVal) ∈ c.uTable := list_getElem?_mem_s16 c.uTable idx _ hget
    have h := hu_all (den, num, uVal) hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  have htree_spec : ∀ i : Nat, i < c.trees.length →
      checkTree c i (c.trees.getD i []) = true := by
    intro i hi
    rw [List.all_eq_true] at htrees_all
    exact htrees_all i (List.mem_range.mpr hi)
  dsimp only
  let wMax := c.weights.foldl Nat.max 1
  let K0 := wMax ^ c.q * (c.bThresh + c.kappa) ^ c.p
  intro Y B
  induction B using Nat.strongRecOn with
  | ind B ih =>
    intro m hB hm_min hm_odd hm3 hnb
    by_cases hBb : B < c.bThresh
    · have hB0 : B ≠ 0 := by omega
      have hdef : upMacroTreeBudget c m B = [m] := by
        rw [upMacroTreeBudget]; simp [hB0, hBb]
      rw [hdef]
      have h1m : m ≤ B * m := Nat.le_mul_of_pos_left m hB
      have hm_le_wmax := hw_le_max (unitIdx (m % 3 ^ c.K))
      have hpow_w : c.weights.getD (unitIdx (m % 3 ^ c.K)) 0 ^ c.q ≤ wMax ^ c.q :=
        Nat.pow_le_pow_left hm_le_wmax c.q
      have hpow_b : (B + c.kappa) ^ c.p ≤ (c.bThresh + c.kappa) ^ c.p :=
        Nat.pow_le_pow_left (by omega) c.p
      refine ⟨by simp [List.Nodup], fun z hz => ?_, ?_⟩
      · simp only [List.mem_singleton] at hz; subst hz
        exact ⟨hnb, hm_min, hm_odd, hm3, h1m, reachUpFrom_refl z⟩
      · simp only [List.length_singleton, Nat.one_pow, Nat.mul_one]
        exact Nat.mul_le_mul hpow_w hpow_b
    · have hB0 : B ≠ 0 := by omega
      have hB_ge : c.bThresh ≤ B := by omega
      let r := m % 3 ^ c.K
      have hr_lt : r < 3 ^ c.K := Nat.mod_lt m (Nat.pow_pos (by decide))
      have hr3 : r % 3 ≠ 0 := by
        have h1 : (m % 3 ^ c.K) % 3 = m % 3 := mod_pow3_of_le hK1
        dsimp [r]; omega
      let i := unitIdx r
      have hi_lt : i < 2 * 3 ^ (c.K - 1) := unitIdx_lt_bound hK1 hr_lt hr3
      have hi_trees : i < c.trees.length := by omega
      let edges := c.trees.getD i []
      have hct := htree_spec i hi_trees
      unfold checkTree at hct
      by_cases hedge_empty : (edges.isEmpty || !noPrefixPairs (edges.map (·.steps))) = true
      · simp only [edges, hedge_empty, ↓reduceIte] at hct; contradiction
      · simp only [edges, hedge_empty, Bool.false_eq_true, ↓reduceIte] at hct
        have hnp : noPrefixPairs (edges.map (·.steps)) = true := by
          simp only [Bool.or_eq_true, Bool.not_eq_true'] at hedge_empty
          cases h1 : noPrefixPairs (edges.map (·.steps))
          · simp [h1] at hedge_empty
          · rfl
        have hr_inv : invUnitIdx i = r := invUnitIdx_unitIdx hr3
        rw [hr_inv] at hct
        obtain ⟨hsum_w, hedges_prop⟩ := checkTreeEdges_spec c r (c.weights.getD i 0) edges 0 hct
        simp only [Nat.zero_add] at hsum_w
        obtain ⟨hnd_steps, hpref_disj⟩ := noPrefixPairs_spec hnp
        have hnd_edges : edges.Nodup := list_nodup_of_map_nodup_s16 (·.steps) edges hnd_steps
        have hdef : upMacroTreeBudget c m B =
            edges.flatMap (fun e =>
              let childB := (B * 3 ^ e.steps.length) / 2 ^ e.steps.sum
              if childB < B then upMacroTreeBudget c (applyMacroEdge m e.steps) childB else []) := by
          rw [upMacroTreeBudget]; simp [hB0, hBb, r, i, edges]
        let childFn := fun (e : MacroEdge) =>
          let childB := (B * 3 ^ e.steps.length) / 2 ^ e.steps.sum
          if childB < B then upMacroTreeBudget c (applyMacroEdge m e.steps) childB else []
        have hedge_run : ∀ e ∈ edges,
            ∃ sTot d cTot rNext uVal childB,
              stepCheck c.K c.minM r e.steps = some (sTot, d, cTot, rNext) ∧
              sTot = e.steps.sum ∧ d = e.steps.length ∧
              childB = (B * 3 ^ d) / 2 ^ sTot ∧
              1 ≤ childB ∧ childB < B ∧
              c.uTable[e.uIdx]? = some (3 ^ d, 2 ^ sTot, uVal) ∧
              2 ^ sTot - 1 ≤ c.kappa * (2 ^ sTot - 3 ^ d) ∧
              2 ^ sTot ≤ c.bThresh * 3 ^ d ∧
              1 ≤ uVal ∧ uVal ^ c.q * (2 ^ sTot) ^ c.p ≤ c.prec ^ c.q * (3 ^ d) ^ c.p ∧
              1 ≤ minLiftWGo (3 ^ (c.K - d)) rNext c.weights (3 ^ d) 0 ∧
              edgeWeight c r e = minLiftWGo (3 ^ (c.K - d)) rNext c.weights (3 ^ d) 0 * uVal ∧
              childFn e = upMacroTreeBudget c (applyMacroEdge m e.steps) childB ∧
              (let z := applyMacroEdge m e.steps
               m < z ∧ c.minM ≤ z ∧ z % 2 = 1 ∧ z % 3 ≠ 0 ∧ z % 3 ^ (c.K - d) = rNext ∧
               rNext % 3 ≠ 0 ∧ 3 ^ d * z ≤ 2 ^ sTot * m ∧
               iterT sTot z = m ∧ (∀ j, j < sTot → m < iterT j z) ∧
               NeverBelowY Y z ∧
               (childFn e).Nodup ∧
               (∀ w ∈ childFn e,
                 NeverBelowY Y w ∧ c.minM ≤ w ∧ w % 2 = 1 ∧ w % 3 ≠ 0 ∧
                 w ≤ childB * z ∧ ReachUpFrom z w) ∧
               c.weights.getD (unitIdx (z % 3 ^ c.K)) 0 ^ c.q * (childB + c.kappa) ^ c.p ≤
                 K0 * (childFn e).length ^ c.q) := by
          intro e he_mem
          obtain ⟨he_len1, he_lenK, sTot, d, cTot, rNext, uVal, hsc, hu_get,
            hkap_e, hbth_e, hmw_pos, hew⟩ := hedges_prop e he_mem
          obtain ⟨hden_pos, hden_lt_num, hu_pos, hu_pow⟩ := hu_spec e.uIdx (3 ^ d) (2 ^ sTot) uVal hu_get
          have hspec := stepCheckGo_spec hminM3 e.steps m m r 0 0 0 sTot d cTot rNext
            (by simpa using he_lenK) hm_min (Nat.le_refl m) (by simp [r]) hr3 hm_odd (by simp) hsc
          obtain ⟨hsTot, hdTot, h3d_eq, hz_mod, hrN_3, hz_3, hz_odd, hz_iter, hz_mid⟩ := hspec
          simp only [Nat.zero_add, Nat.sub_zero] at hsTot hdTot hz_iter hz_mid
          obtain ⟨hm_lt_z, hz_gt⟩ := hz_mid he_len1
          let childB := (B * 3 ^ d) / 2 ^ sTot
          have hchildB_pos : 1 ≤ childB := by
            dsimp [childB]
            have hnum_le : 2 ^ sTot ≤ B * 3 ^ d := Nat.le_trans hbth_e (Nat.mul_le_mul_right _ hB_ge)
            by_cases h0 : (B * 3 ^ d) / 2 ^ sTot = 0
            · have hdiv : 2 ^ sTot * ((B * 3 ^ d) / 2 ^ sTot) + (B * 3 ^ d) % 2 ^ sTot = B * 3 ^ d :=
                Nat.div_add_mod _ _
              have hmod : (B * 3 ^ d) % 2 ^ sTot < 2 ^ sTot := Nat.mod_lt _ (Nat.pow_pos (by decide))
              rw [h0, Nat.mul_zero, Nat.zero_add] at hdiv
              omega
            · exact Nat.pos_of_ne_zero h0
          have hchildB_lt : childB < B := by
            dsimp [childB]
            have hmul_lt : B * 3 ^ d < B * 2 ^ sTot := Nat.mul_lt_mul_of_pos_left hden_lt_num hB
            have hdiv : 2 ^ sTot * ((B * 3 ^ d) / 2 ^ sTot) + (B * 3 ^ d) % 2 ^ sTot = B * 3 ^ d :=
              Nat.div_add_mod _ _
            have : 2 ^ sTot * ((B * 3 ^ d) / 2 ^ sTot) < B * 2 ^ sTot := by omega
            rw [Nat.mul_comm B (2 ^ sTot)] at this
            exact Nat.lt_of_mul_lt_mul_left this
          have hcf : childFn e = upMacroTreeBudget c (applyMacroEdge m e.steps) childB := by
            dsimp [childFn]; rw [← hsTot, ← hdTot]; simp [hchildB_lt, childB]
          have hz_nb : NeverBelowY Y (applyMacroEdge m e.steps) := by
            intro t
            by_cases hts : t < sTot
            · have h1 := hz_gt t hts
              have hm_ge := hnb 0
              simp [iterT] at hm_ge
              omega
            · have hsplit : t = sTot + (t - sTot) := by omega
              rw [hsplit, iterT_add_s16, hz_iter]
              exact hnb (t - sTot)
          have hih_e := ih childB hchildB_lt (applyMacroEdge m e.steps) hchildB_pos
            (by omega) hz_odd hz_3 hz_nb
          refine ⟨sTot, d, cTot, rNext, uVal, childB, hsc, hsTot, hdTot, rfl,
            hchildB_pos, hchildB_lt, hu_get, hkap_e, hbth_e, hu_pos, hu_pow, hmw_pos, hew, hcf,
            hm_lt_z, by omega, hz_odd, hz_3, hz_mod, hrN_3, by omega, hz_iter, hz_gt, hz_nb,
            ?_, ?_, ?_⟩
          · rw [hcf]; exact hih_e.1
          · rw [hcf]; exact hih_e.2.1
          · rw [hcf]; exact hih_e.2.2
        rw [hdef]
        change (edges.flatMap childFn).Nodup ∧ _ ∧ _
        have hdisj_edges : ∀ e₁ ∈ edges, ∀ e₂ ∈ edges, e₁ ≠ e₂ →
            ∀ w ∈ childFn e₁, w ∉ childFn e₂ := by
          intro e₁ he₁ e₂ he₂ hne w hw₁ hw₂
          have hne_steps : e₁.steps ≠ e₂.steps := by
            intro heq
            have hstep_inj : ∀ (es : List MacroEdge), (es.map (·.steps)).Nodup →
                ∀ x ∈ es, ∀ y ∈ es, x.steps = y.steps → x = y := by
              intro es
              induction es with
              | nil => intro _ x hx; simp at hx
              | cons hd tl ihtl =>
                intro hnd'
                rw [List.map_cons, List.Nodup, List.pairwise_cons] at hnd'
                intro x hx y hy hxy
                rcases List.mem_cons.mp hx with rfl | hxtl <;>
                  rcases List.mem_cons.mp hy with rfl | hytl
                · rfl
                · exfalso; exact hnd'.1 y.steps (List.mem_map_of_mem _ hytl) hxy
                · exfalso; exact hnd'.1 x.steps (List.mem_map_of_mem _ hxtl) hxy.symm
                · exact ihtl hnd'.2 x hxtl y hytl hxy
            exact hne (hstep_inj edges hnd_steps e₁ he₁ e₂ he₂ heq)
          obtain ⟨s₁, d₁, c₁, r₁, _, _, hsc₁, _, _, _, _, _, _, _, _, _, _, _, _, _,
            hm_z₁, _, _, _, _, _, _, hz_iter₁, hz_gt₁, _, _, hreach₁, _⟩ := hedge_run e₁ he₁
          obtain ⟨s₂, d₂, c₂, r₂, _, _, hsc₂, _, _, _, _, _, _, _, _, _, _, _, _, _,
            hm_z₂, _, _, _, _, _, _, hz_iter₂, hz_gt₂, _, _, hreach₂, _⟩ := hedge_run e₂ he₂
          obtain ⟨_, _, _, _, _, ⟨t₁, ht₁_eq, ht₁_gt⟩⟩ := hreach₁ w hw₁
          obtain ⟨_, _, _, _, _, ⟨t₂, ht₂_eq, ht₂_gt⟩⟩ := hreach₂ w hw₂
          have he₁_len1 := (hedges_prop e₁ he₁).1
          have he₁_lenK := (hedges_prop e₁ he₁).2.1
          have he₂_len1 := (hedges_prop e₂ he₂).1
          have he₂_lenK := (hedges_prop e₂ he₂).2.1
          by_cases ht_eq : t₁ = t₂
          · subst ht_eq
            have hc_eq : applyMacroEdge m e₁.steps = applyMacroEdge m e₂.steps := by
              rw [← ht₁_eq, ht₂_eq]
            have hs1_pos : 0 < s₁ := by
              cases hs_eq : s₁ with
              | zero =>
                have := hz_iter₁
                rw [hs_eq] at this; simp [iterT] at this; omega
              | succ _ => omega
            have hparse := (macroEdge_unique_parse_aux hminM3 hm_min hm_odd hm3
              e₁.steps.length e₁.steps e₂.steps 0 (Nat.le_refl _) he₁_len1 he₁_lenK
              he₂_len1 he₂_lenK ⟨r₁, s₁, d₁, c₁, hsc₁, hs1_pos⟩
              ⟨r₂, s₂, d₂, c₂, hsc₂⟩ (by simpa [iterT] using hc_eq)).1 rfl
            exact hne_steps hparse
          · by_cases ht_lt : t₁ < t₂
            · have hiter_d : iterT (t₂ - t₁) (applyMacroEdge m e₁.steps) = applyMacroEdge m e₂.steps := by
                have hsplit : t₂ = t₁ + (t₂ - t₁) := by omega
                rw [hsplit, iterT_add_s16, ht₁_eq] at ht₂_eq
                exact ht₂_eq
              have hdt_lt : t₂ - t₁ < s₁ := by
                apply Classical.byContradiction
                intro hge
                by_cases heq_s : t₂ - t₁ = s₁
                · rw [heq_s, hz_iter₁] at hiter_d; omega
                · have hlt_t2 : t₁ + s₁ < t₂ := by omega
                  have hgt := ht₂_gt (t₁ + s₁) hlt_t2
                  rw [iterT_add_s16, ht₁_eq, hz_iter₁] at hgt
                  omega
              have hpref := (macroEdge_unique_parse_aux hminM3 hm_min hm_odd hm3
                e₁.steps.length e₁.steps e₂.steps (t₂ - t₁) (Nat.le_refl _) he₁_len1 he₁_lenK
                he₂_len1 he₂_lenK ⟨r₁, s₁, d₁, c₁, hsc₁, hdt_lt⟩ ⟨r₂, s₂, d₂, c₂, hsc₂⟩
                hiter_d).2 (by omega)
              have hfalse := hpref_disj e₂.steps (List.mem_map_of_mem _ he₂)
                e₁.steps (List.mem_map_of_mem _ he₁) (Ne.symm hne_steps)
              rw [hpref] at hfalse; contradiction
            · have ht₂_lt : t₂ < t₁ := by omega
              have hiter_d : iterT (t₁ - t₂) (applyMacroEdge m e₂.steps) = applyMacroEdge m e₁.steps := by
                have hsplit : t₁ = t₂ + (t₁ - t₂) := by omega
                rw [hsplit, iterT_add_s16, ht₂_eq] at ht₁_eq
                exact ht₁_eq
              have hdt_lt : t₁ - t₂ < s₂ := by
                apply Classical.byContradiction
                intro hge
                by_cases heq_s : t₁ - t₂ = s₂
                · rw [heq_s, hz_iter₂] at hiter_d; omega
                · have hlt_t1 : t₂ + s₂ < t₁ := by omega
                  have hgt := ht₁_gt (t₂ + s₂) hlt_t1
                  rw [iterT_add_s16, ht₂_eq, hz_iter₂] at hgt
                  omega
              have hpref := (macroEdge_unique_parse_aux hminM3 hm_min hm_odd hm3
                e₂.steps.length e₂.steps e₁.steps (t₁ - t₂) (Nat.le_refl _) he₂_len1 he₂_lenK
                he₁_len1 he₁_lenK ⟨r₂, s₂, d₂, c₂, hsc₂, hdt_lt⟩ ⟨r₁, s₁, d₁, c₁, hsc₁⟩
                hiter_d).2 (by omega)
              have hfalse := hpref_disj e₁.steps (List.mem_map_of_mem _ he₁)
                e₂.steps (List.mem_map_of_mem _ he₂) hne_steps
              rw [hpref] at hfalse; contradiction
        refine ⟨list_nodup_flatMap_s16 edges childFn hnd_edges
          (fun e he => by
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
              _, _, _, _, _, _, _, _, _, _, hnd_e, _, _⟩ := hedge_run e he
            exact hnd_e)
          hdisj_edges, ?_, ?_⟩
        · intro w hw
          rw [List.mem_flatMap] at hw
          rcases hw with ⟨e, he, hwe⟩
          obtain ⟨sTot, d, _, _, _, childB, _, _, _, hcb_eq, _, _, _, _, _, _, _, _, _, _,
            hm_z, _, _, _, _, _, h3dz_le, hz_iter, hz_gt, _, _, hmem_e, _⟩ := hedge_run e he
          obtain ⟨hw_nb, hw_min, hw_odd, hw_3, hw_le, hw_reach⟩ := hmem_e w hwe
          have hmul_le : childB * applyMacroEdge m e.steps ≤ B * m := by
            have h1 : 3 ^ d * (childB * applyMacroEdge m e.steps) =
                childB * (3 ^ d * applyMacroEdge m e.steps) := by ac_rfl
            have h2 : childB * (3 ^ d * applyMacroEdge m e.steps) ≤
                childB * (2 ^ sTot * m) := Nat.mul_le_mul_left _ h3dz_le
            have h3 : childB * (2 ^ sTot * m) = (childB * 2 ^ sTot) * m := by ac_rfl
            have h4 : childB * 2 ^ sTot ≤ B * 3 ^ d := by
              rw [hcb_eq]; exact Nat.div_mul_le_self _ _
            have h5 : (childB * 2 ^ sTot) * m ≤ (B * 3 ^ d) * m := Nat.mul_le_mul_right m h4
            have h6 : 3 ^ d * (childB * applyMacroEdge m e.steps) ≤ 3 ^ d * (B * m) := by
              have hre : (B * 3 ^ d) * m = 3 ^ d * (B * m) := by ac_rfl
              omega
            exact Nat.le_of_mul_le_mul_left h6 (Nat.pow_pos (by decide))
          exact ⟨hw_nb, hw_min, hw_odd, hw_3, Nat.le_trans hw_le hmul_le,
            reachUpFrom_step hm_z hz_iter hz_gt hw_reach⟩
        · let pairs := edges.map fun e => ((childFn e).length, edgeWeight c r e)
          have hlen_flat : (edges.flatMap childFn).length = (pairs.map Prod.fst).sum := by
            have hgen : ∀ (es : List MacroEdge),
                (es.flatMap childFn).length =
                  ((es.map fun e => ((childFn e).length, edgeWeight c r e)).map Prod.fst).sum := by
              intro es
              induction es with
              | nil => simp
              | cons e rest ihe =>
                simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
                omega
            exact hgen edges
          have hsum_ew : (pairs.map Prod.snd).sum = (edges.map (edgeWeight c r)).sum := by
            have hgen : ∀ (es : List MacroEdge),
                ((es.map fun e => ((childFn e).length, edgeWeight c r e)).map Prod.snd).sum =
                  (es.map (edgeWeight c r)).sum := by
              intro es
              induction es with
              | nil => simp
              | cons e rest ihe =>
                simp only [List.map_cons, List.sum_cons]
                omega
            exact hgen edges
          have hpair_ineq : ∀ p ∈ pairs,
              (B + c.kappa) ^ c.p * p.2 ^ c.q ≤ (K0 * c.prec ^ c.q) * p.1 ^ c.q := by
            intro p hp
            rw [List.mem_map] at hp
            rcases hp with ⟨e, he, rfl⟩
            obtain ⟨sTot, d, _, rNext, uVal, childB, hsc, _, hdTot, hcb_eq, _, _, hu_get,
              hkap_e, _, _, hu_pow, _, hew, _, _, _, _, _, hz_mod, hrN_3,
              _, _, _, _, _, _, hih_bound⟩ := hedge_run e he
            dsimp only
            rw [hew]
            let z := applyMacroEdge m e.steps
            let mw := minLiftWGo (3 ^ (c.K - d)) rNext c.weights (3 ^ d) 0
            have hK_d : 1 ≤ c.K - d := by
              have hlenK := (hedges_prop e he).2.1
              omega
            have hrem_pos : 0 < 3 ^ (c.K - d) := Nat.pow_pos (by decide)
            have hz_rem : z % 3 ^ c.K = rNext + ((z % 3 ^ c.K) / 3 ^ (c.K - d)) * 3 ^ (c.K - d) := by
              have hdiv := Nat.div_add_mod (z % 3 ^ c.K) (3 ^ (c.K - d))
              have hmod2 : (z % 3 ^ c.K) % 3 ^ (c.K - d) = rNext := by
                rw [mod_pow3_of_le (by omega : c.K - d ≤ c.K), hz_mod]
              rw [hmod2, Nat.mul_comm, Nat.add_comm] at hdiv
              exact hdiv.symm
            have hl0_lt : (z % 3 ^ c.K) / 3 ^ (c.K - d) < 3 ^ d := by
              have hz_lt : z % 3 ^ c.K < 3 ^ c.K := Nat.mod_lt z (Nat.pow_pos (by decide))
              have h3K_split : 3 ^ c.K = 3 ^ d * 3 ^ (c.K - d) := by
                rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
              rw [h3K_split] at hz_lt
              have hmul : 3 ^ (c.K - d) * ((z % 3 ^ c.K) / 3 ^ (c.K - d)) ≤ z % 3 ^ c.K := by
                have := Nat.div_add_mod (z % 3 ^ c.K) (3 ^ (c.K - d)); omega
              have hmul2 : ((z % 3 ^ c.K) / 3 ^ (c.K - d)) * 3 ^ (c.K - d) < 3 ^ d * 3 ^ (c.K - d) := by
                omega
              exact Nat.lt_of_mul_lt_mul_right hmul2
            have hvisit_lt : ∀ j : Nat, j < 3 ^ d →
                unitIdx (rNext + j * 3 ^ (c.K - d)) < c.weights.length := by
              intro j hj
              have hrNext_lt : rNext < 3 ^ (c.K - d) := by
                rw [← hz_mod]; exact Nat.mod_lt z hrem_pos
              have hsum_lt : rNext + j * 3 ^ (c.K - d) < 3 ^ c.K := by
                have h3K_split : 3 ^ c.K = 3 ^ d * 3 ^ (c.K - d) := by
                  rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
                have h1 : (j + 1) * 3 ^ (c.K - d) ≤ 3 ^ d * 3 ^ (c.K - d) :=
                  Nat.mul_le_mul_right _ hj
                rw [Nat.add_mul, Nat.one_mul] at h1
                omega
              have hsum_mod3 : (rNext + j * 3 ^ (c.K - d)) % 3 ≠ 0 := by
                have hsplit : 3 ^ (c.K - d) = 3 ^ (c.K - d - 1) * 3 := by
                  simpa [Nat.pow_succ] using congrArg (3 ^ ·) (Nat.sub_add_cancel hK_d).symm
                rw [hsplit]
                have : j * (3 ^ (c.K - d - 1) * 3) = 3 * (j * 3 ^ (c.K - d - 1)) := by ac_rfl
                rw [this, Nat.add_mul_mod_self_left]
                exact hrN_3
              have hu := unitIdx_lt_bound hK1 hsum_lt hsum_mod3
              omega
            have hmw_le_w : mw ≤ c.weights.getD (unitIdx (z % 3 ^ c.K)) 0 := by
              have hm := (minLiftWGo_spec (3 ^ (c.K - d)) rNext c.weights hw_pos (3 ^ d)
                hvisit_lt 0).2 (Nat.pow_pos (by decide)) ((z % 3 ^ c.K) / 3 ^ (c.K - d)) hl0_lt
              rw [← hz_rem] at hm
              exact hm.2
            have hbudget_shift : 3 ^ d * (B + c.kappa) ≤ 2 ^ sTot * (childB + c.kappa) := by
              have hdiv : 2 ^ sTot * childB + (B * 3 ^ d) % 2 ^ sTot = B * 3 ^ d := by
                rw [hcb_eq]; exact Nat.div_add_mod _ _
              have hmod_le : (B * 3 ^ d) % 2 ^ sTot ≤ 2 ^ sTot - 1 := by
                have := Nat.mod_lt (B * 3 ^ d) (Nat.pow_pos (by decide) : 0 < 2 ^ sTot)
                omega
              have h1 : 3 ^ d * B + 3 ^ d * c.kappa ≤
                  2 ^ sTot * childB + (2 ^ sTot - 1) + 3 ^ d * c.kappa := by
                rw [Nat.mul_comm (3 ^ d) B]; omega
              have h2 : (2 ^ sTot - 1) + 3 ^ d * c.kappa ≤ 2 ^ sTot * c.kappa := by
                have h3 : c.kappa * (2 ^ sTot - 3 ^ d) = c.kappa * 2 ^ sTot - c.kappa * 3 ^ d :=
                  Nat.mul_sub_left_distrib _ _ _
                have hle_kd : c.kappa * 3 ^ d ≤ c.kappa * 2 ^ sTot :=
                  Nat.mul_le_mul_left _ (Nat.le_of_lt
                    (hu_spec e.uIdx (3 ^ d) (2 ^ sTot) uVal hu_get |>.2.1))
                rw [Nat.mul_comm (2 ^ sTot) c.kappa, Nat.mul_comm (3 ^ d) c.kappa]
                omega
              rw [Nat.mul_add, Nat.mul_add]
              omega
            have hden_p_pos : 0 < (3 ^ d) ^ c.p := Nat.pow_pos (Nat.pow_pos (by decide))
            have hmain_den : (3 ^ d) ^ c.p * ((B + c.kappa) ^ c.p * (mw * uVal) ^ c.q) ≤
                (3 ^ d) ^ c.p * ((K0 * c.prec ^ c.q) * (childFn e).length ^ c.q) := by
              have h1 : (3 ^ d) ^ c.p * (B + c.kappa) ^ c.p ≤ (2 ^ sTot) ^ c.p * (childB + c.kappa) ^ c.p := by
                rw [← Nat.mul_pow, ← Nat.mul_pow]; exact Nat.pow_le_pow_left hbudget_shift c.p
              have h2 : (mw * uVal) ^ c.q ≤ c.weights.getD (unitIdx (z % 3 ^ c.K)) 0 ^ c.q * uVal ^ c.q := by
                rw [Nat.mul_pow]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hmw_le_w c.q)
              have h3 : (3 ^ d) ^ c.p * ((B + c.kappa) ^ c.p * (mw * uVal) ^ c.q) ≤
                  ((2 ^ sTot) ^ c.p * uVal ^ c.q) *
                    (c.weights.getD (unitIdx (z % 3 ^ c.K)) 0 ^ c.q * (childB + c.kappa) ^ c.p) := by
                have hA := Nat.mul_le_mul h1 h2
                have hL : ((3 ^ d) ^ c.p * (B + c.kappa) ^ c.p) * (mw * uVal) ^ c.q =
                    (3 ^ d) ^ c.p * ((B + c.kappa) ^ c.p * (mw * uVal) ^ c.q) := by ac_rfl
                have hR : ((2 ^ sTot) ^ c.p * (childB + c.kappa) ^ c.p) *
                    (c.weights.getD (unitIdx (z % 3 ^ c.K)) 0 ^ c.q * uVal ^ c.q) =
                    ((2 ^ sTot) ^ c.p * uVal ^ c.q) *
                      (c.weights.getD (unitIdx (z % 3 ^ c.K)) 0 ^ c.q * (childB + c.kappa) ^ c.p) := by ac_rfl
                rwa [hL, hR] at hA
              have h4 : ((2 ^ sTot) ^ c.p * uVal ^ c.q) *
                  (c.weights.getD (unitIdx (z % 3 ^ c.K)) 0 ^ c.q * (childB + c.kappa) ^ c.p) ≤
                  (c.prec ^ c.q * (3 ^ d) ^ c.p) * (K0 * (childFn e).length ^ c.q) := by
                apply Nat.mul_le_mul
                · rw [Nat.mul_comm]; exact hu_pow
                · exact hih_bound
              have hR2 : (c.prec ^ c.q * (3 ^ d) ^ c.p) * (K0 * (childFn e).length ^ c.q) =
                  (3 ^ d) ^ c.p * ((K0 * c.prec ^ c.q) * (childFn e).length ^ c.q) := by ac_rfl
              rw [hR2] at h4
              exact Nat.le_trans h3 h4
            exact Nat.le_of_mul_le_mul_left hmain_den hden_p_pos
          have hmink := minkowski_list_pow hq1 pairs hpair_ineq
          rw [← hlen_flat, hsum_ew] at hmink
          have hw_sum_pow : (c.weights.getD i 0 * c.prec) ^ c.q ≤
              ((edges.map (edgeWeight c r)).sum) ^ c.q :=
            Nat.pow_le_pow_left hsum_w c.q
          have hcomb : c.prec ^ c.q * (c.weights.getD i 0 ^ c.q * (B + c.kappa) ^ c.p) ≤
              c.prec ^ c.q * (K0 * (edges.flatMap childFn).length ^ c.q) := by
            have h1 : c.prec ^ c.q * (c.weights.getD i 0 ^ c.q * (B + c.kappa) ^ c.p) =
                (B + c.kappa) ^ c.p * (c.weights.getD i 0 * c.prec) ^ c.q := by
              rw [Nat.mul_pow]; ac_rfl
            have h2 : (B + c.kappa) ^ c.p * (c.weights.getD i 0 * c.prec) ^ c.q ≤
                (B + c.kappa) ^ c.p * ((edges.map (edgeWeight c r)).sum) ^ c.q :=
              Nat.mul_le_mul_left _ hw_sum_pow
            have h3 : (K0 * c.prec ^ c.q) * (edges.flatMap childFn).length ^ c.q =
                c.prec ^ c.q * (K0 * (edges.flatMap childFn).length ^ c.q) := by ac_rfl
            rw [h1, ← h3]
            exact Nat.le_trans h2 hmink
          have hres := Nat.le_of_mul_le_mul_left hcomb (Nat.pow_pos (by omega))
          change c.weights.getD i 0 ^ c.q * (B + c.kappa) ^ c.p ≤
            K0 * (edges.flatMap childFn).length ^ c.q
          exact hres

/-- Verified K = 4, d_max = 3, β_up = 13/25 = 0.52 CW certificate (54 states, 411 edges). -/
private def certK4_t0 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1, 1] 30, MacroEdge.mk [10, 1, 3] 32, MacroEdge.mk [10, 5] 23]
private def certK4_t1 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1, 1] 29, MacroEdge.mk [9, 1, 3] 31, MacroEdge.mk [9, 5] 22, MacroEdge.mk [13] 11]
private def certK4_t2 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1, 1] 28, MacroEdge.mk [8, 1, 3] 30, MacroEdge.mk [8, 1, 7] 34, MacroEdge.mk [8, 5] 21, MacroEdge.mk [8, 7] 23, MacroEdge.mk [12] 10]
private def certK4_t3 : List MacroEdge := [MacroEdge.mk [3, 2, 1] 24, MacroEdge.mk [3, 2, 5] 28, MacroEdge.mk [3, 2, 7] 30, MacroEdge.mk [3, 6] 17, MacroEdge.mk [3, 8, 1] 30, MacroEdge.mk [3, 8, 3] 32, MacroEdge.mk [5, 1, 1] 25, MacroEdge.mk [5, 1, 5] 29, MacroEdge.mk [5, 1, 7] 31, MacroEdge.mk [5, 5] 18, MacroEdge.mk [5, 7, 1] 31, MacroEdge.mk [5, 7, 3] 33, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 20, MacroEdge.mk [11, 3, 1] 33]
private def certK4_t4 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1, 1] 32]
private def certK4_t5 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1, 1] 27, MacroEdge.mk [7, 1, 3] 29, MacroEdge.mk [7, 1, 7] 33, MacroEdge.mk [7, 5] 20, MacroEdge.mk [7, 7] 22, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1] 22]
private def certK4_t6 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 1] 24, MacroEdge.mk [4, 1, 5] 28, MacroEdge.mk [4, 1, 7] 30, MacroEdge.mk [4, 5] 17, MacroEdge.mk [4, 7, 1] 30, MacroEdge.mk [4, 7, 3] 32, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 19, MacroEdge.mk [10, 3, 1] 32, MacroEdge.mk [10, 3, 3] 34]
private def certK4_t7 : List MacroEdge := [MacroEdge.mk [3, 1] 12, MacroEdge.mk [3, 3] 14, MacroEdge.mk [3, 7] 18, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7, MacroEdge.mk [13] 11]
private def certK4_t8 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 17, MacroEdge.mk [8, 3] 19, MacroEdge.mk [8, 7] 23, MacroEdge.mk [12] 10]
private def certK4_t9 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9, 2, 1] 30, MacroEdge.mk [9, 2, 5] 34, MacroEdge.mk [9, 6] 23, MacroEdge.mk [11, 1, 1] 31]
private def certK4_t10 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1, 1] 26, MacroEdge.mk [6, 1, 3] 28, MacroEdge.mk [6, 1, 7] 32, MacroEdge.mk [6, 5] 19, MacroEdge.mk [6, 7] 21, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 21, MacroEdge.mk [12, 3] 23]
private def certK4_t11 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1] 22]
private def certK4_t12 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 13, MacroEdge.mk [4, 3, 1] 26, MacroEdge.mk [4, 3, 5] 30, MacroEdge.mk [4, 3, 7] 32, MacroEdge.mk [4, 7] 19, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK4_t13 : List MacroEdge := [MacroEdge.mk [3, 1] 12, MacroEdge.mk [3, 5] 16, MacroEdge.mk [3, 7, 1] 29, MacroEdge.mk [3, 7, 3] 31, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 18, MacroEdge.mk [9, 3, 1] 31, MacroEdge.mk [9, 3, 3] 33, MacroEdge.mk [13] 11]
private def certK4_t14 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6, MacroEdge.mk [12] 10]
private def certK4_t15 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 14, MacroEdge.mk [5, 3] 16, MacroEdge.mk [5, 7] 20, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK4_t16 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 15, MacroEdge.mk [6, 3, 1] 28, MacroEdge.mk [6, 3, 5] 32, MacroEdge.mk [6, 3, 7] 34, MacroEdge.mk [6, 7] 21, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK4_t17 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 16, MacroEdge.mk [7, 3] 18, MacroEdge.mk [7, 7] 22, MacroEdge.mk [11] 9, MacroEdge.mk [13] 11]
private def certK4_t18 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8, 2, 1] 29, MacroEdge.mk [8, 2, 5] 33, MacroEdge.mk [8, 6] 22, MacroEdge.mk [10, 1, 1] 30, MacroEdge.mk [10, 1, 5] 34, MacroEdge.mk [10, 5] 23]
private def certK4_t19 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7, 2, 1] 28, MacroEdge.mk [7, 2, 3] 30, MacroEdge.mk [7, 2, 7] 34, MacroEdge.mk [7, 6] 21, MacroEdge.mk [7, 8] 23, MacroEdge.mk [9, 1] 18, MacroEdge.mk [9, 5] 22, MacroEdge.mk [13] 11]
private def certK4_t20 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1] 27, MacroEdge.mk [6, 2, 5] 31, MacroEdge.mk [6, 2, 7] 33, MacroEdge.mk [6, 6] 20, MacroEdge.mk [6, 8, 1] 33, MacroEdge.mk [8, 1, 1] 28, MacroEdge.mk [8, 1, 5] 32, MacroEdge.mk [8, 1, 7] 34, MacroEdge.mk [8, 5] 21, MacroEdge.mk [8, 7, 1] 34, MacroEdge.mk [12] 10]
private def certK4_t21 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1, 1] 25, MacroEdge.mk [5, 1, 3] 27, MacroEdge.mk [5, 1, 7] 31, MacroEdge.mk [5, 5] 18, MacroEdge.mk [5, 7] 20, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 20, MacroEdge.mk [11, 3] 22]
private def certK4_t22 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 21]
private def certK4_t23 : List MacroEdge := [MacroEdge.mk [5, 2, 1] 26, MacroEdge.mk [5, 2, 3] 28, MacroEdge.mk [5, 2, 7] 32, MacroEdge.mk [5, 6] 19, MacroEdge.mk [5, 8] 21, MacroEdge.mk [7, 1] 16, MacroEdge.mk [7, 5] 20, MacroEdge.mk [7, 7, 1] 33, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1] 22]
private def certK4_t24 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 13, MacroEdge.mk [4, 5] 17, MacroEdge.mk [4, 7, 1] 30, MacroEdge.mk [4, 7, 5] 34, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 19, MacroEdge.mk [10, 3, 1] 32]
private def certK4_t25 : List MacroEdge := [MacroEdge.mk [3, 1] 12, MacroEdge.mk [3, 3, 1] 25, MacroEdge.mk [3, 3, 5] 29, MacroEdge.mk [3, 3, 7] 31, MacroEdge.mk [3, 7] 18, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7, MacroEdge.mk [13] 11]
private def certK4_t26 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 17, MacroEdge.mk [8, 3, 1] 30, MacroEdge.mk [8, 3, 3] 32, MacroEdge.mk [8, 7] 23, MacroEdge.mk [12] 10]
private def certK4_t27 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1, 1] 31, MacroEdge.mk [11, 1, 3] 33]
private def certK4_t28 : List MacroEdge := [MacroEdge.mk [4, 2, 1] 25, MacroEdge.mk [4, 2, 5] 29, MacroEdge.mk [4, 2, 7] 31, MacroEdge.mk [4, 6] 18, MacroEdge.mk [4, 8, 1] 31, MacroEdge.mk [4, 8, 3] 33, MacroEdge.mk [6, 1, 1] 26, MacroEdge.mk [6, 1, 5] 30, MacroEdge.mk [6, 1, 7] 32, MacroEdge.mk [6, 5] 19, MacroEdge.mk [6, 7, 1] 32, MacroEdge.mk [6, 7, 3] 34, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 21, MacroEdge.mk [12, 3, 1] 34]
private def certK4_t29 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1, 1] 33]
private def certK4_t30 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 13, MacroEdge.mk [4, 3] 15, MacroEdge.mk [4, 7] 19, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK4_t31 : List MacroEdge := [MacroEdge.mk [3, 1] 12, MacroEdge.mk [3, 5] 16, MacroEdge.mk [3, 7] 18, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 18, MacroEdge.mk [9, 3] 20, MacroEdge.mk [13] 11]
private def certK4_t32 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6, MacroEdge.mk [12] 10]
private def certK4_t33 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 14, MacroEdge.mk [5, 3, 1] 27, MacroEdge.mk [5, 3, 5] 31, MacroEdge.mk [5, 3, 7] 33, MacroEdge.mk [5, 7] 20, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK4_t34 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 15, MacroEdge.mk [6, 3] 17, MacroEdge.mk [6, 7] 21, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK4_t35 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 16, MacroEdge.mk [7, 3, 1] 29, MacroEdge.mk [7, 3, 5] 33, MacroEdge.mk [7, 7] 22, MacroEdge.mk [11] 9, MacroEdge.mk [13] 11]
private def certK4_t36 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8, 2, 1] 29, MacroEdge.mk [8, 2, 3] 31, MacroEdge.mk [8, 6] 22, MacroEdge.mk [10, 1] 19, MacroEdge.mk [10, 5] 23]
private def certK4_t37 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7, 2, 1] 28, MacroEdge.mk [7, 2, 5] 32, MacroEdge.mk [7, 2, 7] 34, MacroEdge.mk [7, 6] 21, MacroEdge.mk [7, 8, 1] 34, MacroEdge.mk [9, 1, 1] 29, MacroEdge.mk [9, 1, 5] 33, MacroEdge.mk [9, 5] 22, MacroEdge.mk [13] 11]
private def certK4_t38 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1] 27, MacroEdge.mk [6, 2, 3] 29, MacroEdge.mk [6, 2, 7] 33, MacroEdge.mk [6, 6] 20, MacroEdge.mk [6, 8] 22, MacroEdge.mk [8, 1] 17, MacroEdge.mk [8, 5] 21, MacroEdge.mk [8, 7, 1] 34, MacroEdge.mk [12] 10]
private def certK4_t39 : List MacroEdge := [MacroEdge.mk [3, 2, 1] 24, MacroEdge.mk [3, 2, 3] 26, MacroEdge.mk [3, 2, 7] 30, MacroEdge.mk [3, 6] 17, MacroEdge.mk [3, 8] 19, MacroEdge.mk [5, 1] 14, MacroEdge.mk [5, 5] 18, MacroEdge.mk [5, 7, 1] 31, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 20, MacroEdge.mk [11, 3, 1] 33]
private def certK4_t40 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1, 1] 32, MacroEdge.mk [12, 1, 3] 34]
private def certK4_t41 : List MacroEdge := [MacroEdge.mk [5, 2, 1] 26, MacroEdge.mk [5, 2, 5] 30, MacroEdge.mk [5, 2, 7] 32, MacroEdge.mk [5, 6] 19, MacroEdge.mk [5, 8, 1] 32, MacroEdge.mk [5, 8, 3] 34, MacroEdge.mk [7, 1, 1] 27, MacroEdge.mk [7, 1, 5] 31, MacroEdge.mk [7, 1, 7] 33, MacroEdge.mk [7, 5] 20, MacroEdge.mk [7, 7, 1] 33, MacroEdge.mk [11] 9, MacroEdge.mk [13] 11]
private def certK4_t42 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 1] 24, MacroEdge.mk [4, 1, 3] 26, MacroEdge.mk [4, 1, 7] 30, MacroEdge.mk [4, 5] 17, MacroEdge.mk [4, 7] 19, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 19, MacroEdge.mk [10, 3] 21]
private def certK4_t43 : List MacroEdge := [MacroEdge.mk [3, 1] 12, MacroEdge.mk [3, 3, 1] 25, MacroEdge.mk [3, 3, 3] 27, MacroEdge.mk [3, 3, 7] 31, MacroEdge.mk [3, 7] 18, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7, MacroEdge.mk [13] 11]
private def certK4_t44 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 17, MacroEdge.mk [8, 3, 1] 30, MacroEdge.mk [8, 3, 5] 34, MacroEdge.mk [8, 7] 23, MacroEdge.mk [12] 10]
private def certK4_t45 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9, 2, 1] 30, MacroEdge.mk [9, 2, 3] 32, MacroEdge.mk [9, 6] 23, MacroEdge.mk [11, 1] 20]
private def certK4_t46 : List MacroEdge := [MacroEdge.mk [4, 2, 1] 25, MacroEdge.mk [4, 2, 3] 27, MacroEdge.mk [4, 2, 7] 31, MacroEdge.mk [4, 6] 18, MacroEdge.mk [4, 8] 20, MacroEdge.mk [6, 1] 15, MacroEdge.mk [6, 5] 19, MacroEdge.mk [6, 7, 1] 32, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 21, MacroEdge.mk [12, 3, 1] 34]
private def certK4_t47 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1, 1] 33]
private def certK4_t48 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 13, MacroEdge.mk [4, 3, 1] 26, MacroEdge.mk [4, 3, 3] 28, MacroEdge.mk [4, 3, 7] 32, MacroEdge.mk [4, 7] 19, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK4_t49 : List MacroEdge := [MacroEdge.mk [3, 1] 12, MacroEdge.mk [3, 5] 16, MacroEdge.mk [3, 7, 1] 29, MacroEdge.mk [3, 7, 5] 33, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 18, MacroEdge.mk [9, 3, 1] 31, MacroEdge.mk [13] 11]
private def certK4_t50 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6, MacroEdge.mk [12] 10]
private def certK4_t51 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 14, MacroEdge.mk [5, 3, 1] 27, MacroEdge.mk [5, 3, 3] 29, MacroEdge.mk [5, 3, 7] 33, MacroEdge.mk [5, 7] 20, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK4_t52 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 15, MacroEdge.mk [6, 3, 1] 28, MacroEdge.mk [6, 3, 3] 30, MacroEdge.mk [6, 3, 7] 34, MacroEdge.mk [6, 7] 21, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK4_t53 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 16, MacroEdge.mk [7, 3, 1] 29, MacroEdge.mk [7, 3, 3] 31, MacroEdge.mk [7, 7] 22, MacroEdge.mk [11] 9, MacroEdge.mk [13] 11]
private def certK4_row_0 : List (List MacroEdge) := [certK4_t0, certK4_t1, certK4_t2, certK4_t3, certK4_t4, certK4_t5, certK4_t6, certK4_t7, certK4_t8, certK4_t9, certK4_t10, certK4_t11, certK4_t12, certK4_t13, certK4_t14, certK4_t15, certK4_t16, certK4_t17, certK4_t18, certK4_t19, certK4_t20, certK4_t21, certK4_t22, certK4_t23, certK4_t24, certK4_t25, certK4_t26]
private def certK4_row_1 : List (List MacroEdge) := [certK4_t27, certK4_t28, certK4_t29, certK4_t30, certK4_t31, certK4_t32, certK4_t33, certK4_t34, certK4_t35, certK4_t36, certK4_t37, certK4_t38, certK4_t39, certK4_t40, certK4_t41, certK4_t42, certK4_t43, certK4_t44, certK4_t45, certK4_t46, certK4_t47, certK4_t48, certK4_t49, certK4_t50, certK4_t51, certK4_t52, certK4_t53]
def certK4 : CWCert := {
  K := 4, p := 13, q := 25, minM := 3, kappa := 3, bThresh := 3641, prec := 1000000,
  weights := [18986, 8443, 12334, 9691, 7539, 6299, 12116, 14912, 8212, 10857, 9155, 5365, 12784, 7058, 10248, 11598, 6217, 5641, 15758, 7954, 12147, 13127, 7693, 5897, 15366, 11057, 6709, 13125, 6759, 5258, 16632, 10482, 12868, 8915, 8088, 4285, 16014, 8347, 11479, 12230, 9153, 4643, 18824, 11906, 6765, 11104, 8529, 6333, 13843, 10030, 10216, 9654, 6732, 4622],
  uTable := [(3, 4, 861056), (3, 8, 600476), (3, 16, 418755), (3, 32, 292028), (3, 64, 203652), (3, 128, 142021), (3, 256, 99041), (3, 512, 69068), (3, 1024, 48166), (3, 2048, 33590), (3, 4096, 23424), (3, 8192, 16335), (9, 16, 741419), (9, 32, 517044), (9, 64, 360572), (9, 128, 251453), (9, 256, 175356), (9, 512, 122288), (9, 1024, 85280), (9, 2048, 59472), (9, 4096, 41474), (9, 8192, 28922), (9, 16384, 20170), (9, 32768, 14066), (27, 64, 638403), (27, 128, 445204), (27, 256, 310473), (27, 512, 216515), (27, 1024, 150991), (27, 2048, 105297), (27, 4096, 73431), (27, 8192, 51209), (27, 16384, 35711), (27, 32768, 24904), (27, 65536, 17367)],
  trees := certK4_row_0 ++ certK4_row_1
}
set_option maxRecDepth 8192 in
theorem certK4_valid : isValidCW certK4 = true := by decide
/-- All 54 residue-class weights of `certK4` are at least `1`. -/
theorem certK4_w_all : certK4.weights.all (fun w => decide (1 ≤ w)) = true := by decide

private theorem list_foldl_max_ge_init_s16 :
    ∀ (zs : List Nat) (a : Nat), a ≤ zs.foldl Nat.max a
  | [], a => Nat.le_refl a
  | z :: zs, a => Nat.le_trans (Nat.le_max_left a z) (list_foldl_max_ge_init_s16 zs (Nat.max a z))

/-- Positive upper bound `wMax ≥ 1` for `certK4`. -/
theorem certK4_wMax_pos : 1 ≤ certK4.weights.foldl Nat.max 1 :=
  list_foldl_max_ge_init_s16 certK4.weights 1

/-- **`B1-Thm-B1` (Verified `K = 4, d_max = 3, β_up = 13/25 = 0.52` All-Scale Lower Bound)**:
    For every divergent orbit `n_div ∈ E_div`, there exist `m0 ≥ 3` and constants `c_num, c_den ≥ 1`
    such that for all `Y ≥ m0` and `x : Nat` with `3 * Y ≤ 2 * x` (so `x ≥ 3 * Y / 2`),
    there is a duplicate-free list `xs` of elements in `A_Y ∩ [1, x]` satisfying
    `c_num * x ^ 13 ≤ c_den * xs.length ^ 25 * Y ^ 13`. -/
theorem upward_macro_tree_B1_lower_bound {n_div : Nat} (hdiv : InEDiv n_div) :
    ∃ m0 c_num c_den : Nat, 3 ≤ m0 ∧ 1 ≤ c_num ∧ 1 ≤ c_den ∧
      ∀ Y x : Nat, m0 ≤ Y → 3 * Y ≤ 2 * x →
        ∃ xs : List Nat, xs.Nodup ∧ (∀ n ∈ xs, NeverBelowY Y n ∧ 1 ≤ n ∧ n ≤ x) ∧
          c_num * x ^ 13 ≤ c_den * xs.length ^ 25 * Y ^ 13 := by
  obtain ⟨m0, hm0, hloc⟩ := eDiv_all_scale_root_localization hdiv
  let wMax := certK4.weights.foldl Nat.max 1
  let K0 := wMax ^ 25 * (certK4.bThresh + 3) ^ 13
  have hK0_pos : 1 ≤ K0 :=
    Nat.mul_pos (Nat.pow_pos certK4_wMax_pos) (Nat.pow_pos (by decide))
  refine ⟨m0, 2 ^ 13, K0 * 3 ^ 13, hm0, by decide,
    Nat.mul_pos hK0_pos (Nat.pow_pos (by decide)), ?_⟩
  intro Y x hY hx
  obtain ⟨a', _, ha'_le, _, ha'_mod4, ha'_min3, ha'_mod3, _, ha'_nb⟩ := hloc Y hY
  have ha'_odd : a' % 2 = 1 := by omega
  have ha'_le_x : a' ≤ x := by omega
  have h2a'_le : 2 * a' ≤ 3 * Y := by omega
  let B := x / a'
  have hB_pos : 1 ≤ B := by
    dsimp [B]
    by_cases h0 : x / a' = 0
    · have hdiv := Nat.div_add_mod x a'
      have hmod := Nat.mod_lt x (by omega : 0 < a')
      rw [h0, Nat.mul_zero, Nat.zero_add] at hdiv
      omega
    · exact Nat.pos_of_ne_zero h0
  have hsound := cw_certificate_sound certK4 certK4_valid Y B a' hB_pos ha'_min3
    ha'_odd ha'_mod3 ha'_nb
  let xs := upMacroTreeBudget certK4 a' B
  refine ⟨xs, hsound.1, fun z hz => ?_, ?_⟩
  · obtain ⟨hz_nb, hz_min, _, _, hz_le, _⟩ := hsound.2.1 z hz
    have hBa' : B * a' ≤ x := by
      dsimp [B]; exact Nat.div_mul_le_self x a'
    exact ⟨hz_nb, by omega, Nat.le_trans hz_le hBa'⟩
  · have hr_lt : a' % 3 ^ 4 < 3 ^ 4 := Nat.mod_lt a' (by decide)
    have hr3 : (a' % 3 ^ 4) % 3 ≠ 0 := by
      have hmod := mod_pow3_of_le (x := a') (by decide : 1 ≤ 4)
      simp only [Nat.pow_one] at hmod
      rw [hmod]
      exact ha'_mod3
    have hi_lt : unitIdx (a' % 3 ^ 4) < certK4.weights.length := by
      have h := unitIdx_lt_bound (by decide : 1 ≤ 4) hr_lt hr3
      change unitIdx (a' % 3 ^ 4) < 2 * 3 ^ (4 - 1) at h
      have hlen : certK4.weights.length = 2 * 3 ^ (4 - 1) := rfl
      exact Nat.lt_of_lt_of_eq h hlen.symm
    have hw_ge : 1 ≤ certK4.weights.getD (unitIdx (a' % 3 ^ 4)) 0 :=
      decide_eq_true_eq.mp (list_all_getD_s16 certK4.weights (fun w => decide (1 ≤ w)) 0 certK4_w_all _ hi_lt)
    have hw_pow : 1 ≤ certK4.weights.getD (unitIdx (a' % 3 ^ 4)) 0 ^ 25 :=
      Nat.pow_pos hw_ge
    have hB_pow : (B + 3) ^ 13 ≤ K0 * xs.length ^ 25 := by
      have h1 : (B + 3) ^ 13 ≤
          certK4.weights.getD (unitIdx (a' % 3 ^ 4)) 0 ^ 25 * (B + 3) ^ 13 :=
        Nat.le_mul_of_pos_left _ hw_pow
      exact Nat.le_trans h1 hsound.2.2
    have hx_lt : x < (B + 1) * a' := by
      dsimp [B]
      have hdiv := Nat.div_add_mod x a'
      have hmod := Nat.mod_lt x (by omega : 0 < a')
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (x / a') a']
      omega
    have h2x_le : 2 * x ≤ (B + 3) * (3 * Y) := by
      have h1 : 2 * x ≤ 2 * ((B + 1) * a') := by omega
      have h2 : 2 * ((B + 1) * a') = (B + 1) * (2 * a') := by ac_rfl
      have h3 : (B + 1) * (2 * a') ≤ (B + 1) * (3 * Y) := Nat.mul_le_mul_left _ h2a'_le
      have h4 : (B + 1) * (3 * Y) ≤ (B + 3) * (3 * Y) := Nat.mul_le_mul_right _ (by omega)
      omega
    have hpow_x : (2 * x) ^ 13 ≤ ((B + 3) * (3 * Y)) ^ 13 := Nat.pow_le_pow_left h2x_le 13
    rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow] at hpow_x
    have hmul_b : (B + 3) ^ 13 * (3 ^ 13 * Y ^ 13) ≤ (K0 * xs.length ^ 25) * (3 ^ 13 * Y ^ 13) :=
      Nat.mul_le_mul_right _ hB_pow
    have hR : (K0 * xs.length ^ 25) * (3 ^ 13 * Y ^ 13) = (K0 * 3 ^ 13) * xs.length ^ 25 * Y ^ 13 := by
      rw [← Nat.mul_assoc (K0 * xs.length ^ 25) (3 ^ 13) (Y ^ 13),
        Nat.mul_right_comm K0 (xs.length ^ 25) (3 ^ 13)]
    rw [hR] at hmul_b
    exact Nat.le_trans hpow_x hmul_b

/-- **`B1-Thm-B1` (All-scale `E_div = ∅` reduction at exponent `13/25 = 0.52`)**:
    If `f(x) → ∞`, `3 * f(x) ≤ 2 * x` eventually, and `#(A_{f(x)} ∩ [1, x]) = o((x / f(x))^{13/25})`,
    then `E_div = ∅`. -/
theorem eDiv_empty_of_sparse_A_Y_B1 (f : Nat → Nat)
    (hf_inf : ∀ M : Nat, ∃ X0 : Nat, ∀ x : Nat, X0 ≤ x → M ≤ f x)
    (hf_ceil : ∃ X1 : Nat, ∀ x : Nat, X1 ≤ x → 3 * f x ≤ 2 * x)
    (hf_sparse : ∀ c_num c_den : Nat, 1 ≤ c_num → 1 ≤ c_den →
      ∃ X2 : Nat, ∀ x : Nat, X2 ≤ x →
        ∀ xs : List Nat, xs.Nodup → (∀ n ∈ xs, NeverBelowY (f x) n ∧ 1 ≤ n ∧ n ≤ x) →
          c_den * xs.length ^ 25 * (f x) ^ 13 < c_num * x ^ 13) :
    EDivEmpty :=
  eDiv_empty_of_sparse_A_Y_gen (p := 13) (q := 25) (C_scale := 3)
    (by decide) (by decide) (by decide) (fun _ hdiv => upward_macro_tree_B1_lower_bound hdiv)
    f hf_inf hf_ceil hf_sparse

end CollatzResearch
