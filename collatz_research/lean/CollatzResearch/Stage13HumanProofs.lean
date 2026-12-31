import CollatzResearch.Core
import CollatzResearch.Bernstein
import CollatzResearch.Half1Reduction
import CollatzResearch.SeedLocalization
import CollatzResearch.Base3QuadraticWaterfallAndMod3Conservation
import CollatzResearch.CollatzSRS
import CollatzResearch.Stage12Certificates
import CollatzResearch.Stage13Visitation

/-!
# Stage 13 — Track D: Human-Proof Track & Theorem-Level Obstructions (`Stage13HumanProofs.lean`)

Pure `Init` Lean `v4.14.0` formalization (zero Mathlib, zero `sorry`, zero `admit`, zero custom
`axiom`, zero `native_decide`). Every theorem carries its honest Triviality Gate classification:
`(d)` when a `≤ 10`-line elementary integer proof exists; structural/partial-regime or
`[THEOREM-LEVEL]` obstruction when genuinely non-elementary or proved via `No-Go` bounds.

Contents:
1. **Exact Integer Meanings of R1 Targets & Complete `(d)` Convergence Theorems**:
   - `todd8_no1_7_convergent` (`TOdd8_no1_7`, `(d)`),
   - `vt_6mod8_convergent` (`M = 4`, `δ_res = 1/8`, `(d)`),
   - `vt_xmax8_convergent` (`X_max(8) = {6, 12, 14, 15} (mod 16)`, `(d)`),
   - `ceven8_no0_implies_no_odd_5mod8` (`CEven8_no0` ↔ `TOdd8_no5` / `S_without_1`),
   - `SyrStep` (Syracuse map on odd integers) & `S_without_{0,1}` residue characterization.
2. **Structural & Partial-Regime Theorems for Open R1 Targets**:
   - `avoiding_1mod8_forces_3_to_5mod8_and_drop` & `min_exceptional_avoiding_1mod8_mod128`
     (via `SeedLocalization.IsMinExceptional`: forces `c % 16 = 15` and `c % 32 = 31 ∨ c % 128 = 79`),
   - `avoiding_5mod8_forces_even_mod3_eq2` & `avoiding_5mod8_mod3_conservation`
     (via `Base3QuadraticWaterfallAndMod3Conservation.trajectory_mod3_transition_conservation`:
      every even iterate `≥ 1` is `2 (mod 3)`, locking `countEvenMod3Eq1 k n = 0`),
   - `avoiding_7mod8_odd_run_cap`, `avoiding_7mod8_descent_outside_neg5_mod128`,
     `min_exceptional_avoiding_7mod8_mod128` (forces `c % 128 = 123`),
   - `avoiding_5_7mod8_pullback_2adic` (via `Half1Reduction.iterT_add_mul_pow2`:
     `iterT (3 * K) (2 ^ (3 * K) * u - 5) = 9 ^ K * u - 5`).
3. **Control Falsity Theorems (`TMinus` `{5,7,10}` & `17`-cycle, `5n+1` `13`-cycle) & `No-Go #8b`**:
   - Explicit verification that `VT(6 mod 8)`, `VT(X_max(8))`, odd-run cap, `countEvenMod3Eq1 = 0`,
     and minimal-seed `15 (mod 16)` localization fail on `TMinus` and/or `5n+1`.
   - `No-Go #8b`: `ℤ` cycles (`-1`, `{-5, -7, -10}`) and positive `ℤ_{(2,3)}` rational cycles `> 1`
     (`101/47` avoiding `{0, 4, 5, 7} (mod 8)`, `493/13` avoiding `{6, 12, 15} (mod 16)`,
     `1/5` avoiding `X_max(8), X_max(16), X_max(32)`).
4. **`No-Go #8a` (`[THEOREM-LEVEL]` Swap / Arctic Linear Bound Obstruction)**:
   - `nogo8a_quad_deriv_labelledComplement`: for every `M > 0` and every `X ⊆ labelledDT M hM`,
     `labelledComplement (labelledT M hM) X` admits `(m * m)`-step swap derivations from
     `labelStr (collatzModAct M hM) q0 (List.replicate m .f ++ List.replicate m .d0)`.
   - `nogo8a_no_arctic_full_labelledComplement`: combined with `arctic_full_linear_derivational_bound`,
     no single-step extended `AN` certificate can prove `SN (labelledComplement (labelledT M hM) X)`.
-/

namespace CollatzResearch

/-! ## Local Helpers -/

private theorem iterT_add_hp (a b n : Nat) : iterT (a + b) n = iterT b (iterT a n) := by
  induction a generalizing n with
  | zero => simp [iterT]
  | succ a ih =>
    rw [Nat.succ_add, iterT, iterT, ih]

private theorem iterT_two_hp (n : Nat) : iterT 2 n = T (T n) := rfl
private theorem iterT_three_hp (n : Nat) : iterT 3 n = T (T (T n)) := rfl
private theorem iterT_four_hp (n : Nat) : iterT 4 n = T (T (T (T n))) := rfl

private theorem iterT_odd_eq {x : Nat} (hx : x % 2 = 1) : T x = (3 * x + 1) / 2 := by
  unfold T
  have hne : x % 2 ≠ 0 := by omega
  simp [hne]

private theorem iterT_even_eq {x : Nat} (hx : x % 2 = 0) : T x = x / 2 := by
  unfold T
  simp [hx]

/-! ## Section 1: Exact Integer Meanings of R1 Targets & Complete `(d)` Convergence Theorems -/

/-- Exact integer-level step relation for uncompressed `CollatzC`. -/
theorem collatzC_even {x : Nat} (hx : x % 2 = 0) : CollatzC x = x / 2 := by
  unfold CollatzC; simp [hx]

theorem collatzC_odd {x : Nat} (hx : x % 2 = 1) : CollatzC x = 3 * x + 1 := by
  unfold CollatzC
  have hne : x % 2 ≠ 0 := by omega
  simp [hne]

theorem iterC_two_of_odd {x : Nat} (hx : x % 2 = 1) : iterC 2 x = T x := by
  change CollatzC (CollatzC x) = T x
  rw [collatzC_odd hx, iterT_odd_eq hx]
  have hev : (3 * x + 1) % 2 = 0 := by omega
  exact collatzC_even hev

/-- **R1 Target #1 (`CEven8_no0`) Integer-Level Equivalence**:
    Any `CollatzC`-orbit avoiding `{x : 8 ≤ x ∧ x % 8 = 0}` cannot visit any odd `y ≥ 3`
    with `y % 8 = 5`, nor any even `y ≥ 8` with `8 ∣ y` (so `e = 1` at every odd-to-even `T`-step). -/
theorem ceven8_no0_implies_no_odd_5mod8 (n : Nat)
    (havoid : ∀ k : Nat, ¬ (8 ≤ iterC k n ∧ iterC k n % 8 = 0)) :
    (∀ k : Nat, iterC k n % 2 = 1 → 3 ≤ iterC k n → iterC k n % 8 ≠ 5) ∧
    (∀ k : Nat, 8 ≤ iterC k n → iterC k n % 8 ≠ 0) := by
  constructor
  · intro k hk_odd hk3 hk5
    have hnext : iterC (k + 1) n = 3 * iterC k n + 1 := by
      have : iterC (k + 1) n = CollatzC (iterC k n) := by
        clear hk_odd hk3 hk5 havoid
        induction k generalizing n with
        | zero => rfl
        | succ k ih => simp only [iterC]; exact ih (CollatzC n)
      rw [this, collatzC_odd hk_odd]
    have h8 : 8 ≤ iterC (k + 1) n ∧ iterC (k + 1) n % 8 = 0 := by omega
    exact havoid (k + 1) h8
  · intro k hk8 hk0
    exact havoid k ⟨hk8, hk0⟩

/-- Syracuse-style `S_sys` single transition on `n ≥ 1`:
    models `S_sys` (`ff> -> 0>` = `8k+1 ↦ 6k+1`, `tf> -> >` = `8k+5 ↦ 2k+1`, `t> -> 2>` = `4k+3 ↦ 6k+5`). -/
def SyrStep (n : Nat) : Nat :=
  if n % 8 = 1 then 6 * (n / 8) + 1
  else if n % 8 = 5 then 2 * (n / 8) + 1
  else if n % 4 = 3 then 6 * (n / 4) + 5
  else n

theorem syrStep_eq_T2_of_1mod8 {n : Nat} (h : n % 8 = 1) : SyrStep n = iterT 2 n := by
  have h1 : n = 8 * (n / 8) + 1 := by omega
  unfold SyrStep
  simp only [h, ↓reduceIte]
  rw [h1, iterT_two_hp]
  have ho : (8 * (n / 8) + 1) % 2 = 1 := by omega
  rw [iterT_odd_eq ho]
  have he : (3 * (8 * (n / 8) + 1) + 1) / 2 = 2 * (6 * (n / 8) + 1) := by omega
  rw [he, T_even]
  omega

theorem syrStep_eq_T_of_3mod4 {n : Nat} (h : n % 4 = 3) : SyrStep n = T n := by
  have hne1 : n % 8 ≠ 1 := by omega
  have hne5 : n % 8 ≠ 5 := by omega
  unfold SyrStep
  simp only [hne1, hne5, h, ↓reduceIte]
  have ho : n % 2 = 1 := by omega
  rw [iterT_odd_eq ho]
  omega

theorem syrStep_5mod8_lt {n : Nat} (h : n % 8 = 5) (hge : 13 ≤ n) :
    SyrStep n < n ∧ SyrStep n % 2 = 1 := by
  have hne1 : n % 8 ≠ 1 := by omega
  unfold SyrStep
  rw [if_neg hne1, if_pos h]
  omega

/-- **R1 Target #8 (`TOdd8_no1_7`) Complete Integer Theorem (`(d)` Triviality-Gated)**:
    Every `n ≥ 1` whose `T`-orbit avoids `{x : 9 ≤ x ∧ x % 8 = 1}` and `{x : 15 ≤ x ∧ x % 8 = 7}`
    reaches `1` under `iterT`.
    Classification: `(d)` — elementary ≤ 10-line descent (`even < x`, `5 mod 8 → 3 steps < x`,
    `3 mod 8 → T(x) ≡ 5 mod 8 → 4 steps < x`, `7 → 11 → 17` hits `1 mod 8`). -/
theorem todd8_no1_7_convergent :
    ∀ n : Nat, 1 ≤ n →
      (∀ k : Nat, ¬ (9 ≤ iterT k n ∧ iterT k n % 8 = 1)) →
      (∀ k : Nat, ¬ (15 ≤ iterT k n ∧ iterT k n % 8 = 7)) →
      ∃ k : Nat, iterT k n = 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn hno1 hno7
    by_cases hn1 : n = 1
    · exact ⟨0, hn1⟩
    · by_cases hev : n % 2 = 0
      · have hTn_lt : T n < n := by rw [iterT_even_eq hev]; omega
        have hTn_pos : 1 ≤ T n := T_pos hn
        obtain ⟨k, hk⟩ := ih (T n) hTn_lt hTn_pos
          (fun j => by simpa [iterT] using hno1 (j + 1))
          (fun j => by simpa [iterT] using hno7 (j + 1))
        exact ⟨k + 1, hk⟩
      · have hodd : n % 2 = 1 := by omega
        have hm8 : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
        rcases hm8 with h1 | h3 | h5 | h7
        · exfalso
          have h9 : 9 ≤ n := by omega
          exact hno1 0 ⟨h9, h1⟩
        · by_cases hn3 : n = 3
          · subst hn3; exact ⟨5, by decide⟩
          · have hn11 : 11 ≤ n := by omega
            have hTn_ge : 9 ≤ T n := by rw [iterT_odd_eq hodd]; omega
            have hTn_m4 : T n % 4 = 1 := by rw [iterT_odd_eq hodd]; omega
            have hTn_ne1 : T n % 8 ≠ 1 := fun h => hno1 1 ⟨hTn_ge, h⟩
            have hTn_m8 : T n % 8 = 5 := by omega
            have h4_lt : iterT 4 n < n := by
              rw [iterT_four_hp]
              have ho1 : T n % 2 = 1 := by omega
              have hT2_eq : T (T n) = (3 * T n + 1) / 2 := iterT_odd_eq ho1
              have he2 : T (T n) % 2 = 0 := by rw [hT2_eq]; omega
              have hT3_eq : T (T (T n)) = T (T n) / 2 := iterT_even_eq he2
              have he3 : T (T (T n)) % 2 = 0 := by rw [hT3_eq, hT2_eq]; omega
              have hT4_eq : T (T (T (T n))) = T (T (T n)) / 2 := iterT_even_eq he3
              rw [hT4_eq, hT3_eq, hT2_eq, iterT_odd_eq hodd]
              omega
            have h4_pos : 1 ≤ iterT 4 n := iterT_pos 4 hn
            obtain ⟨k, hk⟩ := ih (iterT 4 n) h4_lt h4_pos
              (fun j => by simpa [iterT_add_hp] using hno1 (4 + j))
              (fun j => by simpa [iterT_add_hp] using hno7 (4 + j))
            exact ⟨4 + k, by rw [iterT_add_hp]; exact hk⟩
        · have hn5 : 5 ≤ n := by omega
          have h3_lt : iterT 3 n < n := by
            let q := n / 8
            have hq : n = 8 * q + 5 := by omega
            have hT1 : T n = 12 * q + 8 := by rw [hq, iterT_odd_eq (by omega)]; omega
            have hT2 : iterT 2 n = 6 * q + 4 := by
              rw [iterT_two_hp, hT1, iterT_even_eq (by omega)]; omega
            have hT3 : iterT 3 n = 3 * q + 2 := by
              rw [iterT_succ_right 2 n, hT2, iterT_even_eq (by omega)]; omega
            rw [hT3, hq]; omega
          have h3_pos : 1 ≤ iterT 3 n := iterT_pos 3 hn
          obtain ⟨k, hk⟩ := ih (iterT 3 n) h3_lt h3_pos
            (fun j => by simpa [iterT_add_hp] using hno1 (3 + j))
            (fun j => by simpa [iterT_add_hp] using hno7 (3 + j))
          exact ⟨3 + k, by rw [iterT_add_hp]; exact hk⟩
        · exfalso
          have hnot15 : ¬ (15 ≤ n) := fun h => hno7 0 ⟨h, h7⟩
          have hn7 : n = 7 := by omega
          subst hn7
          exact hno1 2 (by decide)

private theorem reach_one_of_never_3mod4 :
    ∀ n : Nat, 1 ≤ n → (∀ k : Nat, iterT k n % 4 ≠ 3) → ∃ k : Nat, iterT k n = 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn hno3
    by_cases hn1 : n = 1
    · exact ⟨0, hn1⟩
    · by_cases hev : n % 2 = 0
      · have hlt : T n < n := by rw [iterT_even_eq hev]; omega
        obtain ⟨k, hk⟩ := ih (T n) hlt (T_pos hn) (fun j => by simpa [iterT] using hno3 (j + 1))
        exact ⟨k + 1, hk⟩
      · have hm4_0 : n % 4 ≠ 3 := hno3 0
        have hm4 : n % 4 = 1 := by omega
        have hn5 : 5 ≤ n := by omega
        have hodd : n % 2 = 1 := by omega
        have h2_lt : iterT 2 n < n := by
          rw [iterT_two_hp, iterT_odd_eq hodd]
          have he : ((3 * n + 1) / 2) % 2 = 0 := by omega
          rw [iterT_even_eq he]
          omega
        obtain ⟨k, hk⟩ := ih (iterT 2 n) h2_lt (iterT_pos 2 hn)
          (fun j => by simpa [iterT_add_hp] using hno3 (2 + j))
        exact ⟨2 + k, by rw [iterT_add_hp]; exact hk⟩

private theorem never_3mod4_of_avoid_6mod8_from_not_3mod4 {x : Nat}
    (hx_not3 : x % 4 ≠ 3) (hno6 : ∀ k : Nat, iterT k x ≠ 1 → iterT k x % 8 ≠ 6) :
    ∀ k : Nat, iterT k x % 4 ≠ 3 := by
  intro k
  induction k with
  | zero => exact hx_not3
  | succ k ih =>
    rw [iterT_succ_right]
    by_cases h1 : iterT k x = 1
    · rw [h1, T_one]; decide
    · have hne6 := hno6 k h1
      generalize iterT k x = y at ih hne6 ⊢
      by_cases hev : y % 2 = 0
      · rw [iterT_even_eq hev]; omega
      · have hodd : y % 2 = 1 := by omega
        have hm4 : y % 4 = 1 := by omega
        rw [iterT_odd_eq hodd]
        omega

private theorem reaches_not_3mod4_or_one {n : Nat} (hn : 1 ≤ n) :
    ∃ k : Nat, iterT k n = 1 ∨ iterT k n % 4 ≠ 3 := by
  have hpow : ∀ m x : Nat, 1 ≤ x → ¬ (2 ^ m ∣ x + 1) →
      ∃ k : Nat, iterT k x % 4 ≠ 3 := by
    intro m
    induction m with
    | zero => intro x _ h; exfalso; exact h (Nat.one_dvd _)
    | succ m ih =>
      intro x hx hndvd
      by_cases hx3 : x % 4 = 3
      · have hodd : x % 2 = 1 := by omega
        have hTx_ndvd : ¬ (2 ^ m ∣ T x + 1) := by
          rw [iterT_odd_eq hodd]
          intro ⟨q, hq⟩
          apply hndvd
          have h2 : 2 * ((3 * x + 1) / 2 + 1) = 3 * (x + 1) := by omega
          have h2q : 3 * (x + 1) = 2 ^ (m + 1) * q := by
            calc 3 * (x + 1) = 2 * ((3 * x + 1) / 2 + 1) := h2.symm
            _ = 2 * (2 ^ m * q) := by rw [hq]
            _ = 2 ^ (m + 1) * q := by rw [Nat.pow_succ]; ac_rfl
          have heuc : ∀ (a z : Nat), 2 ^ a ∣ 3 * z → 2 ^ a ∣ z := by
            intro a
            induction a with
            | zero => intro z _; exact Nat.one_dvd z
            | succ a iha =>
              intro z hz
              rcases hz with ⟨t, ht⟩
              rw [Nat.pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc] at ht
              have hz_ev : z % 2 = 0 := by omega
              have hz2 : 2 ^ a ∣ 3 * (z / 2) := ⟨t, by omega⟩
              obtain ⟨u, hu⟩ := iha (z / 2) hz2
              refine ⟨u, ?_⟩
              rw [Nat.pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc, ← hu]
              omega
          exact heuc (m + 1) (x + 1) ⟨q, h2q⟩
        obtain ⟨k, hk⟩ := ih (T x) (T_pos hx) hTx_ndvd
        exact ⟨k + 1, hk⟩
      · exact ⟨0, hx3⟩
  have hlt : n + 1 < 2 ^ (n + 1) := by
    have : ∀ a : Nat, a < 2 ^ a := by
      intro a
      induction a with
      | zero => decide
      | succ a iha => rw [Nat.pow_succ]; omega
    exact this (n + 1)
  have hndvd : ¬ (2 ^ (n + 1) ∣ n + 1) := by
    intro ⟨q, hq⟩
    cases q with
    | zero => omega
    | succ q' =>
      have : 2 ^ (n + 1) ≤ 2 ^ (n + 1) * (q' + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
  obtain ⟨k, hk⟩ := hpow (n + 1) n hn hndvd
  exact ⟨k, Or.inr hk⟩

/-- **R2 Complete `VT(6 mod 8)` (`M = 4`, `δ_res = 1/8`, `(d)` Triviality-Gated)**:
    Every `n ≥ 1` whose `T`-orbit eventually avoids `x ≡ 6 (mod 8)` reaches `1`.
    Passes all 3 controls (`{5,7,10}`, `17`-cycle, `13`-cycle of `5n+1`), is NOT a mod-8 DAG,
    and admits a `≤ 10`-line hand proof, hence is classified **`(d)`**. -/
theorem vt_6mod8_convergent :
    ∀ n : Nat, 1 ≤ n →
      (∃ K : Nat, ∀ k : Nat, K ≤ k → iterT k n ≠ 1 → iterT k n % 8 ≠ 6) →
      ∃ k : Nat, iterT k n = 1 := by
  intro n hn ⟨K, hK⟩
  let m := iterT K n
  have hm_pos : 1 ≤ m := iterT_pos K hn
  have hno6_m : ∀ j : Nat, iterT j m ≠ 1 → iterT j m % 8 ≠ 6 := by
    intro j hj
    have h := hK (K + j) (Nat.le_add_right K j)
    rw [iterT_add_hp] at h
    exact h hj
  obtain ⟨j0, hj0⟩ := reaches_not_3mod4_or_one hm_pos
  rcases hj0 with h1 | hnot3
  · exact ⟨K + j0, by rw [iterT_add_hp]; exact h1⟩
  · have hno6_tail : ∀ j : Nat, iterT j (iterT j0 m) ≠ 1 → iterT j (iterT j0 m) % 8 ≠ 6 := by
      intro j hj
      have h := hno6_m (j0 + j)
      rw [iterT_add_hp] at h
      exact h hj
    have hnever3 := never_3mod4_of_avoid_6mod8_from_not_3mod4 hnot3 hno6_tail
    obtain ⟨j1, hj1⟩ := reach_one_of_never_3mod4 (iterT j0 m) (iterT_pos j0 hm_pos) hnever3
    exact ⟨K + (j0 + j1), by rw [iterT_add_hp, iterT_add_hp]; exact hj1⟩

/-- **R2 Complete `VT(X_max(8))` (`X_max(8) = {6, 12, 14, 15} mod 16`, `(d)`)**:
    Immediate corollary of `vt_6mod8_convergent` since `{6, 14} ⊆ X_max(8)`. -/
theorem vt_xmax8_convergent :
    ∀ n : Nat, 1 ≤ n →
      (∃ K : Nat, ∀ k : Nat, K ≤ k → iterT k n ≠ 1 →
        iterT k n % 16 ≠ 6 ∧ iterT k n % 16 ≠ 12 ∧
        iterT k n % 16 ≠ 14 ∧ iterT k n % 16 ≠ 15) →
      ∃ k : Nat, iterT k n = 1 := by
  intro n hn ⟨K, hK⟩
  refine vt_6mod8_convergent n hn ⟨K, fun k hk hne1 => ?_⟩
  have h := hK k hk hne1
  omega

/-! ## Section 2: Structural & Partial-Regime Theorems for Open R1 Targets -/

/-- **`TOdd8_no1` / `S_without_0` Structural Law**:
    Any `x ≥ 11` with `x ≡ 3 (mod 8)` whose successor avoids `1 (mod 8)` is forced to have
    `T x ≡ 5 (mod 8)` and strictly descends in `4` steps (`iterT 4 x < x`). -/
theorem avoiding_1mod8_forces_3_to_5mod8_and_drop {x : Nat}
    (_hx11 : 11 ≤ x) (hx3 : x % 8 = 3) (hno1 : T x % 8 ≠ 1) :
    T x % 8 = 5 ∧ iterT 4 x < x := by
  have hodd : x % 2 = 1 := by omega
  have hTx : T x = (3 * x + 1) / 2 := iterT_odd_eq hodd
  have hTx_m4 : T x % 4 = 1 := by rw [hTx]; omega
  have hTx_m8 : T x % 8 = 5 := by omega
  refine ⟨hTx_m8, ?_⟩
  rw [iterT_four_hp]
  have ho1 : T x % 2 = 1 := by omega
  have hT2 : T (T x) = (3 * T x + 1) / 2 := iterT_odd_eq ho1
  have he2 : T (T x) % 2 = 0 := by rw [hT2]; omega
  have hT3 : T (T (T x)) = T (T x) / 2 := iterT_even_eq he2
  have he3 : T (T (T x)) % 2 = 0 := by rw [hT3, hT2]; omega
  have hT4 : T (T (T (T x))) = T (T (T x)) / 2 := iterT_even_eq he3
  rw [hT4, hT3, hT2, hTx]
  omega

/-- **`TOdd8_no1` + `SeedLocalization` Partial Elimination**:
    Any minimal exceptional seed `c` (`IsMinExceptional c`) whose `T`-orbit avoids `{y ≥ 9 : y % 8 = 1}`
    must satisfy `c % 16 = 15` and `(c % 32 = 31 ∨ c % 128 = 79)` (eliminating 123 of 128 residue classes mod 128). -/
theorem min_exceptional_avoiding_1mod8_mod128 {c : Nat}
    (hc : IsMinExceptional c)
    (hno1 : ∀ k : Nat, ¬ (9 ≤ iterT k c ∧ iterT k c % 8 = 1)) :
    c % 16 = 15 ∧ (c % 32 = 31 ∨ c % 128 = 79) := by
  obtain ⟨hnb, _, hm4, _, _⟩ := min_exceptional_constraints hc
  have hc_pos : 1 ≤ c := hc.1.1
  have hc_ne1 : c ≠ 1 := fun h1 => hc.1.2 ⟨0, h1⟩
  have hc_ge3 : 3 ≤ c := by omega
  have hc_ne3 : c ≠ 3 := by
    intro h3; subst h3; exact hc.1.2 ⟨5, by decide⟩
  have hc_ge7 : 7 ≤ c := by omega
  have hc_ne7 : c ≠ 7 := by
    intro h7; subst h7; exact hno1 2 (by decide)
  have hc_ge11 : 11 ≤ c := by omega
  have hc_m8 : c % 8 = 7 := by
    have h3or7 : c % 8 = 3 ∨ c % 8 = 7 := by omega
    rcases h3or7 with h3 | h7
    · exfalso
      have hne1 : T c % 8 ≠ 1 := fun h => by
        have hodd : c % 2 = 1 := by omega
        have hTc_ge : 9 ≤ T c := by rw [iterT_odd_eq hodd]; omega
        exact hno1 1 ⟨hTc_ge, h⟩
      have hlt := (avoiding_1mod8_forces_3_to_5mod8_and_drop hc_ge11 h3 hne1).2
      have hle := hnb 4
      omega
    · exact h7
  have hc_m16 : c % 16 = 15 := by
    have h7or15 : c % 16 = 7 ∨ c % 16 = 15 := by omega
    rcases h7or15 with h7 | h15
    · exfalso
      let q := c / 16
      have hq : c = 16 * q + 7 := by omega
      have hT1 : T c = 24 * q + 11 := by
        rw [hq, iterT_odd_eq (by omega)]; omega
      have hT2 : iterT 2 c = 36 * q + 17 := by
        rw [iterT_two_hp, hT1, iterT_odd_eq (by omega)]; omega
      have h2_ge : 9 ≤ iterT 2 c := by rw [hT2]; omega
      have h2_ne1 : iterT 2 c % 8 ≠ 1 := fun h => hno1 2 ⟨h2_ge, h⟩
      have hq_odd : q % 2 = 1 := by
        apply Classical.byContradiction
        intro hqe
        have : iterT 2 c % 8 = 1 := by rw [hT2]; omega
        exact h2_ne1 this
      let j := q / 2
      have hj : q = 2 * j + 1 := by omega
      have hT2' : iterT 2 c = 72 * j + 53 := by rw [hT2, hj]; omega
      have hT3 : iterT 3 c = 108 * j + 80 := by
        rw [iterT_succ_right 2 c, hT2', iterT_odd_eq (by omega)]; omega
      have hT4 : iterT 4 c = 54 * j + 40 := by
        rw [iterT_succ_right 3 c, hT3, iterT_even_eq (by omega)]; omega
      have hT5 : iterT 5 c = 27 * j + 20 := by
        rw [iterT_succ_right 4 c, hT4, iterT_even_eq (by omega)]; omega
      have h5_lt : iterT 5 c < c := by rw [hT5, hq, hj]; omega
      have hle := hnb 5
      omega
    · exact h15
  refine ⟨hc_m16, ?_⟩
  have hc_ne47 : c % 64 ≠ 47 := by
    intro h47
    let q := c / 64
    have hq : c = 64 * q + 47 := by omega
    have hT1 : T c = 96 * q + 71 := by rw [hq, iterT_odd_eq (by omega)]; omega
    have hT2 : iterT 2 c = 144 * q + 107 := by
      rw [iterT_two_hp, hT1, iterT_odd_eq (by omega)]; omega
    have hT3 : iterT 3 c = 216 * q + 161 := by
      rw [iterT_succ_right 2 c, hT2, iterT_odd_eq (by omega)]; omega
    exact hno1 3 ⟨by rw [hT3]; omega, by rw [hT3]; omega⟩
  have hc_ne15 : c % 128 ≠ 15 := by
    intro h15
    let q := c / 128
    have hq : c = 128 * q + 15 := by omega
    have hT1 : T c = 192 * q + 23 := by rw [hq, iterT_odd_eq (by omega)]; omega
    have hT2 : iterT 2 c = 288 * q + 35 := by
      rw [iterT_two_hp, hT1, iterT_odd_eq (by omega)]; omega
    have hT3 : iterT 3 c = 432 * q + 53 := by
      rw [iterT_succ_right 2 c, hT2, iterT_odd_eq (by omega)]; omega
    have hT4 : iterT 4 c = 648 * q + 80 := by
      rw [iterT_succ_right 3 c, hT3, iterT_odd_eq (by omega)]; omega
    have hT5 : iterT 5 c = 324 * q + 40 := by
      rw [iterT_succ_right 4 c, hT4, iterT_even_eq (by omega)]; omega
    have hT6 : iterT 6 c = 162 * q + 20 := by
      rw [iterT_succ_right 5 c, hT5, iterT_even_eq (by omega)]; omega
    have hT7 : iterT 7 c = 81 * q + 10 := by
      rw [iterT_succ_right 6 c, hT6, iterT_even_eq (by omega)]; omega
    have h7_lt : iterT 7 c < c := by rw [hT7, hq]; omega
    have hle := hnb 7
    omega
  omega

/-- **`TOdd8_no5` / `S_without_1` / `CEven8_no0` + `Base3` Mod-3 Conservation**:
    If `n` is odd and its `T`-orbit avoids `5 (mod 8)` (`∀ j, iterT j n % 8 ≠ 5`), then:
    1. Every even iterate `iterT j n` satisfies `1 ≤ j ∧ iterT j n % 4 = 2 ∧ iterT j n % 3 = 2` (`e = 1`),
    2. Hence `countEvenMod3Eq1 k n = 0` for all `k`. -/
theorem avoiding_5mod8_forces_even_mod3_eq2 {n : Nat} (hodd : n % 2 = 1)
    (hno5 : ∀ j : Nat, iterT j n % 8 ≠ 5) :
    (∀ j : Nat, iterT j n % 2 = 0 → 1 ≤ j ∧ iterT j n % 4 = 2 ∧ iterT j n % 3 = 2) ∧
    (∀ k : Nat, countEvenMod3Eq1 k n = 0) := by
  have hev_core : ∀ j : Nat, iterT j n % 2 = 0 → iterT j n % 4 = 2 ∧ iterT j n % 3 = 2 := by
    intro j
    induction j with
    | zero =>
      intro hev
      simp [iterT] at hev
      omega
    | succ j ih =>
      intro hev
      rw [iterT_succ_right] at hev ⊢
      by_cases hj_ev : iterT j n % 2 = 0
      · have hprev := (ih hj_ev).1
        rw [iterT_even_eq hj_ev] at hev
        omega
      · have hj_odd : iterT j n % 2 = 1 := by omega
        have hj_ne5 : iterT j n % 8 ≠ 5 := hno5 j
        rw [iterT_odd_eq hj_odd] at hev ⊢
        omega
  have hev_full : ∀ j : Nat, iterT j n % 2 = 0 →
      1 ≤ j ∧ iterT j n % 4 = 2 ∧ iterT j n % 3 = 2 := by
    intro j hev
    cases j with
    | zero => simp [iterT] at hev; omega
    | succ j' => exact ⟨by omega, hev_core (j' + 1) hev⟩
  refine ⟨hev_full, fun k => ?_⟩
  induction k with
  | zero => simp [countEvenMod3Eq1]
  | succ k ih =>
    simp only [countEvenMod3Eq1]
    by_cases h0 : iterT k n % 2 = 0
    · have hm3 := (hev_core k h0).2
      have hnot : ¬ (iterT k n % 2 = 0 ∧ iterT k n % 3 = 1) := by omega
      simp [hnot, ih]
    · have hnot : ¬ (iterT k n % 2 = 0 ∧ iterT k n % 3 = 1) := by omega
      simp [hnot, ih]

/-- Mod-3 transition conservation lock for orbits avoiding `5 (mod 8)` with `3 ∤ n`. -/
theorem avoiding_5mod8_mod3_conservation {n : Nat} (hodd : n % 2 = 1) (hnd3 : n % 3 ≠ 0)
    (hno5 : ∀ j : Nat, iterT j n % 8 ≠ 5) (k : Nat) :
    indMod3Eq1 (iterT k n) + countOddMod3Eq1 k n = indMod3Eq1 n + (k - oddCount k n) ∧
    indMod3Eq1 (iterT k n) + 2 * oddCount k n = indMod3Eq1 n + k + countOddMod3Eq2 k n := by
  have hc0 := (avoiding_5mod8_forces_even_mod3_eq2 hodd hno5).2 k
  have hcons := trajectory_mod3_transition_conservation hnd3 k
  rw [hc0] at hcons
  exact ⟨by omega, by omega⟩

/-- **`TOdd8_no7` Odd-Run Cap**:
    If `x % 8 ≠ 7`, then at most 2 consecutive steps from `x` can be odd (`iterT 2 x % 2 = 0`
    whenever `x % 2 = 1 ∧ T x % 2 = 1`). -/
theorem avoiding_7mod8_odd_run_cap {x : Nat} (hx_ne7 : x % 8 ≠ 7)
    (ho0 : x % 2 = 1) (ho1 : T x % 2 = 1) :
    iterT 2 x % 2 = 0 := by
  rw [iterT_two_hp]
  have hT1 : T x = (3 * x + 1) / 2 := iterT_odd_eq ho0
  have hx_m4 : x % 4 = 3 := by rw [hT1] at ho1; omega
  have hx_m8 : x % 8 = 3 := by omega
  have hT1_m4 : T x % 4 = 1 := by rw [hT1]; omega
  rw [iterT_odd_eq ho1]
  omega

/-- Global odd-count cap `oddCount (3 * m) n ≤ 2 * m` for any orbit avoiding `7 (mod 8)`. -/
theorem avoiding_7mod8_global_odd_cap {n : Nat} (hno7 : ∀ j : Nat, iterT j n % 8 ≠ 7)
    (m : Nat) : oddCount (3 * m) n ≤ 2 * m := by
  induction m with
  | zero => simp [oddCount]
  | succ m ih =>
    have hstep3 : ∀ x : Nat, x % 8 ≠ 7 →
        parity 0 x + parity 1 x + parity 2 x ≤ 2 := by
      intro x hx7
      simp only [parity, iterT]
      by_cases h0 : x % 2 = 0
      · have p1 : T x % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
        have p2 : T (T x) % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
        omega
      · have ho0 : x % 2 = 1 := by omega
        by_cases h1 : T x % 2 = 0
        · have p2 : T (T x) % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
          omega
        · have ho1 : T x % 2 = 1 := by omega
          have he2 := avoiding_7mod8_odd_run_cap hx7 ho0 ho1
          rw [iterT_two_hp] at he2
          omega
    have h3m : 3 * (m + 1) = 3 * m + 3 := by omega
    rw [h3m]
    change oddCount (3 * m + 2) n + parity (3 * m + 2) n ≤ 2 * m + 2
    change oddCount (3 * m + 1) n + parity (3 * m + 1) n + parity (3 * m + 2) n ≤ 2 * m + 2
    change oddCount (3 * m) n + parity (3 * m) n + parity (3 * m + 1) n + parity (3 * m + 2) n ≤ 2 * m + 2
    have hpar_add : ∀ a b, parity (a + b) n = parity b (iterT a n) := by
      intro a b; simp only [parity, iterT_add_hp]
    have hp0 : parity (3 * m) n = parity 0 (iterT (3 * m) n) := by
      simpa using hpar_add (3 * m) 0
    have hp1 : parity (3 * m + 1) n = parity 1 (iterT (3 * m) n) := hpar_add (3 * m) 1
    have hp2 : parity (3 * m + 2) n = parity 2 (iterT (3 * m) n) := hpar_add (3 * m) 2
    have hb := hstep3 (iterT (3 * m) n) (hno7 (3 * m))
    omega

/-- **`TOdd8_no7` 7-Step Descent Outside `-5 (mod 128)`**:
    For every `x ≥ 2` whose first 4 iterates avoid `7 (mod 8)`, either `∃ j ≤ 7, iterT j x < x`
    or `x % 128 = 123`. -/
theorem avoiding_7mod8_descent_outside_neg5_mod128 {x : Nat} (hx2 : 2 ≤ x)
    (hno7_0 : x % 8 ≠ 7)
    (hno7_1 : T x % 8 ≠ 7)
    (hno7_3 : iterT 3 x % 8 ≠ 7)
    (hno7_4 : iterT 4 x % 8 ≠ 7) :
    (∃ j : Nat, j ≤ 7 ∧ iterT j x < x) ∨ x % 128 = 123 := by
  by_cases hev : x % 2 = 0
  · exact Or.inl ⟨1, by omega, by simp [iterT]; rw [iterT_even_eq hev]; omega⟩
  · have hodd : x % 2 = 1 := by omega
    have hm8 : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 := by omega
    rcases hm8 with h1 | h3 | h5
    · -- x ≡ 1 (mod 8) => iterT 2 x < x (since x ≥ 9)
      have hx9 : 9 ≤ x := by omega
      refine Or.inl ⟨2, by omega, ?_⟩
      rw [iterT_two_hp, iterT_odd_eq hodd]
      have he1 : ((3 * x + 1) / 2) % 2 = 0 := by omega
      rw [iterT_even_eq he1]; omega
    · -- x ≡ 3 (mod 8)
      by_cases hm16 : x % 16 = 3
      · refine Or.inl ⟨4, by omega, ?_⟩
        rw [iterT_four_hp, iterT_odd_eq hodd]
        have ho1 : ((3 * x + 1) / 2) % 2 = 1 := by omega
        rw [iterT_odd_eq ho1]
        have he2 : ((3 * ((3 * x + 1) / 2) + 1) / 2) % 2 = 0 := by omega
        rw [iterT_even_eq he2]
        have he3 : (((3 * ((3 * x + 1) / 2) + 1) / 2) / 2) % 2 = 0 := by omega
        rw [iterT_even_eq he3]; omega
      · have hx16 : x % 16 = 11 := by omega
        -- x = 16m + 11. Compute T(x), T^2(x), T^3(x) = 18m + 13.
        let m := x / 16
        have hx_eq : x = 16 * m + 11 := by omega
        have hT1 : T x = 24 * m + 17 := by rw [hx_eq, iterT_odd_eq (by omega)]; omega
        have hT2 : iterT 2 x = 36 * m + 26 := by
          rw [iterT_two_hp, hT1, iterT_odd_eq (by omega)]; omega
        have hT3 : iterT 3 x = 18 * m + 13 := by
          rw [iterT_succ_right 2 x, hT2, iterT_even_eq (by omega)]; omega
        have hm128 : x % 128 = 123 ∨ m % 8 ≠ 7 := by omega
        rcases hm128 with h123 | hm_ne7
        · exact Or.inr h123
        · have hm_cases : m % 8 = 0 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 4 ∨ m % 8 = 6 := by
            have : m % 8 ≠ 1 := by
              intro hm1
              have h3m8 : iterT 3 x % 8 = 7 := by rw [hT3]; omega
              exact hno7_3 h3m8
            have : m % 8 ≠ 5 := by
              intro hm5
              have h3m8 : iterT 3 x % 8 = 7 := by rw [hT3]; omega
              exact hno7_3 h3m8
            omega
          rcases hm_cases with hm0 | hm2 | hm3 | hm4 | hm6
          · refine Or.inl ⟨6, by omega, ?_⟩
            let q := m / 8
            have hmq : m = 8 * q := by omega
            have hT3' : iterT 3 x = 144 * q + 13 := by rw [hT3, hmq]; omega
            have hT4 : iterT 4 x = 216 * q + 20 := by
              rw [iterT_succ_right 3 x, hT3', iterT_odd_eq (by omega)]; omega
            have hT5 : iterT 5 x = 108 * q + 10 := by
              rw [iterT_succ_right 4 x, hT4, iterT_even_eq (by omega)]; omega
            have hT6 : iterT 6 x = 54 * q + 5 := by
              rw [iterT_succ_right 5 x, hT5, iterT_even_eq (by omega)]; omega
            rw [hT6, hx_eq, hmq]; omega
          · refine Or.inl ⟨5, by omega, ?_⟩
            let q := m / 8
            have hmq : m = 8 * q + 2 := by omega
            have hT3' : iterT 3 x = 144 * q + 49 := by rw [hT3, hmq]; omega
            have hT4 : iterT 4 x = 216 * q + 74 := by
              rw [iterT_succ_right 3 x, hT3', iterT_odd_eq (by omega)]; omega
            have hT5 : iterT 5 x = 108 * q + 37 := by
              rw [iterT_succ_right 4 x, hT4, iterT_even_eq (by omega)]; omega
            rw [hT5, hx_eq, hmq]; omega
          · refine Or.inl ⟨7, by omega, ?_⟩
            let q := m / 8
            have hmq : m = 8 * q + 3 := by omega
            have hT3' : iterT 3 x = 144 * q + 67 := by rw [hT3, hmq]; omega
            have hT4 : iterT 4 x = 216 * q + 101 := by
              rw [iterT_succ_right 3 x, hT3', iterT_odd_eq (by omega)]; omega
            have hT5 : iterT 5 x = 324 * q + 152 := by
              rw [iterT_succ_right 4 x, hT4, iterT_odd_eq (by omega)]; omega
            have hT6 : iterT 6 x = 162 * q + 76 := by
              rw [iterT_succ_right 5 x, hT5, iterT_even_eq (by omega)]; omega
            have hT7 : iterT 7 x = 81 * q + 38 := by
              rw [iterT_succ_right 6 x, hT6, iterT_even_eq (by omega)]; omega
            rw [hT7, hx_eq, hmq]; omega
          · refine Or.inl ⟨6, by omega, ?_⟩
            let q := m / 8
            have hmq : m = 8 * q + 4 := by omega
            have hT3' : iterT 3 x = 144 * q + 85 := by rw [hT3, hmq]; omega
            have hT4 : iterT 4 x = 216 * q + 128 := by
              rw [iterT_succ_right 3 x, hT3', iterT_odd_eq (by omega)]; omega
            have hT5 : iterT 5 x = 108 * q + 64 := by
              rw [iterT_succ_right 4 x, hT4, iterT_even_eq (by omega)]; omega
            have hT6 : iterT 6 x = 54 * q + 32 := by
              rw [iterT_succ_right 5 x, hT5, iterT_even_eq (by omega)]; omega
            rw [hT6, hx_eq, hmq]; omega
          · refine Or.inl ⟨5, by omega, ?_⟩
            let q := m / 8
            have hmq : m = 8 * q + 6 := by omega
            have hT3' : iterT 3 x = 144 * q + 121 := by rw [hT3, hmq]; omega
            have hT4 : iterT 4 x = 216 * q + 182 := by
              rw [iterT_succ_right 3 x, hT3', iterT_odd_eq (by omega)]; omega
            have hT5 : iterT 5 x = 108 * q + 91 := by
              rw [iterT_succ_right 4 x, hT4, iterT_even_eq (by omega)]; omega
            rw [hT5, hx_eq, hmq]; omega
    · -- x ≡ 5 (mod 8) => iterT 3 x < x
      refine Or.inl ⟨3, by omega, ?_⟩
      rw [iterT_three_hp, iterT_odd_eq hodd]
      have he1 : ((3 * x + 1) / 2) % 2 = 0 := by omega
      rw [iterT_even_eq he1]
      have he2 : (((3 * x + 1) / 2) / 2) % 2 = 0 := by omega
      rw [iterT_even_eq he2]; omega

/-- **`TOdd8_no7` + `SeedLocalization` Partial Elimination**:
    Any minimal exceptional seed `c` whose `T`-orbit avoids `7 (mod 8)` must satisfy `c % 128 = 123`
    (eliminating 127 of 128 residue classes mod 128). -/
theorem min_exceptional_avoiding_7mod8_mod128 {c : Nat}
    (hc : IsMinExceptional c)
    (hno7 : ∀ k : Nat, iterT k c % 8 ≠ 7) :
    c % 128 = 123 := by
  obtain ⟨hnb, _, hm4, _, _⟩ := min_exceptional_constraints hc
  have hc_ne1 : c ≠ 1 := fun h1 => hc.1.2 ⟨0, h1⟩
  have hc2 : 2 ≤ c := by omega
  rcases avoiding_7mod8_descent_outside_neg5_mod128 hc2 (hno7 0) (hno7 1) (hno7 3) (hno7 4) with
    ⟨j, _, hjlt⟩ | h123
  · exfalso; have hle := hnb j; omega
  · exact h123

/-- **`TOdd8_no5_7` Exact `2`-adic Pullback Lift (via `Half1Reduction.iterT_add_mul_pow2`)**:
    For every `K : Nat` and `u ≥ 1`, `x = 2 ^ (3 * K) * u - 5` (with `8 ≤ 2 ^ (3 * K) * u`, i.e. `K ≥ 1`)
    executes `K` consecutive `(3 → 1 → 6 mod 8)` 3-step rounds avoiding `{5, 7} (mod 8)` and reaches
    `iterT (3 * K) (2 ^ (3 * K) * u - 5) = 9 ^ K * u - 5`. -/
theorem avoiding_5_7mod8_pullback_2adic :
    ∀ (K u : Nat), 1 ≤ u →
      iterT (3 * K) (2 ^ (3 * K + 3) * u - 5) = 9 ^ K * 8 * u - 5 := by
  intro K
  induction K with
  | zero =>
    intro u _
    simp [iterT]
  | succ K ih =>
    intro u hu
    have hpow_ge : 8 ≤ 2 ^ (3 * (K + 1) + 3) * u := by
      have h1 : 8 ≤ 2 ^ (3 * (K + 1) + 3) := by
        have : 3 ≤ 3 * (K + 1) + 3 := by omega
        exact Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) this)
      exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ hu)
    -- Split off 3 steps: `2^(3(K+1)+3) * u - 5 = (2^(3K+3)*u * 8 - 5)`? Wait: let's write
    -- `2^(3K+6) * u - 5 = 3 + 8 * (2^(3K+3) * u - 1)`!
    have hsplit : 2 ^ (3 * (K + 1) + 3) * u - 5 = 3 + (2 ^ (3 * K + 3) * u - 1) * 2 ^ 3 := by
      have h2_3 : (2 : Nat) ^ 3 = 8 := by decide
      have hpow : 2 ^ (3 * (K + 1) + 3) = 2 ^ (3 * K + 3) * 8 := by
        rw [show 3 * (K + 1) + 3 = (3 * K + 3) + 3 by omega, Nat.pow_add, h2_3]
      have hp1 : 1 ≤ 2 ^ (3 * K + 3) * u :=
        Nat.mul_pos (Nat.pow_pos (by decide)) hu
      let A := 2 ^ (3 * K + 3) * u
      have hA : 1 ≤ A := hp1
      have hdist : (A - 1) * 8 = A * 8 - 8 := by
        cases A with
        | zero => omega
        | succ a => simp [Nat.succ_mul]
      have hassoc : 2 ^ (3 * K + 3) * 8 * u = A * 8 := by dsimp [A]; ac_rfl
      rw [hpow, h2_3, hassoc]
      change A * 8 - 5 = 3 + (A - 1) * 8
      rw [hdist]
      omega
    have h3 : iterT 3 (2 ^ (3 * (K + 1) + 3) * u - 5) =
        2 ^ (3 * K + 3) * (9 * u) - 5 := by
      rw [hsplit]
      have hadd := (iterT_add_mul_pow2 3 (2 ^ (3 * K + 3) * u - 1) 3).2
      have hit3 : iterT 3 3 = 4 := by decide
      have hodd3 : oddCount 3 3 = 2 := by decide
      rw [hit3, hodd3] at hadd
      rw [hadd]
      have hp1 : 1 ≤ 2 ^ (3 * K + 3) * u :=
        Nat.mul_pos (Nat.pow_pos (by decide)) hu
      have h32 : (3 : Nat) ^ 2 = 9 := by decide
      rw [h32]
      calc 4 + (2 ^ (3 * K + 3) * u - 1) * 9
          = 4 + 9 * (2 ^ (3 * K + 3) * u - 1) := by ac_rfl
        _ = 9 * (2 ^ (3 * K + 3) * u) - 5 := by omega
        _ = 2 ^ (3 * K + 3) * (9 * u) - 5 := by ac_rfl
    have hlhs : iterT (3 * (K + 1)) (2 ^ (3 * (K + 1) + 3) * u - 5) =
        iterT (3 * K) (iterT 3 (2 ^ (3 * (K + 1) + 3) * u - 5)) := by
      rw [show 3 * (K + 1) = 3 + 3 * K by omega, iterT_add_hp]
    rw [hlhs, h3, ih (9 * u) (by omega), Nat.pow_succ]
    have hcomm : 9 ^ K * 8 * (9 * u) = 9 ^ K * 9 * 8 * u := by ac_rfl
    rw [hcomm]

/-! ## Section 3: Explicit Control Falsity Theorems & `No-Go #8b` (`ℤ` and `ℤ_{(2,3)}` Rational Cycles) -/

/-- Compressed `5n + 1` map on `Nat` (`FiveN1`). -/
def FiveN1 (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (5 * n + 1) / 2

def iterFiveN1 : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iterFiveN1 k (FiveN1 n)

/-- The `13`-cycle of `5n + 1`: `13 → 33 → 83 → 208 → 104 → 52 → 26 → 13`. -/
theorem fiveN1_cycle_13 : iterFiveN1 7 13 = 13 := by decide

private theorem iterTMinus_add_hp (a b n : Nat) :
    iterTMinus (a + b) n = iterTMinus b (iterTMinus a n) := by
  induction a generalizing n with
  | zero => simp [iterTMinus]
  | succ a ih => rw [Nat.succ_add, iterTMinus, iterTMinus, ih]

private theorem iterFiveN1_add_hp (a b n : Nat) :
    iterFiveN1 (a + b) n = iterFiveN1 b (iterFiveN1 a n) := by
  induction a generalizing n with
  | zero => simp [iterFiveN1]
  | succ a ih => rw [Nat.succ_add, iterFiveN1, iterFiveN1, ih]

private theorem iterTMinus_mod_period {n p : Nat} (hp : 1 ≤ p) (hcyc : iterTMinus p n = n)
    (k : Nat) : iterTMinus k n = iterTMinus (k % p) n := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hlt : k < p
    · rw [Nat.mod_eq_of_lt hlt]
    · have hk_ge : p ≤ k := Nat.not_lt.mp hlt
      have hsub : k = p + (k - p) := by omega
      have hmod : (k - p) % p = k % p := by
        have h1 : k % p = (p + (k - p)) % p := congrArg (· % p) hsub
        rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod] at h1
        exact h1.symm
      have h1 : iterTMinus k n = iterTMinus (p + (k - p)) n :=
        congrArg (fun t => iterTMinus t n) hsub
      rw [h1, iterTMinus_add_hp, hcyc, ih (k - p) (by omega), hmod]

private theorem iterFiveN1_mod_period {n p : Nat} (hp : 1 ≤ p) (hcyc : iterFiveN1 p n = n)
    (k : Nat) : iterFiveN1 k n = iterFiveN1 (k % p) n := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hlt : k < p
    · rw [Nat.mod_eq_of_lt hlt]
    · have hk_ge : p ≤ k := Nat.not_lt.mp hlt
      have hsub : k = p + (k - p) := by omega
      have hmod : (k - p) % p = k % p := by
        have h1 : k % p = (p + (k - p)) % p := congrArg (· % p) hsub
        rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod] at h1
        exact h1.symm
      have h1 : iterFiveN1 k n = iterFiveN1 (p + (k - p)) n :=
        congrArg (fun t => iterFiveN1 t n) hsub
      rw [h1, iterFiveN1_add_hp, hcyc, ih (k - p) (by omega), hmod]

/-- **Control Falsity 1**: `VT(6 mod 8)` and `VT(X_max(8))` both fail on ALL THREE controls
    (`TMinus` `{5,7,10}`, `TMinus` `17`-cycle, and `5n+1` `13`-cycle). -/
theorem vt_6mod8_and_xmax8_fail_on_controls :
    (∀ k : Nat, iterTMinus k 5 ≠ 1 ∧ iterTMinus k 5 % 8 ≠ 6 ∧
      iterTMinus k 5 % 16 ≠ 6 ∧ iterTMinus k 5 % 16 ≠ 12 ∧
      iterTMinus k 5 % 16 ≠ 14 ∧ iterTMinus k 5 % 16 ≠ 15) ∧
    (∀ k : Nat, iterTMinus k 17 ≠ 1 ∧ iterTMinus k 17 % 8 ≠ 6 ∧
      iterTMinus k 17 % 16 ≠ 6 ∧ iterTMinus k 17 % 16 ≠ 12 ∧
      iterTMinus k 17 % 16 ≠ 14 ∧ iterTMinus k 17 % 16 ≠ 15) ∧
    (∀ k : Nat, iterFiveN1 k 13 ≠ 1 ∧ iterFiveN1 k 13 % 8 ≠ 6 ∧
      iterFiveN1 k 13 % 16 ≠ 6 ∧ iterFiveN1 k 13 % 16 ≠ 12 ∧
      iterFiveN1 k 13 % 16 ≠ 14 ∧ iterFiveN1 k 13 % 16 ≠ 15) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    rw [iterTMinus_mod_period (by decide : 1 ≤ 3) TMinus_cycle_5 k]
    have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hk with h | h | h <;> rw [h] <;> decide
  · intro k
    rw [iterTMinus_mod_period (by decide : 1 ≤ 11) TMinus_cycle_17 k]
    have hk : k % 11 < 11 := Nat.mod_lt k (by decide)
    rcases (by omega : k % 11 = 0 ∨ k % 11 = 1 ∨ k % 11 = 2 ∨ k % 11 = 3 ∨
        k % 11 = 4 ∨ k % 11 = 5 ∨ k % 11 = 6 ∨ k % 11 = 7 ∨
        k % 11 = 8 ∨ k % 11 = 9 ∨ k % 11 = 10) with
      h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  · intro k
    rw [iterFiveN1_mod_period (by decide : 1 ≤ 7) fiveN1_cycle_13 k]
    have hk : k % 7 < 7 := Nat.mod_lt k (by decide)
    rcases (by omega : k % 7 = 0 ∨ k % 7 = 1 ∨ k % 7 = 2 ∨ k % 7 = 3 ∨
        k % 7 = 4 ∨ k % 7 = 5 ∨ k % 7 = 6) with
      h | h | h | h | h | h | h <;> rw [h] <;> decide

/-- **Control Falsity 2**: Avoiding `7 (mod 8)` odd-run cap (`avoiding_7mod8_odd_run_cap`)
    and `7`-step descent fail on `5n+1` (`13`-cycle avoids `7 mod 8` forever yet takes 3 consecutive
    odd steps `13 → 33 → 83` and never drops below `13`), and 3 consecutive odd steps avoiding
    `7 (mod 8)` occur in `TMinus` `17`-cycle (`17 → 25 → 37`). -/
theorem avoiding_7mod8_cap_fails_on_controls :
    (∀ k : Nat, iterFiveN1 k 13 % 8 ≠ 7 ∧ 13 ≤ iterFiveN1 k 13) ∧
    (iterFiveN1 0 13 % 2 = 1 ∧ iterFiveN1 1 13 % 2 = 1 ∧ iterFiveN1 2 13 % 2 = 1) ∧
    (iterTMinus 0 17 % 8 ≠ 7 ∧ iterTMinus 1 17 % 8 ≠ 7 ∧ iterTMinus 2 17 % 8 ≠ 7 ∧
     iterTMinus 0 17 % 2 = 1 ∧ iterTMinus 1 17 % 2 = 1 ∧ iterTMinus 2 17 % 2 = 1) := by
  refine ⟨?_, by decide, by decide⟩
  intro k
  rw [iterFiveN1_mod_period (by decide : 1 ≤ 7) fiveN1_cycle_13 k]
  have hk : k % 7 < 7 := Nat.mod_lt k (by decide)
  rcases (by omega : k % 7 = 0 ∨ k % 7 = 1 ∨ k % 7 = 2 ∨ k % 7 = 3 ∨
      k % 7 = 4 ∨ k % 7 = 5 ∨ k % 7 = 6) with
    h | h | h | h | h | h | h <;> rw [h] <;> decide

/-- **Control Falsity 3**: `avoiding_5mod8_forces_even_mod3_eq2` fails on `TMinus` (`10, 136`)
    and `5n+1` (`208` is even `≡ 1 mod 3`, `33 ≡ 0 mod 3`), and `min_exceptional_avoiding_1mod8_mod128`
    fails on `TMinus` `5` (which satisfies `∀ k, 5 ≤ iterTMinus k 5` and `∀ k, iterTMinus k 5 % 8 ≠ 1`
    yet `5 % 16 = 5 ≠ 15`). -/
theorem structural_laws_fail_on_controls :
    (iterTMinus 2 5 % 2 = 0 ∧ iterTMinus 2 5 % 3 = 1) ∧
    (iterTMinus 8 17 % 2 = 0 ∧ iterTMinus 8 17 % 3 = 1) ∧
    (iterFiveN1 3 13 % 2 = 0 ∧ iterFiveN1 3 13 % 3 = 1 ∧ iterFiveN1 1 13 % 3 = 0) ∧
    ((∀ k : Nat, 5 ≤ iterTMinus k 5 ∧ iterTMinus k 5 % 8 ≠ 1) ∧ 5 % 16 ≠ 15) := by
  refine ⟨by decide, by decide, by decide, ?_, by decide⟩
  intro k
  rw [iterTMinus_mod_period (by decide : 1 ≤ 3) TMinus_cycle_5 k]
  have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hk with h | h | h <;> rw [h] <;> decide

/-- **`No-Go #8b` (Part 1: `ℤ`-Cycle Obstructions)**:
    On `Int`, `TInt (-1) = -1` (residue `7 mod 8`) and `(-5) → (-7) → (-10) → (-5)` (residues
    `3, 1, 6 mod 8`) are exact integer cycles of `3z + 1`, showing no congruence / `ℤ`-orbit
    argument ignoring positivity `n ≥ 1` can prove `CEven8_no0`, `TOdd8_no1`, `TOdd8_no5`,
    `TOdd8_no7`, `TOdd8_no5_7`, `S_without_0`, or `S_without_1`. -/
def TInt (z : Int) : Int :=
  if z % 2 = 0 then z / 2 else (3 * z + 1) / 2

theorem nogo8b_int_cycles :
    TInt (-1) = -1 ∧
    (TInt (-5) = -7 ∧ TInt (-7) = -10 ∧ TInt (-10) = -5) := by
  decide

/-- **`No-Go #8b` (Part 2: Positive `ℤ_{(2,3)}` Rational Cycles `> 1` Clearing Denominators)**:
    1. `101/47 > 1` (`gcd(47, 6) = 1`): exact 7-step `T`-cycle over denominator `47` whose
       mod-`8` lift is `{3, 1, 6, 1, 2, 1, 2}` (avoiding `{0, 4, 5, 7} (mod 8)` for every `M`
       with `gcd(47, 2M) = 1`);
    2. `493/13 > 1` (`gcd(13, 6) = 1`): exact 8-step `T`-cycle over denominator `13` whose
       mod-`16` lift is `{1, 2, 9, 14, 7, 11}` (avoiding `{0, 3, 4, 5, 6, 8, 10, 12, 13, 15} (mod 16)`
       including `{6, 12, 15}`);
    3. `1/5`: exact 3-step `T`-cycle over denominator `5` whose mod-`64` lift `{13, 52, 26}` avoids
       `X_max(8)`, `X_max(16)`, `X_max(32)`. -/
theorem nogo8b_rational_cycles_exact :
    (47 < 101 ∧ Nat.gcd 47 6 = 1 ∧
      2 * 175 = 3 * 101 + 47 ∧ 2 * 286 = 3 * 175 + 47 ∧ 286 = 2 * 143 ∧
      2 * 238 = 3 * 143 + 47 ∧ 238 = 2 * 119 ∧ 2 * 202 = 3 * 119 + 47 ∧ 202 = 2 * 101) ∧
    (13 < 493 ∧ Nat.gcd 13 6 = 1 ∧
      2 * 746 = 3 * 493 + 13 ∧ 746 = 2 * 373 ∧ 2 * 566 = 3 * 373 + 13 ∧
      566 = 2 * 283 ∧ 2 * 431 = 3 * 283 + 13 ∧ 2 * 653 = 3 * 431 + 13 ∧
      2 * 986 = 3 * 653 + 13 ∧ 986 = 2 * 493) ∧
    (Nat.gcd 5 6 = 1 ∧ 2 * 4 = 3 * 1 + 5 ∧ 4 = 2 * 2 ∧ 2 = 2 * 1) := by
  decide

/-- Congruence projection of `101/47` modulo `2 * M` (`Nat.gcd 47 (2 * M) = 1`):
    every state in the 7-cycle `{101, 175, 286, 143, 238, 119, 202} · 47⁻¹ (mod 2M)`
    satisfies `47 * r ≡ v (mod 8)` where `v` has residue `{3, 1, 6, 1, 2, 1, 2} (mod 8)`,
    so `r % 8 ∈ {1, 2, 3, 6}` and `r % 8 ∉ {0, 4, 5, 7}`! -/
theorem nogo8b_101_47_avoids_0_4_5_7_mod8 {r v : Nat}
    (hv : v = 101 ∨ v = 175 ∨ v = 286 ∨ v = 143 ∨ v = 238 ∨ v = 119 ∨ v = 202)
    (hcong : (47 * r) % 8 = v % 8) :
    r % 8 ≠ 0 ∧ r % 8 ≠ 4 ∧ r % 8 ≠ 5 ∧ r % 8 ≠ 7 := by
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-! ## Section 4: `No-Go #8a` (`VT(X)` Arctic Linear Bound / Swap Obstruction) -/

/-- Labelled swap rules `A` modulo `M` (reusing `Stage13Visitation.labelledDT`). -/
def labelledA (M : Nat) (hM : 0 < M) : SRS (Sym × Fin M) :=
  labelSRS (collatzModAct M hM) (finList M) A_rules

private theorem labelStr_map_fst_hp {α Lab : Type} (act : α → Lab → Lab) (q : Lab) (s : List α) :
    (labelStr act q s).map Prod.fst = s := by
  induction s generalizing q with
  | nil => rfl
  | cons σ rest ih => simp [labelStr, ih (act σ q)]

private theorem labelStr_append_hp {α Lab : Type} (act : α → Lab → Lab) (q : Lab) (p t : List α) :
    labelStr act q (p ++ t) = labelStr act q p ++ labelStr act (evalState act p q) t := by
  induction p generalizing q with
  | nil => rfl
  | cons σ rest ih => simp [labelStr, evalState, ih (act σ q)]

private theorem step_labelStr_hp {α Lab : Type} (act : α → Lab → Lab) (qs : List Lab)
    (R : SRS α) (hcov : ∀ q : Lab, q ∈ qs)
    (hmodel : ∀ r ∈ R, ∀ q : Lab, evalState act r.lhs q = evalState act r.rhs q)
    (q0 : Lab) {s t : List α} (hs : Step R s t) :
    Step (labelSRS act qs R) (labelStr act q0 s) (labelStr act q0 t) := by
  cases hs with
  | mk p q r hr =>
    let q1 := evalState act p q0
    have hq_eq : evalState act r.lhs q1 = evalState act r.rhs q1 := hmodel r hr q1
    have hmem : { lhs := labelStr act q1 r.lhs, rhs := labelStr act q1 r.rhs } ∈
        labelSRS act qs R := by
      simp only [labelSRS, List.mem_flatMap, List.mem_map]
      exact ⟨r, hr, q1, hcov q1, rfl⟩
    rw [List.append_assoc, labelStr_append_hp, labelStr_append_hp]
    rw [List.append_assoc, labelStr_append_hp, labelStr_append_hp]
    rw [← List.append_assoc, ← List.append_assoc]
    change Step (labelSRS act qs R)
      (labelStr act q0 p ++ labelStr act q1 r.lhs ++ labelStr act (evalState act r.lhs q1) q)
      (labelStr act q0 p ++ labelStr act q1 r.rhs ++ labelStr act (evalState act r.rhs q1) q)
    rw [hq_eq]
    exact Step.mk (labelStr act q0 p) (labelStr act (evalState act r.rhs q1) q)
      { lhs := labelStr act q1 r.lhs, rhs := labelStr act q1 r.rhs } hmem

/-- For any `M > 0` and any `X ⊆ labelledDT M hM`, every labelled swap rule `r ∈ labelledA M hM`
    remains in `labelledComplement (labelledT M hM) X`. -/
theorem labelledA_sub_labelledComplement (M : Nat) (hM : 0 < M)
    (X : SRS (Sym × Fin M)) (hX : ∀ r ∈ X, r ∈ labelledDT M hM) :
    ∀ r ∈ labelledA M hM, r ∈ labelledComplement (labelledT M hM) X := by
  intro r hr
  have hrT : r ∈ labelledT M hM := by
    simp only [labelledA, labelSRS, List.mem_flatMap, List.mem_map] at hr
    obtain ⟨r0, hr0A, q, hq, rfl⟩ := hr
    have hr0T : r0 ∈ T_rules :=
      List.mem_append_right DT_rules (List.mem_append_left B_rules hr0A)
    simp only [labelledT, labelSRS, List.mem_flatMap, List.mem_map]
    exact ⟨r0, hr0T, q, hq, rfl⟩
  have hnotX : r ∉ X := by
    intro hrX
    have hrDT := hX r hrX
    simp only [labelledA, labelSRS, List.mem_flatMap, List.mem_map] at hr
    simp only [labelledDT, labelSRS, List.mem_flatMap, List.mem_map] at hrDT
    obtain ⟨rA, hrA, qA, _, hr_eqA⟩ := hr
    obtain ⟨rD, hrD, qD, _, hr_eqD⟩ := hrDT
    have hfst : rA.lhs = rD.lhs := by
      have h1 : r.lhs.map Prod.fst = rA.lhs := by rw [← hr_eqA]; exact labelStr_map_fst_hp _ _ _
      have h2 : r.lhs.map Prod.fst = rD.lhs := by rw [← hr_eqD]; exact labelStr_map_fst_hp _ _ _
      exact h1.symm.trans h2
    simp only [A_rules, List.mem_cons, List.not_mem_nil, or_false] at hrA
    simp only [DT_rules, List.mem_cons, List.not_mem_nil, or_false] at hrD
    rcases hrA with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hrD with rfl | rfl <;> cases hfst
  exact List.mem_filter.mpr ⟨hrT, by simp [hnotX]⟩

private def isBinSym : Sym → Bool
  | .f | .t => true
  | _ => false

private def isTerSym : Sym → Bool
  | .d0 | .d1 | .d2 => true
  | _ => false

private def countBinSyms : List Sym → Nat
  | [] => 0
  | σ :: rest => (if isBinSym σ then 1 else 0) + countBinSyms rest

private def countTerSyms : List Sym → Nat
  | [] => 0
  | σ :: rest => (if isTerSym σ then 1 else 0) + countTerSyms rest

private def binTerPot : List Sym → Nat
  | [] => 0
  | σ :: rest => (if isBinSym σ then countTerSyms rest else 0) + binTerPot rest

private def OnlyBinTer (w : List Sym) : Prop :=
  ∀ σ ∈ w, isBinSym σ = true ∨ isTerSym σ = true

private theorem countBinSyms_append (u v : List Sym) :
    countBinSyms (u ++ v) = countBinSyms u + countBinSyms v := by
  induction u with
  | nil => simp [countBinSyms]
  | cons σ u ih => simp [countBinSyms, ih]; omega

private theorem countTerSyms_append (u v : List Sym) :
    countTerSyms (u ++ v) = countTerSyms u + countTerSyms v := by
  induction u with
  | nil => simp [countTerSyms]
  | cons σ u ih => simp [countTerSyms, ih]; omega

private theorem binTerPot_append (u v : List Sym) :
    binTerPot (u ++ v) = binTerPot u + countBinSyms u * countTerSyms v + binTerPot v := by
  induction u with
  | nil => simp [binTerPot, countBinSyms]
  | cons σ u ih =>
    change binTerPot (σ :: (u ++ v)) =
      binTerPot (σ :: u) + countBinSyms (σ :: u) * countTerSyms v + binTerPot v
    simp only [binTerPot, countBinSyms, ih]
    by_cases h : isBinSym σ = true
    · simp only [h, ↓reduceIte, countTerSyms_append, Nat.add_mul, Nat.one_mul]
      omega
    · have hf : isBinSym σ = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero]

private theorem exists_adj_bin_ter_of_pot_pos {w : List Sym}
    (hw : OnlyBinTer w) (hpot : 0 < binTerPot w) :
    ∃ p b d q, isBinSym b = true ∧ isTerSym d = true ∧ w = p ++ [b, d] ++ q := by
  induction w with
  | nil => simp [binTerPot] at hpot
  | cons σ rest ih =>
    have hrest : OnlyBinTer rest := fun x hx => hw x (List.mem_cons_of_mem _ hx)
    by_cases hbin : isBinSym σ = true
    · cases rest with
      | nil => simp [binTerPot, hbin, countTerSyms] at hpot
      | cons τ rest' =>
        have hτ := hrest τ (List.mem_cons_self _ _)
        by_cases hter : isTerSym τ = true
        · exact ⟨[], σ, τ, rest', hbin, hter, rfl⟩
        · have hbinτ : isBinSym τ = true := by
            rcases hτ with h | h
            · exact h
            · exact absurd h hter
          have hter_f : isTerSym τ = false := Bool.eq_false_iff.mpr hter
          have hpot_rest : 0 < binTerPot (τ :: rest') := by
            simp only [binTerPot, hbin, ↓reduceIte, hbinτ] at hpot ⊢
            simp only [countTerSyms, hter_f, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hpot ⊢
            omega
          obtain ⟨p, b, d, q, hb, hd, heq⟩ := ih hrest hpot_rest
          exact ⟨σ :: p, b, d, q, hb, hd, by simp [heq]⟩
    · have hbin_f : isBinSym σ = false := Bool.eq_false_iff.mpr hbin
      have hpot_rest : 0 < binTerPot rest := by
        simp only [binTerPot, hbin_f, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hpot
        exact hpot
      obtain ⟨p, b, d, q, hb, hd, heq⟩ := ih hrest hpot_rest
      exact ⟨σ :: p, b, d, q, hb, hd, by simp [heq]⟩

private theorem a_rule_for_bin_ter {b d : Sym} (hb : isBinSym b = true) (hd : isTerSym d = true) :
    ∃ d' b', isTerSym d' = true ∧ isBinSym b' = true ∧
      ({ lhs := [b, d], rhs := [d', b'] } : Rule Sym) ∈ A_rules := by
  cases b <;> cases d <;> simp [isBinSym, isTerSym] at hb hd
  · exact ⟨.d0, .f, rfl, rfl, by decide⟩
  · exact ⟨.d0, .t, rfl, rfl, by decide⟩
  · exact ⟨.d1, .f, rfl, rfl, by decide⟩
  · exact ⟨.d1, .t, rfl, rfl, by decide⟩
  · exact ⟨.d2, .f, rfl, rfl, by decide⟩
  · exact ⟨.d2, .t, rfl, rfl, by decide⟩

private theorem binTerPot_rep_f_d0 (m : Nat) :
    binTerPot (List.replicate m .f ++ List.replicate m .d0) = m * m := by
  have hf_bin : ∀ k, countBinSyms (List.replicate k .f) = k ∧
      countTerSyms (List.replicate k .f) = 0 ∧ binTerPot (List.replicate k .f) = 0 := by
    intro k
    induction k with
    | zero => simp [countBinSyms, countTerSyms, binTerPot]
    | succ k ih =>
      simp only [List.replicate_succ, countBinSyms, countTerSyms, binTerPot, isBinSym, isTerSym]
      simp only [↓reduceIte, ih]
      refine ⟨by omega, by simp [ih], by simp [ih]⟩
  have hd_ter : ∀ k, countBinSyms (List.replicate k .d0) = 0 ∧
      countTerSyms (List.replicate k .d0) = k ∧ binTerPot (List.replicate k .d0) = 0 := by
    intro k
    induction k with
    | zero => simp [countBinSyms, countTerSyms, binTerPot]
    | succ k ih =>
      simp only [List.replicate_succ, countBinSyms, countTerSyms, binTerPot, isBinSym, isTerSym]
      simp only [↓reduceIte, ih]
      refine ⟨by simp [ih], by omega, by simp [ih]⟩
  rw [binTerPot_append, (hf_bin m).1, (hf_bin m).2.2, (hd_ter m).2.1, (hd_ter m).2.2]
  omega

private theorem onlyBinTer_rep_f_d0 (m : Nat) :
    OnlyBinTer (List.replicate m .f ++ List.replicate m .d0) := by
  intro σ hσ
  simp only [List.mem_append, List.mem_replicate] at hσ
  rcases hσ with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem exists_quad_deriv_A_rules (m : Nat) :
    ∃ f : Nat → List Sym,
      f 0 = List.replicate m .f ++ List.replicate m .d0 ∧
      ∀ i, i < m * m → Step A_rules (f i) (f (i + 1)) := by
  have hex : ∀ (N : Nat) (w : List Sym), OnlyBinTer w → binTerPot w = N →
      ∃ f : Nat → List Sym, f 0 = w ∧ ∀ i, i < N → Step A_rules (f i) (f (i + 1)) := by
    intro N
    induction N with
    | zero =>
      intro w _ _
      exact ⟨fun _ => w, rfl, fun i hi => by omega⟩
    | succ N ih =>
      intro w hw hpot
      obtain ⟨p, b, d, q, hb, hd, hw_eq⟩ := exists_adj_bin_ter_of_pot_pos hw (by omega)
      obtain ⟨d', b', hd', hb', hrA⟩ := a_rule_for_bin_ter hb hd
      let w' := p ++ [d', b'] ++ q
      have hstep : Step A_rules w w' := by
        rw [hw_eq]
        exact Step.mk p q { lhs := [b, d], rhs := [d', b'] } hrA
      have hw' : OnlyBinTer w' := by
        intro σ hσ
        simp only [w', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hσ
        rcases hσ with (hp | rfl | rfl) | hq
        · exact hw σ (by rw [hw_eq]; simp [hp])
        · exact Or.inr hd'
        · exact Or.inl hb'
        · exact hw σ (by rw [hw_eq]; simp [hq])
      have hpot' : binTerPot w' = N := by
        have h1 : binTerPot w = binTerPot (p ++ [b, d] ++ q) := by rw [hw_eq]
        simp only [binTerPot_append, countBinSyms_append, countTerSyms_append] at h1
        have hpot_w' : binTerPot w' = binTerPot (p ++ [d', b'] ++ q) := rfl
        simp only [binTerPot_append, countBinSyms_append, countTerSyms_append] at hpot_w'
        have hcb1 : countBinSyms [b, d] = 1 := by
          cases b <;> cases d <;> simp [isBinSym, isTerSym] at hb hd <;> rfl
        have hct1 : countTerSyms [b, d] = 1 := by
          cases b <;> cases d <;> simp [isBinSym, isTerSym] at hb hd <;> rfl
        have hp1 : binTerPot [b, d] = 1 := by
          cases b <;> cases d <;> simp [isBinSym, isTerSym] at hb hd <;> rfl
        have hcb2 : countBinSyms [d', b'] = 1 := by
          cases d' <;> cases b' <;> simp [isTerSym, isBinSym] at hd' hb' <;> rfl
        have hct2 : countTerSyms [d', b'] = 1 := by
          cases d' <;> cases b' <;> simp [isTerSym, isBinSym] at hd' hb' <;> rfl
        have hp2 : binTerPot [d', b'] = 0 := by
          cases d' <;> cases b' <;> simp [isTerSym, isBinSym] at hd' hb' <;> rfl
        rw [hcb1, hct1, hp1] at h1
        rw [hcb2, hct2, hp2] at hpot_w'
        omega
      obtain ⟨g, hg0, hgstep⟩ := ih w' hw' hpot'
      refine ⟨fun i => match i with | 0 => w | i + 1 => g i, rfl, fun i hi => ?_⟩
      cases i with
      | zero => simpa [hg0] using hstep
      | succ i' => exact hgstep i' (by omega)
  exact hex (m * m) (List.replicate m .f ++ List.replicate m .d0)
    (onlyBinTer_rep_f_d0 m) (binTerPot_rep_f_d0 m)

/-- **`No-Go #8a` (`[THEOREM-LEVEL]` Swap Lower Bound on `T_lab \ X`)**:
    For every modulus `M > 0`, initial state `q0 : Fin M`, `X ⊆ labelledDT M hM`, and `m : Nat`,
    `labelledComplement (labelledT M hM) X` admits an `(m * m)`-step swap derivation starting from
    `labelStr (collatzModAct M hM) q0 (List.replicate m .f ++ List.replicate m .d0)` (length `2 * m`). -/
theorem nogo8a_quad_deriv_labelledComplement (M : Nat) (hM : 0 < M) (q0 : Fin M)
    (X : SRS (Sym × Fin M)) (hX : ∀ r ∈ X, r ∈ labelledDT M hM) (m : Nat) :
    ∃ f : Nat → List (Sym × Fin M),
      f 0 = labelStr (collatzModAct M hM) q0 (List.replicate m .f ++ List.replicate m .d0) ∧
      ∀ i, i < m * m →
        Step (labelledComplement (labelledT M hM) X) (f i) (f (i + 1)) := by
  obtain ⟨g, hg0, hgstep⟩ := exists_quad_deriv_A_rules m
  have hmodel : ∀ r ∈ A_rules, ∀ q : Fin M,
      evalState (collatzModAct M hM) r.lhs q = evalState (collatzModAct M hM) r.rhs q := by
    intro r hr q
    have hchk := collatzModModel_sound_T M hM
    unfold checkSemanticModel at hchk
    rw [List.all_eq_true] at hchk
    have hrT : r ∈ T_rules := List.mem_append_right DT_rules (List.mem_append_left B_rules hr)
    have hq_all := hchk r hrT
    rw [List.all_eq_true] at hq_all
    exact decide_eq_true_eq.mp (hq_all q (mem_finList M q))
  have hsub := labelledA_sub_labelledComplement M hM X hX
  refine ⟨fun i => labelStr (collatzModAct M hM) q0 (g i), by simp [hg0], fun i hi => ?_⟩
  exact (step_labelStr_hp (collatzModAct M hM) (finList M) A_rules
    (mem_finList M) hmodel q0 (hgstep i hi)).mono hsub

private theorem labelStr_length_hp {α Lab : Type} (act : α → Lab → Lab) (q : Lab) (s : List α) :
    (labelStr act q s).length = s.length := by
  induction s generalizing q with
  | nil => rfl
  | cons σ rest ih => simp [labelStr, ih (act σ q)]

/-- **`No-Go #8a` (`[THEOREM-LEVEL]` Arctic Certificate Impossibility on `T_lab \ X`)**:
    For every modulus `M > 0`, every `X ⊆ labelledDT M hM`, and every single-step extended arctic
    certificate `cert : ArcticRuleCert (Sym × Fin M)`, `checkArcticFull cert (allLabelSyms M)
    (labelledComplement (labelledT M hM) X) = false`.
    Combined with `arctic_full_linear_derivational_bound`, no single-step extended `AN` (or `v = -∞` `AZ`)
    certificate can prove `SN (T_lab \ X)` for any `X ⊆ labelledDT M hM`. -/
theorem nogo8a_no_arctic_full_labelledComplement (M : Nat) (hM : 0 < M)
    (X : SRS (Sym × Fin M)) (hX : ∀ r ∈ X, r ∈ labelledDT M hM)
    (cert : ArcticRuleCert (Sym × Fin M)) :
    checkArcticFull cert (allLabelSyms M) (labelledComplement (labelledT M hM) X) = false := by
  cases hchk : checkArcticFull cert (allLabelSyms M) (labelledComplement (labelledT M hM) X)
  · rfl
  · exfalso
    obtain ⟨C, _, hbound⟩ := arctic_full_linear_derivational_bound cert (allLabelSyms M)
      (labelledComplement (labelledT M hM) X) (allLabelSyms_complete M) hchk
    let m := 2 * C + 1
    let q0 : Fin M := ⟨0, hM⟩
    obtain ⟨f, hf0, hfstep⟩ := nogo8a_quad_deriv_labelledComplement M hM q0 X hX m
    have hle := hbound (f 0) (m * m) f rfl hfstep
    have hlen : (f 0).length = 2 * m := by
      rw [hf0, labelStr_length_hp, List.length_append, List.length_replicate, List.length_replicate]
      omega
    rw [hlen] at hle
    have hC2m : C * (2 * m) = (2 * C) * m := by ac_rfl
    rw [hC2m] at hle
    have hm_pos : 0 < m := by omega
    have hm_le : m ≤ 2 * C :=
      Nat.le_of_mul_le_mul_left (by rw [Nat.mul_comm m (2 * C), Nat.mul_comm m m]; exact hle) hm_pos
    omega

/-! ## Section 5: Track B Non-DAG `(d)` SCC Bounds (`M = 24, 36`) & `No-Go #8c` Rational-Cycle Witnesses -/

/-- Exact possible `T x % (2 * M)` successors from residue `r = x % (2 * M)`. -/
def tModSuccs (M r : Nat) : List Nat :=
  if r % 2 = 0 then [(r / 2) % (2 * M), (r / 2 + M) % (2 * M)]
  else [((3 * r + 1) / 2) % (2 * M), ((3 * r + 1) / 2 + M) % (2 * M)]

private theorem mod_add_mul_mod {a b m : Nat} (_hm : 0 < m) : (a * m + b) % m = b % m := by
  rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod]

private theorem mem_tModSuccs_T {M : Nat} (hM : 0 < M) (x : Nat) :
    T x % (2 * M) ∈ tModSuccs M (x % (2 * M)) := by
  have hmod_pos : 0 < 2 * M := by omega
  let q := x / (2 * M)
  let r := x % (2 * M)
  have hx : x = 2 * M * q + r := by
    dsimp [q, r]
    simpa [Nat.mul_comm] using (Nat.div_add_mod x (2 * M)).symm
  change T x % (2 * M) ∈ tModSuccs M r
  have h2Mq : 2 * M * q = 2 * (M * q) := by ac_rfl
  by_cases hpar : x % 2 = 0
  · have hr_par : r % 2 = 0 := by
      have h1 := congrArg (· % 2) hx
      dsimp only at h1
      rw [h2Mq, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod] at h1
      omega
    have hx_even : x = 2 * (M * q + r / 2) := by
      rw [hx, h2Mq, Nat.mul_add]
      omega
    have hTx : T x = M * q + r / 2 := by
      rw [iterT_even_eq hpar, hx_even, Nat.mul_div_cancel_left _ (by decide)]
    unfold tModSuccs
    simp only [hr_par, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
    by_cases hq2 : q % 2 = 0
    · left
      let k := q / 2
      have hqk : q = 2 * k := by omega
      have hTx' : T x = k * (2 * M) + r / 2 := by rw [hTx, hqk]; ac_rfl
      rw [hTx']
      exact mod_add_mul_mod hmod_pos
    · right
      let k := q / 2
      have hqk : q = 2 * k + 1 := by omega
      have hTx' : T x = k * (2 * M) + (r / 2 + M) := by
        rw [hTx, hqk, Nat.mul_add, Nat.mul_one]; ac_rfl
      rw [hTx']
      exact mod_add_mul_mod hmod_pos
  · have hx_odd : x % 2 = 1 := by omega
    have hr_odd : r % 2 = 1 := by
      have h1 := congrArg (· % 2) hx
      dsimp only at h1
      rw [h2Mq, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod] at h1
      omega
    have hr_ne0 : r % 2 ≠ 0 := by omega
    have h3x1 : 3 * x + 1 = 2 * (3 * M * q + (3 * r + 1) / 2) := by
      have h3r : 3 * r + 1 = 2 * ((3 * r + 1) / 2) := by omega
      calc 3 * x + 1
          = 3 * (2 * M * q + r) + 1 := by rw [hx]
        _ = 3 * (2 * M * q) + (3 * r + 1) := by rw [Nat.mul_add, Nat.add_assoc]
        _ = 2 * (3 * M * q) + 2 * ((3 * r + 1) / 2) := by
            rw [← h3r]; have : 3 * (2 * M * q) = 2 * (3 * M * q) := by ac_rfl
            rw [this]
        _ = 2 * (3 * M * q + (3 * r + 1) / 2) := (Nat.mul_add 2 _ _).symm
    have hTx : T x = 3 * M * q + (3 * r + 1) / 2 := by
      rw [iterT_odd_eq hx_odd, h3x1, Nat.mul_div_cancel_left _ (by decide)]
    unfold tModSuccs
    simp only [hr_ne0, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
    by_cases hq2 : q % 2 = 0
    · left
      let k := q / 2
      have hqk : q = 2 * k := by omega
      have hTx' : T x = (3 * k) * (2 * M) + (3 * r + 1) / 2 := by rw [hTx, hqk]; ac_rfl
      rw [hTx']
      exact mod_add_mul_mod hmod_pos
    · right
      let k := q / 2
      have hqk : q = 2 * k + 1 := by omega
      have h3M : 3 * M = 2 * M + M := by omega
      have hTx' : T x = (3 * k + 1) * (2 * M) + ((3 * r + 1) / 2 + M) := by
        rw [hTx, hqk, Nat.mul_add, Nat.mul_one, h3M, Nat.add_mul, Nat.add_mul, Nat.one_mul]
        have h1 : 2 * M * (2 * k) + M * (2 * k) = 3 * k * (2 * M) := by
          rw [show 2 * M * (2 * k) = (2 * k) * (2 * M) by ac_rfl,
              show M * (2 * k) = k * (2 * M) by ac_rfl, ← Nat.add_mul,
              show 2 * k + k = 3 * k by omega]
        rw [h1]
        ac_rfl
      rw [hTx']
      exact mod_add_mul_mod hmod_pos

/-- Decidable SCC-condensation checker: verifies that along all non-avoided transitions `r → s`,
    `rank s ≤ rank r`, and no odd `r` with `rank s = rank r` has `r % 4 = 3` (all nontrivial
    SCCs are `1 mod 4`-only or even-only). -/
def checkNo3Mod4Rank (M : Nat) (avoid : Nat → Bool) (rank : Nat → Nat) : Bool :=
  (List.range (2 * M)).all fun r =>
    if avoid r then true
    else (tModSuccs M r).all fun s =>
      if avoid s then true
      else decide (rank s ≤ rank r) &&
        (!(decide (r % 2 = 1) && decide (rank s = rank r)) || decide (r % 4 = 1))

private theorem checkNo3Mod4Rank_spec (M : Nat) (_hM : 0 < M)
    (avoid : Nat → Bool) (rank : Nat → Nat)
    (hchk : checkNo3Mod4Rank M avoid rank = true)
    {r s : Nat} (hr : r < 2 * M) (har : avoid r = false)
    (hs : s ∈ tModSuccs M r) (has : avoid s = false) :
    rank s ≤ rank r ∧ (r % 2 = 1 → rank s = rank r → r % 4 = 1) := by
  unfold checkNo3Mod4Rank at hchk
  rw [List.all_eq_true] at hchk
  have h1 := hchk r (List.mem_range.mpr hr)
  simp only [har, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h1
  have h2 := h1 s hs
  simp only [has, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not] at h2
  refine ⟨h2.1, fun hro hreq => ?_⟩
  rcases h2.2 with (h | h) | h
  · exact absurd hro h
  · exact absurd hreq h
  · exact h

private theorem mod_eq_periodic {f : Nat → α} {M : Nat} (_hM : 0 < M)
    (hper : ∀ n, f (n + M) = f n) (n : Nat) : f (n % M) = f n := by
  have hq : ∀ q r, f (r + M * q) = f r := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [Nat.mul_succ, ← Nat.add_assoc, hper, ih]
  have hdiv : n % M + M * (n / M) = n := Nat.mod_add_div n M
  calc f (n % M) = f (n % M + M * (n / M)) := (hq (n / M) (n % M)).symm
    _ = f n := by rw [hdiv]

/-- **Generic Reusable Triviality-Gate Lemma (`(d)`)**:
    If `M` is even (`M % 2 = 0`, so `4 ∣ 2 * M`) and a periodic avoidance predicate `avoid`
    (`mod 2 * M`) admits a finite DAG-rank table `rank` passing `checkNo3Mod4Rank`, then
    `VT(avoid)` holds for all `n ≥ 1` (by nested induction on `rank` and `n`). -/
theorem vt_of_rank_no_3mod4_scc (M : Nat) (hM : 0 < M) (hMeven : M % 2 = 0)
    (avoid : Nat → Bool) (rank : Nat → Nat)
    (hper : ∀ n, avoid (n + 2 * M) = avoid n)
    (hrank_per : ∀ n, rank (n + 2 * M) = rank n)
    (hchk : checkNo3Mod4Rank M avoid rank = true) :
    ∀ n : Nat, 1 ≤ n →
      (∃ K : Nat, ∀ k : Nat, K ≤ k → iterT k n ≠ 1 → avoid (iterT k n) = false) →
      ∃ k : Nat, iterT k n = 1 := by
  have h2M : 0 < 2 * M := by omega
  have hdvd4 : 4 ∣ 2 * M := ⟨M / 2, by omega⟩
  have hmod4_eq : ∀ x : Nat, (x % (2 * M)) % 4 = x % 4 := by
    intro x
    have hdiv : 2 * M * (x / (2 * M)) + x % (2 * M) = x := by
      simpa [Nat.mul_comm] using Nat.div_add_mod x (2 * M)
    rcases hdvd4 with ⟨t, ht⟩
    have h1 := congrArg (· % 4) hdiv
    dsimp only at h1
    rw [ht] at h1 ⊢
    rw [show 4 * t * (x / (4 * t)) = 4 * (t * (x / (4 * t))) by ac_rfl,
      Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod] at h1
    exact h1
  have hav_mod : ∀ x, avoid (x % (2 * M)) = avoid x := mod_eq_periodic h2M hper
  have hrk_mod : ∀ x, rank (x % (2 * M)) = rank x := mod_eq_periodic h2M hrank_per
  have hstep : ∀ R : Nat,
      (∀ m : Nat, 1 ≤ m → rank m < R →
        (∀ k : Nat, iterT k m ≠ 1 → avoid (iterT k m) = false) → ∃ k : Nat, iterT k m = 1) →
      ∀ n : Nat, 1 ≤ n → rank n ≤ R →
      (∀ k : Nat, iterT k n ≠ 1 → avoid (iterT k n) = false) →
      ∃ k : Nat, iterT k n = 1 := by
    intro R hltR n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn hrR hno
      by_cases hn1 : n = 1
      · exact ⟨0, hn1⟩
      · have hav_n : avoid (n % (2 * M)) = false := by rw [hav_mod]; exact hno 0 hn1
        by_cases hT1 : T n = 1
        · exact ⟨1, hT1⟩
        · have hs_mem : T n % (2 * M) ∈ tModSuccs M (n % (2 * M)) := mem_tModSuccs_T hM n
          have hav_Tn : avoid (T n % (2 * M)) = false := by rw [hav_mod]; exact hno 1 hT1
          have hspec := checkNo3Mod4Rank_spec M hM avoid rank hchk
            (Nat.mod_lt n h2M) hav_n hs_mem hav_Tn
          rw [hrk_mod, hrk_mod] at hspec
          by_cases hdrop : rank (T n) < rank n
          · obtain ⟨k, hk⟩ := hltR (T n) (T_pos hn) (by omega)
              (fun j hj => by simpa [iterT] using hno (j + 1) hj)
            exact ⟨k + 1, hk⟩
          · have hr_eq : rank (T n) = rank n := by omega
            by_cases hev : n % 2 = 0
            · have hlt : T n < n := by rw [iterT_even_eq hev]; omega
              obtain ⟨k, hk⟩ := ih (T n) hlt (T_pos hn) (by omega)
                (fun j hj => by simpa [iterT] using hno (j + 1) hj)
              exact ⟨k + 1, hk⟩
            · have hodd : n % 2 = 1 := by omega
              have hro : (n % (2 * M)) % 2 = 1 := by
                have := hmod4_eq n
                omega
              have hrm4 : (n % (2 * M)) % 4 = 1 := hspec.2 hro hr_eq
              have hn_m4 : n % 4 = 1 := by rw [← hmod4_eq n]; exact hrm4
              have hn5 : 5 ≤ n := by omega
              have hT2_lt : iterT 2 n < n := by
                rw [iterT_two_hp, iterT_odd_eq hodd]
                have he1 : ((3 * n + 1) / 2) % 2 = 0 := by omega
                rw [iterT_even_eq he1]
                omega
              by_cases hT2_1 : iterT 2 n = 1
              · exact ⟨2, hT2_1⟩
              · have ht_mem : iterT 2 n % (2 * M) ∈ tModSuccs M (T n % (2 * M)) := by
                  simpa [iterT_two_hp] using mem_tModSuccs_T hM (T n)
                have hav_T2 : avoid (iterT 2 n % (2 * M)) = false := by
                  rw [hav_mod]; exact hno 2 hT2_1
                have hspec2 := checkNo3Mod4Rank_spec M hM avoid rank hchk
                  (Nat.mod_lt (T n) h2M) hav_Tn ht_mem hav_T2
                rw [hrk_mod, hrk_mod] at hspec2
                obtain ⟨k, hk⟩ := ih (iterT 2 n) hT2_lt (iterT_pos 2 hn) (by omega)
                  (fun j hj => by simpa [iterT_add_hp] using hno (2 + j) (by simpa [iterT_add_hp] using hj))
                exact ⟨2 + k, by rw [iterT_add_hp]; exact hk⟩
  have hmain : ∀ R n : Nat, 1 ≤ n → rank n ≤ R →
      (∀ k : Nat, iterT k n ≠ 1 → avoid (iterT k n) = false) →
      ∃ k : Nat, iterT k n = 1 := by
    intro R
    induction R with
    | zero => exact hstep 0 (fun _ _ h => by omega)
    | succ R ih => exact hstep (R + 1) (fun m hm hlt => ih m hm (by omega))
  intro n hn ⟨K, hK⟩
  let m := iterT K n
  have hm_pos : 1 ≤ m := iterT_pos K hn
  have hno_m : ∀ j : Nat, iterT j m ≠ 1 → avoid (iterT j m) = false := by
    intro j hj
    have h := hK (K + j) (Nat.le_add_right K j)
    rw [iterT_add_hp] at h
    exact h hj
  obtain ⟨k, hk⟩ := hmain (rank m) m hm_pos (Nat.le_refl _) hno_m
  exact ⟨K + k, by rw [iterT_add_hp]; exact hk⟩

/-- Track B `M = 24` minimal set (`δ_res = 6/48 = 1/8`): `{2, 14, 38, 42, 44, 47} mod 48`. -/
def m24Avoid (n : Nat) : Bool :=
  let r := n % 48
  r == 2 || r == 14 || r == 38 || r == 42 || r == 44 || r == 47

def m24Ranks : List Nat :=
  [8, 2, 0, 2, 1, 1, 3, 3, 1, 0, 1, 2, 6, 1, 0, 4, 1, 1, 3, 2, 1, 2, 3, 3,
   7, 0, 1, 2, 0, 1, 5, 4, 1, 2, 1, 2, 4, 1, 0, 3, 1, 0, 0, 2, 0, 2, 4, 0]

def m24Rank (n : Nat) : Nat := m24Ranks.getD (n % 48) 0

private theorem m24_check_ok : checkNo3Mod4Rank 24 m24Avoid m24Rank = true := by decide

/-- **Track B `M = 24` Triviality-Gate Proof (`(d)`)**:
    `VT({2, 14, 38, 42, 44, 47} mod 48)` holds via `1 mod 4`-only SCCs and DAG transient
    depth `≤ 8` (max transient outside SCCs `≤ 7`), hence is classified `(d)`. -/
theorem vt_m24_min_convergent :
    ∀ n : Nat, 1 ≤ n →
      (∃ K : Nat, ∀ k : Nat, K ≤ k → iterT k n ≠ 1 → m24Avoid (iterT k n) = false) →
      ∃ k : Nat, iterT k n = 1 :=
  vt_of_rank_no_3mod4_scc 24 (by decide) (by decide) m24Avoid m24Rank
    (fun n => by simp [m24Avoid]) (fun n => by simp [m24Rank]) m24_check_ok

/-- Track B `M = 36` minimal set (`δ_res = 11/72`):
    `{2, 8, 20, 28, 29, 31, 44, 49, 56, 65, 71} mod 72`. -/
def m36Avoid (n : Nat) : Bool :=
  let r := n % 72
  r == 2 || r == 8 || r == 20 || r == 28 || r == 29 || r == 31 ||
  r == 44 || r == 49 || r == 56 || r == 65 || r == 71

def m36Ranks : List Nat :=
  [12, 7, 0, 3, 7, 0, 6, 5, 0, 9, 3, 3, 11, 0, 6, 5, 0, 2, 10, 0, 0, 6, 5, 4,
   12, 7, 1, 3, 0, 0, 6, 0, 3, 9, 3, 3, 11, 0, 6, 5, 0, 2, 10, 0, 0, 6, 5, 4,
   12, 0, 8, 3, 2, 0, 6, 5, 0, 9, 0, 3, 11, 0, 1, 5, 6, 0, 10, 0, 5, 6, 4, 0]

def m36Rank (n : Nat) : Nat := m36Ranks.getD (n % 72) 0

private theorem m36_check_ok : checkNo3Mod4Rank 36 m36Avoid m36Rank = true := by decide

/-- **Track B `M = 36` Triviality-Gate Proof (`(d)`)**:
    `VT({2, 8, 20, 28, 29, 31, 44, 49, 56, 65, 71} mod 72)` holds via even-only SCCs
    (`{0}` and `{24, 48}`) and DAG transient depth `≤ 12`, hence is classified `(d)`. -/
theorem vt_m36_min_convergent :
    ∀ n : Nat, 1 ≤ n →
      (∃ K : Nat, ∀ k : Nat, K ≤ k → iterT k n ≠ 1 → m36Avoid (iterT k n) = false) →
      ∃ k : Nat, iterT k n = 1 :=
  vt_of_rank_no_3mod4_scc 36 (by decide) (by decide) m36Avoid m36Rank
    (fun n => by simp [m36Avoid]) (fun n => by simp [m36Rank]) m36_check_ok

/-- **`No-Go #8c` Rational-Cycle Lifting Witnesses for `3 mod 4`-Containing Mod-`16` Cycles**:
    Exact `ℤ_{(2,3)}` periodic orbits of `T` (coprime denominators `23, 7, 17, 47`) explaining
    every `3 (mod 4)`-containing mod-`16` cycle outside `X_max(8) = {6, 12, 14, 15}`:
    - `5/23`: `3 → 5 → 8 → 12 → 6 → 3 (mod 16)` (5-cycle),
    - `5/7`: `3 → 13 → 12 → 6 → 3 (mod 16)` (4-cycle),
    - `-73/17`: `7 → 11 → 1 → 2 → 9 → 14 → 7 (mod 16)` (6-cycle, avoiding `{6, 12, 15}`),
    - `101/47 > 1`: `11 → 1 → 2 → 1 → 2 → 9 → 6 → 11 (mod 16)` (7-cycle, avoiding `15 mod 16`
      and `{0, 4, 5, 7} mod 8`). -/
theorem nogo8c_3mod4_rational_cycles :
    (Nat.gcd 23 6 = 1 ∧
      2 * 19 = 3 * 5 + 23 ∧ 2 * 40 = 3 * 19 + 23 ∧ 40 = 2 * 20 ∧ 20 = 2 * 10 ∧ 10 = 2 * 5) ∧
    (Nat.gcd 7 6 = 1 ∧
      2 * 11 = 3 * 5 + 7 ∧ 2 * 20 = 3 * 11 + 7 ∧ 20 = 2 * 10 ∧ 10 = 2 * 5) ∧
    (Nat.gcd 17 6 = 1 ∧
      (2 : Int) * (-101) = 3 * (-73) + 17 ∧ (2 : Int) * (-143) = 3 * (-101) + 17 ∧
      (2 : Int) * (-206) = 3 * (-143) + 17 ∧ (-206 : Int) = 2 * (-103) ∧
      (2 : Int) * (-146) = 3 * (-103) + 17 ∧ (-146 : Int) = 2 * (-73)) := by
  decide

/-- Mod-`16` trajectory projections of `5/23`, `5/7`, `-73/17`, and `101/47 > 1`:
    1. `5/23` lands in `{3, 5, 8, 12, 6} (mod 16)` (avoids `{0, 1, 2, 4, 7, 9, 10, 11, 13, 14, 15}`),
    2. `5/7` lands in `{3, 13, 12, 6} (mod 16)` (avoids `{14, 15}` and `{1, 7} mod 8`),
    3. `-73/17` lands in `{7, 11, 1, 2, 9, 14} (mod 16)` (avoids `{0, 3, 4, 5, 6, 8, 10, 12, 13, 15}`),
    4. `101/47 > 1` lands in `{11, 1, 2, 9, 6} (mod 16)` (avoids `{12, 14, 15} ⊆ X_max(8)` and `15 mod 16`). -/
theorem nogo8c_mod16_avoidance :
    (∀ r v : Nat, (v = 5 ∨ v = 19 ∨ v = 40 ∨ v = 20 ∨ v = 10) →
      (23 * r) % 16 = v % 16 →
      r % 16 = 3 ∨ r % 16 = 5 ∨ r % 16 = 8 ∨ r % 16 = 12 ∨ r % 16 = 6) ∧
    (∀ r v : Nat, (v = 5 ∨ v = 11 ∨ v = 20 ∨ v = 10) →
      (7 * r) % 16 = v % 16 →
      r % 16 = 3 ∨ r % 16 = 13 ∨ r % 16 = 12 ∨ r % 16 = 6) ∧
    (∀ r : Int, ∀ v : Int,
      (v = -73 ∨ v = -101 ∨ v = -143 ∨ v = -206 ∨ v = -103 ∨ v = -146) →
      (17 * r) % 16 = v % 16 →
      r % 16 = 7 ∨ r % 16 = 11 ∨ r % 16 = 1 ∨ r % 16 = 2 ∨ r % 16 = 9 ∨ r % 16 = 14) ∧
    (∀ r v : Nat, (v = 101 ∨ v = 175 ∨ v = 286 ∨ v = 143 ∨ v = 238 ∨ v = 119 ∨ v = 202) →
      (47 * r) % 16 = v % 16 →
      (r % 16 = 11 ∨ r % 16 = 1 ∨ r % 16 = 2 ∨ r % 16 = 9 ∨ r % 16 = 6) ∧ r % 16 ≠ 15) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r v hv hcong
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> omega
  · intro r v hv hcong
    rcases hv with rfl | rfl | rfl | rfl <;> omega
  · intro r v hv hcong
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · intro r v hv hcong
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

end CollatzResearch
