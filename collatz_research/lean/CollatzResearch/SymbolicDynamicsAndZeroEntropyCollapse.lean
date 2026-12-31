import CollatzResearch.BernsteinCriticalSlopeExclusion

/-!
# Stage 3 — Module 60 (Symbolic Dynamics & Zero-Entropy Collapse):
`unconditional_bitPack_linear_complexity_exclusion`,
`sturmian_parity_unconditional_exclusion_and_5n1_phase_transition`,
`density_enhanced_bitPack_exclusion`,
`poly_deviation_positive_entropy_and_zero_entropy_collapse`, and
`breaking_C2_linear_complexity_and_scale_invariance_obstruction`

Pure `Init` Lean 4 formalization (zero Mathlib, zero `sorryAx`, zero custom `axiom`,
zero `native_decide`, zero large enumeration):
- **S3-C1a-1**: Unconditional `bitPack` pigeonhole linear-complexity exclusion
  (zero drift assumption, zero Rhin), covering both `3^P * (n + 1) ≤ 2^(P + L)`
  and `5 * len2 n + 3 * P ≤ 5 * L` (`slope < 5/3`).
- **S3-C1a-2**: `HasParityWordCover`, 100% unconditional exclusion of Sturmian
  (`p_b(L) ≤ L + 1`) parity sequences, and exact `5n+1` phase-transition
  obstruction (`5 * P < 4 * L` and impossibility of `P = L + 1`).
- **S3-C1b-1**: Density-enhanced linear-complexity exclusion via both post-even-quota
  shifted-window `bitPack` pigeonhole and uniform `(D, R)`-envelope growth.
- **S3-C1b-2**: Positive topological entropy lower bound `≥ 1/(B + 1)` and zero-entropy /
  sub-exponential collapse under polynomial deviation `B`.
- **S3-C1c-rev**: Breaking `C = 2` linear complexity for odd density `≤ 5/6` (`40 ≤ L`,
  sharp threshold) together with the exact scale-invariance obstruction at `C = 3, α = 5/6`.
-/

namespace CollatzResearch

private theorem pow2_le_pow3_m60 (m : Nat) : 2 ^ m ≤ 3 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ 2, Nat.pow_succ 3]
    exact Nat.mul_le_mul ih (by decide)

private theorem oddCount_le_k_m60 (k n : Nat) : oddCount k n ≤ k := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    simp only [oddCount]
    have hp : parity k n ≤ 1 := by unfold parity; omega
    omega

private theorem evenCount_mono_m60 (t p n : Nat) :
    t - oddCount t n ≤ (t + p) - oddCount (t + p) n := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hs : t + (p + 1) = (t + p) + 1 := by omega
    rw [hs]
    simp only [oddCount]
    have hp : parity (t + p) n ≤ 1 := by unfold parity; omega
    have hle := oddCount_le_k_m60 (t + p) n
    omega

private theorem oddCount_mono_m60 (t p n : Nat) :
    oddCount t n ≤ oddCount (t + p) n := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hs : t + (p + 1) = (t + p) + 1 := by omega
    rw [hs]
    simp only [oddCount]
    omega

private theorem pow3_odd_m60 (s : Nat) : 3 ^ s % 2 = 1 := by
  induction s with
  | zero => decide
  | succ s ih => rw [Nat.pow_succ]; omega

private theorem euclid_pow2_dvd_m60 : ∀ (L S z : Nat), 2 ^ L ∣ 3 ^ S * z → 2 ^ L ∣ z := by
  intro L
  induction L with
  | zero => intro _ z _; exact Nat.one_dvd z
  | succ L ih =>
    intro S z hdvd
    rcases hdvd with ⟨q, hq⟩
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ L) 2] at hq
    have hmod : (3 ^ S * z) % 2 = 0 := by rw [hq, Nat.mul_assoc]; omega
    have h3odd := pow3_odd_m60 S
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

private theorem iterT_eq_of_parity_window_eq_m60 {n t₁ t₂ L : Nat}
    (hlt1 : iterT t₁ n < 2 ^ L) (hlt2 : iterT t₂ n < 2 ^ L)
    (hpar : ∀ j : Nat, j < L → parity (t₁ + j) n = parity (t₂ + j) n) :
    iterT t₂ n = iterT t₁ n := by
  let x := iterT t₁ n
  let y := iterT t₂ n
  have hpar_xy : ∀ j : Nat, j < L → parity j x = parity j y := by
    intro j hj
    dsimp only [x, y]
    unfold parity
    rw [← iterT_add t₁ j n, ← iterT_add t₂ j n]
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
    have hdvd : 2 ^ L ∣ y - x := euclid_pow2_dvd_m60 L (oddCount L y) (y - x) ⟨iterT L y - iterT L x, hdiff_eq.symm⟩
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
    have hdvd : 2 ^ L ∣ x - y := euclid_pow2_dvd_m60 L (oddCount L y) (x - y) ⟨iterT L x - iterT L y, hdiff_eq.symm⟩
    have hsub_zero : x - y = 0 := by
      rcases hdvd with ⟨q, hq⟩
      cases q with
      | zero => simpa using hq
      | succ q' =>
        have h1 : 2 ^ L ≤ 2 ^ L * (q' + 1) := Nat.le_mul_of_pos_right (2 ^ L) (by omega)
        omega
    dsimp only [x, y] at hyx hsub_zero
    omega

private theorem evPer_of_iterT_eq_m60 {n t p : Nat} (hp : 1 ≤ p)
    (heq : iterT (t + p) n = iterT t n) : EventuallyPeriodicParity n :=
  (evPer_parity_iff_evPer_orbit n).mpr ⟨t, p, hp, heq⟩

private theorem filter_length_lt_of_mem_m60 {α : Type} (p : α → Bool) :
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

private theorem mem_filter_of_mem_m60 {α : Type} (p : α → Bool) :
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

private theorem list_pigeonhole_nat_m60 :
    ∀ P : Nat, ∀ (S : List Nat) (f : Nat → Nat),
      S.length ≤ P → (∀ t : Nat, t ≤ P → f t ∈ S) →
      ∃ t₁ t₂ : Nat, t₁ < t₂ ∧ t₂ ≤ P ∧ f t₁ = f t₂ := by
  intro P
  induction P with
  | zero =>
    intro S f hlen hmem
    have hnil : S = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hm := hmem 0 (by omega)
    rw [hnil] at hm
    simp at hm
  | succ P ih =>
    intro S f hlen hmem
    by_cases hhit : ∃ t : Nat, t ≤ P ∧ f t = f (P + 1)
    · rcases hhit with ⟨t, htP, hfeq⟩
      exact ⟨t, P + 1, by omega, by omega, hfeq⟩
    · let p : Nat → Bool := fun x => !decide (x = f (P + 1))
      let S' := S.filter p
      have hm_end : f (P + 1) ∈ S := hmem (P + 1) (by omega)
      have hp_false : p (f (P + 1)) = false := by simp [p]
      have hlt_len : S'.length < S.length := filter_length_lt_of_mem_m60 p S (f (P + 1)) hm_end hp_false
      have hlen' : S'.length ≤ P := by omega
      have hmem' : ∀ t : Nat, t ≤ P → f t ∈ S' := by
        intro t htP
        have hne : f t ≠ f (P + 1) := fun heq => hhit ⟨t, htP, heq⟩
        have hpt : p (f t) = true := by simp [p, hne]
        exact mem_filter_of_mem_m60 p S (f t) (hmem t (by omega)) hpt
      obtain ⟨t₁, t₂, hlt, hle, heq⟩ := ih S' f hlen' hmem'
      exact ⟨t₁, t₂, hlt, by omega, heq⟩

private theorem bitPack_eq_imp_parity_eq_m60 :
    ∀ L t₁ t₂ n : Nat,
      bitPack L t₁ n = bitPack L t₂ n →
      ∀ j : Nat, j < L → parity (t₁ + j) n = parity (t₂ + j) n := by
  intro L
  induction L with
  | zero => intro _ _ _ _ j hj; omega
  | succ L ih =>
    intro t₁ t₂ n hpack j hj
    simp only [bitPack] at hpack
    have hp1 : parity t₁ n < 2 := by unfold parity; omega
    have hp2 : parity t₂ n < 2 := by unfold parity; omega
    have hp_eq : parity t₁ n = parity t₂ n := by omega
    have htail_eq : bitPack L (t₁ + 1) n = bitPack L (t₂ + 1) n := by omega
    cases j with
    | zero => simpa using hp_eq
    | succ j' =>
      have hj' : j' < L := by omega
      have h1 : t₁ + (j' + 1) = (t₁ + 1) + j' := by omega
      have h2 : t₂ + (j' + 1) = (t₂ + 1) + j' := by omega
      rw [h1, h2]
      exact ih (t₁ + 1) (t₂ + 1) n htail_eq j' hj'

private theorem bitPack_eq_of_parity_eq_m60 :
    ∀ L t₁ t₂ n : Nat,
      (∀ j : Nat, j < L → parity (t₁ + j) n = parity (t₂ + j) n) →
      bitPack L t₁ n = bitPack L t₂ n := by
  intro L
  induction L with
  | zero => intro _ _ _ _; rfl
  | succ L ih =>
    intro t₁ t₂ n hpar
    simp only [bitPack]
    have hp0 := hpar 0 (by omega)
    simp only [Nat.add_zero] at hp0
    have htail : bitPack L (t₁ + 1) n = bitPack L (t₂ + 1) n := by
      apply ih
      intro j hj
      have h1 : t₁ + 1 + j = t₁ + (j + 1) := by omega
      have h2 : t₂ + 1 + j = t₂ + (j + 1) := by omega
      rw [h1, h2]
      exact hpar (j + 1) (by omega)
    rw [hp0, htail]

/-- Boundary helper: `0` has trivially eventually-periodic parity (`parity t 0 = 0` for all `t`). -/
theorem eventuallyPeriodicParity_zero : EventuallyPeriodicParity 0 := by
  refine ⟨0, 1, by decide, fun k => ?_⟩
  have hz : ∀ t : Nat, iterT t 0 = 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [iterT_succ_right, ih]; decide
  simp [parity, hz]

/-- **S3-C1a-1 (Unconditional Linear-Complexity Exclusion — Zero Drift Assumption, Zero Rhin)**:
    For every `1 ≤ n`, window width `L`, step horizon `P`, and word table `S : List Nat`
    with `S.length ≤ P` covering `bitPack L t n` for all `t ≤ P` (`P + 1` positions):
    1. Exponential envelope criterion (`slope < 1/(log₂ 3 - 1) ≈ 1.7095`):
       if `3 ^ P * (n + 1) ≤ 2 ^ (P + L)`, then
       `(∃ t₁ t₂ : Nat, t₁ < t₂ ∧ t₂ ≤ P ∧ iterT t₂ n = iterT t₁ n) ∧ EventuallyPeriodicParity n`;
    2. Sharp linear criterion (`3^5 < 2^8`, `slope < 5/3`):
       if `5 * len2 n + 3 * P ≤ 5 * L`, then
       `(∃ t₁ t₂ : Nat, t₁ < t₂ ∧ t₂ ≤ P ∧ iterT t₂ n = iterT t₁ n) ∧ EventuallyPeriodicParity n`. -/
theorem unconditional_bitPack_linear_complexity_exclusion
    {n : Nat} (hn : 1 ≤ n) (S : List Nat) (L P : Nat)
    (hS_len : S.length ≤ P) (hcov : ∀ t : Nat, t ≤ P → bitPack L t n ∈ S) :
    (3 ^ P * (n + 1) ≤ 2 ^ (P + L) →
      (∃ t₁ t₂ : Nat, t₁ < t₂ ∧ t₂ ≤ P ∧ iterT t₂ n = iterT t₁ n) ∧
      EventuallyPeriodicParity n) ∧
    (5 * len2 n + 3 * P ≤ 5 * L →
      (∃ t₁ t₂ : Nat, t₁ < t₂ ∧ t₂ ≤ P ∧ iterT t₂ n = iterT t₁ n) ∧
      EventuallyPeriodicParity n) := by
  obtain ⟨t₁, t₂, ht12, ht2P, hpack⟩ :=
    list_pigeonhole_nat_m60 P S (fun t => bitPack L t n) hS_len hcov
  have hpar := bitPack_eq_imp_parity_eq_m60 L t₁ t₂ n hpack
  let p := t₂ - t₁
  have hp : 1 ≤ p := by omega
  have htp_eq : t₁ + p = t₂ := by omega
  have hpar' : ∀ j : Nat, j < L → parity (t₁ + j) n = parity (t₁ + p + j) n := by
    intro j hj
    rw [htp_eq]
    exact hpar j hj
  have hcrit := (bernstein_critical_and_supercritical_parity_exclusion hn).1 t₁ p L hp hpar'
  constructor
  · intro h3P
    let d := P - (t₁ + p)
    have hd_eq : (t₁ + p) + d = P := by omega
    have hpow23 : 2 ^ d ≤ 3 ^ d := pow2_le_pow3_m60 d
    have h1 : 2 ^ d * (3 ^ (t₁ + p) * (n + 1)) ≤ 3 ^ d * (3 ^ (t₁ + p) * (n + 1)) :=
      Nat.mul_le_mul_right _ hpow23
    have h3R : 3 ^ d * (3 ^ (t₁ + p) * (n + 1)) = 3 ^ P * (n + 1) := by
      rw [← Nat.mul_assoc, ← Nat.pow_add 3, Nat.add_comm d (t₁ + p), hd_eq]
    have h2R : 2 ^ (P + L) = 2 ^ d * 2 ^ (t₁ + p + L) := by
      have hexp : P + L = d + (t₁ + p + L) := by omega
      rw [hexp, Nat.pow_add 2]
    rw [h3R] at h1
    have h2le : 2 ^ d * (3 ^ (t₁ + p) * (n + 1)) ≤ 2 ^ d * 2 ^ (t₁ + p + L) := by
      rw [← h2R]
      exact Nat.le_trans h1 h3P
    have h3tp : 3 ^ (t₁ + p) * (n + 1) ≤ 2 ^ (t₁ + p + L) :=
      Nat.le_of_mul_le_mul_left h2le (Nat.pow_pos (by decide))
    have hres := hcrit.1 h3tp
    rw [htp_eq] at hres
    exact ⟨⟨t₁, t₂, ht12, ht2P, hres.1⟩, hres.2⟩
  · intro hlin
    have hlin' : 5 * len2 n + 3 * (t₁ + p) ≤ 5 * L := by omega
    have hres := hcrit.2.1 hlin'
    rw [htp_eq] at hres
    exact ⟨⟨t₁, t₂, ht12, ht2P, hres.1⟩, hres.2⟩

/-- Helper predicate: every `L`-bit parity window of `n` is contained in `S` (word-cover). -/
def HasParityWordCover (n L : Nat) (S : List Nat) : Prop :=
  ∀ t : Nat, bitPack L t n ∈ S

/-- **S3-C1a-2 (Unconditional Sturmian Exclusion & `5n+1` Phase-Transition Characterization)**:
    1. (**General `S.length`-pigeonhole**): For any `1 ≤ n`, if `S` covers `bitPack L t n`
       for all `t ≤ S.length` and either `3 ^ S.length * (n + 1) ≤ 2 ^ (S.length + L)`
       or `5 * len2 n + 3 * S.length ≤ 5 * L`, then `EventuallyPeriodicParity n`.
    2. (**Sturmian-upper-bound forces periodicity**): For any `1 ≤ n`, if at `L = 3 * len2 n + 2`
       there exists `S` with `S.length ≤ L + 1` covering `bitPack L t n` for all `t ≤ L + 1`
       (in particular `HasParityWordCover n L S`), then `EventuallyPeriodicParity n`.
    3. (**Full Sturmian impossibility**): Every `EventuallyPeriodicParity n` admits a uniform
       constant bound `M` on `HasParityWordCover n L S` for all `L`, contradicting `L + 1 ≤ S.length`
       as soon as `L ≥ M`.
    4. (**Exact `5n+1` failure characterization**): For the `5n+1` envelope `5^P * (n + 1) ≤ 2^(P + L)`:
       (a) for all `n, L : Nat`, `¬ (5 ^ (L + 1) * (n + 1) ≤ 2 ^ (L + 1 + L))` (Sturmian `P = L + 1`
           is unconditionally unreachable);
       (b) for all `n : Nat` and `1 ≤ P`, `5 ^ P * (n + 1) ≤ 2 ^ (P + L) → 5 * P < 4 * L`
           (critical slope `< 4/5 < 1`, whereas `1/(log₂ 5 - 1) ≈ 0.756 < 1`). -/
theorem sturmian_parity_unconditional_exclusion_and_5n1_phase_transition :
    (∀ n L : Nat, ∀ S : List Nat, 1 ≤ n →
      (∀ t : Nat, t ≤ S.length → bitPack L t n ∈ S) →
      (3 ^ S.length * (n + 1) ≤ 2 ^ (S.length + L) ∨ 5 * len2 n + 3 * S.length ≤ 5 * L) →
      EventuallyPeriodicParity n) ∧
    (∀ n : Nat, ∀ S : List Nat, 1 ≤ n →
      let L := 3 * len2 n + 2
      S.length ≤ L + 1 → (∀ t : Nat, t ≤ L + 1 → bitPack L t n ∈ S) →
      EventuallyPeriodicParity n) ∧
    (∀ n : Nat, EventuallyPeriodicParity n →
      ∃ M : Nat, ∀ L : Nat, ∃ S : List Nat, S.length ≤ M ∧ HasParityWordCover n L S) ∧
    (∀ n L : Nat, ¬ (5 ^ (L + 1) * (n + 1) ≤ 2 ^ (L + 1 + L))) ∧
    (∀ n L P : Nat, 1 ≤ P → 5 ^ P * (n + 1) ≤ 2 ^ (P + L) → 5 * P < 4 * L) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n L S hn hcov hcond
    have h := unconditional_bitPack_linear_complexity_exclusion hn S L S.length (Nat.le_refl _) hcov
    rcases hcond with h1 | h2
    · exact (h.1 h1).2
    · exact (h.2 h2).2
  · intro n S hn L hlen hcov
    have h := (unconditional_bitPack_linear_complexity_exclusion hn S L (L + 1) hlen hcov).2
    have hlin : 5 * len2 n + 3 * (L + 1) ≤ 5 * L := by
      dsimp only [L]
      omega
    exact (h hlin).2
  · intro n hev
    rcases hev with ⟨N, p, hp, hpar⟩
    refine ⟨N + p, fun L => ?_⟩
    let S := (List.range (N + p)).map (fun t => bitPack L t n)
    refine ⟨S, ?_, fun t => ?_⟩
    · simp [S]
    · have hper_mul : ∀ q j : Nat, parity (N + q * p + j) n = parity (N + j) n := by
        intro q
        induction q with
        | zero => intro j; simp
        | succ q ih =>
          intro j
          have hs : N + (q + 1) * p + j = N + p + (q * p + j) := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          rw [hs, hpar]
          have h2 : N + (q * p + j) = N + q * p + j := by omega
          rw [h2]
          exact ih j
      by_cases ht : t < N + p
      · exact List.mem_map_of_mem _ (List.mem_range.mpr ht)
      · let q := (t - N) / p
        let r := (t - N) % p
        let t' := N + r
        have hr_lt : r < p := Nat.mod_lt (t - N) (by omega)
        have ht'_lt : t' < N + p := by omega
        have hdiv : q * p + r = t - N := by
          have h := Nat.div_add_mod (t - N) p
          rw [Nat.mul_comm p q] at h
          exact h
        have ht_eq : t = N + q * p + r := by omega
        have hpack_eq : bitPack L t n = bitPack L t' n := by
          apply bitPack_eq_of_parity_eq_m60
          intro j _
          have h1 : t + j = N + q * p + (r + j) := by omega
          have h2 : t' + j = N + (r + j) := by omega
          rw [h1, h2]
          exact hper_mul q (r + j)
        rw [hpack_eq]
        exact List.mem_map_of_mem _ (List.mem_range.mpr ht'_lt)
  · intro n L hle
    have h45 : 4 ^ L ≤ 5 ^ L := Nat.pow_le_pow_left (by decide : 4 ≤ 5) L
    have h2L : 2 ^ (L + 1 + L) = 2 * 4 ^ L := by
      have hexp : L + 1 + L = 1 + 2 * L := by omega
      rw [hexp, Nat.pow_add 2, Nat.pow_one, Nat.pow_mul 2 2 L]
    have h5L : 5 ^ (L + 1) = 5 * 5 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
    have h5n : 5 ^ (L + 1) ≤ 5 ^ (L + 1) * (n + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have h4pos : 1 ≤ 4 ^ L := Nat.pow_pos (by decide)
    omega
  · intro n L P hP hle
    have h512 : 2 ^ 9 < 5 ^ 4 := by decide
    have hpow : (2 ^ 9) ^ P < (5 ^ 4) ^ P := by
      clear hle
      induction P with
      | zero => omega
      | succ P ih =>
        cases P with
        | zero => rw [Nat.pow_one, Nat.pow_one]; exact h512
        | succ P' =>
          have hrec := ih (by omega)
          rw [Nat.pow_succ (2 ^ 9), Nat.pow_succ (5 ^ 4)]
          exact Nat.mul_lt_mul_of_lt_of_le hrec (Nat.le_of_lt h512) (Nat.pow_pos (by decide))
    rw [← Nat.pow_mul 2 9 P, ← Nat.pow_mul 5 4 P, Nat.mul_comm 4 P] at hpow
    have h5_le : 5 ^ P ≤ 5 ^ P * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have hpow4 : (5 ^ P) ^ 4 ≤ (2 ^ (P + L)) ^ 4 :=
      Nat.pow_le_pow_left (Nat.le_trans h5_le hle) 4
    rw [← Nat.pow_mul 5 P 4, ← Nat.pow_mul 2 (P + L) 4] at hpow4
    have hlt2 : 2 ^ (9 * P) < 2 ^ ((P + L) * 4) := Nat.lt_of_lt_of_le hpow hpow4
    rcases Nat.lt_or_ge (9 * P) ((P + L) * 4) with hok | hbad
    · omega
    · exfalso
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hbad
      omega

private theorem correctionTerm_poly_bound_DR {n M₁ B D R : Nat} (hDR : 2 * D ≤ R)
    (hpoly : ∀ t m : Nat, D ^ m * 3 ^ oddCount m (iterT t n) ≤ M₁ * (m + 1) ^ B * R ^ m) :
    ∀ m t : Nat, 2 * D ^ m * correctionTerm m (iterT t n) ≤ m * M₁ * (m + 1) ^ B * R ^ m := by
  intro m
  induction m with
  | zero =>
    intro t
    simp [correctionTerm]
  | succ m ih =>
    intro t
    have hadd := correctionTerm_add 1 m (iterT t n)
    have h1m : 1 + m = m + 1 := Nat.add_comm 1 m
    rw [h1m] at hadd
    have hT1 : iterT 1 (iterT t n) = iterT (t + 1) n := by rw [iterT_add t 1 n]
    rw [hT1] at hadd
    have hih := ih (t + 1)
    have hp_poly := hpoly (t + 1) m
    have hpow_B : (m + 1) ^ B ≤ (m + 2) ^ B :=
      Nat.pow_le_pow_left (by omega : m + 1 ≤ m + 2) B
    by_cases hp0 : parity 0 (iterT t n) = 0
    · have hC1 : correctionTerm 1 (iterT t n) = 0 := by simp [correctionTerm, hp0]
      rw [hC1, Nat.mul_zero, Nat.zero_add, Nat.pow_one] at hadd
      have h2m : 2 * D ^ (m + 1) * correctionTerm (m + 1) (iterT t n) =
          (2 * D) * (2 * D ^ m * correctionTerm m (iterT (t + 1) n)) := by
        rw [hadd, Nat.pow_succ]; ac_rfl
      have hstep : (2 * D) * (2 * D ^ m * correctionTerm m (iterT (t + 1) n)) ≤
          R * (m * M₁ * (m + 1) ^ B * R ^ m) :=
        Nat.mul_le_mul hDR hih
      have hR_eq : R * (m * M₁ * (m + 1) ^ B * R ^ m) =
          m * M₁ * (m + 1) ^ B * R ^ (m + 1) := by
        rw [Nat.pow_succ R m]; ac_rfl
      have hmono1 : m * M₁ * (m + 1) ^ B * R ^ (m + 1) ≤
          (m + 1) * M₁ * (m + 1) ^ B * R ^ (m + 1) :=
        Nat.mul_le_mul_right (R ^ (m + 1))
          (Nat.mul_le_mul_right ((m + 1) ^ B) (Nat.mul_le_mul_right M₁ (by omega : m ≤ m + 1)))
      have hmono2 : (m + 1) * M₁ * (m + 1) ^ B * R ^ (m + 1) ≤
          (m + 1) * M₁ * (m + 2) ^ B * R ^ (m + 1) :=
        Nat.mul_le_mul_right (R ^ (m + 1))
          (Nat.mul_le_mul_left ((m + 1) * M₁) hpow_B)
      rw [h2m]
      exact Nat.le_trans hstep (by rw [hR_eq]; exact Nat.le_trans hmono1 hmono2)
    · have hp1 : parity 0 (iterT t n) = 1 := by unfold parity at hp0 ⊢; omega
      have hC1 : correctionTerm 1 (iterT t n) = 1 := by simp [correctionTerm, hp1]
      rw [hC1, Nat.mul_one, Nat.pow_one] at hadd
      have h2m : 2 * D ^ (m + 1) * correctionTerm (m + 1) (iterT t n) =
          (2 * D) * (D ^ m * 3 ^ oddCount m (iterT (t + 1) n)) +
          (2 * D) * (2 * D ^ m * correctionTerm m (iterT (t + 1) n)) := by
        rw [hadd, Nat.mul_add]
        have h1 : 2 * D ^ (m + 1) * 3 ^ oddCount m (iterT (t + 1) n) =
            (2 * D) * (D ^ m * 3 ^ oddCount m (iterT (t + 1) n)) := by
          rw [Nat.pow_succ]; ac_rfl
        have h2 : 2 * D ^ (m + 1) * (2 * correctionTerm m (iterT (t + 1) n)) =
            (2 * D) * (2 * D ^ m * correctionTerm m (iterT (t + 1) n)) := by
          rw [Nat.pow_succ]; ac_rfl
        rw [h1, h2]
      have hterm1 : (2 * D) * (D ^ m * 3 ^ oddCount m (iterT (t + 1) n)) ≤
          M₁ * (m + 1) ^ B * R ^ (m + 1) := by
        have h1 := Nat.mul_le_mul hDR hp_poly
        have hR : R * (M₁ * (m + 1) ^ B * R ^ m) = M₁ * (m + 1) ^ B * R ^ (m + 1) := by
          rw [Nat.pow_succ R m]; ac_rfl
        rwa [hR] at h1
      have hterm2 : (2 * D) * (2 * D ^ m * correctionTerm m (iterT (t + 1) n)) ≤
          m * M₁ * (m + 1) ^ B * R ^ (m + 1) := by
        have h1 := Nat.mul_le_mul hDR hih
        have hR : R * (m * M₁ * (m + 1) ^ B * R ^ m) = m * M₁ * (m + 1) ^ B * R ^ (m + 1) := by
          rw [Nat.pow_succ R m]; ac_rfl
        rwa [hR] at h1
      have hsum_eq : M₁ * (m + 1) ^ B * R ^ (m + 1) + m * M₁ * (m + 1) ^ B * R ^ (m + 1) =
          (m + 1) * M₁ * (m + 1) ^ B * R ^ (m + 1) := by
        have hm1 : 1 * (M₁ * (m + 1) ^ B * R ^ (m + 1)) + m * (M₁ * (m + 1) ^ B * R ^ (m + 1)) =
            (1 + m) * (M₁ * (m + 1) ^ B * R ^ (m + 1)) := by rw [Nat.add_mul]
        rw [Nat.one_mul, Nat.add_comm 1 m] at hm1
        have hR1 : m * M₁ * (m + 1) ^ B * R ^ (m + 1) =
            m * (M₁ * (m + 1) ^ B * R ^ (m + 1)) := by ac_rfl
        have hR2 : (m + 1) * M₁ * (m + 1) ^ B * R ^ (m + 1) =
            (m + 1) * (M₁ * (m + 1) ^ B * R ^ (m + 1)) := by ac_rfl
        rw [hR1, hR2, ← hm1]
      have hmono2 : (m + 1) * M₁ * (m + 1) ^ B * R ^ (m + 1) ≤
          (m + 1) * M₁ * (m + 2) ^ B * R ^ (m + 1) :=
        Nat.mul_le_mul_right (R ^ (m + 1)) (Nat.mul_le_mul_left ((m + 1) * M₁) hpow_B)
      rw [h2m]
      exact Nat.le_trans (Nat.add_le_add hterm1 hterm2) (Nat.le_trans (Nat.le_of_eq hsum_eq) hmono2)

/-- **S3-C1b-1 (Density-Enhanced Linear Complexity Exclusion)**:
    For every `1 ≤ n`:
    1. (**Post-Even-Quota Shifted-Window Pigeonhole**):
       If `t₀` reaches the even-step quota `len2 n ≤ t₀ - oddCount t₀ n`, `S.length ≤ P`,
       `∀ i : Nat, i ≤ P → bitPack L (t₀ + i) n ∈ S`, `oddCount (t₀ + P) n ≤ S_max`,
       and `2 * 3 ^ S_max ≤ 2 ^ (L + S_max)` (in particular if `3 * S_max + 5 ≤ 5 * L`),
       then `EventuallyPeriodicParity n`.
       (When `S_max ≤ α * P` with `α < 1/(C*(log₂ 3 - 1))`, excludes `p_b(L) ≤ C * L`!)
    2. (**Uniform Window `(D, R)`-Envelope Growth & Pigeonhole — Slope `L / (α log₂ 3 - 1)`**):
       For any `1 ≤ M₁`, `1 ≤ D`, `2 * D ≤ R`, `B : Nat`:
       if `∀ t m : Nat, D ^ m * 3 ^ oddCount m (iterT t n) ≤ M₁ * (m + 1) ^ B * R ^ m`, then:
       (a) `∀ m t : Nat, 2 * D ^ m * correctionTerm m (iterT t n) ≤ m * M₁ * (m + 1) ^ B * R ^ m`;
       (b) `∀ k : Nat, 2 * (2 * D) ^ k * iterT k n ≤ M₁ * (k + 1) ^ B * (2 * n + k) * R ^ k`;
       (c) if `S.length ≤ P`, `∀ t ≤ P, bitPack L t n ∈ S`, and
           `M₁ * (P + 1) ^ B * (2 * n + P) * R ^ P < 2 ^ (L + 1) * (2 * D) ^ P`,
           then `EventuallyPeriodicParity n`. -/
theorem density_enhanced_bitPack_exclusion {n : Nat} (hn : 1 ≤ n) :
    (∀ (S : List Nat) (t₀ L P S_max : Nat),
      len2 n ≤ t₀ - oddCount t₀ n →
      S.length ≤ P →
      (∀ i : Nat, i ≤ P → bitPack L (t₀ + i) n ∈ S) →
      oddCount (t₀ + P) n ≤ S_max →
      (2 * 3 ^ S_max ≤ 2 ^ (L + S_max) ∨ 3 * S_max + 5 ≤ 5 * L) →
      EventuallyPeriodicParity n) ∧
    (∀ M₁ B D R : Nat, 1 ≤ M₁ → 1 ≤ D → 2 * D ≤ R →
      (∀ t m : Nat, D ^ m * 3 ^ oddCount m (iterT t n) ≤ M₁ * (m + 1) ^ B * R ^ m) →
      (∀ m t : Nat, 2 * D ^ m * correctionTerm m (iterT t n) ≤ m * M₁ * (m + 1) ^ B * R ^ m) ∧
      (∀ k : Nat, 2 * (2 * D) ^ k * iterT k n ≤ M₁ * (k + 1) ^ B * (2 * n + k) * R ^ k) ∧
      (∀ (S : List Nat) (L P : Nat), S.length ≤ P →
        (∀ t : Nat, t ≤ P → bitPack L t n ∈ S) →
        M₁ * (P + 1) ^ B * (2 * n + P) * R ^ P < 2 ^ (L + 1) * (2 * D) ^ P →
        EventuallyPeriodicParity n)) := by
  constructor
  · intro S t₀ L P S_max heven hS_len hcov hS_max hcond
    obtain ⟨i₁, i₂, hi12, hi2P, hpack⟩ :=
      list_pigeonhole_nat_m60 P S (fun i => bitPack L (t₀ + i) n) hS_len hcov
    let t := t₀ + i₁
    let p := i₂ - i₁
    have hp : 1 ≤ p := by omega
    have htp : t + p = t₀ + i₂ := by omega
    have hpar_raw := bitPack_eq_imp_parity_eq_m60 L (t₀ + i₁) (t₀ + i₂) n hpack
    have hpar : ∀ j : Nat, j < L → parity (t + j) n = parity (t + p + j) n := by
      intro j hj
      rw [htp]
      exact hpar_raw j hj
    have heven_t : len2 n ≤ t - oddCount t n :=
      Nat.le_trans heven (evenCount_mono_m60 t₀ i₁ n)
    have hcrit := ((bernstein_critical_and_supercritical_parity_exclusion hn).1 t p L hp hpar).2.2 heven_t
    have hS_tp : oddCount (t + p) n ≤ S_max := by
      have hmono := oddCount_mono_m60 (t + p) (P - i₂) n
      have hsum : (t + p) + (P - i₂) = t₀ + P := by omega
      rw [hsum] at hmono
      exact Nat.le_trans hmono hS_max
    rcases hcond with hpow | hlin
    · let d := S_max - oddCount (t + p) n
      have hd_eq : oddCount (t + p) n + d = S_max := by omega
      have h23 : 2 ^ d ≤ 3 ^ d := pow2_le_pow3_m60 d
      have h1 : 2 ^ d * (2 * 3 ^ oddCount (t + p) n) ≤ 3 ^ d * (2 * 3 ^ oddCount (t + p) n) :=
        Nat.mul_le_mul_right _ h23
      have h3R : 3 ^ d * (2 * 3 ^ oddCount (t + p) n) = 2 * 3 ^ S_max := by
        rw [← hd_eq, Nat.pow_add 3]; ac_rfl
      have h2R : 2 ^ (L + S_max) = 2 ^ d * 2 ^ (L + oddCount (t + p) n) := by
        have hexp : L + S_max = d + (L + oddCount (t + p) n) := by omega
        rw [hexp, Nat.pow_add 2]
      rw [h3R] at h1
      have h2le : 2 ^ d * (2 * 3 ^ oddCount (t + p) n) ≤ 2 ^ d * 2 ^ (L + oddCount (t + p) n) := by
        rw [← h2R]; exact Nat.le_trans h1 hpow
      have hfin : 2 * 3 ^ oddCount (t + p) n ≤ 2 ^ (L + oddCount (t + p) n) :=
        Nat.le_of_mul_le_mul_left h2le (Nat.pow_pos (by decide))
      exact (hcrit.1 hfin).2
    · exact (hcrit.2 (by omega)).2
  · intro M₁ B D R _hM1 hD hDR hpoly
    have hC_bound := correctionTerm_poly_bound_DR hDR hpoly
    have horb_bound : ∀ k : Nat, 2 * (2 * D) ^ k * iterT k n ≤ M₁ * (k + 1) ^ B * (2 * n + k) * R ^ k := by
      intro k
      have hid := trajectory_identity k n
      have hS := hpoly 0 k
      simp only [iterT] at hS
      have hC := hC_bound k 0
      simp only [iterT] at hC
      have hmul2 : 2 * (2 * D) ^ k * iterT k n =
          2 * n * (D ^ k * 3 ^ oddCount k n) + 2 * D ^ k * correctionTerm k n := by
        have hL : 2 * (2 * D) ^ k * iterT k n = 2 * D ^ k * (2 ^ k * iterT k n) := by
          rw [Nat.mul_pow 2 D k]; ac_rfl
        rw [hL, hid, Nat.mul_add]
        have h1 : 2 * D ^ k * (3 ^ oddCount k n * n) = 2 * n * (D ^ k * 3 ^ oddCount k n) := by ac_rfl
        have h2 : 2 * D ^ k * correctionTerm k n = 2 * D ^ k * correctionTerm k n := rfl
        rw [h1, h2]
      have hterm1 : 2 * n * (D ^ k * 3 ^ oddCount k n) ≤ M₁ * (k + 1) ^ B * (2 * n) * R ^ k := by
        have h1 := Nat.mul_le_mul_left (2 * n) hS
        have hR : 2 * n * (M₁ * (k + 1) ^ B * R ^ k) = M₁ * (k + 1) ^ B * (2 * n) * R ^ k := by ac_rfl
        rwa [hR] at h1
      have hterm2 : 2 * D ^ k * correctionTerm k n ≤ M₁ * (k + 1) ^ B * k * R ^ k := by
        have hR : M₁ * (k + 1) ^ B * k * R ^ k = k * M₁ * (k + 1) ^ B * R ^ k := by ac_rfl
        rw [hR]
        exact hC
      have hR_sum : M₁ * (k + 1) ^ B * (2 * n) * R ^ k + M₁ * (k + 1) ^ B * k * R ^ k =
          M₁ * (k + 1) ^ B * (2 * n + k) * R ^ k := by
        rw [Nat.mul_add (M₁ * (k + 1) ^ B) (2 * n) k,
            Nat.add_mul (M₁ * (k + 1) ^ B * (2 * n)) (M₁ * (k + 1) ^ B * k) (R ^ k)]
      rw [hmul2, ← hR_sum]
      exact Nat.add_le_add hterm1 hterm2
    refine ⟨hC_bound, horb_bound, fun S L P hS_len hcov hlt_P => ?_⟩
    have hlt_k : ∀ k : Nat, k ≤ P → iterT k n < 2 ^ L := by
      intro k hkP
      have hbk := horb_bound k
      have h2D_pos : 0 < 2 * D := by omega
      have hpow_pos : 0 < (2 * D) ^ (P - k) := Nat.pow_pos h2D_pos
      have hm := Nat.mul_le_mul_right ((2 * D) ^ (P - k)) hbk
      have hL_eq : 2 * (2 * D) ^ k * iterT k n * (2 * D) ^ (P - k) =
          (2 * (2 * D) ^ P) * iterT k n := by
        have hsplit : (2 * D) ^ k * (2 * D) ^ (P - k) = (2 * D) ^ P := by
          rw [← Nat.pow_add (2 * D)]; congr 1; omega
        calc 2 * (2 * D) ^ k * iterT k n * (2 * D) ^ (P - k)
            = 2 * ((2 * D) ^ k * (2 * D) ^ (P - k)) * iterT k n := by ac_rfl
          _ = (2 * (2 * D) ^ P) * iterT k n := by rw [hsplit]
      have hR_pow : R ^ k * (2 * D) ^ (P - k) ≤ R ^ P := by
        have hpow_le : (2 * D) ^ (P - k) ≤ R ^ (P - k) := Nat.pow_le_pow_left hDR (P - k)
        have hmul := Nat.mul_le_mul_left (R ^ k) hpow_le
        rw [← Nat.pow_add R] at hmul
        have hkp : k + (P - k) = P := by omega
        rwa [hkp] at hmul
      have hmono1 : (k + 1) ^ B ≤ (P + 1) ^ B := Nat.pow_le_pow_left (by omega : k + 1 ≤ P + 1) B
      have hmono2 : M₁ * (k + 1) ^ B * (2 * n + k) ≤ M₁ * (P + 1) ^ B * (2 * n + P) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left M₁ hmono1) (by omega)
      have hR_le : M₁ * (k + 1) ^ B * (2 * n + k) * R ^ k * (2 * D) ^ (P - k) ≤
          M₁ * (P + 1) ^ B * (2 * n + P) * R ^ P := by
        have hassoc : M₁ * (k + 1) ^ B * (2 * n + k) * R ^ k * (2 * D) ^ (P - k) =
            (M₁ * (k + 1) ^ B * (2 * n + k)) * (R ^ k * (2 * D) ^ (P - k)) := by ac_rfl
        rw [hassoc]
        exact Nat.mul_le_mul hmono2 hR_pow
      rw [hL_eq] at hm
      have hlt_fin : (2 * (2 * D) ^ P) * iterT k n < (2 * (2 * D) ^ P) * 2 ^ L := by
        have hR_eq : 2 ^ (L + 1) * (2 * D) ^ P = (2 * (2 * D) ^ P) * 2 ^ L := by
          rw [Nat.pow_succ 2 L]; ac_rfl
        rw [hR_eq] at hlt_P
        exact Nat.lt_of_le_of_lt (Nat.le_trans hm hR_le) hlt_P
      exact Nat.lt_of_mul_lt_mul_left hlt_fin
    obtain ⟨t₁, t₂, ht12, ht2P, hpack⟩ :=
      list_pigeonhole_nat_m60 P S (fun t => bitPack L t n) hS_len hcov
    have hpar := bitPack_eq_imp_parity_eq_m60 L t₁ t₂ n hpack
    have heq := iterT_eq_of_parity_window_eq_m60 (hlt_k t₁ (by omega)) (hlt_k t₂ ht2P) hpar
    have hp_eq : t₁ + (t₂ - t₁) = t₂ := by omega
    exact evPer_of_iterT_eq_m60 (t := t₁) (p := t₂ - t₁) (by omega) (by rw [hp_eq]; exact heq)

/-- **S3-C1b-2 (Zero-Entropy Collapse / Positive Topological Entropy Lower Bound `≥ 1/(B+1)`)**:
    Assume `1 ≤ n`, `1 ≤ M₁`, `B : Nat`, and `n` has polynomial deviation `B` along all shifts:
    `∀ t m : Nat, 3 ^ oddCount m (iterT t n) ≤ M₁ * (m + 1) ^ B * 2 ^ m`.
    If `n` is aperiodic (`¬ EventuallyPeriodicParity n`, in particular any divergent orbit):
    1. (**Exponential subword-complexity lower bound**): For every `L : Nat` and every `S : List Nat`
       covering `bitPack L t n` for all `t ≤ S.length` (in particular any global cover `HasParityWordCover n L S`):
       `2 ^ (L + 1) ≤ M₁ * (S.length + 1) ^ B * (2 * n + S.length)` and
       `2 ^ (L + 1) ≤ 2 * n * M₁ * (S.length + 1) ^ (B + 1)`
       (i.e. `p_b(L) ≥ Ω(2^{L/(B+1)})`, topological entropy `≥ 1/(B+1)`!).
    2. (**Zero-entropy / sub-exponential collapse**): Equivalently, if there exist `L : Nat` and
       `S : List Nat` covering `bitPack L t n` for all `t ≤ S.length` with
       `2 * n * M₁ * (S.length + 1) ^ (B + 1) < 2 ^ (L + 1)`, then `EventuallyPeriodicParity n`. -/
theorem poly_deviation_positive_entropy_and_zero_entropy_collapse
    {n M₁ B : Nat} (hn : 1 ≤ n) (hM1 : 1 ≤ M₁)
    (hpoly : ∀ t m : Nat, 3 ^ oddCount m (iterT t n) ≤ M₁ * (m + 1) ^ B * 2 ^ m) :
    (¬ EventuallyPeriodicParity n →
      ∀ (L : Nat) (S : List Nat),
        (∀ t : Nat, t ≤ S.length → bitPack L t n ∈ S) →
        2 ^ (L + 1) ≤ M₁ * (S.length + 1) ^ B * (2 * n + S.length) ∧
        2 ^ (L + 1) ≤ 2 * n * M₁ * (S.length + 1) ^ (B + 1)) ∧
    (∀ (L : Nat) (S : List Nat),
      (∀ t : Nat, t ≤ S.length → bitPack L t n ∈ S) →
      2 * n * M₁ * (S.length + 1) ^ (B + 1) < 2 ^ (L + 1) →
      EventuallyPeriodicParity n) := by
  have hcrit := (bernstein_critical_and_supercritical_parity_exclusion hn).2 M₁ B hM1 hpoly
  have hmono_bound : ∀ L : Nat, ∀ S : List Nat,
      M₁ * (S.length + 1) ^ B * (2 * n + S.length) ≤
        2 * n * M₁ * (S.length + 1) ^ (B + 1) := by
    intro L S
    have hS_le : S.length ≤ 2 * n * S.length := Nat.le_mul_of_pos_left S.length (by omega)
    have h2n_le : 2 * n + S.length ≤ 2 * n * (S.length + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hm := Nat.mul_le_mul_left (M₁ * (S.length + 1) ^ B) h2n_le
    have hR : M₁ * (S.length + 1) ^ B * (2 * n * (S.length + 1)) =
        2 * n * M₁ * (S.length + 1) ^ (B + 1) := by
      rw [Nat.pow_succ (S.length + 1) B]; ac_rfl
    rwa [hR] at hm
  have hpart2 : ∀ (L : Nat) (S : List Nat),
      (∀ t : Nat, t ≤ S.length → bitPack L t n ∈ S) →
      2 * n * M₁ * (S.length + 1) ^ (B + 1) < 2 ^ (L + 1) →
      EventuallyPeriodicParity n := by
    intro L S hcov hlt
    have hlt1 : M₁ * (S.length + 1) ^ B * (2 * n + S.length) < 2 ^ (L + 1) :=
      Nat.lt_of_le_of_lt (hmono_bound L S) hlt
    exact hcrit.2.2 S L S.length (Nat.le_refl _) hcov hlt1
  refine ⟨?_, hpart2⟩
  intro haper L S hcov
  have h1 : 2 ^ (L + 1) ≤ M₁ * (S.length + 1) ^ B * (2 * n + S.length) := by
    rcases Nat.lt_or_ge (M₁ * (S.length + 1) ^ B * (2 * n + S.length)) (2 ^ (L + 1)) with hlt | hge
    · exact absurd (hcrit.2.2 S L S.length (Nat.le_refl _) hcov hlt) haper
    · exact hge
  exact ⟨h1, Nat.le_trans h1 (hmono_bound L S)⟩

private theorem pow3_le_pow2_five_thirds (L : Nat) (hL : 40 ≤ L) :
    2 * 3 ^ ((5 * L) / 3) ≤ 2 ^ (L + (5 * L) / 3) := by
  let q := L / 3
  let r := L % 3
  have hdiv : 3 * q + r = L := by
    have h := Nat.div_add_mod L 3
    exact h
  have hr_lt : r < 3 := Nat.mod_lt L (by decide)
  have hq13 : 13 ≤ q := by omega
  have h243_le_256 : ∀ d : Nat, 243 ^ d ≤ 256 ^ d :=
    fun d => Nat.pow_le_pow_left (by decide : 243 ≤ 256) d
  have hbase0 : 2 * 243 ^ 14 ≤ 256 ^ 14 := by
    have h0 : 10 * 243 ^ 7 ≤ 7 * 256 ^ 7 := by decide
    have hsq := Nat.mul_le_mul h0 h0
    have hL_eq : (10 * 243 ^ 7) * (10 * 243 ^ 7) = 50 * (2 * 243 ^ 14) := by
      have h1 : (10 * 243 ^ 7) * (10 * 243 ^ 7) = (50 * 2) * (243 ^ 7 * 243 ^ 7) := by ac_rfl
      rw [h1, ← Nat.pow_add 243, Nat.mul_assoc]
    have hR_le : (7 * 256 ^ 7) * (7 * 256 ^ 7) ≤ 50 * 256 ^ 14 := by
      have h1 : (7 * 256 ^ 7) * (7 * 256 ^ 7) = 49 * (256 ^ 7 * 256 ^ 7) := by ac_rfl
      rw [h1, ← Nat.pow_add 256]
      exact Nat.mul_le_mul_right (256 ^ 14) (by decide : 49 ≤ 50)
    rw [hL_eq] at hsq
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans hsq hR_le) (by decide : 0 < 50)
  have hbase1 : 3 * 243 ^ 8 ≤ 2 * 256 ^ 8 := by decide
  have hbase2 : 27 * 243 ^ 12 ≤ 16 * 256 ^ 12 := by
    have h0 : 13 * 243 ^ 6 ≤ 10 * 256 ^ 6 := by decide
    have hsq := Nat.mul_le_mul h0 h0
    have hmul27 := Nat.mul_le_mul_left 27 hsq
    have hL_eq : 27 * ((13 * 243 ^ 6) * (13 * 243 ^ 6)) = 169 * (27 * 243 ^ 12) := by
      have h1 : 27 * ((13 * 243 ^ 6) * (13 * 243 ^ 6)) = 169 * (27 * (243 ^ 6 * 243 ^ 6)) := by
        rw [show (169 : Nat) = 13 * 13 from by decide]
      rw [h1, ← Nat.pow_add 243]
    have hR_le : 27 * ((10 * 256 ^ 6) * (10 * 256 ^ 6)) ≤ 169 * (16 * 256 ^ 12) := by
      have hL1 : 27 * ((10 * 256 ^ 6) * (10 * 256 ^ 6)) = 2700 * (256 ^ 6 * 256 ^ 6) := by
        rw [show (2700 : Nat) = 27 * (10 * 10) from by decide]
      have hR1 : 169 * (16 * 256 ^ 12) = 2704 * 256 ^ 12 := by
        rw [show (2704 : Nat) = 169 * 16 from by decide, Nat.mul_assoc]
      rw [hL1, ← Nat.pow_add 256, hR1]
      exact Nat.mul_le_mul_right (256 ^ 12) (by decide : 2700 ≤ 2704)
    rw [hL_eq] at hmul27
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans hmul27 hR_le) (by decide : 0 < 169)
  have h3_243 : ∀ m : Nat, 3 ^ (5 * m) = 243 ^ m := fun m => by rw [Nat.pow_mul 3 5 m]
  have h2_256 : ∀ m : Nat, 2 ^ (8 * m) = 256 ^ m := fun m => by rw [Nat.pow_mul 2 8 m]
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with hr0 | hr1 | hr2
  · have hq14 : 14 ≤ q := by omega
    let d := q - 14
    have hqd : 14 + d = q := by omega
    have hS : (5 * L) / 3 = 5 * q := by omega
    have hK : L + (5 * L) / 3 = 8 * q := by omega
    rw [hK, hS, h3_243, h2_256, ← hqd, Nat.pow_add 243, Nat.pow_add 256]
    have hm := Nat.mul_le_mul hbase0 (h243_le_256 d)
    have hL_eq : 2 * (243 ^ 14 * 243 ^ d) = (2 * 243 ^ 14) * 243 ^ d := by ac_rfl
    rwa [hL_eq]
  · have hq8 : 8 ≤ q := by omega
    let d := q - 8
    have hqd : 8 + d = q := by omega
    have hS : (5 * L) / 3 = 5 * q + 1 := by omega
    have hK : L + (5 * L) / 3 = 8 * q + 2 := by omega
    rw [hK, hS, Nat.pow_add 3, Nat.pow_one, h3_243, Nat.pow_add 2, h2_256,
        ← hqd, Nat.pow_add 243, Nat.pow_add 256]
    have hm := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hbase1 (h243_le_256 d))
    have hL_eq : 2 * (243 ^ 8 * 243 ^ d * 3) = 2 * ((3 * 243 ^ 8) * 243 ^ d) := by ac_rfl
    have hR_eq : 256 ^ 8 * 256 ^ d * 2 ^ 2 = 2 * ((2 * 256 ^ 8) * 256 ^ d) := by
      have h4 : (2 ^ 2 : Nat) = 2 * 2 := by decide
      rw [h4]; ac_rfl
    rwa [hL_eq, hR_eq]
  · have hq12 : 12 ≤ q := by omega
    let d := q - 12
    have hqd : 12 + d = q := by omega
    have hS : (5 * L) / 3 = 5 * q + 3 := by omega
    have hK : L + (5 * L) / 3 = 8 * q + 5 := by omega
    rw [hK, hS, Nat.pow_add 3, h3_243, Nat.pow_add 2, h2_256,
        ← hqd, Nat.pow_add 243, Nat.pow_add 256]
    have hm := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hbase2 (h243_le_256 d))
    have hL_eq : 2 * (243 ^ 12 * 243 ^ d * 3 ^ 3) = 2 * ((27 * 243 ^ 12) * 243 ^ d) := by
      rw [show (3 ^ 3 : Nat) = 27 from rfl]; ac_rfl
    have hR_eq : 256 ^ 12 * 256 ^ d * 2 ^ 5 = 2 * ((16 * 256 ^ 12) * 256 ^ d) := by
      have h32 : (2 ^ 5 : Nat) = 2 * 16 := by decide
      rw [h32]; ac_rfl
    rwa [hL_eq, hR_eq]

/-- **S3-C1c-rev (Breaking `C = 2` Linear Complexity for `α ≤ 5/6` & Scale-Invariance Frontier)**:
    1. (**Unconditional `C = 2` exclusion for odd density `≤ 5/6`, `40 ≤ L`**):
       For every `1 ≤ n`, if `t₀` reaches the even-step quota `len2 n ≤ t₀ - oddCount t₀ n`,
       and there exist `L : Nat` (`40 ≤ L`) and `S : List Nat` with `S.length ≤ 2 * L`
       covering `bitPack L (t₀ + i) n` for all `i ≤ 2 * L`, and `6 * oddCount (t₀ + 2 * L) n ≤ 5 * (2 * L)`
       (odd density `≤ 5/6 = 0.8333 < 0.8547`), then `EventuallyPeriodicParity n`.
       (Threshold `40 ≤ L` is sharp: at `L = 39`, `S_max = 65` violates `2 * 3^65 ≤ 2^104`.)
    2. (**Honest Scale-Invariance Obstruction above `α * C * (log₂ 3 - 1) ≥ 1`**):
       At `C = 3, α = 5/6` (`L = 2 * m, S_max = 5 * m, 1 ≤ m`), the post-even-quota window bound
       `2 * 3^{S_max} ≤ 2^{L + S_max}` is strictly false: `2 ^ (L + S_max) < 2 * 3 ^ S_max`. -/
theorem breaking_C2_linear_complexity_and_scale_invariance_obstruction :
    (∀ n : Nat, ∀ S : List Nat, ∀ t₀ L : Nat, 1 ≤ n → 40 ≤ L →
      len2 n ≤ t₀ - oddCount t₀ n →
      S.length ≤ 2 * L →
      (∀ i : Nat, i ≤ 2 * L → bitPack L (t₀ + i) n ∈ S) →
      6 * oddCount (t₀ + 2 * L) n ≤ 5 * (2 * L) →
      EventuallyPeriodicParity n) ∧
    (∀ m : Nat, 1 ≤ m →
      let L := 2 * m
      let S_max := 5 * m
      2 ^ (L + S_max) < 2 * 3 ^ S_max) := by
  constructor
  · intro n S t₀ L hn hL40 heven hS_len hcov hdens
    have hS_max : oddCount (t₀ + 2 * L) n ≤ (5 * L) / 3 := by omega
    exact (density_enhanced_bitPack_exclusion hn).1 S t₀ L (2 * L) ((5 * L) / 3)
      heven hS_len hcov hS_max (Or.inl (pow3_le_pow2_five_thirds L hL40))
  · intro m hm L S_max
    have hexp : L + S_max = 7 * m := by dsimp only [L, S_max]; omega
    have hSm : S_max = 5 * m := rfl
    rw [hexp, hSm, Nat.pow_mul 2 7 m, Nat.pow_mul 3 5 m]
    have h128 : (2 ^ 7 : Nat) < 3 ^ 5 := by decide
    have hpow : (2 ^ 7) ^ m < (3 ^ 5) ^ m := by
      clear hexp hSm L S_max
      induction m with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => rw [Nat.pow_one, Nat.pow_one]; exact h128
        | succ m' =>
          have hrec := ih (by omega)
          rw [Nat.pow_succ (2 ^ 7), Nat.pow_succ (3 ^ 5)]
          exact Nat.mul_lt_mul_of_lt_of_le hrec (Nat.le_of_lt h128) (Nat.pow_pos (by decide))
    omega

end CollatzResearch
