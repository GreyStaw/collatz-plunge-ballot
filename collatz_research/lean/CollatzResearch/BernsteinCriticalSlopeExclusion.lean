import CollatzResearch.BernsteinAperiodicThreeRegimeExclusion

/-!
# Round 2 — Half I Draft 1 (Route C1): `bernstein_critical_and_supercritical_parity_exclusion`

Pure `Init` Lean 4 formalization (zero Mathlib, zero `sorryAx`, zero `native_decide`):
1. `bitPack`: `L`-bit window integer encoding of parity bits `parity t n, ..., parity (t + L - 1) n`.
2. `bernstein_critical_and_supercritical_parity_exclusion`:
   - **Part 1a (Arbitrary-Density Two-Time `2^L`-Separation)**: Breaks the Round 1
     `3^r < 2^(r+e)` / `α < log_3 2` barrier completely via exact `2^L ∣ (y - x)` congruence
     of equal `L`-bit parity windows under three regimes:
     (i) unconditional `3^(t+p)*(n+1) ≤ 2^(t+p+L)`,
     (ii) sharp `5*len2 n + 3*(t+p) ≤ 5*L`, and
     (iii) post-even-quota `len2 n ≤ t - oddCount t n` with `2*3^S ≤ 2^(L+S)` or `3*S + 5 ≤ 5*L`.
   - **Part 1b (Critical-Slope `α = log_3 2` Polynomial Envelope & `bitPack` Pigeonhole)**:
     Derives the linear-in-`k` polynomial orbit envelope `2 * iterT k n ≤ M₁ * (k + 1)^B * (2 * n + k)`
     via 1-cocycle expansion (`correctionTerm_add`), and proves finite-window collision & `bitPack`
     pigeonhole exclusion forcing `EventuallyPeriodicParity n`.
-/

namespace CollatzResearch

/-- `L`-bit window packing of parity bits starting at step `t` from `n`. -/
def bitPack (L t n : Nat) : Nat :=
  match L with
  | 0 => 0
  | L + 1 => parity t n + 2 * bitPack L (t + 1) n

private theorem pow2_le_pow3_b1 (m : Nat) : 2 ^ m ≤ 3 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ 2, Nat.pow_succ 3]
    exact Nat.mul_le_mul ih (by decide)

private theorem oddCount_le_k_b1 (k n : Nat) : oddCount k n ≤ k := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    simp only [oddCount]
    have hp : parity k n ≤ 1 := by unfold parity; omega
    omega

private theorem evenCount_mono_b1 (t p n : Nat) :
    t - oddCount t n ≤ (t + p) - oddCount (t + p) n := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hs : t + (p + 1) = (t + p) + 1 := by omega
    rw [hs]
    simp only [oddCount]
    have hp : parity (t + p) n ≤ 1 := by unfold parity; omega
    have hle := oddCount_le_k_b1 (t + p) n
    omega

private theorem oddCount_mono_b1 (t p n : Nat) :
    oddCount t n ≤ oddCount (t + p) n := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hs : t + (p + 1) = (t + p) + 1 := by omega
    rw [hs]
    simp only [oddCount]
    omega

private theorem pow3_odd_b1 (s : Nat) : 3 ^ s % 2 = 1 := by
  induction s with
  | zero => decide
  | succ s ih => rw [Nat.pow_succ]; omega

private theorem euclid_pow2_dvd_b1 : ∀ (L S z : Nat), 2 ^ L ∣ 3 ^ S * z → 2 ^ L ∣ z := by
  intro L
  induction L with
  | zero => intro _ z _; exact Nat.one_dvd z
  | succ L ih =>
    intro S z hdvd
    rcases hdvd with ⟨q, hq⟩
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ L) 2] at hq
    have hmod : (3 ^ S * z) % 2 = 0 := by rw [hq, Nat.mul_assoc]; omega
    have h3odd := pow3_odd_b1 S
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

private theorem iterT_eq_of_parity_window_eq {n t₁ t₂ L : Nat}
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
    have hdvd : 2 ^ L ∣ y - x := euclid_pow2_dvd_b1 L (oddCount L y) (y - x) ⟨iterT L y - iterT L x, hdiff_eq.symm⟩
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
    have hdvd : 2 ^ L ∣ x - y := euclid_pow2_dvd_b1 L (oddCount L y) (x - y) ⟨iterT L x - iterT L y, hdiff_eq.symm⟩
    have hsub_zero : x - y = 0 := by
      rcases hdvd with ⟨q, hq⟩
      cases q with
      | zero => simpa using hq
      | succ q' =>
        have h1 : 2 ^ L ≤ 2 ^ L * (q' + 1) := Nat.le_mul_of_pos_right (2 ^ L) (by omega)
        omega
    dsimp only [x, y] at hyx hsub_zero
    omega

private theorem evPer_of_iterT_eq {n t p : Nat} (hp : 1 ≤ p)
    (heq : iterT (t + p) n = iterT t n) : EventuallyPeriodicParity n :=
  (evPer_parity_iff_evPer_orbit n).mpr ⟨t, p, hp, heq⟩

private theorem iterT_lt_pow2_of_len2_le {x L : Nat} (hx : 1 ≤ x) (hL : len2 x ≤ L) :
    x < 2 ^ L := by
  have hb := (pow2_len2_bounds hx).2.2
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hL
  omega

private theorem correctionTerm_poly_bound {n M₁ B : Nat}
    (hpoly : ∀ t m : Nat, 3 ^ oddCount m (iterT t n) ≤ M₁ * (m + 1) ^ B * 2 ^ m) :
    ∀ m t : Nat, 2 * correctionTerm m (iterT t n) ≤ m * M₁ * (m + 1) ^ B * 2 ^ m := by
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
    have hT1 : iterT 1 (iterT t n) = iterT (t + 1) n := by
      rw [iterT_add t 1 n]
    rw [hT1] at hadd
    have hih := ih (t + 1)
    have hp_poly := hpoly (t + 1) m
    have hpow_B : (m + 1) ^ B ≤ (m + 2) ^ B :=
      Nat.pow_le_pow_left (by omega : m + 1 ≤ m + 2) B
    by_cases hp0 : parity 0 (iterT t n) = 0
    · have hC1 : correctionTerm 1 (iterT t n) = 0 := by simp [correctionTerm, hp0]
      rw [hC1, Nat.mul_zero, Nat.zero_add, Nat.pow_one] at hadd
      have h2m : 2 * correctionTerm (m + 1) (iterT t n) =
          2 * (2 * correctionTerm m (iterT (t + 1) n)) := by rw [hadd]
      have hstep : 2 * (2 * correctionTerm m (iterT (t + 1) n)) ≤
          m * M₁ * (m + 1) ^ B * 2 ^ (m + 1) := by
        have h2pow : 2 * (m * M₁ * (m + 1) ^ B * 2 ^ m) =
            m * M₁ * (m + 1) ^ B * 2 ^ (m + 1) := by
          rw [Nat.pow_succ 2 m]; ac_rfl
        omega
      have hmono1 : m * M₁ * (m + 1) ^ B * 2 ^ (m + 1) ≤
          (m + 1) * M₁ * (m + 1) ^ B * 2 ^ (m + 1) := by
        exact Nat.mul_le_mul_right (2 ^ (m + 1))
          (Nat.mul_le_mul_right ((m + 1) ^ B) (Nat.mul_le_mul_right M₁ (by omega : m ≤ m + 1)))
      have hmono2 : (m + 1) * M₁ * (m + 1) ^ B * 2 ^ (m + 1) ≤
          (m + 1) * M₁ * (m + 2) ^ B * 2 ^ (m + 1) := by
        exact Nat.mul_le_mul_right (2 ^ (m + 1))
          (Nat.mul_le_mul_left ((m + 1) * M₁) hpow_B)
      exact Nat.le_trans (by rw [h2m]; exact hstep) (Nat.le_trans hmono1 hmono2)
    · have hp1 : parity 0 (iterT t n) = 1 := by unfold parity at hp0 ⊢; omega
      have hC1 : correctionTerm 1 (iterT t n) = 1 := by simp [correctionTerm, hp1]
      rw [hC1, Nat.mul_one, Nat.pow_one] at hadd
      have h2m : 2 * correctionTerm (m + 1) (iterT t n) =
          2 * 3 ^ oddCount m (iterT (t + 1) n) + 2 * (2 * correctionTerm m (iterT (t + 1) n)) := by
        rw [hadd]; omega
      have hterm1 : 2 * 3 ^ oddCount m (iterT (t + 1) n) ≤
          M₁ * (m + 1) ^ B * 2 ^ (m + 1) := by
        have h2pow : 2 * (M₁ * (m + 1) ^ B * 2 ^ m) =
            M₁ * (m + 1) ^ B * 2 ^ (m + 1) := by
          rw [Nat.pow_succ 2 m]; ac_rfl
        omega
      have hterm2 : 2 * (2 * correctionTerm m (iterT (t + 1) n)) ≤
          m * M₁ * (m + 1) ^ B * 2 ^ (m + 1) := by
        have h2pow : 2 * (m * M₁ * (m + 1) ^ B * 2 ^ m) =
            m * M₁ * (m + 1) ^ B * 2 ^ (m + 1) := by
          rw [Nat.pow_succ 2 m]; ac_rfl
        omega
      have hsum_eq : M₁ * (m + 1) ^ B * 2 ^ (m + 1) + m * M₁ * (m + 1) ^ B * 2 ^ (m + 1) =
          (m + 1) * M₁ * (m + 1) ^ B * 2 ^ (m + 1) := by
        have hm1 : 1 * (M₁ * (m + 1) ^ B * 2 ^ (m + 1)) + m * (M₁ * (m + 1) ^ B * 2 ^ (m + 1)) =
            (1 + m) * (M₁ * (m + 1) ^ B * 2 ^ (m + 1)) := by rw [Nat.add_mul]
        have hcomm : 1 + m = m + 1 := Nat.add_comm 1 m
        rw [Nat.one_mul, hcomm] at hm1
        have hR1 : m * M₁ * (m + 1) ^ B * 2 ^ (m + 1) =
            m * (M₁ * (m + 1) ^ B * 2 ^ (m + 1)) := by ac_rfl
        have hR2 : (m + 1) * M₁ * (m + 1) ^ B * 2 ^ (m + 1) =
            (m + 1) * (M₁ * (m + 1) ^ B * 2 ^ (m + 1)) := by ac_rfl
        rw [hR1, hR2, ← hm1]
      have hmono2 : (m + 1) * M₁ * (m + 1) ^ B * 2 ^ (m + 1) ≤
          (m + 1) * M₁ * (m + 2) ^ B * 2 ^ (m + 1) :=
        Nat.mul_le_mul_right (2 ^ (m + 1)) (Nat.mul_le_mul_left ((m + 1) * M₁) hpow_B)
      rw [h2m]
      exact Nat.le_trans (Nat.add_le_add hterm1 hterm2) (Nat.le_trans (Nat.le_of_eq hsum_eq) hmono2)

private theorem filter_length_lt_of_mem {α : Type} (p : α → Bool) :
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

private theorem mem_filter_of_mem {α : Type} (p : α → Bool) :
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

private theorem list_pigeonhole_nat :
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
      have hlt_len : S'.length < S.length := filter_length_lt_of_mem p S (f (P + 1)) hm_end hp_false
      have hlen' : S'.length ≤ P := by omega
      have hmem' : ∀ t : Nat, t ≤ P → f t ∈ S' := by
        intro t htP
        have hne : f t ≠ f (P + 1) := fun heq => hhit ⟨t, htP, heq⟩
        have hpt : p (f t) = true := by simp [p, hne]
        exact mem_filter_of_mem p S (f t) (hmem t (by omega)) hpt
      obtain ⟨t₁, t₂, hlt, hle, heq⟩ := ih S' f hlen' hmem'
      exact ⟨t₁, t₂, hlt, by omega, heq⟩

private theorem bitPack_eq_imp_parity_eq :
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

/-- **Round 2 — Half I Draft 1 (`Route C1`)**:
    Critical-slope (`α = log_3 2`) and arbitrary-density supercritical parity exclusion. -/
theorem bernstein_critical_and_supercritical_parity_exclusion
    {n : Nat} (hn : 1 ≤ n) :
    (∀ t p L : Nat, 1 ≤ p →
      (∀ j : Nat, j < L → parity (t + j) n = parity (t + p + j) n) →
      (3 ^ (t + p) * (n + 1) ≤ 2 ^ (t + p + L) →
        iterT (t + p) n = iterT t n ∧ EventuallyPeriodicParity n) ∧
      (5 * len2 n + 3 * (t + p) ≤ 5 * L →
        iterT (t + p) n = iterT t n ∧ EventuallyPeriodicParity n) ∧
      (len2 n ≤ t - oddCount t n →
        (2 * 3 ^ oddCount (t + p) n ≤ 2 ^ (L + oddCount (t + p) n) →
          iterT (t + p) n = iterT t n ∧ EventuallyPeriodicParity n) ∧
        (3 * oddCount (t + p) n + 5 ≤ 5 * L →
          iterT (t + p) n = iterT t n ∧ EventuallyPeriodicParity n))) ∧
    (∀ M₁ B : Nat, 1 ≤ M₁ →
      (∀ t m : Nat, 3 ^ oddCount m (iterT t n) ≤ M₁ * (m + 1) ^ B * 2 ^ m) →
      (∀ k : Nat, 2 * iterT k n ≤ M₁ * (k + 1) ^ B * (2 * n + k)) ∧
      (∀ t₁ t₂ L P : Nat, t₁ < t₂ → t₂ ≤ P →
        (∀ j : Nat, j < L → parity (t₁ + j) n = parity (t₂ + j) n) →
        M₁ * (P + 1) ^ B * (2 * n + P) < 2 ^ (L + 1) →
        iterT t₂ n = iterT t₁ n ∧ EventuallyPeriodicParity n) ∧
      (∀ (S : List Nat) (L P : Nat), S.length ≤ P →
        (∀ t : Nat, t ≤ P → bitPack L t n ∈ S) →
        M₁ * (P + 1) ^ B * (2 * n + P) < 2 ^ (L + 1) →
        EventuallyPeriodicParity n)) := by
  constructor
  · intro t p L hp hpar
    refine ⟨?_, ?_, ?_⟩
    · intro h3le
      have h2t : 2 ^ t * (iterT t n + 1) ≤ 3 ^ t * (n + 1) :=
        (iterT_sharp_pow32_envelope t hn).2.2.1
      have h2tp : 2 ^ (t + p) * (iterT (t + p) n + 1) ≤ 3 ^ (t + p) * (n + 1) :=
        (iterT_sharp_pow32_envelope (t + p) hn).2.2.1
      have h2tp_lt : iterT (t + p) n < 2 ^ L := by
        have h1 : 2 ^ (t + p) * (iterT (t + p) n + 1) ≤ 2 ^ (t + p) * 2 ^ L := by
          rw [← Nat.pow_add 2]
          exact Nat.le_trans h2tp h3le
        have h2 := Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos (by decide : 0 < 2))
        omega
      have h2t_lt : iterT t n < 2 ^ L := by
        have hmul3 : 3 ^ p * (2 ^ t * (iterT t n + 1)) ≤ 3 ^ (t + p) * (n + 1) := by
          have hL : 3 ^ p * (3 ^ t * (n + 1)) = 3 ^ (t + p) * (n + 1) := by
            rw [← Nat.mul_assoc, ← Nat.pow_add 3 p t, Nat.add_comm p t]
          rw [← hL]
          exact Nat.mul_le_mul_left (3 ^ p) h2t
        have hmul2 : 2 ^ (t + p) * (iterT t n + 1) ≤ 3 ^ p * (2 ^ t * (iterT t n + 1)) := by
          have hL : 2 ^ (t + p) * (iterT t n + 1) = 2 ^ p * (2 ^ t * (iterT t n + 1)) := by
            rw [Nat.pow_add 2 t p]; ac_rfl
          rw [hL]
          exact Nat.mul_le_mul_right _ (pow2_le_pow3_b1 p)
        have h1 : 2 ^ (t + p) * (iterT t n + 1) ≤ 2 ^ (t + p) * 2 ^ L := by
          rw [← Nat.pow_add 2]
          exact Nat.le_trans (Nat.le_trans hmul2 hmul3) h3le
        have h2 := Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos (by decide : 0 < 2))
        omega
      have heq := iterT_eq_of_parity_window_eq h2t_lt h2tp_lt hpar
      exact ⟨heq, evPer_of_iterT_eq hp heq⟩
    · intro hlin
      have hlen_t := (iterT_sharp_pow32_envelope t hn).2.2.2
      have hlen_tp := (iterT_sharp_pow32_envelope (t + p) hn).2.2.2
      have ht_le : len2 (iterT t n) ≤ L := by omega
      have htp_le : len2 (iterT (t + p) n) ≤ L := by omega
      have h2t_lt := iterT_lt_pow2_of_len2_le (iterT_pos t hn) ht_le
      have h2tp_lt := iterT_lt_pow2_of_len2_le (iterT_pos (t + p) hn) htp_le
      have heq := iterT_eq_of_parity_window_eq h2t_lt h2tp_lt hpar
      exact ⟨heq, evPer_of_iterT_eq hp heq⟩
    · intro heven_t
      have heven_tp : len2 n ≤ (t + p) - oddCount (t + p) n :=
        Nat.le_trans heven_t (evenCount_mono_b1 t p n)
      have hdrop_t := iterT_post_even_quota_exponential_drop hn heven_t
      have hdrop_tp := iterT_post_even_quota_exponential_drop hn heven_tp
      constructor
      · intro hpow
        have h2tp_lt : iterT (t + p) n < 2 ^ L := by
          have h1 : 2 ^ oddCount (t + p) n * (iterT (t + p) n + 1) ≤
              2 ^ oddCount (t + p) n * 2 ^ L := by
            rw [← Nat.pow_add 2, Nat.add_comm (oddCount (t + p) n) L]
            exact Nat.le_trans hdrop_tp.1 hpow
          have h2 := Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos (by decide : 0 < 2))
          omega
        have h2t_lt : iterT t n < 2 ^ L := by
          let d := oddCount (t + p) n - oddCount t n
          have hS_eq : oddCount t n + d = oddCount (t + p) n := by
            dsimp only [d]; have := oddCount_mono_b1 t p n; omega
          have h1 : 2 ^ oddCount (t + p) n * (iterT t n + 1) ≤
              2 * 3 ^ oddCount (t + p) n := by
            have hL : 2 ^ oddCount (t + p) n * (iterT t n + 1) =
                2 ^ d * (2 ^ oddCount t n * (iterT t n + 1)) := by
              rw [← hS_eq, Nat.pow_add 2]; ac_rfl
            have hR : 2 * 3 ^ oddCount (t + p) n = 3 ^ d * (2 * 3 ^ oddCount t n) := by
              rw [← hS_eq, Nat.pow_add 3]; ac_rfl
            have hm1 : 2 ^ d * (2 ^ oddCount t n * (iterT t n + 1)) ≤
                3 ^ d * (2 ^ oddCount t n * (iterT t n + 1)) :=
              Nat.mul_le_mul_right _ (pow2_le_pow3_b1 d)
            have hm2 : 3 ^ d * (2 ^ oddCount t n * (iterT t n + 1)) ≤
                3 ^ d * (2 * 3 ^ oddCount t n) :=
              Nat.mul_le_mul_left (3 ^ d) hdrop_t.1
            rw [hL, hR]
            exact Nat.le_trans hm1 hm2
          have h2 : 2 ^ oddCount (t + p) n * (iterT t n + 1) ≤
              2 ^ oddCount (t + p) n * 2 ^ L := by
            rw [← Nat.pow_add 2, Nat.add_comm (oddCount (t + p) n) L]
            exact Nat.le_trans h1 hpow
          have h3 := Nat.le_of_mul_le_mul_left h2 (Nat.pow_pos (by decide : 0 < 2))
          omega
        have heq := iterT_eq_of_parity_window_eq h2t_lt h2tp_lt hpar
        exact ⟨heq, evPer_of_iterT_eq hp heq⟩
      · intro hlin
        have hmono := oddCount_mono_b1 t p n
        have ht_le : len2 (iterT t n) ≤ L := by have := hdrop_t.2; omega
        have htp_le : len2 (iterT (t + p) n) ≤ L := by have := hdrop_tp.2; omega
        have h2t_lt := iterT_lt_pow2_of_len2_le (iterT_pos t hn) ht_le
        have h2tp_lt := iterT_lt_pow2_of_len2_le (iterT_pos (t + p) hn) htp_le
        have heq := iterT_eq_of_parity_window_eq h2t_lt h2tp_lt hpar
        exact ⟨heq, evPer_of_iterT_eq hp heq⟩
  · intro M₁ B _hM1 hpoly
    have horb_bound : ∀ k : Nat, 2 * iterT k n ≤ M₁ * (k + 1) ^ B * (2 * n + k) := by
      intro k
      have hid := trajectory_identity k n
      have hS := hpoly 0 k
      simp only [iterT] at hS
      have hC := correctionTerm_poly_bound hpoly k 0
      simp only [iterT] at hC
      have hmul2 : 2 ^ k * (2 * iterT k n) =
          2 * 3 ^ oddCount k n * n + 2 * correctionTerm k n := by
        have hL : 2 ^ k * (2 * iterT k n) = 2 * (2 ^ k * iterT k n) := by ac_rfl
        rw [hL, hid, Nat.mul_add, ← Nat.mul_assoc 2 (3 ^ oddCount k n) n]
      have hterm1 : 2 * 3 ^ oddCount k n * n ≤ M₁ * (k + 1) ^ B * (2 * n) * 2 ^ k := by
        have h1 : 2 * n * 3 ^ oddCount k n ≤ 2 * n * (M₁ * (k + 1) ^ B * 2 ^ k) :=
          Nat.mul_le_mul_left (2 * n) hS
        have hL : 2 * 3 ^ oddCount k n * n = 2 * n * 3 ^ oddCount k n := by ac_rfl
        have hR : M₁ * (k + 1) ^ B * (2 * n) * 2 ^ k = 2 * n * (M₁ * (k + 1) ^ B * 2 ^ k) := by
          ac_rfl
        rw [hL, hR]
        exact h1
      have hterm2 : 2 * correctionTerm k n ≤ M₁ * (k + 1) ^ B * k * 2 ^ k := by
        have hR : M₁ * (k + 1) ^ B * k * 2 ^ k = k * M₁ * (k + 1) ^ B * 2 ^ k := by ac_rfl
        rw [hR]
        exact hC
      have hsum : 2 ^ k * (2 * iterT k n) ≤ 2 ^ k * (M₁ * (k + 1) ^ B * (2 * n + k)) := by
        have hR : 2 ^ k * (M₁ * (k + 1) ^ B * (2 * n + k)) =
            M₁ * (k + 1) ^ B * (2 * n) * 2 ^ k + M₁ * (k + 1) ^ B * k * 2 ^ k := by
          rw [Nat.mul_add (M₁ * (k + 1) ^ B) (2 * n) k,
              Nat.mul_add (2 ^ k) (M₁ * (k + 1) ^ B * (2 * n)) (M₁ * (k + 1) ^ B * k),
              Nat.mul_comm (2 ^ k) (M₁ * (k + 1) ^ B * (2 * n)),
              Nat.mul_comm (2 ^ k) (M₁ * (k + 1) ^ B * k)]
        rw [hR, hmul2]
        exact Nat.add_le_add hterm1 hterm2
      exact Nat.le_of_mul_le_mul_left hsum (Nat.pow_pos (by decide : 0 < 2))
    have hwin_eq : ∀ t₁ t₂ L P : Nat, t₁ < t₂ → t₂ ≤ P →
        (∀ j : Nat, j < L → parity (t₁ + j) n = parity (t₂ + j) n) →
        M₁ * (P + 1) ^ B * (2 * n + P) < 2 ^ (L + 1) →
        iterT t₂ n = iterT t₁ n ∧ EventuallyPeriodicParity n := by
      intro t₁ t₂ L P ht12 ht2P hpar hlt_P
      have hlt_k : ∀ k : Nat, k ≤ P → iterT k n < 2 ^ L := by
        intro k hkP
        have hbk := horb_bound k
        have hpow : (k + 1) ^ B ≤ (P + 1) ^ B :=
          Nat.pow_le_pow_left (by omega : k + 1 ≤ P + 1) B
        have hmono1 : M₁ * (k + 1) ^ B * (2 * n + k) ≤ M₁ * (P + 1) ^ B * (2 * n + k) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left M₁ hpow)
        have hmono2 : M₁ * (P + 1) ^ B * (2 * n + k) ≤ M₁ * (P + 1) ^ B * (2 * n + P) :=
          Nat.mul_le_mul_left _ (by omega : 2 * n + k ≤ 2 * n + P)
        have h2lt : 2 * iterT k n < 2 * 2 ^ L := by
          rw [Nat.pow_succ 2 L, Nat.mul_comm (2 ^ L) 2] at hlt_P
          exact Nat.lt_of_le_of_lt (Nat.le_trans hbk (Nat.le_trans hmono1 hmono2)) hlt_P
        omega
      have h1 := hlt_k t₁ (by omega)
      have h2 := hlt_k t₂ ht2P
      have heq := iterT_eq_of_parity_window_eq h1 h2 hpar
      have hp_eq : t₁ + (t₂ - t₁) = t₂ := by omega
      have hev := evPer_of_iterT_eq (t := t₁) (p := t₂ - t₁) (by omega) (by rw [hp_eq]; exact heq)
      exact ⟨heq, hev⟩
    refine ⟨horb_bound, hwin_eq, ?_⟩
    intro S L P hS_len hmem hlt_P
    obtain ⟨t₁, t₂, ht12, ht2P, hpack⟩ :=
      list_pigeonhole_nat P S (fun t => bitPack L t n) hS_len hmem
    have hpar := bitPack_eq_imp_parity_eq L t₁ t₂ n hpack
    exact (hwin_eq t₁ t₂ L P ht12 ht2P hpar hlt_P).2

end CollatzResearch
