import PxqCycles.Core

/-!
# PxqCycles.QuadraticReciprocityMorphic: Pillar 1 — Unconditional Quadratic-Reciprocity
& Morphic-Christoffel Commutator Obstructions

Zero `Mathlib`, zero `sorry`, zero `axiom`, zero `native_decide`, **zero `Classical.choice`**
(axioms strictly inside `{propext, Quot.sound}`). Zero Baker/LMN/Rhin bounds, zero numerical search.

## Main Constructive Theorems
1. **Constructive Fermat's Little Theorem & General Gauss's Lemma** (`gauss_lemma_mod`):
   For any odd prime `p` and `m ≥ 1` with `¬ (p ∣ m)`, `(m^((p-1)/2) : Int) ≡ (-1)^(negCount m p) (mod p)`.
2. **Five Constructive Quadratic Reciprocity Character Laws**:
   - `-1 (mod 4)`: `prime_dvd_prim_sq_add_sq_mod4` (`p ∣ x² + y² → p % 4 = 1`)
   - `+2 (mod 8)`: `prime_dvd_prim_a2_sub_2b2_mod8` (`p ∣ |x² - 2y²| → p % 8 = 1 ∨ p % 8 = 7`)
   - `-2 (mod 8)`: `prime_dvd_prim_a2_plus_2b2_mod8` (`p ∣ x² + 2y² → p % 8 = 1 ∨ p % 8 = 3`)
   - `+5 (mod 5)`: `prime_dvd_prim_a2_sub_5b2_mod5` (`p ∣ |x² - 5y²| → p % 5 = 1 ∨ p % 5 = 4`)
   - `+10 (mod 40)`: `prime_dvd_prim_a2_sub_10b2_mod40` (`(10/p) = +1`)
3. **Constructive Elementary Nagell/Catalan Lemma** (`pow2_sub_pow7_eq_one_iff`):
   `2^N - 7^r = 1 ↔ N = 3 ∧ r = 1`.
4. **Rotation-Difference Prime-Character Obstructions**:
   - Universal mod-4 obstruction for ALL `b ≡ 1 (mod 4)` (including `5x+1`): every nonzero rotation
     difference has a prime `p ≡ 3 (mod 4)` (cannot be `2^i b^j (x² + y²)`).
   - Parity-refined `5x+1` obstructions: `2 ∤ N → ∃ p ≡ 2,3 (mod 5)`, `2 ∤ r → ∃ p ≡ 3,5 (mod 8)`,
     `2 ∣ r → ∃ p ≡ 5,7 (mod 8)`, `N % 2 ≠ r % 2 → ∃ p, (10/p) = -1`.
   - `3x+d` obstruction for every odd `d` free of primes `≡ 5, 7 (mod 8)` (calibrated against `3x+5`, `3x+7`).
   - `7x+1` obstructions: `2 ∣ N → 3 ∣ D`, `2 ∣ r → D % 8 = 7`.
5. **Generalized Morphic-Christoffel Commutator Master Theorem & Infinite Non-Sturmian Families**:
   - `morphic_christoffel_commutator_dvd_ab`: `D'_V ∣ |Γ_{a,b}(u, v)|` and `D'_V ∣ coreAb a b |Γ_{a,b}(u, v)|`.
   - Universal smooth family `Γ_{a,b}(1^{k+1} 0^t, 1^k 0^t) = -(a^t - 1) a^k b^k`.
   - Unconditional Christoffel exclusions for `b ≡ 1 (mod 4)` (ZERO cycles, even `x0 = 1`), `7x+1`, `3x+d`.
   - Spanning infinite non-Sturmian families for `5x+1` (`α_m`, `β_m`), `7x+1` (Mersenne `t=3` & even-weight),
     and `3x+d` (`μ_k, ν_k, ρ_k`).
-/

namespace PxqCycles

/-! ## Section 1: Constructive Primality & Multiplicative Character Splitting -/

theorem dvd_of_gcd_one_mul_right {d a b : Nat} (hcop : Nat.gcd d b = 1) (hdvd : d ∣ a * b) :
    d ∣ a := by
  rw [Nat.mul_comm] at hdvd
  exact dvd_of_gcd_one_mul_left hcop hdvd

theorem prime_coprime_of_not_dvd {p a : Nat} (hp : IsPrime p) (hnd : ¬ (p ∣ a)) :
    Nat.gcd p a = 1 := by
  rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | hp'
  · exact h1
  · exfalso; exact hnd (hp' ▸ Nat.gcd_dvd_right p a)

theorem prime_dvd_mul_iff {p a b : Nat} (hp : IsPrime p) :
    p ∣ a * b ↔ p ∣ a ∨ p ∣ b := by
  constructor
  · intro hab
    by_cases ha : p ∣ a
    · exact Or.inl ha
    · exact Or.inr (dvd_of_gcd_one_mul_left (prime_coprime_of_not_dvd hp ha) hab)
  · rintro (ha | hb)
    · exact Nat.dvd_trans ha (Nat.dvd_mul_right a b)
    · exact Nat.dvd_trans hb (Nat.dvd_mul_left b a)

theorem prime_dvd_pow {p a k : Nat} (hp : IsPrime p) (h : p ∣ a ^ k) : p ∣ a := by
  induction k with
  | zero =>
    have h1 : p ∣ 1 := by simpa using h
    have := Nat.le_of_dvd (by decide) h1
    have := hp.1; omega
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rcases (prime_dvd_mul_iff hp).mp h with h1 | h2
    · exact ih h1
    · exact h2

private def findDivAux (n d : Nat) : Nat :=
  if h : d < n then
    if n % d = 0 then d else findDivAux n (d + 1)
  else n
termination_by n - d

private theorem findDivAux_spec (n : Nat) :
    ∀ k d : Nat, n - d = k → 2 ≤ d → d ≤ n →
    (∀ t, 2 ≤ t → t < d → ¬ (t ∣ n)) →
    let p := findDivAux n d
    IsPrime p ∧ p ∣ n := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro d hk hd2 hdn hno
    unfold findDivAux
    by_cases hlt : d < n
    · rw [dif_pos hlt]
      by_cases hmod : n % d = 0
      · change IsPrime (if n % d = 0 then d else findDivAux n (d + 1)) ∧ _
        rw [if_pos hmod]
        have hdn' : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
        refine ⟨⟨hd2, fun q hq => ?_⟩, hdn'⟩
        by_cases hq1 : q = 1
        · exact Or.inl hq1
        · by_cases hq0 : q = 0
          · subst hq0; rcases hq with ⟨t, ht⟩; simp at ht; omega
          · have hqle : q ≤ d := Nat.le_of_dvd (by omega) hq
            by_cases hqd : q = d
            · exact Or.inr hqd
            · exfalso; exact hno q (by omega) (by omega) (Nat.dvd_trans hq hdn')
      · change IsPrime (if n % d = 0 then d else findDivAux n (d + 1)) ∧ _
        rw [if_neg hmod]
        apply ih (n - (d + 1)) (by omega) (d + 1) rfl (by omega) (by omega)
        intro t ht2 htlt htdiv
        by_cases htd : t = d
        · subst htd; exact hmod (Nat.mod_eq_zero_of_dvd htdiv)
        · exact hno t ht2 (by omega) htdiv
    · rw [dif_neg hlt]
      have hdn_eq : d = n := by omega
      refine ⟨⟨by omega, fun q hq => ?_⟩, Nat.dvd_refl n⟩
      by_cases hq1 : q = 1
      · exact Or.inl hq1
      · by_cases hq0 : q = 0
        · subst hq0; rcases hq with ⟨t, ht⟩; simp at ht; omega
        · have hqle : q ≤ n := Nat.le_of_dvd (by omega) hq
          by_cases hqn : q = n
          · exact Or.inr hqn
          · exfalso; exact hno q (by omega) (by omega) hq

theorem exists_prime_dvd {n : Nat} (hn : 2 ≤ n) : ∃ p : Nat, IsPrime p ∧ p ∣ n :=
  ⟨findDivAux n 2, findDivAux_spec n (n - 2) 2 rfl (by decide) hn (fun _ h1 h2 => by omega)⟩

/-- Constructive multiplicative character splitting: if `bad : Nat → Prop` is decidable,
    `good` is closed under multiplication mod `m`, and `bad D` holds (with `D ≥ 2`),
    then `D` has a prime divisor `p` satisfying `bad p`. -/
theorem exists_prime_of_mod_bad (good : Nat → Bool)
    (hmul : ∀ a b : Nat, good a = true → good b = true → good (a * b) = true) :
    ∀ D : Nat, 2 ≤ D → good D = false → ∃ p : Nat, IsPrime p ∧ p ∣ D ∧ good p = false := by
  intro D
  induction D using Nat.strongRecOn with
  | ind D ih =>
    intro hD2 hbad
    obtain ⟨p, hp, hpdvd⟩ := exists_prime_dvd hD2
    cases hgp : good p with
    | false => exact ⟨p, hp, hpdvd, hgp⟩
    | true =>
      rcases hpdvd with ⟨q, hq⟩
      have hq_pos : 1 ≤ q := by
        cases q with | zero => simp at hq; omega | succ _ => omega
      have hq_ne1 : q ≠ 1 := by
        intro h1; subst h1; simp at hq; rw [← hq] at hgp; rw [hbad] at hgp; exact Bool.noConfusion hgp
      have hq2 : 2 ≤ q := by omega
      have hq_lt : q < D := by
        have hp2 := hp.1
        have h1 : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp2
        omega
      have hq_bad : good q = false := by
        cases hgq : good q with
        | false => rfl
        | true =>
          have hmul' := hmul p q hgp hgq
          rw [← hq, hbad] at hmul'; exact Bool.noConfusion hmul'
      obtain ⟨r, hrp, hrdvd, hrbad⟩ := ih q hq_lt hq2 hq_bad
      exact ⟨r, hrp, Nat.dvd_trans hrdvd ⟨p, by rw [Nat.mul_comm]; exact hq⟩, hrbad⟩

private theorem odd_of_dvd_odd {p D : Nat} (hD : D % 2 = 1) (hdvd : p ∣ D) : p % 2 = 1 := by
  rcases hdvd with ⟨q, hq⟩
  have hm := Nat.mul_mod p q 2; rw [← hq, hD] at hm
  by_cases hp0 : p % 2 = 0
  · rw [hp0, Nat.zero_mul] at hm; omega
  · omega

theorem exists_prime_3_mod4 {D : Nat} (hmod : D % 4 = 3) :
    ∃ p : Nat, IsPrime p ∧ p ∣ D ∧ p % 4 = 3 := by
  let good : Nat → Bool := fun n => decide (n % 4 = 1)
  have hmul : ∀ a b, good a = true → good b = true → good (a * b) = true := by
    intro a b ha hb
    have ha' : a % 4 = 1 := decide_eq_true_eq.mp ha
    have hb' : b % 4 = 1 := decide_eq_true_eq.mp hb
    exact decide_eq_true_eq.mpr (by rw [Nat.mul_mod, ha', hb'])
  obtain ⟨p, hp, hpdvd, hpbad⟩ := exists_prime_of_mod_bad good hmul D (by omega)
    (by simp [good, hmod])
  have hp_odd : p % 2 = 1 := odd_of_dvd_odd (by omega) hpdvd
  have hpne1 : p % 4 ≠ 1 := by intro h; simp [good, h] at hpbad
  exact ⟨p, hp, hpdvd, by omega⟩

theorem exists_prime_5_or_7_mod8 {D : Nat} (hmod : D % 8 = 5 ∨ D % 8 = 7) :
    ∃ p : Nat, IsPrime p ∧ p ∣ D ∧ (p % 8 = 5 ∨ p % 8 = 7) := by
  let good : Nat → Bool := fun n => decide (n % 8 = 1 ∨ n % 8 = 3)
  have hmul : ∀ a b, good a = true → good b = true → good (a * b) = true := by
    intro a b ha hb
    have ha' := decide_eq_true_eq.mp ha
    have hb' := decide_eq_true_eq.mp hb
    apply decide_eq_true_eq.mpr
    rw [Nat.mul_mod]
    rcases ha' with h | h <;> rcases hb' with k | k <;> rw [h, k] <;> decide
  obtain ⟨p, hp, hpdvd, hpbad⟩ := exists_prime_of_mod_bad good hmul D (by omega)
    (by dsimp [good]; apply decide_eq_false; omega)
  have hp_odd : p % 2 = 1 := odd_of_dvd_odd (by omega) hpdvd
  have hpne : ¬ (p % 8 = 1 ∨ p % 8 = 3) := by
    intro h; have : good p = true := decide_eq_true_eq.mpr h; rw [hpbad] at this; exact Bool.noConfusion this
  exact ⟨p, hp, hpdvd, by omega⟩

theorem exists_prime_3_or_5_mod8 {D : Nat} (hmod : D % 8 = 3 ∨ D % 8 = 5) :
    ∃ p : Nat, IsPrime p ∧ p ∣ D ∧ (p % 8 = 3 ∨ p % 8 = 5) := by
  let good : Nat → Bool := fun n => decide (n % 8 = 1 ∨ n % 8 = 7)
  have hmul : ∀ a b, good a = true → good b = true → good (a * b) = true := by
    intro a b ha hb
    have ha' := decide_eq_true_eq.mp ha
    have hb' := decide_eq_true_eq.mp hb
    apply decide_eq_true_eq.mpr
    rw [Nat.mul_mod]
    rcases ha' with h | h <;> rcases hb' with k | k <;> rw [h, k] <;> decide
  obtain ⟨p, hp, hpdvd, hpbad⟩ := exists_prime_of_mod_bad good hmul D (by omega)
    (by dsimp [good]; apply decide_eq_false; omega)
  have hp_odd : p % 2 = 1 := odd_of_dvd_odd (by omega) hpdvd
  have hpne : ¬ (p % 8 = 1 ∨ p % 8 = 7) := by
    intro h; have : good p = true := decide_eq_true_eq.mpr h; rw [hpbad] at this; exact Bool.noConfusion this
  exact ⟨p, hp, hpdvd, by omega⟩

theorem exists_prime_2_or_3_mod5 {D : Nat} (hmod : D % 5 = 2 ∨ D % 5 = 3) :
    ∃ p : Nat, IsPrime p ∧ p ∣ D ∧ (p % 5 = 2 ∨ p % 5 = 3) := by
  let good : Nat → Bool := fun n => decide (n % 5 = 1 ∨ n % 5 = 4)
  have hmul : ∀ a b, good a = true → good b = true → good (a * b) = true := by
    intro a b ha hb
    have ha' := decide_eq_true_eq.mp ha
    have hb' := decide_eq_true_eq.mp hb
    apply decide_eq_true_eq.mpr
    rw [Nat.mul_mod]
    rcases ha' with h | h <;> rcases hb' with k | k <;> rw [h, k] <;> decide
  obtain ⟨p, hp, hpdvd, hpbad⟩ := exists_prime_of_mod_bad good hmul D (by omega)
    (by dsimp [good]; apply decide_eq_false; omega)
  have hp_nz : p % 5 ≠ 0 := by
    rcases hpdvd with ⟨q, hq⟩
    have hm := Nat.mul_mod p q 5; rw [← hq] at hm
    intro h0; rw [h0, Nat.zero_mul] at hm; omega
  have hpne : ¬ (p % 5 = 1 ∨ p % 5 = 4) := by
    intro h; have : good p = true := decide_eq_true_eq.mpr h; rw [hpbad] at this; exact Bool.noConfusion this
  exact ⟨p, hp, hpdvd, by omega⟩

/-- Character `(10/n)` on integers coprime to `10`: `good10 n = true` iff
    `n % 8 ∈ {1, 7} ↔ n % 5 ∈ {1, 4}` (and `gcd(n, 10) = 1`). -/
def chi10Plus (n : Nat) : Bool :=
  let r8 := n % 8
  let r5 := n % 5
  decide ((r8 = 1 ∨ r8 = 7) ∧ (r5 = 1 ∨ r5 = 4) ∨ (r8 = 3 ∨ r8 = 5) ∧ (r5 = 2 ∨ r5 = 3))

def chi10Minus (n : Nat) : Bool :=
  let r8 := n % 8
  let r5 := n % 5
  decide ((r8 = 1 ∨ r8 = 7) ∧ (r5 = 2 ∨ r5 = 3) ∨ (r8 = 3 ∨ r8 = 5) ∧ (r5 = 1 ∨ r5 = 4))

private theorem chi10Plus_mod40 (n : Nat) : chi10Plus n = chi10Plus (n % 40) := by
  unfold chi10Plus
  have h8 : (n % 40) % 8 = n % 8 := by
    have h40 := Nat.div_add_mod n 40
    have heq : n = 8 * (5 * (n / 40)) + n % 40 := by omega
    conv => rhs; rw [heq, Nat.mul_add_mod]
  have h5 : (n % 40) % 5 = n % 5 := by
    have h40 := Nat.div_add_mod n 40
    have heq : n = 5 * (8 * (n / 40)) + n % 40 := by omega
    conv => rhs; rw [heq, Nat.mul_add_mod]
  rw [h8, h5]

private theorem chi10Minus_mod40 (n : Nat) : chi10Minus n = chi10Minus (n % 40) := by
  unfold chi10Minus
  have h8 : (n % 40) % 8 = n % 8 := by
    have h40 := Nat.div_add_mod n 40
    have heq : n = 8 * (5 * (n / 40)) + n % 40 := by omega
    conv => rhs; rw [heq, Nat.mul_add_mod]
  have h5 : (n % 40) % 5 = n % 5 := by
    have h40 := Nat.div_add_mod n 40
    have heq : n = 5 * (8 * (n / 40)) + n % 40 := by omega
    conv => rhs; rw [heq, Nat.mul_add_mod]
  rw [h8, h5]

private theorem chi10_table_check :
    (∀ k < 40, chi10Minus k = true → k % 2 = 1 ∧ k % 5 ≠ 0 ∧ 2 ≤ k ∧ chi10Plus k = false) ∧
    (∀ k < 40, k % 2 = 1 → k % 5 ≠ 0 → chi10Plus k = false → chi10Minus k = true) := by
  decide

theorem exists_prime_chi10_minus {D : Nat} (hD : chi10Minus D = true) :
    ∃ p : Nat, IsPrime p ∧ p ∣ D ∧ chi10Minus p = true := by
  have hD40_lt : D % 40 < 40 := Nat.mod_lt D (by decide)
  have hD40_m : chi10Minus (D % 40) = true := by rwa [← chi10Minus_mod40]
  obtain ⟨hD2m, hD5m, hDge2m, hDplus_f⟩ := chi10_table_check.1 (D % 40) hD40_lt hD40_m
  have hD_cop2 : D % 2 = 1 := by
    have h40 := Nat.div_add_mod D 40; omega
  have hD_cop5 : D % 5 ≠ 0 := by
    have h40 := Nat.div_add_mod D 40; omega
  have hD2 : 2 ≤ D := by
    have h40 := Nat.div_add_mod D 40; omega
  have hmul : ∀ a b, chi10Plus a = true → chi10Plus b = true → chi10Plus (a * b) = true := by
    intro a b ha hb
    have hmul40 : ∀ x < 40, ∀ y < 40, chi10Plus x = true → chi10Plus y = true → chi10Plus (x * y) = true := by decide
    rw [chi10Plus_mod40 (a * b), Nat.mul_mod, ← chi10Plus_mod40]
    exact hmul40 (a % 40) (Nat.mod_lt a (by decide)) (b % 40) (Nat.mod_lt b (by decide))
      (by rwa [← chi10Plus_mod40]) (by rwa [← chi10Plus_mod40])
  have hD_false : chi10Plus D = false := by rw [chi10Plus_mod40]; exact hDplus_f
  obtain ⟨p, hp, hpdvd, hpbad⟩ := exists_prime_of_mod_bad chi10Plus hmul D hD2 hD_false
  have hp_odd : p % 2 = 1 := odd_of_dvd_odd hD_cop2 hpdvd
  have hp_nz5 : p % 5 ≠ 0 := by
    rcases hpdvd with ⟨q, hq⟩
    have hm := Nat.mul_mod p q 5; rw [← hq] at hm
    intro h0; rw [h0, Nat.zero_mul] at hm; omega
  refine ⟨p, hp, hpdvd, ?_⟩
  rw [chi10Minus_mod40]
  have hp40 := Nat.div_add_mod p 40
  exact chi10_table_check.2 (p % 40) (Nat.mod_lt p (by decide)) (by omega) (by omega) (by rwa [← chi10Plus_mod40])

/-! ## Section 2: Constructive Fermat's Little Theorem -/

private theorem binCoeff_self (n : Nat) : binCoeff n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hgt : ∀ a b, a < b → binCoeff a b = 0 := by
      intro a; induction a with
      | zero => intro b hb; cases b with | zero => omega | succ _ => rfl
      | succ a iha =>
        intro b hb; cases b with
        | zero => omega
        | succ b' => simp only [binCoeff, iha b' (by omega), iha (b' + 1) (by omega)]
    simp only [binCoeff, ih, hgt n (n + 1) (by omega), Nat.add_zero]

private theorem mul_binCoeff_succ (n k : Nat) :
    (k + 1) * binCoeff (n + 1) (k + 1) = (n + 1) * binCoeff n k := by
  induction n generalizing k with
  | zero => cases k with | zero => decide | succ _ => simp [binCoeff]
  | succ n ih =>
    cases k with
    | zero =>
      have hone : ∀ m, binCoeff m 1 = m := by
        intro m; induction m with | zero => rfl | succ m ihm => simp [binCoeff, ihm]; omega
      simp [binCoeff, hone]; omega
    | succ k' =>
      conv => lhs; rw [binCoeff]
      rw [Nat.mul_add]
      have h1 := ih k'
      have h2 := ih (k' + 1)
      have hl1 : (k' + 1 + 1) * binCoeff (n + 1) (k' + 1) =
          (k' + 1) * binCoeff (n + 1) (k' + 1) + binCoeff (n + 1) (k' + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hl1, h1, h2]
      have hbin : binCoeff (n + 1) (k' + 1) = binCoeff n k' + binCoeff n (k' + 1) := rfl
      rw [hbin]
      have hr : (n + 1 + 1) * (binCoeff n k' + binCoeff n (k' + 1)) =
          (n + 1) * binCoeff n k' + binCoeff n k' + (n + 1) * binCoeff n (k' + 1) + binCoeff n (k' + 1) := by
        rw [Nat.mul_add (n + 1 + 1), Nat.add_mul (n + 1) 1 (binCoeff n k'),
            Nat.add_mul (n + 1) 1 (binCoeff n (k' + 1)), Nat.one_mul, Nat.one_mul]
        omega
      change (n + 1) * binCoeff n k' + (binCoeff n k' + binCoeff n (k' + 1)) +
          (n + 1) * binCoeff n (k' + 1) = (n + 1 + 1) * (binCoeff n k' + binCoeff n (k' + 1))
      omega

private theorem prime_dvd_binCoeff {p k : Nat} (hp : IsPrime p) (hk1 : 1 ≤ k) (hkp : k < p) :
    p ∣ binCoeff p k := by
  have hp_eq : p = (p - 1) + 1 := by have := hp.1; omega
  have hk_eq : k = (k - 1) + 1 := by omega
  have hmul := mul_binCoeff_succ (p - 1) (k - 1)
  rw [← hp_eq, ← hk_eq] at hmul
  have hdvd : p ∣ k * binCoeff p k := ⟨binCoeff (p - 1) (k - 1), hmul⟩
  have hnd : ¬ (p ∣ k) := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  exact dvd_of_gcd_one_mul_left (prime_coprime_of_not_dvd hp hnd) hdvd

private def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

private theorem sumRange_mul_left (c : Nat) (f : Nat → Nat) (n : Nat) :
    sumRange (fun i => c * f i) n = c * sumRange f n := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp only [sumRange, ih, Nat.mul_add]

private theorem sumRange_dvd {p : Nat} (f : Nat → Nat) (n : Nat)
    (h : ∀ i < n, p ∣ f i) : p ∣ sumRange f n := by
  induction n with
  | zero => exact Nat.dvd_zero p
  | succ n ih =>
    simp only [sumRange]
    exact Nat.dvd_add (ih fun i hi => h i (by omega)) (h n (by omega))

private theorem binomial_expansion_one (a n : Nat) :
    (a + 1) ^ n = sumRange (fun k => binCoeff n k * a ^ k) (n + 1) := by
  induction n with
  | zero => simp [sumRange, binCoeff]
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_comm ((a + 1) ^ n) (a + 1), ih, Nat.add_mul, Nat.one_mul,
        ← sumRange_mul_left a]
    have hshift : ∀ m : Nat,
        sumRange (fun k => binCoeff (n + 1) k * a ^ k) (m + 1) =
          1 + sumRange (fun k => binCoeff n k * a ^ (k + 1)) m +
            sumRange (fun k => binCoeff n (k + 1) * a ^ (k + 1)) m := by
      intro m; induction m with
      | zero => simp [sumRange, binCoeff]
      | succ m ihm => simp only [sumRange, binCoeff, Nat.add_mul] at ihm ⊢; omega
    have hsplit_right : sumRange (fun k => binCoeff n k * a ^ k) (n + 1) =
        1 + sumRange (fun k => binCoeff n (k + 1) * a ^ (k + 1)) n := by
      have hgen : ∀ m : Nat, sumRange (fun k => binCoeff n k * a ^ k) (m + 1) =
          1 + sumRange (fun k => binCoeff n (k + 1) * a ^ (k + 1)) m := by
        intro m; induction m with
        | zero => simp [sumRange, binCoeff]
        | succ m ihm =>
          change sumRange (fun k => binCoeff n k * a ^ k) (m + 1) + binCoeff n (m + 1) * a ^ (m + 1) =
            1 + (sumRange (fun k => binCoeff n (k + 1) * a ^ (k + 1)) m + binCoeff n (m + 1) * a ^ (m + 1))
          rw [ihm]; omega
      exact hgen n
    have hmul_a : sumRange (fun k => a * (binCoeff n k * a ^ k)) (n + 1) =
        sumRange (fun k => binCoeff n k * a ^ (k + 1)) (n + 1) := by
      suffices ∀ m : Nat, sumRange (fun k => a * (binCoeff n k * a ^ k)) m =
          sumRange (fun k => binCoeff n k * a ^ (k + 1)) m from this (n + 1)
      intro m; induction m with
      | zero => rfl
      | succ m ihm => simp only [sumRange, ihm, Nat.pow_succ]; ac_rfl
    have hlast_zero : binCoeff n (n + 1) = 0 := by
      have hgt : ∀ x y, x < y → binCoeff x y = 0 := by
        intro x; induction x with
        | zero => intro y hy; cases y with | zero => omega | succ _ => rfl
        | succ x ihx =>
          intro y hy; cases y with | zero => omega | succ y' =>
            simp only [binCoeff, ihx y' (by omega), ihx (y' + 1) (by omega)]
      exact hgt n (n + 1) (by omega)
    rw [hshift (n + 1), hmul_a, hsplit_right]
    simp only [sumRange, hlast_zero, Nat.zero_mul, Nat.add_zero]
    omega

theorem fermat_little_mod {p : Nat} (hp : IsPrime p) (a : Nat) :
    a ^ p % p = a % p := by
  induction a with
  | zero =>
    have hp0 : 0 < p := by have := hp.1; omega
    rw [Nat.zero_pow hp0]
  | succ a ih =>
    have hexp := binomial_expansion_one a p
    have hsplit : sumRange (fun k => binCoeff p k * a ^ k) (p + 1) =
        1 + sumRange (fun k => binCoeff p (k + 1) * a ^ (k + 1)) (p - 1) + a ^ p := by
      have hpeq : p + 1 = ((p - 1) + 1) + 1 := by have := hp.1; omega
      have hgen : ∀ m : Nat, sumRange (fun k => binCoeff p k * a ^ k) (m + 1) =
          1 + sumRange (fun k => binCoeff p (k + 1) * a ^ (k + 1)) m := by
        intro m; induction m with
        | zero => simp [sumRange, binCoeff]
        | succ m ihm =>
          change sumRange (fun k => binCoeff p k * a ^ k) (m + 1) + binCoeff p (m + 1) * a ^ (m + 1) =
            1 + (sumRange (fun k => binCoeff p (k + 1) * a ^ (k + 1)) m + binCoeff p (m + 1) * a ^ (m + 1))
          rw [ihm]; omega
      rw [hpeq, sumRange, hgen (p - 1)]
      have hp1 : (p - 1) + 1 = p := by have := hp.1; omega
      rw [hp1, binCoeff_self, Nat.one_mul]
    have hmid_dvd : p ∣ sumRange (fun k => binCoeff p (k + 1) * a ^ (k + 1)) (p - 1) := by
      apply sumRange_dvd
      intro i hi
      exact Nat.dvd_trans (prime_dvd_binCoeff hp (by omega) (by have := hp.1; omega))
        (Nat.dvd_mul_right _ _)
    rcases hmid_dvd with ⟨q, hq⟩
    rw [hexp, hsplit, hq]
    have hmod : (1 + p * q + a ^ p) % p = (a ^ p + 1) % p := by
      have h1 : 1 + p * q + a ^ p = (a ^ p + 1) + p * q := by omega
      rw [h1, Nat.add_mul_mod_self_left]
    rw [hmod, Nat.add_mod, ih, ← Nat.add_mod]

theorem fermat_little_pow_pred {p a : Nat} (hp : IsPrime p) (hnd : ¬ (p ∣ a)) :
    a ^ (p - 1) % p = 1 := by
  have hflt := fermat_little_mod hp a
  have hp_eq : p = (p - 1) + 1 := by have := hp.1; omega
  have ha_mod : a ^ p = a ^ (p - 1) * a := by conv => lhs; rw [hp_eq, Nat.pow_succ]
  rw [ha_mod] at hflt
  have h1le : 1 ≤ a ^ (p - 1) := by
    by_cases ha0 : a = 0
    · subst ha0; exact False.elim (hnd (Nat.dvd_zero p))
    · exact Nat.pow_pos (by omega)
  have hdvd : p ∣ (a ^ (p - 1) - 1) * a := by
    have heq : (a ^ (p - 1) - 1) * a + a = a ^ (p - 1) * a := by
      rw [Nat.mul_sub_right_distrib, Nat.one_mul]
      have hle : a ≤ a ^ (p - 1) * a := Nat.le_mul_of_pos_left a h1le
      omega
    have hmod_add := Nat.add_mod ((a ^ (p - 1) - 1) * a) a p
    rw [heq, hflt] at hmod_add
    have hp_pos : 0 < p := by have := hp.1; omega
    have hlt1 : ((a ^ (p - 1) - 1) * a) % p < p := Nat.mod_lt _ hp_pos
    have hlt2 : a % p < p := Nat.mod_lt _ hp_pos
    have hmod0 : ((a ^ (p - 1) - 1) * a) % p = 0 := by
      by_cases hsum : ((a ^ (p - 1) - 1) * a) % p + a % p < p
      · rw [Nat.mod_eq_of_lt hsum] at hmod_add; omega
      · have hwrap : (((a ^ (p - 1) - 1) * a) % p + a % p) % p =
            (((a ^ (p - 1) - 1) * a) % p + a % p) - p := by
          have heq' : ((a ^ (p - 1) - 1) * a) % p + a % p =
              ((((a ^ (p - 1) - 1) * a) % p + a % p) - p) + p := by omega
          conv => lhs; rw [heq']
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hwrap] at hmod_add; omega
    exact Nat.dvd_of_mod_eq_zero hmod0
  have hdvd1 : p ∣ a ^ (p - 1) - 1 :=
    dvd_of_gcd_one_mul_right (prime_coprime_of_not_dvd hp hnd) hdvd
  have hpm : (a ^ (p - 1) - 1) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd1
  have hadd1 : (a ^ (p - 1) - 1) + 1 = a ^ (p - 1) := by omega
  have hp2 := hp.1
  rw [← hadd1, Nat.add_mod, hpm, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]

/-! ## Section 3: General Constructive Gauss's Lemma & Five Quadratic Reciprocity Laws -/

private def listProdNat : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProdNat xs

private def listProdInt : List Int → Int
  | [] => 1
  | x :: xs => x * listProdInt xs

private theorem listProdNat_erase {x : Nat} :
    ∀ {l : List Nat}, x ∈ l → listProdNat l = x * listProdNat (l.erase x) := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons y ys ih =>
    intro hmem
    by_cases hxy : y = x
    · subst hxy; simp [List.erase, listProdNat]
    · have hbeq : (y == x) = false := by
        cases h : (y == x) with
        | false => rfl
        | true => exfalso; exact hxy (eq_of_beq h)
      simp only [List.erase, hbeq, listProdNat]
      have hmem' : x ∈ ys := by
        rcases List.mem_cons.mp hmem with rfl | hys
        · exfalso; exact hxy rfl
        · exact hys
      rw [ih hmem']; ac_rfl

private theorem listProdNat_append_cons (p q : List Nat) (x : Nat) :
    listProdNat (p ++ x :: q) = x * listProdNat (p ++ q) := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    change a * listProdNat (as ++ x :: q) = x * (a * listProdNat (as ++ q))
    rw [ih]; ac_rfl

private theorem nodup_remove_mid {α : Type} :
    ∀ (p q : List α) (x : α), (p ++ x :: q).Nodup → (p ++ q).Nodup := by
  intro p
  induction p with
  | nil =>
    intro q x h
    simp only [List.nil_append, List.nodup_cons] at h
    exact h.2
  | cons a as ih =>
    intro q x h
    simp only [List.cons_append, List.nodup_cons] at h ⊢
    refine ⟨fun hm => h.1 ?_, ih q x h.2⟩
    rcases List.mem_append.mp hm with h1 | h2
    · exact List.mem_append_left (x :: q) h1
    · exact List.mem_append_right as (List.mem_cons_of_mem x h2)

private theorem listProdNat_eq_of_nodup_subset_len :
    ∀ (l1 l2 : List Nat), l1.Nodup → l2.Nodup → l1.length = l2.length →
    (∀ x ∈ l1, x ∈ l2) → listProdNat l1 = listProdNat l2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 _ _ hlen _
    cases l2 with | nil => rfl | cons _ _ => exact False.elim (Nat.noConfusion hlen)
  | cons x xs ih =>
    intro l2 hnd1 hnd2 hlen hsub
    simp only [List.nodup_cons] at hnd1
    have hx2 : x ∈ l2 := hsub x (List.mem_cons_self x xs)
    rcases List.append_of_mem hx2 with ⟨p, q, rfl⟩
    have hprod2 : listProdNat (p ++ x :: q) = x * listProdNat (p ++ q) := listProdNat_append_cons p q x
    have hnd2' : (p ++ q).Nodup := nodup_remove_mid p q x hnd2
    have hlen' : xs.length = (p ++ q).length := by
      simp only [List.length_cons, List.length_append] at hlen ⊢; omega
    have hsub' : ∀ y ∈ xs, y ∈ p ++ q := by
      intro y hy
      have hyne : y ≠ x := fun h => hnd1.1 (h ▸ hy)
      have hy2 : y ∈ p ++ x :: q := hsub y (List.mem_cons_of_mem x hy)
      rcases List.mem_append.mp hy2 with hp | hxq
      · exact List.mem_append_left q hp
      · rcases List.mem_cons.mp hxq with rfl | hq
        · exact False.elim (hyne rfl)
        · exact List.mem_append_right p hq
    rw [listProdNat, hprod2, ih (p ++ q) hnd1.2 hnd2' hlen' hsub']

private theorem listProdNat_range_succ_not_dvd {p : Nat} (hp : IsPrime p) :
    ∀ m < p, ¬ (p ∣ listProdNat ((List.range m).map (· + 1))) := by
  intro m
  induction m with
  | zero =>
    intro _ h
    have h1 : p ∣ 1 := by simpa [listProdNat] using h
    have := Nat.le_of_dvd (by decide) h1; have := hp.1; omega
  | succ m ih =>
    intro hmp hdvd
    rw [List.range_succ, List.map_append] at hdvd
    have happ : ∀ l1 l2 : List Nat, listProdNat (l1 ++ l2) = listProdNat l1 * listProdNat l2 := by
      intro l1 l2; induction l1 with
      | nil => simp [listProdNat]
      | cons a as iha => simp [listProdNat, iha, Nat.mul_assoc]
    rw [happ] at hdvd
    simp only [List.map_cons, List.map_nil, listProdNat, Nat.mul_one] at hdvd
    rcases (prime_dvd_mul_iff hp).mp hdvd with h1 | h2
    · exact ih (by omega) h1
    · have := Nat.le_of_dvd (Nat.succ_pos m) h2; omega

private theorem int_pow_zero (a : Int) : a ^ 0 = 1 := rfl
private theorem int_pow_one (a : Int) : a ^ 1 = a := by rw [Int.pow_succ, int_pow_zero, Int.one_mul]
private theorem int_pow_two (a : Int) : a ^ 2 = a * a := by rw [Int.pow_succ, int_pow_one]

private theorem int_pow_add (a : Int) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, int_pow_zero, Int.mul_one]
  | succ n ih => rw [Nat.add_succ, Int.pow_succ, ih, Int.pow_succ, Int.mul_assoc]

private theorem int_pow_mul (a : Int) (m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => rw [Nat.mul_zero, int_pow_zero, int_pow_zero]
  | succ n ih => rw [Nat.mul_succ, int_pow_add, ih, Int.pow_succ]

private theorem int_mul_pow (a b : Int) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Int.pow_succ, ih, Int.pow_succ, Int.pow_succ]; ac_rfl

private theorem int_ofNat_pow (a n : Nat) : ((a ^ n : Nat) : Int) = (a : Int) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.pow_succ, Int.ofNat_mul, ih, Int.pow_succ]

private theorem int_one_pow (n : Nat) : (1 : Int) ^ n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Int.pow_succ, ih, Int.mul_one]

/-- Gauss's Lemma negation counter: number of `k ∈ {1, ..., (p-1)/2}` with `(m * k) % p > (p-1)/2`. -/
def gaussNegCount (m p : Nat) : Nat :=
  let h := (p - 1) / 2
  ((List.range h).filter (fun i => decide (h < (m * (i + 1)) % p))).length

/-- **Constructive General Gauss's Lemma (`gauss_lemma_dvd`)**:
    For any odd prime `p` and `m ≥ 1` with `¬ (p ∣ m)`,
    `(p : Int) ∣ (m : Int)^((p - 1) / 2) - (-1 : Int)^(gaussNegCount m p)`. -/
theorem gauss_lemma_dvd {p m : Nat} (hp : IsPrime p) (hp_odd : p % 2 = 1) (hnd : ¬ (p ∣ m)) :
    (p : Int) ∣ ((m ^ ((p - 1) / 2) : Nat) : Int) - (-1 : Int) ^ (gaussNegCount m p) := by
  let h := (p - 1) / 2
  have hp_eq : 2 * h + 1 = p := by have := hp.1; omega
  let r : Nat → Nat := fun k => (m * k) % p
  let s : Nat → Nat := fun k => if r k ≤ h then r k else p - r k
  have hr_nz : ∀ k, 1 ≤ k → k ≤ h → 1 ≤ r k ∧ r k < p := by
    intro k hk1 hkh
    have hlt : r k < p := Nat.mod_lt _ (by have := hp.1; omega)
    refine ⟨?_, hlt⟩
    match Nat.decEq (r k) 0 with
    | isTrue h0 =>
      exfalso
      have hdvd : p ∣ m * k := Nat.dvd_of_mod_eq_zero h0
      rcases (prime_dvd_mul_iff hp).mp hdvd with hm | hk
      · exact hnd hm
      · have := Nat.le_of_dvd (by omega) hk; omega
    | isFalse h0 => omega
  have hs_bounds : ∀ k, 1 ≤ k → k ≤ h → 1 ≤ s k ∧ s k ≤ h := by
    intro k hk1 hkh
    obtain ⟨h1, h2⟩ := hr_nz k hk1 hkh
    dsimp [s]
    match Nat.decLe (r k) h with
    | isTrue hle => rw [if_pos hle]; exact ⟨h1, hle⟩
    | isFalse hgt => rw [if_neg hgt]; exact ⟨by omega, by omega⟩
  -- Injectivity of s on {1, ..., h}
  have hs_inj : ∀ i j, i < h → j < h → s (i + 1) = s (j + 1) → i = j := by
    intro i j hi hj heq
    obtain ⟨hri1, hri2⟩ := hr_nz (i + 1) (by omega) (by omega)
    obtain ⟨hrj1, hrj2⟩ := hr_nz (j + 1) (by omega) (by omega)
    have hmod_or : (p : Int) ∣ (m : Int) * ((i + 1 : Nat) : Int) - (m : Int) * ((j + 1 : Nat) : Int) ∨
        (p : Int) ∣ (m : Int) * ((i + 1 : Nat) : Int) + (m : Int) * ((j + 1 : Nat) : Int) := by
      have hdiv_r : ∀ k : Nat, (p : Int) ∣ ((m * k : Nat) : Int) - (r k : Int) := fun k => by
        refine ⟨((m * k) / p : Nat), ?_⟩
        have hd := Nat.div_add_mod (m * k) p
        have hI : (p : Int) * (((m * k) / p : Nat) : Int) + (r k : Int) = ((m * k : Nat) : Int) := by
          exact_mod_cast hd
        omega
      have h1 := hdiv_r (i + 1)
      have h2 := hdiv_r (j + 1)
      dsimp [s] at heq
      match Nat.decLe (r (i + 1)) h, Nat.decLe (r (j + 1)) h with
      | isTrue ci, isTrue cj =>
        rw [if_pos ci, if_pos cj] at heq
        left
        rcases h1 with ⟨q1, hq1⟩; rcases h2 with ⟨q2, hq2⟩
        refine ⟨q1 - q2, ?_⟩
        have hri : (r (i + 1) : Int) = (r (j + 1) : Int) := by exact_mod_cast heq
        rw [Int.mul_sub]; simp only [Int.ofNat_mul] at hq1 hq2; omega
      | isTrue ci, isFalse cj =>
        rw [if_pos ci, if_neg cj] at heq
        right
        rcases h1 with ⟨q1, hq1⟩; rcases h2 with ⟨q2, hq2⟩
        refine ⟨q1 + q2 + 1, ?_⟩
        have hsum : (r (i + 1) : Int) + (r (j + 1) : Int) = (p : Int) := by omega
        rw [Int.mul_add, Int.mul_add, Int.mul_one]; simp only [Int.ofNat_mul] at hq1 hq2; omega
      | isFalse ci, isTrue cj =>
        rw [if_neg ci, if_pos cj] at heq
        right
        rcases h1 with ⟨q1, hq1⟩; rcases h2 with ⟨q2, hq2⟩
        refine ⟨q1 + q2 + 1, ?_⟩
        have hsum : (r (i + 1) : Int) + (r (j + 1) : Int) = (p : Int) := by omega
        rw [Int.mul_add, Int.mul_add, Int.mul_one]; simp only [Int.ofNat_mul] at hq1 hq2; omega
      | isFalse ci, isFalse cj =>
        rw [if_neg ci, if_neg cj] at heq
        left
        rcases h1 with ⟨q1, hq1⟩; rcases h2 with ⟨q2, hq2⟩
        refine ⟨q1 - q2, ?_⟩
        have hri : (r (i + 1) : Int) = (r (j + 1) : Int) := by omega
        rw [Int.mul_sub]; simp only [Int.ofNat_mul] at hq1 hq2; omega
    rcases hmod_or with hsub | hadd
    · have hfac : (p : Int) ∣ (m : Int) * (((i + 1 : Nat) : Int) - ((j + 1 : Nat) : Int)) := by
        rwa [← Int.mul_sub] at hsub
      have hdvd_abs : p ∣ m * natAbsDiff i j := by
        have habs : (((m * natAbsDiff i j : Nat) : Int)) =
            if i ≤ j then -((m : Int) * (((i + 1 : Nat) : Int) - ((j + 1 : Nat) : Int)))
            else (m : Int) * (((i + 1 : Nat) : Int) - ((j + 1 : Nat) : Int)) := by
          unfold natAbsDiff
          match Nat.decLe i j with
          | isTrue hij =>
            simp only [hij, ↓reduceIte, Int.ofNat_mul]
            have : ((j - i : Nat) : Int) = -(((i + 1 : Nat) : Int) - ((j + 1 : Nat) : Int)) := by omega
            rw [this, Int.mul_neg]
          | isFalse hij =>
            simp only [hij, ↓reduceIte, Int.ofNat_mul]
            have : ((i - j : Nat) : Int) = ((i + 1 : Nat) : Int) - ((j + 1 : Nat) : Int) := by omega
            rw [this]
        apply Int.ofNat_dvd.mp
        rw [habs]
        match Nat.decLe i j with
        | isTrue hij => rw [if_pos hij]; exact Int.dvd_neg.mpr hfac
        | isFalse hij => rw [if_neg hij]; exact hfac
      have hdiv_d : p ∣ natAbsDiff i j :=
        dvd_of_gcd_one_mul_left (prime_coprime_of_not_dvd hp hnd) hdvd_abs
      unfold natAbsDiff at hdiv_d
      match Nat.decLe i j with
      | isTrue hij =>
        rw [if_pos hij] at hdiv_d
        match Nat.decEq i j with
        | isTrue heq' => exact heq'
        | isFalse hne' =>
          have hlt_ij : i < j := Nat.lt_of_le_of_ne hij hne'
          have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt_ij) hdiv_d; omega
      | isFalse hij =>
        rw [if_neg hij] at hdiv_d
        have hlt_ji : j < i := Nat.lt_of_not_ge hij
        have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt_ji) hdiv_d; omega
    · have hdvd_sum : p ∣ m * (i + 1 + (j + 1)) := by
        apply Int.ofNat_dvd.mp
        have heqI : ((m * (i + 1 + (j + 1)) : Nat) : Int) =
            (m : Int) * ((i + 1 : Nat) : Int) + (m : Int) * ((j + 1 : Nat) : Int) := by
          rw [Int.ofNat_mul, Int.ofNat_add, Int.mul_add]
        rwa [heqI]
      have hdvd2 : p ∣ (i + 1 + (j + 1)) :=
        dvd_of_gcd_one_mul_left (prime_coprime_of_not_dvd hp hnd) hdvd_sum
      have := Nat.le_of_dvd (by omega) hdvd2; omega
  -- Product of s(1..h) equals product of 1..h
  let ls := (List.range h).map (fun i => s (i + 1))
  let lid := (List.range h).map (· + 1)
  have hnd_range : ∀ n : Nat, (List.range n).Nodup := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ]
      have happ : ∀ {α : Type} (l : List α) (x : α), l.Nodup → x ∉ l → (l ++ [x]).Nodup := by
        intro α l x hl hx
        induction l with
        | nil => simp
        | cons a as iha =>
          simp only [List.nodup_cons] at hl
          simp only [List.cons_append, List.nodup_cons]
          refine ⟨fun hm => ?_, iha hl.2 (fun h => hx (List.mem_cons_of_mem a h))⟩
          rcases List.mem_append.mp hm with has | hax
          · exact hl.1 has
          · simp at hax; subst hax; exact hx (List.mem_cons_self a as)
      exact happ (List.range n) n ih (by simp)
  have hnd_id : lid.Nodup := by
    dsimp [lid]
    have hmap : ∀ {α β : Type} (f : α → β) (l : List α), (∀ a b, a ∈ l → b ∈ l → f a = f b → a = b) →
        l.Nodup → (l.map f).Nodup := by
      intro α β f l hinj hnd
      induction l with
      | nil => simp
      | cons a as iha =>
        simp only [List.nodup_cons] at hnd
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, iha (fun x y hx hy => hinj x y (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem a hy)) hnd.2⟩
        rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
        have heq := hinj b a (List.mem_cons_of_mem a hb) (List.mem_cons_self a as) hba
        exact hnd.1 (heq ▸ hb)
    exact hmap (· + 1) (List.range h) (fun a b _ _ hab => Nat.succ.inj hab) (hnd_range h)
  have hnd_s : ls.Nodup := by
    dsimp [ls]
    have hmap : ∀ {α β : Type} (f : α → β) (l : List α), (∀ a b, a ∈ l → b ∈ l → f a = f b → a = b) →
        l.Nodup → (l.map f).Nodup := by
      intro α β f l hinj hnd
      induction l with
      | nil => simp
      | cons a as iha =>
        simp only [List.nodup_cons] at hnd
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, iha (fun x y hx hy => hinj x y (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem a hy)) hnd.2⟩
        rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
        have heq := hinj b a (List.mem_cons_of_mem a hb) (List.mem_cons_self a as) hba
        exact hnd.1 (heq ▸ hb)
    exact hmap (fun i => s (i + 1)) (List.range h)
      (fun a b ha hb => hs_inj a b (List.mem_range.mp ha) (List.mem_range.mp hb)) (hnd_range h)
  have hsub_ls : ∀ x ∈ ls, x ∈ lid := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    have hi_lt : i < h := List.mem_range.mp hi
    obtain ⟨hs1, hsh⟩ := hs_bounds (i + 1) (by omega) (by omega)
    exact List.mem_map.mpr ⟨s (i + 1) - 1, List.mem_range.mpr (by omega), by omega⟩
  have hprod_eq : listProdNat ls = listProdNat lid :=
    listProdNat_eq_of_nodup_subset_len ls lid hnd_s hnd_id (by simp [ls, lid]) hsub_ls
  -- Congruence over k = 1..n: m^n * ∏_{i<n} (i+1) ≡ (-1)^(cnt n) * ∏_{i<n} s(i+1) (mod p)
  have hcong : ∀ n ≤ h,
      let cnt := ((List.range n).filter (fun i => decide (h < r (i + 1)))).length
      (p : Int) ∣ (((m ^ n * listProdNat ((List.range n).map (· + 1)) : Nat) : Int) -
        (-1 : Int) ^ cnt * ((listProdNat ((List.range n).map (fun i => s (i + 1))) : Nat) : Int)) := by
    intro n hn
    induction n with
    | zero => simp [listProdNat]; exact Int.dvd_zero _
    | succ n ih =>
      have hih := ih (by omega)
      dsimp only at hih ⊢
      have happ_prod : ∀ l1 l2 : List Nat, listProdNat (l1 ++ l2) = listProdNat l1 * listProdNat l2 := by
        intro l1 l2; induction l1 with
        | nil => simp [listProdNat]
        | cons a as iha => simp [listProdNat, iha, Nat.mul_assoc]
      rw [List.range_succ, List.map_append, List.map_append, List.filter_append, List.length_append,
          happ_prod, happ_prod]
      simp only [List.map_cons, List.map_nil, listProdNat, Nat.mul_one]
      have hstep : (p : Int) ∣ ((m * (n + 1) : Nat) : Int) -
          (-1 : Int) ^ (([n].filter (fun i => decide (h < r (i + 1)))).length) * ((s (n + 1) : Nat) : Int) := by
        have hdiv_r : (p : Int) ∣ ((m * (n + 1) : Nat) : Int) - (r (n + 1) : Int) := by
          refine ⟨((m * (n + 1)) / p : Nat), ?_⟩
          have hd := Nat.div_add_mod (m * (n + 1)) p
          have hI : (p : Int) * (((m * (n + 1)) / p : Nat) : Int) + (r (n + 1) : Int) = ((m * (n + 1) : Nat) : Int) := by
            exact_mod_cast hd
          omega
        match Nat.decLt h (r (n + 1)) with
        | isTrue hgt =>
          have hnot : ¬ (r (n + 1) ≤ h) := Nat.not_le_of_gt hgt
          have hflt : ([n].filter (fun i => decide (h < r (i + 1)))).length = 1 := by
            simp only [List.filter_cons, List.filter_nil, decide_eq_true hgt]; rfl
          rw [hflt]; dsimp [s]; rw [if_neg hnot]
          obtain ⟨_, hrlt⟩ := hr_nz (n + 1) (by omega) (by omega)
          rcases hdiv_r with ⟨q, hq⟩
          refine ⟨q + 1, ?_⟩
          have hp_sub : ((p - r (n + 1) : Nat) : Int) = (p : Int) - (r (n + 1) : Int) := by omega
          rw [hp_sub, Int.mul_add, Int.mul_one]; omega
        | isFalse hgt =>
          have hle : r (n + 1) ≤ h := Nat.le_of_not_lt hgt
          have hflt : ([n].filter (fun i => decide (h < r (i + 1)))).length = 0 := by
            simp only [List.filter_cons, List.filter_nil, decide_eq_false hgt]; rfl
          rw [hflt]; dsimp [s]; rw [if_pos hle]
          rw [Int.one_mul]; exact hdiv_r
      -- Combine hih (A1 - B1) and hstep (A2 - B2): A1*A2 - B1*B2 = (A1 - B1)*A2 + B1*(A2 - B2)
      let A1 : Int := ((m ^ n * listProdNat ((List.range n).map (· + 1)) : Nat) : Int)
      let B1 : Int := (-1 : Int) ^ ((List.range n).filter (fun i => decide (h < r (i + 1)))).length *
          ((listProdNat ((List.range n).map (fun i => s (i + 1))) : Nat) : Int)
      let A2 : Int := ((m * (n + 1) : Nat) : Int)
      let B2 : Int := (-1 : Int) ^ ([n].filter (fun i => decide (h < r (i + 1)))).length * ((s (n + 1) : Nat) : Int)
      have hcomb : (p : Int) ∣ A1 * A2 - B1 * B2 := by
        have hid : A1 * A2 - B1 * B2 = (A1 - B1) * A2 + B1 * (A2 - B2) := by
          rw [Int.sub_mul, Int.mul_sub]; omega
        rw [hid]
        exact Int.dvd_add (Int.dvd_trans hih (Int.dvd_mul_right _ _))
          (Int.dvd_trans hstep (Int.dvd_mul_left _ _))
      have hLHS : A1 * A2 = ((m ^ (n + 1) * (listProdNat ((List.range n).map (· + 1)) * (n + 1)) : Nat) : Int) := by
        dsimp [A1, A2]; rw [Nat.pow_succ]; simp only [Int.ofNat_mul]; ac_rfl
      have hRHS : B1 * B2 = (-1 : Int) ^ (((List.range n).filter (fun i => decide (h < r (i + 1)))).length +
          ([n].filter (fun i => decide (h < r (i + 1)))).length) *
          ((listProdNat ((List.range n).map (fun i => s (i + 1))) * s (n + 1) : Nat) : Int) := by
        dsimp [B1, B2]; rw [int_pow_add, Int.ofNat_mul]; ac_rfl
      rwa [hLHS, hRHS] at hcomb
  have hfinal := hcong h (Nat.le_refl h)
  dsimp only at hfinal
  change (p : Int) ∣ ((m ^ h * listProdNat lid : Nat) : Int) -
      (-1 : Int) ^ gaussNegCount m p * ((listProdNat ls : Nat) : Int) at hfinal
  rw [hprod_eq, Int.ofNat_mul, ← Int.sub_mul] at hfinal
  -- Cancel listProdNat lid (coprime to p)
  have hnd_fact : ¬ (p ∣ listProdNat lid) :=
    listProdNat_range_succ_not_dvd hp h (by omega)
  have hcop_fact : Nat.gcd p (listProdNat lid) = 1 := prime_coprime_of_not_dvd hp hnd_fact
  obtain ⟨u, v, huv⟩ := bezout_gcd p (listProdNat lid)
  rw [hcop_fact] at huv
  rcases hfinal with ⟨k, hk⟩
  let X : Int := ((m ^ h : Nat) : Int) - (-1 : Int) ^ gaussNegCount m p
  refine ⟨u * X + v * k, ?_⟩
  have h1 : X = X * (u * (p : Int) + v * (listProdNat lid : Int)) := by
    rw [huv]; exact (Int.mul_one X).symm
  rw [Int.mul_add, ← Int.mul_assoc X v, Int.mul_comm X v, Int.mul_assoc v X, hk] at h1
  rw [Int.mul_add]
  have t1 : (p : Int) * (u * X) = X * (u * (p : Int)) := by ac_rfl
  have t2 : (p : Int) * (v * k) = v * ((p : Int) * k) := by ac_rfl
  rw [t1, t2]; exact h1

private theorem neg_one_pow_eq_one_of_even (k : Nat) (hk : k % 2 = 0) : (-1 : Int) ^ k = 1 := by
  have heq : k = 2 * (k / 2) := by omega
  rw [heq, int_pow_mul, show (-1 : Int) ^ 2 = 1 by decide, int_one_pow]

private theorem neg_one_pow_eq_neg_one_of_odd (k : Nat) (hk : k % 2 = 1) : (-1 : Int) ^ k = -1 := by
  have heq : k = 2 * (k / 2) + 1 := by omega
  rw [heq, Int.pow_succ, int_pow_mul, show (-1 : Int) ^ 2 = 1 by decide, int_one_pow]; decide

private theorem prime_dvd_pow_pred_sub_one {p a : Nat} (hp : IsPrime p) (hnd : ¬ (p ∣ a)) :
    (p : Int) ∣ ((a ^ (p - 1) : Nat) : Int) - 1 := by
  have h1 := fermat_little_pow_pred hp hnd
  have hpos : 1 ≤ a ^ (p - 1) := by
    cases a with | zero => exfalso; exact hnd (Nat.dvd_zero p) | succ _ => exact Nat.pow_pos (by omega)
  have hsub_add : (a ^ (p - 1) - 1) + 1 = a ^ (p - 1) := by omega
  have hmod_add := Nat.add_mod (a ^ (p - 1) - 1) 1 p
  rw [hsub_add, h1] at hmod_add
  have hp2 := hp.1
  have h1p : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  have hlt : (a ^ (p - 1) - 1) % p < p := Nat.mod_lt _ (by omega)
  have hmod0 : (a ^ (p - 1) - 1) % p = 0 := by
    rw [h1p] at hmod_add
    by_cases heq : (a ^ (p - 1) - 1) % p + 1 < p
    · rw [Nat.mod_eq_of_lt heq] at hmod_add; omega
    · have hwrap : ((a ^ (p - 1) - 1) % p + 1) = p := by omega
      rw [hwrap, Nat.mod_self] at hmod_add; omega
  rcases Nat.dvd_of_mod_eq_zero hmod0 with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  have hqI : ((a ^ (p - 1) - 1 : Nat) : Int) = (p : Int) * (q : Int) := by exact_mod_cast hq
  omega

/-- Bridge from `p ∣ x² - m * y²` (in `Int`) with `gcd(x, y) = 1` to `2 ∣ gaussNegCount m p`. -/
theorem even_gaussNegCount_of_dvd_sub {p m x y : Nat}
    (hp : IsPrime p) (hp_odd : p % 2 = 1) (hnd_m : ¬ (p ∣ m))
    (hcop : Nat.gcd x y = 1)
    (hdvd : (p : Int) ∣ (x : Int) ^ 2 - (m : Int) * (y : Int) ^ 2) :
    gaussNegCount m p % 2 = 0 := by
  have hnd_y : ¬ (p ∣ y) := by
    intro hpy
    have hpx2 : p ∣ x ^ 2 := by
      apply Int.ofNat_dvd.mp
      have h1 : (p : Int) ∣ (m : Int) * (y : Int) ^ 2 := by
        rcases hpy with ⟨q, hq⟩
        refine ⟨(m : Int) * (q : Int) * (y : Int), ?_⟩
        rw [int_pow_two]; have hqI : (y : Int) = (p : Int) * (q : Int) := by exact_mod_cast hq
        rw [hqI]; ac_rfl
      have hsum := Int.dvd_add hdvd h1
      rw [int_ofNat_pow]; simpa using hsum
    have hpx : p ∣ x := prime_dvd_pow hp hpx2
    have hg := Nat.dvd_gcd hpx hpy
    rw [hcop] at hg
    have := Nat.le_of_dvd (by decide) hg; have := hp.1; omega
  have hnd_x : ¬ (p ∣ x) := by
    intro hpx
    have hpm2 : p ∣ m * y ^ 2 := by
      apply Int.ofNat_dvd.mp
      have h1 : (p : Int) ∣ (x : Int) ^ 2 := by
        rcases hpx with ⟨q, hq⟩
        refine ⟨(q : Int) * (x : Int), ?_⟩
        rw [int_pow_two]; have hqI : (x : Int) = (p : Int) * (q : Int) := by exact_mod_cast hq
        rw [hqI]; ac_rfl
      have hsub := Int.dvd_sub h1 hdvd
      have heq : (x : Int) ^ 2 - ((x : Int) ^ 2 - (m : Int) * (y : Int) ^ 2) = ((m * y ^ 2 : Nat) : Int) := by
        rw [Int.ofNat_mul, int_ofNat_pow]; omega
      rwa [heq] at hsub
    rcases (prime_dvd_mul_iff hp).mp hpm2 with hm | hy2
    · exact hnd_m hm
    · exact hnd_y (prime_dvd_pow hp hy2)
  let h := (p - 1) / 2
  have h2h : 2 * h = p - 1 := by have := hp.1; omega
  have hpow_sub : ∀ (A B : Int) (n : Nat), (p : Int) ∣ A - B → (p : Int) ∣ A ^ n - B ^ n := by
    intro A B n hAB
    induction n with
    | zero => exact Int.dvd_zero _
    | succ n ih =>
      have hid : A ^ (n + 1) - B ^ (n + 1) = (A ^ n - B ^ n) * A + B ^ n * (A - B) := by
        rw [Int.pow_succ, Int.pow_succ, Int.sub_mul, Int.mul_sub]; omega
      rw [hid]
      exact Int.dvd_add (Int.dvd_trans ih (Int.dvd_mul_right _ _))
        (Int.dvd_trans hAB (Int.dvd_mul_left _ _))
  have hxh := hpow_sub ((x : Int) ^ 2) ((m : Int) * (y : Int) ^ 2) h hdvd
  have hx_eq : ((x : Int) ^ 2) ^ h = ((x ^ (p - 1) : Nat) : Int) := by
    rw [← int_pow_mul, h2h, int_ofNat_pow]
  have hmy_eq : ((m : Int) * (y : Int) ^ 2) ^ h = ((m ^ h : Nat) : Int) * ((y ^ (p - 1) : Nat) : Int) := by
    rw [int_mul_pow, ← int_pow_mul, h2h, int_ofNat_pow, int_ofNat_pow]
  rw [hx_eq, hmy_eq] at hxh
  have hflt_x := prime_dvd_pow_pred_sub_one hp hnd_x
  have hflt_y := prime_dvd_pow_pred_sub_one hp hnd_y
  have hgauss := gauss_lemma_dvd hp hp_odd hnd_m
  have h1_sub : (p : Int) ∣ (1 : Int) - (-1 : Int) ^ gaussNegCount m p := by
    have hid : (1 : Int) - (-1 : Int) ^ gaussNegCount m p =
        (((m ^ h : Nat) : Int) - (-1 : Int) ^ gaussNegCount m p) +
        (((m ^ h : Nat) : Int) * (((y ^ (p - 1) : Nat) : Int) - 1)) +
        (((x ^ (p - 1) : Nat) : Int) - ((m ^ h : Nat) : Int) * ((y ^ (p - 1) : Nat) : Int)) -
        (((x ^ (p - 1) : Nat) : Int) - 1) := by
      rw [Int.mul_sub, Int.mul_one]; omega
    rw [hid]
    exact Int.dvd_sub (Int.dvd_add (Int.dvd_add hgauss (Int.dvd_trans hflt_y (Int.dvd_mul_left _ _))) hxh) hflt_x
  by_cases hev : gaussNegCount m p % 2 = 0
  · exact hev
  · exfalso
    have hodd : gaussNegCount m p % 2 = 1 := by omega
    rw [neg_one_pow_eq_neg_one_of_odd _ hodd] at h1_sub
    have h2 : (p : Int) ∣ (2 : Int) := by simpa using h1_sub
    have h2n : p ∣ 2 := Int.ofNat_dvd.mp h2
    have hle := Nat.le_of_dvd (by decide) h2n; have := hp.1; omega

/-- Bridge from `p ∣ x² + m * y²` with `gcd(x, y) = 1` to `2 ∣ ((p-1)/2 + gaussNegCount m p)`. -/
theorem even_half_add_gaussNegCount_of_dvd_add {p m x y : Nat}
    (hp : IsPrime p) (hp_odd : p % 2 = 1) (hnd_m : ¬ (p ∣ m))
    (hcop : Nat.gcd x y = 1)
    (hdvd : p ∣ x ^ 2 + m * y ^ 2) :
    ((p - 1) / 2 + gaussNegCount m p) % 2 = 0 := by
  have hdvdI : (p : Int) ∣ (x : Int) ^ 2 - (-(m : Int)) * (y : Int) ^ 2 := by
    rcases hdvd with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hkI : ((x ^ 2 + m * y ^ 2 : Nat) : Int) = (p : Int) * (k : Int) := by exact_mod_cast hk
    rw [Int.ofNat_add, Int.ofNat_mul, int_ofNat_pow, int_ofNat_pow] at hkI
    rw [Int.neg_mul]; omega
  have hnd_y : ¬ (p ∣ y) := by
    intro hpy
    have hpx2 : p ∣ x ^ 2 := by
      have hmy2 : p ∣ m * y ^ 2 := Nat.dvd_trans hpy (by rw [Nat.pow_two]; exact ⟨m * y, by ac_rfl⟩)
      rcases hdvd with ⟨k1, hk1⟩; rcases hmy2 with ⟨k2, hk2⟩
      exact ⟨k1 - k2, by rw [Nat.mul_sub_left_distrib]; omega⟩
    have hg := Nat.dvd_gcd (prime_dvd_pow hp hpx2) hpy
    rw [hcop] at hg; have := Nat.le_of_dvd (by decide) hg; have := hp.1; omega
  have hnd_x : ¬ (p ∣ x) := by
    intro hpx
    have hmy2 : p ∣ m * y ^ 2 := by
      have hx2 : p ∣ x ^ 2 := Nat.dvd_trans hpx (by rw [Nat.pow_two]; exact ⟨x, rfl⟩)
      rcases hdvd with ⟨k1, hk1⟩; rcases hx2 with ⟨k2, hk2⟩
      exact ⟨k1 - k2, by rw [Nat.mul_sub_left_distrib]; omega⟩
    rcases (prime_dvd_mul_iff hp).mp hmy2 with hm | hy2
    · exact hnd_m hm
    · exact hnd_y (prime_dvd_pow hp hy2)
  let h := (p - 1) / 2
  have h2h : 2 * h = p - 1 := by have := hp.1; omega
  have hpow_sub : ∀ (A B : Int) (n : Nat), (p : Int) ∣ A - B → (p : Int) ∣ A ^ n - B ^ n := by
    intro A B n hAB
    induction n with
    | zero => exact Int.dvd_zero _
    | succ n ih =>
      have hid : A ^ (n + 1) - B ^ (n + 1) = (A ^ n - B ^ n) * A + B ^ n * (A - B) := by
        rw [Int.pow_succ, Int.pow_succ, Int.sub_mul, Int.mul_sub]; omega
      rw [hid]
      exact Int.dvd_add (Int.dvd_trans ih (Int.dvd_mul_right _ _))
        (Int.dvd_trans hAB (Int.dvd_mul_left _ _))
  have hxh := hpow_sub ((x : Int) ^ 2) ((-(m : Int)) * (y : Int) ^ 2) h hdvdI
  have hx_eq : ((x : Int) ^ 2) ^ h = ((x ^ (p - 1) : Nat) : Int) := by
    rw [← int_pow_mul, h2h, int_ofNat_pow]
  have hmy_eq : ((-(m : Int)) * (y : Int) ^ 2) ^ h =
      (-1 : Int) ^ h * ((m ^ h : Nat) : Int) * ((y ^ (p - 1) : Nat) : Int) := by
    rw [show -(m : Int) = (-1 : Int) * (m : Int) by omega, int_mul_pow, int_mul_pow, ← int_pow_mul, h2h,
        int_ofNat_pow, int_ofNat_pow]
  rw [hx_eq, hmy_eq] at hxh
  have hflt_x := prime_dvd_pow_pred_sub_one hp hnd_x
  have hflt_y := prime_dvd_pow_pred_sub_one hp hnd_y
  have hgauss := gauss_lemma_dvd hp hp_odd hnd_m
  have h1_sub : (p : Int) ∣ (1 : Int) - (-1 : Int) ^ (h + gaussNegCount m p) := by
    have hpow_add : (-1 : Int) ^ (h + gaussNegCount m p) = (-1 : Int) ^ h * (-1 : Int) ^ gaussNegCount m p :=
      int_pow_add (-1) h (gaussNegCount m p)
    rw [hpow_add]
    have hid : (1 : Int) - (-1 : Int) ^ h * (-1 : Int) ^ gaussNegCount m p =
        (-1 : Int) ^ h * (((m ^ h : Nat) : Int) - (-1 : Int) ^ gaussNegCount m p) +
        ((-1 : Int) ^ h * ((m ^ h : Nat) : Int)) * (((y ^ (p - 1) : Nat) : Int) - 1) +
        (((x ^ (p - 1) : Nat) : Int) - (-1 : Int) ^ h * ((m ^ h : Nat) : Int) * ((y ^ (p - 1) : Nat) : Int)) -
        (((x ^ (p - 1) : Nat) : Int) - 1) := by
      rw [Int.mul_sub, Int.mul_sub, Int.mul_one]; omega
    rw [hid]
    exact Int.dvd_sub (Int.dvd_add (Int.dvd_add (Int.dvd_trans hgauss (Int.dvd_mul_left _ _))
      (Int.dvd_trans hflt_y (Int.dvd_mul_left _ _))) hxh) hflt_x
  by_cases hev : (h + gaussNegCount m p) % 2 = 0
  · exact hev
  · exfalso
    have hodd : (h + gaussNegCount m p) % 2 = 1 := by omega
    rw [neg_one_pow_eq_neg_one_of_odd _ hodd] at h1_sub
    have h2 : p ∣ 2 := Int.ofNat_dvd.mp (by simpa using h1_sub)
    have hle := Nat.le_of_dvd (by decide) h2; have := hp.1; omega

/-! ### Exact `gaussNegCount` Evaluations for `m ∈ {1, 2, 5}` -/

private theorem filter_range_interval_count (P : Nat → Bool) :
    ∀ (a b : Nat), a ≤ b →
    (∀ i, a ≤ i → i < b → P i = true) →
    ((List.range b).filter P).length = ((List.range a).filter P).length + (b - a) := by
  intro a b hab htrue
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    rw [ha0]; simp
  | succ b ih =>
    by_cases hba : a = b + 1
    · rw [hba]; simp
    · rw [List.range_succ, List.filter_append, List.length_append]
      have hPb : P b = true := htrue b (by omega) (by omega)
      have h1 : ([b].filter P).length = 1 := by simp [hPb]
      rw [h1, ih (by omega) (fun i hi1 hi2 => htrue i hi1 (by omega))]
      have hsub : b + 1 - a = (b - a) + 1 := by omega
      omega

private theorem filter_range_interval_zero (P : Nat → Bool) :
    ∀ (a b : Nat), a ≤ b →
    (∀ i, a ≤ i → i < b → P i = false) →
    ((List.range b).filter P).length = ((List.range a).filter P).length := by
  intro a b hab hfalse
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    rw [ha0]
  | succ b ih =>
    by_cases hba : a = b + 1
    · rw [hba]
    · rw [List.range_succ, List.filter_append, List.length_append]
      have hPb : P b = false := hfalse b (by omega) (by omega)
      simp only [List.filter_cons, hPb, List.filter_nil, List.length_nil, Nat.add_zero]
      exact ih (by omega) (fun i hi1 hi2 => hfalse i hi1 (by omega))

theorem gaussNegCount_one (p : Nat) (hp : 3 ≤ p) : gaussNegCount 1 p = 0 := by
  unfold gaussNegCount
  rw [filter_range_interval_zero _ 0 ((p - 1) / 2) (Nat.zero_le _)]
  · rfl
  · intro i _ hi
    rw [Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_false (by omega)

theorem gaussNegCount_two (p : Nat) (hp : 3 ≤ p) (_hp_odd : p % 2 = 1) :
    gaussNegCount 2 p = (p - 1) / 2 - (p - 1) / 4 := by
  unfold gaussNegCount
  let h := (p - 1) / 2
  let cut := (p - 1) / 4
  have hcut_le : cut ≤ h := by dsimp [cut, h]; omega
  rw [filter_range_interval_count _ cut h hcut_le]
  · rw [filter_range_interval_zero _ 0 cut (Nat.zero_le _)]
    · simp [h, cut]
    · intro i _ hi
      have hlt : 2 * (i + 1) < p := by dsimp [cut] at hi; omega
      rw [Nat.mod_eq_of_lt hlt]
      exact decide_eq_false (by dsimp [h, cut] at hi ⊢; omega)
  · intro i hi1 hi2
    have hlt : 2 * (i + 1) < p := by dsimp [h] at hi2; omega
    rw [Nat.mod_eq_of_lt hlt]
    exact decide_eq_true_eq.mpr (by dsimp [h, cut] at hi1 ⊢; omega)

theorem gaussNegCount_five (p : Nat) (hp : 3 ≤ p) (_hp_odd : p % 2 = 1) (hp5 : p % 5 ≠ 0) :
    gaussNegCount 5 p = (p / 5 - p / 10) + (2 * p / 5 - 3 * p / 10) := by
  unfold gaussNegCount
  let h := (p - 1) / 2
  let c1 := p / 10
  let c2 := p / 5
  let c3 := 3 * p / 10
  let c4 := 2 * p / 5
  have hc12 : c1 ≤ c2 := by dsimp [c1, c2]; omega
  have hc23 : c2 ≤ c3 := by dsimp [c2, c3]; omega
  have hc34 : c3 ≤ c4 := by dsimp [c3, c4]; omega
  have hc4h : c4 ≤ h := by dsimp [c4, h]; omega
  rw [filter_range_interval_zero _ c4 h hc4h]
  · rw [filter_range_interval_count _ c3 c4 hc34]
    · rw [filter_range_interval_zero _ c2 c3 hc23]
      · rw [filter_range_interval_count _ c1 c2 hc12]
        · rw [filter_range_interval_zero _ 0 c1 (Nat.zero_le _)]
          · simp [c1, c2, c3, c4]
          · intro i _ hi
            have hlt : 5 * (i + 1) < p := by dsimp [c1] at hi; omega
            rw [Nat.mod_eq_of_lt hlt]
            exact decide_eq_false (by dsimp [c1, h] at hi ⊢; omega)
        · intro i hi1 hi2
          have hlt : 5 * (i + 1) < p := by dsimp [c2] at hi2; omega
          rw [Nat.mod_eq_of_lt hlt]
          exact decide_eq_true_eq.mpr (by dsimp [c1, h] at hi1 ⊢; omega)
      · intro i hi1 hi2
        have hsub : 5 * (i + 1) = (5 * (i + 1) - p) + 1 * p := by dsimp [c2] at hi1; omega
        rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by dsimp [c3] at hi2; omega)]
        exact decide_eq_false (by dsimp [c3, h] at hi2 ⊢; omega)
    · intro i hi1 hi2
      have hsub : 5 * (i + 1) = (5 * (i + 1) - p) + 1 * p := by dsimp [c3] at hi1; omega
      have hlt_p : 5 * (i + 1) - p < p := by
        have h2p5 : (2 * p) % 5 ≠ 0 := by omega
        dsimp [c4] at hi2; omega
      rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_p]
      exact decide_eq_true_eq.mpr (by dsimp [c3, h] at hi1 ⊢; omega)
  · intro i hi1 hi2
    have hsub : 5 * (i + 1) = (5 * (i + 1) - 2 * p) + 2 * p := by dsimp [c4] at hi1; omega
    rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by dsimp [h] at hi2; omega)]
    exact decide_eq_false (by dsimp [h] at hi2 ⊢; omega)

/-- **QR Law 1 (`-1 mod 4`)**: If odd prime `p ∣ x² + y²` with `gcd(x, y) = 1`, then `p % 4 = 1`. -/
theorem prime_dvd_prim_sq_add_sq_mod4 {p x y : Nat}
    (hp : IsPrime p) (hp_odd : p % 2 = 1) (hcop : Nat.gcd x y = 1)
    (hdvd : p ∣ x ^ 2 + y ^ 2) : p % 4 = 1 := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hnd1 : ¬ (p ∣ 1) := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hev := even_half_add_gaussNegCount_of_dvd_add hp hp_odd hnd1 hcop (by simpa using hdvd)
  rw [gaussNegCount_one p hp3] at hev
  omega

/-- **QR Law 2 (`+2 mod 8`)**: If odd prime `p ∣ |x² - 2y²|` with `gcd(x, y) = 1`, then `p % 8 = 1 ∨ p % 8 = 7`. -/
theorem prime_dvd_prim_a2_sub_2b2_mod8 {p x y : Nat}
    (hp : IsPrime p) (hp_odd : p % 2 = 1) (hcop : Nat.gcd x y = 1)
    (hdvd : (p : Int) ∣ (x : Int) ^ 2 - 2 * (y : Int) ^ 2) :
    p % 8 = 1 ∨ p % 8 = 7 := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hnd2 : ¬ (p ∣ 2) := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hev := even_gaussNegCount_of_dvd_sub hp hp_odd hnd2 hcop hdvd
  rw [gaussNegCount_two p hp3 hp_odd] at hev
  omega

/-- **QR Law 3 (`-2 mod 8`)**: If odd prime `p ∣ x² + 2y²` with `gcd(x, y) = 1`, then `p % 8 = 1 ∨ p % 8 = 3`. -/
theorem prime_dvd_prim_a2_plus_2b2_mod8 {p x y : Nat}
    (hp : IsPrime p) (hp_odd : p % 2 = 1) (hcop : Nat.gcd x y = 1)
    (hdvd : p ∣ x ^ 2 + 2 * y ^ 2) :
    p % 8 = 1 ∨ p % 8 = 3 := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hnd2 : ¬ (p ∣ 2) := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hev := even_half_add_gaussNegCount_of_dvd_add hp hp_odd hnd2 hcop hdvd
  rw [gaussNegCount_two p hp3 hp_odd] at hev
  have hmod8 : ∀ r < 8, r % 2 = 1 → ((r - 1) / 2 + ((r - 1) / 2 - (r - 1) / 4)) % 2 = 0 → r = 1 ∨ r = 3 := by decide
  have h1 : ((p % 8 - 1) / 2 + ((p % 8 - 1) / 2 - (p % 8 - 1) / 4)) % 2 = 0 := by
    have hp_eq : p = 8 * (p / 8) + p % 8 := (Nat.div_add_mod p 8).symm
    have hq2 : (p - 1) / 2 = 4 * (p / 8) + (p % 8 - 1) / 2 := by omega
    have hq4 : (p - 1) / 4 = 2 * (p / 8) + (p % 8 - 1) / 4 := by omega
    omega
  exact hmod8 (p % 8) (Nat.mod_lt p (by decide)) (by omega) h1

/-- **QR Law 4 (`+5 mod 5`)**: If prime `p ∉ {2, 5}` divides `x² - 5y²` (`gcd(x, y) = 1`),
    then `p % 5 = 1 ∨ p % 5 = 4`. -/
theorem prime_dvd_prim_a2_sub_5b2_mod5 {p x y : Nat}
    (hp : IsPrime p) (hp_odd : p % 2 = 1) (hp5 : p % 5 ≠ 0) (hcop : Nat.gcd x y = 1)
    (hdvd : (p : Int) ∣ (x : Int) ^ 2 - 5 * (y : Int) ^ 2) :
    p % 5 = 1 ∨ p % 5 = 4 := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hnd5 : ¬ (p ∣ 5) := fun h => by
    have hle := Nat.le_of_dvd (by decide) h
    have hcases : p = 3 ∨ p = 5 := by omega
    rcases hcases with rfl | rfl
    · rcases h with ⟨k, hk⟩; omega
    · exact hp5 rfl
  have hev := even_gaussNegCount_of_dvd_sub hp hp_odd hnd5 hcop hdvd
  rw [gaussNegCount_five p hp3 hp_odd hp5] at hev
  have hmod10 : ∀ r < 10, r % 2 = 1 → r % 5 ≠ 0 →
      ((r / 5 - r / 10) + (2 * r / 5 - 3 * r / 10)) % 2 = 0 → r % 5 = 1 ∨ r % 5 = 4 := by decide
  have h1 : ((p % 10 / 5 - p % 10 / 10) + (2 * (p % 10) / 5 - 3 * (p % 10) / 10)) % 2 = 0 := by
    have hp_eq : p = 10 * (p / 10) + p % 10 := (Nat.div_add_mod p 10).symm
    have hq5 : p / 5 = 2 * (p / 10) + p % 10 / 5 := by omega
    have hq10 : p / 10 = p / 10 + p % 10 / 10 := by omega
    have hq25 : 2 * p / 5 = 4 * (p / 10) + 2 * (p % 10) / 5 := by omega
    have hq310 : 3 * p / 10 = 3 * (p / 10) + 3 * (p % 10) / 10 := by omega
    omega
  have hres := hmod10 (p % 10) (Nat.mod_lt p (by decide)) (by omega) (by omega) h1
  omega

/-- **QR Law 5 (`+10 mod 40`)**: If prime `p ∉ {2, 5}` divides `x² - 10y²` (`gcd(x, y) = 1`),
    then `chi10Plus p = true` (equivalently `chi10Minus p = false`). -/
theorem prime_dvd_prim_a2_sub_10b2_mod40 {p x y : Nat}
    (hp : IsPrime p) (hp_odd : p % 2 = 1) (hp5 : p % 5 ≠ 0) (hcop : Nat.gcd x y = 1)
    (hdvd : (p : Int) ∣ (x : Int) ^ 2 - 10 * (y : Int) ^ 2) :
    chi10Plus p = true := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hnd2 : ¬ (p ∣ 2) := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hnd5 : ¬ (p ∣ 5) := fun h => by
    have hle := Nat.le_of_dvd (by decide) h
    have hcases : p = 3 ∨ p = 5 := by omega
    rcases hcases with rfl | rfl
    · rcases h with ⟨k, hk⟩; omega
    · exact hp5 rfl
  have hnd10 : ¬ (p ∣ 10) := fun h => by
    rcases (prime_dvd_mul_iff hp).mp (show p ∣ 2 * 5 from h) with h2 | h5
    · exact hnd2 h2
    · exact hnd5 h5
  have hev10 := even_gaussNegCount_of_dvd_sub hp hp_odd hnd10 hcop hdvd
  have hg2 := gauss_lemma_dvd hp hp_odd hnd2
  have hg5 := gauss_lemma_dvd hp hp_odd hnd5
  have hg10 := gauss_lemma_dvd hp hp_odd hnd10
  let h := (p - 1) / 2
  have h10_eq : ((10 ^ h : Nat) : Int) = ((2 ^ h : Nat) : Int) * ((5 ^ h : Nat) : Int) := by
    rw [show (10 : Nat) = 2 * 5 by rfl, Nat.mul_pow, Int.ofNat_mul]
  have hprod : (p : Int) ∣ ((10 ^ h : Nat) : Int) - (-1 : Int) ^ (gaussNegCount 2 p + gaussNegCount 5 p) := by
    rw [h10_eq, int_pow_add]
    have hid : ((2 ^ h : Nat) : Int) * ((5 ^ h : Nat) : Int) - (-1 : Int) ^ gaussNegCount 2 p * (-1 : Int) ^ gaussNegCount 5 p =
        (((2 ^ h : Nat) : Int) - (-1 : Int) ^ gaussNegCount 2 p) * ((5 ^ h : Nat) : Int) +
        (-1 : Int) ^ gaussNegCount 2 p * (((5 ^ h : Nat) : Int) - (-1 : Int) ^ gaussNegCount 5 p) := by
      rw [Int.sub_mul, Int.mul_sub]; omega
    rw [hid]
    exact Int.dvd_add (Int.dvd_trans hg2 (Int.dvd_mul_right _ _))
      (Int.dvd_trans hg5 (Int.dvd_mul_left _ _))
  have hdiff := Int.dvd_sub hprod hg10
  have hsub_eq : (((10 ^ h : Nat) : Int) - (-1 : Int) ^ (gaussNegCount 2 p + gaussNegCount 5 p)) -
      (((10 ^ h : Nat) : Int) - (-1 : Int) ^ gaussNegCount 10 p) =
      (-1 : Int) ^ gaussNegCount 10 p - (-1 : Int) ^ (gaussNegCount 2 p + gaussNegCount 5 p) := by omega
  rw [hsub_eq, neg_one_pow_eq_one_of_even _ hev10] at hdiff
  have hev25 : (gaussNegCount 2 p + gaussNegCount 5 p) % 2 = 0 := by
    by_cases h25 : (gaussNegCount 2 p + gaussNegCount 5 p) % 2 = 0
    · exact h25
    · exfalso
      rw [neg_one_pow_eq_neg_one_of_odd _ (by omega)] at hdiff
      have h2 : p ∣ 2 := Int.ofNat_dvd.mp (by simpa using hdiff)
      have := Nat.le_of_dvd (by decide) h2; omega
  rw [gaussNegCount_two p hp3 hp_odd, gaussNegCount_five p hp3 hp_odd hp5] at hev25
  have hmod40 : ∀ r < 40, r % 2 = 1 → r % 5 ≠ 0 →
      (((r - 1) / 2 - (r - 1) / 4) + ((r / 5 - r / 10) + (2 * r / 5 - 3 * r / 10))) % 2 = 0 →
      chi10Plus r = true := by decide
  have hrem_ev : (((p % 40 - 1) / 2 - (p % 40 - 1) / 4) +
      ((p % 40 / 5 - p % 40 / 10) + (2 * (p % 40) / 5 - 3 * (p % 40) / 10))) % 2 = 0 := by
    have hp_eq : p = 40 * (p / 40) + p % 40 := (Nat.div_add_mod p 40).symm
    have hq2 : (p - 1) / 2 = 20 * (p / 40) + (p % 40 - 1) / 2 := by omega
    have hq4 : (p - 1) / 4 = 10 * (p / 40) + (p % 40 - 1) / 4 := by omega
    have hq5 : p / 5 = 8 * (p / 40) + p % 40 / 5 := by omega
    have hq10 : p / 10 = 4 * (p / 40) + p % 40 / 10 := by omega
    have hq25 : 2 * p / 5 = 16 * (p / 40) + 2 * (p % 40) / 5 := by omega
    have hq310 : 3 * p / 10 = 12 * (p / 40) + 3 * (p % 40) / 10 := by omega
    omega
  have hchi_r := hmod40 (p % 40) (Nat.mod_lt p (by decide)) (by omega) (by omega) hrem_ev
  have h8eq : p % 8 = (p % 40) % 8 := by omega
  have h5eq : p % 5 = (p % 40) % 5 := by omega
  unfold chi10Plus at hchi_r ⊢; rwa [h8eq, h5eq]

/-! ## Section 4: Constructive Nagell/Catalan Lemma `2^N - 7^r = 1 ↔ (3, 1)` & Mod Classifications -/

private theorem pow2_mod7_cycle (N : Nat) :
    (N % 3 = 0 → 2 ^ N % 7 = 1) ∧ (N % 3 = 1 → 2 ^ N % 7 = 2) ∧ (N % 3 = 2 → 2 ^ N % 7 = 4) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hstep : 2 ^ (N + 1) % 7 = (2 ^ N % 7 * 2) % 7 := by rw [Nat.pow_succ, Nat.mul_mod]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [hstep, ih.2.2 (by omega)]
    · rw [hstep, ih.1 (by omega)]
    · rw [hstep, ih.2.1 (by omega)]

/-- **Constructive Nagell–Catalan Theorem for `(2, 7)`**:
    `2^N - 7^r = 1` with `N ≥ 1, r ≥ 1` holds if and only if `N = 3 ∧ r = 1`.
    (Zero Baker/Mihăilescu, zero `Classical.choice`.) -/
theorem pow2_sub_pow7_eq_one_iff {N r : Nat} (hN : 1 ≤ N) (hr : 1 ≤ r) :
    (7 ^ r < 2 ^ N ∧ 2 ^ N - 7 ^ r = 1) ↔ (N = 3 ∧ r = 1) := by
  constructor
  · rintro ⟨hlt, hsub⟩
    have h2N : 2 ^ N = 7 ^ r + 1 := by omega
    have h7dvd : 7 ∣ 7 ^ r := by rw [show r = (r - 1) + 1 by omega, Nat.pow_succ]; exact ⟨7 ^ (r - 1), by ac_rfl⟩
    have hmod7 : 2 ^ N % 7 = 1 := by
      rcases h7dvd with ⟨t, ht⟩; rw [h2N, ht, Nat.add_comm, Nat.add_mul_mod_self_left]
    have h3dvdN : N % 3 = 0 := by
      by_cases h1 : N % 3 = 1
      · have := (pow2_mod7_cycle N).2.1 h1; omega
      · by_cases h2 : N % 3 = 2
        · have := (pow2_mod7_cycle N).2.2 h2; omega
        · omega
    let M := N / 3
    have hN3M : N = 3 * M := by dsimp [M]; omega
    have hM1 : 1 ≤ M := by omega
    have h2M_pos : 1 ≤ 2 ^ M := Nat.pow_pos (by decide)
    -- Factor 7^r = (2^M)^3 - 1 = (2^M - 1) * ((2^M)^2 + 2^M + 1)
    have hfac : 7 ^ r = (2 ^ M - 1) * (2 ^ M * 2 ^ M + 2 ^ M + 1) := by
      have hcube : 2 ^ N = 2 ^ M * 2 ^ M * 2 ^ M := by
        rw [hN3M, Nat.mul_comm 3 M, Nat.pow_mul, Nat.pow_succ, Nat.pow_two]
      have hmul : (2 ^ M - 1) * (2 ^ M * 2 ^ M + 2 ^ M + 1) + 1 = 2 ^ M * 2 ^ M * 2 ^ M := by
        rw [Nat.mul_sub_right_distrib, Nat.one_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one]
        have hle1 : 2 ^ M * 2 ^ M ≤ 2 ^ M * (2 ^ M * 2 ^ M) :=
          Nat.le_mul_of_pos_left _ h2M_pos
        have hle2 : 2 ^ M ≤ 2 ^ M * 2 ^ M := Nat.le_mul_of_pos_left _ h2M_pos
        have hassoc : 2 ^ M * (2 ^ M * 2 ^ M) = 2 ^ M * 2 ^ M * 2 ^ M := by ac_rfl
        omega
      omega
    have hp7 : IsPrime 7 := ⟨by decide, fun d hd => by
      have hle := Nat.le_of_dvd (by decide) hd
      have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rcases hd with ⟨k, hk⟩; simp at hk
      · left; rfl
      · exfalso; rcases hd with ⟨k, hk⟩; omega
      · exfalso; rcases hd with ⟨k, hk⟩; omega
      · exfalso; rcases hd with ⟨k, hk⟩; omega
      · exfalso; rcases hd with ⟨k, hk⟩; omega
      · exfalso; rcases hd with ⟨k, hk⟩; omega
      · right; rfl⟩
    by_cases hM_eq1 : M = 1
    · have hN3 : N = 3 := by omega
      have h7r : 7 ^ r = 7 := by rw [hN3] at h2N; omega
      have hr1 : r = 1 := by
        by_cases hr2 : 2 ≤ r
        · have : 7 ^ 2 ≤ 7 ^ r := Nat.pow_le_pow_right (by decide) hr2; omega
        · omega
      exact ⟨hN3, hr1⟩
    · exfalso
      have hM2 : 2 ≤ M := by omega
      have hA2 : 2 ≤ 2 ^ M - 1 := by
        have : 2 ^ 2 ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) hM2; omega
      have hB2 : 2 ≤ 2 ^ M * 2 ^ M + 2 ^ M + 1 := by omega
      obtain ⟨pA, hpA, hpAdvd⟩ := exists_prime_dvd hA2
      obtain ⟨pB, hpB, hpBdvd⟩ := exists_prime_dvd hB2
      have hpA7 : pA = 7 := by
        have hd : pA ∣ 7 ^ r := Nat.dvd_trans hpAdvd ⟨_, hfac⟩
        have h7 : pA ∣ 7 := prime_dvd_pow hpA hd
        rcases hp7.2 pA h7 with h1 | h7'
        · have := hpA.1; omega
        · exact h7'
      have hpB7 : pB = 7 := by
        have hd : pB ∣ 7 ^ r := Nat.dvd_trans hpBdvd ⟨2 ^ M - 1, by rw [Nat.mul_comm]; exact hfac⟩
        have h7 : pB ∣ 7 := prime_dvd_pow hpB hd
        rcases hp7.2 pB h7 with h1 | h7'
        · have := hpB.1; omega
        · exact h7'
      subst hpA7; subst hpB7
      have h2M_mod7 : 2 ^ M % 7 = 1 := by
        rcases hpAdvd with ⟨q, hq⟩
        have heq : 2 ^ M = 1 + 7 * q := by omega
        rw [heq, Nat.add_mul_mod_self_left]
      have hB_mod7 : (2 ^ M * 2 ^ M + 2 ^ M + 1) % 7 = 3 := by
        have hm1 : (2 ^ M * 2 ^ M) % 7 = 1 := by rw [Nat.mul_mod, h2M_mod7]
        rw [Nat.add_mod (2 ^ M * 2 ^ M + 2 ^ M) 1 7, Nat.add_mod (2 ^ M * 2 ^ M) (2 ^ M) 7, hm1, h2M_mod7]
      have hB0 : (2 ^ M * 2 ^ M + 2 ^ M + 1) % 7 = 0 := Nat.mod_eq_zero_of_dvd hpBdvd
      omega
  · rintro ⟨rfl, rfl⟩; decide

/-- Modular denominator classes for `2^N - b^r`. -/
theorem pow2_sub_pow_b_mod4_of_b_mod4_eq1 {b N r : Nat}
    (hb : b % 4 = 1) (hN : 2 ≤ N) (hlt : b ^ r < 2 ^ N) :
    (2 ^ N - b ^ r) % 4 = 3 := by
  have h2N : 2 ^ N % 4 = 0 := by
    have heq : N = (N - 2) + 2 := by omega
    rw [heq, Nat.pow_add, show 2 ^ 2 = 4 by decide, Nat.mul_mod_left]
  have hbr : ∀ k : Nat, b ^ k % 4 = 1 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih, hb]
  have hbr' := hbr r
  omega

theorem pow2_sub_pow5_mod8 {N r : Nat} (hN : 3 ≤ N) (hlt : 5 ^ r < 2 ^ N) :
    (r % 2 = 0 → (2 ^ N - 5 ^ r) % 8 = 7) ∧ (r % 2 = 1 → (2 ^ N - 5 ^ r) % 8 = 3) := by
  have h2N : 2 ^ N % 8 = 0 := by
    have heq : N = (N - 3) + 3 := by omega
    rw [heq, Nat.pow_add, show 2 ^ 3 = 8 by decide, Nat.mul_mod_left]
  have h5r : ∀ k : Nat, (k % 2 = 0 → 5 ^ k % 8 = 1) ∧ (k % 2 = 1 → 5 ^ k % 8 = 5) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hs : 5 ^ (k + 1) % 8 = (5 ^ k % 8 * 5) % 8 := by rw [Nat.pow_succ, Nat.mul_mod]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [hs, ih.2 (by omega)]
      · rw [hs, ih.1 (by omega)]
  exact ⟨fun h => by have := (h5r r).1 h; omega, fun h => by have := (h5r r).2 h; omega⟩

theorem pow2_sub_pow5_mod5 {N r : Nat} (hr : 1 ≤ r) (hlt : 5 ^ r < 2 ^ N) :
    (N % 2 = 1 → (2 ^ N - 5 ^ r) % 5 = 2 ∨ (2 ^ N - 5 ^ r) % 5 = 3) ∧
    (N % 2 = 0 → (2 ^ N - 5 ^ r) % 5 = 1 ∨ (2 ^ N - 5 ^ r) % 5 = 4) := by
  have h5r : 5 ^ r % 5 = 0 := by
    rw [show r = (r - 1) + 1 by omega, Nat.pow_succ, Nat.mul_mod_left]
  have h2N : ∀ m : Nat, (m % 2 = 1 → 2 ^ m % 5 = 2 ∨ 2 ^ m % 5 = 3) ∧
      (m % 2 = 0 → 2 ^ m % 5 = 1 ∨ 2 ^ m % 5 = 4) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have hs : 2 ^ (m + 1) % 5 = (2 ^ m % 5 * 2) % 5 := by rw [Nat.pow_succ, Nat.mul_mod]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases ih.2 (by omega) with h1 | h1 <;> rw [hs, h1] <;> decide
      · rcases ih.1 (by omega) with h2 | h2 <;> rw [hs, h2] <;> decide
  exact ⟨fun h => by have := (h2N N).1 h; omega, fun h => by have := (h2N N).2 h; omega⟩

theorem pow2_sub_pow5_chi10_minus {N r : Nat} (hN : 3 ≤ N) (hr : 1 ≤ r) (hlt : 5 ^ r < 2 ^ N)
    (hne : N % 2 ≠ r % 2) : chi10Minus (2 ^ N - 5 ^ r) = true := by
  have h8 := pow2_sub_pow5_mod8 hN hlt
  have h5 := pow2_sub_pow5_mod5 hr hlt
  have hN2_lt : N % 2 < 2 := Nat.mod_lt N (by decide)
  have hr2_lt : r % 2 < 2 := Nat.mod_lt r (by decide)
  unfold chi10Minus; apply decide_eq_true_eq.mpr
  match hN2 : N % 2, hr2 : r % 2 with
  | 1, 0 => exact Or.inl ⟨Or.inr (h8.1 hr2), h5.1 hN2⟩
  | 0, 1 => exact Or.inr ⟨Or.inl (h8.2 hr2), h5.2 hN2⟩
  | 0, 0 => exact False.elim (hne (by rw [hN2, hr2]))
  | 1, 1 => exact False.elim (hne (by rw [hN2, hr2]))
  | _ + 2, _ => exact False.elim (by omega)
  | _, _ + 2 => exact False.elim (by omega)

theorem pow2_sub_pow_b_mod8_of_b_mod8_eq3 {b N r : Nat}
    (hb : b % 8 = 3) (hN : 3 ≤ N) (hlt : b ^ r < 2 ^ N) :
    (2 ^ N - b ^ r) % 8 = 5 ∨ (2 ^ N - b ^ r) % 8 = 7 := by
  have h2N : 2 ^ N % 8 = 0 := by
    have heq : N = (N - 3) + 3 := by omega
    rw [heq, Nat.pow_add, show 2 ^ 3 = 8 by decide, Nat.mul_mod_left]
  have hbr : ∀ k : Nat, b ^ k % 8 = 1 ∨ b ^ k % 8 = 3 := by
    intro k; induction k with
    | zero => left; rfl
    | succ k ih =>
      rw [Nat.pow_succ, Nat.mul_mod, hb]
      rcases ih with h1 | h1 <;> rw [h1] <;> decide
  have hbr' := hbr r
  omega

theorem pow2_sub_pow7_mod8_even_r {N r : Nat} (hN : 3 ≤ N) (hr : r % 2 = 0) (hlt : 7 ^ r < 2 ^ N) :
    (2 ^ N - 7 ^ r) % 8 = 7 := by
  have h2N : 2 ^ N % 8 = 0 := by
    have heq : N = (N - 3) + 3 := by omega
    rw [heq, Nat.pow_add, show 2 ^ 3 = 8 by decide, Nat.mul_mod_left]
  have h7r : 7 ^ r % 8 = 1 := by
    have heq : r = 2 * (r / 2) := by omega
    rw [heq, Nat.pow_mul]
    have h49 : 7 ^ 2 % 8 = 1 := by decide
    have hgen : ∀ k : Nat, (7 ^ 2) ^ k % 8 = 1 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih, h49]
    exact hgen (r / 2)
  omega

theorem pow2_sub_pow7_dvd3_even_N {N r : Nat} (hN : N % 2 = 0) (hlt : 7 ^ r < 2 ^ N) :
    3 ∣ (2 ^ N - 7 ^ r) := by
  have h2N : 2 ^ N % 3 = 1 := by
    have heq : N = 2 * (N / 2) := by omega
    rw [heq, Nat.pow_mul]
    have hgen : ∀ k : Nat, (2 ^ 2) ^ k % 3 = 1 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
    exact hgen (N / 2)
  have h7r : ∀ k : Nat, 7 ^ k % 3 = 1 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
  have h7r' := h7r r
  exact Nat.dvd_of_mod_eq_zero (by omega)

/-! ## Section 5: Rotation-Difference Obstructions for Generalized `(a, b, d)` Cycles -/

/-- Reduced denominator `D' = D / gcd(D, d)` divides every rotation difference
    `|C_{a,b}(rotL s₁ W) - C_{a,b}(rotL s₂ W)|` (whenever `d ≥ 1`). -/
theorem ab_cycle_reduced_denom_dvd_rot_diff {a b d N : Nat} {W : List Bool} {x : Nat → Nat}
    (hd : 1 ≤ d) (hcyc : IsAbCycle a b d N W x) (s₁ s₂ : Nat) :
    let D := a ^ N - b ^ ones W
    let D' := D / Nat.gcd D d
    D' ∣ natAbsDiff (wordCAb a b (rotL s₁ W)) (wordCAb a b (rotL s₂ W)) := by
  intro D D'
  have h1 := ab_cycle_equation hcyc s₁
  have h2 := ab_cycle_equation hcyc s₂
  have hD_dvd : D ∣ d * natAbsDiff (wordCAb a b (rotL s₁ W)) (wordCAb a b (rotL s₂ W)) := by
    unfold natAbsDiff
    by_cases hle : wordCAb a b (rotL s₁ W) ≤ wordCAb a b (rotL s₂ W)
    · rw [if_pos hle, Nat.mul_sub_left_distrib, ← h1, ← h2]
      exact ⟨x s₂ - x s₁, (Nat.mul_sub_left_distrib D (x s₂) (x s₁)).symm⟩
    · rw [if_neg hle, Nat.mul_sub_left_distrib, ← h1, ← h2]
      exact ⟨x s₁ - x s₂, (Nat.mul_sub_left_distrib D (x s₁) (x s₂)).symm⟩
  let g := Nat.gcd D d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right D hd
  have hD_eq : D = g * D' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left D d)).symm
  have hd_eq : d = g * (d / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right D d)).symm
  have hD'_dvd_mul : D' ∣ (d / g) * natAbsDiff (wordCAb a b (rotL s₁ W)) (wordCAb a b (rotL s₂ W)) := by
    rcases hD_dvd with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hmul : g * ((d / g) * natAbsDiff (wordCAb a b (rotL s₁ W)) (wordCAb a b (rotL s₂ W))) =
        g * (D' * k) := by
      calc g * ((d / g) * natAbsDiff (wordCAb a b (rotL s₁ W)) (wordCAb a b (rotL s₂ W)))
          = (g * (d / g)) * natAbsDiff (wordCAb a b (rotL s₁ W)) (wordCAb a b (rotL s₂ W)) := by ac_rfl
        _ = d * natAbsDiff (wordCAb a b (rotL s₁ W)) (wordCAb a b (rotL s₂ W)) := by rw [← hd_eq]
        _ = D * k := hk
        _ = (g * D') * k := by rw [← hD_eq]
        _ = g * (D' * k) := by ac_rfl
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
  have hcop_D' : Nat.gcd D' (d / g) = 1 := by
    let c := Nat.gcd D' (d / g)
    have hc1 : g * c ∣ D := by
      rcases Nat.gcd_dvd_left D' (d / g) with ⟨t, ht⟩
      refine ⟨t, ?_⟩; conv => lhs; rw [hD_eq, ht]
      dsimp [c]; ac_rfl
    have hc2 : g * c ∣ d := by
      rcases Nat.gcd_dvd_right D' (d / g) with ⟨t, ht⟩
      refine ⟨t, ?_⟩; conv => lhs; rw [hd_eq, ht]
      dsimp [c]; ac_rfl
    have hgc : g * c ∣ g := Nat.dvd_gcd hc1 hc2
    have hle : g * c ≤ g := Nat.le_of_dvd hg_pos hgc
    have hc_pos : 1 ≤ c := by
      have hdg_pos : 0 < d / g := by
        have hle_gd : g ≤ d := Nat.le_of_dvd hd (Nat.gcd_dvd_right D d)
        exact (Nat.le_div_iff_mul_le hg_pos).mpr (by omega)
      exact Nat.gcd_pos_of_pos_right D' hdg_pos
    have h1 : g * c ≤ g * 1 := by omega
    have := Nat.le_of_mul_le_mul_left h1 hg_pos
    omega
  exact dvd_of_gcd_one_mul_left hcop_D' hD'_dvd_mul

/-- **Pillar 1A — Universal `5x+1` (and all `b ≡ 1 mod 4`) Rotation-Difference Obstruction**:
    For ANY positive `(2, b, 1)`-cycle with `b ≡ 1 (mod 4)` (in particular `5x+1`) and `N ≥ 2, r ≥ 1`,
    there exists a prime `p ≡ 3 (mod 4)` dividing both the positive denominator `D = 2^N - b^r`
    (coprime to `2 * b`) and every rotation difference `|C_{2,b}(rotL s₁ W) - C_{2,b}(rotL s₂ W)|`.
    In particular, no nonzero rotation difference can equal `2^i * b^j * (u² + v²)` with `gcd(u, v) = 1`. -/
theorem cycle_b_mod4_eq1_rot_diff_has_prime_3_mod4 {b N : Nat} {W : List Bool} {x : Nat → Nat}
    (hb : b % 4 = 1) (hb3 : 3 ≤ b) (hN : 2 ≤ N) (hr : 1 ≤ ones W)
    (hcyc : IsAbCycle 2 b 1 N W x) (s₁ s₂ : Nat) :
    ∃ p : Nat, IsPrime p ∧ p % 4 = 3 ∧
      p ∣ (2 ^ N - b ^ ones W) ∧
      p ∣ natAbsDiff (wordCAb 2 b (rotL s₁ W)) (wordCAb 2 b (rotL s₂ W)) := by
  have hlt : b ^ ones W < 2 ^ N := ab_cycle_growth_bound hcyc (by decide) (by omega) (by decide) hr
  have hmod : (2 ^ N - b ^ ones W) % 4 = 3 := pow2_sub_pow_b_mod4_of_b_mod4_eq1 hb hN hlt
  obtain ⟨p, hp, hpdvd, hp3⟩ := exists_prime_3_mod4 hmod
  have hD_dvd : (2 ^ N - b ^ ones W) ∣ natAbsDiff (wordCAb 2 b (rotL s₁ W)) (wordCAb 2 b (rotL s₂ W)) := by
    have h := ab_cycle_reduced_denom_dvd_rot_diff (by decide) hcyc s₁ s₂
    simpa [Nat.gcd_one_right] using h
  exact ⟨p, hp, hp3, hpdvd, Nat.dvd_trans hpdvd hD_dvd⟩

/-- **Pillar 1B — Parity-Refined `5x+1` Quadratic-Character Obstructions**:
    For every positive `5x+1` cycle (`N ≥ 3, r ≥ 1`), with `D = 2^N - 5^r > 0`:
    (1) Always: `∃ p ≡ 3 (mod 4)` dividing `D` and every rotation difference;
    (2) If `N` is odd: `∃ p ≡ 2, 3 (mod 5)` dividing `D` and every rotation difference (`(5/p) = -1`);
    (3) If `r` is odd: `∃ p ≡ 3, 5 (mod 8)` dividing `D` and every rotation difference (`(2/p) = -1`);
    (4) If `r` is even: `∃ p ≡ 5, 7 (mod 8)` dividing `D` and every rotation difference (`(-2/p) = -1`);
    (5) If `N % 2 ≠ r % 2`: `∃ p` with `chi10Minus p = true` (`(10/p) = -1`) dividing `D` and every rotation diff. -/
theorem cycle_5x1_rot_diff_character_suite {N : Nat} {W : List Bool} {x : Nat → Nat}
    (hN : 3 ≤ N) (hr : 1 ≤ ones W) (hcyc : IsAbCycle 2 5 1 N W x) (s₁ s₂ : Nat) :
    let D := 2 ^ N - 5 ^ ones W
    let diff := natAbsDiff (wordCAb 2 5 (rotL s₁ W)) (wordCAb 2 5 (rotL s₂ W))
    (∃ p, IsPrime p ∧ p % 4 = 3 ∧ p ∣ D ∧ p ∣ diff) ∧
    (N % 2 = 1 → ∃ p, IsPrime p ∧ (p % 5 = 2 ∨ p % 5 = 3) ∧ p ∣ D ∧ p ∣ diff) ∧
    (ones W % 2 = 1 → ∃ p, IsPrime p ∧ (p % 8 = 3 ∨ p % 8 = 5) ∧ p ∣ D ∧ p ∣ diff) ∧
    (ones W % 2 = 0 → ∃ p, IsPrime p ∧ (p % 8 = 5 ∨ p % 8 = 7) ∧ p ∣ D ∧ p ∣ diff) ∧
    (N % 2 ≠ ones W % 2 → ∃ p, IsPrime p ∧ chi10Minus p = true ∧ p ∣ D ∧ p ∣ diff) := by
  intro D diff
  have hlt : 5 ^ ones W < 2 ^ N := ab_cycle_growth_bound hcyc (by decide) (by decide) (by decide) hr
  have hD_dvd : D ∣ diff := by
    have h := ab_cycle_reduced_denom_dvd_rot_diff (by decide) hcyc s₁ s₂
    simpa [Nat.gcd_one_right] using h
  refine ⟨cycle_b_mod4_eq1_rot_diff_has_prime_3_mod4 rfl (by decide) (by omega) hr hcyc s₁ s₂,
    fun hNodd => ?_, fun hrodd => ?_, fun hrev => ?_, fun hne => ?_⟩
  · obtain ⟨p, hp, hpd, hp5⟩ := exists_prime_2_or_3_mod5 ((pow2_sub_pow5_mod5 hr hlt).1 hNodd)
    exact ⟨p, hp, hp5, hpd, Nat.dvd_trans hpd hD_dvd⟩
  · obtain ⟨p, hp, hpd, hp8⟩ := exists_prime_3_or_5_mod8 (Or.inl ((pow2_sub_pow5_mod8 hN hlt).2 hrodd))
    exact ⟨p, hp, hp8, hpd, Nat.dvd_trans hpd hD_dvd⟩
  · obtain ⟨p, hp, hpd, hp8⟩ := exists_prime_5_or_7_mod8 (Or.inr ((pow2_sub_pow5_mod8 hN hlt).1 hrev))
    exact ⟨p, hp, hp8, hpd, Nat.dvd_trans hpd hD_dvd⟩
  · obtain ⟨p, hp, hpd, hp10⟩ := exists_prime_chi10_minus (pow2_sub_pow5_chi10_minus hN hr hlt hne)
    exact ⟨p, hp, hp10, hpd, Nat.dvd_trans hpd hD_dvd⟩

/-- **Pillar 1C — `3x + d` (and `b ≡ 3 mod 8`) Rotation-Difference Obstruction**:
    Whenever `b ≡ 3 (mod 8)` and `d ≥ 1` is odd with NO prime divisor `p ≡ 5, 7 (mod 8)`
    (e.g. `d ∈ {1, 11, 17, 19, 41, 43, ...}`, explicitly excluding `d = 5, 7` which host real
    `3x+5` and `3x+7` cycles), every `(2, b, d)`-cycle with `N ≥ 3, r ≥ 1` has `D' = D / gcd(D, d)`
    satisfying `D' % 8 ∈ {5, 7}` and hence forces a prime `p ≡ 5, 7 (mod 8)` dividing both `D'`
    and every rotation difference. -/
theorem cycle_b_mod8_eq3_d_rot_diff_has_prime_5_7_mod8 {b d N : Nat} {W : List Bool} {x : Nat → Nat}
    (hb : b % 8 = 3) (hb3 : 3 ≤ b) (hd : 1 ≤ d) (hd_odd : d % 2 = 1)
    (hd_no57 : ∀ p, IsPrime p → p ∣ d → ¬ (p % 8 = 5 ∨ p % 8 = 7))
    (hN : 3 ≤ N) (hr : 1 ≤ ones W) (hcyc : IsAbCycle 2 b d N W x) (s₁ s₂ : Nat) :
    let D := 2 ^ N - b ^ ones W
    let D' := D / Nat.gcd D d
    ∃ p : Nat, IsPrime p ∧ (p % 8 = 5 ∨ p % 8 = 7) ∧
      p ∣ D' ∧
      p ∣ natAbsDiff (wordCAb 2 b (rotL s₁ W)) (wordCAb 2 b (rotL s₂ W)) := by
  intro D D'
  have hlt : b ^ ones W < 2 ^ N := ab_cycle_growth_bound hcyc (by decide) (Nat.le_trans (by decide) hb3) hd hr
  let g := Nat.gcd D d
  have hD_mod : D % 8 = 5 ∨ D % 8 = 7 := pow2_sub_pow_b_mod8_of_b_mod8_eq3 hb hN hlt
  have hg_odd : g % 2 = 1 := odd_of_dvd_odd hd_odd (Nat.gcd_dvd_right D d)
  have hg_no57 : ¬ (g % 8 = 5 ∨ g % 8 = 7) := by
    intro h57
    obtain ⟨p, hp, hpg, hp57⟩ := exists_prime_5_or_7_mod8 h57
    exact hd_no57 p hp (Nat.dvd_trans hpg (Nat.gcd_dvd_right D d)) hp57
  have hg_13 : g % 8 = 1 ∨ g % 8 = 3 := by omega
  have hD_eq : g * D' = D := Nat.mul_div_cancel' (Nat.gcd_dvd_left D d)
  have hD'_mod : D' % 8 = 5 ∨ D' % 8 = 7 := by
    have hm := Nat.mul_mod g D' 8; rw [hD_eq] at hm
    rcases hg_13 with h1 | h3 <;> rcases hD_mod with h5 | h7
    · rw [h1, h5] at hm; left; omega
    · rw [h1, h7] at hm; right; omega
    · rw [h3, h5] at hm; right; omega
    · rw [h3, h7] at hm; left; omega
  obtain ⟨p, hp, hpD', hp57⟩ := exists_prime_5_or_7_mod8 hD'_mod
  exact ⟨p, hp, hp57, hpD', Nat.dvd_trans hpD' (ab_cycle_reduced_denom_dvd_rot_diff hd hcyc s₁ s₂)⟩

/-! ## Section 6: Christoffel Swap-Pair & Generalized Morphic-Christoffel Commutator -/

/-- Lower Christoffel word `dChrLo n m`. -/
def dChrLo (n m : Nat) : List Bool :=
  (List.range n).map (fun j => decide ((j * m) / n < ((j + 1) * m) / n))

theorem dChrLo_length (n m : Nat) : (dChrLo n m).length = n := by simp [dChrLo]

private theorem ceilDiv_eq_div_add_one {a n : Nat} (hn : 0 < n) (hnd : a % n ≠ 0) :
    (a + n - 1) / n = a / n + 1 := by
  have hdiv := Nat.div_add_mod a n
  have hmod_lt : a % n < n := Nat.mod_lt a hn
  have h1 : a + n - 1 = (a % n - 1) + n * (a / n + 1) := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  rw [h1, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt (by omega : a % n - 1 < n), Nat.zero_add]

/-- **Constructive Christoffel Swap-Pair Theorem (`christoffel_swap_pair`)**:
    For all coprime `1 ≤ m < n`, there exist a word `P` (length `n - 2`) and rotations `s₁, s₂`
    such that `rotL s₁ (dStar n m) = P ++ [true, false]` and `rotL s₂ (dStar n m) = P ++ [false, true]`. -/
theorem christoffel_swap_pair {n m : Nat} (hm : 1 ≤ m) (hmn : m < n) (hcop : Nat.gcd n m = 1) :
    ∃ (P : List Bool) (s₁ s₂ : Nat),
      rotL s₁ (dStar n m) = P ++ [true, false] ∧
      rotL s₂ (dStar n m) = P ++ [false, true] := by
  -- Find s < n such that (s * m) % n = 1 via Bezout
  obtain ⟨u, v, huv⟩ := bezout_gcd m n
  rw [Nat.gcd_comm, hcop] at huv
  let s_int : Int := u % (n : Int)
  have hs_nn : 0 ≤ s_int := Int.emod_nonneg u (by omega)
  have hs_lt_I : s_int < (n : Int) := Int.emod_lt_of_pos u (by omega)
  let s : Nat := s_int.toNat
  have hs_cast : (s : Int) = s_int := Int.toNat_of_nonneg hs_nn
  have hs_lt : s < n := by omega
  have hsm_mod : (s * m) % n = 1 := by
    have hdiv_u : (n : Int) ∣ u - s_int := ⟨u / (n : Int), by dsimp [s_int]; have := Int.ediv_add_emod u (n : Int); omega⟩
    have h1 : (n : Int) ∣ (s_int * (m : Int) - 1) := by
      rcases hdiv_u with ⟨q, hq⟩
      refine ⟨-(q * (m : Int) + v), ?_⟩
      have heq : s_int * (m : Int) - 1 = -(u - s_int) * (m : Int) - v * (n : Int) := by
        rw [Int.neg_mul, Int.sub_mul]; omega
      rw [heq, hq]
      rw [Int.mul_neg, Int.mul_add, Int.neg_add]
      have t1 : -((n : Int) * q) * (m : Int) = -((n : Int) * (q * (m : Int))) := by rw [Int.neg_mul, Int.mul_assoc]
      have t2 : v * (n : Int) = (n : Int) * v := Int.mul_comm v (n : Int)
      rw [t1, t2]; omega
    rcases h1 with ⟨q, hq⟩
    have hsmI : ((s * m : Nat) : Int) = (n : Int) * q + 1 := by
      rw [Int.ofNat_mul, hs_cast]; omega
    have hq_nn : 0 ≤ q := by
      have hsm_pos : 0 ≤ ((s * m : Nat) : Int) := Int.ofNat_nonneg _
      by_cases hqneg : q < 0
      · have hle : (n : Int) * q ≤ -(n : Int) := by
          have : q ≤ -1 := by omega
          have := Int.mul_le_mul_of_nonneg_left this (by omega : (0 : Int) ≤ (n : Int))
          omega
        omega
      · omega
    have hsm_nat : s * m = n * q.toNat + 1 := by
      have hqc : (q.toNat : Int) = q := Int.toNat_of_nonneg hq_nn
      have hcast : ((s * m : Nat) : Int) = ((n * q.toNat + 1 : Nat) : Int) := by
        rw [Int.ofNat_add, Int.ofNat_mul n q.toNat, hqc]; exact hsmI
      exact Int.ofNat.inj hcast
    rw [hsm_nat, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  -- Show rotL s (dStar n m) = dChrLo n m
  have hrot_lo : rotL s (dStar n m) = dChrLo n m := by
    apply List.ext_getElem
    · simp [rotL_length, dStar_length, dChrLo_length]
    · intro j hj1 hj2
      rw [rotL_getElem s (dStar n m) j hj1]
      have hj_lt : j < n := by rw [dChrLo_length] at hj2; exact hj2
      simp only [dStar_length, dStar, dChrLo, List.getElem_map, List.getElem_range]
      let a := (s + j) % n
      have hdiv_step : ∀ k < n,
          (((k + 1) * m + n - 1) / n - (k * m + n - 1) / n) =
          if (k * m + n - 1) % n + m ≥ n then 1 else 0 := by
        intro k _
        have hdm := Nat.div_add_mod (k * m + n - 1) n
        have hlt := Nat.mod_lt (k * m + n - 1) (by omega : 0 < n)
        have hadd : (k + 1) * m + n - 1 = (k * m + n - 1) + m := by rw [Nat.add_mul, Nat.one_mul]; omega
        rw [hadd]
        by_cases hge : (k * m + n - 1) % n + m ≥ n
        · rw [if_pos hge]
          have heq : (k * m + n - 1) + m = ((k * m + n - 1) % n + m - n) + n * ((k * m + n - 1) / n + 1) := by
            rw [Nat.mul_add, Nat.mul_one]; omega
          rw [heq, Nat.add_mul_div_left _ _ (by omega : 0 < n),
              Nat.div_eq_of_lt (by omega : (k * m + n - 1) % n + m - n < n), Nat.zero_add]; omega
        · rw [if_neg hge]
          have heq : (k * m + n - 1) + m = ((k * m + n - 1) % n + m) + n * ((k * m + n - 1) / n) := by omega
          rw [heq, Nat.add_mul_div_left _ _ (by omega : 0 < n),
              Nat.div_eq_of_lt (by omega : (k * m + n - 1) % n + m < n), Nat.zero_add]; omega
      have hdiv_lo : ∀ k < n,
          (((k + 1) * m) / n - (k * m) / n) =
          if (k * m) % n + m ≥ n then 1 else 0 := by
        intro k _
        have hdm := Nat.div_add_mod (k * m) n
        have hlt := Nat.mod_lt (k * m) (by omega : 0 < n)
        have hadd : (k + 1) * m = k * m + m := by rw [Nat.add_mul, Nat.one_mul]
        rw [hadd]
        by_cases hge : (k * m) % n + m ≥ n
        · rw [if_pos hge]
          have heq : k * m + m = ((k * m) % n + m - n) + n * ((k * m) / n + 1) := by
            rw [Nat.mul_add, Nat.mul_one]; omega
          rw [heq, Nat.add_mul_div_left _ _ (by omega : 0 < n),
              Nat.div_eq_of_lt (by omega : (k * m) % n + m - n < n), Nat.zero_add]; omega
        · rw [if_neg hge]
          have heq : k * m + m = ((k * m) % n + m) + n * ((k * m) / n) := by omega
          rw [heq, Nat.add_mul_div_left _ _ (by omega : 0 < n),
              Nat.div_eq_of_lt (by omega : (k * m) % n + m < n), Nat.zero_add]; omega
      have hmod_eq : (a * m + n - 1) % n = (j * m) % n := by
        have ham : (a * m) % n = ((s * m) + j * m) % n := by
          dsimp [a]
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.add_mul]
        have ham1 : (a * m) % n = (1 + j * m) % n := by
          rw [ham, Nat.add_mod (s * m) (j * m) n, hsm_mod, Nat.add_mod 1 (j * m) n, Nat.mod_eq_of_lt (by omega : 1 < n)]
        have hjm_lt : (j * m) % n < n := Nat.mod_lt _ (by omega)
        have hsub1 : (a * m + (n - 1)) % n = (j * m) % n := by
          rw [Nat.add_mod, ham1, ← Nat.add_mod,
              show 1 + j * m + (n - 1) = j * m + n by omega, Nat.add_mod_right]
        have : a * m + n - 1 = a * m + (n - 1) := by omega
        rwa [this]
      have h1 := hdiv_step a (Nat.mod_lt _ (by omega))
      have h2 := hdiv_lo j hj_lt
      have hmono1 : (a * m + n - 1) / n ≤ ((a + 1) * m + n - 1) / n :=
        nat_div_mono (by rw [Nat.succ_mul]; omega)
      have hmono2 : (j * m) / n ≤ ((j + 1) * m) / n :=
        nat_div_mono (by rw [Nat.succ_mul]; omega)
      rw [hmod_eq] at h1
      by_cases hge : (j * m) % n + m ≥ n
      · rw [if_pos hge] at h1 h2
        have hl : (a * m + n - 1) / n < ((a + 1) * m + n - 1) / n := by omega
        have hr : (j * m) / n < ((j + 1) * m) / n := by omega
        simp [hl, hr]
      · rw [if_neg hge] at h1 h2
        have hl : ¬ ((a * m + n - 1) / n < ((a + 1) * m + n - 1) / n) := by omega
        have hr : ¬ ((j * m) / n < ((j + 1) * m) / n) := by omega
        simp [hl, hr]
  -- Extract shared palindrome P of length n - 2
  let P := (dStar n m).drop 1 |>.take (n - 2)
  have hPlen : P.length = n - 2 := by
    dsimp [P]; rw [List.length_take, List.length_drop, dStar_length]; omega
  have hP_get : ∀ (j : Nat) (hj : j < n - 2),
      P[j]'(by rw [hPlen]; exact hj) = (dStar n m)[j + 1]'(by rw [dStar_length]; omega) := by
    intro j hj; dsimp [P]; rw [List.getElem_take, List.getElem_drop]; congr 1; omega
  have hstar_0 : (dStar n m)[0]'(by rw [dStar_length]; omega) = true := by
    simp only [dStar, List.getElem_map, List.getElem_range, Nat.zero_mul, Nat.zero_add, Nat.one_mul]
    rw [Nat.div_eq_of_lt (by omega : n - 1 < n)]
    have hge1 : 1 ≤ (m + n - 1) / n := (Nat.le_div_iff_mul_le (by omega : 0 < n)).mpr (by omega)
    exact decide_eq_true_eq.mpr (by omega)
  have hstar_last : (dStar n m)[n - 1]'(by rw [dStar_length]; omega) = false := by
    simp only [dStar, List.getElem_map, List.getElem_range]
    have hn1 : (n - 1) + 1 = n := by omega
    rw [hn1]
    have hR : (n * m + n - 1) / n = m := by
      have heq : n * m + n - 1 = (n - 1) + n * m := by omega
      rw [heq, Nat.add_mul_div_left _ _ (by omega : 0 < n), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hL : ((n - 1) * m + n - 1) / n = m := by
      have hmul : (n - 1) * m + m = n * m := by
        calc (n - 1) * m + m = (n - 1) * m + 1 * m := by rw [Nat.one_mul]
          _ = ((n - 1) + 1) * m := (Nat.add_mul (n - 1) 1 m).symm
          _ = n * m := by rw [hn1]
      have heq : (n - 1) * m + n - 1 = (n - 1 - m) + n * m := by omega
      rw [heq, Nat.add_mul_div_left _ _ (by omega : 0 < n), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    rw [hL, hR]; exact decide_eq_false (Nat.lt_irrefl m)
  have hlo_0 : (dChrLo n m)[0]'(by rw [dChrLo_length]; omega) = false := by
    simp only [dChrLo, List.getElem_map, List.getElem_range, Nat.zero_mul, Nat.zero_add,
      Nat.one_mul, Nat.zero_div, Nat.div_eq_of_lt hmn]
    exact decide_eq_false (Nat.lt_irrefl 0)
  have hlo_last : (dChrLo n m)[n - 1]'(by rw [dChrLo_length]; omega) = true := by
    simp only [dChrLo, List.getElem_map, List.getElem_range]
    have hn1 : (n - 1) + 1 = n := by omega
    rw [hn1, Nat.mul_div_right m (by omega : 0 < n)]
    have hL : ((n - 1) * m) / n = m - 1 := by
      have hmul : (n - 1) * m + m = n * m := by
        calc (n - 1) * m + m = (n - 1) * m + 1 * m := by rw [Nat.one_mul]
          _ = ((n - 1) + 1) * m := (Nat.add_mul (n - 1) 1 m).symm
          _ = n * m := by rw [hn1]
      have heq : (n - 1) * m = (n - m) + n * (m - 1) := by
        have : n * (m - 1) + n = n * m := by rw [← Nat.mul_succ]; congr 1; omega
        omega
      rw [heq, Nat.add_mul_div_left _ _ (by omega : 0 < n), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    rw [hL]; exact decide_eq_true_eq.mpr (by omega)
  have hmid_eq : ∀ (k : Nat) (hk1 : 1 ≤ k) (hk2 : k < n - 1),
      (dChrLo n m)[k]'(by rw [dChrLo_length]; omega) =
      (dStar n m)[k]'(by rw [dStar_length]; omega) := by
    intro k hk1 hk2
    have hnd1 : (k * m) % n ≠ 0 := fun h0 => by
      have hnk : n ∣ k := dvd_of_gcd_one_mul_right hcop (Nat.dvd_of_mod_eq_zero h0)
      have := Nat.le_of_dvd (by omega) hnk; omega
    have hnd2 : ((k + 1) * m) % n ≠ 0 := fun h0 => by
      have hnk : n ∣ k + 1 := dvd_of_gcd_one_mul_right hcop (Nat.dvd_of_mod_eq_zero h0)
      have := Nat.le_of_dvd (by omega) hnk; omega
    simp only [dChrLo, dStar, List.getElem_map, List.getElem_range]
    rw [ceilDiv_eq_div_add_one (by omega) hnd1, ceilDiv_eq_div_add_one (by omega) hnd2]
    by_cases h : (k * m) / n < ((k + 1) * m) / n
    · simp [h]
    · have h' : ¬ ((k * m) / n + 1 < ((k + 1) * m) / n + 1) := by omega
      simp [h, h']
  have hstar_decomp : dStar n m = [true] ++ (P ++ [false]) := by
    apply List.ext_getElem
    · simp [dStar_length, hPlen]; omega
    · intro i hi1 _
      have hin : i < n := by rw [dStar_length] at hi1; exact hi1
      cases i with
      | zero => exact hstar_0
      | succ j =>
        simp only [List.cons_append, List.nil_append, List.getElem_cons_succ]
        by_cases hlt : j < P.length
        · rw [List.getElem_append_left hlt, hP_get j (by omega)]
        · rw [List.getElem_append_right (by omega)]
          have hj : j = n - 2 := by rw [hPlen] at hlt; omega
          have hsub : j - P.length = 0 := by rw [hPlen]; omega
          simp only [hsub, List.getElem_cons_zero]
          simpa [show j + 1 = n - 1 by omega] using hstar_last
  have hlo_decomp : dChrLo n m = [false] ++ (P ++ [true]) := by
    apply List.ext_getElem
    · simp [dChrLo_length, hPlen]; omega
    · intro i hi1 _
      have hin : i < n := by rw [dChrLo_length] at hi1; exact hi1
      cases i with
      | zero => exact hlo_0
      | succ j =>
        simp only [List.cons_append, List.nil_append, List.getElem_cons_succ]
        by_cases hlt : j < P.length
        · rw [List.getElem_append_left hlt, hP_get j (by omega)]
          exact hmid_eq (j + 1) (by omega) (by omega)
        · rw [List.getElem_append_right (by omega)]
          have hj : j = n - 2 := by rw [hPlen] at hlt; omega
          have hsub : j - P.length = 0 := by rw [hPlen]; omega
          simp only [hsub, List.getElem_cons_zero]
          simpa [show j + 1 = n - 1 by omega] using hlo_last
  refine ⟨P, s + 1, 1, ?_, ?_⟩
  · calc rotL (s + 1) (dStar n m)
      _ = rotL 1 (rotL s (dStar n m)) := (rotL_add s 1 (dStar n m)).symm
      _ = rotL 1 (dChrLo n m) := by rw [hrot_lo]
      _ = rotL ([false].length) ([false] ++ (P ++ [true])) := by rw [hlo_decomp]; rfl
      _ = (P ++ [true]) ++ [false] := rotL_append_left [false] (P ++ [true])
      _ = P ++ [true, false] := by simp [List.append_assoc]
  · calc rotL 1 (dStar n m)
      _ = rotL ([true].length) ([true] ++ (P ++ [false])) := by rw [hstar_decomp]; rfl
      _ = (P ++ [false]) ++ [true] := rotL_append_left [true] (P ++ [false])
      _ = P ++ [false, true] := by simp [List.append_assoc]

/-! ### Generalized Morphism Algebra & Commutator `Γ_{a,b}(u, v)` -/

theorem applyMorph_append (u v w₁ w₂ : List Bool) :
    applyMorph u v (w₁ ++ w₂) = applyMorph u v w₁ ++ applyMorph u v w₂ := by
  induction w₁ with
  | nil => simp [applyMorph]
  | cons b ws ih => cases b <;> simp [applyMorph, ih, List.append_assoc]

theorem applyMorph_length (u v w : List Bool) :
    (applyMorph u v w).length = ones w * u.length + (w.length - ones w) * v.length := by
  induction w with
  | nil => simp [applyMorph, ones]
  | cons b ws ih =>
    have hle := ones_le_length ws
    cases b with
    | true =>
      have h1 : ones (true :: ws) = ones ws + 1 := by simp [ones]; omega
      rw [h1]; simp only [applyMorph, List.length_append, List.length_cons, ih]
      have hsub : ws.length + 1 - (ones ws + 1) = ws.length - ones ws := by omega
      rw [hsub, Nat.add_mul, Nat.one_mul]; omega
    | false =>
      have h0 : ones (false :: ws) = ones ws := by simp [ones]
      rw [h0]; simp only [applyMorph, List.length_append, List.length_cons, ih]
      have hsub : ws.length + 1 - ones ws = (ws.length - ones ws) + 1 := by omega
      rw [hsub, Nat.add_mul, Nat.one_mul]; omega

theorem ones_applyMorph (u v w : List Bool) :
    ones (applyMorph u v w) = ones w * ones u + (w.length - ones w) * ones v := by
  induction w with
  | nil => simp [applyMorph, ones]
  | cons b ws ih =>
    have hle := ones_le_length ws
    cases b with
    | true =>
      have h1 : ones (true :: ws) = ones ws + 1 := by simp [ones]; omega
      rw [h1]; simp only [applyMorph, ones_append, List.length_cons, ih]
      have hsub : ws.length + 1 - (ones ws + 1) = ws.length - ones ws := by omega
      rw [hsub, Nat.add_mul, Nat.one_mul]; omega
    | false =>
      have h0 : ones (false :: ws) = ones ws := by simp [ones]
      rw [h0]; simp only [applyMorph, ones_append, List.length_cons, ih]
      have hsub : ws.length + 1 - ones ws = (ws.length - ones ws) + 1 := by omega
      rw [hsub, Nat.add_mul, Nat.one_mul]; omega

theorem applyMorph_rotL_exists (u v : List Bool) (s : Nat) (w : List Bool) :
    ∃ t : Nat, rotL t (applyMorph u v w) = applyMorph u v (rotL s w) := by
  cases w with
  | nil => exact ⟨0, rfl⟩
  | cons b bs =>
    let k := s % (b :: bs).length
    have hW : b :: bs = (b :: bs).take k ++ (b :: bs).drop k := (List.take_append_drop k (b :: bs)).symm
    have hrot : rotL s (b :: bs) = (b :: bs).drop k ++ (b :: bs).take k := rfl
    refine ⟨(applyMorph u v ((b :: bs).take k)).length, ?_⟩
    rw [hrot, applyMorph_append]
    conv => lhs; arg 2; rw [hW, applyMorph_append]
    exact rotL_append_left (applyMorph u v ((b :: bs).take k)) (applyMorph u v ((b :: bs).drop k))

/-- Generalized wave-sum commutator `Γ_{a,b}(u, v) = C_{a,b}(u ++ v) - C_{a,b}(v ++ u)`. -/
def commutatorGammaAb (a b : Nat) (u v : List Bool) : Int :=
  (wordCAb a b (u ++ v) : Int) - (wordCAb a b (v ++ u) : Int)

theorem commutatorGammaAb_eq (a b : Nat) (u v : List Bool) :
    commutatorGammaAb a b u v =
      (((b ^ ones v : Nat) : Int) - ((a ^ v.length : Nat) : Int)) * (wordCAb a b u : Int) -
      (((b ^ ones u : Nat) : Int) - ((a ^ u.length : Nat) : Int)) * (wordCAb a b v : Int) := by
  unfold commutatorGammaAb
  rw [wordCAb_append a b u v, wordCAb_append a b v u]
  simp only [Int.ofNat_add, Int.ofNat_mul, Int.sub_mul]
  omega

/-- Shift an `IsAbCycle` left by `k` steps, rotating its parity word by `k`. -/
theorem ab_cycle_shift {a b d N : Nat} {W : List Bool} {x : Nat → Nat}
    (hcyc : IsAbCycle a b d N W x) (k : Nat) :
    IsAbCycle a b d N (rotL k W) (fun t => x (k + t)) where
  len_eq := by rw [rotL_length, hcyc.len_eq]
  pos_len := hcyc.pos_len
  periodic := fun t => by rw [← Nat.add_assoc]; exact hcyc.periodic (k + t)
  pos_val := fun t => hcyc.pos_val (k + t)
  step := fun t => by
    dsimp only
    have hmod_lt : t % N < (rotL k W).length := by rw [rotL_length, hcyc.len_eq]; exact Nat.mod_lt t hcyc.pos_len
    have hget := rotL_getElem k W (t % N) hmod_lt
    simp only [hcyc.len_eq] at hget
    have hidx_eq : (k + t % N) % N = (k + t) % N := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hget]
    have hstep := hcyc.step (k + t)
    dsimp only at hstep
    have hcast : W[(k + t % N) % N]'(by rw [hcyc.len_eq]; exact Nat.mod_lt _ hcyc.pos_len) =
        W[(k + t) % N]'(by rw [hcyc.len_eq]; exact Nat.mod_lt _ hcyc.pos_len) := by
      simp [hidx_eq]
    rw [hcast, ← Nat.add_assoc]
    exact hstep

/-- **Generalized Morphic-Christoffel Commutator Master Theorem (`morphic_christoffel_commutator_dvd_ab`)**:
    For ANY coprime `a ≥ 2, b ≥ 2`, `d ≥ 1`, if a positive `(a, b, d)`-cycle has parity word
    `rotL s (repeatWord q (applyMorph u v (dStar n m)))` (`gcd(n, m) = 1, 1 ≤ m < n, q ≥ 1`),
    then on `V := applyMorph u v (dStar n m)` with `D := a^|V| - b^{ones V}` and `D' := D / gcd(D, d)`:
    `b^{ones V} < a^|V|`, `gcd(D', a) = gcd(D', b) = 1`, `D' ∣ |Γ_{a,b}(u, v)|`,
    and `D' ∣ coreAb a b |Γ_{a,b}(u, v)|`. -/
theorem morphic_christoffel_commutator_dvd_ab {a b d N n m q s : Nat} {u v : List Bool} {x : Nat → Nat}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : 1 ≤ d) (hcop_ab : Nat.gcd a b = 1)
    (hm : 1 ≤ m) (hmn : m < n) (hcop_nm : Nat.gcd n m = 1) (hq : 1 ≤ q)
    (hcyc : IsAbCycle a b d N (rotL s (repeatWord q (applyMorph u v (dStar n m)))) x)
    (hrV : 1 ≤ ones (applyMorph u v (dStar n m))) :
    let V := applyMorph u v (dStar n m)
    let D := a ^ V.length - b ^ ones V
    let D' := D / Nat.gcd D d
    1 ≤ V.length ∧ b ^ ones V < a ^ V.length ∧
      Nat.gcd D a = 1 ∧ Nat.gcd D b = 1 ∧
      Nat.gcd D' a = 1 ∧ Nat.gcd D' b = 1 ∧
      D' ∣ (commutatorGammaAb a b u v).natAbs ∧
      D' ∣ coreAb a b (commutatorGammaAb a b u v).natAbs := by
  intro V D D'
  have hN_eq : N = q * V.length := by
    have h := hcyc.len_eq
    rw [rotL_length, repeatWord_length] at h
    exact h.symm
  have hVpos : 1 ≤ V.length := by
    have hNpos := hcyc.pos_len
    cases h0 : V.length with
    | zero => rw [h0, Nat.mul_zero] at hN_eq; omega
    | succ _ => omega
  -- Un-rotate by s' so the cycle has word repeatWord q V
  let s' := (V.length - s % V.length) % V.length
  have hcyc_rot : IsAbCycle a b d (q * V.length) (repeatWord q V) (fun t => x (s' + t)) := by
    have h1 := ab_cycle_shift hcyc s'
    have hw_eq : rotL s' (rotL s (repeatWord q V)) = repeatWord q V := by
      rw [rotL_repeatWord, rotL_repeatWord, rotL_add]
      congr 1
      rw [← rotL_mod (s + s') V]
      have hmod0 : (s + s') % V.length = 0 := by
        dsimp [s']
        have hlt : s % V.length < V.length := Nat.mod_lt s (by omega)
        by_cases h0 : s % V.length = 0
        · rw [Nat.add_mod, h0, Nat.sub_zero, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.zero_mod]
        · rw [Nat.add_mod, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : V.length - s % V.length < V.length),
              show s % V.length + (V.length - s % V.length) = V.length by omega, Nat.mod_self]
      rw [hmod0, rotL_zero]
    rw [hw_eq, hN_eq] at h1
    exact h1
  have hcycV : IsAbCycle a b d V.length V (fun t => x (s' + t)) :=
    ab_cycle_repeatWord_reduce (by omega) (by omega) hd hcop_ab hq hVpos hrV hcyc_rot
  have hltV : b ^ ones V < a ^ V.length :=
    ab_cycle_growth_bound hcycV (by omega) (by omega) hd hrV
  obtain ⟨hDa, hDb⟩ := ab_denom_coprime hcop_ab hVpos hrV hltV
  have hD'_dvd_D : D' ∣ D := ⟨Nat.gcd D d, by rw [Nat.mul_comm]; exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left D d)).symm⟩
  have hD'a : Nat.gcd D' a = 1 := by
    have h1 := Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left D' a) hD'_dvd_D) (Nat.gcd_dvd_right D' a)
    rw [hDa] at h1; exact Nat.eq_one_of_dvd_one h1
  have hD'b : Nat.gcd D' b = 1 := by
    have h1 := Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left D' b) hD'_dvd_D) (Nat.gcd_dvd_right D' b)
    rw [hDb] at h1; exact Nat.eq_one_of_dvd_one h1
  -- Apply Christoffel swap pair and morphism rotation bridge
  obtain ⟨P, s₁, s₂, hs1, hs2⟩ := christoffel_swap_pair hm hmn hcop_nm
  obtain ⟨t₁, ht1⟩ := applyMorph_rotL_exists u v s₁ (dStar n m)
  obtain ⟨t₂, ht2⟩ := applyMorph_rotL_exists u v s₂ (dStar n m)
  rw [hs1, applyMorph_append] at ht1
  rw [hs2, applyMorph_append] at ht2
  let Q := applyMorph u v P
  have htf : applyMorph u v [true, false] = u ++ v := by simp [applyMorph]
  have hft : applyMorph u v [false, true] = v ++ u := by simp [applyMorph]
  rw [htf] at ht1; rw [hft] at ht2
  have hc1 : wordCAb a b (rotL t₁ V) = b ^ (ones u + ones v) * wordCAb a b Q + a ^ Q.length * wordCAb a b (u ++ v) := by
    rw [ht1, wordCAb_append, ones_append]
  have hc2 : wordCAb a b (rotL t₂ V) = b ^ (ones u + ones v) * wordCAb a b Q + a ^ Q.length * wordCAb a b (v ++ u) := by
    rw [ht2, wordCAb_append, ones_append, Nat.add_comm (ones v) (ones u)]
  have hdiff_eq : natAbsDiff (wordCAb a b (rotL t₁ V)) (wordCAb a b (rotL t₂ V)) =
      a ^ Q.length * (commutatorGammaAb a b u v).natAbs := by
    rw [hc1, hc2]
    unfold natAbsDiff commutatorGammaAb
    have hnat_int : ∀ x y : Nat, ((x : Int) - (y : Int)).natAbs = if x ≤ y then y - x else x - y := by
      intro x y; by_cases h : x ≤ y
      · simp only [h, ↓reduceIte]
        have heq : (x : Int) - (y : Int) = -((y - x : Nat) : Int) := by omega
        rw [heq, Int.natAbs_neg, Int.natAbs_ofNat]
      · simp only [h, ↓reduceIte]
        have heq : (x : Int) - (y : Int) = ((x - y : Nat) : Int) := by omega
        rw [heq, Int.natAbs_ofNat]
    rw [hnat_int (wordCAb a b (u ++ v)) (wordCAb a b (v ++ u))]
    have ha_pos : 0 < a ^ Q.length := Nat.pow_pos (by omega)
    by_cases hle : wordCAb a b (u ++ v) ≤ wordCAb a b (v ++ u)
    · have hle' : b ^ (ones u + ones v) * wordCAb a b Q + a ^ Q.length * wordCAb a b (u ++ v) ≤
          b ^ (ones u + ones v) * wordCAb a b Q + a ^ Q.length * wordCAb a b (v ++ u) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hle) _
      simp only [hle, hle', ↓reduceIte]; rw [Nat.mul_sub_left_distrib]; omega
    · have hgt : wordCAb a b (v ++ u) < wordCAb a b (u ++ v) := by omega
      have hlt' : ¬ (b ^ (ones u + ones v) * wordCAb a b Q + a ^ Q.length * wordCAb a b (u ++ v) ≤
          b ^ (ones u + ones v) * wordCAb a b Q + a ^ Q.length * wordCAb a b (v ++ u)) := by
        have := Nat.mul_lt_mul_of_pos_left hgt ha_pos; omega
      simp only [hle, hlt', ↓reduceIte]; rw [Nat.mul_sub_left_distrib]; omega
  have hD'_dvd_diff := ab_cycle_reduced_denom_dvd_rot_diff hd hcycV t₁ t₂
  rw [hdiff_eq] at hD'_dvd_diff
  have hD'_dvd_gamma : D' ∣ (commutatorGammaAb a b u v).natAbs :=
    dvd_of_gcd_one_mul_left (gcd_pow_right_eq_one hD'a Q.length) hD'_dvd_diff
  have hD'_dvd_core : D' ∣ coreAb a b (commutatorGammaAb a b u v).natAbs :=
    dvd_coreAb_of_dvd hD'a hD'b hD'_dvd_gamma
  exact ⟨hVpos, hltV, hDa, hDb, hD'a, hD'b, hD'_dvd_gamma, hD'_dvd_core⟩

/-! ## Section 7: Universal Smooth Identity & Unconditional Infinite Non-Sturmian Families -/

/-- **Universal Smooth Commutator Identity (`commutatorGammaAb_universal_smooth`)**:
    For ALL `a < b`, ALL `k ≥ 0`, ALL `t ≥ 1`:
    `Γ_{a,b}(1^{k+1} 0^t, 1^k 0^t) = -((a^t - 1) * a^k * b^k)`. -/
theorem commutatorGammaAb_universal_smooth (a b k t : Nat) (hab : a < b) (ha : 1 ≤ a) :
    commutatorGammaAb a b (List.replicate (k + 1) true ++ List.replicate t false)
      (List.replicate k true ++ List.replicate t false) =
      -(((a ^ t - 1) * a ^ k * b ^ k : Nat) : Int) := by
  let u := List.replicate (k + 1) true ++ List.replicate t false
  let v := List.replicate k true ++ List.replicate t false
  have hba : 1 ≤ b - a := by omega
  have hbaI_pos : (0 : Int) < ((b - a : Nat) : Int) := by omega
  have hlu : u.length = k + 1 + t := by simp [u]
  have hlv : v.length = k + t := by simp [v]
  have hou : ones u = k + 1 := by simp [u, ones_append, ones_replicate_true, ones_replicate_false]
  have hov : ones v = k := by simp [v, ones_append, ones_replicate_true, ones_replicate_false]
  have hCu : ((b - a : Nat) : Int) * (wordCAb a b u : Int) = ((b ^ (k + 1) : Nat) : Int) - ((a ^ (k + 1) : Nat) : Int) := by
    have hc : wordCAb a b u = wordCAb a b (List.replicate (k + 1) true) := by
      dsimp [u]; rw [wordCAb_append, ones_replicate_false, wordCAb_replicate_false]; simp
    rw [hc]
    have hnat := wordCAb_replicate_true_mul_sub a b (k + 1) (Nat.le_of_lt hab)
    have hpow : a ^ (k + 1) ≤ b ^ (k + 1) := Nat.pow_le_pow_left (Nat.le_of_lt hab) (k + 1)
    have hI : (((b - a) * wordCAb a b (List.replicate (k + 1) true) : Nat) : Int) =
        ((b ^ (k + 1) - a ^ (k + 1) : Nat) : Int) := by exact_mod_cast hnat
    rw [Int.ofNat_mul] at hI; omega
  have hCv : ((b - a : Nat) : Int) * (wordCAb a b v : Int) = ((b ^ k : Nat) : Int) - ((a ^ k : Nat) : Int) := by
    have hc : wordCAb a b v = wordCAb a b (List.replicate k true) := by
      dsimp [v]; rw [wordCAb_append, ones_replicate_false, wordCAb_replicate_false]; simp
    rw [hc]
    have hnat := wordCAb_replicate_true_mul_sub a b k (Nat.le_of_lt hab)
    have hpow : a ^ k ≤ b ^ k := Nat.pow_le_pow_left (Nat.le_of_lt hab) k
    have hI : (((b - a) * wordCAb a b (List.replicate k true) : Nat) : Int) =
        ((b ^ k - a ^ k : Nat) : Int) := by exact_mod_cast hnat
    rw [Int.ofNat_mul] at hI; omega
  -- Multiply commutatorGammaAb_eq by (b - a)
  have hmul : ((b - a : Nat) : Int) * commutatorGammaAb a b u v =
      ((b - a : Nat) : Int) * (-(((a ^ t - 1) * a ^ k * b ^ k : Nat) : Int)) := by
    rw [commutatorGammaAb_eq, hlu, hlv, hou, hov, Int.mul_sub]
    have hL1 : ((b - a : Nat) : Int) * ((((b ^ k : Nat) : Int) - ((a ^ (k + t) : Nat) : Int)) * (wordCAb a b u : Int)) =
        (((b ^ k : Nat) : Int) - ((a ^ (k + t) : Nat) : Int)) * (((b - a : Nat) : Int) * (wordCAb a b u : Int)) := by ac_rfl
    have hL2 : ((b - a : Nat) : Int) * ((((b ^ (k + 1) : Nat) : Int) - ((a ^ (k + 1 + t) : Nat) : Int)) * (wordCAb a b v : Int)) =
        (((b ^ (k + 1) : Nat) : Int) - ((a ^ (k + 1 + t) : Nat) : Int)) * (((b - a : Nat) : Int) * (wordCAb a b v : Int)) := by ac_rfl
    rw [hL1, hL2, hCu, hCv]
    let Pb : Int := ((b ^ k : Nat) : Int)
    let Pa : Int := ((a ^ k : Nat) : Int)
    let At : Int := ((a ^ t : Nat) : Int)
    have hAt1 : 1 ≤ a ^ t := Nat.pow_pos ha
    have hb1 : ((b ^ (k + 1) : Nat) : Int) = (b : Int) * Pb := by rw [Nat.pow_succ, Int.ofNat_mul, Int.mul_comm]
    have ha1 : ((a ^ (k + 1) : Nat) : Int) = (a : Int) * Pa := by rw [Nat.pow_succ, Int.ofNat_mul, Int.mul_comm]
    have hakt : ((a ^ (k + t) : Nat) : Int) = At * Pa := by rw [Nat.pow_add, Int.ofNat_mul, Int.mul_comm]
    have hak1t : ((a ^ (k + 1 + t) : Nat) : Int) = (a : Int) * At * Pa := by
      rw [show k + 1 + t = (k + t) + 1 by omega, Nat.pow_succ, Nat.pow_add]
      simp only [Int.ofNat_mul]; dsimp [Pa, At]; ac_rfl
    rw [hb1, ha1, hakt, hak1t]
    have hT1 : (Pb - At * Pa) * ((b : Int) * Pb - (a : Int) * Pa) =
        (b : Int) * (Pb * Pb) - (a : Int) * (Pa * Pb) - (b : Int) * At * (Pa * Pb) + (a : Int) * At * (Pa * Pa) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have s1 : Pb * ((b : Int) * Pb) = (b : Int) * (Pb * Pb) := by ac_rfl
      have s2 : Pb * ((a : Int) * Pa) = (a : Int) * (Pa * Pb) := by ac_rfl
      have s3 : At * Pa * ((b : Int) * Pb) = (b : Int) * At * (Pa * Pb) := by ac_rfl
      have s4 : At * Pa * ((a : Int) * Pa) = (a : Int) * At * (Pa * Pa) := by ac_rfl
      rw [s1, s2, s3, s4]; omega
    have hT2 : ((b : Int) * Pb - (a : Int) * At * Pa) * (Pb - Pa) =
        (b : Int) * (Pb * Pb) - (b : Int) * (Pa * Pb) - (a : Int) * At * (Pa * Pb) + (a : Int) * At * (Pa * Pa) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have s1 : (b : Int) * Pb * Pb = (b : Int) * (Pb * Pb) := by ac_rfl
      have s2 : (b : Int) * Pb * Pa = (b : Int) * (Pa * Pb) := by ac_rfl
      have s3 : (a : Int) * At * Pa * Pb = (a : Int) * At * (Pa * Pb) := by ac_rfl
      have s4 : (a : Int) * At * Pa * Pa = (a : Int) * At * (Pa * Pa) := by ac_rfl
      rw [s1, s2, s3, s4]; omega
    rw [hT1, hT2]
    have hRHS : ((b - a : Nat) : Int) * (-(((a ^ t - 1) * a ^ k * b ^ k : Nat) : Int)) =
        (b : Int) * (Pa * Pb) - (b : Int) * At * (Pa * Pb) - (a : Int) * (Pa * Pb) + (a : Int) * At * (Pa * Pb) := by
      have h1 : ((b - a : Nat) : Int) = (b : Int) - (a : Int) := by omega
      have h2 : (((a ^ t - 1) * a ^ k * b ^ k : Nat) : Int) = (At - 1) * (Pa * Pb) := by
        simp only [Int.ofNat_mul]; dsimp [At, Pa, Pb]
        have : ((a ^ t - 1 : Nat) : Int) = ((a ^ t : Nat) : Int) - 1 := by omega
        rw [this, Int.mul_assoc]
      rw [h1, h2, Int.mul_neg]
      have hneg : -((At - 1) * (Pa * Pb)) = (1 - At) * (Pa * Pb) := by rw [Int.sub_mul, Int.sub_mul]; omega
      rw [← Int.mul_neg, hneg, Int.sub_mul ((b : Int)) (a : Int)]
      have e1 : (b : Int) * ((1 - At) * (Pa * Pb)) = (b : Int) * (Pa * Pb) - (b : Int) * At * (Pa * Pb) := by
        rw [Int.sub_mul, Int.one_mul, Int.mul_sub, Int.mul_assoc]
      have e2 : (a : Int) * ((1 - At) * (Pa * Pb)) = (a : Int) * (Pa * Pb) - (a : Int) * At * (Pa * Pb) := by
        rw [Int.sub_mul, Int.one_mul, Int.mul_sub, Int.mul_assoc]
      rw [e1, e2]; omega
    rw [hRHS]; omega
  exact Int.eq_of_mul_eq_mul_left (by omega : ((b - a : Nat) : Int) ≠ 0) hmul

/-- **Unconditional Christoffel Exclusion for ALL `b ≡ 1 (mod 4)` (including `5x+1`)**:
    There exists ZERO positive `(2, b, 1)`-cycle (not even `x0 = 1`!) whose parity word is any
    rotation of `(dStar n m)^q` (`gcd(n, m) = 1, 1 ≤ m < n, q ≥ 1`). -/
theorem christoffel_no_cycle_b_mod4_eq1 {b N n m q s : Nat} {x : Nat → Nat}
    (hb : b % 4 = 1) (hb3 : 3 ≤ b) (hm : 1 ≤ m) (hmn : m < n) (hcop_nm : Nat.gcd n m = 1)
    (hq : 1 ≤ q)
    (hcyc : IsAbCycle 2 b 1 N (rotL s (repeatWord q (dStar n m))) x) : False := by
  have hm_eq : applyMorph [true] [false] (dStar n m) = dStar n m := by
    suffices ∀ w : List Bool, applyMorph [true] [false] w = w from this _
    intro w; induction w with | nil => rfl | cons bit ws ih => cases bit <;> simp [applyMorph, ih]
  rw [← hm_eq] at hcyc
  have hrV : 1 ≤ ones (applyMorph [true] [false] (dStar n m)) := by
    rw [hm_eq, dStar_ones n m (by omega) (by omega)]; exact hm
  have hcop_2b : Nat.gcd 2 b = 1 := by
    have hodd : b % 2 = 1 := by omega
    rw [Nat.gcd_rec, hodd]; decide
  have hres := morphic_christoffel_commutator_dvd_ab (by decide) (by omega) (by decide) hcop_2b
    hm hmn hcop_nm hq hcyc hrV
  dsimp only at hres
  have hgamma : (commutatorGammaAb 2 b [true] [false]).natAbs = 1 := by
    unfold commutatorGammaAb
    have h1 : wordCAb 2 b ([true] ++ [false]) = 1 := by simp [wordCAb, ones]
    have h2 : wordCAb 2 b ([false] ++ [true]) = 2 := by simp [wordCAb, ones]
    rw [h1, h2]; decide
  rw [hgamma, Nat.gcd_one_right, Nat.div_one] at hres
  have hD_le1 : 2 ^ (applyMorph [true] [false] (dStar n m)).length -
      b ^ ones (applyMorph [true] [false] (dStar n m)) ≤ 1 := Nat.le_of_dvd (by decide) hres.2.2.2.2.2.2.1
  have hlen2 : 2 ≤ (applyMorph [true] [false] (dStar n m)).length := by
    rw [hm_eq, dStar_length]; omega
  have hmod3 := pow2_sub_pow_b_mod4_of_b_mod4_eq1 hb hlen2 hres.2.1
  omega

/-- **Unconditional Christoffel Exclusion for `7x+1`**:
    For `7x+1`, the ONLY positive Christoffel cycle `(dStar n m)^q` has `(n, m) = (3, 1)`
    (the trivial `1 → 4 → 2 → 1` cycle!). -/
theorem christoffel_only_trivial_7x1 {N n m q s : Nat} {x : Nat → Nat}
    (hm : 1 ≤ m) (hmn : m < n) (hcop_nm : Nat.gcd n m = 1) (hq : 1 ≤ q)
    (hcyc : IsAbCycle 2 7 1 N (rotL s (repeatWord q (dStar n m))) x) :
    n = 3 ∧ m = 1 := by
  have hm_eq : applyMorph [true] [false] (dStar n m) = dStar n m := by
    suffices ∀ w : List Bool, applyMorph [true] [false] w = w from this _
    intro w; induction w with | nil => rfl | cons bit ws ih => cases bit <;> simp [applyMorph, ih]
  rw [← hm_eq] at hcyc
  have hrV : 1 ≤ ones (applyMorph [true] [false] (dStar n m)) := by
    rw [hm_eq, dStar_ones n m (by omega) (by omega)]; exact hm
  have hres := morphic_christoffel_commutator_dvd_ab (by decide) (by decide) (by decide) (by decide)
    hm hmn hcop_nm hq hcyc hrV
  dsimp only at hres
  have hgamma : (commutatorGammaAb 2 7 [true] [false]).natAbs = 1 := by decide
  rw [hgamma, Nat.gcd_one_right, Nat.div_one, hm_eq, dStar_length, dStar_ones n m (by omega) (by omega)] at hres
  have hD_le1 : 2 ^ n - 7 ^ m ≤ 1 := Nat.le_of_dvd (by decide) hres.2.2.2.2.2.2.1
  have hD_eq1 : 2 ^ n - 7 ^ m = 1 := by omega
  exact (pow2_sub_pow7_eq_one_iff (by omega) hm).mp ⟨hres.2.1, hD_eq1⟩

/-- **Pillar 1D — `5x+1` Primitive-Sum-of-Squares Morphic-Christoffel Exclusion Master**:
    For ANY morphism `(u, v)` with `|Γ_{2,5}(u, v)| = 2^i * 5^j * (a² + c²)` (`gcd(a, c) = 1`),
    NO positive `5x+1` cycle (not even `x0 = 1`) has parity word `rotL s (repeatWord q (applyMorph u v (dStar n m)))`. -/
theorem morphic_5x1_no_cycle_of_sq_add_sq {N n m q s i j a c : Nat} {u v : List Bool} {x : Nat → Nat}
    (hm : 1 ≤ m) (hmn : m < n) (hcop_nm : Nat.gcd n m = 1) (hq : 1 ≤ q)
    (hcop_ac : Nat.gcd a c = 1)
    (hgamma : (commutatorGammaAb 2 5 u v).natAbs = 2 ^ i * 5 ^ j * (a ^ 2 + c ^ 2))
    (hrV : 1 ≤ ones (applyMorph u v (dStar n m)))
    (hV2 : 2 ≤ (applyMorph u v (dStar n m)).length)
    (hcyc : IsAbCycle 2 5 1 N (rotL s (repeatWord q (applyMorph u v (dStar n m)))) x) : False := by
  have hres := morphic_christoffel_commutator_dvd_ab (by decide) (by decide) (by decide) (by decide)
    hm hmn hcop_nm hq hcyc hrV
  dsimp only at hres
  rw [Nat.gcd_one_right, Nat.div_one] at hres
  have hmod3 := pow2_sub_pow_b_mod4_of_b_mod4_eq1 (by decide : 5 % 4 = 1) hV2 hres.2.1
  obtain ⟨p, hp, hpdvd, hp3⟩ := exists_prime_3_mod4 hmod3
  have hp_gam : p ∣ 2 ^ i * 5 ^ j * (a ^ 2 + c ^ 2) := by
    rw [← hgamma]; exact Nat.dvd_trans hpdvd hres.2.2.2.2.2.2.1
  have hp_odd : p % 2 = 1 := by omega
  have hp_ne2 : ¬ (p ∣ 2) := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hp_ne5 : ¬ (p ∣ 5) := fun h => by
    have hle := Nat.le_of_dvd (by decide) h
    have hp3_eq : p = 3 := by omega
    subst hp3_eq; rcases h with ⟨t, ht⟩; omega
  have hp_cop25 : Nat.gcd p (2 ^ i * 5 ^ j) = 1 :=
    gcd_mul_right_eq_one (gcd_pow_right_eq_one (prime_coprime_of_not_dvd hp hp_ne2) i)
      (gcd_pow_right_eq_one (prime_coprime_of_not_dvd hp hp_ne5) j)
  have hp_sq : p ∣ a ^ 2 + c ^ 2 := dvd_of_gcd_one_mul_left hp_cop25 hp_gam
  have hp1 := prime_dvd_prim_sq_add_sq_mod4 hp hp_odd hcop_ac hp_sq
  omega

/-- **`5x+1` Spanning Infinite Non-Sturmian Family `α_k`**:
    `u = [1]`, `v_k = [0, 1] ++ 0^{2k}` (spans `log_5 2 ≈ 0.4307` for all `k ≥ 1`),
    with exact commutator `Γ_{2,5}(u, v_k) = -((2^{k+1})² + 1²)`. -/
def fam5AlphaU : List Bool := [true]
def fam5AlphaV (k : Nat) : List Bool := [false, true] ++ List.replicate (2 * k) false

theorem commutatorGamma_5x1_alpha (k : Nat) :
    (commutatorGammaAb 2 5 fam5AlphaU (fam5AlphaV k)).natAbs = (2 ^ (k + 1)) ^ 2 + 1 ^ 2 := by
  rw [commutatorGammaAb_eq]
  have hlu : fam5AlphaU.length = 1 := rfl
  have hou : ones fam5AlphaU = 1 := rfl
  have hcu : wordCAb 2 5 fam5AlphaU = 1 := rfl
  have hlv : (fam5AlphaV k).length = 2 * k + 2 := by simp [fam5AlphaV]
  have hov : ones (fam5AlphaV k) = 1 := by simp [fam5AlphaV, ones_append, ones_replicate_false, ones]
  have hcv : wordCAb 2 5 (fam5AlphaV k) = 2 := by
    unfold fam5AlphaV; rw [wordCAb_append, ones_replicate_false, wordCAb_replicate_false]; decide
  rw [hlu, hou, hcu, hlv, hov, hcv]
  have hpow : 2 ^ (2 * k + 2) = (2 ^ (k + 1)) ^ 2 := by
    rw [show 2 * k + 2 = (k + 1) * 2 by omega, Nat.pow_mul]
  rw [hpow]
  have heq : (((5 ^ 1 : Nat) : Int) - (((2 ^ (k + 1)) ^ 2 : Nat) : Int)) * ((1 : Nat) : Int) -
      (((5 ^ 1 : Nat) : Int) - ((2 ^ 1 : Nat) : Int)) * ((2 : Nat) : Int) =
      -((((2 ^ (k + 1)) ^ 2 + 1 ^ 2 : Nat) : Int)) := by
    simp only [Nat.pow_one, Int.ofNat_add]; omega
  rw [heq, Int.natAbs_neg, Int.natAbs_ofNat]

theorem exclusion_5x1_family_alpha {N n m q s k : Nat} {x : Nat → Nat}
    (hm : 1 ≤ m) (hmn : m < n) (hcop_nm : Nat.gcd n m = 1) (hq : 1 ≤ q)
    (hcyc : IsAbCycle 2 5 1 N (rotL s (repeatWord q (applyMorph fam5AlphaU (fam5AlphaV k) (dStar n m)))) x) :
    False := by
  have hrV : 1 ≤ ones (applyMorph fam5AlphaU (fam5AlphaV k) (dStar n m)) := by
    rw [ones_applyMorph, dStar_ones n m (by omega) (by omega), dStar_length]
    simp [fam5AlphaU, ones]; omega
  have hV2 : 2 ≤ (applyMorph fam5AlphaU (fam5AlphaV k) (dStar n m)).length := by
    rw [applyMorph_length, dStar_ones n m (by omega) (by omega), dStar_length]
    have hlv : (fam5AlphaV k).length = 2 * k + 2 := by simp [fam5AlphaV]
    have hlu : fam5AlphaU.length = 1 := rfl
    rw [hlu, hlv]
    have h1 : 1 ≤ (n - m) * (2 * k + 2) := Nat.mul_pos (by omega) (by omega)
    omega
  exact morphic_5x1_no_cycle_of_sq_add_sq (i := 0) (j := 0) (a := 2 ^ (k + 1)) (c := 1)
    hm hmn hcop_nm hq (Nat.gcd_one_right _)
    (by rw [commutatorGamma_5x1_alpha k]; simp) hrV hV2 hcyc

/-- **`5x+1` Spanning Infinite Non-Sturmian Family `β_k`**:
    `u = [1, 0]`, `v_k = [0, 1, 0, 0, 1] ++ 0^{2k+1}` (spans `log_5 2` for ALL `k ≥ 0`),
    with exact commutator `|Γ_{2,5}(u, v_k)| = (2^{k+3})² + 1²`. -/
def fam5BetaU : List Bool := [true, false]
def fam5BetaV (k : Nat) : List Bool := [false, true, false, false, true] ++ List.replicate (2 * k + 1) false

theorem commutatorGamma_5x1_beta (k : Nat) :
    (commutatorGammaAb 2 5 fam5BetaU (fam5BetaV k)).natAbs = (2 ^ (k + 3)) ^ 2 + 1 ^ 2 := by
  rw [commutatorGammaAb_eq]
  have hlu : fam5BetaU.length = 2 := rfl
  have hou : ones fam5BetaU = 1 := rfl
  have hcu : wordCAb 2 5 fam5BetaU = 1 := rfl
  have hlv : (fam5BetaV k).length = 2 * k + 6 := by simp [fam5BetaV]
  have hov : ones (fam5BetaV k) = 2 := by simp [fam5BetaV, ones_append, ones_replicate_false, ones]
  have hcv : wordCAb 2 5 (fam5BetaV k) = 26 := by
    unfold fam5BetaV; rw [wordCAb_append, ones_replicate_false, wordCAb_replicate_false]; decide
  rw [hlu, hou, hcu, hlv, hov, hcv]
  have hpow : 2 ^ (2 * k + 6) = (2 ^ (k + 3)) ^ 2 := by
    rw [show 2 * k + 6 = (k + 3) * 2 by omega, Nat.pow_mul]
  rw [hpow]
  have heq : (((5 ^ 2 : Nat) : Int) - (((2 ^ (k + 3)) ^ 2 : Nat) : Int)) * ((1 : Nat) : Int) -
      (((5 ^ 1 : Nat) : Int) - ((2 ^ 2 : Nat) : Int)) * ((26 : Nat) : Int) =
      -((((2 ^ (k + 3)) ^ 2 + 1 ^ 2 : Nat) : Int)) := by
    simp only [Int.ofNat_add]; omega
  rw [heq, Int.natAbs_neg, Int.natAbs_ofNat]

theorem exclusion_5x1_family_beta {N n m q s k : Nat} {x : Nat → Nat}
    (hm : 1 ≤ m) (hmn : m < n) (hcop_nm : Nat.gcd n m = 1) (hq : 1 ≤ q)
    (hcyc : IsAbCycle 2 5 1 N (rotL s (repeatWord q (applyMorph fam5BetaU (fam5BetaV k) (dStar n m)))) x) :
    False := by
  have hrV : 1 ≤ ones (applyMorph fam5BetaU (fam5BetaV k) (dStar n m)) := by
    rw [ones_applyMorph, dStar_ones n m (by omega) (by omega), dStar_length]
    simp [fam5BetaU, ones]; omega
  have hV2 : 2 ≤ (applyMorph fam5BetaU (fam5BetaV k) (dStar n m)).length := by
    rw [applyMorph_length, dStar_ones n m (by omega) (by omega), dStar_length]
    have hlu : fam5BetaU.length = 2 := rfl
    rw [hlu]; omega
  exact morphic_5x1_no_cycle_of_sq_add_sq (i := 0) (j := 0) (a := 2 ^ (k + 3)) (c := 1)
    hm hmn hcop_nm hq (Nat.gcd_one_right _)
    (by rw [commutatorGamma_5x1_beta k]; simp) hrV hV2 hcyc

/-- **Pillar 1E — `7x+1` Unconditional Infinite Mersenne-Smooth Family (`t = 3`)**:
    For ALL `k ≥ 0`, `u_k = 1^{k+1} 0^3`, `v_k = 1^k 0^3` satisfies `|Γ_{2,7}(u_k, v_k)| = 2^k * 7^{k+1}`,
    excluding ALL positive `7x+1` cycles (spans `log_7 2 ≈ 0.3562` at `k = 1` with `2/5 > log_7 2 > 1/4`). -/
def fam7MersU (k : Nat) : List Bool := List.replicate (k + 1) true ++ List.replicate 3 false
def fam7MersV (k : Nat) : List Bool := List.replicate k true ++ List.replicate 3 false

theorem exclusion_7x1_mersenne_smooth {N n m q s k : Nat} {x : Nat → Nat}
    (hm : 1 ≤ m) (hmn : m < n) (hcop_nm : Nat.gcd n m = 1) (hq : 1 ≤ q)
    (hcyc : IsAbCycle 2 7 1 N (rotL s (repeatWord q (applyMorph (fam7MersU k) (fam7MersV k) (dStar n m)))) x) :
    False := by
  have hou : ones (fam7MersU k) = k + 1 := by
    unfold fam7MersU; rw [ones_append, ones_replicate_true, ones_replicate_false]
  have hrV : 1 ≤ ones (applyMorph (fam7MersU k) (fam7MersV k) (dStar n m)) := by
    rw [ones_applyMorph, dStar_ones n m (by omega) (by omega), hou]
    have h1 : 1 ≤ m * (k + 1) := Nat.mul_pos hm (by omega)
    omega
  have hres := morphic_christoffel_commutator_dvd_ab (by decide) (by decide) (by decide) (by decide)
    hm hmn hcop_nm hq hcyc hrV
  dsimp only at hres
  rw [Nat.gcd_one_right, Nat.div_one] at hres
  have hgam := commutatorGammaAb_universal_smooth 2 7 k 3 (by decide) (by decide)
  have hdvd_gam := hres.2.2.2.2.2.2.1
  have hgam_abs : (commutatorGammaAb 2 7 (fam7MersU k) (fam7MersV k)).natAbs = 2 ^ k * 7 ^ (k + 1) := by
    unfold fam7MersU fam7MersV
    rw [hgam, Int.natAbs_neg, Int.natAbs_ofNat, show 2 ^ 3 - 1 = 7 by decide, Nat.pow_succ]
    ac_rfl
  rw [hgam_abs] at hdvd_gam
  let V := applyMorph (fam7MersU k) (fam7MersV k) (dStar n m)
  let D := 2 ^ V.length - 7 ^ ones V
  have hD_cop : Nat.gcd D (2 ^ k * 7 ^ (k + 1)) = 1 :=
    gcd_mul_right_eq_one (gcd_pow_right_eq_one hres.2.2.1 k) (gcd_pow_right_eq_one hres.2.2.2.1 (k + 1))
  have hD1 : D ∣ 1 := dvd_of_gcd_one_mul_left hD_cop (by rw [Nat.mul_one]; exact hdvd_gam)
  have hD_le1 : D ≤ 1 := Nat.le_of_dvd (by decide) hD1
  have hD_eq1 : D = 1 := by have hlt : 7 ^ ones V < 2 ^ V.length := hres.2.1; dsimp [D] at hD_le1 ⊢; omega
  have hV3 := (pow2_sub_pow7_eq_one_iff hres.1 hrV).mp ⟨hres.2.1, hD_eq1⟩
  have hVlen : 7 ≤ V.length := by
    dsimp [V]; rw [applyMorph_length, dStar_ones n m (by omega) (by omega), dStar_length]
    have hlu : (fam7MersU k).length = k + 4 := by simp [fam7MersU]
    have hlv : (fam7MersV k).length = k + 3 := by simp [fam7MersV]
    rw [hlu, hlv]
    have h1 : 4 ≤ m * (k + 4) := Nat.le_trans (by omega) (Nat.mul_le_mul hm (by omega : 4 ≤ k + 4))
    have h2 : 3 ≤ (n - m) * (k + 3) := Nat.le_trans (by omega) (Nat.mul_le_mul (by omega : 1 ≤ n - m) (by omega : 3 ≤ k + 3))
    omega
  have hV3' : V.length = 3 := hV3.1
  omega

/-- **Pillar 1F — `7x+1` Even-Weight Quadratic-Reciprocity Family (`(110^k, 0)` and `(1010^k, 0)`)**:
    For even weights `ones u % 2 = 0, ones v % 2 = 0`, `ones V` is even so `D = 2^|V| - 7^{ones V} ≡ 7 (mod 8)`,
    forcing a prime `p ≡ 5, 7 (mod 8)`. Since `|Γ_{2,7}(110^k, 0)| = 9 = 3²` and `|Γ_{2,7}(1010^k, 0)| = 11`
    have NO prime `≡ 5, 7 (mod 8)`, both infinite families are unconditionally excluded! -/
theorem exclusion_7x1_even_weight_qr {N n m q s : Nat} {u v : List Bool} {x : Nat → Nat}
    (hm : 1 ≤ m) (hmn : m < n) (hcop_nm : Nat.gcd n m = 1) (hq : 1 ≤ q)
    (hu_ev : ones u % 2 = 0) (hv_ev : ones v % 2 = 0)
    (hrV : 1 ≤ ones (applyMorph u v (dStar n m)))
    (hV3 : 3 ≤ (applyMorph u v (dStar n m)).length)
    (hno57 : ∀ p, IsPrime p → p ∣ (commutatorGammaAb 2 7 u v).natAbs → ¬ (p % 8 = 5 ∨ p % 8 = 7))
    (hcyc : IsAbCycle 2 7 1 N (rotL s (repeatWord q (applyMorph u v (dStar n m)))) x) : False := by
  have hres := morphic_christoffel_commutator_dvd_ab (by decide) (by decide) (by decide) (by decide)
    hm hmn hcop_nm hq hcyc hrV
  dsimp only at hres
  rw [Nat.gcd_one_right, Nat.div_one] at hres
  have hr_ev : ones (applyMorph u v (dStar n m)) % 2 = 0 := by
    rw [ones_applyMorph, Nat.add_mod]
    have h1 : (ones (dStar n m) * ones u) % 2 = 0 := by rw [Nat.mul_mod, hu_ev]; simp
    have h2 : (((dStar n m).length - ones (dStar n m)) * ones v) % 2 = 0 := by rw [Nat.mul_mod, hv_ev]; simp
    rw [h1, h2]
  have hmod7 := pow2_sub_pow7_mod8_even_r hV3 hr_ev hres.2.1
  obtain ⟨p, hp, hpd, hp57⟩ := exists_prime_5_or_7_mod8 (Or.inr hmod7)
  exact hno57 p hp (Nat.dvd_trans hpd hres.2.2.2.2.2.2.1) hp57

theorem exclusion_7x1_family_110k {N n m q s k : Nat} {x : Nat → Nat}
    (hm : 1 ≤ m) (hmn : m < n) (hcop_nm : Nat.gcd n m = 1) (hq : 1 ≤ q)
    (hcyc : IsAbCycle 2 7 1 N (rotL s (repeatWord q (applyMorph ([true, true] ++ List.replicate k false) [false] (dStar n m)))) x) :
    False := by
  let u := [true, true] ++ List.replicate k false
  let v := [false]
  have hu_ones : ones u = 2 := by
    change ones ([true, true] ++ List.replicate k false) = 2
    rw [ones_append, ones_replicate_false]; decide
  have hgam : (commutatorGammaAb 2 7 u v).natAbs = 9 := by
    rw [commutatorGammaAb_eq]
    have hcu : wordCAb 2 7 u = 9 := by
      have happ := wordCAb_append 2 7 [true, true] (List.replicate k false)
      rw [ones_replicate_false, wordCAb_replicate_false] at happ
      change wordCAb 2 7 ([true, true] ++ List.replicate k false) = 9
      rw [happ]; decide
    have hcv : wordCAb 2 7 v = 0 := rfl
    rw [hcu, hcv]; simp [v, ones]
  have hrV : 1 ≤ ones (applyMorph u v (dStar n m)) := by
    rw [ones_applyMorph, dStar_ones n m (by omega) (by omega), hu_ones]; omega
  have hV3 : 3 ≤ (applyMorph u v (dStar n m)).length := by
    rw [applyMorph_length, dStar_ones n m (by omega) (by omega), dStar_length]
    have hlu : u.length = k + 2 := by simp [u]
    have hlv : v.length = 1 := rfl
    rw [hlu, hlv]
    have h1 : 2 ≤ m * (k + 2) := Nat.le_trans (by omega) (Nat.mul_le_mul hm (by omega : 2 ≤ k + 2))
    omega
  refine exclusion_7x1_even_weight_qr hm hmn hcop_nm hq (by rw [hu_ones]) (by decide) hrV hV3 ?_ hcyc
  intro p hp hpd hp57
  rw [hgam] at hpd
  have hle := Nat.le_of_dvd (by decide) hpd
  have := hp.1
  have : p = 5 ∨ p = 7 := by omega
  rcases this with rfl | rfl <;> (rcases hpd with ⟨t, ht⟩; omega)

/-- **Pillar 1G — `3x+d` Unconditional Morphic Exclusion (`d` free of primes `≡ 5, 7 mod 8`)**:
    Covers `d = 1, 11, 17, 19, 41, 43, ...` with the smooth family `u_k = 1^{k+1} 00, v_k = 1^k 00`
    (`|Γ_{2,3}| = 2^k 3^{k+1}`), and explicitly requires the prime-free hypothesis on `d`
    (which fails for `d = 5, 7`, consistent with the known `3x+5` and `3x+7` cycles!). -/
theorem exclusion_3xd_smooth_family {d N n m q s k : Nat} {x : Nat → Nat}
    (hd : 1 ≤ d) (hd_odd : d % 2 = 1)
    (hd_no57 : ∀ p, IsPrime p → p ∣ d → ¬ (p % 8 = 5 ∨ p % 8 = 7))
    (hm : 1 ≤ m) (hmn : m < n) (hcop_nm : Nat.gcd n m = 1) (hq : 1 ≤ q)
    (hcyc : IsAbCycle 2 3 d N (rotL s (repeatWord q (applyMorph (List.replicate (k + 1) true ++ List.replicate 2 false)
      (List.replicate k true ++ List.replicate 2 false) (dStar n m)))) x) : False := by
  let u := List.replicate (k + 1) true ++ List.replicate 2 false
  let v := List.replicate k true ++ List.replicate 2 false
  have hou : ones u = k + 1 := by
    change ones (List.replicate (k + 1) true ++ List.replicate 2 false) = k + 1
    rw [ones_append, ones_replicate_true, ones_replicate_false]
  have hrV : 1 ≤ ones (applyMorph u v (dStar n m)) := by
    rw [ones_applyMorph, dStar_ones n m (by omega) (by omega), hou]
    have h1 : 1 ≤ m * (k + 1) := Nat.mul_pos hm (by omega)
    omega
  have hV3 : 3 ≤ (applyMorph u v (dStar n m)).length := by
    rw [applyMorph_length, dStar_ones n m (by omega) (by omega), dStar_length]
    have hlu : u.length = k + 3 := by simp [u]
    have hlv : v.length = k + 2 := by simp [v]
    rw [hlu, hlv]
    have h1 : 3 ≤ m * (k + 3) := Nat.le_trans (by omega) (Nat.mul_le_mul hm (by omega : 3 ≤ k + 3))
    omega
  have hres := morphic_christoffel_commutator_dvd_ab (by decide) (by decide) hd (by decide)
    hm hmn hcop_nm hq hcyc hrV
  dsimp only at hres
  let V := applyMorph u v (dStar n m)
  let D := 2 ^ V.length - 3 ^ ones V
  let g := Nat.gcd D d
  let D' := D / g
  have hD_mod : D % 8 = 5 ∨ D % 8 = 7 := pow2_sub_pow_b_mod8_of_b_mod8_eq3 (by decide) hV3 hres.2.1
  have hg_odd : g % 2 = 1 := odd_of_dvd_odd hd_odd (Nat.gcd_dvd_right D d)
  have hg_13 : g % 8 = 1 ∨ g % 8 = 3 := by
    by_cases h57 : g % 8 = 5 ∨ g % 8 = 7
    · exfalso; obtain ⟨p, hp, hpg, hp57⟩ := exists_prime_5_or_7_mod8 h57
      exact hd_no57 p hp (Nat.dvd_trans hpg (Nat.gcd_dvd_right D d)) hp57
    · omega
  have hD_eq : g * D' = D := Nat.mul_div_cancel' (Nat.gcd_dvd_left D d)
  have hD'_mod : D' % 8 = 5 ∨ D' % 8 = 7 := by
    have hm' := Nat.mul_mod g D' 8; rw [hD_eq] at hm'
    rcases hg_13 with h1 | h3 <;> rcases hD_mod with h5 | h7
    · rw [h1, h5] at hm'; left; omega
    · rw [h1, h7] at hm'; right; omega
    · rw [h3, h5] at hm'; right; omega
    · rw [h3, h7] at hm'; left; omega
  have hgam := commutatorGammaAb_universal_smooth 2 3 k 2 (by decide) (by decide)
  have hgam_abs : (commutatorGammaAb 2 3 u v).natAbs = 2 ^ k * 3 ^ (k + 1) := by
    change (commutatorGammaAb 2 3 (List.replicate (k + 1) true ++ List.replicate 2 false)
      (List.replicate k true ++ List.replicate 2 false)).natAbs = 2 ^ k * 3 ^ (k + 1)
    rw [hgam, Int.natAbs_neg, Int.natAbs_ofNat, show 2 ^ 2 - 1 = 3 by decide, Nat.pow_succ]; ac_rfl
  have hdvd_gam : D' ∣ 2 ^ k * 3 ^ (k + 1) := by rw [← hgam_abs]; exact hres.2.2.2.2.2.2.1
  have hD'_cop : Nat.gcd D' (2 ^ k * 3 ^ (k + 1)) = 1 :=
    gcd_mul_right_eq_one (gcd_pow_right_eq_one hres.2.2.2.2.1 k) (gcd_pow_right_eq_one hres.2.2.2.2.2.1 (k + 1))
  have hD'1 : D' ∣ 1 := dvd_of_gcd_one_mul_left hD'_cop (by rw [Nat.mul_one]; exact hdvd_gam)
  have hD'_le1 : D' ≤ 1 := Nat.le_of_dvd (by decide) hD'1
  generalize D' = d' at hD'_mod hD'_le1
  rcases hD'_mod with h5 | h7 <;> omega

/-! ## Section 8: Activating All Remaining QR Laws (Laws 2, 3, 4, 5) — Zero `Classical.choice` -/

private theorem int_dvd_of_nat_dvd_natAbs {p : Nat} {z : Int} (h : p ∣ z.natAbs) :
    (p : Int) ∣ z := by
  have hI : (p : Int) ∣ (z.natAbs : Int) := Int.ofNat_dvd.mpr h
  cases z with
  | ofNat n => exact hI
  | negSucc n =>
    have hneg : -((Int.negSucc n).natAbs : Int) = Int.negSucc n := rfl
    rw [← hneg]
    exact Int.dvd_neg.mpr hI

private theorem wordCAb_replicate_false_append (a b m : Nat) (w : List Bool) :
    wordCAb a b (List.replicate m false ++ w) = a ^ m * wordCAb a b w := by
  rw [wordCAb_append, wordCAb_replicate_false, Nat.mul_zero, Nat.zero_add, List.length_replicate]

private theorem pow2_sub_pow3_mod8_odd_r {N r : Nat} (hN : 3 ≤ N) (hr : r % 2 = 1) (hlt : 3 ^ r < 2 ^ N) :
    (2 ^ N - 3 ^ r) % 8 = 5 := by
  have h2N : 2 ^ N % 8 = 0 := by
    have heq : N = (N - 3) + 3 := by omega
    rw [heq, Nat.pow_add, show 2 ^ 3 = 8 by decide, Nat.mul_mod_left]
  have h3r : 3 ^ r % 8 = 3 := by
    have heq : r = 2 * (r / 2) + 1 := by omega
    rw [heq, Nat.pow_succ, Nat.pow_mul, Nat.mul_mod]
    have hgen : ∀ m : Nat, (3 ^ 2) ^ m % 8 = 1 := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
    rw [hgen (r / 2)]
  omega

/-! ### Law 2 (`prime_dvd_prim_a2_sub_2b2_mod8`, `x² - 2y² → p ≡ 1, 7 mod 8`) -/

/-- Morphism pair for QR Law 2 (`+2 mod 8`): `u = 1`, `v_k = 0^{2k+1}` (`k ≥ 1`).
    Its slope interval `[0, 1]` straddles `log_b 2` for every odd `b ≥ 3` and every `k ≥ 1`. -/
def famLaw2U : List Bool := [true]
def famLaw2V (k : Nat) : List Bool := List.replicate (2 * k + 1) false

/-- Exact commutator identity for QR Law 2 (universal in `b`):
    `Γ_{2,b}(1, 0^{2k+1}) = 1² - 2 * (2^k)²`. -/
theorem commutatorGamma_law2 (b k : Nat) :
    commutatorGammaAb 2 b famLaw2U (famLaw2V k) = (1 : Int) ^ 2 - 2 * ((2 ^ k : Nat) : Int) ^ 2 := by
  rw [commutatorGammaAb_eq]
  have hlu : famLaw2U.length = 1 := rfl
  have hou : ones famLaw2U = 1 := rfl
  have hcu : wordCAb 2 b famLaw2U = 1 := rfl
  have hlv : (famLaw2V k).length = 2 * k + 1 := by simp [famLaw2V]
  have hov : ones (famLaw2V k) = 0 := by simp [famLaw2V, ones_replicate_false]
  have hcv : wordCAb 2 b (famLaw2V k) = 0 := by simp [famLaw2V, wordCAb_replicate_false]
  rw [hlu, hou, hcu, hlv, hov, hcv]
  have hpow : 2 ^ (2 * k + 1) = 2 * (2 ^ k) ^ 2 := by
    rw [Nat.pow_succ, Nat.mul_comm 2 k, Nat.pow_mul, Nat.mul_comm]
  rw [hpow, int_pow_two, int_pow_two]
  simp only [Nat.pow_zero, Nat.pow_one, Int.ofNat_mul, Int.mul_zero, Int.sub_zero, Int.mul_one]
  rw [Nat.pow_two, Int.ofNat_mul]
  omega

/-- **QR Law 2 Exclusion for `5x + 1` (`exclusion_5x1_law2_sub2sq`)**:
    For all coprime `1 ≤ m < n` with `m` odd, all `k ≥ 1`, and all repetitions `q ≥ 1`,
    NO positive `5x + 1` cycle has parity word `rotL s (repeatWord q (applyMorph [1] 0^{2k+1} (dStar n m)))`.
    Invokes `prime_dvd_prim_a2_sub_2b2_mod8` strictly constructively (zero `Classical.choice`). -/
theorem exclusion_5x1_law2_sub2sq {N n m q s k : Nat} {x : Nat → Nat}
    (hm : 1 ≤ m) (hmn : m < n) (hcop_nm : Nat.gcd n m = 1) (hm_odd : m % 2 = 1)
    (hq : 1 ≤ q) (hk : 1 ≤ k)
    (hcyc : IsAbCycle 2 5 1 N (rotL s (repeatWord q (applyMorph famLaw2U (famLaw2V k) (dStar n m)))) x) :
    False := by
  let V := applyMorph famLaw2U (famLaw2V k) (dStar n m)
  have hrV_eq : ones V = m := by
    dsimp [V]
    rw [ones_applyMorph, dStar_ones n m (by omega) (by omega)]
    have hou : ones famLaw2U = 1 := rfl
    have hov : ones (famLaw2V k) = 0 := by simp [famLaw2V, ones_replicate_false]
    rw [hou, hov]; simp
  have hV3 : 3 ≤ V.length := by
    dsimp [V]
    rw [applyMorph_length, dStar_ones n m (by omega) (by omega), dStar_length]
    have hlu : famLaw2U.length = 1 := rfl
    have hlv : (famLaw2V k).length = 2 * k + 1 := by simp [famLaw2V]
    rw [hlu, hlv]
    have h1 : 3 ≤ (n - m) * (2 * k + 1) :=
      Nat.le_trans (by omega) (Nat.mul_le_mul (by omega : 1 ≤ n - m) (by omega : 3 ≤ 2 * k + 1))
    omega
  have hres := morphic_christoffel_commutator_dvd_ab (by decide) (by decide) (by decide) (by decide)
    hm hmn hcop_nm hq hcyc (by rw [hrV_eq]; omega)
  dsimp only at hres
  rw [Nat.gcd_one_right, Nat.div_one] at hres
  have hD3 : (2 ^ V.length - 5 ^ ones V) % 8 = 3 :=
    (pow2_sub_pow5_mod8 hV3 hres.2.1).2 (by rw [hrV_eq]; exact hm_odd)
  obtain ⟨p, hp, hpdvd, hp35⟩ := exists_prime_3_or_5_mod8 (Or.inl hD3)
  have hp_gam : p ∣ (commutatorGammaAb 2 5 famLaw2U (famLaw2V k)).natAbs :=
    Nat.dvd_trans hpdvd hres.2.2.2.2.2.2.1
  have hp_int : (p : Int) ∣ (1 : Int) ^ 2 - 2 * ((2 ^ k : Nat) : Int) ^ 2 := by
    rw [← commutatorGamma_law2 5 k]
    exact int_dvd_of_nat_dvd_natAbs hp_gam
  have hp17 := prime_dvd_prim_a2_sub_2b2_mod8 hp (by omega) (Nat.gcd_one_left _) hp_int
  omega

/-- **QR Law 2 Exclusion for `3x + d` (`exclusion_3xd_law2_sub2sq`)**:
    For every odd `d ≥ 1` free of primes `p ≡ 3, 5 (mod 8)` (including classic `3x + 1` and `3x + 7`:
    `d ∈ {1, 7, 17, 23, 31, 41, 47, ...}`), all coprime `1 ≤ m < n` with `m` odd, all `k ≥ 1`, and
    all `q ≥ 1`, NO positive `3x + d` cycle has parity word `rotL s (repeatWord q (applyMorph [1] 0^{2k+1} (dStar n m)))`.
    Invokes `prime_dvd_prim_a2_sub_2b2_mod8` strictly constructively (zero `Classical.choice`). -/
theorem exclusion_3xd_law2_sub2sq {d N n m q s k : Nat} {x : Nat → Nat}
    (hd : 1 ≤ d) (hd_odd : d % 2 = 1)
    (hd_no35 : ∀ p, IsPrime p → p ∣ d → ¬ (p % 8 = 3 ∨ p % 8 = 5))
    (hm : 1 ≤ m) (hmn : m < n) (hcop_nm : Nat.gcd n m = 1) (hm_odd : m % 2 = 1)
    (hq : 1 ≤ q) (hk : 1 ≤ k)
    (hcyc : IsAbCycle 2 3 d N (rotL s (repeatWord q (applyMorph famLaw2U (famLaw2V k) (dStar n m)))) x) :
    False := by
  let V := applyMorph famLaw2U (famLaw2V k) (dStar n m)
  have hrV_eq : ones V = m := by
    dsimp [V]
    rw [ones_applyMorph, dStar_ones n m (by omega) (by omega)]
    have hou : ones famLaw2U = 1 := rfl
    have hov : ones (famLaw2V k) = 0 := by simp [famLaw2V, ones_replicate_false]
    rw [hou, hov]; simp
  have hV3 : 3 ≤ V.length := by
    dsimp [V]
    rw [applyMorph_length, dStar_ones n m (by omega) (by omega), dStar_length]
    have hlu : famLaw2U.length = 1 := rfl
    have hlv : (famLaw2V k).length = 2 * k + 1 := by simp [famLaw2V]
    rw [hlu, hlv]
    have h1 : 3 ≤ (n - m) * (2 * k + 1) :=
      Nat.le_trans (by omega) (Nat.mul_le_mul (by omega : 1 ≤ n - m) (by omega : 3 ≤ 2 * k + 1))
    omega
  have hres := morphic_christoffel_commutator_dvd_ab (by decide) (by decide) hd (by decide)
    hm hmn hcop_nm hq hcyc (by rw [hrV_eq]; omega)
  dsimp only at hres
  let D := 2 ^ V.length - 3 ^ ones V
  let g := Nat.gcd D d
  let D' := D / g
  have hD5 : D % 8 = 5 := pow2_sub_pow3_mod8_odd_r hV3 (by rw [hrV_eq]; exact hm_odd) hres.2.1
  have hg_odd : g % 2 = 1 := odd_of_dvd_odd hd_odd (Nat.gcd_dvd_right D d)
  have hg_17 : g % 8 = 1 ∨ g % 8 = 7 := by
    by_cases h35 : g % 8 = 3 ∨ g % 8 = 5
    · exfalso; obtain ⟨p, hp, hpg, hp35⟩ := exists_prime_3_or_5_mod8 h35
      exact hd_no35 p hp (Nat.dvd_trans hpg (Nat.gcd_dvd_right D d)) hp35
    · omega
  have hD_eq : g * D' = D := Nat.mul_div_cancel' (Nat.gcd_dvd_left D d)
  have hD'_mod : D' % 8 = 3 ∨ D' % 8 = 5 := by
    have hm' := Nat.mul_mod g D' 8; rw [hD_eq, hD5] at hm'
    rcases hg_17 with h1 | h7
    · rw [h1] at hm'; right; omega
    · rw [h7] at hm'; left; omega
  obtain ⟨p, hp, hpD', hp35⟩ := exists_prime_3_or_5_mod8 hD'_mod
  have hp_gam : p ∣ (commutatorGammaAb 2 3 famLaw2U (famLaw2V k)).natAbs :=
    Nat.dvd_trans hpD' hres.2.2.2.2.2.2.1
  have hp_int : (p : Int) ∣ (1 : Int) ^ 2 - 2 * ((2 ^ k : Nat) : Int) ^ 2 := by
    rw [← commutatorGamma_law2 3 k]
    exact int_dvd_of_nat_dvd_natAbs hp_gam
  have hp17 := prime_dvd_prim_a2_sub_2b2_mod8 hp (by omega) (Nat.gcd_one_left _) hp_int
  omega

/-! ### Law 3 (`prime_dvd_prim_a2_plus_2b2_mod8`, `x² + 2y² → p ≡ 1, 3 mod 8`) -/

/-- **QR Law 3 Master Exclusion for `3x + d` (`morphic_3xd_no_cycle_of_a2_plus_2b2`)**:
    For every odd `d ≥ 1` free of primes `p ≡ 5, 7 (mod 8)` (including classic `3x + 1`!),
    and ANY morphism `(u, v)` with `|Γ_{2,3}(u, v)| = 2^i * 3^j * (a² + 2c²)` (`gcd(a, c) = 1`),
    NO positive `3x + d` cycle (any parity of `r`!) has parity word `rotL s (repeatWord q (applyMorph u v (dStar n m)))`.
    Invokes `prime_dvd_prim_a2_plus_2b2_mod8` strictly constructively (zero `Classical.choice`). -/
theorem morphic_3xd_no_cycle_of_a2_plus_2b2 {d N n m q s i j a c : Nat} {u v : List Bool} {x : Nat → Nat}
    (hd : 1 ≤ d) (hd_odd : d % 2 = 1)
    (hd_no57 : ∀ p, IsPrime p → p ∣ d → ¬ (p % 8 = 5 ∨ p % 8 = 7))
    (hm : 1 ≤ m) (hmn : m < n) (hcop_nm : Nat.gcd n m = 1) (hq : 1 ≤ q)
    (hcop_ac : Nat.gcd a c = 1)
    (hgamma : (commutatorGammaAb 2 3 u v).natAbs = 2 ^ i * 3 ^ j * (a ^ 2 + 2 * c ^ 2))
    (hrV : 1 ≤ ones (applyMorph u v (dStar n m)))
    (hV3 : 3 ≤ (applyMorph u v (dStar n m)).length)
    (hcyc : IsAbCycle 2 3 d N (rotL s (repeatWord q (applyMorph u v (dStar n m)))) x) : False := by
  have hres := morphic_christoffel_commutator_dvd_ab (by decide) (by decide) hd (by decide)
    hm hmn hcop_nm hq hcyc hrV
  dsimp only at hres
  let V := applyMorph u v (dStar n m)
  let D := 2 ^ V.length - 3 ^ ones V
  let g := Nat.gcd D d
  let D' := D / g
  have hD_mod : D % 8 = 5 ∨ D % 8 = 7 := pow2_sub_pow_b_mod8_of_b_mod8_eq3 (by decide) hV3 hres.2.1
  have hg_odd : g % 2 = 1 := odd_of_dvd_odd hd_odd (Nat.gcd_dvd_right D d)
  have hg_13 : g % 8 = 1 ∨ g % 8 = 3 := by
    by_cases h57 : g % 8 = 5 ∨ g % 8 = 7
    · exfalso; obtain ⟨p, hp, hpg, hp57⟩ := exists_prime_5_or_7_mod8 h57
      exact hd_no57 p hp (Nat.dvd_trans hpg (Nat.gcd_dvd_right D d)) hp57
    · omega
  have hD_eq : g * D' = D := Nat.mul_div_cancel' (Nat.gcd_dvd_left D d)
  have hD'_mod : D' % 8 = 5 ∨ D' % 8 = 7 := by
    have hm' := Nat.mul_mod g D' 8; rw [hD_eq] at hm'
    rcases hg_13 with h1 | h3 <;> rcases hD_mod with h5 | h7
    · rw [h1, h5] at hm'; left; omega
    · rw [h1, h7] at hm'; right; omega
    · rw [h3, h5] at hm'; right; omega
    · rw [h3, h7] at hm'; left; omega
  obtain ⟨p, hp, hpD', hp57⟩ := exists_prime_5_or_7_mod8 hD'_mod
  have hp_gam : p ∣ 2 ^ i * 3 ^ j * (a ^ 2 + 2 * c ^ 2) := by
    rw [← hgamma]; exact Nat.dvd_trans hpD' hres.2.2.2.2.2.2.1
  have hp_odd : p % 2 = 1 := by omega
  have hp_ne2 : ¬ (p ∣ 2) := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hp_ne3 : ¬ (p ∣ 3) := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hp_cop23 : Nat.gcd p (2 ^ i * 3 ^ j) = 1 :=
    gcd_mul_right_eq_one (gcd_pow_right_eq_one (prime_coprime_of_not_dvd hp hp_ne2) i)
      (gcd_pow_right_eq_one (prime_coprime_of_not_dvd hp hp_ne3) j)
  have hp_form : p ∣ a ^ 2 + 2 * c ^ 2 := dvd_of_gcd_one_mul_left hp_cop23 hp_gam
  have hp13 := prime_dvd_prim_a2_plus_2b2_mod8 hp hp_odd hcop_ac hp_form
  omega

/-- **`3x + d` QR Law 3 Family 3a**: `u = 1`, `v_k = 0010^{2k}` (`k ≥ 0`, slope interval
    `[1/(2k+3), 1]` straddling `log_3 2 ≈ 0.6309` for EVERY `k ≥ 0`). -/
def fam3xdLaw3aU : List Bool := [true]
def fam3xdLaw3aV (k : Nat) : List Bool := [false, false, true] ++ List.replicate (2 * k) false

theorem commutatorGamma_3xd_law3a (k : Nat) :
    (commutatorGammaAb 2 3 fam3xdLaw3aU (fam3xdLaw3aV k)).natAbs = 1 ^ 2 + 2 * (2 ^ (k + 1)) ^ 2 := by
  rw [commutatorGammaAb_eq]
  have hlu : fam3xdLaw3aU.length = 1 := rfl
  have hou : ones fam3xdLaw3aU = 1 := rfl
  have hcu : wordCAb 2 3 fam3xdLaw3aU = 1 := rfl
  have hlv : (fam3xdLaw3aV k).length = 2 * k + 3 := by simp [fam3xdLaw3aV]
  have hov : ones (fam3xdLaw3aV k) = 1 := by simp [fam3xdLaw3aV, ones_append, ones_replicate_false, ones]
  have hcv : wordCAb 2 3 (fam3xdLaw3aV k) = 4 := by
    unfold fam3xdLaw3aV; rw [wordCAb_append, ones_replicate_false, wordCAb_replicate_false]; decide
  rw [hlu, hou, hcu, hlv, hov, hcv]
  have hpow : 2 ^ (2 * k + 3) = 2 * (2 ^ (k + 1)) ^ 2 := by
    rw [show 2 * k + 3 = (k + 1) * 2 + 1 by omega, Nat.pow_succ, Nat.pow_mul, Nat.mul_comm]
  rw [hpow]
  have heq : (((3 ^ 1 : Nat) : Int) - ((2 * (2 ^ (k + 1)) ^ 2 : Nat) : Int)) * ((1 : Nat) : Int) -
      (((3 ^ 1 : Nat) : Int) - ((2 ^ 1 : Nat) : Int)) * ((4 : Nat) : Int) =
      -(((1 ^ 2 + 2 * (2 ^ (k + 1)) ^ 2 : Nat) : Int)) := by
    simp only [Nat.pow_one, Int.ofNat_add]; omega
  rw [heq, Int.natAbs_neg, Int.natAbs_ofNat]

theorem exclusion_3xd_law3a_plus2sq {d N n m q s k : Nat} {x : Nat → Nat}
    (hd : 1 ≤ d) (hd_odd : d % 2 = 1)
    (hd_no57 : ∀ p, IsPrime p → p ∣ d → ¬ (p % 8 = 5 ∨ p % 8 = 7))
    (hm : 1 ≤ m) (hmn : m < n) (hcop_nm : Nat.gcd n m = 1) (hq : 1 ≤ q)
    (hcyc : IsAbCycle 2 3 d N (rotL s (repeatWord q (applyMorph fam3xdLaw3aU (fam3xdLaw3aV k) (dStar n m)))) x) :
    False := by
  have hrV : 1 ≤ ones (applyMorph fam3xdLaw3aU (fam3xdLaw3aV k) (dStar n m)) := by
    rw [ones_applyMorph, dStar_ones n m (by omega) (by omega), dStar_length]
    simp [fam3xdLaw3aU, ones]; omega
  have hV3 : 3 ≤ (applyMorph fam3xdLaw3aU (fam3xdLaw3aV k) (dStar n m)).length := by
    rw [applyMorph_length, dStar_ones n m (by omega) (by omega), dStar_length]
    have hlu : fam3xdLaw3aU.length = 1 := rfl
    have hlv : (fam3xdLaw3aV k).length = 2 * k + 3 := by simp [fam3xdLaw3aV]
    rw [hlu, hlv]
    have h1 : 3 ≤ (n - m) * (2 * k + 3) :=
      Nat.le_trans (by omega) (Nat.mul_le_mul (by omega : 1 ≤ n - m) (by omega : 3 ≤ 2 * k + 3))
    omega
  exact morphic_3xd_no_cycle_of_a2_plus_2b2 (i := 0) (j := 0) (a := 1) (c := 2 ^ (k + 1))
    hd hd_odd hd_no57 hm hmn hcop_nm hq (Nat.gcd_one_left _)
    (by rw [commutatorGamma_3xd_law3a k]; simp) hrV hV3 hcyc

/-- **`3x + d` QR Law 3 Family 3b**: `u = 1`, `v_k = 0110^{2k}` (`k ≥ 0`, slope interval
    `[2/(2k+3), 1]` straddling `log_3 2 ≈ 0.6309` for EVERY `k ≥ 1`). -/
def fam3xdLaw3bU : List Bool := [true]
def fam3xdLaw3bV (k : Nat) : List Bool := [false, true, true] ++ List.replicate (2 * k) false

theorem commutatorGamma_3xd_law3b (k : Nat) :
    (commutatorGammaAb 2 3 fam3xdLaw3bU (fam3xdLaw3bV k)).natAbs = 1 ^ 2 + 2 * (2 ^ (k + 1)) ^ 2 := by
  rw [commutatorGammaAb_eq]
  have hlu : fam3xdLaw3bU.length = 1 := rfl
  have hou : ones fam3xdLaw3bU = 1 := rfl
  have hcu : wordCAb 2 3 fam3xdLaw3bU = 1 := rfl
  have hlv : (fam3xdLaw3bV k).length = 2 * k + 3 := by simp [fam3xdLaw3bV]
  have hov : ones (fam3xdLaw3bV k) = 2 := by simp [fam3xdLaw3bV, ones_append, ones_replicate_false, ones]
  have hcv : wordCAb 2 3 (fam3xdLaw3bV k) = 10 := by
    unfold fam3xdLaw3bV; rw [wordCAb_append, ones_replicate_false, wordCAb_replicate_false]; decide
  rw [hlu, hou, hcu, hlv, hov, hcv]
  have hpow : 2 ^ (2 * k + 3) = 2 * (2 ^ (k + 1)) ^ 2 := by
    rw [show 2 * k + 3 = (k + 1) * 2 + 1 by omega, Nat.pow_succ, Nat.pow_mul, Nat.mul_comm]
  rw [hpow]
  have heq : (((3 ^ 2 : Nat) : Int) - ((2 * (2 ^ (k + 1)) ^ 2 : Nat) : Int)) * ((1 : Nat) : Int) -
      (((3 ^ 1 : Nat) : Int) - ((2 ^ 1 : Nat) : Int)) * ((10 : Nat) : Int) =
      -(((1 ^ 2 + 2 * (2 ^ (k + 1)) ^ 2 : Nat) : Int)) := by
    simp only [Nat.pow_one, Int.ofNat_add]; omega
  rw [heq, Int.natAbs_neg, Int.natAbs_ofNat]

theorem exclusion_3xd_law3b_plus2sq {d N n m q s k : Nat} {x : Nat → Nat}
    (hd : 1 ≤ d) (hd_odd : d % 2 = 1)
    (hd_no57 : ∀ p, IsPrime p → p ∣ d → ¬ (p % 8 = 5 ∨ p % 8 = 7))
    (hm : 1 ≤ m) (hmn : m < n) (hcop_nm : Nat.gcd n m = 1) (hq : 1 ≤ q)
    (hcyc : IsAbCycle 2 3 d N (rotL s (repeatWord q (applyMorph fam3xdLaw3bU (fam3xdLaw3bV k) (dStar n m)))) x) :
    False := by
  have hrV : 1 ≤ ones (applyMorph fam3xdLaw3bU (fam3xdLaw3bV k) (dStar n m)) := by
    rw [ones_applyMorph, dStar_ones n m (by omega) (by omega), dStar_length]
    simp [fam3xdLaw3bU, ones]; omega
  have hV3 : 3 ≤ (applyMorph fam3xdLaw3bU (fam3xdLaw3bV k) (dStar n m)).length := by
    rw [applyMorph_length, dStar_ones n m (by omega) (by omega), dStar_length]
    have hlu : fam3xdLaw3bU.length = 1 := rfl
    have hlv : (fam3xdLaw3bV k).length = 2 * k + 3 := by simp [fam3xdLaw3bV]
    rw [hlu, hlv]
    have h1 : 3 ≤ (n - m) * (2 * k + 3) :=
      Nat.le_trans (by omega) (Nat.mul_le_mul (by omega : 1 ≤ n - m) (by omega : 3 ≤ 2 * k + 3))
    omega
  exact morphic_3xd_no_cycle_of_a2_plus_2b2 (i := 0) (j := 0) (a := 1) (c := 2 ^ (k + 1))
    hd hd_odd hd_no57 hm hmn hcop_nm hq (Nat.gcd_one_left _)
    (by rw [commutatorGamma_3xd_law3b k]; simp) hrV hV3 hcyc

/-! ### Law 4 (`prime_dvd_prim_a2_sub_5b2_mod5`, `x² - 5y² → p ≡ 1, 4 mod 5`) -/

/-- **`5x + 1` QR Law 4 Family**: `u = 01`, `v_k = 0^{2k+1} 10` (`k ≥ 0`, slope interval
    `[1/(2k+3), 1/2]` straddling `log_5 2 ≈ 0.4307` for EVERY `k ≥ 0`). -/
def fam5Law4U : List Bool := [false, true]
def fam5Law4V (k : Nat) : List Bool := List.replicate (2 * k + 1) false ++ [true, false]

theorem commutatorGamma_5x1_law4 (k : Nat) :
    (commutatorGammaAb 2 5 fam5Law4U (fam5Law4V k)).natAbs = 2 * ((3 * 2 ^ k) ^ 2 - 5) := by
  rw [commutatorGammaAb_eq]
  have hlu : fam5Law4U.length = 2 := rfl
  have hou : ones fam5Law4U = 1 := rfl
  have hcu : wordCAb 2 5 fam5Law4U = 2 := rfl
  have hlv : (fam5Law4V k).length = 2 * k + 3 := by simp [fam5Law4V]
  have hov : ones (fam5Law4V k) = 1 := by simp [fam5Law4V, ones_append, ones_replicate_false, ones]
  have hcv : wordCAb 2 5 (fam5Law4V k) = 2 ^ (2 * k + 1) := by
    unfold fam5Law4V; rw [wordCAb_replicate_false_append]; simp [wordCAb, ones]
  rw [hlu, hou, hcu, hlv, hov, hcv]
  have h2k : 2 ^ (2 * k) = (2 ^ k) ^ 2 := by rw [Nat.mul_comm 2 k, Nat.pow_mul]
  have h2k1 : 2 ^ (2 * k + 1) = 2 * (2 ^ k) ^ 2 := by rw [Nat.pow_succ, h2k, Nat.mul_comm]
  have h2k3 : 2 ^ (2 * k + 3) = 8 * (2 ^ k) ^ 2 := by
    rw [show 2 * k + 3 = 2 * k + 1 + 2 by omega, Nat.pow_add, h2k1]; omega
  have hsq3 : (3 * 2 ^ k) ^ 2 = 9 * (2 ^ k) ^ 2 := by rw [Nat.mul_pow]
  have hge5 : 5 ≤ (3 * 2 ^ k) ^ 2 := by
    rw [hsq3]; have : 1 ≤ (2 ^ k) ^ 2 := Nat.pow_pos (Nat.pow_pos (by decide)); omega
  rw [h2k1, h2k3]
  have heq : (((5 ^ 1 : Nat) : Int) - ((8 * (2 ^ k) ^ 2 : Nat) : Int)) * ((2 : Nat) : Int) -
      (((5 ^ 1 : Nat) : Int) - ((2 ^ 2 : Nat) : Int)) * ((2 * (2 ^ k) ^ 2 : Nat) : Int) =
      -(((2 * ((3 * 2 ^ k) ^ 2 - 5) : Nat) : Int)) := by
    rw [hsq3]
    have h9 : 5 ≤ 9 * (2 ^ k) ^ 2 := by
      have : 1 ≤ (2 ^ k) ^ 2 := Nat.pow_pos (Nat.pow_pos (by decide)); omega
    have hsub : ((9 * (2 ^ k) ^ 2 - 5 : Nat) : Int) = ((9 * (2 ^ k) ^ 2 : Nat) : Int) - 5 := by omega
    rw [show (5 ^ 1 : Nat) = 5 by decide, show (2 ^ 2 : Nat) = 4 by decide]
    rw [Int.ofNat_mul 2 (9 * (2 ^ k) ^ 2 - 5), hsub,
        Int.ofNat_mul 8 ((2 ^ k) ^ 2), Int.ofNat_mul 2 ((2 ^ k) ^ 2), Int.ofNat_mul 9 ((2 ^ k) ^ 2)]
    generalize (((2 ^ k) ^ 2 : Nat) : Int) = X
    omega
  rw [heq, Int.natAbs_neg, Int.natAbs_ofNat]

/-- **QR Law 4 Exclusion for `5x + 1` (`exclusion_5x1_law4_sub5sq`)**:
    For all coprime `1 ≤ m < n` with `n - m` odd, all `k ≥ 0`, and all `q ≥ 1`,
    NO positive `5x + 1` cycle has parity word `rotL s (repeatWord q (applyMorph [0,1] (0^{2k+1}10) (dStar n m)))`.
    Invokes `prime_dvd_prim_a2_sub_5b2_mod5` strictly constructively (zero `Classical.choice`). -/
theorem exclusion_5x1_law4_sub5sq {N n m q s k : Nat} {x : Nat → Nat}
    (hm : 1 ≤ m) (hmn : m < n) (hcop_nm : Nat.gcd n m = 1) (hnm_odd : (n - m) % 2 = 1)
    (hq : 1 ≤ q)
    (hcyc : IsAbCycle 2 5 1 N (rotL s (repeatWord q (applyMorph fam5Law4U (fam5Law4V k) (dStar n m)))) x) :
    False := by
  let V := applyMorph fam5Law4U (fam5Law4V k) (dStar n m)
  have hrV_eq : ones V = n := by
    dsimp [V]
    rw [ones_applyMorph, dStar_ones n m (by omega) (by omega), dStar_length]
    have hou : ones fam5Law4U = 1 := rfl
    have hov : ones (fam5Law4V k) = 1 := by simp [fam5Law4V, ones_append, ones_replicate_false, ones]
    rw [hou, hov]; omega
  have hV_odd : V.length % 2 = 1 := by
    dsimp [V]
    rw [applyMorph_length, dStar_ones n m (by omega) (by omega), dStar_length]
    have hlu : fam5Law4U.length = 2 := rfl
    have hlv : (fam5Law4V k).length = 2 * k + 3 := by simp [fam5Law4V]
    rw [hlu, hlv, Nat.add_mod, Nat.mul_mod_left m 2, Nat.mul_mod (n - m) (2 * k + 3) 2, hnm_odd,
        show (2 * k + 3) % 2 = 1 by omega]
  have hres := morphic_christoffel_commutator_dvd_ab (by decide) (by decide) (by decide) (by decide)
    hm hmn hcop_nm hq hcyc (by rw [hrV_eq]; omega)
  dsimp only at hres
  rw [Nat.gcd_one_right, Nat.div_one] at hres
  have hD5 : (2 ^ V.length - 5 ^ ones V) % 5 = 2 ∨ (2 ^ V.length - 5 ^ ones V) % 5 = 3 :=
    (pow2_sub_pow5_mod5 (by rw [hrV_eq]; omega) hres.2.1).1 hV_odd
  obtain ⟨p, hp, hpdvd, hp23⟩ := exists_prime_2_or_3_mod5 hD5
  have hp_ne2 : ¬ (p ∣ 2) := fun hp2 => by
    have hg := Nat.dvd_gcd hpdvd hp2
    rw [hres.2.2.1] at hg
    have := Nat.le_of_dvd (by decide) hg; have := hp.1; omega
  have hp_odd : p % 2 = 1 := by
    by_cases h0 : p % 2 = 0
    · exfalso
      have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
      rcases hp.2 2 h2p with h1 | hp2
      · omega
      · exact hp_ne2 (hp2 ▸ Nat.dvd_refl 2)
    · omega
  have hp_ne5 : p % 5 ≠ 0 := by omega
  have hp_gam : p ∣ 2 * ((3 * 2 ^ k) ^ 2 - 5) := by
    rw [← commutatorGamma_5x1_law4 k]
    exact Nat.dvd_trans hpdvd hres.2.2.2.2.2.2.1
  have hp_sub : p ∣ (3 * 2 ^ k) ^ 2 - 5 :=
    dvd_of_gcd_one_mul_left (prime_coprime_of_not_dvd hp hp_ne2) hp_gam
  have hge5 : 5 ≤ (3 * 2 ^ k) ^ 2 := by
    rw [Nat.mul_pow]; have : 1 ≤ (2 ^ k) ^ 2 := Nat.pow_pos (Nat.pow_pos (by decide)); omega
  have hp_int : (p : Int) ∣ ((3 * 2 ^ k : Nat) : Int) ^ 2 - 5 * (1 : Int) ^ 2 := by
    have hI : (p : Int) ∣ (((3 * 2 ^ k) ^ 2 - 5 : Nat) : Int) := Int.ofNat_dvd.mpr hp_sub
    have heq : (((3 * 2 ^ k) ^ 2 - 5 : Nat) : Int) = ((3 * 2 ^ k : Nat) : Int) ^ 2 - 5 * (1 : Int) ^ 2 := by
      rw [int_pow_two, int_pow_two, ← Int.ofNat_mul, ← Nat.pow_two]; omega
    rwa [heq] at hI
  have hp14 := prime_dvd_prim_a2_sub_5b2_mod5 hp hp_odd hp_ne5 (Nat.gcd_one_right _) hp_int
  omega

/-! ### Law 5 (`prime_dvd_prim_a2_sub_10b2_mod40`, `x² - 10y² → chi10Plus p = true`) -/

/-- **`5x + 1` QR Law 5 Family**: `u = 01`, `v_k = 0^{2k} 10` (`k ≥ 1`, slope interval
    `[1/(2k+2), 1/2]` straddling `log_5 2 ≈ 0.4307` for EVERY `k ≥ 1`).
    Forms an exact 1-bit shift duality with Law 4 (`0^{2k+1}10` vs `0^{2k}10`)! -/
def fam5Law5U : List Bool := [false, true]
def fam5Law5V (k : Nat) : List Bool := List.replicate (2 * k) false ++ [true, false]

theorem commutatorGamma_5x1_law5 (k : Nat) :
    commutatorGammaAb 2 5 fam5Law5U (fam5Law5V k) =
      -(((3 * 2 ^ k : Nat) : Int) ^ 2 - 10 * (1 : Int) ^ 2) := by
  rw [commutatorGammaAb_eq]
  have hlu : fam5Law5U.length = 2 := rfl
  have hou : ones fam5Law5U = 1 := rfl
  have hcu : wordCAb 2 5 fam5Law5U = 2 := rfl
  have hlv : (fam5Law5V k).length = 2 * k + 2 := by simp [fam5Law5V]
  have hov : ones (fam5Law5V k) = 1 := by simp [fam5Law5V, ones_append, ones_replicate_false, ones]
  have hcv : wordCAb 2 5 (fam5Law5V k) = 2 ^ (2 * k) := by
    unfold fam5Law5V; rw [wordCAb_replicate_false_append]; simp [wordCAb, ones]
  rw [hlu, hou, hcu, hlv, hov, hcv]
  have h2k : 2 ^ (2 * k) = (2 ^ k) ^ 2 := by rw [Nat.mul_comm 2 k, Nat.pow_mul]
  have h2k2 : 2 ^ (2 * k + 2) = 4 * (2 ^ k) ^ 2 := by rw [Nat.pow_add, h2k]; omega
  have hsq3 : (3 * 2 ^ k) ^ 2 = 9 * (2 ^ k) ^ 2 := by rw [Nat.mul_pow]
  rw [h2k, h2k2, int_pow_two, int_pow_two, ← Int.ofNat_mul, ← Nat.pow_two, hsq3]
  rw [show (5 ^ 1 : Nat) = 5 by decide, show (2 ^ 2 : Nat) = 4 by decide]
  rw [Int.ofNat_mul 4 ((2 ^ k) ^ 2), Int.ofNat_mul 9 ((2 ^ k) ^ 2)]
  generalize (((2 ^ k) ^ 2 : Nat) : Int) = X
  omega

/-- **QR Law 5 Exclusion for `5x + 1` (`exclusion_5x1_law5_sub10sq`)**:
    For all coprime `1 ≤ m < n` with `n` odd, all `k ≥ 1`, and all `q ≥ 1`,
    NO positive `5x + 1` cycle has parity word `rotL s (repeatWord q (applyMorph [0,1] (0^{2k}10) (dStar n m)))`.
    Invokes `prime_dvd_prim_a2_sub_10b2_mod40` strictly constructively (zero `Classical.choice`). -/
theorem exclusion_5x1_law5_sub10sq {N n m q s k : Nat} {x : Nat → Nat}
    (hm : 1 ≤ m) (hmn : m < n) (hcop_nm : Nat.gcd n m = 1) (hn_odd : n % 2 = 1)
    (hq : 1 ≤ q) (hk : 1 ≤ k)
    (hcyc : IsAbCycle 2 5 1 N (rotL s (repeatWord q (applyMorph fam5Law5U (fam5Law5V k) (dStar n m)))) x) :
    False := by
  let V := applyMorph fam5Law5U (fam5Law5V k) (dStar n m)
  have hrV_eq : ones V = n := by
    dsimp [V]
    rw [ones_applyMorph, dStar_ones n m (by omega) (by omega), dStar_length]
    have hou : ones fam5Law5U = 1 := rfl
    have hov : ones (fam5Law5V k) = 1 := by simp [fam5Law5V, ones_append, ones_replicate_false, ones]
    rw [hou, hov]; omega
  have hV_len : V.length = m * 2 + (n - m) * (2 * k + 2) := by
    dsimp [V]
    rw [applyMorph_length, dStar_ones n m (by omega) (by omega), dStar_length]
    have hlu : fam5Law5U.length = 2 := rfl
    have hlv : (fam5Law5V k).length = 2 * k + 2 := by simp [fam5Law5V]
    rw [hlu, hlv]
  have hV3 : 3 ≤ V.length := by
    rw [hV_len]
    have h1 : 4 ≤ (n - m) * (2 * k + 2) :=
      Nat.le_trans (by omega) (Nat.mul_le_mul (by omega : 1 ≤ n - m) (by omega : 4 ≤ 2 * k + 2))
    omega
  have hV_ev : V.length % 2 = 0 := by
    rw [hV_len, Nat.add_mod, Nat.mul_mod_left m 2, Nat.mul_mod (n - m) (2 * k + 2) 2,
        show (2 * k + 2) % 2 = 0 by omega, Nat.mul_zero]
  have hne : V.length % 2 ≠ ones V % 2 := by rw [hV_ev, hrV_eq, hn_odd]; decide
  have hres := morphic_christoffel_commutator_dvd_ab (by decide) (by decide) (by decide) (by decide)
    hm hmn hcop_nm hq hcyc (by rw [hrV_eq]; omega)
  dsimp only at hres
  rw [Nat.gcd_one_right, Nat.div_one] at hres
  have hchi := pow2_sub_pow5_chi10_minus hV3 (by rw [hrV_eq]; omega) hres.2.1 hne
  obtain ⟨p, hp, hpdvd, hp_minus⟩ := exists_prime_chi10_minus hchi
  have hp40_m : chi10Minus (p % 40) = true := by rwa [← chi10Minus_mod40]
  obtain ⟨hp2m, hp5m, _, hp_plus_f40⟩ := chi10_table_check.1 (p % 40) (Nat.mod_lt p (by decide)) hp40_m
  have hp40 := Nat.div_add_mod p 40
  have hp_odd : p % 2 = 1 := by omega
  have hp_ne5 : p % 5 ≠ 0 := by omega
  have hp_plus_f : chi10Plus p = false := by rw [chi10Plus_mod40]; exact hp_plus_f40
  have hp_gam : p ∣ (commutatorGammaAb 2 5 fam5Law5U (fam5Law5V k)).natAbs :=
    Nat.dvd_trans hpdvd hres.2.2.2.2.2.2.1
  have hp_int_neg : (p : Int) ∣ -(((3 * 2 ^ k : Nat) : Int) ^ 2 - 10 * (1 : Int) ^ 2) := by
    rw [← commutatorGamma_5x1_law5 k]
    exact int_dvd_of_nat_dvd_natAbs hp_gam
  have hp_int : (p : Int) ∣ ((3 * 2 ^ k : Nat) : Int) ^ 2 - 10 * (1 : Int) ^ 2 :=
    Int.dvd_neg.mp hp_int_neg
  have hp_plus_t := prime_dvd_prim_a2_sub_10b2_mod40 hp hp_odd hp_ne5 (Nat.gcd_one_right _) hp_int
  rw [hp_plus_t] at hp_plus_f
  exact Bool.noConfusion hp_plus_f

end PxqCycles
