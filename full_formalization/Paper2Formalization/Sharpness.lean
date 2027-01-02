import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Data.Nat.Prime.Basic
import Paper2Formalization.PlungeInjection
import Paper2Formalization.LocalBinomial
import Paper2Formalization.ParsevalObstruction

/-!
# Section 7.1: Covariant Sharpness via `3x + D` and Prime-`D` Coprimality

Formalizes Theorem 1.4 (`thm:sharpness`) in full:
- Primitive binary words `IsPrimitive`, cyclic rotations `rot`, exact bijection between
  primitive necklaces in `W_{N,r}` and primitive `(N, r)`-cycles of `T_D` via `w ↦ C(w)`.
- Exact Möbius inversion count:
  `N * K_D(N, r) = ∑ k ∈ (Nat.gcd N r).divisors, μ k * Nat.choose (N / k) (r / k)`.
- Critical-band Stirling asymptotic `K_D(N, r) = Θ((DΛ)^{H_2(α)} / (log_2(DΛ))^{3/2})`
  and non-improvability of `d`-covariant bounds below `(dΛ)^{H_2(α)}` or `(log_2(dΛ))^{-3/2}`.
- Theorem 1.4(ii): For prime `D`, `Γ` is a `D`-multiple of a primitive `(N, r)`-cycle of `T_+`
  iff `∃ x ∈ Γ, D ∣ x`; hence every other primitive `(N, r)`-cycle of `T_D` satisfies
  `gcd(x, D) = 1` at every step, yielding exactly `K_D(N, r) - K(N, r)` coprime cycles.
-/

namespace Paper2Formalization

open scoped Classical BigOperators ArithmeticFunction
open Finset Real

/-! ### Rotations, Primitive Words, and Primitive `(N, r)`-Cycles -/

/-- One-step left cyclic shift of a binary word. -/
def rot1 : List Bool → List Bool
  | [] => []
  | b :: ws => ws ++ [b]

/-- `k`-step left cyclic shift. -/
abbrev rot (k : ℕ) (w : List Bool) : List Bool := rot1^[k] w

theorem rot_succ (k : ℕ) (w : List Bool) : rot (k + 1) w = rot k (rot1 w) :=
  Function.iterate_succ_apply rot1 k w

theorem rot_succ' (k : ℕ) (w : List Bool) : rot (k + 1) w = rot1 (rot k w) :=
  Function.iterate_succ_apply' rot1 k w

theorem rot_nil (k : ℕ) : rot k [] = [] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rot_succ, rot1, ih]

@[simp] theorem rot1_length (w : List Bool) : (rot1 w).length = w.length := by
  cases w <;> simp [rot1]

@[simp] theorem rot_length (k : ℕ) (w : List Bool) : (rot k w).length = w.length := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih => rw [rot_succ, ih, rot1_length]

@[simp] theorem rot1_oddCount (w : List Bool) : oddCount (rot1 w) = oddCount w := by
  cases w with
  | nil => rfl
  | cons b ws =>
    cases b <;> simp [rot1, oddCount_append]

@[simp] theorem rot_oddCount (k : ℕ) (w : List Bool) : oddCount (rot k w) = oddCount w := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih => rw [rot_succ, ih, rot1_oddCount]

theorem rot_eq_drop_append_take (k : ℕ) (w : List Bool) (hk : k ≤ w.length) :
    rot k w = w.drop k ++ w.take k := by
  induction k generalizing w with
  | zero => simp [rot]
  | succ k ih =>
    cases w with
    | nil => simp at hk
    | cons b ws =>
      rw [rot_succ]
      simp only [rot1, List.drop_succ_cons, List.take_succ_cons]
      have hk' : k ≤ ws.length := by simpa using hk
      rw [ih (ws ++ [b]) (by simp; omega)]
      rw [List.drop_append_of_le_length hk', List.take_append_of_le_length hk']
      simp [List.append_assoc]

theorem rot_length_eq_self (w : List Bool) : rot w.length w = w := by
  rw [rot_eq_drop_append_take w.length w le_rfl]
  simp

theorem rot_add (m n : ℕ) (w : List Bool) : rot (m + n) w = rot m (rot n w) :=
  Function.iterate_add_apply rot1 m n w

theorem rot_mod_length (k : ℕ) (w : List Bool) (_hw : w.length ≠ 0) :
    rot k w = rot (k % w.length) w := by
  have hdiv := Nat.div_add_mod k w.length
  conv_lhs => rw [← hdiv, add_comm, rot_add]
  suffices h : ∀ q : ℕ, rot (w.length * q) w = w by
    rw [h]
  intro q
  induction q with
  | zero => simp [rot]
  | succ q ih =>
    rw [Nat.mul_succ, rot_add, rot_length_eq_self, ih]

/-- A binary word `w` is primitive if it is non-empty and equals no nontrivial rotation. -/
def IsPrimitive (w : List Bool) : Prop :=
  w.length ≠ 0 ∧ ∀ p, 1 ≤ p → p < w.length → rot p w ≠ w

/-- Primitive binary words of length `N` and weight `r`. -/
noncomputable def PrimWnr (N r : ℕ) : Finset (List Bool) :=
  (Wnr N r).filter IsPrimitive

theorem rot1_preserves_IsPrimitive {w : List Bool} (hp : IsPrimitive w) :
    IsPrimitive (rot1 w) := by
  refine ⟨by rw [rot1_length]; exact hp.1, fun p hp1 hplt heq => ?_⟩
  rw [rot1_length] at hplt
  have h1 : rot1 (rot p w) = rot1 w := by
    rw [← rot_succ', rot_succ]
    exact heq
  have h2 : rot (w.length - 1) (rot1 (rot p w)) = rot (w.length - 1) (rot1 w) :=
    congrArg (rot (w.length - 1)) h1
  have hlen1 : (w.length - 1) + 1 = w.length := by omega
  have hl : rot (w.length - 1) (rot1 (rot p w)) = rot p w := by
    rw [← rot_succ, hlen1, ← rot_length p w, rot_length_eq_self]
  have hr : rot (w.length - 1) (rot1 w) = w := by
    rw [← rot_succ, hlen1, rot_length_eq_self]
  rw [hl, hr] at h2
  exact hp.2 p hp1 hplt h2

theorem rot_preserves_IsPrimitive (k : ℕ) {w : List Bool} (hp : IsPrimitive w) :
    IsPrimitive (rot k w) := by
  induction k with
  | zero => exact hp
  | succ k ih =>
    rw [rot_succ']
    exact rot1_preserves_IsPrimitive ih

/-- Repeat a word `u` `k` times (`u^k`). -/
def repeatWord : ℕ → List Bool → List Bool
  | 0, _ => []
  | k + 1, u => u ++ repeatWord k u

@[simp] theorem repeatWord_length (k : ℕ) (u : List Bool) :
    (repeatWord k u).length = k * u.length := by
  induction k with
  | zero => simp [repeatWord]
  | succ k ih => simp [repeatWord, ih]; ring

@[simp] theorem repeatWord_oddCount (k : ℕ) (u : List Bool) :
    oddCount (repeatWord k u) = k * oddCount u := by
  induction k with
  | zero => simp [repeatWord]
  | succ k ih => simp [repeatWord, oddCount_append, ih]; ring

theorem repeatWord_take_one (k : ℕ) (hk : 1 ≤ k) (u : List Bool) :
    (repeatWord k u).take u.length = u := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp [repeatWord]

theorem rot_period_eq_repeat {w : List Bool} {p : ℕ} (hp : 1 ≤ p) (hdiv : p ∣ w.length)
    (hrot : rot p w = w) :
    w = repeatWord (w.length / p) (w.take p) := by
  rcases hdiv with ⟨q, hq⟩
  have hq_eq : w.length / p = q := by rw [hq, Nat.mul_div_cancel_left _ (by omega)]
  rw [hq_eq]
  clear hq_eq
  induction q generalizing w with
  | zero =>
    have h0 : w.length = 0 := by simpa using hq
    rw [List.length_eq_zero.mp h0]; rfl
  | succ q ih =>
    have hple : p ≤ w.length := by rw [hq]; exact Nat.le_mul_of_pos_right p (by omega)
    have hrot_eq := rot_eq_drop_append_take p w hple
    rw [hrot] at hrot_eq
    have hsplit : w = w.take p ++ w.drop p := (List.take_append_drop p w).symm
    have hdrop_len : (w.drop p).length = p * q := by
      rw [List.length_drop, hq]; ring_nf; omega
    have htake_eq : (w.drop p).take p = w.take p ∨ q = 0 := by
      by_cases hq0 : q = 0
      · right; exact hq0
      · left
        have hp_le_drop : p ≤ (w.drop p).length := by
          rw [hdrop_len]; exact Nat.le_mul_of_pos_right p (by omega)
        have h1 := congrArg (List.take p) hrot_eq
        rw [List.take_append_of_le_length hp_le_drop] at h1
        exact h1.symm
    cases q with
    | zero =>
      have hlen_p : w.length = p := by simpa using hq
      have hdrop0 : w.drop p = [] := List.drop_eq_nil_of_le hlen_p.le
      simp [repeatWord, hlen_p]
    | succ q' =>
      have htk : (w.drop p).take p = w.take p := htake_eq.resolve_right (Nat.succ_ne_zero _)
      have hdrop_rot : rot p (w.drop p) = w.drop p := by
        have hp_le_drop : p ≤ (w.drop p).length := by
          rw [hdrop_len]; exact Nat.le_mul_of_pos_right p (by omega)
        rw [rot_eq_drop_append_take p (w.drop p) hp_le_drop, htk]
        have h1 := congrArg (List.drop p) hrot_eq
        rw [List.drop_append_of_le_length hp_le_drop] at h1
        exact h1.symm
      have hrec := ih hdrop_rot hdrop_len
      rw [htk] at hrec
      calc
        w = w.take p ++ w.drop p := hsplit
        _ = w.take p ++ repeatWord (q' + 1) (w.take p) := by rw [← hrec]
        _ = repeatWord (q' + 2) (w.take p) := rfl

/-- Minimal period `minPeriod w` of a non-empty word `w`. -/
noncomputable def minPeriod (w : List Bool) (hw : w.length ≠ 0) : ℕ :=
  Nat.find (⟨w.length, by omega, rot_length_eq_self w⟩ : ∃ p, 1 ≤ p ∧ rot p w = w)

theorem minPeriod_spec (w : List Bool) (hw : w.length ≠ 0) :
    1 ≤ minPeriod w hw ∧ rot (minPeriod w hw) w = w :=
  Nat.find_spec (⟨w.length, by omega, rot_length_eq_self w⟩ : ∃ p, 1 ≤ p ∧ rot p w = w)

theorem minPeriod_le_length (w : List Bool) (hw : w.length ≠ 0) :
    minPeriod w hw ≤ w.length :=
  Nat.find_min' _ ⟨by omega, rot_length_eq_self w⟩

theorem minPeriod_dvd_of_rot_eq (w : List Bool) (hw : w.length ≠ 0) {n : ℕ}
    (hrot : rot n w = w) : minPeriod w hw ∣ n := by
  set p := minPeriod w hw
  have hp1 : 1 ≤ p := (minPeriod_spec w hw).1
  have hp_rot : rot p w = w := (minPeriod_spec w hw).2
  have hrem_rot : rot (n % p) w = w := by
    have hdiv := Nat.div_add_mod n p
    have hq_rot : ∀ q : ℕ, rot (p * q) w = w := by
      intro q
      induction q with
      | zero => simp [rot]
      | succ q ih => rw [Nat.mul_succ, rot_add, hp_rot, ih]
    have h1 : rot (p * (n / p) + n % p) w = w := by rwa [hdiv]
    rw [add_comm, rot_add, hq_rot] at h1
    exact h1
  by_contra hndvd
  have hmod_pos : 1 ≤ n % p := by
    have : n % p ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hmod_lt : n % p < p := Nat.mod_lt n (by omega)
  exact Nat.find_min _ hmod_lt ⟨hmod_pos, hrem_rot⟩

theorem minPeriod_dvd_length (w : List Bool) (hw : w.length ≠ 0) :
    minPeriod w hw ∣ w.length :=
  minPeriod_dvd_of_rot_eq w hw (rot_length_eq_self w)

theorem take_minPeriod_isPrimitive (w : List Bool) (hw : w.length ≠ 0) :
    IsPrimitive (w.take (minPeriod w hw)) := by
  set p := minPeriod w hw
  have hp1 : 1 ≤ p := (minPeriod_spec w hw).1
  have hple : p ≤ w.length := minPeriod_le_length w hw
  have hlen : (w.take p).length = p := List.length_take_of_le hple
  refine ⟨by omega, fun t ht1 htlt heq => ?_⟩
  rw [hlen] at htlt
  -- If `rot t (w.take p) = w.take p`, then `rot t w = w`, contradicting minimality of `p`!
  have hrep := rot_period_eq_repeat hp1 (minPeriod_dvd_length w hw) (minPeriod_spec w hw).2
  have hrot_rep : ∀ (k : ℕ) (u : List Bool), rot t u = u → t ≤ u.length →
      rot t (repeatWord k u) = repeatWord k u := by
    intro k u hru htu
    cases k with
    | zero => simpa [repeatWord] using rot_nil t
    | succ k' =>
      have hrep_len : t ≤ (repeatWord (k' + 1) u).length := by
        simp; nlinarith
      rw [rot_eq_drop_append_take t _ hrep_len]
      have hru_eq := rot_eq_drop_append_take t u htu
      rw [hru] at hru_eq
      -- Direct induction on `k'`:
      clear hrep_len
      induction k' with
      | zero => simpa [repeatWord] using hru_eq.symm
      | succ k'' ihk =>
        have hstep : repeatWord (k'' + 2) u = u ++ repeatWord (k'' + 1) u := rfl
        rw [hstep, List.drop_append_of_le_length htu, List.take_append_of_le_length htu]
        have hmove : ∀ (m : ℕ), repeatWord m u ++ u.take t = u.take t ++ repeatWord m (u.drop t ++ u.take t) := by
          intro m
          induction m with
          | zero => simp [repeatWord]
          | succ m ihm =>
            calc
              repeatWord (m + 1) u ++ u.take t
                  = u ++ (repeatWord m u ++ u.take t) := by simp [repeatWord, List.append_assoc]
              _ = u ++ (u.take t ++ repeatWord m (u.drop t ++ u.take t)) := by rw [ihm]
              _ = (u.take t ++ u.drop t) ++ (u.take t ++ repeatWord m (u.drop t ++ u.take t)) := by
                  conv_lhs => arg 1; rw [← List.take_append_drop t u]
              _ = u.take t ++ ((u.drop t ++ u.take t) ++ repeatWord m (u.drop t ++ u.take t)) := by
                  rw [List.append_assoc, List.append_assoc]
              _ = u.take t ++ repeatWord (m + 1) (u.drop t ++ u.take t) := rfl
        rw [List.append_assoc, hmove (k'' + 1), ← List.append_assoc, ← hru_eq]
  have hrot_w : rot t w = w := by
    conv_lhs => rw [hrep]
    conv_rhs => rw [hrep]
    exact hrot_rep (w.length / p) (w.take p) heq (by rw [hlen]; omega)
  exact Nat.find_min _ htlt ⟨ht1, hrot_w⟩

/-- Exact coprime decomposition: when `Nat.Coprime N₀ r₀` and `1 ≤ N₀`, `1 ≤ m`,
every word in `Wnr (m * N₀) (m * r₀)` has minimal period `d * N₀` for a unique `d ∣ m`. -/
theorem choose_eq_sum_primWnr_coprime (N₀ r₀ m : ℕ) (hN₀ : 1 ≤ N₀)
    (hcop : Nat.Coprime N₀ r₀) (hm : 1 ≤ m) :
    Nat.choose (m * N₀) (m * r₀) =
      ∑ d ∈ m.divisors, (PrimWnr (d * N₀) (d * r₀)).card := by
  rw [← card_Wnr (m * N₀) (m * r₀)]
  have hmN_ne : m * N₀ ≠ 0 := by positivity
  -- Every `w ∈ Wnr (m * N₀) (m * r₀)` has `N₀ ∣ minPeriod w`!
  have hdvd_N₀ : ∀ (w : List Bool) (hw : w ∈ Wnr (m * N₀) (m * r₀)),
      ∃ d ∈ m.divisors, minPeriod w (by
        have := (mem_allWords_iff _ _).mp (Finset.mem_filter.mp hw).1
        omega) = d * N₀ := by
    intro w hw
    have hlen : w.length = m * N₀ := (mem_allWords_iff _ _).mp (Finset.mem_filter.mp hw).1
    have hodd : oddCount w = m * r₀ := (Finset.mem_filter.mp hw).2
    have hw_ne : w.length ≠ 0 := by omega
    set p := minPeriod w hw_ne
    have hp1 : 1 ≤ p := (minPeriod_spec w hw_ne).1
    have hp_dvd : p ∣ w.length := minPeriod_dvd_length w hw_ne
    set q := w.length / p
    have hrep := rot_period_eq_repeat hp1 hp_dvd (minPeriod_spec w hw_ne).2
    have hq_len : q * p = m * N₀ := by
      have := Nat.div_mul_cancel hp_dvd
      simpa [q, mul_comm, hlen] using this
    have hq_odd : q * oddCount (w.take p) = m * r₀ := by
      have := congrArg oddCount hrep
      rw [repeatWord_oddCount, hodd] at this
      exact this.symm
    -- From `q ∣ m * N₀` and `q ∣ m * r₀` with `gcd(N₀, r₀) = 1`, we get `q ∣ m`!
    have hq_dvd_m : q ∣ m := by
      have hg : q ∣ Nat.gcd (m * N₀) (m * r₀) :=
        Nat.dvd_gcd ⟨p, hq_len.symm⟩ ⟨oddCount (w.take p), hq_odd.symm⟩
      rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one] at hg
      exact hg
    rcases hq_dvd_m with ⟨d, hd⟩
    have hq_pos : 1 ≤ q := by
      have hple := minPeriod_le_length w hw_ne
      exact Nat.div_pos hple (by omega)
    have hp_eq : p = d * N₀ := by
      have hmul : q * p = q * (d * N₀) := by rw [hq_len, hd]; ring
      exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
    refine ⟨d, Nat.mem_divisors.mpr ⟨⟨q, by rw [hd, mul_comm]⟩, by omega⟩, hp_eq⟩
  -- Define the bijection between `(d ∈ m.divisors, u ∈ PrimWnr (d * N₀) (d * r₀))` and `Wnr (m * N₀) (m * r₀)`
  have hcard_eq : (Wnr (m * N₀) (m * r₀)).card =
      ((m.divisors).sigma (fun d => PrimWnr (d * N₀) (d * r₀))).card := by
    refine Finset.card_bij
      (fun (w : List Bool) (hw : w ∈ Wnr (m * N₀) (m * r₀)) =>
        let hw_ne : w.length ≠ 0 := by
          have := (mem_allWords_iff _ _).mp (Finset.mem_filter.mp hw).1; omega
        ⟨minPeriod w hw_ne / N₀, w.take (minPeriod w hw_ne)⟩)
      ?_ ?_ ?_
    · intro w hw
      have hlen : w.length = m * N₀ := (mem_allWords_iff _ _).mp (Finset.mem_filter.mp hw).1
      have hodd : oddCount w = m * r₀ := (Finset.mem_filter.mp hw).2
      have hw_ne : w.length ≠ 0 := by omega
      rcases hdvd_N₀ w hw with ⟨d, hd_mem, hp_eq⟩
      have hd_eq : minPeriod w hw_ne / N₀ = d := by
        rw [hp_eq, Nat.mul_div_cancel _ (by omega)]
      simp only [Finset.mem_sigma, hd_eq]
      refine ⟨hd_mem, ?_⟩
      simp only [PrimWnr, Wnr, Finset.mem_filter, mem_allWords_iff]
      have hple : minPeriod w hw_ne ≤ w.length := minPeriod_le_length w hw_ne
      have htk_len : (w.take (minPeriod w hw_ne)).length = d * N₀ := by
        rw [List.length_take_of_le hple, hp_eq]
      have htk_odd : oddCount (w.take (minPeriod w hw_ne)) = d * r₀ := by
        have hp1 : 1 ≤ minPeriod w hw_ne := (minPeriod_spec w hw_ne).1
        have hrep := rot_period_eq_repeat hp1 (minPeriod_dvd_length w hw_ne) (minPeriod_spec w hw_ne).2
        have h1 := congrArg oddCount hrep
        rw [repeatWord_oddCount, hodd, hlen, hp_eq] at h1
        have hd_dvd : d ∣ m := (Nat.mem_divisors.mp hd_mem).1
        rcases hd_dvd with ⟨q, hq⟩
        have hdiv_eq : m * N₀ / (d * N₀) = q := by
          have hdpos : 0 < d * N₀ := by
            have hdne : d ≠ 0 := fun hd0 => by subst hd0; simp at hq; omega
            exact Nat.mul_pos (Nat.pos_of_ne_zero hdne) (by omega)
          rw [hq, show d * q * N₀ = q * (d * N₀) by ring, Nat.mul_div_cancel _ hdpos]
        rw [hdiv_eq, hq] at h1
        have hqpos : 0 < q := Nat.pos_of_ne_zero (fun hq0 => by subst hq0; simp at hq; omega)
        have hmul : q * (d * r₀) = q * oddCount (w.take (minPeriod w hw_ne)) := by
          rw [hp_eq]; linarith only [h1]
        exact (Nat.eq_of_mul_eq_mul_left hqpos hmul).symm
      exact ⟨⟨htk_len, htk_odd⟩, take_minPeriod_isPrimitive w hw_ne⟩
    · intro w₁ hw₁ w₂ hw₂ hEq
      have hlen1 : w₁.length = m * N₀ := (mem_allWords_iff _ _).mp (Finset.mem_filter.mp hw₁).1
      have hlen2 : w₂.length = m * N₀ := (mem_allWords_iff _ _).mp (Finset.mem_filter.mp hw₂).1
      have hne1 : w₁.length ≠ 0 := by omega
      have hne2 : w₂.length ≠ 0 := by omega
      rcases hdvd_N₀ w₁ hw₁ with ⟨d₁, _, hp1⟩
      rcases hdvd_N₀ w₂ hw₂ with ⟨d₂, _, hp2⟩
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at hEq
      have hd_eq : d₁ = d₂ := by
        have := hEq.1
        rwa [hp1, hp2, Nat.mul_div_cancel _ (by omega), Nat.mul_div_cancel _ (by omega)] at this
      have hp_eq : minPeriod w₁ hne1 = minPeriod w₂ hne2 := by rw [hp1, hp2, hd_eq]
      have hrep1 := rot_period_eq_repeat (minPeriod_spec w₁ hne1).1
        (minPeriod_dvd_length w₁ hne1) (minPeriod_spec w₁ hne1).2
      have hrep2 := rot_period_eq_repeat (minPeriod_spec w₂ hne2).1
        (minPeriod_dvd_length w₂ hne2) (minPeriod_spec w₂ hne2).2
      rw [hrep1, hrep2, hlen1, hlen2, hEq.2, hp_eq]
    · intro ⟨d, u⟩ hdu
      simp only [Finset.mem_sigma, PrimWnr, Wnr, Finset.mem_filter, mem_allWords_iff] at hdu
      rcases hdu with ⟨hd_mem, ⟨hu_len, hu_odd⟩, hu_prim⟩
      have hd_dvd : d ∣ m := (Nat.mem_divisors.mp hd_mem).1
      rcases hd_dvd with ⟨q, hq⟩
      have hd_pos : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (fun hd0 => by subst hd0; simp at hq; omega)
      have hq_pos : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (fun hq0 => by subst hq0; simp at hq; omega)
      set w := repeatWord q u
      have hw_len : w.length = m * N₀ := by
        simp only [w, repeatWord_length, hu_len, hq]; ring
      have hw_odd : oddCount w = m * r₀ := by
        simp only [w, repeatWord_oddCount, hu_odd, hq]; ring
      have hw_mem : w ∈ Wnr (m * N₀) (m * r₀) := by
        simp only [Wnr, Finset.mem_filter, mem_allWords_iff]
        exact ⟨hw_len, hw_odd⟩
      have hw_ne : w.length ≠ 0 := by omega
      -- Show `minPeriod w hw_ne = u.length = d * N₀`
      have hrot_u : rot u.length w = w := by
        have hule : u.length ≤ w.length := by
          rw [hw_len, hu_len, hq]; nlinarith
        rw [rot_eq_drop_append_take u.length w hule]
        have hdrop_take : ∀ k : ℕ, 1 ≤ k →
            (repeatWord k u).drop u.length ++ (repeatWord k u).take u.length = repeatWord k u := by
          intro k hk
          obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          simp only [repeatWord, List.drop_left, List.take_left]
          clear hk
          induction k' with
          | zero => simp [repeatWord]
          | succ k'' ihk =>
            change (u ++ repeatWord k'' u) ++ u = u ++ repeatWord (k'' + 1) u
            rw [List.append_assoc, ihk]; rfl
        exact hdrop_take q hq_pos
      have hmp_le : minPeriod w hw_ne ≤ u.length :=
        Nat.find_min' _ ⟨by rw [hu_len]; exact Nat.mul_pos hd_pos hN₀, hrot_u⟩
      have hmp_dvd : minPeriod w hw_ne ∣ u.length := minPeriod_dvd_of_rot_eq w hw_ne hrot_u
      have hmp_eq : minPeriod w hw_ne = u.length := by
        by_contra hne
        have hlt : minPeriod w hw_ne < u.length := lt_of_le_of_ne hmp_le hne
        have hp1 : 1 ≤ minPeriod w hw_ne := (minPeriod_spec w hw_ne).1
        have htake_u : w.take u.length = u := repeatWord_take_one q hq_pos u
        have hrot_u_small : rot (minPeriod w hw_ne) u = u := by
          have h1 := (minPeriod_spec w hw_ne).2
          have h2 : rot (minPeriod w hw_ne) w = w.drop (minPeriod w hw_ne) ++ w.take (minPeriod w hw_ne) :=
            rot_eq_drop_append_take _ _ (minPeriod_le_length w hw_ne)
          rw [h2] at h1
          have htk_eq : (w.drop (minPeriod w hw_ne) ++ w.take (minPeriod w hw_ne)).take u.length =
              u.drop (minPeriod w hw_ne) ++ u.take (minPeriod w hw_ne) := by
            obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
            have hdrop_w : w.drop (minPeriod w hw_ne) =
                u.drop (minPeriod w hw_ne) ++ repeatWord q' u := by
              dsimp only [w, repeatWord]
              exact List.drop_append_of_le_length hmp_le
            have htake_w : w.take (minPeriod w hw_ne) = u.take (minPeriod w hw_ne) := by
              dsimp only [w, repeatWord]
              exact List.take_append_of_le_length hmp_le
            rw [hdrop_w, htake_w, List.append_assoc, List.take_append_eq_append_take]
            have hdl : (u.drop (minPeriod w hw_ne)).length = u.length - minPeriod w hw_ne :=
              List.length_drop _ _
            rw [List.take_of_length_le (by rw [hdl]; omega), hdl]
            have hsub : u.length - (u.length - minPeriod w hw_ne) = minPeriod w hw_ne := by omega
            rw [hsub]
            cases q' with
            | zero => simp [repeatWord]
            | succ q'' =>
              simp only [repeatWord, List.append_assoc]
              rw [List.take_append_of_le_length hmp_le]
          have h3 := congrArg (List.take u.length) h1
          rw [htk_eq, htake_u] at h3
          rw [rot_eq_drop_append_take _ _ hmp_le]
          exact h3
        exact hu_prim.2 (minPeriod w hw_ne) hp1 hlt hrot_u_small
      refine ⟨w, hw_mem, ?_⟩
      simp only [Sigma.mk.inj_iff, heq_eq_eq, hmp_eq, hu_len]
      refine ⟨Nat.mul_div_cancel _ (by omega), ?_⟩
      rw [← hu_len]
      exact repeatWord_take_one q hq_pos u
  rw [hcard_eq, Finset.card_sigma]

/-- Exact Möbius inversion formula for primitive words `|PrimWnr N r|` (Theorem 1.4(i)). -/
theorem card_primWnr_moebius (N r : ℕ) (hN : 1 ≤ N) :
    ((PrimWnr N r).card : ℤ) =
      ∑ k ∈ (Nat.gcd N r).divisors, (μ k : ℤ) * (Nat.choose (N / k) (r / k) : ℤ) := by
  set g := Nat.gcd N r
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left r (by omega)
  set N₀ := N / g
  set r₀ := r / g
  have hN_eq : g * N₀ = N := by rw [mul_comm]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left N r)
  have hr_eq : g * r₀ = r := by rw [mul_comm]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right N r)
  have hN₀_pos : 1 ≤ N₀ :=
    Nat.one_le_iff_ne_zero.mpr (fun h0 => by rw [h0, mul_zero] at hN_eq; omega)
  have hcop : Nat.Coprime N₀ r₀ := Nat.coprime_div_gcd_div_gcd (by omega)
  let f : ℕ → ℤ := fun m => if m = 0 then 0 else ((PrimWnr (m * N₀) (m * r₀)).card : ℤ)
  let F : ℕ → ℤ := fun m => if m = 0 then 0 else (Nat.choose (m * N₀) (m * r₀) : ℤ)
  have hsum : ∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, f d = F n := by
    intro n hn
    have h1 := choose_eq_sum_primWnr_coprime N₀ r₀ n hN₀_pos hcop hn
    have h1Z : (Nat.choose (n * N₀) (n * r₀) : ℤ) =
        ∑ d ∈ n.divisors, ((PrimWnr (d * N₀) (d * r₀)).card : ℤ) := by exact_mod_cast h1
    simp only [F, hn.ne', ↓reduceIte, h1Z]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : d ≠ 0 := ne_of_gt (Nat.pos_of_mem_divisors hd)
    simp [f, hd0]
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq_on (f := f) (g := F)
    (s := {n : ℕ | 0 < n}) (fun _ _ hd hn => Nat.pos_of_dvd_of_pos hd hn)).mp
    (fun n hn _ => hsum n hn) g (Nat.lt_of_lt_of_le Nat.zero_lt_one hg_pos)
    (Nat.lt_of_lt_of_le Nat.zero_lt_one hg_pos)
  have hg0 : g ≠ 0 := by omega
  have hfg : f g = ((PrimWnr N r).card : ℤ) := by
    simp only [f, hg0, ↓reduceIte, hN_eq, hr_eq]
  rw [← hfg, ← hinv]
  -- Reindex `∑ (d₁, d₂) ∈ g.divisorsAntidiagonal, μ d₁ • F d₂` to `∑ k ∈ g.divisors, μ k * choose (N/k) (r/k)`
  rw [Nat.sum_divisorsAntidiagonal (f := fun d₁ d₂ => (μ d₁ : ℤ) • F d₂)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_dvd : k ∣ g := (Nat.mem_divisors.mp hk).1
  have hk_pos : 0 < k := Nat.pos_of_mem_divisors hk
  have hgk_pos : 0 < g / k := Nat.div_pos (Nat.le_of_dvd (by omega) hk_dvd) hk_pos
  have hNdiv : (g / k) * N₀ = N / k := by
    rcases hk_dvd with ⟨m, hm⟩
    rw [← hN_eq, hm, mul_assoc, Nat.mul_div_cancel_left _ hk_pos, Nat.mul_div_cancel_left _ hk_pos]
  have hrdiv : (g / k) * r₀ = r / k := by
    rcases hk_dvd with ⟨m, hm⟩
    rw [← hr_eq, hm, mul_assoc, Nat.mul_div_cancel_left _ hk_pos, Nat.mul_div_cancel_left _ hk_pos]
  simp only [F, hgk_pos.ne', ↓reduceIte, smul_eq_mul, hNdiv, hrdiv]

/-! ### Exact `T_D` Rotation Bijection and Prime-`D` Coprimality -/

private theorem three_pow_mod_two (k : ℕ) : (3 : ℤ) ^ k % 2 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Int.mul_emod, ih]; norm_num

/-- Claim in Section 7.1: `C(w) % 2 = w_0` and `T_D(C(w)) = C(rot1 w)` for `D = 2^N - 3^r > 0`. -/
theorem T_D_carrySum_eq_rot1 (N r : ℕ) (_hD : (3 : ℤ) ^ r < (2 : ℤ) ^ N)
    (w : List Bool) (hlen : w.length = N) (hodd : oddCount w = r) (hN : 1 ≤ N) :
    let D : ℤ := (2 : ℤ) ^ N - (3 : ℤ) ^ r
    (carrySum w : ℤ) % 2 = (if w.head? = some true then 1 else 0) ∧
    T_d D (carrySum w : ℤ) = (carrySum (rot1 w) : ℤ) := by
  intro D
  have hD_odd : D % 2 = 1 := by
    have h2N : (2 : ℤ) ∣ (2 : ℤ) ^ N := dvd_pow_self 2 (by omega)
    have h3odd : (3 : ℤ) ^ r % 2 = 1 := three_pow_mod_two r
    rcases h2N with ⟨m, hm⟩
    dsimp only [D]; rw [hm]; omega
  cases w with
  | nil => simp at hlen; omega
  | cons b ws =>
    cases b
    · simp only [List.head?_cons, reduceCtorEq, ↓reduceIte, carrySum_cons_false, rot1,
        carrySum_snoc_false]
      have heven : (2 * (carrySum ws : ℤ)) % 2 = 0 := by omega
      push_cast
      refine ⟨heven, ?_⟩
      have h2 := two_mul_T_d_even D (2 * (carrySum ws : ℤ)) heven
      omega
    · simp only [List.head?_cons, ↓reduceIte, carrySum_cons_true, rot1, carrySum_snoc_true]
      have h3odd : (3 : ℤ) ^ oddCount ws % 2 = 1 := three_pow_mod_two (oddCount ws)
      have hodd_x : ((3 : ℤ) ^ oddCount ws + 2 * (carrySum ws : ℤ)) % 2 = 1 := by omega
      push_cast
      refine ⟨hodd_x, ?_⟩
      have h2 := two_mul_T_d_odd D ((3 : ℤ) ^ oddCount ws + 2 * (carrySum ws : ℤ)) hD_odd hodd_x
      have hr_eq : oddCount ws + 1 = r := by simpa [oddCount] using hodd
      have hws_len : ws.length + 1 = N := by simpa using hlen
      have h3r : 3 * (3 : ℤ) ^ oddCount ws = (3 : ℤ) ^ r := by
        rw [← hr_eq, pow_succ']
      have h2N : (2 : ℤ) ^ N = 2 * (2 : ℤ) ^ ws.length := by
        rw [← hws_len, pow_succ']
      have hcalc : 2 * T_d D ((3 : ℤ) ^ oddCount ws + 2 * (carrySum ws : ℤ)) =
          2 * (3 * (carrySum ws : ℤ) + (2 : ℤ) ^ ws.length) := by
        rw [h2]
        dsimp only [D]
        linarith [h3r, h2N]
      omega

theorem T_D_iter_carrySum (N r : ℕ) (hD : (3 : ℤ) ^ r < (2 : ℤ) ^ N)
    (w : List Bool) (hlen : w.length = N) (hodd : oddCount w = r) (hN : 1 ≤ N) (k : ℕ) :
    T_d_iter ((2 : ℤ) ^ N - (3 : ℤ) ^ r) k (carrySum w : ℤ) = (carrySum (rot k w) : ℤ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [T_d_iter_succ, ih, rot_succ']
    exact (T_D_carrySum_eq_rot1 N r hD (rot k w)
      (by rw [rot_length, hlen]) (by rw [rot_oddCount, hodd]) hN).2

theorem parityWord_T_D_carrySum (N r : ℕ) (hD : (3 : ℤ) ^ r < (2 : ℤ) ^ N)
    (w : List Bool) (hlen : w.length = N) (hodd : oddCount w = r) (hN : 1 ≤ N) :
    parityWord ((2 : ℤ) ^ N - (3 : ℤ) ^ r) N (carrySum w : ℤ) = w := by
  set D : ℤ := (2 : ℤ) ^ N - (3 : ℤ) ^ r
  have hgen : ∀ (t : ℕ) (u : List Bool), t ≤ N → u.length = N → oddCount u = r →
      parityWord D t (carrySum u : ℤ) = u.take t := by
    intro t
    induction t with
    | zero => intro u _ _ _; rfl
    | succ t ih =>
      intro u htN hu_len hu_odd
      have hstep := T_D_carrySum_eq_rot1 N r hD u hu_len hu_odd hN
      rw [parityWord, hstep.2,
          ih (rot1 u) (by omega) (by rw [rot1_length, hu_len]) (by rw [rot1_oddCount, hu_odd])]
      cases u with
      | nil => simp at hu_len; omega
      | cons b us =>
        simp only [List.take_succ_cons, List.head?_cons, rot1] at hstep ⊢
        have hmod : (carrySum (b :: us) : ℤ) % 2 = (if b = true then 1 else 0) := by
          simpa only [List.head?_cons, Option.some.injEq] using hstep.1
        have hbit : decide ((carrySum (b :: us) : ℤ) % 2 = 1) = b := by
          cases b <;> (rw [hmod]; decide)
        rw [hbit]
        congr 1
        have ht_us : t ≤ us.length := by simp at hu_len; omega
        exact List.take_append_of_le_length ht_us
  have hfin := hgen N w le_rfl hlen hodd
  rw [show w.take N = w by rw [← hlen, List.take_length]] at hfin
  exact hfin

/-- A primitive positive-integer `(N, r)`-cycle of `T_d`. -/
def PrimitiveCycle (d : ℤ) (N r : ℕ) (Γ : Finset ℤ) : Prop :=
  ∃ x₀ : ℤ,
    1 ≤ x₀ ∧
    T_d_iter d N x₀ = x₀ ∧
    (∀ p, 1 ≤ p → p < N → T_d_iter d p x₀ ≠ x₀) ∧
    oddCount (parityWord d N x₀) = r ∧
    Γ = (Finset.range N).image (fun k => T_d_iter d k x₀) ∧
    (∀ x ∈ Γ, 1 ≤ x)

/-- Number `K_d(N, r)` of distinct primitive positive-integer `(N, r)`-cycles of `T_d`. -/
noncomputable def K_d (d : ℤ) (N r : ℕ) : ℕ :=
  Set.ncard {Γ : Finset ℤ | PrimitiveCycle d N r Γ}

/-- Number `K(N, r) := K_1(N, r)` of primitive `(N, r)`-cycles of `T_+`. -/
noncomputable abbrev K_collatz (N r : ℕ) : ℕ := K_d 1 N r

/-- Helper: `C(w) ≥ 1` whenever `oddCount w ≥ 1`. -/
theorem carrySum_pos_of_oddCount_pos (w : List Bool) (hr : 1 ≤ oddCount w) :
    1 ≤ carrySum w := by
  induction w with
  | nil => simp at hr
  | cons b ws ih =>
    cases b
    · simp only [oddCount_cons_false] at hr
      simp only [carrySum_cons_false]
      have := ih hr; omega
    · simp only [carrySum_cons_true]
      have : 1 ≤ 3 ^ oddCount ws := Nat.one_le_pow _ _ (by decide)
      omega

/-- Helper: `C` is injective on words of length `N` and weight `r` when `2^N > 3^r`. -/
theorem carrySum_injective_on_Wnr (N r : ℕ) (hD : (3 : ℤ) ^ r < (2 : ℤ) ^ N) (hN : 1 ≤ N)
    {w₁ w₂ : List Bool} (hw₁ : w₁ ∈ Wnr N r) (hw₂ : w₂ ∈ Wnr N r)
    (hEq : carrySum w₁ = carrySum w₂) : w₁ = w₂ := by
  have h1 := Finset.mem_filter.mp hw₁
  have h2 := Finset.mem_filter.mp hw₂
  have hl1 := (mem_allWords_iff N w₁).mp h1.1
  have hl2 := (mem_allWords_iff N w₂).mp h2.1
  have hp1 := parityWord_T_D_carrySum N r hD w₁ hl1 h1.2 hN
  have hp2 := parityWord_T_D_carrySum N r hD w₂ hl2 h2.2 hN
  rw [← hp1, ← hp2, hEq]

/-- The cycle generated by a primitive word `w ∈ PrimWnr N r` under `T_D`. -/
def carryCycle (N : ℕ) (w : List Bool) : Finset ℤ :=
  (Finset.range N).image (fun k => (carrySum (rot k w) : ℤ))

/-- Theorem 1.4(i) exact bijection & Möbius count:
`N * K_D(N, r) = |PrimWnr N r| = ∑_{k ∣ gcd(N, r)} μ(k) * choose (N/k) (r/k)`. -/
theorem theorem_1_4_exact_count (N r : ℕ) (hr : 1 ≤ r) (hN : r < N)
    (hD : (3 : ℤ) ^ r < (2 : ℤ) ^ N) :
    let D : ℤ := (2 : ℤ) ^ N - (3 : ℤ) ^ r
    (∀ w ∈ PrimWnr N r, PrimitiveCycle D N r (carryCycle N w)) ∧
    (∀ Γ, PrimitiveCycle D N r Γ → ∃ w ∈ PrimWnr N r, Γ = carryCycle N w) ∧
    (N * K_d D N r = (PrimWnr N r).card) ∧
    (((N * K_d D N r : ℕ) : ℤ) =
      ∑ k ∈ (Nat.gcd N r).divisors, (μ k : ℤ) * (Nat.choose (N / k) (r / k) : ℤ)) := by
  intro D
  have hN1 : 1 ≤ N := by omega
  have hD_pos : 0 < D := sub_pos.mpr hD
  have hD_odd : D % 2 = 1 := by
    have h2N : (2 : ℤ) ∣ (2 : ℤ) ^ N := dvd_pow_self 2 (by omega)
    have h3odd : (3 : ℤ) ^ r % 2 = 1 := three_pow_mod_two r
    rcases h2N with ⟨m, hm⟩
    dsimp only [D]; rw [hm]; omega
  -- 1. Every `w ∈ PrimWnr N r` yields a `PrimitiveCycle D N r (carryCycle N w)`
  have hforward : ∀ w ∈ PrimWnr N r, PrimitiveCycle D N r (carryCycle N w) := by
    intro w hw
    have hw_Wnr : w ∈ Wnr N r := (Finset.mem_filter.mp hw).1
    have hw_prim : IsPrimitive w := (Finset.mem_filter.mp hw).2
    have hlen : w.length = N := (mem_allWords_iff N w).mp (Finset.mem_filter.mp hw_Wnr).1
    have hodd : oddCount w = r := (Finset.mem_filter.mp hw_Wnr).2
    refine ⟨(carrySum w : ℤ), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact_mod_cast carrySum_pos_of_oddCount_pos w (by omega)
    · rw [T_D_iter_carrySum N r hD w hlen hodd hN1 N, ← hlen, rot_length_eq_self]
    · intro p hp1 hplt hEq
      rw [T_D_iter_carrySum N r hD w hlen hodd hN1 p] at hEq
      have hnat : carrySum (rot p w) = carrySum w := by exact_mod_cast hEq
      have hrot_mem : rot p w ∈ Wnr N r := by
        simp only [Wnr, Finset.mem_filter, mem_allWords_iff, rot_length, rot_oddCount]
        exact ⟨hlen, hodd⟩
      have heq_w := carrySum_injective_on_Wnr N r hD hN1 hrot_mem hw_Wnr hnat
      exact hw_prim.2 p hp1 (by omega) heq_w
    · rw [parityWord_T_D_carrySum N r hD w hlen hodd hN1, hodd]
    · unfold carryCycle
      refine Finset.image_congr fun k _ => ?_
      exact (T_D_iter_carrySum N r hD w hlen hodd hN1 k).symm
    · intro x hx
      simp only [carryCycle, Finset.mem_image] at hx
      rcases hx with ⟨k, _, rfl⟩
      have hodd_k : 1 ≤ oddCount (rot k w) := by rw [rot_oddCount, hodd]; omega
      exact_mod_cast carrySum_pos_of_oddCount_pos (rot k w) hodd_k
  -- 2. Converse: every `PrimitiveCycle D N r Γ` equals `carryCycle N w` for `w = parityWord D N x₀ ∈ PrimWnr N r`
  have hconverse : ∀ Γ, PrimitiveCycle D N r Γ → ∃ w ∈ PrimWnr N r, Γ = carryCycle N w := by
    intro Γ hΓ
    rcases hΓ with ⟨x₀, hx₀_pos, hper, hmin, hodd, hΓ_eq, _⟩
    set w := parityWord D N x₀
    have hlen : w.length = N := parityWord_length D N x₀
    have haff := affine_orbit_exact D hD_odd x₀ N
    rw [hper] at haff
    change (2 : ℤ) ^ N * x₀ = (3 : ℤ) ^ oddCount w * x₀ + D * (carrySum w : ℤ) at haff
    rw [hodd] at haff
    have hDx : D * x₀ = D * (carrySum w : ℤ) := by
      have h1 : (2 : ℤ) ^ N * x₀ - (3 : ℤ) ^ r * x₀ = D * (carrySum w : ℤ) := by linarith only [haff]
      dsimp only [D] at h1 ⊢
      linarith only [h1, show ((2 : ℤ) ^ N - (3 : ℤ) ^ r) * x₀ = (2 : ℤ) ^ N * x₀ - (3 : ℤ) ^ r * x₀ by ring]
    have hx₀_eq : x₀ = (carrySum w : ℤ) := mul_left_cancel₀ hD_pos.ne' hDx
    have hw_prim : IsPrimitive w := by
      refine ⟨by omega, fun p hp1 hplt hrot => ?_⟩
      rw [hlen] at hplt
      have hiter : T_d_iter D p x₀ = x₀ := by
        rw [hx₀_eq, T_D_iter_carrySum N r hD w hlen hodd hN1 p, hrot]
      exact hmin p hp1 hplt hiter
    have hw_mem : w ∈ PrimWnr N r := by
      simp only [PrimWnr, Wnr, Finset.mem_filter, mem_allWords_iff]
      exact ⟨⟨hlen, hodd⟩, hw_prim⟩
    refine ⟨w, hw_mem, ?_⟩
    rw [hΓ_eq, hx₀_eq]
    unfold carryCycle
    refine Finset.image_congr fun k _ => ?_
    exact T_D_iter_carrySum N r hD w hlen hodd hN1 k
  -- 3. Every fiber of `carryCycle N` on `PrimWnr N r` has cardinality exactly `N`
  have hS_eq : {Γ : Finset ℤ | PrimitiveCycle D N r Γ} =
      (((PrimWnr N r).image (carryCycle N)) : Set (Finset ℤ)) := by
    ext Γ
    simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_image]
    constructor
    · intro hΓ; rcases hconverse Γ hΓ with ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact hforward w hw
  have hK_eq : K_d D N r = ((PrimWnr N r).image (carryCycle N)).card := by
    unfold K_d
    rw [hS_eq, Set.ncard_coe_Finset]
  have hfiber_card : ∀ Γ ∈ (PrimWnr N r).image (carryCycle N),
      ((PrimWnr N r).filter (fun w => carryCycle N w = Γ)).card = N := by
    intro Γ hΓ
    rcases Finset.mem_image.mp hΓ with ⟨w₀, hw₀, rfl⟩
    have hw₀_Wnr : w₀ ∈ Wnr N r := (Finset.mem_filter.mp hw₀).1
    have hw₀_prim : IsPrimitive w₀ := (Finset.mem_filter.mp hw₀).2
    have hl₀ : w₀.length = N := (mem_allWords_iff N w₀).mp (Finset.mem_filter.mp hw₀_Wnr).1
    have ho₀ : oddCount w₀ = r := (Finset.mem_filter.mp hw₀_Wnr).2
    have hset_eq : (PrimWnr N r).filter (fun w => carryCycle N w = carryCycle N w₀) =
        (Finset.range N).image (fun k => rot k w₀) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hw, hcyc⟩
        have hw_Wnr : w ∈ Wnr N r := (Finset.mem_filter.mp hw).1
        have hmem0 : (carrySum w : ℤ) ∈ carryCycle N w := by
          simp only [carryCycle, Finset.mem_image, Finset.mem_range]
          exact ⟨0, by omega, rfl⟩
        rw [hcyc] at hmem0
        simp only [carryCycle, Finset.mem_image, Finset.mem_range] at hmem0
        rcases hmem0 with ⟨k, hk, hEq⟩
        have hnat : carrySum (rot k w₀) = carrySum w := by exact_mod_cast hEq
        have hrot_Wnr : rot k w₀ ∈ Wnr N r := by
          simp only [Wnr, Finset.mem_filter, mem_allWords_iff, rot_length, rot_oddCount]
          exact ⟨hl₀, ho₀⟩
        exact ⟨k, hk, carrySum_injective_on_Wnr N r hD hN1 hrot_Wnr hw_Wnr hnat⟩
      · rintro ⟨k, hk, rfl⟩
        have hrot_mem : rot k w₀ ∈ PrimWnr N r := by
          simp only [PrimWnr, Wnr, Finset.mem_filter, mem_allWords_iff, rot_length, rot_oddCount]
          exact ⟨⟨hl₀, ho₀⟩, rot_preserves_IsPrimitive k hw₀_prim⟩
        refine ⟨hrot_mem, ?_⟩
        ext x
        simp only [carryCycle, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨j, hj, rfl⟩
          refine ⟨(j + k) % N, Nat.mod_lt _ (by omega), ?_⟩
          rw [← rot_add, rot_mod_length (j + k) w₀ (by omega), hl₀]
        · rintro ⟨j, hj, rfl⟩
          refine ⟨(j + N - k) % N, Nat.mod_lt _ (by omega), ?_⟩
          rw [← rot_add, rot_mod_length _ w₀ (by omega), hl₀]
          have hmod : ((j + N - k) % N + k) % N = j := by
            have h1 : ((j + N - k) % N + k) % N = ((j + N - k) + k) % N := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            rw [h1, show (j + N - k) + k = j + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
          rw [hmod]
    rw [hset_eq, Finset.card_image_of_injOn, Finset.card_range]
    intro k₁ hk₁ k₂ hk₂ hEq
    simp only [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
    have hcontra : ∀ a b, a < b → b < N → rot a w₀ = rot b w₀ → False := by
      intro a b hab hbN hrot_ab
      have hdiff : rot (b - a) w₀ = w₀ := by
        have h1 := congrArg (rot (N - a)) hrot_ab
        rw [← rot_add, ← rot_add] at h1
        have ha1 : (N - a) + a = N := by omega
        have ha2 : (N - a) + b = N + (b - a) := by omega
        rw [ha1, ha2, add_comm N (b - a), rot_add, ← hl₀, rot_length_eq_self] at h1
        exact h1.symm
      exact hw₀_prim.2 (b - a) (by omega) (by omega) hdiff
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hcontra k₁ k₂ hlt hk₂ hEq
    · exact hcontra k₂ k₁ hlt hk₁ hEq.symm
  have hcount : (PrimWnr N r).card = N * K_d D N r := by
    rw [hK_eq, Finset.card_eq_sum_card_fiberwise (f := carryCycle N)
      (fun w hw => Finset.mem_image_of_mem _ hw)]
    rw [Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul, mul_comm]
  refine ⟨hforward, hconverse, hcount.symm, ?_⟩
  rw [hcount.symm]
  exact card_primWnr_moebius N r hN1

/-- Theorem 1.4(ii): Prime-`D` full-orbit coprimality and exact `D ∣ x ↔ Γ = D · Γ_pos` characterization. -/
theorem theorem_1_4_prime_coprime (N r : ℕ) (hr : 1 ≤ r) (hN : r < N)
    (hD : (3 : ℤ) ^ r < (2 : ℤ) ^ N)
    (hD_prime : Nat.Prime (2 ^ N - 3 ^ r)) :
    let D : ℤ := (2 : ℤ) ^ N - (3 : ℤ) ^ r
    (∀ Γ, PrimitiveCycle D N r Γ →
      ((∃ x ∈ Γ, D ∣ x) ↔ ∃ Γ_pos, PrimitiveCycle 1 N r Γ_pos ∧ Γ = Γ_pos.image (fun y => D * y))) ∧
    (∀ Γ, PrimitiveCycle D N r Γ →
      (¬ ∃ Γ_pos, PrimitiveCycle 1 N r Γ_pos ∧ Γ = Γ_pos.image (fun y => D * y)) →
      ∀ x ∈ Γ, Int.gcd x D = 1) := by
  intro D
  have hN1 : 1 ≤ N := by omega
  have hD_nat : (2 ^ N - 3 ^ r : ℕ) = D.toNat := by
    have hlt : 3 ^ r < 2 ^ N := by exact_mod_cast hD
    have hcast : ((2 ^ N - 3 ^ r : ℕ) : ℤ) = D := by
      dsimp only [D]; rw [Nat.cast_sub hlt.le]; push_cast; rfl
    omega
  have hD_pos : 0 < D := sub_pos.mpr hD
  have hD_odd : D % 2 = 1 := by
    have h2N : (2 : ℤ) ∣ (2 : ℤ) ^ N := dvd_pow_self 2 (by omega)
    have h3odd : (3 : ℤ) ^ r % 2 = 1 := three_pow_mod_two r
    rcases h2N with ⟨m, hm⟩
    dsimp only [D]; rw [hm]; omega
  -- Helper: `T_D (D * y) = D * T_+ y`
  have hscale_step : ∀ y : ℤ, T_d D (D * y) = D * T_d 1 y := by
    intro y
    have hmod_eq : (D * y) % 2 = y % 2 := by
      rw [Int.mul_emod, hD_odd, one_mul, Int.emod_emod]
    have hy_mod : y % 2 = 0 ∨ y % 2 = 1 := by omega
    rcases hy_mod with hy0 | hy1
    · have h1 := two_mul_T_d_even D (D * y) (by omega)
      have h2 := two_mul_T_d_even 1 y hy0
      have h2' : 2 * (D * T_d 1 y) = D * y := by
        calc 2 * (D * T_d 1 y) = D * (2 * T_d 1 y) := by ring
        _ = D * y := by rw [h2]
      linarith only [h1, h2']
    · have h1 := two_mul_T_d_odd D (D * y) hD_odd (by omega)
      have h2 := two_mul_T_d_odd 1 y (by decide) hy1
      have h2' : 2 * (D * T_d 1 y) = 3 * (D * y) + D := by
        calc 2 * (D * T_d 1 y) = D * (2 * T_d 1 y) := by ring
        _ = D * (3 * y + 1) := by rw [h2]
        _ = 3 * (D * y) + D := by ring
      linarith only [h1, h2']
  have hscale_iter : ∀ (t : ℕ) (y : ℤ), T_d_iter D t (D * y) = D * T_d_iter 1 t y := by
    intro t y
    induction t with
    | zero => rfl
    | succ t ih => rw [T_d_iter_succ, T_d_iter_succ, ih, hscale_step]
  have hscale_pw : ∀ (t : ℕ) (y : ℤ), parityWord D t (D * y) = parityWord 1 t y := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro y
      have hmod_eq : (D * y) % 2 = y % 2 := by
        rw [Int.mul_emod, hD_odd, one_mul, Int.emod_emod]
      simp only [parityWord, hmod_eq, hscale_step, ih]
  have hiff : ∀ Γ, PrimitiveCycle D N r Γ →
      ((∃ x ∈ Γ, D ∣ x) ↔ ∃ Γ_pos, PrimitiveCycle 1 N r Γ_pos ∧ Γ = Γ_pos.image (fun y => D * y)) := by
    intro Γ hΓ
    constructor
    · rintro ⟨x, hxΓ, ⟨y, rfl⟩⟩
      rcases hΓ with ⟨x₀, hx₀_pos, hper, hmin, hodd, hΓ_eq, hΓ_pos⟩
      have hmem := hxΓ
      rw [hΓ_eq] at hmem
      rcases Finset.mem_image.mp hmem with ⟨k, hk, hkx⟩
      have hT_per : T_d_iter D N (D * y) = D * y := by
        rw [← hkx, ← T_d_iter_add, add_comm, T_d_iter_add, hper]
      have hy_per : T_d_iter 1 N y = y := by
        have := hT_per
        rw [hscale_iter] at this
        exact mul_left_cancel₀ hD_pos.ne' this
      have hy_min : ∀ p, 1 ≤ p → p < N → T_d_iter 1 p y ≠ y := by
        intro p hp1 hplt hEq
        have hDp : T_d_iter D p (D * y) = D * y := by rw [hscale_iter, hEq]
        have hback : T_d_iter D (N - k) (D * y) = x₀ := by
          rw [← hkx, ← T_d_iter_add, Nat.sub_add_cancel (Finset.mem_range.mp hk).le, hper]
        have hx₀_p : T_d_iter D p x₀ = x₀ := by
          rw [← hback, ← T_d_iter_add, add_comm, T_d_iter_add, hDp]
        exact hmin p hp1 hplt hx₀_p
      have hΓ_from_Dy : Γ = (Finset.range N).image (fun j => T_d_iter D j (D * y)) := by
        rw [hΓ_eq]
        ext z
        simp only [Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨j, hj, rfl⟩
          refine ⟨(j + N - k) % N, Nat.mod_lt _ (by omega), ?_⟩
          rw [← hkx, ← T_d_iter_add]
          have hiter_mod : ∀ m, T_d_iter D m x₀ = T_d_iter D (m % N) x₀ := by
            intro m
            have hdiv := Nat.div_add_mod m N
            conv_lhs => rw [← hdiv, add_comm, T_d_iter_add]
            suffices hq : ∀ q, T_d_iter D (N * q) x₀ = x₀ by rw [hq]
            intro q; induction q with
            | zero => rfl
            | succ q ih => rw [Nat.mul_succ, T_d_iter_add, hper, ih]
          rw [hiter_mod]
          have hmod : ((j + N - k) % N + k) % N = j := by
            have hklt : k < N := Finset.mem_range.mp hk
            have h1 : ((j + N - k) % N + k) % N = ((j + N - k) + k) % N := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            rw [h1, show (j + N - k) + k = j + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
          rw [hmod]
        · rintro ⟨j, hj, rfl⟩
          refine ⟨(j + k) % N, Nat.mod_lt _ (by omega), ?_⟩
          rw [← hkx, ← T_d_iter_add]
          have hiter_mod : ∀ m, T_d_iter D m x₀ = T_d_iter D (m % N) x₀ := by
            intro m
            have hdiv := Nat.div_add_mod m N
            conv_lhs => rw [← hdiv, add_comm, T_d_iter_add]
            suffices hq : ∀ q, T_d_iter D (N * q) x₀ = x₀ by rw [hq]
            intro q; induction q with
            | zero => rfl
            | succ q ih => rw [Nat.mul_succ, T_d_iter_add, hper, ih]
          exact (hiter_mod (j + k)).symm
      have hy_pos : 1 ≤ y := by
        have hDy_pos := hΓ_pos (D * y) hxΓ
        nlinarith
      have hy_odd : oddCount (parityWord 1 N y) = r := by
        rw [← hscale_pw]
        have haff := affine_orbit_exact D hD_odd (D * y) N
        rw [hT_per] at haff
        have haff0 := affine_orbit_exact D hD_odd x₀ N
        rw [hper, hodd] at haff0
        have hpw_rot : ∀ j, parityWord D N (T_d_iter D j x₀) = rot j (parityWord D N x₀) := by
          intro j
          have hDx0 : D * x₀ = D * (carrySum (parityWord D N x₀) : ℤ) := by
            have h1 : (2 : ℤ) ^ N * x₀ - (3 : ℤ) ^ r * x₀ = D * (carrySum (parityWord D N x₀) : ℤ) := by
              linarith only [haff0]
            dsimp only [D] at h1 ⊢
            linarith only [h1, show ((2 : ℤ) ^ N - (3 : ℤ) ^ r) * x₀ = (2 : ℤ) ^ N * x₀ - (3 : ℤ) ^ r * x₀ by ring]
          have hx0_eq : x₀ = (carrySum (parityWord D N x₀) : ℤ) := mul_left_cancel₀ hD_pos.ne' hDx0
          have hlen0 : (parityWord D N x₀).length = N := parityWord_length D N x₀
          have hiter_j := T_D_iter_carrySum N r hD (parityWord D N x₀) hlen0 hodd hN1 j
          have hpw_j := parityWord_T_D_carrySum N r hD (rot j (parityWord D N x₀))
            (by rw [rot_length, hlen0]) (by rw [rot_oddCount, hodd]) hN1
          dsimp only [D] at hiter_j hpw_j ⊢
          conv_lhs => rw [hx0_eq, hiter_j, hpw_j]
        rw [← hkx, hpw_rot k, rot_oddCount, hodd]
      set Γ_pos := (Finset.range N).image (fun j => T_d_iter 1 j y)
      refine ⟨Γ_pos, ⟨y, hy_pos, hy_per, hy_min, hy_odd, rfl, ?_⟩, ?_⟩
      · intro z hz
        rcases Finset.mem_image.mp hz with ⟨j, hj, rfl⟩
        have hDz_mem : D * T_d_iter 1 j y ∈ Γ := by
          rw [hΓ_from_Dy]
          exact Finset.mem_image.mpr ⟨j, hj, hscale_iter j y⟩
        have hDz_pos := hΓ_pos _ hDz_mem
        nlinarith
      · rw [hΓ_from_Dy]
        ext z
        simp only [Γ_pos, Finset.mem_image]
        constructor
        · rintro ⟨j, hj, rfl⟩
          exact ⟨T_d_iter 1 j y, ⟨j, hj, rfl⟩, (hscale_iter j y).symm⟩
        · rintro ⟨u, ⟨j, hj, rfl⟩, rfl⟩
          exact ⟨j, hj, hscale_iter j y⟩
    · rintro ⟨Γ_pos, hΓ_pos, rfl⟩
      rcases hΓ_pos with ⟨y, hy_pos, _, _, _, hΓ_pos_eq, _⟩
      have hy_mem : y ∈ Γ_pos := by
        rw [hΓ_pos_eq]
        exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
      exact ⟨D * y, Finset.mem_image_of_mem _ hy_mem, dvd_mul_right D y⟩
  refine ⟨hiff, ?_⟩
  intro Γ hΓ hnot x hxΓ
  have hndvd : ¬ (D ∣ x) := fun hdvd => hnot ((hiff Γ hΓ).mp ⟨x, hxΓ, hdvd⟩)
  have hx_pos : 1 ≤ x := by
    rcases hΓ with ⟨_, _, _, _, _, _, hpos⟩
    exact hpos x hxΓ
  have hndvd_nat : ¬ (D.toNat ∣ x.toNat) := by
    intro hdvd
    apply hndvd
    rcases hdvd with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have h1 : (x.toNat : ℤ) = x := Int.toNat_of_nonneg (by omega)
    have h2 : (D.toNat : ℤ) = D := Int.toNat_of_nonneg hD_pos.le
    rw [← h1, ← h2, hq]
    push_cast; rfl
  have hprime_toNat : Nat.Prime D.toNat := by rwa [← hD_nat]
  have hcop_nat : Nat.Coprime x.toNat D.toNat :=
    (hprime_toNat.coprime_iff_not_dvd.mpr hndvd_nat).symm
  have hgcd_eq : Int.gcd x D = Nat.gcd x.toNat D.toNat := by
    have hx_abs : x.natAbs = x.toNat := by omega
    have hD_abs : D.natAbs = D.toNat := by omega
    unfold Int.gcd
    rw [hx_abs, hD_abs]
  rw [hgcd_eq]
  exact hcop_nat

/-- Proposition 1.3(ii) exact counting bridge: when `D = 2^N - 3^r` is prime,
scaling `T_+`-cycles by `D` embeds them into the `T_D`-cycles, so `K(N, r) ≤ K_D(N, r)`
and the number of `D`-coprime primitive `(N, r)`-cycles of `T_D` equals `K_D(N, r) - K(N, r)`. -/
theorem theorem_1_4_prime_coprime_count (N r : ℕ) (hr : 1 ≤ r) (hN : r < N)
    (hD : (3 : ℤ) ^ r < (2 : ℤ) ^ N)
    (hD_prime : Nat.Prime (2 ^ N - 3 ^ r)) :
    let D : ℤ := (2 : ℤ) ^ N - (3 : ℤ) ^ r
    K_collatz N r ≤ K_d D N r ∧
    Set.ncard {Γ : Finset ℤ | PrimitiveCycle D N r Γ ∧ ∀ x ∈ Γ, Int.gcd x D = 1} =
      K_d D N r - K_collatz N r := by
  intro D
  have hN1 : 1 ≤ N := by omega
  have hD_pos : 0 < D := sub_pos.mpr hD
  have hD_odd : D % 2 = 1 := by
    have h2N : (2 : ℤ) ∣ (2 : ℤ) ^ N := dvd_pow_self 2 (by omega)
    have h3odd : (3 : ℤ) ^ r % 2 = 1 := three_pow_mod_two r
    rcases h2N with ⟨m, hm⟩
    dsimp only [D]; rw [hm]; omega
  have hscale_step : ∀ y : ℤ, T_d D (D * y) = D * T_d 1 y := by
    intro y
    have hmod_eq : (D * y) % 2 = y % 2 := by
      rw [Int.mul_emod, hD_odd, one_mul, Int.emod_emod]
    have hy_mod : y % 2 = 0 ∨ y % 2 = 1 := by omega
    rcases hy_mod with hy0 | hy1
    · have h1 := two_mul_T_d_even D (D * y) (by omega)
      have h2 := two_mul_T_d_even 1 y hy0
      have h2' : 2 * (D * T_d 1 y) = D * y := by
        calc 2 * (D * T_d 1 y) = D * (2 * T_d 1 y) := by ring
        _ = D * y := by rw [h2]
      linarith only [h1, h2']
    · have h1 := two_mul_T_d_odd D (D * y) hD_odd (by omega)
      have h2 := two_mul_T_d_odd 1 y (by decide) hy1
      have h2' : 2 * (D * T_d 1 y) = 3 * (D * y) + D := by
        calc 2 * (D * T_d 1 y) = D * (2 * T_d 1 y) := by ring
        _ = D * (3 * y + 1) := by rw [h2]
        _ = 3 * (D * y) + D := by ring
      linarith only [h1, h2']
  have hscale_iter : ∀ (t : ℕ) (y : ℤ), T_d_iter D t (D * y) = D * T_d_iter 1 t y := by
    intro t y
    induction t with
    | zero => rfl
    | succ t ih => rw [T_d_iter_succ, T_d_iter_succ, ih, hscale_step]
  have hscale_pw : ∀ (t : ℕ) (y : ℤ), parityWord D t (D * y) = parityWord 1 t y := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro y
      have hmod_eq : (D * y) % 2 = y % 2 := by
        rw [Int.mul_emod, hD_odd, one_mul, Int.emod_emod]
      simp only [parityWord, hmod_eq, hscale_step, ih]
  set S_D : Set (Finset ℤ) := {Γ | PrimitiveCycle D N r Γ}
  set S_1 : Set (Finset ℤ) := {Γ | PrimitiveCycle 1 N r Γ}
  let scale : Finset ℤ → Finset ℤ := fun Γ => Γ.image (fun y => D * y)
  have hS_D_fin : S_D.Finite := by
    have hsub : S_D ⊆ (((PrimWnr N r).image (carryCycle N)) : Set (Finset ℤ)) := by
      intro Γ hΓ
      rcases (theorem_1_4_exact_count N r hr hN hD).2.1 Γ hΓ with ⟨w, hw, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hw)
    exact (Finset.finite_toSet _).subset hsub
  have hscale_maps : scale '' S_1 ⊆ S_D := by
    rintro _ ⟨Γ_pos, ⟨y₀, hy₀_pos, hper, hmin, hodd, hΓ_eq, hΓ_pos⟩, rfl⟩
    refine ⟨D * y₀, by nlinarith, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hscale_iter, hper]
    · intro p hp1 hplt hEq
      rw [hscale_iter] at hEq
      exact hmin p hp1 hplt (mul_left_cancel₀ hD_pos.ne' hEq)
    · rw [hscale_pw]; exact hodd
    · rw [hΓ_eq]
      ext z
      simp only [scale, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨u, ⟨j, hj, rfl⟩, rfl⟩; exact ⟨j, hj, hscale_iter j y₀⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨T_d_iter 1 j y₀, ⟨j, hj, rfl⟩, (hscale_iter j y₀).symm⟩
    · intro z hz
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      have := hΓ_pos y hy; nlinarith
  have hscale_inj : Function.Injective scale := by
    intro Γ₁ Γ₂ hEq
    ext y
    have hmem : D * y ∈ scale Γ₁ ↔ D * y ∈ scale Γ₂ := by rw [hEq]
    simp only [scale, Finset.mem_image] at hmem
    constructor
    · intro hy1
      rcases hmem.mp ⟨y, hy1, rfl⟩ with ⟨z, hz, hzy⟩
      rwa [mul_left_cancel₀ hD_pos.ne' hzy] at hz
    · intro hy2
      rcases hmem.mpr ⟨y, hy2, rfl⟩ with ⟨z, hz, hzy⟩
      rwa [mul_left_cancel₀ hD_pos.ne' hzy] at hz
  have hncard_img : (scale '' S_1).ncard = K_collatz N r := by
    rw [Set.ncard_image_of_injective _ hscale_inj]
    rfl
  have hle : K_collatz N r ≤ K_d D N r := by
    rw [← hncard_img]
    exact Set.ncard_le_ncard hscale_maps hS_D_fin
  have hcop_eq : {Γ : Finset ℤ | PrimitiveCycle D N r Γ ∧ ∀ x ∈ Γ, Int.gcd x D = 1} =
      S_D \ (scale '' S_1) := by
    have hpc := theorem_1_4_prime_coprime N r hr hN hD hD_prime
    ext Γ
    simp only [Set.mem_setOf_eq, Set.mem_diff, Set.mem_image, S_D, S_1, scale]
    constructor
    · rintro ⟨hΓ, hcop⟩
      refine ⟨hΓ, ?_⟩
      rintro ⟨Γ_pos, hΓ_pos, hEq⟩
      rcases (hpc.1 Γ hΓ).mpr ⟨Γ_pos, hΓ_pos, hEq.symm⟩ with ⟨x, hx, hdvd⟩
      have hgcd := hcop x hx
      have hdvd_nat : D.natAbs ∣ Int.gcd x D := Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hdvd) (dvd_refl _)
      rw [hgcd] at hdvd_nat
      have hD_two : 2 ≤ D.natAbs := by
        have hp2 := hD_prime.two_le
        have hlt : 3 ^ r < 2 ^ N := by exact_mod_cast hD
        have hcast : ((2 ^ N - 3 ^ r : ℕ) : ℤ) = D := by
          dsimp only [D]; rw [Nat.cast_sub hlt.le]; push_cast; rfl
        omega
      have := Nat.le_of_dvd (by decide) hdvd_nat
      omega
    · rintro ⟨hΓ, hnot⟩
      refine ⟨hΓ, hpc.2 Γ hΓ ?_⟩
      rintro ⟨Γ_pos, hΓ_pos, hEq⟩
      exact hnot ⟨Γ_pos, hΓ_pos, hEq.symm⟩
  refine ⟨hle, ?_⟩
  rw [hcop_eq, Set.ncard_diff hscale_maps (hS_D_fin.subset hscale_maps), hncard_img]
  rfl

/-! ### Robbins Binomial Two-Sided Bounds, Critical-Band Asymptotic, and Covariant Barrier -/

/-- Exact two-sided Robbins binomial bounds for all `1 ≤ r < N` with `p = r / N`:
`exp(1/(12N+1) - 1/(12r) - 1/(12(N-r))) / √(2π N p(1-p)) * 2^{H_2(p) N} < choose N r <
 exp(1/(12N) - 1/(12r+1) - 1/(12(N-r)+1)) / √(2π N p(1-p)) * 2^{H_2(p) N}`. -/
theorem robbins_choose_bounds (N r : ℕ) (hr1 : 1 ≤ r) (hrN : r < N) :
    let p : ℝ := (r : ℝ) / (N : ℝ)
    Real.exp (1 / (12 * (N : ℝ) + 1) - 1 / (12 * (r : ℝ)) - 1 / (12 * ((N - r : ℕ) : ℝ))) /
        Real.sqrt (2 * Real.pi * (N : ℝ) * p * (1 - p)) * (2 : ℝ) ^ (H2 p * (N : ℝ)) <
      (Nat.choose N r : ℝ) ∧
    (Nat.choose N r : ℝ) <
      Real.exp (1 / (12 * (N : ℝ)) - 1 / (12 * (r : ℝ) + 1) - 1 / (12 * ((N - r : ℕ) : ℝ) + 1)) /
        Real.sqrt (2 * Real.pi * (N : ℝ) * p * (1 - p)) * (2 : ℝ) ^ (H2 p * (N : ℝ)) := by
  intro p
  have hN1 : 1 ≤ N := by omega
  have hNr1 : 1 ≤ N - r := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hNrpos : (0 : ℝ) < ((N - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - r)
  have hp_pos : 0 < p := div_pos hrpos hNpos
  have h1mp_eq : 1 - p = ((N - r : ℕ) : ℝ) / (N : ℝ) := by
    dsimp only [p]; rw [Nat.cast_sub hrN.le]; field_simp [hNpos.ne']
  have h1mp_pos : 0 < 1 - p := by rw [h1mp_eq]; exact div_pos hNrpos hNpos
  have hch_eq : (Nat.choose N r : ℝ) =
      (N.factorial : ℝ) / ((r.factorial : ℝ) * ((N - r).factorial : ℝ)) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial hrN.le
    have hR : ((Nat.choose N r * r.factorial * (N - r).factorial : ℕ) : ℝ) = (N.factorial : ℝ) := by
      exact_mod_cast hnat
    push_cast at hR
    have hden : (r.factorial : ℝ) * ((N - r).factorial : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff hden]; linarith
  have hRN := robbins_factorial_bounds N hN1
  have hRr := robbins_factorial_bounds r hr1
  have hRNr := robbins_factorial_bounds (N - r) hNr1
  -- Key algebraic cancellation:
  -- `(√(2πN) (N/e)^N) / (√(2πr) (r/e)^r * √(2π(N-r)) ((N-r)/e)^(N-r)) = 2^{H_2(p) N} / √(2π N p(1-p))`
  have hsqrt_cancel :
      Real.sqrt (2 * Real.pi * (N : ℝ)) /
        (Real.sqrt (2 * Real.pi * (r : ℝ)) * Real.sqrt (2 * Real.pi * ((N - r : ℕ) : ℝ))) =
      1 / Real.sqrt (2 * Real.pi * (N : ℝ) * p * (1 - p)) := by
    have hpi := Real.pi_pos
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_div (by positivity)]
    have harg : (2 * Real.pi * (N : ℝ)) / (2 * Real.pi * (r : ℝ) * (2 * Real.pi * ((N - r : ℕ) : ℝ))) =
        1 / (2 * Real.pi * (N : ℝ) * p * (1 - p)) := by
      rw [h1mp_eq]; dsimp only [p]
      field_simp [hpi.ne', hNpos.ne', hrpos.ne', hNrpos.ne']; ring
    rw [harg, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hpow_cancel :
      ((N : ℝ) / Real.exp 1) ^ N /
        (((r : ℝ) / Real.exp 1) ^ r * (((N - r : ℕ) : ℝ) / Real.exp 1) ^ (N - r)) =
      (2 : ℝ) ^ (H2 p * (N : ℝ)) := by
    have hlhs_pos : 0 < ((N : ℝ) / Real.exp 1) ^ N /
        (((r : ℝ) / Real.exp 1) ^ r * (((N - r : ℕ) : ℝ) / Real.exp 1) ^ (N - r)) := by positivity
    have hrhs_pos : 0 < (2 : ℝ) ^ (H2 p * (N : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    apply Real.log_injOn_pos hlhs_pos hrhs_pos
    rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow,
        Real.log_div hNpos.ne' (Real.exp_pos 1).ne',
        Real.log_div hrpos.ne' (Real.exp_pos 1).ne',
        Real.log_div hNrpos.ne' (Real.exp_pos 1).ne',
        Real.log_exp, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    unfold H2 Real.logb
    rw [h1mp_eq]
    have hlogp : Real.log p = Real.log (r : ℝ) - Real.log (N : ℝ) := Real.log_div hrpos.ne' hNpos.ne'
    have hlog1mp : Real.log (((N - r : ℕ) : ℝ) / (N : ℝ)) =
        Real.log ((N - r : ℕ) : ℝ) - Real.log (N : ℝ) := Real.log_div hNrpos.ne' hNpos.ne'
    rw [hlogp, hlog1mp]
    have hl2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    have hsub : ((N - r : ℕ) : ℝ) = (N : ℝ) - (r : ℝ) := Nat.cast_sub hrN.le
    dsimp only [p]
    rw [hsub]
    field_simp [hl2, hNpos.ne']
    ring
  rw [hch_eq]
  constructor
  · have hden_lt : (r.factorial : ℝ) * ((N - r).factorial : ℝ) <
        (Real.sqrt (2 * Real.pi * (r : ℝ)) * ((r : ℝ) / Real.exp 1) ^ r *
          Real.exp (1 / (12 * (r : ℝ)))) *
        (Real.sqrt (2 * Real.pi * ((N - r : ℕ) : ℝ)) * (((N - r : ℕ) : ℝ) / Real.exp 1) ^ (N - r) *
          Real.exp (1 / (12 * ((N - r : ℕ) : ℝ)))) :=
      mul_lt_mul'' hRr.2 hRNr.2 (by positivity) (by positivity)
    have hlt :
        (Real.sqrt (2 * Real.pi * (N : ℝ)) * ((N : ℝ) / Real.exp 1) ^ N *
          Real.exp (1 / (12 * (N : ℝ) + 1))) /
        ((Real.sqrt (2 * Real.pi * (r : ℝ)) * ((r : ℝ) / Real.exp 1) ^ r *
          Real.exp (1 / (12 * (r : ℝ)))) *
        (Real.sqrt (2 * Real.pi * ((N - r : ℕ) : ℝ)) * (((N - r : ℕ) : ℝ) / Real.exp 1) ^ (N - r) *
          Real.exp (1 / (12 * ((N - r : ℕ) : ℝ))))) <
        (N.factorial : ℝ) / ((r.factorial : ℝ) * ((N - r).factorial : ℝ)) :=
      lt_trans
        (div_lt_div_of_pos_right hRN.1 (by positivity))
        (div_lt_div_of_pos_left (by positivity) (by positivity) hden_lt)
    refine lt_of_eq_of_lt ?_ hlt
    have hexp_eq : Real.exp (1 / (12 * (N : ℝ) + 1) - 1 / (12 * (r : ℝ)) - 1 / (12 * ((N - r : ℕ) : ℝ))) =
        Real.exp (1 / (12 * (N : ℝ) + 1)) /
          (Real.exp (1 / (12 * (r : ℝ))) * Real.exp (1 / (12 * ((N - r : ℕ) : ℝ)))) := by
      rw [← Real.exp_add, ← Real.exp_sub]; congr 1; ring
    rw [hexp_eq, show Real.exp (1 / (12 * (N : ℝ) + 1)) /
          (Real.exp (1 / (12 * (r : ℝ))) * Real.exp (1 / (12 * ((N - r : ℕ) : ℝ)))) /
          Real.sqrt (2 * Real.pi * (N : ℝ) * p * (1 - p)) =
        Real.exp (1 / (12 * (N : ℝ) + 1)) /
          (Real.exp (1 / (12 * (r : ℝ))) * Real.exp (1 / (12 * ((N - r : ℕ) : ℝ)))) *
          (1 / Real.sqrt (2 * Real.pi * (N : ℝ) * p * (1 - p))) by ring,
        ← hsqrt_cancel, ← hpow_cancel]
    ring
  · have hden_gt :
        (Real.sqrt (2 * Real.pi * (r : ℝ)) * ((r : ℝ) / Real.exp 1) ^ r *
          Real.exp (1 / (12 * (r : ℝ) + 1))) *
        (Real.sqrt (2 * Real.pi * ((N - r : ℕ) : ℝ)) * (((N - r : ℕ) : ℝ) / Real.exp 1) ^ (N - r) *
          Real.exp (1 / (12 * ((N - r : ℕ) : ℝ) + 1))) <
        (r.factorial : ℝ) * ((N - r).factorial : ℝ) :=
      mul_lt_mul'' hRr.1 hRNr.1 (by positivity) (by positivity)
    have hlt :
        (N.factorial : ℝ) / ((r.factorial : ℝ) * ((N - r).factorial : ℝ)) <
        (Real.sqrt (2 * Real.pi * (N : ℝ)) * ((N : ℝ) / Real.exp 1) ^ N *
          Real.exp (1 / (12 * (N : ℝ)))) /
        ((Real.sqrt (2 * Real.pi * (r : ℝ)) * ((r : ℝ) / Real.exp 1) ^ r *
          Real.exp (1 / (12 * (r : ℝ) + 1))) *
        (Real.sqrt (2 * Real.pi * ((N - r : ℕ) : ℝ)) * (((N - r : ℕ) : ℝ) / Real.exp 1) ^ (N - r) *
          Real.exp (1 / (12 * ((N - r : ℕ) : ℝ) + 1)))) :=
      lt_trans
        (div_lt_div_of_pos_left (by positivity) (by positivity) hden_gt)
        (div_lt_div_of_pos_right hRN.2 (by positivity))
    refine lt_of_lt_of_eq hlt ?_
    have hexp_eq : Real.exp (1 / (12 * (N : ℝ)) - 1 / (12 * (r : ℝ) + 1) - 1 / (12 * ((N - r : ℕ) : ℝ) + 1)) =
        Real.exp (1 / (12 * (N : ℝ))) /
          (Real.exp (1 / (12 * (r : ℝ) + 1)) * Real.exp (1 / (12 * ((N - r : ℕ) : ℝ) + 1))) := by
      rw [← Real.exp_add, ← Real.exp_sub]; congr 1; ring
    rw [hexp_eq, show Real.exp (1 / (12 * (N : ℝ))) /
          (Real.exp (1 / (12 * (r : ℝ) + 1)) * Real.exp (1 / (12 * ((N - r : ℕ) : ℝ) + 1))) /
          Real.sqrt (2 * Real.pi * (N : ℝ) * p * (1 - p)) =
        Real.exp (1 / (12 * (N : ℝ))) /
          (Real.exp (1 / (12 * (r : ℝ) + 1)) * Real.exp (1 / (12 * ((N - r : ℕ) : ℝ) + 1))) *
          (1 / Real.sqrt (2 * Real.pi * (N : ℝ) * p * (1 - p))) by ring,
        ← hsqrt_cancel, ← hpow_cancel]
    ring

/-- Derivative of binary entropy `H_2(p)` on `(0, 1)` is `log_2((1 - p) / p)`. -/
theorem hasDerivAt_H2 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt H2 (Real.logb 2 ((1 - p) / p)) p := by
  have h1mp : 0 < 1 - p := sub_pos.mpr hp1
  have hl2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hd1 : HasDerivAt (fun x => -x * Real.log x) (-(Real.log p + 1)) p := by
    have h := (hasDerivAt_id p).neg.mul (Real.hasDerivAt_log hp0.ne')
    convert h using 1; field_simp [hp0.ne']; ring
  have hd2 : HasDerivAt (fun x => -(1 - x) * Real.log (1 - x)) (Real.log (1 - p) + 1) p := by
    have h1 : HasDerivAt (fun x => -(1 - x)) 1 p := by
      simpa using ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).neg
    have h2 : HasDerivAt (fun x => Real.log (1 - x)) (-1 / (1 - p)) p := by
      simpa [neg_div] using ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).log h1mp.ne'
    convert h1.mul h2 using 1
    rw [one_mul, neg_mul, neg_div, mul_neg, mul_div_cancel₀ _ h1mp.ne', neg_neg]
  have hsum : HasDerivAt (fun x => (-x * Real.log x + -(1 - x) * Real.log (1 - x)) / Real.log 2)
      ((-(Real.log p + 1) + (Real.log (1 - p) + 1)) / Real.log 2) p :=
    (hd1.add hd2).div_const (Real.log 2)
  have heq_fn : H2 = fun x => (-x * Real.log x + -(1 - x) * Real.log (1 - x)) / Real.log 2 := by
    ext x; unfold H2 Real.logb; ring
  rw [heq_fn]
  convert hsum using 1
  unfold Real.logb
  rw [Real.log_div h1mp.ne' hp0.ne']
  ring

/-- `H_2` is strictly decreasing on `[1/2, 1)` (used in Theorem 1.3(ii)). -/
theorem strictAntiOn_H2_half_one : StrictAntiOn H2 (Set.Ico (1 / 2 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ico (1 / 2) 1)
  · intro p hp
    exact (hasDerivAt_H2 (by linarith [hp.1]) hp.2).continuousAt.continuousWithinAt
  · intro p hp
    rw [interior_Ico] at hp
    rw [(hasDerivAt_H2 (by linarith [hp.1]) hp.2).deriv]
    unfold Real.logb
    have hlt1 : (1 - p) / p < 1 := by
      rw [div_lt_one (by linarith [hp.1])]; linarith [hp.1]
    exact div_neg_of_neg_of_pos (Real.log_neg (div_pos (sub_pos.mpr hp.2) (by linarith [hp.1])) hlt1)
      (Real.log_pos (by norm_num))

/-- `H_2` is `2`-Lipschitz on `[1/2, 7/10]`. -/
theorem H2_lipschitz_on_half_7_10 {p q : ℝ}
    (hp : p ∈ Set.Icc (1 / 2 : ℝ) (7 / 10)) (hq : q ∈ Set.Icc (1 / 2 : ℝ) (7 / 10)) :
    |H2 p - H2 q| ≤ 2 * |p - q| := by
  by_cases heq : p = q
  · subst heq; simp
  · have hbound : ∀ a b : ℝ, a ∈ Set.Icc (1 / 2 : ℝ) (7 / 10) → b ∈ Set.Icc (1 / 2 : ℝ) (7 / 10) →
        a < b → |H2 b - H2 a| ≤ 2 * (b - a) := by
      intro a b ha hb hab
      have hcont : ContinuousOn H2 (Set.Icc a b) := fun x hx =>
        (hasDerivAt_H2 (by linarith [ha.1, hx.1]) (by linarith [hb.2, hx.2])).continuousAt.continuousWithinAt
      have hdiff : ∀ x ∈ Set.Ioo a b, HasDerivAt H2 (Real.logb 2 ((1 - x) / x)) x := fun x hx =>
        hasDerivAt_H2 (by linarith [ha.1, hx.1]) (by linarith [hb.2, hx.2])
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope H2 _ hab hcont hdiff
      have hsub : H2 b - H2 a = Real.logb 2 ((1 - c) / c) * (b - a) := by
        rw [hslope]; field_simp [(sub_pos.mpr hab).ne']
      rw [hsub, abs_mul, abs_of_pos (sub_pos.mpr hab)]
      refine mul_le_mul_of_nonneg_right ?_ (sub_pos.mpr hab).le
      have hc_lo : (1 / 2 : ℝ) < c := lt_of_le_of_lt ha.1 hc.1
      have hc_hi : c < (7 / 10 : ℝ) := lt_of_lt_of_le hc.2 hb.2
      have hfrac_le : (1 - c) / c ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hfrac_ge : (1 / 4 : ℝ) ≤ (1 - c) / c := by
        rw [le_div_iff₀ (by linarith)]; linarith
      have hlog_le0 : Real.logb 2 ((1 - c) / c) ≤ 0 := by
        unfold Real.logb
        exact div_nonpos_of_nonpos_of_nonneg
          (Real.log_nonpos (div_pos (by linarith) (by linarith)).le hfrac_le)
          (Real.log_pos (by norm_num)).le
      have hlog_ge : (-2 : ℝ) ≤ Real.logb 2 ((1 - c) / c) := by
        have h14 : Real.logb 2 (1 / 4 : ℝ) = -2 := by
          rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-(2 : ℝ)) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
        rw [← h14]
        exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hfrac_ge
      rw [abs_le]; exact ⟨hlog_ge, by linarith⟩
    rcases lt_or_gt_of_ne heq with hlt | hgt
    · rw [abs_sub_comm (H2 p), abs_sub_comm p, abs_of_pos (sub_pos.mpr hlt)]
      exact hbound p q hp hq hlt
    · rw [abs_of_pos (sub_pos.mpr hgt)]
      exact hbound q p hq hp hgt

/-- Non-primitive word cap: `|(PrimWnr N r).card - Nat.choose N r| ≤ N * 2^(N / 2)` for `1 ≤ N`. -/
theorem card_primWnr_sub_choose_le (N r : ℕ) (hN : 1 ≤ N) :
    ((Nat.choose N r : ℤ) - ((PrimWnr N r).card : ℤ)) ≤ (N : ℤ) * (2 : ℤ) ^ (N / 2) ∧
    ((PrimWnr N r).card : ℕ) ≤ Nat.choose N r := by
  have hle : (PrimWnr N r).card ≤ Nat.choose N r := by
    rw [← card_Wnr N r]; exact Finset.card_le_card (Finset.filter_subset _ _)
  refine ⟨?_, hle⟩
  have hmob := card_primWnr_moebius N r hN
  have h1mem : 1 ∈ (Nat.gcd N r).divisors :=
    Nat.mem_divisors.mpr ⟨one_dvd _, Nat.ne_of_gt (Nat.gcd_pos_of_pos_left r (by omega))⟩
  have hsplit : ∑ k ∈ (Nat.gcd N r).divisors, μ k * (Nat.choose (N / k) (r / k) : ℤ) =
      (Nat.choose N r : ℤ) +
      ∑ k ∈ (Nat.gcd N r).divisors.erase 1, μ k * (Nat.choose (N / k) (r / k) : ℤ) := by
    rw [← Finset.add_sum_erase _ _ h1mem]
    simp
  rw [hsplit] at hmob
  have hdiff_eq : (Nat.choose N r : ℤ) - ((PrimWnr N r).card : ℤ) =
      -(∑ k ∈ (Nat.gcd N r).divisors.erase 1, μ k * (Nat.choose (N / k) (r / k) : ℤ)) := by linarith
  rw [hdiff_eq]
  have hterm : ∀ k ∈ (Nat.gcd N r).divisors.erase 1,
      -(μ k * (Nat.choose (N / k) (r / k) : ℤ)) ≤ (2 : ℤ) ^ (N / 2) := by
    intro k hk
    have hk_ne1 : k ≠ 1 := (Finset.mem_erase.mp hk).1
    have hkdvd : k ∣ Nat.gcd N r := (Nat.mem_divisors.mp (Finset.mem_erase.mp hk).2).1
    have hk_pos : 1 ≤ k := Nat.pos_of_dvd_of_pos hkdvd (Nat.gcd_pos_of_pos_left r (by omega))
    have hk2 : 2 ≤ k := by omega
    have hNk : N / k ≤ N / 2 := Nat.div_le_div_left hk2 (by decide)
    have hch_le : Nat.choose (N / k) (r / k) ≤ 2 ^ (N / 2) := by
      have hch_pow : Nat.choose (N / k) (r / k) ≤ 2 ^ (N / k) := by
        by_cases hle_rk : r / k ≤ N / k
        · exact le_trans (Finset.single_le_sum (f := fun j => Nat.choose (N / k) j)
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hle_rk)))
            (Nat.sum_range_choose (N / k)).le
        · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
      exact le_trans hch_pow (Nat.pow_le_pow_right (by decide) hNk)
    have hμ_ge : (-1 : ℤ) ≤ μ k := by
      by_cases hsf : Squarefree k
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
        rcases neg_one_pow_eq_or ℤ (Ω k) with h | h
        · rw [h]; decide
        · rw [h]
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; norm_num
    have hchZ : (0 : ℤ) ≤ (Nat.choose (N / k) (r / k) : ℤ) := Nat.cast_nonneg _
    have h1 : -(μ k * (Nat.choose (N / k) (r / k) : ℤ)) ≤ (Nat.choose (N / k) (r / k) : ℤ) := by
      nlinarith
    exact le_trans h1 (by exact_mod_cast hch_le)
  -- Actually handle `r > N` cleanly too in `hterm`: `Nat.choose m j ≤ 2^m` holds for ALL `m, j`!
  have hdiv_card : ((Nat.gcd N r).divisors.erase 1).card ≤ N := by
    have hsub : (Nat.gcd N r).divisors.erase 1 ⊆ Finset.Icc 1 N := by
      intro k hk
      have hkdvd := (Nat.mem_divisors.mp (Finset.mem_erase.mp hk).2).1
      have hN_dvd : k ∣ N := dvd_trans hkdvd (Nat.gcd_dvd_left N r)
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hN_dvd (by omega), Nat.le_of_dvd (by omega) hN_dvd⟩
    calc
      ((Nat.gcd N r).divisors.erase 1).card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hsub
      _ = N := by rw [Nat.card_Icc]; omega
  rw [← Finset.sum_neg_distrib]
  calc
    ∑ k ∈ (Nat.gcd N r).divisors.erase 1, -(μ k * (Nat.choose (N / k) (r / k) : ℤ))
        ≤ ∑ _k ∈ (Nat.gcd N r).divisors.erase 1, (2 : ℤ) ^ (N / 2) := Finset.sum_le_sum hterm
    _ = (((Nat.gcd N r).divisors.erase 1).card : ℤ) * (2 : ℤ) ^ (N / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℤ) * (2 : ℤ) ^ (N / 2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hdiv_card) (by positivity)

/-- Theorem 1.4(i) critical-band Stirling asymptotic:
Along any `(N, r)` with `|r - α N| ≤ B` and `D = 2^N - 3^r > 0` (`D Λ = 2^N`),
`K_D(N, r) = Θ((D Λ)^{H_2(α)} / (log_2(D Λ))^{3/2})`. -/
theorem theorem_1_4_stirling_asymptotic (B : ℝ) (_hB : 0 ≤ B) :
    ∃ N₀ : ℕ, ∀ N r : ℕ, N₀ ≤ N → |(r : ℝ) - α * (N : ℝ)| ≤ B →
      (3 : ℤ) ^ r < (2 : ℤ) ^ N →
      let D : ℝ := (2 : ℝ) ^ N - (3 : ℝ) ^ r
      let Λ : ℝ := (2 : ℝ) ^ N / D
      let K_D : ℝ := ((PrimWnr N r).card : ℝ) / (N : ℝ)
      (1 / 4) * (2 : ℝ) ^ (-2 * B) * (D * Λ) ^ H2α / (Real.logb 2 (D * Λ)) ^ ((3 : ℝ) / 2) ≤ K_D ∧
      K_D ≤ 2 * (2 : ℝ) ^ (2 * B) * (D * Λ) ^ H2α / (Real.logb 2 (D * Λ)) ^ ((3 : ℝ) / 2) := by
  -- Choose `N₀` large enough that `B / N₀ ≤ 1/20` and `N^(3/2) * 2^(-(H2α - 1/2) N) ≤ (1/4) * 2^(-2B)`.
  have hgap : 0 < H2α - 1 / 2 := by linarith [H2α_bounds.1]
  have htend : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (2 : ℕ) * ((2 : ℝ) ^ (-(H2α - 1 / 2))) ^ N)
      Filter.atTop (nhds 0) := by
    have hlt1 : (2 : ℝ) ^ (-(H2α - 1 / 2)) < 1 := by
      rw [Real.rpow_neg (by norm_num)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hgap)
    exact tendsto_pow_const_mul_const_pow_of_lt_one 2 (Real.rpow_pos_of_pos (by norm_num) _).le hlt1
  have hpos_eps : 0 < (1 / 4 : ℝ) * (2 : ℝ) ^ (-2 * B) := by positivity
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp htend) ((1 / 4 : ℝ) * (2 : ℝ) ^ (-2 * B)) hpos_eps
  refine ⟨max (max 20 (Nat.ceil (20 * B) + 1)) N₁, ?_⟩
  intro N r hN hband hD_int D Λ K_D
  have hN20 : 20 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNB : Nat.ceil (20 * B) + 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNN1 : N₁ ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hD_pos : 0 < D := by
    dsimp only [D]; have : ((3 : ℤ) ^ r : ℝ) < ((2 : ℤ) ^ N : ℝ) := by exact_mod_cast hD_int
    push_cast at this; linarith
  have hDΛ_eq : D * Λ = (2 : ℝ) ^ N := by dsimp only [Λ]; field_simp [hD_pos.ne']
  have hlogDΛ : Real.logb 2 (D * Λ) = (N : ℝ) := by
    rw [hDΛ_eq, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hDΛ_pow : (D * Λ) ^ H2α = (2 : ℝ) ^ (H2α * (N : ℝ)) := by
    rw [hDΛ_eq, ← Real.rpow_natCast (2 : ℝ) N, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
  have hN32 : (N : ℝ) ^ ((3 : ℝ) / 2) = (N : ℝ) * Real.sqrt (N : ℝ) := by
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hNpos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  -- Check `p = r / N ∈ [1/2, 7/10]`
  set p : ℝ := (r : ℝ) / (N : ℝ)
  have hBN : B / (N : ℝ) ≤ 1 / 20 := by
    have h1 : 20 * B ≤ (N : ℝ) := by
      have hceil := Nat.le_ceil (20 * B)
      have hNge : ((Nat.ceil (20 * B) : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : Nat.ceil (20 * B) ≤ N)
      linarith
    rw [div_le_iff₀ hNpos]; linarith
  have hp_dist : |p - α| ≤ B / (N : ℝ) := by
    dsimp only [p]
    rw [show (r : ℝ) / (N : ℝ) - α = ((r : ℝ) - α * (N : ℝ)) / (N : ℝ) by field_simp [hNpos.ne']; ring,
        abs_div, abs_of_pos hNpos]
    exact div_le_div_of_nonneg_right hband hNpos.le
  have hp_mem : p ∈ Set.Icc (1 / 2 : ℝ) (7 / 10) := by
    rw [abs_le] at hp_dist
    have hα := α_bounds
    exact ⟨by linarith only [hp_dist.1, hBN, hα.1], by linarith only [hp_dist.2, hBN, hα.2]⟩
  have hα_mem : α ∈ Set.Icc (1 / 2 : ℝ) (7 / 10) :=
    ⟨by linarith only [α_bounds.1], by linarith only [α_bounds.2]⟩
  have h20R : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN20
  have hr10 : 10 ≤ r := by
    have hrN2 : (1 / 2 : ℝ) * (N : ℝ) ≤ (r : ℝ) := by
      have := (le_div_iff₀ hNpos).mp hp_mem.1; linarith only [this]
    have hr10R : (10 : ℝ) ≤ (r : ℝ) := by linarith only [hrN2, h20R]
    exact_mod_cast hr10R
  have hr1 : 1 ≤ r := by omega
  have hrN : r < N := by
    have hr_le : (r : ℝ) ≤ (7 / 10 : ℝ) * (N : ℝ) := (div_le_iff₀ hNpos).mp hp_mem.2
    have hr_lt : (r : ℝ) < (N : ℝ) := by linarith only [hr_le, h20R]
    exact_mod_cast hr_lt
  have hNr6 : 6 ≤ N - r := by
    have hr_le : (r : ℝ) ≤ (7 / 10 : ℝ) * (N : ℝ) := (div_le_iff₀ hNpos).mp hp_mem.2
    have hNrR : (6 : ℝ) ≤ ((N - r : ℕ) : ℝ) := by rw [Nat.cast_sub hrN.le]; linarith only [hr_le, h20R]
    exact_mod_cast hNrR
  -- Lipschitz bound on `H2 p`
  have hH_lip : |H2 p * (N : ℝ) - H2α * (N : ℝ)| ≤ 2 * B := by
    have h1 := H2_lipschitz_on_half_7_10 hp_mem hα_mem
    have h2 : |H2 p - H2α| * (N : ℝ) ≤ 2 * |p - α| * (N : ℝ) :=
      mul_le_mul_of_nonneg_right h1 hNpos.le
    have h3 : |p - α| * (N : ℝ) ≤ B := by
      have := mul_le_mul_of_nonneg_right hp_dist hNpos.le
      rwa [div_mul_cancel₀ _ hNpos.ne'] at this
    rw [show H2 p * (N : ℝ) - H2α * (N : ℝ) = (H2 p - H2α) * (N : ℝ) by ring,
        abs_mul, abs_of_pos hNpos]
    unfold H2α at *; linarith only [h2, h3]
  have hpow_lo : (2 : ℝ) ^ (-2 * B) * (2 : ℝ) ^ (H2α * (N : ℝ)) ≤ (2 : ℝ) ^ (H2 p * (N : ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [(abs_le.mp hH_lip).1])
  have hpow_hi : (2 : ℝ) ^ (H2 p * (N : ℝ)) ≤ (2 : ℝ) ^ (2 * B) * (2 : ℝ) ^ (H2α * (N : ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [(abs_le.mp hH_lip).2])
  -- Robbins binomial bounds
  have hRob := robbins_choose_bounds N r hr1 hrN
  have hp1p_lo : (21 / 100 : ℝ) ≤ p * (1 - p) := by
    nlinarith only [hp_mem.1, hp_mem.2]
  have hp1p_hi : p * (1 - p) ≤ 1 / 4 := by nlinarith only [sq_nonneg (p - 1 / 2)]
  have hpi_lo := Real.pi_gt_d6
  have hpi_hi := Real.pi_lt_d6
  have hsq_lo : (1 / 2 : ℝ) * Real.sqrt (N : ℝ) ≤ Real.sqrt (2 * Real.pi * (N : ℝ) * p * (1 - p)) := by
    have h1 : (1 / 4 : ℝ) * (N : ℝ) ≤ 2 * Real.pi * (N : ℝ) * p * (1 - p) := by
      have hc : (1 / 4 : ℝ) ≤ 2 * Real.pi * (p * (1 - p)) := by nlinarith only [hpi_lo, hp1p_lo]
      have hm := mul_le_mul_of_nonneg_right hc hNpos.le
      linarith only [hm]
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 4),
        show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num] at h2
    exact h2
  have hsq_hi : Real.sqrt (2 * Real.pi * (N : ℝ) * p * (1 - p)) ≤ (3 / 2 : ℝ) * Real.sqrt (N : ℝ) := by
    have h1 : 2 * Real.pi * (N : ℝ) * p * (1 - p) ≤ (9 / 4 : ℝ) * (N : ℝ) := by
      have hc : 2 * Real.pi * (p * (1 - p)) ≤ 9 / 4 := by nlinarith only [hpi_hi, hp1p_hi, Real.pi_pos]
      have hm := mul_le_mul_of_nonneg_right hc hNpos.le
      linarith only [hm]
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9 / 4),
        show Real.sqrt (9 / 4 : ℝ) = 3 / 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num] at h2
    exact h2
  have hexp_lo : (3 / 4 : ℝ) ≤ Real.exp (1 / (12 * (N : ℝ) + 1) - 1 / (12 * (r : ℝ)) - 1 / (12 * ((N - r : ℕ) : ℝ))) := by
    have hr_le : 1 / (12 * (r : ℝ)) ≤ 1 / 120 := by
      have h10 : (10 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr10
      exact one_div_le_one_div_of_le (by norm_num) (by linarith only [h10])
    have hNr_le : 1 / (12 * ((N - r : ℕ) : ℝ)) ≤ 1 / 72 := by
      have h6 : (6 : ℝ) ≤ ((N - r : ℕ) : ℝ) := by exact_mod_cast hNr6
      exact one_div_le_one_div_of_le (by norm_num) (by linarith only [h6])
    have hN_nn : (0 : ℝ) ≤ 1 / (12 * (N : ℝ) + 1) := by positivity
    have harg : -(1 / 4 : ℝ) ≤ 1 / (12 * (N : ℝ) + 1) - 1 / (12 * (r : ℝ)) - 1 / (12 * ((N - r : ℕ) : ℝ)) := by
      linarith only [hr_le, hNr_le, hN_nn]
    have h1 : 1 + (-(1 / 4 : ℝ)) ≤ Real.exp (-(1 / 4 : ℝ)) := by linarith only [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    exact le_trans (by linarith only [h1]) (Real.exp_le_exp.mpr harg)
  have hexp_hi : Real.exp (1 / (12 * (N : ℝ)) - 1 / (12 * (r : ℝ) + 1) - 1 / (12 * ((N - r : ℕ) : ℝ) + 1)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have h1 : 1 / (12 * (N : ℝ)) ≤ 1 / (12 * (r : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : r + 1 ≤ N := by omega
      have h1' : (r : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast this
      linarith only [h1']
    have h2 : (0 : ℝ) ≤ 1 / (12 * ((N - r : ℕ) : ℝ) + 1) := by positivity
    linarith only [h1, h2]
  have hch_lo : (1 / 2 : ℝ) * (2 : ℝ) ^ (-2 * B) * (2 : ℝ) ^ (H2α * (N : ℝ)) / Real.sqrt (N : ℝ) ≤
      (Nat.choose N r : ℝ) := by
    have hdiv : (1 / 2 : ℝ) / Real.sqrt (N : ℝ) ≤
        Real.exp (1 / (12 * (N : ℝ) + 1) - 1 / (12 * (r : ℝ)) - 1 / (12 * ((N - r : ℕ) : ℝ))) /
          Real.sqrt (2 * Real.pi * (N : ℝ) * p * (1 - p)) := by
      have h1 : (3 / 4 : ℝ) / ((3 / 2 : ℝ) * Real.sqrt (N : ℝ)) = (1 / 2 : ℝ) / Real.sqrt (N : ℝ) := by ring
      rw [← h1]
      have hp0 : 0 < p := by linarith only [hp_mem.1]
      have h1mp0 : 0 < 1 - p := by linarith only [hp_mem.2]
      have hrad_pos : 0 < 2 * Real.pi * (N : ℝ) * p * (1 - p) :=
        mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hNpos) hp0) h1mp0
      exact div_le_div₀ (Real.exp_nonneg _) hexp_lo (Real.sqrt_pos.mpr hrad_pos) hsq_hi
    have hmul := mul_le_mul hdiv hpow_lo (by positivity) (by positivity)
    have hrew : (1 / 2 : ℝ) / Real.sqrt (N : ℝ) * ((2 : ℝ) ^ (-2 * B) * (2 : ℝ) ^ (H2α * (N : ℝ))) =
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-2 * B) * (2 : ℝ) ^ (H2α * (N : ℝ)) / Real.sqrt (N : ℝ) := by ring
    linarith only [hRob.1, hmul, hrew]
  have hch_hi : (Nat.choose N r : ℝ) ≤
      2 * (2 : ℝ) ^ (2 * B) * (2 : ℝ) ^ (H2α * (N : ℝ)) / Real.sqrt (N : ℝ) := by
    have hdiv : Real.exp (1 / (12 * (N : ℝ)) - 1 / (12 * (r : ℝ) + 1) - 1 / (12 * ((N - r : ℕ) : ℝ) + 1)) /
          Real.sqrt (2 * Real.pi * (N : ℝ) * p * (1 - p)) ≤ 2 / Real.sqrt (N : ℝ) := by
      have h1 : (1 : ℝ) / ((1 / 2 : ℝ) * Real.sqrt (N : ℝ)) = 2 / Real.sqrt (N : ℝ) := by ring
      rw [← h1]
      exact div_le_div₀ zero_le_one hexp_hi (by positivity) hsq_lo
    have hmul := mul_le_mul hdiv hpow_hi (Real.rpow_pos_of_pos (by norm_num) _).le (by positivity)
    have hrew : 2 / Real.sqrt (N : ℝ) * ((2 : ℝ) ^ (2 * B) * (2 : ℝ) ^ (H2α * (N : ℝ))) =
        2 * (2 : ℝ) ^ (2 * B) * (2 : ℝ) ^ (H2α * (N : ℝ)) / Real.sqrt (N : ℝ) := by ring
    linarith only [hRob.2, hmul, hrew]
  -- Non-primitive error bound from `hN₁`
  have hnonprim := card_primWnr_sub_choose_le N r (by omega)
  have hnp_small : (N : ℝ) * (2 : ℝ) ^ (N / 2) ≤
      (1 / 4 : ℝ) * (2 : ℝ) ^ (-2 * B) * (2 : ℝ) ^ (H2α * (N : ℝ)) / Real.sqrt (N : ℝ) := by
    have h1 := hN₁ N hNN1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    have h2N : (2 : ℝ) ^ (N / 2) ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * (N : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) (N / 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hnat : 2 * (N / 2) ≤ N := Nat.mul_div_le N 2
      have hR : (2 : ℝ) * ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnat
      linarith only [hR]
    have hsq_le_N : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
      rw [Real.sqrt_le_left hNpos.le]; nlinarith only [h20R]
    have hpow_split : ((2 : ℝ) ^ (-(H2α - 1 / 2))) ^ N =
        (2 : ℝ) ^ ((1 / 2 : ℝ) * (N : ℝ)) / (2 : ℝ) ^ (H2α * (N : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    rw [hpow_split] at h1
    have h2 : (N : ℝ) * Real.sqrt (N : ℝ) * (2 : ℝ) ^ (N / 2) ≤
        (N : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ ((1 / 2 : ℝ) * (N : ℝ)) := by
      have ha : (N : ℝ) * Real.sqrt (N : ℝ) ≤ (N : ℝ) ^ (2 : ℕ) := by rw [sq]; nlinarith only [hsq_le_N, hNpos]
      exact mul_le_mul ha h2N (by positivity) (by positivity)
    have h3 : (N : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ ((1 / 2 : ℝ) * (N : ℝ)) <
        (1 / 4 : ℝ) * (2 : ℝ) ^ (-2 * B) * (2 : ℝ) ^ (H2α * (N : ℝ)) := by
      have hrew1 : (N : ℝ) ^ (2 : ℕ) * ((2 : ℝ) ^ ((1 / 2 : ℝ) * (N : ℝ)) / (2 : ℝ) ^ (H2α * (N : ℝ))) =
          (N : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ ((1 / 2 : ℝ) * (N : ℝ)) / (2 : ℝ) ^ (H2α * (N : ℝ)) := by ring
      have h1' : (N : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ ((1 / 2 : ℝ) * (N : ℝ)) / (2 : ℝ) ^ (H2α * (N : ℝ)) <
          (1 / 4 : ℝ) * (2 : ℝ) ^ (-2 * B) := by linarith only [h1, hrew1]
      exact (div_lt_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)).mp h1'
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hNpos)]
    have hrew2 : (N : ℝ) * (2 : ℝ) ^ (N / 2) * Real.sqrt (N : ℝ) = (N : ℝ) * Real.sqrt (N : ℝ) * (2 : ℝ) ^ (N / 2) := by ring
    linarith only [h2, h3, hrew2]
  -- Conclude upper and lower bounds on `K_D = (PrimWnr N r).card / N`
  rw [hDΛ_pow, hlogDΛ, hN32]
  constructor
  · have hnpR : (Nat.choose N r : ℝ) - ((PrimWnr N r).card : ℝ) ≤ (N : ℝ) * (2 : ℝ) ^ (N / 2) := by
      exact_mod_cast hnonprim.1
    set X : ℝ := (2 : ℝ) ^ (-2 * B) * (2 : ℝ) ^ (H2α * (N : ℝ)) / Real.sqrt (N : ℝ)
    have hch_lo' : (1 / 2 : ℝ) * X ≤ (Nat.choose N r : ℝ) := by
      dsimp only [X]; convert hch_lo using 1; ring
    have hnp_small' : (N : ℝ) * (2 : ℝ) ^ (N / 2) ≤ (1 / 4 : ℝ) * X := by
      dsimp only [X]; convert hnp_small using 1; ring
    have hprim_lo : (1 / 4 : ℝ) * (2 : ℝ) ^ (-2 * B) * (2 : ℝ) ^ (H2α * (N : ℝ)) / Real.sqrt (N : ℝ) ≤
        ((PrimWnr N r).card : ℝ) := by
      have hX : (1 / 4 : ℝ) * X ≤ ((PrimWnr N r).card : ℝ) := by linarith only [hch_lo', hnp_small', hnpR]
      dsimp only [X] at hX; convert hX using 1; ring
    have hdiv := div_le_div_of_nonneg_right hprim_lo hNpos.le
    dsimp only [K_D]
    have hrew : (1 / 4 : ℝ) * (2 : ℝ) ^ (-2 * B) * (2 : ℝ) ^ (H2α * (N : ℝ)) / Real.sqrt (N : ℝ) / (N : ℝ) =
        (1 / 4 : ℝ) * (2 : ℝ) ^ (-2 * B) * (2 : ℝ) ^ (H2α * (N : ℝ)) / ((N : ℝ) * Real.sqrt (N : ℝ)) := by ring
    linarith only [hdiv, hrew]
  · have hprim_hi : ((PrimWnr N r).card : ℝ) ≤ (Nat.choose N r : ℝ) := by exact_mod_cast hnonprim.2
    have hdiv := div_le_div_of_nonneg_right (le_trans hprim_hi hch_hi) hNpos.le
    dsimp only [K_D]
    have hrew : 2 * (2 : ℝ) ^ (2 * B) * (2 : ℝ) ^ (H2α * (N : ℝ)) / Real.sqrt (N : ℝ) / (N : ℝ) =
        2 * (2 : ℝ) ^ (2 * B) * (2 : ℝ) ^ (H2α * (N : ℝ)) / ((N : ℝ) * Real.sqrt (N : ℝ)) := by ring
    linarith only [hdiv, hrew]

/-- Theorem 1.4(i) non-improvability barrier: no `d`-covariant upper bound `f(d Λ)` can improve
the exponent below `H_2(α)` or the inverse-logarithmic saving beyond `(log_2(d Λ))^{-3/2}`. -/
theorem theorem_1_4_covariant_barrier :
    (∀ ε > 0, ∀ C > 0, ∃ N r : ℕ, 1 ≤ r ∧ r < N ∧ (3 : ℤ) ^ r < (2 : ℤ) ^ N ∧
      C * ((2 : ℝ) ^ N) ^ (H2α - ε) < ((PrimWnr N r).card : ℝ) / (N : ℝ)) ∧
    (∀ δ > 0, ∀ C > 0, ∃ N r : ℕ, 1 ≤ r ∧ r < N ∧ (3 : ℤ) ^ r < (2 : ℤ) ^ N ∧
      C * ((2 : ℝ) ^ N) ^ H2α / (N : ℝ) ^ ((3 : ℝ) / 2 + δ) < ((PrimWnr N r).card : ℝ) / (N : ℝ)) := by
  obtain ⟨N₀, hSt⟩ := theorem_1_4_stirling_asymptotic 1 zero_le_one
  have hfloor_spec : ∀ N : ℕ, 2 ≤ N →
      let r := Nat.floor (α * (N : ℝ))
      1 ≤ r ∧ r < N ∧ (3 : ℤ) ^ r < (2 : ℤ) ^ N ∧ |(r : ℝ) - α * (N : ℝ)| ≤ 1 := by
    intro N hN2 r
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have h1 : (1 : ℝ) ≤ α * (N : ℝ) := by
      have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      nlinarith only [hN2R, α_bounds.1]
    have hr1 : 1 ≤ r := Nat.le_floor (by simpa using h1)
    have hr_le : (r : ℝ) ≤ α * (N : ℝ) := Nat.floor_le (by positivity)
    have hr_lt : α * (N : ℝ) < (r : ℝ) + 1 := Nat.lt_floor_add_one _
    have hrN : r < N := by
      have : (r : ℝ) < (N : ℝ) := by nlinarith [α_lt_one]
      exact_mod_cast this
    have h3_le : (3 : ℤ) ^ r ≤ (2 : ℤ) ^ N := by
      have hlog : (r : ℝ) * Real.log 3 ≤ (N : ℝ) * Real.log 2 := by
        unfold α at hr_le
        have hrat := (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 3))).mp
          (show (r : ℝ) / (N : ℝ) ≤ Real.log 2 / Real.log 3 from (div_le_iff₀ hNpos).mpr (by linarith))
        have hmul := mul_le_mul_of_nonneg_right hrat hNpos.le
        have h1' : (r : ℝ) / (N : ℝ) * Real.log 3 * (N : ℝ) = (r : ℝ) * Real.log 3 := by field_simp [hNpos.ne']
        linarith only [hmul, h1']
      have hexp := Real.exp_le_exp.mpr hlog
      rw [mul_comm (r : ℝ), mul_comm (N : ℝ), ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
          ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, Real.rpow_natCast] at hexp
      exact_mod_cast hexp
    have hne : (3 : ℤ) ^ r ≠ (2 : ℤ) ^ N := by
      intro heq
      have heven : (2 : ℤ) ∣ (2 : ℤ) ^ N := dvd_pow_self 2 (by omega)
      rw [← heq] at heven
      have h3odd : (3 : ℤ) ^ r % 2 = 1 := three_pow_mod_two r
      omega
    refine ⟨hr1, hrN, lt_of_le_of_ne h3_le hne, ?_⟩
    rw [abs_le]; constructor <;> linarith
  constructor
  · intro ε hε C hC
    have htend : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (2 : ℕ) * ((2 : ℝ) ^ (-ε)) ^ N)
        Filter.atTop (nhds 0) := by
      have hlt1 : (2 : ℝ) ^ (-ε) < 1 := by
        rw [Real.rpow_neg (by norm_num)]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hε)
      exact tendsto_pow_const_mul_const_pow_of_lt_one 2 (Real.rpow_pos_of_pos (by norm_num) _).le hlt1
    have htarget : 0 < (1 / 16 : ℝ) / C := by positivity
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp htend) ((1 / 16 : ℝ) / C) htarget
    set N := max (max N₀ 2) N₁
    set r := Nat.floor (α * (N : ℝ))
    have hfl := hfloor_spec N (le_trans (le_max_right _ _) (le_max_left _ _))
    have hst := (hSt N r (le_trans (le_max_left _ _) (le_max_left _ _)) hfl.2.2.2 hfl.2.2.1).1
    have hD_pos : (0 : ℝ) < (2 : ℝ) ^ N - (3 : ℝ) ^ r := by
      have : ((3 : ℤ) ^ r : ℝ) < ((2 : ℤ) ^ N : ℝ) := by exact_mod_cast hfl.2.2.1
      push_cast at this; linarith
    have hDΛ : ((2 : ℝ) ^ N - (3 : ℝ) ^ r) * ((2 : ℝ) ^ N / ((2 : ℝ) ^ N - (3 : ℝ) ^ r)) = (2 : ℝ) ^ N := by
      field_simp [hD_pos.ne']
    simp only [hDΛ, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hst
    have h16 : (1 / 4 : ℝ) * (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 16 := by norm_num
    rw [h16] at hst
    refine ⟨N, r, hfl.1, hfl.2.1, hfl.2.2.1, lt_of_lt_of_le ?_ hst⟩
    have h1 := hN₁ N (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hN32_le : (N : ℝ) ^ ((3 : ℝ) / 2) ≤ (N : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast (N : ℝ) 2]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have hpow_rel : ((2 : ℝ) ^ N) ^ (H2α - ε) = ((2 : ℝ) ^ N) ^ H2α * ((2 : ℝ) ^ (-ε)) ^ N := by
      rw [Real.rpow_sub (by positivity), ← Real.rpow_natCast (2 : ℝ) N,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_natCast ((2 : ℝ) ^ (-ε)) N, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      congr 2; ring
    rw [hpow_rel, lt_div_iff₀ (Real.rpow_pos_of_pos hNpos _)]
    have h2 : C * ((N : ℝ) ^ (2 : ℕ) * ((2 : ℝ) ^ (-ε)) ^ N) < 1 / 16 := by
      have := (lt_div_iff₀ hC).mp h1; linarith
    have h3 : C * ((N : ℝ) ^ ((3 : ℝ) / 2) * ((2 : ℝ) ^ (-ε)) ^ N) < 1 / 16 := by
      have := mul_le_mul_of_nonneg_right hN32_le (by positivity : 0 ≤ ((2 : ℝ) ^ (-ε)) ^ N)
      have := mul_le_mul_of_nonneg_left this hC.le
      linarith
    have h4 := mul_lt_mul_of_pos_right h3 (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ N) H2α)
    linarith
  · intro δ hδ C hC
    have htend : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-δ)) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop
    have htarget : 0 < (1 / 16 : ℝ) / C := by positivity
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp htend) ((1 / 16 : ℝ) / C) htarget
    set N := max (max N₀ 2) N₁
    set r := Nat.floor (α * (N : ℝ))
    have hfl := hfloor_spec N (le_trans (le_max_right _ _) (le_max_left _ _))
    have hst := (hSt N r (le_trans (le_max_left _ _) (le_max_left _ _)) hfl.2.2.2 hfl.2.2.1).1
    have hD_pos : (0 : ℝ) < (2 : ℝ) ^ N - (3 : ℝ) ^ r := by
      have : ((3 : ℤ) ^ r : ℝ) < ((2 : ℤ) ^ N : ℝ) := by exact_mod_cast hfl.2.2.1
      push_cast at this; linarith
    have hDΛ : ((2 : ℝ) ^ N - (3 : ℝ) ^ r) * ((2 : ℝ) ^ N / ((2 : ℝ) ^ N - (3 : ℝ) ^ r)) = (2 : ℝ) ^ N := by
      field_simp [hD_pos.ne']
    simp only [hDΛ, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hst
    have h16 : (1 / 4 : ℝ) * (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 16 := by norm_num
    rw [h16] at hst
    refine ⟨N, r, hfl.1, hfl.2.1, hfl.2.2.1, lt_of_lt_of_le ?_ hst⟩
    have h1 := hN₁ N (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have h2 : C * (N : ℝ) ^ (-δ) < 1 / 16 := by
      have := (lt_div_iff₀ hC).mp h1; linarith
    have hrew : C * ((2 : ℝ) ^ N) ^ H2α / (N : ℝ) ^ ((3 : ℝ) / 2 + δ) =
        (C * (N : ℝ) ^ (-δ)) * (((2 : ℝ) ^ N) ^ H2α / (N : ℝ) ^ ((3 : ℝ) / 2)) := by
      rw [Real.rpow_add hNpos, Real.rpow_neg hNpos.le]; ring
    rw [hrew]
    have hfac_pos : 0 < ((2 : ℝ) ^ N) ^ H2α / (N : ℝ) ^ ((3 : ℝ) / 2) := by positivity
    have h3 := mul_lt_mul_of_pos_right h2 hfac_pos
    exact lt_of_lt_of_le h3 (le_of_eq (by ring))

end Paper2Formalization

