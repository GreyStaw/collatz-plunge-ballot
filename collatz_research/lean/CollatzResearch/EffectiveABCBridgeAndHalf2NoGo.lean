import CollatzResearch.Core
import CollatzResearch.AntipodalAndCyclotomicObstruction
import CollatzResearch.MultiEpochInEKTowerAndSharpCorrectionEnvelope
import CollatzResearch.Half1Reduction
import CollatzResearch.FareyTowerAndZeroRhinCycleExclusion
import CollatzResearch.FullOrbitPeakAndExactCyclotomicLTE

/-!
# Stage 3 Module 63: Effective `abc` Conditional Bridge & Half-II `abc` No-Go Theorem

Pure `Init` Lean 4 formalization (zero Mathlib, zero `sorryAx`, zero custom axioms,
zero `native_decide`, zero large enumeration) of:
1. **`S3-B2.1` (`IsPrimeSupport`, `EffectiveABC`, `effective_abc_excludes_smooth_and_powerful_cycles`)**:
   Under an explicit parameterized `EffectiveABC K d e` hypothesis on coprime `A + B = C`,
   applying it to `3^S + D = 2^k` bounds `2^(k*d) ≤ K^d * (6 * R)^(d + e)` for any prime support `R ∣ D`
   (excluding `B`-smooth denominators), and when `e < d` and `R^2 ≤ D` (covering powerful `D` and
   prime powers `p^v` with `v ≥ 2`), locks `2^(k * (d - e)) ≤ K^(2 * d) * 6^(2 * (d + e))`.
2. **`S3-B2.2` (`abc_on_3S_plus_D_unclosability_witness`)**:
   Second formal No-Go theorem: constructive Farey upper-convergent witness family of arbitrarily large `n`
   simultaneously satisfying Simons–de Weger, Eliahou 9th-power, Rhin `Log23IrrationalityMeasure A C₁`,
   full-orbit B1a compression (`n^2 < D`, `n^5 < D^2`, `n^100 < D^37`), sharp correction-term sandwich
   (`3^S - 2^S ≤ W ≤ 2^(k - S) * (3^S - 2^S)`), AND `EffectiveABC` at squarefree `rad(D) = D`
   (`2^(k * d) ≤ K^d * (6 * D)^(d + e)`).
-/

namespace CollatzResearch

/-! ## Part 1 (`S3-B2.1`): Positive Parameterized `EffectiveABC` Bridge -/

/-- `R` captures the prime support of `N`: `1 ≤ R` and every prime dividing `N` divides `R`. -/
def IsPrimeSupport (N R : Nat) : Prop :=
  1 ≤ R ∧ ∀ p : Nat, IsPrimeNat p → p ∣ N → p ∣ R

/-- Explicit pure-`Nat` effective `abc` hypothesis with multiplicative constant `K`
    and rational exponent `1 + e/d` (`C^d ≤ K^d * R^(d + e)`). -/
def EffectiveABC (K d e : Nat) : Prop :=
  1 ≤ K ∧ 1 ≤ d ∧ 1 ≤ e ∧
  ∀ A B C R : Nat, 1 ≤ A → 1 ≤ B → A + B = C →
    (∀ t : Nat, t ∣ A → t ∣ B → t = 1) →
    IsPrimeSupport (A * B * C) R →
    C ^ d ≤ K ^ d * R ^ (d + e)

private theorem least_prime_dvd_m63 :
    ∀ n : Nat, 2 ≤ n → ∃ p : Nat, IsPrimeNat p ∧ p ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    by_cases hp : ∀ d : Nat, d ∣ n → d = 1 ∨ d = n
    · exact ⟨n, ⟨hn, hp⟩, Nat.dvd_refl n⟩
    · have hex : ∃ d : Nat, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        apply Classical.byContradiction
        intro hno
        apply hp
        intro d hd
        by_cases h1 : d = 1
        · exact Or.inl h1
        · by_cases hn' : d = n
          · exact Or.inr hn'
          · exfalso; exact hno ⟨d, hd, h1, hn'⟩
      rcases hex with ⟨d, hdn, hd1, hdn'⟩
      have hd_pos : 1 ≤ d := by
        rcases hdn with ⟨q, hq⟩
        cases d with
        | zero => simp at hq; omega
        | succ _ => omega
      have hd_lt : d < n := by
        have := Nat.le_of_dvd (by omega) hdn
        omega
      obtain ⟨p, hp_prime, hpd⟩ := ih d hd_lt (by omega)
      exact ⟨p, hp_prime, Nat.dvd_trans hpd hdn⟩

private theorem prime_dvd_mul_m63 {p a b : Nat} (hp : IsPrimeNat p) (hd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : ∀ d, d ∣ p → d ∣ a → d = 1 := by
      intro d hdp hda
      rcases hp.2 d hdp with h1 | rfl
      · exact h1
      · exact absurd hda ha
    exact euclid_coprime_dvd hcop hd

private theorem prime_dvd_pow_m63 {p a : Nat} (hp : IsPrimeNat p) :
    ∀ k : Nat, p ∣ a ^ k → p ∣ a := by
  intro k
  induction k with
  | zero =>
    intro h
    rw [Nat.pow_zero] at h
    have := Nat.le_of_dvd (by decide) h
    have := hp.1
    omega
  | succ k ih =>
    intro h
    rw [Nat.pow_succ] at h
    rcases prime_dvd_mul_m63 hp h with h1 | h2
    · exact ih h1
    · exact h2

private theorem coprime_pow3_pow2_m63 (S k : Nat) :
    ∀ t : Nat, t ∣ 3 ^ S → t ∣ 2 ^ k → t = 1 := by
  intro t ht3 ht2
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · rcases ht2 with ⟨q, hq⟩
    simp only [Nat.zero_mul] at hq
    exact absurd hq (Nat.ne_of_gt (Nat.pow_pos (by decide)))
  · rcases Nat.eq_or_lt_of_le ht_pos with rfl | ht2_ge
    · rfl
    · exfalso
      obtain ⟨p, hp, hpt⟩ := least_prime_dvd_m63 t ht2_ge
      have hdiv3 := prime_dvd_pow_m63 hp S (Nat.dvd_trans hpt ht3)
      have hdiv2 := prime_dvd_pow_m63 hp k (Nat.dvd_trans hpt ht2)
      have hle3 := Nat.le_of_dvd (by decide) hdiv3
      have hle2 := Nat.le_of_dvd (by decide) hdiv2
      have := hp.1
      have hp2 : p = 2 := by omega
      subst hp2
      omega

/-- **`S3-B2.1`**: Positive parameterized conditional bridge from `EffectiveABC K d e`
    to `B`-smooth and powerful / prime-power denominator `D` exclusion. -/
theorem effective_abc_excludes_smooth_and_powerful_cycles
    {K d e : Nat} (habc : EffectiveABC K d e)
    {n k : Nat} (_hn : 1 ≤ n) (_hk : 1 ≤ k) (hcyc : iterT k n = n)
    (hS : 1 ≤ oddCount k n) :
    let S := oddCount k n
    let D := 2 ^ k - 3 ^ S
    (∀ R : Nat, IsPrimeSupport D R →
      2 ^ (k * d) ≤ K ^ d * (6 * R) ^ (d + e)) ∧
    (e < d → ∀ R : Nat, IsPrimeSupport D R → R ^ 2 ≤ D →
      2 ^ (k * (d - e)) ≤ K ^ (2 * d) * 6 ^ (2 * (d + e))) := by
  intro S D
  rcases habc with ⟨hK, hd, he, hbound⟩
  have h3lt2 := (cycle_sharp_global_upper_bound hcyc hS).1
  have h3S_pos : 1 ≤ 3 ^ S := Nat.pow_pos (by decide)
  have hD_pos : 1 ≤ D := by dsimp only [D, S] at h3lt2 ⊢; omega
  have hsum : 3 ^ S + D = 2 ^ k := by dsimp only [D, S] at h3lt2 ⊢; omega
  have hcop : ∀ t : Nat, t ∣ 3 ^ S → t ∣ D → t = 1 := by
    intro t ht3 htD
    have ht2k : t ∣ 2 ^ k := by rw [← hsum]; exact Nat.dvd_add ht3 htD
    exact coprime_pow3_pow2_m63 S k t ht3 ht2k
  have hmain : ∀ R : Nat, IsPrimeSupport D R → 2 ^ (k * d) ≤ K ^ d * (6 * R) ^ (d + e) := by
    intro R hR
    have hsupp : IsPrimeSupport (3 ^ S * D * 2 ^ k) (6 * R) := by
      refine ⟨by have := hR.1; omega, fun p hp hdiv => ?_⟩
      rcases prime_dvd_mul_m63 hp hdiv with h3D | h2k
      · rcases prime_dvd_mul_m63 hp h3D with h3S | hD
        · have hp3 : p ∣ 3 := prime_dvd_pow_m63 hp S h3S
          exact Nat.dvd_trans hp3 ⟨2 * R, by ac_rfl⟩
        · exact Nat.dvd_trans (hR.2 p hp hD) (Nat.dvd_mul_left R 6)
      · have hp2 : p ∣ 2 := prime_dvd_pow_m63 hp k h2k
        exact Nat.dvd_trans hp2 ⟨3 * R, by ac_rfl⟩
    have hres := hbound (3 ^ S) D (2 ^ k) (6 * R) h3S_pos hD_pos hsum hcop hsupp
    rwa [← Nat.pow_mul 2 k d] at hres
  refine ⟨hmain, fun hed R hR hR2 => ?_⟩
  have h1 := hmain R hR
  have hsq := Nat.pow_le_pow_left h1 2
  rw [← Nat.pow_mul 2 (k * d) 2, Nat.mul_pow (K ^ d) ((6 * R) ^ (d + e)) 2,
      ← Nat.pow_mul K d 2, ← Nat.pow_mul (6 * R) (d + e) 2,
      Nat.mul_pow 6 R ((d + e) * 2)] at hsq
  have hR_pow : R ^ ((d + e) * 2) ≤ D ^ (d + e) := by
    rw [Nat.mul_comm (d + e) 2, Nat.pow_mul R 2 (d + e)]
    exact Nat.pow_le_pow_left hR2 (d + e)
  have hD_lt_2k : D < 2 ^ k := by
    have hD_eq : D = 2 ^ k - 3 ^ S := rfl
    have h3pos : 1 ≤ 3 ^ S := h3S_pos
    omega
  have hD_pow : D ^ (d + e) ≤ (2 ^ k) ^ (d + e) :=
    Nat.pow_le_pow_left (Nat.le_of_lt hD_lt_2k) (d + e)
  rw [← Nat.pow_mul 2 k (d + e)] at hD_pow
  have h2_eq : k * d * 2 = k * (d - e) + k * (d + e) := by
    have : d * 2 = (d - e) + (d + e) := by omega
    rw [Nat.mul_assoc, this, Nat.mul_add]
  rw [h2_eq, Nat.pow_add 2 (k * (d - e)) (k * (d + e))] at hsq
  have hcomb : 2 ^ (k * (d - e)) * 2 ^ (k * (d + e)) ≤
      K ^ (2 * d) * 6 ^ (2 * (d + e)) * 2 ^ (k * (d + e)) := by
    have hK_comm : K ^ (d * 2) = K ^ (2 * d) := by rw [Nat.mul_comm d 2]
    have h6_comm : 6 ^ ((d + e) * 2) = 6 ^ (2 * (d + e)) := by rw [Nat.mul_comm (d + e) 2]
    rw [hK_comm, h6_comm] at hsq
    have hR_mul : K ^ (2 * d) * (6 ^ (2 * (d + e)) * R ^ ((d + e) * 2)) ≤
        K ^ (2 * d) * (6 ^ (2 * (d + e)) * 2 ^ (k * (d + e))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_trans hR_pow hD_pow))
    have hassoc : K ^ (2 * d) * (6 ^ (2 * (d + e)) * 2 ^ (k * (d + e))) =
        K ^ (2 * d) * 6 ^ (2 * (d + e)) * 2 ^ (k * (d + e)) := by ac_rfl
    exact Nat.le_trans hsq (by rw [← hassoc]; exact hR_mul)
  rw [Nat.mul_comm (2 ^ (k * (d - e))), Nat.mul_comm (K ^ (2 * d) * 6 ^ (2 * (d + e)))] at hcomb
  exact Nat.le_of_mul_le_mul_left hcomb (Nat.pow_pos (by decide))

/-! ## Part 2 (`S3-B2.2`): Second Formal No-Go Theorem (`abc` on `3^S + D = 2^k` Unclosability Witness) -/

private theorem pow_lt_pow_left_m63 {a b : Nat} (hlt : a < b) :
    ∀ n : Nat, 1 ≤ n → a ^ n < b ^ n := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _
    cases n with
    | zero => simpa using hlt
    | succ n' =>
      have hn := ih (by omega)
      rw [Nat.pow_succ a (n' + 1), Nat.pow_succ b (n' + 1)]
      have hpos : 0 < b ^ (n' + 1) := Nat.pow_pos (by omega)
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right a (Nat.le_of_lt hn))
        (Nat.mul_lt_mul_of_pos_left hlt hpos)

private theorem bernoulli_add_one_ge_m63 (x t : Nat) :
    x ^ t + t * x ^ (t - 1) ≤ (x + 1) ^ t := by
  cases t with
  | zero => simp
  | succ t =>
    simp only [Nat.add_sub_cancel]
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.pow_succ (x + 1) (t + 1)]
      have hmul := Nat.mul_le_mul_right (x + 1) ih
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add] at hmul
      have hx1 : x ^ (t + 1) * x = x ^ (t + 1 + 1) := (Nat.pow_succ x (t + 1)).symm
      have hx2 : (t + 1) * x ^ t * x = (t + 1) * x ^ (t + 1) := by
        rw [Nat.mul_assoc (t + 1) (x ^ t) x, ← Nat.pow_succ]
      have hx3 : x ^ (t + 1) * 1 = x ^ (t + 1) := Nat.mul_one _
      have hx4 : (t + 1) * x ^ t * 1 = (t + 1) * x ^ t := Nat.mul_one _
      rw [hx1, hx2, hx3, hx4] at hmul
      have hadd : (t + 1 + 1) * x ^ (t + 1) = x ^ (t + 1) + (t + 1) * x ^ (t + 1) := by
        rw [Nat.add_mul (t + 1) 1, Nat.one_mul, Nat.add_comm]
      omega

private theorem least_witness_nat_m63 (P : Nat → Prop) :
    (∃ t : Nat, 1 ≤ t ∧ P t) → ∃ t₀ : Nat, 1 ≤ t₀ ∧ P t₀ ∧ (∀ s : Nat, 1 ≤ s → s < t₀ → ¬ P s) := by
  rintro ⟨t, ht1, hPt⟩
  induction t using Nat.strongRecOn with
  | _ t ih =>
    by_cases hprev : ∃ s : Nat, 1 ≤ s ∧ s < t ∧ P s
    · rcases hprev with ⟨s, hs1, hst, hPs⟩
      exact ih s hst hs1 hPs
    · exact ⟨t, ht1, hPt, fun s hs1 hst hPs => hprev ⟨s, hs1, hst, hPs⟩⟩

private theorem pow2_ne_pow3_m63 {k S : Nat} (hS : 1 ≤ S) : 2 ^ k ≠ 3 ^ S := by
  intro heq
  have h3_dvd : 3 ∣ 3 ^ S := by
    have : S = (S - 1) + 1 := by omega
    rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 3 _
  rw [← heq] at h3_dvd
  have h2n3 : ∀ m : Nat, 2 ^ m % 3 ≠ 0 := by
    intro m
    induction m with
    | zero => decide
    | succ m ih => rw [Nat.pow_succ]; omega
  have := h2n3 k
  omega

private theorem farey_escalate_step_m63 {pL qL pU qU : Nat}
    (hfb : FareyBracket pL qL pU qU) (hqL9 : 9 ≤ qL) (hqU9 : 9 ≤ qU) :
    ∃ pL' qL' pU' qU' : Nat,
      FareyBracket pL' qL' pU' qU' ∧
      9 ≤ qL' ∧ 9 ≤ qU' ∧
      min qL qU < min qL' qU' := by
  have hne_q : qL ≠ qU := by
    intro heq
    have hdet := hfb.hdet
    rw [heq] at hdet
    have hle : pL ≤ pU := by
      rcases Nat.lt_or_ge pU pL with hbad | hok
      · exfalso
        have hp1 : pU + 1 ≤ pL := hbad
        have hm := Nat.mul_le_mul_right qU hp1
        rw [Nat.add_mul, Nat.one_mul] at hm
        omega
      · exact hok
    have h1 : (pU - pL) * qU = 1 := by
      rw [Nat.mul_sub_right_distrib]; omega
    have hq_le1 : qU ≤ 1 := by
      cases hdiff : pU - pL with
      | zero => rw [hdiff, Nat.zero_mul] at h1; omega
      | succ d =>
        rw [hdiff] at h1
        have := Nat.le_mul_of_pos_left qU (by omega : 0 < d + 1)
        omega
    omega
  by_cases hq_lt : qL < qU
  · let t := 2 ^ (pU + pL)
    have ht_pos : 1 ≤ t := Nat.pow_pos (by decide)
    have hend : 2 ^ (pU + t * pL) < 3 ^ (qU + t * qL) := by
      have h2t : 2 ^ (pU + t * pL) = 2 ^ pU * (2 ^ pL) ^ t := by
        rw [Nat.pow_add, Nat.mul_comm t pL, Nat.pow_mul]
      have h3_step : (2 ^ pL + 1) ^ t ≤ (3 ^ qL) ^ t :=
        Nat.pow_le_pow_left hfb.hL t
      have hbern := bernoulli_add_one_ge_m63 (2 ^ pL) t
      have h1 : (2 ^ pL) ^ t + t * (2 ^ pL) ^ (t - 1) ≤ (3 ^ qL) ^ t :=
        Nat.le_trans hbern h3_step
      have ht_mul : t * (2 ^ pL) ^ (t - 1) = 2 ^ pU * (2 ^ pL) ^ t := by
        have ht_eq : t = 2 ^ pU * 2 ^ pL := by dsimp only [t]; rw [Nat.pow_add]
        have hlt_pow : (2 ^ pL) ^ t = (2 ^ pL) ^ (t - 1) * 2 ^ pL := by
          have : t = (t - 1) + 1 := by omega
          conv => lhs; rw [this, Nat.pow_succ]
        rw [hlt_pow, ht_eq]; ac_rfl
      have hpos_Lt : 1 ≤ (2 ^ pL) ^ t := Nat.pow_pos (Nat.pow_pos (by decide : 0 < 2))
      have h3_le : (3 ^ qL) ^ t ≤ 3 ^ (qU + t * qL) := by
        rw [Nat.pow_add, Nat.mul_comm t qL, Nat.pow_mul]
        exact Nat.le_mul_of_pos_left ((3 ^ qL) ^ t) (Nat.pow_pos (by decide : 0 < 3))
      omega
    obtain ⟨t₀, ht₀_pos, ht₀_lt, ht₀_min⟩ :=
      least_witness_nat_m63 (fun s => 2 ^ (pU + s * pL) < 3 ^ (qU + s * qL)) ⟨t, ht_pos, hend⟩
    let pU' := pU + (t₀ - 1) * pL
    let qU' := qU + (t₀ - 1) * qL
    have hU' : 3 ^ qU' < 2 ^ pU' := by
      cases t₀ with
      | zero => omega
      | succ s =>
        cases s with
        | zero => simpa [pU', qU'] using hfb.hU
        | succ s' =>
          have hnot := ht₀_min (s' + 1) (by omega) (by omega)
          have hq'_pos : 1 ≤ qU + (s' + 1) * qL := by omega
          have hne := pow2_ne_pow3_m63 (k := pU + (s' + 1) * pL) (S := qU + (s' + 1) * qL) hq'_pos
          have hsub : (s' + 1 + 1) - 1 = s' + 1 := rfl
          dsimp only [pU', qU']
          rw [hsub]
          omega
    let pL' := pL + pU'
    let qL' := qL + qU'
    have hL' : 2 ^ pL' < 3 ^ qL' := by
      have hp : pL' = pU + t₀ * pL := by
        dsimp only [pL', pU']
        have ht_eq : t₀ = (t₀ - 1) + 1 := by omega
        conv => rhs; rw [ht_eq, Nat.add_mul, Nat.one_mul]
        omega
      have hq : qL' = qU + t₀ * qL := by
        dsimp only [qL', qU']
        have ht_eq : t₀ = (t₀ - 1) + 1 := by omega
        conv => rhs; rw [ht_eq, Nat.add_mul, Nat.one_mul]
        omega
      rw [hp, hq]; exact ht₀_lt
    have hdet' : pU' * qL' = pL' * qU' + 1 := by
      have hdet0 : pU' * qL = pL * qU' + 1 := by
        dsimp only [pU', qU']
        rw [Nat.add_mul, Nat.mul_add, hfb.hdet]
        have hc : (t₀ - 1) * pL * qL = pL * ((t₀ - 1) * qL) := by ac_rfl
        rw [hc]; omega
      calc pU' * qL' = pU' * qL + pU' * qU' := Nat.mul_add pU' qL qU'
        _ = (pL * qU' + 1) + pU' * qU' := by rw [hdet0]
        _ = (pL + pU') * qU' + 1 := by rw [Nat.add_mul pL pU' qU']; omega
        _ = pL' * qU' + 1 := rfl
    refine ⟨pL', qL', pU', qU', ⟨by omega, by omega, hL', hU', hdet'⟩, by omega, by omega, ?_⟩
    exact Nat.lt_min.mpr ⟨by dsimp only [qL']; omega, by dsimp only [qU']; omega⟩
  · have hq_gt : qU < qL := by omega
    let t := 3 ^ (qL + qU)
    have ht_pos : 1 ≤ t := Nat.pow_pos (by decide)
    have hend : 3 ^ (qL + t * qU) < 2 ^ (pL + t * pU) := by
      have h3t : 3 ^ (qL + t * qU) = 3 ^ qL * (3 ^ qU) ^ t := by
        rw [Nat.pow_add, Nat.mul_comm t qU, Nat.pow_mul]
      have h2_step : (3 ^ qU + 1) ^ t ≤ (2 ^ pU) ^ t :=
        Nat.pow_le_pow_left hfb.hU t
      have hbern := bernoulli_add_one_ge_m63 (3 ^ qU) t
      have h1 : (3 ^ qU) ^ t + t * (3 ^ qU) ^ (t - 1) ≤ (2 ^ pU) ^ t :=
        Nat.le_trans hbern h2_step
      have ht_mul : t * (3 ^ qU) ^ (t - 1) = 3 ^ qL * (3 ^ qU) ^ t := by
        have ht_eq : t = 3 ^ qL * 3 ^ qU := by dsimp only [t]; rw [Nat.pow_add]
        have hlt_pow : (3 ^ qU) ^ t = (3 ^ qU) ^ (t - 1) * 3 ^ qU := by
          have : t = (t - 1) + 1 := by omega
          conv => lhs; rw [this, Nat.pow_succ]
        rw [hlt_pow, ht_eq]; ac_rfl
      have hpos_Ut : 1 ≤ (3 ^ qU) ^ t := Nat.pow_pos (Nat.pow_pos (by decide : 0 < 3))
      have h2_le : (2 ^ pU) ^ t ≤ 2 ^ (pL + t * pU) := by
        rw [Nat.pow_add, Nat.mul_comm t pU, Nat.pow_mul]
        exact Nat.le_mul_of_pos_left ((2 ^ pU) ^ t) (Nat.pow_pos (by decide : 0 < 2))
      omega
    obtain ⟨t₀, ht₀_pos, ht₀_lt, ht₀_min⟩ :=
      least_witness_nat_m63 (fun s => 3 ^ (qL + s * qU) < 2 ^ (pL + s * pU)) ⟨t, ht_pos, hend⟩
    let pL' := pL + (t₀ - 1) * pU
    let qL' := qL + (t₀ - 1) * qU
    have hL' : 2 ^ pL' < 3 ^ qL' := by
      cases t₀ with
      | zero => omega
      | succ s =>
        cases s with
        | zero => simpa [pL', qL'] using hfb.hL
        | succ s' =>
          have hnot := ht₀_min (s' + 1) (by omega) (by omega)
          have hq'_pos : 1 ≤ qL + (s' + 1) * qU := by omega
          have hne := pow2_ne_pow3_m63 (k := pL + (s' + 1) * pU) (S := qL + (s' + 1) * qU) hq'_pos
          have hsub : (s' + 1 + 1) - 1 = s' + 1 := rfl
          dsimp only [pL', qL']
          rw [hsub]
          omega
    let pU' := pL' + pU
    let qU' := qL' + qU
    have hU' : 3 ^ qU' < 2 ^ pU' := by
      have hp : pU' = pL + t₀ * pU := by
        dsimp only [pU', pL']
        have ht_eq : t₀ = (t₀ - 1) + 1 := by omega
        conv => rhs; rw [ht_eq, Nat.add_mul, Nat.one_mul]
        omega
      have hq : qU' = qL + t₀ * qU := by
        dsimp only [qU', qL']
        have ht_eq : t₀ = (t₀ - 1) + 1 := by omega
        conv => rhs; rw [ht_eq, Nat.add_mul, Nat.one_mul]
        omega
      rw [hp, hq]; exact ht₀_lt
    have hdet' : pU' * qL' = pL' * qU' + 1 := by
      have hdet0 : pU * qL' = pL' * qU + 1 := by
        dsimp only [pL', qL']
        rw [Nat.mul_add, Nat.add_mul, hfb.hdet]
        have hc : pU * ((t₀ - 1) * qU) = (t₀ - 1) * pU * qU := by ac_rfl
        rw [hc]; omega
      calc pU' * qL' = pL' * qL' + pU * qL' := Nat.add_mul pL' pU qL'
        _ = pL' * qL' + (pL' * qU + 1) := by rw [hdet0]
        _ = pL' * (qL' + qU) + 1 := by rw [Nat.mul_add pL' qL' qU]; omega
        _ = pL' * qU' + 1 := rfl
    refine ⟨pL', qL', pU', qU', ⟨by omega, by omega, hL', hU', hdet'⟩, by omega, by omega, ?_⟩
    exact Nat.lt_min.mpr ⟨by dsimp only [qL']; omega, by dsimp only [qU', qL']; omega⟩

private theorem farey_reach_min_ge_m63 (M : Nat) :
    ∀ d : Nat, ∀ pL qL pU qU : Nat,
      FareyBracket pL qL pU qU → 9 ≤ qL → 9 ≤ qU →
      M - min qL qU ≤ d →
      ∃ pL' qL' pU' qU' : Nat,
        FareyBracket pL' qL' pU' qU' ∧ 9 ≤ qL' ∧ 9 ≤ qU' ∧ M ≤ min qL' qU' := by
  intro d
  induction d with
  | zero =>
    intro pL qL pU qU hfb hqL9 hqU9 hd
    exact ⟨pL, qL, pU, qU, hfb, hqL9, hqU9, by omega⟩
  | succ d ih =>
    intro pL qL pU qU hfb hqL9 hqU9 hd
    by_cases hdone : M ≤ min qL qU
    · exact ⟨pL, qL, pU, qU, hfb, hqL9, hqU9, hdone⟩
    · obtain ⟨pL', qL', pU', qU', hfb', hqL9', hqU9', hinc⟩ := farey_escalate_step_m63 hfb hqL9 hqU9
      exact ih pL' qL' pU' qU' hfb' hqL9' hqU9' (by omega)

private theorem pow2_gt_self_m63 (a : Nat) : a < 2 ^ a := by
  induction a with
  | zero => decide
  | succ a ih =>
    have hp : 1 ≤ 2 ^ a := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]; omega

private theorem pow2_div4_mul_pow2_le_pow3 (S : Nat) :
    2 ^ S * 2 ^ (S / 4) ≤ 8 * 3 ^ S := by
  have hdiv : S = 4 * (S / 4) + S % 4 := (Nat.div_add_mod S 4).symm
  have hmod : S % 4 ≤ 3 := Nat.lt_succ_iff.mp (Nat.mod_lt S (by decide))
  let q := S / 4
  let r := S % 4
  have hbase : 2 ^ 5 ≤ 3 ^ 4 := by decide
  have hq : (2 ^ 5) ^ q ≤ (3 ^ 4) ^ q := Nat.pow_le_pow_left hbase q
  rw [← Nat.pow_mul 2 5 q, ← Nat.pow_mul 3 4 q] at hq
  have hr2 : 2 ^ r ≤ 8 := by
    have : 2 ^ r ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide : 0 < 2) hmod
    simpa using this
  have hcomb := Nat.mul_le_mul hq hr2
  have hL : 2 ^ (5 * q) * 2 ^ r = 2 ^ S * 2 ^ q := by
    rw [← Nat.pow_add 2 (5 * q) r, ← Nat.pow_add 2 S q]
    congr 1; dsimp only [q, r]; omega
  have hR : 3 ^ (4 * q) * 8 ≤ 8 * 3 ^ S := by
    have h4q : 4 * q ≤ S := by dsimp only [q]; omega
    have hp : 3 ^ (4 * q) ≤ 3 ^ S := Nat.pow_le_pow_right (by decide : 0 < 3) h4q
    rw [Nat.mul_comm (3 ^ (4 * q)) 8]
    exact Nat.mul_le_mul_left 8 hp
  rw [hL] at hcomb
  exact Nat.le_trans hcomb hR

private theorem poly_lt_pow3_m63 (K_const P_exp : Nat) :
    ∃ S₀ : Nat, 10 ≤ S₀ ∧ ∀ S : Nat, S₀ ≤ S → K_const * S ^ P_exp < 3 ^ S := by
  let P1 := max P_exp 1
  let B := max K_const 1 * (4 * P1) ^ P1
  let S₀ := max (8 * B + 1) 10
  refine ⟨S₀, by dsimp only [S₀]; omega, fun S hS => ?_⟩
  have hS_pos : 1 ≤ S := by dsimp only [S₀] at hS; omega
  have hSP_le : S ^ P_exp ≤ S ^ P1 := Nat.pow_le_pow_right hS_pos (Nat.le_max_left P_exp 1)
  have hpow_le : S ^ P1 ≤ (4 * P1) ^ P1 * 2 ^ (S / 4) := by
    let u := S / (4 * P1)
    have hP1_pos : 1 ≤ P1 := Nat.le_max_right P_exp 1
    have hS_lt_mul : S ≤ 4 * P1 * (u + 1) := by
      have : S < (4 * P1) * (u + 1) := by
        have hdm := Nat.div_add_mod S (4 * P1)
        have hm := Nat.mod_lt S (by omega : 0 < 4 * P1)
        rw [Nat.mul_add, Nat.mul_one]
        dsimp only [u]; omega
      exact Nat.le_of_lt this
    have hu_le : u + 1 ≤ 2 ^ u := pow2_gt_self_m63 u
    have hS_le_pow : S ≤ 4 * P1 * 2 ^ u := Nat.le_trans hS_lt_mul (Nat.mul_le_mul_left _ hu_le)
    have hp := Nat.pow_le_pow_left hS_le_pow P1
    rw [Nat.mul_pow (4 * P1) (2 ^ u) P1, ← Nat.pow_mul 2 u P1] at hp
    have huP1 : u * P1 ≤ S / 4 := by
      have h1 : 4 * (u * P1) ≤ S := by
        have hmd := Nat.mul_div_le S (4 * P1)
        rw [Nat.mul_assoc, Nat.mul_comm P1 (S / (4 * P1))] at hmd
        exact hmd
      omega
    have h2_le : 2 ^ (u * P1) ≤ 2 ^ (S / 4) := Nat.pow_le_pow_right (by decide : 0 < 2) huP1
    exact Nat.le_trans hp (Nat.mul_le_mul_left _ h2_le)
  have hKB_lt_pow2 : 8 * B < 2 ^ S := by
    have h1 : 8 * B < S := by dsimp only [S₀] at hS; omega
    exact Nat.lt_trans h1 (pow2_gt_self_m63 S)
  have hmul8 : 8 * (K_const * S ^ P_exp) < 8 * 3 ^ S := by
    have h1 : K_const * S ^ P_exp ≤ B * 2 ^ (S / 4) := by
      have ha : K_const ≤ max K_const 1 := Nat.le_max_left K_const 1
      have hb : S ^ P_exp ≤ (4 * P1) ^ P1 * 2 ^ (S / 4) := Nat.le_trans hSP_le hpow_le
      calc K_const * S ^ P_exp
          ≤ max K_const 1 * ((4 * P1) ^ P1 * 2 ^ (S / 4)) := Nat.mul_le_mul ha hb
        _ = B * 2 ^ (S / 4) := by dsimp only [B]; ac_rfl
    have h2 : 8 * (B * 2 ^ (S / 4)) < 2 ^ S * 2 ^ (S / 4) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right hKB_lt_pow2 (Nat.pow_pos (by decide))
    have h3 := pow2_div4_mul_pow2_le_pow3 S
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 h1) (Nat.lt_of_lt_of_le h2 h3)
  exact Nat.lt_of_mul_lt_mul_left hmul8

private theorem add_pow9_bound {X D : Nat} (h1000 : 1000 * D ≤ X) :
    (X + D) ^ 9 ≤ X ^ 9 + 10 * D * X ^ 8 := by
  have hstep : ∀ t b : Nat, 1 ≤ t → b ≤ 1000 →
      100 * (X + D) ^ t ≤ 100 * X ^ t + b * D * X ^ (t - 1) →
      100 * (X + D) ^ (t + 1) ≤ 100 * X ^ (t + 1) + (b + 101) * D * X ^ t := by
    intro t b ht hb hle
    rw [Nat.pow_succ (X + D) t, ← Nat.mul_assoc]
    have hm := Nat.mul_le_mul_right (X + D) hle
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add] at hm
    have h1 : 100 * X ^ t * X = 100 * X ^ (t + 1) := by rw [Nat.pow_succ]; ac_rfl
    have h2 : 100 * X ^ t * D = 100 * D * X ^ t := by ac_rfl
    have h3 : b * D * X ^ (t - 1) * X = b * D * X ^ t := by
      have ht1 : t = (t - 1) + 1 := by omega
      conv => rhs; rw [ht1, Nat.pow_succ]
      ac_rfl
    have h4 : b * D * X ^ (t - 1) * D ≤ 1 * D * X ^ t := by
      have ht1 : t = (t - 1) + 1 := by omega
      have ha : b * D * X ^ (t - 1) * D = (b * D) * (D * X ^ (t - 1)) := by ac_rfl
      have hbd : b * D ≤ X := Nat.le_trans (Nat.mul_le_mul_right D hb) h1000
      have hmul := Nat.mul_le_mul_right (D * X ^ (t - 1)) hbd
      have hc : X * (D * X ^ (t - 1)) = 1 * D * X ^ t := by
        conv => rhs; rw [ht1, Nat.pow_succ]
        ac_rfl
      rw [ha, ← hc]
      exact hmul
    rw [h1, h2, h3] at hm
    have hadd : 100 * D * X ^ t + (b * D * X ^ t + 1 * D * X ^ t) = (b + 101) * D * X ^ t := by
      rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
      congr 2; omega
    rw [Nat.mul_add (100 * (X + D) ^ t) X D]
    omega
  have h1 : 100 * (X + D) ^ 1 ≤ 100 * X ^ 1 + 100 * D * X ^ 0 := by simp; omega
  have h2 := hstep 1 100 (by decide) (by decide) h1
  have h3 := hstep 2 201 (by decide) (by decide) h2
  have h4 := hstep 3 302 (by decide) (by decide) h3
  have h5 := hstep 4 403 (by decide) (by decide) h4
  have h6 := hstep 5 504 (by decide) (by decide) h5
  have h7 := hstep 6 605 (by decide) (by decide) h6
  have h8 := hstep 7 706 (by decide) (by decide) h7
  have h9 := hstep 8 807 (by decide) (by decide) h8
  have h1000_le : 908 * D * X ^ 8 ≤ 100 * (10 * D * X ^ 8) := by
    have hL : 100 * (10 * D * X ^ 8) = 1000 * D * X ^ 8 := by
      rw [show 100 * (10 * D * X ^ 8) = (100 * 10) * D * X ^ 8 by ac_rfl]
    rw [hL]
    exact Nat.mul_le_mul_right (X ^ 8) (Nat.mul_le_mul_right D (by decide : 908 ≤ 1000))
  have hcomb : 100 * (X + D) ^ 9 ≤ 100 * (X ^ 9 + 10 * D * X ^ 8) := by
    have h81 : X ^ (8 + 1) = X ^ 9 := rfl
    have h908 : (807 + 101) * D * X ^ 8 = 908 * D * X ^ 8 := by rw [show 807 + 101 = 908 by rfl]
    rw [Nat.pow_succ (X + D) 8, h81, h908] at h9
    rw [Nat.pow_succ (X + D) 8, Nat.mul_add 100 (X ^ 9) (10 * D * X ^ 8)]
    omega
  exact Nat.le_of_mul_le_mul_left hcomb (by decide)

private theorem pow2_mul_40_le_pow3 : ∀ S : Nat, 10 ≤ S → 40 * 2 ^ S ≤ 3 ^ S := by
  intro S hS
  have hbase : 40 * 2 ^ 10 ≤ 3 ^ 10 := by decide
  have hS_eq : S = 10 + (S - 10) := by omega
  rw [hS_eq]
  generalize S - 10 = d
  induction d with
  | zero => exact hbase
  | succ d ih =>
    rw [show 10 + (d + 1) = (10 + d) + 1 by omega, Nat.pow_succ 2, Nat.pow_succ 3]
    omega

/-- **`S3-B2.2`**: Second Formal No-Go Theorem — `EffectiveABC` on `3^S + D = 2^k` + Rhin +
    Eliahou 9th-power + Simons–de Weger + B1a full-orbit compression cannot close Half-II. -/
theorem abc_on_3S_plus_D_unclosability_witness
    {A C₁ K d e : Nat}
    (hlog : Log23IrrationalityMeasure A C₁)
    (hK : 1 ≤ K) (hd : 1 ≤ d) (he : 1 ≤ e)
    (M : Nat) :
    ∃ k S m n D W : Nat,
      M ≤ n ∧ 27 ≤ n ∧ n % 4 = 3 ∧ n % 3 = 1 ∧
      m = S ∧ 1 ≤ m ∧ m ≤ S ∧ 2 ≤ k ∧ Nat.gcd k S = 1 ∧ 3 ^ S < 2 ^ k ∧
      D = 2 ^ k - 3 ^ S ∧ W = D * n ∧ W % 2 = 1 ∧ W % 3 ≠ 0 ∧
      2 ^ k * n ^ m < 3 ^ S * (n + 1) ^ m ∧
      2 ^ (9 * k) * (2 * n - 5) < 3 ^ (9 * S) * (2 * n + 6 * S - 5) ∧
      3 ^ S ≤ C₁ * k ^ A * D ∧
      n ^ 2 < D ∧ n ^ 5 < D ^ 2 ∧ n ^ 100 < D ^ 37 ∧
      3 ^ S - 2 ^ S ≤ W ∧ W ≤ 2 ^ (k - S) * (3 ^ S - 2 ^ S) ∧
      2 ^ (k * d) ≤ K ^ d * (6 * D) ^ (d + e) := by
  have _ := hd
  let E := max 137 (d + 1)
  let K_const := (40 * C₁ * 2 ^ A) ^ E
  let P_exp := A * E
  obtain ⟨S_thresh, hS_thresh10, hpoly⟩ := poly_lt_pow3_m63 K_const P_exp
  let M_target := max (max M 1000) S_thresh
  have hm94 := farey_milestone_94
  obtain ⟨pL, qL, pU, qU, hfb, hqL9, hqU9, hmin_ge⟩ :=
    farey_reach_min_ge_m63 M_target M_target 84 53 65 41 hm94.bracket (by decide) (by decide) (by omega)
  let k := pU
  let S := qU
  let D := 2 ^ k - 3 ^ S
  let n := 12 * ((3 ^ S / D) / 12 + 1) + 7
  let W := D * n
  have hqL_ge : M_target ≤ qL := Nat.le_trans hmin_ge (Nat.min_le_left qL qU)
  have hS_ge : M_target ≤ S := Nat.le_trans hmin_ge (Nat.min_le_right qL qU)
  have hS_thresh_le : S_thresh ≤ S := Nat.le_trans (Nat.le_max_right _ S_thresh) hS_ge
  have hS_ge10 : 10 ≤ S := Nat.le_trans hS_thresh10 hS_thresh_le
  have hqL_ge1000 : 1000 ≤ qL := Nat.le_trans (Nat.le_trans (Nat.le_max_right M 1000) (Nat.le_max_left _ S_thresh)) hqL_ge
  have hqL_geM : M ≤ qL := Nat.le_trans (Nat.le_trans (Nat.le_max_left M 1000) (Nat.le_max_left _ S_thresh)) hqL_ge
  have hk_ge2 : 2 ≤ k := by
    rcases Nat.lt_or_ge pU 2 with hlt | hge
    · exfalso
      have h2p : 2 ^ pU ≤ 2 := by
        cases pU with
        | zero => decide
        | succ p' =>
          have : p' = 0 := by omega
          subst this; decide
      have h3q : 3 ^ 9 ≤ 3 ^ qU := Nat.pow_le_pow_right (by decide : 0 < 3) hqU9
      have hU := hfb.hU
      omega
    · exact hge
  have hcop : Nat.gcd k S = 1 := by
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have hd1 : Nat.gcd k S ∣ k := Nat.gcd_dvd_left k S
    have hd2 : Nat.gcd k S ∣ S := Nat.gcd_dvd_right k S
    have hmul1 : Nat.gcd k S ∣ k * qL := Nat.dvd_trans hd1 (Nat.dvd_mul_right k qL)
    have hmul2 : Nat.gcd k S ∣ pL * S := Nat.dvd_trans hd2 (Nat.dvd_mul_left S pL)
    rcases hmul1 with ⟨a, ha⟩
    rcases hmul2 with ⟨b, hb⟩
    have hdet := hfb.hdet
    change k * qL = pL * S + 1 at hdet
    have hle_ba : b ≤ a := by
      rcases Nat.lt_or_ge a b with hbad | hok
      · exfalso
        have hg_pos : 0 < Nat.gcd k S := Nat.gcd_pos_of_pos_right k (by omega)
        have hm := Nat.mul_lt_mul_of_pos_left hbad hg_pos
        omega
      · exact hok
    refine ⟨a - b, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega
  have hD_pos : 1 ≤ D := by have := hfb.hU; dsimp only [D, k, S]; omega
  have h2pow_qL : 2 ^ (k * qL) < 2 * 3 ^ (S * qL) := by
    have h1 : 2 ^ (k * qL) = 2 * (2 ^ pL) ^ qU := by
      dsimp only [k, S]
      rw [hfb.hdet, Nat.pow_succ, Nat.pow_mul, Nat.mul_comm _ 2]
    have h2 : (2 ^ pL) ^ qU < (3 ^ qL) ^ qU := pow_lt_pow_left_m63 hfb.hL qU hfb.hqU
    have h3 : (3 ^ qL) ^ qU = 3 ^ (S * qL) := by
      dsimp only [S]; rw [← Nat.pow_mul]; ac_rfl
    rw [h1, ← h3]
    omega
  have hk_lt_2S : 2 ^ k < 2 * 3 ^ S := by
    rcases Nat.lt_or_ge (2 ^ k) (2 * 3 ^ S) with hok | hbad
    · exact hok
    · exfalso
      have hp := Nat.pow_le_pow_left hbad qL
      rw [← Nat.pow_mul 2 k qL, Nat.mul_pow 2 (3 ^ S) qL, ← Nat.pow_mul 3 S qL] at hp
      have h2_le : 2 ≤ 2 ^ qL := by
        have : 2 ^ 1 ≤ 2 ^ qL := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        simpa using this
      have hle_rhs : 2 * 3 ^ (S * qL) ≤ 2 ^ qL * 3 ^ (S * qL) :=
        Nat.mul_le_mul_right (3 ^ (S * qL)) h2_le
      omega
  have hk_le_2S : k ≤ 2 * S := by
    rcases Nat.lt_or_ge (2 * S) k with hbad | hok
    · exfalso
      have h2_gt : 2 * 3 ^ S < 2 ^ k := by
        have h3_le_4 : 2 * 3 ^ S < 2 ^ (2 * S + 1) := by
          have h1 : 3 ^ S < 4 ^ S := pow_lt_pow_left_m63 (by decide : 3 < 4) S (by omega)
          have h2 : 4 ^ S = 2 ^ (2 * S) := by
            rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul]
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ (2 * S)) 2, ← h2]
          omega
        have h2p : 2 ^ (2 * S + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hbad
        omega
      omega
    · exact hok
  have hqL_D_lt : qL * D < 3 ^ S := by
    have h2k_eq : 2 ^ k = 3 ^ S + D := by have := hfb.hU; dsimp only [D, k, S]; omega
    have hbin : 3 ^ (S * qL) + qL * D * 3 ^ (S * (qL - 1)) ≤ (3 ^ S + D) ^ qL := by
      have hsub : ∀ t : Nat, 1 ≤ t → 3 ^ (S * t) + t * D * 3 ^ (S * (t - 1)) ≤ (3 ^ S + D) ^ t := by
        intro t ht
        cases t with
        | zero => omega
        | succ t =>
          simp only [Nat.add_sub_cancel]
          induction t with
          | zero => simp
          | succ t iht =>
            rw [Nat.pow_succ (3 ^ S + D) (t + 1)]
            have hm := Nat.mul_le_mul_right (3 ^ S + D) (iht (by omega))
            rw [Nat.add_mul _ _ (3 ^ S + D), Nat.mul_add _ (3 ^ S) D,
                Nat.mul_add _ (3 ^ S) D] at hm
            have hx1 : 3 ^ (S * (t + 1)) * 3 ^ S = 3 ^ (S * (t + 1 + 1)) := by
              rw [← Nat.pow_add, Nat.mul_add S (t + 1) 1, Nat.mul_one]
            have hx2 : (t + 1) * D * 3 ^ (S * t) * 3 ^ S = (t + 1) * D * 3 ^ (S * (t + 1)) := by
              have ha : 3 ^ (S * t) * 3 ^ S = 3 ^ (S * (t + 1)) := by
                rw [← Nat.pow_add, Nat.mul_add S t 1, Nat.mul_one]
              rw [Nat.mul_assoc ((t + 1) * D), ha]
            have hx3 : 3 ^ (S * (t + 1)) * D = D * 3 ^ (S * (t + 1)) := by ac_rfl
            rw [hx1, hx2, hx3] at hm
            have hadd : D * 3 ^ (S * (t + 1)) + (t + 1) * D * 3 ^ (S * (t + 1)) =
                (t + 1 + 1) * D * 3 ^ (S * (t + 1)) := by
              rw [← Nat.one_mul (D * 3 ^ (S * (t + 1))), Nat.mul_assoc (t + 1) D _,
                  ← Nat.add_mul 1 (t + 1), Nat.add_comm 1 (t + 1), ← Nat.mul_assoc]
            omega
      exact hsub qL hfb.hqL
    rw [← h2k_eq, ← Nat.pow_mul 2 k qL] at hbin
    have hlt_pow : qL * D * 3 ^ (S * (qL - 1)) < 3 ^ S * 3 ^ (S * (qL - 1)) := by
      have h3eq : 3 ^ S * 3 ^ (S * (qL - 1)) = 3 ^ (S * qL) := by
        rw [← Nat.pow_add]; congr 1
        have hq1 : qL = (qL - 1) + 1 := by omega
        conv => rhs; rw [hq1, Nat.mul_add, Nat.mul_one]
        omega
      rw [h3eq]
      omega
    exact Nat.lt_of_mul_lt_mul_right hlt_pow
  have hn_gt_qL : qL < n := by
    have hqL_div : qL ≤ 3 ^ S / D := by
      rcases Nat.lt_or_ge (3 ^ S / D) qL with hbad | hok
      · exfalso
        have h1 : 3 ^ S / D + 1 ≤ qL := hbad
        have h2 := Nat.mul_le_mul_right D h1
        have h3 : 3 ^ S < (3 ^ S / D + 1) * D := by
          have := Nat.div_add_mod (3 ^ S) D
          have := Nat.mod_lt (3 ^ S) hD_pos
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (3 ^ S / D) D]; omega
        omega
      · exact hok
    dsimp only [n]
    omega
  have hM_le_n : M ≤ n := by omega
  have h27_le_n : 27 ≤ n := by omega
  have hn_mod4 : n % 4 = 3 := by dsimp only [n]; omega
  have hn_mod3 : n % 3 = 1 := by dsimp only [n]; omega
  have hD_odd : D % 2 = 1 := by
    have h2k_0 : 2 ^ k % 2 = 0 := by
      have : k = (k - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    have h3S_1 : 3 ^ S % 2 = 1 := by
      clear h2pow_qL hk_lt_2S hk_le_2S hqL_D_lt hn_gt_qL hD_pos
      induction S with
      | zero => decide
      | succ s ih => rw [Nat.pow_succ]; omega
    have h3lt2_local : 3 ^ S < 2 ^ k := hfb.hU
    have hD_eq : D = 2 ^ k - 3 ^ S := rfl
    rw [hD_eq]; omega
  have hD_n3 : D % 3 ≠ 0 := by
    have h3S_0 : 3 ^ S % 3 = 0 := by
      have : S = (S - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    have h2k_n0 : 2 ^ k % 3 ≠ 0 := by
      clear h2pow_qL hk_lt_2S hk_le_2S hqL_D_lt hn_gt_qL hD_pos hD_odd
      induction k with
      | zero => decide
      | succ k ih => rw [Nat.pow_succ]; omega
    have h3lt2_local : 3 ^ S < 2 ^ k := hfb.hU
    have hD_eq : D = 2 ^ k - 3 ^ S := rfl
    rw [hD_eq]; omega
  have hW_odd : W % 2 = 1 := by
    dsimp only [W]
    rw [Nat.mul_mod, hD_odd, show n % 2 = 1 by omega]
  have hW_n3 : W % 3 ≠ 0 := by
    dsimp only [W]
    rw [Nat.mul_mod, hn_mod3, Nat.mul_one, Nat.mod_mod]
    exact hD_n3
  have hrhin : 3 ^ S ≤ C₁ * k ^ A * D := hlog.2 k S hk_ge2 hfb.hqU hfb.hU
  let B := 20 * C₁ * (2 * S) ^ A
  have hB_pos : 1 ≤ B := Nat.mul_pos (Nat.mul_pos (by decide) hlog.1) (Nat.pow_pos (by omega))
  have hCk_le_B : C₁ * k ^ A ≤ B := by
    have hkA : k ^ A ≤ (2 * S) ^ A := Nat.pow_le_pow_left hk_le_2S A
    have h1 : C₁ * k ^ A ≤ C₁ * (2 * S) ^ A := Nat.mul_le_mul_left C₁ hkA
    have h2 : C₁ * (2 * S) ^ A ≤ 20 * (C₁ * (2 * S) ^ A) := Nat.le_mul_of_pos_left _ (by decide)
    have h20 : 20 * (C₁ * (2 * S) ^ A) = B := by dsimp only [B]; ac_rfl
    omega
  have hn_le_B : n ≤ B := by
    have hdiv_le : 3 ^ S / D ≤ C₁ * k ^ A := by
      rcases Nat.lt_or_ge (C₁ * k ^ A) (3 ^ S / D) with hbad | hok
      · exfalso
        have h1 : C₁ * k ^ A + 1 ≤ 3 ^ S / D := hbad
        have h2 := Nat.mul_le_mul_right D h1
        have h3 : (3 ^ S / D) * D ≤ 3 ^ S := Nat.div_mul_le_self (3 ^ S) D
        rw [Nat.add_mul, Nat.one_mul] at h2
        omega
      · exact hok
    have hn_le_add : n ≤ 3 ^ S / D + 19 := by
      dsimp only [n]
      omega
    have h19 : 19 ≤ 19 * (C₁ * (2 * S) ^ A) :=
      Nat.le_mul_of_pos_right 19 (Nat.mul_pos hlog.1 (Nat.pow_pos (by omega)))
    dsimp only [B]
    have h1 : 3 ^ S / D + 19 ≤ C₁ * (2 * S) ^ A + 19 * (C₁ * (2 * S) ^ A) := by
      have : C₁ * k ^ A ≤ C₁ * (2 * S) ^ A := Nat.mul_le_mul_left C₁ (Nat.pow_le_pow_left hk_le_2S A)
      omega
    have h2 : C₁ * (2 * S) ^ A + 19 * (C₁ * (2 * S) ^ A) = 20 * C₁ * (2 * S) ^ A := by
      calc C₁ * (2 * S) ^ A + 19 * (C₁ * (2 * S) ^ A)
          = (1 + 19) * (C₁ * (2 * S) ^ A) := by rw [Nat.add_mul, Nat.one_mul]
        _ = 20 * C₁ * (2 * S) ^ A := by rw [show (1 + 19 : Nat) = 20 by rfl, Nat.mul_assoc]
    omega
  have hB_E_lt_3S : (2 * B) ^ E < 3 ^ S := by
    have h1 : (2 * B) ^ E = K_const * S ^ P_exp := by
      dsimp only [B, K_const, P_exp]
      rw [show 2 * (20 * C₁ * (2 * S) ^ A) = (40 * C₁ * 2 ^ A) * S ^ A by
        rw [Nat.mul_pow 2 S A, show (40 : Nat) = 2 * 20 by rfl]; ac_rfl]
      rw [Nat.mul_pow (40 * C₁ * 2 ^ A) (S ^ A) E, ← Nat.pow_mul S A E]
    rw [h1]
    exact hpoly S hS_thresh_le
  have hpow_comp : ∀ e0 d0 : Nat, 1 ≤ d0 → e0 + d0 ≤ 137 → n ^ e0 < D ^ d0 := by
    intro e0 d0 hd0 hed
    have h3le_BD : 3 ^ S ≤ B * D := Nat.le_trans hrhin (Nat.mul_le_mul_right D hCk_le_B)
    have hB_137 : B ^ (e0 + d0) < 3 ^ S := by
      have h1 : B ≤ 2 * B := by omega
      have h2 := Nat.pow_le_pow_left h1 (e0 + d0)
      have h3 : (2 * B) ^ (e0 + d0) ≤ (2 * B) ^ E := by
        apply Nat.pow_le_pow_right (by omega : 0 < 2 * B)
        dsimp only [E]; exact Nat.le_trans hed (Nat.le_max_left 137 (d + 1))
      exact Nat.lt_of_le_of_lt (Nat.le_trans h2 h3) hB_E_lt_3S
    have hmul : n ^ e0 * B ^ d0 < B ^ d0 * D ^ d0 := by
      have h1 : n ^ e0 * B ^ d0 ≤ B ^ e0 * B ^ d0 :=
        Nat.mul_le_mul_right (B ^ d0) (Nat.pow_le_pow_left hn_le_B e0)
      have h2 : B ^ e0 * B ^ d0 = B ^ (e0 + d0) := (Nat.pow_add B e0 d0).symm
      have h3 : 3 ^ S ≤ (3 ^ S) ^ d0 := by
        have : (3 ^ S) ^ 1 ≤ (3 ^ S) ^ d0 := Nat.pow_le_pow_right (Nat.pow_pos (by decide)) hd0
        simpa using this
      have h4 : (3 ^ S) ^ d0 ≤ (B * D) ^ d0 := Nat.pow_le_pow_left h3le_BD d0
      rw [Nat.mul_pow B D d0] at h4
      exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le (by rw [h2]; exact hB_137) (Nat.le_trans h3 h4))
    rw [Nat.mul_comm (n ^ e0) (B ^ d0)] at hmul
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hn2_D : n ^ 2 < D := by simpa using hpow_comp 2 1 (by decide) (by decide)
  have hn5_D2 : n ^ 5 < D ^ 2 := hpow_comp 5 2 (by decide) (by decide)
  have hn100_D37 : n ^ 100 < D ^ 37 := hpow_comp 100 37 (by decide) (by decide)
  have h1000_D : 1000 * D ≤ 3 ^ S := by
    have h1 : 1000 * D ≤ qL * D := Nat.mul_le_mul_right D hqL_ge1000
    omega
  have hW_lo : 3 ^ S ≤ W := by
    have hdiv : 3 ^ S < (3 ^ S / D + 1) * D := by
      have := Nat.div_add_mod (3 ^ S) D
      have := Nat.mod_lt (3 ^ S) hD_pos
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (3 ^ S / D) D]; omega
    have hle_n : 3 ^ S / D + 1 ≤ n := by dsimp only [n]; omega
    have hm := Nat.mul_le_mul_right D hle_n
    dsimp only [W]
    rw [Nat.mul_comm D n]
    omega
  have hW_hi_19 : W ≤ 3 ^ S + 19 * D := by
    have hle_n : n ≤ 3 ^ S / D + 19 := by dsimp only [n]; omega
    have hm := Nat.mul_le_mul_left D hle_n
    have hdiv_mul : D * (3 ^ S / D) ≤ 3 ^ S := by
      rw [Nat.mul_comm]; exact Nat.div_mul_le_self (3 ^ S) D
    rw [Nat.mul_add D (3 ^ S / D) 19] at hm
    have hW_def : W = D * n := rfl
    have hD19 : D * 19 = 19 * D := by ac_rfl
    omega
  have hW_lt_2 : W < 2 * 3 ^ S := by omega
  have hsdw : 2 ^ k * n ^ S < 3 ^ S * (n + 1) ^ S := by
    have hbern := bernoulli_add_one_ge_m63 n S
    have h2k_eq : 2 ^ k = 3 ^ S + D := by have := hfb.hU; dsimp only [D, k, S]; omega
    rw [h2k_eq, Nat.add_mul]
    have hDnS : D * n ^ S = W * n ^ (S - 1) := by
      have hS1 : S = (S - 1) + 1 := by omega
      conv => lhs; rhs; rw [hS1, Nat.pow_succ]
      dsimp only [W]; ac_rfl
    have hW_lt_S3 : W < S * 3 ^ S := by
      have h2_lt_S : 2 < S := by omega
      have hm := Nat.mul_lt_mul_of_pos_right h2_lt_S (Nat.pow_pos (by decide : 0 < 3) (n := S))
      omega
    have hnS1_pos : 0 < n ^ (S - 1) := Nat.pow_pos (by omega)
    have h1 : D * n ^ S < 3 ^ S * (S * n ^ (S - 1)) := by
      rw [hDnS]
      have hm := Nat.mul_lt_mul_of_pos_right hW_lt_S3 hnS1_pos
      have hassoc : (S * 3 ^ S) * n ^ (S - 1) = 3 ^ S * (S * n ^ (S - 1)) := by ac_rfl
      rw [← hassoc]
      exact hm
    have h2 : 3 ^ S * n ^ S + D * n ^ S < 3 ^ S * (n ^ S + S * n ^ (S - 1)) := by
      rw [Nat.mul_add]; omega
    have h3 : 3 ^ S * (n ^ S + S * n ^ (S - 1)) ≤ 3 ^ S * (n + 1) ^ S :=
      Nat.mul_le_mul_left (3 ^ S) hbern
    omega
  have heliahou : 2 ^ (9 * k) * (2 * n - 5) < 3 ^ (9 * S) * (2 * n + 6 * S - 5) := by
    have h2k_eq : 2 ^ k = 3 ^ S + D := by have := hfb.hU; dsimp only [D, k, S]; omega
    have h9 : 2 ^ (9 * k) = (3 ^ S + D) ^ 9 := by
      rw [Nat.mul_comm 9 k, Nat.pow_mul, h2k_eq]
    have hpow9 := add_pow9_bound h1000_D
    rw [h9]
    have hmul_le := Nat.mul_le_mul_right (2 * n - 5) hpow9
    rw [Nat.add_mul] at hmul_le
    have h2n_bd : 2 * W - 5 * D ≤ 3 * 3 ^ S := by omega
    have hterm : 10 * D * (3 ^ S) ^ 8 * (2 * n - 5) ≤ 30 * 3 ^ (9 * S) := by
      have h1 : 10 * D * (3 ^ S) ^ 8 * (2 * n - 5) = 10 * (3 ^ S) ^ 8 * (D * (2 * n - 5)) := by ac_rfl
      have h2 : D * (2 * n - 5) = 2 * W - 5 * D := by
        rw [Nat.mul_sub_left_distrib, show D * (2 * n) = 2 * W by dsimp only [W]; ac_rfl,
            show D * 5 = 5 * D by ac_rfl]
      have h3 : 10 * (3 ^ S) ^ 8 * (2 * W - 5 * D) ≤ 10 * (3 ^ S) ^ 8 * (3 * 3 ^ S) :=
        Nat.mul_le_mul_left _ h2n_bd
      have h4 : 10 * (3 ^ S) ^ 8 * (3 * 3 ^ S) = 30 * 3 ^ (9 * S) := by
        have ha : 10 * (3 ^ S) ^ 8 * (3 * 3 ^ S) = (10 * 3) * ((3 ^ S) ^ 8 * 3 ^ S) := by ac_rfl
        rw [ha, ← Nat.pow_mul 3 S 8, ← Nat.pow_add 3 (S * 8) S, show S * 8 + S = 9 * S by omega]
      rw [h1, h2]; exact Nat.le_trans h3 (Nat.le_of_eq h4)
    have h30 : 30 * 3 ^ (9 * S) < 6 * S * 3 ^ (9 * S) :=
      Nat.mul_lt_mul_of_pos_right (by omega : 30 < 6 * S) (Nat.pow_pos (by decide : 0 < 3))
    have h9S_eq : (3 ^ S) ^ 9 = 3 ^ (9 * S) := by rw [← Nat.pow_mul 3 S 9, Nat.mul_comm S 9]
    have hfinal : 3 ^ (9 * S) * (2 * n - 5) + 6 * S * 3 ^ (9 * S) =
        3 ^ (9 * S) * (2 * n + 6 * S - 5) := by
      rw [Nat.mul_comm (6 * S) (3 ^ (9 * S)), ← Nat.mul_add, Nat.add_comm (2 * n - 5) (6 * S)]
      have h2n5 : 5 ≤ 2 * n := by omega
      have hsub : 6 * S + (2 * n - 5) = 2 * n + 6 * S - 5 := by omega
      rw [hsub]
    rw [h9S_eq] at hmul_le
    calc (3 ^ S + D) ^ 9 * (2 * n - 5)
        ≤ 3 ^ (9 * S) * (2 * n - 5) + 10 * D * (3 ^ S) ^ 8 * (2 * n - 5) := hmul_le
      _ ≤ 3 ^ (9 * S) * (2 * n - 5) + 30 * 3 ^ (9 * S) := Nat.add_le_add_left hterm _
      _ < 3 ^ (9 * S) * (2 * n - 5) + 6 * S * 3 ^ (9 * S) := Nat.add_lt_add_left h30 _
      _ = 3 ^ (9 * S) * (2 * n + 6 * S - 5) := hfinal
  have hsand_lo : 3 ^ S - 2 ^ S ≤ W := Nat.le_trans (Nat.sub_le (3 ^ S) (2 ^ S)) hW_lo
  have hS_le_k : S ≤ k := by
    rcases Nat.lt_or_ge k S with hbad | hok
    · exfalso
      have h2_le_3 : 2 ^ S ≤ 3 ^ S := Nat.pow_le_pow_left (by decide : 2 ≤ 3) S
      have h2k_lt_2S : 2 ^ k < 2 ^ S := by
        have hk1 : k + 1 ≤ S := hbad
        have h1 : 2 ^ k * 2 = 2 ^ (k + 1) := (Nat.pow_succ 2 k).symm
        have h2 : 2 ^ (k + 1) ≤ 2 ^ S := Nat.pow_le_pow_right (by decide : 0 < 2) hk1
        have h2k_pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
        omega
      have := hfb.hU
      omega
    · exact hok
  have hsand_hi : W ≤ 2 ^ (k - S) * (3 ^ S - 2 ^ S) := by
    have h40 := pow2_mul_40_le_pow3 S hS_ge10
    have h2ks_ge40 : 40 ≤ 2 ^ (k - S) := by
      have hsplit : 2 ^ k = 2 ^ (k - S) * 2 ^ S := by
        rw [← Nat.pow_add, show (k - S) + S = k by omega]
      have hlt : 40 * 2 ^ S < 2 ^ (k - S) * 2 ^ S := by
        rw [← hsplit]
        have := hfb.hU
        omega
      exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right hlt)
    have h2S_pos : 2 * 2 ^ S ≤ 40 * 2 ^ S := Nat.mul_le_mul_right (2 ^ S) (by decide)
    have h3m2 : 3 ^ S ≤ 2 * (3 ^ S - 2 ^ S) := by omega
    have h4 : W ≤ 4 * (3 ^ S - 2 ^ S) := by omega
    exact Nat.le_trans h4 (Nat.mul_le_mul_right (3 ^ S - 2 ^ S) (by omega))
  have habc_bad : 2 ^ (k * d) ≤ K ^ d * (6 * D) ^ (d + e) := by
    have h3le_BD : 3 ^ S ≤ B * D := Nat.le_trans hrhin (Nat.mul_le_mul_right D hCk_le_B)
    have h2k_le : 2 ^ k ≤ 2 * B * D := by
      have h1 : 2 ^ k = 3 ^ S + D := by have := hfb.hU; dsimp only [D, k, S]; omega
      have h2 : 3 ^ S + D ≤ B * D + B * D := Nat.add_le_add h3le_BD (Nat.le_mul_of_pos_left D hB_pos)
      have h3 : B * D + B * D = 2 * B * D := by rw [← Nat.two_mul]; ac_rfl
      omega
    have h2kd_le : 2 ^ (k * d) ≤ (2 * B) ^ d * D ^ d := by
      rw [Nat.pow_mul]
      have hp := Nat.pow_le_pow_left h2k_le d
      rwa [Nat.mul_pow (2 * B) D d] at hp
    have hBd_lt_D : (2 * B) ^ d < D := by
      have hB_d1 : (2 * B) ^ (d + 1) ≤ (2 * B) ^ E := by
        apply Nat.pow_le_pow_right (by omega : 0 < 2 * B)
        dsimp only [E]; exact Nat.le_max_right 137 (d + 1)
      have hBD_le : B * D ≤ (2 * B) * D := Nat.mul_le_mul_right D (by omega)
      have hlt : (2 * B) * (2 * B) ^ d < (2 * B) * D := by
        have heq : (2 * B) * (2 * B) ^ d = (2 * B) ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [heq]
        exact Nat.lt_of_le_of_lt hB_d1 (Nat.lt_of_lt_of_le hB_E_lt_3S (Nat.le_trans h3le_BD hBD_le))
      exact Nat.lt_of_mul_lt_mul_left hlt
    have hDd_le : (2 * B) ^ d * D ^ d ≤ D ^ (d + e) := by
      have h1 : (2 * B) ^ d * D ^ d ≤ D * D ^ d := Nat.mul_le_mul_right (D ^ d) (Nat.le_of_lt hBd_lt_D)
      have h2 : D * D ^ d = D ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have h3 : D ^ (d + 1) ≤ D ^ (d + e) := Nat.pow_le_pow_right hD_pos (by omega)
      omega
    have hK6_pos : 1 ≤ K ^ d * 6 ^ (d + e) :=
      Nat.mul_pos (Nat.pow_pos hK) (Nat.pow_pos (by decide))
    have hmul_K6 : D ^ (d + e) ≤ (K ^ d * 6 ^ (d + e)) * D ^ (d + e) :=
      Nat.le_mul_of_pos_left _ hK6_pos
    have hreq : (K ^ d * 6 ^ (d + e)) * D ^ (d + e) = K ^ d * (6 * D) ^ (d + e) := by
      rw [Nat.mul_pow 6 D (d + e)]; ac_rfl
    omega
  exact ⟨k, S, S, n, D, W, hM_le_n, h27_le_n, hn_mod4, hn_mod3, rfl, (by omega), (by omega),
    hk_ge2, hcop, hfb.hU, rfl, rfl, hW_odd, hW_n3, hsdw, heliahou, hrhin,
    hn2_D, hn5_D2, hn100_D37, hsand_lo, hsand_hi, habc_bad⟩

