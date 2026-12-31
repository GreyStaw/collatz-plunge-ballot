import CollatzResearch.EffectiveABCBridgeAndHalf2NoGo
import CollatzResearch.BlockCircuit

/-!
# Stage 5 Track S5-B2: Block-Transition `EffectiveABC` Bridge & Half-II No-Go Milestone #3

Pure `Init` Lean 4.14.0 formalization (zero Mathlib, zero `sorryAx`, zero custom axioms,
zero `native_decide`, zero large-range enumeration) of:
1. **`S5-B2a` (`effective_abc_block_transition_bridge`)**:
   Positive conditional bridge applying `EffectiveABC K d e` directly to the coprime
   block-transition equation `2^{e_in} * x_out + 1 = 3^{r_in} * u_in` (`x_out = 2^{r_out} * u_out - 1`),
   bounding `(3^{r_in} * u_in)^d ≤ K^d * (6 * R)^{d + e}` for any prime support `R` of `x_out * u_in`,
   and under strong-drop `(3^{r_in} * u_in)^3 ≤ 2^{4 * e_in}` with powerful `u_in` (`Ru^2 ≤ u_in`)
   and `3 * e < d`, locking `(3^{r_in} * u_in)^{d - 3*e} ≤ K^{4*d} * 6^{4*(d+e)}`.
2. **`S5-B2b` (`abc_on_all_m_block_transitions_unclosability_witness`)**:
   **Half-II No-Go Milestone #3**: Even imposing `EffectiveABC K d e` simultaneously on the
   global equation `3^S + D = 2^k` AND on every single block-transition equation
   `2^{e_i} * y_i + 1 = 3^{r_i} * u_i` (`idx < m`) alongside Simons–de Weger, Eliahou 9th-power,
   Rhin `Log23IrrationalityMeasure`, full-orbit `(67 * n)^100 < D^37` supercompression,
   and the sharp `W` sandwich still leaves arbitrarily large abstract `m`-block witnesses!
-/

namespace CollatzResearch

/-! ## Private Arithmetic Helpers -/

private theorem least_prime_dvd_s5b2 :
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

private theorem prime_dvd_mul_s5b2 {p a b : Nat} (hp : IsPrimeNat p) (hd : p ∣ a * b) :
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

private theorem prime_dvd_pow_s5b2 {p a : Nat} (hp : IsPrimeNat p) :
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
    rcases prime_dvd_mul_s5b2 hp h with h1 | h2
    · exact ih h1
    · exact h2

private theorem pow_lt_pow_left_s5b2 {a b : Nat} (hlt : a < b) :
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

private theorem bernoulli_add_one_ge_s5b2 (x t : Nat) :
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

private theorem least_witness_nat_s5b2 (P : Nat → Prop) :
    (∃ t : Nat, 1 ≤ t ∧ P t) →
      ∃ t₀ : Nat, 1 ≤ t₀ ∧ P t₀ ∧ (∀ s : Nat, 1 ≤ s → s < t₀ → ¬ P s) := by
  rintro ⟨t, ht1, hPt⟩
  induction t using Nat.strongRecOn with
  | _ t ih =>
    by_cases hprev : ∃ s : Nat, 1 ≤ s ∧ s < t ∧ P s
    · rcases hprev with ⟨s, hs1, hst, hPs⟩
      exact ih s hst hs1 hPs
    · exact ⟨t, ht1, hPt, fun s hs1 hst hPs => hprev ⟨s, hs1, hst, hPs⟩⟩

private theorem pow2_ne_pow3_s5b2 {k S : Nat} (hS : 1 ≤ S) : 2 ^ k ≠ 3 ^ S := by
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

private theorem farey_escalate_step_s5b2 {pL qL pU qU : Nat}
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
      have hbern := bernoulli_add_one_ge_s5b2 (2 ^ pL) t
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
      least_witness_nat_s5b2 (fun s => 2 ^ (pU + s * pL) < 3 ^ (qU + s * qL)) ⟨t, ht_pos, hend⟩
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
          have hne := pow2_ne_pow3_s5b2 (k := pU + (s' + 1) * pL) (S := qU + (s' + 1) * qL) hq'_pos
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
      have hbern := bernoulli_add_one_ge_s5b2 (3 ^ qU) t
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
      least_witness_nat_s5b2 (fun s => 3 ^ (qL + s * qU) < 2 ^ (pL + s * pU)) ⟨t, ht_pos, hend⟩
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
          have hne := pow2_ne_pow3_s5b2 (k := pL + (s' + 1) * pU) (S := qL + (s' + 1) * qU) hq'_pos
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

private theorem farey_reach_min_ge_s5b2 (M : Nat) :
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
    · obtain ⟨pL', qL', pU', qU', hfb', hqL9', hqU9', hinc⟩ := farey_escalate_step_s5b2 hfb hqL9 hqU9
      exact ih pL' qL' pU' qU' hfb' hqL9' hqU9' (by omega)

private theorem pow2_gt_self_s5b2 (a : Nat) : a < 2 ^ a := by
  induction a with
  | zero => decide
  | succ a ih =>
    have hp : 1 ≤ 2 ^ a := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]; omega

private theorem pow2_div4_mul_pow2_le_pow3_s5b2 (S : Nat) :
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

private theorem poly_lt_pow3_s5b2 (K_const P_exp : Nat) :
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
    have hu_le : u + 1 ≤ 2 ^ u := pow2_gt_self_s5b2 u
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
    exact Nat.lt_trans h1 (pow2_gt_self_s5b2 S)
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
    have h3 := pow2_div4_mul_pow2_le_pow3_s5b2 S
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 h1) (Nat.lt_of_lt_of_le h2 h3)
  exact Nat.lt_of_mul_lt_mul_left hmul8

private theorem add_pow9_bound_s5b2 {X D : Nat} (h1000 : 1000 * D ≤ X) :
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

private theorem pow2_mul_40_le_pow3_s5b2 : ∀ S : Nat, 10 ≤ S → 40 * 2 ^ S ≤ 3 ^ S := by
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

/-! ## Part 1 (`S5-B2a`): Positive Conditional `EffectiveABC` Bridge on Block Transitions -/

/-- **`S5-B2a`**: Conditional `EffectiveABC K d e` bridge on a block transition
    `2^{b_in.e + b_out.r} * b_out.u + 1 = 3^{b_in.r} * b_in.u + 2^{b_in.e}`, yielding:
    1) `(3^{b_in.r} * b_in.u)^d ≤ K^d * (6 * R)^{d + e}` for any prime support `R` of `x_out * b_in.u`;
    2) Strong-drop + powerful-`u` exclusion (`3*e < d`, `Ru^2 ≤ b_in.u`, `(3^{r}*u)^3 ≤ 2^{4*e}`):
       `(3^{b_in.r} * b_in.u)^{d - 3*e} ≤ K^{4*d} * 6^{4*(d+e)}`. -/
theorem effective_abc_block_transition_bridge
    {K d e : Nat} (habc : EffectiveABC K d e)
    {b_in b_out : Block} (hin_r : 1 ≤ b_in.r) (hin_e : 1 ≤ b_in.e)
    (hin_u : 1 ≤ b_in.u) (hout_r : 1 ≤ b_out.r) (hout_u : 1 ≤ b_out.u)
    (htr : 2 ^ (b_in.e + b_out.r) * b_out.u + 1 = 3 ^ b_in.r * b_in.u + 2 ^ b_in.e) :
    let x_out := 2 ^ b_out.r * b_out.u - 1
    (∀ R : Nat, IsPrimeSupport (x_out * b_in.u) R →
      (3 ^ b_in.r * b_in.u) ^ d ≤ K ^ d * (6 * R) ^ (d + e)) ∧
    (3 * e < d → ∀ Ru : Nat, IsPrimeSupport b_in.u Ru → Ru ^ 2 ≤ b_in.u →
      (3 ^ b_in.r * b_in.u) ^ 3 ≤ 2 ^ (4 * b_in.e) →
      (3 ^ b_in.r * b_in.u) ^ (d - 3 * e) ≤ K ^ (4 * d) * 6 ^ (4 * (d + e))) := by
  have _ := hin_r
  have _ := hin_e
  intro x_out
  rcases habc with ⟨_hK, _hd, _he, hbound⟩
  have h2rout_ge2 : 2 ≤ 2 ^ b_out.r := by
    have : 2 ^ 1 ≤ 2 ^ b_out.r := Nat.pow_le_pow_right (by decide) hout_r
    simpa using this
  have h2u_ge2 : 2 ≤ 2 ^ b_out.r * b_out.u :=
    Nat.le_trans h2rout_ge2 (Nat.le_mul_of_pos_right _ hout_u)
  have hx_pos : 1 ≤ x_out := by dsimp only [x_out]; omega
  have h2ein_pos : 1 ≤ 2 ^ b_in.e := Nat.pow_pos (by decide)
  have hA_pos : 1 ≤ 2 ^ b_in.e * x_out := Nat.mul_pos h2ein_pos hx_pos
  have hsum : 2 ^ b_in.e * x_out + 1 = 3 ^ b_in.r * b_in.u := by
    dsimp only [x_out]
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← Nat.mul_assoc, ← Nat.pow_add]
    have hle : 2 ^ b_in.e ≤ 2 ^ (b_in.e + b_out.r) * b_out.u := by
      rw [Nat.pow_add, Nat.mul_assoc]
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.pow_pos (by decide)) hout_u)
    omega
  have hcop : ∀ t : Nat, t ∣ 2 ^ b_in.e * x_out → t ∣ 1 → t = 1 :=
    fun t _ ht1 => Nat.dvd_one.mp ht1
  have hmain : ∀ R : Nat, IsPrimeSupport (x_out * b_in.u) R →
      (3 ^ b_in.r * b_in.u) ^ d ≤ K ^ d * (6 * R) ^ (d + e) := by
    intro R hR
    have hsupp : IsPrimeSupport (2 ^ b_in.e * x_out * 1 * (3 ^ b_in.r * b_in.u)) (6 * R) := by
      refine ⟨by have := hR.1; omega, fun p hp hdiv => ?_⟩
      rw [Nat.mul_one] at hdiv
      rcases prime_dvd_mul_s5b2 hp hdiv with hL | hC
      · rcases prime_dvd_mul_s5b2 hp hL with h2e | hx
        · have hp2 : p ∣ 2 := prime_dvd_pow_s5b2 hp b_in.e h2e
          exact Nat.dvd_trans hp2 ⟨3 * R, by ac_rfl⟩
        · exact Nat.dvd_trans (hR.2 p hp (Nat.dvd_trans hx (Nat.dvd_mul_right x_out b_in.u))) (Nat.dvd_mul_left R 6)
      · rcases prime_dvd_mul_s5b2 hp hC with h3r | hu
        · have hp3 : p ∣ 3 := prime_dvd_pow_s5b2 hp b_in.r h3r
          exact Nat.dvd_trans hp3 ⟨2 * R, by ac_rfl⟩
        · exact Nat.dvd_trans (hR.2 p hp (Nat.dvd_trans hu (Nat.dvd_mul_left b_in.u x_out))) (Nat.dvd_mul_left R 6)
    exact hbound (2 ^ b_in.e * x_out) 1 (3 ^ b_in.r * b_in.u) (6 * R) hA_pos (by decide) hsum hcop hsupp
  refine ⟨hmain, fun h3e_lt Ru hRu hRu2 hdrop => ?_⟩
  let C := 3 ^ b_in.r * b_in.u
  have hC_pos : 1 ≤ C := Nat.mul_pos (Nat.pow_pos (by decide)) hin_u
  let R := x_out * Ru
  have hR_supp : IsPrimeSupport (x_out * b_in.u) R := by
    refine ⟨Nat.mul_pos hx_pos hRu.1, fun p hp hdiv => ?_⟩
    rcases prime_dvd_mul_s5b2 hp hdiv with hx | hu
    · exact Nat.dvd_trans hx (Nat.dvd_mul_right x_out Ru)
    · exact Nat.dvd_trans (hRu.2 p hp hu) (Nat.dvd_mul_left Ru x_out)
  have h1 := hmain R hR_supp
  have hpow4 := Nat.pow_le_pow_left h1 4
  rw [← Nat.pow_mul C d 4, Nat.mul_pow (K ^ d) ((6 * R) ^ (d + e)) 4,
      ← Nat.pow_mul K d 4, ← Nat.pow_mul (6 * R) (d + e) 4,
      Nat.mul_pow 6 R ((d + e) * 4)] at hpow4
  have hx_lt_C : 2 ^ b_in.e * x_out ≤ C := by dsimp only [C]; omega
  have hx4_2e : 2 ^ (4 * b_in.e) * x_out ^ 4 ≤ C ^ 4 := by
    have h4 := Nat.pow_le_pow_left hx_lt_C 4
    rw [Nat.mul_pow, ← Nat.pow_mul 2 b_in.e 4, Nat.mul_comm b_in.e 4] at h4
    exact h4
  have hx4_le_C : x_out ^ 4 ≤ C := by
    have hC3_x4 : C ^ 3 * x_out ^ 4 ≤ C ^ 3 * C := by
      have h1' : C ^ 3 * x_out ^ 4 ≤ 2 ^ (4 * b_in.e) * x_out ^ 4 :=
        Nat.mul_le_mul_right (x_out ^ 4) hdrop
      have h2' : C ^ 3 * C = C ^ 4 := by rw [← Nat.pow_succ]
      omega
    exact Nat.le_of_mul_le_mul_left hC3_x4 (Nat.pow_pos hC_pos)
  have hRu2_le_C : Ru ^ 2 ≤ C := by
    have hu_le : b_in.u ≤ C := Nat.le_mul_of_pos_left b_in.u (Nat.pow_pos (by decide))
    omega
  have hRu4_le_C2 : Ru ^ 4 ≤ C ^ 2 := by
    have hsq := Nat.pow_le_pow_left hRu2_le_C 2
    rwa [← Nat.pow_mul] at hsq
  have hR4_le_C3 : R ^ 4 ≤ C ^ 3 := by
    dsimp only [R]
    rw [Nat.mul_pow]
    have hm := Nat.mul_le_mul hx4_le_C hRu4_le_C2
    have hC3_eq : C * C ^ 2 = C ^ 3 := by
      rw [show (3 : Nat) = 1 + 2 by rfl, Nat.pow_add, Nat.pow_one]
    omega
  have hR_de : R ^ ((d + e) * 4) ≤ C ^ (3 * (d + e)) := by
    rw [Nat.mul_comm (d + e) 4, Nat.pow_mul R 4 (d + e)]
    have hp := Nat.pow_le_pow_left hR4_le_C3 (d + e)
    rwa [← Nat.pow_mul C 3 (d + e)] at hp
  have hC_split : C ^ (d * 4) = C ^ (d - 3 * e) * C ^ (3 * (d + e)) := by
    have hd_split : d * 4 = (d - 3 * e) + 3 * (d + e) := by omega
    rw [hd_split, Nat.pow_add]
  have hK_eq : K ^ (d * 4) = K ^ (4 * d) := by rw [Nat.mul_comm d 4]
  have h6_eq : 6 ^ ((d + e) * 4) = 6 ^ (4 * (d + e)) := by rw [Nat.mul_comm (d + e) 4]
  rw [hC_split, hK_eq, h6_eq] at hpow4
  have hcomb : C ^ (3 * (d + e)) * C ^ (d - 3 * e) ≤
      C ^ (3 * (d + e)) * (K ^ (4 * d) * 6 ^ (4 * (d + e))) := by
    have hmul := Nat.mul_le_mul_left (6 ^ (4 * (d + e))) hR_de
    have hmul2 := Nat.mul_le_mul_left (K ^ (4 * d)) hmul
    have hassoc : K ^ (4 * d) * (6 ^ (4 * (d + e)) * C ^ (3 * (d + e))) =
        C ^ (3 * (d + e)) * (K ^ (4 * d) * 6 ^ (4 * (d + e))) := by ac_rfl
    have hL : C ^ (3 * (d + e)) * C ^ (d - 3 * e) = C ^ (d - 3 * e) * C ^ (3 * (d + e)) := by ac_rfl
    omega
  exact Nat.le_of_mul_le_mul_left hcomb (Nat.pow_pos hC_pos)

/-! ## Part 2 (`S5-B2b`): Half-II No-Go Milestone #3 (`EffectiveABC` on All `m` Block Equations) -/

private def mkBlockTriple (n r_i r_next : Nat) : Nat × Nat × Nat × Nat :=
  if r_i = 1 then
    if r_next = 1 then (1, 1, 8 * n + 1, 6 * n + 1)
    else (1, 1, 16 * n + 13, 6 * n + 5)
  else
    if r_next = 1 then (2, 1, 8 * n + 3, 18 * n + 7)
    else (2, 1, 16 * n + 15, 18 * n + 17)

private theorem list_sum_append : ∀ (xs ys : List Nat), (xs ++ ys).sum = xs.sum + ys.sum
  | [], ys => by simp
  | x :: xs, ys => by simp [list_sum_append xs ys, Nat.add_assoc]

private theorem sum_range_if_2_1_min (a : Nat) :
    ∀ m : Nat, ((List.range m).map (fun i => if i < a then 2 else 1)).sum = m + min m a := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, list_sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    by_cases hma : m < a <;> simp [hma] <;> omega

private theorem sum_range_if_2_1 (a m : Nat) (ha : a ≤ m) :
    ((List.range m).map (fun i => if i < a then 2 else 1)).sum = m + a := by
  rw [sum_range_if_2_1_min, Nat.min_eq_right ha]

private theorem sum_range_if_3_2_min (a : Nat) :
    ∀ m : Nat, ((List.range m).map (fun i => (if i < a then 2 else 1) + 1)).sum = 2 * m + min m a := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, list_sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    by_cases hma : m < a <;> simp [hma] <;> omega

private theorem sum_range_if_3_2 (a m : Nat) (ha : a ≤ m) :
    ((List.range m).map (fun i => (if i < a then 2 else 1) + 1)).sum = 2 * m + a := by
  rw [sum_range_if_3_2_min, Nat.min_eq_right ha]

/-- **`S5-B2b` (Half-II No-Go Milestone #3)**:
    Constructive witness family of arbitrarily large `m` and `n` simultaneously satisfying:
    - All global cycle bounds (Simons–de Weger, Eliahou 9th-power, Rhin, `(67 * n)^100 < D^37`,
      sharp `W` sandwich, and `EffectiveABC` on `3^S + D = 2^k`);
    - An explicit `m`-block decomposition `bs` (`∑ r_i = S`, `∑ (r_i + e_i) = k`) where EVERY
      individual block transition satisfies `n ≤ x_i`, `x_i^100 < D^37`, the exact 4-term
      block transition `2^{e_i + r_{next}} v_i + 1 = 3^{r_i} u_i + 2^{e_i}`, AND
      `EffectiveABC K d e` on `2^{e_i} y_i + 1 = 3^{r_i} u_i`. -/
theorem abc_on_all_m_block_transitions_unclosability_witness
    {A C₁ K d e : Nat}
    (hlog : Log23IrrationalityMeasure A C₁)
    (hK : 1 ≤ K) (hd : 1 ≤ d) (he : 1 ≤ e)
    (M : Nat) :
    ∃ (k S m n D W : Nat) (bs : List (Nat × Nat × Nat × Nat)),
      M ≤ m ∧ M ≤ n ∧ 27 ≤ n ∧ n % 4 = 3 ∧ n % 3 = 1 ∧
      1 ≤ m ∧ m < S ∧ 2 ≤ k ∧ Nat.gcd k S = 1 ∧ 3 ^ S < 2 ^ k ∧
      D = 2 ^ k - 3 ^ S ∧ W = D * n ∧ W % 2 = 1 ∧ W % 3 ≠ 0 ∧
      2 ^ k * n ^ S < 3 ^ S * (n + 1) ^ S ∧
      2 ^ (9 * k) * (2 * n - 5) < 3 ^ (9 * S) * (2 * n + 6 * S - 5) ∧
      3 ^ S ≤ C₁ * k ^ A * D ∧
      n ^ 2 < D ∧ n ^ 5 < D ^ 2 ∧ (67 * n) ^ 100 < D ^ 37 ∧
      3 ^ S - 2 ^ S ≤ W ∧ W ≤ 2 ^ (k - S) * (3 ^ S - 2 ^ S) ∧
      2 ^ (k * d) ≤ K ^ d * (6 * D) ^ (d + e) ∧
      bs.length = m ∧
      (bs.map (fun t => t.1)).sum = S ∧
      (bs.map (fun t => t.1 + t.2.1)).sum = k ∧
      ∀ idx : Nat, (hidx : idx < bs.length) →
        let cur := bs[idx]'hidx
        let nxt := bs[(idx + 1) % bs.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le idx) hidx))
        let r_i := cur.1; let e_i := cur.2.1; let u_i := cur.2.2.1; let v_i := cur.2.2.2
        let r_next := nxt.1; let y_i := 2 ^ r_next * v_i - 1
        1 ≤ r_i ∧ 1 ≤ e_i ∧ 1 ≤ u_i ∧ u_i % 2 = 1 ∧ 1 ≤ v_i ∧ v_i % 2 = 1 ∧
        n ≤ 2 ^ r_i * u_i - 1 ∧ (2 ^ r_i * u_i - 1) ^ 100 < D ^ 37 ∧
        2 ^ (e_i + r_next) * v_i + 1 = 3 ^ r_i * u_i + 2 ^ e_i ∧
        2 ^ e_i * y_i + 1 = 3 ^ r_i * u_i ∧
        (3 ^ r_i * u_i) ^ d ≤ K ^ d * (6 * y_i * u_i) ^ (d + e) := by
  have _ := hd
  let E := max 137 (d + 1)
  let K_const := (67 * 20 * C₁ * 2 ^ A) ^ E
  let P_exp := A * E
  obtain ⟨S_thresh, hS_thresh10, hpoly⟩ := poly_lt_pow3_s5b2 K_const P_exp
  let M_target := max (max (3 * M) 1000) S_thresh
  have hm94 := farey_milestone_94
  obtain ⟨pL, qL, pU, qU, hfb, _hqL9, hqU9, hmin_ge⟩ :=
    farey_reach_min_ge_s5b2 M_target M_target 84 53 65 41 hm94.bracket (by decide) (by decide) (by omega)
  let k := pU
  let S := qU
  let D := 2 ^ k - 3 ^ S
  let n := 12 * ((3 ^ S / D) / 12 + 1) + 7
  let W := D * n
  have hqL_ge : M_target ≤ qL := Nat.le_trans hmin_ge (Nat.min_le_left qL qU)
  have hS_ge : M_target ≤ S := Nat.le_trans hmin_ge (Nat.min_le_right qL qU)
  have hS_thresh_le : S_thresh ≤ S := Nat.le_trans (Nat.le_max_right _ S_thresh) hS_ge
  have hS_ge10 : 10 ≤ S := Nat.le_trans hS_thresh10 hS_thresh_le
  have h3M_le_S : 3 * M ≤ S :=
    Nat.le_trans (Nat.le_trans (Nat.le_max_left (3 * M) 1000) (Nat.le_max_left _ S_thresh)) hS_ge
  have hqL_ge1000 : 1000 ≤ qL :=
    Nat.le_trans (Nat.le_trans (Nat.le_max_right (3 * M) 1000) (Nat.le_max_left _ S_thresh)) hqL_ge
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
    have h2 : (2 ^ pL) ^ qU < (3 ^ qL) ^ qU := pow_lt_pow_left_s5b2 hfb.hL qU hfb.hqU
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
          have h1 : 3 ^ S < 4 ^ S := pow_lt_pow_left_s5b2 (by decide : 3 < 4) S (by omega)
          have h2 : 4 ^ S = 2 ^ (2 * S) := by
            rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul]
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ (2 * S)) 2, ← h2]
          omega
        have h2p : 2 ^ (2 * S + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hbad
        omega
      omega
    · exact hok
  have hk_strict_lt_2S : k < 2 * S := by
    rcases Nat.lt_or_ge k (2 * S) with hok | hbad
    · exact hok
    · exfalso
      have h2_ge : 2 ^ (2 * S) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hbad
      have h3S_lt : 2 * 3 ^ S < 2 ^ (2 * S) := by
        have h2S_eq : 2 ^ (2 * S) = 4 ^ S := by
          rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul]
        rw [h2S_eq]
        have hbase : 2 * 3 ^ 3 < 4 ^ 3 := by decide
        have hS_eq : S = 3 + (S - 3) := by omega
        rw [hS_eq]
        generalize S - 3 = d
        induction d with
        | zero => exact hbase
        | succ d ih =>
          rw [show 3 + (d + 1) = (3 + d) + 1 by omega, Nat.pow_succ 3, Nat.pow_succ 4]
          omega
      omega
  have h3S_lt_2k : 3 * S < 2 * k := by
    have hpow : 2 ^ (3 * S) < 2 ^ (2 * k) := by
      have hbase : 2 ^ 3 < 3 ^ 2 := by decide
      have h1 : (2 ^ 3) ^ S < (3 ^ 2) ^ S := pow_lt_pow_left_s5b2 hbase S (by omega)
      have h2 : (3 ^ S) ^ 2 < (2 ^ k) ^ 2 := pow_lt_pow_left_s5b2 hfb.hU 2 (by decide)
      rw [← Nat.pow_mul 2 3 S] at h1
      rw [← Nat.pow_mul 3 2 S, Nat.mul_comm 2 S, Nat.pow_mul 3 S 2] at h1
      rw [← Nat.pow_mul 2 k 2, Nat.mul_comm k 2] at h2
      exact Nat.lt_trans h1 h2
    rcases Nat.lt_or_ge (3 * S) (2 * k) with hok | hbad
    · exact hok
    · exfalso
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hbad
      omega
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
      clear hk_lt_2S hk_le_2S hk_strict_lt_2S h3S_lt_2k hqL_D_lt hn_gt_qL hD_pos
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
      clear hk_lt_2S hk_le_2S hk_strict_lt_2S h3S_lt_2k hqL_D_lt hn_gt_qL hD_pos hD_odd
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
  have hB_E_lt_3S : (67 * B) ^ E < 3 ^ S := by
    have h1 : (67 * B) ^ E = K_const * S ^ P_exp := by
      dsimp only [B, K_const, P_exp]
      rw [show 67 * (20 * C₁ * (2 * S) ^ A) = (67 * 20 * C₁ * 2 ^ A) * S ^ A by
        rw [Nat.mul_pow 2 S A]; ac_rfl]
      rw [Nat.mul_pow (67 * 20 * C₁ * 2 ^ A) (S ^ A) E, ← Nat.pow_mul S A E]
    rw [h1]
    exact hpoly S hS_thresh_le
  have hpow_comp : ∀ e0 d0 : Nat, 1 ≤ d0 → e0 + d0 ≤ 137 → (67 * n) ^ e0 < D ^ d0 := by
    intro e0 d0 hd0 hed
    have h3le_BD : 3 ^ S ≤ B * D := Nat.le_trans hrhin (Nat.mul_le_mul_right D hCk_le_B)
    have hB_137 : (67 * B) ^ (e0 + d0) < 3 ^ S := by
      have h3 : (67 * B) ^ (e0 + d0) ≤ (67 * B) ^ E := by
        apply Nat.pow_le_pow_right (by omega : 0 < 67 * B)
        dsimp only [E]; exact Nat.le_trans hed (Nat.le_max_left 137 (d + 1))
      exact Nat.lt_of_le_of_lt h3 hB_E_lt_3S
    have hmul : (67 * n) ^ e0 * B ^ d0 < B ^ d0 * D ^ d0 := by
      have hle_67 : 67 * n ≤ 67 * B := Nat.mul_le_mul_left 67 hn_le_B
      have hB_le_67B : B ≤ 67 * B := Nat.le_mul_of_pos_left B (by decide)
      have h1 : (67 * n) ^ e0 * B ^ d0 ≤ (67 * B) ^ e0 * (67 * B) ^ d0 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hle_67 e0) (Nat.pow_le_pow_left hB_le_67B d0)
      have h2 : (67 * B) ^ e0 * (67 * B) ^ d0 = (67 * B) ^ (e0 + d0) :=
        (Nat.pow_add (67 * B) e0 d0).symm
      have h3 : 3 ^ S ≤ (3 ^ S) ^ d0 := by
        have : (3 ^ S) ^ 1 ≤ (3 ^ S) ^ d0 := Nat.pow_le_pow_right (Nat.pow_pos (by decide)) hd0
        simpa using this
      have h4 : (3 ^ S) ^ d0 ≤ (B * D) ^ d0 := Nat.pow_le_pow_left h3le_BD d0
      rw [Nat.mul_pow B D d0] at h4
      exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le (by rw [h2]; exact hB_137) (Nat.le_trans h3 h4))
    rw [Nat.mul_comm ((67 * n) ^ e0) (B ^ d0)] at hmul
    exact Nat.lt_of_mul_lt_mul_left hmul
  have h67n100_D37 : (67 * n) ^ 100 < D ^ 37 := hpow_comp 100 37 (by decide) (by decide)
  have hn2_D : n ^ 2 < D := by
    have h1 : n ^ 2 ≤ (67 * n) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (67 * n) ^ 2 < D ^ 1 := hpow_comp 2 1 (by decide) (by decide)
    simpa using Nat.lt_of_le_of_lt h1 h2
  have hn5_D2 : n ^ 5 < D ^ 2 := by
    have h1 : n ^ 5 ≤ (67 * n) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have h2 := hpow_comp 5 2 (by decide) (by decide)
    exact Nat.lt_of_le_of_lt h1 h2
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
    have hbern := bernoulli_add_one_ge_s5b2 n S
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
    have hpow9 := add_pow9_bound_s5b2 h1000_D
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
    have _h40 := pow2_mul_40_le_pow3_s5b2 S hS_ge10
    have h2ks_ge40 : 40 ≤ 2 ^ (k - S) := by
      have hsplit : 2 ^ k = 2 ^ (k - S) * 2 ^ S := by
        rw [← Nat.pow_add, show (k - S) + S = k by omega]
      have hlt : 40 * 2 ^ S < 2 ^ (k - S) * 2 ^ S := by
        rw [← hsplit]
        have := hfb.hU
        omega
      exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right hlt)
    have h3m2 : 3 ^ S ≤ 2 * (3 ^ S - 2 ^ S) := by
      have h2S_pos : 2 * 2 ^ S ≤ 40 * 2 ^ S := Nat.mul_le_mul_right (2 ^ S) (by decide)
      omega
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
      have h2B_le_67B : 2 * B ≤ 67 * B := by omega
      have hB_d1 : (2 * B) ^ (d + 1) ≤ (67 * B) ^ E := by
        have h1 := Nat.pow_le_pow_left h2B_le_67B (d + 1)
        have h2 : (67 * B) ^ (d + 1) ≤ (67 * B) ^ E := by
          apply Nat.pow_le_pow_right (by omega : 0 < 67 * B)
          dsimp only [E]; exact Nat.le_max_right 137 (d + 1)
        exact Nat.le_trans h1 h2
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
  let m := k - S
  have hm_pos : 1 ≤ m := by dsimp only [m]; omega
  have hm_lt_S : m < S := by dsimp only [m]; omega
  have hM_le_m : M ≤ m := by dsimp only [m]; omega
  let a := S - m
  have ha_le_m : a ≤ m := by dsimp only [a, m]; omega
  let bs : List (Nat × Nat × Nat × Nat) :=
    (List.range m).map (fun idx =>
      mkBlockTriple n (if idx < a then 2 else 1) (if (idx + 1) % m < a then 2 else 1))
  have hbs_len : bs.length = m := by simp [bs]
  have hbs_sumR : (bs.map (fun t => t.1)).sum = S := by
    have h1 : bs.map (fun t => t.1) = (List.range m).map (fun idx => if idx < a then 2 else 1) := by
      dsimp only [bs]
      rw [List.map_map]
      apply List.map_congr_left
      intro idx _
      simp only [Function.comp_apply, mkBlockTriple]
      by_cases h : idx < a
      · have hne : ¬ ((if idx < a then 2 else 1) = 1) := by simp [h]
        simp only [if_neg hne]
        split <;> simp [h]
      · have heq : (if idx < a then 2 else 1) = 1 := by simp [h]
        simp only [if_pos heq]
        split <;> simp [h]
    rw [h1, sum_range_if_2_1 a m ha_le_m]
    dsimp only [a]; omega
  have hbs_sumRE : (bs.map (fun t => t.1 + t.2.1)).sum = k := by
    have h1 : bs.map (fun t => t.1 + t.2.1) =
        (List.range m).map (fun idx => (if idx < a then 2 else 1) + 1) := by
      dsimp only [bs]
      rw [List.map_map]
      apply List.map_congr_left
      intro idx _
      simp only [Function.comp_apply, mkBlockTriple]
      by_cases h : idx < a
      · have hne : ¬ ((if idx < a then 2 else 1) = 1) := by simp [h]
        simp only [if_neg hne]
        split <;> simp [h]
      · have heq : (if idx < a then 2 else 1) = 1 := by simp [h]
        simp only [if_pos heq]
        split <;> simp [h]
    rw [h1, sum_range_if_3_2 a m ha_le_m]
    dsimp only [a, m]; omega
  have hbs_all : ∀ idx : Nat, (hidx : idx < bs.length) →
      let cur := bs[idx]'hidx
      let nxt := bs[(idx + 1) % bs.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le idx) hidx))
      let r_i := cur.1; let e_i := cur.2.1; let u_i := cur.2.2.1; let v_i := cur.2.2.2
      let r_next := nxt.1; let y_i := 2 ^ r_next * v_i - 1
      1 ≤ r_i ∧ 1 ≤ e_i ∧ 1 ≤ u_i ∧ u_i % 2 = 1 ∧ 1 ≤ v_i ∧ v_i % 2 = 1 ∧
      n ≤ 2 ^ r_i * u_i - 1 ∧ (2 ^ r_i * u_i - 1) ^ 100 < D ^ 37 ∧
      2 ^ (e_i + r_next) * v_i + 1 = 3 ^ r_i * u_i + 2 ^ e_i ∧
      2 ^ e_i * y_i + 1 = 3 ^ r_i * u_i ∧
      (3 ^ r_i * u_i) ^ d ≤ K ^ d * (6 * y_i * u_i) ^ (d + e) := by
    intro idx hidx
    have hidx_m : idx < m := by rw [hbs_len] at hidx; exact hidx
    let nxt_idx := (idx + 1) % m
    have hnxt_m : nxt_idx < m := Nat.mod_lt _ hm_pos
    have hcur_eq : bs[idx]'hidx =
        mkBlockTriple n (if idx < a then 2 else 1) (if nxt_idx < a then 2 else 1) := by
      dsimp only [bs]
      rw [List.getElem_map, List.getElem_range]
    have hnxt_r_eq : (bs[(idx + 1) % bs.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le idx) hidx))).1 =
        if nxt_idx < a then 2 else 1 := by
      have hnxt_bs : (bs[(idx + 1) % bs.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le idx) hidx))) =
          mkBlockTriple n (if nxt_idx < a then 2 else 1) (if (nxt_idx + 1) % m < a then 2 else 1) := by
        dsimp only [bs]
        rw [List.getElem_map, List.getElem_range]
        simp [nxt_idx, hbs_len]
      rw [hnxt_bs]
      simp only [mkBlockTriple]
      by_cases hna : nxt_idx < a
      · have hne : ¬ ((if nxt_idx < a then 2 else 1) = 1) := by simp [hna]
        simp only [if_neg hne]
        split <;> simp [hna]
      · have heq : (if nxt_idx < a then 2 else 1) = 1 := by simp [hna]
        simp only [if_pos heq]
        split <;> simp [hna]
    dsimp only
    rw [hcur_eq, hnxt_r_eq]
    have h_abc_gen : ∀ r_i u_i y_i : Nat, 1 ≤ y_i → 1 ≤ u_i →
        3 ^ r_i ≤ 6 * y_i →
        (3 ^ r_i * u_i) ^ d ≤ K ^ d * (6 * y_i * u_i) ^ (d + e) := by
      intro r_i u_i y_i hy_pos hu_pos hle_base
      have h6yu_pos : 1 ≤ 6 * y_i * u_i := by
        have : 1 ≤ 6 * y_i := by omega
        exact Nat.mul_pos this hu_pos
      have hmul_u : 3 ^ r_i * u_i ≤ 6 * y_i * u_i := Nat.mul_le_mul_right u_i hle_base
      have hpow_d : (3 ^ r_i * u_i) ^ d ≤ (6 * y_i * u_i) ^ d := Nat.pow_le_pow_left hmul_u d
      have hpow_de : (6 * y_i * u_i) ^ d ≤ (6 * y_i * u_i) ^ (d + e) :=
        Nat.pow_le_pow_right h6yu_pos (by omega)
      have hKd : 1 ≤ K ^ d := Nat.pow_pos hK
      have hmul_K : (6 * y_i * u_i) ^ (d + e) ≤ K ^ d * (6 * y_i * u_i) ^ (d + e) :=
        Nat.le_mul_of_pos_left _ hKd
      exact Nat.le_trans hpow_d (Nat.le_trans hpow_de hmul_K)
    by_cases hia : idx < a <;> by_cases hna : nxt_idx < a
    · have h1 : mkBlockTriple n 2 2 = (2, 1, 16 * n + 15, 18 * n + 17) := rfl
      simp only [hia, hna, ite_true, ite_false, h1]
      refine ⟨by decide, by decide, by omega, by omega, by omega, by omega, by omega, ?_, by omega, by omega, ?_⟩
      · have hle : 2 ^ 2 * (16 * n + 15) - 1 ≤ 67 * n := by omega
        exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_left hle 100) h67n100_D37
      · exact h_abc_gen 2 (16 * n + 15) (2 ^ 2 * (18 * n + 17) - 1) (by omega) (by omega) (by omega)
    · have h1 : mkBlockTriple n 2 1 = (2, 1, 8 * n + 3, 18 * n + 7) := rfl
      simp only [hia, hna, ite_true, ite_false, h1]
      refine ⟨by decide, by decide, by omega, by omega, by omega, by omega, by omega, ?_, by omega, by omega, ?_⟩
      · have hle : 2 ^ 2 * (8 * n + 3) - 1 ≤ 67 * n := by omega
        exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_left hle 100) h67n100_D37
      · exact h_abc_gen 2 (8 * n + 3) (2 ^ 1 * (18 * n + 7) - 1) (by omega) (by omega) (by omega)
    · have h1 : mkBlockTriple n 1 2 = (1, 1, 16 * n + 13, 6 * n + 5) := rfl
      simp only [hia, hna, ite_true, ite_false, h1]
      refine ⟨by decide, by decide, by omega, by omega, by omega, by omega, by omega, ?_, by omega, by omega, ?_⟩
      · have hle : 2 ^ 1 * (16 * n + 13) - 1 ≤ 67 * n := by omega
        exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_left hle 100) h67n100_D37
      · exact h_abc_gen 1 (16 * n + 13) (2 ^ 2 * (6 * n + 5) - 1) (by omega) (by omega) (by omega)
    · have h1 : mkBlockTriple n 1 1 = (1, 1, 8 * n + 1, 6 * n + 1) := rfl
      simp only [hia, hna, ite_true, ite_false, h1]
      refine ⟨by decide, by decide, by omega, by omega, by omega, by omega, by omega, ?_, by omega, by omega, ?_⟩
      · have hle : 2 ^ 1 * (8 * n + 1) - 1 ≤ 67 * n := by omega
        exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_left hle 100) h67n100_D37
      · exact h_abc_gen 1 (8 * n + 1) (2 ^ 1 * (6 * n + 1) - 1) (by omega) (by omega) (by omega)
  exact ⟨k, S, m, n, D, W, bs, hM_le_m, hM_le_n, h27_le_n, hn_mod4, hn_mod3,
    hm_pos, hm_lt_S, hk_ge2, hcop, hfb.hU, rfl, rfl, hW_odd, hW_n3, hsdw, heliahou, hrhin,
    hn2_D, hn5_D2, h67n100_D37, hsand_lo, hsand_hi, habc_bad,
    hbs_len, hbs_sumR, hbs_sumRE, hbs_all⟩

end CollatzResearch
