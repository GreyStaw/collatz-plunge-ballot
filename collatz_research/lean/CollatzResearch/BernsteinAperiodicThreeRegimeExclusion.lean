import CollatzResearch.MultiEpochInEKTowerAndSharpCorrectionEnvelope
import CollatzResearch.UnimodalFinitenessAndHotBlockBounds
import CollatzResearch.MixedCircuitAndAdelicBounds

/-!
# Draft 1 (Route C1): `bernstein_aperiodic_three_regime_exclusion`

Pointwise Bernstein `Ψ(b)` exclusion of three non-overlapping classes of aperiodic
parity sequences in Pure `Init` Lean 4 (zero Mathlib, zero `sorryAx`, zero `native_decide`):

1. **Regime I (Uniformly Subcritical-Window Sequences)**:
   If `1 ≤ n`, `1 ≤ M`, `3 ^ Sstar < 2 ^ M`, and `∀ t ≥ k₀, oddCount M (iterT t n) ≤ Sstar`,
   then `BoundedOrbit n` and hence `EventuallyPeriodicParity n`.
2. **Regime II (Eventually Contractive-Block Sequences with Unbounded Density)**:
   If `1 ≤ n` admits a block decomposition `t, r, e : Nat → Nat` along its orbit after `k₀`
   whose blocks satisfy `3 ^ r i < 2 ^ (r i + e i)` for all `i ≥ i₀`, then
   `EventuallyPeriodicParity n` (via `contractive_block_nonincreasing`).
3. **Regime III (Unconditional & Post-Even-Quota Run-Length Reverse Caps & Sparse Exclusion)**:
   - Unconditional reverse cap for any constant run of length `l` at step `k`:
     `5 * l ≤ 5 * len2 n + 3 * k`;
   - Post-even-quota (`len2 n ≤ k - oddCount k n`) reverse cap:
     `5 * l ≤ 3 * oddCount k n + 5`;
   - Pointwise exclusion of eventually-all-`1` parity sequences, and pointwise exclusion
     whenever infinitely many zeros occur alongside a supercritical constant run violating
     `5 * l ≤ 3 * oddCount k n + 5`.
-/

namespace CollatzResearch

/-! ## Section 1: Regime I — Uniformly Subcritical-Window Sequences -/

private theorem pow5_lt_of_lt_r35 {a b : Nat} (h : a < b) : a ^ 5 < b ^ 5 := by
  have hpow : ∀ m u v : Nat, 1 ≤ m → u < v → u ^ m < v ^ m := by
    intro m
    induction m with
    | zero => intro _ _ hm; omega
    | succ m ih =>
      intro u v _ huv
      cases m with
      | zero => simpa using huv
      | succ m' =>
        have hrec := ih u v (by omega) huv
        rw [Nat.pow_succ, Nat.pow_succ]
        exact Nat.mul_lt_mul_of_lt_of_le hrec (Nat.le_of_lt huv) (by omega)
  exact hpow 5 a b (by decide) h

/-- Single `M`-step contraction outside `2 ^ M * 3 ^ Sstar` when `oddCount M (iterT t n) ≤ Sstar`
    and `3 ^ Sstar < 2 ^ M`. -/
private theorem subcritical_window_step_bound {n M Sstar t : Nat}
    (hn : 1 ≤ n) (hsub : 3 ^ Sstar < 2 ^ M) (hodd : oddCount M (iterT t n) ≤ Sstar) :
    iterT (t + M) n ≤ max (iterT t n) (2 ^ M * 3 ^ Sstar) := by
  have hxt : 1 ≤ iterT t n := iterT_pos t hn
  have henv := (iterT_sharp_pow32_envelope M hxt).2.1
  have hS_le_M : oddCount M (iterT t n) ≤ M := by
    clear hodd hsub henv
    generalize iterT t n = x
    induction M generalizing x with
    | zero => simp [oddCount]
    | succ m ih =>
      simp only [oddCount]
      have hp : parity m x ≤ 1 := by unfold parity; omega
      have hrec := ih x
      omega
  have h3_le : 3 ^ oddCount M (iterT t n) ≤ 3 ^ Sstar :=
    Nat.pow_le_pow_right (by decide : 0 < 3) hodd
  have h2_le : 2 ^ (M - oddCount M (iterT t n)) ≤ 2 ^ M :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hadd_le : iterT t n + 2 ^ (M - oddCount M (iterT t n)) ≤ iterT t n + 2 ^ M := by omega
  have hmul_rhs :
      3 ^ oddCount M (iterT t n) * (iterT t n + 2 ^ (M - oddCount M (iterT t n))) ≤
        3 ^ Sstar * (iterT t n + 2 ^ M) :=
    Nat.mul_le_mul h3_le hadd_le
  have h2M_lhs : 2 ^ M * iterT (t + M) n ≤ 3 ^ Sstar * iterT t n + 3 ^ Sstar * 2 ^ M := by
    rw [iterT_add]
    have hle1 : 2 ^ M * iterT M (iterT t n) ≤ 2 ^ M * (iterT M (iterT t n) + 1) := by
      exact Nat.mul_le_mul_left _ (by omega)
    have hcomb := Nat.le_trans (Nat.le_trans hle1 henv) hmul_rhs
    rw [Nat.mul_add] at hcomb
    exact hcomb
  let B := 2 ^ M * 3 ^ Sstar
  have h2M_pos : 0 < 2 ^ M := Nat.pow_pos (by decide)
  by_cases hleB : iterT t n ≤ B
  · have hstep1 : 3 ^ Sstar * iterT t n ≤ 3 ^ Sstar * B :=
      Nat.mul_le_mul_left _ hleB
    have h3_add : 3 ^ Sstar + 1 ≤ 2 ^ M := hsub
    have hmulB : 3 ^ Sstar * B + B ≤ 2 ^ M * B := by
      have h1 : 3 ^ Sstar * B + B = (3 ^ Sstar + 1) * B := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [h1]
      exact Nat.mul_le_mul_right B h3_add
    have hcomm : 3 ^ Sstar * 2 ^ M = B := by dsimp only [B]; ac_rfl
    rw [hcomm] at h2M_lhs
    have hle_prod : 2 ^ M * iterT (t + M) n ≤ 2 ^ M * B := by omega
    have hle_B : iterT (t + M) n ≤ B := Nat.le_of_mul_le_mul_left hle_prod h2M_pos
    exact Nat.le_trans hle_B (Nat.le_max_right _ _)
  · have hgtB : B < iterT t n := by omega
    have hcomm : 3 ^ Sstar * 2 ^ M = B := by dsimp only [B]; ac_rfl
    rw [hcomm] at h2M_lhs
    have hle_sub : 3 ^ Sstar + 1 ≤ 2 ^ M := hsub
    have hmul_x : (3 ^ Sstar + 1) * iterT t n ≤ 2 ^ M * iterT t n :=
      Nat.mul_le_mul_right _ hle_sub
    rw [Nat.add_mul, Nat.one_mul] at hmul_x
    have hle_prod : 2 ^ M * iterT (t + M) n ≤ 2 ^ M * iterT t n := by omega
    have hle_xt : iterT (t + M) n ≤ iterT t n := Nat.le_of_mul_le_mul_left hle_prod h2M_pos
    exact Nat.le_trans hle_xt (Nat.le_max_left _ _)

/-- **Regime I (Boundedness)**: Uniformly subcritical windows (`3 ^ Sstar < 2 ^ M`) force `BoundedOrbit n`. -/
theorem regime_I_subcritical_window_bounded {n k₀ M Sstar : Nat}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hsub : 3 ^ Sstar < 2 ^ M)
    (hwin : ∀ t : Nat, k₀ ≤ t → oddCount M (iterT t n) ≤ Sstar) :
    BoundedOrbit n := by
  let B0 := 2 ^ M * 3 ^ Sstar
  have hprefix : ∀ L : Nat, ∃ C : Nat, ∀ k : Nat, k < L → iterT k n ≤ C := by
    intro L
    induction L with
    | zero => exact ⟨0, fun _ hk => by omega⟩
    | succ L ih =>
      obtain ⟨C, hC⟩ := ih
      refine ⟨max C (iterT L n), fun k hk => ?_⟩
      by_cases hEq : k = L
      · subst hEq; exact Nat.le_max_right _ _
      · exact Nat.le_trans (hC k (by omega)) (Nat.le_max_left _ _)
  obtain ⟨C, hC⟩ := hprefix (k₀ + M)
  let B := max C B0
  refine ⟨B, fun k => ?_⟩
  by_cases hk : k < k₀ + M
  · exact Nat.le_trans (hC k hk) (Nat.le_max_left _ _)
  · have hq : ∀ q r : Nat, r < M → iterT (k₀ + r + q * M) n ≤ B := by
      intro q
      induction q with
      | zero =>
        intro r hr
        simp only [Nat.zero_mul, Nat.add_zero]
        exact Nat.le_trans (hC (k₀ + r) (by omega)) (Nat.le_max_left _ _)
      | succ q ih =>
        intro r hr
        have hidx : k₀ + r + (q + 1) * M = (k₀ + r + q * M) + M := by
          rw [Nat.succ_mul]; omega
        rw [hidx]
        have hstep := subcritical_window_step_bound hn hsub
          (hwin (k₀ + r + q * M) (by omega))
        have hih := ih r hr
        have hB0 : B0 ≤ B := Nat.le_max_right _ _
        omega
    let d := k - k₀
    have hd_eq : k = k₀ + d % M + (d / M) * M := by
      have hdiv := Nat.div_add_mod d M
      rw [Nat.mul_comm M (d / M)] at hdiv
      omega
    rw [hd_eq]
    exact hq (d / M) (d % M) (Nat.mod_lt d (by omega))

/-- **Regime I (Pointwise Exclusion of Aperiodic Sequences)**:
    Uniformly subcritical windows (`3 ^ Sstar < 2 ^ M`) force `EventuallyPeriodicParity n`. -/
theorem regime_I_subcritical_window_evPer {n k₀ M Sstar : Nat}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hsub : 3 ^ Sstar < 2 ^ M)
    (hwin : ∀ t : Nat, k₀ ≤ t → oddCount M (iterT t n) ≤ Sstar) :
    EventuallyPeriodicParity n := by
  rw [evPer_parity_iff_evPer_orbit, ← bounded_iff_evPer_orbit]
  exact regime_I_subcritical_window_bounded hn hM hsub hwin

/-- **Regime I (Global `oddCount` Difference Form)**:
    Equivalently, if `oddCount (t + M) n - oddCount t n ≤ Sstar` for all `t ≥ k₀` with `3 ^ Sstar < 2 ^ M`,
    then `EventuallyPeriodicParity n`. -/
theorem regime_I_subcritical_diff_evPer {n k₀ M Sstar : Nat}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hsub : 3 ^ Sstar < 2 ^ M)
    (hwin : ∀ t : Nat, k₀ ≤ t → oddCount (t + M) n - oddCount t n ≤ Sstar) :
    EventuallyPeriodicParity n := by
  apply regime_I_subcritical_window_evPer hn hM hsub
  intro t ht
  have hadd := oddCount_add t M n
  have h := hwin t ht
  omega

/-! ## Section 2: Regime II — Eventually Contractive-Block Sequences (Unbounded Density) -/

/-- Block decomposition along the trajectory of `n` starting at time `t 0 ≥ k₀`:
    each block `i` has `r i ≥ 1` odd steps (`x_i + 1 = 2^(r i) * u_i`, `u_i` odd)
    followed by `e i ≥ 1` even steps (`iterT (t i + r i) n = 2^(e i) * x_{i+1}`). -/
def HasOrbitBlockDecomposition (n k₀ : Nat) (t r e : Nat → Nat) : Prop :=
  k₀ ≤ t 0 ∧
  ∀ i : Nat,
    1 ≤ r i ∧ 1 ≤ e i ∧ t (i + 1) = t i + r i + e i ∧
    (∃ u : Nat, 1 ≤ u ∧ u % 2 = 1 ∧ iterT (t i) n + 1 = 2 ^ r i * u) ∧
    iterT (t i + r i) n = 2 ^ e i * iterT (t (i + 1)) n

/-- Every block transition in an orbit block decomposition satisfies the exact `x`-transition equation. -/
private theorem orbit_block_x_transition {n k₀ : Nat} {t r e : Nat → Nat}
    (hdec : HasOrbitBlockDecomposition n k₀ t r e) (i : Nat) :
    2 ^ (r i + e i) * iterT (t (i + 1)) n =
      3 ^ r i * iterT (t i) n + (3 ^ r i - 2 ^ r i) := by
  rcases (hdec.2 i) with ⟨hr, he, _, ⟨u, hu_pos, _, hxu⟩, hev⟩
  have hodd := odd_run_exact (r i) hu_pos hxu
  rw [← iterT_add, hev] at hodd
  have h2le3 : 2 ^ r i ≤ 3 ^ r i := Nat.pow_le_pow_left (by decide : 2 ≤ 3) (r i)
  have hmul : 2 ^ r i * (2 ^ e i * iterT (t (i + 1)) n + 1) = 2 ^ r i * (3 ^ r i * u) :=
    congrArg (2 ^ r i * ·) hodd
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, ← Nat.pow_add] at hmul
  have hR : 2 ^ r i * (3 ^ r i * u) = 3 ^ r i * (2 ^ r i * u) := by ac_rfl
  rw [hR, ← hxu, Nat.mul_add, Nat.mul_one] at hmul
  omega

/-- Any nonincreasing `Nat` sequence from `i₀` onward must eventually hit `x (i + 1) = x i`. -/
private theorem nonincreasing_seq_hits_eq (x : Nat → Nat) (i₀ : Nat)
    (hnoninc : ∀ i : Nat, i₀ ≤ i → x (i + 1) ≤ x i) :
    ∃ i : Nat, i₀ ≤ i ∧ x (i + 1) = x i := by
  have hgen : ∀ v j : Nat, x j = v → (∀ i : Nat, j ≤ i → x (i + 1) ≤ x i) →
      ∃ i : Nat, j ≤ i ∧ x (i + 1) = x i := by
    intro v
    induction v using Nat.strongRecOn with
    | _ v ih =>
      intro j hj hdec
      have hstep := hdec j (Nat.le_refl j)
      by_cases heq : x (j + 1) = x j
      · exact ⟨j, Nat.le_refl j, heq⟩
      · have hlt : x (j + 1) < v := by omega
        obtain ⟨i, hi_ge, hi_eq⟩ := ih (x (j + 1)) hlt (j + 1) rfl
          (fun m hm => hdec m (by omega))
        exact ⟨i, by omega, hi_eq⟩
  exact hgen (x i₀) i₀ rfl hnoninc

/-- **Regime II (Eventually Contractive-Block Sequences)**:
    If `1 ≤ n` has a block decomposition along its orbit after `k₀` whose blocks satisfy
    `3 ^ r i < 2 ^ (r i + e i)` for all `i ≥ i₀` (allowing `r i → ∞` and upper Banach density `1`),
    then `EventuallyPeriodicParity n`. -/
theorem regime_II_eventually_contractive_blocks_evPer {n k₀ i₀ : Nat} {t r e : Nat → Nat}
    (_hn : 1 ≤ n) (hdec : HasOrbitBlockDecomposition n k₀ t r e)
    (hcontr : ∀ i : Nat, i₀ ≤ i → 3 ^ r i < 2 ^ (r i + e i)) :
    EventuallyPeriodicParity n := by
  have hnoninc : ∀ i : Nat, i₀ ≤ i → iterT (t (i + 1)) n ≤ iterT (t i) n := by
    intro i hi
    have hr := (hdec.2 i).1
    have htr := orbit_block_x_transition hdec i
    exact contractive_block_nonincreasing hr (hcontr i hi) htr
  obtain ⟨i, _, heq⟩ := nonincreasing_seq_hits_eq (fun k => iterT (t k) n) i₀ hnoninc
  rw [evPer_parity_iff_evPer_orbit]
  have hbi := hdec.2 i
  refine ⟨t i, r i + e i, by omega, ?_⟩
  rw [← Nat.add_assoc, ← hbi.2.2.1]
  exact heq

/-! ## Section 3: Regime III — Unconditional & Post-Even-Quota Run-Length Reverse Caps -/

/-- A constant run of length `l` starting at step `k` (either all `1`s or all `0`s). -/
def ConstRun (k l n : Nat) : Prop :=
  (∀ j : Nat, j < l → parity (k + j) n = 1) ∨
  (∀ j : Nat, j < l → parity (k + j) n = 0)

/-- An all-`0` run of length `l` at step `k` implies `2 ^ l ∣ iterT k n`. -/
theorem all_zero_run_pow2_dvd :
    ∀ (l k n : Nat), (∀ j : Nat, j < l → parity (k + j) n = 0) → 2 ^ l ∣ iterT k n := by
  intro l
  induction l with
  | zero =>
    intro k n _
    simp
  | succ l ih =>
    intro k n hzero
    have hk0 : iterT k n % 2 = 0 := hzero 0 (by omega)
    have hnext : iterT (k + 1) n = iterT k n / 2 := by
      rw [iterT_succ_right]
      unfold T
      rw [if_pos hk0]
    have htail : ∀ j : Nat, j < l → parity ((k + 1) + j) n = 0 := by
      intro j hj
      have h := hzero (j + 1) (by omega)
      have hadd : k + (j + 1) = (k + 1) + j := by omega
      rwa [← hadd]
    rcases ih (k + 1) n htail with ⟨q, hq⟩
    rw [hnext] at hq
    refine ⟨q, ?_⟩
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ l) 2, Nat.mul_assoc, ← hq]
    omega

private theorem pow2_dvd_of_pow2_dvd_mul3 :
    ∀ (l m : Nat), 2 ^ l ∣ 3 * m → 2 ^ l ∣ m := by
  intro l
  induction l with
  | zero => intro m _; simp
  | succ l ih =>
    intro m hdvd
    rcases hdvd with ⟨q, hq⟩
    have hm_even : m % 2 = 0 := by
      have h2 : (2 ^ (l + 1) * q) % 2 = 0 := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ l) 2, Nat.mul_assoc]; omega
      omega
    have hq' : 3 * (m / 2) = 2 ^ l * q := by
      have hm_eq : m = 2 * (m / 2) := by omega
      have h2 : 2 ^ (l + 1) * q = 2 * (2 ^ l * q) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ l) 2, Nat.mul_assoc]
      have h3 : 3 * m = 2 * (3 * (m / 2)) := by omega
      rw [h3, h2] at hq
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hq
    rcases ih (m / 2) ⟨q, hq'⟩ with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ l) 2, Nat.mul_assoc]
    omega

/-- An all-`1` run of length `l` at step `k` implies `2 ^ l ∣ iterT k n + 1`. -/
theorem all_one_run_pow2_dvd :
    ∀ (l k n : Nat), (∀ j : Nat, j < l → parity (k + j) n = 1) → 2 ^ l ∣ iterT k n + 1 := by
  intro l
  induction l with
  | zero =>
    intro k n _
    simp
  | succ l ih =>
    intro k n hone
    have hk1 : iterT k n % 2 = 1 := hone 0 (by omega)
    have hk_ne0 : iterT k n % 2 ≠ 0 := by omega
    have hnext : iterT (k + 1) n + 1 = 3 * ((iterT k n + 1) / 2) := by
      rw [iterT_succ_right]
      unfold T
      rw [if_neg hk_ne0]
      omega
    have htail : ∀ j : Nat, j < l → parity ((k + 1) + j) n = 1 := by
      intro j hj
      have h := hone (j + 1) (by omega)
      have hadd : k + (j + 1) = (k + 1) + j := by omega
      rwa [← hadd]
    have hdvd_next := ih (k + 1) n htail
    rw [hnext] at hdvd_next
    have hdvd_half : 2 ^ l ∣ (iterT k n + 1) / 2 :=
      pow2_dvd_of_pow2_dvd_mul3 l ((iterT k n + 1) / 2) hdvd_next
    rcases hdvd_half with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ l) 2, Nat.mul_assoc, ← hq]
    omega

/-- Any constant run of length `l` at step `k` satisfies `2 ^ l ≤ iterT k n + 1`. -/
theorem constRun_pow2_le_iterT_add_one {k l n : Nat} (hn : 1 ≤ n) (hrun : ConstRun k l n) :
    2 ^ l ≤ iterT k n + 1 := by
  have hxt : 1 ≤ iterT k n := iterT_pos k hn
  rcases hrun with hone | hzero
  · have hdvd := all_one_run_pow2_dvd l k n hone
    exact Nat.le_of_dvd (by omega) hdvd
  · have hdvd := all_zero_run_pow2_dvd l k n hzero
    have hle : 2 ^ l ≤ iterT k n := Nat.le_of_dvd hxt hdvd
    omega

/-- **Regime IIIa (Unconditional Run-Length Reverse Cap)**:
    For every `n ≥ 1` and every constant run of length `l` starting at step `k`,
    `5 * l ≤ 5 * len2 n + 3 * k`. -/
theorem regime_III_unconditional_run_cap {k l n : Nat} (hn : 1 ≤ n) (hrun : ConstRun k l n) :
    5 * l ≤ 5 * len2 n + 3 * k := by
  have h2l := constRun_pow2_le_iterT_add_one hn hrun
  have henv := (iterT_sharp_pow32_envelope k hn).2.2.1
  have hn_lt : n < 2 ^ len2 n := (pow2_len2_bounds hn).2.2
  have hcomb : 2 ^ (k + l) ≤ 3 ^ k * 2 ^ len2 n := by
    rw [Nat.pow_add 2 k l]
    have h1 : 2 ^ k * 2 ^ l ≤ 2 ^ k * (iterT k n + 1) := Nat.mul_le_mul_left _ h2l
    have h2 : 3 ^ k * (n + 1) ≤ 3 ^ k * 2 ^ len2 n := Nat.mul_le_mul_left _ (by omega)
    exact Nat.le_trans h1 (Nat.le_trans henv h2)
  have hp5 : (2 ^ (k + l)) ^ 5 ≤ (3 ^ k * 2 ^ len2 n) ^ 5 := Nat.pow_le_pow_left hcomb 5
  rw [← Nat.pow_mul 2 (k + l) 5, Nat.mul_pow (3 ^ k) (2 ^ len2 n) 5,
      ← Nat.pow_mul 3 k 5, ← Nat.pow_mul 2 (len2 n) 5] at hp5
  have h35 : 3 ^ (k * 5) ≤ 2 ^ (8 * k) := by
    have hb : (3 ^ 5) ^ k ≤ (2 ^ 8) ^ k := Nat.pow_le_pow_left (by decide : 3 ^ 5 ≤ 2 ^ 8) k
    rw [← Nat.pow_mul 3 5 k, ← Nat.pow_mul 2 8 k, Nat.mul_comm 5 k] at hb
    exact hb
  have hle_exp : 2 ^ ((k + l) * 5) ≤ 2 ^ (8 * k + len2 n * 5) := by
    rw [Nat.pow_add 2]
    exact Nat.le_trans hp5 (Nat.mul_le_mul_right _ h35)
  have hexp : (k + l) * 5 ≤ 8 * k + len2 n * 5 := by
    rcases Nat.lt_or_ge (8 * k + len2 n * 5) ((k + l) * 5) with hbad | hok
    · exfalso
      have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hbad
      rw [Nat.pow_succ] at hp
      have hpos : 1 ≤ 2 ^ (8 * k + len2 n * 5) := Nat.pow_pos (by decide)
      omega
    · exact hok
  omega

/-- **Regime IIIb (Post-Even-Quota Run-Length Reverse Cap)**:
    Whenever `len2 n ≤ k - oddCount k n`, every constant run of length `l` starting at step `k`
    satisfies `5 * l ≤ 3 * oddCount k n + 5`. -/
theorem regime_III_post_even_quota_run_cap {k l n : Nat} (hn : 1 ≤ n)
    (heven : len2 n ≤ k - oddCount k n) (hrun : ConstRun k l n) :
    5 * l ≤ 3 * oddCount k n + 5 := by
  have h2l := constRun_pow2_le_iterT_add_one hn hrun
  have hdrop := (iterT_post_even_quota_exponential_drop hn heven).1
  have hcomb : 2 ^ (oddCount k n + l) ≤ 2 * 3 ^ oddCount k n := by
    rw [Nat.pow_add 2]
    exact Nat.le_trans (Nat.mul_le_mul_left _ h2l) hdrop
  have hp5 : (2 ^ (oddCount k n + l)) ^ 5 ≤ (2 * 3 ^ oddCount k n) ^ 5 :=
    Nat.pow_le_pow_left hcomb 5
  rw [← Nat.pow_mul 2 (oddCount k n + l) 5, Nat.mul_pow 2 (3 ^ oddCount k n) 5,
      ← Nat.pow_mul 3 (oddCount k n) 5] at hp5
  have h35 : 3 ^ (oddCount k n * 5) ≤ 2 ^ (8 * oddCount k n) := by
    have hb : (3 ^ 5) ^ oddCount k n ≤ (2 ^ 8) ^ oddCount k n :=
      Nat.pow_le_pow_left (by decide : 3 ^ 5 ≤ 2 ^ 8) (oddCount k n)
    rw [← Nat.pow_mul 3 5, ← Nat.pow_mul 2 8, Nat.mul_comm 5] at hb
    exact hb
  have hle_exp : 2 ^ ((oddCount k n + l) * 5) ≤ 2 ^ (5 + 8 * oddCount k n) := by
    rw [Nat.pow_add 2]
    exact Nat.le_trans hp5 (Nat.mul_le_mul_left (2 ^ 5) h35)
  have hexp : (oddCount k n + l) * 5 ≤ 5 + 8 * oddCount k n := by
    rcases Nat.lt_or_ge (5 + 8 * oddCount k n) ((oddCount k n + l) * 5) with hbad | hok
    · exfalso
      have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hbad
      rw [Nat.pow_succ] at hp
      have hpos : 1 ≤ 2 ^ (5 + 8 * oddCount k n) := Nat.pow_pos (by decide)
      omega
    · exact hok
  omega

/-- **Regime IIIc (Pointwise Exclusion of Eventually-All-`1` Parity Sequences)**:
    No `n : Nat` can have `parity k n = 1` for all `k ≥ k₀`. -/
theorem no_eventually_all_one_parity (n k₀ : Nat) :
    ¬ (∀ k : Nat, k₀ ≤ k → parity k n = 1) := by
  intro hall
  let r := iterT k₀ n + 1
  have hr : ∀ j : Nat, j < r → parity (k₀ + j) n = 1 := fun j _ => hall (k₀ + j) (by omega)
  have hdvd := all_one_run_pow2_dvd r k₀ n hr
  have hle : 2 ^ r ≤ r := Nat.le_of_dvd (by dsimp only [r]; omega) hdvd
  have hlt : ∀ m : Nat, m < 2 ^ m := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      have hp : 1 ≤ 2 ^ m := Nat.pow_pos (by decide)
      rw [Nat.pow_succ]; omega
  have := hlt r
  omega

private theorem oddCount_le_k_b1 : ∀ k n : Nat, oddCount k n ≤ k := by
  intro k
  induction k with
  | zero => intro _; simp [oddCount]
  | succ k ih =>
    intro n
    simp only [oddCount]
    have hp : parity k n ≤ 1 := by unfold parity; omega
    have hrec := ih n
    omega

/-- Auxiliary: if `b(n)` has infinitely many `0`s, the even-step quota `Q ≤ k - oddCount k n`
    is eventually reached. -/
theorem eventually_even_quota_of_inf_zeros {n : Nat}
    (hzeros : ∀ K : Nat, ∃ j : Nat, K ≤ j ∧ parity j n = 0) :
    ∀ Q : Nat, ∃ k₀ : Nat, ∀ k : Nat, k₀ ≤ k → Q ≤ k - oddCount k n := by
  have heven_mono : ∀ k : Nat, k - oddCount k n ≤ (k + 1) - oddCount (k + 1) n := by
    intro k
    have hSk := oddCount_le_k_b1 k n
    simp only [oddCount]
    have hp : parity k n ≤ 1 := by unfold parity; omega
    omega
  have heven_mono_le : ∀ a b : Nat, a ≤ b → a - oddCount a n ≤ b - oddCount b n := by
    intro a b hab
    have hd : ∀ d : Nat, a - oddCount a n ≤ (a + d) - oddCount (a + d) n := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have hs : a + (d + 1) = (a + d) + 1 := by omega
        rw [hs]
        exact Nat.le_trans ih (heven_mono (a + d))
    have hb : b = a + (b - a) := by omega
    rw [hb]; exact hd (b - a)
  intro Q
  induction Q with
  | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
  | succ Q ih =>
    obtain ⟨k₁, hk₁⟩ := ih
    obtain ⟨j, hj_ge, hj0⟩ := hzeros k₁
    have hSj := oddCount_le_k_b1 j n
    have hprev := hk₁ j hj_ge
    have hstep : Q + 1 ≤ (j + 1) - oddCount (j + 1) n := by
      simp only [oddCount, hj0, Nat.add_zero]
      omega
    exact ⟨j + 1, fun k hk => Nat.le_trans hstep (heven_mono_le (j + 1) k hk)⟩

/-- **Regime IIId (Pointwise Exclusion of Lacunary / Supercritical-Run Sequences)**:
    No `n ≥ 1` can simultaneously have infinitely many zeros and arbitrarily late supercritical
    constant runs violating `5 * l ≤ 3 * oddCount k n + 5`. -/
theorem no_inf_zeros_and_late_supercritical_run {n : Nat} (hn : 1 ≤ n)
    (hzeros : ∀ K : Nat, ∃ j : Nat, K ≤ j ∧ parity j n = 0)
    (hrun_viol : ∀ K : Nat, ∃ k l : Nat, K ≤ k ∧ ConstRun k l n ∧ 3 * oddCount k n + 5 < 5 * l) :
    False := by
  obtain ⟨k₀, hk₀⟩ := eventually_even_quota_of_inf_zeros hzeros (len2 n)
  obtain ⟨k, l, hk_ge, hrun, hbad⟩ := hrun_viol k₀
  have hcap := regime_III_post_even_quota_run_cap hn (hk₀ k hk_ge) hrun
  omega

/-! ## Section 4: Master Bundled Theorem (`bernstein_aperiodic_three_regime_exclusion`) -/

/-- **Draft 1 Master Theorem (`bernstein_aperiodic_three_regime_exclusion`)**:
    For every `n ≥ 1`:
    1. (**Regime I**) Uniformly subcritical windows (`3 ^ Sstar < 2 ^ M`) imply `EventuallyPeriodicParity n`;
    2. (**Regime II**) Eventually contractive orbit block decompositions (`3 ^ r i < 2 ^ (r i + e i)` for `i ≥ i₀`)
       imply `EventuallyPeriodicParity n`;
    3. (**Regime III**) Every constant run of length `l` at step `k` satisfies `5 * l ≤ 5 * len2 n + 3 * k`
       unconditionally, `5 * l ≤ 3 * oddCount k n + 5` once `len2 n ≤ k - oddCount k n`, and `n` cannot be
       eventually all-`1` (`¬ ∀ k ≥ k₀, parity k n = 1`). -/
theorem bernstein_aperiodic_three_regime_exclusion {n : Nat} (hn : 1 ≤ n) :
    (∀ k₀ M Sstar : Nat, 1 ≤ M → 3 ^ Sstar < 2 ^ M →
      (∀ t : Nat, k₀ ≤ t → oddCount M (iterT t n) ≤ Sstar) →
      EventuallyPeriodicParity n) ∧
    (∀ k₀ i₀ : Nat, ∀ t r e : Nat → Nat,
      HasOrbitBlockDecomposition n k₀ t r e →
      (∀ i : Nat, i₀ ≤ i → 3 ^ r i < 2 ^ (r i + e i)) →
      EventuallyPeriodicParity n) ∧
    (∀ k l : Nat, ConstRun k l n → 5 * l ≤ 5 * len2 n + 3 * k) ∧
    (∀ k l : Nat, len2 n ≤ k - oddCount k n → ConstRun k l n → 5 * l ≤ 3 * oddCount k n + 5) ∧
    (∀ k₀ : Nat, ¬ (∀ k : Nat, k₀ ≤ k → parity k n = 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k₀ M Sstar hM hsub hwin
    exact regime_I_subcritical_window_evPer hn hM hsub hwin
  · intro k₀ i₀ t r e hdec hcontr
    exact regime_II_eventually_contractive_blocks_evPer hn hdec hcontr
  · intro k l hrun
    exact regime_III_unconditional_run_cap hn hrun
  · intro k l heven hrun
    exact regime_III_post_even_quota_run_cap hn heven hrun
  · intro k₀
    exact no_eventually_all_one_parity n k₀

end CollatzResearch
