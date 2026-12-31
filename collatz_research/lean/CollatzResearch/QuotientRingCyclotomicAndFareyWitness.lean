import CollatzResearch.BlockCircuitExact
import CollatzResearch.DualValuationAndAdelicObstruction
import CollatzResearch.AntipodalAndCyclotomicObstruction
import CollatzResearch.MixedCircuitAndAdelicBounds
import CollatzResearch.FareyTowerAndZeroRhinCycleExclusion
import CollatzResearch.EliahouDistinctProductAndBoundedRCollapse

/-!
# Round 2 Draft 3 (Route B1 + B2): Quotient-Ring Bridge, General `q`-Prime Cyclotomic Split, Equal-`e` Reduction, and Farey Upper-Convergent Witness

Pure `Init` Lean 4 formalization (zero Mathlib, zero `sorryAx`, zero custom axioms,
zero `native_decide`, zero enumeration) of:
1. **Theorem 3.1 (`quotient_ring_waveSum_equiv` & `iterT_min_cycle_quotient_ring_bridge`)**:
   Positive-coefficient univariate polynomial `polyQ` and homogenized Bézout form `polyQTilde`,
   establishing `D ∣ waveSum bs ↔ D ∣ polyQ bs U₀ ↔ D ∣ polyQTilde bs a b` for `1 < D` and
   bridging directly onto `iterT_min_cycle_to_validChain` (where `2 ≤ n` forces `5 ≤ D`).
2. **Theorem 3.2 (`cycle_prime_cyclotomic_split_exact` & `constant_e_reduced_cycle_and_e2_v3_lock`)**:
   General prime `q` cyclotomic split on `iterT (q * k₀) n = n` with zero Farey-threshold premise,
   plus equal-`e` block reduction and `e = 2` exact `v_3(b.u) = 1` lock.
3. **Theorem 3.3 (`farey_upper_convergent_unclosability_witness`)**:
   Constructive Farey upper-convergent witness family proving simultaneous satisfiability of
   Simons–de Weger, Eliahou 9th-power, and `Log23IrrationalityMeasure A C₁` for arbitrarily large `xmin`.
-/

namespace CollatzResearch

/-! ## Shared Helpers: Pure `Nat` Pigeonhole, Modular Inverse, Bézout, and Bernoulli -/

private theorem pigeonhole_nat_r2b (M : Nat) :
    ∀ f : Nat → Nat, (∀ i, i ≤ M → f i < M) →
      ∃ i j, i < j ∧ j ≤ M ∧ f i = f j := by
  induction M with
  | zero =>
    intro f hf
    have := hf 0 (Nat.le_refl 0)
    omega
  | succ M ih =>
    intro f hf
    by_cases hhit : ∃ a, a ≤ M + 1 ∧ f a = M
    · rcases hhit with ⟨a, ha_le, hfa⟩
      by_cases hhit2 : ∃ b, b ≤ M + 1 ∧ b ≠ a ∧ f b = M
      · rcases hhit2 with ⟨b, hb_le, hne, hfb⟩
        by_cases hlt : a < b
        · exact ⟨a, b, hlt, hb_le, by rw [hfa, hfb]⟩
        · exact ⟨b, a, by omega, ha_le, by rw [hfb, hfa]⟩
      · let g : Nat → Nat := fun i => if i < a then f i else f (i + 1)
        have hg : ∀ i, i ≤ M → g i < M := by
          intro i hi
          simp only [g]
          by_cases hia : i < a
          · simp only [hia, ite_true]
            have hlt := hf i (by omega)
            have hne : f i ≠ M := fun heq => hhit2 ⟨i, by omega, by omega, heq⟩
            omega
          · simp only [hia, ite_false]
            have hlt := hf (i + 1) (by omega)
            have hne : f (i + 1) ≠ M := fun heq => hhit2 ⟨i + 1, by omega, by omega, heq⟩
            omega
        obtain ⟨i, j, hij, hj_le, hgeq⟩ := ih g hg
        let pi := if i < a then i else i + 1
        let pj := if j < a then j else j + 1
        refine ⟨pi, pj, ?_, ?_, ?_⟩
        · simp only [pi, pj]
          split <;> split <;> omega
        · simp only [pj]
          split <;> omega
        · simp only [pi, pj]
          by_cases hia : i < a <;> by_cases hja : j < a <;>
            simp [g, hia, hja] at hgeq ⊢ <;> exact hgeq
    · have hf' : ∀ i, i ≤ M → f i < M := by
        intro i hi
        have hlt := hf i (by omega)
        have hne : f i ≠ M := fun heq => hhit ⟨i, by omega, heq⟩
        omega
      obtain ⟨i, j, hij, hj_le, heq⟩ := ih f hf'
      exact ⟨i, j, hij, by omega, heq⟩

private theorem dvd_sub_of_mod_eq {x y D : Nat} (hD : 0 < D) (hle : y ≤ x)
    (hmod : x % D = y % D) : D ∣ x - y := by
  have hx := Nat.div_add_mod x D
  have hy := Nat.div_add_mod y D
  have hq : y / D ≤ x / D := by
    rcases Nat.lt_or_ge (x / D) (y / D) with hbad | hok
    · exfalso
      have h1 : x / D + 1 ≤ y / D := hbad
      have h2 := Nat.mul_le_mul_left D h1
      rw [Nat.mul_add, Nat.mul_one] at h2
      have hx_mod := Nat.mod_lt x hD
      omega
    · exact hok
  refine ⟨x / D - y / D, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

private theorem coprime_pow_right_r2 {x y : Nat}
    (hcop : ∀ d, d ∣ x → d ∣ y → d = 1) :
    ∀ n d, d ∣ x → d ∣ y ^ n → d = 1 := by
  intro n
  induction n with
  | zero =>
    intro d _ hd1
    have hle : d ≤ 1 := Nat.le_of_dvd (by decide) hd1
    rcases hd1 with ⟨q, hq⟩
    cases d with
    | zero => simp at hq
    | succ d' => omega
  | succ n ih =>
    intro d hdx hdp
    rw [Nat.pow_succ] at hdp
    have hcop_dy : ∀ t, t ∣ d → t ∣ y → t = 1 := fun t htd hty =>
      hcop t (Nat.dvd_trans htd hdx) hty
    have hdn : d ∣ y ^ n := by
      rw [Nat.mul_comm] at hdp
      exact euclid_coprime_dvd hcop_dy hdp
    exact ih d hdx hdn

private theorem odd_coprime_two {D : Nat} (hodd : D % 2 = 1) :
    ∀ d : Nat, d ∣ D → d ∣ 2 → d = 1 := by
  intro d hdD hd2
  have hd_odd : d % 2 = 1 := by
    rcases hdD with ⟨q, hq⟩
    have hm := Nat.mul_mod d q 2
    rw [← hq, hodd] at hm
    by_cases h0 : d % 2 = 0
    · rw [h0] at hm; simp at hm
    · omega
  have hle : d ≤ 2 := Nat.le_of_dvd (by decide) hd2
  rcases hd2 with ⟨q, hq⟩
  cases d with
  | zero => simp at hq
  | succ d' => omega

private theorem not_dvd3_coprime_three {D : Nat} (h3 : D % 3 ≠ 0) :
    ∀ d : Nat, d ∣ D → d ∣ 3 → d = 1 := by
  intro d hdD hd3
  have hd_n3 : d % 3 ≠ 0 := by
    intro h0
    rcases hdD with ⟨q, hq⟩
    have hm := Nat.mul_mod d q 3
    rw [← hq, h0] at hm
    simp at hm
    exact h3 hm
  have hle : d ≤ 3 := Nat.le_of_dvd (by decide) hd3
  rcases hd3 with ⟨q, hq⟩
  cases d with
  | zero => simp at hq
  | succ d' =>
    cases d' with
    | zero => rfl
    | succ d'' =>
      cases d'' with
      | zero => omega
      | succ d''' => omega

private theorem bezout_of_gcd_eq_one {k S : Nat} (hS : 1 ≤ S) (_hSk : S ≤ k)
    (hgcd : Nat.gcd k S = 1) :
    ∃ a b : Nat, a * k = b * S + 1 := by
  by_cases hS1 : S = 1
  · subst hS1
    exact ⟨1, k - 1, by omega⟩
  · have hS2 : 2 ≤ S := by omega
    have hcop : ∀ d : Nat, d ∣ S → d ∣ k → d = 1 := by
      intro d hdS hdk
      have hdg := Nat.dvd_gcd hdk hdS
      rw [hgcd] at hdg
      have hle : d ≤ 1 := Nat.le_of_dvd (by decide) hdg
      rcases hdg with ⟨q, hq⟩
      cases d with
      | zero => simp at hq
      | succ _ => omega
    let f : Nat → Nat := fun t => if t = S then 1 else (t * k) % S
    have hf : ∀ t : Nat, t ≤ S → f t < S := by
      intro t _
      dsimp only [f]
      split
      · omega
      · exact Nat.mod_lt _ (by omega)
    obtain ⟨i, j, hij, hjS, hfeq⟩ := pigeonhole_nat_r2b S f hf
    by_cases hj_lt : j < S
    · exfalso
      have hi_ne : i ≠ S := by omega
      have hj_ne : j ≠ S := by omega
      dsimp only [f] at hfeq
      rw [if_neg hi_ne, if_neg hj_ne] at hfeq
      have hle_ij : i * k ≤ j * k := Nat.mul_le_mul_right k (by omega)
      have hdvd_diff : S ∣ (j - i) * k := by
        rw [Nat.mul_sub_right_distrib]
        exact dvd_sub_of_mod_eq (by omega) hle_ij hfeq.symm
      have hdvd_ji : S ∣ j - i := by
        rw [Nat.mul_comm] at hdvd_diff
        exact euclid_coprime_dvd hcop hdvd_diff
      have hle_ji := Nat.le_of_dvd (by omega) hdvd_ji
      omega
    · have hj_eq : j = S := by omega
      have hi_ne : i ≠ S := by omega
      dsimp only [f] at hfeq
      rw [if_neg hi_ne, if_pos hj_eq] at hfeq
      refine ⟨i, i * k / S, ?_⟩
      have hdiv := Nat.div_add_mod (i * k) S
      rw [hfeq, Nat.mul_comm S (i * k / S)] at hdiv
      exact hdiv.symm

private theorem pow_mod_congr {a b D : Nat} (h : a % D = b % D) :
    ∀ n : Nat, (a ^ n) % D = (b ^ n) % D := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, Nat.mul_mod (b ^ n) b D, ih, h]

private theorem mul_mod_congr_left {a₁ a₂ c D : Nat} (h : a₁ % D = a₂ % D) :
    (a₁ * c) % D = (a₂ * c) % D := by
  rw [Nat.mul_mod, h, ← Nat.mul_mod]

private theorem add_mod_congr {a₁ a₂ b₁ b₂ D : Nat} (ha : a₁ % D = a₂ % D) (hb : b₁ % D = b₂ % D) :
    (a₁ + b₁) % D = (a₂ + b₂) % D := by
  rw [Nat.add_mod, ha, hb, ← Nat.add_mod]

private theorem mod_eq_cancel_coprime {M x y D : Nat} (hD : 1 ≤ D)
    (hcop : ∀ d, d ∣ D → d ∣ M → d = 1)
    (h : (M * x) % D = (M * y) % D) :
    x % D = y % D := by
  let rx := x % D
  let ry := y % D
  have hrx_lt : rx < D := Nat.mod_lt _ (by omega)
  have hry_lt : ry < D := Nat.mod_lt _ (by omega)
  have hmod : (M * rx) % D = (M * ry) % D := by
    dsimp only [rx, ry]
    rw [Nat.mul_mod M (x % D) D, Nat.mod_mod, ← Nat.mul_mod,
        Nat.mul_mod M (y % D) D, Nat.mod_mod, ← Nat.mul_mod]
    exact h
  have hdvd_diff : ∀ a b : Nat, a ≤ b → b < D → (M * a) % D = (M * b) % D → a = b := by
    intro a b hab hbD heq
    by_cases hlt : a < b
    · exfalso
      have hdvd : D ∣ M * (b - a) := by
        rw [Nat.mul_sub_left_distrib]
        exact dvd_sub_of_mod_eq (by omega) (Nat.mul_le_mul_left M hab) heq.symm
      have hdvd_ba : D ∣ b - a := euclid_coprime_dvd hcop hdvd
      have hle_ba := Nat.le_of_dvd (by omega) hdvd_ba
      omega
    · omega
  by_cases hle : rx ≤ ry
  · exact hdvd_diff rx ry hle hry_lt hmod
  · exact (hdvd_diff ry rx (by omega) hrx_lt hmod.symm).symm

/-! ## Theorem 3.1: Quotient-Ring Collapse & `iterT_min_cycle_to_validChain` Bridge -/

/-- Single-block univariate polynomial `∑_{j=0}^{r-1} U^{S*(r - j) + k*j}`. -/
def blockPolyQ (k S : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | r + 1, U => U ^ (S * (r + 1)) + U ^ k * blockPolyQ k S r U

/-- Shifted univariate block-list polynomial. -/
def polyQAux (k S : Nat) : List Block → Nat → Nat
  | [], _ => 0
  | b :: bs, U =>
      U ^ (k * sumR bs) * blockPolyQ k S b.r U +
      U ^ (S * (b.r + b.e)) * polyQAux k S bs U

/-- Positive-coefficient univariate polynomial `Q_{bs}(U)` for `bs`. -/
def polyQ (bs : List Block) (U : Nat) : Nat :=
  polyQAux (sumRE bs) (sumR bs) bs U

/-- Homogenized single-block Bézout sum for degree ceiling `dQ`. -/
def blockPolyQTilde (dQ a b k S shift : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 =>
      3 ^ (a * (shift + S * (r + 1))) * 2 ^ (b * (dQ - (shift + S * (r + 1)))) +
      blockPolyQTilde dQ a b k S (shift + k) r

/-- Homogenized Bézout form auxiliary recursion. -/
def polyQTildeAux (dQ a b k S shift : Nat) : List Block → Nat
  | [] => 0
  | blk :: rest =>
      blockPolyQTilde dQ a b k S (shift + k * sumR rest) blk.r +
      polyQTildeAux dQ a b k S (shift + S * (blk.r + blk.e)) rest

/-- Homogenized Bézout scalar `Q̃_{bs}(a, b)` with degree ceiling `dQ = 3 * sumRE bs * sumR bs`. -/
def polyQTilde (bs : List Block) (a b : Nat) : Nat :=
  polyQTildeAux (3 * sumRE bs * sumR bs) a b (sumRE bs) (sumR bs) 0 bs

private theorem blockPolyQ_mod_equiv {k S D U : Nat} (_hD : 1 ≤ D)
    (hUS : (U ^ S) % D = 2 % D) (hUk : (U ^ k) % D = 3 % D) :
    ∀ r : Nat, blockPolyQ k S r U % D = (2 * (3 ^ r - 2 ^ r)) % D := by
  intro r
  induction r with
  | zero => simp [blockPolyQ]
  | succ r ih =>
    simp only [blockPolyQ]
    have h2le3 : 2 ^ r ≤ 3 ^ r := Nat.pow_le_pow_left (by decide) r
    have h2le3' : 2 ^ (r + 1) ≤ 3 ^ (r + 1) := Nat.pow_le_pow_left (by decide) (r + 1)
    have hterm1 : (U ^ (S * (r + 1))) % D = (2 ^ (r + 1)) % D := by
      rw [Nat.pow_mul]; exact pow_mod_congr hUS (r + 1)
    have hterm2 : (U ^ k * blockPolyQ k S r U) % D = (3 * (2 * (3 ^ r - 2 ^ r))) % D := by
      rw [Nat.mul_mod, hUk, ih, ← Nat.mul_mod]
    rw [add_mod_congr hterm1 hterm2]
    congr 1
    rw [Nat.pow_succ 2 r, Nat.pow_succ 3 r, Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
    have hmul : 3 * (2 * 2 ^ r) ≤ 3 * (2 * 3 ^ r) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left 2 h2le3)
    omega

private theorem polyQAux_mod_equiv {k S D U : Nat} (hD : 1 ≤ D)
    (hUS : (U ^ S) % D = 2 % D) (hUk : (U ^ k) % D = 3 % D) :
    ∀ bs : List Block, polyQAux k S bs U % D = (2 * waveSum bs) % D := by
  intro bs
  induction bs with
  | nil => simp [polyQAux, waveSum]
  | cons blk rest ih =>
    simp only [polyQAux, waveSum]
    have h1a : (U ^ (k * sumR rest)) % D = (3 ^ sumR rest) % D := by
      rw [Nat.pow_mul]; exact pow_mod_congr hUk (sumR rest)
    have h1b : blockPolyQ k S blk.r U % D = (2 * (3 ^ blk.r - 2 ^ blk.r)) % D :=
      blockPolyQ_mod_equiv hD hUS hUk blk.r
    have h1 : (U ^ (k * sumR rest) * blockPolyQ k S blk.r U) % D =
        (3 ^ sumR rest * (2 * (3 ^ blk.r - 2 ^ blk.r))) % D := by
      rw [Nat.mul_mod, h1a, h1b, ← Nat.mul_mod]
    have h2a : (U ^ (S * (blk.r + blk.e))) % D = (2 ^ (blk.r + blk.e)) % D := by
      rw [Nat.pow_mul]; exact pow_mod_congr hUS (blk.r + blk.e)
    have h2 : (U ^ (S * (blk.r + blk.e)) * polyQAux k S rest U) % D =
        (2 ^ (blk.r + blk.e) * (2 * waveSum rest)) % D := by
      rw [Nat.mul_mod, h2a, ih, ← Nat.mul_mod]
    rw [add_mod_congr h1 h2]
    congr 1
    rw [Nat.mul_add]
    ac_rfl

private theorem monomial_tilde_mod {dQ a b D U₀ : Nat}
    (hU : (2 ^ b * U₀) % D = (3 ^ a) % D) :
    ∀ deg : Nat, deg ≤ dQ →
      (2 ^ (b * dQ) * U₀ ^ deg) % D = (3 ^ (a * deg) * 2 ^ (b * (dQ - deg))) % D := by
  intro deg hle
  have hsplit : b * dQ = b * (dQ - deg) + b * deg := by
    rw [← Nat.mul_add]; congr 1; omega
  rw [hsplit, Nat.pow_add 2]
  have hL : 2 ^ (b * (dQ - deg)) * 2 ^ (b * deg) * U₀ ^ deg =
      2 ^ (b * (dQ - deg)) * ((2 ^ b * U₀) ^ deg) := by
    rw [Nat.mul_pow, ← Nat.pow_mul 2 b deg]; ac_rfl
  rw [hL]
  have hpow := pow_mod_congr hU deg
  rw [Nat.pow_mul 3 a deg]
  rw [Nat.mul_mod, hpow, ← Nat.mul_mod]
  ac_rfl

private theorem blockPolyQTilde_mod {dQ a b k S D U₀ : Nat} (hSk : S ≤ k)
    (hU : (2 ^ b * U₀) % D = (3 ^ a) % D) :
    ∀ r shift : Nat, shift + k * r ≤ dQ →
      (2 ^ (b * dQ) * (U₀ ^ shift * blockPolyQ k S r U₀)) % D =
        blockPolyQTilde dQ a b k S shift r % D := by
  intro r
  induction r with
  | zero => intro shift _; simp [blockPolyQ, blockPolyQTilde]
  | succ r ih =>
    intro shift hbound
    simp only [blockPolyQ, blockPolyQTilde]
    have hdeg1 : shift + S * (r + 1) ≤ dQ := by
      have hSr : S * (r + 1) ≤ k * (r + 1) := Nat.mul_le_mul_right (r + 1) hSk
      omega
    have hpow1 : U₀ ^ shift * U₀ ^ (S * (r + 1)) = U₀ ^ (shift + S * (r + 1)) := by
      rw [← Nat.pow_add]
    have ht1 := monomial_tilde_mod hU (shift + S * (r + 1)) hdeg1
    rw [← hpow1] at ht1
    have hbound2 : (shift + k) + k * r ≤ dQ := by
      have hk : k * (r + 1) = k + k * r := by rw [Nat.mul_add, Nat.mul_one]; omega
      omega
    have ht2 := ih (shift + k) hbound2
    have hpow2 : U₀ ^ shift * (U₀ ^ k * blockPolyQ k S r U₀) =
        U₀ ^ (shift + k) * blockPolyQ k S r U₀ := by
      rw [← Nat.mul_assoc, ← Nat.pow_add]
    rw [← hpow2] at ht2
    rw [Nat.mul_add, Nat.mul_add]
    exact add_mod_congr ht1 ht2

private theorem polyQTildeAux_mod {dQ a b k S D U₀ : Nat} (hSk : S ≤ k)
    (hU : (2 ^ b * U₀) % D = (3 ^ a) % D) :
    ∀ bs : List Block, ∀ shift : Nat, shift + k * sumR bs + S * sumRE bs ≤ dQ →
      (2 ^ (b * dQ) * (U₀ ^ shift * polyQAux k S bs U₀)) % D =
        polyQTildeAux dQ a b k S shift bs % D := by
  intro bs
  induction bs with
  | nil => intro shift _; simp [polyQAux, polyQTildeAux]
  | cons blk rest ih =>
    intro shift hbound
    simp only [polyQAux, polyQTildeAux]
    have hsumR : sumR (blk :: rest) = blk.r + sumR rest := rfl
    have hsumRE : sumRE (blk :: rest) = (blk.r + blk.e) + sumRE rest := rfl
    have hb1 : (shift + k * sumR rest) + k * blk.r ≤ dQ := by
      have hk : k * sumR (blk :: rest) = k * blk.r + k * sumR rest := by
        rw [hsumR, Nat.mul_add]
      omega
    have h1 := blockPolyQTilde_mod hSk hU blk.r (shift + k * sumR rest) hb1
    have hpow1 : U₀ ^ shift * (U₀ ^ (k * sumR rest) * blockPolyQ k S blk.r U₀) =
        U₀ ^ (shift + k * sumR rest) * blockPolyQ k S blk.r U₀ := by
      rw [← Nat.mul_assoc, ← Nat.pow_add]
    rw [← hpow1] at h1
    have hb2 : (shift + S * (blk.r + blk.e)) + k * sumR rest + S * sumRE rest ≤ dQ := by
      have hSre : S * sumRE (blk :: rest) = S * (blk.r + blk.e) + S * sumRE rest := by
        rw [hsumRE, Nat.mul_add]
      have hk : k * sumR (blk :: rest) = k * blk.r + k * sumR rest := by
        rw [hsumR, Nat.mul_add]
      omega
    have h2 := ih (shift + S * (blk.r + blk.e)) hb2
    have hpow2 : U₀ ^ shift * (U₀ ^ (S * (blk.r + blk.e)) * polyQAux k S rest U₀) =
        U₀ ^ (shift + S * (blk.r + blk.e)) * polyQAux k S rest U₀ := by
      rw [← Nat.mul_assoc, ← Nat.pow_add]
    rw [← hpow2] at h2
    rw [Nat.mul_add, Nat.mul_add]
    exact add_mod_congr h1 h2

private theorem pow_lt_pow_left_r2 {a b : Nat} (hlt : a < b) :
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

private theorem pow2_lt_pow3_of_ge2 {s : Nat} (hs : 2 ≤ s) : 2 ^ s < 3 ^ s :=
  pow_lt_pow_left_r2 (by decide) s (by omega)

/-- Theorem 3.1a: Boundary-fixed quotient-ring polynomial equivalence (`1 < D`). -/
theorem quotient_ring_waveSum_equiv (b0 : Block) (rest : List Block)
    (hall : ∀ b ∈ b0 :: rest, 1 ≤ b.r ∧ 1 ≤ b.e)
    (hlt : 3 ^ sumR (b0 :: rest) < 2 ^ sumRE (b0 :: rest))
    (hD_gt1 : 1 < 2 ^ sumRE (b0 :: rest) - 3 ^ sumR (b0 :: rest))
    (_hcop : Nat.gcd (sumRE (b0 :: rest)) (sumR (b0 :: rest)) = 1)
    {a b : Nat} (hbez : a * sumRE (b0 :: rest) = b * sumR (b0 :: rest) + 1) :
    let D := 2 ^ sumRE (b0 :: rest) - 3 ^ sumR (b0 :: rest)
    ∃ U₀ : Nat, 1 ≤ U₀ ∧ U₀ < D ∧
      (2 ^ b * U₀) % D = (3 ^ a) % D ∧
      (∀ U' : Nat, U' < D → (2 ^ b * U') % D = (3 ^ a) % D → U' = U₀) ∧
      (U₀ ^ sumR (b0 :: rest)) % D = 2 % D ∧
      (U₀ ^ sumRE (b0 :: rest)) % D = 3 % D ∧
      polyQ (b0 :: rest) U₀ % D = (2 * waveSum (b0 :: rest)) % D ∧
      (D ∣ waveSum (b0 :: rest) ↔ D ∣ polyQ (b0 :: rest) U₀) ∧
      (D ∣ waveSum (b0 :: rest) ↔ D ∣ polyQTilde (b0 :: rest) a b) := by
  intro D
  let k := sumRE (b0 :: rest)
  let S := sumR (b0 :: rest)
  have hb0 := hall b0 (List.mem_cons_self _ _)
  have hS_pos : 1 ≤ S := by
    dsimp only [S]; change 1 ≤ b0.r + sumR rest; omega
  have hk_pos : 1 ≤ k := by
    dsimp only [k]; change 1 ≤ (b0.r + b0.e) + sumRE rest; omega
  have hSk : S ≤ k := by
    rcases Nat.lt_or_ge k S with hbad | hok
    · exfalso
      have hS2 : 2 ≤ S := by omega
      have h1 : 2 ^ k ≤ 2 ^ S := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have h2 : 2 ^ S < 3 ^ S := pow2_lt_pow3_of_ge2 hS2
      dsimp only [k, S] at h1 h2
      omega
    · exact hok
  have hD_odd : D % 2 = 1 := by
    have h2e : 2 ^ k % 2 = 0 := by
      have hk' : k = (k - 1) + 1 := by omega
      rw [hk', Nat.pow_succ]; omega
    have h3o : 3 ^ S % 2 = 1 := by
      clear hall hlt hD_gt1 _hcop hbez hS_pos hk_pos hSk h2e
      induction S with
      | zero => decide
      | succ s ih => rw [Nat.pow_succ]; omega
    dsimp only [D, k, S] at h2e h3o ⊢; omega
  have hD_n3 : D % 3 ≠ 0 := by
    have h3z : 3 ^ S % 3 = 0 := by
      have hS' : S = (S - 1) + 1 := by omega
      rw [hS', Nat.pow_succ]; omega
    have h2n3 : 2 ^ k % 3 ≠ 0 := by
      clear hall hlt hD_gt1 _hcop hbez hS_pos hk_pos hSk hD_odd h3z
      induction k with
      | zero => decide
      | succ m ih => rw [Nat.pow_succ]; omega
    dsimp only [D, k, S] at h3z h2n3 ⊢; omega
  have hcop2D : ∀ d, d ∣ D → d ∣ 2 ^ b → d = 1 :=
    coprime_pow_right_r2 (odd_coprime_two hD_odd) b
  have hcop3D : ∀ d, d ∣ D → d ∣ 3 ^ a → d = 1 :=
    coprime_pow_right_r2 (not_dvd3_coprime_three hD_n3) a
  let f : Nat → Nat := fun t => ((2 ^ b) ^ t) % D
  have hD_pos : 0 < D := by dsimp only [D]; omega
  have hf : ∀ t, t ≤ D → f t < D := fun _ _ => Nat.mod_lt _ hD_pos
  obtain ⟨i, j, hij, _, hfeq⟩ := pigeonhole_nat_r2b D f hf
  have hpow_dvd : D ∣ (2 ^ b) ^ i * ((2 ^ b) ^ (j - i) - 1) := by
    have h2b_pos : 0 < 2 ^ b := Nat.pow_pos (by decide)
    have hle_ij : (2 ^ b) ^ i ≤ (2 ^ b) ^ j :=
      Nat.pow_le_pow_right h2b_pos (by omega)
    have hsub : (2 ^ b) ^ j - (2 ^ b) ^ i = (2 ^ b) ^ i * ((2 ^ b) ^ (j - i) - 1) := by
      have hij_eq : i + (j - i) = j := by omega
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← Nat.pow_add, hij_eq]
    rw [← hsub]
    exact dvd_sub_of_mod_eq hD_pos hle_ij hfeq.symm
  have hcop2bi : ∀ d, d ∣ D → d ∣ (2 ^ b) ^ i → d = 1 :=
    coprime_pow_right_r2 hcop2D i
  have hinv_dvd : D ∣ (2 ^ b) ^ (j - i) - 1 := euclid_coprime_dvd hcop2bi hpow_dvd
  have h2bmul : (2 ^ b * (2 ^ b) ^ (j - i - 1)) % D = 1 % D := by
    have h1 : 2 ^ b * (2 ^ b) ^ (j - i - 1) = (2 ^ b) ^ (j - i) := by
      have hji : j - i = (j - i - 1) + 1 := by omega
      conv => rhs; rw [hji, Nat.pow_succ]
      rw [Nat.mul_comm]
    rw [h1]
    rcases hinv_dvd with ⟨q, hq⟩
    have hp_pos : 1 ≤ (2 ^ b) ^ (j - i) := Nat.pow_pos (Nat.pow_pos (by decide : 0 < 2))
    have hsub : (2 ^ b) ^ (j - i) = D * q + 1 := by omega
    rw [hsub, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
  let U₀ := ((2 ^ b) ^ (j - i - 1) * 3 ^ a) % D
  have hU₀_lt : U₀ < D := Nat.mod_lt _ (by omega)
  have hU₀_eq : (2 ^ b * U₀) % D = (3 ^ a) % D := by
    dsimp only [U₀]
    rw [Nat.mul_mod (2 ^ b) (((2 ^ b) ^ (j - i - 1) * 3 ^ a) % D) D,
        Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
        Nat.mul_mod (2 ^ b * (2 ^ b) ^ (j - i - 1)) (3 ^ a) D,
        h2bmul, ← Nat.mul_mod, Nat.one_mul]
  have hU₀_pos : 1 ≤ U₀ := by
    by_cases h0 : U₀ = 0
    · exfalso
      rw [h0, Nat.mul_zero, Nat.zero_mod] at hU₀_eq
      have hdvd3a : D ∣ 3 ^ a := Nat.dvd_of_mod_eq_zero hU₀_eq.symm
      have hD1 := hcop3D D (Nat.dvd_refl D) hdvd3a
      omega
    · omega
  have hU₀_uniq : ∀ U' : Nat, U' < D → (2 ^ b * U') % D = (3 ^ a) % D → U' = U₀ := by
    intro U' hU'_lt hU'_eq
    have hmod_eq := mod_eq_cancel_coprime (by omega) hcop2D (hU'_eq.trans hU₀_eq.symm)
    rw [Nat.mod_eq_of_lt hU'_lt, Nat.mod_eq_of_lt hU₀_lt] at hmod_eq
    exact hmod_eq
  have h2k_mod_3S : (2 ^ k) % D = (3 ^ S) % D := by
    have hsplit : 2 ^ k = D + 3 ^ S := by dsimp only [D, k, S]; omega
    rw [hsplit, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
  have hUS : (U₀ ^ S) % D = 2 % D := by
    have hcop_bS : ∀ d, d ∣ D → d ∣ 2 ^ (b * S) → d = 1 :=
      coprime_pow_right_r2 (odd_coprime_two hD_odd) (b * S)
    apply mod_eq_cancel_coprime (by omega) hcop_bS
    have hp := pow_mod_congr hU₀_eq S
    rw [Nat.mul_pow, ← Nat.pow_mul 2 b S, ← Nat.pow_mul 3 a S] at hp
    have h3aS : (3 ^ (a * S)) % D = (2 ^ (b * S) * 2) % D := by
      have hpow_3 : (3 ^ (a * S)) % D = (2 ^ (a * k)) % D := by
        rw [Nat.mul_comm a S, Nat.pow_mul 3 S a, Nat.mul_comm a k, Nat.pow_mul 2 k a]
        exact (pow_mod_congr h2k_mod_3S a).symm
      have hpow_2 : 2 ^ (a * k) = 2 ^ (b * S) * 2 := by
        rw [hbez, Nat.pow_succ]
      rw [hpow_3, hpow_2]
    exact hp.trans h3aS
  have hUk : (U₀ ^ k) % D = 3 % D := by
    have hcop_bk : ∀ d, d ∣ D → d ∣ 2 ^ (b * k) → d = 1 :=
      coprime_pow_right_r2 (odd_coprime_two hD_odd) (b * k)
    apply mod_eq_cancel_coprime (by omega) hcop_bk
    have hp := pow_mod_congr hU₀_eq k
    rw [Nat.mul_pow, ← Nat.pow_mul 2 b k, ← Nat.pow_mul 3 a k] at hp
    have h3ak : (3 ^ (a * k)) % D = (2 ^ (b * k) * 3) % D := by
      have h1 : 3 ^ (a * k) = 3 ^ (b * S) * 3 := by
        rw [hbez, Nat.pow_succ]
      have h2 : (3 ^ (b * S)) % D = (2 ^ (b * k)) % D := by
        rw [Nat.mul_comm b S, Nat.pow_mul 3 S b, Nat.mul_comm b k, Nat.pow_mul 2 k b]
        exact (pow_mod_congr h2k_mod_3S b).symm
      rw [h1]
      exact mul_mod_congr_left h2
    exact hp.trans h3ak
  have hQ_mod : polyQ (b0 :: rest) U₀ % D = (2 * waveSum (b0 :: rest)) % D :=
    polyQAux_mod_equiv (by omega) hUS hUk (b0 :: rest)
  have hdvd_Q : D ∣ waveSum (b0 :: rest) ↔ D ∣ polyQ (b0 :: rest) U₀ := by
    constructor
    · intro hdvd
      apply Nat.dvd_of_mod_eq_zero
      rw [hQ_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hdvd, Nat.mul_zero, Nat.zero_mod]
    · intro hdvd
      have hmod0 : (2 * waveSum (b0 :: rest)) % D = 0 := by
        rw [← hQ_mod]; exact Nat.mod_eq_zero_of_dvd hdvd
      exact euclid_coprime_dvd (odd_coprime_two hD_odd) (Nat.dvd_of_mod_eq_zero hmod0)
  let dQ := 3 * k * S
  have hbound : 0 + k * sumR (b0 :: rest) + S * sumRE (b0 :: rest) ≤ dQ := by
    dsimp only [dQ]
    change 0 + k * S + S * k ≤ 3 * k * S
    have h1 : 0 + k * S + S * k = 2 * k * S := by
      rw [Nat.zero_add, Nat.mul_comm S k, ← Nat.two_mul (k * S), ← Nat.mul_assoc 2 k S]
    have h2 : 2 * k * S ≤ 3 * k * S :=
      Nat.mul_le_mul_right S (by omega : 2 * k ≤ 3 * k)
    omega
  have hQT_mod := polyQTildeAux_mod (dQ := dQ) (a := a) (b := b) hSk hU₀_eq (b0 :: rest) 0 hbound
  simp only [Nat.pow_zero, Nat.one_mul] at hQT_mod
  have hQT_eq : polyQTilde (b0 :: rest) a b % D = (2 ^ (b * dQ) * polyQ (b0 :: rest) U₀) % D :=
    hQT_mod.symm
  have hdvd_QT : D ∣ waveSum (b0 :: rest) ↔ D ∣ polyQTilde (b0 :: rest) a b := by
    rw [hdvd_Q]
    have hcop_bdQ : ∀ d, d ∣ D → d ∣ 2 ^ (b * dQ) → d = 1 :=
      coprime_pow_right_r2 (odd_coprime_two hD_odd) (b * dQ)
    constructor
    · intro hdvd
      apply Nat.dvd_of_mod_eq_zero
      rw [hQT_eq, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hdvd, Nat.mul_zero, Nat.zero_mod]
    · intro hdvd
      have hmod0 : (2 ^ (b * dQ) * polyQ (b0 :: rest) U₀) % D = 0 := by
        rw [← hQT_eq]; exact Nat.mod_eq_zero_of_dvd hdvd
      exact euclid_coprime_dvd hcop_bdQ (Nat.dvd_of_mod_eq_zero hmod0)
  exact ⟨U₀, hU₀_pos, hU₀_lt, hU₀_eq, hU₀_uniq, hUS, hUk, hQ_mod, hdvd_Q, hdvd_QT⟩

private theorem iterT_cycle_oddCount_pos {n k : Nat} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hcyc : iterT k n = n) :
    1 ≤ oddCount k n := by
  by_cases h0 : oddCount k n = 0
  · exfalso
    have hC0 : ∀ t x : Nat, oddCount t x = 0 → correctionTerm t x = 0 := by
      intro t
      induction t with
      | zero => intro x _; rfl
      | succ t ih =>
        intro x hS
        simp only [oddCount] at hS
        have hSt : oddCount t x = 0 := by omega
        have hp : parity t x = 0 := by omega
        simp only [correctionTerm, hp, ite_true]
        exact ih x hSt
    have hid := trajectory_identity k n
    rw [hcyc, h0, hC0 k n h0] at hid
    simp only [Nat.pow_zero, Nat.one_mul, Nat.add_zero] at hid
    have h2ge2 : 2 ≤ 2 ^ k := by
      have hk' : k = (k - 1) + 1 := by omega
      rw [hk', Nat.pow_succ]
      have hpos : 0 < 2 ^ (k - 1) := Nat.pow_pos (by decide)
      omega
    have hmul : 2 * n ≤ 2 ^ k * n := Nat.mul_le_mul_right n h2ge2
    omega
  · omega

private theorem validChain_sumR_eq_oddCount (b0 : Block) (rest : List Block)
    (hall : ∀ b ∈ b0 :: rest, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: rest) b0.r b0.u) :
    sumR (b0 :: rest) = oddCount (sumRE (b0 :: rest)) (blockX b0) := by
  have hb0 := hall b0 (List.mem_cons_self _ _)
  have htraj := validChain_trajectory_eq_waveSum b0 rest b0.r b0.u hcyc hall hb0.1 hb0.2.2
  have hwave := m_block_wave_sum_cycle_eq b0 rest hb0.2.2 hcyc
  have hid := trajectory_identity (sumRE (b0 :: rest)) (blockX b0)
  dsimp only at htraj
  have hper := htraj.1
  have hC := htraj.2.2
  have hpow_eq : 3 ^ oddCount (sumRE (b0 :: rest)) (blockX b0) * blockX b0 =
      3 ^ sumR (b0 :: rest) * blockX b0 := by
    unfold blockX at hid hper hC ⊢
    rw [hper, hC] at hid
    omega
  have hx_pos : 0 < blockX b0 := by
    unfold blockX
    have h2 : 2 ≤ 2 ^ b0.r := by
      have : b0.r = (b0.r - 1) + 1 := by omega
      rw [this, Nat.pow_succ]
      have hpos : 0 < 2 ^ (b0.r - 1) := Nat.pow_pos (by decide)
      omega
    have hm : 2 ^ b0.r * 1 ≤ 2 ^ b0.r * b0.u := Nat.mul_le_mul_left _ hb0.2.2
    omega
  have hpow3_eq := Nat.eq_of_mul_eq_mul_right hx_pos hpow_eq
  by_cases hlt : oddCount (sumRE (b0 :: rest)) (blockX b0) < sumR (b0 :: rest)
  · exfalso
    have hp := Nat.pow_le_pow_right (by decide : 0 < 3)
      (by omega : oddCount (sumRE (b0 :: rest)) (blockX b0) + 1 ≤ sumR (b0 :: rest))
    rw [Nat.pow_succ] at hp
    have hpos : 0 < 3 ^ oddCount (sumRE (b0 :: rest)) (blockX b0) := Nat.pow_pos (by decide)
    omega
  · by_cases hgt : sumR (b0 :: rest) < oddCount (sumRE (b0 :: rest)) (blockX b0)
    · exfalso
      have hp := Nat.pow_le_pow_right (by decide : 0 < 3)
        (by omega : sumR (b0 :: rest) + 1 ≤ oddCount (sumRE (b0 :: rest)) (blockX b0))
      rw [Nat.pow_succ] at hp
      have hpos : 0 < 3 ^ sumR (b0 :: rest) := Nat.pow_pos (by decide)
      omega
    · omega

/-- Theorem 3.1b: Direct bridge onto `iterT_min_cycle_to_validChain` (where `2 ≤ n` forces `5 ≤ D`). -/
theorem iterT_min_cycle_quotient_ring_bridge {n k : Nat}
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hcyc : iterT k n = n)
    (hmin : ∀ j : Nat, j < k → n ≤ iterT j n)
    (hcop : Nat.gcd k (oddCount k n) = 1) :
    ∃ (b0 : Block) (rest : List Block) (a b U₀ : Nat),
      sumRE (b0 :: rest) = k ∧ sumR (b0 :: rest) = oddCount k n ∧
      5 ≤ 2 ^ k - 3 ^ oddCount k n ∧
      a * k = b * oddCount k n + 1 ∧
      1 ≤ U₀ ∧ U₀ < 2 ^ k - 3 ^ oddCount k n ∧
      (2 ^ k - 3 ^ oddCount k n) ∣ polyQ (b0 :: rest) U₀ ∧
      (2 ^ k - 3 ^ oddCount k n) ∣ polyQTilde (b0 :: rest) a b := by
  obtain ⟨b0, rest, hn_eq, hall, _, hsumRE, hcyc_chain, _⟩ :=
    iterT_min_cycle_to_validChain hn hk hcyc hmin
  have hS_pos : 1 ≤ oddCount k n := iterT_cycle_oddCount_pos hn hk hcyc
  have hx_eq : blockX b0 = n := by unfold blockX; exact hn_eq.symm
  have hsumR : sumR (b0 :: rest) = oddCount k n := by
    rw [validChain_sumR_eq_oddCount b0 rest hall hcyc_chain, hsumRE, hx_eq]
  have hlt : 3 ^ sumR (b0 :: rest) < 2 ^ sumRE (b0 :: rest) :=
    (m_block_cramer_master b0 rest hcyc_chain).2
  have hwave := m_block_wave_sum_cycle_eq b0 rest (hall b0 (List.mem_cons_self _ _)).2.2 hcyc_chain
  have hdvd_W : (2 ^ sumRE (b0 :: rest) - 3 ^ sumR (b0 :: rest)) ∣ waveSum (b0 :: rest) := by
    refine ⟨blockX b0, ?_⟩
    rw [Nat.mul_sub_right_distrib]
    have hle : 3 ^ sumR (b0 :: rest) * blockX b0 ≤ 2 ^ sumRE (b0 :: rest) * blockX b0 :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt hlt)
    unfold blockX at hle ⊢
    omega
  have hne21 : ¬ (k = 2 ∧ oddCount k n = 1) := by
    rintro ⟨rfl, hS1⟩
    have h1 := hmin 1 (by omega)
    have hpar : n % 2 = 1 := by
      by_cases hev : n % 2 = 0
      · have hT1 : iterT 1 n = n / 2 := by simp [iterT, T, hev]
        omega
      · omega
    have hC2 : correctionTerm 2 n = 1 := by
      have hp0 : parity 0 n = 1 := by unfold parity; simp [iterT]; exact hpar
      have hS1' : oddCount 2 n = 1 := hS1
      simp only [oddCount, hp0] at hS1'
      have hp1 : parity 1 n = 0 := by omega
      simp only [correctionTerm, hp0, hp1, ite_true, ite_false]
      decide
    have hid := trajectory_identity 2 n
    rw [hcyc, hS1, hC2] at hid
    omega
  have hlt_kS : 3 ^ oddCount k n < 2 ^ k := by
    rw [← hsumR, ← hsumRE]; exact hlt
  have hD_ge5 := (denom_mod8_and_ge_five hS_pos hlt_kS hne21).2.1
  have hSk : oddCount k n ≤ k := by
    have : sumR (b0 :: rest) ≤ sumRE (b0 :: rest) := by
      clear hn hk hcyc hmin hcop hn_eq hall hsumRE hcyc_chain hS_pos hsumR hlt hwave hdvd_W hne21 hlt_kS hD_ge5
      induction (b0 :: rest) with
      | nil => decide
      | cons b bs ih =>
        simp only [sumR, sumRE]
        omega
    omega
  obtain ⟨a, b, hbez⟩ := bezout_of_gcd_eq_one hS_pos hSk hcop
  have hall2 : ∀ bl ∈ b0 :: rest, 1 ≤ bl.r ∧ 1 ≤ bl.e := fun bl hbl => ⟨(hall bl hbl).1, (hall bl hbl).2.1⟩
  have hquot := quotient_ring_waveSum_equiv b0 rest hall2 hlt
    (by rw [hsumRE, hsumR]; omega) (by rw [hsumRE, hsumR]; exact hcop) (by rw [hsumRE, hsumR]; exact hbez)
  rcases hquot with ⟨U₀, hU1, hU_lt, _, _, _, _, _, hdvd_Q, hdvd_QT⟩
  rw [hsumRE, hsumR] at hU_lt hdvd_Q hdvd_QT
  have hdvd_Wk : (2 ^ k - 3 ^ oddCount k n) ∣ waveSum (b0 :: rest) := by
    rwa [← hsumR, ← hsumRE]
  exact ⟨b0, rest, a, b, U₀, hsumRE, hsumR, hD_ge5, hbez, hU1, hU_lt, hdvd_Q.mp hdvd_Wk, hdvd_QT.mp hdvd_Wk⟩

/-! ## Theorem 3.2: General `q`-Prime Cyclotomic Split & Equal-`e` Reduction System -/

private theorem iterT_zero_eq_zero (t : Nat) : iterT t 0 = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iterT_succ_right, ih]; decide

private theorem oddCount_zero_eq_zero (t : Nat) : oddCount t 0 = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [oddCount, parity, iterT_zero_eq_zero, ih]

/-- Theorem 3.2a: General `q`-prime cyclotomic split on `iterT (q * k₀) n = n`
    with zero Farey-threshold premise. -/
theorem cycle_prime_cyclotomic_split_exact {q k₀ S₀ n : Nat}
    (hq : IsPrimeNat q) (hk₀ : 1 ≤ k₀) (hS₀ : 1 ≤ S₀)
    (hcyc : iterT (q * k₀) n = n) (hS : oddCount (q * k₀) n = q * S₀) :
    let D₀ := 2 ^ k₀ - 3 ^ S₀
    let Φ := geomSum (2 ^ k₀) (3 ^ S₀) q
    3 ^ S₀ < 2 ^ k₀ ∧ D₀ * Φ = 2 ^ (q * k₀) - 3 ^ (q * S₀) ∧
    (¬ (q ∣ D₀) → (∀ d, d ∣ D₀ → d ∣ Φ → d = 1) ∧ D₀ ∣ correctionTerm (q * k₀) n ∧ Φ ∣ correctionTerm (q * k₀) n) ∧
    (q ∣ D₀ → 5 ≤ q ∧ q ∣ Φ ∧ ¬ (q ∣ Φ / q) ∧
      (∀ d, d ∣ D₀ * q → d ∣ Φ / q → d = 1) ∧
      (D₀ * q) ∣ correctionTerm (q * k₀) n ∧ (Φ / q) ∣ correctionTerm (q * k₀) n) := by
  intro D₀ Φ
  have hq2 : 2 ≤ q := hq.1
  have hn_pos : 1 ≤ n := by
    by_cases h0 : n = 0
    · exfalso
      subst h0
      rw [oddCount_zero_eq_zero (q * k₀)] at hS
      have hqS : 2 ≤ q * S₀ := Nat.mul_le_mul hq2 hS₀
      omega
    · omega
  have hS_pos : 1 ≤ oddCount (q * k₀) n := by
    have : 2 ≤ q * S₀ := Nat.mul_le_mul hq2 hS₀
    omega
  have hC_pos : 1 ≤ correctionTerm (q * k₀) n := by
    have hlo := correctionTerm_lower_bound (q * k₀) n
    have h3pos : 3 ≤ 3 ^ oddCount (q * k₀) n := by
      have : 3 ^ 1 ≤ 3 ^ oddCount (q * k₀) n := Nat.pow_le_pow_right (by decide : 0 < 3) hS_pos
      simpa using this
    have h2lt3 : 2 ^ oddCount (q * k₀) n < 3 ^ oddCount (q * k₀) n := by
      rcases Nat.eq_or_lt_of_le hS_pos with h1 | h2
      · rw [← h1]; decide
      · exact pow2_lt_pow3_of_ge2 h2
    omega
  have hid := trajectory_identity (q * k₀) n
  rw [hcyc, hS] at hid
  have h3lt2_q : 3 ^ (q * S₀) < 2 ^ (q * k₀) := by
    rcases Nat.lt_or_ge (3 ^ (q * S₀)) (2 ^ (q * k₀)) with hok | hbad
    · exact hok
    · exfalso
      have hm := Nat.mul_le_mul_right n hbad
      omega
  have h3lt2 : 3 ^ S₀ < 2 ^ k₀ := by
    rcases Nat.lt_or_ge (3 ^ S₀) (2 ^ k₀) with hok | hbad
    · exact hok
    · exfalso
      have hp := Nat.pow_le_pow_left hbad q
      rw [← Nat.pow_mul 2 k₀ q, ← Nat.pow_mul 3 S₀ q, Nat.mul_comm k₀ q, Nat.mul_comm S₀ q] at hp
      omega
  have hfac := geomSum_mul_sub (2 ^ k₀) (3 ^ S₀) (Nat.le_of_lt h3lt2) q
  rw [← Nat.pow_mul 2 k₀ q, ← Nat.pow_mul 3 S₀ q, Nat.mul_comm k₀ q, Nat.mul_comm S₀ q] at hfac
  have hD_dvd_C : (2 ^ (q * k₀) - 3 ^ (q * S₀)) ∣ correctionTerm (q * k₀) n := by
    refine ⟨n, ?_⟩
    rw [Nat.mul_sub_right_distrib]
    have hle : 3 ^ (q * S₀) * n ≤ 2 ^ (q * k₀) * n := Nat.mul_le_mul_right n (Nat.le_of_lt h3lt2_q)
    omega
  have hD0Phi_dvd : (D₀ * Φ) ∣ correctionTerm (q * k₀) n := by
    rwa [hfac]
  have hsplit := prime_cyclotomic_coprime_split hq hk₀ hS₀ h3lt2
  refine ⟨h3lt2, hfac, ?_, ?_⟩
  · intro hndvd
    exact ⟨hsplit.1 hndvd,
      Nat.dvd_trans (Nat.dvd_mul_right D₀ Φ) hD0Phi_dvd,
      Nat.dvd_trans (Nat.dvd_mul_left Φ D₀) hD0Phi_dvd⟩
  · intro hdvd
    rcases hsplit.2 hdvd with ⟨hq5, hqPhi, hqnPhiq, hcop_D0, hprod_q⟩
    have hD0q_dvd : (D₀ * q) ∣ correctionTerm (q * k₀) n := by
      rw [← hprod_q] at hD_dvd_C
      exact Nat.dvd_trans (Nat.dvd_mul_right (D₀ * q) (Φ / q)) hD_dvd_C
    have hPhiq_dvd : (Φ / q) ∣ correctionTerm (q * k₀) n := by
      rw [← hprod_q] at hD_dvd_C
      exact Nat.dvd_trans (Nat.dvd_mul_left (Φ / q) (D₀ * q)) hD_dvd_C
    have hcop_D0q : ∀ d, d ∣ D₀ * q → d ∣ Φ / q → d = 1 := by
      intro d hd1 hd2
      have hcop_dq : ∀ t, t ∣ d → t ∣ q → t = 1 := by
        intro t htd htq
        rcases hq.2 t htq with rfl | rfl
        · rfl
        · exact absurd (Nat.dvd_trans htd hd2) hqnPhiq
      have hdD0 : d ∣ D₀ := by
        rw [Nat.mul_comm] at hd1
        exact euclid_coprime_dvd hcop_dq hd1
      exact hcop_D0 d hdD0 hd2
    exact ⟨hq5, hqPhi, hqnPhiq, hcop_D0q, hD0q_dvd, hPhiq_dvd⟩

private theorem chainDelta_dvd_of_const_e (e : Nat) :
    ∀ bs : List Block, (∀ b ∈ bs, b.e = e) → (2 ^ e - 1) ∣ chainDelta bs := by
  intro bs
  induction bs with
  | nil => intro _; exact ⟨0, rfl⟩
  | cons b0 rest ih =>
    intro hall
    cases rest with
    | nil =>
      have hb0 := hall b0 (List.mem_cons_self _ _)
      simp only [chainDelta, hb0]
      exact Nat.dvd_refl _
    | cons b1 tail =>
      have hb0 := hall b0 (List.mem_cons_self _ _)
      have htail := ih (fun b hb => hall b (List.mem_cons_of_mem _ hb))
      simp only [chainDelta, hb0]
      exact Nat.dvd_add (Nat.dvd_mul_left _ _) (Nat.dvd_trans htail (Nat.dvd_mul_left _ _))

private theorem validChain_pred_and_succ (b0 : Block) (bs : List Block)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u) :
    ∀ b ∈ b0 :: bs,
      (∃ bnext ∈ b0 :: bs, 2 ^ (b.e + bnext.r) * bnext.u + 1 = 3 ^ b.r * b.u + 2 ^ b.e) ∧
      (∃ bprev ∈ b0 :: bs, 2 ^ (bprev.e + b.r) * b.u + 1 = 3 ^ bprev.r * bprev.u + 2 ^ bprev.e) := by
  have hchain : ∀ (l : List Block) (r_end u_end : Nat),
      ValidChain l r_end u_end →
      ∀ b ∈ l, ∃ r' u', ((r' = r_end ∧ u' = u_end) ∨ ∃ bnext ∈ l, bnext.r = r' ∧ bnext.u = u') ∧
        2 ^ (b.e + r') * u' + 1 = 3 ^ b.r * b.u + 2 ^ b.e := by
    intro l
    induction l with
    | nil => intro _ _ _ b hb; simp at hb
    | cons x xs ih =>
      intro r_end u_end hval b hb
      cases xs with
      | nil =>
        simp only [List.mem_singleton] at hb
        subst hb
        exact ⟨r_end, u_end, Or.inl ⟨rfl, rfl⟩, hval.2⟩
      | cons y ys =>
        rcases hval with ⟨_, hx, hrest⟩
        rcases List.mem_cons.mp hb with rfl | hb_tail
        · refine ⟨y.r, y.u, Or.inr ⟨y, List.mem_cons_of_mem _ (List.mem_cons_self _ _), rfl, rfl⟩, hx⟩
        · obtain ⟨r', u', hru, heq⟩ := ih r_end u_end hrest b hb_tail
          refine ⟨r', u', ?_, heq⟩
          rcases hru with h1 | ⟨bn, hbn, hr', hu'⟩
          · exact Or.inl h1
          · exact Or.inr ⟨bn, List.mem_cons_of_mem _ hbn, hr', hu'⟩
  have hpred_aux : ∀ (l : List Block) (r_end u_end : Nat),
      ValidChain l r_end u_end →
      match l with
      | [] => True
      | hd :: tl =>
        (∀ b ∈ tl, ∃ bprev ∈ hd :: tl, 2 ^ (bprev.e + b.r) * b.u + 1 = 3 ^ bprev.r * bprev.u + 2 ^ bprev.e) ∧
        (∃ blast ∈ hd :: tl, 2 ^ (blast.e + r_end) * u_end + 1 = 3 ^ blast.r * blast.u + 2 ^ blast.e) := by
    intro l
    induction l with
    | nil => intro _ _ _; trivial
    | cons x xs ih =>
      intro r_end u_end hval
      cases xs with
      | nil =>
        refine ⟨fun _ hb => by simp at hb, ?_⟩
        exact ⟨x, List.mem_cons_self _ _, hval.2⟩
      | cons y ys =>
        rcases hval with ⟨_, hx, hrest⟩
        have hrec := ih r_end u_end hrest
        constructor
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb_ys
          · exact ⟨x, List.mem_cons_self _ _, hx⟩
          · obtain ⟨bp, hbp_mem, hbp_eq⟩ := hrec.1 b hb_ys
            exact ⟨bp, List.mem_cons_of_mem _ hbp_mem, hbp_eq⟩
        · obtain ⟨bl, hbl_mem, hbl_eq⟩ := hrec.2
          exact ⟨bl, List.mem_cons_of_mem _ hbl_mem, hbl_eq⟩
  have hsucc := hchain (b0 :: bs) b0.r b0.u hcyc
  have hpred := hpred_aux (b0 :: bs) b0.r b0.u hcyc
  intro b hb
  constructor
  · obtain ⟨r', u', hru, heq⟩ := hsucc b hb
    rcases hru with ⟨rfl, rfl⟩ | ⟨bn, hbn, rfl, rfl⟩
    · exact ⟨b0, List.mem_cons_self _ _, heq⟩
    · exact ⟨bn, hbn, heq⟩
  · rcases List.mem_cons.mp hb with rfl | hb_bs
    · exact hpred.2
    · exact hpred.1 b hb_bs

/-- Theorem 3.2b: Equal-`e` block reduction and `e = 2` exact `v_3(b.u) = 1` lock. -/
theorem constant_e_reduced_cycle_and_e2_v3_lock (e : Nat) (b0 : Block) (bs : List Block)
    (he : 1 ≤ e) (hall : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ b.e = e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hcop : ∀ d, d ∣ (2 ^ e - 1) → d ∣ (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) → d = 1) :
    (∀ b ∈ b0 :: bs, (2 ^ e - 1) ∣ b.u) ∧
    (2 ≤ e → ∀ b ∈ b0 :: bs,
      let w := b.u / (2 ^ e - 1)
      w % 8 = (if b.r % 2 = 0 then 7 else 5) ∧ 5 ≤ w ∧ (∀ a, w ≠ 3 ^ a)) ∧
    (e = 2 → ∀ b ∈ b0 :: bs, b.u % 3 = 0 ∧ b.u % 9 ≠ 0) := by
  have hm_pos : 1 ≤ 2 ^ e - 1 := by
    have : 2 ^ 1 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide : 0 < 2) he
    omega
  have hm_odd : (2 ^ e - 1) % 2 = 1 := by
    have h2e : 2 ^ e % 2 = 0 := by
      have : e = (e - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    omega
  have hcramer := m_block_cramer_master b0 bs hcyc
  have hD_mul : (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) * b0.u = chainDelta (b0 :: bs) := by
    rw [Nat.mul_sub_right_distrib]
    have hle := Nat.mul_le_mul_right b0.u (Nat.le_of_lt hcramer.2)
    omega
  have hdvd_delta : (2 ^ e - 1) ∣ chainDelta (b0 :: bs) :=
    chainDelta_dvd_of_const_e e (b0 :: bs) (fun b hb => (hall b hb).2.1)
  have hdvd_b0 : (2 ^ e - 1) ∣ b0.u := by
    rw [← hD_mul] at hdvd_delta
    exact euclid_coprime_dvd hcop hdvd_delta
  have hdvd_chain : ∀ (l : List Block) (r_end u_end : Nat),
      ValidChain l r_end u_end →
      (∀ b ∈ l, b.e = e) →
      match l with
      | [] => True
      | hd :: _ => (2 ^ e - 1) ∣ hd.u → ∀ b ∈ l, (2 ^ e - 1) ∣ b.u := by
    intro l
    induction l with
    | nil => intro _ _ _ _; trivial
    | cons x xs ih =>
      intro r_end u_end hval he_all hx_dvd b hb
      cases xs with
      | nil =>
        simp only [List.mem_singleton] at hb
        subst hb; exact hx_dvd
      | cons y ys =>
        rcases hval with ⟨_, hxy, hrest⟩
        have hxe := he_all x (List.mem_cons_self _ _)
        rw [hxe] at hxy
        have hdvd_pow : (2 ^ e - 1) ∣ 2 ^ (e + y.r) * y.u := by
          have h1 : 2 ^ (e + y.r) * y.u = 3 ^ x.r * x.u + (2 ^ e - 1) := by omega
          rw [h1]
          rcases hx_dvd with ⟨qx, hqx⟩
          refine ⟨3 ^ x.r * qx + 1, ?_⟩
          rw [Nat.mul_add, Nat.mul_one, hqx]; ac_rfl
        have hcop_m2 : ∀ d, d ∣ (2 ^ e - 1) → d ∣ 2 ^ (e + y.r) → d = 1 :=
          coprime_pow_right_r2 (odd_coprime_two hm_odd) (e + y.r)
        have hy_dvd : (2 ^ e - 1) ∣ y.u := euclid_coprime_dvd hcop_m2 hdvd_pow
        rcases List.mem_cons.mp hb with rfl | hb_tail
        · exact hx_dvd
        · exact ih r_end u_end hrest (fun c hc => he_all c (List.mem_cons_of_mem _ hc)) hy_dvd b hb_tail
  have hall_dvd : ∀ b ∈ b0 :: bs, (2 ^ e - 1) ∣ b.u :=
    hdvd_chain (b0 :: bs) b0.r b0.u hcyc (fun b hb => (hall b hb).2.1) hdvd_b0
  have hps := validChain_pred_and_succ b0 bs hcyc
  refine ⟨hall_dvd, ?_, ?_⟩
  · intro he2 b hb
    obtain ⟨bnext, hbnext_mem, hnext_eq⟩ := (hps b hb).1
    have hbn := hall bnext hbnext_mem
    have hbi := hall b hb
    rw [hbi.2.1] at hnext_eq
    have hd1 := hall_dvd b hb
    have hd2 := hall_dvd bnext hbnext_mem
    let m := 2 ^ e - 1
    let w := b.u / m
    let wn := bnext.u / m
    have hw_mul : m * w = b.u := Nat.mul_div_cancel' hd1
    have hwn_mul : m * wn = bnext.u := Nat.mul_div_cancel' hd2
    have hred_mul : m * (2 ^ (e + bnext.r) * wn) = m * (3 ^ b.r * w + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      have hL : m * (2 ^ (e + bnext.r) * wn) = 2 ^ (e + bnext.r) * (m * wn) := by ac_rfl
      have hR : m * (3 ^ b.r * w) = 3 ^ b.r * (m * w) := by ac_rfl
      rw [hL, hR, hwn_mul, hw_mul]
      omega
    have hred : 2 ^ (e + bnext.r) * wn = 3 ^ b.r * w + 1 :=
      Nat.eq_of_mul_eq_mul_left hm_pos hred_mul
    have h8_dvd : 8 ∣ (3 ^ b.r * w + 1) := by
      let t := e + bnext.r - 3
      have hre : e + bnext.r = t + 3 := by dsimp only [t]; omega
      refine ⟨2 ^ t * wn, ?_⟩
      rw [← hred, hre, Nat.pow_add 2 t 3]
      have : 2 ^ 3 = 8 := by decide
      rw [this]; ac_rfl
    have h3_mod8 := (pow3_mod8_and_add_one_not_dvd_8 b.r).1
    have hw_mod8 : w % 8 = (if b.r % 2 = 0 then 7 else 5) := by
      rcases h8_dvd with ⟨q, hq⟩
      have hm8 : (3 ^ b.r * w + 1) % 8 = 0 := by rw [hq]; omega
      have hmul8 : (3 ^ b.r * w) % 8 = ((3 ^ b.r % 8) * (w % 8)) % 8 := Nat.mul_mod (3 ^ b.r) w 8
      have hm_add : (3 ^ b.r * w + 1) % 8 = ((3 ^ b.r * w) % 8 + 1) % 8 := by rw [Nat.add_mod]
      have hsum : ((3 ^ b.r % 8 * (w % 8)) % 8 + 1) % 8 = 0 := by
        rw [← hmul8, ← hm_add, hm8]
      have hw_lt : w % 8 < 8 := Nat.mod_lt w (by decide)
      by_cases hre : b.r % 2 = 0
      · rw [if_pos hre] at h3_mod8 ⊢
        rw [h3_mod8, Nat.one_mul, Nat.mod_mod] at hsum
        omega
      · rw [if_neg hre] at h3_mod8 ⊢
        rw [h3_mod8] at hsum
        have hcases : w % 8 = 0 ∨ w % 8 = 1 ∨ w % 8 = 2 ∨ w % 8 = 3 ∨
                      w % 8 = 4 ∨ w % 8 = 5 ∨ w % 8 = 6 ∨ w % 8 = 7 := by omega
        rcases hcases with h | h | h | h | h | h | h | h <;>
          rw [h] at hsum <;> first | omega | (exfalso; revert hsum; decide)
    have hw_ge5 : 5 ≤ w := by
      have hdiv8 : w = 8 * (w / 8) + w % 8 := (Nat.div_add_mod w 8).symm
      by_cases hre : b.r % 2 = 0
      · rw [if_pos hre] at hw_mod8; rw [hw_mod8] at hdiv8; omega
      · rw [if_neg hre] at hw_mod8; rw [hw_mod8] at hdiv8; omega
    have hw_ne_pow3 : ∀ a : Nat, w ≠ 3 ^ a := by
      intro a hwa
      rw [hwa] at h8_dvd
      have hpow : 3 ^ b.r * 3 ^ a + 1 = 3 ^ (b.r + a) + 1 := by rw [Nat.pow_add]
      rw [hpow] at h8_dvd
      exact (pow3_mod8_and_add_one_not_dvd_8 (b.r + a)).2 h8_dvd
    exact ⟨hw_mod8, hw_ge5, hw_ne_pow3⟩
  · intro he2 b hb
    subst he2
    have hd_b := hall_dvd b hb
    have h3_dvd : 3 ∣ b.u := by simpa using hd_b
    have hb_mod3 : b.u % 3 = 0 := Nat.mod_eq_zero_of_dvd h3_dvd
    obtain ⟨bprev, hbprev_mem, hprev_eq⟩ := (hps b hb).2
    have hbp := hall bprev hbprev_mem
    rw [hbp.2.1] at hprev_eq
    have hd_bp := hall_dvd bprev hbprev_mem
    have h3_bp : 3 ∣ bprev.u := by simpa using hd_bp
    let w := b.u / 3
    let wp := bprev.u / 3
    have hw_mul : 3 * w = b.u := Nat.mul_div_cancel' h3_dvd
    have hwp_mul : 3 * wp = bprev.u := Nat.mul_div_cancel' h3_bp
    have hred_mul : 3 * (2 ^ (2 + b.r) * w) = 3 * (3 ^ bprev.r * wp + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      have hL : 3 * (2 ^ (2 + b.r) * w) = 2 ^ (2 + b.r) * (3 * w) := by ac_rfl
      have hR : 3 * (3 ^ bprev.r * wp) = 3 ^ bprev.r * (3 * wp) := by ac_rfl
      rw [hL, hR, hw_mul, hwp_mul]
      omega
    have hred : 2 ^ (2 + b.r) * w = 3 ^ bprev.r * wp + 1 :=
      Nat.eq_of_mul_eq_mul_left (by decide) hred_mul
    have h3_pow : 3 ∣ 3 ^ bprev.r := by
      have : bprev.r = (bprev.r - 1) + 1 := by have := hbp.1; omega
      rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 3 _
    have hmod3_rhs : (3 ^ bprev.r * wp + 1) % 3 = 1 := by
      rcases h3_pow with ⟨q, hq⟩
      rw [hq, Nat.mul_assoc, Nat.add_mod, Nat.mul_mod_right]
    have hw_n3 : w % 3 ≠ 0 := by
      intro hw0
      have hdiv3 : (2 ^ (2 + b.r) * w) % 3 = 0 := by
        have hw_eq : w = 3 * (w / 3) := by omega
        rw [hw_eq, Nat.mul_left_comm]
        omega
      rw [hred, hmod3_rhs] at hdiv3
      omega
    have hb_n9 : b.u % 9 ≠ 0 := by
      intro hb9
      have hw0 : w % 3 = 0 := by
        have hq : w = 3 * (w / 3) + w % 3 := (Nat.div_add_mod w 3).symm
        have h3w : b.u = 9 * (w / 3) + 3 * (w % 3) := by
          rw [← hw_mul]; conv => lhs; rw [hq, Nat.mul_add]
          omega
        omega
      exact hw_n3 hw0
    exact ⟨hb_mod3, hb_n9⟩

/-! ## Theorem 3.3: Provable Farey Upper-Convergent Witness Theorem -/

private theorem bernoulli_add_one_ge (x t : Nat) :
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

private theorem least_witness_nat (P : Nat → Prop) :
    (∃ t : Nat, 1 ≤ t ∧ P t) → ∃ t₀ : Nat, 1 ≤ t₀ ∧ P t₀ ∧ (∀ s : Nat, 1 ≤ s → s < t₀ → ¬ P s) := by
  rintro ⟨t, ht1, hPt⟩
  induction t using Nat.strongRecOn with
  | _ t ih =>
    by_cases hprev : ∃ s : Nat, 1 ≤ s ∧ s < t ∧ P s
    · rcases hprev with ⟨s, hs1, hst, hPs⟩
      exact ih s hst hs1 hPs
    · exact ⟨t, ht1, hPt, fun s hs1 hst hPs => hprev ⟨s, hs1, hst, hPs⟩⟩

private theorem pow2_ne_pow3_r2 {k S : Nat} (hS : 1 ≤ S) : 2 ^ k ≠ 3 ^ S := by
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

private theorem farey_escalate_step {pL qL pU qU : Nat}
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
      have hbern := bernoulli_add_one_ge (2 ^ pL) t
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
      least_witness_nat (fun s => 2 ^ (pU + s * pL) < 3 ^ (qU + s * qL)) ⟨t, ht_pos, hend⟩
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
          have hne := pow2_ne_pow3_r2 (k := pU + (s' + 1) * pL) (S := qU + (s' + 1) * qL) hq'_pos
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
      have hbern := bernoulli_add_one_ge (3 ^ qU) t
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
      least_witness_nat (fun s => 3 ^ (qL + s * qU) < 2 ^ (pL + s * pU)) ⟨t, ht_pos, hend⟩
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
          have hne := pow2_ne_pow3_r2 (k := pL + (s' + 1) * pU) (S := qL + (s' + 1) * qU) hq'_pos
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

private theorem farey_reach_min_ge (M : Nat) :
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
    · obtain ⟨pL', qL', pU', qU', hfb', hqL9', hqU9', hinc⟩ := farey_escalate_step hfb hqL9 hqU9
      exact ih pL' qL' pU' qU' hfb' hqL9' hqU9' (by omega)

/-- Theorem 3.3: Constructive Farey upper-convergent witness theorem (Half II size-only unclosability). -/
theorem farey_upper_convergent_unclosability_witness {A C₁ : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) (M : Nat) :
    ∃ k S m xmin : Nat,
      M ≤ xmin ∧ 9 ≤ xmin ∧ m = xmin ∧ m ≤ S ∧ 2 ≤ k ∧
      Nat.gcd k S = 1 ∧ 3 ^ S < 2 ^ k ∧
      2 ^ k * xmin ^ m < 3 ^ S * (xmin + 1) ^ m ∧
      2 ^ (9 * k) * (2 * xmin - 5) < 3 ^ (9 * S) * (2 * xmin + 6 * S - 5) ∧
      3 ^ S ≤ C₁ * k ^ A * (2 ^ k - 3 ^ S) := by
  have hm94 := farey_milestone_94
  obtain ⟨pL, qL, pU, qU, hfb, hqL9, hqU9, hmin_ge⟩ :=
    farey_reach_min_ge (max M 9) (max M 9) 84 53 65 41 hm94.bracket (by decide) (by decide) (by omega)
  let k := pU
  let S := qU
  let xmin := min qL qU
  let m := xmin
  have hM_le : M ≤ xmin := by dsimp only [xmin]; omega
  have h9_le : 9 ≤ xmin := by dsimp only [xmin]; omega
  have hm_le_S : m ≤ S := Nat.min_le_right qL qU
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
  have h2pow_qL : 2 ^ (k * qL) < 2 * 3 ^ (S * qL) := by
    have h1 : 2 ^ (k * qL) = 2 * (2 ^ pL) ^ qU := by
      dsimp only [k, S]
      rw [hfb.hdet, Nat.pow_succ, Nat.pow_mul, Nat.mul_comm _ 2]
    have h2 : (2 ^ pL) ^ qU < (3 ^ qL) ^ qU := pow_lt_pow_left_r2 hfb.hL qU hfb.hqU
    have h3 : (3 ^ qL) ^ qU = 3 ^ (S * qL) := by
      dsimp only [S]; rw [← Nat.pow_mul]; ac_rfl
    rw [h1, ← h3]
    omega
  have h9k_lt : 2 ^ (9 * k) < 2 * 3 ^ (9 * S) := by
    rcases Nat.lt_or_ge (2 ^ (9 * k)) (2 * 3 ^ (9 * S)) with hok | hbad
    · exact hok
    · exfalso
      have hp := Nat.pow_le_pow_left hbad qL
      rw [← Nat.pow_mul 2 (9 * k) qL, Nat.mul_pow 2 (3 ^ (9 * S)) qL, ← Nat.pow_mul 3 (9 * S) qL] at hp
      have h2pow9 : 2 ^ (9 * k * qL) = (2 ^ (k * qL)) ^ 9 := by
        rw [← Nat.pow_mul]; congr 1; ac_rfl
      have h3pow9 : 3 ^ (9 * S * qL) = (3 ^ (S * qL)) ^ 9 := by
        rw [← Nat.pow_mul]; congr 1; ac_rfl
      have hpow9_lt : (2 ^ (k * qL)) ^ 9 < (2 * 3 ^ (S * qL)) ^ 9 :=
        pow_lt_pow_left_r2 h2pow_qL 9 (by decide)
      rw [Nat.mul_pow 2 (3 ^ (S * qL)) 9] at hpow9_lt
      have h2_le : 2 ^ 9 ≤ 2 ^ qL := Nat.pow_le_pow_right (by decide : 0 < 2) hqL9
      have hle_rhs : 2 ^ 9 * (3 ^ (S * qL)) ^ 9 ≤ 2 ^ qL * (3 ^ (S * qL)) ^ 9 :=
        Nat.mul_le_mul_right ((3 ^ (S * qL)) ^ 9) h2_le
      rw [h2pow9, h3pow9] at hp
      have hlt_pow : (2 ^ (k * qL)) ^ 9 < 2 ^ qL * (3 ^ (S * qL)) ^ 9 :=
        Nat.lt_of_lt_of_le hpow9_lt hle_rhs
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
  have hsdw : 2 ^ k * xmin ^ m < 3 ^ S * (xmin + 1) ^ m := by
    have hbern := bernoulli_add_one_ge xmin m
    have hxm_ge2 : 2 * xmin ^ m ≤ (xmin + 1) ^ m := by
      have hm1 : m = (m - 1) + 1 := by omega
      have hterm : xmin ^ m = m * xmin ^ (m - 1) := by
        conv => lhs; rw [hm1, Nat.pow_succ]
        dsimp only [m]; ac_rfl
      omega
    have h1 : 2 ^ k * xmin ^ m < (2 * 3 ^ S) * xmin ^ m :=
      Nat.mul_lt_mul_of_pos_right hk_lt_2S (Nat.pow_pos (by omega))
    have h2 : (2 * 3 ^ S) * xmin ^ m = 3 ^ S * (2 * xmin ^ m) := by ac_rfl
    have h3 : 3 ^ S * (2 * xmin ^ m) ≤ 3 ^ S * (xmin + 1) ^ m :=
      Nat.mul_le_mul_left _ hxm_ge2
    omega
  have heliahou : 2 ^ (9 * k) * (2 * xmin - 5) < 3 ^ (9 * S) * (2 * xmin + 6 * S - 5) := by
    have h1 : 2 ^ (9 * k) * (2 * xmin - 5) < (2 * 3 ^ (9 * S)) * (2 * xmin - 5) :=
      Nat.mul_lt_mul_of_pos_right h9k_lt (by omega)
    have h2 : (2 * 3 ^ (9 * S)) * (2 * xmin - 5) = 3 ^ (9 * S) * (2 * (2 * xmin - 5)) := by ac_rfl
    have h3 : 2 * (2 * xmin - 5) < 2 * xmin + 6 * S - 5 := by omega
    have h4 : 3 ^ (9 * S) * (2 * (2 * xmin - 5)) < 3 ^ (9 * S) * (2 * xmin + 6 * S - 5) :=
      Nat.mul_lt_mul_of_pos_left h3 (Nat.pow_pos (by decide))
    omega
  have hrhin := hlog.2 k S hk_ge2 (by omega) hfb.hU
  exact ⟨k, S, m, xmin, hM_le, h9_le, rfl, hm_le_S, hk_ge2, hcop, hfb.hU, hsdw, heliahou, hrhin⟩

end CollatzResearch
