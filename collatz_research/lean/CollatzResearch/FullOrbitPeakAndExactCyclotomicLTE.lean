import CollatzResearch.Core
import CollatzResearch.Bernstein
import CollatzResearch.BlockCircuitGeneral
import CollatzResearch.BlockCircuitExact
import CollatzResearch.WaveCyclotomicRepulsion
import CollatzResearch.DualValuationAndAdelicObstruction
import CollatzResearch.AntipodalAndCyclotomicObstruction
import CollatzResearch.Base3CarryConservationAndDualBudget
import CollatzResearch.EliahouTightFareyAndBillionStepExclusion
import CollatzResearch.MultiEpochInEKTowerAndSharpCorrectionEnvelope
import CollatzResearch.Half1Reduction
import CollatzResearch.QuotientRingCyclotomicAndFareyWitness

/-!
# Stage 3 Module 62: Full-Orbit Peak Super-Compression & Exact Cyclotomic `p`-adic Valuation (LTE)

Pure `Init` Lean 4 formalization (zero Mathlib, zero `sorryAx`, zero custom axioms,
zero `native_decide`, zero large enumeration) of:
1. **`S3-B1a.1` (`cycle_parametric_full_orbit_supercompression`)**:
   Parametric full-orbit compression `(iterT t n)^e < D^d` for every `t : Nat` along a cycle.
2. **`S3-B1a.2` (`cycle_full_orbit_peak_supercompression_rhin14`)**:
   Concrete Rhin `(14, 458)` full-orbit peak compression (`x_t^2 < D`, `x_t^5 < D^2` at `n ≥ 556,000,000`;
   `x_t^100 < D^37`, coprimality lock on `x_t` & `|x_s - x_t|`, and rotated wave-sum quotient lock
   at `n ≥ 1,670,000,000,000`).
3. **`S3-B1b.1` (`padicVal`, `odd_prime_lte_exact`)**:
   Arbitrary-order odd-prime Lifting The Exponent (LTE) Lemma in pure `Init`.
4. **`S3-B1b.2` (`prodProperHomPhi`, `homPhi`, `cycle_exact_cyclotomic_padic_val`)**:
   Homogeneous cyclotomic polynomials `Φ_d(a, b)` and exact leak-free cyclotomic `p`-adic valuation
   `v_p(D) = v_p(Φ_d) + v_p(g / d)` (fixing `[FALSIFIED-20261202-04]` and handling `p ∣ d` via `d₀`).
5. **`S3-B1b.3` (`cycle_large_prime_B1a_auto_valuation`)**:
   Automatic non-divisibility `¬ (p ∣ n)` and locked `v_p(W)` for large prime factors under B1a.
-/

namespace CollatzResearch

/-! ## Part 1 (`S3-B1a`): Full-Orbit Peak Super-Compression -/

private theorem pow_lt_pow_right_m62 {a : Nat} (ha : 1 < a) :
    ∀ {m n : Nat}, m < n → a ^ m < a ^ n := by
  intro m n hmn
  have hdiff : n = m + (n - m) := by omega
  rw [hdiff, Nat.pow_add]
  have hpos : 1 ≤ a ^ m := Nat.pow_pos (by omega)
  have hgt : 1 < a ^ (n - m) := by
    have : 1 ≤ n - m := by omega
    have h1 : a ≤ a ^ (n - m) := by
      have hp1 : a ^ 1 ≤ a ^ (n - m) := Nat.pow_le_pow_right (by omega) this
      simpa using hp1
    exact Nat.lt_of_lt_of_le ha h1
  have hm := Nat.mul_lt_mul_of_pos_left hgt hpos
  simpa using hm

private theorem pow_lt_pow_left_m62 {a b : Nat} (hlt : a < b) :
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

private theorem iterT_cycle_shift_m62 {k n : Nat} (hcyc : iterT k n = n) (j : Nat) :
    iterT k (iterT j n) = iterT j n := by
  rw [← iterT_add, Nat.add_comm j k, iterT_add, hcyc]

private theorem oddCount_pos_of_cycle_m62 {k n : Nat}
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hcyc : iterT k n = n) :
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

/-- **`S3-B1a.1`**: Parametric pure `Nat` full-orbit super-compression `(iterT t n) ^ e < D ^ d`. -/
theorem cycle_parametric_full_orbit_supercompression
    {A C₁ e d n k : Nat}
    (hlog : Log23IrrationalityMeasure A C₁)
    (he : 1 ≤ e) (hd : 1 ≤ d) (hde : d ≤ e)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hcyc : iterT k n = n)
    (hS : 1 ≤ oddCount k n)
    (hcomp : 2 ^ e * (C₁ * (2 * oddCount k n) ^ A) ^ (e + d) * 3 ^ ((e - d) * oddCount k n) ≤
      2 ^ (e * oddCount k n)) :
    let S := oddCount k n
    let D := 2 ^ k - 3 ^ S
    ∀ t : Nat, (iterT t n) ^ e < D ^ d := by
  intro S D t
  have _ := hd
  have hglobal0 := cycle_sharp_global_upper_bound hcyc hS
  have h3lt2 : 3 ^ S < 2 ^ k := hglobal0.1
  have hD_pos : 1 ≤ D := by dsimp only [D, S] at h3lt2 ⊢; omega
  have hk_ge2 : 2 ≤ k := by
    rcases Nat.lt_or_ge k 2 with hlt | hge
    · exfalso
      have hk1 : k = 1 := by omega
      have h3ge : 3 ≤ 3 ^ S := by
        have : 3 ^ 1 ≤ 3 ^ S := Nat.pow_le_pow_right (by decide : 0 < 3) hS
        simpa using this
      have h2k : 2 ^ k = 2 := by rw [hk1]
      dsimp only [S] at h3ge
      omega
    · exact hge
  have hS_le_k : S ≤ k := by
    rcases Nat.lt_or_ge k S with hlt | hle
    · exfalso
      have h2_le_3 : 2 ^ S ≤ 3 ^ S := Nat.pow_le_pow_left (by decide : 2 ≤ 3) S
      have h2k_lt_2S : 2 ^ k < 2 ^ S := pow_lt_pow_right_m62 (by decide : 1 < 2) hlt
      omega
    · exact hle
  have hk_le_2S : k ≤ 2 * S := cycle_k_le_two_mul_oddCount hn hcyc
  have hrhin : 3 ^ S ≤ C₁ * k ^ A * D := hlog.2 k S hk_ge2 hS h3lt2
  let K := C₁ * k ^ A
  have hK_pos : 1 ≤ K := Nat.mul_pos hlog.1 (Nat.pow_pos (by omega))
  have h2k_le : 2 ^ k ≤ 2 * K * D := by
    have h1 : 2 ^ k = D + 3 ^ S := by dsimp only [D, S] at h3lt2 ⊢; omega
    have h2 : D ≤ K * D := Nat.le_mul_of_pos_left D hK_pos
    have h3 : (2 * K) * D = K * D + K * D := by rw [Nat.two_mul, Nat.add_mul]
    have h4 : D + 3 ^ S ≤ K * D + K * D := Nat.add_le_add h2 hrhin
    calc 2 ^ k = D + 3 ^ S := h1
      _ ≤ K * D + K * D := h4
      _ = 2 * K * D := h3.symm
  let x := iterT t n
  have hx_pos : 1 ≤ x := iterT_pos t hn
  have hx_cyc : iterT k x = x := iterT_cycle_shift_m62 hcyc t
  have hx_S : oddCount k x = S := oddCount_cycle_shift hcyc t
  have hgx := cycle_sharp_global_upper_bound hx_cyc (by rw [hx_S]; exact hS)
  rw [hx_S] at hgx
  have hDx_lt : D * x < 2 ^ (k - S) * 3 ^ S := by
    have h2S_pos : 1 ≤ 2 ^ S := Nat.pow_pos (by decide)
    have h3m2 : 3 ^ S - 2 ^ S < 3 ^ S := by
      have : 2 ^ S < 3 ^ S := pow_lt_pow_left_m62 (by decide : 2 < 3) S hS
      omega
    have h2ks_pos : 0 < 2 ^ (k - S) := Nat.pow_pos (by decide)
    have hmul := Nat.mul_lt_mul_of_pos_left h3m2 h2ks_pos
    exact Nat.lt_of_le_of_lt hgx.2.2 hmul
  have h2S_x_lt : 2 ^ S * x < 2 * K * 3 ^ S := by
    have h1 : 2 ^ S * (D * x) < 2 ^ S * (2 ^ (k - S) * 3 ^ S) :=
      Nat.mul_lt_mul_of_pos_left hDx_lt (Nat.pow_pos (by decide))
    have h2 : 2 ^ S * (2 ^ (k - S) * 3 ^ S) = 2 ^ k * 3 ^ S := by
      rw [← Nat.mul_assoc, ← Nat.pow_add]
      congr 1; congr 1; omega
    have h3 : 2 ^ k * 3 ^ S ≤ 2 * K * D * 3 ^ S := Nat.mul_le_mul_right (3 ^ S) h2k_le
    have hL : 2 ^ S * (D * x) = D * (2 ^ S * x) := by ac_rfl
    have hR : 2 * K * D * 3 ^ S = D * (2 * K * 3 ^ S) := by ac_rfl
    rw [hL, h2] at h1
    rw [hR] at h3
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le h1 h3)
  have hpow_e : (2 ^ S * x) ^ e < (2 * K * 3 ^ S) ^ e :=
    pow_lt_pow_left_m62 h2S_x_lt e he
  rw [Nat.mul_pow (2 ^ S) x e, ← Nat.pow_mul 2 S e, Nat.mul_comm S e] at hpow_e
  rw [Nat.mul_pow (2 * K) (3 ^ S) e, Nat.mul_pow 2 K e, ← Nat.pow_mul 3 S e, Nat.mul_comm S e] at hpow_e
  have hsplit3 : 3 ^ (e * S) = 3 ^ ((e - d) * S) * (3 ^ S) ^ d := by
    rw [← Nat.pow_mul 3 S d, Nat.mul_comm S d, ← Nat.pow_add 3]
    congr 1
    rw [← Nat.add_mul]
    congr 1
    omega
  have h3d : (3 ^ S) ^ d ≤ K ^ d * D ^ d := by
    have hp := Nat.pow_le_pow_left hrhin d
    rwa [Nat.mul_pow K D d] at hp
  have hbound_rhs : 2 ^ e * K ^ e * 3 ^ (e * S) ≤
      2 ^ e * K ^ (e + d) * 3 ^ ((e - d) * S) * D ^ d := by
    rw [hsplit3]
    have h1 : 2 ^ e * K ^ e * (3 ^ ((e - d) * S) * (3 ^ S) ^ d) ≤
        2 ^ e * K ^ e * (3 ^ ((e - d) * S) * (K ^ d * D ^ d)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3d)
    have h2 : 2 ^ e * K ^ e * (3 ^ ((e - d) * S) * (K ^ d * D ^ d)) =
        2 ^ e * (K ^ e * K ^ d) * 3 ^ ((e - d) * S) * D ^ d := by ac_rfl
    rw [h2, ← Nat.pow_add K e d] at h1
    exact h1
  have hK_le : K ≤ C₁ * (2 * S) ^ A := by
    dsimp only [K]
    exact Nat.mul_le_mul_left C₁ (Nat.pow_le_pow_left hk_le_2S A)
  have hK_pow_le : K ^ (e + d) ≤ (C₁ * (2 * S) ^ A) ^ (e + d) :=
    Nat.pow_le_pow_left hK_le (e + d)
  have hcomp_K : 2 ^ e * K ^ (e + d) * 3 ^ ((e - d) * S) ≤ 2 ^ (e * S) := by
    have h1 : 2 ^ e * K ^ (e + d) * 3 ^ ((e - d) * S) ≤
        2 ^ e * (C₁ * (2 * S) ^ A) ^ (e + d) * 3 ^ ((e - d) * S) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hK_pow_le)
    exact Nat.le_trans h1 hcomp
  have hfinal_mul : 2 ^ (e * S) * x ^ e < 2 ^ (e * S) * D ^ d :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hpow_e hbound_rhs)
      (Nat.mul_le_mul_right (D ^ d) hcomp_K)
  exact Nat.lt_of_mul_lt_mul_left hfinal_mul

private theorem mul_1000_lt_pow2 : ∀ q : Nat, 16 ≤ q → 1000 * (q + 1) < 2 ^ q := by
  intro q hq
  have hbase : 1000 * (16 + 1) < 2 ^ 16 := by decide
  have hq_eq : q = 16 + (q - 16) := by omega
  rw [hq_eq]
  generalize q - 16 = d
  induction d with
  | zero => exact hbase
  | succ d ih =>
    have h1 : 1000 * (16 + (d + 1) + 1) ≤ 2 * (1000 * (16 + d + 1)) := by omega
    rw [show 16 + (d + 1) = (16 + d) + 1 by omega, Nat.pow_succ, Nat.mul_comm (2 ^ (16 + d)) 2]
    omega

private theorem mul_100000_lt_pow2 : ∀ q : Nat, 25 ≤ q → 100000 * (q + 1) < 2 ^ q := by
  intro q hq
  have hbase : 100000 * (25 + 1) < 2 ^ 25 := by decide
  have hq_eq : q = 25 + (q - 25) := by omega
  rw [hq_eq]
  generalize q - 25 = d
  induction d with
  | zero => exact hbase
  | succ d ih =>
    have h1 : 100000 * (25 + (d + 1) + 1) ≤ 2 * (100000 * (25 + d + 1)) := by omega
    rw [show 25 + (d + 1) = (25 + d) + 1 by omega, Nat.pow_succ, Nat.mul_comm (2 ^ (25 + d)) 2]
    omega

private theorem pow2_div3_mul_pow3_le (S : Nat) :
    2 ^ (S / 3) * 3 ^ S ≤ 9 * 2 ^ (2 * S) := by
  have hdiv : S = 3 * (S / 3) + S % 3 := (Nat.div_add_mod S 3).symm
  have hmod : S % 3 ≤ 2 := Nat.lt_succ_iff.mp (Nat.mod_lt S (by decide))
  let q := S / 3
  let r := S % 3
  have hbase : 2 * 3 ^ 3 ≤ 2 ^ 6 := by decide
  have hq : (2 * 3 ^ 3) ^ q ≤ (2 ^ 6) ^ q := Nat.pow_le_pow_left hbase q
  rw [Nat.mul_pow 2 (3 ^ 3) q, ← Nat.pow_mul 3 3 q, ← Nat.pow_mul 2 6 q] at hq
  have hr3 : 3 ^ r ≤ 9 := by
    have : 3 ^ r ≤ 3 ^ 2 := Nat.pow_le_pow_right (by decide : 0 < 3) hmod
    simpa using this
  have hcomb := Nat.mul_le_mul hq hr3
  have hL : 2 ^ q * 3 ^ (3 * q) * 3 ^ r = 2 ^ q * 3 ^ S := by
    rw [Nat.mul_assoc, ← Nat.pow_add 3 (3 * q) r, ← hdiv]
  have hR : 2 ^ (6 * q) * 9 ≤ 9 * 2 ^ (2 * S) := by
    have h6q : 6 * q ≤ 2 * S := by dsimp only [q]; omega
    have hp : 2 ^ (6 * q) ≤ 2 ^ (2 * S) := Nat.pow_le_pow_right (by decide : 0 < 2) h6q
    rw [Nat.mul_comm (2 ^ (6 * q)) 9]
    exact Nat.mul_le_mul_left 9 hp
  rw [hL] at hcomb
  exact Nat.le_trans hcomb hR

private theorem pow2_div5_mul_pow3_3_le (S : Nat) :
    2 ^ (S / 5) * 3 ^ (3 * S) ≤ 3 ^ 12 * 2 ^ (5 * S) := by
  have hdiv : S = 5 * (S / 5) + S % 5 := (Nat.div_add_mod S 5).symm
  have hmod : S % 5 ≤ 4 := Nat.lt_succ_iff.mp (Nat.mod_lt S (by decide))
  let q := S / 5
  let r := S % 5
  have hbase : 2 * 3 ^ 15 ≤ 2 ^ 25 := by decide
  have hq : (2 * 3 ^ 15) ^ q ≤ (2 ^ 25) ^ q := Nat.pow_le_pow_left hbase q
  rw [Nat.mul_pow 2 (3 ^ 15) q, ← Nat.pow_mul 3 15 q, ← Nat.pow_mul 2 25 q] at hq
  have hr3 : 3 ^ (3 * r) ≤ 3 ^ 12 := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
  have hcomb := Nat.mul_le_mul hq hr3
  have hL : 2 ^ q * 3 ^ (15 * q) * 3 ^ (3 * r) = 2 ^ q * 3 ^ (3 * S) := by
    rw [Nat.mul_assoc, ← Nat.pow_add 3 (15 * q) (3 * r)]
    congr 2
    have hS_eq : 3 * S = 15 * q + 3 * r := by dsimp only [q, r]; omega
    exact hS_eq.symm
  have hR : 2 ^ (25 * q) * 3 ^ 12 ≤ 3 ^ 12 * 2 ^ (5 * S) := by
    have h25q : 25 * q ≤ 5 * S := by dsimp only [q]; omega
    have hp : 2 ^ (25 * q) ≤ 2 ^ (5 * S) := Nat.pow_le_pow_right (by decide : 0 < 2) h25q
    rw [Nat.mul_comm (2 ^ (25 * q)) (3 ^ 12)]
    exact Nat.mul_le_mul_left (3 ^ 12) hp
  rw [hL] at hcomb
  exact Nat.le_trans hcomb hR

set_option exponentiation.threshold 20000 in
private theorem two_mul_pow3_504_le_pow2_800 : 2 * 3 ^ 504 ≤ 2 ^ 800 := by
  have h1 : 1000 * 3 ^ 21 ≤ 609 * 2 ^ 34 := by decide
  have h1_3 : (1000 * 3 ^ 21) ^ 3 ≤ (609 * 2 ^ 34) ^ 3 := Nat.pow_le_pow_left h1 3
  rw [Nat.mul_pow 1000 (3 ^ 21) 3, ← Nat.pow_mul 3 21 3,
      Nat.mul_pow 609 (2 ^ 34) 3, ← Nat.pow_mul 2 34 3] at h1_3
  have h2 : 609 ^ 3 * 2 ^ 102 ≤ 904 * 1000 ^ 2 * 2 ^ 100 := by
    have hc : 609 ^ 3 * 4 ≤ 904 * 1000 ^ 2 := by decide
    have h2p : 2 ^ 102 = 4 * 2 ^ 100 := by
      rw [show (102 : Nat) = 2 + 100 by rfl, Nat.pow_add 2 2 100]
    rw [h2p, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right (2 ^ 100) hc
  have h3 : 1000 ^ 3 * 3 ^ 63 ≤ 904 * 1000 ^ 2 * 2 ^ 100 := Nat.le_trans h1_3 h2
  have h3' : 1000 ^ 2 * (1000 * 3 ^ 63) ≤ 1000 ^ 2 * (904 * 2 ^ 100) := by
    have hL : 1000 ^ 2 * (1000 * 3 ^ 63) = 1000 ^ 3 * 3 ^ 63 := by
      rw [← Nat.mul_assoc, ← Nat.pow_succ]
    have hR : 1000 ^ 2 * (904 * 2 ^ 100) = 904 * 1000 ^ 2 * 2 ^ 100 := by ac_rfl
    rw [hL, hR]; exact h3
  have h63 : 1000 * 3 ^ 63 ≤ 904 * 2 ^ 100 := Nat.le_of_mul_le_mul_left h3' (by decide)
  have h63_8 := Nat.pow_le_pow_left h63 8
  rw [Nat.mul_pow 1000 (3 ^ 63) 8, ← Nat.pow_mul 3 63 8,
      Nat.mul_pow 904 (2 ^ 100) 8, ← Nat.pow_mul 2 100 8] at h63_8
  have h904_2 : 904 ^ 2 ≤ 818 * 1000 := by decide
  have h904_4 : 904 ^ 4 ≤ 670 * 1000 ^ 3 := by
    have hs := Nat.pow_le_pow_left h904_2 2
    rw [← Nat.pow_mul 904 2 2, Nat.mul_pow 818 1000 2] at hs
    have hc : 818 ^ 2 ≤ 670 * 1000 := by decide
    have hc2 := Nat.mul_le_mul_right (1000 ^ 2) hc
    have hexp : 1000 * 1000 ^ 2 = 1000 ^ 3 := by
      rw [Nat.mul_comm 1000 (1000 ^ 2), ← Nat.pow_succ]
    rw [Nat.mul_assoc, hexp] at hc2
    exact Nat.le_trans hs hc2
  have h904_8 : 2 * 904 ^ 8 ≤ 1000 ^ 8 := by
    have hs := Nat.pow_le_pow_left h904_4 2
    rw [← Nat.pow_mul 904 4 2, Nat.mul_pow 670 (1000 ^ 3) 2, ← Nat.pow_mul 1000 3 2] at hs
    have hc : 2 * 670 ^ 2 ≤ 1000 ^ 2 := by decide
    have hm := Nat.mul_le_mul_left 2 hs
    have hc2 := Nat.mul_le_mul_right (1000 ^ 6) hc
    have hL : 2 * (670 ^ 2 * 1000 ^ 6) = 2 * 670 ^ 2 * 1000 ^ 6 := by ac_rfl
    rw [← Nat.pow_add 1000 2 6] at hc2
    rw [hL] at hm
    exact Nat.le_trans hm hc2
  have hcomb : 1000 ^ 8 * (2 * 3 ^ 504) ≤ 1000 ^ 8 * 2 ^ 800 := by
    have hL : 1000 ^ 8 * (2 * 3 ^ 504) = 2 * (1000 ^ 8 * 3 ^ 504) := by ac_rfl
    have h1 := Nat.mul_le_mul_left 2 h63_8
    have h2 : 2 * (904 ^ 8 * 2 ^ 800) ≤ 1000 ^ 8 * 2 ^ 800 := by
      have hA : 2 * (904 ^ 8 * 2 ^ 800) = (2 * 904 ^ 8) * 2 ^ 800 := by ac_rfl
      rw [hA]
      exact Nat.mul_le_mul_right (2 ^ 800) h904_8
    rw [hL]
    exact Nat.le_trans h1 h2
  exact Nat.le_of_mul_le_mul_left hcomb (by decide)

set_option exponentiation.threshold 20000 in
private theorem pow2_div8_mul_pow3_63_le (S : Nat) :
    2 ^ (S / 8) * 3 ^ (63 * S) ≤ 3 ^ 441 * 2 ^ (100 * S) := by
  have hdiv : S = 8 * (S / 8) + S % 8 := (Nat.div_add_mod S 8).symm
  have hmod : S % 8 ≤ 7 := Nat.lt_succ_iff.mp (Nat.mod_lt S (by decide))
  let q := S / 8
  let r := S % 8
  have hbase : 2 * 3 ^ 504 ≤ 2 ^ 800 := two_mul_pow3_504_le_pow2_800
  have hq : (2 * 3 ^ 504) ^ q ≤ (2 ^ 800) ^ q := Nat.pow_le_pow_left hbase q
  rw [Nat.mul_pow 2 (3 ^ 504) q, ← Nat.pow_mul 3 504 q, ← Nat.pow_mul 2 800 q] at hq
  have hr3 : 3 ^ (63 * r) ≤ 3 ^ 441 := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
  have hcomb := Nat.mul_le_mul hq hr3
  have hL : 2 ^ q * 3 ^ (504 * q) * 3 ^ (63 * r) = 2 ^ q * 3 ^ (63 * S) := by
    rw [Nat.mul_assoc, ← Nat.pow_add 3 (504 * q) (63 * r)]
    congr 2
    have hS_eq : 63 * S = 504 * q + 63 * r := by dsimp only [q, r]; omega
    exact hS_eq.symm
  have hR : 2 ^ (800 * q) * 3 ^ 441 ≤ 3 ^ 441 * 2 ^ (100 * S) := by
    have h800q : 800 * q ≤ 100 * S := by dsimp only [q]; omega
    have hp : 2 ^ (800 * q) ≤ 2 ^ (100 * S) := Nat.pow_le_pow_right (by decide : 0 < 2) h800q
    rw [Nat.mul_comm (2 ^ (800 * q)) (3 ^ 441)]
    exact Nat.mul_le_mul_left (3 ^ 441) hp
  rw [hL] at hcomb
  exact Nat.le_trans hcomb hR

private theorem validChain_rotateOne_aux :
    ∀ (xs : List Block) (b_tail : Block) (r_end u_end : Nat),
      ValidChain xs b_tail.r b_tail.u →
      1 ≤ b_tail.e →
      2 ^ (b_tail.e + r_end) * u_end + 1 = 3 ^ b_tail.r * b_tail.u + 2 ^ b_tail.e →
      ValidChain (xs ++ [b_tail]) r_end u_end := by
  intro xs
  induction xs with
  | nil =>
    intro b_tail r_end u_end _ he_tail htr_tail
    exact ⟨he_tail, htr_tail⟩
  | cons x xs ih =>
    intro b_tail r_end u_end hval he_tail htr_tail
    cases xs with
    | nil =>
      rcases hval with ⟨hx_e, hx_tr⟩
      exact ⟨hx_e, hx_tr, he_tail, htr_tail⟩
    | cons y ys =>
      rcases hval with ⟨hx_e, hx_tr, hrest⟩
      exact ⟨hx_e, hx_tr, ih b_tail r_end u_end hrest he_tail htr_tail⟩

private theorem validChain_rotateOne (b0 : Block) (bs : List Block)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u) :
    match rotateOne (b0 :: bs) with
    | [] => True
    | c0 :: crest => ValidChain (c0 :: crest) c0.r c0.u := by
  cases bs with
  | nil =>
    simpa [rotateOne] using hcyc
  | cons b1 rest =>
    rcases hcyc with ⟨hb0_e, hb0_tr, hrest⟩
    simpa [rotateOne] using validChain_rotateOne_aux (b1 :: rest) b0 b1.r b1.u hrest hb0_e hb0_tr

private theorem validChain_rotateBlocks (j : Nat) :
    ∀ (b0 : Block) (bs : List Block),
      ValidChain (b0 :: bs) b0.r b0.u →
      ∃ c0 : Block, ∃ crest : List Block,
        rotateBlocks j (b0 :: bs) = c0 :: crest ∧
        ValidChain (c0 :: crest) c0.r c0.u := by
  induction j with
  | zero =>
    intro b0 bs hcyc
    exact ⟨b0, bs, rfl, hcyc⟩
  | succ j ih =>
    intro b0 bs hcyc
    have hstep := validChain_rotateOne b0 bs hcyc
    cases hrot : rotateOne (b0 :: bs) with
    | nil => cases bs <;> simp [rotateOne] at hrot
    | cons d0 drest =>
      rw [hrot] at hstep
      obtain ⟨c0, crest, heq, hval⟩ := ih d0 drest hstep
      refine ⟨c0, crest, ?_, hval⟩
      change rotateBlocks j (rotateOne (b0 :: bs)) = c0 :: crest
      rw [hrot]
      exact heq

private theorem mem_rotateOne_iff_m62 {x : Block} {bs : List Block} :
    x ∈ rotateOne bs ↔ x ∈ bs := by
  cases bs with
  | nil => simp [rotateOne]
  | cons b rest =>
    simp only [rotateOne, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    exact or_comm

private theorem mem_rotateBlocks_iff_m62 (j : Nat) :
    ∀ {x : Block} {bs : List Block}, x ∈ rotateBlocks j bs ↔ x ∈ bs := by
  induction j with
  | zero => intro x bs; simp [rotateBlocks]
  | succ j ih =>
    intro x bs
    simp only [rotateBlocks, ih, mem_rotateOne_iff_m62]

private theorem mem_validChain_iterT_m62 :
    ∀ (l : List Block) (r_end u_end : Nat),
      ValidChain l r_end u_end →
      (∀ x ∈ l, 1 ≤ x.r ∧ 1 ≤ x.e ∧ 1 ≤ x.u) →
      match l with
      | [] => True
      | hd :: _ => ∀ x ∈ l, ∃ j : Nat, j < sumRE l ∧ iterT j (blockX hd) = blockX x := by
  intro l
  induction l with
  | nil => intro _ _ _ _; trivial
  | cons hd tl ih =>
    intro r_end u_end hval hall_l x hx
    rcases List.mem_cons.mp hx with rfl | hx_tl
    · refine ⟨0, ?_, rfl⟩
      have hhd := hall_l x (List.mem_cons_self _ _)
      simp only [sumRE]; omega
    · cases tl with
      | nil => simp at hx_tl
      | cons nxt tl2 =>
        rcases hval with ⟨he_hd, htr_hd, hrest⟩
        have hhd := hall_l hd (List.mem_cons_self _ _)
        have hnxt := hall_l nxt (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
        have hstep := validChain_trajectory_eq_waveSum hd [] nxt.r nxt.u
          ⟨he_hd, htr_hd⟩ (fun z hz => by simp at hz; subst hz; exact hhd) hnxt.1 hnxt.2.2
        dsimp only at hstep
        have hstep_eq : iterT (hd.r + hd.e) (blockX hd) = blockX nxt := by
          simpa [sumRE, blockX] using hstep.1
        obtain ⟨j, hj_lt, hj_eq⟩ := ih r_end u_end hrest
          (fun z hz => hall_l z (List.mem_cons_of_mem _ hz)) x hx_tl
        refine ⟨(hd.r + hd.e) + j, ?_, ?_⟩
        · change hd.r + hd.e + j < hd.r + hd.e + sumRE (nxt :: tl2)
          omega
        · rw [iterT_add, hstep_eq, hj_eq]

private theorem gcd_prime_coprime_lt {p x : Nat}
    (hp : IsPrimeNat p) (hx_pos : 1 ≤ x) (hx_lt : x < p) :
    Nat.gcd p x = 1 := by
  apply Nat.dvd_antisymm _ (Nat.one_dvd _)
  have hd1 : Nat.gcd p x ∣ p := Nat.gcd_dvd_left p x
  have hd2 : Nat.gcd p x ∣ x := Nat.gcd_dvd_right p x
  have hle : Nat.gcd p x ≤ x := Nat.le_of_dvd (by omega) hd2
  rcases hp.2 (Nat.gcd p x) hd1 with h1 | hp_eq
  · rw [h1]; exact Nat.dvd_refl 1
  · exfalso; omega

set_option exponentiation.threshold 20000 in
/-- **`S3-B1a.2`**: Concrete Rhin `(14, 458)` full-orbit peak compression (`x_t^2 < D`, `x_t^5 < D^2`,
    `x_t^100 < D^37`), coprimality lock on `x_t` & `|x_s - x_t|`, and rotated wave-sum quotient lock. -/
theorem cycle_full_orbit_peak_supercompression_rhin14
    (hlog : Log23IrrationalityMeasure 14 458)
    {n k : Nat} (hk : 1 ≤ k) (hcyc : iterT k n = n)
    (hsim : ∀ i j, i < j → j < k → iterT i n ≠ iterT j n)
    (hmin : ∀ j : Nat, j < k → n ≤ iterT j n) :
    let S := oddCount k n
    let D := 2 ^ k - 3 ^ S
    (556000000 ≤ n →
      (∀ t : Nat, (iterT t n) ^ 2 < D ∧ (iterT t n) ^ 5 < D ^ 2) ∧
      (∀ t : Nat, D ∣ correctionTerm k (iterT t n) ∧
        (correctionTerm k (iterT t n) / D) ^ 2 < D)) ∧
    (1670000000000 ≤ n →
      (∀ t : Nat, (iterT t n) ^ 100 < D ^ 37) ∧
      (∀ t : Nat, D ∣ correctionTerm k (iterT t n) ∧
        (correctionTerm k (iterT t n) / D) ^ 100 < D ^ 37) ∧
      (∀ p : Nat, IsPrimeNat p → p ∣ D → (∀ t : Nat, iterT t n < p) →
        (∀ t : Nat, Nat.gcd p (iterT t n) = 1 ∧
          Nat.gcd p (correctionTerm k (iterT t n) / D) = 1) ∧
        (∀ s t : Nat, iterT s n ≠ iterT t n →
          Nat.gcd p (natAbsDiff (iterT s n) (iterT t n)) = 1)) ∧
      (∀ b0 : Block, ∀ bs : List Block,
        (∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
        ValidChain (b0 :: bs) b0.r b0.u → blockX b0 = n →
        sumRE (b0 :: bs) = k → sumR (b0 :: bs) = S →
        ∀ j : Nat, D ∣ waveSum (rotateBlocks j (b0 :: bs)) ∧
          (waveSum (rotateBlocks j (b0 :: bs)) / D) ^ 100 < D ^ 37)) := by
  intro S D
  have hcorr_eq : ∀ (hn1 : 1 ≤ n) (hS : 1 ≤ S) (t : Nat),
      D ∣ correctionTerm k (iterT t n) ∧
      correctionTerm k (iterT t n) / D = iterT t n := by
    intro hn1 hS t
    have hD_pos : 1 ≤ D := by
      have := (cycle_sharp_global_upper_bound hcyc hS).1
      dsimp only [D, S] at this ⊢; omega
    have hxt := trajectory_identity k (iterT t n)
    rw [iterT_cycle_shift_m62 hcyc t, oddCount_cycle_shift hcyc t] at hxt
    have h3lt2 := (cycle_sharp_global_upper_bound hcyc hS).1
    have hC_eq : correctionTerm k (iterT t n) = D * iterT t n := by
      dsimp only [D, S] at h3lt2 ⊢
      rw [Nat.mul_sub_right_distrib]
      have hle : 3 ^ oddCount k n * iterT t n ≤ 2 ^ k * iterT t n :=
        Nat.mul_le_mul_right _ (Nat.le_of_lt h3lt2)
      omega
    rw [hC_eq]
    exact ⟨Nat.dvd_mul_right D _, Nat.mul_div_right _ hD_pos⟩
  constructor
  · intro hn556
    have hn1 : 1 ≤ n := by omega
    have hS : 1 ≤ S := oddCount_pos_of_cycle_m62 (by omega) hk hcyc
    have h47 := (simple_cycle_zero_rhin_S_ge_47468_tight hcyc hS hsim hn556 hmin).1
    have hS_lt_pow2 : S < 2 ^ (S / 1000) := by
      have hq : 16 ≤ S / 1000 := by dsimp only [S] at h47 ⊢; omega
      have hm := mul_1000_lt_pow2 (S / 1000) hq
      have hdiv : S < 1000 * (S / 1000 + 1) := by omega
      exact Nat.lt_trans hdiv hm
    have hcomp21 : 2 ^ 2 * (458 * (2 * S) ^ 14) ^ 3 * 3 ^ ((2 - 1) * S) ≤ 2 ^ (2 * S) := by
      have hsub : (2 - 1) * S = S := by omega
      rw [hsub]
      have h458 : 458 < 2 ^ 9 := by decide
      have hB : 2 ^ 2 * (458 * (2 * S) ^ 14) ^ 3 < 2 ^ 71 * 2 ^ (42 * (S / 1000)) := by
        have h1 : 458 * (2 * S) ^ 14 < 2 ^ 9 * (2 ^ 1 * 2 ^ (S / 1000)) ^ 14 := by
          have hs : 2 * S < 2 * 2 ^ (S / 1000) := Nat.mul_lt_mul_of_pos_left hS_lt_pow2 (by decide)
          have hsp := pow_lt_pow_left_m62 hs 14 (by decide)
          exact Nat.lt_of_lt_of_le
            (Nat.mul_lt_mul_of_pos_right h458 (Nat.pow_pos (by omega)))
            (Nat.mul_le_mul_left (2 ^ 9) (Nat.le_of_lt hsp))
        have h2 : (458 * (2 * S) ^ 14) ^ 3 < (2 ^ 9 * (2 ^ 1 * 2 ^ (S / 1000)) ^ 14) ^ 3 :=
          pow_lt_pow_left_m62 h1 3 (by decide)
        have h3 : (2 ^ 9 * (2 ^ 1 * 2 ^ (S / 1000)) ^ 14) ^ 3 =
            2 ^ 69 * 2 ^ (42 * (S / 1000)) := by
          rw [Nat.mul_pow (2 ^ 1), Nat.mul_pow (2 ^ 9), ← Nat.pow_mul 2 9 3,
              ← Nat.pow_mul 2 1 14, Nat.mul_pow (2 ^ (1 * 14)) ((2 ^ (S / 1000)) ^ 14) 3,
              ← Nat.pow_mul 2 (1 * 14) 3,
              ← Nat.pow_mul 2 (S / 1000) 14, ← Nat.pow_mul 2 (S / 1000 * 14) 3]
          rw [← Nat.mul_assoc, ← Nat.pow_add 2 (9 * 3) (1 * 14 * 3)]
          congr 1; congr 1; omega
        rw [h3] at h2
        have h4 := Nat.mul_lt_mul_of_pos_left h2 (by decide : 0 < 2 ^ 2)
        have hL : 2 ^ 2 * (2 ^ 69 * 2 ^ (42 * (S / 1000))) = 2 ^ 71 * 2 ^ (42 * (S / 1000)) := by
          rw [← Nat.mul_assoc, ← Nat.pow_add 2 2 69]
        rwa [hL] at h4
      have hmul3 : 2 ^ (S / 3) * (2 ^ 2 * (458 * (2 * S) ^ 14) ^ 3 * 3 ^ S) <
          2 ^ (S / 3) * 2 ^ (2 * S) := by
        have h1 : 2 ^ (S / 3) * (2 ^ 2 * (458 * (2 * S) ^ 14) ^ 3 * 3 ^ S) <
            2 ^ 71 * 2 ^ (42 * (S / 1000)) * (2 ^ (S / 3) * 3 ^ S) := by
          have hL : 2 ^ (S / 3) * (2 ^ 2 * (458 * (2 * S) ^ 14) ^ 3 * 3 ^ S) =
              (2 ^ 2 * (458 * (2 * S) ^ 14) ^ 3) * (2 ^ (S / 3) * 3 ^ S) := by ac_rfl
          rw [hL]
          exact Nat.mul_lt_mul_of_pos_right hB (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
        have h2 := pow2_div3_mul_pow3_le S
        have h9lt : 9 < 2 ^ 4 := by decide
        have h3 : 2 ^ 71 * 2 ^ (42 * (S / 1000)) * (2 ^ (S / 3) * 3 ^ S) <
            2 ^ (75 + 42 * (S / 1000)) * 2 ^ (2 * S) := by
          have ha : 2 ^ 71 * 2 ^ (42 * (S / 1000)) * (2 ^ (S / 3) * 3 ^ S) ≤
              2 ^ 71 * 2 ^ (42 * (S / 1000)) * (9 * 2 ^ (2 * S)) :=
            Nat.mul_le_mul_left _ h2
          have hb : 2 ^ 71 * 2 ^ (42 * (S / 1000)) * (9 * 2 ^ (2 * S)) <
              2 ^ 71 * 2 ^ (42 * (S / 1000)) * (2 ^ 4 * 2 ^ (2 * S)) :=
            Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_pos_right h9lt (Nat.pow_pos (by decide)))
              (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
          have hc : 2 ^ 71 * 2 ^ (42 * (S / 1000)) * (2 ^ 4 * 2 ^ (2 * S)) =
              2 ^ (75 + 42 * (S / 1000)) * 2 ^ (2 * S) := by
            rw [Nat.pow_add 2 75 (42 * (S / 1000)), Nat.pow_add 2 71 4]; ac_rfl
          rw [hc] at hb
          exact Nat.lt_of_le_of_lt ha hb
        have hexp : 75 + 42 * (S / 1000) ≤ S / 3 := by dsimp only [S] at h47 ⊢; omega
        have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
        have h4 : 2 ^ (75 + 42 * (S / 1000)) * 2 ^ (2 * S) ≤ 2 ^ (S / 3) * 2 ^ (2 * S) :=
          Nat.mul_le_mul_right (2 ^ (2 * S)) hp
        exact Nat.lt_of_lt_of_le (Nat.lt_trans h1 h3) h4
      exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left hmul3)
    have hcomp52 : 2 ^ 5 * (458 * (2 * S) ^ 14) ^ 7 * 3 ^ ((5 - 2) * S) ≤ 2 ^ (5 * S) := by
      have hsub : (5 - 2) * S = 3 * S := by omega
      rw [hsub]
      have h458 : 458 < 2 ^ 9 := by decide
      have hB : 2 ^ 5 * (458 * (2 * S) ^ 14) ^ 7 < 2 ^ 166 * 2 ^ (98 * (S / 1000)) := by
        have h1 : 458 * (2 * S) ^ 14 < 2 ^ 9 * (2 ^ 1 * 2 ^ (S / 1000)) ^ 14 := by
          have hs : 2 * S < 2 * 2 ^ (S / 1000) := Nat.mul_lt_mul_of_pos_left hS_lt_pow2 (by decide)
          have hsp := pow_lt_pow_left_m62 hs 14 (by decide)
          exact Nat.lt_of_lt_of_le
            (Nat.mul_lt_mul_of_pos_right h458 (Nat.pow_pos (by omega)))
            (Nat.mul_le_mul_left (2 ^ 9) (Nat.le_of_lt hsp))
        have h2 : (458 * (2 * S) ^ 14) ^ 7 < (2 ^ 9 * (2 ^ 1 * 2 ^ (S / 1000)) ^ 14) ^ 7 :=
          pow_lt_pow_left_m62 h1 7 (by decide)
        have h3 : (2 ^ 9 * (2 ^ 1 * 2 ^ (S / 1000)) ^ 14) ^ 7 =
            2 ^ 161 * 2 ^ (98 * (S / 1000)) := by
          rw [Nat.mul_pow (2 ^ 1), Nat.mul_pow (2 ^ 9), ← Nat.pow_mul 2 9 7,
              ← Nat.pow_mul 2 1 14, Nat.mul_pow (2 ^ (1 * 14)) ((2 ^ (S / 1000)) ^ 14) 7,
              ← Nat.pow_mul 2 (1 * 14) 7,
              ← Nat.pow_mul 2 (S / 1000) 14, ← Nat.pow_mul 2 (S / 1000 * 14) 7]
          rw [← Nat.mul_assoc, ← Nat.pow_add 2 (9 * 7) (1 * 14 * 7)]
          congr 1; congr 1; omega
        rw [h3] at h2
        have h4 := Nat.mul_lt_mul_of_pos_left h2 (by decide : 0 < 2 ^ 5)
        have hL : 2 ^ 5 * (2 ^ 161 * 2 ^ (98 * (S / 1000))) = 2 ^ 166 * 2 ^ (98 * (S / 1000)) := by
          rw [← Nat.mul_assoc, ← Nat.pow_add 2 5 161]
        rwa [hL] at h4
      have hmul5 : 2 ^ (S / 5) * (2 ^ 5 * (458 * (2 * S) ^ 14) ^ 7 * 3 ^ (3 * S)) <
          2 ^ (S / 5) * 2 ^ (5 * S) := by
        have h1 : 2 ^ (S / 5) * (2 ^ 5 * (458 * (2 * S) ^ 14) ^ 7 * 3 ^ (3 * S)) <
            2 ^ 166 * 2 ^ (98 * (S / 1000)) * (2 ^ (S / 5) * 3 ^ (3 * S)) := by
          have hL : 2 ^ (S / 5) * (2 ^ 5 * (458 * (2 * S) ^ 14) ^ 7 * 3 ^ (3 * S)) =
              (2 ^ 5 * (458 * (2 * S) ^ 14) ^ 7) * (2 ^ (S / 5) * 3 ^ (3 * S)) := by ac_rfl
          rw [hL]
          exact Nat.mul_lt_mul_of_pos_right hB (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
        have h2 := pow2_div5_mul_pow3_3_le S
        have h312lt : 3 ^ 12 < 2 ^ 20 := by decide
        have h3 : 2 ^ 166 * 2 ^ (98 * (S / 1000)) * (2 ^ (S / 5) * 3 ^ (3 * S)) <
            2 ^ (186 + 98 * (S / 1000)) * 2 ^ (5 * S) := by
          have ha : 2 ^ 166 * 2 ^ (98 * (S / 1000)) * (2 ^ (S / 5) * 3 ^ (3 * S)) ≤
              2 ^ 166 * 2 ^ (98 * (S / 1000)) * (3 ^ 12 * 2 ^ (5 * S)) :=
            Nat.mul_le_mul_left _ h2
          have hb : 2 ^ 166 * 2 ^ (98 * (S / 1000)) * (3 ^ 12 * 2 ^ (5 * S)) <
              2 ^ 166 * 2 ^ (98 * (S / 1000)) * (2 ^ 20 * 2 ^ (5 * S)) :=
            Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_pos_right h312lt (Nat.pow_pos (by decide)))
              (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
          have hc : 2 ^ 166 * 2 ^ (98 * (S / 1000)) * (2 ^ 20 * 2 ^ (5 * S)) =
              2 ^ (186 + 98 * (S / 1000)) * 2 ^ (5 * S) := by
            rw [Nat.pow_add 2 186 (98 * (S / 1000)), Nat.pow_add 2 166 20]; ac_rfl
          rw [hc] at hb
          exact Nat.lt_of_le_of_lt ha hb
        have hexp : 186 + 98 * (S / 1000) ≤ S / 5 := by dsimp only [S] at h47 ⊢; omega
        have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
        have h4 : 2 ^ (186 + 98 * (S / 1000)) * 2 ^ (5 * S) ≤ 2 ^ (S / 5) * 2 ^ (5 * S) :=
          Nat.mul_le_mul_right (2 ^ (5 * S)) hp
        exact Nat.lt_of_lt_of_le (Nat.lt_trans h1 h3) h4
      exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left hmul5)
    have hb21 := cycle_parametric_full_orbit_supercompression hlog
      (by decide : 1 ≤ 2) (by decide : 1 ≤ 1) (by decide : 1 ≤ 2) hn1 hk hcyc hS hcomp21
    have hb52 := cycle_parametric_full_orbit_supercompression hlog
      (by decide : 1 ≤ 5) (by decide : 1 ≤ 2) (by decide : 2 ≤ 5) hn1 hk hcyc hS hcomp52
    refine ⟨fun t => ⟨by simpa using hb21 t, hb52 t⟩, fun t => ?_⟩
    obtain ⟨hdvd, hdiv⟩ := hcorr_eq hn1 hS t
    exact ⟨hdvd, by rw [hdiv]; simpa using hb21 t⟩
  · intro hn167
    have hn1 : 1 ≤ n := by omega
    have hS : 1 ≤ S := oddCount_pos_of_cycle_m62 (by omega) hk hcyc
    have h107 := (eliahou_1993_zero_rhin_17M_bound hcyc hS hsim hn167 hmin).1
    have hS_lt_pow2 : S < 2 ^ (S / 100000) := by
      have hq : 25 ≤ S / 100000 := by dsimp only [S] at h107 ⊢; omega
      have hm := mul_100000_lt_pow2 (S / 100000) hq
      have hdiv : S < 100000 * (S / 100000 + 1) := by omega
      exact Nat.lt_trans hdiv hm
    have hcomp100 : 2 ^ 100 * (458 * (2 * S) ^ 14) ^ 137 * 3 ^ ((100 - 37) * S) ≤ 2 ^ (100 * S) := by
      have hsub : (100 - 37) * S = 63 * S := by omega
      rw [hsub]
      have h458 : 458 < 2 ^ 9 := by decide
      have hB : 2 ^ 100 * (458 * (2 * S) ^ 14) ^ 137 < 2 ^ 3251 * 2 ^ (1918 * (S / 100000)) := by
        have h1 : 458 * (2 * S) ^ 14 < 2 ^ 9 * (2 ^ 1 * 2 ^ (S / 100000)) ^ 14 := by
          have hs : 2 * S < 2 * 2 ^ (S / 100000) := Nat.mul_lt_mul_of_pos_left hS_lt_pow2 (by decide)
          have hsp := pow_lt_pow_left_m62 hs 14 (by decide)
          exact Nat.lt_of_lt_of_le
            (Nat.mul_lt_mul_of_pos_right h458 (Nat.pow_pos (by omega)))
            (Nat.mul_le_mul_left (2 ^ 9) (Nat.le_of_lt hsp))
        have h2 : (458 * (2 * S) ^ 14) ^ 137 < (2 ^ 9 * (2 ^ 1 * 2 ^ (S / 100000)) ^ 14) ^ 137 :=
          pow_lt_pow_left_m62 h1 137 (by decide)
        have h3 : (2 ^ 9 * (2 ^ 1 * 2 ^ (S / 100000)) ^ 14) ^ 137 =
            2 ^ 3151 * 2 ^ (1918 * (S / 100000)) := by
          rw [Nat.mul_pow (2 ^ 1), Nat.mul_pow (2 ^ 9), ← Nat.pow_mul 2 9 137,
              ← Nat.pow_mul 2 1 14, Nat.mul_pow (2 ^ (1 * 14)) ((2 ^ (S / 100000)) ^ 14) 137,
              ← Nat.pow_mul 2 (1 * 14) 137,
              ← Nat.pow_mul 2 (S / 100000) 14, ← Nat.pow_mul 2 (S / 100000 * 14) 137]
          rw [← Nat.mul_assoc, ← Nat.pow_add 2 (9 * 137) (1 * 14 * 137)]
          congr 1; congr 1; omega
        rw [h3] at h2
        have h4 := Nat.mul_lt_mul_of_pos_left h2 (by decide : 0 < 2 ^ 100)
        have hL : 2 ^ 100 * (2 ^ 3151 * 2 ^ (1918 * (S / 100000))) =
            2 ^ 3251 * 2 ^ (1918 * (S / 100000)) := by
          rw [← Nat.mul_assoc, ← Nat.pow_add 2 100 3151]
        rwa [hL] at h4
      have hmul8 : 2 ^ (S / 8) * (2 ^ 100 * (458 * (2 * S) ^ 14) ^ 137 * 3 ^ (63 * S)) <
          2 ^ (S / 8) * 2 ^ (100 * S) := by
        have h1 : 2 ^ (S / 8) * (2 ^ 100 * (458 * (2 * S) ^ 14) ^ 137 * 3 ^ (63 * S)) <
            2 ^ 3251 * 2 ^ (1918 * (S / 100000)) * (2 ^ (S / 8) * 3 ^ (63 * S)) := by
          have hL : 2 ^ (S / 8) * (2 ^ 100 * (458 * (2 * S) ^ 14) ^ 137 * 3 ^ (63 * S)) =
              (2 ^ 100 * (458 * (2 * S) ^ 14) ^ 137) * (2 ^ (S / 8) * 3 ^ (63 * S)) := by ac_rfl
          rw [hL]
          exact Nat.mul_lt_mul_of_pos_right hB (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
        have h2 := pow2_div8_mul_pow3_63_le S
        have h3441lt : 3 ^ 441 < 2 ^ 700 := by
          have h3_63 : 3 ^ 63 < 2 ^ 100 := by
            have h3_21 : 1000 * 3 ^ 21 ≤ 609 * 2 ^ 34 := by decide
            have h3_21_3 := Nat.pow_le_pow_left h3_21 3
            rw [Nat.mul_pow 1000 (3 ^ 21) 3, ← Nat.pow_mul 3 21 3,
                Nat.mul_pow 609 (2 ^ 34) 3, ← Nat.pow_mul 2 34 3] at h3_21_3
            have hc : 609 ^ 3 * 4 < 1000 ^ 3 := by decide
            have h4_2 : 609 ^ 3 * 2 ^ 102 = (609 ^ 3 * 4) * 2 ^ 100 := by
              rw [show (102 : Nat) = 2 + 100 by rfl, Nat.pow_add 2 2 100]
            rw [h4_2] at h3_21_3
            have hm2 := Nat.mul_lt_mul_of_pos_right hc (by decide : 0 < 2 ^ 100)
            exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt h3_21_3 hm2)
          have hp7 := pow_lt_pow_left_m62 h3_63 7 (by decide)
          rwa [← Nat.pow_mul 3 63 7, ← Nat.pow_mul 2 100 7] at hp7
        have h3 : 2 ^ 3251 * 2 ^ (1918 * (S / 100000)) * (2 ^ (S / 8) * 3 ^ (63 * S)) <
            2 ^ (3951 + 1918 * (S / 100000)) * 2 ^ (100 * S) := by
          have ha : 2 ^ 3251 * 2 ^ (1918 * (S / 100000)) * (2 ^ (S / 8) * 3 ^ (63 * S)) ≤
              2 ^ 3251 * 2 ^ (1918 * (S / 100000)) * (3 ^ 441 * 2 ^ (100 * S)) :=
            Nat.mul_le_mul_left _ h2
          have hb : 2 ^ 3251 * 2 ^ (1918 * (S / 100000)) * (3 ^ 441 * 2 ^ (100 * S)) <
              2 ^ 3251 * 2 ^ (1918 * (S / 100000)) * (2 ^ 700 * 2 ^ (100 * S)) :=
            Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_pos_right h3441lt (Nat.pow_pos (by decide)))
              (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
          have hc : 2 ^ 3251 * 2 ^ (1918 * (S / 100000)) * (2 ^ 700 * 2 ^ (100 * S)) =
              2 ^ (3951 + 1918 * (S / 100000)) * 2 ^ (100 * S) := by
            rw [Nat.pow_add 2 3951 (1918 * (S / 100000)), Nat.pow_add 2 3251 700]; ac_rfl
          rw [hc] at hb
          exact Nat.lt_of_le_of_lt ha hb
        have hexp : 3951 + 1918 * (S / 100000) ≤ S / 8 := by dsimp only [S] at h107 ⊢; omega
        have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
        have h4 : 2 ^ (3951 + 1918 * (S / 100000)) * 2 ^ (100 * S) ≤ 2 ^ (S / 8) * 2 ^ (100 * S) :=
          Nat.mul_le_mul_right (2 ^ (100 * S)) hp
        exact Nat.lt_of_lt_of_le (Nat.lt_trans h1 h3) h4
      exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left hmul8)
    have hb100 := cycle_parametric_full_orbit_supercompression hlog
      (by decide : 1 ≤ 100) (by decide : 1 ≤ 37) (by decide : 37 ≤ 100) hn1 hk hcyc hS hcomp100
    refine ⟨hb100, ?_, ?_, ?_⟩
    · intro t
      obtain ⟨hdvd, hdiv⟩ := hcorr_eq hn1 hS t
      exact ⟨hdvd, by rw [hdiv]; exact hb100 t⟩
    · intro p hp _ hlt
      refine ⟨fun t => ?_, fun s t hne => ?_⟩
      · have hxt_pos : 1 ≤ iterT t n := iterT_pos t hn1
        have hg1 := gcd_prime_coprime_lt hp hxt_pos (hlt t)
        have hdiv := (hcorr_eq hn1 hS t).2
        rw [hdiv]
        exact ⟨hg1, hg1⟩
      · have hdiff_pos : 1 ≤ natAbsDiff (iterT s n) (iterT t n) := by
          unfold natAbsDiff; split <;> omega
        have hdiff_lt : natAbsDiff (iterT s n) (iterT t n) < p := by
          have hs := hlt s
          have ht := hlt t
          unfold natAbsDiff; split <;> omega
        exact gcd_prime_coprime_lt hp hdiff_pos hdiff_lt
    · intro b0 bs hall hval hxb0 hsumRE hsumR j
      obtain ⟨c0, crest, hrot_eq, hc_val⟩ := validChain_rotateBlocks j b0 bs hval
      have hc0_mem : c0 ∈ b0 :: bs := by
        rw [← mem_rotateBlocks_iff_m62 j, hrot_eq]
        exact List.mem_cons_self _ _
      have hall_rot : ∀ b ∈ c0 :: crest, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u := by
        intro b hb
        rw [← hrot_eq, mem_rotateBlocks_iff_m62 j] at hb
        exact hall b hb
      have hSR_rot : sumR (c0 :: crest) = S := by
        rw [← hrot_eq, sumR_rotateBlocks, hsumR]
      have hSRE_rot : sumRE (c0 :: crest) = k := by
        rw [← hrot_eq, sumRE_rotateBlocks, hsumRE]
      have hwave := m_block_wave_sum_cycle_eq c0 crest (hall_rot c0 (List.mem_cons_self _ _)).2.2 hc_val
      rw [hSRE_rot, hSR_rot] at hwave
      have h3lt2 := (cycle_sharp_global_upper_bound hcyc hS).1
      have hD_pos : 1 ≤ D := by dsimp only [D, S] at h3lt2 ⊢; omega
      have hDx : D * blockX c0 = waveSum (c0 :: crest) := by
        dsimp only [D, S] at h3lt2 ⊢
        change (2 ^ k - 3 ^ oddCount k n) * blockX c0 = waveSum (c0 :: crest)
        rw [Nat.mul_sub_right_distrib]
        have hle : 3 ^ oddCount k n * blockX c0 ≤ 2 ^ k * blockX c0 :=
          Nat.mul_le_mul_right _ (Nat.le_of_lt h3lt2)
        change 2 ^ k * (2 ^ c0.r * c0.u - 1) = 3 ^ oddCount k n * (2 ^ c0.r * c0.u - 1) + waveSum (c0 :: crest) at hwave
        change 2 ^ k * (2 ^ c0.r * c0.u - 1) - 3 ^ oddCount k n * (2 ^ c0.r * c0.u - 1) = waveSum (c0 :: crest)
        omega
      rw [← hrot_eq] at hDx
      have hdvd : D ∣ waveSum (rotateBlocks j (b0 :: bs)) := ⟨blockX c0, hDx.symm⟩
      have hdiv : waveSum (rotateBlocks j (b0 :: bs)) / D = blockX c0 := by
        rw [← hDx, Nat.mul_div_right _ hD_pos]
      obtain ⟨t, _, ht_eq⟩ := mem_validChain_iterT_m62 (b0 :: bs) b0.r b0.u hval hall c0 hc0_mem
      rw [hxb0] at ht_eq
      rw [hdiv, ← ht_eq]
      exact ⟨hdvd, hb100 t⟩

/-! ## Part 2 (`S3-B1b`): Pure `Init` `padicVal`, Arbitrary-Order Odd-Prime LTE, & Exact Cyclotomic Valuation -/

/-- Exact `p`-adic valuation `v_p(x)` for `p ≥ 2` (`0` at `x = 0` or `p < 2`). -/
def padicVal (p x : Nat) : Nat :=
  if hp : 2 ≤ p then
    if hx : 1 ≤ x then
      if x % p = 0 then 1 + padicVal p (x / p) else 0
    else 0
  else 0
termination_by x
decreasing_by
  exact Nat.div_lt_self (by omega) (by omega)

private theorem padicVal_eq_zero_of_not_dvd {p x : Nat} (hp : 2 ≤ p) (hnd : ¬ (p ∣ x)) :
    padicVal p x = 0 := by
  unfold padicVal
  split
  · split
    · have hmod : x % p ≠ 0 := fun hm => hnd (Nat.dvd_of_mod_eq_zero hm)
      simp [hmod]
    · rfl
  · omega

private theorem padicVal_step_of_dvd {p x : Nat} (hp : 2 ≤ p) (hx : 1 ≤ x) (hd : p ∣ x) :
    padicVal p x = 1 + padicVal p (x / p) := by
  have hmod : x % p = 0 := Nat.mod_eq_zero_of_dvd hd
  conv => lhs; unfold padicVal
  simp [hp, hx, hmod]

private theorem padicVal_pos_iff {p x : Nat} (hp : 2 ≤ p) (hx : 1 ≤ x) :
    1 ≤ padicVal p x ↔ p ∣ x := by
  constructor
  · intro hpos
    by_cases hd : p ∣ x
    · exact hd
    · rw [padicVal_eq_zero_of_not_dvd hp hd] at hpos; omega
  · intro hd
    rw [padicVal_step_of_dvd hp hx hd]
    omega

private theorem padicVal_eq_zero_iff {p x : Nat} (hp : 2 ≤ p) (hx : 1 ≤ x) :
    padicVal p x = 0 ↔ ¬ (p ∣ x) := by
  constructor
  · intro hz hd
    have := (padicVal_pos_iff hp hx).mpr hd
    omega
  · exact padicVal_eq_zero_of_not_dvd hp

private theorem prime_dvd_mul_m62 {p a b : Nat} (hp : IsPrimeNat p) (hd : p ∣ a * b) :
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

private theorem prime_coprime_of_not_dvd_m62 {p x : Nat} (hp : IsPrimeNat p) (hnd : ¬ (p ∣ x)) :
    ∀ d, d ∣ p → d ∣ x → d = 1 := by
  intro d hdp hdx
  rcases hp.2 d hdp with h1 | rfl
  · exact h1
  · exact absurd hdx hnd

private theorem padicVal_mul_m62 {p : Nat} (hp : IsPrimeNat p) :
    ∀ x y : Nat, 1 ≤ x → 1 ≤ y → padicVal p (x * y) = padicVal p x + padicVal p y := by
  intro x
  induction x using Nat.strongRecOn with
  | _ x ihx =>
    intro y hx hy
    induction y using Nat.strongRecOn with
    | _ y ihy =>
      have hxy : 1 ≤ x * y := Nat.mul_pos hx hy
      by_cases hdx : p ∣ x
      · have hqx : 1 ≤ x / p := by
          rcases hdx with ⟨q, hq⟩
          have hqp : 1 ≤ q := by
            rcases Nat.eq_zero_or_pos q with h0 | hpq
            · rw [h0, Nat.mul_zero] at hq; omega
            · exact hpq
          rw [hq, Nat.mul_div_right _ (by have := hp.1; omega)]
          exact hqp
        have hlt : x / p < x := Nat.div_lt_self (by omega) hp.1
        have hdiv_eq : (x * y) / p = (x / p) * y := by
          rcases hdx with ⟨q, hq⟩
          rw [hq, Nat.mul_assoc, Nat.mul_div_right _ (by have := hp.1; omega),
              Nat.mul_div_right _ (by have := hp.1; omega)]
        have hdxy : p ∣ x * y := Nat.dvd_trans hdx (Nat.dvd_mul_right x y)
        rw [padicVal_step_of_dvd hp.1 hxy hdxy, hdiv_eq, ihx (x / p) hlt y hqx hy,
            padicVal_step_of_dvd hp.1 hx hdx]
        omega
      · by_cases hdy : p ∣ y
        · have hqy : 1 ≤ y / p := by
            rcases hdy with ⟨q, hq⟩
            have hqp : 1 ≤ q := by
              rcases Nat.eq_zero_or_pos q with h0 | hpq
              · rw [h0, Nat.mul_zero] at hq; omega
              · exact hpq
            rw [hq, Nat.mul_div_right _ (by have := hp.1; omega)]
            exact hqp
          have hlt : y / p < y := Nat.div_lt_self (by omega) hp.1
          have hdiv_eq : (x * y) / p = x * (y / p) := by
            rcases hdy with ⟨q, hq⟩
            rw [hq, Nat.mul_left_comm, Nat.mul_div_right _ (by have := hp.1; omega),
                Nat.mul_div_right _ (by have := hp.1; omega)]
          have hdxy : p ∣ x * y := Nat.dvd_trans hdy (Nat.dvd_mul_left y x)
          rw [padicVal_step_of_dvd hp.1 hxy hdxy, hdiv_eq, ihy (y / p) hlt hqy,
              padicVal_step_of_dvd hp.1 hy hdy]
          omega
        · have hndxy : ¬ (p ∣ x * y) := by
            intro h
            rcases prime_dvd_mul_m62 hp h with ha | hb
            · exact hdx ha
            · exact hdy hb
          rw [padicVal_eq_zero_of_not_dvd hp.1 hndxy,
              padicVal_eq_zero_of_not_dvd hp.1 hdx,
              padicVal_eq_zero_of_not_dvd hp.1 hdy]

private theorem padicVal_self_m62 {p : Nat} (hp : IsPrimeNat p) : padicVal p p = 1 := by
  rw [padicVal_step_of_dvd hp.1 (by have := hp.1; omega) (Nat.dvd_refl p),
      Nat.div_self (by have := hp.1; omega),
      padicVal_eq_zero_of_not_dvd hp.1 (fun hd => by have := Nat.le_of_dvd (by decide) hd; have := hp.1; omega)]

private theorem padicVal_pow_m62 {p x : Nat} (hp : IsPrimeNat p) (hx : 1 ≤ x) :
    ∀ k : Nat, padicVal p (x ^ k) = k * padicVal p x := by
  intro k
  induction k with
  | zero =>
    simp only [Nat.pow_zero, Nat.zero_mul]
    exact padicVal_eq_zero_of_not_dvd hp.1 (fun hd => by have := Nat.le_of_dvd (by decide) hd; have := hp.1; omega)
  | succ k ih =>
    rw [Nat.pow_succ, padicVal_mul_m62 hp (x ^ k) x (Nat.pow_pos hx) hx, ih, Nat.add_mul, Nat.one_mul]

private theorem geomSum_mul_b_mod_m62 {d a b : Nat} (hle : b ≤ a) (hd : d ∣ (a - b)) :
    ∀ g : Nat, d ∣ geomSum a b g → d ∣ g * b ^ g := by
  suffices hrep : ∀ g : Nat, ∃ Q : Nat, b * geomSum a b g = g * b ^ g + (a - b) * Q by
    intro g hdg
    obtain ⟨Q, hQ⟩ := hrep g
    have hL : d ∣ b * geomSum a b g := Nat.dvd_trans hdg (Nat.dvd_mul_left _ b)
    rw [hQ] at hL
    rcases hL with ⟨x, hx⟩
    rcases Nat.dvd_trans hd (Nat.dvd_mul_right (a - b) Q) with ⟨y, hy⟩
    refine ⟨x - y, ?_⟩
    rw [Nat.mul_sub_left_distrib]; omega
  have hpow_rep : ∀ g : Nat, ∃ P : Nat, a ^ g = b ^ g + (a - b) * P := by
    intro g
    refine ⟨geomSum a b g, ?_⟩
    have hm := geomSum_mul_sub a b hle g
    have hpl : b ^ g ≤ a ^ g := Nat.pow_le_pow_left hle g
    omega
  intro g
  induction g with
  | zero => exact ⟨0, by simp [geomSum]⟩
  | succ g ih =>
    obtain ⟨Q, hQ⟩ := ih
    obtain ⟨P, hP⟩ := hpow_rep g
    refine ⟨b * P + b * Q, ?_⟩
    simp only [geomSum]
    rw [Nat.mul_add, hP, hQ, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have h1 : b * b ^ g = b ^ (g + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have h2 : b * (g * b ^ g) = g * b ^ (g + 1) := by rw [Nat.pow_succ]; ac_rfl
    have h3 : (g + 1) * b ^ (g + 1) = b ^ (g + 1) + g * b ^ (g + 1) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h4 : b * ((a - b) * P) = (a - b) * (b * P) := by ac_rfl
    have h5 : b * ((a - b) * Q) = (a - b) * (b * Q) := by ac_rfl
    rw [h1, h2, h3, h4, h5]
    omega

private theorem padicVal_pow_sub_coprime {p x y m₀ : Nat}
    (hp : IsPrimeNat p) (hy : 1 ≤ y) (hyx : y < x)
    (hdvd : p ∣ x - y) (hny : ¬ (p ∣ y)) (hm₀ : 1 ≤ m₀) (hnm : ¬ (p ∣ m₀)) :
    padicVal p (x ^ m₀ - y ^ m₀) = padicVal p (x - y) := by
  have _ := hy
  have hmul : (x - y) * geomSum x y m₀ = x ^ m₀ - y ^ m₀ :=
    geomSum_mul_sub x y (Nat.le_of_lt hyx) m₀
  have hlt : y ^ m₀ < x ^ m₀ := pow_lt_pow_left_m62 hyx m₀ hm₀
  have hsub_pos : 1 ≤ x ^ m₀ - y ^ m₀ := by omega
  have hgs_pos : 1 ≤ geomSum x y m₀ := by
    rcases Nat.eq_zero_or_pos (geomSum x y m₀) with h0 | hpos
    · rw [h0, Nat.mul_zero] at hmul; omega
    · exact hpos
  have hnd_gs : ¬ (p ∣ geomSum x y m₀) := by
    intro hgs
    have hgm := geomSum_mul_b_mod_m62 (Nat.le_of_lt hyx) hdvd m₀ hgs
    rcases prime_dvd_mul_m62 hp hgm with hm | hyp
    · exact hnm hm
    · exact hny (by
        have hpow_dvd : ∀ k : Nat, p ∣ y ^ k → p ∣ y := by
          intro k
          induction k with
          | zero =>
            intro hd; rw [Nat.pow_zero] at hd
            have := Nat.le_of_dvd (by decide) hd; have := hp.1; omega
          | succ m ihm =>
            intro hm; rw [Nat.pow_succ] at hm
            rcases prime_dvd_mul_m62 hp hm with h1 | h2
            · exact ihm h1
            · exact h2
        exact hpow_dvd m₀ hyp)
  rw [← hmul, padicVal_mul_m62 hp (x - y) (geomSum x y m₀) (by omega) hgs_pos,
      padicVal_eq_zero_of_not_dvd hp.1 hnd_gs, Nat.add_zero]

private theorem not_dvd_pow_m62 {p b : Nat} (hp : IsPrimeNat p) (hnb : ¬ (p ∣ b)) :
    ∀ k : Nat, ¬ (p ∣ b ^ k) := by
  intro k
  induction k with
  | zero =>
    intro hd
    rw [Nat.pow_zero] at hd
    have := Nat.le_of_dvd (by decide) hd
    have := hp.1
    omega
  | succ k ih =>
    intro hd
    rw [Nat.pow_succ] at hd
    rcases prime_dvd_mul_m62 hp hd with h1 | h2
    · exact ih h1
    · exact hnb h2

private theorem factor_prime_pow_m62 {p : Nat} (hp : 2 ≤ p) :
    ∀ m : Nat, 1 ≤ m → ∃ v m₀ : Nat, 1 ≤ m₀ ∧ ¬ (p ∣ m₀) ∧ m = p ^ v * m₀ := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro hm
    by_cases hd : p ∣ m
    · have hq_pos : 1 ≤ m / p := by
        rcases hd with ⟨q, hq⟩
        have hqp : 1 ≤ q := by
          rcases Nat.eq_zero_or_pos q with h0 | hpos
          · rw [h0, Nat.mul_zero] at hq; omega
          · exact hpos
        rw [hq, Nat.mul_div_right _ (by omega)]
        exact hqp
      have hq_lt : m / p < m := Nat.div_lt_self (by omega) hp
      obtain ⟨v, m₀, hm₀, hnd, hfac⟩ := ih (m / p) hq_lt hq_pos
      refine ⟨v + 1, m₀, hm₀, hnd, ?_⟩
      have hm_eq : m = p * (m / p) := (Nat.mul_div_cancel' hd).symm
      rw [hm_eq, hfac, Nat.pow_succ]; ac_rfl
    · exact ⟨0, m, hm, hd, by simp⟩

/-- **`S3-B1b.1`**: Arbitrary-order odd-prime Lifting The Exponent (LTE) in pure `Init` Lean 4. -/
theorem odd_prime_lte_exact {p a b m : Nat}
    (hp : IsPrimeNat p) (hp_odd : p % 2 = 1)
    (hb : 1 ≤ b) (hba : b < a)
    (hdvd : p ∣ a - b) (hnb : ¬ (p ∣ b)) (hm : 1 ≤ m) :
    padicVal p (a ^ m - b ^ m) = padicVal p (a - b) + padicVal p m := by
  have hp_ge3 : 3 ≤ p := by have := hp.1; omega
  let mp := p / 2
  have hmp_pos : 1 ≤ mp := by dsimp only [mp]; omega
  have hp_eq : p = 2 * mp + 1 := by dsimp only [mp]; omega
  have hstep_p : ∀ x y : Nat, 1 ≤ y → y < x → p ∣ x - y → ¬ (p ∣ y) →
      padicVal p (x ^ p - y ^ p) = padicVal p (x - y) + 1 := by
    intro x y hy hyx hdxy hny
    have hcop_py : ∀ d, d ∣ p → d ∣ y → d = 1 := prime_coprime_of_not_dvd_m62 hp hny
    have hdvd' : (2 * mp + 1) ∣ (x - y) := by rw [← hp_eq]; exact hdxy
    have hcop' : ∀ d, d ∣ (2 * mp + 1) → d ∣ y → d = 1 := by rw [← hp_eq]; exact hcop_py
    have hlte := odd_cyclotomic_lte_v1 hmp_pos (Nat.le_of_lt hyx) hdvd' hcop'
    rw [← hp_eq] at hlte
    have hgs_pos : 1 ≤ geomSum x y p := by
      rcases Nat.eq_zero_or_pos (geomSum x y p) with h0 | hpos
      · exfalso
        have hmul := geomSum_mul_sub x y (Nat.le_of_lt hyx) p
        rw [h0, Nat.mul_zero] at hmul
        have hltp : y ^ p < x ^ p := pow_lt_pow_left_m62 hyx p (by omega)
        omega
      · exact hpos
    have hgs_val : padicVal p (geomSum x y p) = 1 := by
      rw [padicVal_step_of_dvd hp.1 hgs_pos hlte.1]
      have hnd2 : ¬ (p ∣ geomSum x y p / p) := by
        intro hdiv
        apply hlte.2
        rcases hlte.1 with ⟨q, hq⟩
        rw [hq, Nat.mul_div_right _ (by omega)] at hdiv
        rcases hdiv with ⟨r, hr⟩
        refine ⟨r, ?_⟩
        rw [hq, hr, Nat.pow_two]; ac_rfl
      have hqp_pos : 1 ≤ geomSum x y p / p := by
        rcases hlte.1 with ⟨q, hq⟩
        rw [hq, Nat.mul_div_right _ (by omega)]
        rcases Nat.eq_zero_or_pos q with h0 | hpos
        · rw [h0, Nat.mul_zero] at hq; omega
        · exact hpos
      rw [padicVal_eq_zero_of_not_dvd hp.1 hnd2]
    have hmul := geomSum_mul_sub x y (Nat.le_of_lt hyx) p
    rw [← hmul, padicVal_mul_m62 hp (x - y) (geomSum x y p) (by omega) hgs_pos, hgs_val]
  have hpow_p : ∀ v : Nat, padicVal p (a ^ (p ^ v) - b ^ (p ^ v)) = padicVal p (a - b) + v := by
    intro v
    induction v with
    | zero => simp
    | succ v ih =>
      have h1 : a ^ (p ^ (v + 1)) = (a ^ (p ^ v)) ^ p := by
        rw [Nat.pow_succ p v, Nat.pow_mul]
      have h2 : b ^ (p ^ (v + 1)) = (b ^ (p ^ v)) ^ p := by
        rw [Nat.pow_succ p v, Nat.pow_mul]
      rw [h1, h2]
      have hpv_pos : 1 ≤ p ^ v := Nat.pow_pos (by omega)
      have hbpv_pos : 1 ≤ b ^ (p ^ v) := Nat.pow_pos hb
      have hlt_pv : b ^ (p ^ v) < a ^ (p ^ v) := pow_lt_pow_left_m62 hba (p ^ v) hpv_pos
      have hd_pv : p ∣ a ^ (p ^ v) - b ^ (p ^ v) := by
        have hmul := geomSum_mul_sub a b (Nat.le_of_lt hba) (p ^ v)
        rw [← hmul]
        exact Nat.dvd_trans hdvd (Nat.dvd_mul_right _ _)
      have hnb_pv := not_dvd_pow_m62 hp hnb (p ^ v)
      rw [hstep_p _ _ hbpv_pos hlt_pv hd_pv hnb_pv, ih]
      omega
  obtain ⟨v, m₀, hm₀_pos, hnm₀, hm_fac⟩ := factor_prime_pow_m62 hp.1 m hm
  have hm_val : padicVal p m = v := by
    rw [hm_fac, padicVal_mul_m62 hp (p ^ v) m₀ (Nat.pow_pos (by omega)) hm₀_pos,
        padicVal_pow_m62 hp (by omega) v, padicVal_self_m62 hp, Nat.mul_one,
        padicVal_eq_zero_of_not_dvd hp.1 hnm₀, Nat.add_zero]
  rw [hm_val]
  rw [hm_fac]
  have h1 : a ^ (p ^ v * m₀) = (a ^ (p ^ v)) ^ m₀ := Nat.pow_mul a (p ^ v) m₀
  have h2 : b ^ (p ^ v * m₀) = (b ^ (p ^ v)) ^ m₀ := Nat.pow_mul b (p ^ v) m₀
  rw [h1, h2]
  have hpv_pos : 1 ≤ p ^ v := Nat.pow_pos (by omega)
  have hbpv_pos : 1 ≤ b ^ (p ^ v) := Nat.pow_pos hb
  have hlt_pv : b ^ (p ^ v) < a ^ (p ^ v) := pow_lt_pow_left_m62 hba (p ^ v) hpv_pos
  have hd_pv : p ∣ a ^ (p ^ v) - b ^ (p ^ v) := by
    have hmul := geomSum_mul_sub a b (Nat.le_of_lt hba) (p ^ v)
    rw [← hmul]
    exact Nat.dvd_trans hdvd (Nat.dvd_mul_right _ _)
  have hnb_pv := not_dvd_pow_m62 hp hnb (p ^ v)
  rw [padicVal_pow_sub_coprime hp hbpv_pos hlt_pv hd_pv hnb_pv hm₀_pos hnm₀, hpow_p v]

private def prodDivisorsLt (d : Nat) (f : (m : Nat) → m < d → Nat) : Nat → Nat
  | 0 => 1
  | k + 1 =>
    let rest := prodDivisorsLt d f k
    if h : k + 1 < d then
      if d % (k + 1) = 0 then f (k + 1) h * rest else rest
    else rest

/-- Homogeneous cyclotomic polynomial `Φ_d(a, b)` for `1 ≤ b < a`. -/
def homPhi (a b d : Nat) : Nat :=
  if d = 0 then 1
  else if d = 1 then a - b
  else (a ^ d - b ^ d) / prodDivisorsLt d (fun m _ => homPhi a b m) d
termination_by d

/-- Product of proper cyclotomic factors `∏_{m ∣ d, 1 ≤ m < d} Φ_m(a, b)`. -/
def prodProperHomPhi (a b d : Nat) : Nat :=
  prodDivisorsLt d (fun m _ => homPhi a b m) d

private theorem prodDivisorsLt_congr (d : Nat)
    (f g : (m : Nat) → m < d → Nat)
    (hfg : ∀ m (hm : m < d), f m hm = g m hm) :
    ∀ k : Nat, prodDivisorsLt d f k = prodDivisorsLt d g k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [prodDivisorsLt]
    rw [ih]
    split
    · split
      · rw [hfg (k + 1) _]
      · rfl
    · rfl

private theorem prodDivisorsLt_pos (d : Nat) (f : (m : Nat) → m < d → Nat)
    (hf : ∀ m (hm : m < d), 1 ≤ m → 1 ≤ f m hm) :
    ∀ k : Nat, 1 ≤ prodDivisorsLt d f k := by
  intro k
  induction k with
  | zero => simp [prodDivisorsLt]
  | succ k ih =>
    simp only [prodDivisorsLt]
    split
    · split
      · exact Nat.mul_pos (hf (k + 1) _ (by omega)) ih
      · exact ih
    · exact ih

private theorem prodDivisorsLt_prime_dvd_iff (d : Nat) (f : (m : Nat) → m < d → Nat)
    {p : Nat} (hp : IsPrimeNat p) :
    ∀ k : Nat, p ∣ prodDivisorsLt d f k ↔
      ∃ m : Nat, ∃ (hm : m < d), 1 ≤ m ∧ m ≤ k ∧ m ∣ d ∧ p ∣ f m hm := by
  intro k
  induction k with
  | zero =>
    simp only [prodDivisorsLt]
    constructor
    · intro hd; have := Nat.le_of_dvd (by decide) hd; have := hp.1; omega
    · rintro ⟨m, _, hm1, hm0, _⟩; omega
  | succ k ih =>
    simp only [prodDivisorsLt]
    by_cases hlt : k + 1 < d
    · simp only [hlt, dite_true]
      by_cases hdvd : d % (k + 1) = 0
      · simp only [hdvd, ite_true]
        constructor
        · intro h
          rcases prime_dvd_mul_m62 hp h with hf | hrest
          · exact ⟨k + 1, hlt, by omega, by omega, Nat.dvd_of_mod_eq_zero hdvd, hf⟩
          · obtain ⟨m, hm, hm1, hmk, hmd, hfm⟩ := ih.mp hrest
            exact ⟨m, hm, hm1, by omega, hmd, hfm⟩
        · rintro ⟨m, hm, hm1, hmk, hmd, hfm⟩
          rcases Nat.lt_or_eq_of_le hmk with hltm | rfl
          · exact Nat.dvd_trans (ih.mpr ⟨m, hm, hm1, by omega, hmd, hfm⟩) (Nat.dvd_mul_left _ _)
          · exact Nat.dvd_trans hfm (Nat.dvd_mul_right _ _)
      · simp only [hdvd, ite_false]
        rw [ih]
        constructor
        · rintro ⟨m, hm, hm1, hmk, hmd, hfm⟩
          exact ⟨m, hm, hm1, by omega, hmd, hfm⟩
        · rintro ⟨m, hm, hm1, hmk, hmd, hfm⟩
          have hne : m ≠ k + 1 := by
            intro heq; subst heq; exact hdvd (Nat.mod_eq_zero_of_dvd hmd)
          exact ⟨m, hm, hm1, by omega, hmd, hfm⟩
    · simp only [hlt, dite_false]
      rw [ih]
      constructor
      · rintro ⟨m, hm, hm1, hmk, hmd, hfm⟩
        exact ⟨m, hm, hm1, by omega, hmd, hfm⟩
      · rintro ⟨m, hm, hm1, hmk, hmd, hfm⟩
        exact ⟨m, hm, hm1, by omega, hmd, hfm⟩

private theorem prodDivisorsLt_padicVal_le_filter (d M p : Nat)
    (hp : IsPrimeNat p) (hM1 : 1 ≤ M) (hMd : M < d) (hMdvd : M ∣ d)
    (f : (m : Nat) → m < d → Nat)
    (hf_pos : ∀ m (hm : m < d), 1 ≤ m → 1 ≤ f m hm)
    (hf_zero : ∀ m (hm : m < d), 1 ≤ m → m ∣ d → ¬ (m ∣ M) → padicVal p (f m hm) = 0) :
    ∀ k : Nat, padicVal p (prodDivisorsLt d f k) ≤
      (if M ≤ k then padicVal p (f M hMd) else 0) +
      padicVal p (prodDivisorsLt M (fun m hm => f m (Nat.lt_trans hm hMd)) k) := by
  let f' : (m : Nat) → m < M → Nat := fun m hm => f m (Nat.lt_trans hm hMd)
  have hf'_pos : ∀ m (hm : m < M), 1 ≤ m → 1 ≤ f' m hm :=
    fun m hm hm1 => hf_pos m (Nat.lt_trans hm hMd) hm1
  intro k
  induction k with
  | zero =>
    simp only [prodDivisorsLt]
    rw [padicVal_eq_zero_of_not_dvd hp.1 (fun hd => by have := Nat.le_of_dvd (by decide) hd; have := hp.1; omega)]
    omega
  | succ k ih =>
    have hpos_d := prodDivisorsLt_pos d f hf_pos k
    have hpos_M := prodDivisorsLt_pos M f' hf'_pos k
    simp only [prodDivisorsLt]
    by_cases hlt_d : k + 1 < d
    · simp only [hlt_d, dite_true]
      by_cases hdvd_d : d % (k + 1) = 0
      · simp only [hdvd_d, ite_true]
        have hf_p := hf_pos (k + 1) hlt_d (by omega)
        rw [padicVal_mul_m62 hp _ _ hf_p hpos_d]
        by_cases hdiv_M : (k + 1) ∣ M
        · have hle_M : k + 1 ≤ M := Nat.le_of_dvd hM1 hdiv_M
          rcases Nat.lt_or_eq_of_le hle_M with hlt_M | heq_M
          · have hnot_le_k : ¬ (M ≤ k) := by omega
            have hnot_le_k1 : ¬ (M ≤ k + 1) := by omega
            have hm_M : M % (k + 1) = 0 := Nat.mod_eq_zero_of_dvd hdiv_M
            simp only [hnot_le_k, hnot_le_k1, hlt_M, hm_M, ite_false, dite_true, ite_true] at ih ⊢
            rw [Nat.zero_add] at ih
            have ih' : padicVal p (prodDivisorsLt d f k) ≤ padicVal p (prodDivisorsLt M f' k) := ih
            rw [padicVal_mul_m62 hp _ _ (hf'_pos (k + 1) hlt_M (by omega)) hpos_M]
            have hf_eq : f' (k + 1) hlt_M = f (k + 1) hlt_d := rfl
            rw [hf_eq]
            omega
          · have hnot_le_k : ¬ (M ≤ k) := by omega
            have hle_k1 : M ≤ k + 1 := by omega
            have hnot_lt_M : ¬ (k + 1 < M) := by omega
            simp only [hnot_le_k, hle_k1, hnot_lt_M, ite_false, ite_true, dite_false] at ih ⊢
            subst heq_M
            omega
        · have hfz := hf_zero (k + 1) hlt_d (by omega) (Nat.dvd_of_mod_eq_zero hdvd_d) hdiv_M
          rw [hfz, Nat.zero_add]
          have hstep_le :
              (if M ≤ k then padicVal p (f M hMd) else 0) + padicVal p (prodDivisorsLt M f' k) ≤
              (if M ≤ k + 1 then padicVal p (f M hMd) else 0) +
                padicVal p (if h : k + 1 < M then if M % (k + 1) = 0 then f' (k + 1) h * prodDivisorsLt M f' k else prodDivisorsLt M f' k else prodDivisorsLt M f' k) := by
            have ha : (if M ≤ k then padicVal p (f M hMd) else 0) ≤
                (if M ≤ k + 1 then padicVal p (f M hMd) else 0) := by
              split <;> split <;> omega
            have hb : padicVal p (prodDivisorsLt M f' k) ≤
                padicVal p (if h : k + 1 < M then if M % (k + 1) = 0 then f' (k + 1) h * prodDivisorsLt M f' k else prodDivisorsLt M f' k else prodDivisorsLt M f' k) := by
              by_cases hkM : k + 1 < M
              · simp only [hkM, dite_true]
                by_cases hmM : M % (k + 1) = 0
                · simp only [hmM, ite_true]
                  rw [padicVal_mul_m62 hp _ _ (hf'_pos (k + 1) hkM (by omega)) hpos_M]; omega
                · simp only [hmM, ite_false]; exact Nat.le_refl _
              · simp only [hkM, dite_false]; exact Nat.le_refl _
            exact Nat.add_le_add ha hb
          exact Nat.le_trans ih hstep_le
      · simp only [hdvd_d, ite_false]
        have hnot_M_eq : k + 1 ≠ M := by
          intro heq; subst heq; exact hdvd_d (Nat.mod_eq_zero_of_dvd hMdvd)
        have hnot_dvd_M : ¬ ((k + 1) ∣ M) := fun hd =>
          hdvd_d (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hd hMdvd))
        have hM_if : (M ≤ k + 1) ↔ (M ≤ k) := by omega
        by_cases hMk : M ≤ k
        · have hMk1 : M ≤ k + 1 := by omega
          have hnot_lt_M : ¬ (k + 1 < M) := by omega
          simp only [hMk, hMk1, hnot_lt_M, ite_true, dite_false] at ih ⊢
          exact ih
        · have hMk1 : ¬ (M ≤ k + 1) := by omega
          simp only [hMk, hMk1, ite_false] at ih ⊢
          by_cases hlt_M : k + 1 < M
          · have hm_M : M % (k + 1) ≠ 0 := fun hm => hnot_dvd_M (Nat.dvd_of_mod_eq_zero hm)
            simp only [hlt_M, hm_M, dite_true, ite_false]
            exact ih
          · simp only [hlt_M, dite_false]
            exact ih
    · simp only [hlt_d, dite_false]
      have hnot_lt_M : ¬ (k + 1 < M) := by omega
      have hMk : M ≤ k := by omega
      have hMk1 : M ≤ k + 1 := by omega
      simp only [hnot_lt_M, hMk, hMk1, dite_false, ite_true] at ih ⊢
      exact ih

private theorem prodDivisorsLt_dvd_prodDivisorsLt_m62 (d₁ d₂ : Nat)
    (f₁ : (m : Nat) → m < d₁ → Nat)
    (f₂ : (m : Nat) → m < d₂ → Nat)
    (heq : ∀ m (hm₁ : m < d₁) (hm₂ : m < d₂), f₁ m hm₁ = f₂ m hm₂)
    (hdvd_d : d₁ ∣ d₂) (hd₁_lt : d₁ < d₂) :
    ∀ k : Nat, prodDivisorsLt d₁ f₁ k ∣ prodDivisorsLt d₂ f₂ k := by
  intro k
  induction k with
  | zero => exact Nat.dvd_refl 1
  | succ k ih =>
    simp only [prodDivisorsLt]
    by_cases hlt1 : k + 1 < d₁
    · have hlt2 : k + 1 < d₂ := Nat.lt_trans hlt1 hd₁_lt
      simp only [hlt1, hlt2, dite_true]
      by_cases hm1 : d₁ % (k + 1) = 0
      · have hm2 : d₂ % (k + 1) = 0 :=
          Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hm1) hdvd_d)
        simp only [hm1, hm2, ite_true]
        rw [heq (k + 1) hlt1 hlt2]
        exact Nat.mul_dvd_mul_left _ ih
      · simp only [hm1, ite_false]
        by_cases hm2 : d₂ % (k + 1) = 0
        · simp only [hm2, ite_true]
          exact Nat.dvd_trans ih (Nat.dvd_mul_left _ _)
        · simp only [hm2, ite_false]
          exact ih
    · simp only [hlt1, dite_false]
      by_cases hlt2 : k + 1 < d₂
      · simp only [hlt2, dite_true]
        by_cases hm2 : d₂ % (k + 1) = 0
        · simp only [hm2, ite_true]
          exact Nat.dvd_trans ih (Nat.dvd_mul_left _ _)
        · simp only [hm2, ite_false]
          exact ih
      · simp only [hlt2, dite_false]
        exact ih

private theorem prodDivisorsLt_const_ge (d : Nat) (f : (m : Nat) → m < d → Nat) :
    ∀ k : Nat, d ≤ k → prodDivisorsLt d f k = prodDivisorsLt d f d := by
  intro k hk
  induction k with
  | zero =>
    have hd0 : d = 0 := by omega
    subst hd0; rfl
  | succ k ih =>
    by_cases hkd : d = k + 1
    · subst hkd; rfl
    · have hdk : d ≤ k := by omega
      simp only [prodDivisorsLt, show ¬ (k + 1 < d) by omega, dite_false]
      exact ih hdk

private theorem prodDivisorsLt_mono_dvd_full (d₁ d₂ : Nat) (hd₁_pos : 1 ≤ d₁)
    (f₁ : (m : Nat) → m < d₁ → Nat)
    (f₂ : (m : Nat) → m < d₂ → Nat)
    (heq : ∀ m (hm₁ : m < d₁) (hm₂ : m < d₂), f₁ m hm₁ = f₂ m hm₂)
    (hdvd_d : d₁ ∣ d₂) (hd₁_lt : d₁ < d₂) :
    prodDivisorsLt d₁ f₁ d₁ * f₂ d₁ hd₁_lt ∣ prodDivisorsLt d₂ f₂ d₂ := by
  have hk_step : ∀ k : Nat, d₁ ≤ k →
      prodDivisorsLt d₁ f₁ d₁ * f₂ d₁ hd₁_lt ∣ prodDivisorsLt d₂ f₂ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hkd : d₁ = k + 1
      · have hprev := prodDivisorsLt_dvd_prodDivisorsLt_m62 d₁ d₂ f₁ f₂ heq hdvd_d hd₁_lt k
        have hd1_eq : prodDivisorsLt d₁ f₁ k = prodDivisorsLt d₁ f₁ d₁ := by
          have h1 := prodDivisorsLt_const_ge d₁ f₁ (k + 1) (by omega)
          have h2 : prodDivisorsLt d₁ f₁ (k + 1) = prodDivisorsLt d₁ f₁ k := by
            simp only [prodDivisorsLt, show ¬ (k + 1 < d₁) by omega, dite_false]
          rw [← h2, h1]
        rw [hd1_eq] at hprev
        simp only [prodDivisorsLt]
        have hlt2 : k + 1 < d₂ := by rw [← hkd]; exact hd₁_lt
        have hm2 : d₂ % (k + 1) = 0 := by rw [← hkd]; exact Nat.mod_eq_zero_of_dvd hdvd_d
        simp only [hlt2, hm2, dite_true, ite_true]
        have hmul := Nat.mul_dvd_mul_left (f₂ (k + 1) hlt2) hprev
        have hcomm : f₂ (k + 1) hlt2 * prodDivisorsLt d₁ f₁ d₁ =
            prodDivisorsLt d₁ f₁ d₁ * f₂ d₁ hd₁_lt := by
          subst hkd; exact Nat.mul_comm _ _
        rwa [hcomm] at hmul
      · have hih := ih (by omega)
        simp only [prodDivisorsLt]
        split
        · split
          · exact Nat.dvd_trans hih (Nat.dvd_mul_left _ _)
          · exact hih
        · exact hih
  exact hk_step d₂ (Nat.le_of_lt hd₁_lt)

private theorem least_prime_dvd_m62 :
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
      have hd_ge2 : 2 ≤ d := by omega
      have hd_lt : d < n := by
        have := Nat.le_of_dvd (by omega) hdn
        omega
      obtain ⟨p, hp_prime, hpd⟩ := ih d hd_lt hd_ge2
      exact ⟨p, hp_prime, Nat.dvd_trans hpd hdn⟩

private theorem dvd_of_forall_prime_padicVal_le :
    ∀ U V : Nat, 1 ≤ U → 1 ≤ V →
      (∀ p : Nat, IsPrimeNat p → padicVal p U ≤ padicVal p V) → U ∣ V := by
  intro U
  induction U using Nat.strongRecOn with
  | _ U ih =>
    intro V hU hV hval
    rcases Nat.eq_or_lt_of_le hU with h1 | hU2
    · rw [← h1]; exact Nat.one_dvd V
    · obtain ⟨p, hp, hpU⟩ := least_prime_dvd_m62 U hU2
      have hvpU : 1 ≤ padicVal p U := (padicVal_pos_iff hp.1 hU).mpr hpU
      have hvpV : 1 ≤ padicVal p V := Nat.le_trans hvpU (hval p hp)
      have hpV : p ∣ V := (padicVal_pos_iff hp.1 hV).mp hvpV
      have hp_pos : 1 ≤ p := by have := hp.1; omega
      have hU' : 1 ≤ U / p := by
        rcases hpU with ⟨q, hq⟩
        rw [hq, Nat.mul_div_right _ hp_pos]
        rcases Nat.eq_zero_or_pos q with h0 | hq_pos
        · rw [h0, Nat.mul_zero] at hq; omega
        · exact hq_pos
      have hV' : 1 ≤ V / p := by
        rcases hpV with ⟨q, hq⟩
        rw [hq, Nat.mul_div_right _ hp_pos]
        rcases Nat.eq_zero_or_pos q with h0 | hq_pos
        · rw [h0, Nat.mul_zero] at hq; omega
        · exact hq_pos
      have hltU : U / p < U := Nat.div_lt_self (by omega) hp.1
      have hval' : ∀ q : Nat, IsPrimeNat q → padicVal q (U / p) ≤ padicVal q (V / p) := by
        intro q hq
        have hqU := padicVal_mul_m62 hq p (U / p) hp_pos hU'
        have hqV := padicVal_mul_m62 hq p (V / p) hp_pos hV'
        rw [Nat.mul_div_cancel' hpU] at hqU
        rw [Nat.mul_div_cancel' hpV] at hqV
        have := hval q hq
        omega
      have hdvd_sub := ih (U / p) hltU (V / p) hU' hV' hval'
      rcases hdvd_sub with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      calc V = p * (V / p) := (Nat.mul_div_cancel' hpV).symm
        _ = p * ((U / p) * t) := by rw [ht]
        _ = (p * (U / p)) * t := by ac_rfl
        _ = U * t := by rw [Nat.mul_div_cancel' hpU]

private theorem pow_sub_dvd_pow_sub_of_dvd {a b m d : Nat} (hle : b ≤ a) (hmd : m ∣ d) :
    (a ^ m - b ^ m) ∣ (a ^ d - b ^ d) := by
  rcases hmd with ⟨r, rfl⟩
  have hbm_le_am : b ^ m ≤ a ^ m := Nat.pow_le_pow_left hle m
  have hmul := geomSum_mul_sub (a ^ m) (b ^ m) hbm_le_am r
  rw [← Nat.pow_mul a m r, ← Nat.pow_mul b m r] at hmul
  exact ⟨geomSum (a ^ m) (b ^ m) r, hmul.symm⟩

private theorem least_ord_pow_sub_iff {p a b : Nat} (hp : IsPrimeNat p)
    (hb : 1 ≤ b) (hba : b < a) (hnb : ¬ (p ∣ b))
    (hex : ∃ k : Nat, 1 ≤ k ∧ p ∣ a ^ k - b ^ k) :
    ∃ d₀ : Nat, 1 ≤ d₀ ∧ p ∣ a ^ d₀ - b ^ d₀ ∧
      (∀ k : Nat, 1 ≤ k → (p ∣ a ^ k - b ^ k ↔ d₀ ∣ k)) := by
  have _ := hb
  obtain ⟨k₀, hk₀, hpk₀⟩ := hex
  have hleast : ∃ d₀ : Nat, 1 ≤ d₀ ∧ p ∣ a ^ d₀ - b ^ d₀ ∧
      (∀ m : Nat, 1 ≤ m → m < d₀ → ¬ (p ∣ a ^ m - b ^ m)) := by
    induction k₀ using Nat.strongRecOn with
    | _ k ih =>
      by_cases hmin : ∀ m : Nat, 1 ≤ m → m < k → ¬ (p ∣ a ^ m - b ^ m)
      · exact ⟨k, hk₀, hpk₀, hmin⟩
      · have hex2 : ∃ m : Nat, 1 ≤ m ∧ m < k ∧ p ∣ a ^ m - b ^ m := by
          apply Classical.byContradiction
          intro hno
          apply hmin
          intro m hm1 hmk hm_dvd
          exact hno ⟨m, hm1, hmk, hm_dvd⟩
        rcases hex2 with ⟨m, hm1, hmk, hm_dvd⟩
        exact ih m hmk hm1 hm_dvd
  obtain ⟨d₀, hd₀_pos, hd₀_dvd, hd₀_min⟩ := hleast
  refine ⟨d₀, hd₀_pos, hd₀_dvd, fun k hk => ?_⟩
  constructor
  · intro hpk
    let q := k / d₀
    let r := k % d₀
    have hdiv : k = q * d₀ + r := by dsimp only [q, r]; rw [Nat.mul_comm]; exact (Nat.div_add_mod k d₀).symm
    have hr_lt : r < d₀ := Nat.mod_lt k hd₀_pos
    by_cases hr0 : r = 0
    · exact Nat.dvd_of_mod_eq_zero hr0
    · exfalso
      have hr_pos : 1 ≤ r := by omega
      have hqd_dvd : p ∣ a ^ (q * d₀) - b ^ (q * d₀) := by
        have hm := pow_sub_dvd_pow_sub_of_dvd (Nat.le_of_lt hba) ⟨q, Nat.mul_comm q d₀⟩
        exact Nat.dvd_trans hd₀_dvd hm
      have hident : b ^ (q * d₀) * (a ^ r - b ^ r) + a ^ r * (a ^ (q * d₀) - b ^ (q * d₀)) =
          a ^ k - b ^ k := by
        have hba_r : b ^ r ≤ a ^ r := Nat.pow_le_pow_left (Nat.le_of_lt hba) r
        have hba_qd : b ^ (q * d₀) ≤ a ^ (q * d₀) := Nat.pow_le_pow_left (Nat.le_of_lt hba) (q * d₀)
        have hba_k : b ^ k ≤ a ^ k := Nat.pow_le_pow_left (Nat.le_of_lt hba) k
        rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
        have h1 : b ^ (q * d₀) * a ^ r = a ^ r * b ^ (q * d₀) := by ac_rfl
        have h2 : b ^ (q * d₀) * b ^ r = b ^ k := by rw [← Nat.pow_add, hdiv]
        have h3 : a ^ r * a ^ (q * d₀) = a ^ k := by rw [← Nat.pow_add, Nat.add_comm r (q * d₀), ← hdiv]
        have hle1 : b ^ (q * d₀) * b ^ r ≤ b ^ (q * d₀) * a ^ r := Nat.mul_le_mul_left _ hba_r
        have hle2 : a ^ r * b ^ (q * d₀) ≤ a ^ r * a ^ (q * d₀) := Nat.mul_le_mul_left _ hba_qd
        omega
      have hpr_mul : p ∣ b ^ (q * d₀) * (a ^ r - b ^ r) := by
        have h2 : p ∣ a ^ r * (a ^ (q * d₀) - b ^ (q * d₀)) :=
          Nat.dvd_trans hqd_dvd (Nat.dvd_mul_left _ _)
        rcases hpk with ⟨x, hx⟩
        rcases h2 with ⟨y, hy⟩
        have hle_yx : y ≤ x := by
          rcases Nat.lt_or_ge x y with hbad | hok
          · exfalso
            have hp_pos : 0 < p := by have := hp.1; omega
            have hm := Nat.mul_lt_mul_of_pos_left hbad hp_pos
            have hle_sum : a ^ r * (a ^ (q * d₀) - b ^ (q * d₀)) ≤ a ^ k - b ^ k := by omega
            omega
          · exact hok
        refine ⟨x - y, ?_⟩
        rw [Nat.mul_sub_left_distrib p x y, ← hx, ← hy]; omega
      rcases prime_dvd_mul_m62 hp hpr_mul with hb_dvd | hr_dvd
      · exact not_dvd_pow_m62 hp hnb (q * d₀) hb_dvd
      · exact hd₀_min r hr_pos hr_lt hr_dvd
  · intro hdvd_k
    exact Nat.dvd_trans hd₀_dvd (pow_sub_dvd_pow_sub_of_dvd (Nat.le_of_lt hba) hdvd_k)

private theorem div_pos_of_dvd_m62 {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : b ∣ a) : 1 ≤ a / b := by
  rcases hd with ⟨t, ht⟩
  rw [ht, Nat.mul_div_right _ hb]
  rcases Nat.eq_zero_or_pos t with h0 | htp
  · rw [h0, Nat.mul_zero] at ht; omega
  · exact htp

private theorem homPhi_dvd_sub_coprime {a b : Nat} (hb : 1 ≤ b) (hba : b < a)
    (hcop : ∀ t : Nat, t ∣ a → t ∣ b → t = 1) :
    ∀ d : Nat, 1 ≤ d →
      1 ≤ homPhi a b d ∧
      prodProperHomPhi a b d * homPhi a b d = a ^ d - b ^ d ∧
      1 ≤ prodProperHomPhi a b d := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro hd1
    rcases Nat.eq_or_lt_of_le hd1 with rfl | hd2
    · refine ⟨by simp [homPhi]; omega, ?_, ?_⟩
      · change prodDivisorsLt 1 (fun m _ => homPhi a b m) 1 * homPhi a b 1 = a ^ 1 - b ^ 1
        simp only [prodDivisorsLt, show ¬ (1 < 1) by decide, dite_false, Nat.one_mul]
        simp [homPhi]
      · change 1 ≤ prodDivisorsLt 1 (fun m _ => homPhi a b m) 1
        simp only [prodDivisorsLt, show ¬ (1 < 1) by decide, dite_false]; decide
    · have hih_pos : ∀ m (hm : m < d), 1 ≤ m → 1 ≤ homPhi a b m :=
        fun m hm hm1 => (ih m hm hm1).1
      have hU_pos : 1 ≤ prodProperHomPhi a b d :=
        prodDivisorsLt_pos d (fun m _ => homPhi a b m) hih_pos d
      have hV_pos : 1 ≤ a ^ d - b ^ d := by
        have := pow_lt_pow_left_m62 hba d hd1; omega
      have hU_dvd_V : prodProperHomPhi a b d ∣ a ^ d - b ^ d := by
        apply dvd_of_forall_prime_padicVal_le _ _ hU_pos hV_pos
        intro p hp
        by_cases hpU : p ∣ prodProperHomPhi a b d
        · have hex_m := (prodDivisorsLt_prime_dvd_iff d (fun m _ => homPhi a b m) hp d).mp hpU
          rcases hex_m with ⟨m₀, hm₀_lt, hm₀_pos, _, hm₀_dvd, hp_phi⟩
          have hm₀_eq := (ih m₀ hm₀_lt hm₀_pos).2.1
          have hpm₀ : p ∣ a ^ m₀ - b ^ m₀ := by
            rw [← hm₀_eq]
            exact Nat.dvd_trans hp_phi (Nat.dvd_mul_left _ _)
          have hnb : ¬ (p ∣ b) := by
            intro hpb
            have hpa_pow : p ∣ a ^ m₀ := by
              have hle : b ^ m₀ ≤ a ^ m₀ := Nat.pow_le_pow_left (Nat.le_of_lt hba) m₀
              have hpb_pow : p ∣ b ^ m₀ := by
                have : m₀ = (m₀ - 1) + 1 := by omega
                rw [this, Nat.pow_succ]; exact Nat.dvd_trans hpb (Nat.dvd_mul_left _ _)
              rcases hpm₀ with ⟨x, hx⟩
              rcases hpb_pow with ⟨y, hy⟩
              exact ⟨x + y, by rw [Nat.mul_add, ← hx, ← hy]; omega⟩
            have hpa : p ∣ a := by
              have hpow_dvd : ∀ k : Nat, p ∣ a ^ k → p ∣ a := by
                intro k
                induction k with
                | zero =>
                  intro hd; rw [Nat.pow_zero] at hd
                  have := Nat.le_of_dvd (by decide) hd; have := hp.1; omega
                | succ m ihm =>
                  intro hm; rw [Nat.pow_succ] at hm
                  rcases prime_dvd_mul_m62 hp hm with h1 | h2
                  · exact ihm h1
                  · exact h2
              exact hpow_dvd m₀ hpa_pow
            have hp1 := hcop p hpa hpb
            have := hp.1; omega
          obtain ⟨d₀, hd₀_pos, hd₀_dvd, hd₀_iff⟩ :=
            least_ord_pow_sub_iff hp hb hba hnb ⟨m₀, hm₀_pos, hpm₀⟩
          have hd₀_dvd_m₀ : d₀ ∣ m₀ := (hd₀_iff m₀ hm₀_pos).mp hpm₀
          have hd₀_dvd_d : d₀ ∣ d := Nat.dvd_trans hd₀_dvd_m₀ hm₀_dvd
          have hd₀_lt_d : d₀ < d := Nat.lt_of_le_of_lt (Nat.le_of_dvd hm₀_pos hd₀_dvd_m₀) hm₀_lt
          let q := d / d₀
          have hq_pos : 1 ≤ q := div_pos_of_dvd_m62 (by omega) hd₀_pos hd₀_dvd_d
          obtain ⟨e, u, hu_pos, hnu, hq_fac⟩ := factor_prime_pow_m62 hp.1 q hq_pos
          let M := if u = 1 then d₀ * p ^ (e - 1) else d₀ * p ^ e
          have hM_pos : 1 ≤ M := by
            dsimp only [M]; split <;> exact Nat.mul_pos hd₀_pos (Nat.pow_pos (by have := hp.1; omega))
          have hd_eq : d = d₀ * q := (Nat.mul_div_cancel' hd₀_dvd_d).symm
          have hM_lt_d : M < d := by
            dsimp only [M]
            by_cases hu1 : u = 1
            · rw [if_pos hu1]
              have he_pos : 1 ≤ e := by
                rcases Nat.eq_zero_or_pos e with h0 | he
                · exfalso
                  rw [hu1, h0, Nat.pow_zero, Nat.mul_one] at hq_fac
                  rw [hq_fac, Nat.mul_one] at hd_eq
                  omega
                · exact he
              have hp_lt : p ^ (e - 1) < p ^ e := by
                have hp_ge2 := hp.1
                have he_eq : e = (e - 1) + 1 := by omega
                conv => rhs; rw [he_eq, Nat.pow_succ]
                have hpos_pe : 1 ≤ p ^ (e - 1) := Nat.pow_pos (by omega)
                have hmul := Nat.mul_lt_mul_of_pos_left (by omega : 1 < p) hpos_pe
                simpa using hmul
              have hmul := Nat.mul_lt_mul_of_pos_left hp_lt hd₀_pos
              rw [hu1, Nat.mul_one] at hq_fac
              rwa [← hq_fac, ← hd_eq] at hmul
            · rw [if_neg hu1]
              have hu2 : 2 ≤ u := by omega
              have hpe_pos : 1 ≤ p ^ e := Nat.pow_pos (by have := hp.1; omega)
              have hpe_lt : p ^ e < p ^ e * u := by
                have hmul := Nat.mul_lt_mul_of_pos_left (by omega : 1 < u) hpe_pos
                simpa using hmul
              have hmul := Nat.mul_lt_mul_of_pos_left hpe_lt hd₀_pos
              rwa [← hq_fac, ← hd_eq] at hmul
          have hM_dvd_d : M ∣ d := by
            rw [hd_eq, hq_fac]
            dsimp only [M]
            by_cases hu1 : u = 1
            · rw [if_pos hu1]
              have he_pos : 1 ≤ e := by
                rcases Nat.eq_zero_or_pos e with h0 | he
                · exfalso; rw [hu1, h0, Nat.pow_zero, Nat.mul_one] at hq_fac
                  rw [hq_fac, Nat.mul_one] at hd_eq; omega
                · exact he
              have he_eq : e = (e - 1) + 1 := by omega
              refine ⟨p * u, ?_⟩
              conv => lhs; rhs; rw [he_eq, Nat.pow_succ]
              ac_rfl
            · rw [if_neg hu1]
              exact ⟨u, by ac_rfl⟩
          have hf_zero : ∀ m (hm : m < d), 1 ≤ m → m ∣ d → ¬ (m ∣ M) →
              padicVal p (homPhi a b m) = 0 := by
            intro m hm_lt hm1 hm_dvd hm_not_M
            have hm_eq := (ih m hm_lt hm1).2.1
            have hm_pos_phi := (ih m hm_lt hm1).1
            by_cases hd₀_m : d₀ ∣ m
            · have hr_pos : 1 ≤ m / d₀ := div_pos_of_dvd_m62 hm1 hd₀_pos hd₀_m
              have hm_split : m = d₀ * (m / d₀) := (Nat.mul_div_cancel' hd₀_m).symm
              obtain ⟨i, w, hw_pos, hnw, hr_fac⟩ := factor_prime_pow_m62 hp.1 (m / d₀) hr_pos
              have hr_dvd_q : m / d₀ ∣ q := by
                rcases hm_dvd with ⟨t, ht⟩
                rw [hm_split, hd_eq] at ht
                have h1 : d₀ * q = d₀ * ((m / d₀) * t) := by rw [ht]; ac_rfl
                exact ⟨t, Nat.eq_of_mul_eq_mul_left hd₀_pos h1⟩
              have hi_le_e : i ≤ e := by
                rcases Nat.lt_or_ge e i with hlt_i | hle
                · exfalso
                  have hpi_dvd_q : p ^ i ∣ p ^ e * u := by
                    rw [← hq_fac]
                    exact Nat.dvd_trans ⟨w, hr_fac⟩ hr_dvd_q
                  have hsplit : p ^ i = p ^ e * p ^ (i - e) := by
                    rw [← Nat.pow_add]; congr 1; omega
                  rw [hsplit] at hpi_dvd_q
                  rcases hpi_dvd_q with ⟨t, ht⟩
                  have hpe_pos : 0 < p ^ e := Nat.pow_pos (by have := hp.1; omega)
                  have hu_eq : u = p ^ (i - e) * t :=
                    Nat.eq_of_mul_eq_mul_left hpe_pos (by rw [ht]; ac_rfl)
                  have hp_dvd_u : p ∣ u := by
                    have hsub : i - e = (i - e - 1) + 1 := by omega
                    rw [hsub, Nat.pow_succ] at hu_eq
                    exact ⟨p ^ (i - e - 1) * t, by rw [hu_eq]; ac_rfl⟩
                  exact hnu hp_dvd_u
                · exact hle
              have hw_ge2 : 2 ≤ w := by
                rcases Nat.eq_or_lt_of_le hw_pos with rfl | hw2
                · exfalso
                  rw [Nat.mul_one] at hr_fac
                  rw [hr_fac] at hm_split
                  dsimp only [M] at hm_not_M
                  by_cases hu1 : u = 1
                  · rw [if_pos hu1] at hm_not_M
                    have hi_lt_e : i < e := by
                      rcases Nat.lt_or_eq_of_le hi_le_e with hlt | rfl
                      · exact hlt
                      · exfalso
                        rw [hu1, Nat.mul_one] at hq_fac
                        rw [← hq_fac, ← hd_eq] at hm_split
                        omega
                    apply hm_not_M
                    have hsub : p ^ (e - 1) = p ^ i * p ^ (e - 1 - i) := by
                      rw [← Nat.pow_add]; congr 1; omega
                    exact ⟨p ^ (e - 1 - i), by rw [hm_split, hsub]; ac_rfl⟩
                  · rw [if_neg hu1] at hm_not_M
                    apply hm_not_M
                    have hsub : p ^ e = p ^ i * p ^ (e - i) := by
                      rw [← Nat.pow_add]; congr 1; omega
                    exact ⟨p ^ (e - i), by rw [hm_split, hsub]; ac_rfl⟩
                · exact hw2
              let m' := d₀ * p ^ i
              have hm'_pos : 1 ≤ m' := Nat.mul_pos hd₀_pos (Nat.pow_pos (by have := hp.1; omega))
              have hm'_lt_m : m' < m := by
                have hm_eq_mw : m = m' * w := by dsimp only [m']; rw [hm_split, hr_fac]; ac_rfl
                have hmul := Nat.mul_lt_mul_of_pos_left (by omega : 1 < w) hm'_pos
                rw [Nat.mul_one] at hmul
                rwa [← hm_eq_mw] at hmul
              have hm'_dvd_m : m' ∣ m := ⟨w, by dsimp only [m']; rw [hm_split, hr_fac]; ac_rfl⟩
              have hm'_lt_d : m' < d := Nat.lt_trans hm'_lt_m hm_lt
              have hm'_eq := (ih m' hm'_lt_d hm'_pos).2.1
              have hdvd_prod : (a ^ m' - b ^ m') ∣ prodProperHomPhi a b m := by
                rw [← hm'_eq]
                exact prodDivisorsLt_mono_dvd_full m' m hm'_pos
                  (fun k _ => homPhi a b k) (fun k _ => homPhi a b k)
                  (fun _ _ _ => rfl) hm'_dvd_m hm'_lt_m
              have hbm'_pos : 1 ≤ b ^ m' := Nat.pow_pos hb
              have hbm'_lt : b ^ m' < a ^ m' := pow_lt_pow_left_m62 hba m' hm'_pos
              have hpm' : p ∣ a ^ m' - b ^ m' := (hd₀_iff m' hm'_pos).mpr ⟨p ^ i, rfl⟩
              have hnb_m' : ¬ (p ∣ b ^ m') := not_dvd_pow_m62 hp hnb m'
              have hval_eq : padicVal p (a ^ m - b ^ m) = padicVal p (a ^ m' - b ^ m') := by
                have hm_mw : m = m' * w := by dsimp only [m']; rw [hm_split, hr_fac]; ac_rfl
                rw [hm_mw, Nat.pow_mul a m' w, Nat.pow_mul b m' w]
                exact padicVal_pow_sub_coprime hp hbm'_pos hbm'_lt hpm' hnb_m' hw_pos hnw
              have hU_m_pos : 1 ≤ prodProperHomPhi a b m := (ih m hm_lt hm1).2.2
              have hle_val1 : padicVal p (a ^ m' - b ^ m') ≤ padicVal p (prodProperHomPhi a b m) := by
                rcases hdvd_prod with ⟨t, ht⟩
                have ht_pos : 1 ≤ t := by
                  rcases Nat.eq_zero_or_pos t with h0 | ht1
                  · rw [h0, Nat.mul_zero] at ht; omega
                  · exact ht1
                rw [ht, padicVal_mul_m62 hp _ _ (by omega) ht_pos]
                omega
              have hval_sum := padicVal_mul_m62 hp (prodProperHomPhi a b m) (homPhi a b m) hU_m_pos hm_pos_phi
              rw [hm_eq] at hval_sum
              omega
            · have hnpm : ¬ (p ∣ a ^ m - b ^ m) := fun hd => hd₀_m ((hd₀_iff m hm1).mp hd)
              have hnp_phi : ¬ (p ∣ homPhi a b m) := fun hd =>
                hnpm (by rw [← hm_eq]; exact Nat.dvd_trans hd (Nat.dvd_mul_left _ _))
              exact padicVal_eq_zero_of_not_dvd hp.1 hnp_phi
          have hfilt := prodDivisorsLt_padicVal_le_filter d M p hp hM_pos hM_lt_d hM_dvd_d
            (fun m _ => homPhi a b m) hih_pos hf_zero d
          have hle_Md : M ≤ d := by omega
          simp only [hle_Md, ite_true] at hfilt
          have hcongr : prodDivisorsLt M (fun m hm => homPhi a b m) d = prodProperHomPhi a b M := by
            rw [prodDivisorsLt_const_ge M _ d (Nat.le_of_lt hM_lt_d)]
            rfl
          rw [hcongr] at hfilt
          have hM_eq := (ih M hM_lt_d hM_pos).2.1
          have hM_phi_pos := (ih M hM_lt_d hM_pos).1
          have hM_U_pos := (ih M hM_lt_d hM_pos).2.2
          have hval_M := padicVal_mul_m62 hp (prodProperHomPhi a b M) (homPhi a b M) hM_U_pos hM_phi_pos
          rw [hM_eq] at hval_M
          have hMd_sub := pow_sub_dvd_pow_sub_of_dvd (Nat.le_of_lt hba) hM_dvd_d
          have hle_MV : padicVal p (a ^ M - b ^ M) ≤ padicVal p (a ^ d - b ^ d) := by
            rcases hMd_sub with ⟨t, ht⟩
            have hVM_pos : 1 ≤ a ^ M - b ^ M := by
              have := pow_lt_pow_left_m62 hba M hM_pos; omega
            have ht_pos : 1 ≤ t := by
              rcases Nat.eq_zero_or_pos t with h0 | ht1
              · rw [h0, Nat.mul_zero] at ht; omega
              · exact ht1
            rw [ht, padicVal_mul_m62 hp _ _ hVM_pos ht_pos]
            omega
          have h_eq1 : padicVal p (prodProperHomPhi a b d) ≤
              padicVal p (homPhi a b M) + padicVal p (prodProperHomPhi a b M) := hfilt
          omega
        · rw [padicVal_eq_zero_of_not_dvd hp.1 hpU]
          exact Nat.zero_le _
      have hprod_eq : prodProperHomPhi a b d * homPhi a b d = a ^ d - b ^ d := by
        have hd0 : d ≠ 0 := by omega
        have hd1' : d ≠ 1 := by omega
        have hdef : homPhi a b d = (a ^ d - b ^ d) / prodProperHomPhi a b d := by
          conv => lhs; unfold homPhi
          simp [hd0, hd1', prodProperHomPhi]
        rw [hdef]
        exact Nat.mul_div_cancel' hU_dvd_V
      have hphi_pos : 1 ≤ homPhi a b d := by
        rcases Nat.eq_zero_or_pos (homPhi a b d) with h0 | hpos
        · rw [h0, Nat.mul_zero] at hprod_eq; omega
        · exact hpos
      exact ⟨hphi_pos, hprod_eq, hU_pos⟩

private def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)

private theorem mul_chooseNat_succ (n k : Nat) :
    (k + 1) * chooseNat (n + 1) (k + 1) = (n + 1) * chooseNat n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ k => simp [chooseNat]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [chooseNat, Nat.zero_add, Nat.one_mul, Nat.mul_one]
      have h := ih 0
      simp only [Nat.zero_add, Nat.one_mul, chooseNat, Nat.mul_one] at h
      omega
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      change (k + 2) * (chooseNat (n + 1) (k + 1) + chooseNat (n + 1) (k + 2)) =
        (n + 2) * (chooseNat n k + chooseNat n (k + 1))
      rw [Nat.mul_add, Nat.mul_add]
      have ha : (k + 2) * chooseNat (n + 1) (k + 1) =
          (k + 1) * chooseNat (n + 1) (k + 1) + chooseNat (n + 1) (k + 1) := by
        rw [show k + 2 = (k + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
      rw [ha, h1, h2]
      have hrec : chooseNat (n + 1) (k + 1) = chooseNat n k + chooseNat n (k + 1) := rfl
      rw [hrec]
      have hd1 : (n + 2) * (chooseNat n k + chooseNat n (k + 1)) =
          (n + 1) * chooseNat n k + chooseNat n k + ((n + 1) * chooseNat n (k + 1) + chooseNat n (k + 1)) := by
        rw [show n + 2 = (n + 1) + 1 by omega]
        simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]
      rw [← Nat.mul_add (n + 2), hd1]
      omega

private theorem prime_dvd_chooseNat {p : Nat} (hp : IsPrimeNat p) :
    ∀ k : Nat, 1 ≤ k → k < p → p ∣ chooseNat p k := by
  intro k hk1 hkp
  have hp_pos : 1 ≤ p := by have := hp.1; omega
  have h1 : p = (p - 1) + 1 := by omega
  have h2 : k = (k - 1) + 1 := by omega
  have hmul := mul_chooseNat_succ (p - 1) (k - 1)
  rw [← h1, ← h2] at hmul
  have hp_dvd : p ∣ k * chooseNat p k := ⟨chooseNat (p - 1) (k - 1), hmul⟩
  have hcop : ∀ d, d ∣ p → d ∣ k → d = 1 := by
    intro d hdp hdk
    rcases hp.2 d hdp with h1d | rfl
    · exact h1d
    · have := Nat.le_of_dvd (by omega) hdk; omega
  exact euclid_coprime_dvd hcop hp_dvd

private def sumUpToNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumUpToNat f n + f n

private theorem dvd_sumUpToNat {p : Nat} (f : Nat → Nat) :
    ∀ N : Nat, (∀ i : Nat, i < N → p ∣ f i) → p ∣ sumUpToNat f N := by
  intro N
  induction N with
  | zero => intro _; exact Nat.dvd_zero p
  | succ N ih =>
    intro hf
    simp only [sumUpToNat]
    exact Nat.dvd_add (ih (fun i hi => hf i (by omega))) (hf N (by omega))

private theorem sumUpToNat_congr (f g : Nat → Nat) (N : Nat)
    (hfg : ∀ i : Nat, i < N → f i = g i) : sumUpToNat f N = sumUpToNat g N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [sumUpToNat]
    rw [ih (fun i hi => hfg i (by omega)), hfg N (by omega)]

private theorem mul_sumUpToNat (c : Nat) (f : Nat → Nat) (N : Nat) :
    c * sumUpToNat f N = sumUpToNat (fun i => c * f i) N := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [sumUpToNat, Nat.mul_add, ih]

private theorem add_sumUpToNat (f g : Nat → Nat) (N : Nat) :
    sumUpToNat f N + sumUpToNat g N = sumUpToNat (fun i => f i + g i) N := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [sumUpToNat]; omega

private theorem chooseNat_eq_zero_of_lt : ∀ a b : Nat, a < b → chooseNat a b = 0 := by
  intro a
  induction a with
  | zero => intro b hb; cases b with | zero => omega | succ _ => rfl
  | succ a iha =>
    intro b hb
    cases b with
    | zero => omega
    | succ b =>
      simp only [chooseNat]
      rw [iha b (by omega), iha (b + 1) (by omega)]

private theorem binomial_nat (x y : Nat) :
    ∀ n : Nat, (x + y) ^ n = sumUpToNat (fun k => chooseNat n k * x ^ k * y ^ (n - k)) (n + 1) := by
  intro n
  induction n with
  | zero => simp [sumUpToNat, chooseNat]
  | succ n ih =>
    rw [Nat.pow_succ, ih, Nat.mul_add, Nat.mul_comm _ x, Nat.mul_comm _ y]
    rw [mul_sumUpToNat, mul_sumUpToNat]
    have hsplit1 : sumUpToNat (fun i => x * (chooseNat n i * x ^ i * y ^ (n - i))) (n + 1) =
        sumUpToNat (fun k => chooseNat n k * x ^ (k + 1) * y ^ (n - k)) (n + 1) := by
      apply sumUpToNat_congr
      intro i _
      rw [Nat.pow_succ]; ac_rfl
    have hsplit2 : sumUpToNat (fun i => y * (chooseNat n i * x ^ i * y ^ (n - i))) (n + 1) =
        sumUpToNat (fun k => chooseNat n k * x ^ k * y ^ (n + 1 - k)) (n + 1) := by
      apply sumUpToNat_congr
      intro i hi
      have hsub : n + 1 - i = (n - i) + 1 := by omega
      rw [hsub, Nat.pow_succ]; ac_rfl
    rw [hsplit1, hsplit2]
    have hsh1 : sumUpToNat (fun k => chooseNat n k * x ^ (k + 1) * y ^ (n - k)) (n + 1) =
        sumUpToNat (fun k => if k = 0 then 0 else chooseNat n (k - 1) * x ^ k * y ^ (n + 1 - k)) (n + 2) := by
      have haux : ∀ m : Nat, sumUpToNat (fun k => chooseNat n k * x ^ (k + 1) * y ^ (n - k)) m =
          sumUpToNat (fun k => if k = 0 then 0 else chooseNat n (k - 1) * x ^ k * y ^ (n + 1 - k)) (m + 1) := by
        intro m
        induction m with
        | zero => simp [sumUpToNat]
        | succ m ihm =>
          simp only [sumUpToNat] at ihm ⊢
          rw [ihm]
          simp only [show m + 1 ≠ 0 by omega, ite_false, show m + 1 - 1 = m by omega,
                     show n + 1 - (m + 1) = n - m by omega]
      exact haux (n + 1)
    have hsh2 : sumUpToNat (fun k => chooseNat n k * x ^ k * y ^ (n + 1 - k)) (n + 1) =
        sumUpToNat (fun k => if k = n + 1 then 0 else chooseNat n k * x ^ k * y ^ (n + 1 - k)) (n + 2) := by
      have hstep : sumUpToNat (fun k => if k = n + 1 then 0 else chooseNat n k * x ^ k * y ^ (n + 1 - k)) (n + 2) =
          sumUpToNat (fun k => if k = n + 1 then 0 else chooseNat n k * x ^ k * y ^ (n + 1 - k)) (n + 1) +
            (if n + 1 = n + 1 then 0 else chooseNat n (n + 1) * x ^ (n + 1) * y ^ (n + 1 - (n + 1))) := rfl
      rw [hstep]
      simp only [ite_true, Nat.add_zero]
      apply sumUpToNat_congr
      intro i hi
      simp [show i ≠ n + 1 by omega]
    rw [hsh1, hsh2, add_sumUpToNat]
    apply sumUpToNat_congr
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0; simp [chooseNat]
    · by_cases hkn : k = n + 1
      · subst hkn
        have hch : chooseNat n (n + 1) = 0 := chooseNat_eq_zero_of_lt n (n + 1) (by omega)
        simp [chooseNat, hch]
      · have hk_eq : k = (k - 1) + 1 := by omega
        have hch_step : chooseNat (n + 1) k = chooseNat n (k - 1) + chooseNat n k := by
          rw [hk_eq]; rfl
        simp only [hk0, hkn, ite_false]
        rw [hch_step, Nat.add_mul, Nat.add_mul]

private theorem fermat_little_m62 {p : Nat} (hp : IsPrimeNat p) :
    ∀ x : Nat, p ∣ x ^ p - x := by
  have hp_pos : 1 ≤ p := by have := hp.1; omega
  have hle_xp : ∀ x : Nat, x ≤ x ^ p := by
    intro x
    cases x with
    | zero => simp
    | succ x =>
      have : (x + 1) ^ 1 ≤ (x + 1) ^ p := Nat.pow_le_pow_right (by omega) hp_pos
      simpa using this
  intro x
  induction x with
  | zero =>
    rw [Nat.zero_pow (by omega), Nat.sub_self]
    exact Nat.dvd_zero p
  | succ x ih =>
    have hbin := binomial_nat x 1 p
    have hsplit : sumUpToNat (fun k => chooseNat p k * x ^ k * 1 ^ (p - k)) (p + 1) =
        sumUpToNat (fun k => chooseNat p k * x ^ k * 1 ^ (p - k)) p + chooseNat p p * x ^ p * 1 ^ (p - p) := rfl
    rw [hsplit] at hbin
    have hch_pp : chooseNat p p = 1 := by
      have hself : ∀ m : Nat, chooseNat m m = 1 := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm =>
          rw [chooseNat, ihm, chooseNat_eq_zero_of_lt m (m + 1) (by omega)]
      exact hself p
    rw [hch_pp, Nat.sub_self, Nat.pow_zero, Nat.one_mul, Nat.mul_one] at hbin
    have hfirst : sumUpToNat (fun k => chooseNat p k * x ^ k * 1 ^ (p - k)) p =
        1 + sumUpToNat (fun k => if k = 0 then 0 else chooseNat p k * x ^ k) p := by
      have haux : ∀ m : Nat, 1 ≤ m →
          sumUpToNat (fun k => chooseNat p k * x ^ k * 1 ^ (p - k)) m =
          1 + sumUpToNat (fun k => if k = 0 then 0 else chooseNat p k * x ^ k) m := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ihm =>
          cases m with
          | zero => simp [sumUpToNat, chooseNat]
          | succ m' =>
            have hrec1 : sumUpToNat (fun k => chooseNat p k * x ^ k * 1 ^ (p - k)) (m' + 1 + 1) =
                sumUpToNat (fun k => chooseNat p k * x ^ k * 1 ^ (p - k)) (m' + 1) +
                  chooseNat p (m' + 1) * x ^ (m' + 1) * 1 ^ (p - (m' + 1)) := rfl
            have hrec2 : sumUpToNat (fun k => if k = 0 then 0 else chooseNat p k * x ^ k) (m' + 1 + 1) =
                sumUpToNat (fun k => if k = 0 then 0 else chooseNat p k * x ^ k) (m' + 1) +
                  if m' + 1 = 0 then 0 else chooseNat p (m' + 1) * x ^ (m' + 1) := rfl
            rw [hrec1, hrec2, ihm (by omega), Nat.one_pow, Nat.mul_one]
            simp [show m' + 1 ≠ 0 by omega]
            omega
      exact haux p hp_pos
    rw [hfirst] at hbin
    have hdvd_mid : p ∣ sumUpToNat (fun k => if k = 0 then 0 else chooseNat p k * x ^ k) p := by
      apply dvd_sumUpToNat
      intro k hk
      by_cases hk0 : k = 0
      · simp [hk0]; exact Nat.dvd_zero p
      · simp only [hk0, ite_false]
        exact Nat.dvd_trans (prime_dvd_chooseNat hp k (by omega) hk) (Nat.dvd_mul_right _ _)
    have hdiff : (x + 1) ^ p - (x + 1) =
        (x ^ p - x) + sumUpToNat (fun k => if k = 0 then 0 else chooseNat p k * x ^ k) p := by
      have hx_le := hle_xp x
      omega
    rw [hdiff]
    exact Nat.dvd_add ih hdvd_mid

private theorem homPhi_prime_eq_geomSum {a b d : Nat} (hb : 1 ≤ b) (hba : b < a)
    (hcop : ∀ t : Nat, t ∣ a → t ∣ b → t = 1) (hd : IsPrimeNat d) :
    homPhi a b d = geomSum a b d := by
  have hU_eq : prodProperHomPhi a b d = a - b := by
    change prodDivisorsLt d (fun m _ => homPhi a b m) d = a - b
    have hd2 : 2 ≤ d := hd.1
    have hsub : ∀ k : Nat, 1 ≤ k → k ≤ d →
        prodDivisorsLt d (fun m _ => homPhi a b m) k = a - b := by
      intro k hk1 hkd
      induction k with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero =>
          simp [prodDivisorsLt, show 1 < d by omega, Nat.mod_one, homPhi]
        | succ k' =>
          have hih := ih (by omega) (by omega)
          simp only [prodDivisorsLt]
          by_cases hlt : k' + 2 < d
          · have hnd : d % (k' + 2) ≠ 0 := by
              intro hm
              rcases hd.2 (k' + 2) (Nat.dvd_of_mod_eq_zero hm) with h1 | hdeq
              · omega
              · omega
            simp only [hlt, hnd, dite_true, ite_false]
            exact hih
          · simp only [hlt, dite_false]
            exact hih
    exact hsub d (by omega) (Nat.le_refl d)
  have hphi := (homPhi_dvd_sub_coprime hb hba hcop d (by have := hd.1; omega)).2.1
  have hgm := geomSum_mul_sub a b (Nat.le_of_lt hba) d
  rw [hU_eq] at hphi
  have hab_pos : 0 < a - b := by omega
  exact Nat.eq_of_mul_eq_mul_left hab_pos (by rw [hphi, hgm])

private theorem coprime_pow2_pow3_m62 (k S : Nat) :
    ∀ t : Nat, t ∣ 2 ^ k → t ∣ 3 ^ S → t = 1 := by
  intro t ht2 ht3
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · rcases ht2 with ⟨q, hq⟩
    simp only [Nat.zero_mul] at hq
    exact absurd hq (Nat.ne_of_gt (Nat.pow_pos (by decide)))
  · rcases Nat.eq_or_lt_of_le ht_pos with rfl | ht2_ge
    · rfl
    · exfalso
      obtain ⟨p, hp, hpt⟩ := least_prime_dvd_m62 t ht2_ge
      have hp2 : p ∣ 2 ^ k := Nat.dvd_trans hpt ht2
      have hp3 : p ∣ 3 ^ S := Nat.dvd_trans hpt ht3
      have hdiv2 : p ∣ 2 := by
        clear ht2 ht3 hpt hp3
        induction k with
        | zero =>
          rw [Nat.pow_zero] at hp2
          have := Nat.le_of_dvd (by decide) hp2
          have := hp.1
          omega
        | succ k ih =>
          rw [Nat.pow_succ] at hp2
          rcases prime_dvd_mul_m62 hp hp2 with h1 | h2
          · exact ih h1
          · exact h2
      have hdiv3 : p ∣ 3 := by
        clear ht2 ht3 hpt hp2 hdiv2
        induction S with
        | zero =>
          rw [Nat.pow_zero] at hp3
          have := Nat.le_of_dvd (by decide) hp3
          have := hp.1
          omega
        | succ S ih =>
          rw [Nat.pow_succ] at hp3
          rcases prime_dvd_mul_m62 hp hp3 with h1 | h2
          · exact ih h1
          · exact h2
      have hle2 := Nat.le_of_dvd (by decide) hdiv2
      have hle3 := Nat.le_of_dvd (by decide) hdiv3
      have := hp.1
      have h1 : p = 2 := by omega
      subst h1
      omega

/-- **`S3-B1b.2`**: Exact leak-free cyclotomic `p`-adic valuation along any Collatz cycle
    (fixing `[FALSIFIED-20261202-04]` for `p ∣ (g / d)` and handling `p ∣ d` via `d₀`). -/
theorem cycle_exact_cyclotomic_padic_val {k n d p : Nat}
    (hn : 1 ≤ n) (hcyc : iterT k n = n) (hS : 1 ≤ oddCount k n)
    (hd_pos : 1 ≤ d) (hd_dvd : d ∣ Nat.gcd k (oddCount k n))
    (hp : IsPrimeNat p) (hp_odd : p % 2 = 1) :
    let S := oddCount k n
    let g := Nat.gcd k S
    let k₀ := k / g
    let S₀ := S / g
    let a := 2 ^ k₀
    let b := 3 ^ S₀
    let D := 2 ^ k - 3 ^ S
    let W := correctionTerm k n
    (p ∣ (a ^ d - b ^ d) →
      padicVal p D = padicVal p (a ^ d - b ^ d) + padicVal p (g / d) ∧
      (¬ (p ∣ n) → padicVal p W = padicVal p (a ^ d - b ^ d) + padicVal p (g / d))) ∧
    (p ∣ homPhi a b d → ¬ (p ∣ d) →
      padicVal p D = padicVal p (homPhi a b d) + padicVal p (g / d) ∧
      (¬ (p ∣ n) →
        padicVal p W = padicVal p (homPhi a b d) + padicVal p (g / d) ∧
        (padicVal p W = padicVal p (homPhi a b d) ↔ ¬ (p ∣ (g / d))))) ∧
    (IsPrimeNat d → p ∣ geomSum a b d → p ≠ d →
      padicVal p D = padicVal p (geomSum a b d) + padicVal p (g / d) ∧
      (¬ (p ∣ n) →
        padicVal p W = padicVal p (geomSum a b d) + padicVal p (g / d) ∧
        (padicVal p W = padicVal p (geomSum a b d) ↔ ¬ (p ∣ (g / d))))) ∧
    (p ∣ homPhi a b d → p ∣ d →
      ∃ d₀ : Nat, 1 ≤ d₀ ∧ d₀ ∣ d ∧ d₀ < d ∧ ¬ (p ∣ d₀) ∧
        p ∣ homPhi a b d₀ ∧
        padicVal p D = padicVal p (homPhi a b d₀) + padicVal p (g / d₀) ∧
        (¬ (p ∣ n) → padicVal p W = padicVal p (homPhi a b d₀) + padicVal p (g / d₀))) := by
  intro S g k₀ S₀ a b D W
  have hglobal := cycle_sharp_global_upper_bound hcyc hS
  have h3lt2 : 3 ^ S < 2 ^ k := hglobal.1
  have hS_le_k : S ≤ k := by
    rcases Nat.lt_or_ge k S with hlt | hle
    · exfalso
      have h2_le_3 : 2 ^ S ≤ 3 ^ S := Nat.pow_le_pow_left (by decide : 2 ≤ 3) S
      have h2k_lt : 2 ^ k < 2 ^ S := pow_lt_pow_right_m62 (by decide : 1 < 2) hlt
      omega
    · exact hle
  have hk_pos : 1 ≤ k := by omega
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left S hk_pos
  have hk_eq : k = g * k₀ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left k S)).symm
  have hS_eq : S = g * S₀ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right k S)).symm
  have hk₀_pos : 1 ≤ k₀ := by
    rcases Nat.eq_zero_or_pos k₀ with h0 | hp0
    · rw [h0, Nat.mul_zero] at hk_eq; omega
    · exact hp0
  have hS₀_pos : 1 ≤ S₀ := by
    rcases Nat.eq_zero_or_pos S₀ with h0 | hp0
    · rw [h0, Nat.mul_zero] at hS_eq; omega
    · exact hp0
  have hb_pos : 1 ≤ b := Nat.pow_pos (by decide)
  have hba : b < a := by
    rcases Nat.lt_or_ge b a with hok | hbad
    · exact hok
    · exfalso
      have hp_le := Nat.pow_le_pow_left hbad g
      dsimp only [a, b] at hp_le
      rw [← Nat.pow_mul 3 S₀ g, ← Nat.pow_mul 2 k₀ g, Nat.mul_comm S₀ g, Nat.mul_comm k₀ g,
          ← hS_eq, ← hk_eq] at hp_le
      omega
  have hcop_ab : ∀ t : Nat, t ∣ a → t ∣ b → t = 1 := coprime_pow2_pow3_m62 k₀ S₀
  have hD_pos : 1 ≤ D := by dsimp only [D, S] at h3lt2 ⊢; omega
  have hW_eq : W = D * n := by
    have htr := trajectory_identity k n
    rw [hcyc] at htr
    dsimp only [W, D, S] at h3lt2 ⊢
    rw [Nat.mul_sub_right_distrib]
    have hle : 3 ^ oddCount k n * n ≤ 2 ^ k * n := Nat.mul_le_mul_right n (Nat.le_of_lt h3lt2)
    omega
  have hnb_of_dvd : ∀ m : Nat, 1 ≤ m → p ∣ a ^ m - b ^ m → ¬ (p ∣ b) := by
    intro m hm1 hpm hpb
    have hpb_m : p ∣ b ^ m := by
      have : m = (m - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; exact Nat.dvd_trans hpb (Nat.dvd_mul_left _ _)
    have hpa_m : p ∣ a ^ m := by
      have hle : b ^ m ≤ a ^ m := Nat.pow_le_pow_left (Nat.le_of_lt hba) m
      rcases hpm with ⟨x, hx⟩
      rcases hpb_m with ⟨y, hy⟩
      exact ⟨x + y, by rw [Nat.mul_add, ← hx, ← hy]; omega⟩
    have hpa : p ∣ a := by
      clear hpm hpb_m hglobal h3lt2 hS_le_k hk_pos hg_pos hk_eq hS_eq hk₀_pos hS₀_pos hb_pos hba hW_eq
      induction m with
      | zero => omega
      | succ m ihm =>
        rw [Nat.pow_succ] at hpa_m
        rcases prime_dvd_mul_m62 hp hpa_m with h1 | h2
        · by_cases hm0 : m = 0
          · subst hm0
            rw [Nat.pow_zero] at h1
            have := Nat.le_of_dvd (by decide) h1
            have := hp.1
            omega
          · exact ihm (by omega) h1
        · exact h2
    have hp1 := hcop_ab p hpa hpb
    have := hp.1; omega
  have hpart1 : ∀ d' : Nat, 1 ≤ d' → d' ∣ g → p ∣ (a ^ d' - b ^ d') →
      padicVal p D = padicVal p (a ^ d' - b ^ d') + padicVal p (g / d') ∧
      (¬ (p ∣ n) → padicVal p W = padicVal p (a ^ d' - b ^ d') + padicVal p (g / d')) := by
    intro d' hd'_pos hd'_dvd hpd'
    have hnb := hnb_of_dvd d' hd'_pos hpd'
    have hnb_d' : ¬ (p ∣ b ^ d') := not_dvd_pow_m62 hp hnb d'
    have hbd'_pos : 1 ≤ b ^ d' := Nat.pow_pos hb_pos
    have hbd'_lt : b ^ d' < a ^ d' := pow_lt_pow_left_m62 hba d' hd'_pos
    have hgd'_pos : 1 ≤ g / d' := div_pos_of_dvd_m62 hg_pos hd'_pos hd'_dvd
    have hD_eq : D = (a ^ d') ^ (g / d') - (b ^ d') ^ (g / d') := by
      have hg_split : d' * (g / d') = g := Nat.mul_div_cancel' hd'_dvd
      have hk_split : k = (d' * k₀) * (g / d') := by
        calc k = g * k₀ := hk_eq
          _ = (d' * (g / d')) * k₀ := by rw [hg_split]
          _ = (d' * k₀) * (g / d') := by ac_rfl
      have hS_split : S = (d' * S₀) * (g / d') := by
        calc S = g * S₀ := hS_eq
          _ = (d' * (g / d')) * S₀ := by rw [hg_split]
          _ = (d' * S₀) * (g / d') := by ac_rfl
      dsimp only [D, a, b]
      rw [← Nat.pow_mul 2 k₀ d', ← Nat.pow_mul 2 (k₀ * d') (g / d'),
          ← Nat.pow_mul 3 S₀ d', ← Nat.pow_mul 3 (S₀ * d') (g / d')]
      rw [Nat.mul_comm k₀ d', Nat.mul_comm S₀ d', ← hk_split, ← hS_split]
    have hvalD : padicVal p D = padicVal p (a ^ d' - b ^ d') + padicVal p (g / d') := by
      rw [hD_eq]
      exact odd_prime_lte_exact hp hp_odd hbd'_pos hbd'_lt hpd' hnb_d' hgd'_pos
    refine ⟨hvalD, fun hnpn => ?_⟩
    rw [hW_eq, padicVal_mul_m62 hp D n hD_pos hn, padicVal_eq_zero_of_not_dvd hp.1 hnpn, Nat.add_zero, hvalD]
  have hpart2 : ∀ d' : Nat, 1 ≤ d' → d' ∣ g → p ∣ homPhi a b d' → ¬ (p ∣ d') →
      padicVal p D = padicVal p (homPhi a b d') + padicVal p (g / d') ∧
      (¬ (p ∣ n) →
        padicVal p W = padicVal p (homPhi a b d') + padicVal p (g / d') ∧
        (padicVal p W = padicVal p (homPhi a b d') ↔ ¬ (p ∣ (g / d')))) := by
    intro d' hd'_pos hd'_dvd hp_phi hnpd'
    have hphi_struct := homPhi_dvd_sub_coprime hb_pos hba hcop_ab d' hd'_pos
    have hp_sub : p ∣ a ^ d' - b ^ d' := by
      rw [← hphi_struct.2.1]; exact Nat.dvd_trans hp_phi (Nat.dvd_mul_left _ _)
    have hnb := hnb_of_dvd d' hd'_pos hp_sub
    have hnot_dvd_U : ¬ (p ∣ prodProperHomPhi a b d') := by
      intro hpU
      have hex_m := (prodDivisorsLt_prime_dvd_iff d' (fun m _ => homPhi a b m) hp d').mp hpU
      rcases hex_m with ⟨m, hm_lt, hm_pos, _, hm_dvd, hp_phi_m⟩
      have hm_struct := homPhi_dvd_sub_coprime hb_pos hba hcop_ab m hm_pos
      have hpm : p ∣ a ^ m - b ^ m := by
        rw [← hm_struct.2.1]; exact Nat.dvd_trans hp_phi_m (Nat.dvd_mul_left _ _)
      have hmd' : (a ^ m - b ^ m) ∣ prodProperHomPhi a b d' := by
        rw [← hm_struct.2.1]
        exact prodDivisorsLt_mono_dvd_full m d' hm_pos
          (fun x _ => homPhi a b x) (fun x _ => homPhi a b x)
          (fun _ _ _ => rfl) hm_dvd hm_lt
      have hr_pos : 1 ≤ d' / m := div_pos_of_dvd_m62 hd'_pos hm_pos hm_dvd
      have hnr : ¬ (p ∣ d' / m) := by
        intro hpr
        exact hnpd' (Nat.dvd_trans hpr ⟨m, by rw [Nat.mul_comm, Nat.mul_div_cancel' hm_dvd]⟩)
      have hm_eq_sub : d' = m * (d' / m) := (Nat.mul_div_cancel' hm_dvd).symm
      have hbm_pos : 1 ≤ b ^ m := Nat.pow_pos hb_pos
      have hbm_lt : b ^ m < a ^ m := pow_lt_pow_left_m62 hba m hm_pos
      have hnb_m : ¬ (p ∣ b ^ m) := not_dvd_pow_m62 hp hnb m
      have hlte_m : padicVal p (a ^ d' - b ^ d') = padicVal p (a ^ m - b ^ m) := by
        conv => lhs; rw [hm_eq_sub, Nat.pow_mul a m (d' / m), Nat.pow_mul b m (d' / m)]
        rw [odd_prime_lte_exact hp hp_odd hbm_pos hbm_lt hpm hnb_m hr_pos,
            padicVal_eq_zero_of_not_dvd hp.1 hnr, Nat.add_zero]
      have hvm_pos : 1 ≤ a ^ m - b ^ m := by omega
      have hle_U : padicVal p (a ^ m - b ^ m) ≤ padicVal p (prodProperHomPhi a b d') := by
        rcases hmd' with ⟨t, ht⟩
        have ht_pos : 1 ≤ t := by
          rcases Nat.eq_zero_or_pos t with h0 | htp
          · rw [h0, Nat.mul_zero] at ht; omega
          · exact htp
        rw [ht, padicVal_mul_m62 hp _ _ hvm_pos ht_pos]
        omega
      have hval_split := padicVal_mul_m62 hp (prodProperHomPhi a b d') (homPhi a b d')
        hphi_struct.2.2 hphi_struct.1
      rw [hphi_struct.2.1] at hval_split
      have hvp_phi : 1 ≤ padicVal p (homPhi a b d') :=
        (padicVal_pos_iff hp.1 hphi_struct.1).mpr hp_phi
      omega
    have hval_phi_eq : padicVal p (a ^ d' - b ^ d') = padicVal p (homPhi a b d') := by
      have hval_split := padicVal_mul_m62 hp (prodProperHomPhi a b d') (homPhi a b d')
        hphi_struct.2.2 hphi_struct.1
      rw [hphi_struct.2.1, padicVal_eq_zero_of_not_dvd hp.1 hnot_dvd_U, Nat.zero_add] at hval_split
      exact hval_split
    obtain ⟨hD, hW⟩ := hpart1 d' hd'_pos hd'_dvd hp_sub
    rw [hval_phi_eq] at hD hW
    refine ⟨hD, fun hnpn => ?_⟩
    have hW' := hW hnpn
    refine ⟨hW', ?_⟩
    have hgd'_pos : 1 ≤ g / d' := div_pos_of_dvd_m62 hg_pos hd'_pos hd'_dvd
    rw [hW']
    constructor
    · intro heq
      have h0 : padicVal p (g / d') = 0 := by omega
      exact (padicVal_eq_zero_iff hp.1 hgd'_pos).mp h0
    · intro hnd
      rw [padicVal_eq_zero_of_not_dvd hp.1 hnd, Nat.add_zero]
  refine ⟨hpart1 d hd_pos hd_dvd, hpart2 d hd_pos hd_dvd, ?_, ?_⟩
  · intro hd_prime hpgs hne
    have hU_eq : homPhi a b d = geomSum a b d :=
      homPhi_prime_eq_geomSum hb_pos hba hcop_ab hd_prime
    have hnpd : ¬ (p ∣ d) := by
      intro hpd
      rcases hd_prime.2 p hpd with h1 | rfl
      · have := hp.1; omega
      · exact hne rfl
    rw [← hU_eq]
    exact hpart2 d hd_pos hd_dvd (by rw [hU_eq]; exact hpgs) hnpd
  · intro hp_phi hpd
    have hphi_struct := homPhi_dvd_sub_coprime hb_pos hba hcop_ab d hd_pos
    have hp_sub : p ∣ a ^ d - b ^ d := by
      rw [← hphi_struct.2.1]; exact Nat.dvd_trans hp_phi (Nat.dvd_mul_left _ _)
    have hnb := hnb_of_dvd d hd_pos hp_sub
    obtain ⟨d₀, hd₀_pos, hd₀_dvd_sub, hd₀_iff⟩ :=
      least_ord_pow_sub_iff hp hb_pos hba hnb ⟨d, hd_pos, hp_sub⟩
    have hd₀_dvd_d : d₀ ∣ d := (hd₀_iff d hd_pos).mp hp_sub
    have hnpd₀ : ¬ (p ∣ d₀) := by
      intro hpd₀
      let m := d₀ / p
      have hm_pos : 1 ≤ m := div_pos_of_dvd_m62 hd₀_pos (by have := hp.1; omega) hpd₀
      have hm_lt : m < d₀ := Nat.div_lt_self hd₀_pos hp.1
      have hd₀_eq : d₀ = m * p := by
        have := Nat.mul_div_cancel' hpd₀
        rw [Nat.mul_comm] at this; exact this.symm
      have hfa := fermat_little_m62 hp (a ^ m)
      have hfb := fermat_little_m62 hp (b ^ m)
      rw [← Nat.pow_mul a m p, ← hd₀_eq] at hfa
      rw [← Nat.pow_mul b m p, ← hd₀_eq] at hfb
      have hbm_lt : b ^ m ≤ a ^ m := Nat.pow_le_pow_left (Nat.le_of_lt hba) m
      have hbd₀_lt : b ^ d₀ ≤ a ^ d₀ := Nat.pow_le_pow_left (Nat.le_of_lt hba) d₀
      have hma_le : a ^ m ≤ a ^ d₀ := by
        have : m ≤ d₀ := by omega
        exact Nat.pow_le_pow_right (by omega : 0 < a) this
      have hmb_le : b ^ m ≤ b ^ d₀ := by
        have : m ≤ d₀ := by omega
        exact Nat.pow_le_pow_right (by omega : 0 < b) this
      have hsum_dvd : p ∣ (a ^ m - b ^ m) + (a ^ d₀ - a ^ m) := by
        have heq : (a ^ m - b ^ m) + (a ^ d₀ - a ^ m) = (a ^ d₀ - b ^ d₀) + (b ^ d₀ - b ^ m) := by
          omega
        rw [heq]
        exact Nat.dvd_add hd₀_dvd_sub hfb
      have hpm : p ∣ a ^ m - b ^ m := by
        rcases hsum_dvd with ⟨x, hx⟩
        rcases hfa with ⟨y, hy⟩
        exact ⟨x - y, by rw [Nat.mul_sub_left_distrib]; omega⟩
      have hd₀_dvd_m : d₀ ∣ m := (hd₀_iff m hm_pos).mp hpm
      have := Nat.le_of_dvd hm_pos hd₀_dvd_m
      omega
    have hd₀_lt_d : d₀ < d := by
      have hle := Nat.le_of_dvd hd_pos hd₀_dvd_d
      rcases Nat.lt_or_eq_of_le hle with hlt | rfl
      · exact hlt
      · exact absurd hpd hnpd₀
    have hp_phi₀ : p ∣ homPhi a b d₀ := by
      have hphi₀ := homPhi_dvd_sub_coprime hb_pos hba hcop_ab d₀ hd₀_pos
      have hnot_U₀ : ¬ (p ∣ prodProperHomPhi a b d₀) := by
        intro hpU
        have hex_m := (prodDivisorsLt_prime_dvd_iff d₀ (fun m _ => homPhi a b m) hp d₀).mp hpU
        rcases hex_m with ⟨m, hm_lt, hm_pos, _, hm_dvd, hp_phi_m⟩
        have hm_struct := homPhi_dvd_sub_coprime hb_pos hba hcop_ab m hm_pos
        have hpm : p ∣ a ^ m - b ^ m := by
          rw [← hm_struct.2.1]; exact Nat.dvd_trans hp_phi_m (Nat.dvd_mul_left _ _)
        have hd₀_dvd_m := (hd₀_iff m hm_pos).mp hpm
        have := Nat.le_of_dvd hm_pos hd₀_dvd_m
        omega
      have hmul_p : p ∣ prodProperHomPhi a b d₀ * homPhi a b d₀ := by
        rw [hphi₀.2.1]; exact hd₀_dvd_sub
      rcases prime_dvd_mul_m62 hp hmul_p with hU | hP
      · exact absurd hU hnot_U₀
      · exact hP
    have h2 := hpart2 d₀ hd₀_pos (Nat.dvd_trans hd₀_dvd_d hd_dvd) hp_phi₀ hnpd₀
    exact ⟨d₀, hd₀_pos, hd₀_dvd_d, hd₀_lt_d, hnpd₀, hp_phi₀, h2.1, fun hnpn => (h2.2 hnpn).1⟩

/-- **`S3-B1b.3`**: Under B1a (`556,000,000 ≤ n`), any odd prime `p ∣ homPhi a b d` (`¬ (p ∣ d)`)
    with `D ≤ p ^ 2 ∨ ∀ t, iterT t n < p` automatically satisfies `¬ (p ∣ iterT t n)` for all `t`
    and locks `padicVal p W = padicVal p (homPhi a b d) + padicVal p (g / d)`. -/
theorem cycle_large_prime_B1a_auto_valuation
    (hlog : Log23IrrationalityMeasure 14 458)
    {k n d p : Nat} (hn : 556000000 ≤ n) (hk : 1 ≤ k) (hcyc : iterT k n = n)
    (hsim : ∀ i j, i < j → j < k → iterT i n ≠ iterT j n)
    (hmin : ∀ j : Nat, j < k → n ≤ iterT j n)
    (hd_pos : 1 ≤ d) (hd_dvd : d ∣ Nat.gcd k (oddCount k n))
    (hp : IsPrimeNat p) (hp_odd : p % 2 = 1)
    (hp_phi : p ∣ homPhi (2 ^ (k / Nat.gcd k (oddCount k n))) (3 ^ (oddCount k n / Nat.gcd k (oddCount k n))) d)
    (hnpd : ¬ (p ∣ d))
    (hbig : 2 ^ k - 3 ^ (oddCount k n) ≤ p ^ 2 ∨ ∀ t : Nat, iterT t n < p) :
    let S := oddCount k n
    let g := Nat.gcd k S
    let a := 2 ^ (k / g)
    let b := 3 ^ (S / g)
    let D := 2 ^ k - 3 ^ S
    let W := correctionTerm k n
    (∀ t : Nat, ¬ (p ∣ iterT t n)) ∧
    padicVal p D = padicVal p (homPhi a b d) + padicVal p (g / d) ∧
    padicVal p W = padicVal p (homPhi a b d) + padicVal p (g / d) ∧
    (padicVal p W = padicVal p (homPhi a b d) ↔ ¬ (p ∣ (g / d))) := by
  intro S g a b D W
  have hn1 : 1 ≤ n := by omega
  have hS : 1 ≤ S := oddCount_pos_of_cycle_m62 (by omega) hk hcyc
  have hb1a := (cycle_full_orbit_peak_supercompression_rhin14 hlog hk hcyc hsim hmin).1 hn
  have hlt_all : ∀ t : Nat, iterT t n < p := by
    rcases hbig with hD_le | hlt
    · intro t
      have hsq := (hb1a.1 t).1
      have hlt_sq : (iterT t n) ^ 2 < p ^ 2 := Nat.lt_of_lt_of_le hsq hD_le
      rcases Nat.lt_or_ge (iterT t n) p with hok | hbad
      · exact hok
      · exfalso
        have hp_le := Nat.pow_le_pow_left hbad 2
        omega
    · exact hlt
  have hnot_dvd_orb : ∀ t : Nat, ¬ (p ∣ iterT t n) := by
    intro t hd
    have ht_pos : 1 ≤ iterT t n := iterT_pos t hn1
    have hle := Nat.le_of_dvd ht_pos hd
    have hlt := hlt_all t
    omega
  have hnpn : ¬ (p ∣ n) := by
    have h0 := hnot_dvd_orb 0
    simpa [iterT] using h0
  have hval := (cycle_exact_cyclotomic_padic_val hn1 hcyc hS hd_pos hd_dvd hp hp_odd).2.1 hp_phi hnpd
  exact ⟨hnot_dvd_orb, hval.1, hval.2 hnpn⟩

end CollatzResearch



