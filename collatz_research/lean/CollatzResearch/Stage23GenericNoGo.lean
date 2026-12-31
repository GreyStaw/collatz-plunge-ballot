import CollatzResearch.Stage19ChristoffelExtremal
import CollatzResearch.Stage19Half2Results
import CollatzResearch.Stage20KnightReversal
import CollatzResearch.Stage20Half2Results
import CollatzResearch.Stage21ComplexityDeficit
import CollatzResearch.Stage21HighEntropyFamilies

/-!
# Stage 23 Generic Obstructions: `No-Go #34` & `No-Go #36` (`Stage23GenericNoGo.lean`, Module #111)

Pure-`Init` Lean `v4.14.0` formalization (zero Mathlib, zero `sorry`, zero `admit`, zero `axiom`,
zero `native_decide`, zero `ofReduceBool`, `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`).

**Epistemic Lock**:
- The Collatz conjecture and Half II (No Nontrivial Positive-Integer Cycles) remain unproven.
- `No-Go #34` (`nogo34_multirot_nonlinear_and_cyclotomic_obstruction`) and `No-Go #36`
  (`nogo36_low_valley_closure_of_nogo32`) are negative obstruction meta-theorems; they do NOT
  shrink `R` (`GenericPool` remains unexcluded as a pointwise mechanism).
- Archive-only `No-Go #33 / #35 / #37` are deliberately excluded from Lean.
- **`E-G2-1`**: Both-directions counterexamples at `(6, 3)` (`dStar 6 3`, `deficitMinus = 1`,
  `Res_r = 2^12 * 3^3 = 110592 ≠ 2^k`) and `(8, 4)` (`[1,1,1,0,1,0,0,0]`, `deficitMinus = 2`,
  `|Res_r| = 2^28`) refute `|Res_r| = 2^k ↔ deficitMinus = 1`.
- **`G3-N1` Scope Notice**: Tier-5 (`D ≥ 2^N / N`) `0/9` low-valley collision hits holds strictly
  for `N ≥ 200` (`generic_43_27_s1` hits at `M = 16`).
-/

namespace CollatzResearch

/-! ## Section 0: Pure-`Init` Arithmetic, Bézout, Fast Modular Helpers & Orbit Evaluators (`(d)`) -/

private def powModFuel (a : Nat) : Nat → Nat → Nat → Nat
  | 0, _, m => 1 % m | _, 0, m => 1 % m
  | fuel + 1, n, m =>
    let sq := (fun h => (h * h) % m) (powModFuel a fuel (n / 2) m)
    if n % 2 = 0 then sq else (a * sq) % m

private def powMod (a n m : Nat) : Nat := powModFuel a n n m

private theorem powModFuel_eq (a m : Nat) :
    ∀ (fuel n : Nat), n ≤ fuel → powModFuel a fuel n m = a ^ n % m
  | 0, n, hle => by have hn : n = 0 := (by omega); subst hn; simp [powModFuel]
  | _ + 1, 0, _ => by simp [powModFuel]
  | fuel + 1, n + 1, hle => by
    dsimp only [powModFuel]
    rw [powModFuel_eq a m fuel ((n + 1) / 2) (by omega), ← Nat.mul_mod]
    by_cases he : (n + 1) % 2 = 0
    · simp only [he, ↓reduceIte]; rw [← Nat.pow_add, show (n + 1) / 2 + (n + 1) / 2 = n + 1 by omega]
    · simp only [he, ↓reduceIte]; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have hp : a * (a ^ ((n + 1) / 2) * a ^ ((n + 1) / 2)) = a ^ ((n + 1) / 2 + (n + 1) / 2 + 1) := by
        rw [← Nat.pow_add, Nat.mul_comm, ← Nat.pow_succ]
      rw [hp, show (n + 1) / 2 + (n + 1) / 2 + 1 = n + 1 by omega]

private theorem powMod_eq (a n m : Nat) : powMod a n m = a ^ n % m :=
  powModFuel_eq a m n n (Nat.le_refl n)

private theorem not_dvd_of_mod_dvd {p D x : Nat} (hp : p ∣ D) (hx : x % p ≠ 0) : ¬ (D ∣ x) :=
  fun hd => hx (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hp hd))

private def gcdBezoutInt : Nat → Nat → Int × Int
  | 0, _ => (1, 0)
  | b + 1, a =>
    have _ : a % (b + 1) < b + 1 := Nat.mod_lt a (Nat.succ_pos b)
    let res := gcdBezoutInt (a % (b + 1)) (b + 1)
    (res.2, res.1 - ((a / (b + 1) : Nat) : Int) * res.2)
termination_by b _ => b

private theorem gcdBezoutInt_spec (b a : Nat) :
    (a : Int) * (gcdBezoutInt b a).1 + (b : Int) * (gcdBezoutInt b a).2 = (Nat.gcd a b : Int) := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    cases b with
    | zero => simp [gcdBezoutInt, Nat.gcd_zero_right]
    | succ b' =>
      have hxy := ih (a % (b' + 1)) (Nat.mod_lt a (Nat.succ_pos b')) (b' + 1)
      have hgcd : Nat.gcd a (b' + 1) = Nat.gcd (b' + 1) (a % (b' + 1)) :=
        (Nat.gcd_comm a (b' + 1)).trans ((Nat.gcd_rec (b' + 1) a).trans (Nat.gcd_comm _ _))
      unfold gcdBezoutInt; dsimp only; rw [hgcd, ← hxy]
      have hdiv := Nat.div_add_mod a (b' + 1)
      have h1 : (a : Int) * (gcdBezoutInt (a % (b' + 1)) (b' + 1)).2 +
          ((b' + 1 : Nat) : Int) * ((gcdBezoutInt (a % (b' + 1)) (b' + 1)).1 -
            ((a / (b' + 1) : Nat) : Int) * (gcdBezoutInt (a % (b' + 1)) (b' + 1)).2) =
          ((b' + 1 : Nat) : Int) * (gcdBezoutInt (a % (b' + 1)) (b' + 1)).1 +
            ((a : Int) - ((b' + 1 : Nat) : Int) * ((a / (b' + 1) : Nat) : Int)) *
              (gcdBezoutInt (a % (b' + 1)) (b' + 1)).2 := by
        rw [Int.mul_sub, Int.sub_mul, Int.mul_comm (a : Int),
          Int.mul_comm ((b' + 1 : Nat) : Int), Int.mul_assoc]; omega
      rw [h1, show (a : Int) - ((b' + 1 : Nat) : Int) * ((a / (b' + 1) : Nat) : Int) = ((a % (b' + 1) : Nat) : Int) by omega]

private def bezoutInv2 (D : Nat) : Int := (gcdBezoutInt D 2).1

private theorem bezoutInv2_spec {D : Nat} (hcop : Nat.gcd 2 D = 1) : (D : Int) ∣ (2 : Int) * bezoutInv2 D - 1 := by
  have h := gcdBezoutInt_spec D 2; rw [hcop] at h
  refine ⟨-(gcdBezoutInt D 2).2, ?_⟩
  dsimp [bezoutInv2]; have h2 : (2 : Int) * (gcdBezoutInt D 2).1 + (D : Int) * (gcdBezoutInt D 2).2 = 1 := by simpa using h
  rw [Int.mul_neg]; omega

private theorem bezoutInv2_pow_spec {D : Nat} (hcop : Nat.gcd 2 D = 1) (s : Nat) :
    (D : Int) ∣ ((2 ^ s : Nat) : Int) * (bezoutInv2 D) ^ s - 1 := by
  have hinv := bezoutInv2_spec hcop
  induction s with
  | zero => simp; exact Int.dvd_zero _
  | succ s ih =>
    rcases ih with ⟨k1, hk1⟩; rcases hinv with ⟨k2, hk2⟩
    refine ⟨2 * bezoutInv2 D * k1 + k2, ?_⟩
    have h1 : ((2 ^ (s + 1) : Nat) : Int) * (bezoutInv2 D) ^ (s + 1) =
        ((2 : Int) * bezoutInv2 D) * (((2 ^ s : Nat) : Int) * (bezoutInv2 D) ^ s) := by
      rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul]
      change (((2 ^ s : Nat) : Int) * 2) * (bezoutInv2 D ^ s * bezoutInv2 D) = _; ac_rfl
    have hc : (2 * bezoutInv2 D) * (((2 ^ s : Nat) : Int) * bezoutInv2 D ^ s) - 1 =
        (2 * bezoutInv2 D) * (((2 ^ s : Nat) : Int) * bezoutInv2 D ^ s - 1) + (2 * bezoutInv2 D - 1) := by
      rw [Int.mul_sub, Int.mul_one]; omega
    rw [h1, hc, hk1, hk2, Int.mul_left_comm (2 * bezoutInv2 D) (D : Int) k1, Int.mul_add]

private theorem nat_dvd_of_int_dvd_s23 {a c : Nat} (h : (a : Int) ∣ (c : Int)) : a ∣ c := by
  rcases h with ⟨k, hk⟩
  by_cases ha : a = 0
  · subst ha; simp only [Int.natCast_zero, Int.zero_mul] at hk; rw [show c = 0 by omega]; exact ⟨0, rfl⟩
  · have hk0 : 0 ≤ k := by
      by_cases h0 : 0 ≤ k
      · exact h0
      · have hneg : (a : Int) * k < 0 := Int.mul_neg_of_pos_of_neg (by omega) (by omega); omega
    refine ⟨k.natAbs, ?_⟩
    have : ((a * k.natAbs : Nat) : Int) = (c : Int) := by rw [Int.natCast_mul, Int.natAbs_of_nonneg hk0, ← hk]
    omega

private theorem dvd_cancel_two_pow_int {D : Nat} (hcop : Nat.gcd 2 D = 1)
    (s : Nat) (x : Int) (hx : (D : Int) ∣ ((2 ^ s : Nat) : Int) * x) : (D : Int) ∣ x := by
  obtain ⟨q1, hq1⟩ := bezoutInv2_pow_spec hcop s; obtain ⟨q2, hq2⟩ := hx
  refine ⟨(bezoutInv2 D) ^ s * q2 - q1 * x, ?_⟩
  have hmul : (((2 ^ s : Nat) : Int) * (bezoutInv2 D) ^ s - 1) * x =
      (bezoutInv2 D) ^ s * (((2 ^ s : Nat) : Int) * x) - x := by rw [Int.sub_mul, Int.one_mul]; ac_rfl
  rw [hq1, hq2] at hmul
  rw [Int.mul_sub, ← Int.mul_assoc (D : Int) ((bezoutInv2 D) ^ s) q2, Int.mul_comm (D : Int) ((bezoutInv2 D) ^ s),
    Int.mul_assoc ((bezoutInv2 D) ^ s) (D : Int) q2, ← Int.mul_assoc (D : Int) q1 x]
  omega

/-! ## Section 1: Parametric Rank-1 Congruence & `k`-Homogeneous Functional Collapse (`No-Go #34` Part (i)) -/

/-- **Parametric Rank-1 All-Rotation Congruence (`wordC_rotL_rank1_congruence`, Tier 1, `(d)`)**:
    For ANY binary word `W : List Bool` of length `N ≥ 2` and weight `r = ones W ≥ 1` with
    `3^r < 2^N`, and ANY rotation index `s : Nat`:
    `2^(s % N) * wordC (rotL s W) ≡ 3^(ones (W.take (s % N))) * wordC W (mod 2^N - 3^r)`. -/
theorem wordC_rotL_rank1_congruence (W : List Bool) (N r : Nat)
    (hW : W.length = N) (hr : ones W = r)
    (hN : 2 ≤ N) (hhr : 1 ≤ r) (h3lt2 : 3 ^ r < 2 ^ N) (s : Nat) :
    (2 ^ (s % N) * wordC (rotL s W)) % (2 ^ N - 3 ^ r) =
      (3 ^ ones (W.take (s % N)) * wordC W) % (2 ^ N - 3 ^ r) := by
  have _ := hhr; have hNpos : 0 < N := by omega
  let m := s % N; have hm_lt : m < N := Nat.mod_lt s hNpos
  let u := W.take m; let v := W.drop m
  have hu_len : u.length = m := by dsimp [u]; rw [List.length_take, hW]; exact Nat.min_eq_left (by omega)
  have hv_len : v.length = N - m := by dsimp [v]; rw [List.length_drop, hW]
  have hW_eq : u ++ v = W := List.take_append_drop m W
  have hrot_eq : rotL s W = v ++ u := by unfold rotL; rw [if_neg (by rw [hW]; omega)]; simp only [hW]
  have hones_uv : ones u + ones v = r := by rw [← ones_append, hW_eq, hr]
  have hcW : wordC W = 3 ^ ones v * wordC u + 2 ^ m * wordC v := by rw [← hW_eq, wordC_append, hu_len]
  have hcR : wordC (rotL s W) = 3 ^ ones u * wordC v + 2 ^ (N - m) * wordC u := by rw [hrot_eq, wordC_append, hv_len]
  have hpow2 : 2 ^ m * 2 ^ (N - m) = 2 ^ N := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  have hpow3 : 3 ^ ones u * 3 ^ ones v = 3 ^ r := by rw [← Nat.pow_add, hones_uv]
  have hid : 2 ^ m * wordC (rotL s W) = 3 ^ ones u * wordC W + (2 ^ N - 3 ^ r) * wordC u := by
    rw [hcR, hcW, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc (2 ^ m) (2 ^ (N - m)), hpow2,
      ← Nat.mul_assoc (3 ^ ones u) (3 ^ ones v), hpow3, Nat.mul_left_comm (3 ^ ones u) (2 ^ m) (wordC v),
      Nat.mul_sub_right_distrib]
    have hle : 3 ^ r * wordC u ≤ 2 ^ N * wordC u := Nat.mul_le_mul_right (wordC u) (Nat.le_of_lt h3lt2)
    omega
  rw [hid, Nat.mul_comm (2 ^ N - 3 ^ r) (wordC u), Nat.add_mul_mod_self_right]

/-- Specialization of `wordC_rotL_rank1_congruence` to `s < N`. -/
theorem wordC_rotL_rank1_congruence_lt (W : List Bool) (N r : Nat)
    (hW : W.length = N) (hr : ones W = r) (hN : 2 ≤ N) (hhr : 1 ≤ r) (h3lt2 : 3 ^ r < 2 ^ N)
    {s : Nat} (hs : s < N) :
    (2 ^ s * wordC (rotL s W)) % (2 ^ N - 3 ^ r) = (3 ^ ones (W.take s) * wordC W) % (2 ^ N - 3 ^ r) := by
  have h := wordC_rotL_rank1_congruence W N r hW hr hN hhr h3lt2 s; rwa [Nat.mod_eq_of_lt hs] at h

/-- Explicit modular rank-1 scaling vector `v : Fin N → Int` built via Bézout's inverse of `2 mod D`. -/
def rank1ScaleVec (W : List Bool) (N r : Nat) : Fin N → Int :=
  let D : Nat := 2 ^ N - 3 ^ r
  fun s => (bezoutInv2 D) ^ s.val * ((3 ^ ones (W.take s.val) : Nat) : Int)

/-- Specification of `rank1ScaleVec`:
    (1) `(2^s * v_s) % D = 3^(ones (W.take s)) % D`, and (2) `D ∣ C_s - C_0 * v_s` in `Int`. -/
theorem rank1ScaleVec_spec (W : List Bool) (N r : Nat)
    (hW : W.length = N) (hr : ones W = r) (hN : 2 ≤ N) (hhr : 1 ≤ r) (h3lt2 : 3 ^ r < 2 ^ N) :
    let D : Nat := 2 ^ N - 3 ^ r; let v := rank1ScaleVec W N r
    (∀ s : Fin N, (((2 ^ s.val : Nat) : Int) * v s) % (D : Int) = ((3 ^ ones (W.take s.val) : Nat) : Int) % (D : Int)) ∧
    (∀ s : Fin N, (D : Int) ∣ (wordC (rotL s.val W) : Int) - (wordC W : Int) * v s) := by
  intro D v
  have hcop : Nat.gcd 2 D = 1 := by rw [Nat.gcd_comm]; exact (coprime_pow2_sub_pow3_six N r hhr hN h3lt2).1
  have hdv : ∀ s : Fin N, (D : Int) ∣ ((2 ^ s.val : Nat) : Int) * v s - ((3 ^ ones (W.take s.val) : Nat) : Int) := fun s => by
    obtain ⟨q, hq⟩ := bezoutInv2_pow_spec hcop s.val
    refine ⟨q * ((3 ^ ones (W.take s.val) : Nat) : Int), ?_⟩
    dsimp [v, rank1ScaleVec]
    have hl : ((2 ^ s.val : Nat) : Int) * ((bezoutInv2 D) ^ s.val * ((3 ^ ones (W.take s.val) : Nat) : Int)) -
        ((3 ^ ones (W.take s.val) : Nat) : Int) =
        (((2 ^ s.val : Nat) : Int) * (bezoutInv2 D) ^ s.val - 1) * ((3 ^ ones (W.take s.val) : Nat) : Int) := by
      rw [Int.sub_mul, Int.one_mul, Int.mul_assoc]
    rw [hl, hq, Int.mul_assoc]
  refine ⟨fun s => ?_, fun s => ?_⟩
  · obtain ⟨q, hq⟩ := hdv s
    rw [show ((2 ^ s.val : Nat) : Int) * v s = ((3 ^ ones (W.take s.val) : Nat) : Int) + (D : Int) * q by omega,
      Int.add_mul_emod_self_left]
  · have hcongZ : (((2 ^ s.val * wordC (rotL s.val W) : Nat) : Int)) % (D : Int) =
        (((3 ^ ones (W.take s.val) * wordC W : Nat) : Int)) % (D : Int) := by
      simpa only [Int.ofNat_emod] using congrArg (fun n : Nat => (n : Int))
        (wordC_rotL_rank1_congruence_lt W N r hW hr hN hhr h3lt2 s.isLt)
    have hd_main : (D : Int) ∣ ((2 ^ s.val : Nat) : Int) * (wordC (rotL s.val W) : Int) -
        ((3 ^ ones (W.take s.val) : Nat) : Int) * (wordC W : Int) := by
      have hm : (((2 ^ s.val * wordC (rotL s.val W) : Nat) : Int) -
          ((3 ^ ones (W.take s.val) * wordC W : Nat) : Int)) % (D : Int) = 0 := by
        rw [Int.sub_emod, hcongZ, Int.sub_self, Int.zero_emod]
      rw [Int.natCast_mul, Int.natCast_mul] at hm; exact Int.dvd_of_emod_eq_zero hm
    have heq : ((2 ^ s.val : Nat) : Int) * ((wordC (rotL s.val W) : Int) - (wordC W : Int) * v s) =
        (((2 ^ s.val : Nat) : Int) * (wordC (rotL s.val W) : Int) - ((3 ^ ones (W.take s.val) : Nat) : Int) * (wordC W : Int)) -
        (wordC W : Int) * (((2 ^ s.val : Nat) : Int) * v s - ((3 ^ ones (W.take s.val) : Nat) : Int)) := by
      rw [Int.mul_sub, Int.mul_sub]
      have ha : ((2 ^ s.val : Nat) : Int) * ((wordC W : Int) * v s) = (wordC W : Int) * (((2 ^ s.val : Nat) : Int) * v s) := by ac_rfl
      have hb : ((3 ^ ones (W.take s.val) : Nat) : Int) * (wordC W : Int) = (wordC W : Int) * ((3 ^ ones (W.take s.val) : Nat) : Int) := by ac_rfl
      omega
    exact dvd_cancel_two_pow_int hcop s.val _ (heq ▸ Int.dvd_sub hd_main (Int.dvd_trans (hdv s) (Int.dvd_mul_left _ _)))

/-- Any divisor `q ∣ D` (`Nat.gcd q 6 = 1` automatically) dividing `wordC W` divides `wordC (rotL s W)`
    for ALL rotations `s : Nat`. -/
theorem dvd_rotL_of_dvd_D_and_wordC (W : List Bool) (N r q : Nat)
    (hW : W.length = N) (hr : ones W = r)
    (hN : 2 ≤ N) (hhr : 1 ≤ r) (h3lt2 : 3 ^ r < 2 ^ N)
    (hqD : q ∣ 2 ^ N - 3 ^ r) (hqW : q ∣ wordC W) :
    ∀ s : Nat, q ∣ wordC (rotL s W) := by
  intro s
  have hspec := (rank1ScaleVec_spec W N r hW hr hN hhr h3lt2).2
  let m : Fin N := ⟨s % N, Nat.mod_lt s (by omega)⟩
  have hqm : (q : Int) ∣ (wordC (rotL m.val W) : Int) - (wordC W : Int) * rank1ScaleVec W N r m :=
    Int.dvd_trans (Int.ofNat_dvd.mpr hqD) (hspec m)
  have hq0 : (q : Int) ∣ (wordC W : Int) * rank1ScaleVec W N r m :=
    Int.dvd_trans (Int.ofNat_dvd.mpr hqW) (Int.dvd_mul_right _ _)
  have hnat : q ∣ wordC (rotL (s % N) W) := nat_dvd_of_int_dvd_s23 (by simpa using Int.dvd_add hqm hq0)
  rwa [← hW, rotL_mod] at hnat

/-- **General `k`-Homogeneous Functional Collapse (`homogeneous_functional_rank1_collapse`, Tier 1)**:
    For ANY `k`-homogeneous, congruence-preserving integer functional `F : (Fin N → Int) → Int`
    and orbit vector `C s = (wordC (rotL s.val W) : Int)`:
    1. `D ∣ F C - (wordC W : Int) ^ k * F v`, and
    2. For ANY `q ∣ D` with `q ∣ wordC W`, `(q : Int) ^ k ∣ F C` (and `Nat.gcd q 6 = 1`). -/
theorem homogeneous_functional_rank1_collapse (W : List Bool) (N r k : Nat)
    (hW : W.length = N) (hr : ones W = r)
    (hN : 2 ≤ N) (hhr : 1 ≤ r) (h3lt2 : 3 ^ r < 2 ^ N)
    (F : (Fin N → Int) → Int)
    (hHom : ∀ (c : Int) (u : Fin N → Int), F (fun i => c * u i) = c ^ k * F u)
    (hCong : ∀ (m : Int) (u w : Fin N → Int), (∀ i, m ∣ u i - w i) → m ∣ F u - F w) :
    let D : Nat := 2 ^ N - 3 ^ r
    let C : Fin N → Int := fun s => (wordC (rotL s.val W) : Int)
    let v := rank1ScaleVec W N r
    (D : Int) ∣ F C - (wordC W : Int) ^ k * F v ∧
    (∀ q : Nat, q ∣ D → q ∣ wordC W →
      Nat.gcd q 6 = 1 ∧ (∀ s : Nat, q ∣ wordC (rotL s W)) ∧ (q : Int) ^ k ∣ F C) := by
  intro D C v
  have hspec := rank1ScaleVec_spec W N r hW hr hN hhr h3lt2
  have hD_div : (D : Int) ∣ F C - (wordC W : Int) ^ k * F v := by
    have hdiff := hCong (D : Int) C (fun i => (wordC W : Int) * v i) hspec.2
    rwa [hHom (wordC W : Int) v] at hdiff
  refine ⟨hD_div, fun q hqD hqW => ?_⟩
  have hcop6 := coprime_pow2_sub_pow3_six N r hhr hN h3lt2
  have hq2 : Nat.gcd q 2 = 1 := Nat.dvd_one.mp (hcop6.1 ▸ Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left q 2) hqD) (Nat.gcd_dvd_right q 2))
  have hq3 : Nat.gcd q 3 = 1 := Nat.dvd_one.mp (hcop6.2 ▸ Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left q 3) hqD) (Nat.gcd_dvd_right q 3))
  have hq6 : Nat.gcd q 6 = 1 := by
    have hd1 : Nat.gcd q 6 ∣ 6 := Nat.gcd_dvd_right q 6
    have hdq : Nat.gcd q 6 ∣ q := Nat.gcd_dvd_left q 6
    have hne2 : ¬ 2 ∣ Nat.gcd q 6 := fun h => by
      have : 2 ∣ Nat.gcd q 2 := Nat.dvd_gcd (Nat.dvd_trans h hdq) (Nat.dvd_refl 2)
      rw [hq2] at this; exact absurd (Nat.dvd_one.mp this) (by decide)
    have hne3 : ¬ 3 ∣ Nat.gcd q 6 := fun h => by
      have : 3 ∣ Nat.gcd q 3 := Nat.dvd_gcd (Nat.dvd_trans h hdq) (Nat.dvd_refl 3)
      rw [hq3] at this; exact absurd (Nat.dvd_one.mp this) (by decide)
    have hle : Nat.gcd q 6 ≤ 6 := Nat.le_of_dvd (by decide) hd1
    have hpos : 0 < Nat.gcd q 6 := Nat.gcd_pos_of_pos_right q (by decide)
    rcases hd1 with ⟨k0, hk0⟩
    rcases (by omega : Nat.gcd q 6 = 1 ∨ Nat.gcd q 6 = 2 ∨ Nat.gcd q 6 = 3 ∨
        Nat.gcd q 6 = 4 ∨ Nat.gcd q 6 = 5 ∨ Nat.gcd q 6 = 6) with h1 | h2 | h3 | h4 | h5 | h6
    · exact h1
    · exact absurd (h2 ▸ Nat.dvd_refl 2) hne2
    · exact absurd (h3 ▸ Nat.dvd_refl 3) hne3
    · exact absurd (by rw [h4]; decide) hne2
    · rw [h5] at hk0; omega
    · exact absurd (by rw [h6]; decide) hne2
  have hrot := dvd_rotL_of_dvd_D_and_wordC W N r q hW hr hN hhr h3lt2 hqD hqW
  have hFC : (q : Int) ^ k ∣ F C := by
    let C' : Fin N → Int := fun s => C s / (q : Int)
    have hC_eq : C = (fun s => (q : Int) * C' s) := by
      funext s; dsimp [C']; exact (Int.mul_ediv_cancel' (Int.ofNat_dvd.mpr (hrot s.val))).symm
    conv => rhs; rw [hC_eq, hHom (q : Int) C']
    exact Int.dvd_mul_right _ _
  exact ⟨hq6, hrot, hFC⟩

/-! ## Section 2: Pure-`Init` Determinant (`detMatInt`), Circulant Collapse & `O(n^3)` `detMatBezout` -/

private def signInt (k : Nat) : Int :=
  if k % 2 = 0 then 1 else -1

private def finRangeAux : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => (finRangeAux n).map Fin.castSucc ++ [⟨n, Nat.lt_succ_self n⟩]

private theorem mem_finRangeAux : ∀ (n : Nat) (x : Fin n), x ∈ finRangeAux n
  | 0, x => Fin.elim0 x
  | n + 1, x => by
    simp only [finRangeAux, List.mem_append, List.mem_map, List.mem_singleton]
    by_cases hx : x.val < n
    · left
      refine ⟨⟨x.val, hx⟩, mem_finRangeAux n ⟨x.val, hx⟩, Fin.ext rfl⟩
    · right
      apply Fin.ext; dsimp; omega

private theorem nodup_finRangeAux : ∀ (n : Nat), (finRangeAux n).Nodup
  | 0 => by simp [finRangeAux]
  | n + 1 => by
    simp only [finRangeAux]
    have hnd : ((finRangeAux n).map Fin.castSucc).Nodup := by
      have aux_map : ∀ (l : List (Fin n)), l.Nodup → (l.map Fin.castSucc).Nodup := by
        intro l hl
        induction l with
        | nil => simp
        | cons a rest ihr =>
          rw [List.nodup_cons] at hl
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ihr hl.2⟩
          rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
          have : a = b := Fin.ext (congrArg Fin.val hba).symm
          exact hl.1 (this ▸ hb)
      exact aux_map (finRangeAux n) (nodup_finRangeAux n)
    have hnot : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ∉ (finRangeAux n).map Fin.castSucc := by
      intro hm
      rcases List.mem_map.mp hm with ⟨b, _, hb⟩
      have := congrArg Fin.val hb
      dsimp at this
      omega
    have aux_app : ∀ (l : List (Fin (n + 1))) (z : Fin (n + 1)),
        l.Nodup → z ∉ l → (l ++ [z]).Nodup := by
      intro l z hl hz
      induction l with
      | nil => simp [List.Nodup]
      | cons a rest ihl =>
        rw [List.nodup_cons] at hl
        simp only [List.cons_append, List.nodup_cons]
        refine ⟨fun hm => ?_, ihl hl.2 (fun h => hz (List.mem_cons_of_mem _ h))⟩
        rcases List.mem_append.mp hm with h1 | h2
        · exact hl.1 h1
        · simp at h2; exact hz (h2 ▸ List.mem_cons_self _ _)
    exact aux_app _ _ hnd hnot

/-- Submatrix deleting row `r` and column `0`. -/
def minorCol0 {n : Nat} (A : Fin (n + 1) → Fin (n + 1) → Int) (r : Fin (n + 1)) :
    Fin n → Fin n → Int :=
  fun i j => A (if i.val < r.val then i.castSucc else i.succ) j.succ

/-- Genuine pure-`Init` exact determinant over `Fin n → Fin n → Int` (cofactor expansion along column 0). -/
def detMatInt : (n : Nat) → (Fin n → Fin n → Int) → Int
  | 0, _ => 1
  | n + 1, A =>
    ((finRangeAux (n + 1)).map fun r =>
      signInt r.val * A r 0 * detMatInt n (minorCol0 A r)).sum

private theorem detMatInt_zero (A : Fin 0 → Fin 0 → Int) : detMatInt 0 A = 1 := rfl

private theorem detMatInt_succ {n : Nat} (A : Fin (n + 1) → Fin (n + 1) → Int) :
    detMatInt (n + 1) A =
      ((finRangeAux (n + 1)).map fun r =>
        signInt r.val * A r 0 * detMatInt n (minorCol0 A r)).sum := rfl

/-- Circulant matrix `Circ(c)` with `(Circ(c))_{i,j} = c((j - i) mod n)`. -/
def circMatInt (n : Nat) (c : Fin n → Int) : Fin n → Fin n → Int :=
  match n with
  | 0 => fun i => Fin.elim0 i
  | m + 1 => fun i j => c ⟨(j.val + (m + 1) - i.val) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩

/-- Circulant determinant `det(Circ(c))`. -/
def circDetInt (n : Nat) (c : Fin n → Int) : Int :=
  detMatInt n (circMatInt n c)

private theorem list_sum_map_mul_left {α : Type _} (c : Int) (l : List α) (f : α → Int) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [List.map_cons, List.sum_cons, ih, Int.mul_add]

private theorem list_sum_map_add {α : Type _} (l : List α) (f g : α → Int) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [List.map_cons, List.sum_cons, ih]; omega

private theorem list_sum_map_sub {α : Type _} (l : List α) (f g : α → Int) :
    (l.map fun x => f x - g x).sum = (l.map f).sum - (l.map g).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [List.map_cons, List.sum_cons, ih]; omega

private theorem list_sum_map_neg {α : Type _} (l : List α) (f : α → Int) :
    (l.map fun x => -(f x)).sum = -(l.map f).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [List.map_cons, List.sum_cons, ih]; omega

private theorem list_dvd_sum_of_all {α : Type _} (m : Int) (l : List α) (f : α → Int)
    (hf : ∀ x ∈ l, m ∣ f x) : m ∣ (l.map f).sum := by
  induction l with
  | nil => exact Int.dvd_zero m
  | cons a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Int.dvd_add (hf a (List.mem_cons_self _ _)) (ih fun x hx => hf x (List.mem_cons_of_mem _ hx))

private theorem int_dvd_mul_left_s23 {a b : Int} (c : Int) (h : a ∣ b) : a ∣ c * b := by
  rcases h with ⟨k, rfl⟩; exact ⟨c * k, by ac_rfl⟩

private theorem int_dvd_mul_right_s23 {a b : Int} (c : Int) (h : a ∣ b) : a ∣ b * c := by
  rcases h with ⟨k, rfl⟩; exact ⟨k * c, by ac_rfl⟩

theorem detMatInt_homog : ∀ (n : Nat) (c : Int) (A : Fin n → Fin n → Int),
    detMatInt n (fun i j => c * A i j) = c ^ n * detMatInt n A
  | 0, _, _ => by simp [detMatInt_zero, Int.pow_zero]
  | n + 1, c, A => by
    rw [detMatInt_succ, detMatInt_succ]
    have hterm : (fun r : Fin (n + 1) => signInt r.val * (c * A r 0) * detMatInt n (minorCol0 (fun i j => c * A i j) r)) =
        (fun r : Fin (n + 1) => c ^ (n + 1) * (signInt r.val * A r 0 * detMatInt n (minorCol0 A r))) := by
      funext r
      have hm : minorCol0 (fun i j => c * A i j) r = fun i j => c * minorCol0 A r i j := rfl
      rw [hm, detMatInt_homog n c (minorCol0 A r), Int.pow_succ]; ac_rfl
    rw [hterm, list_sum_map_mul_left]

theorem detMatInt_cong : ∀ (n : Nat) (m : Int) (A B : Fin n → Fin n → Int),
    (∀ i j, m ∣ A i j - B i j) → m ∣ detMatInt n A - detMatInt n B
  | 0, _, _, _, _ => by simp [detMatInt_zero, Int.dvd_zero]
  | n + 1, m, A, B, hAB => by
    rw [detMatInt_succ, detMatInt_succ, ← list_sum_map_sub]
    apply list_dvd_sum_of_all; intro r _
    have hmin : m ∣ detMatInt n (minorCol0 A r) - detMatInt n (minorCol0 B r) :=
      detMatInt_cong n m _ _ (fun _ _ => hAB _ _)
    have hid : signInt r.val * A r 0 * detMatInt n (minorCol0 A r) -
        signInt r.val * B r 0 * detMatInt n (minorCol0 B r) =
        signInt r.val * ((A r 0 - B r 0) * detMatInt n (minorCol0 A r) +
          B r 0 * (detMatInt n (minorCol0 A r) - detMatInt n (minorCol0 B r))) := by
      have h1 : A r 0 * detMatInt n (minorCol0 A r) - B r 0 * detMatInt n (minorCol0 B r) =
          (A r 0 - B r 0) * detMatInt n (minorCol0 A r) + B r 0 * (detMatInt n (minorCol0 A r) - detMatInt n (minorCol0 B r)) := by
        rw [Int.sub_mul, Int.mul_sub]; omega
      rw [Int.mul_assoc (signInt r.val), Int.mul_assoc (signInt r.val), ← Int.mul_sub, h1]
    rw [hid]
    exact int_dvd_mul_left_s23 _ (Int.dvd_add (int_dvd_mul_right_s23 _ (hAB r 0)) (int_dvd_mul_left_s23 _ hmin))

/-- `circDetInt` satisfies `N`-homogeneity and congruence preservation, so `homogeneous_functional_rank1_collapse`
    yields `D ∣ det(Circ(C)) - C_0^N * det(Circ(v))` and `q^N ∣ det(Circ(C))`. -/
theorem circDetInt_rank1_collapse (W : List Bool) (N r : Nat)
    (hW : W.length = N) (hr : ones W = r)
    (hN : 2 ≤ N) (hhr : 1 ≤ r) (h3lt2 : 3 ^ r < 2 ^ N) :
    let D : Nat := 2 ^ N - 3 ^ r
    let C : Fin N → Int := fun s => (wordC (rotL s.val W) : Int)
    let v := rank1ScaleVec W N r
    (D : Int) ∣ circDetInt N C - (wordC W : Int) ^ N * circDetInt N v ∧
    (∀ q : Nat, q ∣ D → q ∣ wordC W → (q : Int) ^ N ∣ circDetInt N C) := by
  intro D C v
  have hHom : ∀ (c : Int) (u : Fin N → Int), circDetInt N (fun i => c * u i) = c ^ N * circDetInt N u := by
    intro c u
    unfold circDetInt
    have hmat : circMatInt N (fun i => c * u i) = fun i j => c * circMatInt N u i j := by
      cases N with
      | zero => omega
      | succ m => rfl
    rw [hmat, detMatInt_homog]
  have hCong : ∀ (m : Int) (u w : Fin N → Int), (∀ i, m ∣ u i - w i) → m ∣ circDetInt N u - circDetInt N w := by
    intro m u w huw
    unfold circDetInt
    apply detMatInt_cong
    intro i j
    cases N with
    | zero => omega
    | succ k => exact huw _
  have hcol := homogeneous_functional_rank1_collapse W N r N hW hr hN hhr h3lt2
    (circDetInt N) hHom hCong
  refine ⟨hcol.1, fun q hqD hqW => (hcol.2 q hqD hqW).2.2⟩

/-! ### Row-Operation Invariance & Fast `O(n^3)` `detMatBezout` Soundness -/

private def setRow {n : Nat} (A : Fin n → Fin n → Int) (p : Fin n) (row : Fin n → Int) :
    Fin n → Fin n → Int :=
  fun i => if i = p then row else A i

private def swapRowFn {n : Nat} (p q i : Fin n) : Fin n :=
  if i = p then q else if i = q then p else i

private theorem swapRowFn_self {n : Nat} (p q : Fin n) :
    swapRowFn p q p = q ∧ swapRowFn p q q = p := by
  unfold swapRowFn
  by_cases hpq : p = q
  · subst hpq; simp
  · simp [hpq, Ne.symm hpq]

private theorem swapRowFn_ne {n : Nat} {p q i : Fin n} (hp : i ≠ p) (hq : i ≠ q) :
    swapRowFn p q i = i := by
  unfold swapRowFn; simp [hp, hq]

private theorem minorCol0_setRow_eq {n : Nat} (A : Fin (n + 1) → Fin (n + 1) → Int)
    (r : Fin (n + 1)) (row : Fin (n + 1) → Int) :
    minorCol0 (setRow A r row) r = minorCol0 A r := by
  funext i j
  dsimp [minorCol0, setRow]
  by_cases hir : i.val < r.val
  · have hne : i.castSucc ≠ r := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    simp [hir, hne]
  · have hne : i.succ ≠ r := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    simp [hir, hne]

private theorem minorCol0_setRow_ne {n : Nat} (A : Fin (n + 1) → Fin (n + 1) → Int)
    (p r : Fin (n + 1)) (hpr : p ≠ r) (row : Fin (n + 1) → Int) :
    ∃ p' : Fin n, (if p'.val < r.val then p'.castSucc else p'.succ) = p ∧
      minorCol0 (setRow A p row) r = setRow (minorCol0 A r) p' (fun j => row j.succ) := by
  by_cases hlt : p.val < r.val
  · refine ⟨⟨p.val, by omega⟩, by simp [hlt], ?_⟩
    funext i j; dsimp [minorCol0, setRow]
    by_cases hip : i = ⟨p.val, by omega⟩
    · subst hip; simp [hlt]
    · have hne : (if i.val < r.val then i.castSucc else i.succ) ≠ p := fun heq => by
        have hv := congrArg Fin.val heq
        by_cases hir : i.val < r.val <;> simp [hir] at hv
        · exact hip (Fin.ext hv)
        · omega
      rw [if_neg hip, if_neg hne]; rfl
  · have hgt : r.val < p.val := by have : p.val ≠ r.val := fun h => hpr (Fin.ext h); omega
    let p' : Fin n := ⟨p.val - 1, by omega⟩
    have hnot : ¬ p'.val < r.val := by dsimp [p']; omega
    refine ⟨p', by simp [p', hnot]; apply Fin.ext; dsimp; omega, ?_⟩
    funext i j; dsimp [minorCol0, setRow]
    by_cases hip : i = p'
    · subst hip; have heq : p'.succ = p := Fin.ext (by dsimp [p']; omega); simp [hnot, heq]
    · have hne : (if i.val < r.val then i.castSucc else i.succ) ≠ p := fun heq => by
        have hv := congrArg Fin.val heq
        by_cases hir : i.val < r.val <;> simp [hir] at hv
        · omega
        · exact hip (Fin.ext (by dsimp [p']; omega))
      rw [if_neg hip, if_neg hne]; rfl

private theorem minorCol0_setRow_ne_val {n : Nat} (A : Fin (n + 1) → Fin (n + 1) → Int)
    (p r : Fin (n + 1)) (hpr : p ≠ r) (row : Fin (n + 1) → Int) :
    let p' : Fin n := if h : p.val < r.val then ⟨p.val, by omega⟩ else ⟨p.val - 1, by
      have : p.val ≠ r.val := fun h2 => hpr (Fin.ext h2); omega⟩
    minorCol0 (setRow A p row) r = setRow (minorCol0 A r) p' (fun j => row j.succ) := by
  intro p'
  obtain ⟨p1, h1a, h1b⟩ := minorCol0_setRow_ne A p r hpr row
  have hp_eq : p1 = p' := by
    apply Fin.ext; dsimp [p']
    by_cases hlt : p.val < r.val <;> by_cases h1lt : p1.val < r.val <;> simp only [hlt, h1lt, ↓reduceDIte, ↓reduceIte] at h1a ⊢ <;>
      have := congrArg Fin.val h1a <;> dsimp at this <;> omega
  rw [← hp_eq]; exact h1b

private theorem detMatInt_linear_row :
    ∀ (n : Nat) (A : Fin n → Fin n → Int) (p : Fin n) (r1 r2 : Fin n → Int) (c : Int),
      detMatInt n (setRow A p (fun j => r1 j + c * r2 j)) =
        detMatInt n (setRow A p r1) + c * detMatInt n (setRow A p r2)
  | 0, _, p, _, _, _ => Fin.elim0 p
  | n + 1, A, p, r1, r2, c => by
    rw [detMatInt_succ, detMatInt_succ, detMatInt_succ]
    have hterm : ∀ r : Fin (n + 1),
        signInt r.val * setRow A p (fun j => r1 j + c * r2 j) r 0 *
            detMatInt n (minorCol0 (setRow A p (fun j => r1 j + c * r2 j)) r) =
          signInt r.val * setRow A p r1 r 0 * detMatInt n (minorCol0 (setRow A p r1) r) +
            c * (signInt r.val * setRow A p r2 r 0 * detMatInt n (minorCol0 (setRow A p r2) r)) := by
      intro r; by_cases hpr : p = r
      · subst hpr; rw [minorCol0_setRow_eq, minorCol0_setRow_eq, minorCol0_setRow_eq]
        simp only [setRow, ↓reduceIte]; rw [Int.mul_add, Int.add_mul]; congr 1; ac_rfl
      · have hmin := minorCol0_setRow_ne_val A p r hpr (fun j => r1 j + c * r2 j)
        have hmin1 := minorCol0_setRow_ne_val A p r hpr r1; have hmin2 := minorCol0_setRow_ne_val A p r hpr r2
        dsimp only at hmin hmin1 hmin2; rw [hmin, hmin1, hmin2]
        let p' : Fin n := if h : p.val < r.val then ⟨p.val, by omega⟩ else ⟨p.val - 1, by
          have : p.val ≠ r.val := fun h2 => hpr (Fin.ext h2); omega⟩
        have ih := detMatInt_linear_row n (minorCol0 A r) p' (fun j => r1 j.succ) (fun j => r2 j.succ) c
        change detMatInt n (setRow (minorCol0 A r) p' (fun j => r1 j.succ + c * r2 j.succ)) = _ at ih
        rw [ih]; simp only [setRow, Ne.symm hpr, ↓reduceIte]; rw [Int.mul_add]; congr 1; ac_rfl
    have hmap : (finRangeAux (n + 1)).map (fun r =>
          signInt r.val * setRow A p (fun j => r1 j + c * r2 j) r 0 *
            detMatInt n (minorCol0 (setRow A p (fun j => r1 j + c * r2 j)) r)) =
        (finRangeAux (n + 1)).map (fun r =>
          signInt r.val * setRow A p r1 r 0 * detMatInt n (minorCol0 (setRow A p r1) r) +
            c * (signInt r.val * setRow A p r2 r 0 * detMatInt n (minorCol0 (setRow A p r2) r))) := by
      congr 1; funext r; exact hterm r
    rw [hmap, list_sum_map_add, list_sum_map_mul_left]

private theorem finRangeAux_sum_swap {n : Nat} (a b : Fin n) (f : Fin n → Int) :
    ((finRangeAux n).map (fun x => f (swapRowFn a b x))).sum = ((finRangeAux n).map f).sum := by
  by_cases hab : a = b
  · subst hab; have hsw : (fun x : Fin n => swapRowFn a a x) = id := by funext x; unfold swapRowFn; split <;> simp_all
    simp [hsw]
  · have hpair : ∀ x : Fin n, f (swapRowFn a b x) - f x =
        (if x = a then f b - f a else 0) + (if x = b then f a - f b else 0) := fun x => by
      by_cases hxa : x = a
      · subst hxa; simp [swapRowFn_self, hab]
      · by_cases hxb : x = b <;> simp [swapRowFn_self, swapRowFn_ne, Ne.symm hab, hxa, hxb]
    have hsum_zero : ∀ (ys : List (Fin n)) (y : Fin n) (v : Int),
        y ∉ ys → (ys.map fun u => if u = y then v else 0).sum = 0 := fun ys y v hy => by
      induction ys with | nil => simp | cons u us ihu =>
        have huy : u ≠ y := fun h => hy (h ▸ List.mem_cons_self _ _)
        simp only [List.map_cons, List.sum_cons, if_neg huy, ihu (fun h => hy (List.mem_cons_of_mem _ h))]; omega
    have hmem_one : ∀ (l : List (Fin n)) (z : Fin n) (v : Int), l.Nodup → z ∈ l →
        (l.map fun x => if x = z then v else 0).sum = v := fun l z v hnd hz => by
      induction l with | nil => simp at hz | cons y ys ihl =>
        rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hz with hzy | hmem
        · rw [hzy, if_pos rfl, hsum_zero ys y v (hzy ▸ hnd.1)]; omega
        · rw [if_neg (fun h => hnd.1 (by subst h; exact hmem)), ihl hnd.2 hmem]; omega
    have hdiff : ((finRangeAux n).map fun x => f (swapRowFn a b x)).sum - ((finRangeAux n).map f).sum = 0 := by
      rw [← list_sum_map_sub]
      have hmap : (finRangeAux n).map (fun x => f (swapRowFn a b x) - f x) =
          (finRangeAux n).map (fun x => (if x = a then f b - f a else 0) + (if x = b then f a - f b else 0)) := by
        congr 1; funext x; exact hpair x
      rw [hmap, list_sum_map_add, hmem_one _ a _ (nodup_finRangeAux n) (mem_finRangeAux n a),
        hmem_one _ b _ (nodup_finRangeAux n) (mem_finRangeAux n b)]; omega
    omega

private theorem signInt_succ (k : Nat) : signInt (k + 1) = -signInt k := by
  unfold signInt
  by_cases hk : k % 2 = 0
  · simp [hk, show (k + 1) % 2 ≠ 0 by omega]
  · simp [hk, show (k + 1) % 2 = 0 by omega]

private theorem detMatInt_swap_adj :
    ∀ (n : Nat) (A : Fin (n + 1) → Fin (n + 1) → Int) (k : Fin n),
      detMatInt (n + 1) (fun i => A (swapRowFn k.castSucc k.succ i)) = -detMatInt (n + 1) A
  | 0, _, k => Fin.elim0 k
  | n + 1, A, k => by
    let a : Fin (n + 2) := k.castSucc
    let b : Fin (n + 2) := k.succ
    have hak : a.val = k.val := rfl
    have hbk : b.val = k.val + 1 := rfl
    let A' : Fin (n + 2) → Fin (n + 2) → Int := fun i => A (swapRowFn a b i)
    have hab : a ≠ b := fun h => by have := congrArg Fin.val h; omega
    have hpt : ∀ r : Fin (n + 2),
        signInt r.val * A' r 0 * detMatInt (n + 1) (minorCol0 A' r) =
          -(signInt (swapRowFn a b r).val * A (swapRowFn a b r) 0 *
            detMatInt (n + 1) (minorCol0 A (swapRowFn a b r))) := by
      intro r
      by_cases hra : r = a
      · subst hra; rw [(swapRowFn_self a b).1]
        have hmin : minorCol0 A' a = minorCol0 A b := by
          funext i j; dsimp [minorCol0, A']
          by_cases hia : i.val < a.val
          · have hne1 : i.castSucc ≠ a := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            have hne2 : i.castSucc ≠ b := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            simp [hia, show i.val < b.val by omega, swapRowFn_ne hne1 hne2]
          · by_cases hib : i.val < b.val
            · have hsucc_b : i.succ = b := Fin.ext (by dsimp; omega)
              have hcast_a : i.castSucc = a := Fin.ext (by dsimp; omega)
              simp [hia, hib, hsucc_b, hcast_a, (swapRowFn_self a b).2]
            · have hne1 : i.succ ≠ a := fun h => by have := congrArg Fin.val h; dsimp at this; omega
              have hne2 : i.succ ≠ b := fun h => by have := congrArg Fin.val h; dsimp at this; omega
              simp [hia, hib, swapRowFn_ne hne1 hne2]
        have hsign : signInt b.val = -signInt a.val := by rw [hbk, hak]; exact signInt_succ k.val
        rw [hmin, hsign]; dsimp [A']; rw [(swapRowFn_self a b).1, Int.neg_mul, Int.neg_mul, Int.neg_neg]
      · by_cases hrb : r = b
        · subst hrb; rw [(swapRowFn_self a b).2]
          have hmin : minorCol0 A' b = minorCol0 A a := by
            funext i j; dsimp [minorCol0, A']
            by_cases hib : i.val < b.val
            · by_cases hia : i.val < a.val
              · have hne1 : i.castSucc ≠ a := fun h => by have := congrArg Fin.val h; dsimp at this; omega
                have hne2 : i.castSucc ≠ b := fun h => by have := congrArg Fin.val h; dsimp at this; omega
                simp [hia, hib, swapRowFn_ne hne1 hne2]
              · have hcast_a : i.castSucc = a := Fin.ext (by dsimp; omega)
                have hsucc_b : i.succ = b := Fin.ext (by dsimp; omega)
                simp [hia, hib, hcast_a, hsucc_b, (swapRowFn_self a b).1]
            · have hne1 : i.succ ≠ a := fun h => by have := congrArg Fin.val h; dsimp at this; omega
              have hne2 : i.succ ≠ b := fun h => by have := congrArg Fin.val h; dsimp at this; omega
              simp [show ¬ i.val < a.val by omega, hib, swapRowFn_ne hne1 hne2]
          have hsign : signInt b.val = -signInt a.val := by rw [hbk, hak]; exact signInt_succ k.val
          rw [hmin, hsign]; dsimp [A']; rw [(swapRowFn_self a b).2, Int.neg_mul, Int.neg_mul]
        · rw [swapRowFn_ne hra hrb]
          have hr_cases : r.val < k.val ∨ k.val + 1 < r.val := by
            have h1 : r.val ≠ k.val := fun h => hra (Fin.ext (by omega))
            have h2 : r.val ≠ k.val + 1 := fun h => hrb (Fin.ext (by omega)); omega
          have hdet_min : detMatInt (n + 1) (minorCol0 A' r) = -detMatInt (n + 1) (minorCol0 A r) := by
            rcases hr_cases with hrlt | hrgt
            · let k' : Fin n := ⟨k.val - 1, by omega⟩
              have hmeq : minorCol0 A' r = fun i => (minorCol0 A r) (swapRowFn k'.castSucc k'.succ i) := by
                funext i j; dsimp [minorCol0, A']
                by_cases hir : i.val < r.val
                · have hne1 : i ≠ k'.castSucc := fun h => by have := congrArg Fin.val h; dsimp [k'] at this; omega
                  have hne2 : i ≠ k'.succ := fun h => by have := congrArg Fin.val h; dsimp [k'] at this; omega
                  rw [swapRowFn_ne hne1 hne2]
                  have hia : i.castSucc ≠ a := fun h => by have := congrArg Fin.val h; dsimp at this; omega
                  have hib : i.castSucc ≠ b := fun h => by have := congrArg Fin.val h; dsimp at this; omega
                  simp [hir, swapRowFn_ne hia hib]
                · by_cases hik1 : i = k'.castSucc
                  · subst hik1
                    rw [if_neg (by dsimp [k']; omega), (swapRowFn_self k'.castSucc k'.succ).1,
                      if_neg (by dsimp [k']; omega), show k'.castSucc.succ = a from Fin.ext (by dsimp [k']; omega),
                      show k'.succ.succ = b from Fin.ext (by dsimp [k']; omega), (swapRowFn_self a b).1]
                  · by_cases hik2 : i = k'.succ
                    · subst hik2
                      rw [if_neg (by dsimp [k']; omega), (swapRowFn_self k'.castSucc k'.succ).2,
                        if_neg (by dsimp [k']; omega), show k'.castSucc.succ = a from Fin.ext (by dsimp [k']; omega),
                        show k'.succ.succ = b from Fin.ext (by dsimp [k']; omega), (swapRowFn_self a b).2]
                    · rw [swapRowFn_ne hik1 hik2]
                      have hia : i.succ ≠ a := fun h => hik1 (Fin.ext (by have := congrArg Fin.val h; dsimp [k'] at this ⊢; omega))
                      have hib : i.succ ≠ b := fun h => hik2 (Fin.ext (by have := congrArg Fin.val h; dsimp [k'] at this ⊢; omega))
                      simp [hir, swapRowFn_ne hia hib]
              rw [hmeq]; exact detMatInt_swap_adj n (minorCol0 A r) k'
            · let k' : Fin n := ⟨k.val, by omega⟩
              have hmeq : minorCol0 A' r = fun i => (minorCol0 A r) (swapRowFn k'.castSucc k'.succ i) := by
                funext i j; dsimp [minorCol0, A']
                by_cases hir : i.val < r.val
                · by_cases hik1 : i = k'.castSucc
                  · subst hik1
                    rw [if_pos (by dsimp [k']; omega), (swapRowFn_self k'.castSucc k'.succ).1,
                      if_pos (by dsimp [k']; omega), show k'.castSucc.castSucc = a from Fin.ext (by dsimp [k']; omega),
                      show k'.succ.castSucc = b from Fin.ext (by dsimp [k']; omega), (swapRowFn_self a b).1]
                  · by_cases hik2 : i = k'.succ
                    · subst hik2
                      rw [if_pos (by dsimp [k']; omega), (swapRowFn_self k'.castSucc k'.succ).2,
                        if_pos (by dsimp [k']; omega), show k'.castSucc.castSucc = a from Fin.ext (by dsimp [k']; omega),
                        show k'.succ.castSucc = b from Fin.ext (by dsimp [k']; omega), (swapRowFn_self a b).2]
                    · rw [swapRowFn_ne hik1 hik2]
                      have hia : i.castSucc ≠ a := fun h => hik1 (Fin.ext (by have := congrArg Fin.val h; dsimp [k'] at this ⊢; omega))
                      have hib : i.castSucc ≠ b := fun h => hik2 (Fin.ext (by have := congrArg Fin.val h; dsimp [k'] at this ⊢; omega))
                      simp [hir, swapRowFn_ne hia hib]
                · have hne1 : i ≠ k'.castSucc := fun h => by have := congrArg Fin.val h; dsimp [k'] at this; omega
                  have hne2 : i ≠ k'.succ := fun h => by have := congrArg Fin.val h; dsimp [k'] at this; omega
                  rw [swapRowFn_ne hne1 hne2]
                  have hia : i.succ ≠ a := fun h => by have := congrArg Fin.val h; dsimp at this; omega
                  have hib : i.succ ≠ b := fun h => by have := congrArg Fin.val h; dsimp at this; omega
                  simp [hir, swapRowFn_ne hia hib]
              rw [hmeq]; exact detMatInt_swap_adj n (minorCol0 A r) k'
          dsimp [A']
          rw [swapRowFn_ne hra hrb, hdet_min, Int.mul_neg]
    rw [detMatInt_succ, detMatInt_succ]
    change ((finRangeAux (n + 2)).map fun r =>
        signInt r.val * A' r 0 * detMatInt (n + 1) (minorCol0 A' r)).sum = _
    have hmap : ((finRangeAux (n + 2)).map fun r =>
        signInt r.val * A' r 0 * detMatInt (n + 1) (minorCol0 A' r)) =
        (finRangeAux (n + 2)).map fun r =>
          -(signInt (swapRowFn a b r).val * A (swapRowFn a b r) 0 *
            detMatInt (n + 1) (minorCol0 A (swapRowFn a b r))) := by
      congr 1; funext r; exact hpt r
    rw [hmap, list_sum_map_neg]
    congr 1
    exact finRangeAux_sum_swap a b fun x => signInt x.val * A x 0 * detMatInt (n + 1) (minorCol0 A x)

private theorem detMatInt_swap_rows_lt {n : Nat} (d : Nat) (A : Fin n → Fin n → Int)
    (p q : Fin n) (hd : q.val - p.val = d) (hpq : p.val < q.val) :
    detMatInt n (fun i => A (swapRowFn p q i)) = -detMatInt n A := by
  induction d using Nat.strongRecOn generalizing A p q with
  | ind d ih =>
    cases n with | zero => exact Fin.elim0 p | succ m =>
      by_cases hd1 : d = 1
      · let k : Fin m := ⟨p.val, by omega⟩
        rw [show p = k.castSucc from Fin.ext rfl, show q = k.succ from Fin.ext (by dsimp [k]; omega)]
        exact detMatInt_swap_adj m A k
      · have hd2 : 2 ≤ d := by omega
        let mid : Fin (m + 1) := ⟨p.val + 1, by omega⟩
        have hpm : p ≠ mid := fun h => by have := congrArg Fin.val h; dsimp [mid] at this; omega
        have hmq : mid ≠ q := fun h => by have := congrArg Fin.val h; dsimp [mid] at this; omega
        have hpq_ne : p ≠ q := fun h => by have := congrArg Fin.val h; omega
        have hcomp : (fun i : Fin (m + 1) => swapRowFn p q i) =
            fun i => swapRowFn p mid (swapRowFn mid q (swapRowFn p mid i)) := by
          funext i; by_cases hip : i = p
          · rw [hip, (swapRowFn_self p q).1, (swapRowFn_self p mid).1, (swapRowFn_self mid q).1, swapRowFn_ne hpq_ne.symm hmq.symm]
          · by_cases hiq : i = q
            · rw [hiq, (swapRowFn_self p q).2, swapRowFn_ne hpq_ne.symm hmq.symm, (swapRowFn_self mid q).2, (swapRowFn_self p mid).2]
            · by_cases him : i = mid
              · rw [him, swapRowFn_ne hpm.symm hmq, (swapRowFn_self p mid).2, swapRowFn_ne hpm hpq_ne, (swapRowFn_self p mid).1]
              · rw [swapRowFn_ne hip hiq, swapRowFn_ne hip him, swapRowFn_ne him hiq, swapRowFn_ne hip him]
        have hrew : (fun i => A (swapRowFn p q i)) =
            (fun i => (fun j => (fun l => A (swapRowFn p mid l)) (swapRowFn mid q j)) (swapRowFn p mid i)) := by
          funext i; exact congrArg A (congrFun hcomp i)
        rw [hrew]; let k0 : Fin m := ⟨p.val, by omega⟩
        have hp0 : p = k0.castSucc := Fin.ext rfl; have hm0 : mid = k0.succ := Fin.ext rfl
        have hstep1 := detMatInt_swap_adj m (fun j => (fun l => A (swapRowFn p mid l)) (swapRowFn mid q j)) k0
        have hstep3 := detMatInt_swap_adj m A k0; rw [← hp0, ← hm0] at hstep1 hstep3
        rw [hstep1, ih (q.val - mid.val) (by dsimp [mid]; omega) (fun l => A (swapRowFn p mid l)) mid q rfl (by dsimp [mid]; omega), hstep3, Int.neg_neg]

private theorem detMatInt_swap_rows {n : Nat} (A : Fin n → Fin n → Int) (p q : Fin n) (hpq : p ≠ q) :
    detMatInt n (fun i => A (swapRowFn p q i)) = -detMatInt n A := by
  by_cases hlt : p.val < q.val
  · exact detMatInt_swap_rows_lt (q.val - p.val) A p q rfl hlt
  · have hgt : q.val < p.val := by have : p.val ≠ q.val := fun h => hpq (Fin.ext h); omega
    have hsw : (fun i : Fin n => swapRowFn p q i) = swapRowFn q p := by
      funext i; unfold swapRowFn; by_cases hip : i = p <;> by_cases hiq : i = q <;> simp_all
    rw [show (fun i => A (swapRowFn p q i)) = (fun i => A (swapRowFn q p i)) from funext fun i => congrArg A (congrFun hsw i)]
    exact detMatInt_swap_rows_lt (p.val - q.val) A q p rfl hgt

private theorem detMatInt_eq_zero_of_rows_eq {n : Nat} (A : Fin n → Fin n → Int) (p q : Fin n) (hpq : p ≠ q) (heq : A p = A q) :
    detMatInt n A = 0 := by
  have hsw : (fun i => A (swapRowFn p q i)) = A := by
    funext i; by_cases hip : i = p
    · rw [hip, (swapRowFn_self p q).1, heq]
    · by_cases hiq : i = q; rw [hiq, (swapRowFn_self p q).2, heq]; rw [swapRowFn_ne hip hiq]
  have h := detMatInt_swap_rows A p q hpq; rw [hsw] at h; omega

private theorem detMatInt_row_add_mul {n : Nat} (A : Fin n → Fin n → Int) (p q : Fin n) (hpq : p ≠ q) (c : Int) :
    detMatInt n (setRow A p (fun j => A p j + c * A q j)) = detMatInt n A := by
  rw [detMatInt_linear_row n A p (A p) (A q) c]
  have hid : setRow A p (A p) = A := by funext i; dsimp [setRow]; split <;> simp_all
  have hzero : detMatInt n (setRow A p (A q)) = 0 := detMatInt_eq_zero_of_rows_eq _ p q hpq (by simp [setRow, hpq])
  rw [hid, hzero]; omega

private theorem detMatInt_col0_zero_tail {n : Nat} (A : Fin (n + 1) → Fin (n + 1) → Int)
    (hzero : ∀ i : Fin n, A i.succ 0 = 0) : detMatInt (n + 1) A = A 0 0 * detMatInt n (minorCol0 A 0) := by
  rw [detMatInt_succ]
  have hsum : ∀ (l : List (Fin (n + 1))), l.Nodup →
      (l.map fun r => signInt r.val * A r 0 * detMatInt n (minorCol0 A r)).sum =
        if (0 : Fin (n + 1)) ∈ l then signInt 0 * A 0 0 * detMatInt n (minorCol0 A 0) else 0 := fun l hnd => by
    induction l with | nil => simp | cons r rs ih =>
      rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.sum_cons, ih hnd.2, List.mem_cons]
      by_cases hr0 : r = 0
      · subst hr0; simp [hnd.1]
      · have hr_pos : 0 < r.val := by have : r.val ≠ 0 := fun h => hr0 (Fin.ext h); omega
        let i : Fin n := ⟨r.val - 1, by omega⟩
        have hAr : A r 0 = 0 := by rw [← (Fin.ext (by dsimp [i]; omega) : i.succ = r)]; exact hzero i
        simp [hr0, Ne.symm hr0, hAr]
  rw [hsum (finRangeAux (n + 1)) (nodup_finRangeAux (n + 1))]; simp [mem_finRangeAux (n + 1) 0, signInt]

/-! ### `O(n^3)` `detMatBezout` on `List (List Int)` & Soundness against `detMatInt` -/

/-- Matrix converted from `List (List Int)` into `Fin n → Fin n → Int`. -/
def matOfList (n : Nat) (M : List (List Int)) : Fin n → Fin n → Int := fun i j => ((M[i.val]?.getD [])[j.val]?.getD 0)
/-- Square matrix predicate for `List (List Int)`. -/
def IsSquareMat (n : Nat) (M : List (List Int)) : Prop := M.length = n ∧ ∀ r ∈ M, r.length = n
private def subMulRow (q : Int) (r0 ri : List Int) : List Int := List.zipWith (fun x y => y - q * x) r0 ri
private theorem subMulRow_length (q : Int) (r0 ri : List Int) : (subMulRow q r0 ri).length = Nat.min r0.length ri.length := by simp [subMulRow]

private theorem subMulRow_getD (q : Int) (r0 ri : List Int) (j : Nat) (hj0 : j < r0.length) (hji : j < ri.length) :
    (subMulRow q r0 ri).getD j 0 = ri.getD j 0 - q * r0.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [subMulRow_length]; exact Nat.lt_min.mpr ⟨hj0, hji⟩),
    List.getElem?_eq_getElem hji, List.getElem?_eq_getElem hj0, Option.getD_some, Option.getD_some, Option.getD_some]
  simp [subMulRow]

private theorem int_natAbs_emod_lt {a b : Int} (hb : b ≠ 0) : (a % b).natAbs < b.natAbs := by
  have hnn : 0 ≤ a % b := Int.emod_nonneg a hb
  by_cases hb0 : 0 < b
  · have hlt := Int.emod_lt_of_pos a hb0; omega
  · have hlt := Int.emod_lt_of_pos a (by omega : 0 < -b); rw [Int.emod_neg] at hlt; omega

private def headAbs : List Int → Nat | [] => 0 | a :: _ => a.natAbs

private theorem reducePair_step_measure (x y : Int) (xs ys : List Int) (hx : x ≠ 0) (hxy : x.natAbs ≤ y.natAbs) :
    headAbs (x :: xs) + headAbs (subMulRow (y / x) (x :: xs) (y :: ys)) < headAbs (x :: xs) + headAbs (y :: ys) := by
  simp only [subMulRow, List.zipWith_cons_cons, headAbs]
  have hrem : y - y / x * x = y % x := by have h := Int.ediv_add_emod y x; rw [Int.mul_comm x (y / x)] at h; omega
  rw [hrem]; have hlt := int_natAbs_emod_lt (a := y) hx; omega

private def reducePairFuel : Nat → List Int → List Int → Int × List Int × List Int
  | 0, r0, ri => (1, r0, ri)
  | fuel + 1, r0, ri =>
    match r0, ri with
    | _, [] => (1, r0, [])
    | [], _ => (-1, ri, [])
    | x :: xs, y :: ys =>
      if y = 0 then (1, x :: xs, y :: ys)
      else if x = 0 then (-1, y :: ys, x :: xs)
      else if x.natAbs ≤ y.natAbs then
        reducePairFuel fuel (x :: xs) (subMulRow (y / x) (x :: xs) (y :: ys))
      else
        reducePairFuel fuel (subMulRow (x / y) (y :: ys) (x :: xs)) (y :: ys)

private def reducePair (r0 ri : List Int) : Int × List Int × List Int :=
  reducePairFuel (headAbs r0 + headAbs ri + 1) r0 ri

private theorem reducePairFuel_len_and_head (n : Nat) :
    ∀ (fuel : Nat) (r0 ri : List Int), headAbs r0 + headAbs ri < fuel →
      r0.length = n + 1 → ri.length = n + 1 →
      ((reducePairFuel fuel r0 ri).1 = 1 ∨ (reducePairFuel fuel r0 ri).1 = -1) ∧
      (reducePairFuel fuel r0 ri).2.1.length = n + 1 ∧ (reducePairFuel fuel r0 ri).2.2.length = n + 1 ∧
      (reducePairFuel fuel r0 ri).2.2.headD 0 = 0
  | 0, _, _, hlt, _, _ => by omega
  | fuel + 1, [], _, _, hr0, _ => by simp at hr0
  | fuel + 1, _, [], _, _, hri => by simp at hri
  | fuel + 1, x :: xs, y :: ys, hlt, hr0, hri => by
    dsimp [reducePairFuel]
    by_cases hy : y = 0
    · rw [if_pos hy]; exact ⟨Or.inl rfl, hr0, hri, by simp [hy]⟩
    · rw [if_neg hy]; by_cases hx : x = 0
      · rw [if_pos hx]; exact ⟨Or.inr rfl, hri, hr0, by simp [hx]⟩
      · rw [if_neg hx]; by_cases hxy : x.natAbs ≤ y.natAbs
        · rw [if_pos hxy]; let ri' := subMulRow (y / x) (x :: xs) (y :: ys)
          have hri'_len : ri'.length = n + 1 := by dsimp [ri']; rw [subMulRow_length, hr0, hri]; simp
          have hlt' : headAbs (x :: xs) + headAbs ri' < fuel := by have h := reducePair_step_measure x y xs ys hx hxy; dsimp only [ri']; omega
          exact reducePairFuel_len_and_head n fuel (x :: xs) ri' hlt' hr0 hri'_len
        · rw [if_neg hxy]; let r0' := subMulRow (x / y) (y :: ys) (x :: xs)
          have hr0'_len : r0'.length = n + 1 := by dsimp [r0']; rw [subMulRow_length, hr0, hri]; simp
          have hlt' : headAbs r0' + headAbs (y :: ys) < fuel := by have h := reducePair_step_measure y x ys xs hy (by omega); dsimp only [r0']; omega
          exact reducePairFuel_len_and_head n fuel r0' (y :: ys) hlt' hr0'_len hri

private theorem reducePair_spec (n : Nat) (r0 ri : List Int) (hr0 : r0.length = n + 1) (hri : ri.length = n + 1) :
    ((reducePair r0 ri).1 = 1 ∨ (reducePair r0 ri).1 = -1) ∧ (reducePair r0 ri).2.1.length = n + 1 ∧
    (reducePair r0 ri).2.2.length = n + 1 ∧ (reducePair r0 ri).2.2.headD 0 = 0 ∧
    (∀ (A : Fin (n + 1) → Fin (n + 1) → Int) (p : Fin (n + 1)) (_ : p ≠ 0),
      (∀ j : Fin (n + 1), A 0 j = r0.getD j.val 0) → (∀ j : Fin (n + 1), A p j = ri.getD j.val 0) →
      ∃ A' : Fin (n + 1) → Fin (n + 1) → Int, (∀ i : Fin (n + 1), i ≠ 0 → i ≠ p → A' i = A i) ∧
        (∀ j : Fin (n + 1), A' 0 j = (reducePair r0 ri).2.1.getD j.val 0) ∧
        (∀ j : Fin (n + 1), A' p j = (reducePair r0 ri).2.2.getD j.val 0) ∧
        detMatInt (n + 1) A = (reducePair r0 ri).1 * detMatInt (n + 1) A') := by
  have hlen := reducePairFuel_len_and_head n (headAbs r0 + headAbs ri + 1) r0 ri (Nat.lt_succ_self _) hr0 hri
  refine ⟨hlen.1, hlen.2.1, hlen.2.2.1, hlen.2.2.2, ?_⟩
  have hmain : ∀ (fuel : Nat) (r0 ri : List Int), headAbs r0 + headAbs ri < fuel →
      ∀ (hr0 : r0.length = n + 1) (hri : ri.length = n + 1) (A : Fin (n + 1) → Fin (n + 1) → Int) (p : Fin (n + 1)) (_ : p ≠ 0),
        (∀ j : Fin (n + 1), A 0 j = r0.getD j.val 0) → (∀ j : Fin (n + 1), A p j = ri.getD j.val 0) →
        ∃ A' : Fin (n + 1) → Fin (n + 1) → Int, (∀ i : Fin (n + 1), i ≠ 0 → i ≠ p → A' i = A i) ∧
          (∀ j : Fin (n + 1), A' 0 j = (reducePairFuel fuel r0 ri).2.1.getD j.val 0) ∧
          (∀ j : Fin (n + 1), A' p j = (reducePairFuel fuel r0 ri).2.2.getD j.val 0) ∧
          detMatInt (n + 1) A = (reducePairFuel fuel r0 ri).1 * detMatInt (n + 1) A' := by
    intro fuel; induction fuel with
    | zero => intro r0 ri hlt; omega
    | succ fuel ih =>
      intro r0 ri hlt hr0 hri A p hp0 h0 hp
      cases r0 with | nil => simp at hr0 | cons x xs =>
      cases ri with | nil => simp at hri | cons y ys =>
      dsimp [reducePairFuel]
      by_cases hy : y = 0
      · rw [if_pos hy]; exact ⟨A, fun _ _ _ => rfl, h0, hp, by simp⟩
      · rw [if_neg hy]; by_cases hx : x = 0
        · rw [if_pos hx]; let A' : Fin (n + 1) → Fin (n + 1) → Int := fun i => A (swapRowFn 0 p i)
          refine ⟨A', fun i hi0 hip => by dsimp [A']; rw [swapRowFn_ne hi0 hip],
            fun j => by dsimp [A']; rw [(swapRowFn_self 0 p).1]; exact hp j,
            fun j => by dsimp [A']; rw [(swapRowFn_self 0 p).2]; exact h0 j, ?_⟩
          have hsw := detMatInt_swap_rows A 0 p (Ne.symm hp0); change detMatInt (n + 1) A' = -detMatInt (n + 1) A at hsw; omega
        · rw [if_neg hx]; by_cases hxy : x.natAbs ≤ y.natAbs
          · rw [if_pos hxy]; let q := y / x; let ri' := subMulRow q (x :: xs) (y :: ys)
            have hri'_len : ri'.length = n + 1 := by dsimp [ri']; rw [subMulRow_length, hr0, hri]; simp
            have hlt' : headAbs (x :: xs) + headAbs ri' < fuel := by have h := reducePair_step_measure x y xs ys hx hxy; dsimp only [ri', q]; omega
            let A1 : Fin (n + 1) → Fin (n + 1) → Int := setRow A p (fun j => A p j + (-q) * A 0 j)
            have hA1_0 : ∀ j : Fin (n + 1), A1 0 j = (x :: xs).getD j.val 0 := fun j => by dsimp [A1, setRow]; rw [if_neg hp0.symm]; exact h0 j
            have hA1_p : ∀ j : Fin (n + 1), A1 p j = ri'.getD j.val 0 := fun j => by
              dsimp [A1, setRow, ri']; rw [if_pos rfl, subMulRow_getD q (x :: xs) (y :: ys) j.val (by rw [hr0]; exact j.isLt) (by rw [hri]; exact j.isLt), h0 j, hp j, Int.neg_mul]; omega
            obtain ⟨A', hA'_other, hA'_0, hA'_p, hdet1⟩ := ih (x :: xs) ri' hlt' hr0 hri'_len A1 p hp0 hA1_0 hA1_p
            refine ⟨A', fun i hi0 hip => by rw [hA'_other i hi0 hip]; dsimp [A1, setRow]; rw [if_neg hip], hA'_0, hA'_p, ?_⟩
            have hadd := detMatInt_row_add_mul A p 0 hp0 (-q); change detMatInt (n + 1) A1 = detMatInt (n + 1) A at hadd; rw [← hadd, hdet1]
          · rw [if_neg hxy]; let q := x / y; let r0' := subMulRow q (y :: ys) (x :: xs)
            have hr0'_len : r0'.length = n + 1 := by dsimp [r0']; rw [subMulRow_length, hr0, hri]; simp
            have hlt' : headAbs r0' + headAbs (y :: ys) < fuel := by have h := reducePair_step_measure y x ys xs hy (by omega); dsimp only [r0', q]; omega
            let A1 : Fin (n + 1) → Fin (n + 1) → Int := setRow A 0 (fun j => A 0 j + (-q) * A p j)
            have hA1_0 : ∀ j : Fin (n + 1), A1 0 j = r0'.getD j.val 0 := fun j => by
              dsimp [A1, setRow, r0']; rw [subMulRow_getD q (y :: ys) (x :: xs) j.val (by rw [hri]; exact j.isLt) (by rw [hr0]; exact j.isLt), h0 j, hp j, Int.neg_mul]; omega
            have hA1_p : ∀ j : Fin (n + 1), A1 p j = (y :: ys).getD j.val 0 := fun j => by dsimp [A1, setRow]; rw [if_neg hp0]; exact hp j
            obtain ⟨A', hA'_other, hA'_0, hA'_p, hdet1⟩ := ih r0' (y :: ys) hlt' hr0'_len hri A1 p hp0 hA1_0 hA1_p
            refine ⟨A', fun i hi0 hip => by rw [hA'_other i hi0 hip]; dsimp [A1, setRow]; rw [if_neg hi0], hA'_0, hA'_p, ?_⟩
            have hadd := detMatInt_row_add_mul A 0 p (Ne.symm hp0) (-q); change detMatInt (n + 1) A1 = detMatInt (n + 1) A at hadd; rw [← hadd, hdet1]
  exact hmain (headAbs r0 + headAbs ri + 1) r0 ri (Nat.lt_succ_self _) hr0 hri

private def reduceCol0 (r0 : List Int) : List (List Int) → Int × List Int × List (List Int)
  | [] => (1, r0, [])
  | ri :: rest =>
    let p := reducePair r0 ri
    let rc := reduceCol0 p.2.1 rest
    (p.1 * rc.1, rc.2.1, p.2.2 :: rc.2.2)

private theorem reduceCol0_spec (n : Nat) (r0 : List Int) (rest : List (List Int))
    (hr0 : r0.length = n + 1) (hrest : ∀ r ∈ rest, r.length = n + 1) :
    let res := reduceCol0 r0 rest
    res.2.1.length = n + 1 ∧
    res.2.2.length = rest.length ∧
    (∀ r ∈ res.2.2, r.length = n + 1 ∧ r.headD 0 = 0) ∧
    (∀ (k : Nat) (pref : List (List Int)),
      1 + k + rest.length = n + 1 →
      pref.length = k → (∀ r ∈ pref, r.length = n + 1) →
      detMatInt (n + 1) (matOfList (n + 1) (r0 :: pref ++ rest)) =
        res.1 * detMatInt (n + 1) (matOfList (n + 1) (res.2.1 :: pref ++ res.2.2))) := by
  induction rest generalizing r0 with
  | nil =>
    refine ⟨hr0, rfl, fun _ h => absurd h (List.not_mem_nil _), fun _ _ _ _ _ => ?_⟩
    simp [reduceCol0]
  | cons ri rest ih =>
    have hri_len : ri.length = n + 1 := hrest ri (List.mem_cons_self _ _)
    have hrest_len : ∀ r ∈ rest, r.length = n + 1 := fun r hr => hrest r (List.mem_cons_of_mem _ hr)
    have hp := reducePair_spec n r0 ri hr0 hri_len
    have hih := ih (reducePair r0 ri).2.1 hp.2.1 hrest_len
    simp only [reduceCol0]
    refine ⟨hih.1, by simp [hih.2.1], ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hmem
      · exact ⟨hp.2.2.1, hp.2.2.2.1⟩
      · exact hih.2.2.1 r hmem
    · intro k pref hn hpref_len hpref_rows
      let p : Fin (n + 1) := ⟨k + 1, by simp only [List.length_cons] at hn; omega⟩
      have hp0 : p ≠ 0 := fun h => by have := congrArg Fin.val h; dsimp [p] at this; omega
      have hA0 : ∀ j : Fin (n + 1), matOfList (n + 1) (r0 :: pref ++ ri :: rest) 0 j = r0.getD j.val 0 := fun j => by
        dsimp [matOfList]; change ((r0 :: (pref ++ ri :: rest))[0]?.getD [])[j.val]?.getD 0 = _
        rw [List.getElem?_cons_zero, Option.getD_some, List.getD_eq_getElem?_getD]
      have hAp : ∀ j : Fin (n + 1), matOfList (n + 1) (r0 :: pref ++ ri :: rest) p j = ri.getD j.val 0 := fun j => by
        dsimp [matOfList, p]; change ((r0 :: (pref ++ ri :: rest))[k + 1]?.getD [])[j.val]?.getD 0 = _
        rw [List.getElem?_cons_succ, List.getElem?_append_right (by omega), hpref_len, Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some, List.getD_eq_getElem?_getD]
      obtain ⟨A', hA'_other, hA'_0, hA'_p, hdet1⟩ := hp.2.2.2.2 (matOfList (n + 1) (r0 :: pref ++ ri :: rest)) p hp0 hA0 hAp
      let pref' := pref ++ [(reducePair r0 ri).2.2]
      have hA'_eq : A' = matOfList (n + 1) ((reducePair r0 ri).2.1 :: pref' ++ rest) := by
        funext i j; by_cases hi0 : i = 0
        · subst hi0; rw [hA'_0 j]; dsimp [matOfList, pref']
          change _ = (((reducePair r0 ri).2.1 :: (pref ++ [(reducePair r0 ri).2.2] ++ rest))[0]?.getD [])[j.val]?.getD 0
          rw [List.getElem?_cons_zero, Option.getD_some, List.getD_eq_getElem?_getD]
        · by_cases hip : i = p
          · subst hip; rw [hA'_p j]; dsimp [matOfList, pref']
            have hget_row : (((reducePair r0 ri).2.1 :: (pref ++ [(reducePair r0 ri).2.2] ++ rest))[p.val]?) =
                some (reducePair r0 ri).2.2 := by
              change (((reducePair r0 ri).2.1 :: (pref ++ [(reducePair r0 ri).2.2] ++ rest))[k + 1]?) = _
              rw [List.getElem?_cons_succ, List.append_assoc, List.singleton_append,
                List.getElem?_append_right (by omega), hpref_len, Nat.sub_self, List.getElem?_cons_zero]
            rw [hget_row, Option.getD_some, List.getD_eq_getElem?_getD]
          · rw [hA'_other i hi0 hip]; dsimp [matOfList, pref']
            have hi_pos : 1 ≤ i.val := by have : i.val ≠ 0 := fun h => hi0 (Fin.ext h); omega
            have hi_ne : i.val - 1 ≠ k := fun h => hip (Fin.ext (by dsimp [p]; omega))
            have hrow_eq : (r0 :: (pref ++ ri :: rest))[i.val]? =
                ((reducePair r0 ri).2.1 :: (pref ++ [(reducePair r0 ri).2.2] ++ rest))[i.val]? := by
              obtain ⟨t, ht⟩ : ∃ t, i.val = t + 1 := ⟨i.val - 1, by omega⟩
              rw [ht]; simp only [List.getElem?_cons_succ]; rw [List.append_assoc pref [(reducePair r0 ri).2.2] rest, List.singleton_append]
              by_cases htk : t < k
              · rw [List.getElem?_append_left (by rw [hpref_len]; exact htk), List.getElem?_append_left (by rw [hpref_len]; exact htk)]
              · rw [List.getElem?_append_right (by rw [hpref_len]; omega), List.getElem?_append_right (by rw [hpref_len]; omega)]
                rw [show t - pref.length = (t - pref.length - 1) + 1 by omega, List.getElem?_cons_succ, List.getElem?_cons_succ]
            rw [hrow_eq]
      rw [hA'_eq] at hdet1
      have hdet2 := hih.2.2.2 (k + 1) pref' (by simp only [List.length_cons] at hn; omega)
        (by rw [List.length_append, List.length_singleton, hpref_len])
        (fun r hr => by rcases List.mem_append.mp hr with hr1 | hr2; exact hpref_rows r hr1; simp at hr2; subst hr2; exact hp.2.2.1)
      have hdet1' : detMatInt (n + 1) (matOfList (n + 1) (r0 :: pref ++ ri :: rest)) =
          (reducePair r0 ri).1 * detMatInt (n + 1) (matOfList (n + 1) ((reducePair r0 ri).2.1 :: pref' ++ rest)) := by
        simpa only [pref', List.append_assoc, List.singleton_append] using hdet1
      rw [hdet1', hdet2, show (reduceCol0 (reducePair r0 ri).2.1 rest).2.1 :: (pref ++ [(reducePair r0 ri).2.2]) ++
          (reduceCol0 (reducePair r0 ri).2.1 rest).2.2 =
        (reduceCol0 (reducePair r0 ri).2.1 rest).2.1 :: pref ++ (reducePair r0 ri).2.2 ::
          (reduceCol0 (reducePair r0 ri).2.1 rest).2.2 by simp [List.append_assoc], Int.mul_assoc]

private def detMatBezoutAux : Nat → List (List Int) → Int
  | 0, _ => 1 | _, [] => 0
  | n + 1, r0 :: rest => let res := reduceCol0 r0 rest; res.1 * res.2.1.headD 0 * detMatBezoutAux n (res.2.2.map List.tail)

/-- `O(n^3)` unimodular Euclidean determinant on `List (List Int)`. -/
def detMatBezout (M : List (List Int)) : Int := detMatBezoutAux M.length M

theorem detMatBezout_eq_detMatInt :
    ∀ (n : Nat) (M : List (List Int)), IsSquareMat n M → detMatBezout M = detMatInt n (matOfList n M)
  | 0, M, hsq => by unfold detMatBezout; rw [hsq.1]; simp [detMatBezoutAux, detMatInt_zero]
  | n + 1, M, hsq => by
    cases M with | nil => simp [IsSquareMat] at hsq | cons r0 rest =>
      have hr0 : r0.length = n + 1 := hsq.2 r0 (List.mem_cons_self _ _)
      have hrest : ∀ r ∈ rest, r.length = n + 1 := fun r hr => hsq.2 r (List.mem_cons_of_mem _ hr)
      have hrest_len : rest.length = n := by have := hsq.1; simp only [List.length_cons] at this; omega
      have hcol := reduceCol0_spec n r0 rest hr0 hrest; dsimp only at hcol
      have hdet_col := hcol.2.2.2 0 [] (by omega) rfl (fun _ h => by simp at h); simp only [List.nil_append] at hdet_col
      let M' := (reduceCol0 r0 rest).2.1 :: (reduceCol0 r0 rest).2.2
      have hzero : ∀ i : Fin n, matOfList (n + 1) M' i.succ 0 = 0 := fun i => by
        dsimp [matOfList, M']
        have hlt : i.val < (reduceCol0 r0 rest).2.2.length := by rw [hcol.2.1, hrest_len]; exact i.isLt
        rw [List.getElem?_cons_succ, List.getElem?_eq_getElem hlt, Option.getD_some]
        have hrow := hcol.2.2.1 _ (List.getElem_mem hlt)
        cases hrow_eq : (reduceCol0 r0 rest).2.2[i.val] with | nil => simp [hrow_eq] at hrow | cons x xs => rw [hrow_eq] at hrow; simpa [List.headD] using hrow.2
      have htail := detMatInt_col0_zero_tail (matOfList (n + 1) M') hzero
      have hminor : minorCol0 (matOfList (n + 1) M') 0 = matOfList n ((reduceCol0 r0 rest).2.2.map List.tail) := by
        funext i j; dsimp [minorCol0, matOfList, M']
        have hlt : i.val < (reduceCol0 r0 rest).2.2.length := by rw [hcol.2.1, hrest_len]; exact i.isLt
        rw [List.getElem?_cons_succ, List.getElem?_map, List.getElem?_eq_getElem hlt, Option.getD_some]
        change ((reduceCol0 r0 rest).2.2[i.val])[j.val + 1]?.getD 0 = ((some (reduceCol0 r0 rest).2.2[i.val].tail).getD [])[j.val]?.getD 0
        rw [Option.getD_some]; have hrow := hcol.2.2.1 _ (List.getElem_mem hlt)
        cases hrow_eq : (reduceCol0 r0 rest).2.2[i.val] with | nil => simp [hrow_eq] at hrow | cons x xs => simp
      have hsq_tail : IsSquareMat n ((reduceCol0 r0 rest).2.2.map List.tail) := by
        refine ⟨by rw [List.length_map, hcol.2.1, hrest_len], fun r hr => ?_⟩
        rcases List.mem_map.mp hr with ⟨row, hrow_mem, rfl⟩; rw [List.length_tail, (hcol.2.2.1 row hrow_mem).1]; omega
      have ih := detMatBezout_eq_detMatInt n ((reduceCol0 r0 rest).2.2.map List.tail) hsq_tail
      unfold detMatBezout at ih ⊢; rw [hsq.1]; rw [hsq_tail.1] at ih; simp only [detMatBezoutAux]
      have hdet_col' : detMatInt (n + 1) (matOfList (n + 1) (r0 :: rest)) =
          (reduceCol0 r0 rest).1 * detMatInt (n + 1) (matOfList (n + 1) M') := hdet_col
      rw [hdet_col', htail, hminor, ih]
      have hhead : matOfList (n + 1) M' 0 0 = (reduceCol0 r0 rest).2.1.headD 0 := by
        dsimp [matOfList, M']; cases h0 : (reduceCol0 r0 rest).2.1 with
        | nil => have := hcol.1; rw [h0] at this; simp at this
        | cons _ _ => simp
      rw [hhead, Int.mul_assoc]

/-! ### Sylvester Resultant & Circulant `List (List Int)` Constructors -/

/-- Degree of a polynomial represented as coefficient list `[c_0, c_1, ...]`. -/
def polyDeg (p : List Int) : Nat :=
  let rec go : Nat → List Int → Nat
    | _, [] => 0
    | idx, c :: cs =>
      let rest := go (idx + 1) cs
      if rest > 0 then rest else if c ≠ 0 then idx else 0
  go 0 p

/-- `U^r - 2` as coefficient list `[-2, 0, ..., 0, 1]`. -/
def uPowSubTwo (r : Nat) : List Int :=
  if r = 0 then [-1]
  else [-2] ++ List.replicate (r - 1) 0 ++ [1]

private def qBitAux (N r : Nat) : Nat → Nat → List Int → List Bool → List Int
  | _, _, acc, [] => acc
  | idx, m, acc, false :: rest => qBitAux N r (idx + 1) m acc rest
  | idx, m, acc, true :: rest =>
    let exp := N * (r - 1 - m) + r * idx
    let q := exp / r
    let rem := exp % r
    let acc' := acc.set rem (acc.getD rem 0 + ((2 ^ q : Nat) : Int))
    qBitAux N r (idx + 1) (m + 1) acc' rest

/-- `Q_W^{bit}(U) mod (U^r - 2)` as coefficient list of length `r`. -/
def qBitModUrSubTwo (W : List Bool) : List Int :=
  let N := W.length
  let r := ones W
  qBitAux N r 0 0 (List.replicate r 0) W

/-- `(df + dg) × (df + dg)` Sylvester matrix of `f` (`deg df`) and `g` (`deg dg`). -/
def sylvesterListMat (f g : List Int) (df dg : Nat) : List (List Int) :=
  let n := df + dg
  let fRows := (List.range dg).map fun row =>
    (List.range n).map fun col =>
      if row ≤ col ∧ col ≤ row + df then f.getD (df - (col - row)) 0 else 0
  let gRows := (List.range df).map fun row =>
    (List.range n).map fun col =>
      if row ≤ col ∧ col ≤ row + dg then g.getD (dg - (col - row)) 0 else 0
  fRows ++ gRows

private theorem sylvesterListMat_isSquare (f g : List Int) (df dg : Nat) :
    IsSquareMat (df + dg) (sylvesterListMat f g df dg) := by
  unfold IsSquareMat sylvesterListMat
  refine ⟨by simp; omega, fun r hr => ?_⟩
  rcases List.mem_append.mp hr with hr1 | hr2
  · rcases List.mem_map.mp hr1 with ⟨_, _, rfl⟩; simp
  · rcases List.mem_map.mp hr2 with ⟨_, _, rfl⟩; simp

/-- Genuine Sylvester resultant defined via `detMatInt` (for `df = 0` or `dg = 0`, standard power formula). -/
def sylvesterResultant (f g : List Int) : Int :=
  let df := polyDeg f
  let dg := polyDeg g
  if df = 0 then (f.getD 0 0) ^ dg
  else if dg = 0 then (g.getD 0 0) ^ df
  else detMatInt (df + dg) (matOfList (df + dg) (sylvesterListMat f g df dg))

/-- Fast `O(n^3)` resultant evaluator proved equal to `sylvesterResultant`. -/
def sylvesterResultantFast (f g : List Int) : Int :=
  let df := polyDeg f
  let dg := polyDeg g
  if df = 0 then (f.getD 0 0) ^ dg
  else if dg = 0 then (g.getD 0 0) ^ df
  else detMatBezout (sylvesterListMat f g df dg)

theorem sylvesterResultantFast_eq (f g : List Int) : sylvesterResultantFast f g = sylvesterResultant f g := by
  unfold sylvesterResultantFast sylvesterResultant; dsimp only
  by_cases h1 : polyDeg f = 0
  · simp [h1]
  · by_cases h2 : polyDeg g = 0
    · simp [h1, h2]
    · simp only [h1, h2, ↓reduceIte]; exact detMatBezout_eq_detMatInt _ _ (sylvesterListMat_isSquare f g _ _)

/-- Circulant matrix as `List (List Int)`. -/
def circListMat (c : List Int) : List (List Int) :=
  let n := c.length
  (List.range n).map fun i => (List.range n).map fun j => c.getD ((j + n - i) % n) 0

private theorem circListMat_isSquare (c : List Int) : IsSquareMat c.length (circListMat c) := by
  unfold IsSquareMat circListMat; refine ⟨by simp, fun r hr => ?_⟩
  rcases List.mem_map.mp hr with ⟨_, _, rfl⟩; simp

theorem circListMat_det_eq (c : List Int) :
    detMatBezout (circListMat c) = circDetInt c.length (fun i => c.getD i.val 0) := by
  rw [detMatBezout_eq_detMatInt c.length (circListMat c) (circListMat_isSquare c)]; unfold circDetInt; congr 1
  cases hn : c.length with
  | zero => funext i; have := i.isLt; omega
  | succ m =>
    funext i j; dsimp [matOfList, circListMat, circMatInt]
    have hi : i.val < c.length := by omega
    have hj : j.val < c.length := by omega
    rw [List.getElem?_map, List.getElem?_range hi]
    change ((some (List.map (fun j => c.getD ((j + c.length - i.val) % c.length) 0) (List.range c.length))).getD [])[j.val]?.getD 0 = _
    rw [Option.getD_some, List.getElem?_map, List.getElem?_range hj]
    change (some (c.getD ((j.val + c.length - i.val) % c.length) 0)).getD 0 = _; rw [Option.getD_some, hn]

/-! ## Section 3: `No-Go #34` Concrete Obstruction Witnesses & Main Theorem (Tier 1, `(c)`) -/

private theorem nat_pow_intCast (x y : Nat) : (Int.ofNat x) ^ y = Int.ofNat (x ^ y) := by
  induction y with
  | zero => rfl
  | succ y ih => rw [Int.pow_succ, Nat.pow_succ, ih]; rfl

private theorem pow2_not_dvd_three_pow_mul (a b : Nat) (hb : 1 ≤ b) :
    ∀ k : Nat, (2 ^ a * 3 ^ b : Int).natAbs ≠ 2 ^ k := by
  intro k heq
  have hcast : ((2 : Int) ^ a * (3 : Int) ^ b) = Int.ofNat (2 ^ a * 3 ^ b) := by
    change Int.ofNat 2 ^ a * Int.ofNat 3 ^ b = Int.ofNat (2 ^ a * 3 ^ b)
    rw [nat_pow_intCast 2 a, nat_pow_intCast 3 b]; rfl
  have hnat : 2 ^ a * 3 ^ b = 2 ^ k := by
    change ((2 : Int) ^ a * (3 : Int) ^ b).natAbs = 2 ^ k at heq; rw [hcast] at heq; exact heq
  have hd3 : 3 ∣ 2 ^ k := by
    rw [← hnat, show b = (b - 1) + 1 by omega, Nat.pow_succ]; exact ⟨2 ^ a * 3 ^ (b - 1), by ac_rfl⟩
  have hmod3 : ∀ m : Nat, 2 ^ m % 3 ≠ 0 := fun m => by
    induction m with | zero => decide | succ m ih => rw [Nat.pow_succ]; omega
  exact hmod3 k (Nat.mod_eq_zero_of_dvd hd3)

private def addWeightedRows (n : Nat) (w : Fin (n + 1) → Int) :
    Nat → (Fin (n + 1) → Fin (n + 1) → Int) → (Fin (n + 1) → Fin (n + 1) → Int)
  | 0, A => A
  | k + 1, A =>
    let Aprev := addWeightedRows n w k A
    if hk : k + 1 < n + 1 then setRow Aprev 0 (fun j => Aprev 0 j + w ⟨k + 1, hk⟩ * Aprev ⟨k + 1, hk⟩ j)
    else Aprev

private theorem addWeightedRows_det (n : Nat) (w : Fin (n + 1) → Int)
    (k : Nat) (A : Fin (n + 1) → Fin (n + 1) → Int) :
    detMatInt (n + 1) (addWeightedRows n w k A) = detMatInt (n + 1) A := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp [addWeightedRows]; split
    · next hk =>
      have hp0 : (0 : Fin (n + 1)) ≠ ⟨k + 1, hk⟩ := fun h => by have := congrArg Fin.val h; simp at this
      rw [detMatInt_row_add_mul (addWeightedRows n w k A) 0 ⟨k + 1, hk⟩ hp0 (w ⟨k + 1, hk⟩), ih]
    · exact ih

private theorem detMatInt_dvd_of_addWeightedRows (n : Nat) (w : Fin (n + 1) → Int) (m : Int)
    (A : Fin (n + 1) → Fin (n + 1) → Int) (hdiv : ∀ j : Fin (n + 1), m ∣ addWeightedRows n w n A 0 j) :
    m ∣ detMatInt (n + 1) A := by
  let A' := addWeightedRows n w n A
  let B := setRow A' 0 (fun j => A' 0 j + (-1) * A' 0 j)
  have hB0 : detMatInt (n + 1) B = 0 := by
    have h := detMatInt_linear_row (n + 1) A' 0 (fun j => A' 0 j) (fun j => A' 0 j) (-1)
    change detMatInt (n + 1) B = _ at h; omega
  have hcong : ∀ i j : Fin (n + 1), m ∣ A' i j - B i j := fun i j => by
    by_cases hi0 : i = 0
    · subst hi0; rw [show A' 0 j - B 0 j = A' 0 j by dsimp [B, setRow]; omega]; exact hdiv j
    · dsimp [B, setRow]; rw [if_neg hi0, Int.sub_self]; exact ⟨0, by simp⟩
  have hc := detMatInt_cong (n + 1) m A' B hcong
  rw [hB0, Int.sub_zero, addWeightedRows_det] at hc; exact hc

/-- **Theorem (`nogo34_multirot_nonlinear_and_cyclotomic_obstruction`, `No-Go #34`, Tier 1, `(c)`)**:
    Formalizes the pure-`Init` algebraic core of `No-Go #34`:
    1. **General Parametric Rank-1 & Homogeneous Collapse**:
       For every `(W, N, r)` with `W.length = N ≥ 2`, `ones W = r ≥ 1`, `3^r < 2^N`,
       `D = 2^N - 3^r`, and `v = rank1ScaleVec W N r`:
       - `(2 ^ (s % N) * wordC (rotL s W)) % D = (3 ^ ones (W.take (s % N)) * wordC W) % D` for all `s`;
       - `((2 ^ s.val : Nat) : Int) * v s % D = 3 ^ ones (W.take s.val) % D` and `D ∣ C_s - C_0 * v s`;
       - For every `k`-homogeneous congruence-preserving `F : (Fin N → Int) → Int`,
         `D ∣ F C - C_0^k * F v` and `∀ q ∣ D, q ∣ wordC W → q^k ∣ F C` (and `∀ s, q ∣ wordC (rotL s W)`);
       - In particular, `D ∣ circDetInt N C - C_0^N * circDetInt N v` and `q^N ∣ circDetInt N C`.
    2. **All-Rotation Rational Witnesses**:
       - `Q1 (36, 22)` (`q = 11 ∣ D`, `∀ s, 11 ∣ wordC (rotL s W1)`);
       - `1907/233` (`(13, 8)`, `q = 7`, `∀ s, 7 ∣ wordC (rotL s W13)`, `wordCMin W13 = 7 * 1907`);
       - `185503/45641` (`(23, 14)`, `q = 79`, `∀ s, 79 ∣ wordC (rotL s W23)`, `wordCMin W23 = 79 * 185503`).
    3. **`g > 1` Cyclotomic Decoupling & Conjugate False Positives**:
       - `(14, 6)` `W14`: `D = 15655`, `D0 = 101`, `5 ∣ D`, `¬ 5 ∣ D0`, `5 ∣ wordC W14`,
         `∀ s, 5 ∣ wordC (rotL s W14)`, yet `Res_r % 5 = 1` (`¬ 5 ∣ Res_r`);
       - `(13, 8) W = 7553`: `1631 ∣ Res_r` yet `¬ 1631 ∣ 7553` (`Nat.gcd 1631 7553 = 7`);
       - `(8, 5) W = 227`: `13 ∣ circDetInt 8 C` yet `Nat.gcd 13 227 = 1`.
    4. **`E-G2-1` Both-Directions Counterexamples**:
       - `(6, 3)` `dStar 6 3`: `deficitMinus = 1` yet `Res_r = 2^12 * 3^3 = 110592` (`|Res_r| ≠ 2^k` for all `k`);
       - `(8, 4)` `[true, true, true, false, true, false, false, false]`: `deficitMinus = 2 ≠ 1` yet
         `|Res_r| = 2^28`. -/
theorem nogo34_multirot_nonlinear_and_cyclotomic_obstruction :
    -- (i) General parametric rank-1 congruence, v, k-homogeneous F, and circDetInt
    ((∀ (W : List Bool) (N r : Nat), W.length = N → ones W = r → 2 ≤ N → 1 ≤ r → 3 ^ r < 2 ^ N →
        let D : Nat := 2 ^ N - 3 ^ r
        let v := rank1ScaleVec W N r
        (∀ s : Nat, (2 ^ (s % N) * wordC (rotL s W)) % D =
          (3 ^ ones (W.take (s % N)) * wordC W) % D) ∧
        (∀ s : Fin N, (((2 ^ s.val : Nat) : Int) * v s) % (D : Int) =
          ((3 ^ ones (W.take s.val) : Nat) : Int) % (D : Int)) ∧
        (∀ s : Fin N, (D : Int) ∣ (wordC (rotL s.val W) : Int) - (wordC W : Int) * v s) ∧
        (∀ (k : Nat) (F : (Fin N → Int) → Int),
          (∀ (c : Int) (u : Fin N → Int), F (fun i => c * u i) = c ^ k * F u) →
          (∀ (m : Int) (u w : Fin N → Int), (∀ i, m ∣ u i - w i) → m ∣ F u - F w) →
          let C : Fin N → Int := fun s => (wordC (rotL s.val W) : Int)
          (D : Int) ∣ F C - (wordC W : Int) ^ k * F v ∧
          (∀ q : Nat, q ∣ D → q ∣ wordC W →
            Nat.gcd q 6 = 1 ∧ (∀ s : Nat, q ∣ wordC (rotL s W)) ∧ (q : Int) ^ k ∣ F C)) ∧
        ((D : Int) ∣ circDetInt N (fun s => (wordC (rotL s.val W) : Int)) -
            (wordC W : Int) ^ N * circDetInt N v ∧
          (∀ q : Nat, q ∣ D → q ∣ wordC W →
            (q : Int) ^ N ∣ circDetInt N (fun s => (wordC (rotL s.val W) : Int)))))) ∧
    -- (ii) All-rotation rational witnesses: Q1 (36, 22), 1907/233 (13, 8), 185503/45641 (23, 14)
    ((let W1 := dStar 15 9 ++ [true, true, true, false, false, true] ++ dStar 15 9
      2 ^ 36 - 3 ^ 22 = 37338417127 ∧ 11 ∣ (2 ^ 36 - 3 ^ 22) ∧
      (∀ s : Nat, 11 ∣ wordC (rotL s W1))) ∧
     (let W13 := swapAt (rotL 1 (dStar 13 8)) 6
      2 ^ 13 - 3 ^ 8 = 7 * 233 ∧ 7 ∣ (2 ^ 13 - 3 ^ 8) ∧
      (∀ s : Nat, 7 ∣ wordC (rotL s W13)) ∧ wordCMin W13 = 7 * 1907) ∧
     (let W23 := swapAt (rotL 1 (dStar 23 14)) 20
      2 ^ 23 - 3 ^ 14 = 79 * 45641 ∧ 79 ∣ (2 ^ 23 - 3 ^ 14) ∧
      (∀ s : Nat, 79 ∣ wordC (rotL s W23)) ∧ wordCMin W23 = 79 * 185503)) ∧
    -- (iii) g > 1 cyclotomic decoupling (14, 6) & conjugate false positives (13, 8) W=7553, (8, 5) W=227
    ((let W14 := [true, true, true, true, false, true, true, false, false, false, false, false, false, false]
      2 ^ 14 - 3 ^ 6 = 15655 ∧ 2 ^ 7 - 3 ^ 3 = 101 ∧
      5 ∣ (2 ^ 14 - 3 ^ 6) ∧ ¬ (5 ∣ (2 ^ 7 - 3 ^ 3)) ∧
      wordC W14 = 745 ∧ 5 ∣ wordC W14 ∧ (∀ s : Nat, 5 ∣ wordC (rotL s W14)) ∧
      sylvesterResultant (uPowSubTwo 6) (qBitModUrSubTwo W14) % 5 = 1 ∧
      ¬ ((5 : Int) ∣ sylvesterResultant (uPowSubTwo 6) (qBitModUrSubTwo W14))) ∧
     (let W7553 := [true, true, true, true, true, false, true, false, true, true, false, false, false]
      2 ^ 13 - 3 ^ 8 = 1631 ∧ wordC W7553 = 7553 ∧
      Nat.gcd 1631 7553 = 7 ∧ ¬ (1631 ∣ 7553) ∧
      (1631 : Int) ∣ sylvesterResultant (uPowSubTwo 8) (qBitModUrSubTwo W7553)) ∧
     (let W227 := [true, true, true, true, false, true, false, false]
      2 ^ 8 - 3 ^ 5 = 13 ∧ wordC W227 = 227 ∧
      Nat.gcd 13 227 = 1 ∧ ¬ (13 ∣ 227) ∧
      (13 : Int) ∣ circDetInt 8 (fun s => (wordC (rotL s.val W227) : Int)))) ∧
    -- (iv) E-G2-1 both-directions counterexamples at (6, 3) and (8, 4)
    ((let W63 := dStar 6 3
      deficitMinus W63 = 1 ∧
      sylvesterResultant (uPowSubTwo 3) (qBitModUrSubTwo W63) = (2 ^ 12 * 3 ^ 3 : Int) ∧
      (∀ k : Nat, (sylvesterResultant (uPowSubTwo 3) (qBitModUrSubTwo W63)).natAbs ≠ 2 ^ k)) ∧
     (let W84 := [true, true, true, false, true, false, false, false]
      W84.length = 8 ∧ ones W84 = 4 ∧
      deficitMinus W84 = 2 ∧ deficitMinus W84 ≠ 1 ∧
      (sylvesterResultant (uPowSubTwo 4) (qBitModUrSubTwo W84)).natAbs = 2 ^ 28)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro W N r hW hr hN hhr h3lt2 D v
    have hv := rank1ScaleVec_spec W N r hW hr hN hhr h3lt2
    have hc := circDetInt_rank1_collapse W N r hW hr hN hhr h3lt2
    refine ⟨fun s => wordC_rotL_rank1_congruence W N r hW hr hN hhr h3lt2 s, hv.1, hv.2, ?_, hc⟩
    intro k F hHom hCong
    exact homogeneous_functional_rank1_collapse W N r k hW hr hN hhr h3lt2 F hHom hCong
  · refine ⟨?_, ?_, ?_⟩
    · intro W1
      have hq1 := cde_rational_Z2_witnesses.1
      have hdiv : 11 ∣ (2 ^ 36 - 3 ^ 22) := hq1.2.1
      have h0 : 11 ∣ wordC W1 := by simpa [rotL_zero] using hq1.2.2.1 0 (by decide)
      have hlen : W1.length = 36 := hq1.2.2.2.1
      have hone : ones W1 = 22 := hq1.2.2.2.2.1
      refine ⟨by decide, hdiv, ?_⟩
      exact dvd_rotL_of_dvd_D_and_wordC W1 36 22 11 hlen hone (by decide) (by decide) (hq1.1.1) hdiv h0
    · intro W13
      have hn31 := nogo31_k1_sigma_nonvanishing_and_divisibility_obstruction.2.2.1
      have hlen : W13.length = 13 := by decide
      refine ⟨hn31.2.2.2.1, hn31.2.2.2.2.1, ?_, hn31.2.2.2.2.2.2.2.1⟩
      intro s
      rw [← rotL_mod s W13, hlen]
      exact hn31.2.2.2.2.2.1 (s % 13) (Nat.mod_lt s (by decide))
    · intro W23
      have hn31 := nogo31_k1_sigma_nonvanishing_and_divisibility_obstruction.2.2.2.1
      have hlen : W23.length = 23 := by decide
      refine ⟨hn31.2.2.2.1, hn31.2.2.2.2.1, ?_, hn31.2.2.2.2.2.2.1⟩
      intro s
      rw [← rotL_mod s W23, hlen]
      exact hn31.2.2.2.2.2.1 (s % 23) (Nat.mod_lt s (by decide))
  · refine ⟨?_, ?_, ?_⟩
    · intro W14
      have hlen : W14.length = 14 := rfl
      have hone : ones W14 = 6 := by decide
      have h32 : 3 ^ 6 < 2 ^ 14 := by decide
      have hdivD : 5 ∣ (2 ^ 14 - 3 ^ 6) := by decide
      have hdivW : 5 ∣ wordC W14 := by decide
      have hres_mod : sylvesterResultant (uPowSubTwo 6) (qBitModUrSubTwo W14) % 5 = 1 := by
        rw [← sylvesterResultantFast_eq]; decide
      refine ⟨by decide, by decide, hdivD, by decide, by decide, hdivW, ?_, hres_mod, ?_⟩
      · exact dvd_rotL_of_dvd_D_and_wordC W14 14 6 5 hlen hone (by decide) (by decide) h32 hdivD hdivW
      · intro hd
        have hm := Int.emod_eq_zero_of_dvd hd
        rw [hres_mod] at hm
        cases hm
    · intro W7553
      have hres_dvd : (1631 : Int) ∣ sylvesterResultant (uPowSubTwo 8) (qBitModUrSubTwo W7553) := by
        rw [← sylvesterResultantFast_eq]
        have hmod : sylvesterResultantFast (uPowSubTwo 8) (qBitModUrSubTwo W7553) % 1631 = 0 := by decide
        exact Int.dvd_of_emod_eq_zero hmod
      exact ⟨by decide, by decide, by decide, by decide, hres_dvd⟩
    · intro W227
      have hdiv_all : ∀ j : Fin 8,
          (13 : Int) ∣ addWeightedRows 7 (fun i : Fin 8 => (8 : Int) ^ i.val) 7
            (circMatInt 8 (fun s => (wordC (rotL s.val W227) : Int))) 0 j := by
        intro j
        have hmod : ∀ j : Fin 8,
            addWeightedRows 7 (fun i : Fin 8 => (8 : Int) ^ i.val) 7
              (circMatInt 8 (fun s => (wordC (rotL s.val [true, true, true, true, false, true, false, false]) : Int))) 0 j % 13 = 0 := by
          decide
        exact Int.dvd_of_emod_eq_zero (hmod j)
      have hdvd13 : (13 : Int) ∣ circDetInt 8 (fun s => (wordC (rotL s.val W227) : Int)) := by
        unfold circDetInt
        exact detMatInt_dvd_of_addWeightedRows 7 (fun i : Fin 8 => (8 : Int) ^ i.val) 13 _ hdiv_all
      exact ⟨by decide, by decide, by decide, by decide, hdvd13⟩
  · refine ⟨?_, ?_⟩
    · intro W63
      have hdm : deficitMinus W63 = 1 := by decide
      have hres : sylvesterResultant (uPowSubTwo 3) (qBitModUrSubTwo W63) = (2 ^ 12 * 3 ^ 3 : Int) := by
        rw [← sylvesterResultantFast_eq]; decide
      refine ⟨hdm, hres, ?_⟩
      intro k
      rw [hres]
      exact pow2_not_dvd_three_pow_mul 12 3 (by decide) k
    · intro W84
      have hres : (sylvesterResultant (uPowSubTwo 4) (qBitModUrSubTwo W84)).natAbs = 2 ^ 28 := by
        rw [← sylvesterResultantFast_eq]; decide
      exact ⟨rfl, by decide, by decide, by decide, hres⟩

/-! ## Section 4: `No-Go #36` Low-Valley Closure of `No-Go #32` (Tier 1, `(c)`)
    Note (`G3-N1`): The `0/9` Tier-5 low-valley collision obstruction on critical-band
    `GenericPool` applies strictly to `N ≥ 200` (at `N = 43`, `generic_43_27_s1` hits at `M = 16`). -/

/-- Prefix monotonicity of cyclic windows (`L0 ≤ L` projects collisions down to `L0`). -/
theorem cyclicWindow_take_eq_of_le (W : List Bool) {L0 L t1 t2 : Nat}
    (hL : L0 ≤ L) (hwin : cyclicWindow W L t1 = cyclicWindow W L t2) :
    cyclicWindow W L0 t1 = cyclicWindow W L0 t2 := by
  have htake : ∀ t : Nat, (cyclicWindow W L t).take L0 = cyclicWindow W L0 t := fun t => by
    simp only [cyclicWindow, List.take_take, Nat.min_eq_left hL]
  rw [← htake t1, ← htake t2, hwin]

private theorem cycComplexity_lt_of_dup_s23 (W : List Bool) (L t1 t2 : Nat)
    (h12 : t1 < t2) (ht2 : t2 < W.length) (hwin : cyclicWindow W L t1 = cyclicWindow W L t2) :
    cycComplexity W L < W.length := by
  let xs := cyclicWindows W L
  have hxs_len : xs.length = W.length := by simp [xs, cyclicWindows]
  have ht2_xs : t2 < xs.length := hxs_len ▸ ht2
  have ht1_xs : t1 < xs.length := Nat.lt_trans h12 ht2_xs
  have hinv := dedupWords_invariants xs
  have hsub : ∀ z ∈ dedupWords xs, z ∈ xs.eraseIdx t2 := fun z hz => by
    rcases List.getElem_of_mem ((hinv.2 z).mp hz) with ⟨k, hk, hzk⟩; subst hzk
    by_cases hkt2 : k = t2
    · subst hkt2
      have heq1 : xs[k] = xs[t1] := by
        dsimp [xs, cyclicWindows]; rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_range]; exact hwin.symm
      rw [heq1]; exact List.mem_eraseIdx_iff_getElem.mpr ⟨t1, ht1_xs, Nat.ne_of_lt h12, rfl⟩
    · exact List.mem_eraseIdx_iff_getElem.mpr ⟨k, hk, hkt2, rfl⟩
  have hle := nodup_length_le_of_subset (dedupWords xs) (xs.eraseIdx t2) hinv.1 hsub
  have hlen_er : (xs.eraseIdx t2).length = xs.length - 1 := List.length_eraseIdx_of_lt ht2_xs
  have hpos : 0 < xs.length := Nat.lt_of_le_of_lt (Nat.zero_le _) ht2_xs
  unfold cycComplexity; change (dedupWords xs).length < W.length; omega

/-- Maximal cyclic complexity at `L0` forbids all collisions at every scale `L ≥ L0` and in every subset `V`. -/
theorem no_collision_of_cycComplexity_eq (W : List Bool) {N L0 : Nat}
    (hW : W.length = N) (hcomp : cycComplexity W L0 = N) :
    ∀ L : Nat, L0 ≤ L → ∀ (V : List Nat), (∀ t ∈ V, t < N) →
      ∀ t1 ∈ V, ∀ t2 ∈ V, t1 ≠ t2 → cyclicWindow W L t1 ≠ cyclicWindow W L t2 := by
  intro L hL V hV t1 ht1 t2 ht2 hne hwin
  have hwin0 := cyclicWindow_take_eq_of_le W hL hwin
  have ht1N : t1 < W.length := hW ▸ hV t1 ht1; have ht2N : t2 < W.length := hW ▸ hV t2 ht2
  have hlt : cycComplexity W L0 < W.length := by
    rcases Nat.lt_or_gt_of_ne hne with h12 | h21
    · exact cycComplexity_lt_of_dup_s23 W L0 t1 t2 h12 ht2N hwin0
    · exact cycComplexity_lt_of_dup_s23 W L0 t2 t1 h21 ht1N hwin0.symm
  omega

private theorem parity_eq_of_decide_eq {a b : Nat} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (h : decide (a = 1) = decide (b = 1)) : a = b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all

/-- **Parametric Low-Valley Collision Ceiling (`low_valley_collision_ceiling`, Tier 1, `(c)`)**:
    On any primitive cycle `(N, x0)`, a distinct colliding pair `t1 ≠ t2` inside any low-valued
    subset `V` bounded by `B_min` forces `2 ^ L ≤ B_min`. -/
theorem low_valley_collision_ceiling (N x0 : Nat) (hN : 1 ≤ N) (hcyc : iterT N x0 = x0)
    (hprim : ∀ i j, i < j → j < N → iterT i x0 ≠ iterT j x0)
    (V : List Nat) (hV : ∀ t ∈ V, t < N) (B_min : Nat) (hB : ∀ t ∈ V, iterT t x0 ≤ B_min)
    (L : Nat) (_hL : 1 ≤ L) (hcol : ∃ t1 ∈ V, ∃ t2 ∈ V, t1 ≠ t2 ∧
      cyclicWindow (parityWord N x0) L t1 = cyclicWindow (parityWord N x0) L t2) :
    2 ^ L ≤ B_min := by
  let W := parityWord N x0; have hW_len : W.length = N := parityWord_length N x0
  obtain ⟨t1, ht1V, t2, ht2V, hne, hwin⟩ := hcol
  have ht1N : t1 < N := hV t1 ht1V; have ht2N : t2 < N := hV t2 ht2V
  apply Classical.byContradiction; intro hnot
  have hlt1 : iterT t1 x0 < 2 ^ L := Nat.lt_of_le_of_lt (hB t1 ht1V) (by omega)
  have hlt2 : iterT t2 x0 < 2 ^ L := Nat.lt_of_le_of_lt (hB t2 ht2V) (by omega)
  have hpar_cyc : ∀ t : Nat, parity t x0 = parity (t % N) x0 := fun t => by unfold parity; rw [iterT_mod_cyc_s21 hN hcyc t]
  have hpar_range : ∀ t : Nat, parity t x0 = 0 ∨ parity t x0 = 1 := fun t => by unfold parity; omega
  have hpar_win : ∀ j < L, parity (t1 + j) x0 = parity (t2 + j) x0 := fun j hj => by
    have hbit : (cyclicWindow W L t1)[j % (Nat.min L N)]? = (cyclicWindow W L t2)[j % (Nat.min L N)]? := by rw [hwin]
    let m := j % N; have hmN : m < N := Nat.mod_lt j hN
    have hmod_m : (t1 + m) % N = (t1 + j) % N := by dsimp [m]; rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _), ← Nat.add_mod]
    have hmod_m2 : (t2 + m) % N = (t2 + j) % N := by dsimp [m]; rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _), ← Nat.add_mod]
    by_cases hLN : L ≤ N
    · have hjN : j < N := Nat.lt_of_lt_of_le hj hLN
      simp only [Nat.min_def, hLN, ↓reduceIte, Nat.mod_eq_of_lt hj] at hbit
      have hget : ∀ t, (cyclicWindow W L t)[j]? = some (decide (parity (t + j) x0 = 1)) := fun t => by
        rw [List.getElem?_eq_getElem (by simp [cyclicWindow, List.length_take, rotL_length, hW_len, Nat.min_eq_left hLN]; exact hj)]
        congr 1; simp only [cyclicWindow, List.getElem_take]; rw [rotL_getElem t W j (by rw [rotL_length, hW_len]; exact hjN)]
        simp only [hW_len]; rw [parityWord_getElem_s21 N x0 ((t + j) % N) (Nat.mod_lt _ hN), ← hpar_cyc (t + j)]
      rw [hget t1, hget t2] at hbit; exact parity_eq_of_decide_eq (hpar_range _) (hpar_range _) (Option.some.inj hbit)
    · have hNL : N ≤ L := by omega
      have hnot_LN : ¬ L ≤ N := hLN; simp only [Nat.min_def, hnot_LN, ↓reduceIte] at hbit
      have hrot : ∀ t, cyclicWindow W L t = rotL t W := fun t => by unfold cyclicWindow; apply List.take_of_length_le; rw [rotL_length, hW_len]; exact hNL
      have hget : ∀ t, (cyclicWindow W L t)[m]? = some (decide (parity ((t + m) % N) x0 = 1)) := fun t => by
        rw [hrot t, List.getElem?_eq_getElem (by rw [rotL_length, hW_len]; exact hmN)]
        congr 1; rw [rotL_getElem t W m (by rw [rotL_length, hW_len]; exact hmN)]
        simpa [W, hW_len] using parityWord_getElem_s21 N x0 ((t + m) % N) (Nat.mod_lt _ hN)
      rw [hget t1, hget t2, hmod_m, hmod_m2, ← hpar_cyc (t1 + j), ← hpar_cyc (t2 + j)] at hbit
      exact parity_eq_of_decide_eq (hpar_range _) (hpar_range _) (Option.some.inj hbit)
  have heq := iterT_eq_of_parity_window_eq_s21 hlt1 hlt2 hpar_win
  rcases Nat.lt_or_gt_of_ne hne with h12 | h21
  · exact hprim t1 t2 h12 ht2N heq.symm
  · exact hprim t2 t1 h21 ht1N heq

private theorem mem_allBoolLists_length : ∀ (N : Nat) (W : List Bool), W ∈ allBoolLists N → W.length = N
  | 0, W, hW => by simp [allBoolLists] at hW; subst hW; rfl
  | N + 1, W, hW => by
    simp only [allBoolLists, List.mem_append, List.mem_map] at hW
    rcases hW with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ <;> simp [mem_allBoolLists_length N u hu]

/-- **Closure of `No-Go #32` at `N ≥ 98` (`nogo32_low_valley_closure_balanced`, Tier 1, `(c)`)**:
    Outside `badR` (fraction `≤ 1/(2N)` at `L_typ_star = 7 * ceilLog2 N`), no subset `V` collides at any `L ≥ L_typ_star`. -/
theorem nogo32_low_valley_closure_balanced (N : Nat) (hN : 98 ≤ N) :
    let L_typ_star := 7 * ceilLog2 N
    1 ≤ L_typ_star ∧ 2 * L_typ_star ≤ N ∧
    ∀ r : Nat, 1 ≤ r → r < N → 3 * Nat.max r (N - r) ≤ 2 * N →
      let badR := (allBoolLists N).filter fun W => decide (ones W = r ∧ cycComplexity W L_typ_star < N)
      badR.length * (2 * N) ≤ binCoeff N r ∧
      ∀ W ∈ allBoolLists N, ones W = r → W ∉ badR →
        ∀ L : Nat, L_typ_star ≤ L → ∀ (V : List Nat), (∀ t ∈ V, t < N) →
          ∀ t1 ∈ V, ∀ t2 ∈ V, t1 ≠ t2 → cyclicWindow W L t1 ≠ cyclicWindow W L t2 := by
  have hb := cde_typical_uniqueness_bounds.2 N hN; dsimp only at hb ⊢
  refine ⟨hb.1, hb.2.1, fun r hr1 hrN hbal => ⟨hb.2.2.2 r hr1 hrN hbal, fun W hW_mem hrW hnotbad L hL V hV t1 ht1 t2 ht2 hne => ?_⟩⟩
  have hlen : W.length = N := mem_allBoolLists_length N W hW_mem
  have hnot_lt : ¬ cycComplexity W (7 * ceilLog2 N) < N := fun hlt => hnotbad (List.mem_filter.mpr ⟨hW_mem, decide_eq_true ⟨hrW, hlt⟩⟩)
  have hle : cycComplexity W (7 * ceilLog2 N) ≤ N := by rw [← hlen]; exact cycComplexity_le_length W _
  exact no_collision_of_cycComplexity_eq W hlen (Nat.le_antisymm hle (by omega)) L hL V hV t1 ht1 t2 ht2 hne

private def fastPowFuel (a : Nat) : Nat → Nat → Nat
  | _, 0 => 1 | 0, _ => 1
  | fuel + 1, n => let h := fastPowFuel a fuel (n / 2); if n % 2 = 0 then h * h else a * h * h

private theorem fastPowFuel_eq (a : Nat) : ∀ (fuel n : Nat), n ≤ fuel → fastPowFuel a fuel n = a ^ n
  | _, 0, _ => by simp [fastPowFuel]
  | 0, _ + 1, h => by omega
  | fuel + 1, n + 1, h => by
    dsimp only [fastPowFuel]; rw [fastPowFuel_eq a fuel ((n + 1) / 2) (by omega)]
    by_cases he : (n + 1) % 2 = 0
    · simp only [he, ↓reduceIte, ← Nat.pow_add]; congr 1; omega
    · simp only [he, ↓reduceIte]
      have hp : a * a ^ ((n + 1) / 2) * a ^ ((n + 1) / 2) = a ^ ((n + 1) / 2 + (n + 1) / 2 + 1) := by
        rw [Nat.mul_assoc, ← Nat.pow_add, Nat.mul_comm, ← Nat.pow_succ]
      rw [hp]; congr 1; omega

private theorem wordC_rotL_succ (W : List Bool) (N r : Nat)
    (hW : W.length = N) (hr : ones W = r) (hN : 2 ≤ N) (h3lt2 : 3 ^ r < 2 ^ N) (s : Nat) :
    wordC (rotL (s + 1) W) =
      if W[s % N]'(by rw [hW]; exact Nat.mod_lt _ (by omega)) then (3 * wordC (rotL s W) + (2 ^ N - 3 ^ r)) / 2
      else wordC (rotL s W) / 2 := by
  let W0 := rotL s W
  have hW0_len : W0.length = N := by dsimp [W0]; rw [rotL_length, hW]
  have hW0_ones : ones W0 = r := by dsimp [W0]; rw [ones_rotL, hr]
  let u := W0.take 1; let v := W0.drop 1
  have hu_len : u.length = 1 := by dsimp [u]; rw [List.length_take, hW0_len]; exact Nat.min_eq_left (by omega)
  have hv_len : v.length = N - 1 := by dsimp [v]; rw [List.length_drop, hW0_len]
  have hW0_eq : u ++ v = W0 := List.take_append_drop 1 W0
  have hrot_eq : rotL 1 W0 = v ++ u := by unfold rotL; rw [if_neg (by rw [hW0_len]; omega), hW0_len, Nat.mod_eq_of_lt hN]
  have hrot_succ : rotL 1 W0 = rotL (s + 1) W := by dsimp [W0]; rw [rotL_add, Nat.add_comm s 1]
  have hones_uv : ones u + ones v = r := by rw [← ones_append, hW0_eq, hW0_ones]
  have hcW0 : wordC W0 = 3 ^ ones v * wordC u + 2 * wordC v := by rw [← hW0_eq, wordC_append, hu_len, Nat.pow_one]
  have hcR : wordC (rotL (s + 1) W) = 3 ^ ones u * wordC v + 2 ^ (N - 1) * wordC u := by
    rw [← hrot_succ, hrot_eq, wordC_append, hv_len]
  have hpow2 : 2 * 2 ^ (N - 1) = 2 ^ N := by
    have h1 : N = 1 + (N - 1) := by omega
    conv => rhs; rw [h1, Nat.pow_add, Nat.pow_one]
  have hpow3 : 3 ^ ones u * 3 ^ ones v = 3 ^ r := by rw [← Nat.pow_add, hones_uv]
  have hid : 2 * wordC (rotL (s + 1) W) = 3 ^ ones u * wordC W0 + (2 ^ N - 3 ^ r) * wordC u := by
    rw [hcR, hcW0, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc 2 (2 ^ (N - 1)), hpow2,
      ← Nat.mul_assoc (3 ^ ones u) (3 ^ ones v), hpow3,
      Nat.mul_left_comm (3 ^ ones u) 2 (wordC v), Nat.mul_sub_right_distrib]
    have hle : 3 ^ r * wordC u ≤ 2 ^ N * wordC u := Nat.mul_le_mul_right _ (Nat.le_of_lt h3lt2)
    omega
  have hb0 : u = [W[s % N]'(by rw [hW]; exact Nat.mod_lt _ (by omega))] := by
    have hu0 : u = [W0[0]'(by rw [hW0_len]; omega)] := by
      apply List.ext_getElem (by simp [hu_len]); intro i hi _; have hi0 : i = 0 := (by omega); subst hi0; simp [u]
    have hget0 : W0[0]'(by rw [hW0_len]; omega) = W[s % N]'(by rw [hW]; exact Nat.mod_lt _ (by omega)) := by
      dsimp [W0]; rw [rotL_getElem s W 0 (by rw [rotL_length, hW]; omega)]; simp [hW]
    rw [hu0, hget0]
  rw [hb0] at hid
  cases hb : W[s % N]'(by rw [hW]; exact Nat.mod_lt _ (by omega)) <;> rw [hb] at hid
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 : ones [false] = 0 := by decide
    have h2 : wordC [false] = 0 := by decide
    rw [h1, h2] at hid; change 2 * wordC (rotL (s + 1) W) = 1 * wordC (rotL s W) + (2 ^ N - 3 ^ r) * 0 at hid; omega
  · simp only [↓reduceIte]
    have h1 : ones [true] = 1 := by decide
    have h2 : wordC [true] = 1 := by decide
    rw [h1, h2] at hid; change 2 * wordC (rotL (s + 1) W) = 3 * wordC (rotL s W) + (2 ^ N - 3 ^ r) * 1 at hid; omega

private inductive BTree (α : Type _) | nil | leaf (x : α) | node (l r : BTree α)

private def buildBTree {α : Type _} (f : Nat → α) : Nat → Nat → Nat → BTree α
  | _, _, 0 => .nil | _, lo, 1 => .leaf (f lo) | 0, _, _ => .nil
  | fuel + 1, lo, len => let h := len / 2; .node (buildBTree f fuel lo h) (buildBTree f fuel (lo + h) (len - h))

private def btreeToList {α : Type _} : BTree α → List α
  | .nil => [] | .leaf x => [x] | .node l r => btreeToList l ++ btreeToList r

private theorem btreeToList_buildBTree {α : Type _} (f : Nat → α) :
    ∀ (fuel lo len : Nat), len ≤ 2 ^ fuel →
      btreeToList (buildBTree f fuel lo len) = (List.range len).map (fun i => f (lo + i))
  | _, lo, 0, _ => by simp [buildBTree, btreeToList]
  | _, lo, 1, _ => by rw [show List.range 1 = [0] from rfl]; simp [buildBTree, btreeToList]
  | 0, _, _ + 2, h => by simp at h
  | fuel + 1, lo, len + 2, h => by
    dsimp only [buildBTree, btreeToList]; let n := len + 2; let half := n / 2
    have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [btreeToList_buildBTree f fuel lo half (by dsimp [half, n]; omega),
      btreeToList_buildBTree f fuel (lo + half) (n - half) (by dsimp [half, n]; omega)]
    have hsum : half + (n - half) = n := by dsimp [half, n]; omega
    change _ = (List.range n).map (fun i => f (lo + i))
    rw [← hsum, List.range_add, List.map_append, List.map_map, show half + (n - half) - half = n - half by omega]
    congr 1; apply List.map_congr_left; intro i _; dsimp [Function.comp]; rw [Nat.add_assoc]

private def treeWC : BTree Bool → Nat × Nat × Nat
  | .nil => (0, 1, 1) | .leaf b => if b then (1, 2, 3) else (0, 2, 1)
  | .node l r => let (wl, p2l, p3l) := treeWC l; let (wr, p2r, p3r) := treeWC r; (p3r * wl + p2l * wr, p2l * p2r, p3l * p3r)

private theorem treeWC_spec : ∀ tr : BTree Bool,
    treeWC tr = (wordC (btreeToList tr), 2 ^ (btreeToList tr).length, 3 ^ ones (btreeToList tr))
  | .nil => by simp [treeWC, btreeToList, wordC, wordCAux, ones]
  | .leaf b => by cases b <;> decide
  | .node l r => by simp only [treeWC, treeWC_spec l, treeWC_spec r, btreeToList, wordC_append, ones_append, List.length_append, Nat.pow_add]


private def stepTree (D : Nat) : Nat → BTree Bool → Nat × BTree Nat
  | c, .nil => (c, .nil) | c, .leaf b => (if b then (3 * c + D) / 2 else c / 2, .leaf c)
  | c, .node l r => let (c1, l') := stepTree D c l; let (c2, r') := stepTree D c1 r; (c2, .node l' r')

private def treeMinMax (d : Nat) : BTree Nat → Nat × Nat
  | .nil => (d, d) | .leaf x => (x, x)
  | .node l r => let (l0, l1) := treeMinMax d l; let (r0, r1) := treeMinMax d r; (Nat.min l0 r0, Nat.max l1 r1)

private def treeAll {α : Type _} (p : α → Bool) : BTree α → Bool
  | .nil => true | .leaf x => p x | .node l r => treeAll p l && treeAll p r

private theorem treeMinMax_spec (d : Nat) : ∀ tr : BTree Nat,
    let (mn, mx) := treeMinMax d tr; (mn = d ∨ mn ∈ btreeToList tr) ∧ ∀ x ∈ btreeToList tr, mn ≤ x ∧ x ≤ mx
  | .nil => ⟨Or.inl rfl, fun _ h => absurd h (List.not_mem_nil _)⟩
  | .leaf x => ⟨Or.inr (List.mem_singleton.mpr rfl), fun y hy => by simp [treeMinMax, btreeToList] at hy ⊢; omega⟩
  | .node l r => by
    have ihl := treeMinMax_spec d l; have ihr := treeMinMax_spec d r
    dsimp only [treeMinMax, btreeToList] at ihl ihr ⊢
    by_cases hmn : (treeMinMax d l).1 ≤ (treeMinMax d r).1 <;>
      by_cases hmx : (treeMinMax d l).2 ≤ (treeMinMax d r).2 <;>
      simp only [Nat.min_def, Nat.max_def, hmn, hmx, ↓reduceIte]
    · refine ⟨ihl.1.elim Or.inl (fun h => Or.inr (List.mem_append_left _ h)), fun x hx => ?_⟩
      rcases List.mem_append.mp hx with hxl | hxr
      · exact ⟨(ihl.2 x hxl).1, Nat.le_trans (ihl.2 x hxl).2 hmx⟩
      · exact ⟨Nat.le_trans hmn (ihr.2 x hxr).1, (ihr.2 x hxr).2⟩
    · refine ⟨ihl.1.elim Or.inl (fun h => Or.inr (List.mem_append_left _ h)), fun x hx => ?_⟩
      rcases List.mem_append.mp hx with hxl | hxr
      · exact ihl.2 x hxl
      · exact ⟨Nat.le_trans hmn (ihr.2 x hxr).1, Nat.le_trans (ihr.2 x hxr).2 (Nat.le_of_not_ge hmx)⟩
    · refine ⟨ihr.1.elim Or.inl (fun h => Or.inr (List.mem_append_right _ h)), fun x hx => ?_⟩
      rcases List.mem_append.mp hx with hxl | hxr
      · exact ⟨Nat.le_trans (Nat.le_of_not_ge hmn) (ihl.2 x hxl).1, Nat.le_trans (ihl.2 x hxl).2 hmx⟩
      · exact ihr.2 x hxr
    · refine ⟨ihr.1.elim Or.inl (fun h => Or.inr (List.mem_append_right _ h)), fun x hx => ?_⟩
      rcases List.mem_append.mp hx with hxl | hxr
      · exact ⟨Nat.le_trans (Nat.le_of_not_ge hmn) (ihl.2 x hxl).1, (ihl.2 x hxl).2⟩
      · exact ⟨(ihr.2 x hxr).1, Nat.le_trans (ihr.2 x hxr).2 (Nat.le_of_not_ge hmx)⟩

private theorem treeAll_iff {α : Type _} (p : α → Bool) :
    ∀ tr : BTree α, treeAll p tr = true ↔ ∀ x ∈ btreeToList tr, p x = true
  | .nil => by simp [treeAll, btreeToList] | .leaf x => by simp [treeAll, btreeToList]
  | .node l r => by
    simp only [treeAll, btreeToList, Bool.and_eq_true, List.mem_append, treeAll_iff p l, treeAll_iff p r]
    exact ⟨fun ⟨hl, hr⟩ x hx => hx.elim (hl x) (hr x), fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩⟩

private theorem stepTree_sound (W : List Bool) (N r : Nat) (hW : W.length = N) (hr : ones W = r) (hN : 2 ≤ N) (h3lt2 : 3 ^ r < 2 ^ N) :
    ∀ (tr : BTree Bool) (s0 c : Nat), c = wordC (rotL s0 W) →
      (∀ j (hj : j < (btreeToList tr).length), (btreeToList tr)[j] = W[(s0 + j) % N]'(by rw [hW]; exact Nat.mod_lt _ (by omega))) →
      (stepTree (2 ^ N - 3 ^ r) c tr).1 = wordC (rotL (s0 + (btreeToList tr).length) W) ∧
      (∀ x ∈ btreeToList (stepTree (2 ^ N - 3 ^ r) c tr).2, ∃ j < (btreeToList tr).length, x = wordC (rotL (s0 + j) W)) ∧
      (∀ j < (btreeToList tr).length, wordC (rotL (s0 + j) W) ∈ btreeToList (stepTree (2 ^ N - 3 ^ r) c tr).2)
  | .nil, _, _, hc, _ => ⟨by simpa [stepTree, btreeToList] using hc, fun _ h => absurd h (by simp [stepTree, btreeToList]), fun _ h => by simp [btreeToList] at h⟩
  | .leaf b, s0, c, hc, hb => by
    have hb0 : b = W[s0 % N]'(by rw [hW]; exact Nat.mod_lt _ (by omega)) := by simpa [btreeToList] using hb 0 (by simp [btreeToList])
    have hstep := wordC_rotL_succ W N r hW hr hN h3lt2 s0; rw [← hb0, ← hc] at hstep
    refine ⟨by simpa [stepTree, btreeToList] using hstep.symm, fun x hx => by simp [stepTree, btreeToList] at hx; exact ⟨0, by simp [btreeToList], hx ▸ hc⟩,
      fun j hj => by have hj0 : j = 0 := (by simp [btreeToList] at hj; omega); subst hj0; simp [stepTree, btreeToList, hc]⟩
  | .node l r_tr, s0, c, hc, hlr => by
    let lenL := (btreeToList l).length
    have hl_match : ∀ j (hj : j < lenL), (btreeToList l)[j] = W[(s0 + j) % N]'(by rw [hW]; exact Nat.mod_lt _ (by omega)) := fun j hj => by
      have h := hlr j (by simp [btreeToList, lenL]; omega); simp only [btreeToList, List.getElem_append_left hj] at h; exact h
    have ihl := stepTree_sound W N r hW hr hN h3lt2 l s0 c hc hl_match
    have hr_match : ∀ j (hj : j < (btreeToList r_tr).length),
        (btreeToList r_tr)[j] = W[(s0 + lenL + j) % N]'(by rw [hW]; exact Nat.mod_lt _ (by omega)) := fun j hj => by
      have h := hlr (lenL + j) (by simp [btreeToList, lenL]; omega); simp only [btreeToList] at h
      rw [List.getElem_append_right (by omega : lenL ≤ lenL + j)] at h; simpa [lenL, Nat.add_sub_cancel_left, Nat.add_assoc] using h
    have ihr := stepTree_sound W N r hW hr hN h3lt2 r_tr (s0 + lenL) (stepTree (2 ^ N - 3 ^ r) c l).1 ihl.1 hr_match
    dsimp only [stepTree, btreeToList]
    refine ⟨by rw [List.length_append, ihr.1]; congr 2; omega, fun x hx => ?_, fun j hj => ?_⟩
    · rcases List.mem_append.mp hx with hxl | hxr
      · obtain ⟨j, hj, hxj⟩ := ihl.2.1 x hxl; exact ⟨j, by simp only [List.length_append]; omega, hxj⟩
      · obtain ⟨j, hj, hxj⟩ := ihr.2.1 x hxr; exact ⟨lenL + j, by simp only [List.length_append, lenL]; omega, by rw [hxj, Nat.add_assoc]⟩
    · rw [List.length_append] at hj; by_cases hjl : j < lenL
      · exact List.mem_append_left _ (ihl.2.2 j hjl)
      · have hmem := ihr.2.2 (j - lenL) (by dsimp [lenL] at hjl ⊢; omega)
        rw [show s0 + lenL + (j - lenL) = s0 + j by omega] at hmem; exact List.mem_append_right _ hmem

/-- Low-valley subset `V_low(M) = {t < N : C_t ≤ M * min_s C_s}`. -/
def Vlow (W : List Bool) (M : Nat) : List Nat :=
  (List.range W.length).filter fun t =>
    decide (∀ s ∈ List.range W.length, wordC (rotL t W) ≤ M * wordC (rotL s W))

private theorem mem_Vlow_of_all {W : List Bool} {M t : Nat} (ht : t < W.length)
    (hall : ∀ s < W.length, wordC (rotL t W) ≤ M * wordC (rotL s W)) : t ∈ Vlow W M :=
  List.mem_filter.mpr ⟨List.mem_range.mpr ht, decide_eq_true (fun s hs => hall s (List.mem_range.mp hs))⟩

private def btreeVlowBool (f : Nat → Bool) (N M D q : Nat) : Bool :=
  let tr := buildBTree f 10 0 N
  let c0 := (treeWC tr).1
  let trOut := (stepTree D c0 tr).2
  let (mn, mx) := treeMinMax c0 trOut
  decide (mx ≤ M * mn) && decide (c0 % q ≠ 0)

private def btreeWinBool (f : Nat → Bool) (N L t1 t2 : Nat) : Bool :=
  treeAll id (buildBTree (fun i => f ((t1 + i) % N) == f ((t2 + i) % N)) 10 0 L)

private theorem btree_vlow_sound (W : List Bool) (N r M : Nat) (f : Nat → Bool)
    (hW : W = (List.range N).map f) (hr : ones W = r) (hN : 2 ≤ N)
    (hN_le : N ≤ 2 ^ 10) (h3lt2 : 3 ^ r < 2 ^ N) (D : Nat) (hD : D = 2 ^ N - 3 ^ r) (q : Nat)
    (hall : btreeVlowBool f N M D q = true) :
    (∀ t < N, t ∈ Vlow W M) ∧ wordC W % q ≠ 0 := by
  let tr := buildBTree f 10 0 N
  have htr : btreeToList tr = W := by rw [btreeToList_buildBTree f 10 0 N hN_le, hW]; simp
  have hlen : W.length = N := by rw [hW, List.length_map, List.length_range]
  have hc0 : (treeWC tr).1 = wordC (rotL 0 W) := by rw [treeWC_spec, htr, rotL_zero]
  have hmatch : ∀ j (hj : j < (btreeToList tr).length),
      (btreeToList tr)[j] = W[(0 + j) % N]'(by rw [hlen]; exact Nat.mod_lt _ (by omega)) := fun j hj => by
    have hjN : j < N := by rw [htr, hlen] at hj; exact hj
    simp only [Nat.zero_add, Nat.mod_eq_of_lt hjN, htr]
  have hs := stepTree_sound W N r hlen hr hN h3lt2 tr 0 (treeWC tr).1 hc0 hmatch; rw [← hD] at hs
  let trOut := (stepTree D (treeWC tr).1 tr).2
  have hmm := treeMinMax_spec (treeWC tr).1 trOut
  dsimp only [btreeVlowBool] at hall
  have hall_and := Bool.and_eq_true_iff.mp hall
  have hmx_le : (treeMinMax (treeWC tr).1 trOut).2 ≤ M * (treeMinMax (treeWC tr).1 trOut).1 :=
    of_decide_eq_true hall_and.1
  have hmod_q : (treeWC tr).1 % q ≠ 0 := of_decide_eq_true hall_and.2
  have hwc_q : wordC W % q ≠ 0 := by simpa [hc0, rotL_zero] using hmod_q
  have hall_le : ∀ x ∈ btreeToList trOut, x ≤ M * (treeMinMax (treeWC tr).1 trOut).1 := fun x hx =>
    Nat.le_trans (hmm.2 x hx).2 hmx_le
  have hmin_le : ∀ s < N, (treeMinMax (treeWC tr).1 trOut).1 ≤ wordC (rotL s W) := fun s hsN => by
    rcases Nat.eq_zero_or_pos s with rfl | _
    · rcases hmm.1 with h0 | _
      · rw [h0, hc0]; exact Nat.le_refl _
      · exact (hmm.2 (wordC (rotL 0 W)) (by simpa [Nat.zero_add] using hs.2.2 0 (by rw [htr, hlen]; omega))).1
    · exact (hmm.2 (wordC (rotL s W)) (by simpa [Nat.zero_add] using hs.2.2 s (by rw [htr, hlen]; exact hsN))).1
  refine ⟨fun t ht => mem_Vlow_of_all (by rw [hlen]; exact ht) (fun s hsN => ?_), hwc_q⟩
  rw [hlen] at hsN
  have hCt := hall_le (wordC (rotL t W)) (by simpa [Nat.zero_add] using hs.2.2 t (by rw [htr, hlen]; exact ht))
  exact Nat.le_trans hCt (Nat.mul_le_mul_left M (hmin_le s hsN))

private theorem btree_cyclicWindow_eq (W : List Bool) (N L t1 t2 : Nat) (f : Nat → Bool)
    (hW : W = (List.range N).map f) (_hN : 1 ≤ N) (hLN : L ≤ N) (hL_le : L ≤ 2 ^ 10)
    (hall : btreeWinBool f N L t1 t2 = true) :
    cyclicWindow W L t1 = cyclicWindow W L t2 := by
  have hlen : W.length = N := by rw [hW, List.length_map, List.length_range]
  have hlen_w : ∀ t, (cyclicWindow W L t).length = L := fun t => by
    simp [cyclicWindow, List.length_take, rotL_length, hlen, Nat.min_eq_left hLN]
  apply List.ext_getElem (by rw [hlen_w, hlen_w])
  intro i hi _
  have hiL : i < L := by rw [hlen_w] at hi; exact hi
  have hiN : i < N := Nat.lt_of_lt_of_le hiL hLN
  have hmem : (f ((t1 + i) % N) == f ((t2 + i) % N)) ∈
      btreeToList (buildBTree (fun i => f ((t1 + i) % N) == f ((t2 + i) % N)) 10 0 L) := by
    rw [btreeToList_buildBTree _ 10 0 L hL_le]
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr hiL, by simp⟩
  have heq_bit : f ((t1 + i) % N) = f ((t2 + i) % N) :=
    beq_iff_eq.mp ((treeAll_iff id _).mp hall _ hmem)
  simp only [cyclicWindow, List.getElem_take]
  rw [rotL_getElem t1 W i (by rw [rotL_length, hlen]; exact hiN),
      rotL_getElem t2 W i (by rw [rotL_length, hlen]; exact hiN)]
  simpa [hW, hlen] using heq_bit

/-- Word-level signed walk value `A[t] = t * r - N * o_t`. -/
def walkVal (W : List Bool) (t : Nat) : Int :=
  (t * ones W : Int) - (W.length * ones (W.take t) : Int)

/-- Walk-valley subset `V_walk(K) = {t < N : max_s A[s] - A[t] ≤ K * N}`. -/
def Vwalk (W : List Bool) (K : Nat) : List Nat :=
  (List.range W.length).filter fun t =>
    decide (∀ s ∈ List.range W.length, walkVal W s - walkVal W t ≤ ((K * W.length : Nat) : Int))

private theorem ones_drop_take_add (W : List Bool) {t1 t2 : Nat} (ht12 : t1 ≤ t2) :
    ones (W.take t1) + ones ((W.drop t1).take (t2 - t1)) = ones (W.take t2) := by
  rw [← ones_append, ← List.drop_take]
  have h1 : (W.take t2).take t1 = W.take t1 := by rw [List.take_take, Nat.min_eq_left ht12]
  conv => rhs; rw [← List.take_append_drop t1 (W.take t2), h1]

private theorem mem_vwalk_of_deficitMinus_le (W : List Bool) (hW : 1 ≤ W.length)
    (hd : deficitMinus W ≤ 2) {t : Nat} (ht : t < W.length) : t ∈ Vwalk W 2 := by
  refine List.mem_filter.mpr ⟨List.mem_range.mpr ht, decide_eq_true fun s hs => ?_⟩
  have hsN : s < W.length := List.mem_range.mp hs; dsimp [walkVal]
  rcases Nat.le_total t s with hts | hst
  · have hsp := deficitMinus_spec W hW t ht (s - t) (by omega)
    have hrot_take : (rotL t W).take (s - t) = (W.drop t).take (s - t) := by
      unfold rotL; rw [if_neg (by omega), Nat.mod_eq_of_lt ht]
      exact List.take_append_of_le_length (by rw [List.length_drop]; omega)
    have hones := ones_drop_take_add W hts; rw [← hrot_take] at hones
    have h1 : (s - t) * ones W ≤ W.length * (ones (W.take s) - ones (W.take t) + 2) := by
      rw [← show ones ((rotL t W).take (s - t)) = ones (W.take s) - ones (W.take t) by omega]
      exact Nat.le_trans hsp (Nat.mul_le_mul_left _ (by omega))
    have h2 : ones (W.take t) ≤ ones (W.take s) := by omega
    rw [Nat.mul_sub_right_distrib, Nat.mul_add, Nat.mul_sub_left_distrib] at h1
    have hle_sw : t * ones W ≤ s * ones W := Nat.mul_le_mul_right _ hts
    have hle_ow : W.length * ones (W.take t) ≤ W.length * ones (W.take s) := Nat.mul_le_mul_left _ h2
    omega
  · have hsp := deficitMinus_spec W hW t ht (W.length - (t - s)) (by omega)
    have hrot_take : (rotL t W).take (W.length - (t - s)) = W.drop t ++ W.take s := by
      unfold rotL; rw [if_neg (by omega), Nat.mod_eq_of_lt ht]
      have hlen : (W.drop t).length = W.length - t := List.length_drop _ _
      rw [show W.length - (t - s) = (W.drop t).length + s by omega, List.take_append]
      simp only [List.take_of_length_le (Nat.le_add_right _ s), Nat.add_sub_cancel_left, List.take_take,
        show min s t = s by omega]
    have hones_full : ones (W.take t) + ones (W.drop t) = ones W := by rw [← ones_append, List.take_append_drop]
    have hones : ones ((rotL t W).take (W.length - (t - s))) = ones W - ones (W.take t) + ones (W.take s) := by
      rw [hrot_take, ones_append]; omega
    rw [hones] at hsp
    have hle1 : (W.length - (t - s)) * ones W ≤ W.length * (ones W - ones (W.take t) + ones (W.take s) + 2) :=
      Nat.le_trans hsp (Nat.mul_le_mul_left _ (by omega))
    have hle_otN : W.length * ones (W.take t) ≤ W.length * ones W :=
      Nat.mul_le_mul_left _ (by rw [← hones_full]; exact Nat.le_add_right _ _)
    have hle_ts : (t - s) * ones W ≤ W.length * ones W := Nat.mul_le_mul_right _ (by omega)
    have hle_st_w : s * ones W ≤ t * ones W := Nat.mul_le_mul_right _ hst
    rw [Nat.mul_sub_right_distrib, Nat.mul_add, Nat.mul_add, Nat.mul_sub_left_distrib,
      Nat.mul_sub_right_distrib] at hle1; omega

private def dStarBit (N r j : Nat) : Bool := decide ((j * r + N - 1) / N < ((j + 1) * r + N - 1) / N)

private def w2Bit (j : Nat) : Bool := if j == 152 then true else dStarBit 300 188 j

private theorem w2Bit_eq : (dStar 300 188).set 152 true = (List.range 300).map w2Bit := by
  apply List.ext_getElem (by simp [dStar_length]); intro j hj _
  have hj300 : j < 300 := by simp [dStar_length] at hj; exact hj
  rw [List.getElem_map, List.getElem_range]
  by_cases hj152 : j = 152
  · subst hj152; simp [List.getElem_set_self, dStar_length, w2Bit]
  · rw [List.getElem_set_ne (fun h => hj152 h.symm)]; unfold dStar w2Bit dStarBit
    simp [beq_false_of_ne hj152, List.getElem_map, List.getElem_range]

private def p7Bit (k : Nat) : Bool := let m := k % 7; m == 0 || m == 1 || m == 3

private def psPos (k : Nat) : Nat := ((k + 1) * 1000 + 370) / 371 - 2

private def w3Bit (j : Nat) : Bool :=
  let k0 := j * 371 / 1000
  if p7Bit k0 && (j == psPos k0 || j == psPos k0 + 1) then j == psPos k0 + 1 else dStarBit 1000 629 j

private theorem phiLookup_none_of_all_ne (j : Nat) :
    ∀ (ps : List Nat) (e : List Bool), (∀ k (hk : k < ps.length), ps[k] ≠ j ∧ ps[k] + 1 ≠ j) →
      phiLookup ps e j = none
  | [], _, _ => by cases ‹List Bool› <;> rfl | _ :: _, [], _ => rfl
  | p :: ps, b :: bs, h => by
    have h0 := h 0 (Nat.succ_pos _)
    have ih := phiLookup_none_of_all_ne j ps bs fun k hk => h (k + 1) (Nat.succ_lt_succ hk)
    simp only [phiLookup]; cases b
    · exact ih
    · simp only [List.getElem_cons_zero] at h0
      simp only [↓reduceIte, beq_false_of_ne h0.1.symm, beq_false_of_ne h0.2.symm, Bool.false_eq_true, ih]

private theorem phiLookup_unique_idx (j : Nat) :
    ∀ (m : Nat) (ps : List Nat) (e : List Bool) (hps : ps.length = m) (he : e.length = m) (k0 : Nat),
      (∀ k (hk : k < m), k ≠ k0 → ps[k]'(by rw [hps]; exact hk) ≠ j ∧ ps[k]'(by rw [hps]; exact hk) + 1 ≠ j) →
      phiLookup ps e j =
        if hk0 : k0 < m then
          if e[k0]'(by rw [he]; exact hk0) then
            if j == ps[k0]'(by rw [hps]; exact hk0) then some false
            else if j == ps[k0]'(by rw [hps]; exact hk0) + 1 then some true else none
          else none
        else none
  | 0, [], [], _, _, _, _ => rfl | 0, _ :: _, [], hps, _, _, _ => by simp at hps
  | 0, [], _ :: _, _, he, _, _ => by simp at he | 0, _ :: _, _ :: _, hps, _, _, _ => by simp at hps
  | m + 1, ps, e, hps, he, k0, huniq => by
    cases ps with | nil => simp at hps | cons p ps =>
      cases e with | nil => simp at he | cons b bs =>
        have hps' : ps.length = m := by simp at hps; exact hps
        have he' : bs.length = m := by simp at he; exact he
        cases k0 with
        | zero =>
          have hnone := phiLookup_none_of_all_ne j ps bs fun k hk => by
            simpa [hps'] using huniq (k + 1) (by rw [hps'] at hk; exact Nat.succ_lt_succ hk) (Nat.succ_ne_zero k)
          simp only [phiLookup, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]; cases b <;> simp [hnone]
        | succ k' =>
          have h0 := huniq 0 (Nat.succ_pos _) (Nat.zero_ne_add_one k'); simp only [List.getElem_cons_zero] at h0
          have ih := phiLookup_unique_idx j m ps bs hps' he' k' fun k hk hne => by
            simpa using huniq (k + 1) (Nat.succ_lt_succ hk) (fun h => hne (Nat.succ.inj h))
          simp only [phiLookup, beq_false_of_ne h0.1.symm, beq_false_of_ne h0.2.symm, ↓reduceIte]
          cases b <;> simpa [Nat.succ_lt_succ_iff] using ih

private theorem repeatWord_p7_getElem :
    ∀ (q k : Nat) (hk : k < q * 7), (repeatWord q P7Block)[k]'(by rw [repeatWord_length_s21]; exact hk) = p7Bit k
  | 0, _, hk => by simp at hk
  | q + 1, k, hk => by
    dsimp [repeatWord]
    by_cases hk7 : k < 7
    · rw [List.getElem_append_left (by simp [P7Block]; exact hk7)]
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · have hlen7 : P7Block.length = 7 := rfl
      rw [List.getElem_append_right (by rw [hlen7]; omega)]; simp only [hlen7]
      rw [repeatWord_p7_getElem q (k - 7) (by rw [Nat.succ_mul] at hk; omega)]
      have hm : (k - 7) % 7 = k % 7 := by conv => rhs; rw [show k = (k - 7) + 1 * 7 by omega, Nat.add_mul_mod_self_right]
      simp [p7Bit, hm]

private theorem w3Bit_eq : phiFamilyA 1000 629 (eP7 371) = (List.range 1000).map w3Bit := by
  apply List.ext_getElem (by simp [phiFamilyA_length]); intro j hj _
  have hj1000 : j < 1000 := by simp [phiFamilyA_length] at hj; exact hj
  unfold phiFamilyA; rw [List.getElem_map, List.getElem_range, List.getElem_map, List.getElem_range]
  have hps_def : tenPositions 1000 629 = (List.range 371).map psPos := by unfold tenPositions; simp [psPos]
  have hps_len : (tenPositions 1000 629).length = 371 := by rw [hps_def, List.length_map, List.length_range]
  have he_len : (eP7 371).length = 371 := eP7_length 371
  let k0 := j * 371 / 1000; have hk0_lt : k0 < 371 := by dsimp [k0]; omega
  have huniq : ∀ k (hk : k < 371), k ≠ k0 →
      (tenPositions 1000 629)[k]'(by rw [hps_len]; exact hk) ≠ j ∧
      (tenPositions 1000 629)[k]'(by rw [hps_len]; exact hk) + 1 ≠ j := fun k hk hne => by
    rw [show (tenPositions 1000 629)[k]'(by rw [hps_len]; exact hk) = psPos k by simp [hps_def]]
    have hdm := Nat.div_add_mod (j * 371) 1000; have hrem : j * 371 % 1000 < 1000 := Nat.mod_lt _ (by decide)
    have hdm_p := Nat.div_add_mod ((k + 1) * 1000 + 370) 371
    have hrem_p : ((k + 1) * 1000 + 370) % 371 < 371 := Nat.mod_lt _ (by decide)
    have hp_ge : 3 ≤ ((k + 1) * 1000 + 370) / 371 := by have h3 : 3 * 371 ≤ (k + 1) * 1000 + 370 := (by omega); omega
    constructor <;> intro heq <;> dsimp [psPos] at heq <;> omega
  rw [phiLookup_unique_idx j 371 (tenPositions 1000 629) (eP7 371) hps_len he_len k0 huniq]
  simp only [hk0_lt, ↓reduceDIte]
  have hek0 : (eP7 371)[k0]'(by rw [he_len]; exact hk0_lt) = p7Bit k0 := by
    have : eP7 371 = repeatWord 53 P7Block := by unfold eP7; simp
    simpa [this] using repeatWord_p7_getElem 53 k0 (by omega)
  have hpsk0 : (tenPositions 1000 629)[k0]'(by rw [hps_len]; exact hk0_lt) = psPos k0 := by simp [hps_def]
  have hd_get : (dStar 1000 629)[j]?.getD false = dStarBit 1000 629 j := by unfold dStar dStarBit; simp [hj1000]
  rw [hek0, hpsk0, hd_get]; unfold w3Bit
  have hdm_p := Nat.div_add_mod ((k0 + 1) * 1000 + 370) 371
  have hrem_p : ((k0 + 1) * 1000 + 370) % 371 < 371 := Nat.mod_lt _ (by decide)
  have hps_inv0 : psPos k0 * 371 / 1000 = k0 := by dsimp [psPos]; omega
  have hps_inv1 : (psPos k0 + 1) * 371 / 1000 = k0 := by dsimp [psPos]; omega
  cases hp : p7Bit k0
  · simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.getD_none, Bool.false_and]
  · simp only [hp, ↓reduceIte, Bool.true_and]
    by_cases h1 : j = psPos k0
    · rw [h1]; simp [hps_inv0, beq_self_eq_true _, beq_false_of_ne (by omega : psPos k0 ≠ psPos k0 + 1)]
    · by_cases h2 : j = psPos k0 + 1
      · rw [h2]; simp [hps_inv1, beq_self_eq_true _, beq_false_of_ne (by omega : psPos k0 + 1 ≠ psPos k0)]
      · simp only [beq_false_of_ne h1, beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte, Option.getD_none]; rfl

private theorem powMod_dvd_sub {a e1 b e2 m : Nat} (hm : 0 < m) (hle : b ^ e2 ≤ a ^ e1)
    (heq : powMod a e1 m = powMod b e2 m) : m ∣ a ^ e1 - b ^ e2 := by
  rw [powMod_eq, powMod_eq] at heq
  have h1 := Nat.div_add_mod (a ^ e1) m; have h2 := Nat.div_add_mod (b ^ e2) m; have hrm := Nat.mod_lt (a ^ e1) hm
  have hle_q : b ^ e2 / m ≤ a ^ e1 / m := Classical.byContradiction fun hgt => by
    have hmul : m * (a ^ e1 / m + 1) ≤ m * (b ^ e2 / m) := Nat.mul_le_mul_left m (by omega)
    rw [Nat.mul_add, Nat.mul_one] at hmul; omega
  refine ⟨a ^ e1 / m - b ^ e2 / m, ?_⟩; rw [Nat.mul_sub_left_distrib]; omega

private theorem w3VlowOk :
    btreeVlowBool w3Bit 1000 16 (fastPowFuel 2 1000 1000 - fastPowFuel 3 629 629) 59 = true := by decide

private theorem w2VlowOk :
    btreeVlowBool w2Bit 300 16 (fastPowFuel 2 300 300 - fastPowFuel 3 189 189) 13 = true := by decide

private theorem w2WinOk : btreeWinBool w2Bit 300 224 153 228 = true := by decide

private theorem w3WinOk : btreeWinBool w3Bit 1000 199 187 470 = true := by decide

private def W1_lit : List Bool :=
  [true, true, false, true, false, true, true, false, true, false, true, true, false, true, false,
   true, true, true, false, false, true,
   true, true, false, true, false, true, true, false, true, false, true, true, false, true, false]

private def f1Bit (j : Nat) : Bool := W1_lit.getD j false

private theorem W1_eq_lit :
    dStar 15 9 ++ [true, true, true, false, false, true] ++ dStar 15 9 = W1_lit := by decide

private theorem w1VlowOk : btreeVlowBool f1Bit 36 16 (2 ^ 36 - 3 ^ 22) 2 = true := by decide

private theorem q1_nogo36_witness :
    let W1 := dStar 15 9 ++ [true, true, true, false, false, true] ++ dStar 15 9
    ¬ ((2 ^ 36 - 3 ^ 22) ∣ wordC W1) ∧ 11 ∣ (2 ^ 36 - 3 ^ 22) ∧ (∀ s : Nat, 11 ∣ wordC (rotL s W1)) ∧
    (0 ∈ Vlow W1 16 ∧ 5 ∈ Vlow W1 16 ∧ 0 ∈ Vwalk W1 2 ∧ 5 ∈ Vwalk W1 2 ∧
      cyclicWindow W1 8 0 = cyclicWindow W1 8 5 ∧ cycComplexity W1 8 < 36) ∧
    (21 ∈ Vlow W1 16 ∧ 26 ∈ Vlow W1 16 ∧ 21 ∈ Vwalk W1 2 ∧ 26 ∈ Vwalk W1 2 ∧
      cyclicWindow W1 27 21 = cyclicWindow W1 27 26 ∧ cycComplexity W1 27 < 36) := by
  intro W1; have hq1 := cde_rational_Z2_witnesses.1
  have hrot11 : ∀ s : Nat, 11 ∣ wordC (rotL s W1) := dvd_rotL_of_dvd_D_and_wordC W1 36 22 11
    hq1.2.2.2.1 hq1.2.2.2.2.1 (by decide) (by decide) hq1.1.1 hq1.2.1 (by simpa [rotL_zero] using hq1.2.2.1 0 (by decide))
  have hvlow1 : ∀ t < 36, t ∈ Vlow W1 16 := (btree_vlow_sound W1 36 22 16 f1Bit (by dsimp [W1]; rw [W1_eq_lit]; rfl)
    hq1.2.2.2.2.1 (by decide) (by decide) hq1.1.1 (2 ^ 36 - 3 ^ 22) rfl 2 w1VlowOk).1
  have hvw : ∀ t, t < 36 → t ∈ Vwalk W1 2 := fun t ht =>
    mem_vwalk_of_deficitMinus_le W1 (by rw [hq1.2.2.2.1]; decide) hq1.2.2.2.2.2.1 (by rw [hq1.2.2.2.1]; exact ht)
  have hndvd : ¬ ((2 ^ 36 - 3 ^ 22) ∣ wordC W1) := by dsimp [W1]; rw [W1_eq_lit]; decide
  have hcw8 : cyclicWindow W1 8 0 = cyclicWindow W1 8 5 := by dsimp [W1]; rw [W1_eq_lit]; decide
  have hcw27 : cyclicWindow W1 27 21 = cyclicWindow W1 27 26 := by dsimp [W1]; rw [W1_eq_lit]; decide
  refine ⟨hndvd, hq1.2.1, hrot11,
    ⟨hvlow1 0 (by decide), hvlow1 5 (by decide), hvw 0 (by decide), hvw 5 (by decide), hcw8, hq1.2.2.2.2.2.2.1⟩,
    ⟨hvlow1 21 (by decide), hvlow1 26 (by decide), hvw 21 (by decide), hvw 26 (by decide), hcw27, hq1.2.2.2.2.2.2.2.2⟩⟩

private theorem q2_nogo36_witness :
    let W2 := (dStar 300 188).set 152 true
    ¬ ((2 ^ 300 - 3 ^ 189) ∣ wordC W2) ∧
    153 ∈ Vlow W2 16 ∧ 228 ∈ Vlow W2 16 ∧ 153 ∈ Vwalk W2 2 ∧ 228 ∈ Vwalk W2 2 ∧
    cyclicWindow W2 224 153 = cyclicWindow W2 224 228 ∧ cycComplexity W2 224 < 300 := by
  intro W2; have hq2 := cde_rational_Z2_witnesses.2.1
  have hd13 : 13 ∣ (2 ^ 300 - 3 ^ 189) := @powMod_dvd_sub 2 300 3 189 13 (Nat.succ_pos 12) (Nat.le_of_lt hq2.1.1) rfl
  have hD2 : fastPowFuel 2 300 300 - fastPowFuel 3 189 189 = 2 ^ 300 - 3 ^ 189 := by
    rw [fastPowFuel_eq 2 300 300 (Nat.le_refl _), fastPowFuel_eq 3 189 189 (Nat.le_refl _)]
  have hb2 := btree_vlow_sound W2 300 189 16 w2Bit w2Bit_eq hq2.2.2.1
    (by decide : 2 ≤ 300) (by decide : 300 ≤ 2 ^ 10) hq2.1.1 (fastPowFuel 2 300 300 - fastPowFuel 3 189 189) hD2 13 w2VlowOk
  have hvw : ∀ t, t < 300 → t ∈ Vwalk W2 2 := fun t ht =>
    mem_vwalk_of_deficitMinus_le W2 (by rw [hq2.2.1]; decide) hq2.2.2.2.1 (by rw [hq2.2.1]; exact ht)
  exact ⟨not_dvd_of_mod_dvd hd13 hb2.2, hb2.1 153 (by decide), hb2.1 228 (by decide), hvw 153 (by decide),
    hvw 228 (by decide), btree_cyclicWindow_eq W2 300 224 153 228 w2Bit w2Bit_eq (by decide) (by decide) (by decide) w2WinOk,
    hq2.2.2.2.2.1⟩

private theorem q3_nogo36_witness :
    let W3 := phiFamilyA 1000 629 (eP7 371)
    ¬ ((2 ^ 1000 - 3 ^ 629) ∣ wordC W3) ∧
    187 ∈ Vlow W3 16 ∧ 470 ∈ Vlow W3 16 ∧ 187 ∈ Vwalk W3 2 ∧ 470 ∈ Vwalk W3 2 ∧
    cyclicWindow W3 22 187 = cyclicWindow W3 22 470 ∧
    cyclicWindow W3 199 187 = cyclicWindow W3 199 470 ∧
    cycComplexity W3 22 < 1000 ∧ cycComplexity W3 199 < 1000 := by
  intro W3; have hq3 := cde_rational_Z2_witnesses.2.2
  have h3lt2_3 : 3 ^ 629 < 2 ^ 1000 := Nat.lt_of_lt_of_le (by have hpos : 0 < 3 ^ 629 := @Nat.pow_pos 3 629 (Nat.succ_pos 2); omega) hq3.1
  have hd59 : 59 ∣ (2 ^ 1000 - 3 ^ 629) := @powMod_dvd_sub 2 1000 3 629 59 (Nat.succ_pos 58) (Nat.le_of_lt h3lt2_3) rfl
  have hD3 : fastPowFuel 2 1000 1000 - fastPowFuel 3 629 629 = 2 ^ 1000 - 3 ^ 629 := by
    rw [fastPowFuel_eq 2 1000 1000 (Nat.le_refl _), fastPowFuel_eq 3 629 629 (Nat.le_refl _)]
  have hb3 := btree_vlow_sound W3 1000 629 16 w3Bit w3Bit_eq hq3.2.2.1 (by decide : 2 ≤ 1000) (by decide : 1000 ≤ 2 ^ 10) h3lt2_3
      (fastPowFuel 2 1000 1000 - fastPowFuel 3 629 629) hD3 59 w3VlowOk
  have hvw : ∀ t, t < 1000 → t ∈ Vwalk W3 2 := fun t ht =>
    mem_vwalk_of_deficitMinus_le W3 (by rw [hq3.2.1]; decide) hq3.2.2.2.1 (by rw [hq3.2.1]; exact ht)
  have hdup199 : cyclicWindow W3 199 187 = cyclicWindow W3 199 470 :=
    btree_cyclicWindow_eq W3 1000 199 187 470 w3Bit w3Bit_eq (by decide : 1 ≤ 1000) (by decide : 199 ≤ 1000) (by decide : 199 ≤ 2 ^ 10) w3WinOk
  exact ⟨not_dvd_of_mod_dvd hd59 hb3.2, hb3.1 187 (by decide), hb3.1 470 (by decide), hvw 187 (by decide), hvw 470 (by decide),
    cyclicWindow_take_eq_of_le W3 (by decide : 22 ≤ 199) hdup199, hdup199, hq3.2.2.2.2.1, hq3.2.2.2.2.2.2.1⟩

/-- **Theorem (`nogo36_low_valley_closure_of_nogo32`, `No-Go #36`, Tier 1, `(c)`)**:
    Formalizes the low-valley closure of `No-Go #32` (`G3-N1`: `0/9` Tier-5 hits holds strictly
    for `N ≥ 200`, while `generic_43_27_s1` hits at `M = 16`):
    1. **General Parametric Low-Valley Collision Ceiling & `cycComplexity = N` Closure**;
    2. **Seamless Closure of `No-Go #32` for `N ≥ 98` and balanced `r` at `L_typ_star = 7 * ceilLog2 N`**;
    3. **Zero-`D | W` False-Positive Witnesses (`Q1 (36,22)`, `Q2 (300,189)`, `Q3 (1000,629)`)**
       with explicit `¬ (D ∣ wordC W)`, `Vlow 16` / `Vwalk 2` membership, and colliding pairs. -/
theorem nogo36_low_valley_closure_of_nogo32 :
    ((∀ (N x0 : Nat), 1 ≤ N → iterT N x0 = x0 →
        (∀ i j, i < j → j < N → iterT i x0 ≠ iterT j x0) →
        ∀ (V : List Nat), (∀ t ∈ V, t < N) → ∀ (B_min : Nat), (∀ t ∈ V, iterT t x0 ≤ B_min) →
        ∀ (L : Nat), 1 ≤ L →
        (∃ t1 ∈ V, ∃ t2 ∈ V, t1 ≠ t2 ∧
          cyclicWindow (parityWord N x0) L t1 = cyclicWindow (parityWord N x0) L t2) →
        2 ^ L ≤ B_min) ∧
      (∀ (W : List Bool) (N L0 : Nat), W.length = N → cycComplexity W L0 = N →
        ∀ L : Nat, L0 ≤ L → ∀ (V : List Nat), (∀ t ∈ V, t < N) →
          ∀ t1 ∈ V, ∀ t2 ∈ V, t1 ≠ t2 → cyclicWindow W L t1 ≠ cyclicWindow W L t2)) ∧
    (∀ N : Nat, 98 ≤ N →
      let L_typ_star := 7 * ceilLog2 N
      1 ≤ L_typ_star ∧ 2 * L_typ_star ≤ N ∧
      ∀ r : Nat, 1 ≤ r → r < N → 3 * Nat.max r (N - r) ≤ 2 * N →
        let badR := (allBoolLists N).filter fun W => decide (ones W = r ∧ cycComplexity W L_typ_star < N)
        badR.length * (2 * N) ≤ binCoeff N r ∧
        ∀ W ∈ allBoolLists N, ones W = r → W ∉ badR →
          ∀ L : Nat, L_typ_star ≤ L → ∀ (V : List Nat), (∀ t ∈ V, t < N) →
            ∀ t1 ∈ V, ∀ t2 ∈ V, t1 ≠ t2 → cyclicWindow W L t1 ≠ cyclicWindow W L t2) ∧
    ((let W1 := dStar 15 9 ++ [true, true, true, false, false, true] ++ dStar 15 9
      ¬ ((2 ^ 36 - 3 ^ 22) ∣ wordC W1) ∧ 11 ∣ (2 ^ 36 - 3 ^ 22) ∧ (∀ s : Nat, 11 ∣ wordC (rotL s W1)) ∧
      (0 ∈ Vlow W1 16 ∧ 5 ∈ Vlow W1 16 ∧ 0 ∈ Vwalk W1 2 ∧ 5 ∈ Vwalk W1 2 ∧
        cyclicWindow W1 8 0 = cyclicWindow W1 8 5 ∧ cycComplexity W1 8 < 36) ∧
      (21 ∈ Vlow W1 16 ∧ 26 ∈ Vlow W1 16 ∧ 21 ∈ Vwalk W1 2 ∧ 26 ∈ Vwalk W1 2 ∧
        cyclicWindow W1 27 21 = cyclicWindow W1 27 26 ∧ cycComplexity W1 27 < 36)) ∧
     (let W2 := (dStar 300 188).set 152 true
      ¬ ((2 ^ 300 - 3 ^ 189) ∣ wordC W2) ∧
      153 ∈ Vlow W2 16 ∧ 228 ∈ Vlow W2 16 ∧ 153 ∈ Vwalk W2 2 ∧ 228 ∈ Vwalk W2 2 ∧
      cyclicWindow W2 224 153 = cyclicWindow W2 224 228 ∧ cycComplexity W2 224 < 300) ∧
     (let W3 := phiFamilyA 1000 629 (eP7 371)
      ¬ ((2 ^ 1000 - 3 ^ 629) ∣ wordC W3) ∧
      187 ∈ Vlow W3 16 ∧ 470 ∈ Vlow W3 16 ∧ 187 ∈ Vwalk W3 2 ∧ 470 ∈ Vwalk W3 2 ∧
      cyclicWindow W3 22 187 = cyclicWindow W3 22 470 ∧
      cyclicWindow W3 199 187 = cyclicWindow W3 199 470 ∧
      cycComplexity W3 22 < 1000 ∧ cycComplexity W3 199 < 1000)) :=
  ⟨⟨low_valley_collision_ceiling, fun W _N _L0 hW hc => no_collision_of_cycComplexity_eq W hW hc⟩,
    nogo32_low_valley_closure_balanced, ⟨q1_nogo36_witness, q2_nogo36_witness, q3_nogo36_witness⟩⟩

