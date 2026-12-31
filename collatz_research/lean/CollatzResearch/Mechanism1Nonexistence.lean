import CollatzResearch.TrueUnimodalNonexistence
import CollatzResearch.FareyTowerAndZeroRhinCycleExclusion
import CollatzResearch.BlockCircuitExact

/-!
# Target R5: Non-Existence of Mechanism 1 (`[(2,1)]^a ++ [(1,1)]^b`) Cycles

`判定：缩小 R` (`low-complexity / K_runs = 2 zero-entropy scope`, priority strictly below Target R3).
Strictly excludes all nontrivial Collatz cycles whose `(r, e)` block-exponent signature is
`List.replicate a (2, 1) ++ List.replicate b (1, 1)` (`1 ≤ a`, `1 ≤ b`) or any cyclic rotation
thereof.

## Corrected Boxes & Scope Calibration (Stage 6 Phase 2 → Stage 7)
- **Corrected Rhin box**: `a ≤ 41, b ≤ 79, m ≤ 120` (`2,629` pairs with `3^S < 2^k`), replacing
  the earlier over-tight auxiliary claim `W(bs) < 6 · 3^S` by `D · x_min < m · 3^S`.
- **Corrected `S4-B2a` box**: `a ≤ 3, b ≤ 4, m ≤ 7`.
- **Zero-enumeration & zero-literature status**:
  1. **Unconditional (`S = 2*a + b < 971`)**: `mechanism1_no_dvd_below_S971` and
     `no_mechanism1_cycle_in_rhin_box_unconditional` exclude the entire corrected Rhin box
     (`S ≤ 2 * 41 + 79 = 161 < 971`) with **zero** `2,629`-pair enumeration, **zero** Rhin,
     **zero** Simons–de Weger (`m ≤ 68`), **zero** Hercher (`m ≤ 91`), **zero** Barina (`2^{68}`),
     and **zero** `S4-B2a`. The proof combines `D ∣ (9^a - 8^a) ⇒ D < 3^{2a}` with a 3-step
     `IsBestUpperUpTo` Farey cascade (`R = 971 → 94 → 29 ⇒ b ≤ 2`), then closes `b = 2` and `b = 1`.
  2. **Global (`∀ a b ≥ 1`, arbitrary `m = a + b` and `P_exp = a`)**: `mechanism1_no_dvd_of_log23`,
     `no_mechanism1_validChain_of_log23`, and `iterT_no_mechanism1_cycle_of_log23` exclude **all**
     `a, b ≥ 1` under the sole explicit external hypothesis `Log23IrrationalityMeasure 14 458`
     (Rhin 1987; reducing arbitrary `(a, b)` to `b ≤ 92`, `S ≤ 570 < 971`), with zero dependency
     on Simons–de Weger, Hercher, Barina, or `S4-B2a`.

Pure `Init` Lean 4 formalization (zero `Mathlib`, zero `sorry`, zero `native_decide`, zero custom
axioms, zero large-range enumeration; `decide` used only on single closed numeric inequalities).
-/

namespace CollatzResearch

/-! ## Section 1: Mechanism 1 Block Signature & Closed-Form `waveSum` Identity -/

/-- `(r, e)` exponent signature of a block list. -/
def blockRE (bs : List Block) : List (Nat × Nat) :=
  bs.map (fun b => (b.r, b.e))

/-- Canonical `(r, e)` signature `[(2, 1)]^a ++ [(1, 1)]^b` of Mechanism 1. -/
def mechanism1RE (a b : Nat) : List (Nat × Nat) :=
  List.replicate a (2, 1) ++ List.replicate b (1, 1)

/-- Canonical `Block` representative list for Mechanism 1 (`u = 1` placeholders;
    `sumR`, `sumRE`, and `waveSum` depend only on `(r, e)`). -/
def mechanism1_blocks (a b : Nat) : List Block :=
  List.replicate a { r := 2, e := 1, u := 1 } ++ List.replicate b { r := 1, e := 1, u := 1 }

private theorem blockRE_mechanism1_blocks (a b : Nat) :
    blockRE (mechanism1_blocks a b) = mechanism1RE a b := by
  simp [blockRE, mechanism1_blocks, mechanism1RE, List.map_append, List.map_replicate]

private theorem sumR_sumRE_waveSum_eq_of_blockRE_eq :
    ∀ (bs₁ bs₂ : List Block),
      blockRE bs₁ = blockRE bs₂ →
      sumR bs₁ = sumR bs₂ ∧ sumRE bs₁ = sumRE bs₂ ∧ waveSum bs₁ = waveSum bs₂ := by
  intro bs₁
  induction bs₁ with
  | nil =>
    intro bs₂ h
    cases bs₂ with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons _ _ => simp [blockRE] at h
  | cons x₁ rest₁ ih =>
    intro bs₂ h
    cases bs₂ with
    | nil => simp [blockRE] at h
    | cons x₂ rest₂ =>
      simp only [blockRE, List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
      rcases h with ⟨⟨hr, he⟩, htail⟩
      rcases ih rest₂ htail with ⟨hR, hRE, hW⟩
      refine ⟨?_, ?_, ?_⟩
      · simp only [sumR, hr, hR]
      · simp only [sumRE, hr, he, hRE]
      · simp only [waveSum, hr, he, hR, hW]

private theorem sumR_append_r5 (xs ys : List Block) :
    sumR (xs ++ ys) = sumR xs + sumR ys := by
  induction xs with
  | nil => simp [sumR]
  | cons b rest ih =>
    change b.r + sumR (rest ++ ys) = (b.r + sumR rest) + sumR ys
    rw [ih, Nat.add_assoc]

private theorem sumRE_append_r5 (xs ys : List Block) :
    sumRE (xs ++ ys) = sumRE xs + sumRE ys := by
  induction xs with
  | nil => simp [sumRE]
  | cons b rest ih =>
    change (b.r + b.e) + sumRE (rest ++ ys) = ((b.r + b.e) + sumRE rest) + sumRE ys
    rw [ih]; omega

private theorem waveSum_append_r5 (xs ys : List Block) :
    waveSum (xs ++ ys) = 3 ^ sumR ys * waveSum xs + 2 ^ sumRE xs * waveSum ys := by
  induction xs with
  | nil => simp [waveSum, sumRE]
  | cons b rest ih =>
    change 3 ^ sumR (rest ++ ys) * (3 ^ b.r - 2 ^ b.r) + 2 ^ (b.r + b.e) * waveSum (rest ++ ys) =
      3 ^ sumR ys * (3 ^ sumR rest * (3 ^ b.r - 2 ^ b.r) + 2 ^ (b.r + b.e) * waveSum rest) +
      2 ^ ((b.r + b.e) + sumRE rest) * waveSum ys
    rw [sumR_append_r5, ih, Nat.pow_add 3 (sumR rest) (sumR ys),
      Nat.pow_add 2 (b.r + b.e) (sumRE rest)]
    have h1 : 3 ^ sumR rest * 3 ^ sumR ys * (3 ^ b.r - 2 ^ b.r) =
        3 ^ sumR ys * (3 ^ sumR rest * (3 ^ b.r - 2 ^ b.r)) := by ac_rfl
    have h2 : 2 ^ (b.r + b.e) * (3 ^ sumR ys * waveSum rest + 2 ^ sumRE rest * waveSum ys) =
        3 ^ sumR ys * (2 ^ (b.r + b.e) * waveSum rest) +
        2 ^ (b.r + b.e) * 2 ^ sumRE rest * waveSum ys := by
      rw [Nat.mul_add]
      have ha : 2 ^ (b.r + b.e) * (3 ^ sumR ys * waveSum rest) =
          3 ^ sumR ys * (2 ^ (b.r + b.e) * waveSum rest) := by ac_rfl
      have hb : 2 ^ (b.r + b.e) * (2 ^ sumRE rest * waveSum ys) =
          2 ^ (b.r + b.e) * 2 ^ sumRE rest * waveSum ys := by ac_rfl
      rw [ha, hb]
    rw [h1, h2, Nat.mul_add]
    omega

private theorem replicate_b11_stats (b : Nat) :
    let ys := List.replicate b { r := 1, e := 1, u := 1 }
    sumR ys = b ∧ sumRE ys = 2 * b ∧ waveSum ys = 4 ^ b - 3 ^ b ∧ 3 ^ b ≤ 4 ^ b := by
  induction b with
  | zero =>
    simp [sumR, sumRE, waveSum]
  | succ b ih =>
    rcases ih with ⟨hR, hRE, hW, hle⟩
    have hR' : sumR (List.replicate (b + 1) { r := 1, e := 1, u := 1 }) = b + 1 := by
      change 1 + sumR (List.replicate b { r := 1, e := 1, u := 1 }) = b + 1
      omega
    have hRE' : sumRE (List.replicate (b + 1) { r := 1, e := 1, u := 1 }) = 2 * (b + 1) := by
      change (1 + 1) + sumRE (List.replicate b { r := 1, e := 1, u := 1 }) = 2 * (b + 1)
      omega
    have hle' : 3 ^ (b + 1) ≤ 4 ^ (b + 1) :=
      Nat.pow_le_pow_left (by decide) (b + 1)
    have hW' : waveSum (List.replicate (b + 1) { r := 1, e := 1, u := 1 }) =
        4 ^ (b + 1) - 3 ^ (b + 1) := by
      change 3 ^ sumR (List.replicate b { r := 1, e := 1, u := 1 }) * (3 ^ 1 - 2 ^ 1) +
          2 ^ (1 + 1) * waveSum (List.replicate b { r := 1, e := 1, u := 1 }) =
        4 ^ (b + 1) - 3 ^ (b + 1)
      rw [hR, hW]
      have h31 : 3 ^ 1 - 2 ^ 1 = 1 := by decide
      have h22 : 2 ^ (1 + 1) = 4 := by decide
      rw [h31, h22, Nat.mul_one]
      have h4pow : 4 ^ (b + 1) = 4 * 4 ^ b := by rw [Nat.pow_succ]; ac_rfl
      have h3pow : 3 ^ (b + 1) = 3 * 3 ^ b := by rw [Nat.pow_succ]; ac_rfl
      have hmul : 4 * (4 ^ b - 3 ^ b) + 4 * 3 ^ b = 4 * 4 ^ b := by
        rw [← Nat.mul_add]; congr 1; omega
      rw [h4pow, h3pow]
      omega
    exact ⟨hR', hRE', hW', hle'⟩

private theorem replicate_a21_stats (a : Nat) :
    let xs := List.replicate a { r := 2, e := 1, u := 1 }
    sumR xs = 2 * a ∧ sumRE xs = 3 * a ∧
      waveSum xs = 5 * (9 ^ a - 8 ^ a) ∧ 8 ^ a ≤ 9 ^ a := by
  induction a with
  | zero =>
    simp [sumR, sumRE, waveSum]
  | succ a ih =>
    rcases ih with ⟨hR, hRE, hW, hle⟩
    have hR' : sumR (List.replicate (a + 1) { r := 2, e := 1, u := 1 }) = 2 * (a + 1) := by
      change 2 + sumR (List.replicate a { r := 2, e := 1, u := 1 }) = 2 * (a + 1)
      omega
    have hRE' : sumRE (List.replicate (a + 1) { r := 2, e := 1, u := 1 }) = 3 * (a + 1) := by
      change (2 + 1) + sumRE (List.replicate a { r := 2, e := 1, u := 1 }) = 3 * (a + 1)
      omega
    have hle' : 8 ^ (a + 1) ≤ 9 ^ (a + 1) :=
      Nat.pow_le_pow_left (by decide) (a + 1)
    have hW' : waveSum (List.replicate (a + 1) { r := 2, e := 1, u := 1 }) =
        5 * (9 ^ (a + 1) - 8 ^ (a + 1)) := by
      change 3 ^ sumR (List.replicate a { r := 2, e := 1, u := 1 }) * (3 ^ 2 - 2 ^ 2) +
          2 ^ (2 + 1) * waveSum (List.replicate a { r := 2, e := 1, u := 1 }) =
        5 * (9 ^ (a + 1) - 8 ^ (a + 1))
      rw [hR, hW]
      have h32 : 3 ^ 2 - 2 ^ 2 = 5 := by decide
      have h23 : 2 ^ (2 + 1) = 8 := by decide
      have h9 : 3 ^ (2 * a) = 9 ^ a := by rw [Nat.pow_mul]
      rw [h32, h23, h9]
      have h9pow : 9 ^ (a + 1) = 9 * 9 ^ a := by rw [Nat.pow_succ]; ac_rfl
      have h8pow : 8 ^ (a + 1) = 8 * 8 ^ a := by rw [Nat.pow_succ]; ac_rfl
      have hsub : 8 * (9 ^ a - 8 ^ a) + 8 * 8 ^ a = 8 * 9 ^ a := by
        rw [← Nat.mul_add]; congr 1; omega
      have h5sub : 5 * (9 ^ (a + 1) - 8 ^ (a + 1)) + 5 * 8 ^ (a + 1) = 5 * 9 ^ (a + 1) := by
        rw [← Nat.mul_add]; congr 1; omega
      have hreg : 9 ^ a * 5 + 8 * (5 * (9 ^ a - 8 ^ a)) + 5 * 8 ^ (a + 1) = 5 * 9 ^ (a + 1) := by
        have h1 : 8 * (5 * (9 ^ a - 8 ^ a)) = 5 * (8 * (9 ^ a - 8 ^ a)) := by ac_rfl
        have h2 : 5 * 8 ^ (a + 1) = 5 * (8 * 8 ^ a) := by rw [h8pow]
        have h3 : 9 ^ a * 5 = 5 * 9 ^ a := by ac_rfl
        rw [h1, h2, h3, Nat.add_assoc, ← Nat.mul_add, hsub, ← Nat.mul_add]
        have h4 : 9 ^ a + 8 * 9 ^ a = 9 * 9 ^ a := by omega
        rw [h4, h9pow]
      omega
    exact ⟨hR', hRE', hW', hle'⟩

/-- Total odd step count `S = 2*a + b` for any block list with Mechanism 1 signature. -/
theorem mechanism1_sumR_eq {bs : List Block} {a b : Nat}
    (hsig : blockRE bs = mechanism1RE a b) :
    sumR bs = 2 * a + b := by
  have heq := sumR_sumRE_waveSum_eq_of_blockRE_eq bs (mechanism1_blocks a b)
    (hsig.trans (blockRE_mechanism1_blocks a b).symm)
  rw [heq.1]
  dsimp only [mechanism1_blocks]
  rw [sumR_append_r5, (replicate_a21_stats a).1, (replicate_b11_stats b).1]

/-- Total step count `k = 3*a + 2*b` for any block list with Mechanism 1 signature. -/
theorem mechanism1_sumRE_eq {bs : List Block} {a b : Nat}
    (hsig : blockRE bs = mechanism1RE a b) :
    sumRE bs = 3 * a + 2 * b := by
  have heq := sumR_sumRE_waveSum_eq_of_blockRE_eq bs (mechanism1_blocks a b)
    (hsig.trans (blockRE_mechanism1_blocks a b).symm)
  rw [heq.2.1]
  dsimp only [mechanism1_blocks]
  rw [sumRE_append_r5, (replicate_a21_stats a).2.1, (replicate_b11_stats b).2.1]

/-- Subtraction-free closed-form `waveSum` identity for Mechanism 1 (`∀ a b : Nat`):
    `waveSum bs + 3^(2*a + b) = 2^(3*a + 2*b) + 6 * 3^b * (9^a - 8^a)`. -/
theorem mechanism1_waveSum_add_eq {bs : List Block} {a b : Nat}
    (hsig : blockRE bs = mechanism1RE a b) :
    waveSum bs + 3 ^ (2 * a + b) = 2 ^ (3 * a + 2 * b) + 6 * 3 ^ b * (9 ^ a - 8 ^ a) := by
  have heq := sumR_sumRE_waveSum_eq_of_blockRE_eq bs (mechanism1_blocks a b)
    (hsig.trans (blockRE_mechanism1_blocks a b).symm)
  rw [heq.2.2]
  dsimp only [mechanism1_blocks]
  rcases replicate_a21_stats a with ⟨_, hREa, hWa, hle9⟩
  rcases replicate_b11_stats b with ⟨hRb, _, hWb, hle4⟩
  rw [waveSum_append_r5, hRb, hREa, hWa, hWb]
  have h2_3a : 2 ^ (3 * a) = 8 ^ a := by rw [Nat.pow_mul]
  have h3_2ab : 3 ^ (2 * a + b) = 9 ^ a * 3 ^ b := by
    rw [Nat.pow_add, Nat.pow_mul]
  have h2_3a2b : 2 ^ (3 * a + 2 * b) = 8 ^ a * 4 ^ b := by
    rw [Nat.pow_add, Nat.pow_mul 2 3 a, Nat.pow_mul 2 2 b]
  rw [h2_3a, h3_2ab, h2_3a2b]
  have h9split : 9 ^ a * 3 ^ b = 8 ^ a * 3 ^ b + (9 ^ a - 8 ^ a) * 3 ^ b := by
    rw [← Nat.add_mul]; congr 1; omega
  have h4split : 8 ^ a * 4 ^ b = 8 ^ a * 3 ^ b + 8 ^ a * (4 ^ b - 3 ^ b) := by
    rw [← Nat.mul_add]; congr 1; omega
  rw [h9split, h4split]
  have hm1 : 3 ^ b * (5 * (9 ^ a - 8 ^ a)) = 5 * (3 ^ b * (9 ^ a - 8 ^ a)) := by ac_rfl
  have hm2 : (9 ^ a - 8 ^ a) * 3 ^ b = 3 ^ b * (9 ^ a - 8 ^ a) := by ac_rfl
  have hm3 : 6 * 3 ^ b * (9 ^ a - 8 ^ a) = 6 * (3 ^ b * (9 ^ a - 8 ^ a)) := by ac_rfl
  rw [hm1, hm2, hm3]
  omega

/-- Closed-form `waveSum` identity for any `(b0 :: bs)` with Mechanism 1 signature when
    `3^(2*a + b) ≤ 2^(3*a + 2*b)`:
    `waveSum (b0 :: bs) = (2^(3*a + 2*b) - 3^(2*a + b)) + 6 * 3^b * (9^a - 8^a)`. -/
theorem mechanism1_waveSum_eq {b0 : Block} {bs : List Block} {a b : Nat}
    (hsig : blockRE (b0 :: bs) = mechanism1RE a b)
    (hle : 3 ^ (2 * a + b) ≤ 2 ^ (3 * a + 2 * b)) :
    waveSum (b0 :: bs) = (2 ^ (3 * a + 2 * b) - 3 ^ (2 * a + b)) + 6 * 3 ^ b * (9 ^ a - 8 ^ a) := by
  have hadd := mechanism1_waveSum_add_eq hsig
  omega

/-! ## Section 2: Divisibility Reduction & Unconditional Slope Bound (`5*a < 13*b`) -/

private theorem pow_lt_pow_left_pos_r5 {x y : Nat} (hlt : x < y) :
    ∀ {n : Nat}, 1 ≤ n → x ^ n < y ^ n := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro _
    cases m with
    | zero => simpa using hlt
    | succ k =>
      have hm := ih (by omega)
      rw [Nat.pow_succ x (k + 1), Nat.pow_succ y (k + 1)]
      have hpos : 0 < y ^ (k + 1) := Nat.pow_pos (by omega)
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right x (Nat.le_of_lt hm))
        (Nat.mul_lt_mul_of_pos_left hlt hpos)

private theorem lt_of_pow_lt_pow_right_r5 {base x y : Nat} (hb : 1 < base)
    (h : base ^ x < base ^ y) : x < y := by
  rcases Nat.lt_or_ge x y with hlt | hge
  · exact hlt
  · exfalso
    have hle := Nat.pow_le_pow_right (by omega : 0 < base) hge
    omega

private theorem le_of_dvd_pos_r5 {d n : Nat} (hn : 0 < n) (hdvd : d ∣ n) : d ≤ n := by
  rcases hdvd with ⟨q, hq⟩
  cases q with
  | zero => simp at hq; omega
  | succ q' =>
    have : d * 1 ≤ d * (q' + 1) := Nat.mul_le_mul_left d (by omega)
    omega

private theorem pow2_mod3_ne_zero_r5 (k : Nat) : 2 ^ k % 3 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

private theorem pow3_odd_r5 (s : Nat) : 3 ^ s % 2 = 1 := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [Nat.pow_succ]
    omega

private theorem dvd_of_dvd_two_mul_r5 {D X : Nat} (hodd : D % 2 = 1) (hdvd : D ∣ 2 * X) : D ∣ X := by
  rcases hdvd with ⟨q, hq⟩
  have hq_even : q % 2 = 0 := by
    have hmod : (D * q) % 2 = ((D % 2) * (q % 2)) % 2 := Nat.mul_mod D q 2
    have h0 : (D * q) % 2 = 0 := by rw [← hq]; omega
    rw [hodd] at hmod
    omega
  refine ⟨q / 2, ?_⟩
  have hq_eq : q = 2 * (q / 2) := by omega
  rw [hq_eq] at hq
  have h2 : D * (2 * (q / 2)) = 2 * (D * (q / 2)) := by ac_rfl
  rw [h2] at hq
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hq

private theorem dvd_of_dvd_three_mul_r5 {D X : Nat} (h3 : D % 3 ≠ 0) (hdvd : D ∣ 3 * X) : D ∣ X := by
  rcases hdvd with ⟨q, hq⟩
  have hq3 : q % 3 = 0 := by
    have hmod : (D * q) % 3 = ((D % 3) * (q % 3)) % 3 := Nat.mul_mod D q 3
    have h0 : (D * q) % 3 = 0 := by rw [← hq]; omega
    have hdm : D % 3 = 1 ∨ D % 3 = 2 := by omega
    have hqm : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases hdm with hd1 | hd2 <;> rcases hqm with hq0 | hq1 | hq2
    · exact hq0
    · rw [hd1, hq1] at hmod; omega
    · rw [hd1, hq2] at hmod; omega
    · exact hq0
    · rw [hd2, hq1] at hmod; omega
    · rw [hd2, hq2] at hmod; omega
  refine ⟨q / 3, ?_⟩
  have hq_eq : q = 3 * (q / 3) := by omega
  rw [hq_eq] at hq
  have h3m : D * (3 * (q / 3)) = 3 * (D * (q / 3)) := by ac_rfl
  rw [h3m] at hq
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hq

private theorem dvd_of_dvd_pow3_mul_r5 {D : Nat} (h3 : D % 3 ≠ 0) :
    ∀ (e X : Nat), D ∣ 3 ^ e * X → D ∣ X := by
  intro e
  induction e with
  | zero => intro X h; simpa using h
  | succ e ih =>
    intro X h
    rw [Nat.pow_succ, Nat.mul_comm (3 ^ e) 3, Nat.mul_assoc] at h
    exact ih X (dvd_of_dvd_three_mul_r5 h3 h)

/-- Cancelling `6 * 3^b` from `D ∣ 6 * 3^b * (9^a - 8^a)` yields `D ∣ (9^a - 8^a)` and
    `D < 3^(2*a)` whenever `1 ≤ a`, `1 ≤ b`, and `3^(2*a + b) < 2^(3*a + 2*b)`. -/
private theorem mechanism1_dvd_sub_pow9_pow8 {a b : Nat}
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hlt : 3 ^ (2 * a + b) < 2 ^ (3 * a + 2 * b))
    (hdvd : (2 ^ (3 * a + 2 * b) - 3 ^ (2 * a + b)) ∣ 6 * 3 ^ b * (9 ^ a - 8 ^ a)) :
    (2 ^ (3 * a + 2 * b) - 3 ^ (2 * a + b)) ∣ (9 ^ a - 8 ^ a) ∧
    2 ^ (3 * a + 2 * b) - 3 ^ (2 * a + b) < 3 ^ (2 * a) := by
  let D := 2 ^ (3 * a + 2 * b) - 3 ^ (2 * a + b)
  have hk1 : 1 ≤ 3 * a + 2 * b := by omega
  have hS1 : 1 ≤ 2 * a + b := by omega
  have h2even : 2 ^ (3 * a + 2 * b) % 2 = 0 := by
    have : 3 * a + 2 * b = (3 * a + 2 * b - 1) + 1 := by omega
    rw [this, Nat.pow_succ]; omega
  have h3odd := pow3_odd_r5 (2 * a + b)
  have hD_odd : D % 2 = 1 := by dsimp [D]; omega
  have h3div3S : 3 ^ (2 * a + b) % 3 = 0 := by
    have : 2 * a + b = (2 * a + b - 1) + 1 := by omega
    rw [this, Nat.pow_succ]; omega
  have h2mod3 := pow2_mod3_ne_zero_r5 (3 * a + 2 * b)
  have hD_mod3 : D % 3 ≠ 0 := by
    dsimp [D]
    intro h0
    have hsum : D + 3 ^ (2 * a + b) = 2 ^ (3 * a + 2 * b) := by omega
    have hmod : (2 ^ (3 * a + 2 * b)) % 3 = 0 := by rw [← hsum]; omega
    exact h2mod3 hmod
  have hdvd_2 : D ∣ 2 * (3 ^ (b + 1) * (9 ^ a - 8 ^ a)) := by
    have hrew : 6 * 3 ^ b * (9 ^ a - 8 ^ a) = 2 * (3 ^ (b + 1) * (9 ^ a - 8 ^ a)) := by
      have h6 : (6 : Nat) = 2 * 3 := rfl
      rw [Nat.pow_succ, h6]; ac_rfl
    rwa [← hrew]
  have hdvd_3b : D ∣ 3 ^ (b + 1) * (9 ^ a - 8 ^ a) :=
    dvd_of_dvd_two_mul_r5 hD_odd hdvd_2
  have hdvd_diff : D ∣ 9 ^ a - 8 ^ a :=
    dvd_of_dvd_pow3_mul_r5 hD_mod3 (b + 1) (9 ^ a - 8 ^ a) hdvd_3b
  have h8lt9 : 8 ^ a < 9 ^ a := pow_lt_pow_left_pos_r5 (by decide : 8 < 9) ha
  have hD_le : D ≤ 9 ^ a - 8 ^ a := le_of_dvd_pos_r5 (by omega) hdvd_diff
  have h8pos : 1 ≤ 8 ^ a := Nat.pow_pos (by decide)
  have h9eq : 9 ^ a = 3 ^ (2 * a) := by rw [Nat.pow_mul]
  exact ⟨hdvd_diff, by omega⟩

/-- Unconditional slope bound from `3^(2*a + b) < 2^(3*a + 2*b)`: `5 * a < 13 * b`. -/
private theorem mechanism1_slope_lt {a b : Nat}
    (hlt : 3 ^ (2 * a + b) < 2 ^ (3 * a + 2 * b)) :
    5 * a < 13 * b ∧ 3 * a + 2 * b < 10 * b + 1 ∧ 5 * (2 * a + b) < 31 * b := by
  have h5 : (3 ^ (2 * a + b)) ^ 5 < (2 ^ (3 * a + 2 * b)) ^ 5 :=
    pow_lt_pow_left_pos_r5 hlt (by decide : 1 ≤ 5)
  have hL : (3 ^ (2 * a + b)) ^ 5 = 9 ^ (5 * a) * 3 ^ (5 * b) := by
    rw [← Nat.pow_mul, show (2 * a + b) * 5 = 2 * (5 * a) + 5 * b by omega,
      Nat.pow_add, Nat.pow_mul]
  have hR : (2 ^ (3 * a + 2 * b)) ^ 5 = 8 ^ (5 * a) * 4 ^ (5 * b) := by
    rw [← Nat.pow_mul, show (3 * a + 2 * b) * 5 = 3 * (5 * a) + 2 * (5 * b) by omega,
      Nat.pow_add, Nat.pow_mul 2 3 (5 * a), Nat.pow_mul 2 2 (5 * b)]
  rw [hL, hR] at h5
  have h5a_lt : 5 * a < 13 * b := by
    rcases Nat.lt_or_ge (5 * a) (13 * b) with hok | hge
    · exact hok
    · exfalso
      let d := 5 * a - 13 * b
      have h5a_eq : 5 * a = 13 * b + d := by dsimp [d]; omega
      have hR_eq : 8 ^ (5 * a) * 4 ^ (5 * b) = (8 ^ 13 * 4 ^ 5) ^ b * 8 ^ d := by
        rw [h5a_eq, Nat.pow_add, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
        have h1 : 4 ^ (5 * b) = (4 ^ 5) ^ b := by rw [← Nat.pow_mul, Nat.mul_comm 5 b]
        rw [h1]; ac_rfl
      have hL_eq : 9 ^ (5 * a) * 3 ^ (5 * b) = (9 ^ 13 * 3 ^ 5) ^ b * 9 ^ d := by
        rw [h5a_eq, Nat.pow_add, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
        have h1 : 3 ^ (5 * b) = (3 ^ 5) ^ b := by rw [← Nat.pow_mul, Nat.mul_comm 5 b]
        rw [h1]; ac_rfl
      have hbase : 8 ^ 13 * 4 ^ 5 ≤ 9 ^ 13 * 3 ^ 5 := by decide
      have hpow_b := Nat.pow_le_pow_left hbase b
      have hpow_d := Nat.pow_le_pow_left (by decide : 8 ≤ 9) d
      have hle := Nat.mul_le_mul hpow_b hpow_d
      omega
  refine ⟨h5a_lt, by omega, by omega⟩

/-! ## Section 3: Unconditional 3-Step Farey Cascade & Closure of `b ∈ {1, 2}` -/

/-- Core Farey cascade step: if `(pU, qU)` is best upper up to `R` with margin
    `(c + 1) * 3^qU ≤ c * 2^pU`, and `1 ≤ 2*a + b < R` with `2^k - 3^(2*a + b) < 3^(2*a)`,
    then `3^b < c`. -/
private theorem farey_cascade_step {pU qU R c k a b : Nat}
    (hbest : IsBestUpperUpTo pU qU R)
    (hmargin : (c + 1) * 3 ^ qU ≤ c * 2 ^ pU)
    (hS1 : 1 ≤ 2 * a + b) (hSR : 2 * a + b < R)
    (hlt : 3 ^ (2 * a + b) < 2 ^ k)
    (hDlt : 2 ^ k - 3 ^ (2 * a + b) < 3 ^ (2 * a)) :
    3 ^ b < c := by
  let S := 2 * a + b
  have hup := hbest k S hS1 hSR hlt
  have hmul_c : c * (2 ^ pU * 3 ^ S) ≤ c * (2 ^ k * 3 ^ qU) :=
    Nat.mul_le_mul_left c hup
  have hmargin_S : (c + 1) * 3 ^ qU * 3 ^ S ≤ c * 2 ^ pU * 3 ^ S :=
    Nat.mul_le_mul_right (3 ^ S) hmargin
  have hL_eq : (c + 1) * 3 ^ qU * 3 ^ S = 3 ^ qU * 3 ^ S + c * 3 ^ S * 3 ^ qU := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]; ac_rfl
  have hM_eq : c * 2 ^ pU * 3 ^ S = c * (2 ^ pU * 3 ^ S) := by ac_rfl
  have h2k_split : 2 ^ k = (2 ^ k - 3 ^ S) + 3 ^ S := by dsimp [S]; omega
  have hR_eq : c * (2 ^ k * 3 ^ qU) = c * (2 ^ k - 3 ^ S) * 3 ^ qU + c * 3 ^ S * 3 ^ qU := by
    calc
      c * (2 ^ k * 3 ^ qU)
          = c * (((2 ^ k - 3 ^ S) + 3 ^ S) * 3 ^ qU) := by
              conv => lhs; rw [h2k_split]
      _   = c * ((2 ^ k - 3 ^ S) * 3 ^ qU + 3 ^ S * 3 ^ qU) := by rw [Nat.add_mul]
      _   = c * (2 ^ k - 3 ^ S) * 3 ^ qU + c * 3 ^ S * 3 ^ qU := by rw [Nat.mul_add]; ac_rfl
  have h3q_pos : 0 < 3 ^ qU := Nat.pow_pos (by decide)
  have h3S_le : 3 ^ qU * 3 ^ S ≤ 3 ^ qU * (c * (2 ^ k - 3 ^ S)) := by
    have h1 : 3 ^ qU * 3 ^ S ≤ c * (2 ^ k - 3 ^ S) * 3 ^ qU := by omega
    rwa [Nat.mul_comm (c * (2 ^ k - 3 ^ S)) (3 ^ qU)] at h1
  have h3S_le' : 3 ^ S ≤ c * (2 ^ k - 3 ^ S) := Nat.le_of_mul_le_mul_left h3S_le h3q_pos
  have hc_pos : 0 < c := by
    cases c with
    | zero =>
      simp only [Nat.zero_mul] at h3S_le'
      have : 0 < 3 ^ S := Nat.pow_pos (by decide)
      omega
    | succ c' => omega
  have hlt_c : c * (2 ^ k - 3 ^ S) < c * 3 ^ (2 * a) :=
    Nat.mul_lt_mul_of_pos_left hDlt hc_pos
  have h3S_lt : 3 ^ (2 * a) * 3 ^ b < c * 3 ^ (2 * a) := by
    have hS_pow : 3 ^ S = 3 ^ (2 * a) * 3 ^ b := Nat.pow_add 3 (2 * a) b
    omega
  rw [Nat.mul_comm c (3 ^ (2 * a))] at h3S_lt
  exact Nat.lt_of_mul_lt_mul_left h3S_lt

/-- `IsBestUpperUpTo 27 17 29` built purely from `farey_tower_base` and `farey_tower_step_U`. -/
private theorem farey_27_17_29 : IsBestUpperUpTo 27 17 29 := by
  have s1 := farey_tower_repeat_L 1 farey_tower_base.1 farey_tower_base.2 (by decide)
  have s2 := farey_tower_repeat_U 2 s1.1 s1.2 (by decide)
  have s3 := farey_tower_repeat_L 2 s2.1 s2.2 (by decide)
  have s4 := farey_tower_step_U s3.1 s3.2 (by decide)
  exact s4.2

private theorem mechanism1_b_le_2_of_S_lt_971 {a b : Nat}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hS : 2 * a + b < 971)
    (hlt : 3 ^ (2 * a + b) < 2 ^ (3 * a + 2 * b))
    (hDlt : 2 ^ (3 * a + 2 * b) - 3 ^ (2 * a + b) < 3 ^ (2 * a)) :
    b ≤ 2 := by
  have hsl := (mechanism1_slope_lt hlt).2.2
  -- Stage 1: R = 971 -> 3^b < 978 -> b ≤ 6 -> S ≤ 37 < 94
  have hb_lt7 : b < 7 := by
    have h3b := farey_cascade_step (pU := 485) (qU := 306) (R := 971) (c := 978)
      farey_milestone_971.best farey_milestone_971.hmargin (by omega) hS hlt hDlt
    have h3b_pow : 3 ^ b < 3 ^ 7 := Nat.lt_of_lt_of_le h3b (by decide : 978 ≤ 3 ^ 7)
    exact lt_of_pow_lt_pow_right_r5 (by decide : 1 < 3) h3b_pow
  have hS_94 : 2 * a + b < 94 := by omega
  -- Stage 2: R = 94 -> 3^b < 87 -> b ≤ 4 -> S ≤ 24 < 29
  have hb_lt5 : b < 5 := by
    have h3b := farey_cascade_step farey_milestone_94.best farey_milestone_94.hmargin
      (by omega) hS_94 hlt hDlt
    have h3b_pow : 3 ^ b < 3 ^ 5 := Nat.lt_of_lt_of_le h3b (by decide : 87 ≤ 3 ^ 5)
    exact lt_of_pow_lt_pow_right_r5 (by decide : 1 < 3) h3b_pow
  have hS_29 : 2 * a + b < 29 := by omega
  -- Stage 3: R = 29 -> 3^b < 26 -> b ≤ 2
  have hb_lt3 : b < 3 := by
    have h3b := farey_cascade_step farey_27_17_29 (by decide : (26 + 1) * 3 ^ 17 ≤ 26 * 2 ^ 27)
      (by omega) hS_29 hlt hDlt
    have h3b_pow : 3 ^ b < 3 ^ 3 := Nat.lt_of_lt_of_le h3b (by decide : 26 ≤ 3 ^ 3)
    exact lt_of_pow_lt_pow_right_r5 (by decide : 1 < 3) h3b_pow
  omega

private theorem mechanism1_no_b2 {a : Nat} (ha : 1 ≤ a)
    (hlt : 3 ^ (2 * a + 2) < 2 ^ (3 * a + 4))
    (hDle : 2 ^ (3 * a + 4) - 3 ^ (2 * a + 2) ≤ 9 ^ a - 8 ^ a) :
    False := by
  have h2eq : 2 ^ (3 * a + 4) = 16 * 8 ^ a := by
    rw [Nat.pow_add, Nat.pow_mul]; change 8 ^ a * 16 = 16 * 8 ^ a; ac_rfl
  have h3eq : 3 ^ (2 * a + 2) = 9 * 9 ^ a := by
    rw [Nat.pow_add, Nat.pow_mul]; change 9 ^ a * 9 = 9 * 9 ^ a; ac_rfl
  rw [h2eq, h3eq] at hlt hDle
  have ha_le4 : a ≤ 4 := by
    rcases Nat.lt_or_ge a 5 with hok | hge
    · omega
    · exfalso
      let d := a - 5
      have ha_eq : a = 5 + d := by dsimp [d]; omega
      have h8_eq : 16 * 8 ^ a = (16 * 8 ^ 5) * 8 ^ d := by
        rw [ha_eq, Nat.pow_add]; ac_rfl
      have h9_eq : 9 * 9 ^ a = (9 * 9 ^ 5) * 9 ^ d := by
        rw [ha_eq, Nat.pow_add]; ac_rfl
      have hbase : 16 * 8 ^ 5 ≤ 9 * 9 ^ 5 := by decide
      have hpow := Nat.pow_le_pow_left (by decide : 8 ≤ 9) d
      have hle := Nat.mul_le_mul hbase hpow
      omega
  have h8lt9 : 8 ^ a < 9 ^ a := pow_lt_pow_left_pos_r5 (by decide : 8 < 9) ha
  have h17_le_10 : 17 * 8 ^ a ≤ 10 * 9 ^ a := by omega
  let d := 4 - a
  have h4_eq : 4 = a + d := by dsimp [d]; omega
  have h17_4 : 17 * 8 ^ 4 = (17 * 8 ^ a) * 8 ^ d := by
    rw [h4_eq, Nat.pow_add]; ac_rfl
  have h10_4 : 10 * 9 ^ 4 = (10 * 9 ^ a) * 9 ^ d := by
    rw [h4_eq, Nat.pow_add]; ac_rfl
  have hpow := Nat.pow_le_pow_left (by decide : 8 ≤ 9) d
  have hmul := Nat.mul_le_mul h17_le_10 hpow
  have hstrict : 10 * 9 ^ 4 < 17 * 8 ^ 4 := by decide
  omega

private theorem mechanism1_no_b1 {a : Nat} (ha : 1 ≤ a)
    (hlt : 3 ^ (2 * a + 1) < 2 ^ (3 * a + 2))
    (hdvd : (2 ^ (3 * a + 2) - 3 ^ (2 * a + 1)) ∣ (9 ^ a - 8 ^ a)) :
    False := by
  have h2eq : 2 ^ (3 * a + 2) = 4 * 8 ^ a := by
    rw [Nat.pow_add, Nat.pow_mul]; change 8 ^ a * 4 = 4 * 8 ^ a; ac_rfl
  have h3eq : 3 ^ (2 * a + 1) = 3 * 9 ^ a := by
    rw [Nat.pow_add, Nat.pow_mul]; change 9 ^ a * 3 = 3 * 9 ^ a; ac_rfl
  have hlt' : 3 * 9 ^ a < 4 * 8 ^ a := by rw [← h2eq, ← h3eq]; exact hlt
  have ha_le2 : a ≤ 2 := by
    rcases Nat.lt_or_ge a 3 with hok | hge
    · omega
    · exfalso
      let d := a - 3
      have ha_eq : a = 3 + d := by dsimp [d]; omega
      have h8_eq : 4 * 8 ^ a = (4 * 8 ^ 3) * 8 ^ d := by
        rw [ha_eq, Nat.pow_add]; ac_rfl
      have h9_eq : 3 * 9 ^ a = (3 * 9 ^ 3) * 9 ^ d := by
        rw [ha_eq, Nat.pow_add]; ac_rfl
      have hbase : 4 * 8 ^ 3 ≤ 3 * 9 ^ 3 := by decide
      have hpow := Nat.pow_le_pow_left (by decide : 8 ≤ 9) d
      have hle := Nat.mul_le_mul hbase hpow
      omega
  have ha12 : a = 1 ∨ a = 2 := by omega
  rcases ha12 with rfl | rfl
  · exact (by decide : ¬ (2 ^ (3 * 1 + 2) - 3 ^ (2 * 1 + 1)) ∣ (9 ^ 1 - 8 ^ 1)) hdvd
  · exact (by decide : ¬ (2 ^ (3 * 2 + 2) - 3 ^ (2 * 2 + 1)) ∣ (9 ^ 2 - 8 ^ 2)) hdvd

/-- **Unconditional `S < 971` Mechanism 1 Non-Existence Theorem** (zero Rhin, zero enumeration,
    covering the entire corrected Rhin box `a ≤ 41, b ≤ 79, m ≤ 120` where `S ≤ 161 < 971`):
    for any `1 ≤ a`, `1 ≤ b`, `2*a + b < 971` with `3^(2*a + b) < 2^(3*a + 2*b)`,
    `2^(3*a + 2*b) - 3^(2*a + b)` never divides `6 * 3^b * (9^a - 8^a)`. -/
theorem mechanism1_no_dvd_below_S971 {a b : Nat}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hS : 2 * a + b < 971)
    (hlt : 3 ^ (2 * a + b) < 2 ^ (3 * a + 2 * b)) :
    ¬ ((2 ^ (3 * a + 2 * b) - 3 ^ (2 * a + b)) ∣ 6 * 3 ^ b * (9 ^ a - 8 ^ a)) := by
  intro hdvd
  rcases mechanism1_dvd_sub_pow9_pow8 ha hb hlt hdvd with ⟨hdvd_diff, hDlt⟩
  have hb_le2 := mechanism1_b_le_2_of_S_lt_971 ha hb hS hlt hDlt
  have hb12 : b = 1 ∨ b = 2 := by omega
  rcases hb12 with rfl | rfl
  · exact mechanism1_no_b1 ha hlt hdvd_diff
  · have h8lt9 : 8 ^ a < 9 ^ a := pow_lt_pow_left_pos_r5 (by decide : 8 < 9) ha
    have hDle : 2 ^ (3 * a + 4) - 3 ^ (2 * a + 2) ≤ 9 ^ a - 8 ^ a :=
      le_of_dvd_pos_r5 (by omega) hdvd_diff
    exact mechanism1_no_b2 ha hlt hDle

/-! ## Section 4: Global Rhin Reduction (`∀ a b ≥ 1`, `b ≤ 92 ⇒ S ≤ 570 < 971`) -/

private theorem nat_pow_add_one_mul_sub_le_r5 (a j : Nat) (hj : j ≤ a) :
    (a + 1) ^ j * (a - j) ≤ a ^ (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj_le : j ≤ a := by omega
    have hih := ih hj_le
    let d := a - (j + 1)
    have hd_eq : a - j = d + 1 := by dsimp [d]; omega
    have hstep : (a + 1) * d + (j + 1) = a * (a - j) := by
      rw [hd_eq, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
      dsimp [d]
      omega
    have hmul_le : (a + 1) * d ≤ a * (a - j) := by omega
    have h1 : (a + 1) ^ (j + 1) * (a - (j + 1)) = (a + 1) ^ j * ((a + 1) * d) := by
      rw [Nat.pow_succ (a + 1) j, Nat.mul_assoc]
    have h2 : (a + 1) ^ j * ((a + 1) * d) ≤ (a + 1) ^ j * (a * (a - j)) :=
      Nat.mul_le_mul_left ((a + 1) ^ j) hmul_le
    have h3 : (a + 1) ^ j * (a * (a - j)) = a * ((a + 1) ^ j * (a - j)) := by ac_rfl
    have h4 : a * ((a + 1) ^ j * (a - j)) ≤ a * a ^ (j + 1) :=
      Nat.mul_le_mul_left a hih
    have h5 : a * a ^ (j + 1) = a ^ (j + 1 + 1) := by
      rw [Nat.pow_succ a (j + 1)]; ac_rfl
    rw [h1]
    exact Nat.le_trans h2 (by rw [h3, ← h5]; exact h4)

private theorem pow_add_one_le_three_mul_pow14_r5 {b : Nat} (hb : 28 ≤ b) :
    (b + 1) ^ 14 ≤ 3 * b ^ 14 := by
  have hbern := nat_pow_add_one_mul_sub_le_r5 b 14 (by omega)
  have hb_le : b ≤ 3 * (b - 14) := by omega
  have h1 : (b + 1) ^ 14 * b ≤ (b + 1) ^ 14 * (3 * (b - 14)) :=
    Nat.mul_le_mul_left _ hb_le
  have h2 : (b + 1) ^ 14 * (3 * (b - 14)) = 3 * ((b + 1) ^ 14 * (b - 14)) := by ac_rfl
  have h3 : 3 * ((b + 1) ^ 14 * (b - 14)) ≤ 3 * b ^ 15 :=
    Nat.mul_le_mul_left 3 hbern
  have h4 : 3 * b ^ 15 = (3 * b ^ 14) * b := by
    rw [Nat.pow_succ b 14]; ac_rfl
  have hcomb : b * (b + 1) ^ 14 ≤ b * (3 * b ^ 14) := by
    rw [Nat.mul_comm b ((b + 1) ^ 14), Nat.mul_comm b (3 * b ^ 14)]
    omega
  exact Nat.le_of_mul_le_mul_left hcomb (by omega)

private theorem rhin_mechanism1_pow3_le : ∀ b : Nat, 93 ≤ b → 458 * (10 * b) ^ 14 ≤ 3 ^ b := by
  intro b hb
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_or_ge b 93 with hlt | hge
    · have hb_eq : b = 92 := by omega
      subst hb_eq
      decide
    · have hih := ih hge
      have hstep14 : (b + 1) ^ 14 ≤ 3 * b ^ 14 := pow_add_one_le_three_mul_pow14_r5 (by omega)
      have hmul : 458 * (10 * (b + 1)) ^ 14 ≤ 3 * (458 * (10 * b) ^ 14) := by
        rw [Nat.mul_pow, Nat.mul_pow]
        have h1 : 458 * (10 ^ 14 * (b + 1) ^ 14) ≤ 458 * (10 ^ 14 * (3 * b ^ 14)) :=
          Nat.mul_le_mul_left 458 (Nat.mul_le_mul_left (10 ^ 14) hstep14)
        have h2 : 458 * (10 ^ 14 * (3 * b ^ 14)) = 3 * (458 * (10 ^ 14 * b ^ 14)) := by ac_rfl
        omega
      have h3pow : 3 ^ (b + 1) = 3 * 3 ^ b := by rw [Nat.pow_succ]; ac_rfl
      rw [h3pow]
      exact Nat.le_trans hmul (Nat.mul_le_mul_left 3 hih)

/-- **Global Mechanism 1 Non-Existence Theorem (under `Log23IrrationalityMeasure 14 458`)**:
    for ALL `1 ≤ a`, `1 ≤ b` with `3^(2*a + b) < 2^(3*a + 2*b)` (arbitrary `m = a + b` and
    `P_exp = a`), `2^(3*a + 2*b) - 3^(2*a + b)` never divides `6 * 3^b * (9^a - 8^a)`. -/
theorem mechanism1_no_dvd_of_log23
    (hlog : Log23IrrationalityMeasure 14 458)
    {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hlt : 3 ^ (2 * a + b) < 2 ^ (3 * a + 2 * b)) :
    ¬ ((2 ^ (3 * a + 2 * b) - 3 ^ (2 * a + b)) ∣ 6 * 3 ^ b * (9 ^ a - 8 ^ a)) := by
  intro hdvd
  rcases mechanism1_dvd_sub_pow9_pow8 ha hb hlt hdvd with ⟨_, hDlt⟩
  have hsl := mechanism1_slope_lt hlt
  have hk_lt : 3 * a + 2 * b ≤ 10 * b := by omega
  have hS_lt : 5 * (2 * a + b) < 31 * b := hsl.2.2
  have hrhin := hlog.2 (3 * a + 2 * b) (2 * a + b) (by omega) (by omega) hlt
  have hk14 : (3 * a + 2 * b) ^ 14 ≤ (10 * b) ^ 14 := Nat.pow_le_pow_left hk_lt 14
  have hC_pos : 0 < 458 * (10 * b) ^ 14 :=
    Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  have h1 : 458 * (3 * a + 2 * b) ^ 14 * (2 ^ (3 * a + 2 * b) - 3 ^ (2 * a + b)) ≤
      458 * (10 * b) ^ 14 * (2 ^ (3 * a + 2 * b) - 3 ^ (2 * a + b)) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 458 hk14)
  have h2 : 458 * (10 * b) ^ 14 * (2 ^ (3 * a + 2 * b) - 3 ^ (2 * a + b)) <
      458 * (10 * b) ^ 14 * 3 ^ (2 * a) :=
    Nat.mul_lt_mul_of_pos_left hDlt hC_pos
  have h3S_eq : 3 ^ (2 * a + b) = 3 ^ (2 * a) * 3 ^ b := Nat.pow_add 3 (2 * a) b
  have h3b_lt : 3 ^ b < 458 * (10 * b) ^ 14 := by
    have hlt_prod : 3 ^ (2 * a) * 3 ^ b < 3 ^ (2 * a) * (458 * (10 * b) ^ 14) := by
      have hcomm : 458 * (10 * b) ^ 14 * 3 ^ (2 * a) = 3 ^ (2 * a) * (458 * (10 * b) ^ 14) := by
        ac_rfl
      omega
    exact Nat.lt_of_mul_lt_mul_left hlt_prod
  have hb_le92 : b ≤ 92 := by
    rcases Nat.lt_or_ge b 93 with hok | hge
    · omega
    · exfalso
      have hge3 := rhin_mechanism1_pow3_le b hge
      omega
  have hS_lt_971 : 2 * a + b < 971 := by omega
  exact mechanism1_no_dvd_below_S971 ha hb hS_lt_971 hlt hdvd

/-! ## Section 5: `ValidChain` Bridges (Rhin Box Unconditional, Global Rhin, and `iterT`) -/

private theorem validChain_rotated_mechanism1_dvd {a b : Nat}
    (ha : 1 ≤ a)
    (b0 : Block) (bs : List Block)
    (hu0 : 1 ≤ b0.u)
    (hvc : ValidChain (b0 :: bs) b0.r b0.u)
    (hrot : ∃ j : Nat, blockRE (rotateBlocks j (b0 :: bs)) = mechanism1RE a b) :
    3 ^ (2 * a + b) < 2 ^ (3 * a + 2 * b) ∧
    (2 ^ (3 * a + 2 * b) - 3 ^ (2 * a + b)) ∣ 6 * 3 ^ b * (9 ^ a - 8 ^ a) := by
  rcases hrot with ⟨j, hj⟩
  cases hrb : rotateBlocks j (b0 :: bs) with
  | nil =>
    exfalso
    rw [hrb] at hj
    cases a with
    | zero => omega
    | succ a' => simp [blockRE, mechanism1RE] at hj
  | cons d0 drest =>
    rw [hrb] at hj
    have hSd : sumR (d0 :: drest) = 2 * a + b := mechanism1_sumR_eq hj
    have hREd : sumRE (d0 :: drest) = 3 * a + 2 * b := mechanism1_sumRE_eq hj
    have hSb : sumR (b0 :: bs) = 2 * a + b := by
      have := sumR_rotateBlocks j (b0 :: bs)
      rw [hrb, hSd] at this
      exact this.symm
    have hREb : sumRE (b0 :: bs) = 3 * a + 2 * b := by
      have := sumRE_rotateBlocks j (b0 :: bs)
      rw [hrb, hREd] at this
      exact this.symm
    have hcm := m_block_cramer_master b0 bs hvc
    have hlt_orig : 3 ^ sumR (b0 :: bs) < 2 ^ sumRE (b0 :: bs) := hcm.2
    have hlt : 3 ^ (2 * a + b) < 2 ^ (3 * a + 2 * b) := by
      rwa [hSb, hREb] at hlt_orig
    have hweq := m_block_wave_sum_cycle_eq b0 bs hu0 hvc
    have hdvd_W_orig : (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) ∣ waveSum (b0 :: bs) := by
      refine ⟨2 ^ b0.r * b0.u - 1, ?_⟩
      rw [Nat.mul_sub_right_distrib]
      omega
    have hS_pos : 1 ≤ sumR (b0 :: bs) := by omega
    have hdvd_C_orig := (waveSum_dvd_iff_chainDelta_dvd b0 bs hS_pos hlt_orig).mp hdvd_W_orig
    have hdvd_C_rot := (m_block_divisibility_rotate_iff j b0 bs hS_pos hlt_orig).mp hdvd_C_orig
    rw [hrb, hSb, hREb] at hdvd_C_rot
    have hdvd_W_rot : (2 ^ (3 * a + 2 * b) - 3 ^ (2 * a + b)) ∣ waveSum (d0 :: drest) := by
      have hS_pos_d : 1 ≤ sumR (d0 :: drest) := by omega
      have hlt_d : 3 ^ sumR (d0 :: drest) < 2 ^ sumRE (d0 :: drest) := by
        rw [hSd, hREd]; exact hlt
      have hiff := waveSum_dvd_iff_chainDelta_dvd d0 drest hS_pos_d hlt_d
      rw [hSd, hREd] at hiff
      exact hiff.mpr hdvd_C_rot
    have hW_eq := mechanism1_waveSum_eq hj (Nat.le_of_lt hlt)
    rw [hW_eq] at hdvd_W_rot
    rcases hdvd_W_rot with ⟨q, hq⟩
    have hq_pos : 1 ≤ q := by
      cases q with
      | zero =>
        simp only [Nat.mul_zero] at hq
        have : 0 < 2 ^ (3 * a + 2 * b) - 3 ^ (2 * a + b) := by omega
        omega
      | succ _ => omega
    refine ⟨hlt, ⟨q - 1, ?_⟩⟩
    rw [Nat.mul_sub_left_distrib (2 ^ (3 * a + 2 * b) - 3 ^ (2 * a + b)) q 1, Nat.mul_one]
    omega

/-- **Explicit Unconditional Rhin-Box Non-Existence Theorem** (no Rhin needed!):
    any `ValidChain (b0 :: bs) b0.r b0.u` (`1 ≤ b0.u`) whose `(r, e)` signature is
    `[(2, 1)]^a ++ [(1, 1)]^b` or any cyclic rotation thereof with `1 ≤ a ≤ 41`, `1 ≤ b ≤ 79`
    (`m ≤ 120`, `S ≤ 161 < 971`) cannot exist. -/
theorem no_mechanism1_cycle_in_rhin_box_unconditional
    {a b : Nat} (ha : 1 ≤ a) (ha_max : a ≤ 41) (hb : 1 ≤ b) (hb_max : b ≤ 79)
    (b0 : Block) (bs : List Block)
    (hu0 : 1 ≤ b0.u)
    (hvc : ValidChain (b0 :: bs) b0.r b0.u)
    (hrot : ∃ j : Nat, blockRE (rotateBlocks j (b0 :: bs)) = mechanism1RE a b) :
    False := by
  rcases validChain_rotated_mechanism1_dvd ha b0 bs hu0 hvc hrot with ⟨hlt, hdvd⟩
  exact mechanism1_no_dvd_below_S971 ha hb (by omega) hlt hdvd

/-- **Global `ValidChain` Mechanism 1 Non-Existence Theorem** (`∀ a b ≥ 1`, including all
    cyclic rotations, under explicit `Log23IrrationalityMeasure 14 458`):
    no `ValidChain (b0 :: bs) b0.r b0.u` (`1 ≤ b0.u`) has `(r, e)` signature equal to
    a cyclic rotation of `[(2, 1)]^a ++ [(1, 1)]^b` for any `1 ≤ a`, `1 ≤ b`. -/
theorem no_mechanism1_validChain_of_log23
    (hlog : Log23IrrationalityMeasure 14 458)
    {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (b0 : Block) (bs : List Block)
    (hu0 : 1 ≤ b0.u)
    (hvc : ValidChain (b0 :: bs) b0.r b0.u)
    (hrot : ∃ j : Nat, blockRE (rotateBlocks j (b0 :: bs)) = mechanism1RE a b) :
    False := by
  rcases validChain_rotated_mechanism1_dvd ha b0 bs hu0 hvc hrot with ⟨hlt, hdvd⟩
  exact mechanism1_no_dvd_of_log23 hlog ha hb hlt hdvd

/-- **`iterT` Cycle Bridge Corollary**:
    Under `Log23IrrationalityMeasure 14 458`, any `iterT k n = n` cycle (`1 ≤ n`, `1 ≤ k`)
    decomposes via `iterT_cycle_to_validChain` into a `ValidChain (b0 :: rest) b0.r b0.u`
    whose `(r, e)` signature is never a cyclic rotation of `[(2, 1)]^a ++ [(1, 1)]^b`
    for any `1 ≤ a`, `1 ≤ b`. -/
theorem iterT_no_mechanism1_cycle_of_log23
    (hlog : Log23IrrationalityMeasure 14 458)
    {n k : Nat} (hn : 1 ≤ n) (hk : 1 ≤ k) (hcyc : iterT k n = n) :
    ∃ (b0 : Block) (rest : List Block) (t : Nat),
      t < k ∧
      iterT t n = 2 ^ b0.r * b0.u - 1 ∧
      (∀ b ∈ b0 :: rest, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) ∧
      b0.u % 2 = 1 ∧
      sumRE (b0 :: rest) = k ∧
      ValidChain (b0 :: rest) b0.r b0.u ∧
      (∀ a b : Nat, 1 ≤ a → 1 ≤ b →
        ¬ ∃ j : Nat, blockRE (rotateBlocks j (b0 :: rest)) = mechanism1RE a b) := by
  rcases iterT_cycle_to_validChain hn hk hcyc with
    ⟨b0, rest, t, ht_lt, hiter, hpos, hb0_odd, hsumRE, hvc, _⟩
  refine ⟨b0, rest, t, ht_lt, hiter, hpos, hb0_odd, hsumRE, hvc, ?_⟩
  intro a b ha hb hrot
  have hu0 : 1 ≤ b0.u := (hpos b0 (List.mem_cons_self _ _)).2.2
  exact no_mechanism1_validChain_of_log23 hlog ha hb b0 rest hu0 hvc hrot

end CollatzResearch
