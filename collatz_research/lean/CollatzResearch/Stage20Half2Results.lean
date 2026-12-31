import CollatzResearch.Stage19Half2Results

/-!
# Stage 20 Half-II Results: Track W (`No-Go #31`), Track X (`Theorem T4` Growing Neighborhood) (`Stage20Half2Results.lean`, Module #107)

Pure-`Init` Lean `v4.14.0` formalization (zero external axioms, zero Mathlib, zero `sorry`,
zero `native_decide`, zero `ofReduceBool`) of `ADMITTED_FOR_LEAN.module_107_half2_results`
(`theory/48RT_ADMISSION_VERDICT.md §§3, 5`):

1. **`S20-W-Helpers`** (Tier 1, `(d)`):
   - `inSwapNeighborhood_reverse_iff`: exact reversal closure of `InSwapNeighborhood k N r`
     for all `k ≥ 0` and `1 ≤ r < N`.
   - `untouched_cut_exists`: untouched circular cut decomposition for coprime `N > 2k + 1`
     (`≤ 2k + 1` signed `S`-unit terms `± 2^a * 3^b` with `a ≤ N - 2`, `b ≤ r - 1`).
   - `k1_sigma_nonzero_classification`: exhaustive `k = 1` classification for coprime `N > 3`,
     yielding `3` distinct forbidden wrap cuts, `3` distinct `2`-exponents `a0, a1, a2 ≤ N - 2`,
     exclusive sign patterns `(+, +, -)` / `(+, -, +)`, `|{b0, b1, b2}| ∈ {2, 3}` (`RT-VW-7`),
     and unconditional `2`-adic non-vanishing `v_2(Σ_c) = min(a0, a1, a2)`, `Σ_c ≠ 0`.
2. **`S20-W4-NoGo31-TrackWObstruction`** (`No-Go #31`, Tier 1, `(c)`):
   - `nogo31_k1_sigma_nonvanishing_and_divisibility_obstruction`: proves `Theorem T3` (`k ≥ 1`,
     even `k = 1`) cannot drop `Log23IrrationalityMeasure 14 458` via local swap-difference
     terms/signs, divisibility, all-rotation congruences, or reversal closure, encoding:
     `(5, 3)` `D = 5 | Σ_0, Σ_4` explicitly as touched wrap cuts (`wordC_wrap_swap`, `RT-VW-2`);
     unconstrained `3`-term `S`-unit `D | Σ` profiles at `(5, 3), (7, 4), (8, 5)`;
     all-rotation `q | D` witnesses `(13, 8)` (`swapAt (rotL 1 (dStar 13 8)) 6`, `q = 7`,
     cyclic palindrome, `x_min = 1907/233 ≥ 2`) and `(23, 14)` (`swapAt (rotL 1 (dStar 23 14)) 20`,
     `q = 79`, `x_min = 185503/45641 ≥ 2`) per `RT-VW-6`; and the infinite parametric family
     `(6*m + 1, 2)` `swapAt (dStar (6*m + 1) 2) 0` (`7 | 2^(6*m + 1) - 3^2` and
     `7 | wordC (rotL s W_m)` for all `s`, `m ≥ 1`).
3. **`S20-X-InfraAndScaling`** (Tier 1 except internal `rhin_closed_mono_primitive` Tier 2; `(d)`):
   - `bitLen_spec`, `natSqrt_spec`, `K_closed_mono`, `K_trackX`, `kappa_trackX`,
     local scaled minimal-period reduction (`repeatWord_inSwapNeighborhood_scaled`,
     `neighborhood_cycle_minimal_period_reduction_scaled`, avoiding Stage 19 `private` theorems
     per `RT-VW-4`), `farey_k_le_exclusion`, `kappa_nonprimitive_scaling`, and
     `rhin_closed_mono_primitive` (with exact `(m - 15) * k + (64 * m^2 + 97 * m + 21)` per `XY-E1`).
4. **`S20-X-TheoremT4-GrowingNeighborhood`** (`(b)`, `缩小 R`):
   - `theorem_T4_unconditional_below` (Tier 1 for `2*r ≤ N ∨ r < 623,217,985`),
   - `theorem_T4_growing_neighborhood_exclusion` (Tier 2 under `Log23IrrationalityMeasure 14 458`,
     ALL `1 ≤ r < N`, incl. `gcd > 1`, zero `BarinaVerifiedUpTo`),
   - `kappa_trackX_global_sqrt_lb` (`∀ r ≥ 1, 49 * (kappa_trackX r)^2 ≥ 9 * r ∧ 11 ≤ kappa_trackX r`,
     plus `s5_b2b_65_41` `28 ≥ kappa_trackX 41 = 11` non-exclusion check).
-/

namespace CollatzResearch

/-! ## Section 0: Local Pure-`Init` Helpers (`S20-W-Infra`, Tier 1, `(d)`) -/

private theorem list_getElem!_eq {α : Type _} [Inhabited α] (l : List α) (i : Nat) (h : i < l.length) :
    l[i]! = l[i]'h :=
  getElem!_pos l i h

private theorem sub_mul_w20 (a b c : Nat) : (a - b) * c = a * c - b * c := by
  by_cases h : b ≤ a
  · have : a = b + (a - b) := by omega
    conv => rhs; arg 1; rw [this, Nat.add_mul]
    omega
  · have ha : a ≤ b := by omega
    have h1 : a - b = 0 := by omega
    have h2 : a * c ≤ b * c := Nat.mul_le_mul_right c ha
    rw [h1, Nat.zero_mul]
    omega

private theorem gcd_bezout_w20 :
    ∀ b a : Nat, ∃ x y : Int, (a : Int) * x + (b : Int) * y = (Nat.gcd a b : Int)
  | 0, a => ⟨1, 0, by simp [Nat.gcd_zero_right]⟩
  | b + 1, a => by
    have hlt : a % (b + 1) < b + 1 := Nat.mod_lt a (Nat.succ_pos b)
    obtain ⟨x', y', hxy⟩ := gcd_bezout_w20 (a % (b + 1)) (b + 1)
    have hgcd : Nat.gcd a (b + 1) = Nat.gcd (b + 1) (a % (b + 1)) :=
      (Nat.gcd_comm a (b + 1)).trans ((Nat.gcd_rec (b + 1) a).trans (Nat.gcd_comm _ _))
    refine ⟨y', x' - ((a / (b + 1) : Nat) : Int) * y', ?_⟩
    have hdiv := Nat.div_add_mod a (b + 1)
    rw [hgcd, ← hxy]
    have h1 : (a : Int) * y' + ((b + 1 : Nat) : Int) * (x' - ((a / (b + 1) : Nat) : Int) * y') =
        ((b + 1 : Nat) : Int) * x' +
          (((a : Int) - ((b + 1 : Nat) : Int) * ((a / (b + 1) : Nat) : Int))) * y' := by
      rw [Int.mul_sub, Int.sub_mul, ← Int.mul_assoc]
      omega
    have hmod : (a : Int) - ((b + 1 : Nat) : Int) * ((a / (b + 1) : Nat) : Int) =
        ((a % (b + 1) : Nat) : Int) := by omega
    rw [h1, hmod]

private theorem dvd_of_gcd_one_dvd_mul_right_w20 {a b c : Nat}
    (hcop : Nat.gcd a b = 1) (hdvd : a ∣ c * b) : a ∣ c := by
  rcases hdvd with ⟨k, hk⟩
  obtain ⟨u, v, huv⟩ := gcd_bezout_w20 b a
  rw [hcop] at huv
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have h0b : Nat.gcd 0 b = b := Nat.gcd_zero_left b
    rw [h0b] at hcop; subst hcop
    simp at hk; subst hk; exact ⟨0, rfl⟩
  · have hk_int : (c : Int) * (b : Int) = (a : Int) * (k : Int) := by
      rw [← Int.natCast_mul, ← Int.natCast_mul, hk]
    have hmul : (c : Int) = (a : Int) * ((c : Int) * u + (k : Int) * v) := by
      have h1 : (c : Int) = (c : Int) * ((a : Int) * u + (b : Int) * v) := by
        rw [huv]; simp
      calc (c : Int) = (c : Int) * ((a : Int) * u + (b : Int) * v) := h1
        _ = (c : Int) * ((a : Int) * u) + (c : Int) * ((b : Int) * v) := Int.mul_add _ _ _
        _ = (a : Int) * ((c : Int) * u) + ((c : Int) * (b : Int)) * v := by
              rw [← Int.mul_assoc, Int.mul_comm (c : Int) (a : Int), Int.mul_assoc, Int.mul_assoc]
        _ = (a : Int) * ((c : Int) * u) + ((a : Int) * (k : Int)) * v := by rw [hk_int]
        _ = (a : Int) * ((c : Int) * u + (k : Int) * v) := by
              rw [Int.mul_add, Int.mul_assoc]
    have hdvd_int : (a : Int) ∣ (c : Int) := ⟨(c : Int) * u + (k : Int) * v, hmul⟩
    rcases hdvd_int with ⟨q, hq⟩
    cases q with
    | ofNat n =>
      refine ⟨n, ?_⟩
      have hq' : ((c : Nat) : Int) = ((a * n : Nat) : Int) := by
        rw [Int.natCast_mul]; exact hq
      exact Int.ofNat.inj hq'
    | negSucc n =>
      exfalso
      have hlt : (a : Int) * Int.negSucc n < 0 :=
        Int.mul_neg_of_pos_of_neg (Int.ofNat_pos.mpr ha) (Int.negSucc_lt_zero n)
      omega

private theorem getElem_congr_w20 {l : List Bool} {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (heq : i = j) : l[i]'hi = l[j]'hj := by
  subst heq; rfl

private theorem rotL_inv_w20 (d : List Bool) (s : Nat) (hd : 0 < d.length) :
    ∃ s' : Nat, s' < d.length ∧ rotL s' (rotL s d) = d := by
  let N := d.length
  let s' := (N - s % N) % N
  refine ⟨s', Nat.mod_lt _ hd, ?_⟩
  rw [rotL_add, ← rotL_mod (s + s') d]
  have hmod : (s + s') % N = 0 := by
    have hlt : s % N < N := Nat.mod_lt s hd
    have hs : s = (s / N) * N + s % N := by
      have := Nat.div_add_mod s N; rw [Nat.mul_comm] at this; exact this.symm
    by_cases h0 : s % N = 0
    · have hs' : s' = 0 := by dsimp [s']; rw [h0]; simp
      rw [hs', Nat.add_zero]; exact h0
    · have hs' : s' = N - s % N := by dsimp [s']; exact Nat.mod_eq_of_lt (by omega)
      rw [hs']
      have heq : s + (N - s % N) = (s / N + 1) * N := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [heq, Nat.mul_mod_left]
  rw [hmod, rotL_zero]

private theorem rotL_reverse_eq_w20 (u : List Bool) (s : Nat) (hu : 0 < u.length) :
    (rotL s u).reverse = rotL ((u.length - s % u.length) % u.length) u.reverse := by
  let N := u.length
  let s' := (N - s % N) % N
  apply List.ext_getElem
  · rw [List.length_reverse, rotL_length, rotL_length, List.length_reverse]
  · intro j hj1 hj2
    have hjN : j < N := by rw [List.length_reverse, rotL_length] at hj1; exact hj1
    rw [List.getElem_reverse]
    have hlen1 : (rotL s u).length - 1 - j = N - 1 - j := by rw [rotL_length]
    rw [getElem_congr_w20 (by rw [rotL_length]; omega) (by rw [rotL_length]; omega) hlen1]
    rw [rotL_getElem s u (N - 1 - j) (by rw [rotL_length]; omega)]
    rw [rotL_getElem s' u.reverse j (by rw [rotL_length, List.length_reverse]; exact hjN)]
    rw [List.getElem_reverse]
    congr 1
    rw [List.length_reverse]
    let A := (s' + j) % N
    let B := (s + (N - 1 - j)) % N
    have hA : A < N := Nat.mod_lt _ hu
    have hB : B < N := Nat.mod_lt _ hu
    have hsum_mod : (A + B) % N = (s' + s + (N - 1)) % N := by
      dsimp [A, B]
      rw [← Nat.add_mod]
      congr 1
      omega
    have hss' : (s' + s) % N = 0 := by
      have hlt : s % N < N := Nat.mod_lt s hu
      have hs : s = (s / N) * N + s % N := by
        have := Nat.div_add_mod s N; rw [Nat.mul_comm] at this; exact this.symm
      by_cases h0 : s % N = 0
      · have hs' : s' = 0 := by dsimp [s']; rw [h0]; simp
        rw [hs', Nat.zero_add]; exact h0
      · have hs' : s' = N - s % N := by dsimp [s']; exact Nat.mod_eq_of_lt (by omega)
        rw [hs']
        have heq : N - s % N + s = (s / N + 1) * N := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [heq, Nat.mul_mod_left]
    have hmod_N1 : (s' + s + (N - 1)) % N = N - 1 := by
      rw [Nat.add_mod, hss', Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hmod_N1] at hsum_mod
    have hdiv := Nat.div_add_mod (A + B) N
    rw [hsum_mod] at hdiv
    have hq : (A + B) / N = 0 := by
      rcases Nat.eq_zero_or_pos ((A + B) / N) with h0 | hpos
      · exact h0
      · have hge : N ≤ N * ((A + B) / N) := Nat.le_mul_of_pos_right N hpos
        omega
    rw [hq, Nat.mul_zero, Nat.zero_add] at hdiv
    have hAB_sum : A + B = N - 1 := hdiv.symm
    dsimp [A, B, N] at hAB_sum ⊢
    omega

private theorem ceil_add_floor_compl_w20 (N r t : Nat) (hN : 1 ≤ N) (ht : t ≤ N) :
    (t * r + N - 1) / N + ((N - t) * r) / N = r := by
  have hsum : t * r + (N - t) * r = r * N := by
    rw [← Nat.add_mul, show t + (N - t) = N by omega, Nat.mul_comm]
  let rem := (t * r) % N
  let q := (t * r) / N
  have hdiv : t * r = q * N + rem := by
    have := Nat.div_add_mod (t * r) N; rw [Nat.mul_comm] at this; exact this.symm
  by_cases hrem0 : rem = 0
  · have hceil : (t * r + N - 1) / N = q := by
      rw [hdiv, hrem0, Nat.add_zero, Nat.add_comm (q * N) N, Nat.add_comm N (q * N), Nat.add_sub_assoc hN,
          Nat.add_comm (q * N) (N - 1), Nat.add_mul_div_right _ _ hN,
          Nat.div_eq_of_lt (by omega : N - 1 < N), Nat.zero_add]
    have hfl_arg : (N - t) * r = (r - q) * N := by
      have : (N - t) * r = r * N - q * N := by omega
      rw [this, sub_mul_w20 r q N]
    have hfloor : (N - t) * r / N = r - q := by
      rw [hfl_arg, Nat.mul_div_left (r - q) hN]
    have hq_le : q ≤ r := by
      have h1 : q * N ≤ r * N := by omega
      rcases Nat.lt_or_ge r q with hlt | hle
      · exfalso
        have : r * N < q * N := Nat.mul_lt_mul_of_pos_right hlt hN
        omega
      · exact hle
    rw [hceil, hfloor]
    omega
  · have hrem_pos : 1 ≤ rem := Nat.pos_of_ne_zero hrem0
    have hrem_lt : rem < N := Nat.mod_lt (t * r) hN
    have hq_lt : q < r := by
      have h1 : q * N < r * N := by omega
      rcases Nat.lt_or_ge q r with hlt | hle
      · exact hlt
      · exfalso
        have : r * N ≤ q * N := Nat.mul_le_mul_right N hle
        omega
    have hceil : (t * r + N - 1) / N = q + 1 := by
      rw [hdiv, show q * N + rem + N - 1 = (rem - 1) + (q + 1) * N by
        rw [Nat.add_mul, Nat.one_mul]; omega,
        Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt (by omega : rem - 1 < N), Nat.zero_add]
    have hfl_arg : (N - t) * r = (N - rem) + (r - q - 1) * N := by
      have hsum_rem : (N - t) * r + rem = r * N - q * N := by omega
      have h1 : (r - q - 1) * N + N = r * N - q * N := by
        rw [← Nat.add_one_mul, show r - q - 1 + 1 = r - q by omega, sub_mul_w20 r q N]
      omega
    have hfloor : (N - t) * r / N = r - q - 1 := by
      rw [hfl_arg, Nat.add_mul_div_right _ _ hN,
          Nat.div_eq_of_lt (by omega : N - rem < N), Nat.zero_add]
    rw [hceil, hfloor]
    omega

private theorem dStar_reverse_eq_dChrLo_w20 (N r : Nat) (hr : 1 ≤ r) (hrN : r < N) :
    (dStar N r).reverse = dChrLo N r := by
  have hN : 1 ≤ N := by omega
  apply List.ext_getElem
  · rw [List.length_reverse, dStar_length, dChrLo_length]
  · intro j hj1 hj2
    have hjN : j < N := by rw [dChrLo_length] at hj2; exact hj2
    rw [List.getElem_reverse]
    have hidx : (dStar N r).length - 1 - j = N - 1 - j := by rw [dStar_length]
    rw [getElem_congr_w20 (by rw [dStar_length]; omega) (by rw [dStar_length]; omega) hidx]
    simp only [dStar, dChrLo, List.getElem_map, List.getElem_range]
    have hc1 := ceil_add_floor_compl_w20 N r (N - 1 - j) hN (by omega)
    have hc2 := ceil_add_floor_compl_w20 N r (N - j) hN (by omega)
    have heq1 : N - (N - 1 - j) = j + 1 := by omega
    have heq2 : N - (N - j) = j := by omega
    have heq3 : N - 1 - j + 1 = N - j := by omega
    rw [heq1] at hc1
    rw [heq2] at hc2
    rw [heq3]
    by_cases hlt : j * r / N < (j + 1) * r / N <;> simp [hlt] <;> omega

private theorem dStar_ends_w20 (N r : Nat) (hr : 1 ≤ r) (hrN : r < N) :
    (dStar N r)[0]'(by rw [dStar_length]; omega) = true ∧
    (dStar N r)[N - 1]'(by rw [dStar_length]; omega) = false ∧
    (dChrLo N r)[0]'(by rw [dChrLo_length]; omega) = false ∧
    (dChrLo N r)[N - 1]'(by rw [dChrLo_length]; omega) = true := by
  have hN : 1 ≤ N := by omega
  simp only [dStar, dChrLo, List.getElem_map, List.getElem_range, decide_eq_true_eq,
    decide_eq_false_iff_not, Nat.zero_mul, Nat.zero_add, Nat.one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 : (N - 1) / N = 0 := Nat.div_eq_of_lt (by omega)
    have h1 : 1 ≤ (r + N - 1) / N :=
      (Nat.le_div_iff_mul_le hN).mpr (by rw [Nat.one_mul]; omega)
    omega
  · have heq : N - 1 + 1 = N := by omega
    rw [heq]
    have hnr : N * r + N - 1 = (N - 1) + r * N := by rw [Nat.mul_comm]; omega
    have hR : (N * r + N - 1) / N = r := by
      rw [hnr, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hL_arg : (N - 1) * r + N - 1 = (N - 1 - r) + r * N := by
      have hrN_mul : r ≤ r * N := Nat.le_mul_of_pos_right r hN
      have hsub := sub_mul_w20 N 1 r
      rw [Nat.one_mul, Nat.mul_comm N r] at hsub
      rw [hsub]
      omega
    have hL : ((N - 1) * r + N - 1) / N = r := by
      rw [hL_arg, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    omega
  · have h0 : 0 / N = 0 := Nat.zero_div N
    have h1 : r / N = 0 := Nat.div_eq_of_lt hrN
    omega
  · have heq : N - 1 + 1 = N := by omega
    rw [heq, Nat.mul_comm N r, Nat.mul_div_left r hN]
    have hL : (N - 1) * r < r * N := by
      have hrN_mul : r ≤ r * N := Nat.le_mul_of_pos_right r hN
      rw [sub_mul_w20, Nat.one_mul, Nat.mul_comm N r]
      omega
    exact (Nat.div_lt_iff_lt_mul hN).mpr hL

private theorem dStar_dChrLo_inner_eq_w20 (N r : Nat) (_hr : 1 ≤ r) (hrN : r < N)
    (hcop : Nat.gcd N r = 1) (j : Nat) (hj1 : 1 ≤ j) (hj2 : j ≤ N - 2) :
    (dStar N r)[j]'(by rw [dStar_length]; omega) =
      (dChrLo N r)[j]'(by rw [dChrLo_length]; omega) := by
  have hN : 1 ≤ N := by omega
  have hceil : ∀ t : Nat, 1 ≤ t → t ≤ N - 1 → (t * r + N - 1) / N = t * r / N + 1 := by
    intro t ht1 ht2
    have hndvd : ¬ N ∣ t * r := by
      intro hdvd
      have hdvd_t : N ∣ t := dvd_of_gcd_one_dvd_mul_right_w20 hcop hdvd
      have hle : N ≤ t := Nat.le_of_dvd ht1 hdvd_t
      omega
    have hrem_pos : 1 ≤ (t * r) % N := by
      have h0 : (t * r) % N ≠ 0 := fun hz => hndvd (Nat.dvd_of_mod_eq_zero hz)
      omega
    have hrem_lt : (t * r) % N < N := Nat.mod_lt _ hN
    have hdiv : t * r = (t * r / N) * N + (t * r) % N := by
      have := Nat.div_add_mod (t * r) N
      rw [Nat.mul_comm] at this
      exact this.symm
    conv =>
      lhs
      rw [hdiv, show (t * r / N) * N + (t * r) % N + N - 1 =
          ((t * r) % N - 1) + (t * r / N + 1) * N by
        rw [Nat.add_mul, Nat.one_mul]; omega]
      rw [Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  simp only [dStar, dChrLo, List.getElem_map, List.getElem_range]
  rw [hceil j hj1 (by omega), hceil (j + 1) (by omega) (by omega)]
  by_cases hlt : j * r / N < (j + 1) * r / N <;> simp [hlt] <;> omega

private theorem christoffel_1u0_0u1_w20 (N r : Nat) (hr : 1 ≤ r) (hrN : r < N)
    (hcop : Nat.gcd N r = 1) :
    let u := ((dStar N r).drop 1).take (N - 2)
    u.length = N - 2 ∧ ones u = r - 1 ∧
    dStar N r = [true] ++ u ++ [false] ∧
    dChrLo N r = [false] ++ u ++ [true] := by
  intro u
  have hN2 : 2 ≤ N := by omega
  have hu_len : u.length = N - 2 := by
    simp only [u, List.length_take, List.length_drop, dStar_length]
    omega
  have hu_get : ∀ i (hi : i < N - 2),
      u[i]'(by rw [hu_len]; exact hi) = (dStar N r)[i + 1]'(by rw [dStar_length]; omega) := by
    intro i hi
    simp only [u]
    rw [List.getElem_take, List.getElem_drop]
    congr 1
    omega
  have hends := dStar_ends_w20 N r hr hrN
  have hdStar_eq : dStar N r = [true] ++ u ++ [false] := by
    apply List.ext_getElem
    · rw [dStar_length, List.length_append, List.length_append, hu_len]
      simp; omega
    · intro j hj1 hj2
      have hjN : j < N := by rw [dStar_length] at hj1; exact hj1
      by_cases hj0 : j = 0
      · subst hj0; rw [hends.1]; simp
      · by_cases hjN1 : j = N - 1
        · subst hjN1
          rw [hends.2.1]
          have hlen1 : ([true] ++ u).length = N - 1 := by simp [hu_len]; omega
          rw [List.getElem_append_right (by omega)]
          simp [hlen1]
        · have hlen1 : ([true] ++ u).length = N - 1 := by simp [hu_len]; omega
          rw [List.getElem_append_left (by omega)]
          rw [List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
          simp only [List.length_cons, List.length_nil]
          exact (hu_get (j - 1) (by omega) |>.trans (by congr 1; omega)).symm
  have hdChrLo_eq : dChrLo N r = [false] ++ u ++ [true] := by
    apply List.ext_getElem
    · rw [dChrLo_length, List.length_append, List.length_append, hu_len]
      simp; omega
    · intro j hj1 hj2
      have hjN : j < N := by rw [dChrLo_length] at hj1; exact hj1
      by_cases hj0 : j = 0
      · subst hj0; rw [hends.2.2.1]; simp
      · by_cases hjN1 : j = N - 1
        · subst hjN1
          rw [hends.2.2.2]
          have hlen1 : ([false] ++ u).length = N - 1 := by simp [hu_len]; omega
          rw [List.getElem_append_right (by omega)]
          simp [hlen1]
        · have hj1' : 1 ≤ j := by omega
          have hj2' : j ≤ N - 2 := by omega
          have hlen1 : ([false] ++ u).length = N - 1 := by simp [hu_len]; omega
          rw [List.getElem_append_left (by omega)]
          rw [List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
          simp only [List.length_cons, List.length_nil]
          rw [← dStar_dChrLo_inner_eq_w20 N r hr hrN hcop j hj1' hj2']
          exact (hu_get (j - 1) (by omega) |>.trans (by congr 1; omega)).symm
  have hones_u : ones u = r - 1 := by
    have ho := dStar_ones N r (by omega) (by omega)
    rw [hdStar_eq, ones_append, ones_append, show ones [true] = 1 by decide,
        show ones [false] = 0 by decide] at ho
    omega
  exact ⟨hu_len, hones_u, hdStar_eq, hdChrLo_eq⟩

private theorem rotL_one_ends_w20 (a b : Bool) (u : List Bool) :
    rotL 1 ([a] ++ u ++ [b]) = u ++ [b, a] := by
  unfold rotL
  have hne : ([a] ++ u ++ [b]).length ≠ 0 := by simp
  simp only [hne, ↓reduceIte]
  have hlen : 1 < ([a] ++ u ++ [b]).length := by simp
  rw [Nat.mod_eq_of_lt hlen]
  simp [List.drop_append, List.take_append]

private theorem rotL_split_append_w20 (c : Nat) (d1 xy d2 : List Bool)
    (hc : c ≤ d1.length) :
    rotL c (d1 ++ xy ++ d2) = d1.drop c ++ xy ++ (d2 ++ d1.take c) := by
  have hlen : (d1 ++ xy ++ d2).length = d1.length + xy.length + d2.length := by
    simp [List.length_append, Nat.add_assoc]
  by_cases h0 : (d1 ++ xy ++ d2).length = 0
  · have hsum : d1.length + xy.length + d2.length = 0 := by omega
    have hd1 : d1 = [] := List.length_eq_zero.mp (by omega)
    have hxy : xy = [] := List.length_eq_zero.mp (by omega)
    have hd2 : d2 = [] := List.length_eq_zero.mp (by omega)
    subst hd1; subst hxy; subst hd2; simp [rotL]
  · by_cases hce : c = (d1 ++ xy ++ d2).length
    · have hxy0 : xy.length = 0 := by omega
      have hd20 : d2.length = 0 := by omega
      have hxy : xy = [] := List.length_eq_zero.mp hxy0
      have hd2 : d2 = [] := List.length_eq_zero.mp hd20
      subst hxy; subst hd2
      simp only [List.append_nil]
      have hc' : c = d1.length := by simp at hce; exact hce
      rw [hc', ← rotL_mod d1.length d1, Nat.mod_self, rotL_zero, List.drop_length, List.take_length]
      simp
    · have hlt : c < (d1 ++ xy ++ d2).length := by omega
      unfold rotL
      simp only [h0, ↓reduceIte, Nat.mod_eq_of_lt hlt]
      rw [List.append_assoc d1 xy d2, List.drop_append_of_le_length hc,
          List.take_append_of_le_length hc]
      simp only [List.append_assoc]

private theorem rotL_split_append_right_w20 (c : Nat) (d1 xy d2 : List Bool)
    (hc1 : d1.length + xy.length ≤ c) (hc2 : c ≤ d1.length + xy.length + d2.length) :
    rotL c (d1 ++ xy ++ d2) =
      (d2.drop (c - (d1.length + xy.length)) ++ d1) ++ xy ++
        d2.take (c - (d1.length + xy.length)) := by
  have hlen : (d1 ++ xy ++ d2).length = d1.length + xy.length + d2.length := by
    simp [List.length_append, Nat.add_assoc]
  by_cases h0 : (d1 ++ xy ++ d2).length = 0
  · have hsum : d1.length + xy.length + d2.length = 0 := by omega
    have hd1 : d1 = [] := List.length_eq_zero.mp (by omega)
    have hxy : xy = [] := List.length_eq_zero.mp (by omega)
    have hd2 : d2 = [] := List.length_eq_zero.mp (by omega)
    subst hd1; subst hxy; subst hd2; simp [rotL]
  · by_cases hce : c = (d1 ++ xy ++ d2).length
    · rw [hce, ← rotL_mod _ _, Nat.mod_self, rotL_zero]
      have hd2 : (d1 ++ xy ++ d2).length - (d1.length + xy.length) = d2.length := by omega
      rw [hd2, List.drop_length, List.take_length]
      simp [List.append_assoc]
    · have hlt : c < (d1 ++ xy ++ d2).length := by omega
      unfold rotL
      simp only [h0, ↓reduceIte, Nat.mod_eq_of_lt hlt]
      have hlen1 : (d1 ++ xy).length = d1.length + xy.length := List.length_append d1 xy
      have hc_split : c = (d1 ++ xy).length + (c - (d1.length + xy.length)) := by omega
      conv => lhs; rw [hc_split, List.drop_append, List.take_append]
      simp only [List.append_assoc]

private theorem rotL_split_wrap_w20 (c : Nat) (x y : Bool) (w : List Bool)
    (hc1 : 1 ≤ c) (hc2 : c ≤ w.length + 1) :
    rotL c ([x] ++ w ++ [y]) = w.drop (c - 1) ++ [y, x] ++ w.take (c - 1) := by
  have hne : ([x] ++ w ++ [y]).length ≠ 0 := by simp [List.length_append]
  have hlt : c < ([x] ++ w ++ [y]).length := by simp [List.length_append]; omega
  unfold rotL
  simp only [hne, ↓reduceIte, Nat.mod_eq_of_lt hlt]
  have htake : ([x] ++ w ++ [y]).take c = [x] ++ w.take (c - 1) := by
    have hlen1 : ([x] ++ w).length = w.length + 1 := by simp
    have h1 : ([x] : List Bool).length = 1 := rfl
    have hc_eq : c = ([x] : List Bool).length + (c - 1) := by omega
    rw [List.take_append_of_le_length (by rw [hlen1]; exact hc2)]
    conv => lhs; rw [hc_eq]
    rw [List.take_append]
  have hdrop : ([x] ++ w ++ [y]).drop c = w.drop (c - 1) ++ [y] := by
    have hlen1 : ([x] ++ w).length = w.length + 1 := by simp
    have h1 : ([x] : List Bool).length = 1 := rfl
    have hc_eq : c = ([x] : List Bool).length + (c - 1) := by omega
    rw [List.drop_append_of_le_length (by rw [hlen1]; exact hc2)]
    conv => lhs; arg 1; rw [hc_eq]
    rw [List.drop_append]
  rw [htake, hdrop]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem cyclicAdjSwap_cut_diff_w20 {u v : List Bool} (h : CyclicAdjSwap u v)
    (hN : 2 ≤ u.length) :
    ∃ bad : Nat, bad < u.length ∧
      ∀ c < u.length, c ≠ bad →
        ∃ (sgn : Int) (a b : Nat),
          (sgn = 1 ∨ sgn = -1) ∧ a ≤ u.length - 2 ∧ b ≤ ones u - 1 ∧
          (wordC (rotL c u) : Int) - (wordC (rotL c v) : Int) =
            sgn * ((2 ^ a * 3 ^ b : Nat) : Int) := by
  cases h with
  | interior_10 d1 d2 =>
    have hlen : (d1 ++ [true, false] ++ d2).length = d1.length + 2 + d2.length := by
      simp only [List.length_append, List.length_cons, List.length_nil]
    have hones : ones (d1 ++ [true, false] ++ d2) = ones d1 + 1 + ones d2 := by
      simp only [ones_append, ones]
    refine ⟨d1.length + 1, by omega, fun c hc hne => ?_⟩
    by_cases hcle : c ≤ d1.length
    · have hu := rotL_split_append_w20 c d1 [true, false] d2 hcle
      have hv := rotL_split_append_w20 c d1 [false, true] d2 hcle
      have hsw := wordC_swap (d1.drop c) (d2 ++ d1.take c)
      rw [hu, hv]
      refine ⟨-1, (d1.drop c).length, ones (d2 ++ d1.take c), Or.inr rfl, ?_, ?_, ?_⟩
      · simp only [List.length_drop]; omega
      · have : ones (d1.take c) ≤ ones d1 := by
          have := ones_append (d1.take c) (d1.drop c)
          rw [List.take_append_drop] at this
          omega
        rw [ones_append]; omega
      · rw [hsw, Int.natCast_add]; omega
    · have hcge : d1.length + 2 ≤ c := by omega
      have hc2 : c ≤ d1.length + [true, false].length + d2.length := by
        simp only [List.length_cons, List.length_nil]; omega
      have hu := rotL_split_append_right_w20 c d1 [true, false] d2 (by simp; omega) hc2
      have hv := rotL_split_append_right_w20 c d1 [false, true] d2 (by simp; omega) hc2
      have hlen_tf : ([true, false] : List Bool).length = 2 := rfl
      have hlen_ft : ([false, true] : List Bool).length = 2 := rfl
      rw [hlen_tf] at hu; rw [hlen_ft] at hv
      have hsw := wordC_swap (d2.drop (c - (d1.length + 2)) ++ d1) (d2.take (c - (d1.length + 2)))
      rw [hu, hv]
      refine ⟨-1, (d2.drop (c - (d1.length + 2)) ++ d1).length, ones (d2.take (c - (d1.length + 2))),
        Or.inr rfl, ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_drop, hlen_tf]; omega
      · have : ones (d2.take (c - (d1.length + 2))) ≤ ones d2 := by
          have := ones_append (d2.take (c - (d1.length + 2))) (d2.drop (c - (d1.length + 2)))
          rw [List.take_append_drop] at this
          omega
        omega
      · rw [hsw, Int.natCast_add]; omega
  | interior_01 d1 d2 =>
    have hlen : (d1 ++ [false, true] ++ d2).length = d1.length + 2 + d2.length := by
      simp only [List.length_append, List.length_cons, List.length_nil]
    have hones : ones (d1 ++ [false, true] ++ d2) = ones d1 + 1 + ones d2 := by
      simp only [ones_append, ones]
    refine ⟨d1.length + 1, by omega, fun c hc hne => ?_⟩
    by_cases hcle : c ≤ d1.length
    · have hu := rotL_split_append_w20 c d1 [false, true] d2 hcle
      have hv := rotL_split_append_w20 c d1 [true, false] d2 hcle
      have hsw := wordC_swap (d1.drop c) (d2 ++ d1.take c)
      rw [hu, hv]
      refine ⟨1, (d1.drop c).length, ones (d2 ++ d1.take c), Or.inl rfl, ?_, ?_, ?_⟩
      · simp only [List.length_drop]; omega
      · have : ones (d1.take c) ≤ ones d1 := by
          have := ones_append (d1.take c) (d1.drop c)
          rw [List.take_append_drop] at this
          omega
        rw [ones_append]; omega
      · rw [hsw, Int.natCast_add]; omega
    · have hcge : d1.length + 2 ≤ c := by omega
      have hc2 : c ≤ d1.length + [false, true].length + d2.length := by
        simp only [List.length_cons, List.length_nil]; omega
      have hu := rotL_split_append_right_w20 c d1 [false, true] d2 (by simp; omega) hc2
      have hv := rotL_split_append_right_w20 c d1 [true, false] d2 (by simp; omega) hc2
      have hlen_ft : ([false, true] : List Bool).length = 2 := rfl
      have hlen_tf : ([true, false] : List Bool).length = 2 := rfl
      rw [hlen_ft] at hu; rw [hlen_tf] at hv
      have hsw := wordC_swap (d2.drop (c - (d1.length + 2)) ++ d1) (d2.take (c - (d1.length + 2)))
      rw [hu, hv]
      refine ⟨1, (d2.drop (c - (d1.length + 2)) ++ d1).length, ones (d2.take (c - (d1.length + 2))),
        Or.inl rfl, ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_drop, hlen_ft]; omega
      · have : ones (d2.take (c - (d1.length + 2))) ≤ ones d2 := by
          have := ones_append (d2.take (c - (d1.length + 2))) (d2.drop (c - (d1.length + 2)))
          rw [List.take_append_drop] at this
          omega
        omega
      · rw [hsw, Int.natCast_add]; omega
  | wrap_10 w =>
    have hlen : ([true] ++ w ++ [false]).length = w.length + 2 := by
      simp [List.length_append]
    have hones : ones ([true] ++ w ++ [false]) = 1 + ones w := by
      have ho1 : ones [true] = 1 := rfl
      have ho0 : ones [false] = 0 := rfl
      rw [ones_append, ones_append, ho1, ho0]; omega
    refine ⟨0, by omega, fun c hc hne => ?_⟩
    have hc1 : 1 ≤ c := by omega
    have hc2 : c ≤ w.length + 1 := by omega
    have hu := rotL_split_wrap_w20 c true false w hc1 hc2
    have hv := rotL_split_wrap_w20 c false true w hc1 hc2
    have hsw := wordC_swap (w.drop (c - 1)) (w.take (c - 1))
    rw [hu, hv]
    refine ⟨1, (w.drop (c - 1)).length, ones (w.take (c - 1)), Or.inl rfl, ?_, ?_, ?_⟩
    · simp only [List.length_drop]; omega
    · have : ones (w.take (c - 1)) ≤ ones w := by
        have := ones_append (w.take (c - 1)) (w.drop (c - 1))
        rw [List.take_append_drop] at this
        omega
      omega
    · rw [hsw, Int.natCast_add]; omega
  | wrap_01 w =>
    have hlen : ([false] ++ w ++ [true]).length = w.length + 2 := by
      simp [List.length_append]
    have hones : ones ([false] ++ w ++ [true]) = ones w + 1 := by
      have ho1 : ones [true] = 1 := rfl
      have ho0 : ones [false] = 0 := rfl
      rw [ones_append, ones_append, ho0, ho1]; omega
    refine ⟨0, by omega, fun c hc hne => ?_⟩
    have hc1 : 1 ≤ c := by omega
    have hc2 : c ≤ w.length + 1 := by omega
    have hu := rotL_split_wrap_w20 c false true w hc1 hc2
    have hv := rotL_split_wrap_w20 c true false w hc1 hc2
    have hsw := wordC_swap (w.drop (c - 1)) (w.take (c - 1))
    rw [hu, hv]
    refine ⟨-1, (w.drop (c - 1)).length, ones (w.take (c - 1)), Or.inr rfl, ?_, ?_, ?_⟩
    · simp only [List.length_drop]; omega
    · have : ones (w.take (c - 1)) ≤ ones w := by
        have := ones_append (w.take (c - 1)) (w.drop (c - 1))
        rw [List.take_append_drop] at this
        omega
      omega
    · rw [hsw, Int.natCast_add]; omega

private theorem foldl_terms_append (l1 l2 : List (Int × Nat × Nat)) :
    (l1 ++ l2).foldl (fun acc t => acc + t.1 * ((2 ^ t.2.1 * 3 ^ t.2.2 : Nat) : Int)) 0 =
      l1.foldl (fun acc t => acc + t.1 * ((2 ^ t.2.1 * 3 ^ t.2.2 : Nat) : Int)) 0 +
      l2.foldl (fun acc t => acc + t.1 * ((2 ^ t.2.1 * 3 ^ t.2.2 : Nat) : Int)) 0 := by
  let f : Int → Int × Nat × Nat → Int := fun acc t => acc + t.1 * ((2 ^ t.2.1 * 3 ^ t.2.2 : Nat) : Int)
  have hshift : ∀ (xs : List (Int × Nat × Nat)) (init : Int),
      xs.foldl f init = init + xs.foldl f 0 := by
    intro xs
    induction xs with
    | nil => intro init; simp [f]
    | cons x rest ih =>
      intro init
      simp only [List.foldl_cons]
      rw [ih (f init x), ih (f 0 x)]
      dsimp [f]; omega
  rw [List.foldl_append, hshift l2 _]

private theorem cyclicSwapSteps_cut_diff_w20 :
    ∀ (k : Nat) (u v : List Bool),
      CyclicSwapSteps k u v → 2 ≤ u.length →
      ∃ bad : List Nat, bad.length ≤ k ∧
        ∀ c < u.length, c ∉ bad →
          ∃ terms : List (Int × Nat × Nat), terms.length ≤ k ∧
            (∀ t ∈ terms, (t.1 = 1 ∨ t.1 = -1) ∧ t.2.1 ≤ u.length - 2 ∧ t.2.2 ≤ ones u - 1) ∧
            (wordC (rotL c u) : Int) - (wordC (rotL c v) : Int) =
              terms.foldl (fun acc t => acc + t.1 * ((2 ^ t.2.1 * 3 ^ t.2.2 : Nat) : Int)) 0 := by
  intro k u v hsteps hu
  induction hsteps with
  | refl d =>
    refine ⟨[], by simp, fun c _ _ => ⟨[], by simp, by simp, by simp⟩⟩
  | @step k' a b c' hab hbc ih =>
    have hb_len : b.length = a.length := hab.length_eq.symm
    have hb_ones : ones b = ones a := hab.ones_eq.symm
    obtain ⟨bad1, hbad1, hdiff1⟩ := cyclicAdjSwap_cut_diff_w20 hab hu
    obtain ⟨bad2, hbad2, hdiff2⟩ := ih (by omega)
    refine ⟨bad1 :: bad2, by simp; omega, fun c hc hnot => ?_⟩
    have hnot1 : c ≠ bad1 := fun heq => hnot (by simp [heq])
    have hnot2 : c ∉ bad2 := fun hmem => hnot (by simp [hmem])
    obtain ⟨sgn, a0, b0, hsgn, ha0, hb0, heq1⟩ := hdiff1 c hc hnot1
    obtain ⟨terms, htl, htm, heq2⟩ := hdiff2 c (by omega) hnot2
    refine ⟨(sgn, a0, b0) :: terms, by simp; omega, ?_, ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact ⟨hsgn, ha0, hb0⟩
      · have h := htm t ht'
        rw [hb_len, hb_ones] at h
        exact h
    · have hcons : ((sgn, a0, b0) :: terms).foldl
          (fun acc t => acc + t.1 * ((2 ^ t.2.1 * 3 ^ t.2.2 : Nat) : Int)) 0 =
          sgn * ((2 ^ a0 * 3 ^ b0 : Nat) : Int) +
          terms.foldl (fun acc t => acc + t.1 * ((2 ^ t.2.1 * 3 ^ t.2.2 : Nat) : Int)) 0 := by
        have := foldl_terms_append [(sgn, a0, b0)] terms
        simpa using this
      rw [hcons, ← heq1, ← heq2]
      omega

private theorem exists_nat_lt_not_mem (N : Nat) (bad : List Nat) (h : bad.length < N) :
    ∃ c : Nat, c < N ∧ c ∉ bad := by
  have hex : ∃ c ∈ List.range N, c ∉ bad := by
    apply Classical.byContradiction
    intro hnone
    have hall : ∀ c ∈ List.range N, c ∈ bad := fun c hc =>
      Classical.byContradiction fun hnotin => hnone ⟨c, hc, hnotin⟩
    have hnd : (List.range N).Nodup := List.nodup_range N
    have hle : (List.range N).length ≤ bad.length := by
      have hsub : ∀ (l₁ l₂ : List Nat), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
        intro l₁
        induction l₁ with
        | nil => intro _ _ _; simp
        | cons x xs ih =>
          intro l₂ hnd hsub
          rw [List.nodup_cons] at hnd
          have hx : x ∈ l₂ := hsub x (List.mem_cons_self _ _)
          let l₂' := l₂.filter (fun y => decide (y ≠ x))
          have hlen_er : l₂'.length + 1 ≤ l₂.length := by
            have hgen : ∀ (ys : List Nat), x ∈ ys →
                (ys.filter (fun y => decide (y ≠ x))).length + 1 ≤ ys.length := by
              intro ys hmem
              induction ys with
              | nil => simp at hmem
              | cons y ys' ihy =>
                simp only [List.filter_cons, List.length_cons]
                by_cases hyx : y = x
                · subst hyx
                  have hff : decide (y ≠ y) = false := decide_eq_false (fun h => h rfl)
                  rw [hff, if_neg (by decide)]
                  have hflt : (ys'.filter (fun z => decide (z ≠ y))).length ≤ ys'.length :=
                    List.length_filter_le _ _
                  omega
                · have htt : decide (y ≠ x) = true := decide_eq_true hyx
                  rw [htt, if_pos rfl]
                  have hmem' : x ∈ ys' := by
                    rcases List.mem_cons.mp hmem with rfl | h'
                    · exact absurd rfl hyx
                    · exact h'
                  have hih := ihy hmem'
                  rw [List.length_cons]
                  omega
            exact hgen l₂ hx
          have hsub' : ∀ y ∈ xs, y ∈ l₂' := by
            intro y hy
            have hy2 : y ∈ l₂ := hsub y (List.mem_cons_of_mem _ hy)
            have hne : y ≠ x := fun heq => hnd.1 (heq ▸ hy)
            exact List.mem_filter.mpr ⟨hy2, decide_eq_true hne⟩
          have := ih l₂' hnd.2 hsub'
          simp only [List.length_cons]; omega
      exact hsub (List.range N) bad hnd hall
    rw [List.length_range] at hle
    omega
  rcases hex with ⟨c, hc_mem, hc_not⟩
  exact ⟨c, List.mem_range.mp hc_mem, hc_not⟩

private theorem swapAt_wrap_cyclicAdjSwap (a b w : List Bool) (N p : Nat) (hN2 : 2 ≤ N)
    (hla : a.length = N) (hlb : b.length = N) (hp_last : p + 1 = N)
    (hw_def : w = (a.drop 1).take (N - 2))
    (h10 : a[p]! = true ∧ a[0]! = false ∨ a[p]! = false ∧ a[0]! = true)
    (hbp : b[p]! = a[0]!) (hbq : b[0]! = a[p]!)
    (hmid : ∀ j, j < N → j ≠ p → j ≠ 0 → b[j]! = a[j]!) :
    CyclicAdjSwap a b := by
  have hw_len : w.length = N - 2 := by
    rw [hw_def, List.length_take_of_le (by rw [List.length_drop, hla]; omega)]
  have hmid_w : ∀ j, j < N - 2 → b[j + 1]! = a[j + 1]! := fun j hj =>
    hmid (j + 1) (by omega) (by omega) (by omega)
  have ha_w : a = [a[0]!] ++ w ++ [a[p]!] := by
    apply List.ext_getElem
    · simp only [List.length_append, List.length_cons, List.length_nil, hw_len, hla]; omega
    · intro j hj1 _
      have hjN : j < N := by rw [← hla]; exact hj1
      by_cases h0 : j = 0
      · subst h0; simp [list_getElem!_eq a 0 hj1]
      · by_cases hpj : j = p
        · subst j
          rw [List.getElem_append_right (by simp only [List.length_append, List.length_cons, List.length_nil, hw_len]; omega)]
          simp only [List.length_append, List.length_cons, List.length_nil, hw_len,
                     show p - (1 + (N - 2)) = 0 by omega, List.getElem_cons_zero]
          exact (list_getElem!_eq a p hj1).symm
        · have hj_u : j < ([a[0]!] ++ w).length := by
            simp only [List.length_append, List.length_cons, List.length_nil, hw_len]; omega
          rw [List.getElem_append_left hj_u,
              List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
          simp only [List.length_cons, List.length_nil, hw_def, List.getElem_take, List.getElem_drop]
          congr 1; omega
  have hb_w : b = [b[0]!] ++ w ++ [b[p]!] := by
    apply List.ext_getElem
    · simp only [List.length_append, List.length_cons, List.length_nil, hw_len, hlb]; omega
    · intro j hj1 _
      have hjN : j < N := by rw [← hlb]; exact hj1
      by_cases h0 : j = 0
      · subst h0; simp [list_getElem!_eq b 0 hj1]
      · by_cases hpj : j = p
        · subst j
          rw [List.getElem_append_right (by simp only [List.length_append, List.length_cons, List.length_nil, hw_len]; omega)]
          simp only [List.length_append, List.length_cons, List.length_nil, hw_len,
                     show p - (1 + (N - 2)) = 0 by omega, List.getElem_cons_zero]
          exact (list_getElem!_eq b p hj1).symm
        · have hj_u : j < ([b[0]!] ++ w).length := by
            simp only [List.length_append, List.length_cons, List.length_nil, hw_len]; omega
          rw [List.getElem_append_left hj_u,
              List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
          simp only [List.length_cons, List.length_nil, hw_def, List.getElem_take, List.getElem_drop]
          rw [← list_getElem!_eq b j hj1, ← list_getElem!_eq a (1 + (j - 1)) (by rw [hla]; omega)]
          have heq := hmid_w (j - 1) (by omega)
          rw [show j - 1 + 1 = j by omega] at heq
          rw [show 1 + (j - 1) = j by omega]
          exact heq
  rw [hbp, hbq] at hb_w
  rcases h10 with ⟨hap, ha0⟩ | ⟨hap, ha0⟩
  · rw [hap, ha0] at ha_w hb_w
    rw [ha_w, hb_w]; exact CyclicAdjSwap.wrap_01 w
  · rw [hap, ha0] at ha_w hb_w
    rw [ha_w, hb_w]; exact CyclicAdjSwap.wrap_10 w

private theorem swapAt_cyclicAdjSwap (a b : List Bool) (N p : Nat) (hN2 : 2 ≤ N)
    (hla : a.length = N) (hp : p < N) (hb_def : b = swapAt a p)
    (h10 : a[p]! = true ∧ a[(p + 1) % N]! = false ∨ a[p]! = false ∧ a[(p + 1) % N]! = true) :
    CyclicAdjSwap a b := by
  have hN : 1 ≤ N := by omega
  have hlb : b.length = N := by rw [hb_def]; dsimp [swapAt]; simp [hla, show N ≠ 0 by omega]
  have hmid : ∀ j, j < N → j ≠ p → j ≠ (p + 1) % N → b[j]! = a[j]! := by
    intro j hj hjp hjp1
    rw [hb_def]; dsimp [swapAt]
    simp only [hla, show N ≠ 0 by omega, ↓reduceIte, Nat.mod_eq_of_lt hp]
    rw [list_getElem!_eq _ j (by simp [List.length_map, List.length_range]; exact hj),
        List.getElem_map, List.getElem_range]
    simp [hjp, hjp1]
  have hbp : b[p]! = a[(p + 1) % N]! := by
    rw [hb_def]; dsimp [swapAt]
    simp only [hla, show N ≠ 0 by omega, ↓reduceIte, Nat.mod_eq_of_lt hp]
    rw [list_getElem!_eq _ p (by simp [List.length_map, List.length_range]; exact hp),
        List.getElem_map, List.getElem_range]
    simp
  have hbq : b[(p + 1) % N]! = a[p]! := by
    rw [hb_def]; dsimp [swapAt]
    simp only [hla, show N ≠ 0 by omega, ↓reduceIte, Nat.mod_eq_of_lt hp]
    have hq_lt : (p + 1) % N < N := Nat.mod_lt _ hN
    have hq_ne : (p + 1) % N ≠ p := by
      intro heq
      by_cases hwrap : p + 1 < N
      · rw [Nat.mod_eq_of_lt hwrap] at heq; omega
      · have : p + 1 = N := by omega
        rw [this, Nat.mod_self] at heq; omega
    rw [list_getElem!_eq _ ((p + 1) % N) (by simp [List.length_map, List.length_range]; exact hq_lt),
        List.getElem_map, List.getElem_range]
    simp [hq_ne]
  by_cases hwrap : p + 1 < N
  · have hmod : (p + 1) % N = p + 1 := Nat.mod_eq_of_lt hwrap
    rw [hmod] at hmid hbp hbq h10
    have htake_eq : b.take p = a.take p := by
      apply List.ext_getElem
      · simp [hla, hlb]
      · intro j hj1 _
        simp only [List.getElem_take]
        have hjp : j < p := by simp [List.length_take, hlb] at hj1; omega
        rw [← list_getElem!_eq b j (by omega), ← list_getElem!_eq a j (by omega)]
        exact hmid j (by omega) (by omega) (by omega)
    have hdrop_eq : b.drop (p + 2) = a.drop (p + 2) := by
      apply List.ext_getElem
      · simp [hla, hlb]
      · intro j hj1 _
        simp only [List.getElem_drop]
        have hj_lt : p + 2 + j < N := by simp [List.length_drop, hlb] at hj1; omega
        rw [← list_getElem!_eq b (p + 2 + j) (by omega), ← list_getElem!_eq a (p + 2 + j) (by omega)]
        exact hmid (p + 2 + j) hj_lt (by omega) (by omega)
    have hdrop_cons : ∀ (xs : List Bool) (i : Nat), i < xs.length →
        xs.drop i = xs[i]! :: xs.drop (i + 1) := by
      intro xs
      induction xs with
      | nil => intro i hi; simp at hi
      | cons x rest ihx =>
        intro i hi
        cases i with
        | zero => simp [List.drop_zero]
        | succ i' =>
          simp only [List.length_cons] at hi
          simp only [List.drop_succ_cons]
          have hg : (x :: rest)[i' + 1]! = rest[i']! := by simp
          rw [hg]; exact ihx i' (by omega)
    have ha_decomp : a = a.take p ++ [a[p]!, a[p + 1]!] ++ a.drop (p + 2) := by
      conv => lhs; rw [← List.take_append_drop p a]
      rw [hdrop_cons a p (by omega), hdrop_cons a (p + 1) (by omega)]
      simp [List.append_assoc]
    have hb_decomp : b = b.take p ++ [b[p]!, b[p + 1]!] ++ b.drop (p + 2) := by
      conv => lhs; rw [← List.take_append_drop p b]
      rw [hdrop_cons b p (by omega), hdrop_cons b (p + 1) (by omega)]
      simp [List.append_assoc]
    rw [htake_eq, hdrop_eq, hbp, hbq] at hb_decomp
    rcases h10 with ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩
    · rw [ha0, ha1] at ha_decomp hb_decomp
      rw [ha_decomp, hb_decomp]
      exact CyclicAdjSwap.interior_10 (a.take p) (a.drop (p + 2))
    · rw [ha0, ha1] at ha_decomp hb_decomp
      rw [ha_decomp, hb_decomp]
      exact CyclicAdjSwap.interior_01 (a.take p) (a.drop (p + 2))
  · have hp_last : p + 1 = N := by omega
    have hmod : (p + 1) % N = 0 := by rw [hp_last, Nat.mod_self]
    rw [hmod] at hmid hbp hbq h10
    exact swapAt_wrap_cyclicAdjSwap a b ((a.drop 1).take (N - 2)) N p hN2 hla hlb hp_last rfl h10 hbp hbq hmid

private theorem swapAt_rotL_inSwapNeighborhood (N r s p : Nat)
    (hr : 1 ≤ r) (hrN : r < N) (hs : s < N) (hp : p < N)
    (h10 : (rotL s (dStar N r))[p]! = true ∧ (rotL s (dStar N r))[(p + 1) % N]! = false ∨
           (rotL s (dStar N r))[p]! = false ∧ (rotL s (dStar N r))[(p + 1) % N]! = true) :
    InSwapNeighborhood 1 N r (swapAt (rotL s (dStar N r)) p) := by
  have hN2 : 2 ≤ N := by omega
  have hswap := swapAt_cyclicAdjSwap (rotL s (dStar N r)) (swapAt (rotL s (dStar N r)) p) N p hN2
    (by rw [rotL_length, dStar_length]) hp rfl h10
  exact ⟨s, hs, 1, Nat.le_refl 1, CyclicSwapSteps.step hswap (CyclicSwapSteps.refl _)⟩

/-! ## Section 1: `S20-W-Helpers` (Tier 1, `(d)`) -/

private theorem cyclicAdjSwap_reverse {u v : List Bool} (h : CyclicAdjSwap u v) :
    CyclicAdjSwap u.reverse v.reverse := by
  cases h with
  | interior_10 d1 d2 =>
    simpa [List.reverse_append, List.append_assoc] using CyclicAdjSwap.interior_01 d2.reverse d1.reverse
  | interior_01 d1 d2 =>
    simpa [List.reverse_append, List.append_assoc] using CyclicAdjSwap.interior_10 d2.reverse d1.reverse
  | wrap_10 w =>
    simpa [List.reverse_append, List.append_assoc] using CyclicAdjSwap.wrap_01 w.reverse
  | wrap_01 w =>
    simpa [List.reverse_append, List.append_assoc] using CyclicAdjSwap.wrap_10 w.reverse

private theorem cyclicSwapSteps_reverse {k : Nat} {u v : List Bool}
    (h : CyclicSwapSteps k u v) : CyclicSwapSteps k u.reverse v.reverse := by
  induction h with
  | refl d => exact CyclicSwapSteps.refl d.reverse
  | step h1 _ ih => exact CyclicSwapSteps.step (cyclicAdjSwap_reverse h1) ih

/-- **Proposition W3 (`inSwapNeighborhood_reverse_iff`, Tier 1, `(d)`)**:
    Exact bitwise-reversal closure of the `k`-swap Christoffel neighborhood `N_k(N, r)`
    for ALL `k ≥ 0` and ALL `1 ≤ r < N`. -/
theorem inSwapNeighborhood_reverse_iff (k N r : Nat) (hr : 1 ≤ r) (hrN : r < N)
    (d : List Bool) :
    InSwapNeighborhood k N r d ↔ InSwapNeighborhood k N r d.reverse := by
  have hfwd : ∀ (u : List Bool), InSwapNeighborhood k N r u → InSwapNeighborhood k N r u.reverse := by
    intro u hu
    have hN : 1 ≤ N := by omega
    rcases hu with ⟨s, hs, k', hk', hsteps⟩
    have hrev := cyclicSwapSteps_reverse hsteps
    have hds_len : 0 < (dStar N r).length := by rw [dStar_length]; exact hN
    rw [rotL_reverse_eq_w20 (dStar N r) s hds_len, dStar_reverse_eq_dChrLo_w20 N r hr hrN] at hrev
    obtain ⟨k0, hk0, hk0_eq⟩ := dStar_rotL_eq_dChrLo N r hr hrN
    rw [← hk0_eq, rotL_add, ← rotL_mod _ (dStar N r), dStar_length] at hrev
    exact ⟨_, Nat.mod_lt _ hN, k', hk', hrev⟩
  constructor
  · exact hfwd d
  · intro hr_d
    have h := hfwd d.reverse hr_d
    rwa [List.reverse_reverse] at h

/-- **Proposition W1 (`untouched_cut_exists`, Tier 1, `(d)`)**:
    For coprime `1 ≤ r < N` with `2 * k + 1 < N` and any `W ∈ N_k(N, r)`, there exists an
    untouched circular cut `c < N` avoiding all `≤ 2k` swap edges and the Christoffel edge
    `C_A ↔ C_B`, on which `Σ_c = wordC (rotL c W_A) - wordC (rotL c W_B)` is a sum of at most
    `2k + 1` signed `S`-unit terms `± 2^a * 3^b` with `a ≤ N - 2` and `b ≤ r - 1`. -/
theorem untouched_cut_exists (k N r : Nat)
    (hr : 1 ≤ r) (hrN : r < N) (hcop : Nat.gcd N r = 1) (hN : 2 * k + 1 < N)
    (W : List Bool) (hnb : InSwapNeighborhood k N r W) :
    ∃ (s k_inv c : Nat) (terms : List (Int × Nat × Nat)),
      s < N ∧ k_inv < N ∧ c < N ∧
      rotL (k_inv + 1) (dStar N r) = rotL 1 (dChrLo N r) ∧
      terms.length ≤ 2 * k + 1 ∧
      (∀ t ∈ terms, (t.1 = 1 ∨ t.1 = -1) ∧ t.2.1 ≤ N - 2 ∧ t.2.2 ≤ r - 1) ∧
      (wordC (rotL c (rotL s W)) : Int) - (wordC (rotL c (rotL (k_inv + s) W)) : Int) =
        terms.foldl (fun acc t => acc + t.1 * ((2 ^ t.2.1 * 3 ^ t.2.2 : Nat) : Int)) 0 := by
  have hN2 : 2 ≤ N := by omega
  have hN_pos : 0 < N := by omega
  rcases hnb with ⟨s0, hs0, k', hk', hsteps0⟩
  let s := (1 + (N - s0)) % N
  have hs_lt : s < N := Nat.mod_lt _ hN_pos
  have hrot_s : rotL s (rotL s0 (dStar N r)) = rotL 1 (dStar N r) := by
    rw [rotL_add, ← rotL_mod (s0 + s) (dStar N r), dStar_length]
    have hmod_eq : (s0 + s) % N = 1 % N := by
      dsimp [s]
      rw [Nat.add_mod s0 ((1 + (N - s0)) % N) N, Nat.mod_mod, ← Nat.add_mod,
          show s0 + (1 + (N - s0)) = 1 + N by omega, Nat.add_mod_right]
    rw [hmod_eq, ← rotL_mod 1 (dStar N r), dStar_length]
  have hstepsA : CyclicSwapSteps k' (rotL 1 (dStar N r)) (rotL s W) := by
    have h := hsteps0.rotL s
    rwa [hrot_s] at h
  obtain ⟨k_inv, hk_inv_lt, hk_inv_eq⟩ := dStar_rotL_eq_dChrLo N r hr hrN
  rw [hcop, Nat.div_one] at hk_inv_lt
  have hCA_CB : rotL k_inv (rotL 1 (dStar N r)) = rotL 1 (dChrLo N r) := by
    rw [rotL_add, Nat.add_comm 1 k_inv, ← rotL_add, hk_inv_eq]
  have hrot_chr : rotL (k_inv + 1) (dStar N r) = rotL 1 (dChrLo N r) := by
    rw [← rotL_add 1 k_inv (dStar N r), hk_inv_eq]
  have hstepsB : CyclicSwapSteps k' (rotL 1 (dChrLo N r)) (rotL (k_inv + s) W) := by
    have h := hstepsA.rotL k_inv
    rwa [hCA_CB, rotL_add, Nat.add_comm s k_inv] at h
  have hlenA : (rotL 1 (dStar N r)).length = N := by rw [rotL_length, dStar_length]
  have honesA : ones (rotL 1 (dStar N r)) = r := by rw [ones_rotL, dStar_ones N r hN_pos (by omega)]
  have hlenB : (rotL 1 (dChrLo N r)).length = N := by rw [rotL_length, dChrLo_length]
  have honesB : ones (rotL 1 (dChrLo N r)) = r := by rw [ones_rotL, dChrLo_ones N r hN_pos (by omega)]
  obtain ⟨badA, hbadA, hdiffA⟩ := cyclicSwapSteps_cut_diff_w20 k' _ _ hstepsA (by omega)
  obtain ⟨badB, hbadB, hdiffB⟩ := cyclicSwapSteps_cut_diff_w20 k' _ _ hstepsB (by omega)
  let badAll := (N - 1) :: (badA ++ badB)
  have hbad_len : badAll.length < N := by
    simp only [badAll, List.length_cons, List.length_append]
    omega
  obtain ⟨c, hc_lt, hc_not⟩ := exists_nat_lt_not_mem N badAll hbad_len
  have hc_ne_N1 : c ≠ N - 1 := fun h => hc_not (by simp [badAll, h])
  have hc_notA : c ∉ badA := fun h => hc_not (by simp [badAll, h])
  have hc_notB : c ∉ badB := fun h => hc_not (by simp [badAll, h])
  obtain ⟨termsA, htlA, htmA, heqA⟩ := hdiffA c (by omega) hc_notA
  obtain ⟨termsB, htlB, htmB, heqB⟩ := hdiffB c (by omega) hc_notB
  have h1u0 := christoffel_1u0_0u1_w20 N r hr hrN hcop
  let u := ((dStar N r).drop 1).take (N - 2)
  have hCA_eq : rotL 1 (dStar N r) = u ++ [false, true] := by
    rw [h1u0.2.2.1]; exact rotL_one_ends_w20 true false u
  have hCB_eq : rotL 1 (dChrLo N r) = u ++ [true, false] := by
    rw [h1u0.2.2.2]; exact rotL_one_ends_w20 false true u
  have hc_le_u : c ≤ u.length := by rw [h1u0.1]; omega
  have hCA_rot : rotL c (rotL 1 (dStar N r)) = u.drop c ++ [false, true] ++ u.take c := by
    rw [hCA_eq]; simpa using rotL_split_append_w20 c u [false, true] [] hc_le_u
  have hCB_rot : rotL c (rotL 1 (dChrLo N r)) = u.drop c ++ [true, false] ++ u.take c := by
    rw [hCB_eq]; simpa using rotL_split_append_w20 c u [true, false] [] hc_le_u
  have hsw_C : wordC (rotL c (rotL 1 (dStar N r))) =
      wordC (rotL c (rotL 1 (dChrLo N r))) + 2 ^ (u.drop c).length * 3 ^ ones (u.take c) := by
    rw [hCA_rot, hCB_rot]; exact wordC_swap (u.drop c) (u.take c)
  let termsA_neg := termsA.map (fun t => (-t.1, t.2.1, t.2.2))
  let termC : Int × Nat × Nat := (1, (u.drop c).length, ones (u.take c))
  let allTerms := termsA_neg ++ (termC :: termsB)
  have hfold_neg : termsA_neg.foldl (fun acc t => acc + t.1 * ((2 ^ t.2.1 * 3 ^ t.2.2 : Nat) : Int)) 0 =
      - termsA.foldl (fun acc t => acc + t.1 * ((2 ^ t.2.1 * 3 ^ t.2.2 : Nat) : Int)) 0 := by
    let f : Int → Int × Nat × Nat → Int := fun acc t => acc + t.1 * ((2 ^ t.2.1 * 3 ^ t.2.2 : Nat) : Int)
    have hgen : ∀ (xs : List (Int × Nat × Nat)) (a b : Int), a = -b →
        (xs.map (fun t => (-t.1, t.2.1, t.2.2))).foldl f a = - xs.foldl f b := by
      intro xs
      induction xs with
      | nil => intro a b hab; simp [hab]
      | cons x rest ih =>
        intro a b hab
        simp only [List.map_cons, List.foldl_cons]
        apply ih
        dsimp [f]
        rw [hab, Int.neg_mul]
        omega
    exact hgen termsA 0 0 rfl
  refine ⟨s, k_inv, c, allTerms, hs_lt, hk_inv_lt, hc_lt, hrot_chr, ?_, ?_, ?_⟩
  · simp only [allTerms, termsA_neg, List.length_append, List.length_cons, List.length_map]
    omega
  · intro t ht
    simp only [allTerms, List.mem_append, List.mem_cons] at ht
    rcases ht with htA | rfl | htB
    · rcases List.mem_map.mp htA with ⟨t0, ht0, rfl⟩
      have h0 := htmA t0 ht0
      rw [hlenA, honesA] at h0
      refine ⟨?_, h0.2.1, h0.2.2⟩
      rcases h0.1 with h1 | h1
      · right; simp [h1]
      · left; simp [h1]
    · refine ⟨Or.inl rfl, ?_, ?_⟩
      · simp only [termC, List.length_drop, h1u0.1]; omega
      · have htake : ones (u.take c) ≤ ones u := by
          have := ones_append (u.take c) (u.drop c)
          rw [List.take_append_drop] at this; omega
        dsimp [termC]; rw [h1u0.2.1] at htake; exact htake
    · have h0 := htmB t htB
      rw [hlenB, honesB] at h0
      exact h0
  · have hfold_all := foldl_terms_append termsA_neg (termC :: termsB)
    have hfold_c := foldl_terms_append [termC] termsB
    dsimp only [allTerms]
    rw [hfold_all, show termC :: termsB = [termC] ++ termsB from rfl, hfold_c, hfold_neg]
    have htc : ([termC].foldl (fun acc t => acc + t.1 * ((2 ^ t.2.1 * 3 ^ t.2.2 : Nat) : Int)) 0) =
        ((2 ^ (u.drop c).length * 3 ^ ones (u.take c) : Nat) : Int) := by
      simp [termC]
    rw [htc, ← heqA, ← heqB, hsw_C, Int.natCast_add]
    omega

private theorem cyclicAdjSwap_pos_iff {u v : List Bool} (h : CyclicAdjSwap u v) :
    ∃ p : Nat, p < u.length ∧
      ((u[p]! = true ∧ u[(p + 1) % u.length]! = false ∧
        v[p]! = false ∧ v[(p + 1) % u.length]! = true) ∨
       (u[p]! = false ∧ u[(p + 1) % u.length]! = true ∧
        v[p]! = true ∧ v[(p + 1) % u.length]! = false)) ∧
      (∀ j, j < u.length → j ≠ p → j ≠ (p + 1) % u.length → v[j]! = u[j]!) := by
  cases h with
  | interior_10 d1 d2 =>
    have hN : d1.length + 2 ≤ (d1 ++ [true, false] ++ d2).length := by
      simp [List.length_append]
    have hmod : (d1.length + 1) % (d1 ++ [true, false] ++ d2).length = d1.length + 1 :=
      Nat.mod_eq_of_lt (by omega)
    have hvl : (d1 ++ [false, true] ++ d2).length = (d1 ++ [true, false] ++ d2).length := by
      simp [List.length_append]
    refine ⟨d1.length, by omega, Or.inl ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [list_getElem!_eq (d1 ++ [true, false] ++ d2) d1.length (by omega),
          List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil]; omega),
          List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
    · rw [hmod, list_getElem!_eq (d1 ++ [true, false] ++ d2) (d1.length + 1) (by omega),
          List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil]; omega),
          List.getElem_append_right (by omega)]
      simp only [show d1.length + 1 - d1.length = 1 by omega]; rfl
    · rw [list_getElem!_eq (d1 ++ [false, true] ++ d2) d1.length (by rw [hvl]; omega),
          List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil]; omega),
          List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
    · rw [hmod, list_getElem!_eq (d1 ++ [false, true] ++ d2) (d1.length + 1) (by rw [hvl]; omega),
          List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil]; omega),
          List.getElem_append_right (by omega)]
      simp only [show d1.length + 1 - d1.length = 1 by omega]; rfl
    · intro j hj hjp hjp1
      rw [hmod] at hjp1
      rw [list_getElem!_eq (d1 ++ [false, true] ++ d2) j (by rw [hvl]; exact hj),
          list_getElem!_eq (d1 ++ [true, false] ++ d2) j hj]
      by_cases hjlt : j < d1.length
      · conv => lhs; rw [List.getElem_append_left (by simp [List.length_append]; omega), List.getElem_append_left hjlt]
        conv => rhs; rw [List.getElem_append_left (by simp [List.length_append]; omega), List.getElem_append_left hjlt]
      · have hjge : d1.length + 2 ≤ j := by omega
        rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp only [List.length_append, List.length_cons, List.length_nil]
  | interior_01 d1 d2 =>
    have hN : d1.length + 2 ≤ (d1 ++ [false, true] ++ d2).length := by
      simp [List.length_append]
    have hmod : (d1.length + 1) % (d1 ++ [false, true] ++ d2).length = d1.length + 1 :=
      Nat.mod_eq_of_lt (by omega)
    have hvl : (d1 ++ [true, false] ++ d2).length = (d1 ++ [false, true] ++ d2).length := by
      simp [List.length_append]
    refine ⟨d1.length, by omega, Or.inr ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [list_getElem!_eq (d1 ++ [false, true] ++ d2) d1.length (by omega),
          List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil]; omega),
          List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
    · rw [hmod, list_getElem!_eq (d1 ++ [false, true] ++ d2) (d1.length + 1) (by omega),
          List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil]; omega),
          List.getElem_append_right (by omega)]
      simp only [show d1.length + 1 - d1.length = 1 by omega]; rfl
    · rw [list_getElem!_eq (d1 ++ [true, false] ++ d2) d1.length (by rw [hvl]; omega),
          List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil]; omega),
          List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
    · rw [hmod, list_getElem!_eq (d1 ++ [true, false] ++ d2) (d1.length + 1) (by rw [hvl]; omega),
          List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil]; omega),
          List.getElem_append_right (by omega)]
      simp only [show d1.length + 1 - d1.length = 1 by omega]; rfl
    · intro j hj hjp hjp1
      rw [hmod] at hjp1
      rw [list_getElem!_eq (d1 ++ [true, false] ++ d2) j (by rw [hvl]; exact hj),
          list_getElem!_eq (d1 ++ [false, true] ++ d2) j hj]
      by_cases hjlt : j < d1.length
      · conv => lhs; rw [List.getElem_append_left (by simp [List.length_append]; omega), List.getElem_append_left hjlt]
        conv => rhs; rw [List.getElem_append_left (by simp [List.length_append]; omega), List.getElem_append_left hjlt]
      · have hjge : d1.length + 2 ≤ j := by omega
        rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp only [List.length_append, List.length_cons, List.length_nil]
  | wrap_10 w =>
    have hN : ([true] ++ w ++ [false]).length = w.length + 2 := by simp [List.length_append]
    have hvl : ([false] ++ w ++ [true]).length = w.length + 2 := by simp [List.length_append]
    have hmod : (w.length + 1 + 1) % ([true] ++ w ++ [false]).length = 0 := by
      rw [hN, Nat.mod_self]
    refine ⟨w.length + 1, by omega, Or.inr ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [list_getElem!_eq ([true] ++ w ++ [false]) (w.length + 1) (by omega),
          List.getElem_append_right (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)]
      simp only [List.length_append, List.length_cons, List.length_nil,
                 show w.length + 1 - (0 + 1 + w.length) = 0 by omega]; rfl
    · rw [hmod, list_getElem!_eq ([true] ++ w ++ [false]) 0 (by omega)]; simp
    · rw [list_getElem!_eq ([false] ++ w ++ [true]) (w.length + 1) (by rw [hvl]; omega),
          List.getElem_append_right (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)]
      simp only [List.length_append, List.length_cons, List.length_nil,
                 show w.length + 1 - (0 + 1 + w.length) = 0 by omega]; rfl
    · rw [hmod, list_getElem!_eq ([false] ++ w ++ [true]) 0 (by rw [hvl]; omega)]; simp
    · intro j hj hjp hjp1
      rw [hmod] at hjp1
      have hj1 : 1 ≤ j := by omega
      have hjw : j ≤ w.length := by omega
      rw [list_getElem!_eq ([false] ++ w ++ [true]) j (by rw [hvl]; omega),
          list_getElem!_eq ([true] ++ w ++ [false]) j hj]
      conv => lhs; rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil]; omega),
                       List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
      conv => rhs; rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil]; omega),
                       List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
      rfl
  | wrap_01 w =>
    have hN : ([false] ++ w ++ [true]).length = w.length + 2 := by simp [List.length_append]
    have hvl : ([true] ++ w ++ [false]).length = w.length + 2 := by simp [List.length_append]
    have hmod : (w.length + 1 + 1) % ([false] ++ w ++ [true]).length = 0 := by
      rw [hN, Nat.mod_self]
    refine ⟨w.length + 1, by omega, Or.inl ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [list_getElem!_eq ([false] ++ w ++ [true]) (w.length + 1) (by omega),
          List.getElem_append_right (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)]
      simp only [List.length_append, List.length_cons, List.length_nil,
                 show w.length + 1 - (0 + 1 + w.length) = 0 by omega]; rfl
    · rw [hmod, list_getElem!_eq ([false] ++ w ++ [true]) 0 (by omega)]; simp
    · rw [list_getElem!_eq ([true] ++ w ++ [false]) (w.length + 1) (by rw [hvl]; omega),
          List.getElem_append_right (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)]
      simp only [List.length_append, List.length_cons, List.length_nil,
                 show w.length + 1 - (0 + 1 + w.length) = 0 by omega]; rfl
    · rw [hmod, list_getElem!_eq ([true] ++ w ++ [false]) 0 (by rw [hvl]; omega)]; simp
    · intro j hj hjp hjp1
      rw [hmod] at hjp1
      have hj1 : 1 ≤ j := by omega
      have hjw : j ≤ w.length := by omega
      rw [list_getElem!_eq ([true] ++ w ++ [false]) j (by rw [hvl]; omega),
          list_getElem!_eq ([false] ++ w ++ [true]) j hj]
      conv => lhs; rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil]; omega),
                       List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
      conv => rhs; rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil]; omega),
                       List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
      rfl

private theorem rotL_getElem! (s : Nat) (d : List Bool) (i : Nat) (hi : i < d.length) :
    (rotL s d)[i]! = d[(s + i) % d.length]! := by
  have hd : 0 < d.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
  rw [list_getElem!_eq (rotL s d) i (by rw [rotL_length]; exact hi),
      rotL_getElem s d i (by rw [rotL_length]; exact hi),
      ← list_getElem!_eq d ((s + i) % d.length) (Nat.mod_lt _ hd)]

private theorem rotL_preserves_swap_pos {u v : List Bool} {p s : Nat}
    (hlen : u.length = v.length) (hN : 2 ≤ u.length) (hp : p < u.length)
    (hs : s < u.length)
    (hsw : (u[p]! = true ∧ u[(p + 1) % u.length]! = false ∧
            v[p]! = false ∧ v[(p + 1) % u.length]! = true) ∨
           (u[p]! = false ∧ u[(p + 1) % u.length]! = true ∧
            v[p]! = true ∧ v[(p + 1) % u.length]! = false))
    (hmid : ∀ j, j < u.length → j ≠ p → j ≠ (p + 1) % u.length → v[j]! = u[j]!) :
    let N := u.length
    let p' := (p + (N - s)) % N
    (((rotL s u)[p']! = true ∧ (rotL s u)[(p' + 1) % N]! = false ∧
      (rotL s v)[p']! = false ∧ (rotL s v)[(p' + 1) % N]! = true) ∨
     ((rotL s u)[p']! = false ∧ (rotL s u)[(p' + 1) % N]! = true ∧
      (rotL s v)[p']! = true ∧ (rotL s v)[(p' + 1) % N]! = false)) ∧
    (∀ j, j < N → j ≠ p' → j ≠ (p' + 1) % N → (rotL s v)[j]! = (rotL s u)[j]!) := by
  let N := u.length
  let p' := (p + (N - s)) % N
  have hp' : p' < N := Nat.mod_lt _ (by omega)
  have hp'1 : (p' + 1) % N < N := Nat.mod_lt _ (by omega)
  have idx1 : (s + p') % N = p := by
    dsimp [p']
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show s + (p + (N - s)) = p + N by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hp]
  have idx2 : (s + (p' + 1) % N) % N = (p + 1) % N := by
    rw [Nat.add_mod s ((p' + 1) % N) N, Nat.mod_mod, ← Nat.add_mod,
        show s + (p' + 1) = (s + p') + 1 by omega, Nat.add_mod (s + p') 1 N, idx1,
        Nat.mod_eq_of_lt (by omega : 1 < N)]
  have hu1 : (rotL s u)[p']! = u[p]! := by
    rw [rotL_getElem! s u p' hp', show u.length = N from rfl, idx1]
  have hu2 : (rotL s u)[(p' + 1) % N]! = u[(p + 1) % N]! := by
    rw [rotL_getElem! s u ((p' + 1) % N) hp'1, show u.length = N from rfl, idx2]
  have hv1 : (rotL s v)[p']! = v[p]! := by
    rw [rotL_getElem! s v p' (by rw [← hlen]; exact hp'), ← hlen, show u.length = N from rfl, idx1]
  have hv2 : (rotL s v)[(p' + 1) % N]! = v[(p + 1) % N]! := by
    rw [rotL_getElem! s v ((p' + 1) % N) (by rw [← hlen]; exact hp'1), ← hlen,
        show u.length = N from rfl, idx2]
  refine ⟨?_, ?_⟩
  · rw [hu1, hu2, hv1, hv2]; exact hsw
  · intro j hj hjp hjp1
    have hj_idx : (s + j) % N < N := Nat.mod_lt _ (by omega)
    have hne_p : (s + j) % N ≠ p := by
      intro heq
      apply hjp
      change j = (p + (N - s)) % N
      rw [← heq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show s + j + (N - s) = j + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    have hne_p1 : (s + j) % N ≠ (p + 1) % N := by
      intro heq
      apply hjp1
      have h1 : (p' + 1) % N = (p + 1 + (N - s)) % N := by
        dsimp [p']
        rw [Nat.add_mod _ 1 N, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      have h2 : (s + j + (N - s)) % N = (p + 1 + (N - s)) % N := by
        rw [Nat.add_mod (s + j) (N - s) N, heq, ← Nat.add_mod]
      rw [show s + j + (N - s) = j + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj] at h2
      change j = (p' + 1) % N
      rw [h1, ← h2]
    rw [rotL_getElem! s v j (by rw [← hlen]; exact hj),
        rotL_getElem! s u j hj, ← hlen]
    exact hmid ((s + j) % u.length) hj_idx hne_p hne_p1

private theorem interior_swap_decomp_w20 (u v : List Bool) (p : Nat)
    (hlen : u.length = v.length) (hp1 : p + 1 < u.length)
    (hmid : ∀ j, j < u.length → j ≠ p → j ≠ p + 1 → v[j]! = u[j]!)
    (hbp : v[p]! = u[p + 1]!) (hbq : v[p + 1]! = u[p]!) :
    u = u.take p ++ [u[p]!, u[p + 1]!] ++ u.drop (p + 2) ∧
    v = u.take p ++ [u[p + 1]!, u[p]!] ++ u.drop (p + 2) := by
  have htake_eq : v.take p = u.take p := by
    apply List.ext_getElem
    · simp [hlen]
    · intro j hj1 _
      simp only [List.getElem_take]
      have hjp : j < p := by simp [List.length_take, ← hlen] at hj1; omega
      rw [← list_getElem!_eq v j (by omega), ← list_getElem!_eq u j (by omega)]
      exact hmid j (by omega) (by omega) (by omega)
  have hdrop_eq : v.drop (p + 2) = u.drop (p + 2) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro j hj1 _
      simp only [List.getElem_drop]
      have hj_lt : p + 2 + j < u.length := by simp [List.length_drop, ← hlen] at hj1; omega
      rw [← list_getElem!_eq v (p + 2 + j) (by omega), ← list_getElem!_eq u (p + 2 + j) (by omega)]
      exact hmid (p + 2 + j) hj_lt (by omega) (by omega)
  have hdrop_cons : ∀ (xs : List Bool) (i : Nat), i < xs.length →
      xs.drop i = xs[i]! :: xs.drop (i + 1) := by
    intro xs
    induction xs with
    | nil => intro i hi; simp at hi
    | cons x rest ihx =>
      intro i hi
      cases i with
      | zero => simp [List.drop_zero]
      | succ i' =>
        simp only [List.length_cons] at hi
        simp only [List.drop_succ_cons]
        have hg : (x :: rest)[i' + 1]! = rest[i']! := by simp
        rw [hg]; exact ihx i' (by omega)
  have hu : u = u.take p ++ [u[p]!, u[p + 1]!] ++ u.drop (p + 2) := by
    conv => lhs; rw [← List.take_append_drop p u]
    rw [hdrop_cons u p (by omega), hdrop_cons u (p + 1) (by omega)]
    simp [List.append_assoc]
  have hv : v = u.take p ++ [u[p + 1]!, u[p]!] ++ u.drop (p + 2) := by
    conv => lhs; rw [← List.take_append_drop p v]
    rw [hdrop_cons v p (by omega), hdrop_cons v (p + 1) (by omega), htake_eq, hdrop_eq, hbp, hbq]
    simp [List.append_assoc]
  exact ⟨hu, hv⟩

private theorem ones_drop_succ_lt_of_getElem_true (L : List Bool) (i j : Nat)
    (hij : i ≤ j) (hj : j < L.length) (hL : L[j]! = true) :
    ones (L.drop (j + 1)) + 1 ≤ ones (L.drop i) := by
  have hsplit : L.drop i = (L.drop i).take (j - i) ++ L.drop j := by
    have h1 := List.take_append_drop (j - i) (L.drop i)
    rw [List.drop_drop, show i + (j - i) = j by omega] at h1
    exact h1.symm
  have hdrop_j : L.drop j = L[j]! :: L.drop (j + 1) := by
    have hgen : ∀ (xs : List Bool) (k : Nat), k < xs.length →
        xs.drop k = xs[k]! :: xs.drop (k + 1) := by
      intro xs
      induction xs with
      | nil => intro k hk; simp at hk
      | cons x rest ihx =>
        intro k hk
        cases k with
        | zero => simp [List.drop_zero]
        | succ k' =>
          simp only [List.length_cons] at hk
          simp only [List.drop_succ_cons]
          have hg : (x :: rest)[k' + 1]! = rest[k']! := by simp
          rw [hg]; exact ihx k' (by omega)
    exact hgen L j hj
  rw [hsplit, hdrop_j, hL, ones_append]
  simp [ones]

private theorem two_adic_nonzero_of_distinct (a0 a1 a2 b0 b1 b2 : Nat)
    (s0 s1 s2 : Int) (hs0 : s0 = 1 ∨ s0 = -1) (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1)
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    let amin := Nat.min a0 (Nat.min a1 a2)
    let S : Int := s0 * ((2 ^ a0 * 3 ^ b0 : Nat) : Int) +
      s1 * ((2 ^ a1 * 3 ^ b1 : Nat) : Int) + s2 * ((2 ^ a2 * 3 ^ b2 : Nat) : Int)
    S ≠ 0 ∧ ((2 ^ amin : Nat) : Int) ∣ S ∧ ¬ (((2 ^ (amin + 1) : Nat) : Int) ∣ S) := by
  intro amin S
  have ha0 : amin ≤ a0 := Nat.min_le_left _ _
  have ha1 : amin ≤ a1 := Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
  have ha2 : amin ≤ a2 := Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
  let d0 := a0 - amin
  let d1 := a1 - amin
  let d2 := a2 - amin
  have hpow : ∀ x : Nat, amin ≤ x → (2 ^ x : Nat) = 2 ^ amin * 2 ^ (x - amin) := by
    intro x hx
    rw [← Nat.pow_add, show amin + (x - amin) = x by omega]
  let Q : Int := s0 * ((2 ^ d0 * 3 ^ b0 : Nat) : Int) +
    s1 * ((2 ^ d1 * 3 ^ b1 : Nat) : Int) + s2 * ((2 ^ d2 * 3 ^ b2 : Nat) : Int)
  have hS_eq : S = ((2 ^ amin : Nat) : Int) * Q := by
    dsimp [S, Q, d0, d1, d2]
    rw [hpow a0 ha0, hpow a1 ha1, hpow a2 ha2]
    simp only [Int.natCast_mul]
    have h0 : s0 * (((2 ^ amin : Nat) : Int) * ((2 ^ (a0 - amin) : Nat) : Int) * ((3 ^ b0 : Nat) : Int)) =
        ((2 ^ amin : Nat) : Int) * (s0 * (((2 ^ (a0 - amin) : Nat) : Int) * ((3 ^ b0 : Nat) : Int))) := by ac_rfl
    have h1 : s1 * (((2 ^ amin : Nat) : Int) * ((2 ^ (a1 - amin) : Nat) : Int) * ((3 ^ b1 : Nat) : Int)) =
        ((2 ^ amin : Nat) : Int) * (s1 * (((2 ^ (a1 - amin) : Nat) : Int) * ((3 ^ b1 : Nat) : Int))) := by ac_rfl
    have h2 : s2 * (((2 ^ amin : Nat) : Int) * ((2 ^ (a2 - amin) : Nat) : Int) * ((3 ^ b2 : Nat) : Int)) =
        ((2 ^ amin : Nat) : Int) * (s2 * (((2 ^ (a2 - amin) : Nat) : Int) * ((3 ^ b2 : Nat) : Int))) := by ac_rfl
    rw [h0, h1, h2, Int.mul_add, Int.mul_add]
  have hnot_dvd_Q : ¬ ((2 : Int) ∣ Q) := by
    have hpow3_odd : ∀ b : Nat, ¬ ((2 : Int) ∣ ((3 ^ b : Nat) : Int)) := by
      have h3m_all : ∀ t : Nat, 3 ^ t % 2 = 1 := by
        intro t
        induction t with
        | zero => decide
        | succ t ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
      intro b ⟨q, hq⟩
      have h3m := h3m_all b
      have h3div : 3 ^ b = 2 * (3 ^ b / 2) + 1 := by omega
      have h3i : ((3 ^ b : Nat) : Int) = 2 * ((3 ^ b / 2 : Nat) : Int) + 1 := by
        have hcast : ((3 ^ b : Nat) : Int) = ((2 * (3 ^ b / 2) + 1 : Nat) : Int) :=
          congrArg Nat.cast h3div
        rw [Int.natCast_add, Int.natCast_mul] at hcast
        exact hcast
      have h2eq : (2 : Int) * q = 2 * ((3 ^ b / 2 : Nat) : Int) + 1 := hq.symm.trans h3i
      omega
    have h2pow_dvd : ∀ d : Nat, 1 ≤ d → (2 : Int) ∣ ((2 ^ d : Nat) : Int) := by
      intro d hd
      rw [show d = (d - 1) + 1 by omega, Nat.pow_succ, Int.natCast_mul]
      exact ⟨((2 ^ (d - 1) : Nat) : Int), by rw [Int.mul_comm]; rfl⟩
    have hmin_cases : amin = a0 ∨ amin = a1 ∨ amin = a2 := by
      dsimp [amin]
      by_cases h12' : a1 ≤ a2
      · have hm1 : Nat.min a1 a2 = a1 := Nat.min_eq_left h12'
        rw [hm1]
        by_cases h01' : a0 ≤ a1
        · left; exact Nat.min_eq_left h01'
        · right; left; exact Nat.min_eq_right (by omega)
      · have hm2 : Nat.min a1 a2 = a2 := Nat.min_eq_right (by omega)
        rw [hm2]
        by_cases h02' : a0 ≤ a2
        · left; exact Nat.min_eq_left h02'
        · right; right; exact Nat.min_eq_right (by omega)
    intro hdvdQ
    rcases hmin_cases with hmin0 | hmin1 | hmin2
    · have hd0 : d0 = 0 := by omega
      have hd1 : 1 ≤ d1 := by omega
      have hd2 : 1 ≤ d2 := by omega
      obtain ⟨k1, hk1⟩ := h2pow_dvd d1 hd1
      obtain ⟨k2, hk2⟩ := h2pow_dvd d2 hd2
      have h12' : (2 : Int) ∣ s1 * ((2 ^ d1 * 3 ^ b1 : Nat) : Int) :=
        ⟨s1 * k1 * ((3 ^ b1 : Nat) : Int), by rw [Int.natCast_mul, hk1]; ac_rfl⟩
      have h22' : (2 : Int) ∣ s2 * ((2 ^ d2 * 3 ^ b2 : Nat) : Int) :=
        ⟨s2 * k2 * ((3 ^ b2 : Nat) : Int), by rw [Int.natCast_mul, hk2]; ac_rfl⟩
      rcases hdvdQ with ⟨qQ, hqQ⟩
      rcases h12' with ⟨q1, hq1⟩
      rcases h22' with ⟨q2, hq2⟩
      have hdvd0 : s0 * ((2 ^ d0 * 3 ^ b0 : Nat) : Int) = 2 * (qQ - q1 - q2) := by
        dsimp [Q] at hqQ; omega
      rw [hd0, Nat.pow_zero, Nat.one_mul] at hdvd0
      rcases hs0 with rfl | rfl
      · exact hpow3_odd b0 ⟨qQ - q1 - q2, by omega⟩
      · exact hpow3_odd b0 ⟨-(qQ - q1 - q2), by omega⟩
    · have hd1 : d1 = 0 := by omega
      have hd0 : 1 ≤ d0 := by omega
      have hd2 : 1 ≤ d2 := by omega
      obtain ⟨k0, hk0⟩ := h2pow_dvd d0 hd0
      obtain ⟨k2, hk2⟩ := h2pow_dvd d2 hd2
      have h02' : (2 : Int) ∣ s0 * ((2 ^ d0 * 3 ^ b0 : Nat) : Int) :=
        ⟨s0 * k0 * ((3 ^ b0 : Nat) : Int), by rw [Int.natCast_mul, hk0]; ac_rfl⟩
      have h22' : (2 : Int) ∣ s2 * ((2 ^ d2 * 3 ^ b2 : Nat) : Int) :=
        ⟨s2 * k2 * ((3 ^ b2 : Nat) : Int), by rw [Int.natCast_mul, hk2]; ac_rfl⟩
      rcases hdvdQ with ⟨qQ, hqQ⟩
      rcases h02' with ⟨q0, hq0⟩
      rcases h22' with ⟨q2, hq2⟩
      have hdvd1 : s1 * ((2 ^ d1 * 3 ^ b1 : Nat) : Int) = 2 * (qQ - q0 - q2) := by
        dsimp [Q] at hqQ; omega
      rw [hd1, Nat.pow_zero, Nat.one_mul] at hdvd1
      rcases hs1 with rfl | rfl
      · exact hpow3_odd b1 ⟨qQ - q0 - q2, by omega⟩
      · exact hpow3_odd b1 ⟨-(qQ - q0 - q2), by omega⟩
    · have hd2 : d2 = 0 := by omega
      have hd0 : 1 ≤ d0 := by omega
      have hd1 : 1 ≤ d1 := by omega
      obtain ⟨k0, hk0⟩ := h2pow_dvd d0 hd0
      obtain ⟨k1, hk1⟩ := h2pow_dvd d1 hd1
      have h02' : (2 : Int) ∣ s0 * ((2 ^ d0 * 3 ^ b0 : Nat) : Int) :=
        ⟨s0 * k0 * ((3 ^ b0 : Nat) : Int), by rw [Int.natCast_mul, hk0]; ac_rfl⟩
      have h12' : (2 : Int) ∣ s1 * ((2 ^ d1 * 3 ^ b1 : Nat) : Int) :=
        ⟨s1 * k1 * ((3 ^ b1 : Nat) : Int), by rw [Int.natCast_mul, hk1]; ac_rfl⟩
      rcases hdvdQ with ⟨qQ, hqQ⟩
      rcases h02' with ⟨q0, hq0⟩
      rcases h12' with ⟨q1, hq1⟩
      have hdvd2 : s2 * ((2 ^ d2 * 3 ^ b2 : Nat) : Int) = 2 * (qQ - q0 - q1) := by
        dsimp [Q] at hqQ; omega
      rw [hd2, Nat.pow_zero, Nat.one_mul] at hdvd2
      rcases hs2 with rfl | rfl
      · exact hpow3_odd b2 ⟨qQ - q0 - q1, by omega⟩
      · exact hpow3_odd b2 ⟨-(qQ - q0 - q1), by omega⟩
  have hQ_ne : Q ≠ 0 := fun h => hnot_dvd_Q ⟨0, by simp [h]⟩
  have hpow_pos : (0 : Int) < ((2 ^ amin : Nat) : Int) := Int.ofNat_pos.mpr (Nat.pow_pos (by decide))
  refine ⟨?_, ⟨Q, hS_eq⟩, ?_⟩
  · rw [hS_eq]; exact Int.mul_ne_zero (by omega) hQ_ne
  · intro ⟨k, hk⟩
    rw [hS_eq, Nat.pow_succ, Int.natCast_mul] at hk
    have h2eq : ((2 : Nat) : Int) = 2 := rfl
    have h2Q : ((2 ^ amin : Nat) : Int) * Q = ((2 ^ amin : Nat) : Int) * (2 * k) := by
      rw [hk, h2eq]; ac_rfl
    have hQ_eq : Q = 2 * k := Int.eq_of_mul_eq_mul_left (by omega) h2Q
    exact hnot_dvd_Q ⟨k, hQ_eq⟩

private theorem int_add_sub_cancel_left (x y : Int) : x + y - x = y := by omega

private theorem int_sub_add_cancel_left (x y : Int) : x - (x + y) = -y := by omega

private theorem add_mod_sub_cancel_w20 (x c N : Nat) (hx : x < N) (hc : c < N) :
    (c + (x + (N - c)) % N) % N = x := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show c + (x + (N - c)) = x + N by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hx]

private theorem add_succ_mod_sub_cancel_w20 (x c N : Nat) (hN : 2 ≤ N) (hx : x < N) (hc : c < N) :
    (c + ((x + (N - c)) % N + 1)) % N = (x + 1) % N := by
  have h1 : (c + (x + (N - c)) % N) % N = x := add_mod_sub_cancel_w20 x c N hx hc
  rw [show c + ((x + (N - c)) % N + 1) = (c + (x + (N - c)) % N) + 1 by omega,
      Nat.add_mod (c + (x + (N - c)) % N) 1 N, h1, Nat.mod_eq_of_lt (by omega : 1 < N)]

private theorem k1_sigma_cut_b_data_w20 (N r a0 a1 a2 : Nat) (b_sw1 b_sw2 : Bool)
    (cCA cCB : List Bool) (hN : 3 < N) (_hr : 1 ≤ r)
    (hcCA_len : cCA.length = N) (hcCB_len : cCB.length = N)
    (hcCA_ones : ones cCA = r) (hcCB_ones : ones cCB = r)
    (ha0_le : a0 ≤ N - 2) (ha1_le : a1 ≤ N - 2) (ha2_le : a2 ≤ N - 2)
    (ha01 : a0 ≠ a1) (ha02 : a0 ≠ a2) (hb_ne : b_sw1 ≠ b_sw2)
    (hcC_sw_01 : cCA[a0]! = false ∧ cCA[a0 + 1]! = true ∧ cCB[a0]! = true ∧ cCB[a0 + 1]! = false)
    (hCA_sw_b : cCA[a1]! = b_sw1 ∧ cCA[a1 + 1]! = b_sw2)
    (hCB_sw_b : cCB[a2]! = b_sw1 ∧ cCB[a2 + 1]! = b_sw2)
    (heq_cb : cCB = cCA.take a0 ++ [true, false] ++ cCA.drop (a0 + 2)) :
    let b0 := ones (cCA.drop (a0 + 2))
    let b1 := ones (cCA.drop (a1 + 2))
    let b2 := ones (cCB.drop (a2 + 2))
    b0 ≤ r - 1 ∧ b1 ≤ r - 1 ∧ b2 ≤ r - 1 ∧ ¬ (b0 = b1 ∧ b1 = b2) := by
  intro b0 b1 b2
  have hb_le : ∀ (L : List Bool) (k : Nat), ones L = r → (∃ idx < L.length, idx < k ∧ L[idx]! = true) →
      ones (L.drop k) ≤ r - 1 := by
    intro L k hL ⟨idx, hidx_lt, hidx_k, htrue⟩
    have h1 : L = L.take k ++ L.drop k := (List.take_append_drop k L).symm
    have h2 : ones L = ones (L.take k) + ones (L.drop k) := by
      conv => lhs; rw [h1, ones_append]
    have htake : 1 ≤ ones (L.take k) := by
      have ht_split := List.take_append_drop idx (L.take k)
      have hidx_tk : idx < (L.take k).length := by simp [List.length_take]; omega
      have hdrop_tk : (L.take k).drop idx = (L.take k)[idx]! :: (L.take k).drop (idx + 1) := by
        have hgen : ∀ (xs : List Bool) (i : Nat), i < xs.length →
            xs.drop i = xs[i]! :: xs.drop (i + 1) := by
          intro xs
          induction xs with
          | nil => intro i hi; simp at hi
          | cons x rest ihx =>
            intro i hi
            cases i with
            | zero => simp [List.drop_zero]
            | succ i' =>
              simp only [List.length_cons] at hi
              simp only [List.drop_succ_cons]
              have hg : (x :: rest)[i' + 1]! = rest[i']! := by simp
              rw [hg]; exact ihx i' (by omega)
        exact hgen (L.take k) idx hidx_tk
      have hget_tk : (L.take k)[idx]! = true := by
        rw [list_getElem!_eq (L.take k) idx hidx_tk, List.getElem_take, ← list_getElem!_eq L idx hidx_lt]
        exact htrue
      rw [← ht_split, hdrop_tk, hget_tk, ones_append]
      simp [ones]; omega
    omega
  have hb0_le : b0 ≤ r - 1 := hb_le cCA (a0 + 2) hcCA_ones
    ⟨a0 + 1, by rw [hcCA_len]; omega, by omega, hcC_sw_01.2.1⟩
  have hb1_le : b1 ≤ r - 1 := by
    apply hb_le cCA (a1 + 2) hcCA_ones
    cases hb1' : b_sw1
    · refine ⟨a1 + 1, by rw [hcCA_len]; omega, by omega, ?_⟩
      have : b_sw2 = true := by cases b_sw2 <;> simp_all
      rw [hCA_sw_b.2, this]
    · refine ⟨a1, by rw [hcCA_len]; omega, by omega, ?_⟩
      rw [hCA_sw_b.1, hb1']
  have hb2_le : b2 ≤ r - 1 := by
    apply hb_le cCB (a2 + 2) hcCB_ones
    cases hb1' : b_sw1
    · refine ⟨a2 + 1, by rw [hcCB_len]; omega, by omega, ?_⟩
      have : b_sw2 = true := by cases b_sw2 <;> simp_all
      rw [hCB_sw_b.2, this]
    · refine ⟨a2, by rw [hcCB_len]; omega, by omega, ?_⟩
      rw [hCB_sw_b.1, hb1']
  have hnot_beq : ¬ (b0 = b1 ∧ b1 = b2) := by
    rintro ⟨hb01, hb12⟩
    have hb02 : b0 = b2 := hb01.trans hb12
    have ha1_eq : a1 = a0 + 1 ∧ b_sw1 = true := by
      rcases (by omega : a1 < a0 ∨ a0 + 1 < a1 ∨ a1 = a0 + 1) with hlt | hgt | heq
      · exfalso
        have hlt_b := ones_drop_succ_lt_of_getElem_true cCA (a1 + 2) (a0 + 1)
          (by omega) (by rw [hcCA_len]; omega) hcC_sw_01.2.1
        change b0 + 1 ≤ b1 at hlt_b
        omega
      · exfalso
        have hex : cCA[a1]! = true ∨ cCA[a1 + 1]! = true := by
          cases hb1' : b_sw1 <;> cases hb2' : b_sw2
          · subst hb1'; subst hb2'; exact absurd rfl hb_ne
          · right; rw [hCA_sw_b.2, hb2']
          · left; rw [hCA_sw_b.1, hb1']
          · subst hb1'; subst hb2'; exact absurd rfl hb_ne
        rcases hex with ht | ht
        · have hlt_b := ones_drop_succ_lt_of_getElem_true cCA (a0 + 2) a1
            (by omega) (by rw [hcCA_len]; omega) ht
          have hmono : ones (cCA.drop (a1 + 2)) ≤ ones (cCA.drop (a1 + 1)) := by
            have hsp : cCA.drop (a1 + 1) =
                (cCA.drop (a1 + 1)).take 1 ++ cCA.drop (a1 + 2) := by
              have h1 := List.take_append_drop 1 (cCA.drop (a1 + 1))
              rw [List.drop_drop, show a1 + 1 + 1 = a1 + 2 by omega] at h1
              exact h1.symm
            rw [hsp, ones_append]; omega
          change b1 ≤ ones (cCA.drop (a1 + 1)) at hmono
          change ones (cCA.drop (a1 + 1)) + 1 ≤ b0 at hlt_b
          omega
        · have hlt_b := ones_drop_succ_lt_of_getElem_true cCA (a0 + 2) (a1 + 1)
            (by omega) (by rw [hcCA_len]; omega) ht
          change b1 + 1 ≤ b0 at hlt_b
          omega
      · refine ⟨heq, ?_⟩
        have hcA_a1 : cCA[a1]! = true := by rw [heq]; exact hcC_sw_01.2.1
        rw [hCA_sw_b.1] at hcA_a1
        exact hcA_a1
    have hcCB_b0 : ones (cCB.drop (a0 + 2)) = b0 := by
      have hlen_pre : (cCA.take a0 ++ [true, false]).length = a0 + 2 := by
        simp [List.length_append, List.length_take, hcCA_len]; omega
      rw [heq_cb, List.drop_append_of_le_length (by rw [hlen_pre]; exact Nat.le_refl _),
          List.drop_of_length_le (by rw [hlen_pre]; exact Nat.le_refl _), List.nil_append]
    have ha2_eq : a2 + 1 = a0 ∧ b_sw1 = false := by
      rcases (by omega : a0 < a2 ∨ a2 + 1 < a0 ∨ a2 + 1 = a0) with hgt | hlt | heq
      · exfalso
        have hex : cCB[a2]! = true ∨ cCB[a2 + 1]! = true := by
          cases hb1' : b_sw1 <;> cases hb2' : b_sw2
          · subst hb1'; subst hb2'; exact absurd rfl hb_ne
          · right; rw [hCB_sw_b.2, hb2']
          · left; rw [hCB_sw_b.1, hb1']
          · subst hb1'; subst hb2'; exact absurd rfl hb_ne
        rcases hex with ht | ht
        · have ha2_ne : a2 ≠ a0 + 1 := by
            intro heq'
            rw [heq', hcC_sw_01.2.2.2] at ht
            exact Bool.noConfusion ht
          have hlt_b := ones_drop_succ_lt_of_getElem_true cCB (a0 + 2) a2
            (by omega) (by rw [hcCB_len]; omega) ht
          have hmono : ones (cCB.drop (a2 + 2)) ≤ ones (cCB.drop (a2 + 1)) := by
            have hsp : cCB.drop (a2 + 1) =
                (cCB.drop (a2 + 1)).take 1 ++ cCB.drop (a2 + 2) := by
              have h1 := List.take_append_drop 1 (cCB.drop (a2 + 1))
              rw [List.drop_drop, show a2 + 1 + 1 = a2 + 2 by omega] at h1
              exact h1.symm
            rw [hsp, ones_append]; omega
          rw [hcCB_b0] at hlt_b
          change b2 ≤ ones (cCB.drop (a2 + 1)) at hmono
          change ones (cCB.drop (a2 + 1)) + 1 ≤ b0 at hlt_b
          omega
        · have hlt_b := ones_drop_succ_lt_of_getElem_true cCB (a0 + 2) (a2 + 1)
            (by omega) (by rw [hcCB_len]; omega) ht
          rw [hcCB_b0] at hlt_b
          change b2 + 1 ≤ b0 at hlt_b
          omega
      · exfalso
        have hlt_b := ones_drop_succ_lt_of_getElem_true cCB (a2 + 2) a0
          (by omega) (by rw [hcCB_len]; omega) hcC_sw_01.2.2.1
        have hmono : ones (cCB.drop (a0 + 2)) ≤ ones (cCB.drop (a0 + 1)) := by
          have hsp : cCB.drop (a0 + 1) =
              (cCB.drop (a0 + 1)).take 1 ++ cCB.drop (a0 + 2) := by
            have h1 := List.take_append_drop 1 (cCB.drop (a0 + 1))
            rw [List.drop_drop, show a0 + 1 + 1 = a0 + 2 by omega] at h1
            exact h1.symm
          rw [hsp, ones_append]; omega
        rw [hcCB_b0] at hmono
        change b0 ≤ ones (cCB.drop (a0 + 1)) at hmono
        change ones (cCB.drop (a0 + 1)) + 1 ≤ b2 at hlt_b
        omega
      · refine ⟨heq, ?_⟩
        have hcB_a2p1 : cCB[a2 + 1]! = true := by rw [heq]; exact hcC_sw_01.2.2.1
        rw [hCB_sw_b.2] at hcB_a2p1
        cases hb1' : b_sw1 <;> cases hb2' : b_sw2
        · subst hb1'; subst hb2'; exact absurd rfl hb_ne
        · rfl
        · rw [hb2'] at hcB_a2p1; exact absurd hcB_a2p1 (by decide)
        · subst hb1'; subst hb2'; exact absurd rfl hb_ne
    rw [ha1_eq.2] at ha2_eq
    exact Bool.noConfusion ha2_eq.2
  exact ⟨hb0_le, hb1_le, hb2_le, hnot_beq⟩

private theorem le_sub_two_succ_lt {x N : Nat} (hN : 3 < N) (hx : x ≤ N - 2) : x + 1 < N := by omega

private theorem halg_neg_w20 (wa ca cb wb t0 t1 t2 : Int)
    (h1 : wa - ca = -t1) (h2 : ca - cb = t0) (h3 : cb - wb = t2) :
    wa - wb = t0 + (-1) * (t1 - t2) := by omega

private theorem halg_pos_w20 (wa ca cb wb t0 t1 t2 : Int)
    (h1 : wa - ca = t1) (h2 : ca - cb = t0) (h3 : cb - wb = -t2) :
    wa - wb = t0 + 1 * (t1 - t2) := by omega

private theorem halg_s1_w20 (t0 t1 t2 s : Int)
    (h : s = t0 + (-1) * (t1 - t2)) : 1 * t0 + (-1) * t1 + 1 * t2 = s := by omega

private theorem halg_s2_w20 (t0 t1 t2 s : Int)
    (h : s = t0 + 1 * (t1 - t2)) : 1 * t0 + 1 * t1 + (-1) * t2 = s := by omega

private theorem shift_lt_sub_two_w20 (N c x : Nat) (hN : 1 < N) (hc : c < N)
    (_hx : x < N) (hne : c ≠ (x + 1) % N) : (x + (N - c)) % N ≤ N - 2 := by
  have hN_pos : 0 < N := Nat.lt_trans (by decide : 0 < 1) hN
  have hltN : (x + (N - c)) % N < N := Nat.mod_lt _ hN_pos
  have hne_N1 : (x + (N - c)) % N ≠ N - 1 := by
    intro heq
    apply hne
    have h1 : (x + 1 + (N - c)) % N = 0 := by
      rw [show x + 1 + (N - c) = (x + (N - c)) + 1 by omega, Nat.add_mod, heq,
          Nat.mod_eq_of_lt hN, show N - 1 + 1 = N by omega, Nat.mod_self]
    have h2' : ((x + 1) % N + (N - c)) % N = 0 := by
      rw [Nat.add_mod ((x + 1) % N) (N - c) N, Nat.mod_mod, ← Nat.add_mod (x + 1) (N - c) N, h1]
    have hlt1 : (x + 1) % N < N := Nat.mod_lt _ hN_pos
    by_cases hle' : c ≤ (x + 1) % N
    · have hsum : (x + 1) % N + (N - c) = ((x + 1) % N - c) + N := by omega
      have hsub_lt : (x + 1) % N - c < N := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlt1
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt] at h2'
      omega
    · have hsum : (x + 1) % N + (N - c) < N := by omega
      rw [Nat.mod_eq_of_lt hsum] at h2'
      omega
  omega

private theorem shift_inj_w20 (N c x y : Nat) (hc : c < N) (hx : x < N) (hy : y < N)
    (hne : x ≠ y) : (x + (N - c)) % N ≠ (y + (N - c)) % N := by
  intro heq
  apply hne
  have h1 : ((x + (N - c)) % N + c) % N = ((y + (N - c)) % N + c) % N := by rw [heq]
  have hmod_x : ((x + (N - c)) % N + c) % N = x := by
    rw [Nat.add_mod ((x + (N - c)) % N) c N, Nat.mod_mod, ← Nat.add_mod,
        show x + (N - c) + c = x + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  have hmod_y : ((y + (N - c)) % N + c) % N = y := by
    rw [Nat.add_mod ((y + (N - c)) % N) c N, Nat.mod_mod, ← Nat.add_mod,
        show y + (N - c) + c = y + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
  rw [hmod_x, hmod_y] at h1
  exact h1

private theorem k1_sigma_cut_alg_w20 (N a0 a1 a2 : Nat) (b_sw1 b_sw2 : Bool)
    (cCA cCB cWA cWB : List Bool)
    (hcCA_len : cCA.length = N) (hcCB_len : cCB.length = N)
    (ha0_le : a0 ≤ N - 2) (ha1_le : a1 ≤ N - 2) (ha2_le : a2 ≤ N - 2)
    (ha01 : a0 ≠ a1) (ha02 : a0 ≠ a2) (ha12 : a1 ≠ a2) (hb_ne : b_sw1 ≠ b_sw2)
    (hCA_0 : cCA[a0]! = false) (hCA_1 : cCA[a0 + 1]! = true)
    (hcC_dec : (cCA[a0]! = false ∧ cCA[a0 + 1]! = true →
          cCA = cCA.take a0 ++ [false, true] ++ cCA.drop (a0 + 2) ∧
          cCB = cCA.take a0 ++ [true, false] ++ cCA.drop (a0 + 2)) ∧
        (cCA[a0]! = true ∧ cCA[a0 + 1]! = false →
          cCA = cCA.take a0 ++ [true, false] ++ cCA.drop (a0 + 2) ∧
          cCB = cCA.take a0 ++ [false, true] ++ cCA.drop (a0 + 2)))
    (hA_0 : cCA[a1]! = b_sw1) (hA_1 : cCA[a1 + 1]! = b_sw2)
    (hcA_dec : (cCA[a1]! = false ∧ cCA[a1 + 1]! = true →
          cCA = cCA.take a1 ++ [false, true] ++ cCA.drop (a1 + 2) ∧
          cWA = cCA.take a1 ++ [true, false] ++ cCA.drop (a1 + 2)) ∧
        (cCA[a1]! = true ∧ cCA[a1 + 1]! = false →
          cCA = cCA.take a1 ++ [true, false] ++ cCA.drop (a1 + 2) ∧
          cWA = cCA.take a1 ++ [false, true] ++ cCA.drop (a1 + 2)))
    (hB_0 : cCB[a2]! = b_sw1) (hB_1 : cCB[a2 + 1]! = b_sw2)
    (hcB_dec : (cCB[a2]! = false ∧ cCB[a2 + 1]! = true →
          cCB = cCB.take a2 ++ [false, true] ++ cCB.drop (a2 + 2) ∧
          cWB = cCB.take a2 ++ [true, false] ++ cCB.drop (a2 + 2)) ∧
        (cCB[a2]! = true ∧ cCB[a2 + 1]! = false →
          cCB = cCB.take a2 ++ [true, false] ++ cCB.drop (a2 + 2) ∧
          cWB = cCB.take a2 ++ [false, true] ++ cCB.drop (a2 + 2))) :
    (wordC cWA : Int) - (wordC cWB : Int) =
      ((2 ^ a0 * 3 ^ ones (cCA.drop (a0 + 2)) : Nat) : Int) +
        (if b_sw1 then 1 else -1) *
          (((2 ^ a1 * 3 ^ ones (cCA.drop (a1 + 2)) : Nat) : Int) -
            ((2 ^ a2 * 3 ^ ones (cCB.drop (a2 + 2)) : Nat) : Int)) ∧
    (wordC cWA : Int) - (wordC cWB : Int) ≠ 0 ∧
    ((2 ^ (Nat.min a0 (Nat.min a1 a2)) : Nat) : Int) ∣ ((wordC cWA : Int) - (wordC cWB : Int)) ∧
    ¬ (((2 ^ (Nat.min a0 (Nat.min a1 a2) + 1) : Nat) : Int) ∣
      ((wordC cWA : Int) - (wordC cWB : Int))) := by
  have hcC_diff : (wordC cCA : Int) - (wordC cCB : Int) =
      ((2 ^ a0 * 3 ^ ones (cCA.drop (a0 + 2)) : Nat) : Int) := by
    have hsw := wordC_swap (cCA.take a0) (cCA.drop (a0 + 2))
    have hlen_take : (cCA.take a0).length = a0 :=
      List.length_take_of_le (hcCA_len.symm ▸ Nat.le_trans ha0_le (Nat.sub_le N 2))
    have heq_ca : cCA = cCA.take a0 ++ [false, true] ++ cCA.drop (a0 + 2) :=
      (hcC_dec.1 ⟨hCA_0, hCA_1⟩).1
    have heq_cb : cCB = cCA.take a0 ++ [true, false] ++ cCA.drop (a0 + 2) :=
      (hcC_dec.1 ⟨hCA_0, hCA_1⟩).2
    conv => lhs; rw [heq_ca, heq_cb, hsw, hlen_take, Int.natCast_add]
    exact int_add_sub_cancel_left _ _
  have hlenA_tk : (cCA.take a1).length = a1 :=
    List.length_take_of_le (hcCA_len.symm ▸ Nat.le_trans ha1_le (Nat.sub_le N 2))
  have hlenB_tk : (cCB.take a2).length = a2 :=
    List.length_take_of_le (hcCB_len.symm ▸ Nat.le_trans ha2_le (Nat.sub_le N 2))
  cases hb1' : b_sw1 <;> cases hb2' : b_sw2
  · subst hb1'; subst hb2'; exact absurd rfl hb_ne
  · have hcA_diff : (wordC cWA : Int) - (wordC cCA : Int) =
        - ((2 ^ a1 * 3 ^ ones (cCA.drop (a1 + 2)) : Nat) : Int) := by
      have heq_ca : cCA = cCA.take a1 ++ [false, true] ++ cCA.drop (a1 + 2) :=
        (hcA_dec.1 ⟨hb1' ▸ hA_0, hb2' ▸ hA_1⟩).1
      have heq_wa : cWA = cCA.take a1 ++ [true, false] ++ cCA.drop (a1 + 2) :=
        (hcA_dec.1 ⟨hb1' ▸ hA_0, hb2' ▸ hA_1⟩).2
      have hsw := wordC_swap (cCA.take a1) (cCA.drop (a1 + 2))
      conv => lhs; rw [heq_ca, heq_wa, hsw, hlenA_tk, Int.natCast_add]
      exact int_sub_add_cancel_left _ _
    have hcB_diff : (wordC cCB : Int) - (wordC cWB : Int) =
        ((2 ^ a2 * 3 ^ ones (cCB.drop (a2 + 2)) : Nat) : Int) := by
      have heq_cb : cCB = cCB.take a2 ++ [false, true] ++ cCB.drop (a2 + 2) :=
        (hcB_dec.1 ⟨hb1' ▸ hB_0, hb2' ▸ hB_1⟩).1
      have heq_wb : cWB = cCB.take a2 ++ [true, false] ++ cCB.drop (a2 + 2) :=
        (hcB_dec.1 ⟨hb1' ▸ hB_0, hb2' ▸ hB_1⟩).2
      have hsw := wordC_swap (cCB.take a2) (cCB.drop (a2 + 2))
      conv => lhs; rw [heq_cb, heq_wb, hsw, hlenB_tk, Int.natCast_add]
      exact int_add_sub_cancel_left _ _
    have hsig : (wordC cWA : Int) - (wordC cWB : Int) =
        ((2 ^ a0 * 3 ^ ones (cCA.drop (a0 + 2)) : Nat) : Int) +
          (-1) * (((2 ^ a1 * 3 ^ ones (cCA.drop (a1 + 2)) : Nat) : Int) -
            ((2 ^ a2 * 3 ^ ones (cCB.drop (a2 + 2)) : Nat) : Int)) :=
      halg_neg_w20 _ _ _ _ _ _ _ hcA_diff hcC_diff hcB_diff
    have h2ad := two_adic_nonzero_of_distinct a0 a1 a2
      (ones (cCA.drop (a0 + 2))) (ones (cCA.drop (a1 + 2))) (ones (cCB.drop (a2 + 2)))
      1 (-1) 1 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) ha01 ha02 ha12
    have hS_eq : 1 * ((2 ^ a0 * 3 ^ ones (cCA.drop (a0 + 2)) : Nat) : Int) +
        (-1) * ((2 ^ a1 * 3 ^ ones (cCA.drop (a1 + 2)) : Nat) : Int) +
        1 * ((2 ^ a2 * 3 ^ ones (cCB.drop (a2 + 2)) : Nat) : Int) =
        (wordC cWA : Int) - (wordC cWB : Int) :=
      halg_s1_w20 _ _ _ _ hsig
    rw [hS_eq] at h2ad
    exact ⟨hsig, h2ad.1, h2ad.2.1, h2ad.2.2⟩
  · have hcA_diff : (wordC cWA : Int) - (wordC cCA : Int) =
        ((2 ^ a1 * 3 ^ ones (cCA.drop (a1 + 2)) : Nat) : Int) := by
      have heq_ca : cCA = cCA.take a1 ++ [true, false] ++ cCA.drop (a1 + 2) :=
        (hcA_dec.2 ⟨hb1' ▸ hA_0, hb2' ▸ hA_1⟩).1
      have heq_wa : cWA = cCA.take a1 ++ [false, true] ++ cCA.drop (a1 + 2) :=
        (hcA_dec.2 ⟨hb1' ▸ hA_0, hb2' ▸ hA_1⟩).2
      have hsw := wordC_swap (cCA.take a1) (cCA.drop (a1 + 2))
      conv => lhs; rw [heq_ca, heq_wa, hsw, hlenA_tk, Int.natCast_add]
      exact int_add_sub_cancel_left _ _
    have hcB_diff : (wordC cCB : Int) - (wordC cWB : Int) =
        - ((2 ^ a2 * 3 ^ ones (cCB.drop (a2 + 2)) : Nat) : Int) := by
      have heq_cb : cCB = cCB.take a2 ++ [true, false] ++ cCB.drop (a2 + 2) :=
        (hcB_dec.2 ⟨hb1' ▸ hB_0, hb2' ▸ hB_1⟩).1
      have heq_wb : cWB = cCB.take a2 ++ [false, true] ++ cCB.drop (a2 + 2) :=
        (hcB_dec.2 ⟨hb1' ▸ hB_0, hb2' ▸ hB_1⟩).2
      have hsw := wordC_swap (cCB.take a2) (cCB.drop (a2 + 2))
      conv => lhs; rw [heq_cb, heq_wb, hsw, hlenB_tk, Int.natCast_add]
      exact int_sub_add_cancel_left _ _
    have hsig : (wordC cWA : Int) - (wordC cWB : Int) =
        ((2 ^ a0 * 3 ^ ones (cCA.drop (a0 + 2)) : Nat) : Int) +
          1 * (((2 ^ a1 * 3 ^ ones (cCA.drop (a1 + 2)) : Nat) : Int) -
            ((2 ^ a2 * 3 ^ ones (cCB.drop (a2 + 2)) : Nat) : Int)) :=
      halg_pos_w20 _ _ _ _ _ _ _ hcA_diff hcC_diff hcB_diff
    have h2ad := two_adic_nonzero_of_distinct a0 a1 a2
      (ones (cCA.drop (a0 + 2))) (ones (cCA.drop (a1 + 2))) (ones (cCB.drop (a2 + 2)))
      1 1 (-1) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) ha01 ha02 ha12
    have hS_eq : 1 * ((2 ^ a0 * 3 ^ ones (cCA.drop (a0 + 2)) : Nat) : Int) +
        1 * ((2 ^ a1 * 3 ^ ones (cCA.drop (a1 + 2)) : Nat) : Int) +
        (-1) * ((2 ^ a2 * 3 ^ ones (cCB.drop (a2 + 2)) : Nat) : Int) =
        (wordC cWA : Int) - (wordC cWB : Int) :=
      halg_s2_w20 _ _ _ _ hsig
    rw [hS_eq] at h2ad
    exact ⟨hsig, h2ad.1, h2ad.2.1, h2ad.2.2⟩
  · subst hb1'; subst hb2'; exact absurd rfl hb_ne

private theorem k1_sigma_cut_case (N r _k_inv p q_swap c : Nat)
    (hN : 3 < N) (_hr : 1 ≤ r)
    (C_A C_B W_A W_B : List Bool)
    (hCA_len : C_A.length = N) (hCB_len : C_B.length = N)
    (hWA_len : W_A.length = N) (hWB_len : W_B.length = N)
    (hCA_ones : ones C_A = r) (hCB_ones : ones C_B = r)
    (hp : p < N) (hq : q_swap < N)
    (hp_ne_N2 : p ≠ N - 2) (hq_ne_N2 : q_swap ≠ N - 2) (hp_ne_q : p ≠ q_swap)
    (hc : c < N) (hc_not : c ∉ [N - 1, (p + 1) % N, (q_swap + 1) % N])
    (hC_sw : C_A[N - 2]! = false ∧ C_A[(N - 2 + 1) % N]! = true ∧
             C_B[N - 2]! = true ∧ C_B[(N - 2 + 1) % N]! = false)
    (hC_mid : ∀ j, j < N → j ≠ N - 2 → j ≠ (N - 2 + 1) % N → C_B[j]! = C_A[j]!)
    (b_sw1 b_sw2 : Bool) (hb_ne : b_sw1 ≠ b_sw2)
    (hA_sw : C_A[p]! = b_sw1 ∧ C_A[(p + 1) % N]! = b_sw2 ∧
             W_A[p]! = b_sw2 ∧ W_A[(p + 1) % N]! = b_sw1)
    (hA_mid : ∀ j, j < N → j ≠ p → j ≠ (p + 1) % N → W_A[j]! = C_A[j]!)
    (hB_sw : C_B[q_swap]! = b_sw1 ∧ C_B[(q_swap + 1) % N]! = b_sw2 ∧
             W_B[q_swap]! = b_sw2 ∧ W_B[(q_swap + 1) % N]! = b_sw1)
    (hB_mid : ∀ j, j < N → j ≠ q_swap → j ≠ (q_swap + 1) % N → W_B[j]! = C_B[j]!) :
    ∃ (a0 a1 a2 b0 b1 b2 : Nat),
      a0 ≤ N - 2 ∧ a1 ≤ N - 2 ∧ a2 ≤ N - 2 ∧
      a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2 ∧
      b0 ≤ r - 1 ∧ b1 ≤ r - 1 ∧ b2 ≤ r - 1 ∧
      ¬ (b0 = b1 ∧ b1 = b2) ∧
      let eps : Int := if b_sw1 then 1 else -1
      let Sigma_c : Int := (wordC (rotL c W_A) : Int) - (wordC (rotL c W_B) : Int)
      Sigma_c = ((2 ^ a0 * 3 ^ b0 : Nat) : Int) +
        eps * (((2 ^ a1 * 3 ^ b1 : Nat) : Int) - ((2 ^ a2 * 3 ^ b2 : Nat) : Int)) ∧
      Sigma_c ≠ 0 ∧
      ((2 ^ (Nat.min a0 (Nat.min a1 a2)) : Nat) : Int) ∣ Sigma_c ∧
      ¬ (((2 ^ (Nat.min a0 (Nat.min a1 a2) + 1) : Nat) : Int) ∣ Sigma_c) := by
  have hN_gt1 : 1 < N := Nat.lt_trans (by decide : 1 < 3) hN
  have hN_pos : 0 < N := Nat.lt_trans (by decide : 0 < 3) hN
  have hc_N1 : c ≠ N - 1 := fun h => hc_not (by simp [h])
  have hc_p1 : c ≠ (p + 1) % N := fun h => hc_not (by simp [h])
  have hc_q1 : c ≠ (q_swap + 1) % N := fun h => hc_not (by simp [h])
  obtain ⟨a0, ha0_def⟩ : ∃ x, x = (N - 2 + (N - c)) % N := ⟨_, rfl⟩
  obtain ⟨a1, ha1_def⟩ : ∃ x, x = (p + (N - c)) % N := ⟨_, rfl⟩
  obtain ⟨a2, ha2_def⟩ : ∃ x, x = (q_swap + (N - c)) % N := ⟨_, rfl⟩
  have hN2_lt : N - 2 < N := Nat.sub_lt hN_pos (by decide)
  have ha0_le : a0 ≤ N - 2 := ha0_def ▸ shift_lt_sub_two_w20 N c (N - 2) hN_gt1 hc hN2_lt
    (by rw [Nat.mod_eq_of_lt (by omega), show N - 2 + 1 = N - 1 by omega]; exact hc_N1)
  have ha1_le : a1 ≤ N - 2 := ha1_def ▸ shift_lt_sub_two_w20 N c p hN_gt1 hc hp hc_p1
  have ha2_le : a2 ≤ N - 2 := ha2_def ▸ shift_lt_sub_two_w20 N c q_swap hN_gt1 hc hq hc_q1
  have ha01 : a0 ≠ a1 := ha0_def ▸ ha1_def ▸ shift_inj_w20 N c (N - 2) p hc hN2_lt hp hp_ne_N2.symm
  have ha02 : a0 ≠ a2 := ha0_def ▸ ha2_def ▸ shift_inj_w20 N c (N - 2) q_swap hc hN2_lt hq hq_ne_N2.symm
  have ha12 : a1 ≠ a2 := ha1_def ▸ ha2_def ▸ shift_inj_w20 N c p q_swap hc hp hq hp_ne_q
  obtain ⟨cCA, hcCA_def⟩ : ∃ x, x = rotL c C_A := ⟨_, rfl⟩
  obtain ⟨cCB, hcCB_def⟩ : ∃ x, x = rotL c C_B := ⟨_, rfl⟩
  obtain ⟨cWA, hcWA_def⟩ : ∃ x, x = rotL c W_A := ⟨_, rfl⟩
  obtain ⟨cWB, hcWB_def⟩ : ∃ x, x = rotL c W_B := ⟨_, rfl⟩
  have hcCA_len : cCA.length = N := by rw [hcCA_def, rotL_length, hCA_len]
  have hcCB_len : cCB.length = N := by rw [hcCB_def, rotL_length, hCB_len]
  have hcWA_len : cWA.length = N := by rw [hcWA_def, rotL_length, hWA_len]
  have hcWB_len : cWB.length = N := by rw [hcWB_def, rotL_length, hWB_len]
  have hC_sw' : C_A[N - 2]! = true ∧ C_A[(N - 2 + 1) % C_A.length]! = false ∧
      C_B[N - 2]! = false ∧ C_B[(N - 2 + 1) % C_A.length]! = true ∨
      C_A[N - 2]! = false ∧ C_A[(N - 2 + 1) % C_A.length]! = true ∧
      C_B[N - 2]! = true ∧ C_B[(N - 2 + 1) % C_A.length]! = false := by
    rw [hCA_len]; exact Or.inr hC_sw
  obtain ⟨hcC_sw, hcC_mid⟩ := rotL_preserves_swap_pos (u := C_A) (v := C_B) (p := N - 2) (s := c)
    (by rw [hCA_len, hCB_len]) (by rw [hCA_len]; omega) (by rw [hCA_len]; omega)
    (by rw [hCA_len]; exact hc) hC_sw' (by rw [hCA_len]; exact hC_mid)
  rw [hCA_len, ← hcCA_def, ← hcCB_def] at hcC_sw hcC_mid
  have hA_sw' : C_A[p]! = true ∧ C_A[(p + 1) % C_A.length]! = false ∧
      W_A[p]! = false ∧ W_A[(p + 1) % C_A.length]! = true ∨
      C_A[p]! = false ∧ C_A[(p + 1) % C_A.length]! = true ∧
      W_A[p]! = true ∧ W_A[(p + 1) % C_A.length]! = false := by
    rw [hCA_len]
    cases b_sw1 <;> cases b_sw2
    · exact absurd rfl hb_ne
    · exact Or.inr hA_sw
    · exact Or.inl hA_sw
    · exact absurd rfl hb_ne
  obtain ⟨hcA_sw, hcA_mid⟩ := rotL_preserves_swap_pos (u := C_A) (v := W_A) (p := p) (s := c)
    (by rw [hCA_len, hWA_len]) (by rw [hCA_len]; omega) (by rw [hCA_len]; exact hp)
    (by rw [hCA_len]; exact hc) hA_sw' (by rw [hCA_len]; exact hA_mid)
  rw [hCA_len, ← hcCA_def, ← hcWA_def] at hcA_sw hcA_mid
  have hB_sw' : C_B[q_swap]! = true ∧ C_B[(q_swap + 1) % C_B.length]! = false ∧
      W_B[q_swap]! = false ∧ W_B[(q_swap + 1) % C_B.length]! = true ∨
      C_B[q_swap]! = false ∧ C_B[(q_swap + 1) % C_B.length]! = true ∧
      W_B[q_swap]! = true ∧ W_B[(q_swap + 1) % C_B.length]! = false := by
    rw [hCB_len]
    cases b_sw1 <;> cases b_sw2
    · exact absurd rfl hb_ne
    · exact Or.inr hB_sw
    · exact Or.inl hB_sw
    · exact absurd rfl hb_ne
  obtain ⟨hcB_sw, hcB_mid⟩ := rotL_preserves_swap_pos (u := C_B) (v := W_B) (p := q_swap) (s := c)
    (by rw [hCB_len, hWB_len]) (by rw [hCB_len]; omega) (by rw [hCB_len]; exact hq)
    (by rw [hCB_len]; exact hc) hB_sw' (by rw [hCB_len]; exact hB_mid)
  rw [hCB_len, ← hcCB_def, ← hcWB_def] at hcB_sw hcB_mid
  have ha0_mod : (a0 + 1) % N = a0 + 1 := Nat.mod_eq_of_lt (by omega)
  have ha1_mod : (a1 + 1) % N = a1 + 1 := Nat.mod_eq_of_lt (by omega)
  have ha2_mod : (a2 + 1) % N = a2 + 1 := Nat.mod_eq_of_lt (by omega)
  rw [← ha0_def] at hcC_sw hcC_mid
  rw [← ha1_def] at hcA_sw hcA_mid
  rw [← ha2_def] at hcB_sw hcB_mid
  rw [ha0_mod] at hcC_sw hcC_mid
  rw [ha1_mod] at hcA_sw hcA_mid
  rw [ha2_mod] at hcB_sw hcB_mid
  have hidx_a0 : (c + a0) % N = N - 2 := by
    rw [ha0_def]; exact add_mod_sub_cancel_w20 (N - 2) c N hN2_lt hc
  have hidx_a1 : (c + a1) % N = p := by
    rw [ha1_def]; exact add_mod_sub_cancel_w20 p c N hp hc
  have hidx_a1s : (c + (a1 + 1)) % N = (p + 1) % N := by
    rw [ha1_def]; exact add_succ_mod_sub_cancel_w20 p c N (Nat.le_trans (by decide) (Nat.le_of_lt hN)) hp hc
  have hidx_a2 : (c + a2) % N = q_swap := by
    rw [ha2_def]; exact add_mod_sub_cancel_w20 q_swap c N hq hc
  have hidx_a2s : (c + (a2 + 1)) % N = (q_swap + 1) % N := by
    rw [ha2_def]; exact add_succ_mod_sub_cancel_w20 q_swap c N (Nat.le_trans (by decide) (Nat.le_of_lt hN)) hq hc
  have hcC_sw_01 : cCA[a0]! = false ∧ cCA[a0 + 1]! = true ∧
      cCB[a0]! = true ∧ cCB[a0 + 1]! = false := by
    rcases hcC_sw with h | h
    · exfalso
      have hget : cCA[a0]! = C_A[N - 2]! := by
        rw [hcCA_def, rotL_getElem! c C_A a0 (by rw [hCA_len]; omega), hCA_len, hidx_a0]
      rw [h.1, hC_sw.1] at hget; exact Bool.noConfusion hget
    · exact h
  have hcC_dec := interior_swap_decomp_w20 cCA cCB a0 (by rw [hcCA_len, hcCB_len])
    (by rw [hcCA_len]; omega) (by rw [hcCA_len]; exact hcC_mid)
    (by rw [hcC_sw_01.2.2.1, hcC_sw_01.2.1]) (by rw [hcC_sw_01.2.2.2, hcC_sw_01.1])
  have ha1_ltN : a1 < N := Nat.lt_of_le_of_lt ha1_le hN2_lt
  have ha1p1_ltN : a1 + 1 < N := le_sub_two_succ_lt hN ha1_le
  have ha2_ltN : a2 < N := Nat.lt_of_le_of_lt ha2_le hN2_lt
  have ha2p1_ltN : a2 + 1 < N := le_sub_two_succ_lt hN ha2_le
  have hCA_sw_b : cCA[a1]! = b_sw1 ∧ cCA[a1 + 1]! = b_sw2 ∧
      cWA[a1]! = b_sw2 ∧ cWA[a1 + 1]! = b_sw1 := by
    have hg1 : cCA[a1]! = C_A[p]! := by
      rw [hcCA_def, rotL_getElem! c C_A a1 (hCA_len.symm ▸ ha1_ltN), hCA_len, hidx_a1]
    have hg2 : cCA[a1 + 1]! = C_A[(p + 1) % N]! := by
      rw [hcCA_def, rotL_getElem! c C_A (a1 + 1) (hCA_len.symm ▸ ha1p1_ltN), hCA_len, hidx_a1s]
    have hg3 : cWA[a1]! = W_A[p]! := by
      rw [hcWA_def, rotL_getElem! c W_A a1 (hWA_len.symm ▸ ha1_ltN), hWA_len, hidx_a1]
    have hg4 : cWA[a1 + 1]! = W_A[(p + 1) % N]! := by
      rw [hcWA_def, rotL_getElem! c W_A (a1 + 1) (hWA_len.symm ▸ ha1p1_ltN), hWA_len, hidx_a1s]
    rw [hg1, hg2, hg3, hg4]; exact hA_sw
  have hCB_sw_b : cCB[a2]! = b_sw1 ∧ cCB[a2 + 1]! = b_sw2 ∧
      cWB[a2]! = b_sw2 ∧ cWB[a2 + 1]! = b_sw1 := by
    have hg1 : cCB[a2]! = C_B[q_swap]! := by
      rw [hcCB_def, rotL_getElem! c C_B a2 (hCB_len.symm ▸ ha2_ltN), hCB_len, hidx_a2]
    have hg2 : cCB[a2 + 1]! = C_B[(q_swap + 1) % N]! := by
      rw [hcCB_def, rotL_getElem! c C_B (a2 + 1) (hCB_len.symm ▸ ha2p1_ltN), hCB_len, hidx_a2s]
    have hg3 : cWB[a2]! = W_B[q_swap]! := by
      rw [hcWB_def, rotL_getElem! c W_B a2 (hWB_len.symm ▸ ha2_ltN), hWB_len, hidx_a2]
    have hg4 : cWB[a2 + 1]! = W_B[(q_swap + 1) % N]! := by
      rw [hcWB_def, rotL_getElem! c W_B (a2 + 1) (hWB_len.symm ▸ ha2p1_ltN), hWB_len, hidx_a2s]
    rw [hg1, hg2, hg3, hg4]; exact hB_sw
  have hcA_dec := interior_swap_decomp_w20 cCA cWA a1 (by rw [hcCA_len, hcWA_len])
    (by rw [hcCA_len]; exact ha1p1_ltN) (by rw [hcCA_len]; exact hcA_mid)
    (by rw [hCA_sw_b.2.2.1, hCA_sw_b.2.1]) (by rw [hCA_sw_b.2.2.2, hCA_sw_b.1])
  have hcB_dec := interior_swap_decomp_w20 cCB cWB a2 (by rw [hcCB_len, hcWB_len])
    (by rw [hcCB_len]; exact ha2p1_ltN) (by rw [hcCB_len]; exact hcB_mid)
    (by rw [hCB_sw_b.2.2.1, hCB_sw_b.2.1]) (by rw [hCB_sw_b.2.2.2, hCB_sw_b.1])
  have heq_cb0 : cCB = cCA.take a0 ++ [true, false] ++ cCA.drop (a0 + 2) := by
    have h := hcC_dec.2
    rw [hcC_sw_01.1, hcC_sw_01.2.1] at h
    exact h
  have hones_cCA : ones cCA = r := by rw [hcCA_def, ones_rotL, hCA_ones]
  have hones_cCB : ones cCB = r := by rw [hcCB_def, ones_rotL, hCB_ones]
  obtain ⟨hb0_le, hb1_le, hb2_le, hnot_beq⟩ := k1_sigma_cut_b_data_w20 N r a0 a1 a2 b_sw1 b_sw2
    cCA cCB hN _hr hcCA_len hcCB_len hones_cCA hones_cCB ha0_le ha1_le ha2_le ha01 ha02 hb_ne
    hcC_sw_01 ⟨hCA_sw_b.1, hCA_sw_b.2.1⟩ ⟨hCB_sw_b.1, hCB_sw_b.2.1⟩ heq_cb0
  have hcC_dec' : (cCA[a0]! = false ∧ cCA[a0 + 1]! = true →
        cCA = cCA.take a0 ++ [false, true] ++ cCA.drop (a0 + 2) ∧
        cCB = cCA.take a0 ++ [true, false] ++ cCA.drop (a0 + 2)) ∧
      (cCA[a0]! = true ∧ cCA[a0 + 1]! = false →
        cCA = cCA.take a0 ++ [true, false] ++ cCA.drop (a0 + 2) ∧
        cCB = cCA.take a0 ++ [false, true] ++ cCA.drop (a0 + 2)) :=
    ⟨fun ⟨h0, h1⟩ => by rw [h0, h1] at hcC_dec; exact hcC_dec,
     fun ⟨h0, h1⟩ => by rw [h0, h1] at hcC_dec; exact hcC_dec⟩
  have hcA_dec' : (cCA[a1]! = false ∧ cCA[a1 + 1]! = true →
        cCA = cCA.take a1 ++ [false, true] ++ cCA.drop (a1 + 2) ∧
        cWA = cCA.take a1 ++ [true, false] ++ cCA.drop (a1 + 2)) ∧
      (cCA[a1]! = true ∧ cCA[a1 + 1]! = false →
        cCA = cCA.take a1 ++ [true, false] ++ cCA.drop (a1 + 2) ∧
        cWA = cCA.take a1 ++ [false, true] ++ cCA.drop (a1 + 2)) :=
    ⟨fun ⟨h0, h1⟩ => by rw [h0, h1] at hcA_dec; exact hcA_dec,
     fun ⟨h0, h1⟩ => by rw [h0, h1] at hcA_dec; exact hcA_dec⟩
  have hcB_dec' : (cCB[a2]! = false ∧ cCB[a2 + 1]! = true →
        cCB = cCB.take a2 ++ [false, true] ++ cCB.drop (a2 + 2) ∧
        cWB = cCB.take a2 ++ [true, false] ++ cCB.drop (a2 + 2)) ∧
      (cCB[a2]! = true ∧ cCB[a2 + 1]! = false →
        cCB = cCB.take a2 ++ [true, false] ++ cCB.drop (a2 + 2) ∧
        cWB = cCB.take a2 ++ [false, true] ++ cCB.drop (a2 + 2)) :=
    ⟨fun ⟨h0, h1⟩ => by rw [h0, h1] at hcB_dec; exact hcB_dec,
     fun ⟨h0, h1⟩ => by rw [h0, h1] at hcB_dec; exact hcB_dec⟩
  have halg := k1_sigma_cut_alg_w20 N a0 a1 a2 b_sw1 b_sw2 cCA cCB cWA cWB
    hcCA_len hcCB_len ha0_le ha1_le ha2_le ha01 ha02 ha12 hb_ne
    hcC_sw_01.1 hcC_sw_01.2.1 hcC_dec' hCA_sw_b.1 hCA_sw_b.2.1 hcA_dec'
    hCB_sw_b.1 hCB_sw_b.2.1 hcB_dec'
  rw [← hcWA_def, ← hcWB_def]
  refine ⟨a0, a1, a2, ones (cCA.drop (a0 + 2)),
    ones (cCA.drop (a1 + 2)), ones (cCB.drop (a2 + 2)),
    ha0_le, ha1_le, ha2_le, ha01, ha02, ha12, hb0_le, hb1_le, hb2_le, hnot_beq, ?_⟩
  exact halg

private theorem swap_at_N2_eq_other_w20 (N : Nat) (hN : 3 < N) (C1 C2 W1 u : List Bool)
    (b1 b2 : Bool) (hb : b1 ≠ b2) (hu_len : u.length = N - 2)
    (hC1_eq : C1 = u ++ [b1, b2]) (hC2_eq : C2 = u ++ [b2, b1]) (hW1_len : W1.length = N)
    (hsw : (C1[N - 2]! = true ∧ C1[(N - 2 + 1) % N]! = false ∧ W1[N - 2]! = false ∧ W1[(N - 2 + 1) % N]! = true) ∨
           (C1[N - 2]! = false ∧ C1[(N - 2 + 1) % N]! = true ∧ W1[N - 2]! = true ∧ W1[(N - 2 + 1) % N]! = false))
    (hmid : ∀ j, j < N → j ≠ N - 2 → j ≠ (N - 2 + 1) % N → W1[j]! = C1[j]!) :
    W1 = C2 := by
  have hC2_len : C2.length = N := by
    rw [hC2_eq]; simp only [List.length_append, List.length_cons, List.length_nil, hu_len]; omega
  apply List.ext_getElem (by rw [hW1_len, hC2_len])
  intro j hj1 hj2
  have hjN : j < N := by rw [hW1_len] at hj1; exact hj1
  rw [← list_getElem!_eq W1 j hj1, ← list_getElem!_eq C2 j hj2]
  have hC1_N2 : C1[N - 2]! = b1 := by
    rw [hC1_eq, list_getElem!_eq (u ++ [b1, b2]) (N - 2) (by simp only [List.length_append, List.length_cons, List.length_nil, hu_len]; omega),
        List.getElem_append_right (by rw [hu_len]; exact Nat.le_refl _)]
    simp only [hu_len, Nat.sub_self, List.getElem_cons_zero]
  have hC1_N1 : C1[N - 1]! = b2 := by
    rw [hC1_eq, list_getElem!_eq (u ++ [b1, b2]) (N - 1) (by simp only [List.length_append, List.length_cons, List.length_nil, hu_len]; omega),
        List.getElem_append_right (by rw [hu_len]; omega)]
    simp only [hu_len, show N - 1 - (N - 2) = 1 by omega]; rfl
  have hC2_N2 : C2[N - 2]! = b2 := by
    rw [hC2_eq, list_getElem!_eq (u ++ [b2, b1]) (N - 2) (by simp only [List.length_append, List.length_cons, List.length_nil, hu_len]; omega),
        List.getElem_append_right (by rw [hu_len]; exact Nat.le_refl _)]
    simp only [hu_len, Nat.sub_self, List.getElem_cons_zero]
  have hC2_N1 : C2[N - 1]! = b1 := by
    rw [hC2_eq, list_getElem!_eq (u ++ [b2, b1]) (N - 1) (by simp only [List.length_append, List.length_cons, List.length_nil, hu_len]; omega),
        List.getElem_append_right (by rw [hu_len]; omega)]
    simp only [hu_len, show N - 1 - (N - 2) = 1 by omega]; rfl
  by_cases hj1' : j = N - 2
  · subst hj1'
    rcases hsw with ⟨h0, _, h2, _⟩ | ⟨h0, _, h2, _⟩
    · rw [hC1_N2] at h0; rw [h2, hC2_N2]
      cases b1 <;> cases b2 <;> simp_all
    · rw [hC1_N2] at h0; rw [h2, hC2_N2]
      cases b1 <;> cases b2 <;> simp_all
  · by_cases hj2' : j = N - 1
    · subst hj2'
      have hmod : (N - 2 + 1) % N = N - 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [hmod] at hsw
      rcases hsw with ⟨_, h1, _, h3⟩ | ⟨_, h1, _, h3⟩
      · rw [hC1_N1] at h1; rw [h3, hC2_N1]
        cases b1 <;> cases b2 <;> simp_all
      · rw [hC1_N1] at h1; rw [h3, hC2_N1]
        cases b1 <;> cases b2 <;> simp_all
    · have hne2 : j ≠ (N - 2 + 1) % N := by rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hj_lt_u : j < u.length := by
        rw [hu_len]
        have hj_le : j ≤ N - 1 := Nat.le_pred_of_lt hjN
        have hj_lt1 : j < N - 1 := Nat.lt_of_le_of_ne hj_le hj2'
        exact Nat.lt_of_le_of_ne (Nat.le_pred_of_lt hj_lt1) hj1'
      have hlen12 : (u ++ [b1, b2]).length = N := by
        simp only [List.length_append, List.length_cons, List.length_nil, hu_len]; omega
      have hlen21 : (u ++ [b2, b1]).length = N := by
        simp only [List.length_append, List.length_cons, List.length_nil, hu_len]; omega
      rw [hmid j hjN hj1' hne2]
      rw [hC1_eq, hC2_eq,
          list_getElem!_eq (u ++ [b1, b2]) j (hlen12.symm ▸ hjN),
          list_getElem!_eq (u ++ [b2, b1]) j (hlen21.symm ▸ hjN),
          List.getElem_append_left hj_lt_u,
          List.getElem_append_left hj_lt_u]

private theorem swap_ends_diff_w20 (N : Nat) (hN : 3 < N) (C_A C_B u : List Bool)
    (hu_len : u.length = N - 2) (hCA_eq : C_A = u ++ [false, true]) (hCB_eq : C_B = u ++ [true, false]) :
    (C_A[N - 2]! = false ∧ C_A[(N - 2 + 1) % N]! = true ∧
     C_B[N - 2]! = true ∧ C_B[(N - 2 + 1) % N]! = false) ∧
    (∀ j, j < N → j ≠ N - 2 → j ≠ (N - 2 + 1) % N → C_B[j]! = C_A[j]!) := by
  have hCA_N2 : C_A[N - 2]! = false := by
    rw [hCA_eq, list_getElem!_eq (u ++ [false, true]) (N - 2) (by simp only [List.length_append, List.length_cons, List.length_nil, hu_len]; omega),
        List.getElem_append_right (by rw [hu_len]; exact Nat.le_refl _)]
    simp only [hu_len, Nat.sub_self, List.getElem_cons_zero]
  have hCA_N1 : C_A[N - 1]! = true := by
    rw [hCA_eq, list_getElem!_eq (u ++ [false, true]) (N - 1) (by simp only [List.length_append, List.length_cons, List.length_nil, hu_len]; omega),
        List.getElem_append_right (by rw [hu_len]; omega)]
    simp only [hu_len, show N - 1 - (N - 2) = 1 by omega]; rfl
  have hCB_N2 : C_B[N - 2]! = true := by
    rw [hCB_eq, list_getElem!_eq (u ++ [true, false]) (N - 2) (by simp only [List.length_append, List.length_cons, List.length_nil, hu_len]; omega),
        List.getElem_append_right (by rw [hu_len]; exact Nat.le_refl _)]
    simp only [hu_len, Nat.sub_self, List.getElem_cons_zero]
  have hCB_N1 : C_B[N - 1]! = false := by
    rw [hCB_eq, list_getElem!_eq (u ++ [true, false]) (N - 1) (by simp only [List.length_append, List.length_cons, List.length_nil, hu_len]; omega),
        List.getElem_append_right (by rw [hu_len]; omega)]
    simp only [hu_len, show N - 1 - (N - 2) = 1 by omega]; rfl
  refine ⟨⟨hCA_N2, by rw [Nat.mod_eq_of_lt (by omega), show N - 2 + 1 = N - 1 by omega]; exact hCA_N1,
           hCB_N2, by rw [Nat.mod_eq_of_lt (by omega), show N - 2 + 1 = N - 1 by omega]; exact hCB_N1⟩, ?_⟩
  intro j hj hj1 hj2
  rw [Nat.mod_eq_of_lt (by omega)] at hj2
  rw [hCA_eq, hCB_eq,
      list_getElem!_eq (u ++ [false, true]) j (by simp only [List.length_append, List.length_cons, List.length_nil, hu_len]; omega),
      list_getElem!_eq (u ++ [true, false]) j (by simp only [List.length_append, List.length_cons, List.length_nil, hu_len]; omega),
      List.getElem_append_left (by rw [hu_len]; omega),
      List.getElem_append_left (by rw [hu_len]; omega)]

/-- **Theorem W2 (`k1_sigma_nonzero_classification`, Tier 1, `(d)`, incl. `RT-VW-7`)**:
    Exhaustive `k = 1` swap-difference classification for coprime `N > 3`, `W ∈ N_1(N, r) \ N_0(N, r)`:
    1. The forbidden wrap-cut set `B = [N - 1, (p + 1) % N, (q_swap + 1) % N]` has `3` distinct
       elements (`N - 3 ≥ 1` untouched cuts `c ∉ B`).
    2. On every untouched cut `c < N`, `c ∉ B`, `Σ_c` has exact form
       `2^a0 * 3^b0 + ε * (2^a1 * 3^b1 - 2^a2 * 3^b2)` (`ε = ±1`, exclusive sign patterns
       `(+, +, -)` or `(+, -, +)`), pairwise distinct `a0, a1, a2 ≤ N - 2`,
       `b0, b1, b2 ≤ r - 1` with `|{b0, b1, b2}| ∈ {2, 3}` (`¬ (b0 = b1 ∧ b1 = b2)`, `RT-VW-7`),
       and unconditional `2`-adic non-vanishing `v_2(Σ_c) = min(a0, a1, a2)`, `Σ_c ≠ 0`. -/
theorem k1_sigma_nonzero_classification (N r : Nat)
    (hN : 3 < N) (hr : 1 ≤ r) (hrN : r < N) (hcop : Nat.gcd N r = 1)
    (W : List Bool) (hnb : InSwapNeighborhood 1 N r W) (hn0 : ¬ IsInChristoffelOrbit N r W) :
    ∃ (s k_inv p q_swap : Nat) (eps : Int),
      s < N ∧ 1 ≤ k_inv ∧ k_inv < N ∧ p < N ∧ q_swap < N ∧
      p ≠ N - 2 ∧ q_swap ≠ N - 2 ∧ p ≠ q_swap ∧
      rotL (k_inv + 1) (dStar N r) = rotL 1 (dChrLo N r) ∧
      [N - 1, (p + 1) % N, (q_swap + 1) % N].Nodup ∧
      (eps = 1 ∨ eps = -1) ∧
      ∀ c < N, c ∉ [N - 1, (p + 1) % N, (q_swap + 1) % N] →
        ∃ (a0 a1 a2 b0 b1 b2 : Nat),
          a0 ≤ N - 2 ∧ a1 ≤ N - 2 ∧ a2 ≤ N - 2 ∧
          a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2 ∧
          b0 ≤ r - 1 ∧ b1 ≤ r - 1 ∧ b2 ≤ r - 1 ∧
          ¬ (b0 = b1 ∧ b1 = b2) ∧
          let Sigma_c : Int :=
            (wordC (rotL c (rotL s W)) : Int) - (wordC (rotL c (rotL (k_inv + s) W)) : Int)
          Sigma_c = ((2 ^ a0 * 3 ^ b0 : Nat) : Int) +
            eps * (((2 ^ a1 * 3 ^ b1 : Nat) : Int) - ((2 ^ a2 * 3 ^ b2 : Nat) : Int)) ∧
          Sigma_c ≠ 0 ∧
          ((2 ^ (Nat.min a0 (Nat.min a1 a2)) : Nat) : Int) ∣ Sigma_c ∧
          ¬ (((2 ^ (Nat.min a0 (Nat.min a1 a2) + 1) : Nat) : Int) ∣ Sigma_c) := by
  have hN_pos : 0 < N := by omega
  rcases hnb with ⟨s0, hs0, k', hk', hsteps0⟩
  have hk'_eq : k' = 1 := by
    cases k' with
    | zero =>
      exfalso; apply hn0
      cases hsteps0
      exact ⟨s0, hs0, rfl⟩
    | succ k'' =>
      have : k'' = 0 := by omega
      subst this; rfl
  subst hk'_eq
  let s := (1 + (N - s0)) % N
  have hs_lt : s < N := Nat.mod_lt _ hN_pos
  have hrot_s : rotL s (rotL s0 (dStar N r)) = rotL 1 (dStar N r) := by
    rw [rotL_add, ← rotL_mod (s0 + s) (dStar N r), dStar_length]
    have hmod_eq : (s0 + s) % N = 1 % N := by
      dsimp [s]
      rw [Nat.add_mod s0 ((1 + (N - s0)) % N) N, Nat.mod_mod, ← Nat.add_mod,
          show s0 + (1 + (N - s0)) = 1 + N by omega, Nat.add_mod_right]
    rw [hmod_eq, ← rotL_mod 1 (dStar N r), dStar_length]
  obtain ⟨C_A, hCA_def⟩ : ∃ x, x = rotL 1 (dStar N r) := ⟨_, rfl⟩
  obtain ⟨C_B, hCB_def⟩ : ∃ x, x = rotL 1 (dChrLo N r) := ⟨_, rfl⟩
  obtain ⟨W_A, hWA_def⟩ : ∃ x, x = rotL s W := ⟨_, rfl⟩
  have hstepsA : CyclicSwapSteps 1 C_A W_A := by
    have h := hsteps0.rotL s
    rw [hrot_s, ← hCA_def, ← hWA_def] at h
    exact h
  have hadjA : CyclicAdjSwap C_A W_A := by
    cases hstepsA with
    | step h1 h2 =>
      cases h2
      exact h1
  obtain ⟨k_inv, hk_inv_lt, hk_inv_eq⟩ := dStar_rotL_eq_dChrLo N r hr hrN
  rw [hcop, Nat.div_one] at hk_inv_lt
  have hk_inv_pos : 1 ≤ k_inv := by
    rcases Nat.eq_zero_or_pos k_inv with rfl | hp
    · exfalso
      rw [rotL_zero] at hk_inv_eq
      have hend := dStar_ends_w20 N r hr hrN
      have h0 : (dStar N r)[0]'(by rw [dStar_length]; omega) =
          (dChrLo N r)[0]'(by rw [dChrLo_length]; omega) := by
        simp [hk_inv_eq]
      rw [hend.1, hend.2.2.1] at h0
      exact Bool.noConfusion h0
    · exact hp
  have hCA_CB : rotL k_inv C_A = C_B := by
    rw [hCA_def, hCB_def, rotL_add, Nat.add_comm 1 k_inv, ← rotL_add, hk_inv_eq]
  have hrot_chr : rotL (k_inv + 1) (dStar N r) = C_B := by
    rw [hCB_def, ← rotL_add 1 k_inv (dStar N r), hk_inv_eq]
  obtain ⟨W_B, hWB_def⟩ : ∃ x, x = rotL k_inv W_A := ⟨_, rfl⟩
  have hWA_len : W_A.length = N := by rw [hadjA.length_eq.symm, hCA_def, rotL_length, dStar_length]
  have hCA_len : C_A.length = N := by rw [hCA_def, rotL_length, dStar_length]
  have hCB_len : C_B.length = N := by rw [hCB_def, rotL_length, dChrLo_length]
  have hWB_len : W_B.length = N := by rw [hWB_def, rotL_length, hWA_len]
  have hCA_ones : ones C_A = r := by rw [hCA_def, ones_rotL, dStar_ones N r hN_pos (by omega)]
  have hCB_ones : ones C_B = r := by rw [hCB_def, ones_rotL, dChrLo_ones N r hN_pos (by omega)]
  have h1u0 := christoffel_1u0_0u1_w20 N r hr hrN hcop
  obtain ⟨u, hu_def⟩ : ∃ x, x = ((dStar N r).drop 1).take (N - 2) := ⟨_, rfl⟩
  have hu_len : u.length = N - 2 := by rw [hu_def]; exact h1u0.1
  have hCA_eq : C_A = u ++ [false, true] := by
    rw [hCA_def, h1u0.2.2.1, ← hu_def]; exact rotL_one_ends_w20 true false u
  have hCB_eq : C_B = u ++ [true, false] := by
    rw [hCB_def, h1u0.2.2.2, ← hu_def]; exact rotL_one_ends_w20 false true u
  obtain ⟨p, hp_lt_CA, hswA, hmidA⟩ := cyclicAdjSwap_pos_iff hadjA
  rw [hCA_len] at hp_lt_CA hswA hmidA
  let q_swap := (p + (N - k_inv)) % N
  have hq_lt : q_swap < N := Nat.mod_lt _ hN_pos
  have hp_ne_N2 : p ≠ N - 2 := by
    intro hp_eq
    subst hp_eq
    apply hn0
    have hWA_eq_CB : W_A = C_B := swap_at_N2_eq_other_w20 N hN C_A C_B W_A u false true (by decide)
      hu_len hCA_eq hCB_eq hWA_len hswA hmidA
    have hW_eq : W = rotL ((N - s) % N) C_B := by
      have h1 : rotL ((N - s) % N) W_A = W := by
        rw [hWA_def, rotL_add, ← rotL_mod (s + (N - s) % N) W]
        have hlenW : W.length = N := by
          have := hadjA.length_eq
          rw [hCA_len, hWA_def, rotL_length] at this; exact this.symm
        have hmod : (s + (N - s) % N) % N = 0 := by
          by_cases hs0' : s = 0
          · rw [hs0']; simp
          · have hlt_sub : N - s < N := by omega
            rw [Nat.mod_eq_of_lt hlt_sub, show s + (N - s) = N by omega, Nat.mod_self]
        rw [hlenW, hmod, rotL_zero]
      rw [← h1, hWA_eq_CB]
    rw [hW_eq, ← hrot_chr, rotL_add, ← rotL_mod _ (dStar N r), dStar_length]
    exact ⟨_, Nat.mod_lt _ hN_pos, rfl⟩
  have hq_ne_N2 : q_swap ≠ N - 2 := by
    intro hq_eq
    apply hn0
    have hswA_len : C_A[p]! = true ∧ C_A[(p + 1) % C_A.length]! = false ∧
        W_A[p]! = false ∧ W_A[(p + 1) % C_A.length]! = true ∨
        C_A[p]! = false ∧ C_A[(p + 1) % C_A.length]! = true ∧
        W_A[p]! = true ∧ W_A[(p + 1) % C_A.length]! = false := by
      rw [hCA_len]; exact hswA
    obtain ⟨hswB, hmidB⟩ := rotL_preserves_swap_pos (u := C_A) (v := W_A) (p := p) (s := k_inv)
      (by rw [hCA_len, hWA_len]) (by rw [hCA_len]; omega) (by rw [hCA_len]; exact hp_lt_CA)
      (by rw [hCA_len]; exact hk_inv_lt) hswA_len (by rw [hCA_len]; exact hmidA)
    rw [hCA_len, hCA_CB, ← hWB_def] at hswB hmidB
    have hq_val : (p + (N - k_inv)) % N = N - 2 := hq_eq
    rw [hq_val] at hswB hmidB
    have hWB_eq_CA : W_B = C_A := swap_at_N2_eq_other_w20 N hN C_B C_A W_B u true false (by decide)
      hu_len hCB_eq hCA_eq hWB_len hswB hmidB
    have hW_eq : W = rotL ((N - (k_inv + s) % N) % N) C_A := by
      have hlenW : W.length = N := by
        have := hadjA.length_eq
        rw [hCA_len, hWA_def, rotL_length] at this; exact this.symm
      have hWB_eq : W_B = rotL (k_inv + s) W := by
        rw [hWB_def, hWA_def, rotL_add, Nat.add_comm s k_inv]
      rw [← hWB_eq_CA, hWB_eq, rotL_add, ← rotL_mod _ W, hlenW]
      have hmod : (k_inv + s + (N - (k_inv + s) % N) % N) % N = 0 := by
        by_cases h0 : (k_inv + s) % N = 0
        · rw [Nat.add_mod, h0, Nat.sub_zero, Nat.mod_self]; simp
        · have hlt_mod : (k_inv + s) % N < N := Nat.mod_lt _ hN_pos
          have hlt_sub : N - (k_inv + s) % N < N := by omega
          rw [Nat.mod_eq_of_lt hlt_sub, Nat.add_mod (k_inv + s) (N - (k_inv + s) % N) N,
              Nat.mod_eq_of_lt hlt_sub,
              show (k_inv + s) % N + (N - (k_inv + s) % N) = N by omega, Nat.mod_self]
      rw [hmod, rotL_zero]
    rw [hW_eq, hCA_def, rotL_add, ← rotL_mod _ (dStar N r), dStar_length]
    exact ⟨_, Nat.mod_lt _ hN_pos, rfl⟩
  have hp_ne_q : p ≠ q_swap := by
    intro heq
    have h1 : (p + (N - k_inv)) % N = p := heq.symm
    by_cases hle : p + (N - k_inv) < N
    · rw [Nat.mod_eq_of_lt hle] at h1; omega
    · have hmod2 : (p + (N - k_inv)) % N = p + (N - k_inv) - N := by
        have : p + (N - k_inv) = (p + (N - k_inv) - N) + 1 * N := by omega
        conv => lhs; rw [this]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod2] at h1; omega
  have hnodup : [N - 1, (p + 1) % N, (q_swap + 1) % N].Nodup := by
    have hinj : ∀ x y, x < N → y < N → x ≠ y → (x + 1) % N ≠ (y + 1) % N := by
      intro x y hx hy hne heq
      apply hne
      by_cases hx1 : x + 1 < N <;> by_cases hy1 : y + 1 < N
      · rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1] at heq; omega
      · have : y + 1 = N := by omega
        rw [Nat.mod_eq_of_lt hx1, this, Nat.mod_self] at heq; omega
      · have : x + 1 = N := by omega
        rw [this, Nat.mod_self, Nat.mod_eq_of_lt hy1] at heq; omega
      · omega
    have hN1_eq : N - 1 = ((N - 2) + 1) % N := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have h1 : N - 1 ≠ (p + 1) % N := by
      rw [hN1_eq]; exact hinj (N - 2) p (by omega) hp_lt_CA hp_ne_N2.symm
    have h2 : N - 1 ≠ (q_swap + 1) % N := by
      rw [hN1_eq]; exact hinj (N - 2) q_swap (by omega) hq_lt hq_ne_N2.symm
    have h3 : (p + 1) % N ≠ (q_swap + 1) % N := hinj p q_swap hp_lt_CA hq_lt hp_ne_q
    exact List.nodup_cons.mpr ⟨fun hm => by
      rcases List.mem_cons.mp hm with h_eq | hm'
      · exact h1 h_eq
      · exact h2 (List.mem_singleton.mp hm'),
      List.nodup_cons.mpr ⟨fun hm => h3 (List.mem_singleton.mp hm), List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩⟩
  obtain ⟨hC_sw, hC_mid⟩ := swap_ends_diff_w20 N hN C_A C_B u hu_len hCA_eq hCB_eq
  rcases hswA with hsw10 | hsw01
  · have hswA_len : C_A[p]! = true ∧ C_A[(p + 1) % C_A.length]! = false ∧
        W_A[p]! = false ∧ W_A[(p + 1) % C_A.length]! = true ∨
        C_A[p]! = false ∧ C_A[(p + 1) % C_A.length]! = true ∧
        W_A[p]! = true ∧ W_A[(p + 1) % C_A.length]! = false := by
      rw [hCA_len]; exact Or.inl hsw10
    obtain ⟨hswB, hmidB⟩ := rotL_preserves_swap_pos (u := C_A) (v := W_A) (p := p) (s := k_inv)
      (by rw [hCA_len, hWA_len]) (by rw [hCA_len]; omega) (by rw [hCA_len]; exact hp_lt_CA)
      (by rw [hCA_len]; exact hk_inv_lt) hswA_len (by rw [hCA_len]; exact hmidA)
    rw [hCA_len, hCA_CB, ← hWB_def] at hswB hmidB
    have hB10 : C_B[q_swap]! = true ∧ C_B[(q_swap + 1) % N]! = false ∧
        W_B[q_swap]! = false ∧ W_B[(q_swap + 1) % N]! = true := by
      rcases hswB with h | h
      · exact h
      · exfalso
        have hidx : (k_inv + q_swap) % N = p := by
          dsimp [q_swap]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show k_inv + (p + (N - k_inv)) = p + N by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hp_lt_CA]
        have hg : C_B[q_swap]! = C_A[p]! := by
          rw [← hCA_CB, rotL_getElem! k_inv C_A q_swap (by rw [hCA_len]; exact hq_lt),
              hCA_len, hidx]
        rw [h.1, hsw10.1] at hg; exact Bool.noConfusion hg
    rw [hCB_def] at hrot_chr
    refine ⟨s, k_inv, p, q_swap, 1, hs_lt, hk_inv_pos, hk_inv_lt, hp_lt_CA, hq_lt,
      hp_ne_N2, hq_ne_N2, hp_ne_q, hrot_chr, hnodup, Or.inl rfl, fun c hc hc_not => ?_⟩
    have hres := k1_sigma_cut_case N r k_inv p q_swap c hN hr C_A C_B W_A W_B
      hCA_len hCB_len hWA_len hWB_len hCA_ones hCB_ones hp_lt_CA hq_lt hp_ne_N2 hq_ne_N2 hp_ne_q
      hc hc_not hC_sw hC_mid true false (by decide) hsw10 hmidA hB10 hmidB
    dsimp only at hres ⊢
    rw [hWB_def, hWA_def, rotL_add k_inv s W, Nat.add_comm s k_inv] at hres
    exact hres
  · have hswA_len : C_A[p]! = true ∧ C_A[(p + 1) % C_A.length]! = false ∧
        W_A[p]! = false ∧ W_A[(p + 1) % C_A.length]! = true ∨
        C_A[p]! = false ∧ C_A[(p + 1) % C_A.length]! = true ∧
        W_A[p]! = true ∧ W_A[(p + 1) % C_A.length]! = false := by
      rw [hCA_len]; exact Or.inr hsw01
    obtain ⟨hswB, hmidB⟩ := rotL_preserves_swap_pos (u := C_A) (v := W_A) (p := p) (s := k_inv)
      (by rw [hCA_len, hWA_len]) (by rw [hCA_len]; omega) (by rw [hCA_len]; exact hp_lt_CA)
      (by rw [hCA_len]; exact hk_inv_lt) hswA_len (by rw [hCA_len]; exact hmidA)
    rw [hCA_len, hCA_CB, ← hWB_def] at hswB hmidB
    have hB01 : C_B[q_swap]! = false ∧ C_B[(q_swap + 1) % N]! = true ∧
        W_B[q_swap]! = true ∧ W_B[(q_swap + 1) % N]! = false := by
      rcases hswB with h | h
      · exfalso
        have hidx : (k_inv + q_swap) % N = p := by
          dsimp [q_swap]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show k_inv + (p + (N - k_inv)) = p + N by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hp_lt_CA]
        have hg : C_B[q_swap]! = C_A[p]! := by
          rw [← hCA_CB, rotL_getElem! k_inv C_A q_swap (by rw [hCA_len]; exact hq_lt),
              hCA_len, hidx]
        rw [h.1, hsw01.1] at hg; exact Bool.noConfusion hg
      · exact h
    rw [hCB_def] at hrot_chr
    refine ⟨s, k_inv, p, q_swap, -1, hs_lt, hk_inv_pos, hk_inv_lt, hp_lt_CA, hq_lt,
      hp_ne_N2, hq_ne_N2, hp_ne_q, hrot_chr, hnodup, Or.inr rfl, fun c hc hc_not => ?_⟩
    have hres := k1_sigma_cut_case N r k_inv p q_swap c hN hr C_A C_B W_A W_B
      hCA_len hCB_len hWA_len hWB_len hCA_ones hCB_ones hp_lt_CA hq_lt hp_ne_N2 hq_ne_N2 hp_ne_q
      hc hc_not hC_sw hC_mid false true (by decide) hsw01 hmidA hB01 hmidB
    dsimp only at hres ⊢
    rw [hWB_def, hWA_def, rotL_add k_inv s W, Nat.add_comm s k_inv] at hres
    exact hres

/-! ## Section 2: `S20-W4-NoGo31-TrackWObstruction` (`No-Go #31`, Tier 1, `(c)`) -/

private theorem wordC_replicate_false_w20 (k : Nat) : wordC (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, wordC_cons_false, ih]

private theorem dStar_family_6m1_2 (m : Nat) (hm : 1 ≤ m) :
    dStar (6 * m + 1) 2 =
      [true] ++ List.replicate (3 * m - 1) false ++ [true] ++ List.replicate (3 * m) false := by
  apply List.ext_getElem
  · rw [dStar_length]; simp [List.length_append, List.length_replicate]; omega
  · intro j hj1 hj2
    have hjN : j < 6 * m + 1 := by rw [dStar_length] at hj1; exact hj1
    simp only [dStar, List.getElem_map, List.getElem_range]
    have hsub : ∀ x : Nat, x + (6 * m + 1) - 1 = x + 6 * m := fun x => by omega
    simp only [hsub]
    by_cases hj0 : j = 0
    · subst hj0
      have h0 : (0 * 2 + 6 * m) / (6 * m + 1) = 0 := Nat.div_eq_of_lt (by omega)
      have h1 : ((0 + 1) * 2 + 6 * m) / (6 * m + 1) = 1 := by
        have : (0 + 1) * 2 + 6 * m = 1 + 1 * (6 * m + 1) := by omega
        rw [this, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]
      rw [h0, h1]
      simp [List.getElem_append]
    · by_cases hj3m : j < 3 * m
      · have hL : (j * 2 + 6 * m) / (6 * m + 1) = 1 := by
          have : j * 2 + 6 * m = (2 * j - 1) + 1 * (6 * m + 1) := by omega
          rw [this, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]
        have hR : ((j + 1) * 2 + 6 * m) / (6 * m + 1) = 1 := by
          have : (j + 1) * 2 + 6 * m = (2 * j + 1) + 1 * (6 * m + 1) := by omega
          rw [this, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]
        rw [hL, hR]
        simp only [Nat.lt_irrefl]
        have h1 : j < ([true] ++ List.replicate (3 * m - 1) false ++ [true]).length := by
          simp [List.length_append, List.length_replicate]; omega
        rw [List.getElem_append_left h1]
        have h2 : j < ([true] ++ List.replicate (3 * m - 1) false).length := by
          simp [List.length_append, List.length_replicate]; omega
        rw [List.getElem_append_left h2, List.getElem_append_right (by simp; omega)]
        simp [List.getElem_replicate]
      · by_cases hj_eq : j = 3 * m
        · subst hj_eq
          have hL : (3 * m * 2 + 6 * m) / (6 * m + 1) = 1 := by
            have : 3 * m * 2 + 6 * m = (6 * m - 1) + 1 * (6 * m + 1) := by omega
            rw [this, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]
          have hR : ((3 * m + 1) * 2 + 6 * m) / (6 * m + 1) = 2 := by
            have : (3 * m + 1) * 2 + 6 * m = 0 + 2 * (6 * m + 1) := by omega
            rw [this, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]
          rw [hL, hR]
          simp only [show decide ((1 : Nat) < 2) = true by decide]
          have h1 : 3 * m < ([true] ++ List.replicate (3 * m - 1) false ++ [true]).length := by
            simp [List.length_append, List.length_replicate]; omega
          rw [List.getElem_append_left h1, List.getElem_append_right (by simp [List.length_replicate]; omega)]
          simp [List.length_replicate, show 3 * m - (1 + (3 * m - 1)) = 0 by omega]
        · have hj_gt : 3 * m + 1 ≤ j := by omega
          have hL : (j * 2 + 6 * m) / (6 * m + 1) = 2 := by
            have : j * 2 + 6 * m = (2 * j - 6 * m - 2) + 2 * (6 * m + 1) := by omega
            rw [this, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]
          have hR : ((j + 1) * 2 + 6 * m) / (6 * m + 1) = 2 := by
            have : (j + 1) * 2 + 6 * m = (2 * j - 6 * m) + 2 * (6 * m + 1) := by omega
            rw [this, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]
          rw [hL, hR]
          simp only [Nat.lt_irrefl]
          have h1 : ([true] ++ List.replicate (3 * m - 1) false ++ [true]).length ≤ j := by
            simp [List.length_append, List.length_replicate]; omega
          rw [List.getElem_append_right h1]
          simp [List.getElem_replicate]

private theorem swapAt_family_6m1_2 (m : Nat) (hm : 1 ≤ m) :
    swapAt (dStar (6 * m + 1) 2) 0 =
      [false, true] ++ List.replicate (3 * m - 2) false ++ [true] ++ List.replicate (3 * m) false := by
  have hd := dStar_family_6m1_2 m hm
  have hlen : (dStar (6 * m + 1) 2).length = 6 * m + 1 := dStar_length (6 * m + 1) 2
  have hd0 : (dStar (6 * m + 1) 2)[0]! = true := by rw [hd]; simp
  have hd1 : (dStar (6 * m + 1) 2)[1]! = false := by
    rw [hd, List.append_assoc, List.append_assoc]
    have hrep : List.replicate (3 * m - 1) false = false :: List.replicate (3 * m - 2) false := by
      rw [show 3 * m - 1 = (3 * m - 2) + 1 by omega, List.replicate_succ]
    rw [hrep]; simp
  apply List.ext_getElem
  · dsimp [swapAt]; simp [hlen, List.length_append, List.length_replicate]; omega
  · intro j hj1 hj2
    have hjN : j < 6 * m + 1 := by dsimp [swapAt] at hj1; simp [hlen] at hj1; exact hj1
    dsimp [swapAt]
    simp only [hlen, show 6 * m + 1 ≠ 0 by omega, ↓reduceIte,
      Nat.zero_mod, Nat.mod_eq_of_lt (by omega : 1 < 6 * m + 1),
      List.getElem_map, List.getElem_range]
    by_cases hj0 : j = 0
    · subst hj0; simp [hd1]
    · by_cases hj1' : j = 1
      · subst hj1'; simp [hd0]
      · simp only [hj0, hj1', ↓reduceIte]
        rw [hd]
        have hrep : List.replicate (3 * m - 1) false = false :: List.replicate (3 * m - 2) false := by
          rw [show 3 * m - 1 = (3 * m - 2) + 1 by omega, List.replicate_succ]
        rw [hrep]
        have hL1 : ([true] ++ (false :: List.replicate (3 * m - 2) false) ++ [true] ++
            List.replicate (3 * m) false).length = 6 * m + 1 := by
          simp [List.length_append, List.length_replicate]; omega
        have hR1 : (false :: true :: (List.replicate (3 * m - 2) false ++ [true] ++ List.replicate (3 * m) false)).length = 6 * m + 1 := by
          simp [List.length_append, List.length_replicate]; omega
        rw [← list_getElem!_eq (false :: true :: (List.replicate (3 * m - 2) false ++ [true] ++
            List.replicate (3 * m) false)) j (by rw [hR1]; exact hjN)]
        have hAe : [true] ++ (false :: List.replicate (3 * m - 2) false) ++ [true] ++ List.replicate (3 * m) false =
            [true, false] ++ List.replicate (3 * m - 2) false ++ [true] ++ List.replicate (3 * m) false := by
          simp [List.append_assoc]
        have hBe : false :: true :: (List.replicate (3 * m - 2) false ++ [true] ++ List.replicate (3 * m) false) =
            [false, true] ++ List.replicate (3 * m - 2) false ++ [true] ++ List.replicate (3 * m) false := by
          simp [List.append_assoc]
        rw [hAe, hBe]
        have hL2 : ([true, false] ++ List.replicate (3 * m - 2) false ++ [true] ++ List.replicate (3 * m) false).length = 6 * m + 1 := by
          simp [List.length_append, List.length_replicate]; omega
        have hR2 : ([false, true] ++ List.replicate (3 * m - 2) false ++ [true] ++ List.replicate (3 * m) false).length = 6 * m + 1 := by
          simp [List.length_append, List.length_replicate]; omega
        rw [list_getElem!_eq ([true, false] ++ List.replicate (3 * m - 2) false ++ [true] ++ List.replicate (3 * m) false) j (by rw [hL2]; exact hjN),
            list_getElem!_eq ([false, true] ++ List.replicate (3 * m - 2) false ++ [true] ++ List.replicate (3 * m) false) j (by rw [hR2]; exact hjN)]
        by_cases hj_lt : j < 3 * m
        · have hj2_le : 2 ≤ j := by omega
          conv => lhs; rw [List.getElem_append_left (by simp [List.length_append, List.length_replicate]; omega),
                           List.getElem_append_left (by simp [List.length_append, List.length_replicate]; omega),
                           List.getElem_append_right (by simp; omega)]
          conv => rhs; rw [List.getElem_append_left (by simp [List.length_append, List.length_replicate]; omega),
                           List.getElem_append_left (by simp [List.length_append, List.length_replicate]; omega),
                           List.getElem_append_right (by simp; omega)]
          simp [List.getElem_replicate]
        · have hj_ge : 3 * m ≤ j := by omega
          by_cases hj_eq : j = 3 * m
          · subst hj_eq
            conv => lhs; rw [List.getElem_append_left (by simp [List.length_append, List.length_replicate]; omega),
                             List.getElem_append_right (by simp [List.length_replicate]; omega)]
            conv => rhs; rw [List.getElem_append_left (by simp [List.length_append, List.length_replicate]; omega),
                             List.getElem_append_right (by simp [List.length_replicate]; omega)]
            simp [List.length_replicate, show 3 * m - (2 + (3 * m - 2)) = 0 by omega]
          · conv => lhs; rw [List.getElem_append_right (by simp [List.length_append, List.length_replicate]; omega)]
            conv => rhs; rw [List.getElem_append_right (by simp [List.length_append, List.length_replicate]; omega)]
            simp [List.getElem_replicate]

private theorem dvd_rotL_of_dvd_diff {q N r : Nat} (hq : Nat.gcd q 2 = 1)
    (w : List Bool) (hw_len : w.length = N) (hw_ones : ones w = r)
    (h3le2 : 3 ^ r ≤ 2 ^ N) (hdvd_D : q ∣ (2 ^ N - 3 ^ r)) (hdvd_w : q ∣ wordC w) :
    ∀ s : Nat, q ∣ wordC (rotL s w) := by
  have hrotOne : ∀ (u : List Bool), u.length = N → ones u = r → q ∣ wordC u →
      q ∣ wordC (rotOne u) := by
    intro u hu_len hu_ones hu_dvd
    cases u with
    | nil => simp [rotOne]; exact ⟨0, rfl⟩
    | cons b rest =>
      cases b with
      | false =>
        have h2eq : 2 * wordC (rotOne (false :: rest)) = wordC (false :: rest) := by
          simp only [rotOne, wordC_snoc_false, wordC_cons_false]
        have hdvd2 : q ∣ 2 * wordC (rotOne (false :: rest)) := by rw [h2eq]; exact hu_dvd
        exact dvd_of_gcd_one_dvd_mul_right_w20 hq (by rw [Nat.mul_comm]; exact hdvd2)
      | true =>
        have h1 : wordC (true :: rest) = 3 ^ ones rest + 2 * wordC rest := wordC_cons_true rest
        have h2 : wordC (rotOne (true :: rest)) = 3 * wordC rest + 2 ^ rest.length := by
          simp only [rotOne, wordC_snoc_true]
        have hr_eq : r = ones rest + 1 := by
          rw [← hu_ones]; simp [ones]
        have hN_eq : N = rest.length + 1 := by
          rw [← hu_len]; simp
        have h3r : 3 ^ r = 3 * 3 ^ ones rest := by rw [hr_eq, Nat.pow_succ, Nat.mul_comm]
        have h2N : 2 ^ N = 2 * 2 ^ rest.length := by rw [hN_eq, Nat.pow_succ, Nat.mul_comm]
        have h2eq : 2 * wordC (rotOne (true :: rest)) + 3 ^ r =
            3 * wordC (true :: rest) + 2 ^ N := by
          rw [h2, h1, h3r, h2N]; omega
        have hdiff_eq : 2 * wordC (rotOne (true :: rest)) =
            3 * wordC (true :: rest) + (2 ^ N - 3 ^ r) := by omega
        have hdvd2 : q ∣ 2 * wordC (rotOne (true :: rest)) := by
          rw [hdiff_eq]
          exact Nat.dvd_add (Nat.dvd_trans hu_dvd (Nat.dvd_mul_left _ 3)) hdvd_D
        exact dvd_of_gcd_one_dvd_mul_right_w20 hq (by rw [Nat.mul_comm]; exact hdvd2)
  intro s
  induction s with
  | zero => rw [rotL_zero]; exact hdvd_w
  | succ s ih =>
    by_cases hN0 : N = 0
    · subst hN0; have : w = [] := List.length_eq_zero.mp hw_len; subst this; simp [rotL]; exact ⟨0, rfl⟩
    · have hu_pos : 0 < (rotL s w).length := by rw [rotL_length, hw_len]; omega
      have hrot1 : rotOne (rotL s w) = rotL 1 (rotL s w) := by
        cases hL : rotL s w with
        | nil => rw [hL] at hu_pos; simp at hu_pos
        | cons b rest =>
          unfold rotOne rotL
          have hne : (b :: rest).length ≠ 0 := by simp
          simp only [hne, ↓reduceIte]
          cases rest with
          | nil => simp
          | cons c cs =>
            rw [Nat.mod_eq_of_lt (by simp)]
            rfl
      rw [← rotL_add 1 s w, ← hrot1]
      exact hrotOne (rotL s w) (by rw [rotL_length, hw_len]) (by rw [ones_rotL, hw_ones]) ih

/-- **Theorem W4 (`nogo31_k1_sigma_nonvanishing_and_divisibility_obstruction`, `No-Go #31`, Tier 1, `(c)`)**:
    Proves that `Theorem T3` (`k ≥ 1`, even `k = 1`) CANNOT drop `Log23IrrationalityMeasure 14 458`
    via local swap-difference terms/signs, divisibility (`mod 2^a`, `mod 3^b`, `mod D`),
    all-rotation congruences, or reversal closure, explicitly witnessing:
    1. `(5, 3)` `W = [1, 1, 0, 0, 1] = swapAt (rotL 1 (dStar 5 3)) 1`: `D = 5 | Σ_0 = -45, Σ_4 = -30`
       strictly as **touched wrap cuts** (`c ∈ B = [4, 2, 0]`, governed by `wordC_wrap_swap`),
       while untouched cuts `c = 1, 3` satisfy `Σ_1 = 11, Σ_3 = 7` (`5 ∤ 11, 7`) (`RT-VW-2`).
    2. Unconstrained `3`-term `S`-unit `D | Σ` profiles at `(5, 3)`, `(7, 4)`, `(8, 5)`
       (kept strictly distinct from realized cuts).
    3. All-rotation `q | D` witnesses (`RT-VW-6`): `(13, 8)` `swapAt (rotL 1 (dStar 13 8)) 6`
       (`q = 7`, cyclic palindrome, `x_min = 1907/233 ≥ 2`) and `(23, 14)` `swapAt (rotL 1 (dStar 23 14)) 20`
       (`q = 79`, `x_min = 185503/45641 ≥ 2`).
    4. Infinite parametric family `(6*m + 1, 2)` `W_m = swapAt (dStar (6*m + 1) 2) 0`:
       `gcd(6*m + 1, 2) = 1`, `W_m ∈ N_1 \ N_0`, `7 | (2^(6*m + 1) - 3^2)`, and
       `7 | wordC (rotL s W_m)` for ALL `s : Nat` and ALL `m ≥ 1`. -/
theorem nogo31_k1_sigma_nonvanishing_and_divisibility_obstruction :
    -- 1. (5, 3) touched wrap cuts c ∈ [4, 2, 0] (D = 5 | Sigma_0, Sigma_4; wordC_wrap_swap) vs untouched c = 1, 3
    (let W53 := swapAt (rotL 1 (dStar 5 3)) 1
     let W53B := rotL 2 W53
     W53 = [true, true, false, false, true] ∧
     Nat.gcd 5 3 = 1 ∧ InSwapNeighborhood 1 5 3 W53 ∧ ¬ IsInChristoffelOrbit 5 3 W53 ∧
     2 ^ 5 - 3 ^ 3 = 5 ∧ wordCMin W53 = 19 ∧ 2 * 5 ≤ 19 ∧
     (0 ∈ ([4, 2, 0] : List Nat) ∧ 4 ∈ ([4, 2, 0] : List Nat)) ∧
     (1 ∉ ([4, 2, 0] : List Nat) ∧ 3 ∉ ([4, 2, 0] : List Nat)) ∧
     ((wordC (rotL 0 W53) : Int) - (wordC (rotL 0 W53B) : Int) = -45 ∧ (5 : Int) ∣ (-45)) ∧
     ((wordC (rotL 4 W53) : Int) - (wordC (rotL 4 W53B) : Int) = -30 ∧ (5 : Int) ∣ (-30)) ∧
     (wordC ([false] ++ [false, true, true] ++ [true]) + 3 ^ 2 =
       wordC ([true] ++ [false, true, true] ++ [false]) + 4 * wordC [false, true, true] + 2 ^ 4) ∧
     ((wordC (rotL 1 W53) : Int) - (wordC (rotL 1 W53B) : Int) = 11 ∧ ¬ ((5 : Int) ∣ 11)) ∧
     ((wordC (rotL 3 W53) : Int) - (wordC (rotL 3 W53B) : Int) = 7 ∧ ¬ ((5 : Int) ∣ 7))) ∧
    -- 2. Unconstrained 3-term S-unit D | Sigma profiles at (5, 3), (7, 4), (8, 5)
    (((2 ^ 5 - 3 ^ 3 : Nat) : Int) ∣
        ((2 ^ 0 * 3 ^ 0 : Nat) : Int) + ((2 ^ 1 * 3 ^ 1 : Nat) : Int) - ((2 ^ 2 * 3 ^ 1 : Nat) : Int) ∧
     ((2 ^ 7 - 3 ^ 4 : Nat) : Int) ∣
        ((2 ^ 0 * 3 ^ 0 : Nat) : Int) + ((2 ^ 1 * 3 ^ 3 : Nat) : Int) - ((2 ^ 3 * 3 ^ 0 : Nat) : Int) ∧
     ((2 ^ 8 - 3 ^ 5 : Nat) : Int) ∣
        ((2 ^ 0 * 3 ^ 0 : Nat) : Int) + ((2 ^ 1 * 3 ^ 1 : Nat) : Int) - ((2 ^ 3 * 3 ^ 2 : Nat) : Int)) ∧
    -- 3. All-rotation q | D witnesses at (13, 8) and (23, 14) (RT-VW-6)
    (let W13 := swapAt (rotL 1 (dStar 13 8)) 6
     Nat.gcd 13 8 = 1 ∧ InSwapNeighborhood 1 13 8 W13 ∧ ¬ IsInChristoffelOrbit 13 8 W13 ∧
     2 ^ 13 - 3 ^ 8 = 7 * 233 ∧ 7 ∣ (2 ^ 13 - 3 ^ 8) ∧
     (∀ s < 13, 7 ∣ wordC (rotL s W13)) ∧
     (∃ s < 13, W13.reverse = rotL s W13) ∧
     wordCMin W13 = 7 * 1907 ∧ 2 * 233 ≤ 1907) ∧
    (let W23 := swapAt (rotL 1 (dStar 23 14)) 20
     Nat.gcd 23 14 = 1 ∧ InSwapNeighborhood 1 23 14 W23 ∧ ¬ IsInChristoffelOrbit 23 14 W23 ∧
     2 ^ 23 - 3 ^ 14 = 79 * 45641 ∧ 79 ∣ (2 ^ 23 - 3 ^ 14) ∧
     (∀ s < 23, 79 ∣ wordC (rotL s W23)) ∧
     wordCMin W23 = 79 * 185503 ∧ 2 * 45641 ≤ 185503) ∧
    -- 4. Infinite parametric family (6*m + 1, 2) for all m ≥ 1
    (∀ m : Nat, 1 ≤ m →
      let Wm := swapAt (dStar (6 * m + 1) 2) 0
      Nat.gcd (6 * m + 1) 2 = 1 ∧ InSwapNeighborhood 1 (6 * m + 1) 2 Wm ∧
      ¬ IsInChristoffelOrbit (6 * m + 1) 2 Wm ∧
      7 ∣ (2 ^ (6 * m + 1) - 3 ^ 2) ∧
      ∀ s : Nat, 7 ∣ wordC (rotL s Wm)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, by decide,
      swapAt_rotL_inSwapNeighborhood 5 3 1 1 (by decide) (by decide) (by decide) (by decide) (by decide),
      ?_, by decide, by decide, by decide, by decide, by decide,
      ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ?_, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
    · intro ⟨s, hs, hrot⟩
      have hmem : swapAt (rotL 1 (dStar 5 3)) 1 ∈ (List.range 5).map (fun t => rotL t (dStar 5 3)) :=
        List.mem_map.mpr ⟨s, List.mem_range.mpr hs, hrot.symm⟩
      have hnot : swapAt (rotL 1 (dStar 5 3)) 1 ∉ (List.range 5).map (fun t => rotL t (dStar 5 3)) := by
        decide
      exact hnot hmem
    · have hw := wordC_wrap_swap [false, true, true]
      simpa [ones] using hw
  · refine ⟨⟨-1, by decide⟩, ⟨1, by decide⟩, ⟨-5, by decide⟩⟩
  · have hC13 : dStar 13 8 =
        [true, true, false, true, true, false, true, false, true, true, false, true, false] := by decide
    have hW13 : swapAt (rotL 1 (dStar 13 8)) 6 =
        [true, false, true, true, false, true, true, false, true, false, true, false, true] := by
      rw [hC13]; decide
    refine ⟨by decide,
      swapAt_rotL_inSwapNeighborhood 13 8 1 6 (by decide) (by decide) (by decide) (by decide) (by decide),
      ?_, by decide, by decide, ?_, ?_, ?_, by decide⟩
    · intro ⟨s, hs, hrot⟩
      have hmem : swapAt (rotL 1 (dStar 13 8)) 6 ∈ (List.range 13).map (fun t => rotL t (dStar 13 8)) :=
        List.mem_map.mpr ⟨s, List.mem_range.mpr hs, hrot.symm⟩
      have hnot : swapAt (rotL 1 (dStar 13 8)) 6 ∉ (List.range 13).map (fun t => rotL t (dStar 13 8)) := by
        rw [hW13, hC13]; decide
      exact hnot hmem
    · intro s _
      rw [hW13]
      exact dvd_rotL_of_dvd_diff (by decide) _ rfl rfl (by decide) (by decide) (by decide) s
    · rw [hW13]; exact ⟨6, by decide, by decide⟩
    · rw [hW13]; decide
  · have hC23 : dStar 23 14 =
        [true, true, false, true, true, false, true, false, true, true, false, true, false,
         true, true, false, true, false, true, true, false, true, false] := by decide
    have hW23 : swapAt (rotL 1 (dStar 23 14)) 20 =
        [true, false, true, true, false, true, false, true, true, false, true, false, true,
         true, false, true, false, true, true, false, false, true, true] := by
      rw [hC23]; decide
    refine ⟨by decide,
      swapAt_rotL_inSwapNeighborhood 23 14 1 20 (by decide) (by decide) (by decide) (by decide) (by decide),
      ?_, by decide, by decide, ?_, ?_, by decide⟩
    · intro ⟨s, hs, hrot⟩
      have hmem : swapAt (rotL 1 (dStar 23 14)) 20 ∈ (List.range 23).map (fun t => rotL t (dStar 23 14)) :=
        List.mem_map.mpr ⟨s, List.mem_range.mpr hs, hrot.symm⟩
      have hnot : swapAt (rotL 1 (dStar 23 14)) 20 ∉ (List.range 23).map (fun t => rotL t (dStar 23 14)) := by
        rw [hW23, hC23]; decide
      exact hnot hmem
    · intro s _
      rw [hW23]
      exact dvd_rotL_of_dvd_diff (by decide) _ rfl rfl (by decide) (by decide) (by decide) s
    · rw [hW23]; decide
  · intro m hm
    dsimp only
    let N := 6 * m + 1
    let Wm := swapAt (dStar N 2) 0
    have hWm_eq : Wm = [false, true] ++ List.replicate (3 * m - 2) false ++ [true] ++ List.replicate (3 * m) false :=
      swapAt_family_6m1_2 m hm
    have hd_eq : dStar N 2 = [true] ++ List.replicate (3 * m - 1) false ++ [true] ++ List.replicate (3 * m) false :=
      dStar_family_6m1_2 m hm
    have hgcd : Nat.gcd N 2 = 1 := by
      have hmod : N % 2 = 1 := by dsimp [N]; omega
      rw [Nat.gcd_comm, Nat.gcd_rec, hmod]
      decide
    have hnb : InSwapNeighborhood 1 N 2 Wm := by
      have h0 : (dStar N 2)[0]! = true := by rw [hd_eq]; simp
      have h1 : (dStar N 2)[1]! = false := by
        rw [hd_eq, List.append_assoc, List.append_assoc]
        have hrep : List.replicate (3 * m - 1) false = false :: List.replicate (3 * m - 2) false := by
          rw [show 3 * m - 1 = (3 * m - 2) + 1 by omega, List.replicate_succ]
        rw [hrep]; simp
      have hsw := swapAt_rotL_inSwapNeighborhood N 2 0 0 (by decide) (by dsimp [N]; omega)
        (by dsimp [N]; omega) (by dsimp [N]; omega)
        (by rw [rotL_zero, Nat.mod_eq_of_lt (by dsimp [N]; omega)]; exact Or.inl ⟨h0, h1⟩)
      rwa [rotL_zero] at hsw
    have hn0 : ¬ IsInChristoffelOrbit N 2 Wm := by
      intro ⟨s, hs, hrot⟩
      have hrot1 : rotL 1 Wm = rotL (s + 1) (dStar N 2) := by
        rw [hrot, rotL_add]
      have hwc_min : wordC (dStar N 2) ≤ wordC (rotL 1 Wm) := by
        have hc := christoffel_Cmin_max_unique N 2 (by decide) (by dsimp [N]; omega) (dStar N 2)
          (dStar_length N 2) (dStar_ones N 2 (by dsimp [N]; omega) (by dsimp [N]; omega))
        have hmin_eq : wordCMin (dStar N 2) = wordC (dStar N 2) :=
          hc.2.2.2.1.mpr ⟨0, by dsimp [N]; omega, (rotL_zero _).symm⟩
        rw [← hmin_eq, hrot1]
        exact wordCMin_le (dStar N 2) (s + 1)
      have hwc_ds : wordC (dStar N 2) = 3 + 2 ^ (3 * m) := by
        rw [hd_eq, List.append_assoc ([true] ++ List.replicate (3 * m - 1) false) [true] (List.replicate (3 * m) false),
            wordC_append]
        have h1 : wordC ([true] ++ List.replicate (3 * m - 1) false) = 1 := by
          have : [true] ++ List.replicate (3 * m - 1) false = true :: List.replicate (3 * m - 1) false := rfl
          rw [this, wordC_cons_true, ones_replicate_false, wordC_replicate_false_w20]
        have h2 : wordC ([true] ++ List.replicate (3 * m) false) = 1 := by
          have : [true] ++ List.replicate (3 * m) false = true :: List.replicate (3 * m) false := rfl
          rw [this, wordC_cons_true, ones_replicate_false, wordC_replicate_false_w20]
        have ho2 : ones ([true] ++ List.replicate (3 * m) false) = 1 := by
          simp [ones_append, ones, ones_replicate_false]
        have hl1 : ([true] ++ List.replicate (3 * m - 1) false).length = 3 * m := by
          simp [List.length_replicate]; omega
        rw [h1, h2, ho2, hl1, Nat.pow_one, Nat.mul_one, Nat.mul_one]
      have hrot1_eq : rotL 1 Wm =
          [true] ++ List.replicate (3 * m - 2) false ++ [true] ++ List.replicate (3 * m + 1) false := by
        have hcons : Wm = false :: ([true] ++ List.replicate (3 * m - 2) false ++ [true] ++ List.replicate (3 * m) false) := by
          rw [hWm_eq]; simp [List.append_assoc]
        have hne : Wm.length ≠ 0 := by rw [hWm_eq]; simp [List.length_append]
        have hlt1 : 1 < Wm.length := by rw [hWm_eq]; simp [List.length_append]
        have hrot_1 : rotL 1 Wm = ([true] ++ List.replicate (3 * m - 2) false ++ [true] ++ List.replicate (3 * m) false) ++ [false] := by
          unfold rotL
          simp only [hne, ↓reduceIte, Nat.mod_eq_of_lt hlt1]
          rw [hcons]; simp
        rw [hrot_1]
        have hrep_gen : ∀ k : Nat, List.replicate k false ++ [false] = List.replicate (k + 1) false := by
          intro k
          induction k with
          | zero => rfl
          | succ k ih => rw [List.replicate_succ, List.cons_append, ih]; rfl
        have hrep := hrep_gen (3 * m)
        simp only [List.append_assoc] at hrep ⊢
        rw [hrep]
      have hwc_rot1 : wordC (rotL 1 Wm) = 3 + 2 ^ (3 * m - 1) := by
        rw [hrot1_eq, List.append_assoc ([true] ++ List.replicate (3 * m - 2) false) [true] (List.replicate (3 * m + 1) false),
            wordC_append]
        have h1 : wordC ([true] ++ List.replicate (3 * m - 2) false) = 1 := by
          have : [true] ++ List.replicate (3 * m - 2) false = true :: List.replicate (3 * m - 2) false := rfl
          rw [this, wordC_cons_true, ones_replicate_false, wordC_replicate_false_w20]
        have h2 : wordC ([true] ++ List.replicate (3 * m + 1) false) = 1 := by
          have : [true] ++ List.replicate (3 * m + 1) false = true :: List.replicate (3 * m + 1) false := rfl
          rw [this, wordC_cons_true, ones_replicate_false, wordC_replicate_false_w20]
        have ho2 : ones ([true] ++ List.replicate (3 * m + 1) false) = 1 := by
          simp [ones_append, ones, ones_replicate_false]
        have hl1 : ([true] ++ List.replicate (3 * m - 2) false).length = 3 * m - 1 := by
          simp [List.length_replicate]; omega
        rw [h1, h2, ho2, hl1, Nat.pow_one, Nat.mul_one, Nat.mul_one]
      have hpow_lt : 2 ^ (3 * m - 1) < 2 ^ (3 * m) := by
        have h3meq : 3 * m = (3 * m - 1) + 1 := by omega
        have h2pow : 2 ^ (3 * m) = 2 ^ (3 * m - 1) * 2 := by
          conv => lhs; rw [h3meq, Nat.pow_succ]
        have hpos : 0 < 2 ^ (3 * m - 1) := Nat.pow_pos (by decide)
        omega
      omega
    have hpow2_mod7 : ∀ t : Nat, 2 ^ (3 * t) % 7 = 1 := by
      intro t
      induction t with
      | zero => decide
      | succ t ih =>
        rw [show 3 * (t + 1) = 3 * t + 3 by omega, Nat.pow_add, Nat.mul_mod, ih]
    have hdvd_D : 7 ∣ (2 ^ N - 3 ^ 2) := by
      have h6m : 2 ^ (6 * m + 1) % 7 = 2 := by
        rw [Nat.pow_succ, show 6 * m = 3 * (2 * m) by omega, Nat.mul_mod, hpow2_mod7 (2 * m)]
      have hge9 : 3 ^ 2 ≤ 2 ^ (6 * m + 1) := by
        have h1 : 2 ^ 7 ≤ 2 ^ (6 * m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : 3 ^ 2 ≤ 2 ^ 7 := by decide
        omega
      have hdiv7 : (2 ^ (6 * m + 1) - 3 ^ 2) % 7 = 0 := by omega
      exact Nat.dvd_of_mod_eq_zero hdiv7
    have hdvd_Wm : 7 ∣ wordC Wm := by
      have hwc : wordC Wm = 6 + 2 ^ (3 * m) := by
        rw [hWm_eq, List.append_assoc ([false, true] ++ List.replicate (3 * m - 2) false) [true] (List.replicate (3 * m) false),
            wordC_append]
        have h1 : wordC ([false, true] ++ List.replicate (3 * m - 2) false) = 2 := by
          rw [wordC_append, wordC_replicate_false_w20, ones_replicate_false]; decide
        have h2 : wordC ([true] ++ List.replicate (3 * m) false) = 1 := by
          have : [true] ++ List.replicate (3 * m) false = true :: List.replicate (3 * m) false := rfl
          rw [this, wordC_cons_true, ones_replicate_false, wordC_replicate_false_w20]
        have ho2 : ones ([true] ++ List.replicate (3 * m) false) = 1 := by
          simp [ones_append, ones, ones_replicate_false]
        have hl1 : ([false, true] ++ List.replicate (3 * m - 2) false).length = 3 * m := by
          simp [List.length_replicate]; omega
        rw [h1, h2, ho2, hl1, Nat.pow_one, Nat.mul_one]
      rw [hwc]
      have hmod : (6 + 2 ^ (3 * m)) % 7 = 0 := by rw [Nat.add_mod, hpow2_mod7 m]
      exact Nat.dvd_of_mod_eq_zero hmod
    have hWm_len : Wm.length = N := by rw [hWm_eq]; simp [List.length_append, List.length_replicate]; omega
    have hWm_ones : ones Wm = 2 := by
      rw [hWm_eq]; simp [ones_append, ones, ones_replicate_false]
    have h3le2 : 3 ^ 2 ≤ 2 ^ N := by
      have h1 : 2 ^ 7 ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) (by dsimp [N]; omega)
      have h2 : 3 ^ 2 ≤ 2 ^ 7 := by decide
      omega
    exact ⟨hgcd, hnb, hn0, hdvd_D, dvd_rotL_of_dvd_diff (by decide) Wm hWm_len hWm_ones h3le2 hdvd_D hdvd_Wm⟩

-- ============================================================
-- Section 3: Track X Growing-Neighborhood Infrastructure & Scaling
-- ============================================================

def bitLen (n : Nat) : Nat :=
  if n = 0 then 0 else bitLen (n / 2) + 1
termination_by n

private theorem bitLen_zero : bitLen 0 = 0 := by unfold bitLen; simp

private theorem bitLen_succ (n : Nat) : bitLen (n + 1) = bitLen ((n + 1) / 2) + 1 := by
  conv => lhs; unfold bitLen
  simp

private theorem bitLen_bounds (n : Nat) (hn : 1 ≤ n) :
    2 ^ (bitLen n - 1) ≤ n ∧ n < 2 ^ bitLen n := by
  cases n with
  | zero => omega
  | succ m =>
    rw [bitLen_succ]
    by_cases h1 : (m + 1) / 2 = 0
    · have hm0 : m = 0 := by omega
      subst hm0; simp [bitLen_zero]
    · have hih := bitLen_bounds ((m + 1) / 2) (by omega)
      have hbl_pos : 1 ≤ bitLen ((m + 1) / 2) := by
        cases hq : (m + 1) / 2 with
        | zero => omega
        | succ q => rw [bitLen_succ]; omega
      have hsub : bitLen ((m + 1) / 2) + 1 - 1 = (bitLen ((m + 1) / 2) - 1) + 1 := by omega
      rw [hsub, Nat.pow_succ, Nat.pow_succ]
      omega
termination_by n

theorem bitLen_spec (n : Nat) :
    (n = 0 ↔ bitLen n = 0) ∧ (1 ≤ n → 2 ^ (bitLen n - 1) ≤ n ∧ n < 2 ^ bitLen n) := by
  constructor
  · constructor
    · intro h; subst h; exact bitLen_zero
    · intro h
      cases n with
      | zero => rfl
      | succ m => rw [bitLen_succ] at h; omega
  · exact bitLen_bounds n

private theorem bitLen_mono {a b : Nat} (hab : a ≤ b) : bitLen a ≤ bitLen b := by
  by_cases ha : a = 0
  · subst ha; rw [bitLen_zero]; exact Nat.zero_le _
  · have ha1 : 1 ≤ a := by omega
    have hb1 : 1 ≤ b := by omega
    have hsa := (bitLen_spec a).2 ha1
    have hsb := (bitLen_spec b).2 hb1
    have hlt : 2 ^ (bitLen a - 1) < 2 ^ bitLen b := by omega
    have hlt_exp : bitLen a - 1 < bitLen b := by
      apply Classical.byContradiction
      intro hle
      have hge : bitLen b ≤ bitLen a - 1 := by omega
      have hpow : 2 ^ bitLen b ≤ 2 ^ (bitLen a - 1) := Nat.pow_le_pow_right (by decide) hge
      omega
    omega

private theorem bitLen_pred_pow2 (m : Nat) (hm : 1 ≤ m) : bitLen (2 ^ m - 1) = m := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [bitLen_succ, bitLen_zero]
    | succ m' =>
      have hp1 : 1 ≤ m' + 1 := by omega
      have hpos : 1 ≤ 2 ^ (m' + 1) := Nat.pow_pos (by decide)
      have hpos2 : 2 ≤ 2 ^ (m' + 2) := by rw [Nat.pow_succ]; omega
      have heq : 2 ^ (m' + 2) - 1 = (2 ^ (m' + 2) - 2) + 1 := by omega
      have hdiv : (2 ^ (m' + 2) - 1) / 2 = 2 ^ (m' + 1) - 1 := by rw [Nat.pow_succ]; omega
      rw [heq, bitLen_succ, ← heq, hdiv, ih hp1]

private theorem bitLen_eq_of_bounds {r m : Nat} (hm : 1 ≤ m)
    (hlo : 2 ^ (m - 1) ≤ r) (hhi : r < 2 ^ m) : bitLen r = m := by
  have hr1 : 1 ≤ r := Nat.le_trans (Nat.pow_pos (by decide)) hlo
  have hs := (bitLen_spec r).2 hr1
  have h1 : 2 ^ (m - 1) < 2 ^ bitLen r := by omega
  have h2 : 2 ^ (bitLen r - 1) < 2 ^ m := by omega
  have he1 : m - 1 < bitLen r := by
    apply Classical.byContradiction
    intro h
    have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : bitLen r ≤ m - 1)
    omega
  have he2 : bitLen r - 1 < m := by
    apply Classical.byContradiction
    intro h
    have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : m ≤ bitLen r - 1)
    omega
  omega

def natSqrt (n : Nat) : Nat :=
  if n = 0 then 0
  else
    let s := 2 * natSqrt (n / 4)
    if (s + 1) ^ 2 ≤ n then s + 1 else s
termination_by n

theorem natSqrt_spec (n : Nat) : (natSqrt n) ^ 2 ≤ n ∧ n < (natSqrt n + 1) ^ 2 := by
  by_cases hn : n = 0
  · subst hn; unfold natSqrt; simp
  · have hih := natSqrt_spec (n / 4)
    have hsq_unfold : natSqrt n =
        let s := 2 * natSqrt (n / 4)
        if (s + 1) ^ 2 ≤ n then s + 1 else s := by
      conv => lhs; unfold natSqrt
      simp [hn]
    rw [hsq_unfold]
    dsimp only
    have hs_le : (2 * natSqrt (n / 4)) ^ 2 ≤ n := by
      have h4 : (2 * natSqrt (n / 4)) ^ 2 = 4 * (natSqrt (n / 4)) ^ 2 := by
        rw [Nat.pow_two, Nat.pow_two, show 2 * natSqrt (n / 4) = natSqrt (n / 4) + natSqrt (n / 4) by omega,
            Nat.add_mul, Nat.mul_add]; omega
      rw [h4]; omega
    have hn_lt : n < (2 * natSqrt (n / 4) + 2) ^ 2 := by
      have h4 : (2 * natSqrt (n / 4) + 2) ^ 2 = 4 * (natSqrt (n / 4) + 1) ^ 2 := by
        rw [Nat.pow_two, Nat.pow_two,
            show 2 * natSqrt (n / 4) + 2 = (natSqrt (n / 4) + 1) + (natSqrt (n / 4) + 1) by omega,
            Nat.add_mul, Nat.mul_add]; omega
      rw [h4]; omega
    split
    · rename_i hle
      exact ⟨hle, by simpa [Nat.add_assoc] using hn_lt⟩
    · rename_i hnle
      exact ⟨hs_le, by omega⟩
termination_by n

private theorem natSqrt_mono {a b : Nat} (hab : a ≤ b) : natSqrt a ≤ natSqrt b := by
  have ha := (natSqrt_spec a).1
  have hb := (natSqrt_spec b).2
  have hsq : (natSqrt a) ^ 2 < (natSqrt b + 1) ^ 2 := by omega
  apply Classical.byContradiction
  intro hgt
  have hle : natSqrt b + 1 ≤ natSqrt a := by omega
  have hpow : (natSqrt b + 1) ^ 2 ≤ (natSqrt a) ^ 2 := by
    rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hle hle
  omega

private theorem le_natSqrt_iff {a n : Nat} : a ≤ natSqrt n ↔ a ^ 2 ≤ n := by
  constructor
  · intro h
    have hsq := (natSqrt_spec n).1
    have hmul : a ^ 2 ≤ (natSqrt n) ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul h h
    omega
  · intro h
    have hsq := (natSqrt_spec n).2
    have hlt : a ^ 2 < (natSqrt n + 1) ^ 2 := by omega
    apply Classical.byContradiction
    intro hgt
    have hle : natSqrt n + 1 ≤ a := by omega
    have hpow : (natSqrt n + 1) ^ 2 ≤ a ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hle hle
    omega

private theorem lt_natSqrt_of_lt_sq {a n : Nat} (h : n < a ^ 2) : natSqrt n < a := by
  apply Classical.byContradiction
  intro hge
  have hsq := le_natSqrt_iff.mp (by omega : a ≤ natSqrt n)
  omega

private theorem div_mono_nat {a b c : Nat} (hc : 0 < c) (hab : a ≤ b) : a / c ≤ b / c := by
  refine (Nat.le_div_iff_mul_le hc).mpr ?_
  have h := Nat.mul_div_le a c
  rw [Nat.mul_comm] at h
  exact Nat.le_trans h hab

private theorem nat_mul_sq (a b : Nat) : (a * b) ^ 2 = a ^ 2 * b ^ 2 := by
  rw [Nat.pow_two, Nat.pow_two, Nat.pow_two]; ac_rfl

private theorem nat_pow_lt_pow_left_clean {a b k : Nat} (hab : a < b) (hk : 1 ≤ k) : a ^ k < b ^ k := by
  by_cases ha0 : a = 0
  · subst ha0
    have hpow : 0 ^ k = 0 := Nat.zero_pow (by omega)
    rw [hpow]
    exact Nat.pow_pos (by omega)
  · induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simpa using hab
      | succ k' =>
        have hih := ih (by omega)
        rw [Nat.pow_succ, Nat.pow_succ]
        have h1 : a ^ (k' + 1) * a < b ^ (k' + 1) * a :=
          Nat.mul_lt_mul_of_pos_right hih (by omega)
        have h2 : b ^ (k' + 1) * a ≤ b ^ (k' + 1) * b :=
          Nat.mul_le_mul_left _ (by omega)
        exact Nat.lt_of_lt_of_le h1 h2

private theorem nat_sq_plus (x d : Nat) : (x + d) ^ 2 = x ^ 2 + 2 * d * x + d * d := by
  rw [Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm x d]
  have h2 : 2 * d * x = d * x + d * x := by
    rw [show (2 : Nat) = 1 + 1 by rfl, Nat.add_mul, Nat.one_mul, Nat.add_mul]
  omega

private theorem nat_lin_sq_plus (c x d : Nat) : (c * x + d) ^ 2 = c * c * x ^ 2 + 2 * c * d * x + d * d := by
  rw [nat_sq_plus (c * x) d, nat_mul_sq, Nat.pow_two c]
  have h1 : 2 * d * (c * x) = 2 * c * d * x := by ac_rfl
  rw [h1]

private theorem nat_quad_11 (b d x : Nat) : (x + b) * (x + d) = x ^ 2 + (b + d) * x + b * d := by
  rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.mul_comm x d]
  omega

private theorem nat_quad_12 (b d x : Nat) : (x + b) * (2 * x + d) = 2 * x ^ 2 + (2 * b + d) * x + b * d := by
  rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.add_mul]
  have h1 : x * (2 * x) = 2 * (x * x) := by ac_rfl
  have h2 : b * (2 * x) = (2 * b) * x := by ac_rfl
  rw [h1, h2, Nat.mul_comm x d]
  omega

private theorem nat_quad_ab (a b c d x : Nat) :
    (a * x + b) * (c * x + d) = a * c * x ^ 2 + (a * d + b * c) * x + b * d := by
  rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]
  have h1 : a * x * (c * x) = a * c * (x * x) := by ac_rfl
  have h2 : a * x * d = (a * d) * x := by ac_rfl
  have h3 : b * (c * x) = (b * c) * x := by ac_rfl
  rw [h1, h2, h3, Nat.add_mul]
  omega

private theorem nat_div_lt_mul_succ (a c : Nat) (hc : 0 < c) : a < c * (a / c + 1) := by
  have h1 := Nat.div_add_mod a c
  have h2 := Nat.mod_lt a hc
  rw [Nat.mul_add, Nat.mul_one]
  omega

set_option exponentiation.threshold 2000 in
private theorem pow2_1054_lt_pow3_665 : 2 ^ 1054 < 3 ^ 665 := by
  have h2a : 2 ^ 1054 = (2 ^ 250) * (2 ^ 250) * (2 ^ 250) * (2 ^ 250) * (2 ^ 54) := by
    have h1 : (2 ^ 250) * (2 ^ 250) = 2 ^ 500 := by rw [← Nat.pow_add]
    have h2 : 2 ^ 500 * (2 ^ 250) = 2 ^ 750 := by rw [← Nat.pow_add]
    have h3 : 2 ^ 750 * (2 ^ 250) = 2 ^ 1000 := by rw [← Nat.pow_add]
    have h4 : 2 ^ 1000 * (2 ^ 54) = 2 ^ 1054 := by rw [← Nat.pow_add]
    rw [h1, h2, h3, h4]
  have h3a : 3 ^ 665 = (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * (3 ^ 65) := by
    have h1 : (3 ^ 200) * (3 ^ 200) = 3 ^ 400 := by rw [← Nat.pow_add]
    have h2 : 3 ^ 400 * (3 ^ 200) = 3 ^ 600 := by rw [← Nat.pow_add]
    have h3 : 3 ^ 600 * (3 ^ 65) = 3 ^ 665 := by rw [← Nat.pow_add]
    rw [h1, h2, h3]
  have hlt : (2 ^ 250) * (2 ^ 250) * (2 ^ 250) * (2 ^ 250) * (2 ^ 54) <
      (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * (3 ^ 65) := by decide
  rw [h2a, h3a]
  exact hlt

private def K_Farey (r : Nat) : Nat := (natSqrt ((19 * r + 5766) / 6) - 33) / 2

private theorem K_Farey_mono {a b : Nat} (hab : a ≤ b) : K_Farey a ≤ K_Farey b := by
  unfold K_Farey
  apply div_mono_nat (by decide)
  apply Nat.sub_le_sub_right
  apply natSqrt_mono
  exact div_mono_nat (by decide) (by omega)

private theorem K_Farey_spec_gt {r k : Nat} (hk : K_Farey r < k) :
    19 * r < 12 * (k + 1) * (2 * k + 64) := by
  unfold K_Farey at hk
  have hs_lt : natSqrt ((19 * r + 5766) / 6) < 2 * k + 33 := by omega
  have hlt_sq : (19 * r + 5766) / 6 < (2 * k + 33) ^ 2 := by
    have h2 := (natSqrt_spec ((19 * r + 5766) / 6)).2
    have hle : natSqrt ((19 * r + 5766) / 6) + 1 ≤ 2 * k + 33 := hs_lt
    have hpow : (natSqrt ((19 * r + 5766) / 6) + 1) ^ 2 ≤ (2 * k + 33) ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hle hle
    omega
  have hsq1 : (2 * k + 33) ^ 2 = 4 * k ^ 2 + 132 * k + 1089 := by
    rw [nat_lin_sq_plus 2 k 33]
  have hsq2 : 12 * (k + 1) * (2 * k + 64) = 24 * k ^ 2 + 792 * k + 768 := by
    rw [Nat.mul_assoc 12, nat_quad_12 1 64 k, Nat.mul_add, Nat.mul_add]; omega
  omega

private theorem K_Farey_spec_lt_of_ineq {r m : Nat} (hm : 1 ≤ m)
    (hlt : 19 * r < 12 * (m + 1) * (2 * m + 64)) : K_Farey r < m := by
  apply Classical.byContradiction
  intro hge
  have hle : m ≤ K_Farey r := by omega
  unfold K_Farey at hle
  have hs_ge : 2 * m + 33 ≤ natSqrt ((19 * r + 5766) / 6) := by omega
  have hsq : (2 * m + 33) ^ 2 ≤ (19 * r + 5766) / 6 := le_natSqrt_iff.mp hs_ge
  have hsq1 : (2 * m + 33) ^ 2 = 4 * m ^ 2 + 132 * m + 1089 := by
    rw [nat_lin_sq_plus 2 m 33]
  have hsq2 : 12 * (m + 1) * (2 * m + 64) = 24 * m ^ 2 + 792 * m + 768 := by
    rw [Nat.mul_assoc 12, nat_quad_12 1 64 m, Nat.mul_add, Nat.mul_add]; omega
  omega

private theorem K_Farey_le_of_sq (r m : Nat) (h : (19 * r + 5766) / 6 < (2 * m + 33) ^ 2) :
    K_Farey r ≤ m - 1 := by
  unfold K_Farey
  have hlt := lt_natSqrt_of_lt_sq h
  omega

private def K_closed_7 (r : Nat) : Nat := natSqrt (1054 * r / 665) - (8 * bitLen r + 15)

def K_closed_mono (r : Nat) : Nat :=
  if r < 2 ^ 15 then 0 else Nat.max (K_closed_7 r) (K_closed_7 (2 ^ (bitLen r - 1) - 1))

def K_trackX (r : Nat) : Nat :=
  if r < 623217985 then Nat.max 10 (Nat.max (K_Farey r) (K_closed_mono r))
  else Nat.max 10 (K_closed_mono r)

def kappa_trackX (r : Nat) : Nat := K_trackX r + 1

private theorem natSqrt_pow2_sub_step (m : Nat) (hm : 16 ≤ m) :
    8 * m + 7 ≤ natSqrt (1054 * (2 ^ (m - 1) - 1) / 665) ∧
    K_closed_7 (2 ^ (m - 1) - 1) ≤ K_closed_7 (2 ^ m - 1) := by
  have hstep_gen : ∀ k : Nat, 15 ≤ k →
      8 * (k + 1) + 7 ≤ natSqrt (1054 * (2 ^ k - 1) / 665) →
      natSqrt (1054 * (2 ^ k - 1) / 665) + 8 ≤ natSqrt (1054 * (2 ^ (k + 1) - 1) / 665) := by
    intro k hk hs_ge
    let s := natSqrt (1054 * (2 ^ k - 1) / 665)
    have hs_ge20 : 20 ≤ s := by dsimp [s]; omega
    have hsq : (s + 8) ^ 2 ≤ 2 * s ^ 2 := by
      have hp1 : (s + 8) ^ 2 = s ^ 2 + 16 * s + 64 := by rw [nat_sq_plus s 8]
      have hss : 20 * s ≤ s ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right s hs_ge20
      omega
    have hA_le : 2 * (1054 * (2 ^ k - 1) / 665) ≤ 1054 * (2 ^ (k + 1) - 1) / 665 := by
      have hpow_pos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
      have h2pow : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by rw [Nat.pow_succ]; omega
      rw [h2pow]
      let q := 1054 * (2 ^ k - 1) / 665
      have hq : q * 665 ≤ 1054 * (2 ^ k - 1) := Nat.div_mul_le_self _ _
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 665)).mpr (by dsimp [q] at hq ⊢; omega)
    rw [le_natSqrt_iff]
    have hs2 : s ^ 2 ≤ 1054 * (2 ^ k - 1) / 665 := (natSqrt_spec (1054 * (2 ^ k - 1) / 665)).1
    exact Nat.le_trans hsq (Nat.le_trans (Nat.mul_le_mul_left 2 hs2) hA_le)
  have hmain : ∀ t : Nat,
      8 * (t + 16) + 7 ≤ natSqrt (1054 * (2 ^ (t + 15) - 1) / 665) := by
    intro t
    induction t with
    | zero => rw [le_natSqrt_iff]; decide
    | succ t ih =>
      have hst := hstep_gen (t + 15) (by omega) ih
      rw [show t + 1 + 15 = (t + 15) + 1 by omega]
      omega
  have h1 : 8 * m + 7 ≤ natSqrt (1054 * (2 ^ (m - 1) - 1) / 665) := by
    have hsub : m - 1 = (m - 16) + 15 := by omega
    rw [hsub]
    have hm' := hmain (m - 16)
    rwa [show m - 16 + 16 = m by omega] at hm'
  have hs_step := hstep_gen (m - 1) (by omega) (by rwa [show m - 1 + 1 = m by omega])
  rw [show m - 1 + 1 = m by omega] at hs_step
  refine ⟨h1, ?_⟩
  unfold K_closed_7
  rw [bitLen_pred_pow2 (m - 1) (by omega), bitLen_pred_pow2 m (by omega)]
  omega

private theorem K_closed_7_pow2_mono {a b : Nat} (ha : 15 ≤ a) (hab : a ≤ b) :
    K_closed_7 (2 ^ a - 1) ≤ K_closed_7 (2 ^ b - 1) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq; exact Nat.le_refl _
    · have hle : a ≤ b := by omega
      exact Nat.le_trans (ih hle) (natSqrt_pow2_sub_step (b + 1) (by omega)).2

private theorem K_closed_mono_mono {a b : Nat} (hab : a ≤ b) :
    K_closed_mono a ≤ K_closed_mono b := by
  by_cases ha : a < 2 ^ 15
  · unfold K_closed_mono; simp [ha]
  · have hb : ¬ (b < 2 ^ 15) := by omega
    unfold K_closed_mono
    simp only [ha, hb, ↓reduceIte]
    have ha1 : 1 ≤ a := by omega
    have hb1 : 1 ≤ b := by omega
    have hma : 16 ≤ bitLen a := by
      have hsa := (bitLen_spec a).2 ha1
      apply Classical.byContradiction
      intro hlt
      have hpow : 2 ^ bitLen a ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hmab : bitLen a ≤ bitLen b := bitLen_mono hab
    by_cases hmeq : bitLen a = bitLen b
    · have h7 : K_closed_7 a ≤ K_closed_7 b := by
        unfold K_closed_7
        rw [hmeq]
        exact Nat.sub_le_sub_right (natSqrt_mono (div_mono_nat (by decide) (by omega))) _
      rw [hmeq]
      exact Nat.max_le.mpr ⟨Nat.le_trans h7 (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
    · have hmlt : bitLen a ≤ bitLen b - 1 := by omega
      have ha_le_pow : a ≤ 2 ^ bitLen a - 1 := by
        have := (bitLen_spec a).2 ha1; omega
      have h7a : K_closed_7 a ≤ K_closed_7 (2 ^ bitLen a - 1) := by
        unfold K_closed_7
        rw [bitLen_pred_pow2 (bitLen a) (by omega)]
        exact Nat.sub_le_sub_right (natSqrt_mono (div_mono_nat (by decide) (by omega))) _
      have h7_prev : K_closed_7 (2 ^ (bitLen a - 1) - 1) ≤ K_closed_7 (2 ^ bitLen a - 1) :=
        K_closed_7_pow2_mono (by omega) (by omega)
      have h7_up : K_closed_7 (2 ^ bitLen a - 1) ≤ K_closed_7 (2 ^ (bitLen b - 1) - 1) :=
        K_closed_7_pow2_mono (by omega) hmlt
      exact Nat.max_le.mpr ⟨Nat.le_trans h7a (Nat.le_trans h7_up (Nat.le_max_right _ _)),
        Nat.le_trans h7_prev (Nat.le_trans h7_up (Nat.le_max_right _ _))⟩

private theorem K_closed_mono_dyad_bound {r k : Nat} (hr : 2 ^ 15 ≤ r) (hk : k ≤ K_closed_mono r) :
    665 * (k + 7 + 8 * bitLen r) ^ 2 ≤ 1054 * r := by
  have hm : 16 ≤ bitLen r := by
    have := (bitLen_spec r).2 (by omega)
    apply Classical.byContradiction
    intro hlt
    have hpow : 2 ^ bitLen r ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hr_not : ¬ (r < 2 ^ 15) := by omega
  unfold K_closed_mono at hk
  simp only [hr_not, ↓reduceIte] at hk
  have hbnd := (bitLen_spec r).2 (by omega)
  have hprev_le : 2 ^ (bitLen r - 1) - 1 ≤ r := by omega
  have hs_prev : 8 * bitLen r + 7 ≤ natSqrt (1054 * (2 ^ (bitLen r - 1) - 1) / 665) :=
    (natSqrt_pow2_sub_step (bitLen r) hm).1
  have hs_r : 8 * bitLen r + 7 ≤ natSqrt (1054 * r / 665) :=
    Nat.le_trans hs_prev (natSqrt_mono (div_mono_nat (by decide) (by omega)))
  have hk_le_s : k + 7 + 8 * bitLen r ≤ natSqrt (1054 * r / 665) := by
    have h1 : K_closed_7 r ≤ natSqrt (1054 * r / 665) - (8 * bitLen r + 7) := by
      unfold K_closed_7; omega
    have h2 : K_closed_7 (2 ^ (bitLen r - 1) - 1) ≤ natSqrt (1054 * r / 665) - (8 * bitLen r + 7) := by
      unfold K_closed_7
      rw [bitLen_pred_pow2 (bitLen r - 1) (by omega)]
      have hsm := natSqrt_mono (div_mono_nat (by decide : 0 < 665)
        (by omega : 1054 * (2 ^ (bitLen r - 1) - 1) ≤ 1054 * r))
      omega
    have hk2 : k ≤ natSqrt (1054 * r / 665) - (8 * bitLen r + 7) :=
      Nat.le_trans hk (Nat.max_le.mpr ⟨h1, h2⟩)
    omega
  have hsq : (k + 7 + 8 * bitLen r) ^ 2 ≤ 1054 * r / 665 := le_natSqrt_iff.mp hk_le_s
  have hmul : (1054 * r / 665) * 665 ≤ 1054 * r := Nat.div_mul_le_self _ _
  omega

private theorem K_closed_mono_ge_of_sq (r m a : Nat) (hr : 2 ^ 15 ≤ r)
    (hbl : bitLen r = m) (hsq : a ^ 2 ≤ 1054 * r / 665) :
    a - (8 * m + 15) ≤ K_closed_mono r := by
  have ha : a ≤ natSqrt (1054 * r / 665) := le_natSqrt_iff.mpr hsq
  unfold K_closed_mono
  have hn : ¬ (r < 2 ^ 15) := by omega
  simp only [hn, ↓reduceIte]
  have h7 : a - (8 * m + 15) ≤ K_closed_7 r := by
    unfold K_closed_7; rw [hbl]; omega
  exact Nat.le_trans h7 (Nat.le_max_left _ _)

private theorem K_closed_mono_le_of_sq (r m a : Nat) (hr : 2 ^ 15 ≤ r)
    (hbl : bitLen r = m) (hbp : bitLen (2 ^ (m - 1) - 1) = m - 1)
    (hsq1 : 1054 * r / 665 < a ^ 2) (hsq2 : 1054 * (2 ^ (m - 1) - 1) / 665 < a ^ 2) :
    K_closed_mono r ≤ a - (8 * m + 7) := by
  have hs1 := lt_natSqrt_of_lt_sq hsq1
  have hs2 := lt_natSqrt_of_lt_sq hsq2
  unfold K_closed_mono K_closed_7
  have hn : ¬ (r < 2 ^ 15) := by omega
  simp only [hn, ↓reduceIte, hbl, hbp]
  exact Nat.max_le.mpr ⟨by omega, by omega⟩

private theorem K_trackX_mono {a b : Nat} (hab : a ≤ b) : K_trackX a ≤ K_trackX b := by
  by_cases ha : a < 623217985 <;> by_cases hb : b < 623217985
  · unfold K_trackX; simp only [ha, hb, ↓reduceIte]
    exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
      Nat.le_trans (Nat.max_le.mpr ⟨Nat.le_trans (K_Farey_mono hab) (Nat.le_max_left _ _),
        Nat.le_trans (K_closed_mono_mono hab) (Nat.le_max_right _ _)⟩) (Nat.le_max_right _ _)⟩
  · have ha_le : a ≤ 623217984 := by omega
    have hkf : K_Farey 623217984 ≤ 22195 :=
      K_Farey_le_of_sq 623217984 22196 (by decide)
    have hkc : 31173 ≤ K_closed_mono 623217984 :=
      K_closed_mono_ge_of_sq 623217984 30 31428 (by decide)
        (bitLen_eq_of_bounds (by decide) (by decide) (by decide)) (by decide)
    have hcross : K_Farey 623217984 ≤ K_closed_mono 623217984 :=
      Nat.le_trans hkf (Nat.le_trans (by decide) hkc)
    have h1 : K_trackX a ≤ K_trackX 623217984 := by
      unfold K_trackX; simp only [ha, show 623217984 < 623217985 by decide, ↓reduceIte]
      exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
        Nat.le_trans (Nat.max_le.mpr ⟨Nat.le_trans (K_Farey_mono ha_le) (Nat.le_max_left _ _),
          Nat.le_trans (K_closed_mono_mono ha_le) (Nat.le_max_right _ _)⟩) (Nat.le_max_right _ _)⟩
    have h2 : K_trackX 623217984 ≤ K_closed_mono 623217984 := by
      unfold K_trackX; simp only [show 623217984 < 623217985 by decide, ↓reduceIte]
      exact Nat.max_le.mpr ⟨Nat.le_trans (by decide) hkc,
        Nat.max_le.mpr ⟨hcross, Nat.le_refl _⟩⟩
    have h3 : K_closed_mono 623217984 ≤ K_trackX b := by
      unfold K_trackX; simp only [hb, ↓reduceIte]
      exact Nat.le_trans (K_closed_mono_mono (by omega : 623217984 ≤ b)) (Nat.le_max_right _ _)
    exact Nat.le_trans h1 (Nat.le_trans h2 h3)
  · omega
  · unfold K_trackX; simp only [ha, hb, ↓reduceIte]
    exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (K_closed_mono_mono hab) (Nat.le_max_right _ _)⟩

private theorem kappa_trackX_ge_11 (r : Nat) : 11 ≤ kappa_trackX r := by
  unfold kappa_trackX K_trackX
  split <;> exact Nat.succ_le_succ (Nat.le_max_left _ _)

private theorem K_Farey_lt_kappa (r : Nat) (hr : r < 623217985) : K_Farey r < kappa_trackX r := by
  unfold kappa_trackX K_trackX
  simp only [hr, ↓reduceIte]
  have h1 : K_Farey r ≤ Nat.max 10 (Nat.max (K_Farey r) (K_closed_mono r)) :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  omega

private theorem K_closed_mono_lt_kappa (r : Nat) : K_closed_mono r < kappa_trackX r := by
  unfold kappa_trackX K_trackX
  split
  · have h1 : K_closed_mono r ≤ Nat.max 10 (Nat.max (K_Farey r) (K_closed_mono r)) :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    omega
  · exact Nat.lt_succ_of_le (Nat.le_max_right _ _)

theorem kappa_trackX_global_sqrt_lb :
    (∀ r : Nat, 1 ≤ r → 49 * (kappa_trackX r) ^ 2 ≥ 9 * r ∧ 11 ≤ kappa_trackX r) ∧
    (deltaCyc 65 41 (wordOfBlocks s5B2B6541Blocks) = 28 ∧
     kappa_trackX 41 = 11 ∧ kappa_trackX 41 ≤ deltaCyc 65 41 (wordOfBlocks s5B2B6541Blocks)) := by
  constructor
  · intro r _hr
    have h11 : 11 ≤ kappa_trackX r := kappa_trackX_ge_11 r
    refine ⟨?_, h11⟩
    by_cases hlt : r < 623217985
    · have hkf := K_Farey_spec_gt (K_Farey_lt_kappa r hlt)
      let k := kappa_trackX r
      have hk_sq : 19 * (49 * k ^ 2) ≥ 19 * (9 * r) := by
        have h2 : 19 * (9 * r) < 9 * (12 * (k + 1) * (2 * k + 64)) := by
          dsimp [k]; omega
        have hexp : 9 * (12 * (k + 1) * (2 * k + 64)) = 216 * k ^ 2 + 7128 * k + 6912 := by
          rw [Nat.mul_assoc 12, nat_quad_12 1 64 k]; omega
        have hkk : 11 * k ≤ k ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right k h11
        have h121 : 121 ≤ k ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul h11 h11
        omega
      dsimp [k] at hk_sq
      omega
    · have hr_ge : 623217985 ≤ r := by omega
      have hm : 30 ≤ bitLen r := by
        have := (bitLen_spec r).2 (by omega)
        apply Classical.byContradiction
        intro hltm
        have hpow : 2 ^ bitLen r ≤ 2 ^ 29 := Nat.pow_le_pow_right (by decide) (by omega)
        have h229 : 2 ^ 29 < 623217985 := by decide
        omega
      have hpow_step : ∀ t : Nat, 4 * (16 * (t + 30) + 30) ^ 2 ≤ 2 ^ ((t + 30) - 1) := by
        intro t
        induction t with
        | zero => decide
        | succ t ih =>
          have h2e : 2 ^ (t + 1 + 30 - 1) = 2 * 2 ^ (t + 30 - 1) := by
            rw [show t + 1 + 30 - 1 = (t + 30 - 1) + 1 by omega, Nat.pow_succ]; omega
          have h16 : 4 * (16 * (t + 1 + 30) + 30) ^ 2 = 4 * ((16 * (t + 30) + 30) + 16) ^ 2 := by
            congr 2
          have hge480 : 480 ≤ 16 * (t + 30) + 30 := by omega
          have hsq2 : ((16 * (t + 30) + 30) + 16) ^ 2 ≤ 2 * (16 * (t + 30) + 30) ^ 2 := by
            let x := 16 * (t + 30) + 30
            have hx1 : (x + 16) ^ 2 = x ^ 2 + 32 * x + 256 := by
              rw [nat_sq_plus x 16]
            have hxx : 480 * x ≤ x ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right x hge480
            dsimp [x] at hx1 hxx
            omega
          omega
      have h2m_le : 4 * (16 * bitLen r + 30) ^ 2 ≤ 2 ^ (bitLen r - 1) := by
        have heq : bitLen r = (bitLen r - 30) + 30 := by omega
        rw [heq]; exact hpow_step (bitLen r - 30)
      have hbnd := (bitLen_spec r).2 (by omega)
      have hsq_s : (32 * bitLen r + 60) ^ 2 ≤ 1054 * r / 665 := by
        have h4 : (32 * bitLen r + 60) ^ 2 = 4 * (16 * bitLen r + 30) ^ 2 := by
          have : 32 * bitLen r + 60 = 2 * (16 * bitLen r + 30) := by omega
          rw [this, nat_mul_sq]
        have hdiv : r ≤ 1054 * r / 665 := (Nat.le_div_iff_mul_le (by decide : 0 < 665)).mpr (by omega)
        omega
      have hs_ge : 32 * bitLen r + 60 ≤ natSqrt (1054 * r / 665) := le_natSqrt_iff.mpr hsq_s
      have hkc7 : natSqrt (1054 * r / 665) - (8 * bitLen r + 15) ≤ K_closed_mono r := by
        unfold K_closed_mono
        have hr_not : ¬ (r < 2 ^ 15) := by
          have : 2 ^ 15 ≤ 623217985 := by decide
          omega
        simp only [hr_not, ↓reduceIte]
        exact Nat.le_max_left _ _
      have hkap_ge : natSqrt (1054 * r / 665) + 1 ≤ 2 * kappa_trackX r := by
        have hkl := K_closed_mono_lt_kappa r
        omega
      have hlt_sq : 1054 * r / 665 < (2 * kappa_trackX r) ^ 2 := by
        have h2 := (natSqrt_spec (1054 * r / 665)).2
        have hpow : (natSqrt (1054 * r / 665) + 1) ^ 2 ≤ (2 * kappa_trackX r) ^ 2 := by
          rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hkap_ge hkap_ge
        omega
      have h4k : (2 * kappa_trackX r) ^ 2 = 4 * (kappa_trackX r) ^ 2 := by
        rw [nat_mul_sq]
      have hdiv_r : 1054 * r < 665 * (1054 * r / 665 + 1) :=
        nat_div_lt_mul_succ (1054 * r) 665 (by decide)
      omega
  · have hng := nogo29_size_squeeze_rhin_breakdown.2.2.2.2
    have hd_eq : deltaCycFast 65 41 (wordOfBlocks s5B2B6541Blocks) =
        deltaCyc 65 41 (wordOfBlocks s5B2B6541Blocks) :=
      deltaCycFast_eq_deltaCyc 65 41 (wordOfBlocks s5B2B6541Blocks) (by decide) hng.1
    have h28 : deltaCyc 65 41 (wordOfBlocks s5B2B6541Blocks) = 28 := by rw [← hd_eq]; exact hng.2.2.2
    have hk41 : kappa_trackX 41 = 11 := by
      have hkf : K_Farey 41 = 0 := Nat.eq_zero_of_le_zero (K_Farey_le_of_sq 41 1 (by decide))
      have hcm : K_closed_mono 41 = 0 := by unfold K_closed_mono; simp [show 41 < 2 ^ 15 by decide]
      unfold kappa_trackX K_trackX
      simp only [show 41 < 623217985 by decide, ↓reduceIte, hkf, hcm]
      decide
    exact ⟨h28, hk41, by omega⟩

private theorem K_trackX_2_18_le : K_trackX (2 ^ 18) ≤ 599 := by
  have hkf : K_Farey (2 ^ 18) ≤ 500 := K_Farey_le_of_sq (2 ^ 18) 501 (by decide)
  have hbl : bitLen (2 ^ 18) = 19 := bitLen_eq_of_bounds (by decide) (by decide) (by decide)
  have hbp : bitLen (2 ^ (19 - 1) - 1) = 18 := bitLen_pred_pow2 18 (by decide)
  have hcm := K_closed_mono_le_of_sq (2 ^ 18) 19 650 (by decide) hbl hbp (by decide) (by decide)
  unfold K_trackX
  simp only [show 2 ^ 18 < 623217985 by decide, ↓reduceIte]
  exact Nat.max_le.mpr ⟨by decide, Nat.max_le.mpr ⟨Nat.le_trans hkf (by decide), by omega⟩⟩

private theorem quad_farey_scale_w20 (q x : Nat) (hq : 2 ≤ q) (hx : 11 ≤ x) :
    q * (12 * (x + 1) * (2 * x + 64)) ≤ 12 * (q * x + 1) * (2 * (q * x) + 64) := by
  have h1 : 12 * (x + 1) * (2 * x + 64) = 24 * x ^ 2 + 792 * x + 768 := by
    rw [Nat.mul_assoc 12, nat_quad_12 1 64 x, Nat.mul_add, Nat.mul_add]; omega
  have hlhs : q * (12 * (x + 1) * (2 * x + 64)) = 24 * (q * x ^ 2) + 792 * (q * x) + 768 * q := by
    rw [h1, Nat.mul_add, Nat.mul_add]
    have a1 : q * (24 * x ^ 2) = 24 * (q * x ^ 2) := by ac_rfl
    have a2 : q * (792 * x) = 792 * (q * x) := by ac_rfl
    have a3 : q * 768 = 768 * q := by ac_rfl
    rw [a1, a2, a3]
  have hrhs : 12 * (q * x + 1) * (2 * (q * x) + 64) = 24 * (q * q * x ^ 2) + 792 * (q * x) + 768 := by
    rw [Nat.mul_assoc 12, show 2 * (q * x) = (2 * q) * x by ac_rfl, nat_quad_ab q 1 (2 * q) 64 x,
        Nat.mul_add, Nat.mul_add]
    have a1 : 12 * (q * (2 * q) * x ^ 2) = 24 * (q * q * x ^ 2) := by
      have ht : q * (2 * q) * x ^ 2 = 2 * (q * q * x ^ 2) := by ac_rfl
      rw [ht, ← Nat.mul_assoc 12 2]
    have a2 : 12 * ((q * 64 + 1 * (2 * q)) * x) = 792 * (q * x) := by
      have : q * 64 + 1 * (2 * q) = 66 * q := by omega
      rw [this]; ac_rfl
    rw [a1, a2]
  have hxx : 121 ≤ x ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hx hx
  have hqm : q = (q - 1) + 1 := by omega
  have hq_sub : q * x ^ 2 + 121 * q * (q - 1) ≤ q * q * x ^ 2 := by
    have hmul_le : 121 * (q * (q - 1)) ≤ x ^ 2 * (q * (q - 1)) := Nat.mul_le_mul_right _ hxx
    have h_eq : q * x ^ 2 + x ^ 2 * (q * (q - 1)) = q * q * x ^ 2 := by
      calc q * x ^ 2 + x ^ 2 * (q * (q - 1)) = (q + q * (q - 1)) * x ^ 2 := by
            rw [Nat.add_mul, Nat.mul_comm (x ^ 2) (q * (q - 1))]
        _ = q * (1 + (q - 1)) * x ^ 2 := by rw [Nat.mul_add, Nat.mul_one]
        _ = q * q * x ^ 2 := by rw [show 1 + (q - 1) = q by omega]
    have h_ord : 121 * q * (q - 1) = 121 * (q * (q - 1)) := by ac_rfl
    omega
  have hq1 : 1 ≤ q - 1 := by omega
  have h121 : 121 * q ≤ 121 * q * (q - 1) := Nat.le_mul_of_pos_right _ hq1
  have h24_sub := Nat.mul_le_mul_left 24 hq_sub
  rw [hlhs, hrhs]
  omega

private theorem quad_small_q2_w20 (x : Nat) (hx : x ≤ 600) :
    25296 * 2 * (x + 17) ^ 2 ≤ 12635 * (2 * x + 134) ^ 2 := by
  have hl : 25296 * 2 * (x + 17) ^ 2 = 50592 * x ^ 2 + 1720128 * x + 14621088 := by
    rw [nat_sq_plus x 17]; omega
  have hr : 12635 * (2 * x + 134) ^ 2 = 50540 * x ^ 2 + 6772360 * x + 226874060 := by
    rw [nat_lin_sq_plus 2 x 134]; omega
  have hx2 : 52 * x ^ 2 ≤ 31200 * x := by
    rw [Nat.pow_two]; have := Nat.mul_le_mul_right x hx; omega
  omega

private theorem quad_small_q3_w20 (q x : Nat) (hq : 3 ≤ q) (hq8 : q ≤ 8) :
    25296 * q * (x + 17) ^ 2 ≤ 12635 * (q * x + 134) ^ 2 := by
  have h16 : q * (x + 16) ≤ q * x + 134 := by rw [Nat.mul_add]; omega
  have hsq16 : q ^ 2 * (x + 16) ^ 2 ≤ (q * x + 134) ^ 2 := by
    rw [← nat_mul_sq, Nat.pow_two, Nat.pow_two]
    exact Nat.mul_le_mul h16 h16
  have h3q : 3 * q ≤ q ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right q hq
  have h37 : 25296 * (x + 17) ^ 2 ≤ 37905 * (x + 16) ^ 2 := by
    have h1 : 25296 * (x + 17) ^ 2 = 25296 * x ^ 2 + 860064 * x + 7310544 := by
      rw [nat_sq_plus x 17]; omega
    have h2 : 37905 * (x + 16) ^ 2 = 37905 * x ^ 2 + 1212960 * x + 9703680 := by
      rw [nat_sq_plus x 16]; omega
    omega
  calc 25296 * q * (x + 17) ^ 2 = q * (25296 * (x + 17) ^ 2) := by rw [Nat.mul_comm 25296 q, Nat.mul_assoc]
    _ ≤ q * (37905 * (x + 16) ^ 2) := Nat.mul_le_mul_left q h37
    _ = 12635 * ((3 * q) * (x + 16) ^ 2) := by
        rw [show (37905 : Nat) = 12635 * 3 by decide, ← Nat.mul_assoc q (12635 * 3),
            Nat.mul_comm q (12635 * 3), Nat.mul_assoc 12635 3 q, Nat.mul_assoc 12635 (3 * q)]
    _ ≤ 12635 * (q ^ 2 * (x + 16) ^ 2) := Nat.mul_le_mul_left 12635 (Nat.mul_le_mul_right _ h3q)
    _ ≤ 12635 * (q * x + 134) ^ 2 := Nat.mul_le_mul_left 12635 hsq16

theorem kappa_nonprimitive_scaling (q r' : Nat) (hq : 2 ≤ q) (hr' : 1 ≤ r') :
    kappa_trackX (q * r') ≤ q * kappa_trackX r' := by
  have h11 : 11 ≤ kappa_trackX r' := kappa_trackX_ge_11 r'
  have h22 : 22 ≤ q * kappa_trackX r' := by
    have := Nat.mul_le_mul hq h11; omega
  have hfarey_qr : ∀ R : Nat, R < 623217985 → R = q * r' → K_Farey R + 1 ≤ q * kappa_trackX r' := by
    intro R hR hReq
    have hr'_lt : r' < 623217985 := by
      have : r' ≤ q * r' := Nat.le_mul_of_pos_left r' (by omega)
      omega
    have hkf : 19 * r' < 12 * (kappa_trackX r' + 1) * (2 * kappa_trackX r' + 64) :=
      K_Farey_spec_gt (K_Farey_lt_kappa r' hr'_lt)
    have hmul : 19 * (q * r') < q * (12 * (kappa_trackX r' + 1) * (2 * kappa_trackX r' + 64)) := by
      have h1 : 19 * (q * r') = q * (19 * r') := by ac_rfl
      rw [h1]
      exact Nat.mul_lt_mul_of_pos_left hkf (by omega)
    have hq_ineq := quad_farey_scale_w20 q (kappa_trackX r') hq h11
    have hlt_qr : 19 * (q * r') < 12 * (q * kappa_trackX r' + 1) * (2 * (q * kappa_trackX r') + 64) :=
      Nat.lt_of_lt_of_le hmul hq_ineq
    rw [hReq]
    exact K_Farey_spec_lt_of_ineq (by omega) hlt_qr
  have hcm_qr : K_closed_mono (q * r') + 1 ≤ q * kappa_trackX r' := by
    by_cases hlt15 : q * r' < 2 ^ 15
    · unfold K_closed_mono; simp only [hlt15, ↓reduceIte]; omega
    · have hge15 : 2 ^ 15 ≤ q * r' := by omega
      have hbl_ge16 : 16 ≤ bitLen (q * r') := by
        have := (bitLen_spec (q * r')).2 (by omega)
        apply Classical.byContradiction
        intro hltm
        have hpow : 2 ^ bitLen (q * r') ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hdyad := K_closed_mono_dyad_bound hge15 (Nat.le_refl (K_closed_mono (q * r')))
      let y := K_closed_mono (q * r') + 1
      have hy_sq : 665 * (y + 134) ^ 2 ≤ 1054 * (q * r') := by
        have hle : y + 134 ≤ K_closed_mono (q * r') + 7 + 8 * bitLen (q * r') := by
          dsimp [y]; omega
        have hpow : (y + 134) ^ 2 ≤ (K_closed_mono (q * r') + 7 + 8 * bitLen (q * r')) ^ 2 := by
          rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hle hle
        exact Nat.le_trans (Nat.mul_le_mul_left 665 hpow) hdyad
      have hy2_sq : 665 * y ^ 2 ≤ 1054 * (q * r') := by
        have hle : y ≤ y + 134 := by omega
        have hpow : y ^ 2 ≤ (y + 134) ^ 2 := by rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hle hle
        exact Nat.le_trans (Nat.mul_le_mul_left 665 hpow) hy_sq
      by_cases hq9 : 9 ≤ q
      · have hlb := (kappa_trackX_global_sqrt_lb.1 r' hr').1
        have hq2_ge : 81 * (q * r') ≤ q * (q * (9 * r')) := by
          have h1 : 81 * (q * r') = q * (9 * (9 * r')) := by ac_rfl
          have h2 : 9 * (9 * r') ≤ q * (9 * r') := Nat.mul_le_mul_right _ hq9
          rw [h1]; exact Nat.mul_le_mul_left q h2
        have hchain : 49 * (665 * y ^ 2) < 49 * (665 * (q * kappa_trackX r') ^ 2) := by
          have h53 : 49 * (1054 * (q * r')) < 665 * (81 * (q * r')) := by
            have : 0 < q * r' := Nat.mul_pos (by omega) hr'
            omega
          have hqk : (q * kappa_trackX r') ^ 2 = q * q * (kappa_trackX r') ^ 2 := by
            rw [Nat.pow_two, Nat.pow_two]; ac_rfl
          have hq_lb : 81 * (q * r') ≤ 49 * (q * kappa_trackX r') ^ 2 := by
            rw [hqk]
            calc 81 * (q * r') ≤ q * (q * (9 * r')) := hq2_ge
              _ ≤ q * (q * (49 * (kappa_trackX r') ^ 2)) :=
                  Nat.mul_le_mul_left q (Nat.mul_le_mul_left q hlb)
              _ = 49 * (q * q * (kappa_trackX r') ^ 2) := by ac_rfl
          omega
        have hlt_y : y ^ 2 < (q * kappa_trackX r') ^ 2 := by
          have h49pos : (49 * 665 : Nat) > 0 := by decide
          have : 49 * 665 * y ^ 2 < 49 * 665 * (q * kappa_trackX r') ^ 2 := by
            rw [Nat.mul_assoc 49 665, Nat.mul_assoc 49 665]; exact hchain
          exact Nat.lt_of_mul_lt_mul_left this
        apply Classical.byContradiction
        intro hgt
        have hle : q * kappa_trackX r' ≤ y := by omega
        have hpow : (q * kappa_trackX r') ^ 2 ≤ y ^ 2 := by
          rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hle hle
        omega
      · have hq_le8 : q ≤ 8 := by omega
        by_cases hr_big : 2 ^ 18 ≤ r'
        · have hm_ge : 19 ≤ bitLen r' := by
            have := (bitLen_spec r').2 (by omega)
            apply Classical.byContradiction
            intro hlt
            have hpow : 2 ^ bitLen r' ≤ 2 ^ 18 := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          have hs_base : ∀ t : Nat,
              24 * (8 * (t + 19) + 14) + 24 ≤ 7 * natSqrt (1054 * 2 ^ (t + 18) / 665) := by
            intro t
            induction t with
            | zero =>
              have hsq : 573 ^ 2 ≤ 1054 * 2 ^ 18 / 665 := by decide
              have hs : 573 ≤ natSqrt (1054 * 2 ^ 18 / 665) := le_natSqrt_iff.mpr hsq
              simp only [Nat.zero_add]
              omega
            | succ t ih =>
              let s := natSqrt (1054 * 2 ^ (t + 18) / 665)
              have hs_ge573 : 573 ≤ s := by dsimp [s]; omega
              have hsq : (s + 30) ^ 2 ≤ 2 * s ^ 2 := by
                have hp1 : (s + 30) ^ 2 = s ^ 2 + 60 * s + 900 := by rw [nat_sq_plus s 30]
                have hss : 62 * s ≤ s ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right s (by omega)
                omega
              have hA_le : 2 * (1054 * 2 ^ (t + 18) / 665) ≤ 1054 * 2 ^ (t + 1 + 18) / 665 := by
                have hpow_eq : 1054 * 2 ^ (t + 1 + 18) = 2 * (1054 * 2 ^ (t + 18)) := by
                  rw [show t + 1 + 18 = (t + 18) + 1 by omega, Nat.pow_succ,
                      Nat.mul_comm (2 ^ (t + 18)) 2, ← Nat.mul_assoc, Nat.mul_comm 1054 2, Nat.mul_assoc]
                rw [hpow_eq]
                let q0 := 1054 * 2 ^ (t + 18) / 665
                have hq0 : q0 * 665 ≤ 1054 * 2 ^ (t + 18) := Nat.div_mul_le_self _ _
                exact (Nat.le_div_iff_mul_le (by decide : 0 < 665)).mpr (by dsimp [q0] at hq0 ⊢; omega)
              have hs_step : s + 30 ≤ natSqrt (1054 * 2 ^ (t + 1 + 18) / 665) := by
                rw [le_natSqrt_iff]
                have hs2 : s ^ 2 ≤ 1054 * 2 ^ (t + 18) / 665 := (natSqrt_spec _).1
                exact Nat.le_trans hsq (Nat.le_trans (Nat.mul_le_mul_left 2 hs2) hA_le)
              dsimp [s] at hs_step
              omega
          have hs_pow : 24 * (8 * bitLen r' + 14) + 24 ≤ 7 * natSqrt (1054 * 2 ^ (bitLen r' - 1) / 665) := by
            have heq : bitLen r' = (bitLen r' - 19) + 19 := by omega
            have heq1 : bitLen r' - 1 = (bitLen r' - 19) + 18 := by omega
            rw [heq1, heq]
            exact hs_base (bitLen r' - 19)
          have hbnd := (bitLen_spec r').2 (by omega)
          have hs_r : 24 * (8 * bitLen r' + 14) + 24 ≤ 7 * natSqrt (1054 * r' / 665) :=
            Nat.le_trans hs_pow (Nat.mul_le_mul_left 7 (natSqrt_mono (div_mono_nat (by decide) (by omega))))
          let sr := natSqrt (1054 * r' / 665)
          let c := 8 * bitLen r' + 14
          have hc_le : 2 * c + 1 ≤ sr := by dsimp [c, sr] at hs_r ⊢; omega
          let d := sr - (2 * c + 1)
          have hd_gt : 2 * (c + 1) ^ 2 < d ^ 2 := by
            have hd7 : 10 * (c + 1) ≤ 7 * d := by dsimp [d, c, sr] at hs_r ⊢; omega
            have h1 : (10 * (c + 1)) ^ 2 = 100 * (c + 1) ^ 2 := by rw [nat_mul_sq]
            have h2 : (7 * d) ^ 2 = 49 * d ^ 2 := by rw [nat_mul_sq]
            have hsq : (10 * (c + 1)) ^ 2 ≤ (7 * d) ^ 2 := by
              rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hd7 hd7
            have hpos_c : 1 ≤ (c + 1) ^ 2 := Nat.pow_pos (by omega)
            omega
          have hid_sr : 2 * (sr - c) ^ 2 = (sr + 1) ^ 2 + (d ^ 2 - 2 * (c + 1) ^ 2) := by
            have h1 : sr - c = d + (c + 1) := by dsimp [d]; omega
            have h2 : sr + 1 = d + 2 * (c + 1) := by dsimp [d]; omega
            rw [h1, h2]
            have ha1 : (d + (c + 1)) ^ 2 = d ^ 2 + 2 * (c + 1) * d + (c + 1) ^ 2 := by
              rw [nat_sq_plus d (c + 1), Nat.pow_two (c + 1)]
            have ha2 : (d + 2 * (c + 1)) ^ 2 = d ^ 2 + 2 * (2 * (c + 1) * d) + 4 * (c + 1) ^ 2 := by
              rw [nat_sq_plus d (2 * (c + 1)), ← Nat.pow_two (2 * (c + 1)), nat_mul_sq 2 (c + 1)]
              have h2a : 2 * (2 * (c + 1)) * d = 2 * (2 * (c + 1) * d) := by
                rw [Nat.mul_assoc 2 (2 * (c + 1)) d]
              have h2b : 2 ^ 2 * (c + 1) ^ 2 = 4 * (c + 1) ^ 2 := by rw [show (2 ^ 2 : Nat) = 4 by decide]
              rw [h2a, h2b]
            rw [ha1, ha2]
            have hpos_sq : 2 * (c + 1) ^ 2 ≤ d ^ 2 := Nat.le_of_lt hd_gt
            omega
          have hsr_lt : (sr + 1) ^ 2 < 2 * (sr - c) ^ 2 := by omega
          have hkap_r_ge : sr - c ≤ kappa_trackX r' := by
            have hcm_ge : K_closed_7 r' ≤ K_closed_mono r' := by
              unfold K_closed_mono
              have hr_not : ¬ (r' < 2 ^ 15) := by
                have : 2 ^ 15 ≤ 2 ^ 18 := by decide
                omega
              simp only [hr_not, ↓reduceIte]
              exact Nat.le_max_left _ _
            have hkl := K_closed_mono_lt_kappa r'
            have h7_eq : K_closed_7 r' = sr - (c + 1) := rfl
            omega
          have hdiv_r : 1054 * r' < 665 * (sr + 1) ^ 2 := by
            have h1 : 1054 * r' / 665 < (sr + 1) ^ 2 := (natSqrt_spec (1054 * r' / 665)).2
            have h2 := nat_div_lt_mul_succ (1054 * r') 665 (by decide)
            omega
          have hkap_sq : (sr - c) ^ 2 ≤ (kappa_trackX r') ^ 2 := by
            rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hkap_r_ge hkap_r_ge
          have hq_sq : (q * kappa_trackX r') ^ 2 = q * q * (kappa_trackX r') ^ 2 := by
            rw [Nat.pow_two, Nat.pow_two]; ac_rfl
          have h2q : 2 * q ≤ q * q := Nat.mul_le_mul_right q hq
          have hy_lt : 665 * y ^ 2 < 665 * (q * kappa_trackX r') ^ 2 := by
            calc 665 * y ^ 2 ≤ 1054 * (q * r') := hy2_sq
              _ = q * (1054 * r') := by ac_rfl
              _ < q * (665 * (sr + 1) ^ 2) := Nat.mul_lt_mul_of_pos_left hdiv_r (by omega)
              _ ≤ q * (665 * (2 * (sr - c) ^ 2)) :=
                  Nat.mul_le_mul_left q (Nat.mul_le_mul_left 665 (by omega))
              _ ≤ q * (665 * (2 * (kappa_trackX r') ^ 2)) :=
                  Nat.mul_le_mul_left q (Nat.mul_le_mul_left 665 (Nat.mul_le_mul_left 2 hkap_sq))
              _ = 665 * ((2 * q) * (kappa_trackX r') ^ 2) := by ac_rfl
              _ ≤ 665 * ((q * q) * (kappa_trackX r') ^ 2) :=
                  Nat.mul_le_mul_left 665 (Nat.mul_le_mul_right _ h2q)
              _ = 665 * (q * kappa_trackX r') ^ 2 := by rw [hq_sq]
          apply Classical.byContradiction
          intro hgt
          have hle : q * kappa_trackX r' ≤ y := by omega
          have hpow : (q * kappa_trackX r') ^ 2 ≤ y ^ 2 := by
            rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hle hle
          omega
        · have hr_lt18 : r' < 2 ^ 18 := by omega
          have hkap_le600 : kappa_trackX r' ≤ 600 := by
            have hm := K_trackX_mono (by omega : r' ≤ 2 ^ 18)
            have hk := K_trackX_2_18_le
            unfold kappa_trackX; omega
          have hr'_lt623 : r' < 623217985 := by
            have : 2 ^ 18 < 623217985 := by decide
            omega
          have hkf := K_Farey_spec_gt (K_Farey_lt_kappa r' hr'_lt623)
          have h24 : 12 * (kappa_trackX r' + 1) * (2 * kappa_trackX r' + 64) ≤
              24 * (kappa_trackX r' + 17) ^ 2 := by
            let x := kappa_trackX r'
            have h1 : 12 * (x + 1) * (2 * x + 64) = 24 * x ^ 2 + 792 * x + 768 := by
              rw [Nat.mul_assoc 12, nat_quad_12 1 64 x]; omega
            have h2 : 24 * (x + 17) ^ 2 = 24 * x ^ 2 + 816 * x + 6936 := by
              rw [nat_sq_plus x 17]; omega
            dsimp [x] at h1 h2; omega
          have h12635 : 12635 * (y + 134) ^ 2 < 25296 * q * (kappa_trackX r' + 17) ^ 2 := by
            calc 12635 * (y + 134) ^ 2 = 19 * (665 * (y + 134) ^ 2) := by
                  rw [← Nat.mul_assoc, show (19 * 665 : Nat) = 12635 by decide]
              _ ≤ 19 * (1054 * (q * r')) := Nat.mul_le_mul_left 19 hy_sq
              _ = 1054 * q * (19 * r') := by
                  rw [← Nat.mul_assoc 19 1054 (q * r'), Nat.mul_comm 19 1054, Nat.mul_assoc 1054 19 (q * r'),
                      ← Nat.mul_assoc 19 q r', Nat.mul_comm 19 q, Nat.mul_assoc q 19 r',
                      ← Nat.mul_assoc 1054 q (19 * r')]
              _ < 1054 * q * (12 * (kappa_trackX r' + 1) * (2 * kappa_trackX r' + 64)) :=
                  Nat.mul_lt_mul_of_pos_left hkf (by omega)
              _ ≤ 1054 * q * (24 * (kappa_trackX r' + 17) ^ 2) :=
                  Nat.mul_le_mul_left (1054 * q) h24
              _ = 25296 * q * (kappa_trackX r' + 17) ^ 2 := by
                  rw [← Nat.mul_assoc, Nat.mul_assoc 1054 q 24, Nat.mul_comm q 24, ← Nat.mul_assoc 1054 24 q,
                      show (1054 * 24 : Nat) = 25296 by decide]
          have hq_cmp : 25296 * q * (kappa_trackX r' + 17) ^ 2 ≤ 12635 * (q * kappa_trackX r' + 134) ^ 2 := by
            by_cases hq2 : q = 2
            · subst hq2; exact quad_small_q2_w20 (kappa_trackX r') hkap_le600
            · exact quad_small_q3_w20 q (kappa_trackX r') (by omega) hq_le8
          have hy_sq_lt : (y + 134) ^ 2 < (q * kappa_trackX r' + 134) ^ 2 := by omega
          apply Classical.byContradiction
          intro hgt
          have hle : q * kappa_trackX r' + 134 ≤ y + 134 := by omega
          have hpow : (q * kappa_trackX r' + 134) ^ 2 ≤ (y + 134) ^ 2 := by
            rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hle hle
          omega
  change K_trackX (q * r') + 1 ≤ q * kappa_trackX r'
  rw [K_trackX]
  split
  · rename_i hlt
    have h1 := hfarey_qr (q * r') hlt rfl
    have h2 : Nat.max 10 (Nat.max (K_Farey (q * r')) (K_closed_mono (q * r'))) + 1 ≤ q * kappa_trackX r' ↔
        Nat.max 10 (Nat.max (K_Farey (q * r')) (K_closed_mono (q * r'))) ≤ q * kappa_trackX r' - 1 := by omega
    rw [h2, Nat.max_le, Nat.max_le]
    omega
  · have h2 : Nat.max 10 (K_closed_mono (q * r')) + 1 ≤ q * kappa_trackX r' ↔
        Nat.max 10 (K_closed_mono (q * r')) ≤ q * kappa_trackX r' - 1 := by omega
    rw [h2, Nat.max_le]
    omega

theorem farey_k_le_exclusion
    (k p r' x0 : Nat) (hr' : 1 ≤ r') (hr'p : r' < p) (hlt2r : p < 2 * r')
    (hcyc : iterT p x0 = x0) (hodd : oddCount p x0 = r')
    (hprim : ∀ i j, i < j → j < p → iterT i x0 ≠ iterT j x0)
    (hmin : ∀ j < p, 2 ≤ iterT j x0)
    (hnb : InSwapNeighborhood k p r' (parityWord p x0))
    (hr_lt : r' < 623217985)
    (hfarey : 12 * (k + 1) * (2 * k + 64) ≤ 19 * r') : False := by
  have hceil := neighborhood_tier1_farey_ceiling k p r' x0 hr' hr'p hlt2r hcyc hodd hprim hmin hnb hr_lt
  have h3lt2 : 3 ^ r' < 2 ^ p := hodd ▸ cycle_growth_bound hcyc (hodd ▸ hr')
  have h1912 : 2 ^ 19 < 3 ^ 12 := by decide
  have hpow_l : (2 ^ 19) ^ r' < (3 ^ 12) ^ r' := nat_pow_lt_pow_left_clean h1912 hr'
  have hpow_r : (3 ^ r') ^ 12 < (2 ^ p) ^ 12 := nat_pow_lt_pow_left_clean h3lt2 (by decide)
  have hmul_eq : (3 ^ 12) ^ r' = (3 ^ r') ^ 12 := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
  have h2lt : 2 ^ (19 * r') < 2 ^ (12 * p) := by
    rw [Nat.pow_mul 2 19 r', Nat.mul_comm 12 p, Nat.pow_mul 2 p 12]
    exact Nat.lt_trans hpow_l (hmul_eq ▸ hpow_r)
  have hexp : 19 * r' < 12 * p := by
    apply Classical.byContradiction
    intro hge
    have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 12 * p ≤ 19 * r')
    omega
  have h12p : 12 * p ≤ 12 * ((k + 1) * (2 * k + 64)) := Nat.mul_le_mul_left 12 hceil
  rw [← Nat.mul_assoc] at h12p
  omega

set_option exponentiation.threshold 2000 in
theorem rhin_closed_mono_primitive
    (hlog : Log23IrrationalityMeasure 14 458)
    (k p r' x0 : Nat) (hr' : 1 ≤ r') (hr'p : r' < p) (hlt2r : p < 2 * r')
    (hcyc : iterT p x0 = x0) (hodd : oddCount p x0 = r')
    (hprim : ∀ i j, i < j → j < p → iterT i x0 ≠ iterT j x0)
    (hmin : ∀ j < p, 2 ≤ iterT j x0)
    (hnb : InSwapNeighborhood k p r' (parityWord p x0))
    (hle : k ≤ K_closed_mono r') : False := by
  by_cases hlt15 : r' < 2 ^ 15
  · unfold K_closed_mono at hle
    simp only [hlt15, ↓reduceIte] at hle
    have hk0 : k = 0 := by omega
    subst hk0
    exact theorem_T3_unconditional_below 0 p r' x0 (by decide) hr' hr'p hcyc hodd hmin hnb
      (Or.inr (Nat.lt_trans hlt15 (by decide)))
  · have hr15 : 2 ^ 15 ≤ r' := by omega
    let m := bitLen r'
    have hm16 : 16 ≤ m := by
      have := (bitLen_spec r').2 (by omega)
      apply Classical.byContradiction
      intro hlt
      have hpow : 2 ^ bitLen r' ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hm15 : 15 ≤ m := by omega
    have h_env : (k + 1) * (k + 28 + 15 * m) + ((m - 15) * k + (64 * m ^ 2 + 97 * m + 21)) =
        (k + 7 + 8 * m) ^ 2 := by
      have h1 : (k + 1) * (k + 28 + 15 * m) = k ^ 2 + 29 * k + 15 * (m * k) + 15 * m + 28 := by
        rw [show k + 28 + 15 * m = k + (28 + 15 * m) by omega, nat_quad_11 1 (28 + 15 * m) k]
        have h1a : (1 + (28 + 15 * m)) * k = 29 * k + 15 * (m * k) := by
          rw [show 1 + (28 + 15 * m) = 29 + 15 * m by omega, Nat.add_mul, Nat.mul_assoc]
        omega
      have h2 : (k + 7 + 8 * m) ^ 2 = k ^ 2 + 14 * k + 16 * (m * k) + 64 * m ^ 2 + 112 * m + 49 := by
        rw [show k + 7 + 8 * m = k + (7 + 8 * m) by omega, nat_sq_plus k (7 + 8 * m)]
        have h2a : 2 * (7 + 8 * m) * k = 14 * k + 16 * (m * k) := by
          rw [Nat.mul_add, Nat.add_mul]
          have : 2 * (8 * m) * k = 16 * (m * k) := by ac_rfl
          omega
        have h2b : (7 + 8 * m) * (7 + 8 * m) = 64 * m ^ 2 + 112 * m + 49 := by
          rw [← Nat.pow_two, show 7 + 8 * m = 8 * m + 7 by omega, nat_lin_sq_plus 8 m 7]
        rw [h2a, h2b]
        omega
      have hm_eq : (m - 15) * k + 15 * k = m * k := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hm15]
      omega
    have h_dyad : 665 * (k + 7 + 8 * m) ^ 2 ≤ 1054 * r' :=
      K_closed_mono_dyad_bound hr15 hle
    have h665_le : 665 * ((k + 1) * (k + 28 + 15 * m)) ≤ 1054 * r' := by
      have hle_env : (k + 1) * (k + 28 + 15 * m) ≤ (k + 7 + 8 * m) ^ 2 := by
        rw [← h_env]; exact Nat.le_add_right _ _
      exact Nat.le_trans (Nat.mul_le_mul_left 665 hle_env) h_dyad
    have h_pow : 2 ^ ((k + 1) * (k + 28 + 15 * m)) ≤ 3 ^ r' := by
      have h1054 : 2 ^ 1054 < 3 ^ 665 := pow2_1054_lt_pow3_665
      have h1 : (2 ^ ((k + 1) * (k + 28 + 15 * m))) ^ 665 ≤ 2 ^ (1054 * r') := by
        rw [← Nat.pow_mul, Nat.mul_comm]
        exact Nat.pow_le_pow_right (by decide) h665_le
      have h2 : 2 ^ (1054 * r') < (3 ^ r') ^ 665 := by
        rw [Nat.pow_mul 2 1054 r']
        have h3 : (3 ^ 665) ^ r' = (3 ^ r') ^ 665 := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
        rw [← h3]
        exact nat_pow_lt_pow_left_clean h1054 hr'
      have hlt665 : (2 ^ ((k + 1) * (k + 28 + 15 * m))) ^ 665 < (3 ^ r') ^ 665 :=
        Nat.lt_of_le_of_lt h1 h2
      apply Classical.byContradiction
      intro hgt
      have hle' : 3 ^ r' ≤ 2 ^ ((k + 1) * (k + 28 + 15 * m)) := by omega
      have hpow' := Nat.pow_le_pow_left hle' 665
      omega
    have hrhin_r : 2 ^ k * (458 * 2 ^ (k + 18) * r' ^ 15) ^ (k + 1) ≤ 3 ^ (r' + k + 1) := by
      have hbnd := (bitLen_spec r').2 hr'
      have hr_lt_2m : r' < 2 ^ m := hbnd.2
      have hr_pow : r' ^ 15 ≤ (2 ^ m) ^ 15 := Nat.pow_le_pow_left (Nat.le_of_lt hr_lt_2m) 15
      have h458 : 458 ≤ 2 ^ 9 := by decide
      have hbase : 458 * 2 ^ (k + 18) * r' ^ 15 ≤ 2 ^ (k + 27 + 15 * m) := by
        calc 458 * 2 ^ (k + 18) * r' ^ 15 ≤ 2 ^ 9 * 2 ^ (k + 18) * (2 ^ m) ^ 15 :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ h458) hr_pow
          _ = 2 ^ 9 * 2 ^ (k + 18) * 2 ^ (15 * m) := by rw [← Nat.pow_mul, Nat.mul_comm m 15]
          _ = 2 ^ (k + 27 + 15 * m) := by
              rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      have hpow_k1 : (458 * 2 ^ (k + 18) * r' ^ 15) ^ (k + 1) ≤ (2 ^ (k + 27 + 15 * m)) ^ (k + 1) :=
        Nat.pow_le_pow_left hbase (k + 1)
      have hexp_le : k + (k + 27 + 15 * m) * (k + 1) ≤ (k + 1) * (k + 28 + 15 * m) := by
        have hadd1 : k + 28 + 15 * m = (k + 27 + 15 * m) + 1 := by omega
        rw [Nat.mul_comm (k + 27 + 15 * m) (k + 1), hadd1, Nat.mul_add (k + 1) (k + 27 + 15 * m) 1, Nat.mul_one]
        omega
      have hlhs_le : 2 ^ k * (458 * 2 ^ (k + 18) * r' ^ 15) ^ (k + 1) ≤ 2 ^ ((k + 1) * (k + 28 + 15 * m)) := by
        calc 2 ^ k * (458 * 2 ^ (k + 18) * r' ^ 15) ^ (k + 1)
            ≤ 2 ^ k * (2 ^ (k + 27 + 15 * m)) ^ (k + 1) := Nat.mul_le_mul_left _ hpow_k1
          _ = 2 ^ (k + (k + 27 + 15 * m) * (k + 1)) := by rw [← Nat.pow_mul, ← Nat.pow_add]
          _ ≤ 2 ^ ((k + 1) * (k + 28 + 15 * m)) := Nat.pow_le_pow_right (by decide) hexp_le
      have h3_le : 3 ^ r' ≤ 3 ^ (r' + k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.le_trans hlhs_le (Nat.le_trans h_pow h3_le)
    have hp_ge : 2 * k + 3 ≤ p := by
      have hk2_le : k ^ 2 ≤ 2 * r' := by
        have h1 : k ≤ k + 7 + 8 * m := by omega
        have h2 : k ^ 2 ≤ (k + 7 + 8 * m) ^ 2 := by
          rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul h1 h1
        have h3 : 665 * k ^ 2 ≤ 1054 * r' := Nat.le_trans (Nat.mul_le_mul_left 665 h2) h_dyad
        omega
      have h3lt2 : 3 ^ r' < 2 ^ p := hodd ▸ cycle_growth_bound hcyc (hodd ▸ hr')
      have h89 : 2 ^ (3 * r') < 2 ^ (2 * p) := by
        have h1 : 2 ^ (3 * r') = 8 ^ r' := by rw [Nat.pow_mul]
        have h2 : 8 ^ r' < 9 ^ r' := nat_pow_lt_pow_left_clean (by decide) hr'
        have h3 : 9 ^ r' = (3 ^ r') ^ 2 := by
          rw [show (9 : Nat) = 3 ^ 2 by decide, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
        have h4 : (3 ^ r') ^ 2 < (2 ^ p) ^ 2 := nat_pow_lt_pow_left_clean h3lt2 (by decide)
        have h5 : (2 ^ p) ^ 2 = 2 ^ (2 * p) := by rw [← Nat.pow_mul, Nat.mul_comm]
        omega
      have h3r_lt_2p : 3 * r' < 2 * p := by
        apply Classical.byContradiction
        intro hge
        have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 * p ≤ 3 * r')
        omega
      have hr8 : 8 ≤ r' := by
        have : 8 ≤ 2 ^ 15 := by decide
        omega
      have h32 : 32 * r' ≤ (3 * r' - 6) ^ 2 := by
        have h9 : 72 * r' ≤ 9 * r' ^ 2 := by
          have h8r : 8 * r' ≤ r' ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right r' hr8
          omega
        have h6 : 6 ≤ 3 * r' := by omega
        have heq : 3 * r' = (3 * r' - 6) + 6 := by omega
        have hsq1 : (3 * r') ^ 2 = 9 * r' ^ 2 := by rw [nat_mul_sq]
        have hsq2 : ((3 * r' - 6) + 6) ^ 2 = (3 * r' - 6) ^ 2 + 12 * (3 * r' - 6) + 36 := by
          rw [nat_sq_plus (3 * r' - 6) 6]
        have hsq3 : (3 * r') ^ 2 = ((3 * r' - 6) + 6) ^ 2 := congrArg (· ^ 2) heq
        omega
      have h4k_le : 4 * k ≤ 3 * r' - 6 := by
        have h16 : (4 * k) ^ 2 = 16 * k ^ 2 := by rw [nat_mul_sq]
        apply Classical.byContradiction
        intro hgt
        have hlt1 : 3 * r' - 6 < 4 * k := by omega
        have hlt' : (3 * r' - 6) ^ 2 < (4 * k) ^ 2 := by
          rw [Nat.pow_two, Nat.pow_two]
          exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega))
            (Nat.mul_lt_mul_of_pos_right hlt1 (by omega))
        omega
      have h4k6 : 4 * k + 6 ≤ 3 * r' := by
        have : 6 ≤ 3 * r' := by omega
        omega
      omega
    exact neighborhood_subcase_2ab_rhin_impossible k p r' x0 hlog hr' hr'p hlt2r hcyc hodd hprim hnb
      hp_ge hrhin_r


private theorem iterT_add_w20 (a b n : Nat) : iterT (a + b) n = iterT b (iterT a n) := by
  induction a generalizing n with
  | zero => simp [iterT]
  | succ a ih => rw [Nat.succ_add, iterT, iterT, ih]

private theorem oddCount_add_w20 (a b n : Nat) :
    oddCount (a + b) n = oddCount a n + oddCount b (iterT a n) := by
  induction b with
  | zero => simp [oddCount]
  | succ b ih =>
    rw [← Nat.add_assoc, oddCount, oddCount, ih, Nat.add_assoc]
    congr 1
    unfold parity
    rw [← iterT_add_w20]

private theorem iterT_mod_cyc_w20 {k n : Nat} (_hk : 1 ≤ k) (hcyc : iterT k n = n) :
    ∀ t : Nat, iterT t n = iterT (t % k) n := by
  intro t
  have hq : ∀ q : Nat, iterT (q * k) n = n := by
    intro q
    induction q with
    | zero => simp [iterT]
    | succ q ih => rw [Nat.succ_mul, iterT_add_w20, ih, hcyc]
  have ht : t = (t / k) * k + t % k := by
    have := Nat.div_add_mod t k; rw [Nat.mul_comm] at this; exact this.symm
  conv => lhs; rw [ht, iterT_add_w20, hq]

private def minWhereAux_w20 (P : Nat → Bool) (lo : Nat) : Nat → Option Nat
  | 0 => none
  | len + 1 => if P lo then some lo else minWhereAux_w20 P (lo + 1) len

private theorem minWhereAux_spec_w20 (P : Nat → Bool) :
    ∀ (len lo : Nat),
      (∀ m : Nat, minWhereAux_w20 P lo len = some m →
        lo ≤ m ∧ m < lo + len ∧ P m = true ∧ ∀ m', lo ≤ m' → m' < m → P m' = false) ∧
      (minWhereAux_w20 P lo len = none → ∀ m, lo ≤ m → m < lo + len → P m = false) := by
  intro len
  induction len with
  | zero =>
    intro lo
    simp [minWhereAux_w20]; omega
  | succ len ih =>
    intro lo
    unfold minWhereAux_w20
    by_cases hp : P lo = true
    · simp only [hp, ↓reduceIte]
      constructor
      · intro m hm
        injection hm with hmlo
        subst hmlo
        exact ⟨Nat.le_refl _, by omega, hp, fun m' h1 h2 => by omega⟩
      · intro hnone; simp at hnone
    · have hp_f : P lo = false := by cases h : P lo <;> simp_all
      simp only [hp_f, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨ih1, ih2⟩ := ih (lo + 1)
      constructor
      · intro m hm
        obtain ⟨h1, h2, h3, h4⟩ := ih1 m hm
        refine ⟨by omega, by omega, h3, fun m' hm'1 hm'2 => ?_⟩
        by_cases heq : m' = lo
        · subst heq; exact hp_f
        · exact h4 m' (by omega) hm'2
      · intro hnone m hm1 hm2
        by_cases heq : m = lo
        · subst heq; exact hp_f
        · exact ih2 hnone m (by omega) (by omega)

private theorem l1DistNat_symm_w20 (xs ys : List Nat) : l1DistNat xs ys = l1DistNat ys xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [l1DistNat]
  | cons a as ih =>
    cases ys with
    | nil => simp [l1DistNat]
    | cons b bs =>
      simp only [l1DistNat, ih]
      have h1 : (if a ≤ b then b - a else a - b) = (if b ≤ a then a - b else b - a) := by
        by_cases h : a ≤ b <;> by_cases h' : b ≤ a <;> simp [h, h'] <;> omega
      rw [h1]

private theorem oneIndices_strictMono_aux_w20 (off : Nat) (d : List Bool) :
    (oneIndicesAux off d).Pairwise (· < ·) ∧ ∀ x ∈ oneIndicesAux off d, off ≤ x := by
  induction d generalizing off with
  | nil => simp [oneIndicesAux]
  | cons b rest ih =>
    obtain ⟨hpw, hge⟩ := ih (off + 1)
    cases b with
    | false =>
      refine ⟨hpw, fun x hx => Nat.le_trans (Nat.le_succ off) (hge x hx)⟩
    | true =>
      simp only [oneIndicesAux, List.pairwise_cons]
      refine ⟨⟨fun y hy => Nat.lt_of_lt_of_le (Nat.lt_succ_self off) (hge y hy), hpw⟩, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_succ off) (hge x hx')

private theorem oneIndices_mem_lt_length_w20 (off : Nat) (d : List Bool) :
    ∀ x ∈ oneIndicesAux off d, x < off + d.length := by
  induction d generalizing off with
  | nil => simp [oneIndicesAux]
  | cons b rest ih =>
    intro x hx
    cases b with
    | false =>
      have := ih (off + 1) x hx
      simp only [List.length_cons]; omega
    | true =>
      rcases List.mem_cons.mp hx with rfl | hx'
      · simp only [List.length_cons]; omega
      · have := ih (off + 1) x hx'
        simp only [List.length_cons]; omega

private theorem oneIndices_append_add_w20 (off : Nat) (d1 d2 : List Bool) :
    oneIndicesAux off (d1 ++ d2) = oneIndicesAux off d1 ++ oneIndicesAux (off + d1.length) d2 := by
  induction d1 generalizing off with
  | nil => simp [oneIndicesAux]
  | cons b rest ih =>
    cases b with
    | false =>
      change oneIndicesAux (off + 1) (rest ++ d2) =
        oneIndicesAux (off + 1) rest ++ oneIndicesAux (off + (rest.length + 1)) d2
      rw [ih (off + 1), Nat.add_assoc, Nat.add_comm 1 rest.length]
    | true =>
      change off :: oneIndicesAux (off + 1) (rest ++ d2) =
        off :: oneIndicesAux (off + 1) rest ++ oneIndicesAux (off + (rest.length + 1)) d2
      rw [List.cons_append, ih (off + 1), Nat.add_assoc, Nat.add_comm 1 rest.length]

private theorem oneIndicesAux_eq_map_w20 (off : Nat) (d : List Bool) :
    oneIndicesAux off d = (oneIndices d).map (· + off) := by
  induction d generalizing off with
  | nil => simp [oneIndicesAux, oneIndices]
  | cons b rest ih =>
    cases b with
    | false =>
      change oneIndicesAux (off + 1) rest = (oneIndicesAux 1 rest).map (· + off)
      rw [ih (off + 1), ih 1, List.map_map]
      apply List.map_congr_left
      intro x _; simp; omega
    | true =>
      change off :: oneIndicesAux (off + 1) rest = (0 :: oneIndicesAux 1 rest).map (· + off)
      rw [List.map_cons, Nat.zero_add, ih (off + 1), ih 1, List.map_map]
      congr 1
      apply List.map_congr_left
      intro x _; simp; omega

private theorem getElem_oneIndices_spec_w20 (u : List Bool) (p : Nat) (hp : p < (oneIndices u).length) :
    u[(oneIndices u)[p]]'(by
      have := oneIndices_mem_lt_length_w20 0 u (oneIndices u)[p] (List.getElem_mem hp)
      omega) = true := by
  have hgen : ∀ (off : Nat) (w : List Bool) (p : Nat) (hp : p < (oneIndicesAux off w).length),
      w[(oneIndicesAux off w)[p] - off]'(by
        have hmem := List.getElem_mem hp
        have hge := (oneIndices_strictMono_aux_w20 off w).2 _ hmem
        have hlt := oneIndices_mem_lt_length_w20 off w _ hmem
        omega) = true := by
    intro off w
    induction w generalizing off with
    | nil => intro p hp; simp [oneIndicesAux] at hp
    | cons b rest ih =>
      intro p hp
      cases b with
      | false =>
        simp only [oneIndicesAux] at hp ⊢
        have hge := (oneIndices_strictMono_aux_w20 (off + 1) rest).2 _ (List.getElem_mem hp)
        have hsub : (oneIndicesAux (off + 1) rest)[p] - off =
            ((oneIndicesAux (off + 1) rest)[p] - (off + 1)) + 1 := by omega
        have := ih (off + 1) p hp
        simp only [hsub, List.getElem_cons_succ]
        exact this
      | true =>
        cases p with
        | zero =>
          simp only [oneIndicesAux, List.getElem_cons_zero, Nat.sub_self, List.getElem_cons_zero]
        | succ p' =>
          simp only [oneIndicesAux, List.length_cons] at hp
          simp only [oneIndicesAux, List.getElem_cons_succ]
          have hge := (oneIndices_strictMono_aux_w20 (off + 1) rest).2 _ (List.getElem_mem (by omega : p' < (oneIndicesAux (off + 1) rest).length))
          have hsub : (oneIndicesAux (off + 1) rest)[p'] - off =
              ((oneIndicesAux (off + 1) rest)[p'] - (off + 1)) + 1 := by omega
          simp only [hsub, List.getElem_cons_succ]
          exact ih (off + 1) p' (by omega)
  simpa [oneIndices] using hgen 0 u p hp

private theorem oneIndices_take_count_eq_w20 (u : List Bool) (p : Nat) (hp : p < (oneIndices u).length) :
    ones (u.take (oneIndices u)[p]) = p ∧
    (u.take (oneIndices u)[p]).length = (oneIndices u)[p] := by
  have hgen : ∀ (off : Nat) (w : List Bool) (p : Nat) (hp : p < (oneIndicesAux off w).length),
      ones (w.take ((oneIndicesAux off w)[p] - off)) = p ∧
      (w.take ((oneIndicesAux off w)[p] - off)).length = (oneIndicesAux off w)[p] - off := by
    intro off w
    induction w generalizing off with
    | nil => intro p hp; simp [oneIndicesAux] at hp
    | cons b rest ih =>
      intro p hp
      cases b with
      | false =>
        simp only [oneIndicesAux] at hp ⊢
        have hge := (oneIndices_strictMono_aux_w20 (off + 1) rest).2 _ (List.getElem_mem hp)
        have hsub : (oneIndicesAux (off + 1) rest)[p] - off =
            ((oneIndicesAux (off + 1) rest)[p] - (off + 1)) + 1 := by omega
        have hih := ih (off + 1) p hp
        rw [hsub, List.take_succ_cons, ones, List.length_cons]
        exact ⟨hih.1, by omega⟩
      | true =>
        cases p with
        | zero => simp [oneIndicesAux, ones]
        | succ p' =>
          simp only [oneIndicesAux, List.length_cons] at hp
          simp only [oneIndicesAux, List.getElem_cons_succ]
          have hge := (oneIndices_strictMono_aux_w20 (off + 1) rest).2 _ (List.getElem_mem (by omega : p' < (oneIndicesAux (off + 1) rest).length))
          have hsub : (oneIndicesAux (off + 1) rest)[p'] - off =
              ((oneIndicesAux (off + 1) rest)[p'] - (off + 1)) + 1 := by omega
          have hih := ih (off + 1) p' (by omega)
          rw [hsub, List.take_succ_cons, ones, List.length_cons]
          exact ⟨by omega, by omega⟩
  simpa [oneIndices] using hgen 0 u p hp

private theorem intAbs_add_le_w20 (a b : Int) : Int.natAbs (a + b) ≤ Int.natAbs a + Int.natAbs b := by
  omega

private def phiAddAt_w20 (N pos : Nat) (delta : Int) (phi : Nat → Int) : Nat → Int :=
  fun e => if e % N = pos % N then phi e + delta else phi e

private def sumAbsNat_w20 (p : Nat) (phi : Nat → Int) : Nat :=
  match p with
  | 0 => 0
  | p' + 1 => sumAbsNat_w20 p' phi + Int.natAbs (phi p')

private theorem sumAbsNat_phiAddAt_le_w20 (N pos : Nat) (delta : Int) (phi : Nat → Int)
    (hpos : pos < N) :
    sumAbsNat_w20 N (phiAddAt_w20 N pos delta phi) ≤ sumAbsNat_w20 N phi + Int.natAbs delta := by
  have hgen : ∀ n : Nat, n ≤ N →
      sumAbsNat_w20 n (phiAddAt_w20 N pos delta phi) ≤
        sumAbsNat_w20 n phi + (if pos < n then Int.natAbs delta else 0) := by
    intro n hn
    induction n with
    | zero => simp [sumAbsNat_w20]
    | succ m ih =>
      have ihm := ih (by omega)
      simp only [sumAbsNat_w20]
      by_cases hm : m = pos
      · subst m
        have hfalse : ¬ pos < pos := by omega
        have htrue : pos < pos + 1 := Nat.lt_succ_self pos
        simp only [hfalse, htrue, ↓reduceIte, Nat.add_zero] at ihm ⊢
        simp only [phiAddAt_w20, ↓reduceIte]
        have hab := intAbs_add_le_w20 (phi pos) delta
        omega
      · have hmod : m % N ≠ pos % N := by
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hpos]
          exact hm
        have hlt_eq : (pos < m + 1) ↔ (pos < m) := by omega
        simp only [phiAddAt_w20, hmod, ↓reduceIte]
        by_cases h1 : pos < m
        · have h2 : pos < m + 1 := hlt_eq.mpr h1
          simp only [h1, h2, ↓reduceIte] at ihm ⊢; omega
        · have h2 : ¬ pos < m + 1 := fun h => h1 (hlt_eq.mp h)
          simp only [h1, h2, ↓reduceIte, Nat.add_zero] at ihm ⊢; omega
  have hN := hgen N (Nat.le_refl N)
  simpa [hpos] using hN

private def boolInt_w20 (b : Bool) : Int := if b then 1 else 0

private theorem cyclicSwapSteps_exists_flow_w20 :
    ∀ (k : Nat) (u v : List Bool),
      CyclicSwapSteps k u v →
      ∃ phi : Nat → Int,
        (∀ e, phi (e + u.length) = phi e) ∧
        (∀ e, phi ((e + 1) % u.length) - phi (e % u.length) =
          boolInt_w20 (u[(e + 1) % u.length]!) - boolInt_w20 (v[(e + 1) % u.length]!)) ∧
        sumAbsNat_w20 u.length phi ≤ k := by
  intro k u v hsteps
  induction hsteps with
  | refl u =>
    refine ⟨fun _ => 0, fun _ => rfl, fun e => by simp, ?_⟩
    have h0 : ∀ n, sumAbsNat_w20 n (fun _ => (0 : Int)) = 0 := by
      intro n; induction n with | zero => rfl | succ n ih => simp [sumAbsNat_w20, ih]
    rw [h0]
    exact Nat.le_refl 0
  | @step k' a b c hab hbc ih =>
    obtain ⟨phi, hper, hcons, hsum⟩ := ih
    have hlen_ab : a.length = b.length := hab.length_eq
    have hb2 : 2 ≤ b.length := by
      cases hab <;> simp [List.length_append] <;> omega
    have hN_pos : 0 < b.length := by omega
    have hstep_flow : ∀ (pos : Nat) (delta : Int), pos < b.length → Int.natAbs delta = 1 →
        (∀ e,
          boolInt_w20 (a[(e + 1) % b.length]!) - boolInt_w20 (b[(e + 1) % b.length]!) =
            (if (e + 1) % b.length = pos then delta else 0) -
              (if e % b.length = pos then delta else 0)) →
        ∃ phi' : Nat → Int,
          (∀ e, phi' (e + a.length) = phi' e) ∧
          (∀ e, phi' ((e + 1) % a.length) - phi' (e % a.length) =
            boolInt_w20 (a[(e + 1) % a.length]!) - boolInt_w20 (c[(e + 1) % a.length]!)) ∧
          sumAbsNat_w20 a.length phi' ≤ k' + 1 := by
      intro pos delta hpos hdelta hdiff
      let phi' := phiAddAt_w20 b.length pos delta phi
      refine ⟨phi', ?_, ?_, ?_⟩
      · intro e
        rw [hlen_ab]
        simp only [phi', phiAddAt_w20, Nat.add_mod_right]
        rw [hper e]
      · intro e
        rw [hlen_ab]
        have hd := hdiff e
        have hc := hcons e
        simp only [phi', phiAddAt_w20, Nat.mod_mod, Nat.mod_eq_of_lt hpos]
        have h_not_both : ¬ ((e + 1) % b.length = pos ∧ e % b.length = pos) := by
          rintro ⟨h1, h2⟩
          have h1' : (e % b.length + 1 % b.length) % b.length = pos := by
            rw [← Nat.add_mod]; exact h1
          rw [h2, Nat.mod_eq_of_lt (by omega : 1 < b.length)] at h1'
          by_cases hp1 : pos + 1 < b.length
          · rw [Nat.mod_eq_of_lt hp1] at h1'; omega
          · have : pos + 1 = b.length := by omega
            rw [this, Nat.mod_self] at h1'; omega
        by_cases h1 : (e + 1) % b.length = pos
        · have h2 : e % b.length ≠ pos := fun h2 => h_not_both ⟨h1, h2⟩
          simp only [h1, h2, ↓reduceIte] at hd hc ⊢
          omega
        · by_cases h2 : e % b.length = pos
          · simp only [h1, h2, ↓reduceIte] at hd hc ⊢
            omega
          · simp only [h1, h2, ↓reduceIte] at hd hc ⊢
            omega
      · rw [hlen_ab]
        have hle := sumAbsNat_phiAddAt_le_w20 b.length pos delta phi hpos
        dsimp [phi']
        omega
    have hget_int : ∀ (x y : Bool) (d1 d2 : List Bool) (t : Nat),
        t < (d1 ++ [x, y] ++ d2).length →
        (t < d1.length → (d1 ++ [x, y] ++ d2)[t]! = d1[t]!) ∧
        (t = d1.length → (d1 ++ [x, y] ++ d2)[t]! = x) ∧
        (t = d1.length + 1 → (d1 ++ [x, y] ++ d2)[t]! = y) ∧
        (d1.length + 2 ≤ t → (d1 ++ [x, y] ++ d2)[t]! = d2[t - (d1.length + 2)]!) := by
      intro x y d1 d2 t ht
      have hlen_assoc : (d1 ++ ([x, y] ++ d2)).length = (d1 ++ [x, y] ++ d2).length := by
        simp [List.length_append]
      refine ⟨fun hlt => ?_, fun heq0 => ?_, fun heq1 => ?_, fun hge => ?_⟩
      · conv => lhs; rw [List.append_assoc]
        rw [getElem!_pos (d1 ++ ([x, y] ++ d2)) t (hlen_assoc ▸ ht),
            List.getElem_append_left hlt, getElem!_pos d1 t hlt]
      · subst heq0
        conv => lhs; rw [List.append_assoc]
        rw [getElem!_pos (d1 ++ ([x, y] ++ d2)) d1.length (hlen_assoc ▸ ht),
            List.getElem_append_right (Nat.le_refl _)]
        simp
      · subst heq1
        conv => lhs; rw [List.append_assoc]
        rw [getElem!_pos (d1 ++ ([x, y] ++ d2)) (d1.length + 1) (hlen_assoc ▸ ht),
            List.getElem_append_right (by omega)]
        simp [show d1.length + 1 - d1.length = 1 by omega]
      · have ht2 : t - (d1.length + 2) < d2.length := by
          simp only [List.length_append, List.length_cons, List.length_nil] at ht; omega
        conv => lhs; rw [List.append_assoc]
        rw [getElem!_pos (d1 ++ ([x, y] ++ d2)) t (hlen_assoc ▸ ht),
            List.getElem_append_right (by omega)]
        have hsub : 2 ≤ t - d1.length := by omega
        rw [List.getElem_append_right hsub, getElem!_pos d2 _ ht2]
        congr 1
    have hget_wrap : ∀ (x y : Bool) (w : List Bool) (t : Nat),
        t < ([x] ++ w ++ [y]).length →
        (t = 0 → ([x] ++ w ++ [y])[t]! = x) ∧
        (t = w.length + 1 → ([x] ++ w ++ [y])[t]! = y) ∧
        (t ≠ 0 → t ≠ w.length + 1 → ([x] ++ w ++ [y])[t]! = w[t - 1]!) := by
      intro x y w t ht
      refine ⟨fun h0 => ?_, fun hp => ?_, fun hnz hnp => ?_⟩
      · subst h0; simp
      · subst hp
        rw [getElem!_pos ([x] ++ w ++ [y]) (w.length + 1) ht]
        rw [List.getElem_append_right (by simp)]
        simp
      · have htw : t - 1 < w.length := by
          simp only [List.length_append, List.length_cons, List.length_nil] at ht; omega
        have hlen_a : ([x] ++ (w ++ [y])).length = ([x] ++ w ++ [y]).length := by simp [List.length_append]
        conv => lhs; rw [List.append_assoc]
        rw [getElem!_pos ([x] ++ (w ++ [y])) t (hlen_a ▸ ht),
            List.getElem_append_right (by simp; omega),
            List.getElem_append_left (by simp; omega), getElem!_pos w _ htw]
        congr 1
    cases hab with
    | interior_10 d1 d2 =>
      refine hstep_flow d1.length 1 (by simp [List.length_append]) rfl ?_
      intro e
      have hN_eq : (d1 ++ [false, true] ++ d2).length = d1.length + 2 + d2.length := by
        simp [List.length_append]; omega
      have hpos1 : d1.length + 1 < (d1 ++ [false, true] ++ d2).length := by omega
      have hmod_iff : ∀ t, t % (d1 ++ [false, true] ++ d2).length = d1.length →
          (t + 1) % (d1 ++ [false, true] ++ d2).length = d1.length + 1 := by
        intro t ht
        rw [Nat.add_mod, ht, Nat.mod_eq_of_lt (by omega : 1 < (d1 ++ [false, true] ++ d2).length),
            Nat.mod_eq_of_lt hpos1]
      have hmod_ne : ∀ t, (t + 1) % (d1 ++ [false, true] ++ d2).length = d1.length →
          t % (d1 ++ [false, true] ++ d2).length ≠ d1.length := by
        intro t h1 h0; have := hmod_iff t h0; omega
      by_cases h1 : (e + 1) % (d1 ++ [false, true] ++ d2).length = d1.length
      · have h0 : e % (d1 ++ [false, true] ++ d2).length ≠ d1.length := hmod_ne e h1
        simp only [h1, h0, ↓reduceIte, Nat.sub_zero]
        have ha := (hget_int true false d1 d2 d1.length (by simp [List.length_append])).2.1 rfl
        have hb := (hget_int false true d1 d2 d1.length (by simp [List.length_append])).2.1 rfl
        simp only [ha, hb, boolInt_w20]; decide
      · by_cases h0 : e % (d1 ++ [false, true] ++ d2).length = d1.length
        · have h1_eq := hmod_iff e h0
          have hne_s : d1.length + 1 ≠ d1.length := by omega
          simp only [h1, h0, ↓reduceIte, h1_eq, hne_s]
          have ha := (hget_int true false d1 d2 (d1.length + 1) (by simp [List.length_append])).2.2.1 rfl
          have hb := (hget_int false true d1 d2 (d1.length + 1) (by simp [List.length_append])).2.2.1 rfl
          simp only [ha, hb, boolInt_w20]; decide
        · have h1_ne : (e + 1) % (d1 ++ [false, true] ++ d2).length ≠ d1.length + 1 := by
            intro heq1; apply h0
            have hadd := Nat.add_mod e 1 (d1 ++ [false, true] ++ d2).length
            rw [heq1] at hadd
            have he_lt := Nat.mod_lt e (by omega : 0 < (d1 ++ [false, true] ++ d2).length)
            rw [Nat.mod_eq_of_lt (by omega : 1 < (d1 ++ [false, true] ++ d2).length)] at hadd
            by_cases hltN : e % (d1 ++ [false, true] ++ d2).length + 1 < (d1 ++ [false, true] ++ d2).length
            · rw [Nat.mod_eq_of_lt hltN] at hadd; omega
            · have hwrap : e % (d1 ++ [false, true] ++ d2).length + 1 = (d1 ++ [false, true] ++ d2).length := by omega
              rw [hwrap, Nat.mod_self] at hadd; omega
          simp only [h1, h0, ↓reduceIte, Nat.sub_self]
          let idx := (e + 1) % (d1 ++ [false, true] ++ d2).length
          have hidx_lt : idx < (d1 ++ [false, true] ++ d2).length := Nat.mod_lt _ (by omega)
          have hidx_lta : idx < (d1 ++ [true, false] ++ d2).length := by
            simp [List.length_append] at hidx_lt ⊢; omega
          have ga := hget_int true false d1 d2 idx hidx_lta
          have gb := hget_int false true d1 d2 idx hidx_lt
          by_cases hlt : idx < d1.length
          · rw [ga.1 hlt, gb.1 hlt]; omega
          · have hge : d1.length + 2 ≤ idx := by omega
            rw [ga.2.2.2 hge, gb.2.2.2 hge]; omega
    | interior_01 d1 d2 =>
      refine hstep_flow d1.length (-1) (by simp [List.length_append]) (by decide) ?_
      intro e
      have hN_eq : (d1 ++ [true, false] ++ d2).length = d1.length + 2 + d2.length := by
        simp [List.length_append]; omega
      have hpos1 : d1.length + 1 < (d1 ++ [true, false] ++ d2).length := by omega
      have hmod_iff : ∀ t, t % (d1 ++ [true, false] ++ d2).length = d1.length →
          (t + 1) % (d1 ++ [true, false] ++ d2).length = d1.length + 1 := by
        intro t ht
        rw [Nat.add_mod, ht, Nat.mod_eq_of_lt (by omega : 1 < (d1 ++ [true, false] ++ d2).length),
            Nat.mod_eq_of_lt hpos1]
      have hmod_ne : ∀ t, (t + 1) % (d1 ++ [true, false] ++ d2).length = d1.length →
          t % (d1 ++ [true, false] ++ d2).length ≠ d1.length := by
        intro t h1 h0; have := hmod_iff t h0; omega
      by_cases h1 : (e + 1) % (d1 ++ [true, false] ++ d2).length = d1.length
      · have h0 : e % (d1 ++ [true, false] ++ d2).length ≠ d1.length := hmod_ne e h1
        simp only [h1, h0, ↓reduceIte, Nat.sub_zero]
        have ha := (hget_int false true d1 d2 d1.length (by simp [List.length_append])).2.1 rfl
        have hb := (hget_int true false d1 d2 d1.length (by simp [List.length_append])).2.1 rfl
        simp only [ha, hb, boolInt_w20]; decide
      · by_cases h0 : e % (d1 ++ [true, false] ++ d2).length = d1.length
        · have h1_eq := hmod_iff e h0
          have hne_s : d1.length + 1 ≠ d1.length := by omega
          simp only [h1, h0, ↓reduceIte, h1_eq, hne_s]
          have ha := (hget_int false true d1 d2 (d1.length + 1) (by simp [List.length_append])).2.2.1 rfl
          have hb := (hget_int true false d1 d2 (d1.length + 1) (by simp [List.length_append])).2.2.1 rfl
          simp only [ha, hb, boolInt_w20]; decide
        · have h1_ne : (e + 1) % (d1 ++ [true, false] ++ d2).length ≠ d1.length + 1 := by
            intro heq1; apply h0
            have hadd := Nat.add_mod e 1 (d1 ++ [true, false] ++ d2).length
            rw [heq1] at hadd
            have he_lt := Nat.mod_lt e (by omega : 0 < (d1 ++ [true, false] ++ d2).length)
            rw [Nat.mod_eq_of_lt (by omega : 1 < (d1 ++ [true, false] ++ d2).length)] at hadd
            by_cases hltN : e % (d1 ++ [true, false] ++ d2).length + 1 < (d1 ++ [true, false] ++ d2).length
            · rw [Nat.mod_eq_of_lt hltN] at hadd; omega
            · have hwrap : e % (d1 ++ [true, false] ++ d2).length + 1 = (d1 ++ [true, false] ++ d2).length := by omega
              rw [hwrap, Nat.mod_self] at hadd; omega
          simp only [h1, h0, ↓reduceIte]
          let idx := (e + 1) % (d1 ++ [true, false] ++ d2).length
          have hidx_lt : idx < (d1 ++ [true, false] ++ d2).length := Nat.mod_lt _ (by omega)
          have hidx_lta : idx < (d1 ++ [false, true] ++ d2).length := by
            simp [List.length_append] at hidx_lt ⊢; omega
          have ga := hget_int false true d1 d2 idx hidx_lta
          have gb := hget_int true false d1 d2 idx hidx_lt
          by_cases hlt : idx < d1.length
          · rw [ga.1 hlt, gb.1 hlt]; omega
          · have hge : d1.length + 2 ≤ idx := by omega
            rw [ga.2.2.2 hge, gb.2.2.2 hge]; omega
    | wrap_10 w =>
      refine hstep_flow (w.length + 1) (-1) (by simp [List.length_append]) (by decide) ?_
      intro e
      have hN_eq : ([false] ++ w ++ [true]).length = w.length + 2 := by simp [List.length_append]
      have hmod0 : ∀ t, t % ([false] ++ w ++ [true]).length = w.length + 1 →
          (t + 1) % ([false] ++ w ++ [true]).length = 0 := by
        intro t ht
        rw [Nat.add_mod, ht, hN_eq]
        simp [Nat.mod_eq_of_lt (by omega : 1 < w.length + 2), Nat.mod_self]
      have hmod_last : ∀ t, (t + 1) % ([false] ++ w ++ [true]).length = 0 →
          t % ([false] ++ w ++ [true]).length = w.length + 1 := by
        intro t ht
        have hadd := Nat.add_mod t 1 ([false] ++ w ++ [true]).length
        rw [ht] at hadd
        have ht_lt := Nat.mod_lt t (by omega : 0 < ([false] ++ w ++ [true]).length)
        rw [Nat.mod_eq_of_lt (by omega : 1 < ([false] ++ w ++ [true]).length)] at hadd
        by_cases hltN : t % ([false] ++ w ++ [true]).length + 1 < ([false] ++ w ++ [true]).length
        · rw [Nat.mod_eq_of_lt hltN] at hadd; omega
        · omega
      by_cases h1 : (e + 1) % ([false] ++ w ++ [true]).length = w.length + 1
      · have h0 : e % ([false] ++ w ++ [true]).length ≠ w.length + 1 := by
          intro h0eq; have := hmod0 e h0eq; omega
        simp only [h1, h0, ↓reduceIte]
        have ha := (hget_wrap true false w (w.length + 1) (by simp [List.length_append])).2.1 rfl
        have hb := (hget_wrap false true w (w.length + 1) (by simp [List.length_append])).2.1 rfl
        simp only [ha, hb, boolInt_w20]; decide
      · by_cases h0 : e % ([false] ++ w ++ [true]).length = w.length + 1
        · have hz := hmod0 e h0
          have hne0 : (0 : Nat) ≠ w.length + 1 := by omega
          simp only [h1, h0, ↓reduceIte, hz, hne0]
          have ha := (hget_wrap true false w 0 (by simp [List.length_append])).1 rfl
          have hb := (hget_wrap false true w 0 (by simp [List.length_append])).1 rfl
          simp only [ha, hb, boolInt_w20]; decide
        · have hnz : (e + 1) % ([false] ++ w ++ [true]).length ≠ 0 :=
            fun hz => h0 (hmod_last e hz)
          simp only [h1, h0, ↓reduceIte]
          let idx := (e + 1) % ([false] ++ w ++ [true]).length
          have hidx_lt : idx < ([false] ++ w ++ [true]).length := Nat.mod_lt _ (by omega)
          have hidx_lta : idx < ([true] ++ w ++ [false]).length := by
            simp [List.length_append] at hidx_lt ⊢; omega
          have ga := (hget_wrap true false w idx hidx_lta).2.2 hnz h1
          have gb := (hget_wrap false true w idx hidx_lt).2.2 hnz h1
          rw [ga, gb]; omega
    | wrap_01 w =>
      refine hstep_flow (w.length + 1) 1 (by simp [List.length_append]) rfl ?_
      intro e
      have hN_eq : ([true] ++ w ++ [false]).length = w.length + 2 := by simp [List.length_append]
      have hmod0 : ∀ t, t % ([true] ++ w ++ [false]).length = w.length + 1 →
          (t + 1) % ([true] ++ w ++ [false]).length = 0 := by
        intro t ht
        rw [Nat.add_mod, ht, hN_eq]
        simp [Nat.mod_eq_of_lt (by omega : 1 < w.length + 2), Nat.mod_self]
      have hmod_last : ∀ t, (t + 1) % ([true] ++ w ++ [false]).length = 0 →
          t % ([true] ++ w ++ [false]).length = w.length + 1 := by
        intro t ht
        have hadd := Nat.add_mod t 1 ([true] ++ w ++ [false]).length
        rw [ht] at hadd
        have ht_lt := Nat.mod_lt t (by omega : 0 < ([true] ++ w ++ [false]).length)
        rw [Nat.mod_eq_of_lt (by omega : 1 < ([true] ++ w ++ [false]).length)] at hadd
        by_cases hltN : t % ([true] ++ w ++ [false]).length + 1 < ([true] ++ w ++ [false]).length
        · rw [Nat.mod_eq_of_lt hltN] at hadd; omega
        · omega
      by_cases h1 : (e + 1) % ([true] ++ w ++ [false]).length = w.length + 1
      · have h0 : e % ([true] ++ w ++ [false]).length ≠ w.length + 1 := by
          intro h0eq; have := hmod0 e h0eq; omega
        simp only [h1, h0, ↓reduceIte]
        have ha := (hget_wrap false true w (w.length + 1) (by simp [List.length_append])).2.1 rfl
        have hb := (hget_wrap true false w (w.length + 1) (by simp [List.length_append])).2.1 rfl
        simp only [ha, hb, boolInt_w20]; decide
      · by_cases h0 : e % ([true] ++ w ++ [false]).length = w.length + 1
        · have hz := hmod0 e h0
          have hne0 : (0 : Nat) ≠ w.length + 1 := by omega
          simp only [h1, h0, ↓reduceIte, hz, hne0]
          have ha := (hget_wrap false true w 0 (by simp [List.length_append])).1 rfl
          have hb := (hget_wrap true false w 0 (by simp [List.length_append])).1 rfl
          simp only [ha, hb, boolInt_w20]; decide
        · have hnz : (e + 1) % ([true] ++ w ++ [false]).length ≠ 0 :=
            fun hz => h0 (hmod_last e hz)
          simp only [h1, h0, ↓reduceIte]
          let idx := (e + 1) % ([true] ++ w ++ [false]).length
          have hidx_lt : idx < ([true] ++ w ++ [false]).length := Nat.mod_lt _ (by omega)
          have hidx_lta : idx < ([false] ++ w ++ [true]).length := by
            simp [List.length_append] at hidx_lt ⊢; omega
          have ga := (hget_wrap false true w idx hidx_lta).2.2 hnz h1
          have gb := (hget_wrap true false w idx hidx_lt).2.2 hnz h1
          rw [ga, gb]; omega

private theorem repeatWord_getElem_w20 (q : Nat) (w : List Bool) (j : Nat) (_hw : 0 < w.length)
    (hj : j < (repeatWord q w).length) :
    (repeatWord q w)[j]! = w[j % w.length]! := by
  induction q generalizing j with
  | zero => simp [repeatWord] at hj
  | succ q ih =>
    simp only [repeatWord] at hj ⊢
    by_cases hjw : j < w.length
    · have hj_mod : j % w.length = j := Nat.mod_eq_of_lt hjw
      rw [hj_mod, getElem!_pos (w ++ repeatWord q w) j hj, List.getElem_append_left hjw, getElem!_pos w j hjw]
    · have hj_ge : w.length ≤ j := by omega
      have hlen_rem : j - w.length < (repeatWord q w).length := by
        simp [List.length_append] at hj; omega
      have hsub_mod : (j - w.length) % w.length = j % w.length := by
        have : j = (j - w.length) + 1 * w.length := by omega
        conv => rhs; arg 1; rw [this]
        rw [Nat.add_mul_mod_self_right]
      rw [getElem!_pos (w ++ repeatWord q w) j hj, List.getElem_append_right hj_ge,
          ← getElem!_pos (repeatWord q w) (j - w.length) hlen_rem,
          ih (j - w.length) hlen_rem, hsub_mod]

private theorem sumAbsNat_period_le_w20 (p q : Nat) (phi : Nat → Int)
    (hper : ∀ e, phi (e + p) = phi e) :
    q * sumAbsNat_w20 p phi = sumAbsNat_w20 (q * p) phi := by
  induction q with
  | zero => simp [sumAbsNat_w20]
  | succ q ih =>
    have hsplit : ∀ m, sumAbsNat_w20 (q * p + m) phi = sumAbsNat_w20 (q * p) phi + sumAbsNat_w20 m phi := by
      intro m
      induction m with
      | zero => simp [sumAbsNat_w20]
      | succ m ihm =>
        have hper_m : phi (q * p + m) = phi m := by
          have : ∀ t x, phi (t * p + x) = phi x := by
            intro t
            induction t with
            | zero => intro x; simp
            | succ t iht =>
              intro x
              rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm p x, ← Nat.add_assoc, hper, iht]
          exact this q m
        change sumAbsNat_w20 (q * p + m) phi + Int.natAbs (phi (q * p + m)) =
          sumAbsNat_w20 (q * p) phi + (sumAbsNat_w20 m phi + Int.natAbs (phi m))
        rw [ihm, hper_m, Nat.add_assoc]
    rw [Nat.succ_mul q p, hsplit p, Nat.succ_mul q (sumAbsNat_w20 p phi), ih]

private def minNonnegIdx_w20 (phi : Nat → Int) : Nat → Option Nat
  | 0 => none
  | n + 1 =>
    if 0 ≤ phi n then
      match minNonnegIdx_w20 phi n with
      | none => some n
      | some m => if phi n ≤ phi m then some n else some m
    else minNonnegIdx_w20 phi n

private theorem minNonnegIdx_spec_w20 (phi : Nat → Int) :
    ∀ n : Nat,
      (∀ m : Nat, minNonnegIdx_w20 phi n = some m →
        m < n ∧ 0 ≤ phi m ∧ ∀ t < n, 0 ≤ phi t → phi m ≤ phi t) ∧
      (minNonnegIdx_w20 phi n = none → ∀ t < n, phi t < 0) := by
  intro n
  induction n with
  | zero => simp [minNonnegIdx_w20]
  | succ n ih =>
    unfold minNonnegIdx_w20
    by_cases hn : 0 ≤ phi n
    · simp only [hn, ↓reduceIte]
      cases hm : minNonnegIdx_w20 phi n with
      | none =>
        constructor
        · intro m hmeq
          injection hmeq with hmn
          subst hmn
          refine ⟨Nat.lt_succ_self n, hn, fun t ht htp => ?_⟩
          by_cases htn : t = n
          · subst htn; exact Int.le_refl _
          · exfalso; have := ih.2 hm t (by omega); omega
        · intro h; simp at h
      | some m0 =>
        obtain ⟨hm0_lt, hm0_nn, hm0_min⟩ := ih.1 m0 hm
        by_cases hle : phi n ≤ phi m0
        · simp only [hle, ↓reduceIte]
          constructor
          · intro m hmeq
            injection hmeq with hmn
            subst hmn
            refine ⟨Nat.lt_succ_self n, hn, fun t ht htp => ?_⟩
            by_cases htn : t = n
            · subst htn; exact Int.le_refl _
            · exact Int.le_trans hle (hm0_min t (by omega) htp)
          · intro h; simp at h
        · simp only [hle, ↓reduceIte]
          constructor
          · intro m hmeq
            injection hmeq with hmm0
            subst hmm0
            refine ⟨Nat.lt_succ_of_lt hm0_lt, hm0_nn, fun t ht htp => ?_⟩
            by_cases htn : t = n
            · subst htn; omega
            · exact hm0_min t (by omega) htp
          · intro h; simp at h
    · simp only [hn, ↓reduceIte]
      constructor
      · intro m hmeq
        obtain ⟨h1, h2, h3⟩ := ih.1 m hmeq
        refine ⟨Nat.lt_succ_of_lt h1, h2, fun t ht htp => ?_⟩
        by_cases htn : t = n
        · subst htn; omega
        · exact h3 t (by omega) htp
      · intro hnone t ht
        by_cases htn : t = n
        · subst htn; omega
        · exact ih.2 hnone t (by omega)

private def maxNonposIdx_w20 (phi : Nat → Int) : Nat → Option Nat
  | 0 => none
  | n + 1 =>
    if phi n ≤ 0 then
      match maxNonposIdx_w20 phi n with
      | none => some n
      | some m => if phi m ≤ phi n then some n else some m
    else maxNonposIdx_w20 phi n

private theorem maxNonposIdx_spec_w20 (phi : Nat → Int) :
    ∀ n : Nat,
      (∀ m : Nat, maxNonposIdx_w20 phi n = some m →
        m < n ∧ phi m ≤ 0 ∧ ∀ t < n, phi t ≤ 0 → phi t ≤ phi m) ∧
      (maxNonposIdx_w20 phi n = none → ∀ t < n, 0 < phi t) := by
  intro n
  induction n with
  | zero => simp [maxNonposIdx_w20]
  | succ n ih =>
    unfold maxNonposIdx_w20
    by_cases hn : phi n ≤ 0
    · simp only [hn, ↓reduceIte]
      cases hm : maxNonposIdx_w20 phi n with
      | none =>
        constructor
        · intro m hmeq
          injection hmeq with hmn
          subst hmn
          refine ⟨Nat.lt_succ_self n, hn, fun t ht htp => ?_⟩
          by_cases htn : t = n
          · subst htn; exact Int.le_refl _
          · exfalso; have := ih.2 hm t (by omega); omega
        · intro h; simp at h
      | some m0 =>
        obtain ⟨hm0_lt, hm0_np, hm0_max⟩ := ih.1 m0 hm
        by_cases hle : phi m0 ≤ phi n
        · simp only [hle, ↓reduceIte]
          constructor
          · intro m hmeq
            injection hmeq with hmn
            subst hmn
            refine ⟨Nat.lt_succ_self n, hn, fun t ht htp => ?_⟩
            by_cases htn : t = n
            · subst htn; exact Int.le_refl _
            · exact Int.le_trans (hm0_max t (by omega) htp) hle
          · intro h; simp at h
        · simp only [hle, ↓reduceIte]
          constructor
          · intro m hmeq
            injection hmeq with hmm0
            subst hmm0
            refine ⟨Nat.lt_succ_of_lt hm0_lt, hm0_np, fun t ht htp => ?_⟩
            by_cases htn : t = n
            · subst htn; omega
            · exact hm0_max t (by omega) htp
          · intro h; simp at h
    · simp only [hn, ↓reduceIte]
      constructor
      · intro m hmeq
        obtain ⟨h1, h2, h3⟩ := ih.1 m hmeq
        refine ⟨Nat.lt_succ_of_lt h1, h2, fun t ht htp => ?_⟩
        by_cases htn : t = n
        · subst htn; omega
        · exact h3 t (by omega) htp
      · intro hnone t ht
        by_cases htn : t = n
        · subst htn; omega
        · exact ih.2 hnone t (by omega)

private def countPredNat_w20 (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countPredNat_w20 P n + (if P n then 1 else 0)

private theorem countPredNat_split_w20 (P : Nat → Bool) (n : Nat) :
    countPredNat_w20 P n + countPredNat_w20 (fun t => !P t) n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [countPredNat_w20]
    by_cases hp : P n = true <;> simp [hp] <;> omega

private theorem countPredNat_mono_w20 (P Q : Nat → Bool) (hPQ : ∀ t, P t = true → Q t = true) :
    ∀ n : Nat, countPredNat_w20 P n ≤ countPredNat_w20 Q n := by
  intro n
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [countPredNat_w20]
    by_cases hp : P n = true
    · have hq := hPQ n hp
      simp only [hp, hq, ↓reduceIte]
      omega
    · have hp_f : P n = false := by cases h : P n <;> simp_all
      simp only [hp_f, Bool.false_eq_true, ↓reduceIte]
      by_cases hq : Q n = true <;> simp [hq] <;> omega

private theorem exists_median_shift_le_w20 (p : Nat) (hp : 1 ≤ p) (phi : Nat → Int) :
    ∃ j0 : Nat, j0 < p ∧ sumAbsNat_w20 p (fun t => phi t - phi j0) ≤ sumAbsNat_w20 p phi := by
  let cNeg := countPredNat_w20 (fun t => decide (phi t < 0)) p
  let cNonneg := countPredNat_w20 (fun t => decide (0 ≤ phi t)) p
  let cPos := countPredNat_w20 (fun t => decide (0 < phi t)) p
  let cNonpos := countPredNat_w20 (fun t => decide (phi t ≤ 0)) p
  have hsp1 : cNeg + cNonneg = p := by
    have h := countPredNat_split_w20 (fun t => decide (phi t < 0)) p
    have hinv : (fun t => !decide (phi t < 0)) = (fun t => decide (0 ≤ phi t)) := by
      funext t; by_cases ht : phi t < 0 <;> simp [ht] <;> omega
    rwa [hinv] at h
  have hsp2 : cPos + cNonpos = p := by
    have h := countPredNat_split_w20 (fun t => decide (0 < phi t)) p
    have hinv : (fun t => !decide (0 < phi t)) = (fun t => decide (phi t ≤ 0)) := by
      funext t; by_cases ht : 0 < phi t <;> simp [ht] <;> omega
    rwa [hinv] at h
  have hle_np : cNeg ≤ cNonpos := countPredNat_mono_w20 _ _ (fun t ht => by
    simp at ht ⊢; omega) p
  have hle_pn : cPos ≤ cNonneg := countPredNat_mono_w20 _ _ (fun t ht => by
    simp at ht ⊢; omega) p
  by_cases hneg_le : cNeg ≤ cNonneg
  · have hnn_pos : 0 < cNonneg := by omega
    cases hm : minNonnegIdx_w20 phi p with
    | none =>
      exfalso
      have hall := (minNonnegIdx_spec_w20 phi p).2 hm
      have hz : cNonneg = 0 := by
        have hzero : ∀ n, (∀ t < n, phi t < 0) → countPredNat_w20 (fun t => decide (0 ≤ phi t)) n = 0 := by
          intro n hn
          induction n with
          | zero => rfl
          | succ n ihn =>
            simp only [countPredNat_w20]
            have htn := hn n (Nat.lt_succ_self n)
            have hdec : decide (0 ≤ phi n) = false := decide_eq_false (by omega)
            simp only [hdec, Bool.false_eq_true, ↓reduceIte]
            exact ihn (fun t ht => hn t (Nat.lt_succ_of_lt ht))
        exact hzero p hall
      omega
    | some j0 =>
      obtain ⟨hj0_lt, hj0_nn, hj0_min⟩ := (minNonnegIdx_spec_w20 phi p).1 j0 hm
      let M := phi j0
      have hstep : ∀ n : Nat, n ≤ p →
          sumAbsNat_w20 n (fun t => phi t - M) + Int.natAbs M * countPredNat_w20 (fun t => decide (0 ≤ phi t)) n ≤
          sumAbsNat_w20 n phi + Int.natAbs M * countPredNat_w20 (fun t => decide (phi t < 0)) n := by
        intro n hn
        induction n with
        | zero => simp [sumAbsNat_w20, countPredNat_w20]
        | succ m ihm =>
          have ih' := ihm (by omega)
          simp only [sumAbsNat_w20, countPredNat_w20]
          by_cases hm_nn : 0 ≤ phi m
          · have hM_le : M ≤ phi m := hj0_min m (by omega) hm_nn
            have h1 : decide (0 ≤ phi m) = true := decide_eq_true hm_nn
            have h2 : decide (phi m < 0) = false := decide_eq_false (by omega)
            simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
            have habs : Int.natAbs (phi m - M) + Int.natAbs M = Int.natAbs (phi m) := by omega
            rw [Nat.mul_add, Nat.mul_one]
            omega
          · have h1 : decide (0 ≤ phi m) = false := decide_eq_false hm_nn
            have h2 : decide (phi m < 0) = true := decide_eq_true (by omega)
            simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
            have habs : Int.natAbs (phi m - M) = Int.natAbs (phi m) + Int.natAbs M := by omega
            rw [Nat.mul_add, Nat.mul_one]
            omega
      have hfin := hstep p (Nat.le_refl p)
      have hmul : Int.natAbs M * cNeg ≤ Int.natAbs M * cNonneg := Nat.mul_le_mul_left _ hneg_le
      refine ⟨j0, hj0_lt, ?_⟩
      change sumAbsNat_w20 p (fun t => phi t - M) ≤ sumAbsNat_w20 p phi
      change sumAbsNat_w20 p (fun t => phi t - M) + Int.natAbs M * cNonneg ≤
        sumAbsNat_w20 p phi + Int.natAbs M * cNeg at hfin
      omega
  · have hpos_le : cPos ≤ cNonpos := by omega
    cases hm : maxNonposIdx_w20 phi p with
    | none =>
      exfalso
      have hall := (maxNonposIdx_spec_w20 phi p).2 hm
      have hnp_pos : 0 < cNonpos := by omega
      have hz : cNonpos = 0 := by
        have hzero : ∀ n, (∀ t < n, 0 < phi t) → countPredNat_w20 (fun t => decide (phi t ≤ 0)) n = 0 := by
          intro n hn
          induction n with
          | zero => rfl
          | succ n ihn =>
            simp only [countPredNat_w20]
            have htn := hn n (Nat.lt_succ_self n)
            have hdec : decide (phi n ≤ 0) = false := decide_eq_false (by omega)
            simp only [hdec, Bool.false_eq_true, ↓reduceIte]
            exact ihn (fun t ht => hn t (Nat.lt_succ_of_lt ht))
        exact hzero p hall
      omega
    | some j0 =>
      obtain ⟨hj0_lt, hj0_np, hj0_max⟩ := (maxNonposIdx_spec_w20 phi p).1 j0 hm
      let M := phi j0
      have hstep : ∀ n : Nat, n ≤ p →
          sumAbsNat_w20 n (fun t => phi t - M) + Int.natAbs M * countPredNat_w20 (fun t => decide (phi t ≤ 0)) n ≤
          sumAbsNat_w20 n phi + Int.natAbs M * countPredNat_w20 (fun t => decide (0 < phi t)) n := by
        intro n hn
        induction n with
        | zero => simp [sumAbsNat_w20, countPredNat_w20]
        | succ m ihm =>
          have ih' := ihm (by omega)
          simp only [sumAbsNat_w20, countPredNat_w20]
          by_cases hm_np : phi m ≤ 0
          · have hle_M : phi m ≤ M := hj0_max m (by omega) hm_np
            have h1 : decide (phi m ≤ 0) = true := decide_eq_true hm_np
            have h2 : decide (0 < phi m) = false := decide_eq_false (by omega)
            simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
            have habs : Int.natAbs (phi m - M) + Int.natAbs M = Int.natAbs (phi m) := by omega
            rw [Nat.mul_add, Nat.mul_one]
            omega
          · have h1 : decide (phi m ≤ 0) = false := decide_eq_false hm_np
            have h2 : decide (0 < phi m) = true := decide_eq_true (by omega)
            simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
            have habs : Int.natAbs (phi m - M) = Int.natAbs (phi m) + Int.natAbs M := by omega
            rw [Nat.mul_add, Nat.mul_one]
            omega
      have hfin := hstep p (Nat.le_refl p)
      have hmul : Int.natAbs M * cPos ≤ Int.natAbs M * cNonpos := Nat.mul_le_mul_left _ hpos_le
      refine ⟨j0, hj0_lt, ?_⟩
      change sumAbsNat_w20 p (fun t => phi t - M) ≤ sumAbsNat_w20 p phi
      change sumAbsNat_w20 p (fun t => phi t - M) + Int.natAbs M * cNonpos ≤
        sumAbsNat_w20 p phi + Int.natAbs M * cPos at hfin
      omega

private theorem sumAbsNat_rot_eq_w20 (p off : Nat) (f : Nat → Int) (hper : ∀ e, f (e + p) = f e)
    (hp : 1 ≤ p) :
    sumAbsNat_w20 p (fun t => f (off + t)) = sumAbsNat_w20 p f := by
  have hper_mod : ∀ e, f (e % p) = f e := by
    intro e
    have heq : (e / p) * p + e % p = e := by
      have := Nat.div_add_mod e p; rw [Nat.mul_comm] at this; exact this
    have hmul : ∀ q x, f (q * p + x) = f x := by
      intro q
      induction q with
      | zero => intro x; simp
      | succ q ih =>
        intro x
        rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm p x, ← Nat.add_assoc, hper, ih]
    conv => rhs; rw [← heq, hmul]
  let o := off % p
  have ho : o < p := Nat.mod_lt off hp
  have hsplit2 : ∀ (g : Nat → Int) a b,
      sumAbsNat_w20 (a + b) g = sumAbsNat_w20 a g + sumAbsNat_w20 b (fun t => g (a + t)) := by
    intro g a b
    induction b with
    | zero => simp [sumAbsNat_w20]
    | succ b ih =>
      change sumAbsNat_w20 (a + b) g + Int.natAbs (g (a + b)) =
        sumAbsNat_w20 a g + (sumAbsNat_w20 b (fun t => g (a + t)) + Int.natAbs (g (a + b)))
      rw [ih, Nat.add_assoc]
  have hp_eq1 : sumAbsNat_w20 p f = sumAbsNat_w20 o f + sumAbsNat_w20 (p - o) (fun t => f (o + t)) := by
    conv => lhs; rw [show p = o + (p - o) by omega, hsplit2 f o (p - o)]
  have hshift : sumAbsNat_w20 o f = sumAbsNat_w20 o (fun t => f (p + t)) := by
    have hcongr : ∀ m, (∀ t < m, f t = f (p + t)) → sumAbsNat_w20 m f = sumAbsNat_w20 m (fun t => f (p + t)) := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ih =>
        simp only [sumAbsNat_w20]
        rw [ih (fun t ht => hm t (Nat.lt_succ_of_lt ht)), hm m (Nat.lt_succ_self m)]
    exact hcongr o fun t _ => by rw [Nat.add_comm p t, hper t]
  have hrhs : sumAbsNat_w20 p (fun t => f (off + t)) =
      sumAbsNat_w20 (p - o) (fun t => f (o + t)) + sumAbsNat_w20 o (fun t => f (p + t)) := by
    have hcongr : ∀ m (g1 g2 : Nat → Int), (∀ t < m, g1 t = g2 t) → sumAbsNat_w20 m g1 = sumAbsNat_w20 m g2 := by
      intro m g1 g2 hg
      induction m with
      | zero => rfl
      | succ m ih =>
        simp only [sumAbsNat_w20]
        rw [ih (fun t ht => hg t (Nat.lt_succ_of_lt ht)), hg m (Nat.lt_succ_self m)]
    have h1 : sumAbsNat_w20 p (fun t => f (off + t)) = sumAbsNat_w20 p (fun t => f (o + t)) := by
      apply hcongr p
      intro t _
      rw [← hper_mod (off + t), ← hper_mod (o + t), Nat.add_mod off t p, Nat.add_mod o t p,
          show o % p = off % p from Nat.mod_mod off p]
    rw [h1]
    conv => lhs; rw [show p = (p - o) + o by omega, hsplit2 (fun t => f (o + t)) (p - o) o]
    congr 1
    apply hcongr o
    intro t _
    congr 1; omega
  rw [hrhs, ← hshift, hp_eq1, Nat.add_comm]

private theorem ones_take_succ_eq_w20 (w : List Bool) (n : Nat) (hn : n < w.length) :
    ones (w.take (n + 1)) = ones (w.take n) + (if w[n] then 1 else 0) := by
  induction w generalizing n with
  | nil => simp at hn
  | cons b rest ih =>
    cases n with
    | zero =>
      simp only [List.take_succ_cons, List.take_zero, ones, List.getElem_cons_zero]
      cases b <;> simp [ones]
    | succ n' =>
      simp only [List.take_succ_cons, List.getElem_cons_succ]
      have hn' : n' < rest.length := by simp at hn; omega
      cases b <;> simp only [ones] <;> rw [ih n' hn'] <;> omega

private theorem ones_take_lt_iff_index_le_w20 (u : List Bool) (t m : Nat)
    (_ht : t < u.length) (hm : m < (oneIndices u).length) :
    m < ones (u.take (t + 1)) ↔ (oneIndices u)[m] ≤ t := by
  have htake := oneIndices_take_count_eq_w20 u m hm
  have hle_len := oneIndices_mem_lt_length_w20 0 u (oneIndices u)[m] (List.getElem_mem hm)
  rw [Nat.zero_add] at hle_len
  have hget := getElem_oneIndices_spec_w20 u m hm
  constructor
  · intro hlt
    apply Classical.byContradiction
    intro hgt
    have hsub : t + 1 ≤ (oneIndices u)[m] := by omega
    have hpref : u.take (t + 1) = (u.take (oneIndices u)[m]).take (t + 1) := by
      rw [List.take_take]; congr 1; omega
    have hmono : ∀ (a : List Bool) (k : Nat), ones (a.take k) ≤ ones a := by
      intro a k
      induction a generalizing k with
      | nil => simp [ones]
      | cons b rest ih =>
        cases k with
        | zero => simp [ones]
        | succ k' =>
          simp only [List.take_succ_cons, ones]
          have := ih k'
          cases b with | false => simp [ones]; omega | true => simp [ones]; omega
    have hle1 : ones (u.take (t + 1)) ≤ ones (u.take (oneIndices u)[m]) := by
      rw [hpref]; exact hmono _ _
    omega
  · intro hle
    have hmono_take : ∀ (a : List Bool) (k1 k2 : Nat), k1 ≤ k2 → ones (a.take k1) ≤ ones (a.take k2) := by
      intro a k1 k2 h12
      induction a generalizing k1 k2 with
      | nil => simp [ones]
      | cons b rest ih =>
        cases k1 with
        | zero => simp [ones]
        | succ k1' =>
          cases k2 with
          | zero => omega
          | succ k2' =>
            simp only [List.take_succ_cons, ones]
            have := ih k1' k2' (by omega)
            cases b with | false => simp [ones]; omega | true => simp [ones]; omega
    have hs := ones_take_succ_eq_w20 u (oneIndices u)[m] hle_len
    rw [htake.1, hget] at hs
    simp only [↓reduceIte] at hs
    have hle2 := hmono_take u ((oneIndices u)[m] + 1) (t + 1) (by omega)
    rw [hs] at hle2
    omega

private def sumMNat_w20 (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => sumMNat_w20 k f + f k

private theorem sum_take_diff_eq_l1Dist_w20 (u v : List Bool)
    (hl : u.length = v.length) (ho : ones u = ones v) :
    sumAbsNat_w20 u.length (fun t => (ones (u.take (t + 1)) : Int) - (ones (v.take (t + 1)) : Int)) =
      l1DistNat (oneIndices u) (oneIndices v) := by
  let p := u.length
  let r := ones u
  have hiu_len : (oneIndices u).length = r := oneIndices_length u
  have hiv_len : (oneIndices v).length = r := by rw [oneIndices_length, ← ho]
  let ind : Nat → Nat → Nat := fun m t =>
    if ((oneIndices u)[m]! ≤ t ↔ ¬ ((oneIndices v)[m]! ≤ t)) then 1 else 0
  have hsum_comm : ∀ a b (f : Nat → Nat → Nat),
      sumMNat_w20 a (fun t => sumMNat_w20 b (fun m => f m t)) = sumMNat_w20 b (fun m => sumMNat_w20 a (fun t => f m t)) := by
    intro a b f
    induction a with
    | zero =>
      simp only [sumMNat_w20]
      induction b with
      | zero => rfl
      | succ b ihb => simp only [sumMNat_w20, ← ihb, Nat.add_zero]
    | succ a iha =>
      simp only [sumMNat_w20, iha]
      have hadd : ∀ k (g1 g2 : Nat → Nat),
          sumMNat_w20 k g1 + sumMNat_w20 k g2 = sumMNat_w20 k (fun m => g1 m + g2 m) := by
        intro k g1 g2
        induction k with
        | zero => rfl
        | succ k ihk => simp only [sumMNat_w20, ← ihk]; omega
      exact hadd b _ _
  have hrow_t : ∀ t < p,
      Int.natAbs ((ones (u.take (t + 1)) : Int) - (ones (v.take (t + 1)) : Int)) =
        sumMNat_w20 r (fun m => ind m t) := by
    intro t ht
    have hones_le : ∀ (w : List Bool) (k : Nat), ones (w.take k) ≤ ones w := by
      intro w k
      induction w generalizing k with
      | nil => simp [ones]
      | cons b rest ih =>
        cases k with
        | zero => simp [ones]
        | succ k' =>
          simp only [List.take_succ_cons, ones]
          have := ih k'
          cases b with | false => simp [ones]; omega | true => simp [ones]; omega
    have hau : ones (u.take (t + 1)) ≤ r := hones_le u (t + 1)
    have hbv : ones (v.take (t + 1)) ≤ r := by dsimp [r]; rw [ho]; exact hones_le v (t + 1)
    have hdiff_ind : ∀ (n x y : Nat), x ≤ n → y ≤ n →
        Int.natAbs ((x : Int) - (y : Int)) =
          sumMNat_w20 n (fun m => if (m < x ↔ ¬ m < y) then 1 else 0) := by
      intro n
      induction n with
      | zero =>
        intro x y hx hy
        have hx0 : x = 0 := by omega
        have hy0 : y = 0 := by omega
        subst hx0; subst hy0; rfl
      | succ n ihn =>
        intro x y hx hy
        by_cases hxn : x = n + 1
        · subst hxn
          by_cases hyn : y = n + 1
          · subst hyn
            have h1 := ihn n n (Nat.le_refl n) (Nat.le_refl n)
            simp only [sumMNat_w20]
            have hf : ¬ (n < n + 1 ↔ ¬ n < n + 1) := by omega
            simp only [hf, ↓reduceIte, Nat.add_zero]
            have hcongr : ∀ k, k ≤ n →
                sumMNat_w20 k (fun m => if (m < n + 1 ↔ ¬ m < n + 1) then 1 else 0) =
                  sumMNat_w20 k (fun m => if (m < n ↔ ¬ m < n) then 1 else 0) := by
              intro k hk
              induction k with
              | zero => rfl
              | succ k ihk =>
                simp only [sumMNat_w20, ihk (by omega)]
                have hm : k < n := by omega
                have hk1 : k < n + 1 := by omega
                simp [hm, hk1]
            rw [hcongr n (Nat.le_refl n), ← h1]
            simp
          · have hy_le : y ≤ n := by omega
            have h1 := ihn n y (Nat.le_refl n) hy_le
            simp only [sumMNat_w20]
            have ht_n : (n < n + 1 ↔ ¬ n < y) := by omega
            simp only [ht_n, ↓reduceIte]
            have hcongr : ∀ k, k ≤ n →
                sumMNat_w20 k (fun m => if (m < n + 1 ↔ ¬ m < y) then 1 else 0) =
                  sumMNat_w20 k (fun m => if (m < n ↔ ¬ m < y) then 1 else 0) := by
              intro k hk
              induction k with
              | zero => rfl
              | succ k ihk =>
                simp only [sumMNat_w20, ihk (by omega)]
                have hm : k < n := by omega
                have hk1 : k < n + 1 := by omega
                simp [hm, hk1]
            rw [hcongr n (Nat.le_refl n), ← h1]
            omega
        · by_cases hyn : y = n + 1
          · subst hyn
            have hx_le : x ≤ n := by omega
            have h1 := ihn x n hx_le (Nat.le_refl n)
            simp only [sumMNat_w20]
            have ht_n : (n < x ↔ ¬ n < n + 1) := by omega
            simp only [ht_n, ↓reduceIte]
            have hcongr : ∀ k, k ≤ n →
                sumMNat_w20 k (fun m => if (m < x ↔ ¬ m < n + 1) then 1 else 0) =
                  sumMNat_w20 k (fun m => if (m < x ↔ ¬ m < n) then 1 else 0) := by
              intro k hk
              induction k with
              | zero => rfl
              | succ k ihk =>
                simp only [sumMNat_w20, ihk (by omega)]
                have hm : k < n := by omega
                have hk1 : k < n + 1 := by omega
                simp [hm, hk1]
            rw [hcongr n (Nat.le_refl n), ← h1]
            omega
          · have hx_le : x ≤ n := by omega
            have hy_le : y ≤ n := by omega
            have h1 := ihn x y hx_le hy_le
            simp only [sumMNat_w20]
            have hf_n : ¬ (n < x ↔ ¬ n < y) := by omega
            simp only [hf_n, ↓reduceIte, Nat.add_zero]
            exact h1
    rw [hdiff_ind r _ _ hau hbv]
    have hcongr : ∀ k, k ≤ r →
        sumMNat_w20 k (fun m => if (m < ones (u.take (t + 1)) ↔ ¬ m < ones (v.take (t + 1))) then 1 else 0) =
          sumMNat_w20 k (fun m => ind m t) := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ihk =>
        simp only [sumMNat_w20, ihk (by omega)]
        congr 1
        have hkm_u : k < (oneIndices u).length := by omega
        have hkm_v : k < (oneIndices v).length := by omega
        have htv : t < v.length := by omega
        have h1 := ones_take_lt_iff_index_le_w20 u t k ht hkm_u
        have h2 := ones_take_lt_iff_index_le_w20 v t k htv hkm_v
        simp only [ind]
        rw [getElem!_pos (oneIndices u) k hkm_u, getElem!_pos (oneIndices v) k hkm_v]
        by_cases hA : (oneIndices u)[k] ≤ t <;> by_cases hB : (oneIndices v)[k] ≤ t
        · have : k < ones (u.take (t + 1)) := h1.mpr hA
          have : k < ones (v.take (t + 1)) := h2.mpr hB
          simp [*]
        · have : k < ones (u.take (t + 1)) := h1.mpr hA
          have : ¬ k < ones (v.take (t + 1)) := fun h => hB (h2.mp h)
          simp [*]
        · have : ¬ k < ones (u.take (t + 1)) := fun h => hA (h1.mp h)
          have : k < ones (v.take (t + 1)) := h2.mpr hB
          simp [*]
        · have : ¬ k < ones (u.take (t + 1)) := fun h => hA (h1.mp h)
          have : ¬ k < ones (v.take (t + 1)) := fun h => hB (h2.mp h)
          simp [*]
    exact hcongr r (Nat.le_refl r)
  have hsum_abs_eq :
      sumAbsNat_w20 p (fun t => (ones (u.take (t + 1)) : Int) - (ones (v.take (t + 1)) : Int)) =
        sumMNat_w20 p (fun t => sumMNat_w20 r (fun m => ind m t)) := by
    have hrec : ∀ n, n ≤ p →
        sumAbsNat_w20 n (fun t => (ones (u.take (t + 1)) : Int) - (ones (v.take (t + 1)) : Int)) =
          sumMNat_w20 n (fun t => sumMNat_w20 r (fun m => ind m t)) := by
      intro n hn
      induction n with
      | zero => rfl
      | succ n ihn =>
        simp only [sumAbsNat_w20, sumMNat_w20]
        rw [ihn (by omega), hrow_t n (by omega)]
    exact hrec p (Nat.le_refl p)
  have hcol_m : ∀ m < r, sumMNat_w20 p (fun t => ind m t) =
      if (oneIndices u)[m]! ≤ (oneIndices v)[m]! then (oneIndices v)[m]! - (oneIndices u)[m]!
      else (oneIndices u)[m]! - (oneIndices v)[m]! := by
    intro m hm
    have hmu : m < (oneIndices u).length := by omega
    have hmv : m < (oneIndices v).length := by omega
    have ha_lt : (oneIndices u)[m]! < p := by
      rw [getElem!_pos (oneIndices u) m hmu]
      simpa using oneIndices_mem_lt_length_w20 0 u _ (List.getElem_mem hmu)
    have hb_lt : (oneIndices v)[m]! < p := by
      rw [getElem!_pos (oneIndices v) m hmv]
      have := oneIndices_mem_lt_length_w20 0 v _ (List.getElem_mem hmv)
      omega
    have hcount : ∀ n a b : Nat, a ≤ n → b ≤ n →
        sumMNat_w20 n (fun t => if (a ≤ t ↔ ¬ b ≤ t) then 1 else 0) =
          if a ≤ b then b - a else a - b := by
      have hgen : ∀ k a b : Nat,
          sumMNat_w20 k (fun t => if (a ≤ t ↔ ¬ b ≤ t) then 1 else 0) =
            if a ≤ b then (if k ≤ a then 0 else if k ≤ b then k - a else b - a)
            else (if k ≤ b then 0 else if k ≤ a then k - b else a - b) := by
        intro k a b
        induction k with
        | zero => simp [sumMNat_w20]
        | succ k ihk =>
          simp only [sumMNat_w20, ihk]
          have hstep : ∀ x y : Nat, x ≤ y →
              (if k ≤ x then 0 else if k ≤ y then k - x else y - x) + (if (x ≤ k ↔ ¬ y ≤ k) then 1 else 0) =
                (if k + 1 ≤ x then 0 else if k + 1 ≤ y then k + 1 - x else y - x) := by
            intro x y hxy
            by_cases hxk : x ≤ k <;> by_cases hyk : y ≤ k
            · have hc : ¬ (x ≤ k ↔ ¬ y ≤ k) := fun h => h.mp hxk hyk
              rw [if_neg hc, Nat.add_zero]
              by_cases hkx0 : k ≤ x <;> by_cases hky0 : k ≤ y
              · have hkx1 : ¬ k + 1 ≤ x := by omega
                have hky1 : ¬ k + 1 ≤ y := by omega
                simp [hkx0, hky0, hkx1, hky1]; omega
              · have hkx1 : ¬ k + 1 ≤ x := by omega
                have hky1 : ¬ k + 1 ≤ y := by omega
                simp [hkx0, hky0, hkx1, hky1]; omega
              · have hkx1 : ¬ k + 1 ≤ x := by omega
                have hky1 : ¬ k + 1 ≤ y := by omega
                simp [hkx0, hky0, hkx1, hky1]; omega
              · have hkx1 : ¬ k + 1 ≤ x := by omega
                have hky1 : ¬ k + 1 ≤ y := by omega
                simp [hkx0, hky0, hkx1, hky1]
            · have hc : (x ≤ k ↔ ¬ y ≤ k) := ⟨fun _ => hyk, fun _ => hxk⟩
              rw [if_pos hc]
              have hky0 : k ≤ y := by omega
              have hky1 : k + 1 ≤ y := by omega
              have hkx1 : ¬ k + 1 ≤ x := by omega
              by_cases hkx0 : k ≤ x
              · simp [hkx0, hkx1, hky0, hky1]; omega
              · simp [hkx0, hkx1, hky0, hky1]; omega
            · omega
            · have hc : ¬ (x ≤ k ↔ ¬ y ≤ k) := fun h => hxk (h.mpr hyk)
              rw [if_neg hc, Nat.add_zero]
              have hkx0 : k ≤ x := by omega
              have hkx1 : k + 1 ≤ x := by omega
              simp [hkx0, hkx1]
          by_cases hab : a ≤ b
          · have h_rhs := hstep a b hab
            have hiff : (a ≤ k ↔ ¬ b ≤ k) ↔ (a ≤ k ↔ k < b) := by
              constructor <;> intro h <;> constructor <;> intro h1
              · exact Nat.lt_of_not_le (h.mp h1)
              · exact h.mpr (Nat.not_le_of_lt h1)
              · exact Nat.not_le_of_lt (h.mp h1)
              · exact h.mpr (Nat.lt_of_not_le h1)
            simp only [hab, ↓reduceIte, hiff] at h_rhs ⊢
            exact h_rhs
          · have hba : ¬ a ≤ b := hab
            have h_rhs := hstep b a (by omega)
            have hiff : (a ≤ k ↔ ¬ b ≤ k) ↔ (b ≤ k ↔ ¬ a ≤ k) := by
              constructor
              · intro h; constructor
                · intro hb ha; exact h.mp ha hb
                · intro hna; exact Classical.byContradiction fun hb => hna (h.mpr hb)
              · intro h; constructor
                · intro ha hb; exact h.mp hb ha
                · intro hnb; exact Classical.byContradiction fun ha => hnb (h.mpr ha)
            simp only [hba, ↓reduceIte, hiff] at h_rhs ⊢
            exact h_rhs
      intro n a b ha hb
      rw [hgen n a b]
      by_cases hab : a ≤ b
      · simp [hab]
        by_cases hna : n ≤ a <;> by_cases hnb : n ≤ b <;> simp [hna, hnb] <;> omega
      · simp [hab]
        by_cases hnb : n ≤ b <;> by_cases hna : n ≤ a <;> simp [hnb, hna] <;> omega
    have hcongr : sumMNat_w20 p (fun t => ind m t) =
        sumMNat_w20 p (fun t => if ((oneIndices u)[m]! ≤ t ↔ ¬ (oneIndices v)[m]! ≤ t) then 1 else 0) :=
      rfl
    rw [hcongr]
    exact hcount p _ _ (by omega) (by omega)
  have hsum_r_l1 : sumMNat_w20 r (fun m =>
      if (oneIndices u)[m]! ≤ (oneIndices v)[m]! then (oneIndices v)[m]! - (oneIndices u)[m]!
      else (oneIndices u)[m]! - (oneIndices v)[m]!) =
      l1DistNat (oneIndices u) (oneIndices v) := by
    have hgen : ∀ (xs ys : List Nat) (k : Nat), xs.length = k → ys.length = k →
        sumMNat_w20 k (fun m => if xs[m]! ≤ ys[m]! then ys[m]! - xs[m]! else xs[m]! - ys[m]!) =
          l1DistNat xs ys := by
      intro xs ys k
      induction k generalizing xs ys with
      | zero =>
        intro hx hy
        have hx0 : xs = [] := List.length_eq_zero.mp hx
        have hy0 : ys = [] := List.length_eq_zero.mp hy
        subst hx0; subst hy0; rfl
      | succ k ihk =>
        intro hx hy
        have hdrop : ∀ (a b : List Nat), a.length = k + 1 → b.length = k + 1 →
            sumMNat_w20 (k + 1) (fun m => if a[m]! ≤ b[m]! then b[m]! - a[m]! else a[m]! - b[m]!) =
              l1DistNat a b := by
          intro a b ha hb
          cases a with
          | nil => simp at ha
          | cons x xs' =>
            cases b with
            | nil => simp at hb
            | cons y ys' =>
              simp only [List.length_cons] at ha hb
              have hrec := ihk xs' ys' (by omega) (by omega)
              have hshift : sumMNat_w20 (k + 1) (fun m =>
                  if (x :: xs')[m]! ≤ (y :: ys')[m]! then (y :: ys')[m]! - (x :: xs')[m]!
                  else (x :: xs')[m]! - (y :: ys')[m]!) =
                  (if x ≤ y then y - x else x - y) +
                    sumMNat_w20 k (fun m => if xs'[m]! ≤ ys'[m]! then ys'[m]! - xs'[m]! else xs'[m]! - ys'[m]!) := by
                have hsplit_s : ∀ n (f : Nat → Nat),
                    sumMNat_w20 (n + 1) f = f 0 + sumMNat_w20 n (fun m => f (m + 1)) := by
                  intro n f
                  induction n with
                  | zero => simp [sumMNat_w20]
                  | succ n ihn =>
                    change sumMNat_w20 (n + 1) f + f (n + 1) = f 0 + (sumMNat_w20 n (fun m => f (m + 1)) + f (n + 1))
                    rw [ihn, Nat.add_assoc]
                rw [hsplit_s k _]
                simp [List.getElem!_cons_zero, List.getElem!_cons_succ]
              rw [hshift, hrec]
              rfl
        exact hdrop xs ys hx hy
    exact hgen (oneIndices u) (oneIndices v) r hiu_len hiv_len
  rw [hsum_abs_eq, hsum_comm p r ind]
  have hcongr_m : sumMNat_w20 r (fun m => sumMNat_w20 p (fun t => ind m t)) =
      sumMNat_w20 r (fun m =>
        if (oneIndices u)[m]! ≤ (oneIndices v)[m]! then (oneIndices v)[m]! - (oneIndices u)[m]!
        else (oneIndices u)[m]! - (oneIndices v)[m]!) := by
    have hrec : ∀ k, k ≤ r →
        sumMNat_w20 k (fun m => sumMNat_w20 p (fun t => ind m t)) =
          sumMNat_w20 k (fun m =>
            if (oneIndices u)[m]! ≤ (oneIndices v)[m]! then (oneIndices v)[m]! - (oneIndices u)[m]!
            else (oneIndices u)[m]! - (oneIndices v)[m]!) := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ihk => simp only [sumMNat_w20, ihk (by omega), hcol_m k (by omega)]
    exact hrec r (Nat.le_refl r)
  rw [hcongr_m, hsum_r_l1]

private theorem dStar_repeatWord_w20 (q p r' : Nat) (hq : 1 ≤ q) (hr' : 1 ≤ r') (hrp : r' < p) :
    dStar (q * p) (q * r') = repeatWord q (dStar p r') := by
  have hp : 1 ≤ p := by omega
  have hqp : 1 ≤ q * p := Nat.mul_pos hq hp
  have hqr'p : q * r' ≤ q * p := Nat.mul_le_mul_left q (by omega)
  have hlen_repeat : ∀ (t : Nat) (w : List Bool), (repeatWord t w).length = t * w.length := by
    intro t w
    induction t with
    | zero => simp [repeatWord]
    | succ t iht => simp [repeatWord, List.length_append, iht, Nat.succ_mul, Nat.add_comm]
  have hones_repeat : ∀ (t : Nat) (w : List Bool), ones (repeatWord t w) = t * ones w := by
    intro t w
    induction t with
    | zero => simp [repeatWord, ones]
    | succ t iht => simp [repeatWord, ones_append, iht, Nat.succ_mul, Nat.add_comm]
  have hl_eq : (dStar (q * p) (q * r')).length = (repeatWord q (dStar p r')).length := by
    rw [dStar_length, hlen_repeat, dStar_length]
  apply eq_of_oneIndices_eq _ _ hl_eq
  have hi_len1 : (oneIndices (dStar (q * p) (q * r'))).length = q * r' := by
    rw [oneIndices_length, dStar_ones (q * p) (q * r') hqp hqr'p]
  have hi_len2 : (oneIndices (repeatWord q (dStar p r'))).length = q * r' := by
    rw [oneIndices_length, hones_repeat, dStar_ones p r' hp (by omega)]
  have hget_congr : ∀ {l1 l2 : List Nat} (h : l1 = l2) (i : Nat) (hi1 : i < l1.length),
      l1[i]'hi1 = l2[i]'(h ▸ hi1) := fun h => by subst h; intro _ _; rfl
  have hi_repeat_get : ∀ (t : Nat) (w : List Bool) (a b : Nat),
      0 < w.length → a < t → (hb : b < (oneIndices w).length) →
      ∀ hb_len : a * (oneIndices w).length + b < (oneIndices (repeatWord t w)).length,
      (oneIndices (repeatWord t w))[a * (oneIndices w).length + b]'hb_len =
        a * w.length + (oneIndices w)[b]'hb := by
    intro t
    induction t with
    | zero => intro _ _ _ _ ha; omega
    | succ t iht =>
      intro w a b hw ha hb hidx
      have hsplit : oneIndices (repeatWord (t + 1) w) =
          oneIndices w ++ (oneIndices (repeatWord t w)).map (· + w.length) := by
        simp only [repeatWord, oneIndices]
        rw [oneIndices_append_add_w20 0 w (repeatWord t w), Nat.zero_add,
            oneIndicesAux_eq_map_w20 w.length (repeatWord t w)]
        rfl
      cases a with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add] at hidx ⊢
        rw [hget_congr hsplit b hidx, List.getElem_append_left hb]
      | succ a' =>
        have hlen_w : (oneIndices w).length ≤ (a' + 1) * (oneIndices w).length + b := by
          have : (a' + 1) * (oneIndices w).length = a' * (oneIndices w).length + (oneIndices w).length :=
            Nat.succ_mul _ _
          omega
        have hsub : (a' + 1) * (oneIndices w).length + b - (oneIndices w).length =
            a' * (oneIndices w).length + b := by
          rw [Nat.succ_mul]; omega
        have hrem_len : a' * (oneIndices w).length + b < (oneIndices (repeatWord t w)).length := by
          have h1 : (oneIndices (repeatWord (t + 1) w)).length = (t + 1) * ones w := by
            rw [oneIndices_length, hones_repeat]
          have h2 : (oneIndices (repeatWord t w)).length = t * ones w := by
            rw [oneIndices_length, hones_repeat]
          have h3 : (oneIndices w).length = ones w := oneIndices_length w
          rw [h1, h3, Nat.succ_mul a' (ones w)] at hidx
          rw [h2, h3, Nat.succ_mul t (ones w)] at *
          omega
        rw [hget_congr hsplit _ hidx]
        rw [List.getElem_append_right hlen_w]
        simp only [hsub, List.getElem_map]
        rw [iht w a' b hw (by omega) hb hrem_len]
        rw [Nat.succ_mul]; omega
  apply List.ext_getElem (by omega)
  intro m hm1 hm2
  have hm_qr : m < q * r' := by omega
  let a := m / r'
  let b := m % r'
  have ha_lt : a < q := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hm_qr)
  have hb_lt : b < r' := Nat.mod_lt m hr'
  have hm_eq : m = a * r' + b := by
    have := Nat.div_add_mod m r'; rw [Nat.mul_comm] at this; exact this.symm
  have hb_len_w : b < (oneIndices (dStar p r')).length := by
    rw [oneIndices_length, dStar_ones p r' hp (by omega)]; exact hb_lt
  have h1 : (oneIndices (dStar (q * p) (q * r')))[m]'hm1 = m * (q * p) / (q * r') :=
    dStar_oneIndices_eq (q * p) (q * r') m (Nat.mul_pos hq hr') hqr'p hm_qr
  have hidx_eq : m = a * (oneIndices (dStar p r')).length + b := by
    rw [oneIndices_length, dStar_ones p r' hp (by omega)]; exact hm_eq
  have h2_raw := hi_repeat_get q (dStar p r') a b (by rw [dStar_length]; exact hp) ha_lt hb_len_w
    (by rw [← hidx_eq]; exact hm2)
  have h2 : (oneIndices (repeatWord q (dStar p r')))[m]'hm2 = a * p + b * p / r' := by
    have hlen_ds : (dStar p r').length = p := dStar_length p r'
    have hidx_ds : (oneIndices (dStar p r'))[b]'hb_len_w = b * p / r' :=
      dStar_oneIndices_eq p r' b hr' (by omega) hb_lt
    have hcong : (oneIndices (repeatWord q (dStar p r')))[m]'hm2 =
        (oneIndices (repeatWord q (dStar p r')))[a * (oneIndices (dStar p r')).length + b]'(by
          rw [← hidx_eq]; exact hm2) := by congr 1
    rw [hcong, h2_raw, hlen_ds, hidx_ds]
  rw [h1, h2, hm_eq]
  have hnum : (a * r' + b) * (q * p) = (q * r') * (a * p) + q * (b * p) := by
    rw [Nat.add_mul]
    have h1 : a * r' * (q * p) = (q * r') * (a * p) := by ac_rfl
    have h2 : b * (q * p) = q * (b * p) := by ac_rfl
    rw [h1, h2]
  rw [hnum, Nat.mul_add_div (Nat.mul_pos hq hr')]
  have hdiv_q : q * (b * p) / (q * r') = b * p / r' := Nat.mul_div_mul_left (b * p) r' hq
  rw [hdiv_q]

private theorem rotL_repeatWord_w20 (s q : Nat) (w : List Bool) (hw : 0 < w.length) :
    rotL s (repeatWord q w) = repeatWord q (rotL (s % w.length) w) := by
  cases q with
  | zero => simp [repeatWord, rotL]
  | succ q' =>
    have hq_pos : 1 ≤ q' + 1 := by omega
    have hlen_r : ∀ (t : Nat) (u : List Bool), (repeatWord t u).length = t * u.length := by
      intro t u; induction t with | zero => simp [repeatWord] | succ t ih =>
        simp [repeatWord, List.length_append, ih, Nat.succ_mul, Nat.add_comm]
    have hlen_lhs : (rotL s (repeatWord (q' + 1) w)).length = (q' + 1) * w.length := by
      rw [rotL_length, hlen_r]
    have hlen_rhs : (repeatWord (q' + 1) (rotL (s % w.length) w)).length = (q' + 1) * w.length := by
      rw [hlen_r, rotL_length]
    have hlen_rw : 0 < (rotL (s % w.length) w).length := by rw [rotL_length]; exact hw
    have hlen_rw0 : 0 < (repeatWord (q' + 1) w).length := by rw [hlen_r]; exact Nat.mul_pos hq_pos hw
    apply List.ext_getElem (by omega)
    intro j hj1 hj2
    rw [rotL_getElem s (repeatWord (q' + 1) w) j hj1,
        ← getElem!_pos (repeatWord (q' + 1) w) ((s + j) % (repeatWord (q' + 1) w).length) (by
          rw [rotL_length] at hj1; exact Nat.mod_lt _ hlen_rw0),
        ← getElem!_pos (repeatWord (q' + 1) (rotL (s % w.length) w)) j hj2]
    rw [repeatWord_getElem_w20 (q' + 1) w ((s + j) % (repeatWord (q' + 1) w).length) hw (by
      exact Nat.mod_lt _ hlen_rw0)]
    rw [repeatWord_getElem_w20 (q' + 1) (rotL (s % w.length) w) j hlen_rw hj2]
    rw [rotL_length, hlen_r]
    rw [getElem!_pos (rotL (s % w.length) w) (j % w.length) (by rw [rotL_length]; exact Nat.mod_lt _ hw),
        rotL_getElem (s % w.length) w (j % w.length) (by rw [rotL_length]; exact Nat.mod_lt _ hw),
        ← getElem!_pos w _ (Nat.mod_lt _ hw)]
    congr 1
    have hmod_qp : ((s + j) % ((q' + 1) * w.length)) % w.length = (s + j) % w.length := by
      have hdiv := Nat.div_add_mod (s + j) ((q' + 1) * w.length)
      have heq : (s + j) % ((q' + 1) * w.length) + ((s + j) / ((q' + 1) * w.length) * (q' + 1)) * w.length = s + j := by
        rw [Nat.mul_assoc, Nat.mul_comm ((s + j) / ((q' + 1) * w.length)) ((q' + 1) * w.length)]
        omega
      conv => rhs; rw [← heq]
      rw [Nat.add_mul_mod_self_right]
    rw [hmod_qp, Nat.add_mod s j w.length, Nat.add_mod (s % w.length) (j % w.length) w.length,
        Nat.mod_mod, Nat.mod_mod]

private theorem foldl_min_le_init_w20 {α : Type} (g : α → Nat) (xs : List α) (acc : Nat) :
    xs.foldl (fun a x => Nat.min a (g x)) acc ≤ acc := by
  induction xs generalizing acc with
  | nil => exact Nat.le_refl acc
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (ih (Nat.min acc (g x))) (Nat.min_le_left _ _)

private theorem foldl_min_le_mem_w20 {α : Type} (g : α → Nat) (xs : List α) (acc : Nat)
    {x0 : α} (hx : x0 ∈ xs) :
    xs.foldl (fun a x => Nat.min a (g x)) acc ≤ g x0 := by
  induction xs generalizing acc with
  | nil => simp at hx
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact Nat.le_trans (foldl_min_le_init_w20 g xs (Nat.min acc (g x0))) (Nat.min_le_right _ _)
    · exact ih (Nat.min acc (g x)) hx'

private theorem deltaCyc_le_l1Dist_rotL_w20 (p r' : Nat) (w : List Bool) (s1 s2 : Nat)
    (hs1 : s1 < p) (hs2 : s2 < p) :
    deltaCyc p r' w ≤ l1DistNat (oneIndices (rotL s1 w)) (oneIndices (rotL s2 (dStar p r'))) := by
  dsimp only [deltaCyc]
  let ds := dStar p r'
  let rotsD := (List.range p).map fun s => oneIndices (rotL s w)
  let rotsS := (List.range p).map fun s => oneIndices (rotL s ds)
  let inner : List Nat → Nat → List Nat → Nat :=
    fun is1 acc _ => rotsS.foldl (fun acc2 is2 => Nat.min acc2 (l1DistNat is1 is2)) acc
  have houter_le_init : ∀ (xs : List (List Nat)) (acc : Nat),
      xs.foldl (fun a is1 => rotsS.foldl (fun a2 is2 => Nat.min a2 (l1DistNat is1 is2)) a) acc ≤ acc := by
    intro xs acc
    induction xs generalizing acc with
    | nil => exact Nat.le_refl acc
    | cons x xs ih =>
      simp only [List.foldl_cons]
      exact Nat.le_trans (ih _) (foldl_min_le_init_w20 (fun is2 => l1DistNat x is2) rotsS acc)
  have houter_le_mem : ∀ (xs : List (List Nat)) (acc : Nat) (is1 is2 : List Nat),
      is1 ∈ xs → is2 ∈ rotsS →
      xs.foldl (fun a x => rotsS.foldl (fun a2 y => Nat.min a2 (l1DistNat x y)) a) acc ≤ l1DistNat is1 is2 := by
    intro xs acc is1 is2 h1 h2
    induction xs generalizing acc with
    | nil => simp at h1
    | cons x xs ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp h1 with rfl | h1'
      · exact Nat.le_trans (houter_le_init xs _) (foldl_min_le_mem_w20 (fun y => l1DistNat is1 y) rotsS acc h2)
      · exact ih _ h1'
  have hm1 : oneIndices (rotL s1 w) ∈ rotsD :=
    List.mem_map.mpr ⟨s1, List.mem_range.mpr hs1, rfl⟩
  have hm2 : oneIndices (rotL s2 ds) ∈ rotsS :=
    List.mem_map.mpr ⟨s2, List.mem_range.mpr hs2, rfl⟩
  exact houter_le_mem rotsD (p * r') _ _ hm1 hm2

theorem repeatWord_inSwapNeighborhood_scaled
    (k q p r' : Nat) (w : List Bool)
    (hq : 1 ≤ q) (hp : 1 ≤ p) (hr' : 1 ≤ r') (hrp : r' < p)
    (hw_len : w.length = p) (hw_ones : ones w = r')
    (hnb : InSwapNeighborhood k (q * p) (q * r') (repeatWord q w)) :
    ∃ kp : Nat, q * kp ≤ k ∧ InSwapNeighborhood kp p r' w := by
  rcases hnb with ⟨s, hs, k', hk', hsteps⟩
  rw [dStar_repeatWord_w20 q p r' hq hr' hrp,
      rotL_repeatWord_w20 s q (dStar p r') (by rw [dStar_length]; exact hp)] at hsteps
  obtain ⟨phi, hper_qp, hcons_qp, hsum_qp⟩ := cyclicSwapSteps_exists_flow_w20 k' _ _ hsteps
  let u0 := rotL (s % (dStar p r').length) (dStar p r')
  have hu0_len : u0.length = p := by rw [rotL_length, dStar_length]
  have hu0_ones : ones u0 = r' := by rw [ones_rotL, dStar_ones p r' hp (by omega)]
  have hlen_qp : (repeatWord q u0).length = q * p := by
    have h : ∀ t (x : List Bool), (repeatWord t x).length = t * x.length := by
      intro t x; induction t with | zero => simp [repeatWord] | succ t ih =>
        simp [repeatWord, List.length_append, ih, Nat.succ_mul, Nat.add_comm]
    rw [h, hu0_len]
  have hlen_wqp : (repeatWord q w).length = q * p := by
    have h : ∀ t (x : List Bool), (repeatWord t x).length = t * x.length := by
      intro t x; induction t with | zero => simp [repeatWord] | succ t ih =>
        simp [repeatWord, List.length_append, ih, Nat.succ_mul, Nat.add_comm]
    rw [h, hw_len]
  rw [hlen_qp] at hper_qp hcons_qp hsum_qp
  have hqp_pos : 0 < q * p := Nat.mul_pos hq hp
  have hstep_p : ∀ e, phi ((e + 1) % (q * p)) - phi (e % (q * p)) =
      boolInt_w20 (u0[(e + 1) % p]!) - boolInt_w20 (w[(e + 1) % p]!) := by
    intro e
    have h1 := hcons_qp e
    have he_mod1 : (e + 1) % (q * p) < (repeatWord q u0).length := by
      rw [hlen_qp]; exact Nat.mod_lt _ hqp_pos
    have he_mod2 : (e + 1) % (q * p) < (repeatWord q w).length := by
      rw [hlen_wqp]; exact Nat.mod_lt _ hqp_pos
    rw [repeatWord_getElem_w20 q u0 _ (by omega) he_mod1,
        repeatWord_getElem_w20 q w _ (by omega) he_mod2] at h1
    have hmod_p : ((e + 1) % (q * p)) % p = (e + 1) % p := by
      have hdiv := Nat.div_add_mod (e + 1) (q * p)
      have heq : (e + 1) % (q * p) + ((e + 1) / (q * p) * q) * p = e + 1 := by
        rw [Nat.mul_assoc]
        rw [Nat.mul_comm ((e + 1) / (q * p)) (q * p)]
        omega
      conv => rhs; rw [← heq]
      rw [Nat.add_mul_mod_self_right]
    rw [hu0_len, hw_len] at h1
    rwa [hmod_p] at h1
  have hphi_take : ∀ (n e : Nat), n ≤ p →
      phi ((e + n) % (q * p)) - phi (e % (q * p)) =
        (ones ((rotL (e + 1) u0).take n) : Int) - (ones ((rotL (e + 1) w).take n) : Int) := by
    intro n
    induction n with
    | zero => intro e _; simp [ones]
    | succ n ihn =>
      intro e hn
      have ihn' := ihn e (by omega)
      have hs := hstep_p (e + n)
      have he1 : (e + n + 1) % (q * p) = (e + (n + 1)) % (q * p) := by rw [Nat.add_assoc]
      have htake_u : ones ((rotL (e + 1) u0).take (n + 1)) =
          ones ((rotL (e + 1) u0).take n) + (if u0[(e + n + 1) % p]! then 1 else 0) := by
        have hl : n < (rotL (e + 1) u0).length := by rw [rotL_length, hu0_len]; omega
        rw [ones_take_succ_eq_w20 _ n hl]
        congr 1
        have hget := rotL_getElem (e + 1) u0 n hl
        have hlt_u : (e + 1 + n) % u0.length < u0.length := Nat.mod_lt _ (by omega)
        rw [hget, ← getElem!_pos u0 ((e + 1 + n) % u0.length) hlt_u, hu0_len,
            show e + 1 + n = e + n + 1 by omega]
      have htake_w : ones ((rotL (e + 1) w).take (n + 1)) =
          ones ((rotL (e + 1) w).take n) + (if w[(e + n + 1) % p]! then 1 else 0) := by
        have hl : n < (rotL (e + 1) w).length := by rw [rotL_length, hw_len]; omega
        rw [ones_take_succ_eq_w20 _ n hl]
        congr 1
        have hget := rotL_getElem (e + 1) w n hl
        have hlt_w : (e + 1 + n) % w.length < w.length := Nat.mod_lt _ (by omega)
        rw [hget, ← getElem!_pos w ((e + 1 + n) % w.length) hlt_w, hw_len,
            show e + 1 + n = e + n + 1 by omega]
      rw [he1] at hs
      rw [htake_u, htake_w]
      have hcu : (↑(if u0[(e + n + 1) % p]! then (1 : Nat) else 0) : Int) =
          boolInt_w20 u0[(e + n + 1) % p]! := by cases u0[(e + n + 1) % p]! <;> rfl
      have hcw : (↑(if w[(e + n + 1) % p]! then (1 : Nat) else 0) : Int) =
          boolInt_w20 w[(e + n + 1) % p]! := by cases w[(e + n + 1) % p]! <;> rfl
      rw [Int.natCast_add, Int.natCast_add, hcu, hcw]
      omega
  have hper_p : ∀ e, phi (e + p) = phi e := by
    intro e
    have hp_eq := hphi_take p e (Nat.le_refl p)
    have htu : (rotL (e + 1) u0).take p = rotL (e + 1) u0 := by
      apply List.take_of_length_le; rw [rotL_length, hu0_len]; exact Nat.le_refl p
    have htw : (rotL (e + 1) w).take p = rotL (e + 1) w := by
      apply List.take_of_length_le; rw [rotL_length, hw_len]; exact Nat.le_refl p
    rw [htu, htw, ones_rotL (e + 1) u0, ones_rotL (e + 1) w, hu0_ones, hw_ones] at hp_eq
    have hmod_eq : ∀ x, phi (x % (q * p)) = phi x := by
      intro x
      have heq : (x / (q * p)) * (q * p) + x % (q * p) = x := by
        have := Nat.div_add_mod x (q * p); rw [Nat.mul_comm] at this; exact this
      have hmul : ∀ t y, phi (t * (q * p) + y) = phi y := by
        intro t
        induction t with
        | zero => intro y; simp
        | succ t iht =>
          intro y
          rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm (q * p) y, ← Nat.add_assoc, hper_qp, iht]
      conv => rhs; rw [← heq, hmul]
    rw [hmod_eq (e + p), hmod_eq e] at hp_eq
    omega
  have hq_sum_le : q * sumAbsNat_w20 p phi ≤ k := by
    rw [sumAbsNat_period_le_w20 p q phi hper_p]
    omega
  obtain ⟨j0, hj0_lt, hj0_le⟩ := exists_median_shift_le_w20 p hp phi
  let psi : Nat → Int := fun t => phi t - phi j0
  have hpsi_sum : sumAbsNat_w20 p psi ≤ sumAbsNat_w20 p phi := hj0_le
  have hpsi_per : ∀ e, psi (e + p) = psi e := fun e => by
    dsimp [psi]; rw [hper_p]
  have hpsi_rot_sum : sumAbsNat_w20 p (fun t => psi (j0 + 1 + t)) ≤ sumAbsNat_w20 p phi := by
    rw [sumAbsNat_rot_eq_w20 p (j0 + 1) psi hpsi_per hp]
    exact hpsi_sum
  let u1 := rotL (j0 + 1) u0
  let w1 := rotL (j0 + 1) w
  have hpsi_take : ∀ t < p,
      psi (j0 + 1 + t) = (ones (u1.take (t + 1)) : Int) - (ones (w1.take (t + 1)) : Int) := by
    intro t ht
    have h := hphi_take (t + 1) j0 (by omega)
    have hmod_eq : ∀ x, phi (x % (q * p)) = phi x := by
      intro x
      have heq : (x / (q * p)) * (q * p) + x % (q * p) = x := by
        have := Nat.div_add_mod x (q * p); rw [Nat.mul_comm] at this; exact this
      have hmul : ∀ m y, phi (m * (q * p) + y) = phi y := by
        intro m
        induction m with
        | zero => intro y; simp
        | succ m ihm =>
          intro y
          rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm (q * p) y, ← Nat.add_assoc, hper_qp, ihm]
      conv => rhs; rw [← heq, hmul]
    rw [hmod_eq, hmod_eq] at h
    dsimp [psi, u1, w1]
    have hadd : j0 + (t + 1) = j0 + 1 + t := by omega
    rwa [hadd] at h
  have hsum_take_le : sumAbsNat_w20 p (fun t => (ones (u1.take (t + 1)) : Int) - (ones (w1.take (t + 1)) : Int)) ≤
      sumAbsNat_w20 p phi := by
    have hcongr : sumAbsNat_w20 p (fun t => (ones (u1.take (t + 1)) : Int) - (ones (w1.take (t + 1)) : Int)) =
        sumAbsNat_w20 p (fun t => psi (j0 + 1 + t)) := by
      have hrec : ∀ m, m ≤ p →
          sumAbsNat_w20 m (fun t => (ones (u1.take (t + 1)) : Int) - (ones (w1.take (t + 1)) : Int)) =
            sumAbsNat_w20 m (fun t => psi (j0 + 1 + t)) := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ihm => simp only [sumAbsNat_w20, ihm (by omega), hpsi_take m (by omega)]
      exact hrec p (Nat.le_refl p)
    rw [hcongr]; exact hpsi_rot_sum
  have hl_u1w1 : u1.length = w1.length := by simp [u1, w1, rotL_length, hu0_len, hw_len]
  have ho_u1w1 : ones u1 = ones w1 := by simp [u1, w1, ones_rotL, hu0_ones, hw_ones]
  have hl1_le : l1DistNat (oneIndices u1) (oneIndices w1) ≤ sumAbsNat_w20 p phi := by
    have hsum_eq := sum_take_diff_eq_l1Dist_w20 u1 w1 hl_u1w1 ho_u1w1
    rw [rotL_length, hu0_len] at hsum_eq
    omega
  let kp := deltaCyc p r' w
  have hu1_rot : u1 = rotL ((s % (dStar p r').length + (j0 + 1)) % p) (dStar p r') := by
    dsimp [u1, u0]
    rw [rotL_add, ← rotL_mod (s % (dStar p r').length + (j0 + 1)) (dStar p r'), dStar_length]
  have hw1_rot : w1 = rotL ((j0 + 1) % p) w := by
    dsimp [w1]
    rw [← rotL_mod (j0 + 1) w, hw_len]
  have hkp_le_l1 : kp ≤ l1DistNat (oneIndices u1) (oneIndices w1) := by
    rw [hu1_rot, hw1_rot, l1DistNat_symm_w20]
    exact deltaCyc_le_l1Dist_rotL_w20 p r' w ((j0 + 1) % p) ((s % (dStar p r').length + (j0 + 1)) % p)
      (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)
  have hqkp : q * kp ≤ k := by
    have hle1 : q * kp ≤ q * sumAbsNat_w20 p phi := Nat.mul_le_mul_left q (Nat.le_trans hkp_le_l1 hl1_le)
    omega
  exact ⟨kp, hqkp, deltaCyc_le_imp_inSwapNeighborhood kp p r' w hp hr' hrp hw_len hw_ones (Nat.le_refl kp)⟩

theorem neighborhood_cycle_minimal_period_reduction_scaled
    (k N r x0 : Nat) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hnb : InSwapNeighborhood k N r (parityWord N x0)) :
    ∃ (p r' q kp : Nat),
      1 ≤ r' ∧ r' < p ∧ 1 ≤ q ∧
      N = q * p ∧ r = q * r' ∧ q * kp ≤ k ∧
      iterT p x0 = x0 ∧ oddCount p x0 = r' ∧
      (∀ j < p, 2 ≤ iterT j x0) ∧
      (∀ i j, i < j → j < p → iterT i x0 ≠ iterT j x0) ∧
      InSwapNeighborhood kp p r' (parityWord p x0) := by
  have hN : 1 ≤ N := by omega
  let P : Nat → Bool := fun j => decide (iterT j x0 = x0)
  have hnot_none : minWhereAux_w20 P 1 N ≠ none := by
    intro hnone
    have hN_f := (minWhereAux_spec_w20 P N 1).2 hnone N (by omega) (by omega)
    dsimp [P] at hN_f
    rw [hcyc] at hN_f
    simp at hN_f
  cases hm : minWhereAux_w20 P 1 N with
  | none => exact absurd hm hnot_none
  | some p =>
    obtain ⟨hp1, hpN1, hp_true, hp_min⟩ := (minWhereAux_spec_w20 P N 1).1 p hm
    dsimp [P] at hp_true
    have hcp : iterT p x0 = x0 := of_decide_eq_true hp_true
    have hp_leN : p ≤ N := by omega
    have hmin_p : ∀ j < p, 2 ≤ iterT j x0 := fun j hj => hmin j (by omega)
    have hprim : ∀ i j, i < j → j < p → iterT i x0 ≠ iterT j x0 := by
      intro i j hij hjp heq
      have hsub : 1 ≤ j - i := by omega
      have hlt_p : j - i < p := by omega
      have hcyc_sub : iterT (j - i) x0 = x0 := by
        calc iterT (j - i) x0 = iterT (j - i) (iterT N x0) := by rw [hcyc]
          _ = iterT (N - i + j) x0 := by rw [← iterT_add_w20]; congr 1; omega
          _ = iterT (N - i) (iterT j x0) := by rw [Nat.add_comm, iterT_add_w20]
          _ = iterT (N - i) (iterT i x0) := by rw [heq]
          _ = iterT (i + (N - i)) x0 := (iterT_add_w20 i (N - i) x0).symm
          _ = iterT N x0 := by congr 1; omega
          _ = x0 := hcyc
      have hf := hp_min (j - i) hsub hlt_p
      dsimp [P] at hf
      rw [hcyc_sub] at hf
      simp at hf
    have hp_dvd : N % p = 0 := by
      apply Classical.byContradiction
      intro hnz
      have h1 : 1 ≤ N % p := Nat.pos_of_ne_zero hnz
      have hlt : N % p < p := Nat.mod_lt N hp1
      have hcm : iterT (N % p) x0 = x0 := by
        rw [← iterT_mod_cyc_w20 hp1 hcp N]; exact hcyc
      have hf := hp_min (N % p) h1 hlt
      dsimp [P] at hf
      rw [hcm] at hf
      simp at hf
    let q := N / p
    have hNq : N = q * p := by
      have := Nat.div_add_mod N p
      rw [hp_dvd, Nat.add_zero, Nat.mul_comm] at this
      exact this.symm
    have hq_pos : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with h0 | hpq
      · rw [h0, Nat.zero_mul] at hNq; omega
      · exact hpq
    let r' := oddCount p x0
    have hcyc_mul : ∀ t : Nat, iterT (t * p) x0 = x0 := by
      intro t
      induction t with
      | zero => simp [iterT]
      | succ m ihm => rw [Nat.succ_mul, iterT_add_w20, ihm, hcp]
    have hr_mul : oddCount (q * p) x0 = q * oddCount p x0 := by
      have hgen : ∀ t : Nat, oddCount (t * p) x0 = t * oddCount p x0 := by
        intro t
        induction t with
        | zero => simp [oddCount]
        | succ t ih => rw [Nat.succ_mul t p, oddCount_add_w20 (t * p) p x0, hcyc_mul t, ih, Nat.succ_mul t]
      exact hgen q
    have hr_eq : r = q * r' := by
      rw [← hodd, hNq]; exact hr_mul
    have hr'_pos : 1 ≤ r' := by
      rcases Nat.eq_zero_or_pos r' with h0 | hpr
      · rw [h0, Nat.mul_zero] at hr_eq; omega
      · exact hpr
    have hr'p : r' < p := by
      have : q * r' < q * p := by rw [← hr_eq, ← hNq]; exact hrN
      apply Classical.byContradiction
      intro hle
      have : q * p ≤ q * r' := Nat.mul_le_mul_left q (by omega)
      omega
    have hpw_eq : parityWord N x0 = repeatWord q (parityWord p x0) := by
      rw [hNq]
      have hpw_gen : ∀ m, parityWord (m * p) x0 = repeatWord m (parityWord p x0) := by
        intro m
        induction m with
        | zero => simp [parityWord, repeatWord]
        | succ m ihm =>
          have hadd : ∀ a b y, parityWord (a + b) y = parityWord a y ++ parityWord b (iterT a y) := by
            intro a b y
            induction b with
            | zero => simp [parityWord]
            | succ b ihb =>
              rw [← Nat.add_assoc, parityWord, parityWord, ihb, List.append_assoc]
              congr 1
              simp [parity, iterT_add_w20]
          rw [Nat.succ_mul, hadd (m * p) p x0, hcyc_mul m, ihm]
          have hcomm : ∀ t (w : List Bool), repeatWord t w ++ w = w ++ repeatWord t w := by
            intro t w
            induction t with
            | zero => simp [repeatWord]
            | succ t iht =>
              simp only [repeatWord, List.append_assoc]
              rw [iht]
          exact hcomm m (parityWord p x0)
      exact hpw_gen q
    have hnb_rep : InSwapNeighborhood k (q * p) (q * r') (repeatWord q (parityWord p x0)) := by
      rw [← hNq, ← hr_eq, ← hpw_eq]
      exact hnb
    obtain ⟨kp, hqkp, hnb_p⟩ := repeatWord_inSwapNeighborhood_scaled k q p r' (parityWord p x0)
      hq_pos hp1 hr'_pos hr'p (parityWord_length p x0) (ones_parityWord p x0) hnb_rep
    exact ⟨p, r', q, kp, hr'_pos, hr'p, hq_pos, hNq, hr_eq, hqkp, hcp, rfl, hmin_p, hprim, hnb_p⟩


private theorem K_Farey_spec_le_w20 {r k : Nat} (hk_pos : 1 ≤ k) (hk : k ≤ K_Farey r) :
    12 * (k + 1) * (2 * k + 64) ≤ 19 * r := by
  unfold K_Farey at hk
  have hs_ge : 2 * k + 33 ≤ natSqrt ((19 * r + 5766) / 6) := by omega
  have hsq : (2 * k + 33) ^ 2 ≤ (19 * r + 5766) / 6 := le_natSqrt_iff.mp hs_ge
  have hsq1 : (2 * k + 33) ^ 2 = 4 * k ^ 2 + 132 * k + 1089 := by
    rw [nat_lin_sq_plus 2 k 33]
  have hsq2 : 12 * (k + 1) * (2 * k + 64) = 24 * k ^ 2 + 792 * k + 768 := by
    rw [Nat.mul_assoc 12, nat_quad_12 1 64 k, Nat.mul_add, Nat.mul_add]
    omega
  have hdiv6 : 6 * ((19 * r + 5766) / 6) ≤ 19 * r + 5766 := Nat.mul_div_le (19 * r + 5766) 6
  omega

private theorem nat_max_le_or_w20 {x y z : Nat} (h : x ≤ Nat.max y z) : x ≤ y ∨ x ≤ z := by
  change x ≤ max y z at h
  rw [Nat.max_def] at h
  by_cases hyz : y ≤ z
  · rw [if_pos hyz] at h; exact Or.inr h
  · rw [if_neg hyz] at h; exact Or.inl h

-- ============================================================
-- Section 4: Theorem T4 (Growing Neighborhood Exclusion)
-- ============================================================

theorem theorem_T4_unconditional_below
    (k N r x0 : Nat) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hnb : InSwapNeighborhood k N r (parityWord N x0))
    (hbelow : 2 * r ≤ N ∨ (r < 623217985 ∧ (k ≤ 10 ∨ 12 * (k + 1) * (2 * k + 64) ≤ 19 * r))) : False := by
  rcases hbelow with h2r | ⟨hr_lt, hk_le10 | hfarey⟩
  · exact cycle_ge_2r_exclusion N r x0 hr hrN h2r hcyc hodd hmin
  · exact theorem_T3_unconditional_below k N r x0 hk_le10 hr hrN hcyc hodd hmin hnb (Or.inr hr_lt)
  · obtain ⟨p, r', q, kp, hr', hr'p, hq, hNq, hr_eq, hqkp, hcp, hoddp, hminp, hprim, hnbp⟩ :=
      neighborhood_cycle_minimal_period_reduction_scaled k N r x0 hr hrN hcyc hodd hmin hnb
    by_cases h2r' : 2 * r' ≤ p
    · exact cycle_ge_2r_exclusion p r' x0 hr' hr'p h2r' hcp hoddp hminp
    · have hlt2r : p < 2 * r' := by omega
      have hr'_lt : r' < 623217985 := by
        have hle : r' ≤ q * r' := Nat.le_mul_of_pos_left r' hq
        omega
      by_cases hkp10 : kp ≤ 10
      · exact theorem_T3_unconditional_below kp p r' x0 hkp10 hr' hr'p hcp hoddp hminp hnbp (Or.inr hr'_lt)
      · have hkp11 : 11 ≤ kp := by omega
        have hfarey_p : 12 * (kp + 1) * (2 * kp + 64) ≤ 19 * r' := by
          by_cases hq1 : q = 1
          · subst hq1
            rw [Nat.one_mul] at hqkp hr_eq
            have h1 : kp + 1 ≤ k + 1 := by omega
            have h2 : 2 * kp + 64 ≤ 2 * k + 64 := by omega
            have h3 : 12 * (kp + 1) * (2 * kp + 64) ≤ 12 * (k + 1) * (2 * k + 64) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 12 h1) h2
            omega
          · have hq2 : 2 ≤ q := by omega
            have hsc := quad_farey_scale_w20 q kp hq2 hkp11
            have h1 : q * kp + 1 ≤ k + 1 := by omega
            have h2 : 2 * (q * kp) + 64 ≤ 2 * k + 64 := by omega
            have h3 : 12 * (q * kp + 1) * (2 * (q * kp) + 64) ≤ 12 * (k + 1) * (2 * k + 64) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 12 h1) h2
            have h4 : q * (12 * (kp + 1) * (2 * kp + 64)) ≤ q * (19 * r') := by
              have hqr : 19 * r = q * (19 * r') := by
                rw [hr_eq, ← Nat.mul_assoc, Nat.mul_comm 19 q, Nat.mul_assoc]
              omega
            apply Classical.byContradiction
            intro hgt
            have hlt : 19 * r' < 12 * (kp + 1) * (2 * kp + 64) := by omega
            have hlt_q := Nat.mul_lt_mul_of_pos_left hlt hq
            omega
        exact farey_k_le_exclusion kp p r' x0 hr' hr'p hlt2r hcp hoddp hprim hminp hnbp hr'_lt hfarey_p

theorem theorem_T4_growing_neighborhood_exclusion
    (hlog : Log23IrrationalityMeasure 14 458)
    (k N r x0 : Nat) (hk : k ≤ K_trackX r) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hnb : InSwapNeighborhood k N r (parityWord N x0)) : False := by
  obtain ⟨p, r', q, kp, hr', hr'p, hq, hNq, hr_eq, hqkp, hcp, hoddp, hminp, hprim, hnbp⟩ :=
    neighborhood_cycle_minimal_period_reduction_scaled k N r x0 hr hrN hcyc hodd hmin hnb
  by_cases h2r' : 2 * r' ≤ p
  · exact cycle_ge_2r_exclusion p r' x0 hr' hr'p h2r' hcp hoddp hminp
  · have hlt2r : p < 2 * r' := by omega
    have hkp_le : kp ≤ K_trackX r' := by
      by_cases hq1 : q = 1
      · subst hq1
        rw [Nat.one_mul] at hqkp hr_eq
        rw [← hr_eq]
        omega
      · have hq2 : 2 ≤ q := by omega
        have hscale := kappa_nonprimitive_scaling q r' hq2 hr'
        have hkap_r : K_trackX r + 1 = kappa_trackX (q * r') := by
          rw [hr_eq]; rfl
        have hqkp_lt : q * kp < q * kappa_trackX r' := by
          have h11 : 11 ≤ kappa_trackX r' := kappa_trackX_ge_11 r'
          have hpos : 0 < q * kappa_trackX r' := Nat.mul_pos hq (by omega)
          omega
        have hkp_lt : kp < kappa_trackX r' := by
          apply Classical.byContradiction
          intro hge
          have hle : kappa_trackX r' ≤ kp := by omega
          have hmul := Nat.mul_le_mul_left q hle
          omega
        unfold kappa_trackX at hkp_lt
        omega
    by_cases hkp10 : kp ≤ 10
    · exact theorem_T3_neighborhood_exclusion hlog kp p r' x0 hkp10 hr' hr'p hcp hoddp hminp hnbp
    · have hkp11 : 11 ≤ kp := by omega
      by_cases hr'_lt : r' < 623217985
      · rw [K_trackX, if_pos hr'_lt] at hkp_le
        have hkp_max : kp ≤ Nat.max (K_Farey r') (K_closed_mono r') := by
          rcases nat_max_le_or_w20 hkp_le with h10 | hrest
          · omega
          · exact hrest
        rcases nat_max_le_or_w20 hkp_max with hkf | hcm
        · exact farey_k_le_exclusion kp p r' x0 hr' hr'p hlt2r hcp hoddp hprim hminp hnbp hr'_lt
            (K_Farey_spec_le_w20 (by omega) hkf)
        · exact rhin_closed_mono_primitive hlog kp p r' x0 hr' hr'p hlt2r hcp hoddp hprim hminp hnbp hcm
      · rw [K_trackX, if_neg hr'_lt] at hkp_le
        have hcm : kp ≤ K_closed_mono r' := by
          rcases nat_max_le_or_w20 hkp_le with h10 | hrest
          · omega
          · exact hrest
        exact rhin_closed_mono_primitive hlog kp p r' x0 hr' hr'p hlt2r hcp hoddp hprim hminp hnbp hcm

end CollatzResearch
