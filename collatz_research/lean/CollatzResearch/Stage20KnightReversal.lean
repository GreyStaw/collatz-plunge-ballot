import CollatzResearch.Stage19ChristoffelExtremal

/-!
# Stage 20 Track V: Knight Reversal Method, Unconditional High-Cycle Exclusion & Pirillo Boundary (`Stage20KnightReversal.lean`, Module #106)

Pure-`Init` Lean `v4.14.0` formalization (zero external axioms, zero Mathlib) of
`ADMITTED_FOR_LEAN.module_106_knight_reversal` (`theory/48RT_ADMISSION_VERDICT.md §§3, 5`):

1. **`S20-V1-Helpers`** (Tier 1, `(d)`):
   - `pow2_sub_pow3_eq_one_iff` (`2^N - 3^r = 1 ↔ N = 2 ∧ r = 1` for `1 ≤ r < N`),
   - `coprime_pow2_sub_pow3_six` (`Nat.gcd (2^N - 3^r) 2 = 1 ∧ Nat.gcd (2^N - 3^r) 3 = 1`).
2. **`S20-V1-SingleSwapObstruction`** (Tier 1, `(a)`):
   - `single_swap_rotation_obstruction`: excludes ALL nontrivial positive-integer `T`-cycles
     (`∀ j < N, 2 ≤ iterT j x0`) whose parity word has two cyclic rotations differing by a
     single adjacent swap `10 ↔ 01` (`d1 ++ [true, false] ++ d2` and `d1 ++ [false, true] ++ d2`),
     generalizing Knight (2023/2026) Theorem 5.4 and Example 5.5 via `cycle_rotL_trajectory`
     and `wordC_swap`.
3. **`S20-V2-ChristoffelCombinatorics`** (Tier 1, `(d)`):
   - `ceil_add_floor_compl`, `dStar_reverse_eq_dChrLo`, `dStar_ends`,
     `dStar_dChrLo_inner_eq`, `christoffel_1u0_0u1`, `christoffel_inner_palindrome`,
     `christoffel_swap_pair_exists`: pure `List Bool` / `Nat` reversal-rotation and
     palindromic-interior proof that every coprime `dStar N r` orbit contains a swap pair
     `u ++ [false, true]` and `u ++ [true, false]`.
4. **`S20-V3-KnightUnconditional`** (Tier 1, `(a)`):
   - `knight_no_nontrivial_high_cycle_unconditional`: unconditional pure-`Init` exclusion of
     ALL nontrivial positive-integer Christoffel high cycles for ALL `1 ≤ r < N` (both
     `gcd(N, r) = 1` and `gcd(N, r) > 1`, zero `Log23IrrationalityMeasure`, zero Barina),
     combining `S20-V1`, `S20-V2`, and Stage 19 `knight_nonprimitive_reduction` (superseding
     Stage 19's Tier-2 Rhin route while keeping Stage 19 declarations intact).
   - `knight_unconditional_anchors`: Stage 19 bridges (`parityWord`, `wordC`, `dStar`,
     `knight_nonprimitive_reduction`) and control anchors (`(2,1)` `x0=1`, `3n-1` `5`, `5n+1`
     `13`, `ℚ ∩ ℤ_{(2)}` `101/47` and `319/13`; omitting any `deltaCyc = 4` claim for `211/13`
     per `RT-VW-3`).
5. **`S20-V4-NoGo30-PirilloBoundary`** (Tier 1, `(c)`, **`No-Go #30`**):
   - `pirillo_single_swap_iff_primitive_christoffel`: 100% self-contained proof that a binary
     word `W` (`1 ≤ r < N`) admits a single-swap rotation pair if and only if
     `Nat.gcd N r = 1 ∧ IsInChristoffelOrbit N r W` (hence `S20-V1` cannot alone cover `k ≥ 1`
     or non-primitive words).
   - Attribution note: Pirillo (1999) citation is tagged **`UNVERIFIED_SOURCE`** (source PDF
     absent from `literature/`); the proof below is self-contained in `Init`, includes local
     copies of `dStar_gcd_prim_period` and `rotL_inv_exists` (`RT-VW-4`), and explicitly
     case-splits `m = N - 1` vs `m < N - 1` (`RT-VW-5`).
-/

namespace CollatzResearch

/-! ## Section 0: Pure-`Init` Arithmetic & `Nat.gcd` Helpers (`S20-V1-Infra`, Tier 1, `(d)`) -/

private theorem gcd_bezout_s20 :
    ∀ b a : Nat, ∃ x y : Int, (a : Int) * x + (b : Int) * y = (Nat.gcd a b : Int)
  | 0, a => ⟨1, 0, by simp [Nat.gcd_zero_right]⟩
  | b + 1, a => by
    have hlt : a % (b + 1) < b + 1 := Nat.mod_lt a (Nat.succ_pos b)
    obtain ⟨x', y', hxy⟩ := gcd_bezout_s20 (a % (b + 1)) (b + 1)
    have hgcd : Nat.gcd a (b + 1) = Nat.gcd (b + 1) (a % (b + 1)) :=
      (Nat.gcd_comm a (b + 1)).trans ((Nat.gcd_rec (b + 1) a).trans (Nat.gcd_comm _ _))
    refine ⟨y', x' - ((a / (b + 1) : Nat) : Int) * y', ?_⟩
    have hdiv := Nat.div_add_mod a (b + 1)
    rw [hgcd, ← hxy]
    have h1 : (a : Int) * y' + ((b + 1 : Nat) : Int) * (x' - ((a / (b + 1) : Nat) : Int) * y') =
        ((b + 1 : Nat) : Int) * x' +
          ((a : Int) - ((b + 1 : Nat) : Int) * ((a / (b + 1) : Nat) : Int)) * y' := by
      rw [Int.mul_sub, Int.sub_mul, Int.mul_comm (a : Int) y',
          Int.mul_comm ((b + 1 : Nat) : Int) x', Int.mul_assoc]
      omega
    rw [h1]
    have hrem : (a : Int) - ((b + 1 : Nat) : Int) * ((a / (b + 1) : Nat) : Int) =
        ((a % (b + 1) : Nat) : Int) := by
      omega
    rw [hrem]
termination_by b _ => b

private theorem sub_mul_s20 (a b c : Nat) : (a - b) * c = a * c - b * c := by
  by_cases h : b ≤ a
  · have ha : a = (a - b) + b := (Nat.sub_add_cancel h).symm
    conv => rhs; rw [ha, Nat.add_mul, Nat.add_sub_cancel]
  · have hlt : a ≤ b := by omega
    rw [Nat.sub_eq_zero_of_le hlt, Nat.zero_mul]
    have hmul : a * c ≤ b * c := Nat.mul_le_mul_right c hlt
    exact (Nat.sub_eq_zero_of_le hmul).symm

private theorem le_of_mul_le_mul_right_s20 {a b c : Nat} (h : a * c ≤ b * c) (hc : 0 < c) :
    a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : b < a := by omega
    have hmlt : b * c < a * c := Nat.mul_lt_mul_of_pos_right hlt hc
    omega

private theorem nat_dvd_of_int_dvd_s20 {a c : Nat} (h : (a : Int) ∣ (c : Int)) : a ∣ c := by
  rcases h with ⟨k, hk⟩
  by_cases ha : a = 0
  · subst ha
    simp only [Int.natCast_zero, Int.zero_mul] at hk
    have hc : c = 0 := by omega
    subst hc
    exact ⟨0, rfl⟩
  · have hk_nonneg : 0 ≤ k := by
      by_cases hk0 : 0 ≤ k
      · exact hk0
      · have hk_neg : k < 0 := by omega
        have ha_pos : (0 : Int) < (a : Int) := by omega
        have hmul_neg : (a : Int) * k < 0 := Int.mul_neg_of_pos_of_neg ha_pos hk_neg
        omega
    refine ⟨k.natAbs, ?_⟩
    have h1 : ((a * k.natAbs : Nat) : Int) = (c : Int) := by
      rw [Int.natCast_mul, Int.natAbs_of_nonneg hk_nonneg, ← hk]
    omega

private theorem dvd_sub_s20 {d a b : Nat} (hda : d ∣ a) (hdb : d ∣ b) : d ∣ a - b := by
  rcases hda with ⟨x, hx⟩
  rcases hdb with ⟨y, hy⟩
  refine ⟨x - y, ?_⟩
  rw [Nat.mul_sub_left_distrib, ← hx, ← hy]

private theorem dvd_of_gcd_one_dvd_mul_left_s20 {a b c : Nat}
    (hcop : Nat.gcd a b = 1) (hdvd : a ∣ b * c) : a ∣ c := by
  obtain ⟨x, y, hxy⟩ := gcd_bezout_s20 b a
  rw [hcop] at hxy
  have hxy1 : (a : Int) * x + (b : Int) * y = 1 := by simpa using hxy
  rcases hdvd with ⟨k, hk⟩
  have hid : (c : Int) = (a : Int) * (x * (c : Int) + (k : Int) * y) := by
    have hbc : (b : Int) * (c : Int) = (a : Int) * (k : Int) := by
      have := congrArg (fun n : Nat => (n : Int)) hk
      simpa [Int.natCast_mul] using this
    calc (c : Int)
        = (1 : Int) * (c : Int) := (Int.one_mul _).symm
      _ = ((a : Int) * x + (b : Int) * y) * (c : Int) := by rw [← hxy1]
      _ = (a : Int) * (x * (c : Int)) + ((b : Int) * (c : Int)) * y := by
          rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc (b : Int) y (c : Int),
              Int.mul_comm y (c : Int), ← Int.mul_assoc (b : Int)]
      _ = (a : Int) * (x * (c : Int)) + (a : Int) * ((k : Int) * y) := by
          rw [hbc, Int.mul_assoc]
      _ = (a : Int) * (x * (c : Int) + (k : Int) * y) := by rw [Int.mul_add]
  exact nat_dvd_of_int_dvd_s20 ⟨x * (c : Int) + (k : Int) * y, hid⟩

private theorem dvd_of_gcd_one_dvd_mul_right_s20 {a b c : Nat}
    (hcop : Nat.gcd a b = 1) (hdvd : a ∣ c * b) : a ∣ c := by
  rw [Nat.mul_comm] at hdvd
  exact dvd_of_gcd_one_dvd_mul_left_s20 hcop hdvd

private theorem gcd_mul_right_s20 {a b c : Nat}
    (hb : Nat.gcd a b = 1) (hc : Nat.gcd a c = 1) : Nat.gcd a (b * c) = 1 := by
  let d := Nat.gcd a (b * c)
  have hda : d ∣ a := Nat.gcd_dvd_left a (b * c)
  have hdbc : d ∣ b * c := Nat.gcd_dvd_right a (b * c)
  obtain ⟨x, y, hxy⟩ := gcd_bezout_s20 b a
  rw [hb] at hxy
  have hxy1 : (a : Int) * x + (b : Int) * y = 1 := by simpa using hxy
  rcases hda with ⟨ka, hka⟩
  rcases hdbc with ⟨kbc, hkbc⟩
  have hc_int : (c : Int) = (d : Int) * ((ka : Int) * x * (c : Int) + (kbc : Int) * y) := by
    have ha_int : (a : Int) = (d : Int) * (ka : Int) := by
      have := congrArg (fun n : Nat => (n : Int)) hka
      simpa [Int.natCast_mul] using this
    have hbc_int : (b : Int) * (c : Int) = (d : Int) * (kbc : Int) := by
      have := congrArg (fun n : Nat => (n : Int)) hkbc
      simpa [Int.natCast_mul] using this
    calc (c : Int)
        = (1 : Int) * (c : Int) := (Int.one_mul _).symm
      _ = ((a : Int) * x + (b : Int) * y) * (c : Int) := by rw [← hxy1]
      _ = (a : Int) * x * (c : Int) + ((b : Int) * (c : Int)) * y := by
          rw [Int.add_mul, Int.mul_assoc (b : Int) y (c : Int), Int.mul_comm y (c : Int),
              ← Int.mul_assoc (b : Int)]
      _ = (d : Int) * ((ka : Int) * x * (c : Int)) + (d : Int) * ((kbc : Int) * y) := by
          rw [ha_int, hbc_int, Int.mul_assoc (d : Int) (ka : Int) x,
              Int.mul_assoc (d : Int) ((ka : Int) * x) (c : Int),
              Int.mul_assoc (d : Int) (kbc : Int) y]
      _ = (d : Int) * ((ka : Int) * x * (c : Int) + (kbc : Int) * y) := by rw [Int.mul_add]
  have hdc : d ∣ c := nat_dvd_of_int_dvd_s20 ⟨(ka : Int) * x * (c : Int) + (kbc : Int) * y, hc_int⟩
  have hda' : d ∣ a := ⟨ka, hka⟩
  have hdg : d ∣ Nat.gcd a c := Nat.dvd_gcd hda' hdc
  rw [hc] at hdg
  have hpos : 0 < d := by
    by_cases hd0 : d = 0
    · rw [hd0] at hdg
      rcases hdg with ⟨k, hk⟩
      simp at hk
    · omega
  exact Nat.le_antisymm (Nat.le_of_dvd (by decide) hdg) hpos

private theorem gcd_pow_right_s20 {a b : Nat} (hb : Nat.gcd a b = 1) (n : Nat) :
    Nat.gcd a (b ^ n) = 1 := by
  induction n with
  | zero => simp [Nat.gcd_one_right]
  | succ n ih =>
    rw [Nat.pow_succ]
    exact gcd_mul_right_s20 ih hb

private theorem getElem_congr_idx {l : List Bool} {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (heq : i = j) : l[i] = l[j] := by
  subst heq
  rfl

/-! ## Section 1: Arithmetic Helpers & Single-Swap Rotation Obstruction (`S20-V1`, Tier 1) -/

private theorem pow3_mod8_cases (r : Nat) : 3 ^ r % 8 = 1 ∨ 3 ^ r % 8 = 3 := by
  induction r with
  | zero => left; decide
  | succ r ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    rcases ih with h | h
    · right; simp [h]
    · left; simp [h]

private theorem pow3_odd_s20 (r : Nat) : 3 ^ r % 2 = 1 := by
  induction r with
  | zero => decide
  | succ r ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

private theorem pow2_mod3_ne_zero (N : Nat) : 2 ^ N % 3 ≠ 0 := by
  have h : 2 ^ N % 3 = 1 ∨ 2 ^ N % 3 = 2 := by
    induction N with
    | zero => left; decide
    | succ N ih =>
      rw [Nat.pow_succ, Nat.mul_mod]
      rcases ih with h1 | h2
      · right; simp [h1]
      · left; simp [h2]
  rcases h with h1 | h2 <;> omega

private theorem iterT_add_s20 (a b n : Nat) : iterT (a + b) n = iterT b (iterT a n) := by
  induction a generalizing n with
  | zero => simp [iterT]
  | succ a ih => rw [Nat.succ_add, iterT, iterT, ih]

private theorem iterT_mod_cyc_s20 {k n : Nat} (_hk : 1 ≤ k) (hcyc : iterT k n = n) :
    ∀ t : Nat, iterT t n = iterT (t % k) n := by
  intro t
  have hq : ∀ q : Nat, iterT (q * k) n = n := by
    intro q
    induction q with
    | zero => simp [iterT]
    | succ q ih => rw [Nat.succ_mul, iterT_add_s20, ih, hcyc]
  have ht : t = (t / k) * k + t % k := by
    have := Nat.div_add_mod t k
    rw [Nat.mul_comm] at this
    exact this.symm
  conv => lhs; rw [ht, iterT_add_s20, hq]

/-- **Lemma V1a (`pow2_sub_pow3_eq_one_iff`, Tier 1, `(d)`)**:
    For `1 ≤ r < N`, `2^N - 3^r = 1` holds if and only if `(N, r) = (2, 1)`. -/
theorem pow2_sub_pow3_eq_one_iff (N r : Nat) (hr : 1 ≤ r) (hrN : r < N) :
    2 ^ N - 3 ^ r = 1 ↔ N = 2 ∧ r = 1 := by
  constructor
  · intro h
    have hN_lt3 : N < 3 := by
      by_cases hN3 : 3 ≤ N
      · have h8 : 2 ^ N % 8 = 0 := by
          have hdecomp : N = (N - 3) + 3 := by omega
          rw [hdecomp, Nat.pow_add]
          simp [show (2 ^ 3 : Nat) = 8 by decide]
        have h3pos : 1 ≤ 3 ^ r := Nat.pow_pos (by decide)
        have h2eq : 2 ^ N = 3 ^ r + 1 := by omega
        have hm := pow3_mod8_cases r
        have hmod : 2 ^ N % 8 = (3 ^ r % 8 + 1) % 8 := by
          rw [h2eq, Nat.add_mod]
        rw [h8] at hmod
        rcases hm with hm1 | hm3
        · simp [hm1] at hmod
        · simp [hm3] at hmod
      · omega
    omega
  · rintro ⟨rfl, rfl⟩
    decide

/-- **Lemma V1b (`coprime_pow2_sub_pow3_six`, Tier 1, `(d)`)**:
    For `1 ≤ r`, `2 ≤ N`, and `3^r < 2^N`, `2^N - 3^r` is coprime to `2` and `3`. -/
theorem coprime_pow2_sub_pow3_six (N r : Nat) (hr : 1 ≤ r) (hN : 2 ≤ N)
    (h3lt2 : 3 ^ r < 2 ^ N) :
    Nat.gcd (2 ^ N - 3 ^ r) 2 = 1 ∧ Nat.gcd (2 ^ N - 3 ^ r) 3 = 1 := by
  have h2even : 2 ^ N % 2 = 0 := by
    have hdecomp : N = (N - 1) + 1 := by omega
    rw [hdecomp, Nat.pow_add]
    omega
  have h3odd := pow3_odd_s20 r
  have hD_odd : (2 ^ N - 3 ^ r) % 2 = 1 := by omega
  have hg2 : Nat.gcd (2 ^ N - 3 ^ r) 2 = 1 := by
    have hd1 : Nat.gcd (2 ^ N - 3 ^ r) 2 ∣ 2 ^ N - 3 ^ r := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd (2 ^ N - 3 ^ r) 2 ∣ 2 := Nat.gcd_dvd_right _ _
    have hle : Nat.gcd (2 ^ N - 3 ^ r) 2 ≤ 2 := Nat.le_of_dvd (by decide) hd2
    have hpos : 0 < Nat.gcd (2 ^ N - 3 ^ r) 2 := Nat.gcd_pos_of_pos_right _ (by decide)
    rcases (by omega : Nat.gcd (2 ^ N - 3 ^ r) 2 = 1 ∨ Nat.gcd (2 ^ N - 3 ^ r) 2 = 2) with h1 | h2
    · exact h1
    · rw [h2] at hd1
      have : (2 ^ N - 3 ^ r) % 2 = 0 := Nat.mod_eq_zero_of_dvd hd1
      omega
  have h3dvd : 3 ^ r % 3 = 0 := by
    have hdecomp : r = (r - 1) + 1 := by omega
    rw [hdecomp, Nat.pow_add]
    omega
  have h2mod3 := pow2_mod3_ne_zero N
  have hD_mod3 : (2 ^ N - 3 ^ r) % 3 ≠ 0 := by
    have hadd : (2 ^ N - 3 ^ r) + 3 ^ r = 2 ^ N := by omega
    intro h0
    have hmod : 2 ^ N % 3 = ((2 ^ N - 3 ^ r) % 3 + 3 ^ r % 3) % 3 := by
      conv => lhs; rw [← hadd, Nat.add_mod]
    rw [h0, h3dvd] at hmod
    simp at hmod
    exact h2mod3 hmod
  have hg3 : Nat.gcd (2 ^ N - 3 ^ r) 3 = 1 := by
    have hd1 : Nat.gcd (2 ^ N - 3 ^ r) 3 ∣ 2 ^ N - 3 ^ r := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd (2 ^ N - 3 ^ r) 3 ∣ 3 := Nat.gcd_dvd_right _ _
    have hle : Nat.gcd (2 ^ N - 3 ^ r) 3 ≤ 3 := Nat.le_of_dvd (by decide) hd2
    have hpos : 0 < Nat.gcd (2 ^ N - 3 ^ r) 3 := Nat.gcd_pos_of_pos_right _ (by decide)
    rcases (by omega : Nat.gcd (2 ^ N - 3 ^ r) 3 = 1 ∨
        Nat.gcd (2 ^ N - 3 ^ r) 3 = 2 ∨ Nat.gcd (2 ^ N - 3 ^ r) 3 = 3) with h1 | h2 | h3
    · exact h1
    · have hndvd : ¬ 2 ∣ 3 := by decide
      rw [← h2] at hndvd
      exact False.elim (hndvd hd2)
    · rw [h3] at hd1
      exact False.elim (hD_mod3 (Nat.mod_eq_zero_of_dvd hd1))
  exact ⟨hg2, hg3⟩

/-- **Theorem V1 (`single_swap_rotation_obstruction`, Tier 1, `(a)`)**:
    General single-swap rotation obstruction: no nontrivial positive-integer `T`-cycle
    (`∀ j < N, 2 ≤ iterT j x0`) can have a parity word admitting two cyclic rotations
    differing by a single adjacent `10 ↔ 01` swap (`d1 ++ [true, false] ++ d2` and
    `d1 ++ [false, true] ++ d2`). Generalizes Knight (2023/2026) Thm 5.4 and Example 5.5. -/
theorem single_swap_rotation_obstruction
    (N x0 s s' : Nat) (d1 d2 : List Bool)
    (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hs : rotL s (parityWord N x0) = d1 ++ [true, false] ++ d2)
    (hs' : rotL s' (parityWord N x0) = d1 ++ [false, true] ++ d2) : False := by
  let W := parityWord N x0
  let r := oddCount N x0
  have hW_len : W.length = N := parityWord_length N x0
  have hW_ones : ones W = r := ones_parityWord N x0
  have hlen_eq : N = d1.length + 2 + d2.length := by
    have h := congrArg List.length hs
    rw [rotL_length, hW_len] at h
    simp only [List.length_append, List.length_cons, List.length_nil] at h
    exact h
  have hN2 : 2 ≤ N := by omega
  have hones_eq : r = ones d1 + 1 + ones d2 := by
    have h := congrArg ones hs
    rw [ones_rotL, hW_ones, ones_append, ones_append,
        show ones [true, false] = 1 by decide] at h
    exact h
  have h1le := ones_le_length d1
  have h2le := ones_le_length d2
  have hr1 : 1 ≤ r := by omega
  have hrN : r < N := by omega
  have h3lt2 : 3 ^ r < 2 ^ N := cycle_growth_bound hcyc hr1
  let D := 2 ^ N - 3 ^ r
  have hD_pos : 0 < D := by omega
  have hs_eq : D * iterT s x0 = wordC (d1 ++ [true, false] ++ d2) := by
    have h := (cycle_rotL_trajectory x0 N s hN hcyc).2
    rw [← hs]
    exact h
  have hs'_eq : D * iterT s' x0 = wordC (d1 ++ [false, true] ++ d2) := by
    have h := (cycle_rotL_trajectory x0 N s' hN hcyc).2
    rw [← hs']
    exact h
  have hswap := wordC_swap d1 d2
  have hdiff : D * (iterT s' x0 - iterT s x0) = 2 ^ d1.length * 3 ^ ones d2 := by
    rw [Nat.mul_sub_left_distrib, hs'_eq, hs_eq, hswap]
    omega
  have hdvd : D ∣ 2 ^ d1.length * 3 ^ ones d2 :=
    ⟨iterT s' x0 - iterT s x0, hdiff.symm⟩
  have hcop6 := coprime_pow2_sub_pow3_six N r hr1 hN2 h3lt2
  have hcop2 : Nat.gcd D (2 ^ d1.length) = 1 := gcd_pow_right_s20 hcop6.1 _
  have hcop3 : Nat.gcd D (3 ^ ones d2) = 1 := gcd_pow_right_s20 hcop6.2 _
  have hcop_mul : Nat.gcd D (2 ^ d1.length * 3 ^ ones d2) = 1 :=
    gcd_mul_right_s20 hcop2 hcop3
  have hD_dvd_one : D ∣ 1 := by
    have h := Nat.dvd_gcd (Nat.dvd_refl D) hdvd
    rw [hcop_mul] at h
    exact h
  have hD1 : D = 1 := Nat.le_antisymm (Nat.le_of_dvd (by decide) hD_dvd_one) hD_pos
  have h21 := (pow2_sub_pow3_eq_one_iff N r hr1 hrN).mp hD1
  have hd1_nil : d1 = [] := List.length_eq_zero.mp (by omega)
  have hd2_nil : d2 = [] := List.length_eq_zero.mp (by omega)
  rw [hd1_nil, hd2_nil, List.nil_append, List.append_nil] at hs_eq
  have hwc1 : wordC [true, false] = 1 := by decide
  rw [hwc1, hD1, Nat.one_mul] at hs_eq
  have hmod : iterT s x0 = iterT (s % N) x0 := iterT_mod_cyc_s20 hN hcyc s
  have hge2 := hmin (s % N) (Nat.mod_lt s hN)
  omega

/-! ## Section 2: Pure `List Bool` Christoffel Combinatorics (`S20-V2`, Tier 1, `(d)`) -/

/-- **Lemma V2a (`ceil_add_floor_compl`, Tier 1, `(d)`)**:
    Exact ceiling-floor complement identity in `Nat`:
    `⌈t*r/N⌉ + ⌊(N-t)*r/N⌋ = r` for all `1 ≤ N` and `t ≤ N`. -/
theorem ceil_add_floor_compl (N r t : Nat) (hN : 1 ≤ N) (ht : t ≤ N) :
    (t * r + N - 1) / N + (N - t) * r / N = r := by
  let q := t * r / N
  let rem := t * r % N
  have hrem_lt : rem < N := Nat.mod_lt _ hN
  have hdiv : t * r = q * N + rem := by
    have := Nat.div_add_mod (t * r) N
    rw [Nat.mul_comm] at this
    exact this.symm
  have hsum_tr : t * r + (N - t) * r = r * N := by
    rw [← Nat.add_mul, show t + (N - t) = N by omega, Nat.mul_comm]
  by_cases hrem0 : rem = 0
  · have htr_eq : t * r = q * N := by rw [hdiv, hrem0, Nat.add_zero]
    have hq_le : q ≤ r := by
      have : q * N ≤ r * N := by omega
      exact le_of_mul_le_mul_right_s20 this hN
    have hceil : (t * r + N - 1) / N = q := by
      rw [htr_eq, show q * N + N - 1 = (N - 1) + q * N by omega,
          Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt (by omega : N - 1 < N), Nat.zero_add]
    have hfl_arg : (N - t) * r = (r - q) * N := by
      have hqr : q * N ≤ r * N := Nat.mul_le_mul_right N hq_le
      rw [sub_mul_s20 r q N]
      omega
    have hfloor : (N - t) * r / N = r - q := by
      rw [hfl_arg, Nat.mul_div_left _ hN]
    rw [hceil, hfloor]
    omega
  · have hrem_pos : 1 ≤ rem := by omega
    have hq_lt : q < r := by
      have : q * N < r * N := by omega
      exact Nat.lt_of_mul_lt_mul_right this
    have hceil : (t * r + N - 1) / N = q + 1 := by
      rw [hdiv, show q * N + rem + N - 1 = (rem - 1) + (q + 1) * N by
        rw [Nat.add_mul, Nat.one_mul]; omega,
        Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt (by omega : rem - 1 < N), Nat.zero_add]
    have hfl_arg : (N - t) * r = (N - rem) + (r - q - 1) * N := by
      have hsum_rem : (N - t) * r + rem = r * N - q * N := by omega
      have h1 : (r - q - 1) * N + N = r * N - q * N := by
        rw [← Nat.add_one_mul, show r - q - 1 + 1 = r - q by omega, sub_mul_s20 r q N]
      omega
    have hfloor : (N - t) * r / N = r - q - 1 := by
      rw [hfl_arg, Nat.add_mul_div_right _ _ hN,
          Nat.div_eq_of_lt (by omega : N - rem < N), Nat.zero_add]
    rw [hceil, hfloor]
    omega

/-- **Lemma V2a' (`dStar_reverse_eq_dChrLo`, Tier 1, `(d)`)**:
    Bitwise reversal of `dStar N r` equals `dChrLo N r` for ALL `1 ≤ r < N`
    (covering both `gcd(N, r) = 1` and `gcd(N, r) > 1`). -/
theorem dStar_reverse_eq_dChrLo (N r : Nat) (hr : 1 ≤ r) (hrN : r < N) :
    (dStar N r).reverse = dChrLo N r := by
  have hN : 1 ≤ N := by omega
  apply List.ext_getElem
  · rw [List.length_reverse, dStar_length, dChrLo_length]
  · intro j hj1 hj2
    have hjN : j < N := by rw [dChrLo_length] at hj2; exact hj2
    rw [List.getElem_reverse]
    have hidx : (dStar N r).length - 1 - j = N - 1 - j := by rw [dStar_length]
    rw [getElem_congr_idx (l := dStar N r) (by rw [dStar_length]; omega)
        (by rw [dStar_length]; omega) hidx]
    simp only [dStar, dChrLo, List.getElem_map, List.getElem_range]
    have hc1 := ceil_add_floor_compl N r (N - 1 - j) hN (by omega)
    have hc2 := ceil_add_floor_compl N r (N - j) hN (by omega)
    have heq1 : N - (N - 1 - j) = j + 1 := by omega
    have heq2 : N - (N - j) = j := by omega
    have heq3 : N - 1 - j + 1 = N - j := by omega
    rw [heq1] at hc1
    rw [heq2] at hc2
    rw [heq3]
    by_cases hlt : j * r / N < (j + 1) * r / N <;> simp [hlt] <;> omega

/-- **Lemma V2b (`dStar_ends`, Tier 1, `(d)`)**:
    Endpoint bits of `dStar N r` and `dChrLo N r` for ALL `1 ≤ r < N`. -/
theorem dStar_ends (N r : Nat) (hr : 1 ≤ r) (hrN : r < N) :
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
      have hsub := sub_mul_s20 N 1 r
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
      rw [sub_mul_s20, Nat.one_mul, Nat.mul_comm N r]
      omega
    exact (Nat.div_lt_iff_lt_mul hN).mpr hL

/-- **Lemma V2c (`dStar_dChrLo_inner_eq`, Tier 1, `(d)`)**:
    When `Nat.gcd N r = 1` and `1 ≤ r < N`, `dStar N r` and `dChrLo N r` agree at every
    interior index `1 ≤ j ≤ N - 2`. -/
theorem dStar_dChrLo_inner_eq (N r : Nat) (_hr : 1 ≤ r) (hrN : r < N)
    (hcop : Nat.gcd N r = 1) (j : Nat) (hj1 : 1 ≤ j) (hj2 : j ≤ N - 2) :
    (dStar N r)[j]'(by rw [dStar_length]; omega) =
      (dChrLo N r)[j]'(by rw [dChrLo_length]; omega) := by
  have hN : 1 ≤ N := by omega
  have hceil : ∀ t : Nat, 1 ≤ t → t ≤ N - 1 → (t * r + N - 1) / N = t * r / N + 1 := by
    intro t ht1 ht2
    have hndvd : ¬ N ∣ t * r := by
      intro hdvd
      have hdvd_t : N ∣ t := dvd_of_gcd_one_dvd_mul_right_s20 hcop hdvd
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

/-- **Corollary V2d (`christoffel_1u0_0u1`, Tier 1, `(d)`)**:
    For coprime `1 ≤ r < N`, letting `u := ((dStar N r).drop 1).take (N - 2)`,
    `dStar N r = [true] ++ u ++ [false]` and `dChrLo N r = [false] ++ u ++ [true]`. -/
theorem christoffel_1u0_0u1 (N r : Nat) (hr : 1 ≤ r) (hrN : r < N)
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
  have hends := dStar_ends N r hr hrN
  have hdStar_eq : dStar N r = [true] ++ u ++ [false] := by
    apply List.ext_getElem
    · rw [dStar_length, List.length_append, List.length_append, hu_len]
      simp; omega
    · intro j hj1 hj2
      have hjN : j < N := by rw [dStar_length] at hj1; exact hj1
      by_cases hj0 : j = 0
      · subst hj0
        rw [hends.1]
        simp
      · by_cases hjN1 : j = N - 1
        · subst hjN1
          rw [hends.2.1]
          have hlen1 : ([true] ++ u).length = N - 1 := by simp [hu_len]; omega
          rw [List.getElem_append_right (by omega)]
          simp [hlen1]
        · have hj1' : 1 ≤ j := by omega
          have hj2' : j ≤ N - 2 := by omega
          have hlen1 : ([true] ++ u).length = N - 1 := by simp [hu_len]; omega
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
      · subst hj0
        rw [hends.2.2.1]
        simp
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
          rw [← dStar_dChrLo_inner_eq N r hr hrN hcop j hj1' hj2']
          exact (hu_get (j - 1) (by omega) |>.trans (by congr 1; omega)).symm
  have hones_u : ones u = r - 1 := by
    have ho := dStar_ones N r (by omega) (by omega)
    conv at ho => lhs; rw [hdStar_eq]
    rw [ones_append, ones_append, show ones [true] = 1 by decide,
        show ones [false] = 0 by decide] at ho
    omega
  exact ⟨hu_len, hones_u, hdStar_eq, hdChrLo_eq⟩

/-- **Corollary V2d' (`christoffel_inner_palindrome`, Tier 1, `(d)`)**:
    For coprime `1 ≤ r < N`, the interior `u := ((dStar N r).drop 1).take (N - 2)` is a
    palindrome (`u.reverse = u`). -/
theorem christoffel_inner_palindrome (N r : Nat) (hr : 1 ≤ r) (hrN : r < N)
    (hcop : Nat.gcd N r = 1) :
    let u := ((dStar N r).drop 1).take (N - 2)
    u.reverse = u := by
  intro u
  have h1u0 := christoffel_1u0_0u1 N r hr hrN hcop
  have hrev := dStar_reverse_eq_dChrLo N r hr hrN
  rw [h1u0.2.2.1, h1u0.2.2.2] at hrev
  have hrev_lhs : ([true] ++ u ++ [false]).reverse = [false] ++ u.reverse ++ [true] := by
    simp [List.reverse_append]
  rw [hrev_lhs] at hrev
  have hcons : u.reverse ++ [true] = u ++ [true] := List.cons.inj hrev |>.2
  exact List.append_cancel_right hcons

private theorem rotL_one_ends (a b : Bool) (u : List Bool) :
    rotL 1 ([a] ++ u ++ [b]) = u ++ [b, a] := by
  unfold rotL
  have hne : ([a] ++ u ++ [b]).length ≠ 0 := by simp
  simp only [hne, ↓reduceIte]
  have hlen : 1 < ([a] ++ u ++ [b]).length := by simp
  rw [Nat.mod_eq_of_lt hlen]
  simp [List.drop_append, List.take_append]

/-- **Theorem V2 (`christoffel_swap_pair_exists`, Tier 1, `(d)`)**:
    For every coprime `1 ≤ r < N`, `dStar N r` admits two cyclic rotations differing by a
    single trailing adjacent swap `u ++ [false, true]` and `u ++ [true, false]`. -/
theorem christoffel_swap_pair_exists (N r : Nat) (hr : 1 ≤ r) (hrN : r < N)
    (hcop : Nat.gcd N r = 1) :
    ∃ (u : List Bool) (k_inv : Nat),
      u.length = N - 2 ∧ k_inv < N ∧
      rotL 1 (dStar N r) = u ++ [false, true] ∧
      rotL (k_inv + 1) (dStar N r) = u ++ [true, false] := by
  obtain ⟨k_inv, hk_lt, hrot_chr⟩ := dStar_rotL_eq_dChrLo N r hr hrN
  rw [hcop, Nat.div_one] at hk_lt
  have h1u0 := christoffel_1u0_0u1 N r hr hrN hcop
  let u := ((dStar N r).drop 1).take (N - 2)
  refine ⟨u, k_inv, h1u0.1, hk_lt, ?_, ?_⟩
  · conv => lhs; arg 2; rw [h1u0.2.2.1]
    exact rotL_one_ends true false u
  · rw [← rotL_add 1 k_inv (dStar N r), hrot_chr, h1u0.2.2.2]
    exact rotL_one_ends false true u

/-! ## Section 3: Unconditional Knight Theorem & Anchor Instances (`S20-V3`, Tier 1, `(a)`) -/

/-- **Theorem V3 (`knight_no_nontrivial_high_cycle_unconditional`, Tier 1, `(a)`)**:
    Unconditional pure-`Init` reproduction of Knight (2023/2026) Theorem 5.4 across ALL
    `1 ≤ r < N` (both `gcd(N, r) = 1` and `gcd(N, r) > 1`), with **zero**
    `Log23IrrationalityMeasure` and **zero** `BarinaVerifiedUpTo` hypotheses.
    Eliminates all nontrivial positive-integer Christoffel high cycles. -/
theorem knight_no_nontrivial_high_cycle_unconditional
    (N r x0 : Nat) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hchr : IsInChristoffelOrbit N r (parityWord N x0)) : False := by
  obtain ⟨hr', hrN', hcop', _, hcyc', _, hmin', hchr', _⟩ :=
    knight_nonprimitive_reduction N r x0 hr hrN hcyc hodd hmin hchr
  let N' := N / Nat.gcd N r
  let r' := r / Nat.gcd N r
  obtain ⟨k0, hk0, hpw_eq⟩ := hchr'
  have hk0' : k0 < N' := hk0
  obtain ⟨u, k_inv, _, _, hrot1, hrot2⟩ :=
    christoffel_swap_pair_exists N' r' hr' hrN' hcop'
  have hrotN' : rotL N' (dStar N' r') = dStar N' r' := by
    have hlen : (dStar N' r').length = N' := dStar_length N' r'
    rw [← rotL_mod N' (dStar N' r'), hlen, Nat.mod_self, rotL_zero]
  have hs1 : rotL ((N' - k0) + (k_inv + 1)) (parityWord N' x0) = u ++ [true, false] ++ [] := by
    rw [hpw_eq, rotL_add, ← Nat.add_assoc, show k0 + (N' - k0) = N' by omega,
        ← rotL_add (k_inv + 1) N' (dStar N' r'), hrotN', hrot2, List.append_nil]
  have hs2 : rotL ((N' - k0) + 1) (parityWord N' x0) = u ++ [false, true] ++ [] := by
    rw [hpw_eq, rotL_add, ← Nat.add_assoc, show k0 + (N' - k0) = N' by omega,
        ← rotL_add 1 N' (dStar N' r'), hrotN', hrot1, List.append_nil]
  exact single_swap_rotation_obstruction N' x0 ((N' - k0) + (k_inv + 1)) ((N' - k0) + 1)
    u [] (by omega) hcyc' hmin' hs1 hs2

/-- **Anchor & Bridge Bundle (`knight_unconditional_anchors`, Tier 1, `(d)`)**:
    Verifies Stage 19 bridges (`wordC_eq_correctionTerm`, `dStar_periodic`,
    `knight_nonprimitive_reduction` scaling) and the positive / control-group anchors:
    1. `(2, 1)` trivial positive cycle `x0 = 1` (`D = 1`, `2 ≤ x0` fails),
    2. `3n - 1` cycle `x0 = 5` at `(3, 2)` (`+1` sign fails),
    3. `5n + 1` Steiner cycle `x0 = 13` at `(7, 3)` (multiplier `5 ≠ 3` & no swap pair),
    4. `ℚ ∩ ℤ_{(2)}` Christoffel high cycle `101/47` at `(7, 4)` (`ℤ`-integrality fails),
    5. `ℚ ∩ ℤ_{(2)}` Christoffel high cycle `319/13` at `(8, 5)` (`ℤ`-integrality fails,
       including Knight Thm 5.4 `3*319 + 13 = 842 + 2^7` and Ex 5.5 `485 - 421 = 2^6`),
    6. Non-primitive `(4, 2)` Christoffel word reduction bridge to `(2, 1)`.
    (Per `RT-VW-3`, makes no `deltaCyc = 4` assertion on `211/13`.) -/
theorem knight_unconditional_anchors :
    (wordC (parityWord 2 1) = correctionTerm 2 1 ∧
      IsChristoffelHighCycle 2 1 1 ∧
      parityWord 2 1 = dStar 2 1 ∧
      (2 ^ 2 - 3 ^ 1) * 1 = wordC (dStar 2 1)) ∧
    (iterTMinus 3 5 = 5 ∧ (∀ j < 3, 5 ≤ iterTMinus j 5) ∧
      parityWordMinus 3 5 = dStar 3 2 ∧
      (3 ^ 2 - 2 ^ 3) * 5 = wordC (dStar 3 2)) ∧
    (iterT5 7 13 = 13 ∧ oddCount5 7 13 = 3 ∧
      (∀ j < 7, 13 ≤ iterT5 j 13) ∧
      (2 ^ 7 - 5 ^ 3) * 13 = wordC5 (parityWord5 7 13)) ∧
    (2 ^ 7 - 3 ^ 4 = 47 ∧ wordC (dStar 7 4) = 101 ∧ 2 * 47 < 101 ∧ 101 % 47 ≠ 0 ∧
      wordC (rotL 1 (dStar 7 4)) = 175 ∧ wordC (rotL 1 (dChrLo 7 4)) = 143 ∧
      175 - 143 = 2 ^ (7 - 2)) ∧
    (2 ^ 8 - 3 ^ 5 = 13 ∧ wordC (dStar 8 5) = 319 ∧ 2 * 13 < 319 ∧ 319 % 13 ≠ 0 ∧
      wordC (dChrLo 8 5) = 842 ∧
      3 * wordC (dStar 8 5) + (2 ^ 8 - 3 ^ 5) = wordC (dChrLo 8 5) + 2 ^ 7 ∧
      wordC (rotL 1 (dStar 8 5)) = 485 ∧ wordC (rotL 1 (dChrLo 8 5)) = 421 ∧
      485 - 421 = 2 ^ (8 - 2) ∧ 485 % 13 ≠ 0 ∧ 421 % 13 ≠ 0) ∧
    (dStar 4 2 = repeatWord 2 (dStar 2 1) ∧
      wordC (dStar 4 2) * (2 ^ 2 - 3 ^ 1) = wordC (dStar 2 1) * (2 ^ 4 - 3 ^ 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨wordC_eq_correctionTerm 2 1, anchor_positive_trivial_cycle_2_1.1,
      anchor_positive_trivial_cycle_2_1.2.1, anchor_positive_trivial_cycle_2_1.2.2.2⟩
  · have h := anchor_3n_minus_1_christoffel_5
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1⟩
  · have h := anchor_5n_plus_1_steiner_13
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2⟩
  · decide
  · decide
  · decide

/-! ## Section 4: Pirillo Boundary — `No-Go #30` (`S20-V4`, Tier 1, `(c)`) -/

/- Local copies of Stage 19 `private theorem`s (`rotL_inv_exists` and `dStar_gcd_prim_period`,
   with auxiliary `repeatWord_length_s20`, `repeatWord_getElem_s20`) per `RT-VW-4`. -/

private theorem rotL_inv_exists (d : List Bool) (k : Nat) (hd : 0 < d.length) :
    ∃ k' : Nat, k' < d.length ∧ rotL k' (rotL k d) = d := by
  let m := k % d.length
  let k' := (d.length - m) % d.length
  have hm_lt : m < d.length := Nat.mod_lt k hd
  refine ⟨k', Nat.mod_lt _ hd, ?_⟩
  rw [rotL_add, ← rotL_mod (k + k') d]
  have hmod : (k + k') % d.length = 0 := by
    have hk : k = (k / d.length) * d.length + m := by
      have := Nat.div_add_mod k d.length
      rw [Nat.mul_comm] at this
      exact this.symm
    by_cases hm0 : m = 0
    · have hk' : k' = 0 := by simp [k', hm0]
      rw [hk, hm0, hk']
      simp
    · have hk' : k' = d.length - m := Nat.mod_eq_of_lt (by omega)
      rw [hk, hk']
      have heq : (k / d.length) * d.length + m + (d.length - m) =
          (k / d.length + 1) * d.length := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      rw [heq, Nat.mul_mod_left]
  rw [hmod, rotL_zero]

private theorem repeatWord_length_s20 (g : Nat) (w : List Bool) :
    (repeatWord g w).length = g * w.length := by
  induction g with
  | zero => simp [repeatWord]
  | succ g ih => simp [repeatWord, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem repeatWord_getElem_s20 (g : Nat) (w : List Bool) (hw : 0 < w.length)
    (j : Nat) (hj : j < (repeatWord g w).length) :
    (repeatWord g w)[j] = w[j % w.length]'(Nat.mod_lt j hw) := by
  induction g generalizing j with
  | zero => simp [repeatWord] at hj
  | succ g ih =>
    simp only [repeatWord]
    by_cases hjw : j < w.length
    · rw [List.getElem_append_left hjw]
      congr 1
      exact (Nat.mod_eq_of_lt hjw).symm
    · have hjge : w.length ≤ j := by omega
      rw [List.getElem_append_right hjge]
      have hj' : j - w.length < (repeatWord g w).length := by
        simp only [repeatWord, List.length_append] at hj
        omega
      rw [ih (j - w.length) hj']
      congr 1
      have : j = (j - w.length) + 1 * w.length := by omega
      conv => rhs; rw [this]
      rw [Nat.add_mul_mod_self_right]

private theorem dStar_gcd_prim_period (N' r' p : Nat) (_hr' : 1 ≤ r') (hrN' : r' < N')
    (hcop : Nat.gcd N' r' = 1) (hp1 : 1 ≤ p) (hpN : p < N')
    (hrot : rotL p (dStar N' r') = dStar N' r') : False := by
  let h := Nat.gcd p N'
  have hh_pos : 0 < h := Nat.gcd_pos_of_pos_right p (by omega)
  have hh_le_p : h ≤ p := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left p N')
  have hh_lt : h < N' := by omega
  let M := N' / h
  have hNh : N' = M * h := by
    have := Nat.mul_div_cancel' (Nat.gcd_dvd_right p N')
    rw [Nat.mul_comm] at this
    exact this.symm
  have hM2 : 2 ≤ M := by
    match hM : M with
    | 0 => rw [Nat.zero_mul] at hNh; rw [hNh] at hh_lt; exact False.elim (Nat.not_lt_zero _ hh_lt)
    | 1 => rw [Nat.one_mul] at hNh; rw [hNh] at hh_lt; exact False.elim (Nat.lt_irrefl _ hh_lt)
    | _ + 2 => omega
  obtain ⟨x, y, hxy⟩ := gcd_bezout_s20 N' p
  have hgcd_comm : Nat.gcd p N' = h := rfl
  rw [hgcd_comm] at hxy
  let aInt := (x % (N' : Int) + (N' : Int)) % (N' : Int)
  have ha_ge : 0 ≤ aInt := Int.emod_nonneg _ (by omega)
  let a := aInt.natAbs
  have ha_mod : (a * p) % N' = h := by
    have ha_val : (a : Int) = aInt := Int.natAbs_of_nonneg ha_ge
    have hmod_int : ((a * p : Nat) : Int) % (N' : Int) = (h : Int) := by
      rw [Int.natCast_mul, ha_val]
      have ham : aInt % (N' : Int) = x % (N' : Int) := by
        dsimp only [aInt]
        have hemm : ∀ z : Int, (z % (N' : Int)) % (N' : Int) = z % (N' : Int) :=
          fun z => Int.emod_emod_of_dvd z (Int.dvd_refl _)
        rw [hemm, Int.add_emod, Int.emod_self, Int.add_zero, hemm, hemm]
      rw [Int.mul_emod, ham, ← Int.mul_emod]
      have hxp : x * (p : Int) = (h : Int) - (N' : Int) * y := by
        rw [Int.mul_comm x (p : Int)]; omega
      rw [hxp, Int.sub_emod, Int.mul_emod_right, Int.sub_zero,
          Int.emod_emod_of_dvd _ (Int.dvd_refl _), Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  have hrot_mul : ∀ m : Nat, rotL (m * p) (dStar N' r') = dStar N' r' := by
    intro m
    induction m with
    | zero => simp [rotL_zero]
    | succ m ihm => rw [Nat.succ_mul, ← rotL_add, ihm, hrot]
  have hrot_h : rotL h (dStar N' r') = dStar N' r' := by
    have h1 := hrot_mul a
    have hmod_rot : ∀ x : Nat, rotL (x % N') (dStar N' r') = rotL x (dStar N' r') := fun x => by
      conv => lhs; arg 1; rw [← dStar_length N' r']
      exact rotL_mod x (dStar N' r')
    rw [← hmod_rot (a * p), ha_mod] at h1
    exact h1
  have hrep : dStar N' r' = repeatWord M ((dStar N' r').take h) := by
    have hmod_rot : ∀ q : Nat, rotL (q * h) (dStar N' r') = dStar N' r' := by
      intro q
      induction q with
      | zero => simp [rotL_zero]
      | succ q ihq => rw [Nat.succ_mul, ← rotL_add, ihq, hrot_h]
    have htake_len : ((dStar N' r').take h).length = h := by
      rw [List.length_take, dStar_length]; exact Nat.min_eq_left (by omega)
    apply List.ext_getElem
    · rw [dStar_length, repeatWord_length_s20, htake_len, hNh]
    · intro j hj1 hj2
      rw [repeatWord_getElem_s20 M ((dStar N' r').take h) (by rw [htake_len]; exact hh_pos) j hj2]
      simp only [htake_len]
      rw [List.getElem_take]
      have hdiv := Nat.div_add_mod j h
      have hj_eq : j = (j / h) * h + j % h := by rw [Nat.mul_comm] at hdiv; exact hdiv.symm
      have hrot_j := hmod_rot (j / h)
      have h1 : (rotL ((j / h) * h) (dStar N' r'))[j % h]'(by
          rw [rotL_length, dStar_length]; exact Nat.lt_trans (Nat.mod_lt j hh_pos) hh_lt) =
          (dStar N' r')[j % h]'(by rw [dStar_length]; exact Nat.lt_trans (Nat.mod_lt j hh_pos) hh_lt) := by
        simp [hrot_j]
      rw [rotL_getElem ((j / h) * h) (dStar N' r') (j % h) _] at h1
      simp only [dStar_length] at h1
      have hj_lt_N' : j < N' := by rw [dStar_length] at hj1; exact hj1
      have hmodN' : ((j / h) * h + j % h) % N' = j := by
        rw [← hj_eq, Nat.mod_eq_of_lt hj_lt_N']
      simp only [hmodN'] at h1
      exact h1
  have hones_rep : ones (dStar N' r') = M * ones ((dStar N' r').take h) := by
    have aux_ones : ∀ q : Nat,
        ones (repeatWord q ((dStar N' r').take h)) = q * ones ((dStar N' r').take h) := by
      intro q
      induction q with
      | zero => simp [repeatWord, ones]
      | succ q ihq =>
        simp [repeatWord, ones_append, ihq, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    conv => lhs; rw [hrep, aux_ones]
  rw [dStar_ones N' r' (by omega) (by omega)] at hones_rep
  have hMdvdN : M ∣ N' := ⟨h, hNh⟩
  have hMdvdr : M ∣ r' := ⟨ones ((dStar N' r').take h), hones_rep⟩
  have hM_gcd : M ∣ Nat.gcd N' r' := Nat.dvd_gcd hMdvdN hMdvdr
  rw [hcop] at hM_gcd
  have hle1 : M ≤ 1 := Nat.le_of_dvd (by decide) hM_gcd
  omega

private theorem rotL_split_swap (d1 d2 : List Bool) (b1 b2 : Bool) :
    rotL (d1.length + 1) (d1 ++ [b1, b2] ++ d2) = [b2] ++ (d2 ++ d1) ++ [b1] := by
  unfold rotL
  have hne : (d1 ++ [b1, b2] ++ d2).length ≠ 0 := by simp
  simp only [hne, ↓reduceIte]
  have hlen : d1.length + 1 < (d1 ++ [b1, b2] ++ d2).length := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  rw [Nat.mod_eq_of_lt hlen, List.append_assoc]
  change (d1 ++ (b1 :: b2 :: d2)).drop (d1.length + 1) ++
      (d1 ++ (b1 :: b2 :: d2)).take (d1.length + 1) =
    [b2] ++ (d2 ++ d1) ++ [b1]
  rw [List.drop_append, List.take_append]
  have hdrop1 : d1.drop (d1.length + 1) = [] := List.drop_of_length_le (by omega)
  have htake1 : d1.take (d1.length + 1) = d1 := List.take_of_length_le (by omega)
  have hsub : d1.length + 1 - d1.length = 1 := by omega
  simp [hdrop1, htake1, hsub, List.append_assoc]

private theorem exists_min_hit_ge_one (P : Nat → Bool) (n : Nat) (hn : 1 ≤ n) (hPn : P n = true) :
    ∃ m : Nat, 1 ≤ m ∧ m ≤ n ∧ P m = true ∧ ∀ j : Nat, 1 ≤ j → j < m → P j = false := by
  have haux : ∀ k : Nat, k ≤ n →
      (∀ j : Nat, 1 ≤ j → j ≤ k → P j = false) ∨
      (∃ m : Nat, 1 ≤ m ∧ m ≤ k ∧ P m = true ∧ ∀ j : Nat, 1 ≤ j → j < m → P j = false) := by
    intro k hk
    induction k with
    | zero => left; intro j hj1 hj2; omega
    | succ k ih =>
      rcases ih (by omega) with hleft | ⟨m, hm1, hmk, hPm, hmin⟩
      · cases hPk : P (k + 1) with
        | false =>
          left
          intro j hj1 hj2
          by_cases hjk : j ≤ k
          · exact hleft j hj1 hjk
          · have : j = k + 1 := by omega
            subst this; exact hPk
        | true =>
          right
          refine ⟨k + 1, by omega, Nat.le_refl _, hPk, fun j hj1 hj2 => hleft j hj1 (by omega)⟩
      · right
        exact ⟨m, hm1, by omega, hPm, hmin⟩
  rcases haux n (Nat.le_refl n) with hfalse | hex
  · have := hfalse n hn (Nat.le_refl n)
    rw [hPn] at this
    cases this
  · exact hex

/-- **Theorem V4 (`pirillo_single_swap_iff_primitive_christoffel`, **`No-Go #30`**, Tier 1, `(c)`)**:
    Self-contained characterization of the exact scope of the single-swap rotation obstruction:
    a binary word `W` of length `N ≥ 2` with `1 ≤ ones W < N` admits two cyclic rotations
    differing by a single adjacent swap `10 ↔ 01` if and only if `Nat.gcd N (ones W) = 1`
    and `IsInChristoffelOrbit N (ones W) W` (equivalently, `W` is primitive and Christoffel).
    Consequently (`No-Go #30`), `single_swap_rotation_obstruction` covers precisely the
    `k = 0` coprime Christoffel locus and cannot alone extend to `k ≥ 1` neighborhoods or
    non-primitive words.

    *(Citation note: the historical attribution to Pirillo (1999) is tagged
    **`UNVERIFIED_SOURCE`** because the source PDF is absent from `literature/`; the proof
    below is 100% self-contained in pure `Init`.)* -/
theorem pirillo_single_swap_iff_primitive_christoffel
    (W : List Bool) (hN : 2 ≤ W.length) (hr1 : 1 ≤ ones W) (hrN : ones W < W.length) :
    (∃ (s s' : Nat) (d1 d2 : List Bool),
      rotL s W = d1 ++ [true, false] ++ d2 ∧
      rotL s' W = d1 ++ [false, true] ++ d2) ↔
    (Nat.gcd W.length (ones W) = 1 ∧ IsInChristoffelOrbit W.length (ones W) W) := by
  let N := W.length
  let r := ones W
  have hN_pos : 0 < N := by omega
  constructor
  · rintro ⟨s, s', d1, d2, hs, hs'⟩
    let u := d2 ++ d1
    let k1 := d1.length + 1
    have hlen_sum : d1.length + 2 + d2.length = N := by
      have h := congrArg List.length hs
      rw [rotL_length] at h
      simp only [List.length_append, List.length_cons, List.length_nil] at h
      exact h.symm
    have hu_len : u.length = N - 2 := by
      simp only [u, List.length_append]
      omega
    let Y := rotL (s + k1) W
    let X := rotL (s' + k1) W
    have hY_eq : Y = [false] ++ u ++ [true] := by
      change rotL (s + k1) W = [false] ++ (d2 ++ d1) ++ [true]
      rw [← rotL_add k1 s W, hs]
      exact rotL_split_swap d1 d2 true false
    have hX_eq : X = [true] ++ u ++ [false] := by
      change rotL (s' + k1) W = [true] ++ (d2 ++ d1) ++ [false]
      rw [← rotL_add k1 s' W, hs']
      exact rotL_split_swap d1 d2 false true
    have hX_len : X.length = N := rotL_length _ W
    have hY_len : Y.length = N := rotL_length _ W
    obtain ⟨k_inv, hk_inv_lt, hk_inv⟩ := rotL_inv_exists W (s' + k1) hN_pos
    have hrot_YX : rotL ((k_inv + (s + k1)) % N) X = Y := by
      rw [← hX_len, rotL_mod, ← rotL_add (s + k1) k_inv X, hk_inv]
    let t := (k_inv + (s + k1)) % N
    have ht_lt : t < N := Nat.mod_lt _ hN_pos
    have ht_pos : 1 ≤ t := by
      by_cases ht0 : t = 0
      · have hXY : X = Y := by
          have h := hrot_YX
          change rotL t X = Y at h
          rw [ht0, rotL_zero] at h
          exact h
        have h0X : X[0]'(by rw [hX_len]; omega) = true := by simp [hX_eq]
        have h0Y : Y[0]'(by rw [hY_len]; omega) = false := by simp [hY_eq]
        have h0eq : X[0]'(by rw [hX_len]; omega) = Y[0]'(by rw [hY_len]; omega) := by
          simp [hXY]
        rw [h0X, h0Y] at h0eq
        cases h0eq
      · omega
    have hX_0 : X[0]'(by rw [hX_len]; omega) = true := by simp [hX_eq]
    have hX_last : X[N - 1]'(by rw [hX_len]; omega) = false := by
      have hlen1 : ([true] ++ u).length = N - 1 := by simp [hu_len]; omega
      simp only [hX_eq]
      rw [List.getElem_append_right (by omega)]
      simp [hlen1]
    have hY_0 : Y[0]'(by rw [hY_len]; omega) = false := by simp [hY_eq]
    have hY_last : Y[N - 1]'(by rw [hY_len]; omega) = true := by
      have hlen1 : ([false] ++ u).length = N - 1 := by simp [hu_len]; omega
      simp only [hY_eq]
      rw [List.getElem_append_right (by omega)]
      simp [hlen1]
    have hXY_inner : ∀ (j : Nat) (hj1 : 1 ≤ j) (hj2 : j ≤ N - 2),
        Y[j]'(by rw [hY_len]; omega) = X[j]'(by rw [hX_len]; omega) := by
      intro j hj1 hj2
      simp only [hY_eq, hX_eq]
      conv =>
        lhs
        rw [List.getElem_append_left (by simp [hu_len]; omega),
            List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
      conv =>
        rhs
        rw [List.getElem_append_left (by simp [hu_len]; omega),
            List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil]
    have hX_shift : ∀ (j : Nat) (hj : j < N),
        X[(t + j) % N]'(by rw [hX_len]; exact Nat.mod_lt _ hN_pos) =
          Y[j]'(by rw [hY_len]; exact hj) := by
      intro j hj
      have hget := rotL_getElem t X j (by rw [rotL_length, hX_len]; exact hj)
      have hY_get : (rotL t X)[j]'(by rw [rotL_length, hX_len]; exact hj) =
          Y[j]'(by rw [hY_len]; exact hj) := by
        simp [show rotL t X = Y from hrot_YX]
      rw [← hY_get, hget]
      exact getElem_congr_idx (by rw [hX_len]; exact Nat.mod_lt _ (by rw [hX_len] at *; exact hN_pos))
        (by rw [hX_len]; exact Nat.mod_lt _ hN_pos) (by rw [hX_len])
    have hX_t : X[t]'(by rw [hX_len]; exact ht_lt) = false := by
      have h := hX_shift 0 hN_pos
      have hidx : (t + 0) % N = t := by rw [Nat.add_zero, Nat.mod_eq_of_lt ht_lt]
      rw [← getElem_congr_idx (by rw [hX_len]; exact Nat.mod_lt _ hN_pos)
          (by rw [hX_len]; exact ht_lt) hidx, h, hY_0]
    have hX_last_shift : X[(t + (N - 1)) % N]'(by rw [hX_len]; exact Nat.mod_lt _ hN_pos) = true := by
      have h := hX_shift (N - 1) (by omega)
      rw [hY_last] at h
      exact h
    have hX_step : ∀ (j : Nat) (hj1 : 1 ≤ j) (hj2 : j ≤ N - 2),
        X[(t + j) % N]'(by rw [hX_len]; exact Nat.mod_lt _ hN_pos) =
          X[j]'(by rw [hX_len]; omega) := by
      intro j hj1 hj2
      rw [hX_shift j (by omega), hXY_inner j hj1 hj2]
    let f : Nat → Nat := fun k => (k * t) % N
    have hf_step : ∀ k : Nat, f (k + 1) = (t + f k) % N := by
      intro k
      simp only [f, Nat.add_mul, Nat.one_mul]
      rw [Nat.add_comm (k * t) t, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    let P : Nat → Bool := fun k => decide (f k = 0 ∨ f k = N - 1)
    have hPN : P N = true := by
      simp [P, f, Nat.mul_mod_right]
    obtain ⟨m, hm1, hmN, hPm, hm_min⟩ := exists_min_hit_ge_one P N (by omega) hPN
    have hX_fm_false : ∀ k : Nat, 1 ≤ k → k ≤ m →
        X[f k]'(by rw [hX_len]; exact Nat.mod_lt _ hN_pos) = false := by
      intro k hk1
      induction k with
      | zero => omega
      | succ k ih =>
        intro hkm
        by_cases hk0 : k = 0
        · subst hk0
          have hf1 : f 1 = t := by simp [f, Nat.one_mul, Nat.mod_eq_of_lt ht_lt]
          rw [getElem_congr_idx (by rw [hX_len]; exact Nat.mod_lt _ hN_pos)
              (by rw [hX_len]; exact ht_lt) hf1]
          exact hX_t
        · have hk1' : 1 ≤ k := by omega
          have hPk : P k = false := hm_min k hk1' (by omega)
          have hk_inner : 1 ≤ f k ∧ f k ≤ N - 2 := by
            have hlt : f k < N := Nat.mod_lt _ hN_pos
            simp only [P, decide_eq_false_iff_not, not_or] at hPk
            omega
          have hstep := hX_step (f k) hk_inner.1 hk_inner.2
          have hf_eq : f (k + 1) = (t + f k) % N := hf_step k
          have ihk := ih hk1' (by omega)
          rw [getElem_congr_idx (by rw [hX_len]; exact Nat.mod_lt _ hN_pos)
              (by rw [hX_len]; exact Nat.mod_lt _ hN_pos) hf_eq]
          exact hstep.trans ihk
    have hfm_false : X[f m]'(by rw [hX_len]; exact Nat.mod_lt _ hN_pos) = false :=
      hX_fm_false m hm1 (Nat.le_refl m)
    have hfm_ne0 : f m ≠ 0 := by
      intro hz
      have h1 := getElem_congr_idx (l := X) (by rw [hX_len]; exact Nat.mod_lt _ hN_pos)
          (by rw [hX_len]; omega) hz
      rw [hfm_false, hX_0] at h1
      cases h1
    have hfm_last : f m = N - 1 := by
      simp only [P, decide_eq_true_eq] at hPm
      rcases hPm with h0 | hlast
      · exact False.elim (hfm_ne0 h0)
      · exact hlast
    have hm_lt : m < N := by
      by_cases hm_eq : m = N
      · have h0 : f N = 0 := by simp [f, Nat.mul_mod_right]
        rw [hm_eq, h0] at hfm_last
        omega
      · omega
    have hmt_dvd : N ∣ m * t + 1 := by
      have hdiv := Nat.div_add_mod (m * t) N
      have hmod : (m * t) % N = N - 1 := hfm_last
      rw [hmod, Nat.mul_comm] at hdiv
      refine ⟨m * t / N + 1, ?_⟩
      rw [Nat.mul_comm N (m * t / N + 1), Nat.add_mul, Nat.one_mul]
      omega
    have hcop_t : Nat.gcd N t = 1 := by
      let d := Nat.gcd N t
      have hdN : d ∣ N := Nat.gcd_dvd_left N t
      have hdt : d ∣ t := Nat.gcd_dvd_right N t
      have hd1 : d ∣ m * t + 1 := Nat.dvd_trans hdN hmt_dvd
      have hd2 : d ∣ m * t := Nat.dvd_trans hdt (Nat.dvd_mul_left t m)
      have hsub : d ∣ (m * t + 1) - m * t := dvd_sub_s20 hd1 hd2
      rw [Nat.add_sub_cancel_left] at hsub
      have hpos : 0 < d := Nat.gcd_pos_of_pos_left t hN_pos
      exact Nat.le_antisymm (Nat.le_of_dvd (by decide) hsub) hpos
    have hf_inj : ∀ a b : Nat, a < N → b < N → f a = f b → a = b := by
      intro a b ha hb hab
      have aux : ∀ u v : Nat, u ≤ v → v < N → f u = f v → u = v := by
        intro u v huv hv huv_eq
        have hdiff_mod : ((v - u) * t) % N = 0 := by
          have hv_eq : v * t = (v - u) * t + u * t := by
            rw [← Nat.add_mul, show v - u + u = v by omega]
          have h1 : (v * t) % N = (((v - u) * t) % N + (u * t) % N) % N := by
            rw [hv_eq, Nat.add_mod]
          change (u * t) % N = (v * t) % N at huv_eq
          rw [← huv_eq] at h1
          have hlt1 : ((v - u) * t) % N < N := Nat.mod_lt _ hN_pos
          have hlt2 : (u * t) % N < N := Nat.mod_lt _ hN_pos
          by_cases hsum_lt : ((v - u) * t) % N + (u * t) % N < N
          · rw [Nat.mod_eq_of_lt hsum_lt] at h1
            omega
          · have hge : N ≤ ((v - u) * t) % N + (u * t) % N := by omega
            have hlt2N : ((v - u) * t) % N + (u * t) % N - N < N := by omega
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2N] at h1
            omega
        have hdvd_mul : N ∣ (v - u) * t := Nat.dvd_of_mod_eq_zero hdiff_mod
        have hdvd_vu : N ∣ v - u := dvd_of_gcd_one_dvd_mul_right_s20 hcop_t hdvd_mul
        have hzero : v - u = 0 := by
          by_cases hz : v - u = 0
          · exact hz
          · have := Nat.le_of_dvd (by omega) hdvd_vu
            omega
        omega
      rcases Nat.le_total a b with hab_le | hba_le
      · exact aux a b hab_le hb hab
      · exact (aux b a hba_le ha hab.symm).symm
    -- Explicit RT-VW-5 case split: `m = N - 1` vs `m < N - 1`
    have hX_fk_true : ∀ k : Nat, m + 1 ≤ k → k < N →
        X[f k]'(by rw [hX_len]; exact Nat.mod_lt _ hN_pos) = true := by
      by_cases hm_top : m = N - 1
      · intro k hk1 hk2
        omega
      · have hm_lt_top : m < N - 1 := by omega
        intro k hk1 hk2
        have hbase : X[f (m + 1)]'(by rw [hX_len]; exact Nat.mod_lt _ hN_pos) = true := by
          have hfm1 : f (m + 1) = (t + (N - 1)) % N := by
            rw [hf_step m, hfm_last]
          rw [getElem_congr_idx (by rw [hX_len]; exact Nat.mod_lt _ hN_pos)
              (by rw [hX_len]; exact Nat.mod_lt _ hN_pos) hfm1]
          exact hX_last_shift
        have hind : ∀ d : Nat, m + 1 + d < N →
            X[f (m + 1 + d)]'(by rw [hX_len]; exact Nat.mod_lt _ hN_pos) = true := by
          intro d
          induction d with
          | zero =>
            intro _
            simpa [Nat.add_zero] using hbase
          | succ d ihd =>
            intro hlt
            let k0 := m + 1 + d
            have hk0_lt : k0 < N := by omega
            have hne0 : f k0 ≠ 0 := by
              intro hz
              have heq := hf_inj k0 0 hk0_lt hN_pos (hz.trans (by simp [f]))
              omega
            have hnelast : f k0 ≠ N - 1 := by
              intro hlast
              have heq := hf_inj k0 m hk0_lt hm_lt (hlast.trans hfm_last.symm)
              omega
            have hk0_inner : 1 ≤ f k0 ∧ f k0 ≤ N - 2 := by
              have hlt' : f k0 < N := Nat.mod_lt _ hN_pos
              omega
            have hstep := hX_step (f k0) hk0_inner.1 hk0_inner.2
            have hf_eq : f (k0 + 1) = (t + f k0) % N := hf_step k0
            have ih' := ihd hk0_lt
            have hidx : m + 1 + (d + 1) = k0 + 1 := by omega
            rw [getElem_congr_idx (by rw [hX_len]; exact Nat.mod_lt _ hN_pos)
                (by rw [hX_len]; exact Nat.mod_lt _ hN_pos) (congrArg f hidx),
                getElem_congr_idx (by rw [hX_len]; exact Nat.mod_lt _ hN_pos)
                (by rw [hX_len]; exact Nat.mod_lt _ hN_pos) hf_eq]
            exact hstep.trans ih'
        have hdecomp : k = m + 1 + (k - (m + 1)) := by omega
        have hres := hind (k - (m + 1)) (by omega)
        rw [getElem_congr_idx (by rw [hX_len]; exact Nat.mod_lt _ hN_pos)
            (by rw [hX_len]; exact Nat.mod_lt _ hN_pos) (congrArg f hdecomp)]
        exact hres
    let r' := N - m
    have hr'_pos : 1 ≤ r' := by omega
    have hr'_lt : r' < N := by omega
    have hrt_inv : (r' * t) % N = 1 := by
      have hsum : r' * t + m * t = N * t := by
        rw [← Nat.add_mul, show r' + m = N by omega]
      rcases hmt_dvd with ⟨q, hq⟩
      have hq_pos : 1 ≤ q := by
        by_cases hq0 : q = 0
        · simp [hq0] at hq
        · omega
      have hrt_pos : 1 ≤ r' * t := Nat.mul_pos hr'_pos ht_pos
      have hrt_eq : r' * t = (t - q) * N + 1 := by
        have hsum' : r' * t + q * N = t * N + 1 := by
          rw [Nat.mul_comm N q] at hq
          rw [Nat.mul_comm N t] at hsum
          omega
        have h1 : q * N ≤ t * N := by omega
        have hqt : q ≤ t := le_of_mul_le_mul_right_s20 h1 hN_pos
        rw [sub_mul_s20 t q N]
        omega
      rw [hrt_eq, Nat.add_comm ((t - q) * N) 1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hN]
    have hcop_r' : Nat.gcd N r' = 1 := by
      let d := Nat.gcd N r'
      have hdN : d ∣ N := Nat.gcd_dvd_left N r'
      have hdr' : d ∣ r' := Nat.gcd_dvd_right N r'
      have hmod1 : (r' * t) % N = 1 := hrt_inv
      have hdiv := Nat.div_add_mod (r' * t) N
      rw [hmod1, Nat.mul_comm] at hdiv
      have hd1 : d ∣ r' * t := Nat.dvd_trans hdr' (Nat.dvd_mul_right r' t)
      have hd2 : d ∣ (r' * t / N) * N := Nat.dvd_trans hdN (Nat.dvd_mul_left N _)
      have hsub : d ∣ r' * t - (r' * t / N) * N := dvd_sub_s20 hd1 hd2
      have h1 : r' * t - (r' * t / N) * N = 1 := by omega
      rw [h1] at hsub
      have hpos : 0 < d := Nat.gcd_pos_of_pos_left r' hN_pos
      exact Nat.le_antisymm (Nat.le_of_dvd (by decide) hsub) hpos
    have hX_eq_dStar : X = dStar N r' := by
      apply List.ext_getElem
      · rw [hX_len, dStar_length]
      · intro j hj1 hj2
        have hjN : j < N := by rw [dStar_length] at hj2; exact hj2
        let k := (j * r') % N
        have hk_lt : k < N := Nat.mod_lt _ hN_pos
        have hfk : f k = j := by
          simp only [f, k]
          rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod j (r' * t) N, hrt_inv, Nat.mul_one,
              Nat.mod_mod, Nat.mod_eq_of_lt hjN]
        have hXj : X[j]'(by rw [hX_len]; exact hjN) =
            X[f k]'(by rw [hX_len]; exact Nat.mod_lt _ hN_pos) :=
          getElem_congr_idx (by rw [hX_len]; exact hjN)
            (by rw [hX_len]; exact Nat.mod_lt _ hN_pos) hfk.symm
        rw [hXj]
        let q := j * r' / N
        have hdiv : j * r' = q * N + k := by
          have := Nat.div_add_mod (j * r') N
          rw [Nat.mul_comm] at this
          exact this.symm
        simp only [dStar, List.getElem_map, List.getElem_range]
        by_cases hk0 : k = 0
        · have hX0 : X[f k]'(by rw [hX_len]; exact Nat.mod_lt _ hN_pos) = true := by
            have hfk0 : f k = 0 := by simp [f, hk0]
            rw [getElem_congr_idx (l := X) (i := f k) (j := 0)
                (by rw [hX_len]; exact Nat.mod_lt _ hN_pos) (by rw [hX_len]; omega) hfk0]
            exact hX_0
          have hc1 : (j * r' + N - 1) / N = q := by
            rw [hdiv, hk0, Nat.add_zero, show q * N + N - 1 = (N - 1) + q * N by omega,
                Nat.add_mul_div_right _ _ hN_pos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
          have hc2 : ((j + 1) * r' + N - 1) / N = q + 1 := by
            rw [Nat.add_mul, Nat.one_mul, hdiv, hk0, Nat.add_zero,
                show q * N + r' + N - 1 = (r' - 1) + (q + 1) * N by
                  rw [Nat.add_mul, Nat.one_mul]; omega,
                Nat.add_mul_div_right _ _ hN_pos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
          rw [hX0, hc1, hc2]
          simp
        · by_cases hkm : k ≤ m
          · have hXf : X[f k]'(by rw [hX_len]; exact Nat.mod_lt _ hN_pos) = false :=
              hX_fm_false k (by omega) hkm
            have hkr' : k + r' ≤ N := by omega
            have hc1 : (j * r' + N - 1) / N = q + 1 := by
              rw [hdiv, show q * N + k + N - 1 = (k - 1) + (q + 1) * N by
                rw [Nat.add_mul, Nat.one_mul]; omega,
                Nat.add_mul_div_right _ _ hN_pos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
            have hc2 : ((j + 1) * r' + N - 1) / N = q + 1 := by
              rw [Nat.add_mul, Nat.one_mul, hdiv,
                  show q * N + k + r' + N - 1 = (k + r' - 1) + (q + 1) * N by
                    rw [Nat.add_mul, Nat.one_mul]; omega,
                  Nat.add_mul_div_right _ _ hN_pos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
            rw [hXf, hc1, hc2]
            simp
          · have hk1 : m + 1 ≤ k := by omega
            have hXf : X[f k]'(by rw [hX_len]; exact Nat.mod_lt _ hN_pos) = true :=
              hX_fk_true k hk1 hk_lt
            have hkr' : N + 1 ≤ k + r' := by omega
            have hc1 : (j * r' + N - 1) / N = q + 1 := by
              rw [hdiv, show q * N + k + N - 1 = (k - 1) + (q + 1) * N by
                rw [Nat.add_mul, Nat.one_mul]; omega,
                Nat.add_mul_div_right _ _ hN_pos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
            have hc2 : ((j + 1) * r' + N - 1) / N = q + 2 := by
              rw [Nat.add_mul, Nat.one_mul, hdiv,
                  show q * N + k + r' + N - 1 = (k + r' - N - 1) + (q + 2) * N by
                    rw [Nat.add_mul, show (2 : Nat) * N = N + N by omega]; omega,
                  Nat.add_mul_div_right _ _ hN_pos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
            rw [hXf, hc1, hc2]
            simp
    have hr_eq : r = r' := by
      have h1 : r = ones X := by
        change ones W = ones (rotL (s' + k1) W)
        rw [ones_rotL]
      rw [h1, hX_eq_dStar, dStar_ones N r' (by omega) (by omega)]
    rw [← hr_eq] at hcop_r' hX_eq_dStar
    have hW_orb : IsInChristoffelOrbit N r W := by
      refine ⟨k_inv, hk_inv_lt, ?_⟩
      change W = rotL k_inv (dStar N r)
      rw [← hX_eq_dStar]
      exact hk_inv.symm
    exact ⟨hcop_r', hW_orb⟩
  · rintro ⟨hcop, ⟨k0, hk0, hW_eq⟩⟩
    obtain ⟨u, k_inv, _, _, hrot1, hrot2⟩ :=
      christoffel_swap_pair_exists N r hr1 hrN hcop
    have hrotN : rotL N (dStar N r) = dStar N r := by
      have hlen : (dStar N r).length = N := dStar_length N r
      rw [← rotL_mod N (dStar N r), hlen, Nat.mod_self, rotL_zero]
    have _hprim : ∀ p : Nat, 1 ≤ p → p < N → rotL p W ≠ W := by
      intro p hp1 hpN hrot_p
      have hrot_d : rotL p (dStar N r) = dStar N r := by
        obtain ⟨k_inv', _, hk_inv'⟩ := rotL_inv_exists (dStar N r) k0 (by rw [dStar_length]; omega)
        have h1 : rotL k_inv' (rotL p W) = rotL k_inv' W := by rw [hrot_p]
        rw [hW_eq, rotL_add, rotL_add, rotL_add,
            show k0 + (p + k_inv') = (k0 + k_inv') + p by ac_rfl,
            ← rotL_add p (k0 + k_inv'), ← rotL_add k_inv' k0, hk_inv'] at h1
        exact h1
      exact dStar_gcd_prim_period N r p hr1 hrN hcop hp1 hpN hrot_d
    have hs1 : rotL ((N - k0) + (k_inv + 1)) W = u ++ [true, false] ++ [] := by
      rw [hW_eq, rotL_add, ← Nat.add_assoc, show k0 + (N - k0) = N by omega,
          ← rotL_add (k_inv + 1) N (dStar N r), hrotN, hrot2, List.append_nil]
    have hs2 : rotL ((N - k0) + 1) W = u ++ [false, true] ++ [] := by
      rw [hW_eq, rotL_add, ← Nat.add_assoc, show k0 + (N - k0) = N by omega,
          ← rotL_add 1 N (dStar N r), hrotN, hrot1, List.append_nil]
    exact ⟨(N - k0) + (k_inv + 1), (N - k0) + 1, u, [], hs1, hs2⟩

end CollatzResearch
