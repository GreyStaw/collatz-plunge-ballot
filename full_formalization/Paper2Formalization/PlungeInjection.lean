import Paper2Formalization.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.Coprime.Basic

/-!
# Section 2: Orbit Identity, Mod-3 Fiber Cap, Slope Cone, and Single-Shell Plunge Injection

Formalizes:
- Lemma 2.2 (`lem:orbit-crt`): (i) exact affine orbit identity, (ii) bidirectional 2-adic
  parity conjugacy `w_L(x) = w_L(y) ↔ x ≡ y [ZMOD 2^L]`, (iii) exact mod-3 fiber cap `M_crt`.
- Lemma 2.3 (`lem:slope-cone`): (i) `d ≥ 1` and (ii) `d = -1` slope-cone stopping-time bounds.
- Proposition 2.4 (`prop:single-shell`): even-shell injection, single-shell minimal plunge
  cardinality recurrence (2.8), and normalized real shell-density recurrence (2.9).
-/

namespace Paper2Formalization

open scoped Classical

/-! ### Lemma 2.2: Orbit identity, bidirectional 2-adic conjugacy, and mod-3 fiber cap -/

/-- Lemma 2.2(i): Exact affine orbit identity `2^t T_d^t(x) = 3^{S_t(w)} x + d C(w)`. -/
theorem affine_orbit_exact (d : ℤ) (hd : d % 2 = 1) (x : ℤ) (t : ℕ) :
    (2 : ℤ) ^ t * T_d_iter d t x =
      (3 : ℤ) ^ oddCount (parityWord d t x) * x + d * (carrySum (parityWord d t x) : ℤ) := by
  induction t with
  | zero => simp [T_d_iter_zero]
  | succ t ih =>
    rw [parityWord_snoc, T_d_iter_succ]
    have hmod : T_d_iter d t x % 2 = 0 ∨ T_d_iter d t x % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · have hdec : decide (T_d_iter d t x % 2 = 1) = false := by simp [h0]
      rw [hdec, oddCount_append, oddCount_cons_false, oddCount_nil, add_zero, carrySum_snoc_false]
      have h2 := two_mul_T_d_even d (T_d_iter d t x) h0
      calc
        (2 : ℤ) ^ (t + 1) * T_d d (T_d_iter d t x)
            = (2 : ℤ) ^ t * (2 * T_d d (T_d_iter d t x)) := by ring
        _ = (2 : ℤ) ^ t * T_d_iter d t x := by rw [h2]
        _ = (3 : ℤ) ^ oddCount (parityWord d t x) * x +
              d * (carrySum (parityWord d t x) : ℤ) := ih
    · have hdec : decide (T_d_iter d t x % 2 = 1) = true := by simp [h1]
      rw [hdec, oddCount_append, oddCount_cons_true, oddCount_nil, zero_add,
          carrySum_snoc_true, parityWord_length]
      have h2 := two_mul_T_d_odd d (T_d_iter d t x) hd h1
      push_cast
      calc
        (2 : ℤ) ^ (t + 1) * T_d d (T_d_iter d t x)
            = (2 : ℤ) ^ t * (2 * T_d d (T_d_iter d t x)) := by ring
        _ = (2 : ℤ) ^ t * (3 * T_d_iter d t x + d) := by rw [h2]
        _ = 3 * ((2 : ℤ) ^ t * T_d_iter d t x) + d * (2 : ℤ) ^ t := by ring
        _ = 3 * ((3 : ℤ) ^ oddCount (parityWord d t x) * x +
              d * (carrySum (parityWord d t x) : ℤ)) + d * (2 : ℤ) ^ t := by rw [ih]
        _ = (3 : ℤ) ^ (oddCount (parityWord d t x) + 1) * x +
              d * (3 * (carrySum (parityWord d t x) : ℤ) + (2 : ℤ) ^ t) := by ring

/-- Helper: `2^{L+1} ∣ (x - y)` propagates to `2^L ∣ (T_d d x - T_d d y)`. -/
private theorem T_d_mod_pow2_step (d : ℤ) (hd : d % 2 = 1) (L : ℕ) (x y : ℤ)
    (hdiv : (2 : ℤ) ^ (L + 1) ∣ (x - y)) :
    x % 2 = y % 2 ∧ (2 : ℤ) ^ L ∣ (T_d d x - T_d d y) := by
  have h2 : (2 : ℤ) ∣ (x - y) := dvd_trans ⟨(2 : ℤ) ^ L, by ring⟩ hdiv
  have hpar : x % 2 = y % 2 := by omega
  refine ⟨hpar, ?_⟩
  rcases hdiv with ⟨q, hq⟩
  have hmod : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · have hy0 : y % 2 = 0 := by omega
    have hx2 := two_mul_T_d_even d x h0
    have hy2 := two_mul_T_d_even d y hy0
    refine ⟨q, ?_⟩
    have hmul : 2 * (T_d d x - T_d d y) = 2 * ((2 : ℤ) ^ L * q) := by
      calc
        2 * (T_d d x - T_d d y) = 2 * T_d d x - 2 * T_d d y := by ring
        _ = x - y := by rw [hx2, hy2]
        _ = (2 : ℤ) ^ (L + 1) * q := hq
        _ = 2 * ((2 : ℤ) ^ L * q) := by ring
    omega
  · have hy1 : y % 2 = 1 := by omega
    have hx2 := two_mul_T_d_odd d x hd h1
    have hy2 := two_mul_T_d_odd d y hd hy1
    refine ⟨3 * q, ?_⟩
    have hmul : 2 * (T_d d x - T_d d y) = 2 * ((2 : ℤ) ^ L * (3 * q)) := by
      calc
        2 * (T_d d x - T_d d y) = 2 * T_d d x - 2 * T_d d y := by ring
        _ = (3 * x + d) - (3 * y + d) := by rw [hx2, hy2]
        _ = 3 * (x - y) := by ring
        _ = 3 * ((2 : ℤ) ^ (L + 1) * q) := by rw [hq]
        _ = 2 * ((2 : ℤ) ^ L * (3 * q)) := by ring
    omega

/-- Lemma 2.2(ii): Bidirectional 2-adic parity conjugacy
`w_L(x) = w_L(y) ↔ (2^L : ℤ) ∣ (x - y)`. -/
theorem parityWord_eq_iff_dvd_pow2 (d : ℤ) (hd : d % 2 = 1) (L : ℕ) (x y : ℤ) :
    parityWord d L x = parityWord d L y ↔ (2 : ℤ) ^ L ∣ (x - y) := by
  constructor
  · intro hw
    have hx := affine_orbit_exact d hd x L
    have hy := affine_orbit_exact d hd y L
    rw [hw] at hx
    have hdiff : (3 : ℤ) ^ oddCount (parityWord d L y) * (x - y) =
        (2 : ℤ) ^ L * (T_d_iter d L x - T_d_iter d L y) := by linarith
    have hcop_nat : Nat.Coprime (2 ^ L) (3 ^ oddCount (parityWord d L y)) :=
      (by decide : Nat.Coprime 2 3).pow L (oddCount (parityWord d L y))
    have hcop : IsCoprime ((2 : ℤ) ^ L) ((3 : ℤ) ^ oddCount (parityWord d L y)) := by
      have hgcd : Int.gcd ((2 : ℤ) ^ L) ((3 : ℤ) ^ oddCount (parityWord d L y)) = 1 := by
        unfold Int.gcd
        rw [Int.natAbs_pow, Int.natAbs_pow]
        exact hcop_nat
      refine ⟨Int.gcdA ((2 : ℤ) ^ L) ((3 : ℤ) ^ oddCount (parityWord d L y)),
              Int.gcdB ((2 : ℤ) ^ L) ((3 : ℤ) ^ oddCount (parityWord d L y)), ?_⟩
      have hab := Int.gcd_eq_gcd_ab ((2 : ℤ) ^ L) ((3 : ℤ) ^ oddCount (parityWord d L y))
      rw [hgcd, Nat.cast_one] at hab
      rw [mul_comm _ ((2 : ℤ) ^ L), mul_comm _ ((3 : ℤ) ^ oddCount (parityWord d L y)), ← hab]
    exact hcop.dvd_of_dvd_mul_left ⟨T_d_iter d L x - T_d_iter d L y, hdiff⟩
  · induction L generalizing x y with
    | zero => intro _; rfl
    | succ L ih =>
      intro hdiv
      have ⟨hpar, hstep⟩ := T_d_mod_pow2_step d hd L x y hdiv
      simp only [parityWord, hpar, ih (T_d d x) (T_d d y) hstep]

/-- Equivalently in `Int.ModEq` notation. -/
theorem parityWord_eq_iff_modEq (d : ℤ) (hd : d % 2 = 1) (L : ℕ) (x y : ℤ) :
    parityWord d L x = parityWord d L y ↔ x ≡ y [ZMOD (2 : ℤ) ^ L] := by
  rw [parityWord_eq_iff_dvd_pow2 d hd L x y, Int.modEq_iff_dvd, dvd_sub_comm]

/-- Helper: among `m` consecutive terms of an arithmetic progression with step `s` coprime to `3`,
at least `m / 3` terms are divisible by `3`. -/
private theorem card_filter_not_dvd3_ap_le (y₀ s : ℤ) (hs : ¬ ((3 : ℤ) ∣ s)) (m : ℕ) :
    ((Finset.range m).filter (fun j : ℕ => ¬ ((3 : ℤ) ∣ (y₀ + s * j)))).card ≤ m - m / 3 := by
  have hpart :
      ((Finset.range m).filter (fun j : ℕ => ¬ ((3 : ℤ) ∣ (y₀ + s * j)))).card +
      ((Finset.range m).filter (fun j : ℕ => (3 : ℤ) ∣ (y₀ + s * j))).card = m := by
    rw [add_comm, Finset.filter_card_add_filter_neg_card_eq_card, Finset.card_range]
  suffices hdiv : m / 3 ≤ ((Finset.range m).filter (fun j : ℕ => (3 : ℤ) ∣ (y₀ + s * j))).card by
    omega
  -- In every 3-element block {3q, 3q+1, 3q+2}, there is an element divisible by 3.
  have hblock : ∀ q : ℕ, ∃ r < 3, (3 : ℤ) ∣ (y₀ + s * (3 * q + r : ℕ)) := by
    intro q
    have hs_mod : s % 3 = 1 ∨ s % 3 = 2 := by omega
    have hy_mod : y₀ % 3 = 0 ∨ y₀ % 3 = 1 ∨ y₀ % 3 = 2 := by omega
    have hstep : ∀ r : ℕ, (y₀ + s * ((3 * q + r : ℕ) : ℤ)) % 3 = (y₀ % 3 + (s % 3) * (r : ℤ)) % 3 := by
      intro r
      push_cast
      have heq : y₀ + s * (3 * (q : ℤ) + (r : ℤ)) = (y₀ + s * (r : ℤ)) + 3 * (s * (q : ℤ)) := by ring
      rw [heq, Int.add_mul_emod_self_left, Int.add_emod, Int.mul_emod]
      conv_rhs => rw [Int.add_emod, Int.mul_emod]
      simp
    rcases hs_mod with hs1 | hs2 <;> rcases hy_mod with hy0 | hy1 | hy2
    · exact ⟨0, by omega, Int.dvd_iff_emod_eq_zero.mpr (by rw [hstep, hs1, hy0]; norm_num)⟩
    · exact ⟨2, by omega, Int.dvd_iff_emod_eq_zero.mpr (by rw [hstep, hs1, hy1]; norm_num)⟩
    · exact ⟨1, by omega, Int.dvd_iff_emod_eq_zero.mpr (by rw [hstep, hs1, hy2]; norm_num)⟩
    · exact ⟨0, by omega, Int.dvd_iff_emod_eq_zero.mpr (by rw [hstep, hs2, hy0]; norm_num)⟩
    · exact ⟨1, by omega, Int.dvd_iff_emod_eq_zero.mpr (by rw [hstep, hs2, hy1]; norm_num)⟩
    · exact ⟨2, by omega, Int.dvd_iff_emod_eq_zero.mpr (by rw [hstep, hs2, hy2]; norm_num)⟩
  choose rfn hrlt hrdvd using hblock
  let f : ℕ → ℕ := fun q => 3 * q + rfn q
  have hmaps : Set.MapsTo f (Finset.range (m / 3))
      ((Finset.range m).filter (fun j : ℕ => (3 : ℤ) ∣ (y₀ + s * j))) := by
    intro q hq
    simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_filter] at hq ⊢
    refine ⟨?_, hrdvd q⟩
    dsimp only [f]
    have := hrlt q
    omega
  have hinj : Set.InjOn f (Finset.range (m / 3)) := by
    intro q₁ _ q₂ _ hEq
    dsimp only [f] at hEq
    have h1 := hrlt q₁
    have h2 := hrlt q₂
    omega
  calc
    m / 3 = (Finset.range (m / 3)).card := (Finset.card_range _).symm
    _ ≤ ((Finset.range m).filter (fun j : ℕ => (3 : ℤ) ∣ (y₀ + s * j))).card :=
      Finset.card_le_card_of_injOn f hmaps hinj

/-- Lemma 2.2(iii): Exact mod-3 fiber cap `M_crt(A_k, L)` inside shell `I_k`. -/
theorem card_shell_parityWord_not_div3_le (d : ℤ) (hd : d % 2 = 1)
    (A₁ k L : ℕ) (_hA : 1 ≤ A₁) (hk : 1 ≤ k) (w : List Bool) :
    ((shellI A₁ k).filter (fun y => parityWord d L y = w ∧ ¬ ((3 : ℤ) ∣ y))).card ≤
      M_crt (shellLo A₁ k) L := by
  set F := (shellI A₁ k).filter (fun y => parityWord d L y = w ∧ ¬ ((3 : ℤ) ∣ y))
  by_cases hne : F.Nonempty
  · set y₀ := F.min' hne
    have hy₀_mem : y₀ ∈ F := Finset.min'_mem F hne
    have hy₀_I : y₀ ∈ shellI A₁ k := (Finset.mem_filter.mp hy₀_mem).1
    have hy₀_w : parityWord d L y₀ = w := (Finset.mem_filter.mp hy₀_mem).2.1
    have hy₀_bounds := (mem_shellI_iff hk).mp hy₀_I
    set A_k := shellLo A₁ k
    set m := (A_k + 2 ^ L - 1) / 2 ^ L
    have hm_bound : A_k ≤ m * 2 ^ L := by
      have hpos : 0 < 2 ^ L := Nat.two_pow_pos L
      have hdiv := Nat.div_add_mod (A_k + 2 ^ L - 1) (2 ^ L)
      have hmod := Nat.mod_lt (A_k + 2 ^ L - 1) hpos
      have h1 : 2 ^ L * m + (A_k + 2 ^ L - 1) % 2 ^ L = A_k + 2 ^ L - 1 := hdiv
      rw [mul_comm] at h1
      omega
    let f : ℤ → ℕ := fun y => ((y - y₀) / (2 : ℤ) ^ L).toNat
    let T := (Finset.range m).filter (fun j : ℕ => ¬ ((3 : ℤ) ∣ (y₀ + (2 : ℤ) ^ L * j)))
    have hmaps : Set.MapsTo f (F : Set ℤ) (T : Set ℕ) := by
      intro y hy
      simp only [Finset.mem_coe] at hy ⊢
      have hy_I : y ∈ shellI A₁ k := (Finset.mem_filter.mp hy).1
      have hy_w : parityWord d L y = w := (Finset.mem_filter.mp hy).2.1
      have hy_nd3 : ¬ ((3 : ℤ) ∣ y) := (Finset.mem_filter.mp hy).2.2
      have hy_ge : y₀ ≤ y := Finset.min'_le F y hy
      have hy_bounds := (mem_shellI_iff hk).mp hy_I
      have hdvd : (2 : ℤ) ^ L ∣ (y - y₀) := by
        rw [← parityWord_eq_iff_dvd_pow2 d hd L y y₀, hy_w, hy₀_w]
      have h2pos : (0 : ℤ) < (2 : ℤ) ^ L := by positivity
      have hq_nonneg : 0 ≤ (y - y₀) / (2 : ℤ) ^ L := Int.ediv_nonneg (by omega) h2pos.le
      have hrecon : y₀ + (2 : ℤ) ^ L * (f y : ℕ) = y := by
        dsimp only [f]
        rw [Int.toNat_of_nonneg hq_nonneg, Int.mul_ediv_cancel' hdvd]
        ring
      have hlt_A : y - y₀ < (A_k : ℤ) := by omega
      have hlt_m : f y < m := by
        have hmul : (2 : ℤ) ^ L * (f y : ℤ) < (2 : ℤ) ^ L * (m : ℤ) := by
          have : (A_k : ℤ) ≤ (m : ℤ) * (2 : ℤ) ^ L := by exact_mod_cast hm_bound
          linarith
        have : (f y : ℤ) < (m : ℤ) := lt_of_mul_lt_mul_left hmul h2pos.le
        exact_mod_cast this
      simp only [T, Finset.mem_filter, Finset.mem_range]
      exact ⟨hlt_m, by rw [hrecon]; exact hy_nd3⟩
    have hinj : Set.InjOn f (F : Set ℤ) := by
      intro y₁ hy₁ y₂ hy₂ hEq
      simp only [Finset.mem_coe] at hy₁ hy₂
      have h1_ge : y₀ ≤ y₁ := Finset.min'_le F y₁ hy₁
      have h2_ge : y₀ ≤ y₂ := Finset.min'_le F y₂ hy₂
      have hdvd1 : (2 : ℤ) ^ L ∣ (y₁ - y₀) := by
        rw [← parityWord_eq_iff_dvd_pow2 d hd L y₁ y₀,
            (Finset.mem_filter.mp hy₁).2.1, hy₀_w]
      have hdvd2 : (2 : ℤ) ^ L ∣ (y₂ - y₀) := by
        rw [← parityWord_eq_iff_dvd_pow2 d hd L y₂ y₀,
            (Finset.mem_filter.mp hy₂).2.1, hy₀_w]
      have h2pos : (0 : ℤ) < (2 : ℤ) ^ L := by positivity
      have hq1 : 0 ≤ (y₁ - y₀) / (2 : ℤ) ^ L := Int.ediv_nonneg (by omega) h2pos.le
      have hq2 : 0 ≤ (y₂ - y₀) / (2 : ℤ) ^ L := Int.ediv_nonneg (by omega) h2pos.le
      have hqEq : (y₁ - y₀) / (2 : ℤ) ^ L = (y₂ - y₀) / (2 : ℤ) ^ L := by
        have : ((f y₁ : ℕ) : ℤ) = ((f y₂ : ℕ) : ℤ) := congrArg Nat.cast hEq
        dsimp only [f] at this
        rwa [Int.toNat_of_nonneg hq1, Int.toNat_of_nonneg hq2] at this
      have hsub1 := Int.mul_ediv_cancel' hdvd1
      have hsub2 := Int.mul_ediv_cancel' hdvd2
      rw [hqEq] at hsub1
      linarith
    have hnd3_pow2 : ¬ ((3 : ℤ) ∣ (2 : ℤ) ^ L) := by
      intro h3
      have hnat : 3 ∣ 2 ^ L := by exact_mod_cast h3
      have hcop : Nat.Coprime 3 (2 ^ L) := (by decide : Nat.Coprime 3 2).pow_right L
      have := Nat.dvd_gcd (dvd_refl 3) hnat
      rw [hcop.gcd_eq_one] at this
      omega
    calc
      F.card ≤ T.card := Finset.card_le_card_of_injOn f hmaps hinj
      _ ≤ m - m / 3 := card_filter_not_dvd3_ap_le y₀ ((2 : ℤ) ^ L) hnd3_pow2 m
      _ = M_crt A_k L := rfl
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-! ### Lemma 2.3: Slope-cone stopping-time lemma -/

/-- Generalized weighted carrySum lemma: for any extra exponent `e : ℕ`,
`3^(e+1) * C(w) ≤ oddCount(w) * 2^L` whenever every `j < w.length` with `w[j] = true` obeys
`3^(e + oddCount(w) - oddCount(w.take j)) * 2^j ≤ 2^L`. -/
private theorem pow3_mul_carrySum_le (w : List Bool) (L e : ℕ)
    (hpref : ∀ j, j < w.length →
      (3 : ℤ) ^ (e + (oddCount w - oddCount (w.take j))) * (2 : ℤ) ^ j ≤ (2 : ℤ) ^ L) :
    (3 : ℤ) ^ (e + 1) * (carrySum w : ℤ) ≤ (oddCount w : ℤ) * (2 : ℤ) ^ L := by
  induction w using List.reverseRecOn generalizing e with
  | nil =>
    simp
  | append_singleton u b ih =>
    cases b
    · rw [carrySum_snoc_false, oddCount_append, oddCount_cons_false, oddCount_nil, add_zero]
      apply ih e
      intro j hj
      have h := hpref j (by simp; omega)
      rwa [oddCount_append, oddCount_cons_false, oddCount_nil, add_zero,
           List.take_append_of_le_length hj.le] at h
    · rw [carrySum_snoc_true, oddCount_append, oddCount_cons_true, oddCount_nil, zero_add]
      have hlast : (3 : ℤ) ^ (e + 1) * (2 : ℤ) ^ u.length ≤ (2 : ℤ) ^ L := by
        have h := hpref u.length (by simp)
        rw [oddCount_append, oddCount_cons_true, oddCount_nil, zero_add,
            List.take_append_of_le_length le_rfl, List.take_length,
            Nat.add_sub_cancel_left] at h
        exact h
      have hsub : (3 : ℤ) ^ ((e + 1) + 1) * (carrySum u : ℤ) ≤ (oddCount u : ℤ) * (2 : ℤ) ^ L := by
        apply ih (e + 1)
        intro j hj
        have h := hpref j (by simp; omega)
        rw [oddCount_append, oddCount_cons_true, oddCount_nil, zero_add,
            List.take_append_of_le_length hj.le] at h
        have hle : oddCount (u.take j) ≤ oddCount u := by
          have := congrArg oddCount (List.take_append_drop j u)
          rw [oddCount_append] at this
          omega
        have hexp : e + 1 + (oddCount u - oddCount (u.take j)) =
            e + (oddCount u + 1 - oddCount (u.take j)) := by omega
        rwa [hexp]
      push_cast
      have hpow : (3 : ℤ) ^ (e + 1) * (3 * (carrySum u : ℤ) + (2 : ℤ) ^ u.length) =
          (3 : ℤ) ^ ((e + 1) + 1) * (carrySum u : ℤ) + (3 : ℤ) ^ (e + 1) * (2 : ℤ) ^ u.length := by
        ring
      rw [hpow]
      linarith

/-- Lemma 2.3(ii): Slope-cone bound for `d = -1` (zero carry error). -/
theorem slope_cone_neg (L Y_low B : ℕ) (x : ℤ) (hx : x ≤ B)
    (hstay : ∀ t, 1 ≤ t → t ≤ L → (Y_low : ℤ) ≤ T_d_iter (-1) t x) :
    ∀ t, 1 ≤ t → t ≤ L →
      (B : ℤ) * (3 : ℤ) ^ oddCount ((parityWord (-1) L x).take t) ≥ (Y_low : ℤ) * (2 : ℤ) ^ t := by
  intro t ht1 htL
  rw [parityWord_take (-1) L t x htL]
  have haff := affine_orbit_exact (-1) (by decide : (-1 : ℤ) % 2 = 1) x t
  have hstay_t := hstay t ht1 htL
  have h2pos : (0 : ℤ) ≤ (2 : ℤ) ^ t := by positivity
  have h3pos : (0 : ℤ) ≤ (3 : ℤ) ^ oddCount (parityWord (-1) t x) := by positivity
  have hC : (0 : ℤ) ≤ (carrySum (parityWord (-1) t x) : ℤ) := Nat.cast_nonneg _
  have h1 : (Y_low : ℤ) * (2 : ℤ) ^ t ≤ (2 : ℤ) ^ t * T_d_iter (-1) t x := by
    have := mul_le_mul_of_nonneg_left hstay_t h2pos; linarith
  have h2 : (3 : ℤ) ^ oddCount (parityWord (-1) t x) * x ≤
      (B : ℤ) * (3 : ℤ) ^ oddCount (parityWord (-1) t x) := by
    have := mul_le_mul_of_nonneg_right hx h3pos; linarith
  linarith

/-- Lemma 2.3(i): Slope-cone stopping-time bound for odd `d ≥ 1`. -/
theorem slope_cone_pos (d : ℤ) (hd2 : d % 2 = 1) (hd1 : 1 ≤ d)
    (L Y_low B : ℕ) (hY : 1 ≤ Y_low) (hYB : Y_low ≤ B)
    (hL_cond : d * (L : ℤ) < 3 * (Y_low : ℤ))
    (x : ℤ) (hxB : x ≤ B)
    (hstay : ∀ t, 1 ≤ t → t ≤ L → (Y_low : ℤ) ≤ T_d_iter d t x) :
    ∀ t, 1 ≤ t → t ≤ L →
      (3 * (B : ℤ)) * (3 : ℤ) ^ oddCount ((parityWord d L x).take t) ≥
        (3 * (Y_low : ℤ) - d * (L : ℤ)) * (2 : ℤ) ^ t := by
  by_contra hnot
  push_neg at hnot
  have hex : ∃ τ, 1 ≤ τ ∧ τ ≤ L ∧
      (3 * (B : ℤ)) * (3 : ℤ) ^ oddCount ((parityWord d L x).take τ) <
        (3 * (Y_low : ℤ) - d * (L : ℤ)) * (2 : ℤ) ^ τ := by
    rcases hnot with ⟨t, ht1, htL, hlt⟩
    exact ⟨t, ht1, htL, hlt⟩
  let τ := Nat.find hex
  have hτ_spec := Nat.find_spec hex
  have hτ1 : 1 ≤ τ := hτ_spec.1
  have hτL : τ ≤ L := hτ_spec.2.1
  have hτ_fail : (3 * (B : ℤ)) * (3 : ℤ) ^ oddCount (parityWord d τ x) <
      (3 * (Y_low : ℤ) - d * (L : ℤ)) * (2 : ℤ) ^ τ := by
    have := hτ_spec.2.2
    rwa [parityWord_take d L τ x hτL] at this
  have hprev : ∀ j, j < τ →
      (3 * (Y_low : ℤ) - d * (L : ℤ)) * (2 : ℤ) ^ j ≤
        (3 * (B : ℤ)) * (3 : ℤ) ^ oddCount (parityWord d j x) := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0
      simp only [pow_zero, mul_one, parityWord_zero, oddCount_nil]
      have : (0 : ℤ) ≤ d * (L : ℤ) := by positivity
      omega
    · have hj1 : 1 ≤ j := by omega
      have hjL : j ≤ L := by omega
      have hmin := Nat.find_min hex hj
      push_neg at hmin
      have hge := hmin hj1 hjL
      rwa [parityWord_take d L j x hjL] at hge
  have hpref : ∀ j, j < (parityWord d τ x).length →
      (3 : ℤ) ^ (0 + (oddCount (parityWord d τ x) - oddCount ((parityWord d τ x).take j))) *
        (2 : ℤ) ^ j ≤ (2 : ℤ) ^ τ := by
    intro j hj
    rw [parityWord_length] at hj
    rw [zero_add, parityWord_take d τ j x hj.le]
    have hp := hprev j hj
    have hcoeff_pos : (0 : ℤ) < 3 * (Y_low : ℤ) - d * (L : ℤ) := by omega
    have h3B_pos : (0 : ℤ) < 3 * (B : ℤ) := by omega
    have hle_odd : oddCount (parityWord d j x) ≤ oddCount (parityWord d τ x) := by
      have := congrArg oddCount (List.take_append_drop j (parityWord d τ x))
      rw [oddCount_append, parityWord_take d τ j x hj.le] at this
      omega
    have hpow_split : (3 : ℤ) ^ oddCount (parityWord d τ x) =
        (3 : ℤ) ^ oddCount (parityWord d j x) *
          (3 : ℤ) ^ (oddCount (parityWord d τ x) - oddCount (parityWord d j x)) := by
      rw [← pow_add, Nat.add_sub_of_le hle_odd]
    have hmul_lt :
        ((3 * (Y_low : ℤ) - d * (L : ℤ)) * (3 * (B : ℤ)) *
          (3 : ℤ) ^ oddCount (parityWord d j x)) *
          ((3 : ℤ) ^ (oddCount (parityWord d τ x) - oddCount (parityWord d j x)) * (2 : ℤ) ^ j) <
        ((3 * (Y_low : ℤ) - d * (L : ℤ)) * (3 * (B : ℤ)) *
          (3 : ℤ) ^ oddCount (parityWord d j x)) * (2 : ℤ) ^ τ := by
      have h1 : (3 * (B : ℤ)) * (3 : ℤ) ^ oddCount (parityWord d τ x) *
            ((3 * (Y_low : ℤ) - d * (L : ℤ)) * (2 : ℤ) ^ j) <
          (3 * (Y_low : ℤ) - d * (L : ℤ)) * (2 : ℤ) ^ τ *
            ((3 * (B : ℤ)) * (3 : ℤ) ^ oddCount (parityWord d j x)) := by
        have hpos1 : (0 : ℤ) < (3 * (Y_low : ℤ) - d * (L : ℤ)) * (2 : ℤ) ^ j := by positivity
        have hpos2 : (0 : ℤ) < (3 * (Y_low : ℤ) - d * (L : ℤ)) * (2 : ℤ) ^ τ := by positivity
        calc
          (3 * (B : ℤ)) * (3 : ℤ) ^ oddCount (parityWord d τ x) *
              ((3 * (Y_low : ℤ) - d * (L : ℤ)) * (2 : ℤ) ^ j)
              < (3 * (Y_low : ℤ) - d * (L : ℤ)) * (2 : ℤ) ^ τ *
                  ((3 * (Y_low : ℤ) - d * (L : ℤ)) * (2 : ℤ) ^ j) :=
                mul_lt_mul_of_pos_right hτ_fail hpos1
          _ ≤ (3 * (Y_low : ℤ) - d * (L : ℤ)) * (2 : ℤ) ^ τ *
                ((3 * (B : ℤ)) * (3 : ℤ) ^ oddCount (parityWord d j x)) :=
                mul_le_mul_of_nonneg_left hp hpos2.le
      rw [hpow_split] at h1
      linarith
    have hfac_pos : (0 : ℤ) < (3 * (Y_low : ℤ) - d * (L : ℤ)) * (3 * (B : ℤ)) *
        (3 : ℤ) ^ oddCount (parityWord d j x) := by positivity
    exact (lt_of_mul_lt_mul_left hmul_lt hfac_pos.le).le
  have hcarry : 3 * (carrySum (parityWord d τ x) : ℤ) ≤ (L : ℤ) * (2 : ℤ) ^ τ := by
    have h1 := pow3_mul_carrySum_le (parityWord d τ x) τ 0 hpref
    simp only [zero_add, pow_one] at h1
    have hodd_le : (oddCount (parityWord d τ x) : ℤ) ≤ (L : ℤ) := by
      have := oddCount_le_length (parityWord d τ x)
      rw [parityWord_length] at this
      exact_mod_cast le_trans this hτL
    have h2pos : (0 : ℤ) ≤ (2 : ℤ) ^ τ := by positivity
    exact le_trans h1 (mul_le_mul_of_nonneg_right hodd_le h2pos)
  have haff := affine_orbit_exact d hd2 x τ
  have hstay_τ := hstay τ hτ1 hτL
  have h3pos : (0 : ℤ) ≤ (3 : ℤ) ^ oddCount (parityWord d τ x) := by positivity
  have h2pos : (0 : ℤ) < (2 : ℤ) ^ τ := by positivity
  have hcontra : 3 * ((2 : ℤ) ^ τ * T_d_iter d τ x) < 3 * (Y_low : ℤ) * (2 : ℤ) ^ τ := by
    have hmul1 : 3 * x * (3 : ℤ) ^ oddCount (parityWord d τ x) ≤
        3 * (B : ℤ) * (3 : ℤ) ^ oddCount (parityWord d τ x) :=
      mul_le_mul_of_nonneg_right (by omega : 3 * x ≤ 3 * (B : ℤ)) h3pos
    have hmul2 : d * (3 * (carrySum (parityWord d τ x) : ℤ)) ≤
        d * ((L : ℤ) * (2 : ℤ) ^ τ) := mul_le_mul_of_nonneg_left hcarry (by omega)
    calc
      3 * ((2 : ℤ) ^ τ * T_d_iter d τ x)
          = 3 * x * (3 : ℤ) ^ oddCount (parityWord d τ x) +
              d * (3 * (carrySum (parityWord d τ x) : ℤ)) := by rw [haff]; ring
      _ ≤ 3 * (B : ℤ) * (3 : ℤ) ^ oddCount (parityWord d τ x) +
            d * ((L : ℤ) * (2 : ℤ) ^ τ) := add_le_add hmul1 hmul2
      _ < (3 * (Y_low : ℤ) - d * (L : ℤ)) * (2 : ℤ) ^ τ + d * ((L : ℤ) * (2 : ℤ) ^ τ) :=
            add_lt_add_of_lt_of_le hτ_fail le_rfl
      _ = 3 * (Y_low : ℤ) * (2 : ℤ) ^ τ := by ring
  have hge : 3 * (Y_low : ℤ) * (2 : ℤ) ^ τ ≤ 3 * ((2 : ℤ) ^ τ * T_d_iter d τ x) := by
    have := mul_le_mul_of_nonneg_left hstay_τ (by positivity : (0 : ℤ) ≤ 3 * (2 : ℤ) ^ τ)
    linarith
  exact not_lt_of_ge hge hcontra

/-! ### Proposition 2.4: Even-shell injection and single-shell minimal plunge recurrence -/

/-- Helper: `T_d` iterates stay inside `S` and are injective on `S`. -/
theorem AdmissibleSet.iter_mapsTo {d : ℤ} {A₁ : ℕ} {S : Set ℤ}
    (hS : AdmissibleSet d A₁ S) (t : ℕ) :
    Set.MapsTo (T_d_iter d t) S S := by
  induction t with
  | zero => exact Set.mapsTo_id S
  | succ t ih =>
    intro x hx
    rw [T_d_iter_succ]
    exact hS.mapsTo (ih hx)

theorem AdmissibleSet.iter_injOn {d : ℤ} {A₁ : ℕ} {S : Set ℤ}
    (hS : AdmissibleSet d A₁ S) (t : ℕ) :
    Set.InjOn (T_d_iter d t) S := by
  induction t with
  | zero => exact Set.injOn_id S
  | succ t ih =>
    intro x hx y hy hEq
    rw [T_d_iter_succ, T_d_iter_succ] at hEq
    exact ih hx hy (hS.injOn (hS.iter_mapsTo t hx) (hS.iter_mapsTo t hy) hEq)

/-- Proposition 2.4(i): Even-shell injection `e_k^even ≤ e_{k-1}`. -/
theorem even_shell_card_le {d : ℤ} {A₁ : ℕ} {S : Set ℤ}
    (hS : AdmissibleSet d A₁ S) (k : ℕ) (hk : 1 ≤ k) :
    e_even A₁ k S ≤ e_tot A₁ (k - 1) S := by
  unfold e_even e_tot
  refine Finset.card_le_card_of_injOn (T_d d) ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, shellEven, shellElems, Finset.mem_filter] at hx ⊢
    rcases hx with ⟨⟨hxI, hxS⟩, hxeven⟩
    have hx_bounds := (mem_shellI_iff hk).mp hxI
    have h2 := two_mul_T_d_even d x hxeven
    have hTxS : T_d d x ∈ S := hS.mapsTo hxS
    by_cases hk1 : k = 1
    · subst hk1
      rw [shellLo_one] at hx_bounds
      have hge := hS.lower_bound (T_d d x) hTxS
      omega
    · have hk2 : 1 ≤ k - 1 := by omega
      have hsh : shellLo A₁ k = 2 * shellLo A₁ (k - 1) := by
        have h := shellLo_succ A₁ (k - 1) hk2
        have : k - 1 + 1 = k := by omega
        rwa [this] at h
      refine ⟨(mem_shellI_iff hk2).mpr ⟨?_, ?_⟩, hTxS⟩ <;> omega
  · intro x hx y hy hEq
    simp only [Finset.mem_coe, shellEven, shellElems, Finset.mem_filter] at hx hy
    exact hS.injOn hx.1.2 hy.1.2 hEq

/-- Proposition 2.4(ii): Exact single-shell minimal plunge cardinality recurrence (2.8). -/
theorem single_shell_plunge_card_le {d : ℤ} (hd2 : d % 2 = 1) (hd_ge : -1 ≤ d)
    {A₁ : ℕ} {S : Set ℤ} (hS : AdmissibleSet d A₁ S)
    (k s L_k : ℕ) (hk : 1 ≤ k) (hs : s ≤ k - 1) (hL1 : 1 ≤ L_k)
    (hcarry : max d 0 * (L_k : ℤ) < 3 * (shellLo A₁ (k - s) : ℤ)) :
    e_odd A₁ k S ≤
      M_crt (shellLo A₁ k) L_k * (V_odd L_k (shellLo A₁ (k - s)) (2 * shellLo A₁ k - 1) d).card
        + L_k * e_tot A₁ (k - 1 - s) S := by
  set A_k := shellLo A₁ k
  set A_low := shellLo A₁ (k - s)
  set S_odd := shellOdd A₁ k S
  set S₁ := S_odd.filter (fun y => ∀ t, 1 ≤ t → t ≤ L_k → (A_low : ℤ) ≤ T_d_iter d t y)
  set S₂ := S_odd.filter (fun y => ∃ t, 1 ≤ t ∧ t ≤ L_k ∧ T_d_iter d t y < (A_low : ℤ))
  have hsplit : S_odd.card = S₁.card + S₂.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext y
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hy
        by_cases hall : ∀ t, 1 ≤ t → t ≤ L_k → (A_low : ℤ) ≤ T_d_iter d t y
        · left; exact ⟨hy, hall⟩
        · push_neg at hall; right; exact ⟨hy, hall⟩
      · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
    · rw [Finset.disjoint_left]
      intro y h1 h2
      simp only [S₁, S₂, Finset.mem_filter] at h1 h2
      rcases h2.2 with ⟨t, ht1, htL, hlt⟩
      have := h1.2 t ht1 htL
      omega
  -- Bound S₁ via Lemma 2.3 and Lemma 2.2(iii)
  have hS₁ : S₁.card ≤ M_crt A_k L_k * (V_odd L_k A_low (2 * A_k - 1) d).card := by
    have hV_maps : ∀ y ∈ S₁, parityWord d L_k y ∈ V_odd L_k A_low (2 * A_k - 1) d := by
      intro y hy
      simp only [S₁, S_odd, shellOdd, shellElems, Finset.mem_filter] at hy
      rcases hy with ⟨⟨⟨hyI, _⟩, hyodd⟩, hstay⟩
      have hy_bounds := (mem_shellI_iff hk).mp hyI
      rw [mem_V_odd_iff]
      refine ⟨parityWord_length d L_k y, ?_, ?_⟩
      · obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L_k ≠ 0)
        simp [parityWord, hyodd]
      · intro t ht1 htL
        split_ifs with hd1
        · have hdmax : max d 0 = d := max_eq_left (by omega)
          rw [hdmax] at hcarry
          have hA_low_pos : 1 ≤ A_low := shellLo_pos A₁ (k - s) hS.A₁_pos
          have hYB : A_low ≤ 2 * A_k - 1 := by
            have hsh : A_k = 2 ^ s * A_low := shellLo_sub_shift A₁ k s hk hs
            have hle : A_low ≤ A_k := by
              rw [hsh]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos s)
            omega
          have hxB : y ≤ ((2 * A_k - 1 : ℕ) : ℤ) := by omega
          exact slope_cone_pos d hd2 hd1 L_k A_low (2 * A_k - 1) hA_low_pos hYB hcarry y hxB hstay t ht1 htL
        · have hdneg : d = -1 := by omega
          subst hdneg
          have hxB : y ≤ ((2 * A_k - 1 : ℕ) : ℤ) := by omega
          exact slope_cone_neg L_k A_low (2 * A_k - 1) y hxB hstay t ht1 htL
    have hfiber : ∀ w ∈ V_odd L_k A_low (2 * A_k - 1) d,
        (S₁.filter (fun y => parityWord d L_k y = w)).card ≤ M_crt A_k L_k := by
      intro w _
      calc
        (S₁.filter (fun y => parityWord d L_k y = w)).card
            ≤ ((shellI A₁ k).filter (fun y => parityWord d L_k y = w ∧ ¬ ((3 : ℤ) ∣ y))).card := by
              apply Finset.card_le_card
              intro y hy
              simp only [S₁, S_odd, shellOdd, shellElems, Finset.mem_filter] at hy ⊢
              exact ⟨hy.1.1.1.1, hy.2, hS.not_div_three y hy.1.1.1.2⟩
        _ ≤ M_crt A_k L_k := card_shell_parityWord_not_div3_le d hd2 A₁ k L_k hS.A₁_pos hk w
    calc
      S₁.card = ∑ w ∈ V_odd L_k A_low (2 * A_k - 1) d,
          (S₁.filter (fun y => parityWord d L_k y = w)).card :=
        Finset.card_eq_sum_card_fiberwise hV_maps
      _ ≤ ∑ _w ∈ V_odd L_k A_low (2 * A_k - 1) d, M_crt A_k L_k :=
        Finset.sum_le_sum hfiber
      _ = M_crt A_k L_k * (V_odd L_k A_low (2 * A_k - 1) d).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- Bound S₂ via minimal plunge landing in single shell I_{k-1-s}
  have hS₂ : S₂.card ≤ L_k * e_tot A₁ (k - 1 - s) S := by
    have htau_exists : ∀ y ∈ S₂, ∃ t, 1 ≤ t ∧ t ≤ L_k ∧ T_d_iter d t y < (A_low : ℤ) := by
      intro y hy
      exact (Finset.mem_filter.mp hy).2
    let tau : ℤ → ℕ := fun y =>
      if h : ∃ t, 1 ≤ t ∧ t ≤ L_k ∧ T_d_iter d t y < (A_low : ℤ) then Nat.find h else 0
    have htau_mem : ∀ y ∈ S₂, tau y ∈ Finset.Icc 1 L_k := by
      intro y hy
      have hex := htau_exists y hy
      simp only [tau, dif_pos hex, Finset.mem_Icc]
      exact ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2.1⟩
    have hfiber_t : ∀ t ∈ Finset.Icc 1 L_k,
        (S₂.filter (fun y => tau y = t)).card ≤ e_tot A₁ (k - 1 - s) S := by
      intro t ht
      unfold e_tot
      refine Finset.card_le_card_of_injOn (T_d_iter d t) ?_ ?_
      · intro y hy
        simp only [Finset.mem_coe, Finset.mem_filter] at hy
        rcases hy with ⟨hyS₂, hty⟩
        have hex := htau_exists y hyS₂
        have ht_eq : Nat.find hex = t := by simpa [tau, dif_pos hex] using hty
        have hspec := Nat.find_spec hex
        rw [ht_eq] at hspec
        have ht1 : 1 ≤ t := hspec.1
        have htL : t ≤ L_k := hspec.2.1
        have hdrop : T_d_iter d t y < (A_low : ℤ) := hspec.2.2
        have hy_base : y ∈ shellOdd A₁ k S := (Finset.mem_filter.mp hyS₂).1
        have hyI : y ∈ shellI A₁ k := (Finset.mem_filter.mp (Finset.mem_filter.mp hy_base).1).1
        have hyS : y ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hy_base).1).2
        have hy_bounds := (mem_shellI_iff hk).mp hyI
        -- u = T_d^{t-1}(y) ≥ A_low
        set u := T_d_iter d (t - 1) y
        have huS : u ∈ S := hS.iter_mapsTo (t - 1) hyS
        have hu_ge : (A_low : ℤ) ≤ u := by
          by_cases ht_eq1 : t = 1
          · subst ht_eq1
            have hu_eq : u = y := rfl
            rw [hu_eq]
            have hsh : A_k = 2 ^ s * A_low := shellLo_sub_shift A₁ k s hk hs
            have hle : A_low ≤ A_k := by
              rw [hsh]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos s)
            have hleZ : (A_low : ℤ) ≤ (A_k : ℤ) := by exact_mod_cast hle
            have hy_ge_Ak : (A_k : ℤ) ≤ y := hy_bounds.1
            linarith
          · have hm1 : 1 ≤ t - 1 := by omega
            have hlt : t - 1 < Nat.find hex := by omega
            have hnot := Nat.find_min hex hlt
            push_neg at hnot
            exact hnot hm1 (by omega)
        have hTu : T_d d u = T_d_iter d t y := by
          rw [← T_d_iter_succ]
          have : t - 1 + 1 = t := by omega
          rw [this]
        have hu_pos : 1 ≤ u := by
          have := shellLo_pos A₁ (k - s) hS.A₁_pos
          omega
        -- u must be even!
        have hu_even : u % 2 = 0 := by
          by_contra hne
          have hu_odd : u % 2 = 1 := by omega
          have h2 := two_mul_T_d_odd d u hd2 hu_odd
          rw [hTu] at h2
          omega
        have h2u := two_mul_T_d_even d u hu_even
        rw [hTu] at h2u
        have hTyS : T_d_iter d t y ∈ S := hS.iter_mapsTo t hyS
        by_cases hsk : s = k - 1
        · -- Impossible: A_low = A_1, so T^t(y) < A_1 contradicts lower_bound
          have hks : k - s = 1 := by omega
          have hA1 : A_low = A₁ := by simp [A_low, hks, shellLo_one]
          have hlb := hS.lower_bound (T_d_iter d t y) hTyS
          omega
        · have hk1s : 1 ≤ k - 1 - s := by omega
          have hsh2 : A_low = 2 * shellLo A₁ (k - 1 - s) := by
            have h := shellLo_succ A₁ (k - 1 - s) hk1s
            have hidx : k - 1 - s + 1 = k - s := by omega
            rwa [hidx] at h
          simp only [Finset.mem_coe, shellElems, Finset.mem_filter]
          refine ⟨(mem_shellI_iff hk1s).mpr ⟨?_, ?_⟩, hTyS⟩ <;> omega
      · intro y₁ hy₁ y₂ hy₂ hEq
        simp only [Finset.mem_coe, Finset.mem_filter] at hy₁ hy₂
        have hy₁S : y₁ ∈ S :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hy₁.1).1).1).2
        have hy₂S : y₂ ∈ S :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hy₂.1).1).1).2
        exact hS.iter_injOn t hy₁S hy₂S hEq
    calc
      S₂.card = ∑ t ∈ Finset.Icc 1 L_k, (S₂.filter (fun y => tau y = t)).card :=
        Finset.card_eq_sum_card_fiberwise htau_mem
      _ ≤ ∑ _t ∈ Finset.Icc 1 L_k, e_tot A₁ (k - 1 - s) S :=
        Finset.sum_le_sum hfiber_t
      _ = L_k * e_tot A₁ (k - 1 - s) S := by
        rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
        have : L_k + 1 - 1 = L_k := by omega
        rw [this]
  change S_odd.card ≤ _
  omega

/-- Proposition 2.4 (normalized density form, eq. (2.9)). -/
theorem single_shell_density_le {d : ℤ} (hd2 : d % 2 = 1) (hd_ge : -1 ≤ d)
    {A₁ : ℕ} {S : Set ℤ} (hS : AdmissibleSet d A₁ S)
    (k s L_k : ℕ) (hk : 1 ≤ k) (hs : s ≤ k - 1) (hL1 : 1 ≤ L_k)
    (hcarry : max d 0 * (L_k : ℤ) < 3 * (shellLo A₁ (k - s) : ℤ)) :
    q_even A₁ k S ≤ (1 / 2 : ℝ) * q_tot A₁ (k - 1) S ∧
    q_odd A₁ k S ≤
      ((M_crt (shellLo A₁ k) L_k : ℝ) / (2 * (shellLo A₁ k : ℝ))) *
        ((V_odd L_k (shellLo A₁ (k - s)) (2 * shellLo A₁ k - 1) d).card : ℝ)
      + ((L_k : ℝ) / (2 : ℝ) ^ (s + 1)) * q_tot A₁ (k - 1 - s) S := by
  have hk0 : k ≠ 0 := by omega
  have hAk_pos : (0 : ℝ) < (shellLo A₁ k : ℝ) := by
    exact_mod_cast shellLo_pos A₁ k hS.A₁_pos
  constructor
  · have hev := even_shell_card_le hS k hk
    unfold q_even q_tot
    simp only [hk0, ↓reduceIte]
    by_cases hk1 : k = 1
    · subst hk1
      simp only [Nat.sub_self, ↓reduceIte, mul_zero]
      have : e_even A₁ 1 S = 0 := by simpa using hev
      simp [this]
    · have hkm1 : k - 1 ≠ 0 := by omega
      simp only [hkm1, ↓reduceIte]
      have hsh : (shellLo A₁ k : ℝ) = 2 * (shellLo A₁ (k - 1) : ℝ) := by
        have h := shellLo_succ A₁ (k - 1) (by omega)
        have hidx : k - 1 + 1 = k := by omega
        rw [hidx] at h
        exact_mod_cast h
      have hevR : (e_even A₁ k S : ℝ) ≤ (e_tot A₁ (k - 1) S : ℝ) := by exact_mod_cast hev
      rw [hsh]
      have hpos1 : (0 : ℝ) < (shellLo A₁ (k - 1) : ℝ) := by
        exact_mod_cast shellLo_pos A₁ (k - 1) hS.A₁_pos
      calc
        (e_even A₁ k S : ℝ) / (2 * (2 * (shellLo A₁ (k - 1) : ℝ)))
            ≤ (e_tot A₁ (k - 1) S : ℝ) / (2 * (2 * (shellLo A₁ (k - 1) : ℝ))) :=
              div_le_div_of_nonneg_right hevR (by positivity)
        _ = (1 / 2 : ℝ) * ((e_tot A₁ (k - 1) S : ℝ) / (2 * (shellLo A₁ (k - 1) : ℝ))) := by ring
  · have hodd := single_shell_plunge_card_le hd2 hd_ge hS k s L_k hk hs hL1 hcarry
    unfold q_odd q_tot
    simp only [hk0, ↓reduceIte]
    have hoddR : (e_odd A₁ k S : ℝ) ≤
        (M_crt (shellLo A₁ k) L_k : ℝ) *
          ((V_odd L_k (shellLo A₁ (k - s)) (2 * shellLo A₁ k - 1) d).card : ℝ)
        + (L_k : ℝ) * (e_tot A₁ (k - 1 - s) S : ℝ) := by
      exact_mod_cast hodd
    have hdiv : (e_odd A₁ k S : ℝ) / (2 * (shellLo A₁ k : ℝ)) ≤
        ((M_crt (shellLo A₁ k) L_k : ℝ) / (2 * (shellLo A₁ k : ℝ))) *
          ((V_odd L_k (shellLo A₁ (k - s)) (2 * shellLo A₁ k - 1) d).card : ℝ)
        + (L_k : ℝ) * (e_tot A₁ (k - 1 - s) S : ℝ) / (2 * (shellLo A₁ k : ℝ)) := by
      calc
        (e_odd A₁ k S : ℝ) / (2 * (shellLo A₁ k : ℝ))
            ≤ ((M_crt (shellLo A₁ k) L_k : ℝ) *
                ((V_odd L_k (shellLo A₁ (k - s)) (2 * shellLo A₁ k - 1) d).card : ℝ)
              + (L_k : ℝ) * (e_tot A₁ (k - 1 - s) S : ℝ)) / (2 * (shellLo A₁ k : ℝ)) :=
              div_le_div_of_nonneg_right hoddR (by positivity)
        _ = _ := by ring
    refine le_trans hdiv ?_
    gcongr
    by_cases hsk : k - 1 - s = 0
    · simp only [hsk, ↓reduceIte, e_tot_zero, Nat.cast_zero, mul_zero, zero_div, le_refl]
    · simp only [hsk, ↓reduceIte]
      have hk1s : 1 ≤ k - 1 - s := by omega
      have hsh : (shellLo A₁ k : ℝ) = (2 : ℝ) ^ (s + 1) * (shellLo A₁ (k - 1 - s) : ℝ) := by
        have h := shellLo_sub_shift A₁ k (s + 1) hk (by omega)
        have hidx : k - (s + 1) = k - 1 - s := by omega
        rw [hidx] at h
        exact_mod_cast h
      rw [hsh]
      have hpos2 : (0 : ℝ) < (shellLo A₁ (k - 1 - s) : ℝ) := by
        exact_mod_cast shellLo_pos A₁ (k - 1 - s) hS.A₁_pos
      have : (L_k : ℝ) * (e_tot A₁ (k - 1 - s) S : ℝ) /
            (2 * ((2 : ℝ) ^ (s + 1) * (shellLo A₁ (k - 1 - s) : ℝ))) =
          (L_k : ℝ) / (2 : ℝ) ^ (s + 1) *
            ((e_tot A₁ (k - 1 - s) S : ℝ) / (2 * (shellLo A₁ (k - 1 - s) : ℝ))) := by
        ring
      exact this.le

end Paper2Formalization
