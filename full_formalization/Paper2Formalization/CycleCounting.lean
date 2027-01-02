import Paper2Formalization.Basic
import Paper2Formalization.PlungeInjection
import Paper2Formalization.Constants
import Paper2Formalization.Closure
import Paper2Formalization.DivergentOrbits
import Paper2Formalization.Sharpness

/-!
# Section 6: Cycle Counting, Sub-Linear Density, and Rhin Calibration (Theorem 1.3)

Formalizes all Section 6 results for the count `K(N, r) = K_collatz N r = K_d 1 N r` of
primitive positive-integer `(N, r)`-cycles of `T_+`:
- Classical product identity (6.1), universal minimum element `y_min = ⌊(Λ - 1)/3⌋ + 1`,
  disjoint union admissibility `AdmissibleSet 1 y_min S`, and harmonic budget (6.2)–(6.3).
- Automatic mod-6 base-shell absorption on `0 ≤ m_k < 134` for arbitrary `A₁ ≥ 1`, coupled with
  `coupled_ballot_closure (closureParams_H2 y_min _)` to certify
  `q_odd ≤ 307.5 φ(m_k) A_k^{-η}` for all `k ≥ 1`.
- Theorem 1.3(i): `(N, r)`-independent ceiling `K(N, r) ≤ 6677.5203 Λ^{H_2(α)} Ψ(Λ)` and
  pure-power ceiling `≤ 43250.64 Λ^{H_2(α)} / (log_2(Λ + 4))^{0.90}`.
- Theorem 1.3(ii): Robbins binomial lower bound (6.3), Regime A/B sub-linear density bound
  `K(N, r) N / choose N r ≤ 18897.01 log_2(N + 8) / N^{γ_D}` for `D ≥ N^{0.55}` and `D ≥ N^{0.56}`,
  plus `o(choose N r)` bound on non-primitive parity words.
- Theorem 1.3(iii): Strict monotonicity of `F(Λ) = Λ^{H_2(α)} Ψ(Λ)` and effective linear-form
  calibration `δ ≥ c N^{-A} ⇒ K(N, r) = O(N^{A H_2(α)} log log N / (log N)^{0.9862})`,
  instantiated at Rhin's `A = 13.3` (`12.6345`) and integer `A = 14` (`13.2994`).
-/

namespace Paper2Formalization

open scoped Classical BigOperators
open Real Finset

private theorem parityWord_add (d : ℤ) (a b : ℕ) (x : ℤ) :
    parityWord d (a + b) x = parityWord d a x ++ parityWord d b (T_d_iter d a x) := by
  induction a generalizing x with
  | zero => simp [parityWord, T_d_iter]
  | succ a ih =>
    rw [Nat.succ_add, parityWord, parityWord, List.cons_append, ih (T_d d x), ← T_d_iter_succ_left]

/-! ### Part 1: Cycle Product Identity (6.1), `y_min`, Admissibility, and Harmonic Budget (6.2)–(6.3) -/

/-- For any primitive `(N, r)`-cycle `Γ` of `T_+`, `T_+` maps `Γ` bijectively to itself,
`|Γ| = N`, `|Γ_odd| = r`, and `3 ∤ x` for all `x ∈ Γ`. -/
theorem primitiveCycle_props {N r : ℕ} {Γ : Finset ℤ}
    (hr : 1 ≤ r) (hN : 1 ≤ N) (hΓ : PrimitiveCycle 1 N r Γ) :
    (∀ x ∈ Γ, T_d 1 x ∈ Γ) ∧
    (∀ x ∈ Γ, ∀ y ∈ Γ, T_d 1 x = T_d 1 y → x = y) ∧
    (∀ y ∈ Γ, ∃ x ∈ Γ, T_d 1 x = y) ∧
    Γ.card = N ∧
    (Γ.filter (fun x => x % 2 = 1)).card = r ∧
    (∀ x ∈ Γ, ¬ ((3 : ℤ) ∣ x)) := by
  rcases hΓ with ⟨x₀, hx₀_pos, hper, hmin, hodd, hΓ_eq, hpos⟩
  have hmod_iter : ∀ k : ℕ, T_d_iter 1 k x₀ = T_d_iter 1 (k % N) x₀ := by
    intro k
    have hq_per : ∀ q : ℕ, T_d_iter 1 (N * q) x₀ = x₀ := by
      intro q
      induction q with
      | zero => simp [T_d_iter]
      | succ q ih => rw [Nat.mul_succ, T_d_iter_add, hper, ih]
    have hdiv : k % N + N * (k / N) = k := by rw [add_comm]; exact Nat.div_add_mod k N
    conv_lhs => rw [← hdiv, T_d_iter_add, hq_per]
  have hinj_range : Set.InjOn (fun k => T_d_iter 1 k x₀) (Finset.range N) := by
    intro i hi j hj hEq
    dsimp only at hEq
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this hj hi hEq.symm (Ne.symm hne) (by omega)
    have hiN : i < N := Finset.mem_range.mp hi
    have hjN : j < N := Finset.mem_range.mp hj
    have hper_diff : T_d_iter 1 (N - (j - i)) x₀ = x₀ := by
      have h1 : T_d_iter 1 (N - j) (T_d_iter 1 j x₀) = T_d_iter 1 (N - j) (T_d_iter 1 i x₀) :=
        congrArg (T_d_iter 1 (N - j)) hEq.symm
      rw [← T_d_iter_add, ← T_d_iter_add, show (N - j) + j = N by omega, hper,
          show (N - j) + i = N - (j - i) by omega] at h1
      exact h1.symm
    exact hmin (N - (j - i)) (by omega) (by omega) hper_diff
  have hcard : Γ.card = N := by
    rw [hΓ_eq, Finset.card_image_of_injOn hinj_range, Finset.card_range]
  have hmaps : ∀ x ∈ Γ, T_d 1 x ∈ Γ := by
    intro x hx
    rw [hΓ_eq] at hx ⊢
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    rw [← T_d_iter_succ, hmod_iter (k + 1)]
    exact Finset.mem_image.mpr ⟨(k + 1) % N, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), rfl⟩
  have hsurj : ∀ y ∈ Γ, ∃ x ∈ Γ, T_d 1 x = y := by
    intro y hy
    rw [hΓ_eq] at hy ⊢
    rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
    have hkN : k < N := Finset.mem_range.mp hk
    let j : ℕ := if k = 0 then N - 1 else k - 1
    refine ⟨T_d_iter 1 j x₀, Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by dsimp only [j]; split_ifs <;> omega), rfl⟩, ?_⟩
    rw [← T_d_iter_succ]
    dsimp only [j]
    split_ifs with hk0
    · subst hk0; rw [show N - 1 + 1 = N by omega, hper]; rfl
    · rw [show k - 1 + 1 = k by omega]
  have hinj : ∀ x ∈ Γ, ∀ y ∈ Γ, T_d 1 x = T_d 1 y → x = y := by
    intro x hx y hy hEq
    rw [hΓ_eq] at hx hy
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    have hiN : i < N := Finset.mem_range.mp hi
    have hjN : j < N := Finset.mem_range.mp hj
    have h1 : T_d_iter 1 (i + 1) x₀ = T_d_iter 1 (j + 1) x₀ := by
      rwa [T_d_iter_succ, T_d_iter_succ]
    rw [hmod_iter (i + 1), hmod_iter (j + 1)] at h1
    have hmod_eq := hinj_range (Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
      (Finset.mem_range.mpr (Nat.mod_lt _ (by omega))) h1
    have hij : i = j := by
      by_cases hi' : i + 1 < N <;> by_cases hj' : j + 1 < N
      · rw [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at hmod_eq; omega
      · have hj1 : j + 1 = N := by omega
        rw [Nat.mod_eq_of_lt hi', hj1, Nat.mod_self] at hmod_eq; omega
      · have hi1 : i + 1 = N := by omega
        rw [hi1, Nat.mod_self, Nat.mod_eq_of_lt hj'] at hmod_eq; omega
      · omega
    rw [hij]
  -- Odd count: `|(Γ.filter (· % 2 = 1))| = oddCount (parityWord 1 N x₀) = r`
  have hodd_card : (Γ.filter (fun x => x % 2 = 1)).card = r := by
    have hodd_gen : ∀ m : ℕ, oddCount (parityWord 1 m x₀) =
        ((Finset.range m).filter (fun k => T_d_iter 1 k x₀ % 2 = 1)).card := by
      intro m
      induction m with
      | zero => simp [parityWord, oddCount_nil]
      | succ m ih =>
        have hpw : parityWord 1 (m + 1) x₀ =
            parityWord 1 m x₀ ++ [decide (T_d_iter 1 m x₀ % 2 = 1)] :=
          parityWord_snoc 1 m x₀
        rw [hpw, oddCount_append, ih, Finset.range_succ, Finset.filter_insert]
        by_cases hm : T_d_iter 1 m x₀ % 2 = 1
        · rw [if_pos hm, Finset.card_insert_of_not_mem (by simp)]
          simp [hm, oddCount_cons_true, oddCount_nil]
        · rw [if_neg hm]
          simp [hm, oddCount_cons_false, oddCount_nil]
    rw [← hodd, hodd_gen N, hΓ_eq]
    have hfilt_img : ((Finset.range N).image (fun k => T_d_iter 1 k x₀)).filter (fun x => x % 2 = 1) =
        ((Finset.range N).filter (fun k => T_d_iter 1 k x₀ % 2 = 1)).image (fun k => T_d_iter 1 k x₀) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨k, hk, rfl⟩, ho⟩; exact ⟨k, ⟨hk, ho⟩, rfl⟩
      · rintro ⟨k, ⟨hk, ho⟩, rfl⟩; exact ⟨⟨k, hk, rfl⟩, ho⟩
    rw [hfilt_img, Finset.card_image_of_injOn (hinj_range.mono (Finset.filter_subset _ _))]
  -- `3 ∤ x` for all `x ∈ Γ`: since `r ≥ 1`, pick an odd index `k₀ < N`, then every `x ∈ Γ` is `T_+^j(x_{k₀})` with `1 ≤ j ≤ N`
  have hnd3 : ∀ x ∈ Γ, ¬ ((3 : ℤ) ∣ x) := by
    have hne_odd : (Γ.filter (fun x => x % 2 = 1)).Nonempty :=
      Finset.card_pos.mp (by omega)
    rcases hne_odd with ⟨y₀, hy₀⟩
    have hy₀_mem := (Finset.mem_filter.mp hy₀).1
    have hy₀_odd : y₀ % 2 = 1 := (Finset.mem_filter.mp hy₀).2
    rw [hΓ_eq] at hy₀_mem
    rcases Finset.mem_image.mp hy₀_mem with ⟨k₀, hk₀, rfl⟩
    intro x hx
    rw [hΓ_eq] at hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    let j : ℕ := if k₀ < k then k - k₀ else N + k - k₀
    have hj1 : 1 ≤ j := by
      have := Finset.mem_range.mp hk₀; have := Finset.mem_range.mp hk
      dsimp only [j]; split_ifs <;> omega
    have hxj : T_d_iter 1 k x₀ = T_d_iter 1 j (T_d_iter 1 k₀ x₀) := by
      rw [← T_d_iter_add, hmod_iter (j + k₀), hmod_iter k]
      congr 1
      have hk₀N := Finset.mem_range.mp hk₀; have hkN := Finset.mem_range.mp hk
      dsimp only [j]
      split_ifs with hlt
      · rw [show (k - k₀) + k₀ = k by omega]
      · rw [show (N + k - k₀) + k₀ = k + N by omega, Nat.add_mod_right]
    rw [hxj]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hj1
    rw [hm]
    clear hm
    induction m with
    | zero =>
      simp only [add_zero, T_d_iter, Function.iterate_one]
      exact T_d_odd_not_div_three (Or.inl rfl) hy₀_odd
    | succ m ih =>
      rw [show 1 + (m + 1) = (1 + m) + 1 by omega, T_d_iter_succ]
      exact T_d_preserves_not_div_three (Or.inl rfl) ih
  exact ⟨hmaps, hinj, hsurj, hcard, hodd_card, hnd3⟩

/-- Classical cycle product identity (eq. (6.1)):
`∏_{y ∈ Γ_odd} (1 + 1 / (3y)) = 2^N / 3^r`. -/
theorem cycle_product_identity {N r : ℕ} {Γ : Finset ℤ}
    (hr : 1 ≤ r) (hN : 1 ≤ N) (hΓ : PrimitiveCycle 1 N r Γ) :
    ∏ y ∈ Γ.filter (fun x => x % 2 = 1), (1 + 1 / (3 * (y : ℝ))) =
      (2 : ℝ) ^ N / (3 : ℝ) ^ r := by
  have ⟨hmaps, hinj, hsurj, hcard, hodd_card, _⟩ := primitiveCycle_props hr hN hΓ
  have hpos : ∀ x ∈ Γ, (0 : ℝ) < (x : ℝ) := by
    rcases hΓ with ⟨_, _, _, _, _, _, hp⟩
    intro x hx; exact_mod_cast (by have := hp x hx; omega : (0 : ℤ) < x)
  have hprod_eq : ∏ x ∈ Γ, (T_d 1 x : ℝ) = ∏ x ∈ Γ, (x : ℝ) :=
    Finset.prod_bij (fun x _ => T_d 1 x) hmaps hinj
      (fun y hy => by rcases hsurj y hy with ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩)
      (fun _ _ => rfl)
  have hprod_ratio : ∏ x ∈ Γ, ((T_d 1 x : ℝ) / (x : ℝ)) = 1 := by
    rw [Finset.prod_div_distrib, hprod_eq, div_self]
    exact Finset.prod_ne_zero_iff.mpr fun x hx => (hpos x hx).ne'
  set Γ_even := Γ.filter (fun x => x % 2 = 0)
  set Γ_odd := Γ.filter (fun x => x % 2 = 1)
  have hdisj : Disjoint Γ_even Γ_odd := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp [Γ_even, Γ_odd] at h1 h2; omega
  have hunion : Γ = Γ_even ∪ Γ_odd := by
    ext x; simp only [Finset.mem_union, Γ_even, Γ_odd, Finset.mem_filter]
    constructor
    · intro hx; have : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases this with h | h <;> [left; right] <;> exact ⟨hx, h⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hev_card : Γ_even.card + Γ_odd.card = N := by
    rw [← Finset.card_union_of_disjoint hdisj, ← hunion, hcard]
  have hpe : ∏ x ∈ Γ_even, ((T_d 1 x : ℝ) / (x : ℝ)) = ((1 / 2 : ℝ)) ^ Γ_even.card := by
    have heach : ∀ x ∈ Γ_even, (T_d 1 x : ℝ) / (x : ℝ) = 1 / 2 := by
      intro x hx
      have hx_mem := (Finset.mem_filter.mp hx).1
      have hx_ev : x % 2 = 0 := (Finset.mem_filter.mp hx).2
      have h2 := two_mul_T_d_even 1 x hx_ev
      have h2R : 2 * (T_d 1 x : ℝ) = (x : ℝ) := by exact_mod_cast h2
      have hxne : (x : ℝ) ≠ 0 := (hpos x hx_mem).ne'
      field_simp [hxne]; linarith
    rw [Finset.prod_congr rfl heach, Finset.prod_const]
  have hpo : ∏ y ∈ Γ_odd, ((T_d 1 y : ℝ) / (y : ℝ)) =
      (3 / 2 : ℝ) ^ Γ_odd.card * ∏ y ∈ Γ_odd, (1 + 1 / (3 * (y : ℝ))) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun y hy => ?_
    have hy_mem := (Finset.mem_filter.mp hy).1
    have hy_odd : y % 2 = 1 := (Finset.mem_filter.mp hy).2
    have h2 := two_mul_T_d_odd 1 y (by decide) hy_odd
    have h2R : 2 * (T_d 1 y : ℝ) = 3 * (y : ℝ) + 1 := by exact_mod_cast h2
    have hyne : (y : ℝ) ≠ 0 := (hpos y hy_mem).ne'
    field_simp [hyne]
    rw [show (T_d 1 y : ℝ) * (2 * (3 * (y : ℝ))) = (2 * (T_d 1 y : ℝ)) * (3 * (y : ℝ)) by ring, h2R]
    ring
  rw [hunion, Finset.prod_union hdisj, hpe, hpo] at hprod_ratio
  have hcoef : (1 / 2 : ℝ) ^ Γ_even.card * (3 / 2 : ℝ) ^ Γ_odd.card = (3 : ℝ) ^ r / (2 : ℝ) ^ N := by
    rw [div_pow, div_pow, one_pow, hodd_card]
    have h2pow : (2 : ℝ) ^ Γ_even.card * (2 : ℝ) ^ r = (2 : ℝ) ^ N := by
      rw [← pow_add, ← hodd_card, hev_card]
    field_simp [show (2 : ℝ) ^ Γ_even.card ≠ 0 by positivity, show (2 : ℝ) ^ r ≠ 0 by positivity,
      show (2 : ℝ) ^ N ≠ 0 by positivity]
    linarith [show (3 : ℝ) ^ r * (2 : ℝ) ^ N = (3 : ℝ) ^ r * ((2 : ℝ) ^ Γ_even.card * (2 : ℝ) ^ r) by rw [h2pow]]
  rw [← mul_assoc, hcoef] at hprod_ratio
  have h3ne : (3 : ℝ) ^ r ≠ 0 := by positivity
  have h2ne : (2 : ℝ) ^ N ≠ 0 := by positivity
  field_simp [h3ne, h2ne] at hprod_ratio ⊢
  linarith

/-- Universal minimum element `y_min := ⌊(Λ - 1) / 3⌋ + 1` for `(N, r)` with `D = 2^N - 3^r > 0`. -/
noncomputable def yMin (N r : ℕ) : ℕ :=
  Nat.floor (((2 : ℝ) ^ N / ((2 : ℝ) ^ N - (3 : ℝ) ^ r) - 1) / 3) + 1

theorem yMin_pos (N r : ℕ) : 1 ≤ yMin N r := Nat.succ_le_succ (Nat.zero_le _)

/-- Every element (odd OR even) of any primitive `(N, r)`-cycle (`r ≥ 2`, `2^N > 3^r`) is `≥ yMin N r`. -/
theorem primitiveCycle_ge_yMin {N r : ℕ} {Γ : Finset ℤ}
    (hr : 2 ≤ r) (hN : r < N) (hD : (3 : ℤ) ^ r < (2 : ℤ) ^ N)
    (hΓ : PrimitiveCycle 1 N r Γ) :
    ∀ x ∈ Γ, (yMin N r : ℤ) ≤ x := by
  have hD_pos : (0 : ℝ) < (2 : ℝ) ^ N - (3 : ℝ) ^ r := by
    have : ((3 : ℤ) ^ r : ℝ) < ((2 : ℤ) ^ N : ℝ) := by exact_mod_cast hD
    push_cast at this; linarith
  set Λ : ℝ := (2 : ℝ) ^ N / ((2 : ℝ) ^ N - (3 : ℝ) ^ r)
  have hΛ_gt1 : 1 < Λ := by
    dsimp only [Λ]; rw [one_lt_div hD_pos]; linarith [show (0 : ℝ) < (3 : ℝ) ^ r by positivity]
  have hΛ_ratio : (2 : ℝ) ^ N / (3 : ℝ) ^ r = 1 + 1 / (Λ - 1) := by
    dsimp only [Λ]
    have hΛ1 : Λ - 1 = (3 : ℝ) ^ r / ((2 : ℝ) ^ N - (3 : ℝ) ^ r) := by
      dsimp only [Λ]; field_simp [hD_pos.ne']
    rw [hΛ1]; field_simp [hD_pos.ne', show (3 : ℝ) ^ r ≠ 0 by positivity]
  have hprod := cycle_product_identity (by omega) (by omega) hΓ
  rw [hΛ_ratio] at hprod
  have ⟨hmaps, _, _, _, hodd_card, _⟩ := primitiveCycle_props (by omega) (by omega) hΓ
  have hpos : ∀ x ∈ Γ, 1 ≤ x := by rcases hΓ with ⟨_, _, _, _, _, _, hp⟩; exact hp
  -- First show every odd `y ∈ Γ` satisfies `yMin N r ≤ y`
  have hodd_ge : ∀ y ∈ Γ.filter (fun x => x % 2 = 1), (yMin N r : ℤ) ≤ y := by
    intro y hy
    set Γ_odd := Γ.filter (fun x => x % 2 = 1)
    have hcard_er : 1 ≤ (Γ_odd.erase y).card := by
      rw [Finset.card_erase_of_mem hy, hodd_card]; omega
    obtain ⟨y', hy'⟩ := Finset.card_pos.mp hcard_er
    have hy'_mem : y' ∈ Γ_odd := (Finset.mem_erase.mp hy').2
    have hfac_gt1 : ∀ z ∈ Γ_odd, 1 < 1 + 1 / (3 * (z : ℝ)) := by
      intro z hz
      have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hpos z (Finset.mem_filter.mp hz).1
      linarith [show (0 : ℝ) < 1 / (3 * (z : ℝ)) by positivity]
    have hrest_gt1 : 1 < ∏ z ∈ Γ_odd.erase y, (1 + 1 / (3 * (z : ℝ))) := by
      rw [← Finset.mul_prod_erase _ _ hy']
      have h1 := hfac_gt1 y' hy'_mem
      have h2 : (1 : ℝ) ≤ ∏ z ∈ (Γ_odd.erase y).erase y', (1 + 1 / (3 * (z : ℝ))) := by
        have hgen : ∀ (T : Finset ℤ), (∀ z ∈ T, (1 : ℝ) ≤ 1 + 1 / (3 * (z : ℝ))) →
            (1 : ℝ) ≤ ∏ z ∈ T, (1 + 1 / (3 * (z : ℝ))) := by
          intro T
          refine Finset.induction_on T ?_ ?_
          · intro _; simp
          · intro a s ha ih hT
            rw [Finset.prod_insert ha]
            have h1a : (1 : ℝ) ≤ 1 + 1 / (3 * (a : ℝ)) := hT a (Finset.mem_insert_self a s)
            have h1s : (1 : ℝ) ≤ ∏ z ∈ s, (1 + 1 / (3 * (z : ℝ))) :=
              ih fun z hz => hT z (Finset.mem_insert_of_mem hz)
            calc (1 : ℝ) = 1 * 1 := by ring
              _ ≤ (1 + 1 / (3 * (a : ℝ))) * ∏ z ∈ s, (1 + 1 / (3 * (z : ℝ))) :=
                    mul_le_mul h1a h1s (by norm_num) (by linarith only [h1a])
        exact hgen _ fun z hz => (hfac_gt1 z (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2).le
      nlinarith
    have hsplit : ∏ z ∈ Γ_odd, (1 + 1 / (3 * (z : ℝ))) =
        (1 + 1 / (3 * (y : ℝ))) * ∏ z ∈ Γ_odd.erase y, (1 + 1 / (3 * (z : ℝ))) :=
      (Finset.mul_prod_erase _ _ hy).symm
    have hlt_prod : 1 + 1 / (3 * (y : ℝ)) < 1 + 1 / (Λ - 1) := by
      rw [← hprod, hsplit]
      have hy_pos : 0 < 1 + 1 / (3 * (y : ℝ)) := lt_trans zero_lt_one (hfac_gt1 y hy)
      nlinarith
    have hyR_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by have := hpos y (Finset.mem_filter.mp hy).1; omega : (0 : ℤ) < y)
    have hfrac_lt : 1 / (3 * (y : ℝ)) < 1 / (Λ - 1) := by linarith
    have hΛ_lt_3y : Λ - 1 < 3 * (y : ℝ) := by
      have := (one_div_lt_one_div (by positivity) (sub_pos.mpr hΛ_gt1)).mp hfrac_lt
      exact this
    have hfl_lt : (Nat.floor ((Λ - 1) / 3) : ℝ) < (y : ℝ) :=
      lt_of_le_of_lt (Nat.floor_le (by linarith)) (by linarith)
    have hZ : (Nat.floor ((Λ - 1) / 3) : ℤ) < y := by exact_mod_cast hfl_lt
    dsimp only [Λ] at hZ
    unfold yMin; push_cast; omega
  -- Now for any `x ∈ Γ`, repeatedly halve until reaching an odd element `y ∈ Γ_odd`
  intro x hx
  have hreach_odd : ∃ m : ℕ, (T_d_iter 1 m x) % 2 = 1 ∧ (∀ j < m, (T_d_iter 1 j x) % 2 = 0) := by
    have hex : ∃ m : ℕ, (T_d_iter 1 m x) % 2 = 1 := by
      rcases hΓ with ⟨x₀, _, hper, _, _, hΓ_eq, _⟩
      have hne_odd : (Γ.filter (fun z => z % 2 = 1)).Nonempty := Finset.card_pos.mp (by omega)
      rcases hne_odd with ⟨y₀, hy₀⟩
      rw [hΓ_eq] at hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      have hy₀_mem := (Finset.mem_filter.mp hy₀).1
      rw [hΓ_eq] at hy₀_mem
      rcases Finset.mem_image.mp hy₀_mem with ⟨j, hj, rfl⟩
      have hiN := Finset.mem_range.mp hi; have hjN := Finset.mem_range.mp hj
      refine ⟨N + j - i, ?_⟩
      rw [← T_d_iter_add, show (N + j - i) + i = j + N by omega, T_d_iter_add, hper]
      exact (Finset.mem_filter.mp hy₀).2
    refine ⟨Nat.find hex, Nat.find_spec hex, fun j hj => ?_⟩
    have := Nat.find_min hex hj; omega
  rcases hreach_odd with ⟨m, hm_odd, hm_ev⟩
  have hmem_all : ∀ k : ℕ, T_d_iter 1 k x ∈ Γ := by
    intro k
    induction k with
    | zero => simpa [T_d_iter] using hx
    | succ k ih => rw [T_d_iter_succ]; exact hmaps _ ih
  have hge_m : (yMin N r : ℤ) ≤ T_d_iter 1 m x :=
    hodd_ge _ (Finset.mem_filter.mpr ⟨hmem_all m, hm_odd⟩)
  have hx_ge : T_d_iter 1 m x ≤ x := by
    have hstep : ∀ j ≤ m, T_d_iter 1 j x ≤ x := by
      intro j hj
      induction j with
      | zero => simp [T_d_iter]
      | succ j ih =>
        rw [T_d_iter_succ]
        have hev := hm_ev j (by omega)
        have h2 := two_mul_T_d_even 1 (T_d_iter 1 j x) hev
        have hpos_j : 1 ≤ T_d_iter 1 j x := hpos _ (hmem_all j)
        have := ih (by omega); omega
    exact hstep m le_rfl
  omega

/-- Two primitive `(N, r)`-cycles of `T_+` are either equal or disjoint. -/
private theorem primitiveCycle_disjoint_of_ne {N r : ℕ} {Γ₁ Γ₂ : Finset ℤ}
    (hN : 1 ≤ N) (h₁ : PrimitiveCycle 1 N r Γ₁) (h₂ : PrimitiveCycle 1 N r Γ₂)
    (hne : Γ₁ ≠ Γ₂) : Disjoint Γ₁ Γ₂ := by
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  apply hne
  have hgen : ∀ {Γ : Finset ℤ}, PrimitiveCycle 1 N r Γ → z ∈ Γ →
      Γ = (Finset.range N).image (fun k => T_d_iter 1 k z) := by
    intro Γ hΓ hz
    rcases hΓ with ⟨x₀, _, hper, _, _, hΓ_eq, _⟩
    have hmod : ∀ m : ℕ, T_d_iter 1 m x₀ = T_d_iter 1 (m % N) x₀ := by
      intro m
      have hq : ∀ q, T_d_iter 1 (N * q) x₀ = x₀ := by
        intro q; induction q with | zero => simp [T_d_iter] | succ q ih => rw [Nat.mul_succ, T_d_iter_add, hper, ih]
      have hdiv : m % N + N * (m / N) = m := by rw [add_comm]; exact Nat.div_add_mod m N
      conv_lhs => rw [← hdiv, T_d_iter_add, hq]
    rw [hΓ_eq] at hz ⊢
    rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
    ext y; simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨(N + j - i) % N, Nat.mod_lt _ (by omega), ?_⟩
      rw [← T_d_iter_add, hmod, hmod j]
      congr 1
      have hiN := Finset.mem_range.mp hi
      have h1 : ((N + j - i) % N + i) % N = ((N + j - i) + i) % N := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1, show (N + j - i) + i = j + N by omega, Nat.add_mod_right]
    · rintro ⟨k, _, rfl⟩
      rw [← T_d_iter_add, hmod]
      exact ⟨(k + i) % N, Nat.mod_lt _ (by omega), rfl⟩
  rw [hgen h₁ hz₁, hgen h₂ hz₂]

/-- The set of all primitive `(N, r)`-cycles of `T_+` is finite when `2^N > 3^r`. -/
private theorem finite_primitiveCycles (N r : ℕ) (hr : 1 ≤ r) (hN : r < N)
    (hD : (3 : ℤ) ^ r < (2 : ℤ) ^ N) :
    {Γ : Finset ℤ | PrimitiveCycle 1 N r Γ}.Finite := by
  set D : ℤ := (2 : ℤ) ^ N - (3 : ℤ) ^ r
  have hD_pos : 0 < D := sub_pos.mpr hD
  let toCycle : List Bool → Finset ℤ :=
    fun w => (Finset.range N).image (fun k => T_d_iter 1 k ((carrySum w : ℤ) / D))
  have hsub : {Γ : Finset ℤ | PrimitiveCycle 1 N r Γ} ⊆
      (((PrimWnr N r).image toCycle) : Set (Finset ℤ)) := by
    intro Γ hΓ
    rcases hΓ with ⟨x₀, hx₀_pos, hper, hmin, hodd, hΓ_eq, _⟩
    set w := parityWord 1 N x₀
    have hlen : w.length = N := parityWord_length 1 N x₀
    have haff := affine_orbit_exact 1 (by decide) x₀ N
    rw [hper] at haff
    change (2 : ℤ) ^ N * x₀ = (3 : ℤ) ^ oddCount w * x₀ + 1 * (carrySum w : ℤ) at haff
    rw [hodd, one_mul] at haff
    have hDx : D * x₀ = (carrySum w : ℤ) := by dsimp only [D]; linarith
    have hx₀_div : (carrySum w : ℤ) / D = x₀ := by
      rw [← hDx, Int.mul_ediv_cancel_left _ hD_pos.ne']
    have hw_prim : IsPrimitive w := by
      refine ⟨by omega, fun p hp1 hplt hrot => ?_⟩
      rw [hlen] at hplt
      -- `rot p w = w` ⇒ `parityWord 1 N (T_d_iter 1 p x₀) = w` ⇒ `D * T_d_iter 1 p x₀ = carrySum w = D * x₀`!
      have hpw_rot : parityWord 1 N (T_d_iter 1 p x₀) = rot p w := by
        have h1 : parityWord 1 N (T_d_iter 1 p x₀) =
            (parityWord 1 (p + N) x₀).drop p := by
          rw [parityWord_add, List.drop_append_of_le_length (by rw [parityWord_length])]
          simp [parityWord_length]
        have h2 : parityWord 1 (p + N) x₀ = w ++ parityWord 1 p x₀ := by
          rw [show p + N = N + p by omega, parityWord_add, hper]
        have h3 : parityWord 1 p x₀ = w.take p :=
          (parityWord_take 1 N p x₀ (by omega)).symm
        rw [h1, h2, h3, List.drop_append_of_le_length (by rw [hlen]; omega),
            rot_eq_drop_append_take p w (by omega)]
      have haff_p := affine_orbit_exact 1 (by decide) (T_d_iter 1 p x₀) N
      have hper_p : T_d_iter 1 N (T_d_iter 1 p x₀) = T_d_iter 1 p x₀ := by
        rw [← T_d_iter_add, add_comm, T_d_iter_add, hper]
      rw [hper_p, hpw_rot, hrot] at haff_p
      change (2 : ℤ) ^ N * T_d_iter 1 p x₀ = (3 : ℤ) ^ oddCount w * T_d_iter 1 p x₀ + 1 * (carrySum w : ℤ) at haff_p
      rw [hodd, one_mul] at haff_p
      have hDp : D * T_d_iter 1 p x₀ = D * x₀ := by dsimp only [D]; linarith
      exact hmin p hp1 hplt (mul_left_cancel₀ hD_pos.ne' hDp)
    have hw_mem : w ∈ PrimWnr N r := by
      simp only [PrimWnr, Wnr, Finset.mem_filter, mem_allWords_iff]
      exact ⟨⟨hlen, hodd⟩, hw_prim⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨w, hw_mem, by dsimp only [toCycle]; rw [hx₀_div, hΓ_eq]⟩)
  exact (Finset.finite_toSet _).subset hsub

set_option maxHeartbeats 600000 in
/-- Harmonic budget reduction (eqs. (6.2)–(6.3)):
There exists a finite admissible set `S` with `A₁ = yMin N r` and a shell horizon `Kmax` such that
`(K(N, r) : ℝ) < (2 / 3) * Λ * ∑ k ∈ Finset.Icc 1 Kmax, q_odd (yMin N r) k S` whenever `K(N, r) ≥ 1`. -/
theorem cycle_harmonic_budget {N r : ℕ} (hr : 2 ≤ r) (hN : r < N)
    (hD : (3 : ℤ) ^ r < (2 : ℤ) ^ N) (hK : 1 ≤ K_collatz N r) :
    ∃ (S : Set ℤ) (Kmax : ℕ), AdmissibleSet 1 (yMin N r) S ∧
      ((K_collatz N r : ℝ) <
        (2 / 3 : ℝ) * ((2 : ℝ) ^ N / ((2 : ℝ) ^ N - (3 : ℝ) ^ r)) *
          ∑ k ∈ Finset.Icc 1 Kmax, q_odd (yMin N r) k S) := by
  have hfin := finite_primitiveCycles N r (by omega) hN hD
  set C_fin : Finset (Finset ℤ) := hfin.toFinset
  have hC_card : C_fin.card = K_collatz N r := by
    unfold K_collatz K_d
    rw [Set.ncard_eq_toFinset_card _ hfin]
  set S_fin : Finset ℤ := C_fin.biUnion id
  set S : Set ℤ := (S_fin : Set ℤ)
  have hD_pos : (0 : ℝ) < (2 : ℝ) ^ N - (3 : ℝ) ^ r := by
    have : ((3 : ℤ) ^ r : ℝ) < ((2 : ℤ) ^ N : ℝ) := by exact_mod_cast hD
    push_cast at this; linarith
  set Λ : ℝ := (2 : ℝ) ^ N / ((2 : ℝ) ^ N - (3 : ℝ) ^ r)
  have hΛ_gt1 : 1 < Λ := by
    dsimp only [Λ]; rw [one_lt_div hD_pos]; linarith [show (0 : ℝ) < (3 : ℝ) ^ r by positivity]
  have hS_adm : AdmissibleSet 1 (yMin N r) S := by
    refine ⟨yMin_pos N r, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hx) with ⟨Γ, hΓC, hxΓ⟩
      exact primitiveCycle_ge_yMin hr hN hD ((Set.Finite.mem_toFinset hfin).mp hΓC) x hxΓ
    · intro x hx
      rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hx) with ⟨Γ, hΓC, hxΓ⟩
      have hmaps := (primitiveCycle_props (by omega) (by omega) ((Set.Finite.mem_toFinset hfin).mp hΓC)).1
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨Γ, hΓC, hmaps x hxΓ⟩)
    · intro x hx y hy hEq
      rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hx) with ⟨Γ₁, hΓ₁C, hxΓ₁⟩
      rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hy) with ⟨Γ₂, hΓ₂C, hyΓ₂⟩
      have hP₁ := (Set.Finite.mem_toFinset hfin).mp hΓ₁C
      have hP₂ := (Set.Finite.mem_toFinset hfin).mp hΓ₂C
      have hT₁ := (primitiveCycle_props (by omega) (by omega) hP₁).1 x hxΓ₁
      have hT₂ := (primitiveCycle_props (by omega) (by omega) hP₂).1 y hyΓ₂
      have hΓeq : Γ₁ = Γ₂ := by
        by_contra hne
        have hdisj := primitiveCycle_disjoint_of_ne (by omega) hP₁ hP₂ hne
        rw [hEq] at hT₁
        exact Finset.disjoint_left.mp hdisj hT₁ hT₂
      subst hΓeq
      exact (primitiveCycle_props (by omega) (by omega) hP₁).2.1 x hxΓ₁ y hyΓ₂ hEq
    · intro x hx
      rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hx) with ⟨Γ, hΓC, hxΓ⟩
      exact (primitiveCycle_props (by omega) (by omega) ((Set.Finite.mem_toFinset hfin).mp hΓC)).2.2.2.2.2 x hxΓ
  -- Choose `Kmax` large enough that every element of finite `S_fin` falls in `⋃_{k=1}^{Kmax} shellI (yMin N r) k`
  have hS_ne : S_fin.Nonempty := by
    have hCne : C_fin.Nonempty := Finset.card_pos.mp (by omega)
    rcases hCne with ⟨Γ, hΓC⟩
    have hΓcard := (primitiveCycle_props (by omega) (by omega) ((Set.Finite.mem_toFinset hfin).mp hΓC)).2.2.2.1
    rcases Finset.card_pos.mp (by omega : 0 < Γ.card) with ⟨x, hxΓ⟩
    exact ⟨x, Finset.mem_biUnion.mpr ⟨Γ, hΓC, hxΓ⟩⟩
  set Mmax : ℕ := (S_fin.sup' hS_ne id).toNat
  set Kmax : ℕ := Nat.log 2 Mmax + 2
  refine ⟨S, Kmax, hS_adm, ?_⟩
  -- For each `Γ ∈ C_fin`: `log (Λ / (Λ - 1)) < ∑ y ∈ Γ_odd, 1 / (3 y)`
  have hcycle_log : ∀ Γ ∈ C_fin,
      Real.log (Λ / (Λ - 1)) < ∑ y ∈ Γ.filter (fun x => x % 2 = 1), 1 / (3 * (y : ℝ)) := by
    intro Γ hΓC
    have hP := (Set.Finite.mem_toFinset hfin).mp hΓC
    have hprod := cycle_product_identity (by omega) (by omega) hP
    have hΛ_eq : (2 : ℝ) ^ N / (3 : ℝ) ^ r = Λ / (Λ - 1) := by
      dsimp only [Λ]
      have hΛ1 : Λ - 1 = (3 : ℝ) ^ r / ((2 : ℝ) ^ N - (3 : ℝ) ^ r) := by
        dsimp only [Λ]; field_simp [hD_pos.ne']
      rw [hΛ1]; field_simp [hD_pos.ne', show (3 : ℝ) ^ r ≠ 0 by positivity]
    rw [hΛ_eq] at hprod
    have hpos_fac : ∀ y ∈ Γ.filter (fun x => x % 2 = 1), 0 < 1 + 1 / (3 * (y : ℝ)) := by
      intro y hy
      have hy1 : (1 : ℝ) ≤ (y : ℝ) := by
        exact_mod_cast le_trans (by exact_mod_cast yMin_pos N r)
          (primitiveCycle_ge_yMin hr hN hD hP y (Finset.mem_filter.mp hy).1)
      positivity
    have hlog_prod : Real.log (Λ / (Λ - 1)) =
        ∑ y ∈ Γ.filter (fun x => x % 2 = 1), Real.log (1 + 1 / (3 * (y : ℝ))) := by
      rw [← hprod, Real.log_prod _ _ fun y hy => (hpos_fac y hy).ne']
    rw [hlog_prod]
    have hne : (Γ.filter (fun x => x % 2 = 1)).Nonempty :=
      Finset.card_pos.mp (by rw [(primitiveCycle_props (by omega) (by omega) hP).2.2.2.2.1]; omega)
    refine Finset.sum_lt_sum_of_nonempty hne fun y hy => ?_
    have hy1 : (1 : ℝ) ≤ (y : ℝ) := by
      exact_mod_cast le_trans (by exact_mod_cast yMin_pos N r)
        (primitiveCycle_ge_yMin hr hN hD hP y (Finset.mem_filter.mp hy).1)
    have hne1 : 1 + 1 / (3 * (y : ℝ)) ≠ 1 := by linarith [show (0 : ℝ) < 1 / (3 * (y : ℝ)) by positivity]
    have hlt := Real.log_lt_sub_one_of_pos (hpos_fac y hy) hne1
    linarith
  -- Sum over all `Γ ∈ C_fin` (pairwise disjoint)
  have hCne : C_fin.Nonempty := Finset.card_pos.mp (by omega)
  have hsum_log : (K_collatz N r : ℝ) * Real.log (Λ / (Λ - 1)) <
      ∑ y ∈ S_fin.filter (fun x => x % 2 = 1), 1 / (3 * (y : ℝ)) := by
    have h1 := Finset.sum_lt_sum_of_nonempty hCne hcycle_log
    rw [Finset.sum_const, nsmul_eq_mul, hC_card] at h1
    have hfilt_biUnion : S_fin.filter (fun x => x % 2 = 1) =
        C_fin.biUnion (fun Γ => Γ.filter (fun x => x % 2 = 1)) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_biUnion, id_eq, S_fin]
      exact ⟨fun ⟨⟨a, ha, hya⟩, ho⟩ => ⟨a, ha, hya, ho⟩, fun ⟨a, ha, hya, ho⟩ => ⟨⟨a, ha, hya⟩, ho⟩⟩
    have hpw : Set.PairwiseDisjoint (C_fin : Set (Finset ℤ)) (fun Γ => Γ.filter (fun x => x % 2 = 1)) := by
      intro Γ₁ h₁ Γ₂ h₂ hne
      have hd := primitiveCycle_disjoint_of_ne (by omega) ((Set.Finite.mem_toFinset hfin).mp h₁)
        ((Set.Finite.mem_toFinset hfin).mp h₂) hne
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hd
    rw [hfilt_biUnion, Finset.sum_biUnion hpw]
    exact h1
  -- `Real.log (Λ / (Λ - 1)) > 1 / Λ`
  have hlog_gt : 1 / Λ < Real.log (Λ / (Λ - 1)) := by
    have hinv : (Λ / (Λ - 1))⁻¹ = 1 - 1 / Λ := by
      field_simp [(sub_pos.mpr hΛ_gt1).ne', (lt_trans zero_lt_one hΛ_gt1).ne']
    have hpos1 : 0 < 1 - 1 / Λ := by
      rw [sub_pos, div_lt_one (lt_trans zero_lt_one hΛ_gt1)]; exact hΛ_gt1
    have hne1 : 1 - 1 / Λ ≠ 1 := by linarith [show (0 : ℝ) < 1 / Λ by positivity]
    have hlt := Real.log_lt_sub_one_of_pos hpos1 hne1
    rw [← hinv, Real.log_inv] at hlt
    linarith
  -- Group `S_fin.filter (· % 2 = 1)` into shells `k ∈ Icc 1 Kmax`
  set A₁ := yMin N r
  have hA₁ : 1 ≤ A₁ := yMin_pos N r
  let shellIdx : ℤ → ℕ := fun y => Nat.log 2 (y.toNat / A₁) + 1
  have hmaps_sh : ∀ y ∈ S_fin.filter (fun x => x % 2 = 1), shellIdx y ∈ Finset.Icc 1 Kmax := by
    intro y hy
    have hyS := (Finset.mem_filter.mp hy).1
    have hy_le : y ≤ S_fin.sup' hS_ne id := Finset.le_sup' (f := id) hyS
    have hy_ge1 : (1 : ℤ) ≤ y := le_trans (by exact_mod_cast hA₁) (hS_adm.lower_bound y (Finset.mem_coe.mpr hyS))
    have hdiv_le : y.toNat / A₁ ≤ Mmax :=
      le_trans (Nat.div_le_self _ _) (by omega)
    exact Finset.mem_Icc.mpr ⟨by dsimp only [shellIdx]; omega, by
      have hlog_le : Nat.log 2 (y.toNat / A₁) ≤ Nat.log 2 Mmax := Nat.log_mono_right hdiv_le
      dsimp only [shellIdx, Kmax]; omega⟩
  have hshell_bound :
      ∑ y ∈ S_fin.filter (fun x => x % 2 = 1), 1 / (3 * (y : ℝ)) ≤
        (2 / 3 : ℝ) * ∑ k ∈ Finset.Icc 1 Kmax, q_odd A₁ k S := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_sh, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hAk_pos : (0 : ℝ) < (shellLo A₁ k : ℝ) := by exact_mod_cast shellLo_pos A₁ k hA₁
    have hsub_sh : (S_fin.filter (fun x => x % 2 = 1)).filter (fun y => shellIdx y = k) ⊆
        shellOdd A₁ k S := by
      intro y hy
      have hy_f := (Finset.mem_filter.mp hy).1
      have hyS := (Finset.mem_filter.mp hy_f).1
      have hy_odd := (Finset.mem_filter.mp hy_f).2
      have hsh := (Finset.mem_filter.mp hy).2
      have hy_geA : (A₁ : ℤ) ≤ y := hS_adm.lower_bound y (Finset.mem_coe.mpr hyS)
      have hynat : (y.toNat : ℤ) = y := Int.toNat_of_nonneg (by omega)
      have hq_pos : 1 ≤ y.toNat / A₁ := Nat.div_pos (by omega) (by omega)
      have hlo : 2 ^ (k - 1) ≤ y.toNat / A₁ := by
        rw [show k - 1 = Nat.log 2 (y.toNat / A₁) by dsimp only [shellIdx] at hsh; omega]
        exact Nat.pow_log_le_self 2 (by omega)
      have hhi : y.toNat / A₁ < 2 ^ k := by
        rw [show k = Nat.log 2 (y.toNat / A₁) + 1 by dsimp only [shellIdx] at hsh; omega]
        exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
      have hlo_y : shellLo A₁ k ≤ y.toNat := by
        unfold shellLo
        exact le_trans (Nat.mul_le_mul_right A₁ hlo) (Nat.div_mul_le_self _ _)
      have hhi_y : y.toNat < 2 * shellLo A₁ k := by
        unfold shellLo
        have h2k : 2 * 2 ^ (k - 1) = 2 ^ k := by
          have : k = (k - 1) + 1 := by omega
          conv_rhs => rw [this, pow_succ']
        have h1 : y.toNat < (y.toNat / A₁ + 1) * A₁ := by
          have := Nat.div_add_mod y.toNat A₁
          have := Nat.mod_lt y.toNat (by omega : 0 < A₁)
          nlinarith
        have h2 : y.toNat / A₁ + 1 ≤ 2 ^ k := by omega
        calc y.toNat < (y.toNat / A₁ + 1) * A₁ := h1
          _ ≤ 2 ^ k * A₁ := Nat.mul_le_mul_right A₁ h2
          _ = 2 * (2 ^ (k - 1) * A₁) := by rw [← h2k, mul_assoc]
      simp only [shellOdd, shellElems, Finset.mem_filter]
      refine ⟨⟨(mem_shellI_iff hk1).mpr ⟨?_, ?_⟩, Finset.mem_coe.mpr hyS⟩, hy_odd⟩
      · have : (shellLo A₁ k : ℤ) ≤ (y.toNat : ℤ) := by exact_mod_cast hlo_y
        rwa [hynat] at this
      · have : (y.toNat : ℤ) < 2 * (shellLo A₁ k : ℤ) := by exact_mod_cast hhi_y
        rw [hynat] at this; omega
    have hterm_le : ∀ y ∈ (S_fin.filter (fun x => x % 2 = 1)).filter (fun y => shellIdx y = k),
        1 / (3 * (y : ℝ)) ≤ 1 / (3 * (shellLo A₁ k : ℝ)) := by
      intro y hy
      have hyI : y ∈ shellI A₁ k := by
        have h := hsub_sh hy
        simp only [shellOdd, shellElems, Finset.mem_filter] at h
        exact h.1.1
      have hle : (shellLo A₁ k : ℝ) ≤ (y : ℝ) := by exact_mod_cast ((mem_shellI_iff hk1).mp hyI).1
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    calc
      ∑ y ∈ (S_fin.filter (fun x => x % 2 = 1)).filter (fun y => shellIdx y = k), 1 / (3 * (y : ℝ))
          ≤ ∑ _y ∈ (S_fin.filter (fun x => x % 2 = 1)).filter (fun y => shellIdx y = k),
              1 / (3 * (shellLo A₁ k : ℝ)) := Finset.sum_le_sum hterm_le
      _ = (((S_fin.filter (fun x => x % 2 = 1)).filter (fun y => shellIdx y = k)).card : ℝ) *
            (1 / (3 * (shellLo A₁ k : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (e_odd A₁ k S : ℝ) * (1 / (3 * (shellLo A₁ k : ℝ))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_sh) (by positivity)
      _ = (2 / 3 : ℝ) * q_odd A₁ k S := by
            unfold q_odd; simp only [show k ≠ 0 by omega, ↓reduceIte]; ring
  have hK_pos : (0 : ℝ) < (K_collatz N r : ℝ) := by exact_mod_cast hK
  have h1 : (K_collatz N r : ℝ) * (1 / Λ) < (2 / 3 : ℝ) * ∑ k ∈ Finset.Icc 1 Kmax, q_odd A₁ k S :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left hlog_gt hK_pos) (le_trans hsum_log.le hshell_bound)
  have hΛ_pos : 0 < Λ := lt_trans zero_lt_one hΛ_gt1
  have h2 := mul_lt_mul_of_pos_right h1 hΛ_pos
  have hL : (K_collatz N r : ℝ) * (1 / Λ) * Λ = (K_collatz N r : ℝ) := by field_simp [hΛ_pos.ne']
  linarith [show (2 / 3 : ℝ) * (∑ k ∈ Finset.Icc 1 Kmax, q_odd A₁ k S) * Λ =
      (2 / 3 : ℝ) * Λ * ∑ k ∈ Finset.Icc 1 Kmax, q_odd A₁ k S by ring]

/-! ### Part 2: Automatic Mod-6 Base Absorption (`0 ≤ m < 134`) and Closure (`C_odd = 307.5`) -/

/-- Elementary analytic bound at `m = 133`: `2^{134 η} / φ(133) ≤ 1843`. -/
private theorem base_ratio_at_133_le :
    (2 : ℝ) ^ (134 * η) / φ (133 : ℝ) ≤ 1843 := by
  -- 1. Bound `2^{134 η} ≤ 104.41`: `134 * η < 6.70596`, `2^{6.70596} = 64 * exp(0.70596 * log 2)`
  --    `0.70596 * log 2 < 0.48934`, `exp(0.48934) = exp(1/5)^2 * exp(0.08934) ≤ 1.22142^2 * 1.09346 = 1.6313`
  --    `64 * 1.6313 = 104.4034 ≤ 104.41`!
  have h2_134 : (2 : ℝ) ^ (134 * η) ≤ 10441 / 100 := by
    have hsplit : (134 : ℝ) * η = 6 + (134 * η - 6) := by ring
    rw [hsplit, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show (2 : ℝ) ^ (6 : ℝ) = 64 by
          rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have harg : Real.log 2 * (134 * η - 6) ≤ 48934 / 10 ^ 5 := by
      have hη := η_bounds.2
      have hηlo := η_bounds.1
      have hl2 := log_two_bounds.2
      norm_num at hη hηlo hl2 ⊢
      nlinarith only [hη, hηlo, hl2]
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by norm_num)) ?_
    have hadd : (48934 / 10 ^ 5 : ℝ) = (1 / 5 : ℝ) + (1 / 5 : ℝ) + (8934 / 10 ^ 5 : ℝ) := by norm_num
    rw [hadd, Real.exp_add, Real.exp_add]
    have he5 : Real.exp (1 / 5 : ℝ) ≤ 122142 / 10 ^ 5 := by
      have ht := (exp_tiny (y := (1 / 5 : ℝ)) (by rw [abs_of_pos (by norm_num)]; norm_num)).2
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)] at ht; norm_num at ht ⊢; linarith
    have het : Real.exp (8934 / 10 ^ 5 : ℝ) ≤ 109346 / 10 ^ 5 := by
      have ht := (exp_tiny (y := (8934 / 10 ^ 5 : ℝ)) (by rw [abs_of_pos (by norm_num)]; norm_num)).2
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 8934 / 10 ^ 5)] at ht; norm_num at ht ⊢; linarith
    have hp1 := mul_le_mul he5 he5 (Real.exp_pos _).le (by norm_num)
    have hp2 := mul_le_mul hp1 het (Real.exp_pos _).le (by norm_num)
    linarith [show (64 : ℝ) * ((122142 / 10 ^ 5 : ℝ) * (122142 / 10 ^ 5) * (109346 / 10 ^ 5)) ≤ 10441 / 100 by norm_num]
  -- 2. Bound `φ(133) = log_2(137) / 134^{0.9862} ≥ 0.056665`:
  have hφ133_lo : (56665 / 10 ^ 6 : ℝ) ≤ φ (133 : ℝ) := by
    unfold φ
    have hlog137 : (70974 / 10 ^ 4 : ℝ) ≤ Real.logb 2 (137 : ℝ) := by
      have hdecomp : (137 : ℝ) = (2 : ℝ) ^ (7 : ℕ) / (1 - 9 / 137 : ℝ) := by norm_num
      have hlog : Real.log (137 : ℝ) = 7 * Real.log 2 - Real.log (1 - 9 / 137 : ℝ) := by
        rw [hdecomp, Real.log_div (by positivity) (by norm_num), Real.log_pow]; norm_num
      have htiny := (log_one_sub_tiny (x := (9 / 137 : ℝ)) (by rw [abs_of_pos (by norm_num)]; norm_num)).2
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 9 / 137)] at htiny
      unfold Real.logb
      rw [hlog, le_div_iff₀ (Real.log_pos (by norm_num))]
      have hl2 := log_two_bounds.2
      norm_num at hl2 htiny ⊢; linarith
    have h134_pow : (134 : ℝ) ^ β_star ≤ 125251 / 10 ^ 3 := by
      have hlog134 : (4897 / 10 ^ 3 : ℝ) ≤ Real.log (134 : ℝ) := by
        have hdecomp : (134 : ℝ) = (2 : ℝ) ^ (7 : ℕ) / (1 - 6 / 134 : ℝ) := by norm_num
        have hlog : Real.log (134 : ℝ) = 7 * Real.log 2 - Real.log (1 - 6 / 134 : ℝ) := by
          rw [hdecomp, Real.log_div (by positivity) (by norm_num), Real.log_pow]; norm_num
        have htiny := (log_one_sub_tiny (x := (6 / 134 : ℝ)) (by rw [abs_of_pos (by norm_num)]; norm_num)).2
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 6 / 134)] at htiny
        have hl2 := log_two_bounds.1
        norm_num at hl2 htiny ⊢; linarith
      have h134_frac : (106986 / 10 ^ 5 : ℝ) ≤ (134 : ℝ) ^ ((1 : ℝ) - β_star) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 134), mul_comm]
        have harg : (6757 / 10 ^ 5 : ℝ) ≤ (1 - β_star) * Real.log (134 : ℝ) := by
          unfold β_star; norm_num; linarith
        refine le_trans ?_ (Real.exp_le_exp.mpr harg)
        have ht := (exp_tiny (y := (6757 / 10 ^ 5 : ℝ)) (by rw [abs_of_pos (by norm_num)]; norm_num)).1
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 6757 / 10 ^ 5)] at ht
        norm_num at ht ⊢; linarith
      have hsplit : (134 : ℝ) = (134 : ℝ) ^ β_star * (134 : ℝ) ^ ((1 : ℝ) - β_star) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 134)]; ring_nf
      have h1 := mul_le_mul_of_nonneg_left h134_frac (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 134) β_star).le
      linarith [show (125251 / 10 ^ 3 : ℝ) * (106986 / 10 ^ 5 : ℝ) ≥ 134 by norm_num]
    have hnum_eq : (133 : ℝ) + 4 = 137 := by norm_num
    have hden_eq : (133 : ℝ) + 1 = 134 := by norm_num
    rw [hnum_eq, hden_eq, le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
    have := mul_le_mul_of_nonneg_left h134_pow (by norm_num : (0 : ℝ) ≤ 56665 / 10 ^ 6)
    linarith [show (56665 / 10 ^ 6 : ℝ) * (125251 / 10 ^ 3 : ℝ) ≤ 70974 / 10 ^ 4 by norm_num]
  rw [div_le_iff₀ (φ_pos (by norm_num))]
  have := mul_le_mul_of_nonneg_left hφ133_lo (by norm_num : (0 : ℝ) ≤ 1843)
  linarith [show (10441 / 100 : ℝ) ≤ (1843 : ℝ) * (56665 / 10 ^ 6 : ℝ) by norm_num]

/-- Universal odd-shell density bound for ANY admissible set `S` of `T_+` and ANY `A₁ ≥ 1`:
`q_odd A₁ k S ≤ 307.5 * φ(m_k) * A_k^{-η}` for all `k ≥ 1`. -/
theorem cycle_universal_odd_bound {A₁ : ℕ} {S : Set ℤ} (hS : AdmissibleSet 1 A₁ S) :
    ∀ k : ℕ, 1 ≤ k →
      q_odd A₁ k S ≤ (3075 / 10 : ℝ) * φ (shellBit A₁ k : ℝ) * (shellLo A₁ k : ℝ) ^ (-η) := by
  have hmod_cap : ∀ k : ℕ, 1 ≤ k → shellBit A₁ k < 134 →
      q_tot A₁ k S ≤ (6413 / 10 : ℝ) * φ (shellBit A₁ k : ℝ) * (shellLo A₁ k : ℝ) ^ (-η) ∧
      q_odd A₁ k S ≤ (3075 / 10 : ℝ) * φ (shellBit A₁ k : ℝ) * (shellLo A₁ k : ℝ) ^ (-η) := by
    intro k hk hm134
    set m := shellBit A₁ k
    set Ak := shellLo A₁ k
    have hAk_pos : 1 ≤ Ak := shellLo_pos A₁ k hS.A₁_pos
    have hAk_R : (0 : ℝ) < (Ak : ℝ) := by exact_mod_cast hAk_pos
    have hAk_lo : (2 : ℝ) ^ m ≤ (Ak : ℝ) := by exact_mod_cast pow_two_shellBit_le A₁ k hS.A₁_pos
    have hAk_hi : (Ak : ℝ) < (2 : ℝ) ^ (m + 1) := by exact_mod_cast shellLo_lt_pow_two_shellBit_succ A₁ k
    have hAk_η : (2 : ℝ) ^ (-(η * ((m + 1 : ℕ) : ℝ))) ≤ (Ak : ℝ) ^ (-η) := by
      rw [Real.rpow_neg hAk_R.le, Real.rpow_neg (by norm_num)]
      apply inv_anti₀ (Real.rpow_pos_of_pos hAk_R η)
      rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      exact Real.rpow_le_rpow hAk_R.le hAk_hi.le η_pos.le
    -- Exact mod-6 density caps: `q_tot ≤ 1/3 + 1/(6 * 2^m)` and `q_odd ≤ 1/6 + 1/(3 * 2^m)`
    have hqt_cap : q_tot A₁ k S ≤ 1 / 3 + 1 / (6 * (2 : ℝ) ^ m) := by
      unfold q_tot; simp only [show k ≠ 0 by omega, ↓reduceIte]
      have he := e_tot_le_mod6 hS k hk
      have h1 : 3 * e_tot A₁ k S ≤ 2 * Ak + 1 := by omega
      have h1R : 3 * (e_tot A₁ k S : ℝ) ≤ 2 * (Ak : ℝ) + 1 := by exact_mod_cast h1
      have h2 : (e_tot A₁ k S : ℝ) / (2 * (Ak : ℝ)) ≤ 1 / 3 + 1 / (6 * (Ak : ℝ)) := by
        rw [div_le_iff₀ (by positivity)]
        have heq : (1 / 3 + 1 / (6 * (Ak : ℝ))) * (2 * (Ak : ℝ)) = (2 * (Ak : ℝ) + 1) / 3 := by
          field_simp [hAk_R.ne']; ring
        rw [heq]; linarith
      have h3 : 1 / (6 * (Ak : ℝ)) ≤ 1 / (6 * (2 : ℝ) ^ m) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    have hqo_cap : q_odd A₁ k S ≤ 1 / 6 + 1 / (3 * (2 : ℝ) ^ m) := by
      unfold q_odd; simp only [show k ≠ 0 by omega, ↓reduceIte]
      have he := e_odd_le_mod6 hS k hk
      have h1 : 3 * e_odd A₁ k S ≤ Ak + 2 := by omega
      have h1R : 3 * (e_odd A₁ k S : ℝ) ≤ (Ak : ℝ) + 2 := by exact_mod_cast h1
      have h2 : (e_odd A₁ k S : ℝ) / (2 * (Ak : ℝ)) ≤ 1 / 6 + 1 / (3 * (Ak : ℝ)) := by
        rw [div_le_iff₀ (by positivity)]
        have heq : (1 / 6 + 1 / (3 * (Ak : ℝ))) * (2 * (Ak : ℝ)) = ((Ak : ℝ) + 2) / 3 := by
          field_simp [hAk_R.ne']; ring
        rw [heq]; linarith
      have h3 : 1 / (3 * (Ak : ℝ)) ≤ 1 / (3 * (2 : ℝ) ^ m) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    -- Helper: `C_cap * 2^{η(m+1)} / φ(m) ≤ target ⇒ q ≤ target * φ(m) * Ak^{-η}`
    have hreduce : ∀ {qval cap target : ℝ}, qval ≤ cap → 0 ≤ target →
        cap * ((2 : ℝ) ^ (η * ((m + 1 : ℕ) : ℝ)) / φ (m : ℝ)) ≤ target →
        qval ≤ target * φ (m : ℝ) * (Ak : ℝ) ^ (-η) := by
      intro qval cap target hqc ht hrat
      have hφp : 0 < φ (m : ℝ) := φ_pos (Nat.cast_nonneg m)
      have h2p : 0 < (2 : ℝ) ^ (η * ((m + 1 : ℕ) : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
      have h1 : cap * (2 : ℝ) ^ (η * ((m + 1 : ℕ) : ℝ)) ≤ target * φ (m : ℝ) := by
        rw [← mul_div_assoc] at hrat
        exact (div_le_iff₀ hφp).mp hrat
      have h2 : cap ≤ target * φ (m : ℝ) * (2 : ℝ) ^ (-(η * ((m + 1 : ℕ) : ℝ))) := by
        rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv, le_div_iff₀ h2p]; exact h1
      have h3 := mul_le_mul_of_nonneg_left hAk_η (mul_nonneg ht hφp.le)
      linarith
    -- Split `m ≤ 10` (trivial) vs `11 ≤ m ≤ 133` (`1 / 2^m ≤ 1 / 2048` and monotonicity at `m = 133`)
    by_cases hm10 : m ≤ 10
    · have hφ_ge : (2 : ℝ) / 11 ≤ φ (m : ℝ) := by
        have hanti := strictAntiOn_φ.antitoneOn (Set.mem_Ici.mpr (Nat.cast_nonneg m))
          (by norm_num : (10 : ℝ) ∈ Set.Ici 0) (by exact_mod_cast hm10)
        have hφ10 : (2 : ℝ) / 11 ≤ φ (10 : ℝ) := by
          unfold φ
          have hlog : (2 : ℝ) ≤ Real.logb 2 ((10 : ℝ) + 4) := by
            have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) (show (2 : ℝ) ^ (2 : ℕ) ≤ 10 + 4 by norm_num)
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
            norm_num at this; rw [show (10 : ℝ) + 4 = 14 by norm_num]; exact this
          have hden : ((10 : ℝ) + 1) ^ β_star ≤ 11 := by
            calc ((10 : ℝ) + 1) ^ β_star ≤ ((10 : ℝ) + 1) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by unfold β_star; norm_num)
              _ = 11 := by rw [Real.rpow_one]; norm_num
          exact le_trans (div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _) hden)
            (div_le_div_of_nonneg_right hlog (Real.rpow_pos_of_pos (by norm_num) _).le)
        exact le_trans hφ10 hanti
      have h2_le2 : (2 : ℝ) ^ (η * ((m + 1 : ℕ) : ℝ)) ≤ 2 := by
        have hexp : η * ((m + 1 : ℕ) : ℝ) ≤ 1 := by
          have : ((m + 1 : ℕ) : ℝ) ≤ 11 := by exact_mod_cast (by omega : m + 1 ≤ 11)
          have := η_bounds.2; nlinarith
        calc (2 : ℝ) ^ (η * ((m + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
          _ = 2 := Real.rpow_one 2
      have hratio_le : (2 : ℝ) ^ (η * ((m + 1 : ℕ) : ℝ)) / φ (m : ℝ) ≤ 11 := by
        rw [div_le_iff₀ (φ_pos (Nat.cast_nonneg m))]; linarith
      have h12m : 1 / (2 : ℝ) ^ m ≤ 1 := by
        rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
      constructor
      · refine hreduce hqt_cap (by norm_num) ?_
        have hc : 1 / 3 + 1 / (6 * (2 : ℝ) ^ m) ≤ 1 / 2 := by
          have : 1 / (6 * (2 : ℝ) ^ m) = (1 / 6) * (1 / (2 : ℝ) ^ m) := by ring
          linarith
        have := mul_le_mul hc hratio_le (by positivity) (by norm_num)
        linarith
      · refine hreduce hqo_cap (by norm_num) ?_
        have hc : 1 / 6 + 1 / (3 * (2 : ℝ) ^ m) ≤ 1 / 2 := by
          have : 1 / (3 * (2 : ℝ) ^ m) = (1 / 3) * (1 / (2 : ℝ) ^ m) := by ring
          linarith
        have := mul_le_mul hc hratio_le (by positivity) (by norm_num)
        linarith
    · -- `11 ≤ m ≤ 133`: `2^m ≥ 2048` and `2^{η(m+1)} / φ(m) ≤ 2^{134 η} / φ(133) ≤ 1843`
      have hm11 : 11 ≤ m := by omega
      have h2m_ge : (2048 : ℝ) ≤ (2 : ℝ) ^ m := by
        have h1 : (2 : ℝ) ^ (11 : ℕ) ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm11
        linarith [show (2048 : ℝ) = (2 : ℝ) ^ (11 : ℕ) by norm_num]
      have hratio_mono : (2 : ℝ) ^ (η * ((m + 1 : ℕ) : ℝ)) / φ (m : ℝ) ≤ 1843 := by
        have hnum : (2 : ℝ) ^ (η * ((m + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (134 * η) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have : ((m + 1 : ℕ) : ℝ) ≤ 134 := by exact_mod_cast (by omega : m + 1 ≤ 134)
          nlinarith [η_pos]
        have hden : φ (133 : ℝ) ≤ φ (m : ℝ) :=
          strictAntiOn_φ.antitoneOn (Set.mem_Ici.mpr (Nat.cast_nonneg m)) (Set.mem_Ici.mpr (by norm_num))
            (by exact_mod_cast (by omega : m ≤ 133))
        exact le_trans (div_le_div₀ (Real.rpow_pos_of_pos (by norm_num) _).le hnum (φ_pos (by norm_num)) hden)
          base_ratio_at_133_le
      have hrat_nn : 0 ≤ (2 : ℝ) ^ (η * ((m + 1 : ℕ) : ℝ)) / φ (m : ℝ) :=
        div_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le (φ_pos (Nat.cast_nonneg m)).le
      constructor
      · refine hreduce hqt_cap (by norm_num) ?_
        have hc : 1 / 3 + 1 / (6 * (2 : ℝ) ^ m) ≤ 1 / 3 + 1 / (6 * 2048) := by
          have h1 : 1 / (6 * (2 : ℝ) ^ m) ≤ 1 / (6 * 2048) :=
            one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith
        have := mul_le_mul hc hratio_mono hrat_nn (by norm_num)
        linarith [show (1 / 3 + 1 / (6 * 2048 : ℝ)) * 1843 ≤ 6413 / 10 by norm_num]
      · refine hreduce hqo_cap (by norm_num) ?_
        have hc : 1 / 6 + 1 / (3 * (2 : ℝ) ^ m) ≤ 1 / 6 + 1 / (3 * 2048) := by
          have h1 : 1 / (3 * (2 : ℝ) ^ m) ≤ 1 / (3 * 2048) :=
            one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith
        have := mul_le_mul hc hratio_mono hrat_nn (by norm_num)
        linarith [show (1 / 6 + 1 / (3 * 2048 : ℝ)) * 1843 ≤ 3075 / 10 by norm_num]
  set P := closureParams_H2 A₁ hS.A₁_pos
  have hctail := closure_H2_Ctail A₁ hS.A₁_pos
  have hcl := coupled_ballot_closure P hS (C := (6413 / 10 : ℝ)) (by norm_num)
    hctail.1 (fun k hk hlt => (hmod_cap k hk hlt).1)
  intro k hk
  by_cases hlt : shellBit A₁ k < 134
  · exact (hmod_cap k hk hlt).2
  · have hodd_cl : q_odd A₁ k S ≤ (1 - (2 : ℝ) ^ (-H2α) * P.R_even) * (6413 / 10 : ℝ) *
        φ (shellBit A₁ k : ℝ) * (shellLo A₁ k : ℝ) ^ (-η) :=
      (hcl k hk (Nat.le_of_not_lt hlt)).2
    have hcoeff : (1 - (2 : ℝ) ^ (-H2α) * P.R_even) * (6413 / 10 : ℝ) ≤ 3075 / 10 := by
      linarith [hctail.2]
    have hfac_nn : 0 ≤ φ (shellBit A₁ k : ℝ) * (shellLo A₁ k : ℝ) ^ (-η) :=
      mul_nonneg (φ_pos (Nat.cast_nonneg _)).le (Real.rpow_pos_of_pos (by exact_mod_cast shellLo_pos A₁ k hS.A₁_pos) _).le
    have hmul := mul_le_mul_of_nonneg_right hcoeff hfac_nn
    linarith [show (1 - (2 : ℝ) ^ (-H2α) * P.R_even) * (6413 / 10 : ℝ) *
        φ (shellBit A₁ k : ℝ) * (shellLo A₁ k : ℝ) ^ (-η) =
        ((1 - (2 : ℝ) ^ (-H2α) * P.R_even) * (6413 / 10 : ℝ)) *
        (φ (shellBit A₁ k : ℝ) * (shellLo A₁ k : ℝ) ^ (-η)) by ring,
      show (3075 / 10 : ℝ) * φ (shellBit A₁ k : ℝ) * (shellLo A₁ k : ℝ) ^ (-η) =
        (3075 / 10 : ℝ) * (φ (shellBit A₁ k : ℝ) * (shellLo A₁ k : ℝ) ^ (-η)) by ring]

/-! ### Part 3: Theorem 1.3(i) — `(N, r)`-Independent Cycle Ceiling (`6668 < 6677.5203`) -/

set_option maxHeartbeats 1000000 in
/-- Core `(N, r)`-independent cycle ceiling with sharp certified prefactor `6668 < 6677.5203`. -/
theorem cycle_counting_6668 (N r : ℕ) (hr : 2 ≤ r) (hN : r < N)
    (hD : (3 : ℤ) ^ r < (2 : ℤ) ^ N) :
    let Λ : ℝ := (2 : ℝ) ^ N / ((2 : ℝ) ^ N - (3 : ℝ) ^ r)
    (K_collatz N r : ℝ) ≤ (6668 : ℝ) * Λ ^ H2α * Ψ Λ := by
  intro Λ
  have hD_pos : (0 : ℝ) < (2 : ℝ) ^ N - (3 : ℝ) ^ r := by
    have : ((3 : ℤ) ^ r : ℝ) < ((2 : ℤ) ^ N : ℝ) := by exact_mod_cast hD
    push_cast at this; linarith
  have hΛ_gt1 : 1 < Λ := by
    dsimp only [Λ]; rw [one_lt_div hD_pos]; linarith [show (0 : ℝ) < (3 : ℝ) ^ r by positivity]
  have hΛ_pos : 0 < Λ := lt_trans zero_lt_one hΛ_gt1
  have hlogΛ_pos : 0 < Real.logb 2 (Λ + 4) := Real.logb_pos (by norm_num) (by linarith)
  have hΨ_pos : 0 < Ψ Λ := ψ_pos hlogΛ_pos
  by_cases hK0 : K_collatz N r = 0
  · rw [hK0, Nat.cast_zero]; positivity
  obtain ⟨S, Kmax, hS, hbudg⟩ := cycle_harmonic_budget hr hN hD (by omega)
  set A₁ := yMin N r
  have hA₁_pos : 1 ≤ A₁ := yMin_pos N r
  have hA₁_R : (0 : ℝ) < (A₁ : ℝ) := by exact_mod_cast hA₁_pos
  set m₁ := shellBit A₁ 1
  have hm₁_eq : m₁ = Nat.log 2 A₁ := by simp [m₁, shellBit, shellLo]
  have h2m1_le : (2 : ℝ) ^ m₁ ≤ (A₁ : ℝ) := by
    have h := pow_two_shellBit_le A₁ 1 hA₁_pos
    rw [shellLo_one] at h; exact_mod_cast h
  have hA1_lt_2m1 : (A₁ : ℝ) < (2 : ℝ) ^ (m₁ + 1) := by
    have h := shellLo_lt_pow_two_shellBit_succ A₁ 1
    rw [shellLo_one] at h; exact_mod_cast h
  -- Basic inequalities relating `A₁ = yMin N r` and `Λ`:
  have hΛ_lt_3A1 : Λ < 3 * (A₁ : ℝ) + 1 := by
    have hfl : (Λ - 1) / 3 < (A₁ : ℝ) := by
      unfold A₁ yMin; push_cast; exact Nat.lt_floor_add_one _
    linarith
  have hA1_le : (A₁ : ℝ) ≤ (Λ - 1) / 3 + 1 := by
    unfold A₁ yMin; push_cast; linarith [Nat.floor_le (by linarith : 0 ≤ (Λ - 1) / 3)]
  have hA1_gt_L4 : (Λ + 4) / 8 < (A₁ : ℝ) := by
    by_cases hL4 : Λ < 4
    · have h1A : (1 : ℝ) ≤ (A₁ : ℝ) := by exact_mod_cast hA₁_pos
      linarith
    · have hfl : (Λ - 1) / 3 < (A₁ : ℝ) := by unfold A₁ yMin; push_cast; exact Nat.lt_floor_add_one _
      linarith
  -- Geometric step ratio `q = 2^{-η} ≤ 0.96591`
  set q : ℝ := (2 : ℝ) ^ (-η)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq_hi : q ≤ 96591 / 10 ^ 5 := by
    have hq_eq : q = (2 : ℝ) ^ H2α / 2 := by
      unfold q η; rw [neg_sub, Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    rw [hq_eq]; linarith [two_rpow_H2α_bounds.2.1]
  have h1mq_pos : 0 < 1 - q := by linarith
  have hodd_all := cycle_universal_odd_bound hS
  -- Split on `m₁ ≥ 60` vs `m₁ < 60`
  by_cases hm60 : 60 ≤ m₁
  · -- Case `m₁ ≥ 60`: sum `q_odd ≤ 307.5 * φ(m₁) * A₁^{-η} / (1 - 2^{-η})`
    have hsum_odd : ∑ k ∈ Finset.Icc 1 Kmax, q_odd A₁ k S ≤
        (3075 / 10 : ℝ) * φ (m₁ : ℝ) * (A₁ : ℝ) ^ (-η) / (1 - q) := by
      have hterm : ∀ k ∈ Finset.Icc 1 Kmax,
          q_odd A₁ k S ≤ ((3075 / 10 : ℝ) * φ (m₁ : ℝ) * (A₁ : ℝ) ^ (-η)) * q ^ (k - 1) := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have h1 := hodd_all k hk1
        have hbit_ge : m₁ ≤ shellBit A₁ k := by
          rw [shellBit_eq_add A₁ k hA₁_pos hk1]; omega
        have hφ_le : φ (shellBit A₁ k : ℝ) ≤ φ (m₁ : ℝ) :=
          strictAntiOn_φ.antitoneOn (Set.mem_Ici.mpr (Nat.cast_nonneg _))
            (Set.mem_Ici.mpr (Nat.cast_nonneg _)) (by exact_mod_cast hbit_ge)
        have hAk_eq : (shellLo A₁ k : ℝ) ^ (-η) = (A₁ : ℝ) ^ (-η) * q ^ (k - 1) := by
          unfold shellLo q
          push_cast
          rw [Real.mul_rpow (by positivity) hA₁_R.le, ← Real.rpow_natCast (2 : ℝ) (k - 1),
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast ((2 : ℝ) ^ (-η)) (k - 1),
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          ring_nf
        rw [hAk_eq] at h1
        have h2 := mul_le_mul_of_nonneg_left hφ_le (by norm_num : (0 : ℝ) ≤ 3075 / 10)
        have h3 := mul_le_mul_of_nonneg_right h2
          (mul_nonneg (Real.rpow_pos_of_pos hA₁_R (-η)).le (pow_nonneg hq_pos.le (k - 1)))
        linarith
      refine le_trans (Finset.sum_le_sum hterm) ?_
      rw [← Finset.mul_sum]
      have hgeom : ∑ k ∈ Finset.Icc 1 Kmax, q ^ (k - 1) ≤ 1 / (1 - q) := by
        have hre : ∑ k ∈ Finset.Icc 1 Kmax, q ^ (k - 1) = ∑ i ∈ Finset.range Kmax, q ^ i := by
          refine Finset.sum_bij (fun k _ => k - 1)
            (fun k hk => Finset.mem_range.mpr (by dsimp only; have := Finset.mem_Icc.mp hk; omega))
            (fun k₁ hk₁ k₂ hk₂ h => by dsimp only at h; have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
            (fun i hi => ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩, by dsimp only; omega⟩)
            (fun _ _ => rfl)
        have hq_ne1 : q ≠ 1 := ne_of_lt (lt_of_le_of_lt hq_hi (by norm_num))
        rw [hre, geom_sum_eq hq_ne1]
        have : (q ^ Kmax - 1) / (q - 1) = (1 - q ^ Kmax) / (1 - q) := by
          field_simp [h1mq_pos.ne', sub_ne_zero.mpr hq_ne1]; ring
        rw [this]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq_pos.le Kmax]) h1mq_pos.le
      have hfac_nn : 0 ≤ (3075 / 10 : ℝ) * φ (m₁ : ℝ) * (A₁ : ℝ) ^ (-η) :=
        mul_nonneg (mul_nonneg (by norm_num) (φ_pos (Nat.cast_nonneg m₁)).le)
          (Real.rpow_pos_of_pos hA₁_R _).le
      have := mul_le_mul_of_nonneg_left hgeom hfac_nn
      linarith [show (3075 / 10 : ℝ) * φ (m₁ : ℝ) * (A₁ : ℝ) ^ (-η) * (1 / (1 - q)) =
          (3075 / 10 : ℝ) * φ (m₁ : ℝ) * (A₁ : ℝ) ^ (-η) / (1 - q) by ring]
    -- Bound `(Λ / A₁)^η ≤ 1.0566` (since `Λ / A₁ < 3 + 2^{-60} < 3.0001`, and `3.0001^η = exp(η log 3.0001)`)
    have hΛA1_pow : (Λ / (A₁ : ℝ)) ^ η ≤ 10566 / 10 ^ 4 := by
      have hrat_le : Λ / (A₁ : ℝ) ≤ 30001 / 10 ^ 4 := by
        rw [div_le_iff₀ hA₁_R]
        have hA_big : (10 ^ 4 : ℝ) ≤ (A₁ : ℝ) := by
          have h1 : (2 : ℝ) ^ (60 : ℕ) ≤ (A₁ : ℝ) := le_trans (pow_le_pow_right₀ (by norm_num) hm60) h2m1_le
          have h2 : (10 ^ 4 : ℝ) ≤ (2 : ℝ) ^ (14 : ℕ) := by norm_num
          have h3 : (2 : ℝ) ^ (14 : ℕ) ≤ (2 : ℝ) ^ (60 : ℕ) := pow_le_pow_right₀ (by norm_num) (by decide)
          exact le_trans h2 (le_trans h3 h1)
        linarith
      refine le_trans (Real.rpow_le_rpow (by positivity) hrat_le η_pos.le) ?_
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 30001 / 10 ^ 4), mul_comm]
      have hlog30001 : Real.log (30001 / 10 ^ 4 : ℝ) ≤ 10987 / 10 ^ 4 := by
        have hdecomp : (30001 / 10 ^ 4 : ℝ) = 3 * (30001 / 30000 : ℝ) := by norm_num
        rw [hdecomp, Real.log_mul (by norm_num) (by norm_num)]
        have hsub := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 30001 / 30000)
        have hl3 := log_three_bounds.2
        norm_num at hsub ⊢; linarith
      have harg : η * Real.log (30001 / 10 ^ 4 : ℝ) ≤ 5499 / 10 ^ 5 := by
        have hη := η_bounds.2
        have hpos : 0 ≤ Real.log (30001 / 10 ^ 4 : ℝ) := Real.log_nonneg (by norm_num)
        norm_num at hη hlog30001 ⊢
        nlinarith only [hη, hlog30001, hpos]
      refine le_trans (Real.exp_le_exp.mpr harg) ?_
      have ht := (exp_tiny (y := (5499 / 10 ^ 5 : ℝ)) (by rw [abs_of_pos (by norm_num)]; norm_num)).2
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 5499 / 10 ^ 5)] at ht
      norm_num at ht ⊢; linarith
    -- Bound `φ(m₁) / Ψ(Λ) ≤ 64 / 61`
    have hφ_Ψ : φ (m₁ : ℝ) ≤ (64 / 61 : ℝ) * Ψ Λ := by
      -- `m₁ < log_2(Λ + 4) < m₁ + 4`
      have hlog_gt_m1 : (m₁ : ℝ) < Real.logb 2 (Λ + 4) := by
        have h1 : (2 : ℝ) ^ m₁ < Λ + 4 := by linarith
        have := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) h1
        rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
      have hlog_lt_m14 : Real.logb 2 (Λ + 4) < (m₁ : ℝ) + 4 := by
        have h1 : Λ + 4 < (2 : ℝ) ^ (m₁ + 4) := by
          have : (2 : ℝ) ^ (m₁ + 4) = 8 * (2 : ℝ) ^ (m₁ + 1) := by ring
          linarith
        have := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by linarith) h1
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
        push_cast at this; exact this
      unfold φ Ψ ψ
      have hlog_num : Real.logb 2 ((m₁ : ℝ) + 4) ≤ Real.logb 2 (Real.logb 2 (Λ + 4) + 4) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
      have hden_rat : (Real.logb 2 (Λ + 4) / ((m₁ : ℝ) + 1)) ^ β_star ≤ 64 / 61 := by
        have hrat_le : Real.logb 2 (Λ + 4) / ((m₁ : ℝ) + 1) ≤ 64 / 61 := by
          rw [div_le_iff₀ (by positivity)]
          have hm60R : (60 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hm60
          linarith
        have hge1 : 0 ≤ Real.logb 2 (Λ + 4) / ((m₁ : ℝ) + 1) := by positivity
        by_cases h1 : 1 ≤ Real.logb 2 (Λ + 4) / ((m₁ : ℝ) + 1)
        · calc (Real.logb 2 (Λ + 4) / ((m₁ : ℝ) + 1)) ^ β_star
              ≤ (Real.logb 2 (Λ + 4) / ((m₁ : ℝ) + 1)) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le h1 (by unfold β_star; norm_num)
            _ = Real.logb 2 (Λ + 4) / ((m₁ : ℝ) + 1) := Real.rpow_one _
            _ ≤ 64 / 61 := hrat_le
        · have hle1 : (Real.logb 2 (Λ + 4) / ((m₁ : ℝ) + 1)) ^ β_star ≤ 1 :=
            Real.rpow_le_one hge1 (le_of_not_ge h1) (by unfold β_star; norm_num)
          linarith
      rw [Real.div_rpow hlogΛ_pos.le (by positivity)] at hden_rat
      have hden_mul : (Real.logb 2 (Λ + 4)) ^ β_star ≤ (64 / 61 : ℝ) * ((m₁ : ℝ) + 1) ^ β_star :=
        (div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _)).mp hden_rat
      rw [div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _)]
      have hrew : (64 / 61 : ℝ) * (Real.logb 2 (Real.logb 2 (Λ + 4) + 4) / (Real.logb 2 (Λ + 4)) ^ β_star) *
          ((m₁ : ℝ) + 1) ^ β_star =
          Real.logb 2 (Real.logb 2 (Λ + 4) + 4) * (((64 / 61 : ℝ) * ((m₁ : ℝ) + 1) ^ β_star) / (Real.logb 2 (Λ + 4)) ^ β_star) := by
        ring
      rw [hrew]
      have hge1_fac : 1 ≤ ((64 / 61 : ℝ) * ((m₁ : ℝ) + 1) ^ β_star) / (Real.logb 2 (Λ + 4)) ^ β_star :=
        (one_le_div (Real.rpow_pos_of_pos hlogΛ_pos _)).mpr hden_mul
      have hlog_nn : 0 ≤ Real.logb 2 (Real.logb 2 (Λ + 4) + 4) := Real.logb_nonneg (by norm_num) (by linarith)
      nlinarith only [hlog_num, hge1_fac, hlog_nn]
    -- Combine: `K < (2/3) * 307.5 / (1 - q) * (Λ/A₁)^η * Λ^{H2α} * (64/61) * Ψ(Λ) ≤ 6668 Λ^{H2α} Ψ(Λ)`
    have hpow_comb : Λ * (A₁ : ℝ) ^ (-η) = (Λ / (A₁ : ℝ)) ^ η * Λ ^ H2α := by
      rw [Real.div_rpow hΛ_pos.le hA₁_R.le, Real.rpow_neg hA₁_R.le, div_eq_mul_inv,
          mul_right_comm, ← Real.rpow_add hΛ_pos]
      have : η + H2α = 1 := by unfold η; ring
      rw [this, Real.rpow_one]
    have hstep1 : (K_collatz N r : ℝ) ≤
        (2 / 3 : ℝ) * (3075 / 10 : ℝ) / (1 - q) * (Λ / (A₁ : ℝ)) ^ η * φ (m₁ : ℝ) * Λ ^ H2α := by
      have hmul := mul_le_mul_of_nonneg_left hsum_odd (by positivity : (0 : ℝ) ≤ (2 / 3 : ℝ) * Λ)
      have heq : (2 / 3 : ℝ) * Λ * ((3075 / 10 : ℝ) * φ (m₁ : ℝ) * (A₁ : ℝ) ^ (-η) / (1 - q)) =
          (2 / 3 : ℝ) * (3075 / 10 : ℝ) / (1 - q) * (Λ * (A₁ : ℝ) ^ (-η)) * φ (m₁ : ℝ) := by ring
      rw [heq, hpow_comb] at hmul
      linarith [show (2 / 3 : ℝ) * (3075 / 10 : ℝ) / (1 - q) * ((Λ / (A₁ : ℝ)) ^ η * Λ ^ H2α) * φ (m₁ : ℝ) =
          (2 / 3 : ℝ) * (3075 / 10 : ℝ) / (1 - q) * (Λ / (A₁ : ℝ)) ^ η * φ (m₁ : ℝ) * Λ ^ H2α by ring]
    have hinv_1mq : 1 / (1 - q) ≤ 1 / (1 - 96591 / 10 ^ 5 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hcoef_bd : (2 / 3 : ℝ) * (3075 / 10 : ℝ) / (1 - q) * (Λ / (A₁ : ℝ)) ^ η * (64 / 61 : ℝ) ≤ 6668 := by
      have h1 : (2 / 3 : ℝ) * (3075 / 10 : ℝ) / (1 - q) ≤ (2 / 3 : ℝ) * (3075 / 10 : ℝ) / (1 - 96591 / 10 ^ 5) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hinv_1mq) (by norm_num)
      have h2 := mul_le_mul h1 hΛA1_pow (Real.rpow_pos_of_pos (by positivity) _).le (by norm_num)
      have h3 := mul_le_mul_of_nonneg_right h2 (by norm_num : (0 : ℝ) ≤ 64 / 61)
      linarith [show (2 / 3 : ℝ) * (3075 / 10 : ℝ) / (1 - 96591 / 10 ^ 5 : ℝ) * (10566 / 10 ^ 4) * (64 / 61) ≤ 6668 by norm_num]
    have hφ_sub : (2 / 3 : ℝ) * (3075 / 10 : ℝ) / (1 - q) * (Λ / (A₁ : ℝ)) ^ η * φ (m₁ : ℝ) * Λ ^ H2α ≤
        ((2 / 3 : ℝ) * (3075 / 10 : ℝ) / (1 - q) * (Λ / (A₁ : ℝ)) ^ η * (64 / 61 : ℝ)) * Λ ^ H2α * Ψ Λ := by
      have hfac := mul_le_mul_of_nonneg_left hφ_Ψ (by positivity : (0 : ℝ) ≤ (2 / 3 : ℝ) * (3075 / 10 : ℝ) / (1 - q) * (Λ / (A₁ : ℝ)) ^ η)
      have hfac2 := mul_le_mul_of_nonneg_right hfac (Real.rpow_pos_of_pos hΛ_pos H2α).le
      linarith
    have hfin := mul_le_mul_of_nonneg_right hcoef_bd (mul_nonneg (Real.rpow_pos_of_pos hΛ_pos H2α).le hΨ_pos.le)
    linarith
  · -- Case `0 ≤ m₁ < 60`: uniform one-shot bound `S_odd ≤ 28`, `Λ < 2^{62}`, `Λ^η < 8.6`, `1/Ψ(Λ) < 10.4`
    have hm59 : m₁ ≤ 59 := by omega
    have hΛ_lt_62 : Λ + 4 < (2 : ℝ) ^ (62 : ℕ) := by
      have hA1 : (A₁ : ℝ) < (2 : ℝ) ^ (60 : ℕ) :=
        lt_of_lt_of_le hA1_lt_2m1 (pow_le_pow_right₀ (by norm_num) (by omega))
      have h4 : (4 : ℝ) < (2 : ℝ) ^ (60 : ℕ) :=
        lt_of_lt_of_le (by norm_num : (4 : ℝ) < (2 : ℝ) ^ (3 : ℕ))
          (pow_le_pow_right₀ (by norm_num) (by decide : 3 ≤ 60))
      have h62 : (2 : ℝ) ^ (62 : ℕ) = 4 * (2 : ℝ) ^ (60 : ℕ) := by
        rw [show (62 : ℕ) = 2 + 60 by rfl, pow_add]; norm_num
      linarith
    -- Uniform bound `∑_{k=1}^{Kmax} q_odd ≤ 28`:
    -- Split `shellBit A₁ k < 134` (at most 134 shells, each `≤ 1/6 + 1/(3 * 2^{m_k})`, total `≤ 134/6 + 2/3 = 23`)
    -- and `shellBit A₁ k ≥ 134` (`≤ 307.5 * φ(134) * 2^{-134 η} / (1 - q) < 5`)
    have hsum_28 : ∑ k ∈ Finset.Icc 1 Kmax, q_odd A₁ k S ≤ 28 := by
      set B_lo := (Finset.Icc 1 Kmax).filter (fun k => shellBit A₁ k < 134)
      set B_hi := (Finset.Icc 1 Kmax).filter (fun k => 134 ≤ shellBit A₁ k)
      have hdisj : Disjoint B_lo B_hi := by
        rw [Finset.disjoint_left]; intro k h1 h2; simp [B_lo, B_hi] at h1 h2; omega
      have hunion : Finset.Icc 1 Kmax = B_lo ∪ B_hi := by
        ext k; simp only [Finset.mem_union, B_lo, B_hi, Finset.mem_filter]
        exact ⟨fun hk => (lt_or_ge (shellBit A₁ k) 134).elim (fun h => Or.inl ⟨hk, h⟩) (fun h => Or.inr ⟨hk, h⟩),
               fun h => h.elim And.left And.left⟩
      rw [hunion, Finset.sum_union hdisj]
      -- Low part `≤ 23`
      have hlo_23 : ∑ k ∈ B_lo, q_odd A₁ k S ≤ 23 := by
        have hterm : ∀ k ∈ B_lo, q_odd A₁ k S ≤ 1 / 6 + (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ (shellBit A₁ k) := by
          intro k hk
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
          unfold q_odd; simp only [show k ≠ 0 by omega, ↓reduceIte]
          have he := e_odd_le_mod6 hS k hk1
          have h1 : 3 * e_odd A₁ k S ≤ shellLo A₁ k + 2 := by omega
          have h1R : 3 * (e_odd A₁ k S : ℝ) ≤ (shellLo A₁ k : ℝ) + 2 := by exact_mod_cast h1
          have hAk_pos : (0 : ℝ) < (shellLo A₁ k : ℝ) := by exact_mod_cast shellLo_pos A₁ k hA₁_pos
          have hAk_lo : (2 : ℝ) ^ shellBit A₁ k ≤ (shellLo A₁ k : ℝ) := by
            exact_mod_cast pow_two_shellBit_le A₁ k hA₁_pos
          have h2 : (e_odd A₁ k S : ℝ) / (2 * (shellLo A₁ k : ℝ)) ≤ 1 / 6 + 1 / (3 * (shellLo A₁ k : ℝ)) := by
            rw [div_le_iff₀ (by positivity)]
            have heq : (1 / 6 + 1 / (3 * (shellLo A₁ k : ℝ))) * (2 * (shellLo A₁ k : ℝ)) =
                ((shellLo A₁ k : ℝ) + 2) / 3 := by field_simp [hAk_pos.ne']; ring
            rw [heq]; linarith
          have h3 : 1 / (3 * (shellLo A₁ k : ℝ)) ≤ (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ shellBit A₁ k := by
            rw [one_div_pow, show (1 / 3 : ℝ) * (1 / (2 : ℝ) ^ shellBit A₁ k) = 1 / (3 * (2 : ℝ) ^ shellBit A₁ k) by ring]
            exact one_div_le_one_div_of_le (by positivity) (by linarith)
          linarith
        refine le_trans (Finset.sum_le_sum hterm) ?_
        -- `k ↦ shellBit A₁ k = m₁ + (k - 1)` is injective into `Finset.range 134`
        have hinj : Set.InjOn (fun k => shellBit A₁ k) B_lo := by
          intro k₁ hk₁ k₂ hk₂ hEq
          dsimp only at hEq
          have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₁).1).1
          have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₂).1).1
          rw [shellBit_eq_add A₁ k₁ hA₁_pos h1, shellBit_eq_add A₁ k₂ hA₁_pos h2] at hEq
          omega
        have hsub : B_lo.image (fun k => shellBit A₁ k) ⊆ Finset.range 134 := by
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
        rw [← Finset.sum_image (f := fun m => 1 / 6 + (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ m) hinj]
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hgeom : ((1 / 2 : ℝ) ^ 134 - 1) / (1 / 2 - 1) ≤ 2 := by
          rw [show ((1 / 2 : ℝ) ^ 134 - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ 134) by
            generalize (1 / 2 : ℝ) ^ 134 = t; ring]
          have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ 134 := by positivity
          generalize (1 / 2 : ℝ) ^ 134 = t at hp ⊢
          linarith only [hp]
        linarith
      -- High part `≤ 5`: `φ(134) ≤ 57/1000`, `2^{-134 η} ≤ 963/10^5`, `1/(1-q) ≤ 1/(1-0.96591)`
      have hhi_5 : ∑ k ∈ B_hi, q_odd A₁ k S ≤ 5 := by
        have hφ134 : φ (134 : ℝ) ≤ 57 / 1000 := by
          unfold φ
          have hlog138 : Real.logb 2 (138 : ℝ) ≤ 712 / 100 := by
            have hdecomp : (138 : ℝ) = (2 : ℝ) ^ (7 : ℕ) * (138 / 128 : ℝ) := by norm_num
            have hlog : Real.log (138 : ℝ) = 7 * Real.log 2 + Real.log (138 / 128 : ℝ) := by
              rw [hdecomp, Real.log_mul (by positivity) (by norm_num), Real.log_pow]; norm_num
            have hsub := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 138 / 128)
            unfold Real.logb
            rw [hlog, div_le_iff₀ (Real.log_pos (by norm_num))]
            have hl2 := log_two_bounds.1
            norm_num at hsub ⊢; linarith
          have h135_pow : (125 : ℝ) ≤ (135 : ℝ) ^ β_star := by
            have hlog135 : Real.log (135 : ℝ) ≤ 555 / 100 := by
              have hle : Real.log (135 : ℝ) ≤ Real.log ((2 : ℝ) ^ (8 : ℕ)) :=
                Real.log_le_log (by norm_num) (by norm_num)
              rw [Real.log_pow] at hle
              have hl2 := log_two_bounds.2; norm_num at hle ⊢; linarith
            have hfrac : (135 : ℝ) ^ ((1 : ℝ) - β_star) ≤ 108 / 100 := by
              rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 135), mul_comm]
              have harg : (1 - β_star) * Real.log (135 : ℝ) ≤ 766 / 10 ^ 4 := by
                unfold β_star; norm_num; linarith
              refine le_trans (Real.exp_le_exp.mpr harg) ?_
              have ht := (exp_tiny (y := (766 / 10 ^ 4 : ℝ)) (by rw [abs_of_pos (by norm_num)]; norm_num)).2
              rw [abs_of_pos (by norm_num : (0 : ℝ) < 766 / 10 ^ 4)] at ht
              norm_num at ht ⊢; linarith
            have hsplit : (135 : ℝ) = (135 : ℝ) ^ β_star * (135 : ℝ) ^ ((1 : ℝ) - β_star) := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 135)]; ring_nf
            have h1 := mul_le_mul_of_nonneg_left hfrac (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 135) β_star).le
            linarith
          have h138eq : (134 : ℝ) + 4 = 138 := by norm_num
          have h135eq : (134 : ℝ) + 1 = 135 := by norm_num
          rw [h138eq, h135eq, div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
          linarith [show (712 / 100 : ℝ) ≤ (57 / 1000 : ℝ) * 125 by norm_num]
        have hq134 : q ^ 134 ≤ 963 / 10 ^ 5 := by
          have hpow : q ^ 134 = (2 : ℝ) ^ (-134 * η) := by
            unfold q; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
          rw [hpow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          have harg : Real.log 2 * (-134 * η) ≤ -(6 * Real.log 2) - 489 / 1000 := by
            have hl2 := log_two_bounds.1; have hη := η_bounds.1
            norm_num at hl2 hη ⊢; nlinarith only [hl2, hη]
          refine le_trans (Real.exp_le_exp.mpr harg) ?_
          rw [Real.exp_sub, Real.exp_neg]
          have he6 : Real.exp (6 * Real.log 2) = 64 := by
            rw [show (6 : ℝ) * Real.log 2 = Real.log 2 * ((6 : ℕ) : ℝ) by push_cast; ring,
                ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]; norm_num
          rw [he6]
          have hexp_ge : (1624 / 1000 : ℝ) ≤ Real.exp (489 / 1000 : ℝ) := by
            have hsp : (489 / 1000 : ℝ) = (1 / 4 : ℝ) + (239 / 1000 : ℝ) := by norm_num
            rw [hsp, Real.exp_add]
            have h1 := (exp_tiny (y := (1 / 4 : ℝ)) (by rw [abs_of_pos (by norm_num)]; norm_num)).1
            rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at h1
            have h2 := (exp_tiny (y := (239 / 1000 : ℝ)) (by rw [abs_of_pos (by norm_num)]; norm_num)).1
            rw [abs_of_pos (by norm_num : (0 : ℝ) < 239 / 1000)] at h2
            have he1 : (1283 / 1000 : ℝ) ≤ Real.exp (1 / 4 : ℝ) := by norm_num at h1 ⊢; linarith
            have he2 : (1269 / 1000 : ℝ) ≤ Real.exp (239 / 1000 : ℝ) := by norm_num at h2 ⊢; linarith
            have hp := mul_le_mul he1 he2 (by norm_num) (Real.exp_pos _).le
            linarith [show (1624 / 1000 : ℝ) ≤ (1283 / 1000 : ℝ) * (1269 / 1000 : ℝ) by norm_num]
          have hinv : (Real.exp (489 / 1000 : ℝ))⁻¹ ≤ (1624 / 1000 : ℝ)⁻¹ :=
            inv_anti₀ (by norm_num) hexp_ge
          rw [div_eq_mul_inv]
          have hmul := mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ (64 : ℝ)⁻¹)
          linarith [show (64 : ℝ)⁻¹ * (1624 / 1000 : ℝ)⁻¹ ≤ 963 / 10 ^ 5 by norm_num]
        have hterm : ∀ k ∈ B_hi, q_odd A₁ k S ≤ ((3075 / 10 : ℝ) * φ (134 : ℝ)) * q ^ (shellBit A₁ k) := by
          intro k hk
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
          have hge134 : 134 ≤ shellBit A₁ k := (Finset.mem_filter.mp hk).2
          have h1 := hodd_all k hk1
          have hφ_le : φ (shellBit A₁ k : ℝ) ≤ φ (134 : ℝ) :=
            strictAntiOn_φ.antitoneOn (Set.mem_Ici.mpr (by norm_num))
              (Set.mem_Ici.mpr (Nat.cast_nonneg _)) (by exact_mod_cast hge134)
          have hAk_le : (shellLo A₁ k : ℝ) ^ (-η) ≤ q ^ (shellBit A₁ k) := by
            have hAk_ge : (2 : ℝ) ^ (shellBit A₁ k) ≤ (shellLo A₁ k : ℝ) := by
              exact_mod_cast pow_two_shellBit_le A₁ k hA₁_pos
            have hq_eq : q ^ (shellBit A₁ k) = ((2 : ℝ) ^ (shellBit A₁ k)) ^ (-η) := by
              unfold q; rw [← Real.rpow_natCast, ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
            rw [hq_eq, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
            exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) η)
              (Real.rpow_le_rpow (by positivity) hAk_ge η_pos.le)
          have h2 := mul_le_mul_of_nonneg_left hφ_le (by norm_num : (0 : ℝ) ≤ 3075 / 10)
          have h3 := mul_le_mul h2 hAk_le (Real.rpow_pos_of_pos (by exact_mod_cast shellLo_pos A₁ k hA₁_pos) _).le
            (mul_nonneg (by norm_num) (φ_pos (by norm_num)).le)
          linarith
        refine le_trans (Finset.sum_le_sum hterm) ?_
        rw [← Finset.mul_sum]
        have hinj : Set.InjOn (fun k => shellBit A₁ k) B_hi := by
          intro k₁ hk₁ k₂ hk₂ hEq
          dsimp only at hEq
          have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₁).1).1
          have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₂).1).1
          rw [shellBit_eq_add A₁ k₁ hA₁_pos h1, shellBit_eq_add A₁ k₂ hA₁_pos h2] at hEq; omega
        set Mtop := m₁ + Kmax + 135
        have hsub : B_hi.image (fun k => shellBit A₁ k) ⊆ Finset.Ico 134 Mtop := by
          intro m hm; rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
          have hge134 := (Finset.mem_filter.mp hk).2
          have hk_le := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
          have hk1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
          rw [shellBit_eq_add A₁ k hA₁_pos hk1]
          exact Finset.mem_Ico.mpr ⟨by rw [← shellBit_eq_add A₁ k hA₁_pos hk1]; exact hge134, by omega⟩
        rw [← Finset.sum_image (f := fun m => q ^ m) hinj]
        have hsum_le : ∑ m ∈ B_hi.image (fun k => shellBit A₁ k), q ^ m ≤ ∑ m ∈ Finset.Ico 134 Mtop, q ^ m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => pow_nonneg hq_pos.le m)
        have hgeom : ∑ m ∈ Finset.Ico 134 Mtop, q ^ m ≤ q ^ 134 / (1 - q) := by
          have hre : ∑ m ∈ Finset.Ico 134 Mtop, q ^ m = q ^ 134 * ∑ i ∈ Finset.range (Mtop - 134), q ^ i := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun m _ => m - 134)
              (fun m hm => Finset.mem_range.mpr (by dsimp only; have := Finset.mem_Ico.mp hm; omega))
              (fun m₁ h₁ m₂ h₂ hEq => by dsimp only at hEq; have := Finset.mem_Ico.mp h₁; have := Finset.mem_Ico.mp h₂; omega)
              (fun i hi => ⟨134 + i, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩, by dsimp only; omega⟩)
              (fun m hm => by dsimp only; have := Finset.mem_Ico.mp hm; rw [← pow_add, show 134 + (m - 134) = m by omega])
          have hq_ne1 : q ≠ 1 := ne_of_lt (lt_of_le_of_lt hq_hi (by norm_num))
          rw [hre, geom_sum_eq hq_ne1]
          have : (q ^ (Mtop - 134) - 1) / (q - 1) = (1 - q ^ (Mtop - 134)) / (1 - q) := by
            field_simp [h1mq_pos.ne', sub_ne_zero.mpr hq_ne1]; ring
          rw [this]
          have h1 : (1 - q ^ (Mtop - 134)) / (1 - q) ≤ 1 / (1 - q) :=
            div_le_div_of_nonneg_right (by linarith [pow_nonneg hq_pos.le (Mtop - 134)]) h1mq_pos.le
          have := mul_le_mul_of_nonneg_left h1 (pow_nonneg hq_pos.le 134)
          linarith [show q ^ 134 * (1 / (1 - q)) = q ^ 134 / (1 - q) by ring]
        have hfrac : q ^ 134 / (1 - q) ≤ (963 / 10 ^ 5 : ℝ) / (1 - 96591 / 10 ^ 5) :=
          div_le_div₀ (by norm_num) hq134 (by norm_num) (by linarith)
        have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hφ134 (by norm_num : (0 : ℝ) ≤ 3075 / 10))
          (le_trans hsum_le (le_trans hgeom hfrac)) (Finset.sum_nonneg fun _ _ => pow_nonneg hq_pos.le _) (by norm_num)
        linarith [show (3075 / 10 : ℝ) * (57 / 1000 : ℝ) * ((963 / 10 ^ 5 : ℝ) / (1 - 96591 / 10 ^ 5)) ≤ 5 by norm_num]
      linarith
    -- Now `Λ^η ≤ 8.6` and `1 / Ψ(Λ) ≤ 31 / 3 < 10.4` since `Λ + 4 < 2^{62}`
    have hΛ_η : Λ ^ η ≤ 86 / 10 := by
      have hΛ_lt : Λ ≤ (2 : ℝ) ^ (62 : ℕ) := by linarith
      refine le_trans (Real.rpow_le_rpow hΛ_pos.le hΛ_lt η_pos.le) ?_
      rw [← Real.rpow_natCast (2 : ℝ) 62, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      push_cast
      have hsplit : (62 : ℝ) * η = 3 + (62 * η - 3) := by ring
      rw [hsplit, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          show (2 : ℝ) ^ (3 : ℝ) = 8 by
            rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num,
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have harg : Real.log 2 * (62 * η - 3) ≤ 713 / 10 ^ 4 := by
        have hη := η_bounds.2; have hl2 := log_two_bounds.2
        have hηlo := η_bounds.1
        norm_num at hη hηlo hl2 ⊢; nlinarith only [hη, hηlo, hl2]
      refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by norm_num)) ?_
      have ht := (exp_tiny (y := (713 / 10 ^ 4 : ℝ)) (by rw [abs_of_pos (by norm_num)]; norm_num)).2
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 713 / 10 ^ 4)] at ht
      norm_num at ht ⊢; linarith
    have hΨ_ge : (3 : ℝ) / 31 ≤ Ψ Λ := by
      have hlog_lt62 : Real.logb 2 (Λ + 4) < 62 := by
        have := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by linarith) hΛ_lt_62
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
        norm_num at this; exact this
      have hanti := strictAntiOn_ψ (Set.mem_Ioi.mpr hlogΛ_pos) (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 62)) hlog_lt62
      refine le_trans ?_ hanti.le
      unfold ψ
      have hnum : (6 : ℝ) ≤ Real.logb 2 ((62 : ℝ) + 4) := by
        have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity)
          (show (2 : ℝ) ^ (6 : ℕ) ≤ 62 + 4 by norm_num)
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
        norm_num at this; rw [show (62 : ℝ) + 4 = 66 by norm_num]; exact this
      have hden : (62 : ℝ) ^ β_star ≤ 62 := by
        calc (62 : ℝ) ^ β_star ≤ (62 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by unfold β_star; norm_num)
          _ = 62 := Real.rpow_one _
      have h1 : (6 : ℝ) / 62 ≤ 6 / (62 : ℝ) ^ β_star :=
        div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _) hden
      have h2 : (6 : ℝ) / (62 : ℝ) ^ β_star ≤ Real.logb 2 ((62 : ℝ) + 4) / (62 : ℝ) ^ β_star :=
        div_le_div_of_nonneg_right hnum (Real.rpow_pos_of_pos (by norm_num) _).le
      linarith
    have hΛ_split : Λ = Λ ^ η * Λ ^ H2α := by
      rw [← Real.rpow_add hΛ_pos, show η + H2α = 1 by unfold η; ring, Real.rpow_one]
    have hK_le : (K_collatz N r : ℝ) ≤ (2 / 3 : ℝ) * 28 * (86 / 10 : ℝ) * Λ ^ H2α := by
      have h1 := mul_le_mul_of_nonneg_left hsum_28 (by positivity : (0 : ℝ) ≤ (2 / 3 : ℝ) * Λ)
      have h2 : (2 / 3 : ℝ) * Λ * 28 = (2 / 3 : ℝ) * 28 * Λ ^ η * Λ ^ H2α := by
        conv_lhs => rw [hΛ_split]
        ring
      have h3 : (2 / 3 : ℝ) * 28 * Λ ^ η * Λ ^ H2α ≤ (2 / 3 : ℝ) * 28 * (86 / 10 : ℝ) * Λ ^ H2α :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΛ_η (by norm_num))
          (Real.rpow_pos_of_pos hΛ_pos _).le
      linarith
    have hfin : (2 / 3 : ℝ) * 28 * (86 / 10 : ℝ) * Λ ^ H2α ≤ 6668 * Λ ^ H2α * Ψ Λ := by
      have h1 : (2 / 3 : ℝ) * 28 * (86 / 10 : ℝ) ≤ 6668 * ((3 : ℝ) / 31) := by norm_num
      have h2 : 6668 * ((3 : ℝ) / 31) ≤ 6668 * Ψ Λ := mul_le_mul_of_nonneg_left hΨ_ge (by norm_num)
      have h3 := mul_le_mul_of_nonneg_right (le_trans h1 h2) (Real.rpow_pos_of_pos hΛ_pos H2α).le
      linarith
    linarith

/-- Theorem 1.3(i) (`thm:cycles`(i)): `(N, r)`-independent ceiling (`6677.5203`) and pure-power
ceiling (`43250.64`) for every `N > r ≥ 2` with `D = 2^N - 3^r > 0`. -/
theorem theorem_1_3_i (N r : ℕ) (hr : 2 ≤ r) (hN : r < N)
    (hD : (3 : ℤ) ^ r < (2 : ℤ) ^ N) :
    let Λ : ℝ := (2 : ℝ) ^ N / ((2 : ℝ) ^ N - (3 : ℝ) ^ r)
    (K_collatz N r : ℝ) ≤ (66775203 / 10 ^ 4 : ℝ) * Λ ^ H2α * Ψ Λ ∧
    (K_collatz N r : ℝ) ≤ (4325064 / 10 ^ 2 : ℝ) * Λ ^ H2α / (Real.logb 2 (Λ + 4)) ^ β_pure := by
  intro Λ
  have hD_pos : (0 : ℝ) < (2 : ℝ) ^ N - (3 : ℝ) ^ r := by
    have : ((3 : ℤ) ^ r : ℝ) < ((2 : ℤ) ^ N : ℝ) := by exact_mod_cast hD
    push_cast at this; linarith
  have hΛ_gt1 : 1 < Λ := by
    dsimp only [Λ]; rw [one_lt_div hD_pos]; linarith [show (0 : ℝ) < (3 : ℝ) ^ r by positivity]
  have hlogΛ_ge2 : 2 ≤ Real.logb 2 (Λ + 4) := by
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity)
      (show (2 : ℝ) ^ (2 : ℕ) ≤ Λ + 4 by norm_num; linarith)
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
  have h6668 := cycle_counting_6668 N r hr hN hD
  have hΛpow_pos : 0 < Λ ^ H2α := Real.rpow_pos_of_pos (by linarith) _
  have hΨ_pos : 0 < Ψ Λ := ψ_pos (by linarith)
  constructor
  · linarith [mul_le_mul_of_nonneg_right (by norm_num : (6668 : ℝ) ≤ 66775203 / 10 ^ 4)
      (mul_nonneg hΛpow_pos.le hΨ_pos.le)]
  · -- Pure-power bound via `logb2_add4_div_rpow_le` at `ε = β_* - 0.90 = 0.0862`
    set u := Real.logb 2 (Λ + 4)
    have hu1 : 1 ≤ u := by linarith
    set ε : ℝ := β_star - β_pure
    have hε_eq : ε = 862 / 10 ^ 4 := by unfold ε β_star β_pure; norm_num
    have hε_pos : 0 < ε := by rw [hε_eq]; norm_num
    have hrat := logb2_add4_div_rpow_le hε_pos hu1
    have h95_pow : (9 / 5 : ℝ) ^ ε ≤ 1052 / 10 ^ 3 := by
      have h58 : (9 / 5 : ℝ) ^ (5 : ℕ) ≤ (1052 / 10 ^ 3 : ℝ) ^ (58 : ℕ) := by
        have h10 : (16601 / 10 ^ 4 : ℝ) ≤ (1052 / 10 ^ 3 : ℝ) ^ (10 : ℕ) := by norm_num
        have h50 : (16601 / 10 ^ 4 : ℝ) ^ 5 ≤ (1052 / 10 ^ 3 : ℝ) ^ (50 : ℕ) := by
          have : (1052 / 10 ^ 3 : ℝ) ^ (50 : ℕ) = ((1052 / 10 ^ 3 : ℝ) ^ (10 : ℕ)) ^ 5 := by rw [← pow_mul]
          rw [this]; exact pow_le_pow_left₀ (by norm_num) h10 5
        have h8 : (15000 / 10 ^ 4 : ℝ) ≤ (1052 / 10 ^ 3 : ℝ) ^ (8 : ℕ) := by norm_num
        have h58eq : (1052 / 10 ^ 3 : ℝ) ^ (58 : ℕ) =
            (1052 / 10 ^ 3 : ℝ) ^ (50 : ℕ) * (1052 / 10 ^ 3 : ℝ) ^ (8 : ℕ) := by rw [← pow_add]
        rw [h58eq]
        have hprod := mul_le_mul h50 h8 (by norm_num) (by positivity)
        exact le_trans (by norm_num) hprod
      have h1 : (9 / 5 : ℝ) ^ ε ≤ (9 / 5 : ℝ) ^ ((5 : ℝ) / 58) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [hε_eq]; norm_num)
      have h2 := Real.rpow_le_rpow (by positivity) h58 (by norm_num : (0 : ℝ) ≤ 1 / 58)
      rw [← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)] at h2
      norm_num at h2; exact le_trans h1 (le_trans h2 (by norm_num))
    have hlog9 : Real.logb 2 9 ≤ 4 := by
      have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num)
        (show (9 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) by norm_num)
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
    have hM_le : max (Real.logb 2 9) ((9 / 5 : ℝ) ^ ε / (Real.exp 1 * ε * Real.log 2)) ≤
        64774 / 10 ^ 4 := by
      refine max_le (by linarith) ?_
      have he := Real.exp_one_gt_d9; have hl2 := log_two_bounds.1
      rw [div_le_iff₀ (by positivity), hε_eq]
      rw [hε_eq] at h95_pow
      norm_num at h95_pow hl2 ⊢
      nlinarith
    have hΨ_pure : Ψ Λ ≤ (64774 / 10 ^ 4 : ℝ) / u ^ β_pure := by
      unfold Ψ ψ
      have hsplit : u ^ β_star = u ^ ε * u ^ β_pure := by
        rw [← Real.rpow_add (by linarith)]; congr 1; unfold ε; ring
      rw [hsplit, ← div_div]
      exact div_le_div_of_nonneg_right (le_trans hrat hM_le) (Real.rpow_pos_of_pos (by linarith) _).le
    calc
      (K_collatz N r : ℝ) ≤ 6668 * Λ ^ H2α * Ψ Λ := h6668
      _ ≤ 6668 * Λ ^ H2α * ((64774 / 10 ^ 4 : ℝ) / u ^ β_pure) :=
            mul_le_mul_of_nonneg_left hΨ_pure (by positivity)
      _ = (6668 * (64774 / 10 ^ 4 : ℝ)) * Λ ^ H2α / u ^ β_pure := by ring
      _ ≤ (4325064 / 10 ^ 2 : ℝ) * Λ ^ H2α / u ^ β_pure := by
            apply div_le_div_of_nonneg_right _ (Real.rpow_pos_of_pos (by linarith) _).le
            nlinarith [show (6668 : ℝ) * (64774 / 10 ^ 4 : ℝ) ≤ 4325064 / 10 ^ 2 by norm_num]

/-! ### Part 4: Theorem 1.3(ii) — Sub-Linear Density (`D ≥ N^{0.55}` and `D ≥ N^{0.56}`) -/

/-- Robbins binomial lower bound (eq. (6.3)): for `1/2 ≤ r/N < α`, `r ≥ 2`, `N - r ≥ 2`,
`choose N r > (7 / 10) * 2^{H_2(α) N} / √N`. -/
theorem binom_critical_lower_bound {N r : ℕ} (hr : 2 ≤ r) (hNr : 2 ≤ N - r)
    (hlo : (1 / 2 : ℝ) ≤ (r : ℝ) / (N : ℝ)) (hhi : (r : ℝ) / (N : ℝ) < α) :
    (7 / 10 : ℝ) * (2 : ℝ) ^ (H2α * (N : ℝ)) / Real.sqrt (N : ℝ) < (Nat.choose N r : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hrob := (robbins_choose_bounds N r (by omega) (by omega)).1
  set p := (r : ℝ) / (N : ℝ)
  have hp_mem : p ∈ Set.Ico (1 / 2 : ℝ) 1 := ⟨hlo, lt_trans hhi α_lt_one⟩
  have hα_mem : α ∈ Set.Ico (1 / 2 : ℝ) 1 := ⟨by linarith [α_bounds.1], α_lt_one⟩
  have hH2_gt : H2α < H2 p := strictAntiOn_H2_half_one hp_mem hα_mem hhi
  have hpow_ge : (2 : ℝ) ^ (H2α * (N : ℝ)) ≤ (2 : ℝ) ^ (H2 p * (N : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have hp1p : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hexp_ge : Real.exp (-1 / 12 : ℝ) ≤
      Real.exp (1 / (12 * (N : ℝ) + 1) - 1 / (12 * (r : ℝ)) - 1 / (12 * ((N - r : ℕ) : ℝ))) := by
    apply Real.exp_le_exp.mpr
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hNr2 : (2 : ℝ) ≤ ((N - r : ℕ) : ℝ) := by exact_mod_cast hNr
    have h1 : 1 / (12 * (r : ℝ)) ≤ 1 / 24 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h2 : 1 / (12 * ((N - r : ℕ) : ℝ)) ≤ 1 / 24 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h3 : (0 : ℝ) ≤ 1 / (12 * (N : ℝ) + 1) := by positivity
    linarith
  have hexp_num : (92 / 100 : ℝ) ≤ Real.exp (-1 / 12 : ℝ) := by
    have ht := (exp_tiny (y := (-1 / 12 : ℝ)) (by rw [abs_of_neg (by norm_num)]; norm_num)).1
    rw [abs_of_neg (by norm_num : (-1 / 12 : ℝ) < 0)] at ht
    norm_num at ht ⊢; linarith
  have hsq_le : Real.sqrt (2 * Real.pi * (N : ℝ) * p * (1 - p)) ≤
      (1254 / 1000 : ℝ) * Real.sqrt (N : ℝ) := by
    have hpi : Real.pi < 3142 / 1000 := lt_trans Real.pi_lt_d4 (by norm_num)
    have hprod : 2 * Real.pi * (N : ℝ) * p * (1 - p) ≤ (1254 / 1000 : ℝ) ^ 2 * (N : ℝ) := by
      have h1 : 2 * Real.pi * (N : ℝ) * (p * (1 - p)) ≤ 2 * (3142 / 1000 : ℝ) * (N : ℝ) * (1 / 4) := by
        have ha : 2 * Real.pi * (N : ℝ) ≤ 2 * (3142 / 1000 : ℝ) * (N : ℝ) := by nlinarith
        have hp_pos : 0 < p * (1 - p) := mul_pos (by linarith) (by linarith [α_lt_one])
        exact mul_le_mul ha hp1p hp_pos.le (by positivity)
      linarith [show 2 * (3142 / 1000 : ℝ) * (1 / 4) ≤ (1254 / 1000 : ℝ) ^ 2 by norm_num]
    calc
      Real.sqrt (2 * Real.pi * (N : ℝ) * p * (1 - p))
          ≤ Real.sqrt ((1254 / 1000 : ℝ) ^ 2 * (N : ℝ)) := Real.sqrt_le_sqrt hprod
      _ = (1254 / 1000 : ℝ) * Real.sqrt (N : ℝ) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hdiv_gt : (7 / 10 : ℝ) / Real.sqrt (N : ℝ) <
      Real.exp (1 / (12 * (N : ℝ) + 1) - 1 / (12 * (r : ℝ)) - 1 / (12 * ((N - r : ℕ) : ℝ))) /
        Real.sqrt (2 * Real.pi * (N : ℝ) * p * (1 - p)) := by
    have hsq_pos : 0 < Real.sqrt (2 * Real.pi * (N : ℝ) * p * (1 - p)) := by
      have hpi := Real.pi_pos
      have hp0 : 0 < p := by linarith only [hlo]
      have h1mp0 : 0 < 1 - p := by linarith only [hhi, α_lt_one]
      exact Real.sqrt_pos.mpr (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hpi) hNpos) hp0) h1mp0)
    have h1 : (92 / 100 : ℝ) / ((1254 / 1000 : ℝ) * Real.sqrt (N : ℝ)) ≤
        Real.exp (1 / (12 * (N : ℝ) + 1) - 1 / (12 * (r : ℝ)) - 1 / (12 * ((N - r : ℕ) : ℝ))) /
          Real.sqrt (2 * Real.pi * (N : ℝ) * p * (1 - p)) :=
      div_le_div₀ (by positivity) (le_trans hexp_num hexp_ge) hsq_pos hsq_le
    have h2 : (7 / 10 : ℝ) / Real.sqrt (N : ℝ) < (92 / 100 : ℝ) / ((1254 / 1000 : ℝ) * Real.sqrt (N : ℝ)) := by
      rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr hNpos) (by positivity)]
      nlinarith [Real.sqrt_pos.mpr hNpos]
    exact lt_of_lt_of_le h2 h1
  have hmul := mul_lt_mul_of_pos_right hdiv_gt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (H2α * (N : ℝ)))
  have hmul2 := mul_le_mul_of_nonneg_left hpow_ge
    (div_nonneg (Real.exp_pos (1 / (12 * (N : ℝ) + 1) - 1 / (12 * (r : ℝ)) - 1 / (12 * ((N - r : ℕ) : ℝ)))).le
      (Real.sqrt_nonneg (2 * Real.pi * (N : ℝ) * p * (1 - p))))
  linarith [show (7 / 10 : ℝ) / Real.sqrt (N : ℝ) * (2 : ℝ) ^ (H2α * (N : ℝ)) =
      (7 / 10 : ℝ) * (2 : ℝ) ^ (H2α * (N : ℝ)) / Real.sqrt (N : ℝ) by ring]

set_option maxHeartbeats 800000 in
/-- Theorem 1.3(ii) (`thm:cycles`(ii)): Unconditional polynomial-`D` sub-linear density bound
`K(N, r) N / choose N r ≤ 18897.01 log_2(N + 8) / N^{γ_D}` for BOTH `(θ_D = 0.55, γ_D = 0.008675)`
and `(θ_D = 0.56, γ_D = 0.018175)` (zero linear forms in logarithms!), plus non-primitive `o(choose N r)`. -/
theorem theorem_1_3_ii (N r : ℕ) (hr : 2 ≤ r) (hN : r < N)
    (hD : (3 : ℤ) ^ r < (2 : ℤ) ^ N) :
    let D : ℝ := (2 : ℝ) ^ N - (3 : ℝ) ^ r
    ((N : ℝ) ^ (55 / 100 : ℝ) ≤ D →
      (K_collatz N r : ℝ) * (N : ℝ) / (Nat.choose N r : ℝ) ≤
        (1889701 / 10 ^ 2 : ℝ) * Real.logb 2 ((N : ℝ) + 8) / (N : ℝ) ^ (8675 / 10 ^ 6 : ℝ)) ∧
    ((N : ℝ) ^ (56 / 100 : ℝ) ≤ D →
      (K_collatz N r : ℝ) * (N : ℝ) / (Nat.choose N r : ℝ) ≤
        (1889701 / 10 ^ 2 : ℝ) * Real.logb 2 ((N : ℝ) + 8) / (N : ℝ) ^ (18175 / 10 ^ 6 : ℝ)) ∧
    ((1 / 2 : ℝ) ≤ (r : ℝ) / (N : ℝ) →
      (((Wnr N r).card - (PrimWnr N r).card : ℕ) : ℝ) / (Nat.choose N r : ℝ) ≤
        (10 / 7 : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 2) * (2 : ℝ) ^ (-(H2α - 1 / 2) * (N : ℝ))) := by
  intro D
  have hD_pos : 0 < D := by
    have : ((3 : ℤ) ^ r : ℝ) < ((2 : ℤ) ^ N : ℝ) := by exact_mod_cast hD
    dsimp only [D]; push_cast at this; linarith
  have hN4 : 4 ≤ N := by
    have h9 : (9 : ℤ) ≤ (3 : ℤ) ^ r := by
      calc (9 : ℤ) = (3 : ℤ) ^ 2 := by norm_num
        _ ≤ (3 : ℤ) ^ r := pow_le_pow_right₀ (by norm_num) hr
    have hlt : (9 : ℤ) < (2 : ℤ) ^ N := lt_of_le_of_lt h9 hD
    by_contra hlt4
    have hN3 : N ≤ 3 := by omega
    have : (2 : ℤ) ^ N ≤ 8 := le_trans (pow_le_pow_right₀ (by norm_num) hN3) (by norm_num)
    omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  -- `r / N < α` and `N - r ≥ 2`
  have hrN_lt_α : (r : ℝ) / (N : ℝ) < α := by
    have h3lt2 : (3 : ℝ) ^ r < (2 : ℝ) ^ N := by
      have hZ : ((3 : ℤ) ^ r : ℝ) < ((2 : ℤ) ^ N : ℝ) := by exact_mod_cast hD
      push_cast at hZ
      exact hZ
    have hlog := Real.log_lt_log (by positivity : (0 : ℝ) < (3 : ℝ) ^ r) h3lt2
    rw [Real.log_pow, Real.log_pow] at hlog
    unfold α
    rw [div_lt_div_iff₀ hNpos (Real.log_pos (by norm_num))]
    linarith
  have hNr2 : 2 ≤ N - r := by
    have h1 : (r : ℝ) < (64 / 100 : ℝ) * (N : ℝ) := by
      have hα64 : α < 64 / 100 := lt_trans α_bounds.2 (by norm_num)
      exact (div_lt_iff₀ hNpos).mp (lt_trans hrN_lt_α hα64)
    have hN4R : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
    have h2 : (r : ℝ) + 1 < (N : ℝ) := by linarith
    have hZ : r + 1 < N := by exact_mod_cast h2
    omega
  -- Unified density proof for any `(θ_D, γ_D)` with `γ_D ≤ θ_D * H2α - (3/2 - β_*)` and `γ_D ≤ 0.0182`
  have hdensity_gen : ∀ (θ_D γ_D : ℝ),
      0 < γ_D → γ_D ≤ 182 / 10 ^ 4 → γ_D ≤ θ_D * H2α - (3 / 2 - β_star) →
      (N : ℝ) ^ θ_D ≤ D →
      (K_collatz N r : ℝ) * (N : ℝ) / (Nat.choose N r : ℝ) ≤
        (1889701 / 10 ^ 2 : ℝ) * Real.logb 2 ((N : ℝ) + 8) / (N : ℝ) ^ γ_D := by
    intro θ_D γ_D hγ_pos hγ_hi hγ_exp hD_lb
    by_cases hK0 : K_collatz N r = 0
    · rw [hK0, Nat.cast_zero, zero_mul, zero_div]
      have hlog : 0 < Real.logb 2 ((N : ℝ) + 8) := Real.logb_pos (by norm_num) (by linarith)
      positivity
    -- Since `K_collatz N r ≥ 1`, pick a primitive cycle to deduce `1/2 ≤ r/N`
    have hfin := finite_primitiveCycles N r (by omega) hN hD
    have hCne : hfin.toFinset.Nonempty := by
      apply Finset.card_pos.mp
      unfold K_collatz K_d at hK0
      rw [Set.ncard_eq_toFinset_card _ hfin] at hK0
      omega
    rcases hCne with ⟨Γ, hΓC⟩
    have hP := (Set.Finite.mem_toFinset hfin).mp hΓC
    have hrN_ge_half : (1 / 2 : ℝ) ≤ (r : ℝ) / (N : ℝ) := by
      have hprod := cycle_product_identity (by omega) (by omega) hP
      have hle43 : (2 : ℝ) ^ N / (3 : ℝ) ^ r ≤ (4 / 3 : ℝ) ^ r := by
        rw [← hprod]
        have hcard_odd := (primitiveCycle_props (by omega) (by omega) hP).2.2.2.2.1
        have hfac : ∀ y ∈ Γ.filter (fun x => x % 2 = 1), 1 + 1 / (3 * (y : ℝ)) ≤ 4 / 3 := by
          intro y hy
          have hy1 : (1 : ℝ) ≤ (y : ℝ) := by
            rcases hP with ⟨_, _, _, _, _, _, hp⟩
            exact_mod_cast hp y (Finset.mem_filter.mp hy).1
          have : 1 / (3 * (y : ℝ)) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith
        calc
          ∏ y ∈ Γ.filter (fun x => x % 2 = 1), (1 + 1 / (3 * (y : ℝ)))
              ≤ ∏ _y ∈ Γ.filter (fun x => x % 2 = 1), (4 / 3 : ℝ) :=
                Finset.prod_le_prod (fun y hy => by
                  rcases hP with ⟨_, _, _, _, _, _, hp⟩
                  have : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hp y (Finset.mem_filter.mp hy).1
                  positivity) hfac
          _ = (4 / 3 : ℝ) ^ r := by rw [Finset.prod_const, hcard_odd]
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)] at hle43
      have h2le4 : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (2 * r) := by
        have h4 : (4 : ℝ) ^ r = (2 : ℝ) ^ (2 * r) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul]
        have h3p : (0 : ℝ) < (3 : ℝ) ^ r := by positivity
        rw [h4] at hle43
        exact le_of_mul_le_mul_right hle43 h3p
      have hN2r : N ≤ 2 * r := by
        by_contra hlt
        have : (2 : ℝ) ^ (2 * r) < (2 : ℝ) ^ N := pow_lt_pow_right₀ (by norm_num) (by omega)
        linarith
      rw [le_div_iff₀ hNpos]
      have hN2rR : (N : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hN2r
      linarith
    -- Master inequality (6.4): `K N / choose N r ≤ (10/7) * 6668 * N^{3/2} * Ψ(Λ) / D^{H2α}`
    set Λ : ℝ := (2 : ℝ) ^ N / D
    have hΛ_gt1 : 1 < Λ := by
      dsimp only [Λ, D]
      rw [one_lt_div (by dsimp only [D] at hD_pos; exact hD_pos)]
      linarith [show (0 : ℝ) < (3 : ℝ) ^ r by positivity]
    have hK6668 := cycle_counting_6668 N r hr hN hD
    have hbin := binom_critical_lower_bound hr hNr2 hrN_ge_half hrN_lt_α
    have hch_pos : (0 : ℝ) < (Nat.choose N r : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : r ≤ N)
    have hmaster : (K_collatz N r : ℝ) * (N : ℝ) / (Nat.choose N r : ℝ) ≤
        (10 / 7 : ℝ) * 6668 * (N : ℝ) ^ ((3 : ℝ) / 2) * Ψ Λ / D ^ H2α := by
      have hΛ_pow : Λ ^ H2α = (2 : ℝ) ^ (H2α * (N : ℝ)) / D ^ H2α := by
        dsimp only [Λ]
        rw [Real.div_rpow (by positivity) hD_pos.le, ← Real.rpow_natCast (2 : ℝ) N,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
      have hN32 : (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hNpos.le (by norm_num)]; congr 1; norm_num
      have hnum : (K_collatz N r : ℝ) * (N : ℝ) ≤
          6668 * ((2 : ℝ) ^ (H2α * (N : ℝ)) / D ^ H2α) * Ψ Λ * (N : ℝ) := by
        rw [← hΛ_pow]; exact mul_le_mul_of_nonneg_right hK6668 hNpos.le
      have hΨ_pos : 0 < Ψ Λ := ψ_pos (Real.logb_pos (by norm_num) (by linarith : (1 : ℝ) < Λ + 4))
      have h1 := div_le_div₀ (by positivity) hnum (by positivity) hbin.le
      refine le_trans h1 ?_
      have h2p : (2 : ℝ) ^ (H2α * (N : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      have hDp : D ^ H2α ≠ 0 := (Real.rpow_pos_of_pos hD_pos _).ne'
      have hsqp : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
      have heq : 6668 * ((2 : ℝ) ^ (H2α * (N : ℝ)) / D ^ H2α) * Ψ Λ * (N : ℝ) /
          ((7 / 10 : ℝ) * (2 : ℝ) ^ (H2α * (N : ℝ)) / Real.sqrt (N : ℝ)) =
          (10 / 7 : ℝ) * 6668 * ((N : ℝ) * Real.sqrt (N : ℝ)) * Ψ Λ / D ^ H2α := by
        field_simp [h2p, hDp, hsqp]; ring
      rw [heq, hN32]
    -- Split Regime A (`D ≤ 2^{N/2}`) vs Regime B (`D > 2^{N/2}`)
    by_cases hRegA : D ≤ (2 : ℝ) ^ ((N : ℝ) / 2)
    · -- Regime A: `Λ ≥ 2^{N/2}`, `Ψ(Λ) < ψ(N/2) ≤ 2^{β_*} log_2(N + 8) / N^{β_*}`
      have hΛ_ge : (2 : ℝ) ^ ((N : ℝ) / 2) ≤ Λ := by
        dsimp only [Λ]; rw [le_div_iff₀ hD_pos]
        have hsq : (2 : ℝ) ^ ((N : ℝ) / 2) * (2 : ℝ) ^ ((N : ℝ) / 2) = (2 : ℝ) ^ N := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_halves, Real.rpow_natCast]
        have hmul := mul_le_mul_of_nonneg_left hRegA (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((N : ℝ) / 2)).le
        linarith only [hmul, hsq]
      have hlogΛ_gt : (N : ℝ) / 2 < Real.logb 2 (Λ + 4) := by
        have hlt : (2 : ℝ) ^ ((N : ℝ) / 2) < Λ + 4 := by linarith
        have := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (Real.rpow_pos_of_pos (by norm_num) _) hlt
        rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
      have hΨ_lt : Ψ Λ ≤ (2 : ℝ) ^ β_star * Real.logb 2 ((N : ℝ) + 8) / (N : ℝ) ^ β_star := by
        have hanti := strictAntiOn_ψ (Set.mem_Ioi.mpr (by positivity : (0 : ℝ) < (N : ℝ) / 2))
          (Set.mem_Ioi.mpr (lt_trans (by positivity) hlogΛ_gt)) hlogΛ_gt
        refine le_trans hanti.le ?_
        unfold ψ
        rw [Real.div_rpow hNpos.le (by norm_num), div_div_eq_mul_div, mul_comm (Real.logb 2 ((N : ℝ) / 2 + 4))]
        have hlog_le : Real.logb 2 ((N : ℝ) / 2 + 4) ≤ Real.logb 2 ((N : ℝ) + 8) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (Real.rpow_pos_of_pos (by norm_num) _).le)
          (Real.rpow_pos_of_pos hNpos _).le
      have h2β_le : (2 : ℝ) ^ β_star ≤ 19811 / 10 ^ 4 := by
        have hfrac : (100956 / 10 ^ 5 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) - β_star) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
          have harg : (956 / 10 ^ 5 : ℝ) ≤ (1 - β_star) * Real.log 2 := by
            unfold β_star; have hl2 := log_two_bounds.1; norm_num; linarith
          refine le_trans ?_ (Real.exp_le_exp.mpr harg)
          linarith [Real.add_one_le_exp (956 / 10 ^ 5 : ℝ)]
        have hsplit : (2 : ℝ) = (2 : ℝ) ^ β_star * (2 : ℝ) ^ ((1 : ℝ) - β_star) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; ring_nf
        have h1 := mul_le_mul_of_nonneg_left hfrac (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) β_star).le
        linarith [show (19811 / 10 ^ 4 : ℝ) * (100956 / 10 ^ 5 : ℝ) ≥ 2 by norm_num]
      have hD_pow : (N : ℝ) ^ (θ_D * H2α) ≤ D ^ H2α := by
        rw [Real.rpow_mul hNpos.le]
        exact Real.rpow_le_rpow (Real.rpow_pos_of_pos hNpos _).le hD_lb H2α_pos.le
      refine le_trans hmaster ?_
      have h1 : (10 / 7 : ℝ) * 6668 * (N : ℝ) ^ ((3 : ℝ) / 2) * Ψ Λ / D ^ H2α ≤
          (10 / 7 : ℝ) * 6668 * (N : ℝ) ^ ((3 : ℝ) / 2) *
            ((19811 / 10 ^ 4 : ℝ) * Real.logb 2 ((N : ℝ) + 8) / (N : ℝ) ^ β_star) / (N : ℝ) ^ (θ_D * H2α) := by
        have hΨ2 : Ψ Λ ≤ (19811 / 10 ^ 4 : ℝ) * Real.logb 2 ((N : ℝ) + 8) / (N : ℝ) ^ β_star := by
          refine le_trans hΨ_lt (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right h2β_le (Real.logb_nonneg (by norm_num) (by linarith)))
            (Real.rpow_pos_of_pos hNpos _).le)
        exact div_le_div₀ (by have hlp := Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by linarith : 1 < (N : ℝ) + 8); positivity)
          (mul_le_mul_of_nonneg_left hΨ2 (by positivity))
          (Real.rpow_pos_of_pos hNpos _) hD_pow
      refine le_trans h1 ?_
      have hNpow_simpl : (N : ℝ) ^ ((3 : ℝ) / 2) / (N : ℝ) ^ β_star / (N : ℝ) ^ (θ_D * H2α) =
          1 / (N : ℝ) ^ (θ_D * H2α - (3 / 2 - β_star)) := by
        rw [div_div, ← Real.rpow_add hNpos, ← Real.rpow_sub hNpos, one_div, ← Real.rpow_neg hNpos.le]
        congr 1; ring
      have hNpow_le : 1 / (N : ℝ) ^ (θ_D * H2α - (3 / 2 - β_star)) ≤ 1 / (N : ℝ) ^ γ_D :=
        one_div_le_one_div_of_le (Real.rpow_pos_of_pos hNpos _)
          (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) hγ_exp)
      have hrew : (10 / 7 : ℝ) * 6668 * (N : ℝ) ^ ((3 : ℝ) / 2) *
          ((19811 / 10 ^ 4 : ℝ) * Real.logb 2 ((N : ℝ) + 8) / (N : ℝ) ^ β_star) / (N : ℝ) ^ (θ_D * H2α) =
          ((10 / 7 : ℝ) * 6668 * (19811 / 10 ^ 4 : ℝ)) * Real.logb 2 ((N : ℝ) + 8) *
            ((N : ℝ) ^ ((3 : ℝ) / 2) / (N : ℝ) ^ β_star / (N : ℝ) ^ (θ_D * H2α)) := by ring
      rw [hrew, hNpow_simpl]
      have hcoef : (10 / 7 : ℝ) * 6668 * (19811 / 10 ^ 4 : ℝ) ≤ 1889701 / 10 ^ 2 := by norm_num
      have hlog_nn : 0 ≤ Real.logb 2 ((N : ℝ) + 8) := Real.logb_nonneg (by norm_num) (by linarith)
      have hmul := mul_le_mul (mul_le_mul_of_nonneg_right hcoef hlog_nn) hNpow_le (by positivity) (by positivity)
      linarith [show (1889701 / 10 ^ 2 : ℝ) * Real.logb 2 ((N : ℝ) + 8) * (1 / (N : ℝ) ^ γ_D) =
          (1889701 / 10 ^ 2 : ℝ) * Real.logb 2 ((N : ℝ) + 8) / (N : ℝ) ^ γ_D by ring]
    · -- Regime B (`D > 2^{N/2}`): one-shot bound `17,876 < 18,897.01` for ALL `N ≥ 4`!
      have hD_gt : (2 : ℝ) ^ ((N : ℝ) / 2) < D := lt_of_not_ge hRegA
      have hlogΛ_gt2 : 2 < Real.logb 2 (Λ + 4) := by
        have := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity)
          (show (2 : ℝ) ^ (2 : ℕ) < Λ + 4 by norm_num; linarith)
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
        norm_num at this; exact this
      have hΨ_le_psi2 : Ψ Λ ≤ 132 / 100 := by
        have hanti := strictAntiOn_ψ (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 2))
          (Set.mem_Ioi.mpr (by linarith)) hlogΛ_gt2
        refine le_trans hanti.le ?_
        unfold ψ
        have hlog6 : Real.logb 2 ((2 : ℝ) + 4) ≤ 26 / 10 := by
          have h5 : ((2 : ℝ) + 4) ^ (5 : ℕ) ≤ (2 : ℝ) ^ (13 : ℕ) := by norm_num
          have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h5
          rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
          norm_num at this; linarith only [this]
        have h2β_ge : (198 / 100 : ℝ) ≤ (2 : ℝ) ^ β_star := by
          have hfrac : (2 : ℝ) ^ ((1 : ℝ) - β_star) ≤ 10101 / 10 ^ 4 := by
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
            have harg : (1 - β_star) * Real.log 2 ≤ 1 / 100 := by
              unfold β_star; have hl2 := log_two_bounds.2; norm_num at hl2 ⊢; linarith only [hl2]
            refine le_trans (Real.exp_le_exp.mpr harg) ?_
            have ht := (exp_tiny (y := (1 / 100 : ℝ)) (by rw [abs_of_pos (by norm_num)]; norm_num)).2
            rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)] at ht; norm_num at ht ⊢; linarith
          have hsplit : (2 : ℝ) = (2 : ℝ) ^ β_star * (2 : ℝ) ^ ((1 : ℝ) - β_star) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; ring_nf
          have h1 := mul_le_mul_of_nonneg_left hfrac (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) β_star).le
          linarith [show (198 / 100 : ℝ) * (10101 / 10 ^ 4 : ℝ) ≤ 2 by norm_num]
        rw [div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
        linarith [show (26 / 10 : ℝ) ≤ (132 / 100 : ℝ) * (198 / 100 : ℝ) by norm_num,
          mul_le_mul_of_nonneg_left h2β_ge (by norm_num : (0 : ℝ) ≤ 132 / 100)]
      -- `N^{3/2 + γ_D} / D^{H2α} ≤ N^2 * (7195 / 10^4)^N ≤ 5` for ALL `N ≥ 4`!
      have hN2_dec : (N : ℝ) ^ ((3 : ℝ) / 2 + γ_D) / D ^ H2α ≤ 5 := by
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
        have hN_pow : (N : ℝ) ^ ((3 : ℝ) / 2 + γ_D) ≤ (N : ℝ) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast (N : ℝ) 2]
          exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        have hD_pow_ge : (2 : ℝ) ^ (H2α / 2 * (N : ℝ)) ≤ D ^ H2α := by
          have h1 := Real.rpow_le_rpow (Real.rpow_pos_of_pos (by norm_num) _).le hD_gt.le H2α_pos.le
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1
          rwa [show (N : ℝ) / 2 * H2α = H2α / 2 * (N : ℝ) by ring] at h1
        have hr_le : ((2 : ℝ) ^ (H2α / 2))⁻¹ ≤ 7195 / 10 ^ 4 := by
          have hsq : (2 : ℝ) ^ (-H2α) ≤ (7195 / 10 ^ 4 : ℝ) ^ 2 := by
            linarith [two_rpow_H2α_bounds.2.2.2, show (51765 / 10 ^ 5 : ℝ) ≤ (7195 / 10 ^ 4 : ℝ) ^ 2 by norm_num]
          have hrew : ((2 : ℝ) ^ (H2α / 2))⁻¹ ^ 2 = (2 : ℝ) ^ (-H2α) := by
            rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1; ring
          rw [← hrew] at hsq
          nlinarith [sq_nonneg ((7195 / 10 ^ 4 : ℝ) - ((2 : ℝ) ^ (H2α / 2))⁻¹)]
        have hinv_pow : (D ^ H2α)⁻¹ ≤ (7195 / 10 ^ 4 : ℝ) ^ N := by
          have h1 : (D ^ H2α)⁻¹ ≤ ((2 : ℝ) ^ (H2α / 2 * (N : ℝ)))⁻¹ :=
            inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) hD_pow_ge
          have h2 : ((2 : ℝ) ^ (H2α / 2 * (N : ℝ)))⁻¹ = (((2 : ℝ) ^ (H2α / 2))⁻¹) ^ N := by
            rw [inv_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (H2α / 2)) N,
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          rw [h2] at h1
          exact le_trans h1 (pow_le_pow_left₀ (by positivity) hr_le N)
        have hstep_all : ∀ m : ℕ, 4 ≤ m → (m : ℝ) ^ (2 : ℕ) * (7195 / 10 ^ 4 : ℝ) ^ m ≤ 5 := by
          intro m hm
          by_cases hm4 : m = 4
          · subst hm4; norm_num
          by_cases hm5 : m = 5
          · subst hm5; norm_num
          have hm6 : 6 ≤ m := by omega
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm6
          clear hm hm4 hm5 hm6
          induction d with
          | zero => norm_num
          | succ d ih =>
            have hstep : ((6 + (d + 1) : ℕ) : ℝ) ^ (2 : ℕ) * (7195 / 10 ^ 4 : ℝ) ^ (6 + (d + 1)) ≤
                ((6 + d : ℕ) : ℝ) ^ (2 : ℕ) * (7195 / 10 ^ 4 : ℝ) ^ (6 + d) := by
              rw [show 6 + (d + 1) = (6 + d) + 1 by omega,
                  pow_succ (7195 / 10 ^ 4 : ℝ) (6 + d)]
              have hcoef : ((6 + d + 1 : ℕ) : ℝ) ^ (2 : ℕ) * (7195 / 10 ^ 4 : ℝ) ≤
                  ((6 + d : ℕ) : ℝ) ^ (2 : ℕ) := by
                push_cast; norm_num; nlinarith only [Nat.cast_nonneg (α := ℝ) d]
              have hmul := mul_le_mul_of_nonneg_right hcoef (pow_nonneg (by norm_num : (0 : ℝ) ≤ 7195 / 10 ^ 4) (6 + d))
              linarith only [hmul, show ((6 + d + 1 : ℕ) : ℝ) ^ (2 : ℕ) * ((7195 / 10 ^ 4 : ℝ) ^ (6 + d) * (7195 / 10 ^ 4 : ℝ)) =
                  ((6 + d + 1 : ℕ) : ℝ) ^ (2 : ℕ) * (7195 / 10 ^ 4 : ℝ) * (7195 / 10 ^ 4 : ℝ) ^ (6 + d) by ring]
            exact le_trans hstep ih
        rw [div_eq_mul_inv]
        exact le_trans (mul_le_mul hN_pow hinv_pow (by positivity) (by positivity)) (hstep_all N hN4)
      have hlog12 : (7 / 2 : ℝ) ≤ Real.logb 2 ((N : ℝ) + 8) := by
        have hsq : (2 : ℝ) ^ (7 : ℕ) ≤ ((N : ℝ) + 8) ^ (2 : ℕ) := by
          have h4N : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
          norm_num; nlinarith only [h4N]
        have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hsq
        rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
        norm_num at this; linarith only [this]
      refine le_trans hmaster ?_
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hNpos γ_D)]
      have hrew : (10 / 7 : ℝ) * 6668 * (N : ℝ) ^ ((3 : ℝ) / 2) * Ψ Λ / D ^ H2α * (N : ℝ) ^ γ_D =
          (10 / 7 : ℝ) * 6668 * Ψ Λ * ((N : ℝ) ^ ((3 : ℝ) / 2 + γ_D) / D ^ H2α) := by
        rw [Real.rpow_add hNpos]; ring
      rw [hrew]
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hΨ_le_psi2 (by norm_num : (0 : ℝ) ≤ (10 / 7 : ℝ) * 6668))
        hN2_dec (by positivity) (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left hlog12 (by norm_num : (0 : ℝ) ≤ 1889701 / 10 ^ 2)
      linarith [show (10 / 7 : ℝ) * 6668 * (132 / 100 : ℝ) * 5 ≤ (1889701 / 10 ^ 2 : ℝ) * (7 / 2 : ℝ) by norm_num]
  refine ⟨?_, ?_, ?_⟩
  · exact hdensity_gen (55 / 100) (8675 / 10 ^ 6) (by norm_num) (by norm_num)
      (by unfold β_star; linarith [H2α_bounds.1])
  · exact hdensity_gen (56 / 100) (18175 / 10 ^ 6) (by norm_num) (by norm_num)
      (by unfold β_star; linarith [H2α_bounds.1])
  · -- Non-primitive parity words `= o(choose N r)`
    intro hrN_half
    have hbin := binom_critical_lower_bound hr hNr2 hrN_half hrN_lt_α
    have hnp := card_primWnr_sub_choose_le N r (by omega)
    have hWnr : (Wnr N r).card = Nat.choose N r := card_Wnr N r
    rw [hWnr]
    have hdiff_R : (((Nat.choose N r - (PrimWnr N r).card : ℕ) : ℝ)) ≤ (N : ℝ) * (2 : ℝ) ^ ((1 / 2 : ℝ) * (N : ℝ)) := by
      have hsub : ((Nat.choose N r - (PrimWnr N r).card : ℕ) : ℤ) =
          (Nat.choose N r : ℤ) - ((PrimWnr N r).card : ℤ) := Int.ofNat_sub hnp.2
      have h1 : (((Nat.choose N r - (PrimWnr N r).card : ℕ) : ℝ)) ≤ (N : ℝ) * (2 : ℝ) ^ (N / 2) := by
        have hZ : ((Nat.choose N r - (PrimWnr N r).card : ℕ) : ℤ) ≤ (N : ℤ) * (2 : ℤ) ^ (N / 2) := by
          rw [hsub]; exact hnp.1
        exact_mod_cast hZ
      have h2pow : (2 : ℝ) ^ (N / 2) ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * (N : ℝ)) := by
        rw [← Real.rpow_natCast (2 : ℝ) (N / 2)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have : 2 * (N / 2) ≤ N := Nat.mul_div_le N 2
        have : (2 : ℝ) * ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
        linarith
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2pow hNpos.le)
    have hch_pos : (0 : ℝ) < (Nat.choose N r : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : r ≤ N)
    have hdiv := div_le_div₀ (by positivity) hdiff_R (by positivity) hbin.le
    refine le_trans hdiv ?_
    have hN32 : (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hNpos.le (by norm_num)]; congr 1; norm_num
    have hpow_div : (2 : ℝ) ^ ((1 / 2 : ℝ) * (N : ℝ)) / (2 : ℝ) ^ (H2α * (N : ℝ)) =
        (2 : ℝ) ^ (-(H2α - 1 / 2) * (N : ℝ)) := by
      rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    have heq : (N : ℝ) * (2 : ℝ) ^ ((1 / 2 : ℝ) * (N : ℝ)) /
        ((7 / 10 : ℝ) * (2 : ℝ) ^ (H2α * (N : ℝ)) / Real.sqrt (N : ℝ)) =
        (10 / 7 : ℝ) * ((N : ℝ) * Real.sqrt (N : ℝ)) *
          ((2 : ℝ) ^ ((1 / 2 : ℝ) * (N : ℝ)) / (2 : ℝ) ^ (H2α * (N : ℝ))) := by
      have h2p : (2 : ℝ) ^ (H2α * (N : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      have hsq : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
      field_simp [h2p, hsq]; ring
    rw [heq, hN32, hpow_div]

/-! ### Part 5: Theorem 1.3(iii) — Linear-Form / Rhin Effective Calibration -/

/-- Exact elementary reduction `D = 2^N (1 - exp(-δ)) ≥ 2^N * min (1/2) (δ/2)` for `δ = N log 2 - r log 3 > 0`. -/
theorem linear_form_to_D_lower {N r : ℕ} (hD : (3 : ℤ) ^ r < (2 : ℤ) ^ N) :
    let δ : ℝ := (N : ℝ) * Real.log 2 - (r : ℝ) * Real.log 3
    0 < δ ∧
    (2 : ℝ) ^ N * min (1 / 2 : ℝ) (δ / 2) ≤ (2 : ℝ) ^ N - (3 : ℝ) ^ r := by
  intro δ
  have hD_R : (3 : ℝ) ^ r < (2 : ℝ) ^ N := by
    have : ((3 : ℤ) ^ r : ℝ) < ((2 : ℤ) ^ N : ℝ) := by exact_mod_cast hD
    push_cast at this; exact this
  have hδ_pos : 0 < δ := by
    have hlog := Real.log_lt_log (by positivity) hD_R
    rw [Real.log_pow, Real.log_pow] at hlog
    dsimp only [δ]; linarith
  refine ⟨hδ_pos, ?_⟩
  have hD_eq : (2 : ℝ) ^ N - (3 : ℝ) ^ r = (2 : ℝ) ^ N * (1 - Real.exp (-δ)) := by
    have hexp : Real.exp (-δ) = (3 : ℝ) ^ r / (2 : ℝ) ^ N := by
      dsimp only [δ]
      rw [neg_sub, Real.exp_sub, mul_comm (r : ℝ), mul_comm (N : ℝ),
          ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
          ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          Real.rpow_natCast, Real.rpow_natCast]
    rw [hexp]; field_simp [show (2 : ℝ) ^ N ≠ 0 by positivity]
  rw [hD_eq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  -- `1 - exp(-δ) ≥ min (1/2) (δ/2)` for all `δ > 0`:
  -- If `δ ≥ 1`: `exp(-δ) ≤ exp(-1) < 1/2`, so `1 - exp(-δ) > 1/2 ≥ min (1/2) (δ/2)`.
  -- If `0 < δ < 1`: `exp(-δ) ≤ 1 - δ + δ^2 / 2 ≤ 1 - δ/2` (`exp(-δ) ≤ 1 / (1 + δ) ≤ 1 - δ/2` since `(1 + δ)(1 - δ/2) = 1 + δ/2 - δ^2/2 ≥ 1`!).
  by_cases hδ1 : 1 ≤ δ
  · refine le_trans (min_le_left _ _) ?_
    have h1 : Real.exp (-δ) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h3 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h2
    linarith
  · have hδ_lt1 : δ < 1 := lt_of_not_ge hδ1
    refine le_trans (min_le_right _ _) ?_
    have h1 : 1 + δ ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
    have h2 : Real.exp (-δ) ≤ (1 + δ)⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ (by linarith) h1
    have h3 : (1 + δ)⁻¹ ≤ 1 - δ / 2 := by
      have hpos_prod : 0 < δ * (1 - δ) := mul_pos hδ_pos (sub_pos.mpr hδ_lt1)
      have hprod : 1 ≤ (1 - δ / 2) * (1 + δ) := by
        rw [show (1 - δ / 2) * (1 + δ) = 1 + (δ * (1 - δ)) / 2 by ring]
        have hhalf : 0 ≤ (δ * (1 - δ)) / 2 := by positivity
        exact le_add_of_nonneg_right hhalf
      rw [← one_div, div_le_iff₀ (by linarith : (0 : ℝ) < 1 + δ)]
      exact hprod
    linarith

/-- Theorem 1.3(iii) (`thm:cycles`(iii)): Effective linear-form calibration (eq. (1.10)).
Any effective lower bound `N log 2 - r log 3 ≥ c * N^{-A}` (`c > 0`, `A > 0`) implies
`K(N, r) ≤ 6677.5203 * F(max 2 ((2 / c) * N^A))` where `F(Λ) = Λ^{H_2(α)} Ψ(Λ)`,
together with the explicit Rhin (1987, p. 160) exponents `13.3 * H_2(α) < 12.6345`
and integer-`A` exponent `14 * H_2(α) < 13.2994`. -/
theorem theorem_1_3_iii :
    (∀ (c A : ℝ), 0 < c → 0 < A →
      ∀ (N r : ℕ), 2 ≤ r → r < N → (3 : ℤ) ^ r < (2 : ℤ) ^ N →
        c * (N : ℝ) ^ (-A) ≤ (N : ℝ) * Real.log 2 - (r : ℝ) * Real.log 3 →
        let Λ_max : ℝ := max 2 ((2 / c) * (N : ℝ) ^ A)
        (K_collatz N r : ℝ) ≤ (66775203 / 10 ^ 4 : ℝ) * (Λ_max ^ H2α * Ψ Λ_max)) ∧
    ((133 / 10 : ℝ) * H2α < 126345 / 10 ^ 4 ∧ (14 : ℝ) * H2α < 132994 / 10 ^ 4) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c A hc hA N r hr hN hD hlin Λ_max
    have hD_pos : (0 : ℝ) < (2 : ℝ) ^ N - (3 : ℝ) ^ r := by
      have : ((3 : ℤ) ^ r : ℝ) < ((2 : ℤ) ^ N : ℝ) := by exact_mod_cast hD
      push_cast at this; linarith
    set Λ : ℝ := (2 : ℝ) ^ N / ((2 : ℝ) ^ N - (3 : ℝ) ^ r)
    have hΛ_gt1 : 1 < Λ := by
      dsimp only [Λ]; rw [one_lt_div hD_pos]; linarith [show (0 : ℝ) < (3 : ℝ) ^ r by positivity]
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlinD := (linear_form_to_D_lower hD).2
    have hΛ_le : Λ ≤ Λ_max := by
      dsimp only [Λ, Λ_max]
      rw [div_le_iff₀ hD_pos]
      by_cases hmin : (1 / 2 : ℝ) ≤ ((N : ℝ) * Real.log 2 - (r : ℝ) * Real.log 3) / 2
      · rw [min_eq_left hmin] at hlinD
        have h2le : (2 : ℝ) ≤ max 2 ((2 / c) * (N : ℝ) ^ A) := le_max_left _ _
        have hmul := mul_le_mul_of_nonneg_left hlinD (by norm_num : (0 : ℝ) ≤ 2)
        have hmul2 := mul_le_mul_of_nonneg_right h2le hD_pos.le
        linarith
      · rw [min_eq_right (le_of_not_ge hmin)] at hlinD
        have hD_ge : (2 : ℝ) ^ N * (c * (N : ℝ) ^ (-A) / 2) ≤ (2 : ℝ) ^ N - (3 : ℝ) ^ r :=
          le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlin (by norm_num)) (by positivity)) hlinD
        have hmax_ge : (2 / c) * (N : ℝ) ^ A ≤ max 2 ((2 / c) * (N : ℝ) ^ A) := le_max_right _ _
        have hinv_id : (2 / c) * (N : ℝ) ^ A * (c * (N : ℝ) ^ (-A) / 2) = 1 := by
          rw [show (2 / c) * (N : ℝ) ^ A * (c * (N : ℝ) ^ (-A) / 2) =
              ((2 / c) * (c / 2)) * ((N : ℝ) ^ A * (N : ℝ) ^ (-A)) by ring,
              ← Real.rpow_add hNpos, add_neg_cancel, Real.rpow_zero]
          field_simp [hc.ne']
        have h1 : (2 : ℝ) ^ N ≤ ((2 / c) * (N : ℝ) ^ A) * ((2 : ℝ) ^ N - (3 : ℝ) ^ r) := by
          have hmul := mul_le_mul_of_nonneg_left hD_ge (by positivity : (0 : ℝ) ≤ (2 / c) * (N : ℝ) ^ A)
          have hL : (2 / c) * (N : ℝ) ^ A * ((2 : ℝ) ^ N * (c * (N : ℝ) ^ (-A) / 2)) = (2 : ℝ) ^ N := by
            rw [show (2 / c) * (N : ℝ) ^ A * ((2 : ℝ) ^ N * (c * (N : ℝ) ^ (-A) / 2)) =
                (2 : ℝ) ^ N * ((2 / c) * (N : ℝ) ^ A * (c * (N : ℝ) ^ (-A) / 2)) by ring,
                hinv_id, mul_one]
          linarith
        exact le_trans h1 (mul_le_mul_of_nonneg_right hmax_ge hD_pos.le)
    have hmono : Λ ^ H2α * Ψ Λ ≤ Λ_max ^ H2α * Ψ Λ_max :=
      strictMonoOn_cycleEnvelope.monotoneOn hΛ_gt1 (lt_of_lt_of_le hΛ_gt1 hΛ_le) hΛ_le
    have hbase := (theorem_1_3_i N r hr hN hD).1
    have hmul := mul_le_mul_of_nonneg_left hmono (by norm_num : (0 : ℝ) ≤ 66775203 / 10 ^ 4)
    linarith
  · linarith [H2α_bounds.2]
  · linarith [H2α_bounds.2]

/-- Tight upper bound `2^{H_2(α)} < 1.931814` via `2^{H_2(α)} = 2 * exp(-η log 2)`. -/
private theorem two_rpow_H2α_lt_tight : (2 : ℝ) ^ H2α < 1931814 / 10 ^ 6 := by
  have heq : (2 : ℝ) ^ H2α = 2 * Real.exp (-(η * Real.log 2)) := by
    have h1 : (2 : ℝ) ^ H2α = (2 : ℝ) ^ ((1 : ℝ) - η) := by unfold η; ring_nf
    rw [h1, Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv,
        ← Real.exp_neg, mul_comm (Real.log 2) η]
  rw [heq]
  set y : ℝ := η * Real.log 2
  have hy_lo : (3468818 / 10 ^ 8 : ℝ) < y := by
    have h := mul_lt_mul'' η_bounds.1 log_two_bounds.1 (by norm_num) (by norm_num)
    dsimp only [y]; linarith only [h]
  have hy_hi : y < (3468820 / 10 ^ 8 : ℝ) := by
    have h := mul_lt_mul'' η_bounds.2 log_two_bounds.2 η_pos.le (Real.log_pos (by norm_num)).le
    dsimp only [y]; linarith only [h]
  have hmy_abs : |-y| ≤ 1 := by
    rw [abs_neg, abs_of_pos (lt_trans (by norm_num) hy_lo)]; linarith only [hy_hi]
  have hexp := (exp_tiny hmy_abs).2
  rw [abs_neg, abs_of_pos (lt_trans (by norm_num) hy_lo)] at hexp
  have hy2 : y ^ 2 < (3468820 / 10 ^ 8 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hy_hi (lt_trans (by norm_num) hy_lo).le (by decide)
  have hy3 : (3468818 / 10 ^ 8 : ℝ) ^ 3 < y ^ 3 :=
    pow_lt_pow_left₀ hy_lo (by norm_num) (by decide)
  have hy4 : y ^ 4 < (3468820 / 10 ^ 8 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ hy_hi (lt_trans (by norm_num) hy_lo).le (by decide)
  have hneg3 : (-y) ^ 3 = -(y ^ 3) := by ring
  have hneg2 : (-y) ^ 2 = y ^ 2 := by ring
  rw [hneg2, hneg3] at hexp
  linarith only [hexp, hy_lo, hy2, hy3, hy4]

/-- Lower bound `13.3^{β_*} > 12.83340` via `13.3 = (27/2) * (133/135)` and `log(1 - x) ≤ -x`. -/
private theorem rhin_133_rpow_β_star_gt : (1283340 / 10 ^ 5 : ℝ) < (133 / 10 : ℝ) ^ β_star := by
  have hlog133 : Real.log (133 / 10 : ℝ) < 2587875 / 10 ^ 6 := by
    have hsplit : (133 / 10 : ℝ) = ((3 : ℝ) ^ 3 / 2) * (133 / 135 : ℝ) := by norm_num
    rw [hsplit, Real.log_mul (by positivity) (by positivity),
        Real.log_div (by positivity) (by norm_num), Real.log_pow]
    have hsub : Real.log (133 / 135 : ℝ) ≤ -2 / 135 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 133 / 135)
      linarith
    have hl2 := log_two_bounds.1
    have hl3 := log_three_bounds.2
    push_cast
    linarith only [hsub, hl2, hl3]
  have hlog133_pos : 0 < Real.log (133 / 10 : ℝ) := Real.log_pos (by norm_num)
  set z : ℝ := (1 - β_star) * Real.log (133 / 10 : ℝ)
  have hz_pos : 0 < z := by
    dsimp only [z, β_star]; exact mul_pos (by norm_num) hlog133_pos
  have hz_hi : z < 357127 / 10 ^ 7 := by
    dsimp only [z, β_star]; linarith only [hlog133]
  have hz_abs : |z| ≤ 1 := by rw [abs_of_pos hz_pos]; linarith only [hz_hi]
  have hexp := (exp_tiny hz_abs).2
  rw [abs_of_pos hz_pos] at hexp
  have hz2 : z ^ 2 < (357127 / 10 ^ 7 : ℝ) ^ 2 := pow_lt_pow_left₀ hz_hi hz_pos.le (by decide)
  have hz3 : z ^ 3 < (357127 / 10 ^ 7 : ℝ) ^ 3 := pow_lt_pow_left₀ hz_hi hz_pos.le (by decide)
  have hz4 : z ^ 4 < (357127 / 10 ^ 7 : ℝ) ^ 4 := pow_lt_pow_left₀ hz_hi hz_pos.le (by decide)
  have hexp_hi : Real.exp z < 10363582 / 10 ^ 7 := by linarith only [hexp, hz_hi, hz2, hz3, hz4]
  have hpow_eq : (133 / 10 : ℝ) ^ β_star = (133 / 10 : ℝ) / Real.exp z := by
    have h1 : (133 / 10 : ℝ) = (133 / 10 : ℝ) ^ β_star * (133 / 10 : ℝ) ^ (1 - β_star) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 133 / 10), add_sub_cancel, Real.rpow_one]
    have h2 : (133 / 10 : ℝ) ^ (1 - β_star) = Real.exp z := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 133 / 10), mul_comm]
    rw [eq_div_iff (Real.exp_pos z).ne', ← h2]; exact h1.symm
  rw [hpow_eq, lt_div_iff₀ (Real.exp_pos z)]
  linarith only [hexp_hi]

/-- Theorem 1.2(iii)(a) (`eq:thm2-rhin-unif`, eq. (1.10)): Explicit Big-O-free uniform Rhin
calibration for all admissible `N ≥ 4`, certifying both the intermediate envelope and the
explicit constant `< 1005.17` with exponent `13.3 * H_2(α) < 12.6345`. -/
theorem theorem_1_2_iii_rhin_uniform (N r : ℕ) (hr : 2 ≤ r) (hN : r < N) (hN4 : 4 ≤ N)
    (hD : (3 : ℤ) ^ r < (2 : ℤ) ^ N)
    (hrhin : (N : ℝ) ^ (-(133 / 10 : ℝ)) ≤ (N : ℝ) * Real.log 2 - (r : ℝ) * Real.log 3) :
    (K_collatz N r : ℝ) ≤
      (66775203 / 10 ^ 4 : ℝ) * ((2 * (N : ℝ) ^ (133 / 10 : ℝ)) ^ H2α * Ψ (2 * (N : ℝ) ^ (133 / 10 : ℝ))) ∧
    (66775203 / 10 ^ 4 : ℝ) * ((2 * (N : ℝ) ^ (133 / 10 : ℝ)) ^ H2α * Ψ (2 * (N : ℝ) ^ (133 / 10 : ℝ))) <
      (100517 / 10 ^ 2 : ℝ) * (N : ℝ) ^ ((133 / 10 : ℝ) * H2α) *
        (Real.logb 2 ((133 / 10 : ℝ) * Real.logb 2 (N : ℝ) + 4) / (Real.logb 2 (N : ℝ)) ^ β_star) ∧
    (133 / 10 : ℝ) * H2α < 126345 / 10 ^ 4 := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (133 / 10 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  have hmax : max (2 : ℝ) (2 * (N : ℝ) ^ (133 / 10 : ℝ)) = 2 * (N : ℝ) ^ (133 / 10 : ℝ) :=
    max_eq_right (by linarith)
  have hstep1 : (K_collatz N r : ℝ) ≤
      (66775203 / 10 ^ 4 : ℝ) * ((2 * (N : ℝ) ^ (133 / 10 : ℝ)) ^ H2α * Ψ (2 * (N : ℝ) ^ (133 / 10 : ℝ))) := by
    have h := theorem_1_3_iii.1 1 (133 / 10) (by norm_num) (by norm_num) N r hr hN hD (by simpa using hrhin)
    dsimp only at h
    rw [div_one, hmax] at h
    exact h
  refine ⟨hstep1, ?_, by linarith [H2α_bounds.2]⟩
  have hlogN_ge2 : (2 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num)
      (show (2 : ℝ) ^ (2 : ℕ) ≤ (N : ℝ) by norm_num; exact hN4)
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
  have hlogN_pos : 0 < Real.logb 2 (N : ℝ) := by linarith
  have harg_lt : (133 / 10 : ℝ) * Real.logb 2 (N : ℝ) < Real.logb 2 (2 * (N : ℝ) ^ (133 / 10 : ℝ) + 4) := by
    have h1 : (133 / 10 : ℝ) * Real.logb 2 (N : ℝ) = Real.logb 2 ((N : ℝ) ^ (133 / 10 : ℝ)) := by
      unfold Real.logb; rw [Real.log_rpow hNpos]; ring
    rw [h1]
    exact Real.logb_lt_logb (by norm_num) (Real.rpow_pos_of_pos hNpos _) (by linarith)
  have hx_pos : (0 : ℝ) < (133 / 10 : ℝ) * Real.logb 2 (N : ℝ) := by positivity
  have hΨ_lt : Ψ (2 * (N : ℝ) ^ (133 / 10 : ℝ)) < ψ ((133 / 10 : ℝ) * Real.logb 2 (N : ℝ)) :=
    strictAntiOn_ψ hx_pos (lt_trans hx_pos harg_lt) harg_lt
  have hψ_eq : ψ ((133 / 10 : ℝ) * Real.logb 2 (N : ℝ)) =
      (1 / (133 / 10 : ℝ) ^ β_star) *
        (Real.logb 2 ((133 / 10 : ℝ) * Real.logb 2 (N : ℝ) + 4) / (Real.logb 2 (N : ℝ)) ^ β_star) := by
    unfold ψ
    rw [Real.mul_rpow (by norm_num) hlogN_pos.le]
    ring
  have hpow_split : (2 * (N : ℝ) ^ (133 / 10 : ℝ)) ^ H2α =
      (2 : ℝ) ^ H2α * (N : ℝ) ^ ((133 / 10 : ℝ) * H2α) := by
    rw [Real.mul_rpow (by norm_num) (Real.rpow_pos_of_pos hNpos _).le, ← Real.rpow_mul hNpos.le]
  have hconst_lt : (66775203 / 10 ^ 4 : ℝ) * (2 : ℝ) ^ H2α * (1 / (133 / 10 : ℝ) ^ β_star) <
      100517 / 10 ^ 2 := by
    have h2 := two_rpow_H2α_lt_tight
    have h133 := rhin_133_rpow_β_star_gt
    have h133_pos : 0 < (133 / 10 : ℝ) ^ β_star := Real.rpow_pos_of_pos (by norm_num) _
    rw [mul_one_div, div_lt_iff₀ h133_pos]
    linarith only [h2, h133]
  have hfac_pos : 0 < (N : ℝ) ^ ((133 / 10 : ℝ) * H2α) *
      (Real.logb 2 ((133 / 10 : ℝ) * Real.logb 2 (N : ℝ) + 4) / (Real.logb 2 (N : ℝ)) ^ β_star) := by
    have hnum : 0 < Real.logb 2 ((133 / 10 : ℝ) * Real.logb 2 (N : ℝ) + 4) :=
      Real.logb_pos (by norm_num) (by linarith)
    exact mul_pos (Real.rpow_pos_of_pos hNpos _) (div_pos hnum (Real.rpow_pos_of_pos hlogN_pos _))
  calc
    (66775203 / 10 ^ 4 : ℝ) * ((2 * (N : ℝ) ^ (133 / 10 : ℝ)) ^ H2α * Ψ (2 * (N : ℝ) ^ (133 / 10 : ℝ)))
        < (66775203 / 10 ^ 4 : ℝ) * ((2 * (N : ℝ) ^ (133 / 10 : ℝ)) ^ H2α *
            ψ ((133 / 10 : ℝ) * Real.logb 2 (N : ℝ))) := by
          apply mul_lt_mul_of_pos_left _ (by norm_num)
          exact mul_lt_mul_of_pos_left hΨ_lt (Real.rpow_pos_of_pos (by positivity) _)
    _ = ((66775203 / 10 ^ 4 : ℝ) * (2 : ℝ) ^ H2α * (1 / (133 / 10 : ℝ) ^ β_star)) *
          ((N : ℝ) ^ ((133 / 10 : ℝ) * H2α) *
            (Real.logb 2 ((133 / 10 : ℝ) * Real.logb 2 (N : ℝ) + 4) / (Real.logb 2 (N : ℝ)) ^ β_star)) := by
          rw [hpow_split, hψ_eq]; ring
    _ < (100517 / 10 ^ 2 : ℝ) *
          ((N : ℝ) ^ ((133 / 10 : ℝ) * H2α) *
            (Real.logb 2 ((133 / 10 : ℝ) * Real.logb 2 (N : ℝ) + 4) / (Real.logb 2 (N : ℝ)) ^ β_star)) :=
          mul_lt_mul_of_pos_right hconst_lt hfac_pos
    _ = (100517 / 10 ^ 2 : ℝ) * (N : ℝ) ^ ((133 / 10 : ℝ) * H2α) *
          (Real.logb 2 ((133 / 10 : ℝ) * Real.logb 2 (N : ℝ) + 4) / (Real.logb 2 (N : ℝ)) ^ β_star) := by
          ring

/-- Theorem 1.2(iii)(b) (`eq:thm2-rhin`, eq. (1.11)): Sharp asymptotic Rhin linear-independence
calibration (`A = 7.616`), certifying `7.616 * H_2(α) < 7.2349` and the explicit Big-O bound
`K(N, r) ≤ C * N^{7.616 H_2(α)} * log(log N) / (log N)^{0.9862}`. -/
theorem theorem_1_2_iii_rhin_asymptotic :
    (7616 / 10 ^ 3 : ℝ) * H2α < 72349 / 10 ^ 4 ∧
    (∀ (N₀ : ℕ),
      (∀ N r : ℕ, N₀ ≤ N → 2 ≤ r → r < N → (3 : ℤ) ^ r < (2 : ℤ) ^ N →
        (N : ℝ) ^ (-(7616 / 10 ^ 3 : ℝ)) ≤ (N : ℝ) * Real.log 2 - (r : ℝ) * Real.log 3) →
      ∃ C : ℝ, 0 < C ∧ ∃ N₁ : ℕ, max N₀ 4 ≤ N₁ ∧
        ∀ N r : ℕ, N₁ ≤ N → 2 ≤ r → r < N → (3 : ℤ) ^ r < (2 : ℤ) ^ N →
          (K_collatz N r : ℝ) ≤
            C * (N : ℝ) ^ ((7616 / 10 ^ 3 : ℝ) * H2α) *
              (Real.log (Real.log (N : ℝ)) / (Real.log (N : ℝ)) ^ β_star) ∧
          (K_collatz N r : ℝ) ≤
            C * (N : ℝ) ^ (72349 / 10 ^ 4 : ℝ) *
              (Real.log (Real.log (N : ℝ)) / (Real.log (N : ℝ)) ^ β_star)) := by
  have hexp_lt : (7616 / 10 ^ 3 : ℝ) * H2α < 72349 / 10 ^ 4 := by linarith [H2α_bounds.2]
  refine ⟨hexp_lt, ?_⟩
  intro N₀ hrhin
  refine ⟨66775203 / 10 ^ 4 * 2 * (3 / Real.log 2), by have := log_two_bounds.1; positivity,
    max N₀ (2 ^ 25), by omega, ?_⟩
  intro N r hN1 hr hN hD
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN1
  have hN25 : 2 ^ 25 ≤ N := le_trans (le_max_right _ _) hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (7616 / 10 ^ 3 : ℝ) := Real.one_le_rpow hNge1 (by norm_num)
  have hmax : max (2 : ℝ) (2 * (N : ℝ) ^ (7616 / 10 ^ 3 : ℝ)) =
      2 * (N : ℝ) ^ (7616 / 10 ^ 3 : ℝ) :=
    max_eq_right (by linarith)
  have hbase : (K_collatz N r : ℝ) ≤
      (66775203 / 10 ^ 4 : ℝ) * ((2 * (N : ℝ) ^ (7616 / 10 ^ 3 : ℝ)) ^ H2α *
        Ψ (2 * (N : ℝ) ^ (7616 / 10 ^ 3 : ℝ))) := by
    have h := theorem_1_3_iii.1 1 (7616 / 10 ^ 3) (by norm_num) (by norm_num) N r hr hN hD
      (by simpa using hrhin N r hN0 hr hN hD)
    dsimp only at h
    rw [div_one, hmax] at h
    exact h
  have hlog2N_ge25 : (25 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    have hN25R : (2 : ℝ) ^ (25 : ℕ) ≤ (N : ℝ) := by exact_mod_cast hN25
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hN25R
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
  have hl2_pos : 0 < Real.log 2 := lt_trans (by norm_num) log_two_bounds.1
  have hlogN_ge17 : (17 : ℝ) ≤ Real.log (N : ℝ) := by
    have h1 : Real.log (N : ℝ) = Real.logb 2 (N : ℝ) * Real.log 2 := by
      unfold Real.logb; field_simp [hl2_pos.ne']
    have hl2 := log_two_bounds.1
    rw [h1]; nlinarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have harg_lt : Real.log (N : ℝ) < Real.logb 2 (2 * (N : ℝ) ^ (7616 / 10 ^ 3 : ℝ) + 4) := by
    have h1 : (7616 / 10 ^ 3 : ℝ) * Real.logb 2 (N : ℝ) =
        Real.logb 2 ((N : ℝ) ^ (7616 / 10 ^ 3 : ℝ)) := by
      unfold Real.logb; rw [Real.log_rpow hNpos]; ring
    have h2 : Real.log (N : ℝ) < (7616 / 10 ^ 3 : ℝ) * Real.logb 2 (N : ℝ) := by
      have hEq : Real.log (N : ℝ) = Real.logb 2 (N : ℝ) * Real.log 2 := by
        unfold Real.logb; field_simp [hl2_pos.ne']
      have hl2 := log_two_bounds.2
      rw [hEq]; nlinarith
    exact lt_trans h2 (by rw [h1]; exact Real.logb_lt_logb (by norm_num) (Real.rpow_pos_of_pos hNpos _) (by linarith))
  have hΨ_lt : Ψ (2 * (N : ℝ) ^ (7616 / 10 ^ 3 : ℝ)) < ψ (Real.log (N : ℝ)) :=
    strictAntiOn_ψ hlogN_pos (lt_trans hlogN_pos harg_lt) harg_lt
  -- Bound `log_2(log N + 4) ≤ (3 / log 2) * log(log N)` since `log N + 4 ≤ (log N)^3` for `log N ≥ 17`
  have hlog_add4 : Real.logb 2 (Real.log (N : ℝ) + 4) ≤ (3 / Real.log 2) * Real.log (Real.log (N : ℝ)) := by
    unfold Real.logb
    have hsq : (17 : ℝ) * 17 ≤ (Real.log (N : ℝ)) ^ (2 : ℕ) := by nlinarith
    have hcube : Real.log (N : ℝ) + 4 ≤ (Real.log (N : ℝ)) ^ (3 : ℕ) := by
      rw [pow_succ]; nlinarith
    have h1 : Real.log (Real.log (N : ℝ) + 4) ≤ Real.log ((Real.log (N : ℝ)) ^ (3 : ℕ)) :=
      Real.log_le_log (by linarith) hcube
    rw [Real.log_pow] at h1
    push_cast at h1
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h1 hl2_pos.le
  have hψ_le : ψ (Real.log (N : ℝ)) ≤
      (3 / Real.log 2) * (Real.log (Real.log (N : ℝ)) / (Real.log (N : ℝ)) ^ β_star) := by
    unfold ψ
    have hden_pos : 0 < (Real.log (N : ℝ)) ^ β_star := Real.rpow_pos_of_pos hlogN_pos _
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hlog_add4 hden_pos.le
  have hpow2_le : (2 * (N : ℝ) ^ (7616 / 10 ^ 3 : ℝ)) ^ H2α ≤ 2 * (N : ℝ) ^ ((7616 / 10 ^ 3 : ℝ) * H2α) := by
    rw [Real.mul_rpow (by norm_num) (Real.rpow_pos_of_pos hNpos _).le, ← Real.rpow_mul hNpos.le]
    have h2le : (2 : ℝ) ^ H2α ≤ 2 := le_trans two_rpow_H2α_lt_tight.le (by norm_num)
    exact mul_le_mul_of_nonneg_right h2le (Real.rpow_pos_of_pos hNpos _).le
  have hmain : (K_collatz N r : ℝ) ≤
      (66775203 / 10 ^ 4 * 2 * (3 / Real.log 2)) * (N : ℝ) ^ ((7616 / 10 ^ 3 : ℝ) * H2α) *
        (Real.log (Real.log (N : ℝ)) / (Real.log (N : ℝ)) ^ β_star) := by
    have hΨ_le := le_trans hΨ_lt.le hψ_le
    have h1 := mul_le_mul hpow2_le hΨ_le (ψ_pos (Real.logb_pos (by norm_num) (by linarith))).le (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 66775203 / 10 ^ 4)
    refine le_trans (le_trans hbase h2) (le_of_eq ?_); ring
  refine ⟨hmain, le_trans hmain ?_⟩
  have hloglog_nn : 0 ≤ Real.log (Real.log (N : ℝ)) / (Real.log (N : ℝ)) ^ β_star :=
    div_nonneg (Real.log_nonneg (by linarith)) (Real.rpow_pos_of_pos hlogN_pos _).le
  have hNpow_le : (N : ℝ) ^ ((7616 / 10 ^ 3 : ℝ) * H2α) ≤ (N : ℝ) ^ (72349 / 10 ^ 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hNge1 hexp_lt.le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNpow_le (by positivity)) hloglog_nn

end Paper2Formalization

