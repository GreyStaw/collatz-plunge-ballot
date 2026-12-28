import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Paper2Formalization.Basic
import Paper2Formalization.PlungeInjection
import Paper2Formalization.Constants
import Paper2Formalization.Closure
import Paper2Formalization.DivergentWitness

/-!
# Section 5: Divergent Orbits (Theorem 1.1, Corollary 1.2, and Remark 5.1)

Formalizes all Section 5 results for any hypothetical divergent orbit `O = (T_d^t(x₀))_{t ≥ 0}`
in `ℤ_{≥ 1}` of `T_+` (`d = 1`) or `T_-` (`d = -1`):
- Orbit injectivity, minimal odd prefix `v` with `x_v ≥ 3`, and admissibility of the tail `O'`.
- Reusable mod-6 shell capacity caps (`e_tot ≤ (2 A_k + 1) / 3`, `e_odd ≤ (A_k + 2) / 3`).
- Soundness of the pure-`Init` 320-shell shift-DP witness (`DivergentWitness`), both
  unconditionally and under Barina's `2^{71}` floor hypothesis.
- Closure via `coupled_ballot_closure (closureParams_H1 d hd)` giving
  `q_k ≤ 523 φ(k - 1) 2^{-η(k - 1)}` for all `k ≥ 1`.
- Theorem 1.1(i): Prefix occupation `|O ∩ [1, X]| ≤ 2179.1183 X^{H_2(α)} ψ(log_2 X)` and
  pure-power `≤ 14114.26 X^{H_2(α)} / (log_2 X)^{0.90}`, plus reusable `logb2_add4_div_rpow_le`.
- Theorem 1.1(ii): Pointwise super-`T^{1/H_2(α)}` growth (`0.000306` and `0.000017`).
- Theorem 1.1(iii) & Corollary 1.2: `ℓ^γ`-summability for all `γ > H_2(α)`, universal reciprocal
  sum `≤ 44.097638`, and Barina-conditional reciprocal sum `≤ 3.956126 < 4` for `T_+`.
- Remark 5.1: Supercritical contrast for `5x+1` and `7x+1` (`α_a < 1/2`, `θ_a < 1`) and explicit
  verification of the two nontrivial 7-cycles of `5x+1`.
-/

namespace Paper2Formalization

open Real Finset
open scoped Classical

/-! ### Part 1: Divergent Orbit Definition, Injectivity, Minimal Odd Prefix, and Admissible Tail -/

/-- A trajectory `(T_d^t(x₀))_{t ≥ 0}` is a divergent orbit in `ℤ_{≥ 1}` if all iterates remain
positive and the trajectory is unbounded above. -/
def IsDivergentOrbit (d : ℤ) (x₀ : ℤ) : Prop :=
  (∀ t : ℕ, 1 ≤ T_d_iter d t x₀) ∧ ∀ B : ℤ, ∃ t : ℕ, B < T_d_iter d t x₀

/-- The iterate map `t ↦ T_d^t(x₀)` of any divergent orbit is injective. -/
theorem divergent_orbit_injective {d x₀ : ℤ} (hdiv : IsDivergentOrbit d x₀) :
    Function.Injective (fun t : ℕ => T_d_iter d t x₀) := by
  intro t₁ t₂ hEq
  dsimp only at hEq
  by_contra hne
  wlog hlt : t₁ < t₂ generalizing t₁ t₂
  · exact this hEq.symm (Ne.symm hne) (by omega)
  set p : ℕ := t₂ - t₁
  have hp : 1 ≤ p := by omega
  have hper : ∀ m : ℕ, T_d_iter d (t₁ + m + p) x₀ = T_d_iter d (t₁ + m) x₀ := by
    intro m
    have hidx1 : t₁ + m + p = m + t₂ := by omega
    have hidx2 : t₁ + m = m + t₁ := by omega
    rw [hidx1, hidx2, T_d_iter_add, T_d_iter_add, ← hEq]
  have hmod : ∀ t : ℕ, ∃ j < t₂, T_d_iter d t x₀ = T_d_iter d j x₀ := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases ht : t < t₂
      · exact ⟨t, ht, rfl⟩
      · have htp : t - p < t := by omega
        obtain ⟨j, hj, hjeq⟩ := ih (t - p) htp
        refine ⟨j, hj, ?_⟩
        have hstep : t = t₁ + (t - t₂) + p := by omega
        have hstep2 : t - p = t₁ + (t - t₂) := by omega
        rw [hstep, hper (t - t₂), ← hstep2, hjeq]
  set B : ℤ := (Finset.range t₂).sup' (Finset.nonempty_range_iff.mpr (by omega))
    (fun j => T_d_iter d j x₀)
  obtain ⟨t, htB⟩ := hdiv.2 B
  obtain ⟨j, hj, hjeq⟩ := hmod t
  have hle : T_d_iter d j x₀ ≤ B :=
    Finset.le_sup' (f := fun j => T_d_iter d j x₀) (Finset.mem_range.mpr hj)
  linarith

/-- Every divergent orbit visits at least one odd integer. -/
theorem divergent_orbit_exists_odd {d x₀ : ℤ} (hdiv : IsDivergentOrbit d x₀) :
    ∃ t : ℕ, T_d_iter d t x₀ % 2 = 1 := by
  by_contra hall
  push_neg at hall
  have heven : ∀ t : ℕ, T_d_iter d t x₀ % 2 = 0 := by
    intro t; have := hall t; omega
  have hle : ∀ t : ℕ, T_d_iter d t x₀ ≤ x₀ := by
    intro t
    induction t with
    | zero => simp [T_d_iter]
    | succ t ih =>
      rw [T_d_iter_succ]
      unfold T_d
      rw [if_pos (heven t)]
      have hpos := hdiv.1 t
      omega
  obtain ⟨t, ht⟩ := hdiv.2 x₀
  linarith [hle t]

/-- Minimal odd iterate index `v` of a divergent orbit. -/
noncomputable def minOddIdx {d x₀ : ℤ} (hdiv : IsDivergentOrbit d x₀) : ℕ :=
  Nat.find (divergent_orbit_exists_odd hdiv)

theorem minOddIdx_odd {d x₀ : ℤ} (hdiv : IsDivergentOrbit d x₀) :
    T_d_iter d (minOddIdx hdiv) x₀ % 2 = 1 :=
  Nat.find_spec (divergent_orbit_exists_odd hdiv)

theorem minOddIdx_prefix_even {d x₀ : ℤ} (hdiv : IsDivergentOrbit d x₀) {t : ℕ}
    (ht : t < minOddIdx hdiv) : T_d_iter d t x₀ % 2 = 0 := by
  have hnot := Nat.find_min (divergent_orbit_exists_odd hdiv) ht
  omega

/-- Exact halving formula on the initial even prefix: `x_t = 2^{v - t} x_v` for `t ≤ v`. -/
theorem minOddIdx_prefix_eq {d x₀ : ℤ} (hdiv : IsDivergentOrbit d x₀) {t : ℕ}
    (ht : t ≤ minOddIdx hdiv) :
    T_d_iter d t x₀ = 2 ^ (minOddIdx hdiv - t) * T_d_iter d (minOddIdx hdiv) x₀ := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le ht
  induction j generalizing t with
  | zero =>
    have htv : t = minOddIdx hdiv := by omega
    subst htv; simp
  | succ j ih =>
    have ht1 : t + 1 ≤ minOddIdx hdiv := by omega
    have hstep := ih ht1 (by omega)
    have hev := minOddIdx_prefix_even hdiv (by omega : t < minOddIdx hdiv)
    have hsucc : T_d_iter d (t + 1) x₀ = T_d_iter d t x₀ / 2 := by
      rw [T_d_iter_succ]; unfold T_d; rw [if_pos hev]
    have h2 : T_d_iter d t x₀ = 2 * T_d_iter d (t + 1) x₀ := by omega
    rw [h2, hstep]
    have hexp : minOddIdx hdiv - t = (minOddIdx hdiv - (t + 1)) + 1 := by omega
    rw [hexp, pow_succ']
    ring

/-- For `d ∈ {1, -1}`, the first odd element `x_v` of any divergent orbit satisfies `x_v ≥ 3`. -/
theorem minOddIdx_ge_three {d x₀ : ℤ} (hd : d = 1 ∨ d = -1) (hdiv : IsDivergentOrbit d x₀) :
    3 ≤ T_d_iter d (minOddIdx hdiv) x₀ := by
  have hpos := hdiv.1 (minOddIdx hdiv)
  have hodd := minOddIdx_odd hdiv
  by_contra hlt
  have h1 : T_d_iter d (minOddIdx hdiv) x₀ = 1 := by omega
  have hinj := divergent_orbit_injective hdiv
  rcases hd with rfl | rfl
  · have hstep2 : T_d_iter 1 (minOddIdx hdiv + 2) x₀ = T_d_iter 1 (minOddIdx hdiv) x₀ := by
      rw [Nat.add_comm (minOddIdx hdiv) 2, T_d_iter_add, h1]; decide
    have := hinj hstep2; omega
  · have hstep1 : T_d_iter (-1) (minOddIdx hdiv + 1) x₀ = T_d_iter (-1) (minOddIdx hdiv) x₀ := by
      rw [Nat.add_comm (minOddIdx hdiv) 1, T_d_iter_add, h1]; decide
    have := hinj hstep1; omega

/-- Full orbit set `O` and post-odd tail set `O' = {x_t : t > v}`. -/
def orbitSet (d x₀ : ℤ) : Set ℤ := Set.range (fun t : ℕ => T_d_iter d t x₀)

noncomputable def orbitTail {d x₀ : ℤ} (hdiv : IsDivergentOrbit d x₀) : Set ℤ :=
  Set.range (fun n : ℕ => T_d_iter d (minOddIdx hdiv + 1 + n) x₀)

/-- Helper: for `d ∈ {1, -1}`, `T_d` maps any odd integer to a non-multiple of `3`,
and preserves `¬ (3 ∣ x)`. -/
theorem T_d_odd_not_div_three {d x : ℤ} (hd : d = 1 ∨ d = -1) (hx : x % 2 = 1) :
    ¬ ((3 : ℤ) ∣ T_d d x) := by
  unfold T_d
  rw [if_neg (by omega)]
  have h2 : 2 * ((3 * x + d) / 2) = 3 * x + d := by
    rcases hd with rfl | rfl <;> omega
  intro h3
  have h3d : (3 : ℤ) ∣ d := by
    rcases h3 with ⟨k, hk⟩
    refine ⟨2 * k - x, ?_⟩
    linarith
  rcases hd with rfl | rfl <;> omega

theorem T_d_preserves_not_div_three {d x : ℤ} (hd : d = 1 ∨ d = -1) (h3 : ¬ ((3 : ℤ) ∣ x)) :
    ¬ ((3 : ℤ) ∣ T_d d x) := by
  by_cases hx : x % 2 = 0
  · unfold T_d; rw [if_pos hx]
    intro h3'; apply h3
    rcases h3' with ⟨k, hk⟩
    refine ⟨2 * k, ?_⟩; omega
  · exact T_d_odd_not_div_three hd (by omega)

/-- The post-odd tail `O'` of any divergent orbit of `T_+` or `T_-` is an admissible set with `A₁ = 1`. -/
theorem admissible_divergent_tail {d x₀ : ℤ} (hd : d = 1 ∨ d = -1) (hdiv : IsDivergentOrbit d x₀) :
    AdmissibleSet d 1 (orbitTail hdiv) where
  A₁_pos := le_rfl
  lower_bound := by
    rintro x ⟨n, rfl⟩
    exact hdiv.1 _
  mapsTo := by
    rintro x ⟨n, rfl⟩
    refine ⟨n + 1, ?_⟩
    dsimp only
    rw [show minOddIdx hdiv + 1 + (n + 1) = (minOddIdx hdiv + 1 + n) + 1 by omega, T_d_iter_succ]
  injOn := by
    rintro x ⟨n₁, rfl⟩ y ⟨n₂, rfl⟩ hEq
    have h1 : T_d_iter d (minOddIdx hdiv + 1 + n₁ + 1) x₀ =
        T_d_iter d (minOddIdx hdiv + 1 + n₂ + 1) x₀ := by
      rwa [T_d_iter_succ, T_d_iter_succ]
    have hidx := divergent_orbit_injective hdiv h1
    have hn : n₁ = n₂ := by omega
    rw [hn]
  not_div_three := by
    rintro x ⟨n, rfl⟩
    induction n with
    | zero =>
      simp only [add_zero, T_d_iter_succ]
      exact T_d_odd_not_div_three hd (minOddIdx_odd hdiv)
    | succ n ih =>
      dsimp only
      rw [show minOddIdx hdiv + 1 + (n + 1) = (minOddIdx hdiv + 1 + n) + 1 by omega, T_d_iter_succ]
      exact T_d_preserves_not_div_three hd ih

/-! ### Part 2: Reusable Mod-6 Shell Capacity Bounds (for both Sections 5 and 6) -/

private theorem card_filter_Icc_mod6 (n r : ℕ) (hr1 : 1 ≤ r) (hr5 : r ≤ 5) :
    ((Finset.Icc (1 : ℤ) (n : ℤ)).filter (fun x => x % 6 = (r : ℤ))).card =
      DivergentWitness.cntMod6 n r := by
  induction n with
  | zero =>
    unfold DivergentWitness.cntMod6
    rw [if_pos (by omega)]
    have : Finset.Icc (1 : ℤ) 0 = ∅ := Finset.Icc_eq_empty (by norm_num)
    simp [this]
  | succ n ih =>
    have hsplit : Finset.Icc (1 : ℤ) ((n + 1 : ℕ) : ℤ) =
        insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (1 : ℤ) (n : ℤ)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : ((n + 1 : ℕ) : ℤ) ∉ Finset.Icc (1 : ℤ) (n : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.filter_insert]
    split_ifs with hmod
    · rw [Finset.card_insert_of_not_mem (fun h => hnotmem (Finset.mem_filter.mp h).1), ih]
      unfold DivergentWitness.cntMod6
      have hmodN : (n + 1) % 6 = r := by exact_mod_cast hmod
      split_ifs <;> omega
    · rw [ih]
      unfold DivergentWitness.cntMod6
      have hmodN : (n + 1) % 6 ≠ r := by
        intro h; apply hmod; exact_mod_cast h
      split_ifs <;> omega

private theorem card_filter_shellI_mod6 (A₁ k r : ℕ) (hA₁ : 1 ≤ A₁) (hk : 1 ≤ k)
    (hr1 : 1 ≤ r) (hr5 : r ≤ 5) :
    ((shellI A₁ k).filter (fun x => x % 6 = (r : ℤ))).card =
      DivergentWitness.inShellMod6 (shellLo A₁ k) r := by
  set Ak := shellLo A₁ k
  have hAk : 1 ≤ Ak := shellLo_pos A₁ k hA₁
  have hsub : Finset.Icc (1 : ℤ) ((Ak - 1 : ℕ) : ℤ) ⊆ Finset.Icc (1 : ℤ) ((2 * Ak - 1 : ℕ) : ℤ) := by
    intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
  have hdiff : shellI A₁ k = Finset.Icc (1 : ℤ) ((2 * Ak - 1 : ℕ) : ℤ) \
      Finset.Icc (1 : ℤ) ((Ak - 1 : ℕ) : ℤ) := by
    ext x
    rw [mem_shellI_iff hk, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc]
    dsimp only [Ak]; omega
  have hfs : (Finset.Icc (1 : ℤ) ((2 * Ak - 1 : ℕ) : ℤ) \
      Finset.Icc (1 : ℤ) ((Ak - 1 : ℕ) : ℤ)).filter (fun x => x % 6 = (r : ℤ)) =
      (Finset.Icc (1 : ℤ) ((2 * Ak - 1 : ℕ) : ℤ)).filter (fun x => x % 6 = (r : ℤ)) \
      (Finset.Icc (1 : ℤ) ((Ak - 1 : ℕ) : ℤ)).filter (fun x => x % 6 = (r : ℤ)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
  rw [hdiff, hfs, Finset.card_sdiff (Finset.filter_subset_filter _ hsub),
      card_filter_Icc_mod6 (2 * Ak - 1) r hr1 hr5, card_filter_Icc_mod6 (Ak - 1) r hr1 hr5]
  rfl

/-- Exact mod-6 upper bound on `e_odd` for any admissible set. -/
theorem e_odd_le_capNonDiv3 {d : ℤ} {A₁ : ℕ} {S : Set ℤ} (hS : AdmissibleSet d A₁ S)
    (k : ℕ) (hk : 1 ≤ k) :
    e_odd A₁ k S ≤ DivergentWitness.capNonDiv3 (shellLo A₁ k) 1 := by
  have hsub : shellOdd A₁ k S ⊆
      (shellI A₁ k).filter (fun x => x % 6 = 1) ∪ (shellI A₁ k).filter (fun x => x % 6 = 5) := by
    intro x hx
    simp only [shellOdd, shellElems, Finset.mem_filter] at hx
    have hnd3 : ¬ ((3 : ℤ) ∣ x) := hS.not_div_three x hx.1.2
    simp only [Finset.mem_union, Finset.mem_filter]
    have h6 : x % 6 = 1 ∨ x % 6 = 5 := by omega
    rcases h6 with h1 | h5
    · left; exact ⟨hx.1.1, h1⟩
    · right; exact ⟨hx.1.1, h5⟩
  have hdisj : Disjoint ((shellI A₁ k).filter (fun x => x % 6 = 1))
      ((shellI A₁ k).filter (fun x => x % 6 = 5)) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_filter] at h1 h2; omega
  calc
    e_odd A₁ k S ≤ _ := Finset.card_le_card hsub
    _ = ((shellI A₁ k).filter (fun x => x % 6 = 1)).card +
        ((shellI A₁ k).filter (fun x => x % 6 = 5)).card := Finset.card_union_of_disjoint hdisj
    _ = DivergentWitness.inShellMod6 (shellLo A₁ k) 1 +
        DivergentWitness.inShellMod6 (shellLo A₁ k) 5 := by
          have h1 := card_filter_shellI_mod6 A₁ k 1 hS.A₁_pos hk (by omega) (by omega)
          have h5 := card_filter_shellI_mod6 A₁ k 5 hS.A₁_pos hk (by omega) (by omega)
          norm_num at h1 h5; rw [h1, h5]
    _ = DivergentWitness.capNonDiv3 (shellLo A₁ k) 1 := rfl

/-- Exact mod-6 upper bound on `e_even` for any admissible set. -/
theorem e_even_le_capNonDiv3 {d : ℤ} {A₁ : ℕ} {S : Set ℤ} (hS : AdmissibleSet d A₁ S)
    (k : ℕ) (hk : 1 ≤ k) :
    e_even A₁ k S ≤ DivergentWitness.capNonDiv3 (shellLo A₁ k) 0 := by
  have hsub : shellEven A₁ k S ⊆
      (shellI A₁ k).filter (fun x => x % 6 = 2) ∪ (shellI A₁ k).filter (fun x => x % 6 = 4) := by
    intro x hx
    simp only [shellEven, shellElems, Finset.mem_filter] at hx
    have hnd3 : ¬ ((3 : ℤ) ∣ x) := hS.not_div_three x hx.1.2
    simp only [Finset.mem_union, Finset.mem_filter]
    have h6 : x % 6 = 2 ∨ x % 6 = 4 := by omega
    rcases h6 with h2 | h4
    · left; exact ⟨hx.1.1, h2⟩
    · right; exact ⟨hx.1.1, h4⟩
  have hdisj : Disjoint ((shellI A₁ k).filter (fun x => x % 6 = 2))
      ((shellI A₁ k).filter (fun x => x % 6 = 4)) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_filter] at h1 h2; omega
  calc
    e_even A₁ k S ≤ _ := Finset.card_le_card hsub
    _ = ((shellI A₁ k).filter (fun x => x % 6 = 2)).card +
        ((shellI A₁ k).filter (fun x => x % 6 = 4)).card := Finset.card_union_of_disjoint hdisj
    _ = DivergentWitness.inShellMod6 (shellLo A₁ k) 2 +
        DivergentWitness.inShellMod6 (shellLo A₁ k) 4 := by
          have h2 := card_filter_shellI_mod6 A₁ k 2 hS.A₁_pos hk (by omega) (by omega)
          have h4 := card_filter_shellI_mod6 A₁ k 4 hS.A₁_pos hk (by omega) (by omega)
          norm_num at h2 h4; rw [h2, h4]
    _ = DivergentWitness.capNonDiv3 (shellLo A₁ k) 0 := rfl

/-- Closed-form mod-6 shell upper bounds (Section 6.2):
`e_odd ≤ (A_k + 2) / 3` and `e_tot ≤ (2 A_k + 1) / 3` for every `A_k ≥ 1`. -/
theorem e_odd_le_mod6 {d : ℤ} {A₁ : ℕ} {S : Set ℤ} (hS : AdmissibleSet d A₁ S)
    (k : ℕ) (hk : 1 ≤ k) :
    e_odd A₁ k S ≤ (shellLo A₁ k + 2) / 3 := by
  refine le_trans (e_odd_le_capNonDiv3 hS k hk) ?_
  have hpos : 1 ≤ shellLo A₁ k := shellLo_pos A₁ k hS.A₁_pos
  unfold DivergentWitness.capNonDiv3 DivergentWitness.inShellMod6 DivergentWitness.cntMod6
  simp only [beq_self_eq_true, ↓reduceIte]
  split_ifs <;> omega

theorem e_tot_le_mod6 {d : ℤ} {A₁ : ℕ} {S : Set ℤ} (hS : AdmissibleSet d A₁ S)
    (k : ℕ) (hk : 1 ≤ k) :
    e_tot A₁ k S ≤ (2 * shellLo A₁ k + 1) / 3 := by
  rw [e_tot_eq_even_add_odd]
  refine le_trans (Nat.add_le_add (e_even_le_capNonDiv3 hS k hk) (e_odd_le_capNonDiv3 hS k hk)) ?_
  have hpos : 1 ≤ shellLo A₁ k := shellLo_pos A₁ k hS.A₁_pos
  have hcnt : ∀ n r : ℕ, 1 ≤ r → r ≤ 5 →
      DivergentWitness.cntMod6 n r = (n + (6 - r)) / 6 := by
    intro n r hr1 hr5; unfold DivergentWitness.cntMod6; split_ifs <;> omega
  unfold DivergentWitness.capNonDiv3 DivergentWitness.inShellMod6
  simp only [beq_self_eq_true, ↓reduceIte, show ((0 : ℕ) == 1) = false by rfl, Bool.false_eq_true]
  rw [hcnt _ 1 (by omega) (by omega), hcnt _ 1 (by omega) (by omega),
      hcnt _ 2 (by omega) (by omega), hcnt _ 2 (by omega) (by omega),
      hcnt _ 4 (by omega) (by omega), hcnt _ 4 (by omega) (by omega),
      hcnt _ 5 (by omega) (by omega), hcnt _ 5 (by omega) (by omega)]
  omega

/-! ### Part 3: Soundness of the Pure-`Init` 320-Shell Shift-DP Witness (`DivergentWitness`) -/

private theorem stepSlice_length (xs : List ℕ) (prev : ℕ) :
    (DivergentWitness.stepSlice xs prev).length = xs.length + 1 := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x rest ih => simp [DivergentWitness.stepSlice, ih]

private theorem stepSlice_getD (xs : List ℕ) (prev j : ℕ) :
    (DivergentWitness.stepSlice xs prev).getD j 0 =
      if j ≤ xs.length then
        (xs.getD j 0 + (if j = 0 then prev else xs.getD (j - 1) 0) + 1) / 2
      else 0 := by
  induction xs generalizing prev j with
  | nil =>
    cases j with
    | zero => simp [DivergentWitness.stepSlice]
    | succ j' => simp [DivergentWitness.stepSlice]
  | cons x rest ih =>
    cases j with
    | zero => simp [DivergentWitness.stepSlice]
    | succ j' =>
      simp only [DivergentWitness.stepSlice, List.getD_cons_succ, List.length_cons,
        Nat.succ_le_succ_iff, Nat.add_eq_zero, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      rw [ih x j']
      split_ifs with h1 h2
      · cases j' with
        | zero => simp
        | succ _ => simp at h2
      · cases j' with
        | zero => omega
        | succ j'' => simp
      · rfl

private theorem rowGet_stepActive (rmin : ℕ) (st : ℕ × List ℕ) (r : ℕ)
    (hlo : 1 ≤ st.1) (hdrop : max st.1 rmin - st.1 ≤ st.2.length) :
    DivergentWitness.rowGet (DivergentWitness.stepActive rmin st) r =
      if r < max st.1 rmin then 0
      else (DivergentWitness.rowGet st r + DivergentWitness.rowGet st (r - 1) + 1) / 2 := by
  unfold DivergentWitness.rowGet DivergentWitness.stepActive
  dsimp only
  by_cases hlt : r < max st.1 rmin
  · rw [if_pos hlt, if_pos hlt]
  · rw [if_neg hlt, if_neg hlt]
    set lo' := max st.1 rmin
    set d := lo' - st.1
    set prev := if d == 0 then 0 else st.2.getD (d - 1) 0
    have hge : lo' ≤ r := Nat.le_of_not_lt hlt
    rw [stepSlice_getD, List.length_drop]
    have hget_drop : ∀ k, (st.2.drop d).getD k 0 = st.2.getD (d + k) 0 := by
      intro k
      simp [List.getD, List.getElem?_drop]
    by_cases hle : r - lo' ≤ st.2.length - d
    · rw [if_pos hle, hget_drop]
      have h1 : st.1 ≤ r := le_trans (le_max_left _ _) hge
      have hidx1 : d + (r - lo') = r - st.1 := by omega
      rw [hidx1, if_neg (by omega : ¬ r < st.1)]
      congr 2
      by_cases hj0 : r - lo' = 0
      · rw [if_pos hj0]
        have hreq : r = lo' := by omega
        subst hreq
        dsimp only [prev]
        by_cases hd0 : d = 0
        · simp only [hd0, beq_self_eq_true, ↓reduceIte]
          have hloeq : lo' = st.1 := by omega
          rw [hloeq, if_pos (by omega)]
        · have hne : (d == 0) = false := beq_false_of_ne hd0
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          have hlt1 : ¬ lo' - 1 < st.1 := by omega
          rw [if_neg hlt1, show d - 1 = lo' - 1 - st.1 by dsimp only [d, lo']; omega]
      · rw [if_neg hj0, hget_drop]
        have hlt1 : ¬ r - 1 < st.1 := by omega
        rw [if_neg hlt1, show d + (r - lo' - 1) = r - 1 - st.1 by dsimp only [d, lo']; omega]
    · rw [if_neg hle]
      have hgt1 : st.2.length ≤ r - st.1 := by omega
      have hgt2 : st.2.length ≤ (r - 1) - st.1 := by omega
      have hzero : ∀ idx, st.2.length ≤ idx → st.2.getD idx 0 = 0 := by
        intro idx hidx
        simp [List.getD, List.getElem?_eq_none hidx]
      have hA : (if r < st.1 then 0 else st.2.getD (r - st.1) 0) = 0 := by
        split_ifs
        · rfl
        · exact hzero _ hgt1
      have hB : (if r - 1 < st.1 then 0 else st.2.getD (r - 1 - st.1) 0) = 0 := by
        split_ifs
        · rfl
        · exact hzero _ hgt2
      rw [hA, hB]

private theorem shiftRMin_le_self (s t : ℕ) (ht : 1 ≤ t) :
    DivergentWitness.shiftRMin s t ≤ t := by
  unfold DivergentWitness.shiftRMin DivergentWitness.shiftA_lo DivergentWitness.shiftA_hi
    DivergentWitness.shiftDelta DivergentWitness.shiftQ
  dsimp only
  split_ifs <;> omega

private theorem shiftState_span (s t : ℕ) :
    (DivergentWitness.shiftState s t).1 + (DivergentWitness.shiftState s t).2.length = t + 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    cases t with
    | zero => rfl
    | succ t' =>
      change (DivergentWitness.stepActive (DivergentWitness.shiftRMin s (t' + 2))
        (DivergentWitness.shiftState s (t' + 1))).1 +
        (DivergentWitness.stepActive (DivergentWitness.shiftRMin s (t' + 2))
        (DivergentWitness.shiftState s (t' + 1))).2.length = t' + 3
      unfold DivergentWitness.stepActive
      dsimp only
      rw [stepSlice_length, List.length_drop]
      have hrm := shiftRMin_le_self s (t' + 2) (by omega)
      omega

private theorem shiftState_lo_pos (s t : ℕ) (ht : 1 ≤ t) :
    1 ≤ (DivergentWitness.shiftState s t).1 := by
  induction t with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero => exact le_rfl
    | succ t' =>
      change 1 ≤ max (DivergentWitness.shiftState s (t' + 1)).1 (DivergentWitness.shiftRMin s (t' + 2))
      exact le_trans (ih (by omega)) (le_max_left _ _)

private theorem listSumW_eq_sum_range (xs : List ℕ) :
    DivergentWitness.listSumW xs = ∑ j ∈ Finset.range xs.length, xs.getD j 0 := by
  induction xs with
  | nil => simp [DivergentWitness.listSumW]
  | cons x rest ih =>
    simp only [DivergentWitness.listSumW, List.length_cons, Finset.sum_range_succ',
      List.getD_cons_zero, List.getD_cons_succ, ih]
    ring

private theorem sum_rowGet_eq_listSumW (s t : ℕ) :
    ∑ r ∈ Finset.range (t + 1), DivergentWitness.rowGet (DivergentWitness.shiftState s t) r =
      DivergentWitness.listSumW (DivergentWitness.shiftState s t).2 := by
  set st := DivergentWitness.shiftState s t
  have hspan : st.1 + st.2.length = t + 1 := shiftState_span s t
  rw [listSumW_eq_sum_range]
  have hsplit : Finset.range (t + 1) =
      Finset.range st.1 ∪ (Finset.range st.2.length).image (fun j => st.1 + j) := by
    ext r
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hr
      by_cases hlt : r < st.1
      · left; exact hlt
      · right; exact ⟨r - st.1, by omega, by omega⟩
    · rintro (hlt | ⟨j, hj, rfl⟩) <;> omega
  have hdisj : Disjoint (Finset.range st.1)
      ((Finset.range st.2.length).image (fun j => st.1 + j)) := by
    rw [Finset.disjoint_left]; intro r h1 h2
    simp only [Finset.mem_range, Finset.mem_image] at h1 h2
    rcases h2 with ⟨j, _, rfl⟩; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hzero : ∑ r ∈ Finset.range st.1, DivergentWitness.rowGet st r = 0 := by
    apply Finset.sum_eq_zero; intro r hr
    unfold DivergentWitness.rowGet; rw [if_pos (Finset.mem_range.mp hr)]
  rw [hzero, zero_add, Finset.sum_image (fun _ _ _ _ h => by omega)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold DivergentWitness.rowGet
  rw [if_neg (by omega), Nat.add_sub_cancel_left]

private theorem shiftTableAux_getD_ge1 (s rem t : ℕ) (ht : 1 ≤ t) (accRev : List ℕ)
    (hacc : accRev.length = t)
    (hacc_vals : ∀ j < t, accRev.reverse.getD j 0 =
      DivergentWitness.listSumW (DivergentWitness.shiftState s j).2) :
    (DivergentWitness.shiftTableAux s rem t (DivergentWitness.shiftState s t) accRev).length =
      t + rem + 1 ∧
    ∀ j ≤ t + rem,
      (DivergentWitness.shiftTableAux s rem t (DivergentWitness.shiftState s t) accRev).getD j 0 =
        DivergentWitness.listSumW (DivergentWitness.shiftState s j).2 := by
  induction rem generalizing t accRev with
  | zero =>
    unfold DivergentWitness.shiftTableAux
    have hrev : (DivergentWitness.listSumW (DivergentWitness.shiftState s t).2 :: accRev).reverse =
        accRev.reverse ++ [DivergentWitness.listSumW (DivergentWitness.shiftState s t).2] := by
      simp [List.reverse_cons]
    rw [hrev]
    refine ⟨by simp [hacc], fun j hj => ?_⟩
    by_cases hlt : j < t
    · have hjlen : j < accRev.reverse.length := by simp [hacc, hlt]
      have hget : (accRev.reverse ++ [DivergentWitness.listSumW (DivergentWitness.shiftState s t).2]).getD j 0 =
          accRev.reverse.getD j 0 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hjlen]
      rw [hget]; exact hacc_vals j hlt
    · have hjeq : j = t := by omega
      have hlen : accRev.reverse.length = t := by simp [hacc]
      rw [hjeq]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hlen.le, hlen]
  | succ rem ih =>
    unfold DivergentWitness.shiftTableAux
    have hstep : DivergentWitness.stepActive (DivergentWitness.shiftRMin s (t + 1))
        (DivergentWitness.shiftState s t) = DivergentWitness.shiftState s (t + 1) := by
      obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      rfl
    rw [hstep]
    have hih := ih (t + 1) (by omega)
      (DivergentWitness.listSumW (DivergentWitness.shiftState s t).2 :: accRev)
      (by simp [hacc])
      (fun j hj => by
        rw [List.reverse_cons]
        by_cases hlt : j < t
        · have hjlen : j < accRev.reverse.length := by simp [hacc, hlt]
          have hget : (accRev.reverse ++ [DivergentWitness.listSumW (DivergentWitness.shiftState s t).2]).getD j 0 =
              accRev.reverse.getD j 0 := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hjlen]
          rw [hget]; exact hacc_vals j hlt
        · have hjeq : j = t := by omega
          have hlen : accRev.reverse.length = t := by simp [hacc]
          rw [hjeq]
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hlen.le, hlen])
    constructor
    · rw [hih.1]; omega
    · intro j hj; exact hih.2 j (by omega)

private theorem shiftTable_getD (s Lmax L : ℕ) (hL : L ≤ Lmax) :
    (DivergentWitness.shiftTable s Lmax).getD L 0 =
      DivergentWitness.listSumW (DivergentWitness.shiftState s L).2 := by
  cases Lmax with
  | zero =>
    have : L = 0 := by omega
    subst this; rfl
  | succ m =>
    unfold DivergentWitness.shiftTable
    have h1 : (1, [DivergentWitness.shiftS / 2]) = DivergentWitness.shiftState s 1 := rfl
    rw [h1]
    have hres := shiftTableAux_getD_ge1 s m 1 le_rfl [DivergentWitness.shiftS] rfl (fun j hj => by
      have : j = 0 := by omega
      subst this; rfl)
    exact hres.2 L (by omega)

/-- Shift-DP soundness: every word surviving `shiftRMin s` through step `t` with weight `r` is
bounded by `2^t * rowGet (shiftState s t) r / shiftS`. -/
private def survShift (s t : ℕ) (w : List Bool) : Prop :=
  w.head? = some true ∧ ∀ j, 1 ≤ j → j ≤ t → DivergentWitness.shiftRMin s j ≤ oddCount (w.take j)

private theorem survShift_card_le_rowGet (s t r : ℕ) (ht : 1 ≤ t) :
    (((allWords t).filter (fun w => survShift s t w ∧ oddCount w = r)).card : ℝ) *
        (DivergentWitness.shiftS : ℝ) ≤
      (2 : ℝ) ^ t * (DivergentWitness.rowGet (DivergentWitness.shiftState s t) r : ℝ) := by
  induction t generalizing r with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero =>
      change (((allWords 1).filter (fun w => survShift s 1 w ∧ oddCount w = r)).card : ℝ) *
          (DivergentWitness.shiftS : ℝ) ≤
        (2 : ℝ) ^ 1 * (DivergentWitness.rowGet (DivergentWitness.shiftState s 1) r : ℝ)
      -- Base `t = 1`: only `w = [true]` has `w.head? = some true`
      by_cases hr1 : r = 1
      · subst hr1
        have hcard : ((allWords 1).filter (fun w => survShift s 1 w ∧ oddCount w = 1)).card ≤ 1 := by
          have hsub : (allWords 1).filter (fun w => survShift s 1 w ∧ oddCount w = 1) ⊆ {[true]} := by
            intro w hw
            have hlen := (mem_allWords_iff 1 w).mp (Finset.mem_filter.mp hw).1
            have hhd := (Finset.mem_filter.mp hw).2.1.1
            cases w with
            | nil => simp at hlen
            | cons b rest =>
              cases rest with
              | nil => simp at hhd; subst hhd; simp
              | cons _ _ => simp at hlen
          exact le_trans (Finset.card_le_card hsub) (by simp)
        have hrow : DivergentWitness.rowGet (DivergentWitness.shiftState s 1) 1 =
            DivergentWitness.shiftS / 2 := by
          unfold DivergentWitness.rowGet DivergentWitness.shiftState; simp
        rw [hrow]
        have hS2 : 2 * (DivergentWitness.shiftS / 2) = DivergentWitness.shiftS := by
          unfold DivergentWitness.shiftS
          rw [show (2 : ℕ) ^ 40 = 2 * 2 ^ 39 by rfl, Nat.mul_div_right _ (by omega)]
        have hcardR : (((allWords 1).filter (fun w => survShift s 1 w ∧ oddCount w = 1)).card : ℝ) ≤ 1 := by
          exact_mod_cast hcard
        have hS2R : (2 : ℝ) * ((DivergentWitness.shiftS / 2 : ℕ) : ℝ) = (DivergentWitness.shiftS : ℝ) := by
          exact_mod_cast hS2
        rw [pow_one, hS2R]
        simpa using mul_le_mul_of_nonneg_right hcardR (Nat.cast_nonneg DivergentWitness.shiftS)
      · have hemp : (allWords 1).filter (fun w => survShift s 1 w ∧ oddCount w = r) = ∅ := by
          ext w; simp only [Finset.mem_filter, mem_allWords_iff, Finset.not_mem_empty, iff_false]
          rintro ⟨hlen, ⟨hhd, _⟩, hodd⟩
          cases w with
          | nil => simp at hlen
          | cons b rest =>
            cases rest with
            | nil => simp at hhd; subst hhd; simp [oddCount_cons_true, oddCount_nil] at hodd; omega
            | cons _ _ => simp at hlen
        rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul]; positivity
    | succ t' =>
      set m := t' + 1
      have hm1 : 1 ≤ m := by omega
      have hstate : DivergentWitness.shiftState s (m + 1) =
          DivergentWitness.stepActive (DivergentWitness.shiftRMin s (m + 1))
            (DivergentWitness.shiftState s m) := rfl
      have hspan := shiftState_span s m
      have hrm := shiftRMin_le_self s (m + 1) (by omega)
      have hdrop : max (DivergentWitness.shiftState s m).1 (DivergentWitness.shiftRMin s (m + 1)) -
          (DivergentWitness.shiftState s m).1 ≤ (DivergentWitness.shiftState s m).2.length := by
        omega
      rw [hstate, rowGet_stepActive _ _ r (shiftState_lo_pos s m hm1) hdrop]
      by_cases hlt : r < max (DivergentWitness.shiftState s m).1 (DivergentWitness.shiftRMin s (m + 1))
      · rw [if_pos hlt, Nat.cast_zero, mul_zero]
        -- Show no surviving word of length `m + 1` can have `oddCount = r`:
        -- Either `r < shiftRMin s (m + 1)` (violates step `m + 1`), or `r < (shiftState s m).1`
        -- (implies `oddCount (w.take m) ≤ r < (shiftState s m).1`, so `ih` gives count = 0!).
        have hzero_card : ((allWords (m + 1)).filter (fun w => survShift s (m + 1) w ∧ oddCount w = r)).card = 0 := by
          by_cases hlt1 : r < DivergentWitness.shiftRMin s (m + 1)
          · rw [Finset.card_eq_zero]; ext w
            simp only [Finset.mem_filter, mem_allWords_iff, Finset.not_mem_empty, iff_false]
            rintro ⟨hlen, ⟨_, hsurv⟩, hodd⟩
            have hstep := hsurv (m + 1) (by omega) le_rfl
            rw [List.take_of_length_le hlen.le, hodd] at hstep; omega
          · have hlt2 : r < (DivergentWitness.shiftState s m).1 := by omega
            have hprefix_zero : ∀ r' ≤ r,
                ((allWords m).filter (fun u => survShift s m u ∧ oddCount u = r')).card = 0 := by
              intro r' hr'
              have hih := ih r' hm1
              have hrow0 : DivergentWitness.rowGet (DivergentWitness.shiftState s m) r' = 0 := by
                unfold DivergentWitness.rowGet; rw [if_pos (by omega)]
              rw [hrow0, Nat.cast_zero, mul_zero] at hih
              have hSpos : (0 : ℝ) < (DivergentWitness.shiftS : ℝ) := by
                unfold DivergentWitness.shiftS; positivity
              have hc0 : (((allWords m).filter (fun u => survShift s m u ∧ oddCount u = r')).card : ℝ) ≤ 0 := by
                by_contra hpos; push_neg at hpos
                exact absurd hih (not_le_of_gt (mul_pos hpos hSpos))
              have : ((allWords m).filter (fun u => survShift s m u ∧ oddCount u = r')).card = 0 := by
                exact_mod_cast le_antisymm hc0 (Nat.cast_nonneg _)
              exact this
            rw [Finset.card_eq_zero]; ext w
            simp only [Finset.mem_filter, mem_allWords_iff, Finset.not_mem_empty, iff_false]
            rintro ⟨hlen, hsurv, hodd⟩
            set u := w.take m
            have hulen : u.length = m := by simp [u, hlen]
            have hu_surv : survShift s m u := by
              refine ⟨?_, fun j hj1 hjm => ?_⟩
              · cases w with
                | nil => simp at hlen
                | cons b rest =>
                  obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
                  simpa [u, hm', List.take_succ_cons] using hsurv.1
              · have htk : u.take j = w.take j := by simp [u, List.take_take, min_eq_left hjm]
                rw [htk]; exact hsurv.2 j hj1 (by omega)
            have hu_odd : oddCount u ≤ r := by
              have hsplit : w = u ++ w.drop m := (List.take_append_drop m w).symm
              have := congrArg oddCount hsplit
              rw [oddCount_append, hodd] at this; omega
            have hmem : u ∈ (allWords m).filter (fun v => survShift s m v ∧ oddCount v = oddCount u) :=
              Finset.mem_filter.mpr ⟨(mem_allWords_iff m u).mpr hulen, hu_surv, rfl⟩
            have hcard0 := hprefix_zero (oddCount u) hu_odd
            rw [Finset.card_eq_zero] at hcard0
            rw [hcard0] at hmem; exact Finset.not_mem_empty _ hmem
        rw [hzero_card, Nat.cast_zero, zero_mul]
      · rw [if_neg hlt]
        -- Split `w = u ++ [false]` (`oddCount u = r`) and `w = u ++ [true]` (`oddCount u + 1 = r`)
        set F := (allWords (m + 1)).filter (fun w => survShift s (m + 1) w ∧ oddCount w = r)
        set F0 := (allWords m).filter (fun u => survShift s m u ∧ oddCount u = r)
        set F1 := if r = 0 then ∅ else (allWords m).filter (fun u => survShift s m u ∧ oddCount u = r - 1)
        have hF_sub : F ⊆ F0.image (· ++ [false]) ∪ F1.image (· ++ [true]) := by
          intro w hw
          simp only [F, Finset.mem_filter, mem_allWords_iff] at hw
          rcases hw with ⟨hlen, hsurv, hodd⟩
          set u := w.take m
          have hulen : u.length = m := by simp [u, hlen]
          have hdrop_len : (w.drop m).length = 1 := by simp [hlen]
          obtain ⟨bit, hbit⟩ : ∃ bit : Bool, w.drop m = [bit] := by
            cases hd : w.drop m with
            | nil => simp [hd] at hdrop_len
            | cons b rest =>
              cases rest with
              | nil => exact ⟨b, rfl⟩
              | cons _ _ => simp [hd] at hdrop_len
          have hw_eq : w = u ++ [bit] := by rw [← hbit]; exact (List.take_append_drop m w).symm
          have hu_surv : survShift s m u := by
            refine ⟨?_, fun j hj1 hjm => ?_⟩
            · cases hu : u with
              | nil => simp [hu] at hulen; omega
              | cons b rest =>
                have h1 := hsurv.1
                rw [hw_eq, hu] at h1
                simpa using h1
            · have htk : u.take j = w.take j := by simp [u, List.take_take, min_eq_left hjm]
              rw [htk]; exact hsurv.2 j hj1 (by omega)
          simp only [Finset.mem_union, Finset.mem_image]
          cases bit
          · left
            refine ⟨u, ?_, hw_eq.symm⟩
            simp only [F0, Finset.mem_filter, mem_allWords_iff]
            refine ⟨hulen, hu_surv, ?_⟩
            rw [hw_eq, oddCount_append, oddCount_cons_false, oddCount_nil] at hodd
            omega
          · right
            have hr0 : r ≠ 0 := by
              rw [hw_eq, oddCount_append, oddCount_cons_true, oddCount_nil] at hodd; omega
            refine ⟨u, ?_, hw_eq.symm⟩
            simp only [F1, hr0, ↓reduceIte, Finset.mem_filter, mem_allWords_iff]
            refine ⟨hulen, hu_surv, ?_⟩
            rw [hw_eq, oddCount_append, oddCount_cons_true, oddCount_nil] at hodd
            omega
        have hcard_le : F.card ≤ F0.card + F1.card := by
          calc
            F.card ≤ (F0.image (· ++ [false]) ∪ F1.image (· ++ [true])).card := Finset.card_le_card hF_sub
            _ ≤ (F0.image (· ++ [false])).card + (F1.image (· ++ [true])).card := Finset.card_union_le _ _
            _ ≤ F0.card + F1.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
        have hF0 := ih r hm1
        have hF1 : (F1.card : ℝ) * (DivergentWitness.shiftS : ℝ) ≤
            (2 : ℝ) ^ m * (DivergentWitness.rowGet (DivergentWitness.shiftState s m) (r - 1) : ℝ) := by
          by_cases hr0 : r = 0
          · simp only [F1, hr0, ↓reduceIte, Finset.card_empty, Nat.cast_zero, zero_mul]; positivity
          · simp only [F1, hr0, ↓reduceIte]; exact ih (r - 1) hm1
        have hcardR : (F.card : ℝ) ≤ (F0.card : ℝ) + (F1.card : ℝ) := by exact_mod_cast hcard_le
        have hceil : ∀ a : ℕ, (a : ℝ) / 2 ≤ (((a + 1) / 2 : ℕ) : ℝ) := by
          intro a; have : a ≤ 2 * ((a + 1) / 2) := by omega
          have hR : (a : ℝ) ≤ 2 * (((a + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        have hSnn : (0 : ℝ) ≤ (DivergentWitness.shiftS : ℝ) := by positivity
        have hstep1 : (F.card : ℝ) * (DivergentWitness.shiftS : ℝ) ≤
            (2 : ℝ) ^ m * ((DivergentWitness.rowGet (DivergentWitness.shiftState s m) r : ℝ) +
              (DivergentWitness.rowGet (DivergentWitness.shiftState s m) (r - 1) : ℝ)) := by
          have hm := mul_le_mul_of_nonneg_right hcardR hSnn
          linarith only [hm, hF0, hF1]
        have hstep2 := hceil (DivergentWitness.rowGet (DivergentWitness.shiftState s m) r +
            DivergentWitness.rowGet (DivergentWitness.shiftState s m) (r - 1))
        push_cast at hstep2
        have hm2 := mul_le_mul_of_nonneg_left hstep2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1))
        have hmul_eq : (2 : ℝ) ^ (m + 1) * (((DivergentWitness.rowGet (DivergentWitness.shiftState s m) r : ℝ) +
            (DivergentWitness.rowGet (DivergentWitness.shiftState s m) (r - 1) : ℝ)) / 2) =
            (2 : ℝ) ^ m * ((DivergentWitness.rowGet (DivergentWitness.shiftState s m) r : ℝ) +
            (DivergentWitness.rowGet (DivergentWitness.shiftState s m) (r - 1) : ℝ)) := by
          rw [pow_succ']; ring
        linarith only [hstep1, hm2, hmul_eq]

/-- Soundness of `shiftRMin s t` for any `V_odd` slope-cone word with `ε ≤ 10^{-5}`. -/
private theorem V_odd_subset_survShift {d : ℤ} (hd : d = 1 ∨ d = -1)
    (k s L : ℕ) (hk : 1 ≤ k) (hs : s ≤ k - 1) (_hL1 : 1 ≤ L)
    (heps : L * 100000 ≤ 3 * 2 ^ (min (k - 1 - s) 30)) :
    V_odd L (shellLo 1 (k - s)) (2 * shellLo 1 k - 1) d ⊆
      (allWords L).filter (survShift s L) := by
  intro w hw
  have hw1 : w ∈ V_odd L (shellLo 1 (k - s)) (2 * shellLo 1 k - 1) 1 := by
    rcases hd with rfl | rfl
    · exact hw
    · exact V_odd_neg_one_subset_pos_one _ _ _ hw
  rw [mem_V_odd_iff] at hw1
  rcases hw1 with ⟨hlen, hhead, hcone⟩
  refine Finset.mem_filter.mpr ⟨(mem_allWords_iff L w).mpr hlen, hhead, ?_⟩
  intro t ht1 htL
  have hct := hcone t ht1 htL
  simp only [le_refl, ↓reduceIte, one_mul] at hct
  set r := oddCount (w.take t)
  have hr_ge1 : 1 ≤ r := by
    cases w with
    | nil => simp at hhead
    | cons b rest =>
      simp at hhead; subst hhead
      obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      simp [r, List.take_succ_cons, oddCount_cons_true]
  set Alow := shellLo 1 (k - s)
  set Ak := shellLo 1 k
  have hAlow_eq : Alow = 2 ^ (k - 1 - s) := by
    unfold Alow shellLo; simp only [mul_one]; congr 1; omega
  have hAk_eq : Ak = 2 ^ s * Alow := shellLo_sub_shift 1 k s hk hs
  have hmin_le : 2 ^ min (k - 1 - s) 30 ≤ Alow := by
    rw [hAlow_eq]; exact Nat.pow_le_pow_right (by decide) (min_le_left _ _)
  have heps_full : L * 100000 ≤ 3 * Alow := le_trans heps (Nat.mul_le_mul_left 3 hmin_le)
  have hAlow_pos : (0 : ℝ) < (Alow : ℝ) := by exact_mod_cast shellLo_pos 1 (k - s) le_rfl
  have hL_div : (L : ℝ) / (3 * (Alow : ℝ)) ≤ 1 / 100000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (L : ℝ) * 100000 ≤ 3 * (Alow : ℝ) := by exact_mod_cast heps_full
    linarith
  have hctR : (3 * (Alow : ℝ) - (L : ℝ)) * (2 : ℝ) ^ t ≤
      (3 * ((2 * Ak - 1 : ℕ) : ℝ)) * (3 : ℝ) ^ r := by exact_mod_cast hct
  have hB_le : ((2 * Ak - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (s + 1) * (Alow : ℝ) := by
    have h1 : 2 * Ak - 1 ≤ 2 ^ (s + 1) * Alow := by
      rw [hAk_eq, pow_succ', mul_assoc]; omega
    exact_mod_cast h1
  have h3pow : (1 - 1 / 100000 : ℝ) * (2 : ℝ) ^ t ≤ (2 : ℝ) ^ (s + 1) * (3 : ℝ) ^ r := by
    have hL1 : (1 - 1 / 100000 : ℝ) * (3 * (Alow : ℝ)) ≤ 3 * (Alow : ℝ) - (L : ℝ) := by
      have : (L : ℝ) ≤ (3 * (Alow : ℝ)) / 100000 := by
        rw [le_div_iff₀ (by norm_num)]
        have hL10 : (L : ℝ) * 100000 ≤ 3 * (Alow : ℝ) := by exact_mod_cast heps_full
        linarith
      linarith
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
    have hR1 : (3 * ((2 * Ak - 1 : ℕ) : ℝ)) * (3 : ℝ) ^ r ≤
        (3 * (Alow : ℝ)) * ((2 : ℝ) ^ (s + 1) * (3 : ℝ) ^ r) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB_le (by norm_num : (0 : ℝ) ≤ 3))
        (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ r)
      linarith
    have h3A_pos : (0 : ℝ) < 3 * (Alow : ℝ) := by positivity
    nlinarith
  -- Take logarithms base 3
  have hlog := Real.log_le_log (by positivity) h3pow
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  have hl3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog_err : -(10000 / 10 ^ 9 : ℝ) * Real.log 3 ≤ Real.log (1 - 1 / 100000 : ℝ) := by
    have htiny := log_one_sub_tiny (x := (1 / 100000 : ℝ)) (by rw [abs_of_pos (by norm_num)]; norm_num)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100000)] at htiny
    have hl3 := log_three_bounds.1
    linarith [htiny.1]
  have hr_real : α * (t : ℝ) - α * ((s + 1 : ℕ) : ℝ) - 10000 / 10 ^ 9 ≤ (r : ℝ) := by
    unfold α
    have h1 : (t : ℝ) * Real.log 2 - ((s + 1 : ℕ) : ℝ) * Real.log 2 -
        (10000 / 10 ^ 9 : ℝ) * Real.log 3 ≤ (r : ℝ) * Real.log 3 := by
      push_cast at hlog ⊢; linarith
    have h2 := (div_le_iff₀ hl3_pos).mpr h1
    have heq : ((t : ℝ) * Real.log 2 - ((s + 1 : ℕ) : ℝ) * Real.log 2 -
        (10000 / 10 ^ 9 : ℝ) * Real.log 3) / Real.log 3 =
        (Real.log 2 / Real.log 3) * (t : ℝ) - (Real.log 2 / Real.log 3) * ((s + 1 : ℕ) : ℝ) -
        10000 / 10 ^ 9 := by field_simp [hl3_pos.ne']; ring
    linarith
  have hα := α_bounds
  have hr_nat_ineq : (DivergentWitness.shiftA_lo : ℝ) * (t : ℝ) -
      (DivergentWitness.shiftA_hi : ℝ) * ((s + 1 : ℕ) : ℝ) -
      (DivergentWitness.shiftDelta : ℝ) ≤ (r : ℝ) * (DivergentWitness.shiftQ : ℝ) := by
    unfold DivergentWitness.shiftA_lo DivergentWitness.shiftA_hi DivergentWitness.shiftDelta
      DivergentWitness.shiftQ
    have h1 : (630929753 / 10 ^ 9 : ℝ) * (t : ℝ) ≤ α * (t : ℝ) :=
      mul_le_mul_of_nonneg_right hα.1.le (Nat.cast_nonneg t)
    have h2 : α * ((s + 1 : ℕ) : ℝ) ≤ (630929754 / 10 ^ 9 : ℝ) * ((s + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hα.2.le (Nat.cast_nonneg _)
    have h3 : (630929753 / 10 ^ 9 : ℝ) * (t : ℝ) - (630929754 / 10 ^ 9 : ℝ) * ((s + 1 : ℕ) : ℝ) -
        10000 / 10 ^ 9 ≤ (r : ℝ) := by linarith
    norm_num at h3 ⊢; linarith
  unfold DivergentWitness.shiftRMin
  dsimp only
  split_ifs with h1 h2
  · exact hr_ge1
  · exact hr_ge1
  · have hZ : (DivergentWitness.shiftA_lo * t : ℕ) ≤
        r * DivergentWitness.shiftQ + DivergentWitness.shiftA_hi * (s + 1) + DivergentWitness.shiftDelta := by
      have hR : ((DivergentWitness.shiftA_lo * t : ℕ) : ℝ) ≤
          ((r * DivergentWitness.shiftQ + DivergentWitness.shiftA_hi * (s + 1) +
            DivergentWitness.shiftDelta : ℕ) : ℝ) := by
        push_cast at hr_nat_ineq ⊢; linarith only [hr_nat_ineq]
      exact_mod_cast hR
    have hQ : DivergentWitness.shiftQ = 1000000000 := rfl
    rw [hQ] at h2 hZ ⊢
    omega

/-- Combine `V_odd_subset_survShift`, `survShift_card_le_rowGet`, and `shiftTable_getD`:
`|V_odd| * shiftS ≤ 2^L * (shiftTable s Lmax).getD L 0`. -/
private theorem V_odd_card_le_shiftTable {d : ℤ} (hd : d = 1 ∨ d = -1)
    (k s L Lmax : ℕ) (hk : 1 ≤ k) (hs : s ≤ k - 1) (hL1 : 1 ≤ L) (hLLmax : L ≤ Lmax)
    (heps : L * 100000 ≤ 3 * 2 ^ (min (k - 1 - s) 30)) :
    ((V_odd L (shellLo 1 (k - s)) (2 * shellLo 1 k - 1) d).card : ℝ) *
        (DivergentWitness.shiftS : ℝ) ≤
      (2 : ℝ) ^ L * ((DivergentWitness.shiftTable s Lmax).getD L 0 : ℝ) := by
  have hsub := V_odd_subset_survShift hd k s L hk hs hL1 heps
  have hpart : ((allWords L).filter (survShift s L)).card =
      ∑ r ∈ Finset.range (L + 1),
        ((allWords L).filter (fun w => survShift s L w ∧ oddCount w = r)).card := by
    have hmaps : ∀ w ∈ (allWords L).filter (survShift s L), oddCount w ∈ Finset.range (L + 1) := by
      intro w hw
      have hlen := (mem_allWords_iff L w).mp (Finset.mem_filter.mp hw).1
      have := oddCount_le_length w
      exact Finset.mem_range.mpr (by omega)
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1; ext w; simp [and_assoc]
  have hle1 : ((V_odd L (shellLo 1 (k - s)) (2 * shellLo 1 k - 1) d).card : ℝ) ≤
      (((allWords L).filter (survShift s L)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hSnn : (0 : ℝ) ≤ (DivergentWitness.shiftS : ℝ) := by positivity
  calc
    ((V_odd L (shellLo 1 (k - s)) (2 * shellLo 1 k - 1) d).card : ℝ) * (DivergentWitness.shiftS : ℝ)
        ≤ (((allWords L).filter (survShift s L)).card : ℝ) * (DivergentWitness.shiftS : ℝ) :=
          mul_le_mul_of_nonneg_right hle1 hSnn
    _ = ∑ r ∈ Finset.range (L + 1),
          (((allWords L).filter (fun w => survShift s L w ∧ oddCount w = r)).card : ℝ) *
            (DivergentWitness.shiftS : ℝ) := by
          rw [hpart, Nat.cast_sum, Finset.sum_mul]
    _ ≤ ∑ r ∈ Finset.range (L + 1),
          (2 : ℝ) ^ L * (DivergentWitness.rowGet (DivergentWitness.shiftState s L) r : ℝ) :=
          Finset.sum_le_sum fun r _ => survShift_card_le_rowGet s L r hL1
    _ = (2 : ℝ) ^ L * ((∑ r ∈ Finset.range (L + 1),
          DivergentWitness.rowGet (DivergentWitness.shiftState s L) r : ℕ) : ℝ) := by
          rw [← Finset.mul_sum, Nat.cast_sum]
    _ = (2 : ℝ) ^ L * ((DivergentWitness.shiftTable s Lmax).getD L 0 : ℝ) := by
          rw [sum_rowGet_eq_listSumW, shiftTable_getD s Lmax L hLLmax]

/-- Helper: extract a single element check from `checkListForS` / `checkNonTableList`. -/
private theorem checkListForS_getD (qWit : List ℕ) (s : ℕ) (tab : List ℕ)
    (start : ℕ) (chs : List (ℕ × ℕ × ℕ))
    (hok : DivergentWitness.checkListForS qWit s tab start chs = true)
    (i : ℕ) (hi : i < chs.length) (hpos : start + i ≠ 0) :
    DivergentWitness.checkShellForS qWit s tab (start + i) (chs.getD i (0, 0, 0)) = true := by
  induction chs generalizing start i with
  | nil => simp at hi
  | cons chK rest ih =>
    unfold DivergentWitness.checkListForS at hok
    simp only [Bool.and_eq_true] at hok
    cases i with
    | zero =>
      simp only [add_zero, List.getD_cons_zero]
      have hne : (start == 0) = false := beq_false_of_ne (by omega)
      simpa [hne] using hok.1
    | succ i' =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
      simp only [List.getD_cons_succ]
      have hidx : start + (i' + 1) = (start + 1) + i' := by omega
      rw [hidx]
      exact ih (start + 1) hok.2 i' hi (by omega)

private theorem checkNonTableList_getD (qWit : List ℕ) (zeroK start : ℕ)
    (chs : List (ℕ × ℕ × ℕ))
    (hok : DivergentWitness.checkNonTableList qWit zeroK start chs = true)
    (i : ℕ) (hi : i < chs.length) :
    DivergentWitness.checkNonTableShell qWit zeroK (start + i) (chs.getD i (0, 0, 0)) = true := by
  induction chs generalizing start i with
  | nil => simp at hi
  | cons chK rest ih =>
    unfold DivergentWitness.checkNonTableList at hok
    simp only [Bool.and_eq_true] at hok
    cases i with
    | zero => simpa using hok.1
    | succ i' =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
      simp only [List.getD_cons_succ]
      have hidx : start + (i' + 1) = (start + 1) + i' := by omega
      rw [hidx]
      exact ih (start + 1) hok.2 i' hi

/-- Lookup table of the 12 kernel-verified `s`-table max lengths and their proofs. -/
private def sLmax : ℕ → ℕ
  | 0 => 66 | 1 => 67 | 2 => 68 | 3 => 69 | 4 => 72 | 5 => 76
  | 6 => 77 | 7 => 81 | 8 => 95 | 9 => 164 | 10 => 314 | _ => 315

private theorem checkBothForS_all (s : ℕ) (hs : s ≤ 11) :
    DivergentWitness.checkBothForS s (sLmax s) = true := by
  match s with
  | 0 => exact DivergentWitness.check_s0
  | 1 => exact DivergentWitness.check_s1
  | 2 => exact DivergentWitness.check_s2
  | 3 => exact DivergentWitness.check_s3
  | 4 => exact DivergentWitness.check_s4
  | 5 => exact DivergentWitness.check_s5
  | 6 => exact DivergentWitness.check_s6
  | 7 => exact DivergentWitness.check_s7
  | 8 => exact DivergentWitness.check_s8
  | 9 => exact DivergentWitness.check_s9
  | 10 => exact DivergentWitness.check_s10
  | 11 => exact DivergentWitness.check_s11
  | s + 12 => omega

set_option maxHeartbeats 600000 in
/-- Unified 320-shell witness soundness theorem (covers both unconditional `zeroK = 0` and
Barina-zeroed `zeroK = 71`). -/
private theorem witness_sound_generic {d : ℤ} (hd : d = 1 ∨ d = -1)
    {S : Set ℤ} (hS : AdmissibleSet d 1 S)
    (qWit : List ℕ) (ch : List (ℕ × ℕ × ℕ)) (zeroK : ℕ)
    (hlen : ch.length = 321)
    (hcaps : DivergentWitness.checkNonTableList qWit zeroK 0 ch = true)
    (htabs : ∀ s ≤ 11, DivergentWitness.checkListForS qWit s
      (DivergentWitness.shiftTable s (sLmax s)) 0 ch = true)
    (hzero : ∀ k ≤ zeroK, q_tot 1 k S = 0) :
    ∀ k ≤ 320, q_tot 1 k S ≤ (qWit.getD k 0 : ℝ) / (DivergentWitness.shiftS : ℝ) := by
  have hd2 : d % 2 = 1 := by rcases hd with rfl | rfl <;> decide
  have hd_ge : -1 ≤ d := by rcases hd with rfl | rfl <;> omega
  have hSpos : (0 : ℝ) < (DivergentWitness.shiftS : ℝ) := by unfold DivergentWitness.shiftS; positivity
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk320
    by_cases hk0 : k = 0
    · subst hk0; rw [q_tot_zero]; positivity
    have hk1 : 1 ≤ k := by omega
    by_cases hkz : k ≤ zeroK
    · rw [hzero k hkz]; positivity
    have hnt := checkNonTableList_getD qWit zeroK 0 ch hcaps k (by omega)
    rw [zero_add] at hnt
    unfold DivergentWitness.checkNonTableShell at hnt
    simp only [show (k == 0) = false by exact beq_false_of_ne hk0, Bool.false_eq_true, ↓reduceIte,
      show ¬ (k ≤ zeroK) by omega] at hnt
    set chK := ch.getD k (0, 0, 0)
    -- Step 1: Bound `q_even 1 k S ≤ evBound qWit k / shiftS`
    have hAk_eq : shellLo 1 k = 2 ^ (k - 1) := by unfold shellLo; simp
    have hAk_pos : (0 : ℝ) < (shellLo 1 k : ℝ) := by exact_mod_cast shellLo_pos 1 k le_rfl
    have hev_half : q_even 1 k S ≤ (((qWit.getD (k - 1) 0 + 1) / 2 : ℕ) : ℝ) / (DivergentWitness.shiftS : ℝ) := by
      have h1 := (single_shell_density_le hd2 hd_ge hS k 0 1 hk1 (by omega) le_rfl (by
        rw [Nat.sub_zero]; have := shellLo_pos 1 k le_rfl; rcases hd with rfl | rfl <;> omega)).1
      have hprev := ih (k - 1) (by omega) (by omega)
      have hceil : (qWit.getD (k - 1) 0 : ℝ) / 2 ≤ (((qWit.getD (k - 1) 0 + 1) / 2 : ℕ) : ℝ) := by
        have : qWit.getD (k - 1) 0 ≤ 2 * ((qWit.getD (k - 1) 0 + 1) / 2) := by omega
        have hR : (qWit.getD (k - 1) 0 : ℝ) ≤ 2 * (((qWit.getD (k - 1) 0 + 1) / 2 : ℕ) : ℝ) := by
          exact_mod_cast this
        linarith
      calc
        q_even 1 k S ≤ (1 / 2 : ℝ) * q_tot 1 (k - 1) S := h1
        _ ≤ (1 / 2 : ℝ) * ((qWit.getD (k - 1) 0 : ℝ) / (DivergentWitness.shiftS : ℝ)) :=
              mul_le_mul_of_nonneg_left hprev (by norm_num)
        _ = ((qWit.getD (k - 1) 0 : ℝ) / 2) / (DivergentWitness.shiftS : ℝ) := by ring
        _ ≤ (((qWit.getD (k - 1) 0 + 1) / 2 : ℕ) : ℝ) / (DivergentWitness.shiftS : ℝ) :=
              div_le_div_of_nonneg_right hceil hSpos.le
    have hev_bd : q_even 1 k S ≤ (DivergentWitness.evBound qWit k : ℝ) / (DivergentWitness.shiftS : ℝ) := by
      unfold DivergentWitness.evBound
      dsimp only
      split_ifs with hk30
      · rw [Nat.cast_min, le_div_iff₀ hSpos, le_min_iff]
        refine ⟨(le_div_iff₀ hSpos).mp hev_half, ?_⟩
        rw [← le_div_iff₀ hSpos]
        unfold q_even; simp only [hk0, ↓reduceIte]
        have hcap := e_even_le_capNonDiv3 hS k hk1
        rw [hAk_eq] at hcap ⊢
        set Ak := 2 ^ (k - 1)
        have hcapR : (e_even 1 k S : ℝ) ≤ (DivergentWitness.capNonDiv3 Ak 0 : ℝ) := by exact_mod_cast hcap
        have hdiv_nat : DivergentWitness.capNonDiv3 Ak 0 * DivergentWitness.shiftS ≤
            2 * Ak * ((DivergentWitness.capNonDiv3 Ak 0 * DivergentWitness.shiftS + 2 * Ak - 1) / (2 * Ak)) := by
          have h2A : 0 < 2 * Ak := by positivity
          have := Nat.div_add_mod (DivergentWitness.capNonDiv3 Ak 0 * DivergentWitness.shiftS + 2 * Ak - 1) (2 * Ak)
          have := Nat.mod_lt (DivergentWitness.capNonDiv3 Ak 0 * DivergentWitness.shiftS + 2 * Ak - 1) h2A
          omega
        have hdivR : (DivergentWitness.capNonDiv3 Ak 0 : ℝ) * (DivergentWitness.shiftS : ℝ) ≤
            (2 * (Ak : ℝ)) * (((DivergentWitness.capNonDiv3 Ak 0 * DivergentWitness.shiftS + 2 * Ak - 1) / (2 * Ak) : ℕ) : ℝ) := by
          exact_mod_cast hdiv_nat
        rw [div_le_div_iff₀ (by positivity) hSpos]
        exact le_trans (mul_le_mul_of_nonneg_right hcapR hSpos.le) (by linarith only [hdivR])
      · exact hev_half
    -- Step 2: Split on `chK.1 = 1` (mod-6 cap) vs `chK.1 = 2` (shift-DP table)
    by_cases hkind1 : chK.1 = 1
    · have hbeq : (chK.1 == 1) = true := beq_iff_eq.mpr hkind1
      simp only [chK] at hnt
      rw [if_pos hbeq] at hnt
      split_ifs at hnt with hk30
      · simp only [decide_eq_true_eq] at hnt
        have hodd_bd : q_odd 1 k S ≤
            (((DivergentWitness.capNonDiv3 (2 ^ (k - 1)) 1 * DivergentWitness.shiftS +
                2 * 2 ^ (k - 1) - 1) / (2 * 2 ^ (k - 1)) : ℕ) : ℝ) / (DivergentWitness.shiftS : ℝ) := by
          unfold q_odd; simp only [hk0, ↓reduceIte]
          have hcap := e_odd_le_capNonDiv3 hS k hk1
          rw [hAk_eq] at hcap ⊢
          set Ak := 2 ^ (k - 1)
          have hcapR : (e_odd 1 k S : ℝ) ≤ (DivergentWitness.capNonDiv3 Ak 1 : ℝ) := by exact_mod_cast hcap
          have hdiv_nat : DivergentWitness.capNonDiv3 Ak 1 * DivergentWitness.shiftS ≤
              2 * Ak * ((DivergentWitness.capNonDiv3 Ak 1 * DivergentWitness.shiftS + 2 * Ak - 1) / (2 * Ak)) := by
            have h2A : 0 < 2 * Ak := by positivity
            have := Nat.div_add_mod (DivergentWitness.capNonDiv3 Ak 1 * DivergentWitness.shiftS + 2 * Ak - 1) (2 * Ak)
            have := Nat.mod_lt (DivergentWitness.capNonDiv3 Ak 1 * DivergentWitness.shiftS + 2 * Ak - 1) h2A
            omega
          have hdivR : (DivergentWitness.capNonDiv3 Ak 1 : ℝ) * (DivergentWitness.shiftS : ℝ) ≤
              (2 * (Ak : ℝ)) * (((DivergentWitness.capNonDiv3 Ak 1 * DivergentWitness.shiftS + 2 * Ak - 1) / (2 * Ak) : ℕ) : ℝ) := by
            exact_mod_cast hdiv_nat
          rw [div_le_div_iff₀ (by positivity) hSpos]
          exact le_trans (mul_le_mul_of_nonneg_right hcapR hSpos.le) (by linarith only [hdivR])
        have hsumR : (DivergentWitness.evBound qWit k : ℝ) +
            (((DivergentWitness.capNonDiv3 (2 ^ (k - 1)) 1 * DivergentWitness.shiftS +
                2 * 2 ^ (k - 1) - 1) / (2 * 2 ^ (k - 1)) : ℕ) : ℝ) ≤ (qWit.getD k 0 : ℝ) := by
          exact_mod_cast hnt
        rw [q_tot_eq_even_add_odd]
        calc
          q_even 1 k S + q_odd 1 k S
              ≤ (DivergentWitness.evBound qWit k : ℝ) / (DivergentWitness.shiftS : ℝ) +
                (((DivergentWitness.capNonDiv3 (2 ^ (k - 1)) 1 * DivergentWitness.shiftS +
                  2 * 2 ^ (k - 1) - 1) / (2 * 2 ^ (k - 1)) : ℕ) : ℝ) / (DivergentWitness.shiftS : ℝ) :=
                add_le_add hev_bd hodd_bd
          _ = ((DivergentWitness.evBound qWit k : ℝ) +
                (((DivergentWitness.capNonDiv3 (2 ^ (k - 1)) 1 * DivergentWitness.shiftS +
                  2 * 2 ^ (k - 1) - 1) / (2 * 2 ^ (k - 1)) : ℕ) : ℝ)) / (DivergentWitness.shiftS : ℝ) := by ring
          _ ≤ (qWit.getD k 0 : ℝ) / (DivergentWitness.shiftS : ℝ) :=
                div_le_div_of_nonneg_right hsumR hSpos.le
    · have hbeq : (chK.1 == 1) = false := beq_false_of_ne hkind1
      rw [if_neg (by simpa [chK] using hbeq)] at hnt
      simp only [decide_eq_true_eq] at hnt
      rcases hnt with ⟨hkind2, hs11⟩
      set s := chK.2.1
      set L := chK.2.2
      have htab_ok := checkListForS_getD qWit s (DivergentWitness.shiftTable s (sLmax s)) 0 ch
        (htabs s hs11) k (by omega) (by omega)
      rw [zero_add, show ch.getD k (0, 0, 0) = chK from rfl] at htab_ok
      unfold DivergentWitness.checkShellForS at htab_ok
      have hcond_false : (chK.1 != 2 || chK.2.1 != s) = false := by
        simp only [hkind2, s, bne_self_eq_false, Bool.or_false]
      simp only [hcond_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at htab_ok
      rcases htab_ok with ⟨hs_le, hL1, hL_lt_len, hL_le_k, heps, hsum_nat⟩
      have hL_eq : (ch.getD k (0, 0, 0)).2.2 = L := rfl
      rw [hL_eq] at hL1 hL_lt_len hL_le_k heps hsum_nat
      have htab_len : (DivergentWitness.shiftTable s (sLmax s)).length = sLmax s + 1 := by
        cases hm : sLmax s with
        | zero => rfl
        | succ m =>
          unfold DivergentWitness.shiftTable
          have h1 : (1, [DivergentWitness.shiftS / 2]) = DivergentWitness.shiftState s 1 := rfl
          rw [h1]
          have hres := shiftTableAux_getD_ge1 s m 1 le_rfl [DivergentWitness.shiftS] rfl (fun j hj => by
            rcases Nat.lt_one_iff.mp hj with rfl; rfl)
          rw [hres.1]; omega
      have hLLmax : L ≤ sLmax s := by omega
      -- Carry bound `max d 0 * L < 3 * shellLo 1 (k - s)`
      have hcarry : max d 0 * (L : ℤ) < 3 * (shellLo 1 (k - s) : ℤ) := by
        have hAlow_eq : shellLo 1 (k - s) = 2 ^ (k - 1 - s) := by unfold shellLo; simp only [mul_one]; congr 1; omega
        have hmin_le : 2 ^ min (k - 1 - s) 30 ≤ shellLo 1 (k - s) := by
          rw [hAlow_eq]; exact Nat.pow_le_pow_right (by decide) (min_le_left _ _)
        have h1 : L * 100000 ≤ 3 * shellLo 1 (k - s) := le_trans heps (Nat.mul_le_mul_left 3 hmin_le)
        rcases hd with rfl | rfl <;> (norm_num; omega)
      -- Apply Proposition 2.4 (`single_shell_density_le`)
      have hodd_prop := (single_shell_density_le hd2 hd_ge hS k s L hk1 hs_le hL1 hcarry).2
      have hV_bd := V_odd_card_le_shiftTable hd k s L (sLmax s) hk1 hs_le hL1 hLLmax heps
      -- Term 1 bound
      set tabL := (DivergentWitness.shiftTable s (sLmax s)).getD L 0
      set term1 : ℕ := if k ≤ L then tabL else
        let u := 2 ^ (k - 1 - L)
        ((u - u / 3) * tabL + 2 * u - 1) / (2 * u)
      have hterm1_bd :
          ((M_crt (shellLo 1 k) L : ℝ) / (2 * (shellLo 1 k : ℝ))) *
            ((V_odd L (shellLo 1 (k - s)) (2 * shellLo 1 k - 1) d).card : ℝ) ≤
          (term1 : ℝ) / (DivergentWitness.shiftS : ℝ) := by
        have hV_div : ((V_odd L (shellLo 1 (k - s)) (2 * shellLo 1 k - 1) d).card : ℝ) ≤
            (2 : ℝ) ^ L * (tabL : ℝ) / (DivergentWitness.shiftS : ℝ) :=
          (le_div_iff₀ hSpos).mpr hV_bd
        have hmul := mul_le_mul_of_nonneg_left hV_div
          (div_nonneg (Nat.cast_nonneg (M_crt (shellLo 1 k) L)) (by positivity : (0 : ℝ) ≤ 2 * (shellLo 1 k : ℝ)))
        refine le_trans hmul ?_
        dsimp only [term1]
        split_ifs with hkL
        · -- `k ≤ L` (i.e. `L = k`, since `L ≤ k`): `M_crt (2^{k-1}) k = 1`, `2^L / (2 * 2^{k-1}) = 1`!
          have hLk : L = k := by omega
          have hMcrt1 : M_crt (shellLo 1 k) L = 1 := by
            rw [hLk, hAk_eq]; unfold M_crt
            have hpow : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by decide) (by omega)
            have hm1 : (2 ^ (k - 1) + 2 ^ k - 1) / 2 ^ k = 1 := by
              have h1 : 1 * 2 ^ k ≤ 2 ^ (k - 1) + 2 ^ k - 1 := by
                have : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow; omega
              have h2 : 2 ^ (k - 1) + 2 ^ k - 1 < (1 + 1) * 2 ^ k := by omega
              exact Nat.div_eq_of_lt_le h1 h2
            rw [hm1]
          rw [hMcrt1, Nat.cast_one, hLk, hAk_eq]
          have h2eq : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
            have : k = (k - 1) + 1 := by omega
            conv_lhs => rw [this, pow_succ']
          push_cast; rw [h2eq]
          have hpos2 : (0 : ℝ) < 2 * (2 : ℝ) ^ (k - 1) := by positivity
          field_simp [hpos2.ne', hSpos.ne']
        · -- `L ≤ k - 1`: `shellLo 1 k = 2^{k-1} = u * 2^L` where `u = 2^{k - 1 - L}`
          set u := 2 ^ (k - 1 - L)
          have hAk_u : shellLo 1 k = u * 2 ^ L := by
            rw [hAk_eq]; dsimp only [u]; rw [← pow_add]; congr 1; omega
          have hMcrt_eq : M_crt (shellLo 1 k) L = u - u / 3 := by
            rw [hAk_u]; unfold M_crt
            have h2Lpos : 0 < 2 ^ L := Nat.two_pow_pos L
            have hm_eq : (u * 2 ^ L + 2 ^ L - 1) / 2 ^ L = u := by
              have h3 : (u * 2 ^ L + (2 ^ L - 1)) / 2 ^ L = u + (2 ^ L - 1) / 2 ^ L := by
                rw [mul_comm u (2 ^ L), Nat.mul_add_div h2Lpos]
              have h4 : (2 ^ L - 1) / 2 ^ L = 0 := Nat.div_eq_of_lt (by omega)
              have h5 : u * 2 ^ L + 2 ^ L - 1 = u * 2 ^ L + (2 ^ L - 1) := by omega
              rw [h5, h3, h4, add_zero]
            rw [hm_eq]
          rw [hMcrt_eq, hAk_u]
          push_cast
          have h2L_ne : ((2 : ℝ) ^ L) ≠ 0 := by positivity
          have hu_pos : (0 : ℝ) < (u : ℝ) := by positivity
          have hceil_nat : (u - u / 3) * tabL ≤
              (2 * u) * (((u - u / 3) * tabL + 2 * u - 1) / (2 * u)) := by
            have h2u : 0 < 2 * u := by positivity
            have := Nat.div_add_mod ((u - u / 3) * tabL + 2 * u - 1) (2 * u)
            have := Nat.mod_lt ((u - u / 3) * tabL + 2 * u - 1) h2u
            omega
          have hceilR : ((u - u / 3 : ℕ) : ℝ) * (tabL : ℝ) ≤
              (2 * (u : ℝ)) * ((((u - u / 3) * tabL + 2 * u - 1) / (2 * u) : ℕ) : ℝ) := by
            exact_mod_cast hceil_nat
          have hsimp : ((u - u / 3 : ℕ) : ℝ) / (2 * ((u : ℝ) * (2 : ℝ) ^ L)) *
              ((2 : ℝ) ^ L * (tabL : ℝ) / (DivergentWitness.shiftS : ℝ)) =
              (((u - u / 3 : ℕ) : ℝ) * (tabL : ℝ)) / (2 * (u : ℝ)) / (DivergentWitness.shiftS : ℝ) := by
            field_simp [h2L_ne, hu_pos.ne', hSpos.ne']; ring
          rw [hsimp]
          apply div_le_div_of_nonneg_right _ hSpos.le
          rw [div_le_iff₀ (by positivity)]
          linarith
      -- Term 2 bound
      set term2 : ℕ := (L * qWit.getD (k - 1 - s) 0 + 2 ^ (s + 1) - 1) / 2 ^ (s + 1)
      have hterm2_bd : ((L : ℝ) / (2 : ℝ) ^ (s + 1)) * q_tot 1 (k - 1 - s) S ≤
          (term2 : ℝ) / (DivergentWitness.shiftS : ℝ) := by
        have hprev := ih (k - 1 - s) (by omega) (by omega)
        have hmul := mul_le_mul_of_nonneg_left hprev (by positivity : (0 : ℝ) ≤ (L : ℝ) / (2 : ℝ) ^ (s + 1))
        refine le_trans hmul ?_
        have hceil_nat : L * qWit.getD (k - 1 - s) 0 ≤ 2 ^ (s + 1) * term2 := by
          dsimp only [term2]
          have h2s : 0 < 2 ^ (s + 1) := Nat.two_pow_pos _
          have := Nat.div_add_mod (L * qWit.getD (k - 1 - s) 0 + 2 ^ (s + 1) - 1) (2 ^ (s + 1))
          have := Nat.mod_lt (L * qWit.getD (k - 1 - s) 0 + 2 ^ (s + 1) - 1) h2s
          omega
        have hceilR : (L : ℝ) * (qWit.getD (k - 1 - s) 0 : ℝ) ≤
            (2 : ℝ) ^ (s + 1) * (term2 : ℝ) := by exact_mod_cast hceil_nat
        have hsimp : (L : ℝ) / (2 : ℝ) ^ (s + 1) * ((qWit.getD (k - 1 - s) 0 : ℝ) / (DivergentWitness.shiftS : ℝ)) =
            ((L : ℝ) * (qWit.getD (k - 1 - s) 0 : ℝ)) / (2 : ℝ) ^ (s + 1) / (DivergentWitness.shiftS : ℝ) := by ring
        rw [hsimp]
        apply div_le_div_of_nonneg_right _ hSpos.le
        rw [div_le_iff₀ (by positivity)]; linarith
      have hsumR : (DivergentWitness.evBound qWit k : ℝ) + (term1 : ℝ) + (term2 : ℝ) ≤
          (qWit.getD k 0 : ℝ) := by exact_mod_cast hsum_nat
      rw [q_tot_eq_even_add_odd]
      have hodd_tot : q_odd 1 k S ≤ ((term1 : ℝ) + (term2 : ℝ)) / (DivergentWitness.shiftS : ℝ) := by
        calc
          q_odd 1 k S ≤ _ := hodd_prop
          _ ≤ (term1 : ℝ) / (DivergentWitness.shiftS : ℝ) +
              (term2 : ℝ) / (DivergentWitness.shiftS : ℝ) := add_le_add hterm1_bd hterm2_bd
          _ = ((term1 : ℝ) + (term2 : ℝ)) / (DivergentWitness.shiftS : ℝ) := by ring
      calc
        q_even 1 k S + q_odd 1 k S
            ≤ (DivergentWitness.evBound qWit k : ℝ) / (DivergentWitness.shiftS : ℝ) +
              ((term1 : ℝ) + (term2 : ℝ)) / (DivergentWitness.shiftS : ℝ) := add_le_add hev_bd hodd_tot
        _ = ((DivergentWitness.evBound qWit k : ℝ) + (term1 : ℝ) + (term2 : ℝ)) /
              (DivergentWitness.shiftS : ℝ) := by ring
        _ ≤ (qWit.getD k 0 : ℝ) / (DivergentWitness.shiftS : ℝ) :=
              div_le_div_of_nonneg_right hsumR hSpos.le

/-- Unconditional 320-shell witness soundness. -/
theorem divergent_witness_uncond {d : ℤ} (hd : d = 1 ∨ d = -1)
    {S : Set ℤ} (hS : AdmissibleSet d 1 S) :
    ∀ k ≤ 320, q_tot 1 k S ≤ (DivergentWitness.qWitUncond.getD k 0 : ℝ) / (DivergentWitness.shiftS : ℝ) :=
  witness_sound_generic hd hS DivergentWitness.qWitUncond DivergentWitness.chUncond 0
    DivergentWitness.chUncond_len DivergentWitness.check_caps_uncond
    (fun s hs => (Bool.and_eq_true _ _ |>.mp (checkBothForS_all s hs)).1)
    (fun k hk => by rw [Nat.le_zero.mp hk]; exact q_tot_zero 1 S)

/-- Barina-conditional 320-shell witness soundness (`∀ k ≤ 71, q_tot 1 k S = 0`). -/
theorem divergent_witness_barina {d : ℤ} (hd : d = 1 ∨ d = -1)
    {S : Set ℤ} (hS : AdmissibleSet d 1 S)
    (hbarina : ∀ x ∈ S, (2 ^ 71 : ℤ) ≤ x) :
    ∀ k ≤ 320, q_tot 1 k S ≤ (DivergentWitness.qWitBarina.getD k 0 : ℝ) / (DivergentWitness.shiftS : ℝ) :=
  witness_sound_generic hd hS DivergentWitness.qWitBarina DivergentWitness.chBarina 71
    DivergentWitness.chBarina_len DivergentWitness.check_caps_barina
    (fun s hs => (Bool.and_eq_true _ _ |>.mp (checkBothForS_all s hs)).2)
    (fun k hk => by
      by_cases hk0 : k = 0
      · subst hk0; exact q_tot_zero 1 S
      · unfold q_tot; simp only [hk0, ↓reduceIte]
        have hemp : shellElems 1 k S = ∅ := by
          ext x; simp only [shellElems, Finset.mem_filter, Finset.not_mem_empty, iff_false, not_and]
          intro hxI hxS
          rw [mem_shellI_iff (by omega)] at hxI
          have hlo : (2 ^ 71 : ℤ) ≤ x := hbarina x hxS
          have hhi : 2 * (shellLo 1 k : ℤ) - 1 < (2 ^ 71 : ℤ) := by
            unfold shellLo; simp only [mul_one, Nat.cast_pow, Nat.cast_ofNat]
            have hpow : (2 : ℤ) ^ (k - 1) * 2 ≤ (2 : ℤ) ^ 71 := by
              rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by omega)
            linarith
          linarith
        simp [e_tot, hemp])

/-! ### Part 4: Global Shell Bound via Theorem 4.1 (`C_H1 = 523 ≤ 523.800516`) -/

private theorem pow2EtaUp_ge (m : ℕ) :
    (10 ^ 9 : ℝ) * (2 : ℝ) ^ (η * (m : ℝ)) ≤ (DivergentWitness.pow2EtaUp m : ℝ) := by
  induction m with
  | zero => simp [DivergentWitness.pow2EtaUp]; norm_num
  | succ m ih =>
    have h2η : (2 : ℝ) ^ η ≤ 1035300 / 10 ^ 6 := by
      -- `2^η = 2 / 2^{H2α} ≤ 2 / 1.93181 < 1.035300`
      have h2H := two_rpow_H2α_bounds.1
      have heq : (2 : ℝ) ^ η = 2 / (2 : ℝ) ^ H2α := by
        unfold η; rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      rw [heq, div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
      linarith
    have hstep_nat : DivergentWitness.pow2EtaUp m * 1035300 ≤
        1000000 * DivergentWitness.pow2EtaUp (m + 1) := by
      have hdef : DivergentWitness.pow2EtaUp (m + 1) =
          (DivergentWitness.pow2EtaUp m * 1035300 + 999999) / 1000000 := rfl
      rw [hdef]
      have := Nat.div_add_mod (DivergentWitness.pow2EtaUp m * 1035300 + 999999) 1000000
      have := Nat.mod_lt (DivergentWitness.pow2EtaUp m * 1035300 + 999999) (by decide : 0 < 1000000)
      omega
    have hstepR : (DivergentWitness.pow2EtaUp m : ℝ) * (1035300 / 10 ^ 6 : ℝ) ≤
        (DivergentWitness.pow2EtaUp (m + 1) : ℝ) := by
      have hR : (DivergentWitness.pow2EtaUp m : ℝ) * 1035300 ≤
          1000000 * (DivergentWitness.pow2EtaUp (m + 1) : ℝ) := by exact_mod_cast hstep_nat
      linarith
    have hpow : (2 : ℝ) ^ (η * ((m + 1 : ℕ) : ℝ)) = (2 : ℝ) ^ (η * (m : ℝ)) * (2 : ℝ) ^ η := by
      push_cast; rw [mul_add, mul_one, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    rw [hpow, ← mul_assoc]
    calc
      (10 ^ 9 : ℝ) * (2 : ℝ) ^ (η * (m : ℝ)) * (2 : ℝ) ^ η
          ≤ (DivergentWitness.pow2EtaUp m : ℝ) * (1035300 / 10 ^ 6 : ℝ) :=
            mul_le_mul ih h2η (Real.rpow_pos_of_pos (by norm_num) _).le (Nat.cast_nonneg _)
      _ ≤ (DivergentWitness.pow2EtaUp (m + 1) : ℝ) := hstepR

private theorem checkBaseRatiosAux_sound (k : ℕ) (qs : List ℕ)
    (hok : DivergentWitness.checkBaseRatiosAux k (DivergentWitness.pow2EtaUp (k - 1)) qs = true)
    (hk1 : 1 ≤ k) (i : ℕ) (hi : i < qs.length) :
    qs.getD i 0 * DivergentWitness.pow2EtaUp (k - 1 + i) * (k + i + 1) ≤
      500 * DivergentWitness.shiftS * 1000000000 * 2 := by
  induction qs generalizing k i with
  | nil => simp at hi
  | cons qk rest ih =>
    unfold DivergentWitness.checkBaseRatiosAux at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    cases i with
    | zero => simpa using hok.1
    | succ i' =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
      have hsucc : (DivergentWitness.pow2EtaUp (k - 1) * 1035300 + 999999) / 1000000 =
          DivergentWitness.pow2EtaUp ((k + 1) - 1) := by
        have hidx : (k + 1) - 1 = (k - 1) + 1 := by omega
        rw [hidx]; rfl
      rw [hsucc] at hok
      have hih := ih (k + 1) hok.2 (by omega) i' hi
      have h1 : (k + 1) - 1 + i' = k - 1 + (i' + 1) := by omega
      have h2 : k + 1 + i' + 1 = k + (i' + 1) + 1 := by omega
      rw [h1, h2] at hih
      simpa using hih

private theorem rpow_pL_div_H2α_le_aux {x r : ℝ} (hx : 1 ≤ x) (hr : 0 < r) (hpow : x ≤ r ^ 72) :
    x ^ (pL / H2α) ≤ Real.sqrt x * r := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hexp : pL / H2α ≤ (1 / 2 : ℝ) + 1 / 72 := by linarith [pL_div_H2α_bounds.2]
  have h1 : x ^ (pL / H2α) ≤ x ^ ((1 / 2 : ℝ) + 1 / 72) :=
    Real.rpow_le_rpow_of_exponent_le hx hexp
  rw [Real.rpow_add hxpos, ← Real.sqrt_eq_rpow] at h1
  have h72 : x ^ ((1 : ℝ) / 72) ≤ r := by
    have ha := Real.rpow_le_rpow hxpos.le hpow (by norm_num : (0 : ℝ) ≤ 1 / 72)
    rw [← Real.rpow_natCast r 72, ← Real.rpow_mul hr.le] at ha
    norm_num at ha
    exact ha
  exact le_trans h1 (mul_le_mul_of_nonneg_left h72 (Real.sqrt_nonneg x))

set_option maxHeartbeats 400000 in
/-- Sharp certified `C_tail ≤ 523 < 523.800516` for Section 5 (`61.347 * 8.525 = 522.983175 ≤ 523`). -/
private theorem closure_H1_Ctail_523 (d : ℤ) (hd : d = 1 ∨ d = -1) :
    let P := closureParams_H1 d hd
    ∀ M_eff : ℝ, P.μ ≤ M_eff → M_eff ≤ P.M_hi →
      P.base_stay * (M_eff ^ (pL / H2α) /
        (1 - (2 : ℝ) ^ (-H2α) * P.R_even - P.R_plunge / M_eff)) ≤ 523 := by
  intro P M_eff hM1 hM2
  have h2H := two_rpow_H2α_bounds
  have hμ_eq : P.μ = 48 / 10 := rfl
  have hM0_nat : P.M₀ = 320 := rfl
  have hLmin_nat : P.L_min = 316 := rfl
  have hM0_R : (P.M₀ : ℝ) = 320 := by rw [hM0_nat]; norm_num
  have hLmin_R : (P.L_min : ℝ) = 316 := by rw [hLmin_nat]; norm_num
  have hMhi_lo : (927268 / 10 ^ 5 : ℝ) < P.M_hi := by
    unfold ClosureParams.M_hi; rw [hμ_eq]; linarith [h2H.1]
  have hMhi_hi : P.M_hi < (927274 / 10 ^ 5 : ℝ) := by
    unfold ClosureParams.M_hi; rw [hμ_eq]; linarith [h2H.2.1]
  have hReven_hi : P.R_even ≤ 321 / 320 := by
    unfold ClosureParams.R_even
    rw [hM0_R]
    calc
      (((320 : ℝ) + 1) / (320 : ℝ)) ^ β_star ≤ (((320 : ℝ) + 1) / (320 : ℝ)) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by unfold β_star; norm_num)
      _ = 321 / 320 := by rw [Real.rpow_one]; norm_num
  have hs_lt : P.s_rat < 394 / 10 ^ 4 := by
    unfold ClosureParams.s_rat
    rw [hM0_R, hLmin_R]
    have hprod : P.M_hi * (316 : ℝ) < (2 : ℝ) ^ (12 : ℕ) := by norm_num; linarith
    have hl : Real.logb 2 (P.M_hi * (316 : ℝ)) < 12 := by
      have := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hprod
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
    rw [div_lt_iff₀ (mul_pos H2α_pos (by norm_num))]
    linarith [H2α_bounds.1]
  have hRpl_hi : P.R_plunge ≤ 1 / (1 - 394 / 10 ^ 4) := by
    unfold ClosureParams.R_plunge
    have hpos : 0 < 1 - P.s_rat := by linarith
    rw [Real.rpow_neg hpos.le, ← inv_rpow hpos.le]
    have hs_pos : 0 < P.s_rat := by
      unfold ClosureParams.s_rat
      rw [hM0_R, hLmin_R]
      have : 1 < P.M_hi * (316 : ℝ) := by linarith
      exact div_pos (Real.logb_pos (by norm_num) this) (mul_pos H2α_pos (by norm_num))
    have hge1 : 1 ≤ (1 - P.s_rat)⁻¹ := (one_le_inv₀ hpos).mpr (by linarith)
    calc
      (1 - P.s_rat)⁻¹ ^ β_star ≤ (1 - P.s_rat)⁻¹ ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hge1 (by unfold β_star; norm_num)
      _ = (1 - P.s_rat)⁻¹ := Real.rpow_one _
      _ ≤ (1 - 394 / 10 ^ 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      _ = 1 / (1 - 394 / 10 ^ 4) := by rw [one_div]
  have heps_tiny : P.eps_star < 1 / 10 ^ 6 := by
    unfold ClosureParams.eps_star
    rw [hM0_nat, hLmin_R]
    have hprod : P.M_hi * (316 : ℝ) ≤ (2 : ℝ) ^ (12 : ℕ) := by norm_num; linarith
    have hpow : (P.M_hi * (316 : ℝ)) ^ (1 / H2α) ≤ (2 : ℝ) ^ (24 : ℕ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hprod (div_nonneg zero_le_one H2α_pos.le)
      have h2 : ((2 : ℝ) ^ (12 : ℕ)) ^ (1 / H2α) ≤ ((2 : ℝ) ^ (12 : ℕ)) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [inv_H2α_bounds.2])
      have h3 : ((2 : ℝ) ^ (12 : ℕ)) ^ (2 : ℝ) = (2 : ℝ) ^ (24 : ℕ) := by
        rw [Real.rpow_two]; norm_num
      exact le_trans h1 (le_trans h2 h3.le)
    have hd_le : ((max P.d 0 : ℤ) : ℝ) ≤ 1 := by
      have : P.d = 1 ∨ P.d = -1 := P.hd_pm
      rcases this with h | h <;> rw [h] <;> norm_num
    have h1 : ((max P.d 0 : ℤ) : ℝ) * (316 : ℝ) / (6 * (2 : ℝ) ^ 320) ≤
        (316 : ℝ) / (6 * (2 : ℝ) ^ 320) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2_mul := mul_le_mul h1 hpow (by positivity) (by positivity)
    have h2_320 : (2 : ℝ) ^ (24 : ℕ) * (316 : ℝ) * (10 ^ 6) < 6 * (2 : ℝ) ^ (320 : ℕ) := by
      have hle : (2 : ℝ) ^ (50 : ℕ) < (2 : ℝ) ^ (320 : ℕ) := pow_lt_pow_right₀ (by norm_num) (by decide)
      have hsmall : (2 : ℝ) ^ (24 : ℕ) * (316 : ℝ) * (10 ^ 6) < 6 * (2 : ℝ) ^ (50 : ℕ) := by norm_num
      exact lt_trans hsmall (mul_lt_mul_of_pos_left hle (by norm_num))
    have hdiv_lt : (316 : ℝ) / (6 * (2 : ℝ) ^ 320) * (2 : ℝ) ^ (24 : ℕ) < 1 / 10 ^ 6 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num),
          show (316 : ℝ) * (2 : ℝ) ^ (24 : ℕ) * 10 ^ 6 = (2 : ℝ) ^ (24 : ℕ) * (316 : ℝ) * 10 ^ 6 by ring,
          one_mul]
      exact h2_320
    exact lt_of_le_of_lt h2_mul hdiv_lt
  set A_c : ℝ := 1 - (2 : ℝ) ^ (-H2α) * P.R_even
  have hA_lo : 1 - (51765 / 10 ^ 5 : ℝ) * (321 / 320) ≤ A_c := by
    have := mul_le_mul h2H.2.2.2.le hReven_hi P.R_even_pos.le (by norm_num)
    dsimp only [A_c]; linarith
  have hA_pos : 0 < A_c := lt_of_lt_of_le (by norm_num) hA_lo
  have hBA : P.R_plunge / A_c < P.μ := by
    rw [div_lt_iff₀ hA_pos, hμ_eq]
    norm_num at hA_lo hRpl_hi ⊢
    linarith only [hA_lo, hRpl_hi]
  have hsup := quasiconvex_endpoint_sup (div_pos pL_pos H2α_pos) hA_pos P.R_plunge_pos
    P.μ_pos hBA P.M_hi_gt_μ.le hM1 hM2
  have hf_mu : P.μ ^ (pL / H2α) / (A_c - P.R_plunge / P.μ) ≤ 849 / 100 := by
    have hμ_pow : P.μ ^ (pL / H2α) ≤ (21909 / 10 ^ 4 : ℝ) * (10221 / 10 ^ 4 : ℝ) := by
      have h1 : P.μ ≤ (10221 / 10 ^ 4 : ℝ) ^ 72 := by
        rw [hμ_eq]
        have h9 : (12174 / 10 ^ 4 : ℝ) ≤ (10221 / 10 ^ 4 : ℝ) ^ 9 := by norm_num
        have h72 : (10221 / 10 ^ 4 : ℝ) ^ 72 = ((10221 / 10 ^ 4 : ℝ) ^ 9) ^ 8 := by rw [← pow_mul]
        rw [h72]
        have h8 := pow_le_pow_left₀ (by norm_num) h9 8
        exact le_trans (by norm_num) h8
      have hsq : Real.sqrt P.μ ≤ 21909 / 10 ^ 4 := by
        rw [hμ_eq, Real.sqrt_le_iff]; exact ⟨by norm_num, by norm_num⟩
      have hrp := rpow_pL_div_H2α_le_aux (by rw [hμ_eq]; norm_num) (by norm_num) h1
      nlinarith only [hsq, hrp]
    have hden_lo : 1 - (51765 / 10 ^ 5 : ℝ) * (321 / 320) - (1 / (1 - 394 / 10 ^ 4)) / (48 / 10) ≤
        A_c - P.R_plunge / P.μ := by
      have h1 : P.R_plunge / P.μ ≤ (1 / (1 - 394 / 10 ^ 4)) / (48 / 10) := by
        rw [hμ_eq]; exact div_le_div_of_nonneg_right hRpl_hi (by norm_num)
      linarith only [hA_lo, h1]
    norm_num at hden_lo hμ_pow
    rw [div_le_iff₀ (by linarith only [hden_lo])]
    nlinarith only [hμ_pow, hden_lo]
  have hf_Mhi : P.M_hi ^ (pL / H2α) / (A_c - P.R_plunge / P.M_hi) ≤ 8525 / 1000 := by
    have hMhi_pow : P.M_hi ^ (pL / H2α) ≤ (30452 / 10 ^ 4 : ℝ) * (10315 / 10 ^ 4 : ℝ) := by
      have h1 : P.M_hi ≤ (10315 / 10 ^ 4 : ℝ) ^ 72 := by
        have h9 : (13219 / 10 ^ 4 : ℝ) ≤ (10315 / 10 ^ 4 : ℝ) ^ 9 := by norm_num
        have h72 : (10315 / 10 ^ 4 : ℝ) ^ 72 = ((10315 / 10 ^ 4 : ℝ) ^ 9) ^ 8 := by rw [← pow_mul]
        rw [h72]
        have h8 := pow_le_pow_left₀ (by norm_num) h9 8
        exact le_trans hMhi_hi.le (le_trans (by norm_num) h8)
      have hsq : Real.sqrt P.M_hi ≤ 30452 / 10 ^ 4 := by
        rw [Real.sqrt_le_iff]; exact ⟨by norm_num, le_trans hMhi_hi.le (by norm_num)⟩
      have hrp := rpow_pL_div_H2α_le_aux (lt_trans (by norm_num) hMhi_lo).le (by norm_num) h1
      nlinarith only [hsq, hrp]
    have hden_lo : 1 - (51765 / 10 ^ 5 : ℝ) * (321 / 320) - (1 / (1 - 394 / 10 ^ 4)) / (927268 / 10 ^ 5) ≤
        A_c - P.R_plunge / P.M_hi := by
      have h1 : P.R_plunge / P.M_hi ≤ (1 / (1 - 394 / 10 ^ 4)) / (927268 / 10 ^ 5) :=
        div_le_div₀ (by norm_num) hRpl_hi (by norm_num) hMhi_lo.le
      linarith only [hA_lo, h1]
    norm_num at hden_lo hMhi_pow
    rw [div_le_iff₀ (by linarith only [hden_lo])]
    nlinarith only [hMhi_pow, hden_lo]
  have hmax_le : M_eff ^ (pL / H2α) / (A_c - P.R_plunge / M_eff) ≤ 8525 / 1000 :=
    le_trans hsup (max_le (by linarith) hf_Mhi)
  have hKc_nn : 0 ≤ P.K_c := by
    unfold ClosureParams.K_c
    have h1' : 0 < Real.logb 2 P.M_hi := Real.logb_pos (by norm_num) (lt_trans (by norm_num) hMhi_lo)
    have h2' : 0 ≤ Real.logb 3 (1 / (1 - P.eps_star)) :=
      Real.logb_nonneg (by norm_num) (by rw [one_le_div (by norm_num at heps_tiny; linarith only [heps_tiny])]; linarith only [P.eps_star_nonneg])
    have h3' : 0 < H2α / α := div_pos H2α_pos α_pos
    nlinarith only [h1', h2', h3']
  have hbs_le : P.base_stay ≤ 61347 / 1000 := by
    unfold ClosureParams.base_stay
    have h1mε : (1 - P.eps_star) ^ (-pL) ≤ 100001 / 10 ^ 5 := by
      have hpos : 0 < 1 - P.eps_star := by norm_num at heps_tiny; linarith only [heps_tiny]
      rw [Real.rpow_neg hpos.le, ← inv_rpow hpos.le]
      have hge1 : 1 ≤ (1 - P.eps_star)⁻¹ := (one_le_inv₀ hpos).mpr (by linarith only [P.eps_star_nonneg])
      calc
        (1 - P.eps_star)⁻¹ ^ pL ≤ (1 - P.eps_star)⁻¹ ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hge1 (by linarith [pL_bounds.2])
        _ = (1 - P.eps_star)⁻¹ := Real.rpow_one _
        _ ≤ (1 - 1 / 10 ^ 6 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith only [heps_tiny])
        _ ≤ 100001 / 10 ^ 5 := by norm_num
    have hlogMhi : Real.logb 2 P.M_hi ≤ 325 / 100 := by
      have h4 : P.M_hi ^ (4 : ℕ) < (2 : ℝ) ^ (13 : ℕ) := by
        have h := pow_lt_pow_left₀ hMhi_hi (lt_trans (by norm_num) hMhi_lo).le (by decide : 4 ≠ 0)
        exact lt_trans h (by norm_num)
      have hl := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (pow_pos (lt_trans (by norm_num) hMhi_lo) 4) h4
      rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hl
      norm_num at hl ⊢; linarith only [hl]
    have hlog3 : Real.logb 3 (1 / (1 - P.eps_star)) ≤ 1 / 10 ^ 5 := by
      have hpos : 0 < 1 - P.eps_star := by norm_num at heps_tiny; linarith only [heps_tiny]
      have h1 : 1 / (1 - P.eps_star) ≤ 1 + 2 / 10 ^ 6 := by
        rw [div_le_iff₀ hpos]; norm_num at heps_tiny ⊢; linarith only [heps_tiny]
      have hlog_le : Real.log (1 / (1 - P.eps_star)) ≤ 2 / 10 ^ 6 := by
        have h2 := Real.log_le_sub_one_of_pos (div_pos zero_lt_one hpos)
        linarith only [h1, h2]
      unfold Real.logb
      rw [div_le_iff₀ (Real.log_pos (by norm_num))]
      have hl3 := log_three_bounds.1
      norm_num at hl3 hlog_le ⊢; linarith only [hl3, hlog_le]
    have hKc_le : P.K_c ≤ 476 / 100 := by
      unfold ClosureParams.K_c
      have hHα : H2α / α ≤ 150565 / 10 ^ 5 := by
        rw [div_le_iff₀ α_pos]
        have h1 := H2α_bounds.2; have h2 := α_bounds.1
        norm_num at h1 h2 ⊢; linarith only [h1, h2]
      have hlog3_nn : 0 ≤ Real.logb 3 (1 / (1 - P.eps_star)) := by
        apply Real.logb_nonneg (by norm_num)
        rw [one_le_div (by norm_num at heps_tiny; linarith only [heps_tiny])]
        linarith only [P.eps_star_nonneg]
      have hmul := mul_le_mul hHα (show 1 + Real.logb 3 (1 / (1 - P.eps_star)) ≤ 1 + 1 / 10 ^ 5 by linarith only [hlog3])
        (by linarith only [hlog3_nn]) (by norm_num)
      norm_num at hmul ⊢; linarith only [hlogMhi, hmul]
    have hlog316 : (83 / 10 : ℝ) < Real.logb 2 (316 : ℝ) := by
      have h10 : (2 : ℝ) ^ (83 : ℕ) < (316 : ℝ) ^ (10 : ℕ) := by norm_num
      have hl := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) h10
      rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hl
      norm_num at hl ⊢; linarith only [hl]
    have hlog316_pos : 0 < Real.logb 2 (316 : ℝ) := by linarith only [hlog316]
    have hαH : α / H2α ≤ 66417 / 10 ^ 5 := by
      rw [div_le_iff₀ H2α_pos]
      have h1 := α_bounds.2; have h2 := H2α_bounds.1
      norm_num at h1 h2 ⊢; linarith only [h1, h2]
    have hratio : (((320 : ℝ) + 1) / (316 : ℝ)) ^ β_star ≤ 321 / 316 := by
      calc
        (((320 : ℝ) + 1) / (316 : ℝ)) ^ β_star ≤ (((320 : ℝ) + 1) / (316 : ℝ)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by unfold β_star; norm_num)
        _ = 321 / 316 := by rw [Real.rpow_one]; norm_num
    have hLneg : (316 : ℝ) ^ (-(β_exact - β_star)) ≤ 1 := by
      rw [Real.rpow_neg (by norm_num)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) (sub_pos.mpr β_star_lt_β_exact).le)
    have hKc_fac : 1 + P.K_c / Real.logb 2 (316 : ℝ) ≤ 1 + (476 / 100) / (83 / 10) := by
      have h1 : P.K_c / Real.logb 2 (316 : ℝ) ≤ (476 / 100) / (83 / 10) :=
        div_le_div₀ (by norm_num) hKc_le (by norm_num) hlog316.le
      linarith only [h1]
    have hγ_eq : P.γ_crt = 39492 / 10 ^ 5 := rfl
    have hCbal_eq : P.C_bal = 1463245 / 10 ^ 4 := rfl
    rw [hγ_eq, hCbal_eq, hM0_R, hLmin_R]
    have hp1 : (39492 / 10 ^ 5 : ℝ) * (1463245 / 10 ^ 4) * (1 - P.eps_star) ^ (-pL) ≤
        (39492 / 10 ^ 5) * (1463245 / 10 ^ 4) * (100001 / 10 ^ 5) :=
      mul_le_mul_of_nonneg_left h1mε (by norm_num)
    have hp2 : (α / H2α) * (1 + P.K_c / Real.logb 2 (316 : ℝ)) ≤
        (66417 / 10 ^ 5) * (1 + (476 / 100) / (83 / 10)) :=
      mul_le_mul hαH hKc_fac (by positivity) (by norm_num)
    have hp3 : (((320 : ℝ) + 1) / (316 : ℝ)) ^ β_star * (316 : ℝ) ^ (-(β_exact - β_star)) ≤ 321 / 316 := by
      have := mul_le_mul hratio hLneg (by positivity) (by norm_num); linarith only [this]
    have hprod12 : (39492 / 10 ^ 5 : ℝ) * (1463245 / 10 ^ 4) * (1 - P.eps_star) ^ (-pL) *
          ((α / H2α) * (1 + P.K_c / Real.logb 2 (316 : ℝ))) ≤
        (39492 / 10 ^ 5) * (1463245 / 10 ^ 4) * (100001 / 10 ^ 5) *
          ((66417 / 10 ^ 5) * (1 + (476 / 100) / (83 / 10))) :=
      mul_le_mul hp1 hp2 (mul_nonneg (div_nonneg α_pos.le H2α_pos.le) (by positivity)) (by norm_num)
    have hprod123 := mul_le_mul hprod12 hp3 (by positivity) (by norm_num)
    have hrew : (39492 / 10 ^ 5 : ℝ) * (1463245 / 10 ^ 4) * (1 - P.eps_star) ^ (-pL) *
        (α / H2α) * (1 + P.K_c / Real.logb 2 (316 : ℝ)) *
        (((320 : ℝ) + 1) / (316 : ℝ)) ^ β_star * (316 : ℝ) ^ (-(β_exact - β_star)) =
        (39492 / 10 ^ 5 : ℝ) * (1463245 / 10 ^ 4) * (1 - P.eps_star) ^ (-pL) *
        ((α / H2α) * (1 + P.K_c / Real.logb 2 (316 : ℝ))) *
        ((((320 : ℝ) + 1) / (316 : ℝ)) ^ β_star * (316 : ℝ) ^ (-(β_exact - β_star))) := by ring
    rw [hrew]
    exact le_trans hprod123 (by norm_num)
  have hMeff_pos : 0 < M_eff := lt_of_lt_of_le P.μ_pos hM1
  have hden_pos : 0 < A_c - P.R_plunge / M_eff := by
    have : P.R_plunge / M_eff ≤ P.R_plunge / P.μ := div_le_div_of_nonneg_left P.R_plunge_pos.le P.μ_pos hM1
    have := (div_lt_iff₀ hA_pos).mp hBA
    have : P.R_plunge / P.μ < A_c := (div_lt_iff₀ P.μ_pos).mpr (by linarith)
    linarith
  have hfin := mul_le_mul hbs_le hmax_le (div_nonneg (Real.rpow_pos_of_pos hMeff_pos _).le hden_pos.le) (by norm_num)
  dsimp only [A_c] at hfin
  exact le_trans hfin (by norm_num)

/-- Global sub-entropic shell density bound (eq. (5.1)):
`q_k ≤ 523 φ(k - 1) 2^{-η(k - 1)}` for ALL `k ≥ 1` (hence `≤ 523.800516 φ(k - 1) 2^{-η(k - 1)}`). -/
theorem divergent_shell_bound {d : ℤ} (hd : d = 1 ∨ d = -1)
    {S : Set ℤ} (hS : AdmissibleSet d 1 S) :
    ∀ k : ℕ, 1 ≤ k →
      q_tot 1 k S ≤ (523 : ℝ) * φ ((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-η * ((k - 1 : ℕ) : ℝ)) := by
  set P := closureParams_H1 d hd
  have hbit : ∀ k : ℕ, 1 ≤ k → shellBit 1 k = k - 1 := by
    intro k hk; rw [shellBit_eq_add 1 k le_rfl hk]; simp [shellBit, shellLo]
  have hlo : ∀ k : ℕ, 1 ≤ k → (shellLo 1 k : ℝ) ^ (-η) = (2 : ℝ) ^ (-η * ((k - 1 : ℕ) : ℝ)) := by
    intro k hk
    unfold shellLo; simp only [mul_one, Nat.cast_pow, Nat.cast_ofNat]
    rw [← Real.rpow_natCast (2 : ℝ) (k - 1), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
  have hbase : ∀ k : ℕ, 1 ≤ k → shellBit 1 k < P.M₀ →
      q_tot 1 k S ≤ (523 : ℝ) * φ (shellBit 1 k : ℝ) * (shellLo 1 k : ℝ) ^ (-η) := by
    intro k hk hlt
    rw [hbit k hk, hlo k hk]
    have hk320 : k ≤ 320 := by
      have hM0 : P.M₀ = 320 := rfl
      rw [hbit k hk, hM0] at hlt; omega
    have hwit := divergent_witness_uncond hd hS k hk320
    have htail_len : DivergentWitness.qWitUncond.tail.length = 320 := by
      rw [List.length_tail, DivergentWitness.qWitUncond_len]
    have hget_tail : DivergentWitness.qWitUncond.tail.getD (k - 1) 0 =
        DivergentWitness.qWitUncond.getD k 0 := by
      cases hq : DivergentWitness.qWitUncond with
      | nil => simp [hq] at htail_len
      | cons a rest =>
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        simp
    have hrat := checkBaseRatiosAux_sound 1 DivergentWitness.qWitUncond.tail
      DivergentWitness.qWitUncond_base_ratios_ok le_rfl (k - 1) (by omega)
    rw [hget_tail, show 1 - 1 + (k - 1) = k - 1 by omega, show 1 + (k - 1) + 1 = k + 1 by omega] at hrat
    have hratR : (DivergentWitness.qWitUncond.getD k 0 : ℝ) *
        (DivergentWitness.pow2EtaUp (k - 1) : ℝ) * ((k + 1 : ℕ) : ℝ) ≤
        500 * (DivergentWitness.shiftS : ℝ) * (10 ^ 9 : ℝ) * 2 := by
      exact_mod_cast hrat
    have hη_ge := pow2EtaUp_ge (k - 1)
    have hφ_ge : (2 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ φ ((k - 1 : ℕ) : ℝ) := by
      unfold φ
      have hlog_ge : (2 : ℝ) ≤ Real.logb 2 (((k - 1 : ℕ) : ℝ) + 4) := by
        have h4 : (2 : ℝ) ^ (2 : ℕ) ≤ ((k - 1 : ℕ) : ℝ) + 4 := by
          linarith [Nat.cast_nonneg (α := ℝ) (k - 1)]
        have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h4
        rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hl
      have hden_le : (((k - 1 : ℕ) : ℝ) + 1) ^ β_star ≤ ((k + 1 : ℕ) : ℝ) := by
        have hge1 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) + 1 := by
          linarith [Nat.cast_nonneg (α := ℝ) (k - 1)]
        calc
          (((k - 1 : ℕ) : ℝ) + 1) ^ β_star ≤ (((k - 1 : ℕ) : ℝ) + 1) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hge1 (by unfold β_star; norm_num)
          _ = ((k - 1 : ℕ) : ℝ) + 1 := Real.rpow_one _
          _ ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : (k - 1) + 1 ≤ k + 1)
      have h1 : (2 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) / (((k - 1 : ℕ) : ℝ) + 1) ^ β_star :=
        div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos (by positivity) _) hden_le
      have h2 : (2 : ℝ) / (((k - 1 : ℕ) : ℝ) + 1) ^ β_star ≤
          Real.logb 2 (((k - 1 : ℕ) : ℝ) + 4) / (((k - 1 : ℕ) : ℝ) + 1) ^ β_star :=
        div_le_div_of_nonneg_right hlog_ge (Real.rpow_pos_of_pos (by positivity) _).le
      exact le_trans h1 h2
    have hSpos : (0 : ℝ) < (DivergentWitness.shiftS : ℝ) := by unfold DivergentWitness.shiftS; positivity
    have h2p : (0 : ℝ) < (2 : ℝ) ^ (η * ((k - 1 : ℕ) : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have hq_le_500 : (DivergentWitness.qWitUncond.getD k 0 : ℝ) / (DivergentWitness.shiftS : ℝ) ≤
        (500 : ℝ) * ((2 : ℝ) / ((k + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (-η * ((k - 1 : ℕ) : ℝ)) := by
      have h1 : (DivergentWitness.qWitUncond.getD k 0 : ℝ) * ((10 ^ 9 : ℝ) * (2 : ℝ) ^ (η * ((k - 1 : ℕ) : ℝ))) *
          ((k + 1 : ℕ) : ℝ) ≤ 500 * (DivergentWitness.shiftS : ℝ) * (10 ^ 9 : ℝ) * 2 := by
        have hm := mul_le_mul_of_nonneg_left hη_ge (Nat.cast_nonneg (DivergentWitness.qWitUncond.getD k 0))
        have hm2 := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (k + 1))
        linarith
      have h2 : (DivergentWitness.qWitUncond.getD k 0 : ℝ) * (2 : ℝ) ^ (η * ((k - 1 : ℕ) : ℝ)) *
          ((k + 1 : ℕ) : ℝ) ≤ 500 * (DivergentWitness.shiftS : ℝ) * 2 := by
        have h1' : ((DivergentWitness.qWitUncond.getD k 0 : ℝ) * (2 : ℝ) ^ (η * ((k - 1 : ℕ) : ℝ)) *
            ((k + 1 : ℕ) : ℝ)) * (10 ^ 9 : ℝ) ≤ (500 * (DivergentWitness.shiftS : ℝ) * 2) * (10 ^ 9 : ℝ) := by
          linarith only [h1]
        exact le_of_mul_le_mul_right h1' (by norm_num)
      have hneg : (2 : ℝ) ^ (-η * ((k - 1 : ℕ) : ℝ)) = ((2 : ℝ) ^ (η * ((k - 1 : ℕ) : ℝ)))⁻¹ := by
        rw [neg_mul, Real.rpow_neg (by norm_num)]
      rw [hneg]
      have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_iff₀ hSpos]
      have h3 : (DivergentWitness.qWitUncond.getD k 0 : ℝ) ≤
          (500 * (DivergentWitness.shiftS : ℝ) * 2) / ((2 : ℝ) ^ (η * ((k - 1 : ℕ) : ℝ)) * ((k + 1 : ℕ) : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have heq : (500 * (DivergentWitness.shiftS : ℝ) * 2) /
          ((2 : ℝ) ^ (η * ((k - 1 : ℕ) : ℝ)) * ((k + 1 : ℕ) : ℝ)) =
          500 * (2 / ((k + 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ (η * ((k - 1 : ℕ) : ℝ)))⁻¹ *
            (DivergentWitness.shiftS : ℝ) := by
        field_simp [h2p.ne', hk1pos.ne']; ring
      linarith
    have hmono : (500 : ℝ) * ((2 : ℝ) / ((k + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (-η * ((k - 1 : ℕ) : ℝ)) ≤
        (523 : ℝ) * φ ((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-η * ((k - 1 : ℕ) : ℝ)) := by
      have h500 : (500 : ℝ) * ((2 : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ 523 * φ ((k - 1 : ℕ) : ℝ) := by
        have := mul_le_mul_of_nonneg_left hφ_ge (by norm_num : (0 : ℝ) ≤ 500)
        linarith [φ_pos (Nat.cast_nonneg (k - 1))]
      exact mul_le_mul_of_nonneg_right h500 (Real.rpow_pos_of_pos (by norm_num) _).le
    exact le_trans hwit (le_trans hq_le_500 hmono)
  have hcl := coupled_ballot_closure P hS (C := (523 : ℝ)) (by norm_num)
    (closure_H1_Ctail_523 d hd) hbase
  intro k hk
  by_cases hlt : shellBit 1 k < P.M₀
  · have := hbase k hk hlt; rwa [hbit k hk, hlo k hk] at this
  · have hA1 : P.A₁ = 1 := rfl
    have := (hcl k hk (by rw [hA1]; exact Nat.le_of_not_lt hlt)).1
    rw [hA1, hbit k hk, hlo k hk] at this
    exact this

/-! ### Part 5: Reusable Pure-Power Log-Ratio Lemma (for Sections 5 & 6) -/

/-- Elementary bound `log_2(u + 4) / u^ε ≤ max (log_2 9) ((9/5)^ε / (e ε log 2))` for all `u ≥ 1`, `ε > 0`. -/
theorem logb2_add4_div_rpow_le {ε : ℝ} (hε : 0 < ε) {u : ℝ} (hu : 1 ≤ u) :
    Real.logb 2 (u + 4) / u ^ ε ≤
      max (Real.logb 2 9) ((9 / 5 : ℝ) ^ ε / (Real.exp 1 * ε * Real.log 2)) := by
  by_cases hu5 : u ≤ 5
  · refine le_trans ?_ (le_max_left _ _)
    have hpow : 1 ≤ u ^ ε := Real.one_le_rpow hu hε.le
    have hlog : Real.logb 2 (u + 4) ≤ Real.logb 2 9 :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
    calc
      Real.logb 2 (u + 4) / u ^ ε ≤ Real.logb 2 (u + 4) / 1 :=
        div_le_div_of_nonneg_left (Real.logb_nonneg (by norm_num) (by linarith)) zero_lt_one hpow
      _ = Real.logb 2 (u + 4) := div_one _
      _ ≤ Real.logb 2 9 := hlog
  · refine le_trans ?_ (le_max_right _ _)
    have h5lt : 5 < u := lt_of_not_ge hu5
    set v : ℝ := u + 4
    have hv_pos : 0 < v := by dsimp only [v]; linarith
    have hv_le : v ≤ (9 / 5 : ℝ) * u := by dsimp only [v]; linarith
    -- `v^ε = exp(ε log v) ≥ e * (ε log v)` since `exp(t - 1) ≥ t`
    have hve : Real.exp 1 * (ε * Real.log v) ≤ v ^ ε := by
      have h1 := Real.add_one_le_exp (ε * Real.log v - 1)
      have h2 : ε * Real.log v ≤ Real.exp (ε * Real.log v - 1) := by linarith
      rw [Real.exp_sub] at h2
      have h3 := (le_div_iff₀ (Real.exp_pos 1)).mp h2
      rw [Real.rpow_def_of_pos hv_pos, mul_comm (Real.log v) ε]; linarith
    have hv_pow : v ^ ε ≤ (9 / 5 : ℝ) ^ ε * u ^ ε := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 9 / 5) (by linarith)]
      exact Real.rpow_le_rpow hv_pos.le hv_le hε.le
    have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogv_pos : 0 < Real.log v := Real.log_pos (by dsimp only [v]; linarith)
    unfold Real.logb
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hcomb : Real.exp 1 * ε * Real.log v ≤ (9 / 5 : ℝ) ^ ε * u ^ ε := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcomb hl2_pos.le
    linarith only [hmul, show Real.log v * (Real.exp 1 * ε * Real.log 2) =
        Real.exp 1 * ε * Real.log v * Real.log 2 by ring,
      show (9 / 5 : ℝ) ^ ε * (Real.log 2 * u ^ ε) = (9 / 5 : ℝ) ^ ε * u ^ ε * Real.log 2 by ring]

/-! ### Part 6: Theorem 1.1(i) — Sub-Entropic Prefix Occupation -/

private theorem pow2H2Lo_le (m : ℕ) :
    (DivergentWitness.pow2H2Lo m : ℝ) ≤ (10 ^ 9 : ℝ) * (2 : ℝ) ^ (H2α * (m : ℝ)) := by
  induction m with
  | zero => simp [DivergentWitness.pow2H2Lo]; norm_num
  | succ m ih =>
    have h2H := two_rpow_H2α_bounds.1
    have hstep_nat : DivergentWitness.pow2H2Lo (m + 1) * 100000 ≤
        DivergentWitness.pow2H2Lo m * 193181 := by
      change (DivergentWitness.pow2H2Lo m * 193181) / 100000 * 100000 ≤
        DivergentWitness.pow2H2Lo m * 193181
      exact Nat.div_mul_le_self _ _
    have hstepR : (DivergentWitness.pow2H2Lo (m + 1) : ℝ) ≤
        (DivergentWitness.pow2H2Lo m : ℝ) * (193181 / 10 ^ 5 : ℝ) := by
      have hR : (DivergentWitness.pow2H2Lo (m + 1) : ℝ) * 100000 ≤
          (DivergentWitness.pow2H2Lo m : ℝ) * 193181 := by exact_mod_cast hstep_nat
      linarith
    have hpow : (2 : ℝ) ^ (H2α * ((m + 1 : ℕ) : ℝ)) = (2 : ℝ) ^ (H2α * (m : ℝ)) * (2 : ℝ) ^ H2α := by
      push_cast; rw [mul_add, mul_one, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    rw [hpow, ← mul_assoc]
    calc
      (DivergentWitness.pow2H2Lo (m + 1) : ℝ)
          ≤ (DivergentWitness.pow2H2Lo m : ℝ) * (193181 / 10 ^ 5 : ℝ) := hstepR
      _ ≤ ((10 ^ 9 : ℝ) * (2 : ℝ) ^ (H2α * (m : ℝ))) * (2 : ℝ) ^ H2α :=
            mul_le_mul ih h2H.le (by norm_num) (by positivity)

private theorem checkBaseOccAux_sound (k pow2 pH2 cum : ℕ) (qs : List ℕ)
    (hok : DivergentWitness.checkBaseOccAux k pow2 pH2 cum qs = true)
    (hpow2 : pow2 = 2 ^ k) (hpH2 : pH2 = DivergentWitness.pow2H2Lo (k - 1))
    (hk1 : 1 ≤ k) (i : ℕ) (hi : i < qs.length) (hge2 : 2 ≤ k + i) :
    ((k + i - 1) * DivergentWitness.shiftS +
      (cum + ∑ j ∈ Finset.range (i + 1), 2 ^ (k + j) * qs.getD j 0)) * (k + i + 2) * 1000000000 ≤
      2179 * DivergentWitness.pow2H2Lo (k + i - 1) * DivergentWitness.shiftS * 2 := by
  induction qs generalizing k pow2 pH2 cum i with
  | nil => simp at hi
  | cons qk rest ih =>
    unfold DivergentWitness.checkBaseOccAux at hok
    simp only [Bool.and_eq_true] at hok
    cases i with
    | zero =>
      simp only [add_zero, Finset.range_one, Finset.sum_singleton, List.getD_cons_zero]
      have hnotlt : ¬ (k < 2) := by omega
      have h1 := hok.1
      rw [if_neg hnotlt, decide_eq_true_eq, hpow2, hpH2] at h1
      exact h1
    | succ i' =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
      have hpow2' : 2 * pow2 = 2 ^ (k + 1) := by rw [hpow2, pow_succ']
      have hpH2' : (pH2 * 193181) / 100000 = DivergentWitness.pow2H2Lo ((k + 1) - 1) := by
        rw [hpH2, show (k + 1) - 1 = (k - 1) + 1 by omega]; rfl
      have hih := ih (k + 1) (2 * pow2) ((pH2 * 193181) / 100000) (cum + pow2 * qk)
        hok.2 hpow2' hpH2' (by omega) i' hi (by omega)
      have hsum_eq : cum + pow2 * qk + ∑ j ∈ Finset.range (i' + 1), 2 ^ (k + 1 + j) * rest.getD j 0 =
          cum + ∑ j ∈ Finset.range (i' + 2), 2 ^ (k + j) * (qk :: rest).getD j 0 := by
        conv_rhs => rw [Finset.sum_range_succ']
        simp only [add_zero, List.getD_cons_zero, List.getD_cons_succ, hpow2]
        have hcongr : ∑ j ∈ Finset.range (i' + 1), 2 ^ (k + 1 + j) * rest.getD j 0 =
            ∑ j ∈ Finset.range (i' + 1), 2 ^ (k + (j + 1)) * rest.getD j 0 :=
          Finset.sum_congr rfl fun j _ => by congr 2; omega
        rw [hcongr]; ring
      rw [hsum_eq, show k + 1 + i' = k + (i' + 1) by omega] at hih
      exact hih

private def occPowCeil : ℕ → ℕ
  | 0 => 10 ^ 8
  | j + 1 => (occPowCeil j * 51765 + 99999) / 100000

private def occTermCeil (j : ℕ) : ℕ :=
  (320 * occPowCeil j + (320 - j) - 1) / (320 - j)

private theorem occ_part1_nat_sum :
    ∑ j ∈ Finset.range 21, occTermCeil j ≤ 208021000 := by decide

/-- Helper: exact `j = 0..20` finite geometric-rational sum `< 2.08021`. -/
private theorem occ_part1_sum_le :
    ∑ j ∈ Finset.range 21, ((320 : ℝ) / ((320 - j : ℕ) : ℝ)) * (51765 / 10 ^ 5 : ℝ) ^ j ≤
      208021 / 10 ^ 5 := by
  have hpow : ∀ j : ℕ, (51765 / 10 ^ 5 : ℝ) ^ j ≤ (occPowCeil j : ℝ) / (10 ^ 8 : ℝ) := by
    intro j
    induction j with
    | zero => unfold occPowCeil; norm_num
    | succ j ih =>
      rw [pow_succ]
      have h1 : (51765 / 10 ^ 5 : ℝ) ^ j * (51765 / 10 ^ 5 : ℝ) ≤
          ((occPowCeil j : ℝ) / (10 ^ 8 : ℝ)) * (51765 / 10 ^ 5 : ℝ) :=
        mul_le_mul_of_nonneg_right ih (by norm_num)
      have hnat : occPowCeil j * 51765 ≤ occPowCeil (j + 1) * 100000 := by
        have hdef : occPowCeil (j + 1) = (occPowCeil j * 51765 + 99999) / 100000 := rfl
        rw [hdef]
        have hdiv := Nat.div_add_mod (occPowCeil j * 51765 + 99999) 100000
        have hmod := Nat.mod_lt (occPowCeil j * 51765 + 99999) (by decide : 0 < 100000)
        rw [mul_comm] at hdiv; omega
      have hR : (occPowCeil j : ℝ) * 51765 ≤ (occPowCeil (j + 1) : ℝ) * 100000 := by exact_mod_cast hnat
      have h2 : ((occPowCeil j : ℝ) / (10 ^ 8 : ℝ)) * (51765 / 10 ^ 5 : ℝ) ≤
          (occPowCeil (j + 1) : ℝ) / (10 ^ 8 : ℝ) := by
        rw [div_mul_div_comm, div_le_div_iff₀ (by norm_num) (by norm_num)]
        linarith only [hR]
      exact le_trans h1 h2
  have hterm : ∀ j ∈ Finset.range 21,
      ((320 : ℝ) / ((320 - j : ℕ) : ℝ)) * (51765 / 10 ^ 5 : ℝ) ^ j ≤
        (occTermCeil j : ℝ) / (10 ^ 8 : ℝ) := by
    intro j hj
    have hjlt : j < 21 := Finset.mem_range.mp hj
    have hden_pos : 0 < 320 - j := by omega
    have hdenR : (0 : ℝ) < ((320 - j : ℕ) : ℝ) := by exact_mod_cast hden_pos
    have h1 := mul_le_mul_of_nonneg_left (hpow j) (div_nonneg (by norm_num : (0 : ℝ) ≤ 320) hdenR.le)
    have hnat : 320 * occPowCeil j ≤ occTermCeil j * (320 - j) := by
      unfold occTermCeil
      have hdiv := Nat.div_add_mod (320 * occPowCeil j + (320 - j) - 1) (320 - j)
      have hmod := Nat.mod_lt (320 * occPowCeil j + (320 - j) - 1) hden_pos
      rw [mul_comm] at hdiv; omega
    have hR : (320 : ℝ) * (occPowCeil j : ℝ) ≤ (occTermCeil j : ℝ) * ((320 - j : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have h2 : ((320 : ℝ) / ((320 - j : ℕ) : ℝ)) * ((occPowCeil j : ℝ) / (10 ^ 8 : ℝ)) ≤
        (occTermCeil j : ℝ) / (10 ^ 8 : ℝ) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hR]
    exact le_trans h1 h2
  calc
    ∑ j ∈ Finset.range 21, ((320 : ℝ) / ((320 - j : ℕ) : ℝ)) * (51765 / 10 ^ 5 : ℝ) ^ j
        ≤ ∑ j ∈ Finset.range 21, (occTermCeil j : ℝ) / (10 ^ 8 : ℝ) :=
          Finset.sum_le_sum hterm
    _ = ((∑ j ∈ Finset.range 21, occTermCeil j : ℕ) : ℝ) / (10 ^ 8 : ℝ) := by
          rw [← Finset.sum_div]; push_cast; rfl
    _ ≤ (208021000 : ℝ) / (10 ^ 8 : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast occ_part1_nat_sum) (by norm_num)
    _ = 208021 / 10 ^ 5 := by norm_num

set_option maxHeartbeats 1200000 in
/-- Core occupation bound for `O ∩ [1, X]` with sharp certified prefactor `2179 < 2179.1183`. -/
theorem divergent_prefix_occupation_2179 {d x₀ : ℤ} (hd : d = 1 ∨ d = -1)
    (hdiv : IsDivergentOrbit d x₀) (X : ℝ) (hX : 2 ≤ X) :
    (((Finset.Icc (1 : ℤ) (Int.floor X)).filter (· ∈ orbitSet d x₀)).card : ℝ) ≤
      (2179 : ℝ) * X ^ H2α * ψ (Real.logb 2 X) := by
  set nX : ℕ := Nat.floor X
  have hnX2 : 2 ≤ nX := Nat.le_floor (by simpa using hX)
  set K : ℕ := Nat.log 2 nX + 1
  have hK2 : 2 ≤ K := by
    have : 1 ≤ Nat.log 2 nX := Nat.le_log_of_pow_le (by decide) (by omega)
    omega
  have h2Km1_le : (2 : ℝ) ^ (K - 1) ≤ X := by
    have h1 : 2 ^ (K - 1) ≤ nX := by
      have : K - 1 = Nat.log 2 nX := by omega
      rw [this]; exact Nat.pow_log_le_self 2 (by omega)
    exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by linarith))
  have hX_lt_2K : X < (2 : ℝ) ^ K := by
    have h1 : nX < 2 ^ K := Nat.lt_pow_succ_log_self (by decide : 1 < 2) nX
    have h2 : X < (nX : ℝ) + 1 := Nat.lt_floor_add_one X
    have h3 : (nX : ℝ) + 1 ≤ (2 : ℝ) ^ K := by exact_mod_cast h1
    linarith
  have hfl_lt_2K : Int.floor X < (2 : ℤ) ^ K := by
    have h1 : (Int.floor X : ℝ) ≤ X := Int.floor_le X
    have h2 : (Int.floor X : ℝ) < ((2 : ℤ) ^ K : ℝ) := by push_cast; linarith
    exact_mod_cast h2
  -- Split `O ∩ [1, ⌊X⌋]` into even prefix `{x_0, ..., x_v}` (`≤ K - 1` elements) and tail `O'`
  set v := minOddIdx hdiv
  set O' := orbitTail hdiv
  have hS := admissible_divergent_tail hd hdiv
  have hcard_split :
      ((Finset.Icc (1 : ℤ) (Int.floor X)).filter (· ∈ orbitSet d x₀)).card ≤
        (K - 1) + ∑ k ∈ Finset.Icc 1 K, e_tot 1 k O' := by
    set S_all := (Finset.Icc (1 : ℤ) (Int.floor X)).filter (· ∈ orbitSet d x₀)
    set S_pre := S_all.filter (fun x => ∃ t ≤ v, T_d_iter d t x₀ = x)
    set S_tail := S_all.filter (fun x => x ∈ O')
    have hcov : S_all ⊆ S_pre ∪ S_tail := by
      intro x hx
      simp only [S_all, Finset.mem_filter, orbitSet, Set.mem_range] at hx
      rcases hx.2 with ⟨t, rfl⟩
      simp only [Finset.mem_union, S_pre, S_tail, Finset.mem_filter]
      by_cases htv : t ≤ v
      · left; exact ⟨Finset.mem_filter.mpr ⟨hx.1, t, rfl⟩, t, htv, rfl⟩
      · right; exact ⟨Finset.mem_filter.mpr ⟨hx.1, t, rfl⟩, t - (v + 1), by
          dsimp only; congr 1; omega⟩
    -- Prefix bound: `S_pre.card ≤ K - 1`
    have hpre_card : S_pre.card ≤ K - 1 := by
      have hsub_pre : S_pre ⊆ (Finset.range (K - 1)).image
          (fun j => (2 : ℤ) ^ j * T_d_iter d v x₀) := by
        intro x hx
        simp only [S_pre, S_all, Finset.mem_filter, Finset.mem_Icc] at hx
        rcases hx.2 with ⟨t, htv, rfl⟩
        have heq := minOddIdx_prefix_eq hdiv htv
        have hxv3 := minOddIdx_ge_three hd hdiv
        have hlt2K : (2 : ℤ) ^ (v - t) * 3 < (2 : ℤ) ^ K := by
          have h1 : (2 : ℤ) ^ (v - t) * 3 ≤ (2 : ℤ) ^ (v - t) * T_d_iter d v x₀ :=
            mul_le_mul_of_nonneg_left hxv3 (by positivity)
          linarith only [h1, heq, hx.1.1.2, hfl_lt_2K]
        have hj_lt : v - t < K - 1 := by
          by_contra hge
          have hpow : (2 : ℤ) ^ (K - 1) ≤ (2 : ℤ) ^ (v - t) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have h2K : (2 : ℤ) ^ K = 2 * (2 : ℤ) ^ (K - 1) := by
            have : K = (K - 1) + 1 := by omega
            conv_lhs => rw [this, pow_succ']
          linarith
        exact Finset.mem_image.mpr ⟨v - t, Finset.mem_range.mpr hj_lt, heq.symm⟩
      exact le_trans (Finset.card_le_card hsub_pre) (le_trans Finset.card_image_le (by simp))
    -- Tail bound: `S_tail ⊆ ⋃_{k ∈ [1, K]} shellElems 1 k O'`
    have htail_card : S_tail.card ≤ ∑ k ∈ Finset.Icc 1 K, e_tot 1 k O' := by
      have hsub_tail : S_tail ⊆ (Finset.Icc 1 K).biUnion (fun k => shellElems 1 k O') := by
        intro x hx
        simp only [S_tail, S_all, Finset.mem_filter, Finset.mem_Icc] at hx
        have hxpos : 1 ≤ x := hx.1.1.1
        have hxlt : x < (2 : ℤ) ^ K := lt_of_le_of_lt hx.1.1.2 hfl_lt_2K
        set k := Nat.log 2 x.toNat + 1
        have hxnat : (x.toNat : ℤ) = x := Int.toNat_of_nonneg (by omega)
        have h1 : 2 ^ (k - 1) ≤ x.toNat := by
          rw [show k - 1 = Nat.log 2 x.toNat by omega]
          exact Nat.pow_log_le_self 2 (by omega)
        have h2 : x.toNat < 2 ^ k := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x.toNat
        have hkK : k ≤ K := by
          have hxltN : x.toNat < 2 ^ K := by exact_mod_cast (by rwa [hxnat] : (x.toNat : ℤ) < 2 ^ K)
          have := Nat.log_lt_of_lt_pow (by omega : x.toNat ≠ 0) hxltN
          omega
        refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨by omega, hkK⟩, ?_⟩
        simp only [shellElems, Finset.mem_filter, mem_shellI_iff (by omega : 1 ≤ k), shellLo, mul_one]
        refine ⟨⟨?_, ?_⟩, hx.2⟩
        · have : ((2 ^ (k - 1) : ℕ) : ℤ) ≤ (x.toNat : ℤ) := by exact_mod_cast h1
          simpa [hxnat] using this
        · have : (x.toNat : ℤ) < ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast h2
          rw [hxnat] at this
          have hpow : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
            have : k = (k - 1) + 1 := by omega
            conv_lhs => rw [this, pow_succ']
          push_cast at this ⊢; linarith
      exact le_trans (Finset.card_le_card hsub_tail) Finset.card_biUnion_le
    calc
      S_all.card ≤ (S_pre ∪ S_tail).card := Finset.card_le_card hcov
      _ ≤ S_pre.card + S_tail.card := Finset.card_union_le _ _
      _ ≤ (K - 1) + ∑ k ∈ Finset.Icc 1 K, e_tot 1 k O' := Nat.add_le_add hpre_card htail_card
  -- Key monotonicity eq. (5.2): `φ(K - 1) < ψ(K) < ψ(log_2 X)` and `2^{H2α(K - 1)} ≤ X^{H2α}`
  have hXpow : (2 : ℝ) ^ (H2α * ((K - 1 : ℕ) : ℝ)) ≤ X ^ H2α := by
    rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    exact Real.rpow_le_rpow (by positivity) h2Km1_le H2α_pos.le
  have hlogX_pos : 0 < Real.logb 2 X := Real.logb_pos (by norm_num) (by linarith)
  have hlogX_lt_K : Real.logb 2 X < (K : ℝ) := by
    have := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by linarith) hX_lt_2K
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
  have hψ_K_le : ψ (K : ℝ) < ψ (Real.logb 2 X) :=
    strictAntiOn_ψ (Set.mem_Ioi.mpr hlogX_pos) (Set.mem_Ioi.mpr (by positivity)) hlogX_lt_K
  have hφ_lt_ψ : φ ((K - 1 : ℕ) : ℝ) < ψ (Real.logb 2 X) := by
    have h1 : φ ((K - 1 : ℕ) : ℝ) < ψ (K : ℝ) := by
      unfold φ ψ
      have hK_eq : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by rw [Nat.cast_sub (by omega)]; simp
      rw [hK_eq]
      exact div_lt_div_of_pos_right
        (Real.logb_lt_logb (by norm_num) (by positivity) (by linarith))
        (Real.rpow_pos_of_pos (by positivity) _)
    exact lt_trans h1 hψ_K_le
  -- Split `K ≤ 320` (kernel-verified table `qWitUncond_base_occ_ok`) vs `K > 320` (3-part analytic sum)
  by_cases hK320 : K ≤ 320
  · -- Finite shells `2 ≤ K ≤ 320` via `qWitUncond_base_occ_ok`
    have hSpos : (0 : ℝ) < (DivergentWitness.shiftS : ℝ) := by unfold DivergentWitness.shiftS; positivity
    have he_sum : (∑ k ∈ Finset.Icc 1 K, (e_tot 1 k O' : ℝ)) * (DivergentWitness.shiftS : ℝ) ≤
        ((∑ j ∈ Finset.range K, 2 ^ (1 + j) * DivergentWitness.qWitUncond.tail.getD j 0 : ℕ) : ℝ) := by
      have hbij : ∑ k ∈ Finset.Icc 1 K, (e_tot 1 k O' : ℝ) * (DivergentWitness.shiftS : ℝ) ≤
          ∑ j ∈ Finset.range K, ((2 ^ (1 + j) * DivergentWitness.qWitUncond.tail.getD j 0 : ℕ) : ℝ) := by
        rw [show Finset.Icc 1 K = (Finset.range K).image (fun j => 1 + j) by
          ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
          · rintro ⟨j, hj, rfl⟩; omega]
        rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
        refine Finset.sum_le_sum fun j hj => ?_
        have hjK : j < K := Finset.mem_range.mp hj
        have hwit := divergent_witness_uncond hd hS (1 + j) (by omega)
        have hget : DivergentWitness.qWitUncond.tail.getD j 0 =
            DivergentWitness.qWitUncond.getD (1 + j) 0 := by
          cases hq : DivergentWitness.qWitUncond with
          | nil => have := DivergentWitness.qWitUncond_len; simp [hq] at this
          | cons _ _ => simp [add_comm]
        rw [hget]
        unfold q_tot at hwit
        simp only [show 1 + j ≠ 0 by omega, ↓reduceIte, shellLo, mul_one, Nat.add_sub_cancel_left] at hwit
        have h2pow : 2 * ((2 ^ j : ℕ) : ℝ) = ((2 ^ (1 + j) : ℕ) : ℝ) := by
          push_cast; rw [add_comm, pow_succ']
        rw [h2pow] at hwit
        have hmul := (div_le_div_iff₀ (by positivity) hSpos).mp hwit
        push_cast at hmul ⊢; linarith only [hmul]
      rw [Finset.sum_mul]; simpa [Nat.cast_sum] using hbij
    have htail_len : DivergentWitness.qWitUncond.tail.length = 320 := by
      rw [List.length_tail, DivergentWitness.qWitUncond_len]
    have hocc := checkBaseOccAux_sound 1 2 1000000000 0 DivergentWitness.qWitUncond.tail
      DivergentWitness.qWitUncond_base_occ_ok rfl rfl le_rfl (K - 1) (by omega) (by omega)
    rw [zero_add, show 1 + (K - 1) = K by omega, show K - 1 + 1 = K by omega] at hocc
    have hoccR : (((K - 1 : ℕ) : ℝ) * (DivergentWitness.shiftS : ℝ) +
        ((∑ j ∈ Finset.range K, 2 ^ (1 + j) * DivergentWitness.qWitUncond.tail.getD j 0 : ℕ) : ℝ)) *
        ((K + 2 : ℕ) : ℝ) * (10 ^ 9 : ℝ) ≤
        2179 * (DivergentWitness.pow2H2Lo (K - 1) : ℝ) * (DivergentWitness.shiftS : ℝ) * 2 := by
      exact_mod_cast hocc
    have hψ_ge : (2 : ℝ) / ((K + 2 : ℕ) : ℝ) ≤ ψ (K : ℝ) := by
      unfold ψ
      have hlog_ge : (2 : ℝ) ≤ Real.logb 2 ((K : ℝ) + 4) := by
        have h4 : (2 : ℝ) ^ (2 : ℕ) ≤ (K : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) K]
        have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h4
        rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hl
      have hden_le : (K : ℝ) ^ β_star ≤ ((K + 2 : ℕ) : ℝ) := by
        have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
        calc
          (K : ℝ) ^ β_star ≤ (K : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hK1 (by unfold β_star; norm_num)
          _ = (K : ℝ) := Real.rpow_one _
          _ ≤ ((K + 2 : ℕ) : ℝ) := by push_cast; linarith
      exact le_trans (div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos (by positivity) _) hden_le)
        (div_le_div_of_nonneg_right hlog_ge (Real.rpow_pos_of_pos (by positivity) _).le)
    have hpow2H := pow2H2Lo_le (K - 1)
    have hcardR : (((Finset.Icc (1 : ℤ) (Int.floor X)).filter (· ∈ orbitSet d x₀)).card : ℝ) ≤
        ((K - 1 : ℕ) : ℝ) + ∑ k ∈ Finset.Icc 1 K, (e_tot 1 k O' : ℝ) := by
      exact_mod_cast hcard_split
    have hS1 : ((((K - 1 : ℕ) : ℝ) + ∑ k ∈ Finset.Icc 1 K, (e_tot 1 k O' : ℝ)) * (DivergentWitness.shiftS : ℝ)) *
        ((K + 2 : ℕ) : ℝ) * (10 ^ 9 : ℝ) ≤
        2179 * ((10 ^ 9 : ℝ) * (2 : ℝ) ^ (H2α * ((K - 1 : ℕ) : ℝ))) * (DivergentWitness.shiftS : ℝ) * 2 := by
      have hA : (((K - 1 : ℕ) : ℝ) + ∑ k ∈ Finset.Icc 1 K, (e_tot 1 k O' : ℝ)) * (DivergentWitness.shiftS : ℝ) ≤
          ((K - 1 : ℕ) : ℝ) * (DivergentWitness.shiftS : ℝ) +
          ((∑ j ∈ Finset.range K, 2 ^ (1 + j) * DivergentWitness.qWitUncond.tail.getD j 0 : ℕ) : ℝ) := by linarith
      have hB := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg (K + 2)))
        (by positivity : (0 : ℝ) ≤ 10 ^ 9)
      have hC : 2179 * (DivergentWitness.pow2H2Lo (K - 1) : ℝ) * (DivergentWitness.shiftS : ℝ) * 2 ≤
          2179 * ((10 ^ 9 : ℝ) * (2 : ℝ) ^ (H2α * ((K - 1 : ℕ) : ℝ))) * (DivergentWitness.shiftS : ℝ) * 2 := by
        have hm1 := mul_le_mul_of_nonneg_left hpow2H (by norm_num : (0 : ℝ) ≤ 2179)
        have hm2 := mul_le_mul_of_nonneg_right hm1 hSpos.le
        linarith only [hm2]
      linarith only [hB, hoccR, hC]
    have hK2pos : (0 : ℝ) < ((K + 2 : ℕ) : ℝ) := by positivity
    have hS2 : ((K - 1 : ℕ) : ℝ) + ∑ k ∈ Finset.Icc 1 K, (e_tot 1 k O' : ℝ) ≤
        2179 * (2 : ℝ) ^ (H2α * ((K - 1 : ℕ) : ℝ)) * (2 / ((K + 2 : ℕ) : ℝ)) := by
      have h1 : (((K - 1 : ℕ) : ℝ) + ∑ k ∈ Finset.Icc 1 K, (e_tot 1 k O' : ℝ)) * ((K + 2 : ℕ) : ℝ) ≤
          2179 * (2 : ℝ) ^ (H2α * ((K - 1 : ℕ) : ℝ)) * 2 := by
        have h1' : (((K - 1 : ℕ) : ℝ) + ∑ k ∈ Finset.Icc 1 K, (e_tot 1 k O' : ℝ)) * ((K + 2 : ℕ) : ℝ) *
            ((DivergentWitness.shiftS : ℝ) * (10 ^ 9 : ℝ)) ≤
            (2179 * (2 : ℝ) ^ (H2α * ((K - 1 : ℕ) : ℝ)) * 2) *
            ((DivergentWitness.shiftS : ℝ) * (10 ^ 9 : ℝ)) := by
          linarith only [hS1]
        exact le_of_mul_le_mul_right h1' (mul_pos hSpos (by norm_num))
      rw [show 2179 * (2 : ℝ) ^ (H2α * ((K - 1 : ℕ) : ℝ)) * (2 / ((K + 2 : ℕ) : ℝ)) =
          (2179 * (2 : ℝ) ^ (H2α * ((K - 1 : ℕ) : ℝ)) * 2) / ((K + 2 : ℕ) : ℝ) by ring,
        le_div_iff₀ hK2pos]
      exact h1
    have hS3 : 2179 * (2 : ℝ) ^ (H2α * ((K - 1 : ℕ) : ℝ)) * (2 / ((K + 2 : ℕ) : ℝ)) ≤
        2179 * X ^ H2α * ψ (Real.logb 2 X) := by
      have h1 := mul_le_mul hXpow (le_trans hψ_ge hψ_K_le.le) (by positivity) (by positivity)
      linarith
    linarith
  · -- Tail regime `K > 320`: apply `divergent_shell_bound` + 3-part sum split with `K₁ = 20`
    have hK321 : 321 ≤ K := by omega
    have hshell := divergent_shell_bound hd hS
    have h2mH := two_rpow_H2α_bounds.2.2.2
    have h2mH_pos : (0 : ℝ) < (2 : ℝ) ^ (-H2α) := Real.rpow_pos_of_pos (by norm_num) _
    have h1mr_pos : (0 : ℝ) < 1 - (2 : ℝ) ^ (-H2α) := by linarith
    -- Convert `∑_{k=1}^K e_k` to `2 * 523 * φ(K-1) * 2^{H2α(K-1)} * ∑_{j=0}^{K-1} (φ(K-1-j)/φ(K-1)) 2^{-H2α j}`
    have hsum_e : ∑ k ∈ Finset.Icc 1 K, (e_tot 1 k O' : ℝ) ≤
        2 * (523 : ℝ) * (φ ((K - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (H2α * ((K - 1 : ℕ) : ℝ))) *
          ∑ j ∈ Finset.range K, (φ ((K - 1 - j : ℕ) : ℝ) / φ ((K - 1 : ℕ) : ℝ)) *
            ((2 : ℝ) ^ (-H2α)) ^ j := by
      have hterm : ∀ k ∈ Finset.Icc 1 K,
          (e_tot 1 k O' : ℝ) ≤
            2 * (523 : ℝ) * φ ((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (H2α * ((k - 1 : ℕ) : ℝ)) := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hq := hshell k hk1
        unfold q_tot at hq
        simp only [show k ≠ 0 by omega, ↓reduceIte, shellLo, mul_one] at hq
        have h2k : (0 : ℝ) < 2 * ((2 ^ (k - 1) : ℕ) : ℝ) := by positivity
        have hmul := (div_le_iff₀ h2k).mp hq
        have hpow_comb : (2 : ℝ) ^ (-η * ((k - 1 : ℕ) : ℝ)) * (2 * ((2 ^ (k - 1) : ℕ) : ℝ)) =
            2 * (2 : ℝ) ^ (H2α * ((k - 1 : ℕ) : ℝ)) := by
          push_cast
          rw [← Real.rpow_natCast (2 : ℝ) (k - 1),
              show (2 : ℝ) ^ (-η * ((k - 1 : ℕ) : ℝ)) * (2 * (2 : ℝ) ^ ((k - 1 : ℕ) : ℝ)) =
                2 * ((2 : ℝ) ^ (-η * ((k - 1 : ℕ) : ℝ)) * (2 : ℝ) ^ ((k - 1 : ℕ) : ℝ)) by ring,
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 2; unfold η; ring
        linarith [show 523 * φ ((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-η * ((k - 1 : ℕ) : ℝ)) *
            (2 * ((2 ^ (k - 1) : ℕ) : ℝ)) =
            2 * 523 * φ ((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (H2α * ((k - 1 : ℕ) : ℝ)) by
          rw [mul_assoc (523 * φ ((k - 1 : ℕ) : ℝ)), hpow_comb]; ring]
      refine le_trans (Finset.sum_le_sum hterm) ?_
      -- Reindex `k = K - j` for `j ∈ Finset.range K`
      have hreindex : ∑ k ∈ Finset.Icc 1 K,
          2 * (523 : ℝ) * φ ((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (H2α * ((k - 1 : ℕ) : ℝ)) =
          ∑ j ∈ Finset.range K,
            2 * (523 : ℝ) * φ ((K - 1 - j : ℕ) : ℝ) * (2 : ℝ) ^ (H2α * ((K - 1 - j : ℕ) : ℝ)) := by
        refine Finset.sum_bij (fun k _ => K - k)
          (fun k hk => Finset.mem_range.mpr (by dsimp only; have := Finset.mem_Icc.mp hk; omega))
          (fun k₁ hk₁ k₂ hk₂ hEq => by
            dsimp only at hEq; have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
          (fun j hj => ⟨K - j, Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hj; omega, by omega⟩,
            by dsimp only; have := Finset.mem_range.mp hj; omega⟩)
          (fun k hk => by
            dsimp only
            have := Finset.mem_Icc.mp hk
            have hidx : K - 1 - (K - k) = k - 1 := by omega
            rw [hidx])
      rw [hreindex, Finset.mul_sum]
      refine le_of_eq (Finset.sum_congr rfl fun j hj => ?_)
      have hjK : j < K := Finset.mem_range.mp hj
      have hφ_ne : φ ((K - 1 : ℕ) : ℝ) ≠ 0 := (φ_pos (Nat.cast_nonneg _)).ne'
      have hpow_sub : (2 : ℝ) ^ (H2α * ((K - 1 - j : ℕ) : ℝ)) =
          (2 : ℝ) ^ (H2α * ((K - 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ (-H2α)) ^ j := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-H2α)) j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; rw [Nat.cast_sub (by omega : j ≤ K - 1)]; ring
      rw [hpow_sub]
      conv_rhs =>
        rw [show 2 * (523 : ℝ) * (φ ((K - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (H2α * ((K - 1 : ℕ) : ℝ))) *
            (φ ((K - 1 - j : ℕ) : ℝ) / φ ((K - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (-H2α)) ^ j) =
            2 * (523 : ℝ) * (φ ((K - 1 : ℕ) : ℝ) * (φ ((K - 1 - j : ℕ) : ℝ) / φ ((K - 1 : ℕ) : ℝ))) *
            ((2 : ℝ) ^ (H2α * ((K - 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ (-H2α)) ^ j) by ring,
          mul_div_cancel₀ _ hφ_ne]
    -- Bound the `j`-sum in 3 pieces: `[0, 20]`, `[21, K/2]`, `[K/2 + 1, K - 1]`
    set r : ℝ := (2 : ℝ) ^ (-H2α)
    have hratio_bd : ∀ j ∈ Finset.range K,
        (φ ((K - 1 - j : ℕ) : ℝ) / φ ((K - 1 : ℕ) : ℝ)) * r ^ j ≤
          (if j < 21 then ((320 : ℝ) / ((320 - j : ℕ) : ℝ)) * (51765 / 10 ^ 5 : ℝ) ^ j
           else if j ≤ K / 2 then 2 * r ^ j
           else 2 * (K : ℝ) * r ^ j) := by
      intro j hj
      have hjK : j < K := Finset.mem_range.mp hj
      have hlog_le : Real.logb 2 (((K - 1 - j : ℕ) : ℝ) + 4) ≤ Real.logb 2 (((K - 1 : ℕ) : ℝ) + 4) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) (by
          have : (K - 1 - j : ℕ) ≤ K - 1 := Nat.sub_le _ _
          have : ((K - 1 - j : ℕ) : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by exact_mod_cast this
          linarith)
      have hden_pos : 0 < (((K - 1 - j : ℕ) : ℝ) + 1) ^ β_star := Real.rpow_pos_of_pos (by positivity) _
      have hK_eq : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by rw [Nat.cast_sub (by omega)]; simp
      have hKj_eq : ((K - 1 - j : ℕ) : ℝ) + 1 = ((K - j : ℕ) : ℝ) := by
        have : K - 1 - j + 1 = K - j := by omega
        exact_mod_cast this
      have hφ_ratio : φ ((K - 1 - j : ℕ) : ℝ) / φ ((K - 1 : ℕ) : ℝ) ≤
          ((K : ℝ) / ((K - j : ℕ) : ℝ)) ^ β_star := by
        unfold φ
        rw [hK_eq, hKj_eq, div_div_div_comm, Real.div_rpow (by positivity) (by positivity)]
        have h1 : Real.logb 2 (((K - 1 - j : ℕ) : ℝ) + 4) / Real.logb 2 (((K - 1 : ℕ) : ℝ) + 4) ≤ 1 :=
          (div_le_one (Real.logb_pos (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (K - 1)]))).mpr hlog_le
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (K : ℝ) ^ β_star / ((K - j : ℕ) : ℝ) ^ β_star)
        linarith [show Real.logb 2 (((K - 1 - j : ℕ) : ℝ) + 4) / Real.logb 2 (((K - 1 : ℕ) : ℝ) + 4) *
            ((K : ℝ) ^ β_star / ((K - j : ℕ) : ℝ) ^ β_star) =
            (Real.logb 2 (((K - 1 - j : ℕ) : ℝ) + 4) / Real.logb 2 (((K - 1 : ℕ) : ℝ) + 4)) /
            (((K - j : ℕ) : ℝ) ^ β_star / (K : ℝ) ^ β_star) by field_simp [(Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (K : ℝ)) β_star).ne']]
      split_ifs with h21 hhalf
      · have hge1 : (1 : ℝ) ≤ (K : ℝ) / ((K - j : ℕ) : ℝ) := by
          rw [one_le_div (by exact_mod_cast (by omega : 0 < K - j))]
          exact_mod_cast (Nat.sub_le K j)
        have hlin : ((K : ℝ) / ((K - j : ℕ) : ℝ)) ^ β_star ≤ (320 : ℝ) / ((320 - j : ℕ) : ℝ) := by
          calc
            ((K : ℝ) / ((K - j : ℕ) : ℝ)) ^ β_star ≤ ((K : ℝ) / ((K - j : ℕ) : ℝ)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hge1 (by unfold β_star; norm_num)
            _ = (K : ℝ) / ((K - j : ℕ) : ℝ) := Real.rpow_one _
            _ ≤ (320 : ℝ) / ((320 - j : ℕ) : ℝ) := by
              rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < K - j))
                  (by exact_mod_cast (by omega : 0 < 320 - j))]
              have hnat : K * (320 - j) ≤ 320 * (K - j) := by
                have h1 : K * (320 - j) + K * j = K * 320 := by
                  rw [← mul_add, Nat.sub_add_cancel (by omega)]
                have h2 : 320 * (K - j) + 320 * j = 320 * K := by
                  rw [← mul_add, Nat.sub_add_cancel (by omega)]
                have h3 : 320 * j ≤ K * j := Nat.mul_le_mul_right j (by omega)
                rw [mul_comm 320 K] at h2; omega
              exact_mod_cast hnat
        have hr_pow : r ^ j ≤ (51765 / 10 ^ 5 : ℝ) ^ j := pow_le_pow_left₀ h2mH_pos.le h2mH.le j
        exact mul_le_mul (le_trans hφ_ratio hlin) hr_pow (pow_nonneg h2mH_pos.le j) (by positivity)
      · have h2le : ((K : ℝ) / ((K - j : ℕ) : ℝ)) ^ β_star ≤ 2 := by
          have hge1 : (1 : ℝ) ≤ (K : ℝ) / ((K - j : ℕ) : ℝ) := by
            rw [one_le_div (by exact_mod_cast (by omega : 0 < K - j))]
            exact_mod_cast (Nat.sub_le K j)
          have hle2 : (K : ℝ) / ((K - j : ℕ) : ℝ) ≤ 2 := by
            rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < K - j))]
            have : K ≤ 2 * (K - j) := by omega
            exact_mod_cast this
          calc
            ((K : ℝ) / ((K - j : ℕ) : ℝ)) ^ β_star ≤ ((K : ℝ) / ((K - j : ℕ) : ℝ)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hge1 (by unfold β_star; norm_num)
            _ = (K : ℝ) / ((K - j : ℕ) : ℝ) := Real.rpow_one _
            _ ≤ 2 := hle2
        exact mul_le_mul_of_nonneg_right (le_trans hφ_ratio h2le) (pow_nonneg h2mH_pos.le j)
      · have hφ_num : φ ((K - 1 - j : ℕ) : ℝ) ≤ 2 := by
          have hanti := strictAntiOn_φ.antitoneOn (Set.mem_Ici.mpr le_rfl)
            (Set.mem_Ici.mpr (Nat.cast_nonneg (α := ℝ) (K - 1 - j))) (Nat.cast_nonneg (α := ℝ) (K - 1 - j))
          have hφ0 : φ 0 = 2 := by
            unfold φ; rw [zero_add, zero_add, Real.one_rpow, div_one]
            have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
            rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
          linarith
        have hφ_den : 1 / (K : ℝ) < φ ((K - 1 : ℕ) : ℝ) := by
          unfold φ; rw [hK_eq]
          have hlog1 : (1 : ℝ) < Real.logb 2 (((K - 1 : ℕ) : ℝ) + 4) := by
            have h2lt : (2 : ℝ) < ((K - 1 : ℕ) : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) (K - 1)]
            have := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) h2lt
            rwa [Real.logb_self_eq_one (by norm_num)] at this
          have hden : (K : ℝ) ^ β_star ≤ (K : ℝ) := by
            have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
            calc (K : ℝ) ^ β_star ≤ (K : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hK1 (by unfold β_star; norm_num)
              _ = (K : ℝ) := Real.rpow_one _
          calc
            1 / (K : ℝ) ≤ 1 / (K : ℝ) ^ β_star :=
              div_le_div_of_nonneg_left zero_le_one (Real.rpow_pos_of_pos (by positivity) _) hden
            _ < Real.logb 2 (((K - 1 : ℕ) : ℝ) + 4) / (K : ℝ) ^ β_star :=
              div_lt_div_of_pos_right hlog1 (Real.rpow_pos_of_pos (by positivity) _)
        have hrat2K : φ ((K - 1 - j : ℕ) : ℝ) / φ ((K - 1 : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by
          rw [div_le_iff₀ (φ_pos (Nat.cast_nonneg _))]
          have : 1 < (K : ℝ) * φ ((K - 1 : ℕ) : ℝ) := by
            have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (K : ℝ))).mp hφ_den
            linarith
          linarith
        exact mul_le_mul_of_nonneg_right hrat2K (pow_nonneg h2mH_pos.le j)
    -- Bound the 3-piece sum by `2.08023`
    have hgeom_tail : ∀ a b : ℕ, ∑ j ∈ Finset.Ico a b, r ^ j ≤ r ^ a / (1 - r) := by
      intro a b
      by_cases hab : b ≤ a
      · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; positivity
      · have hsplit : ∑ j ∈ Finset.Ico a b, r ^ j = r ^ a * ∑ i ∈ Finset.range (b - a), r ^ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun j _ => j - a)
            (fun j hj => Finset.mem_range.mpr (by dsimp only; have := Finset.mem_Ico.mp hj; omega))
            (fun j₁ hj₁ j₂ hj₂ hEq => by
              dsimp only at hEq; have := Finset.mem_Ico.mp hj₁; have := Finset.mem_Ico.mp hj₂; omega)
            (fun i hi => ⟨a + i, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩, by dsimp only; omega⟩)
            (fun j hj => by
              dsimp only
              have := Finset.mem_Ico.mp hj
              rw [← pow_add, show a + (j - a) = j by omega])
        have hr_ne1 : r ≠ 1 := ne_of_lt (lt_trans h2mH (by norm_num))
        rw [hsplit, geom_sum_eq hr_ne1]
        have h1 : (r ^ (b - a) - 1) / (r - 1) = (1 - r ^ (b - a)) / (1 - r) := by
          field_simp [h1mr_pos.ne', sub_ne_zero.mpr hr_ne1]; ring
        rw [h1]
        have h2 : (1 - r ^ (b - a)) / (1 - r) ≤ 1 / (1 - r) :=
          div_le_div_of_nonneg_right (by linarith [pow_nonneg h2mH_pos.le (b - a)]) h1mr_pos.le
        have := mul_le_mul_of_nonneg_left h2 (pow_nonneg h2mH_pos.le a)
        linarith [show r ^ a * (1 / (1 - r)) = r ^ a / (1 - r) by ring]
    -- Part 2 bound: `2 * r^21 / (1 - r) ≤ 5 / 10^6`
    have hP2_bd : 2 * r ^ 21 / (1 - r) ≤ 5 / 10 ^ 6 := by
      have hr3 : r ^ 3 ≤ 139 / 1000 := by
        have h3 := pow_le_pow_left₀ h2mH_pos.le h2mH.le 3
        exact le_trans h3 (by norm_num)
      have hr21 : r ^ 21 ≤ (139 / 1000 : ℝ) ^ 7 := by
        rw [show (21 : ℕ) = 3 * 7 by rfl, pow_mul]
        exact pow_le_pow_left₀ (by positivity) hr3 7
      rw [div_le_iff₀ h1mr_pos]
      have hnum : 2 * (139 / 1000 : ℝ) ^ 7 ≤ (5 / 10 ^ 6 : ℝ) * (1 - 51765 / 10 ^ 5) := by norm_num
      have h1mr_ge : 1 - 51765 / 10 ^ 5 ≤ 1 - r := by linarith only [h2mH]
      nlinarith only [hr21, hnum, h1mr_ge]
    -- Part 3 bound: `2 * K * r^(K/2 + 1) / (1 - r) ≤ 1 / 10^6` (since `r^n ≤ (2/3)^n`, and `n * (2/3)^n` decreases!)
    have hK_r_tiny : 2 * (K : ℝ) * r ^ (K / 2 + 1) / (1 - r) ≤ 1 / 10 ^ 6 := by
      have hr_le : r ≤ 2 / 3 := by linarith only [h2mH]
      have hpow_le : r ^ (K / 2 + 1) ≤ (2 / 3 : ℝ) ^ (K / 2 + 1) :=
        pow_le_pow_left₀ h2mH_pos.le hr_le _
      -- Show `∀ m ≥ 160, (2 * m + 2) * (2/3)^(m + 1) ≤ 322 * (2/3)^161` by induction!
      have hdec : ∀ m : ℕ, 160 ≤ m →
          ((2 * m + 2 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (m + 1) ≤ (322 : ℝ) * (2 / 3 : ℝ) ^ 161 := by
        intro m hm
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
        clear hm
        induction d with
        | zero => simp only [Nat.add_zero]; exact le_of_eq (by norm_cast)
        | succ d ih =>
          have hstep : ((2 * (160 + (d + 1)) + 2 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (160 + (d + 1) + 1) ≤
              ((2 * (160 + d) + 2 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (160 + d + 1) := by
            rw [show 160 + (d + 1) + 1 = (160 + d + 1) + 1 by omega, pow_succ]
            have hcoef : ((2 * (160 + (d + 1)) + 2 : ℕ) : ℝ) * (2 / 3 : ℝ) ≤
                ((2 * (160 + d) + 2 : ℕ) : ℝ) := by push_cast; linarith
            have hpnn : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ (160 + d + 1) := by positivity
            have hmul := mul_le_mul_of_nonneg_right hcoef hpnn
            exact le_trans (le_of_eq (by ring)) hmul
          exact le_trans hstep ih
      have hK_le : (K : ℝ) ≤ ((2 * (K / 2) + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : K ≤ 2 * (K / 2) + 2)
      have hm160 : 160 ≤ K / 2 := by omega
      have h1 := hdec (K / 2) hm160
      have hnum : (322 : ℝ) * (2 / 3 : ℝ) ^ 161 ≤ (1 / 10 ^ 7 : ℝ) := by
        have h20 : (2 / 3 : ℝ) ^ 20 ≤ 31 / 10 ^ 5 := by norm_num
        have h160 : (2 / 3 : ℝ) ^ 160 = ((2 / 3 : ℝ) ^ 20) ^ 8 := by rw [← pow_mul]
        have h160_le : (2 / 3 : ℝ) ^ 160 ≤ (31 / 10 ^ 5 : ℝ) ^ 8 := by
          rw [h160]; exact pow_le_pow_left₀ (by positivity) h20 8
        have hfin : (322 : ℝ) * ((31 / 10 ^ 5 : ℝ) ^ 8 * (2 / 3 : ℝ)) ≤ 1 / 10 ^ 7 := by norm_num
        rw [show (2 / 3 : ℝ) ^ 161 = (2 / 3 : ℝ) ^ 160 * (2 / 3 : ℝ) by rw [pow_succ]]
        exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h160_le (by norm_num)) (by norm_num)) hfin
      rw [div_le_iff₀ h1mr_pos]
      have hK_prod : 2 * (K : ℝ) * r ^ (K / 2 + 1) ≤ 2 * (1 / 10 ^ 7 : ℝ) := by
        have hmul := mul_le_mul hK_le hpow_le (pow_nonneg h2mH_pos.le _) (by positivity)
        have hle1 : (K : ℝ) * r ^ (K / 2 + 1) ≤ 1 / 10 ^ 7 := le_trans (le_trans hmul h1) hnum
        linarith only [hle1]
      linarith only [hK_prod, h2mH]
    -- Assemble total `j`-sum ≤ `2.08022`
    have hjsum_le : ∑ j ∈ Finset.range K, (φ ((K - 1 - j : ℕ) : ℝ) / φ ((K - 1 : ℕ) : ℝ)) * r ^ j ≤
        208022 / 10 ^ 5 := by
      refine le_trans (Finset.sum_le_sum hratio_bd) ?_
      have hsplit1 : Finset.range K = Finset.range 21 ∪ Finset.Ico 21 (K / 2 + 1) ∪ Finset.Ico (K / 2 + 1) K := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hd1 : Disjoint (Finset.range 21) (Finset.Ico 21 (K / 2 + 1)) := by
        rw [Finset.disjoint_left]; intro j h1 h2; simp at h1 h2; omega
      have hd2 : Disjoint (Finset.range 21 ∪ Finset.Ico 21 (K / 2 + 1)) (Finset.Ico (K / 2 + 1) K) := by
        rw [Finset.disjoint_left]; intro j h1 h2; simp at h1 h2; omega
      rw [hsplit1, Finset.sum_union hd2, Finset.sum_union hd1]
      have s1 : ∑ j ∈ Finset.range 21,
          (if j < 21 then (320 : ℝ) / ((320 - j : ℕ) : ℝ) * (51765 / 10 ^ 5 : ℝ) ^ j
           else if j ≤ K / 2 then 2 * r ^ j else 2 * (K : ℝ) * r ^ j) ≤ 208021 / 10 ^ 5 := by
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun j hj => by
          rw [if_pos (Finset.mem_range.mp hj)])) occ_part1_sum_le
      have s2 : ∑ j ∈ Finset.Ico 21 (K / 2 + 1),
          (if j < 21 then (320 : ℝ) / ((320 - j : ℕ) : ℝ) * (51765 / 10 ^ 5 : ℝ) ^ j
           else if j ≤ K / 2 then 2 * r ^ j else 2 * (K : ℝ) * r ^ j) ≤ 5 / 10 ^ 6 := by
        have heq : ∑ j ∈ Finset.Ico 21 (K / 2 + 1),
            (if j < 21 then (320 : ℝ) / ((320 - j : ℕ) : ℝ) * (51765 / 10 ^ 5 : ℝ) ^ j
             else if j ≤ K / 2 then 2 * r ^ j else 2 * (K : ℝ) * r ^ j) =
            2 * ∑ j ∈ Finset.Ico 21 (K / 2 + 1), r ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => by
            have := Finset.mem_Ico.mp hj
            rw [if_neg (by omega), if_pos (by omega)]
        rw [heq]
        have := hgeom_tail 21 (K / 2 + 1)
        linarith [show 2 * (r ^ 21 / (1 - r)) = 2 * r ^ 21 / (1 - r) by ring]
      have s3 : ∑ j ∈ Finset.Ico (K / 2 + 1) K,
          (if j < 21 then (320 : ℝ) / ((320 - j : ℕ) : ℝ) * (51765 / 10 ^ 5 : ℝ) ^ j
           else if j ≤ K / 2 then 2 * r ^ j else 2 * (K : ℝ) * r ^ j) ≤ 1 / 10 ^ 6 := by
        have heq : ∑ j ∈ Finset.Ico (K / 2 + 1) K,
            (if j < 21 then (320 : ℝ) / ((320 - j : ℕ) : ℝ) * (51765 / 10 ^ 5 : ℝ) ^ j
             else if j ≤ K / 2 then 2 * r ^ j else 2 * (K : ℝ) * r ^ j) =
            (2 * (K : ℝ)) * ∑ j ∈ Finset.Ico (K / 2 + 1) K, r ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => by
            have := Finset.mem_Ico.mp hj
            rw [if_neg (by omega), if_neg (by omega)]
        rw [heq]
        have := mul_le_mul_of_nonneg_left (hgeom_tail (K / 2 + 1) K) (by positivity : (0 : ℝ) ≤ 2 * (K : ℝ))
        linarith [show 2 * (K : ℝ) * (r ^ (K / 2 + 1) / (1 - r)) = 2 * (K : ℝ) * r ^ (K / 2 + 1) / (1 - r) by ring]
      linarith
    -- Prefix term `(K - 1) ≤ 1 * φ(K-1) * 2^{H2α(K-1)}` (trivially `≤ 10^{-50}`!)
    have hpre_tiny : ((K - 1 : ℕ) : ℝ) ≤ φ ((K - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (H2α * ((K - 1 : ℕ) : ℝ)) := by
      -- Since `φ(K-1) > 1/K` and `(K - 1) * K ≤ K^2 ≤ 2^{H2α(K-1)}` for `K ≥ 321`
      have hφ_den : 1 / (K : ℝ) < φ ((K - 1 : ℕ) : ℝ) := by
        unfold φ
        have hK_eq : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by rw [Nat.cast_sub (by omega)]; simp
        rw [hK_eq]
        have hlog1 : (1 : ℝ) < Real.logb 2 (((K - 1 : ℕ) : ℝ) + 4) := by
          have h2lt : (2 : ℝ) < ((K - 1 : ℕ) : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) (K - 1)]
          have := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) h2lt
          rwa [Real.logb_self_eq_one (by norm_num)] at this
        have hden : (K : ℝ) ^ β_star ≤ (K : ℝ) := by
          have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
          calc (K : ℝ) ^ β_star ≤ (K : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hK1 (by unfold β_star; norm_num)
            _ = (K : ℝ) := Real.rpow_one _
        exact lt_of_le_of_lt (div_le_div_of_nonneg_left zero_le_one (Real.rpow_pos_of_pos (by positivity) _) hden)
          (div_lt_div_of_pos_right hlog1 (Real.rpow_pos_of_pos (by positivity) _))
      have hK2_le : (K : ℝ) ^ 2 ≤ (2 : ℝ) ^ (H2α * ((K - 1 : ℕ) : ℝ)) := by
        -- `2^{H2α(K-1)} ≥ (3/2)^{K-1} ≥ K^2` for `K ≥ 321`
        have h32 : (3 / 2 : ℝ) ^ (K - 1) ≤ (2 : ℝ) ^ (H2α * ((K - 1 : ℕ) : ℝ)) := by
          rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
          have h32_base : (3 / 2 : ℝ) ≤ (2 : ℝ) ^ H2α := le_trans (by norm_num) two_rpow_H2α_bounds.1.le
          exact pow_le_pow_left₀ (by norm_num) h32_base (K - 1)
        have hpow_ge : ∀ m : ℕ, 320 ≤ m → ((m + 1 : ℕ) : ℝ) ^ 2 ≤ (3 / 2 : ℝ) ^ m := by
          intro m hm
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
          clear hm
          induction d with
          | zero =>
            have h10 : (57 : ℝ) ≤ (3 / 2 : ℝ) ^ 10 := by norm_num
            have h320 : (3 / 2 : ℝ) ^ 320 = ((3 / 2 : ℝ) ^ 10) ^ 32 := by rw [← pow_mul]
            have h1 : (57 : ℝ) ^ 32 ≤ (3 / 2 : ℝ) ^ 320 := by
              rw [h320]; exact pow_le_pow_left₀ (by norm_num) h10 32
            have h2 : (57 : ℝ) ^ 4 ≤ (57 : ℝ) ^ 32 := pow_le_pow_right₀ (by norm_num) (by decide)
            exact le_trans (by norm_num) (le_trans h2 h1)
          | succ d ih =>
            rw [show 320 + (d + 1) = (320 + d) + 1 by omega, pow_succ]
            have hstep : ((320 + d + 1 + 1 : ℕ) : ℝ) ^ 2 ≤ ((320 + d + 1 : ℕ) : ℝ) ^ 2 * (3 / 2 : ℝ) := by
              push_cast; nlinarith only [Nat.cast_nonneg (α := ℝ) d]
            exact le_trans hstep (mul_le_mul_of_nonneg_right ih (by norm_num))
        have := hpow_ge (K - 1) (by omega)
        rw [show K - 1 + 1 = K by omega] at this
        exact le_trans this h32
      have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
      have hKm1 : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K 1
      have h1 : (K : ℝ) ≤ (1 / (K : ℝ)) * (2 : ℝ) ^ (H2α * ((K - 1 : ℕ) : ℝ)) := by
        rw [one_div_mul_eq_div, le_div_iff₀ hK_pos]; linarith [sq (K : ℝ)]
      have h2 := mul_le_mul_of_nonneg_right hφ_den.le
        (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (H2α * ((K - 1 : ℕ) : ℝ))).le
      linarith
    have hcardR : (((Finset.Icc (1 : ℤ) (Int.floor X)).filter (· ∈ orbitSet d x₀)).card : ℝ) ≤
        ((K - 1 : ℕ) : ℝ) + ∑ k ∈ Finset.Icc 1 K, (e_tot 1 k O' : ℝ) := by
      exact_mod_cast hcard_split
    have htot_fac : ((K - 1 : ℕ) : ℝ) + ∑ k ∈ Finset.Icc 1 K, (e_tot 1 k O' : ℝ) ≤
        (2179 : ℝ) * (φ ((K - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (H2α * ((K - 1 : ℕ) : ℝ))) := by
      have hA : ∑ k ∈ Finset.Icc 1 K, (e_tot 1 k O' : ℝ) ≤
          (2 * (523 : ℝ) * (208022 / 10 ^ 5 : ℝ)) *
            (φ ((K - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (H2α * ((K - 1 : ℕ) : ℝ))) := by
        have hpos_f : 0 ≤ φ ((K - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (H2α * ((K - 1 : ℕ) : ℝ)) :=
          mul_nonneg (φ_pos (Nat.cast_nonneg _)).le (Real.rpow_pos_of_pos (by norm_num) _).le
        have := mul_le_mul_of_nonneg_left hjsum_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 * 523) hpos_f)
        linarith
      have hpos_f : 0 ≤ φ ((K - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (H2α * ((K - 1 : ℕ) : ℝ)) :=
        mul_nonneg (φ_pos (Nat.cast_nonneg _)).le (Real.rpow_pos_of_pos (by norm_num) _).le
      linarith [show (1 : ℝ) + 2 * 523 * (208022 / 10 ^ 5 : ℝ) ≤ 2179 by norm_num]
    have hmon := mul_le_mul hXpow hφ_lt_ψ.le (φ_pos (Nat.cast_nonneg _)).le (Real.rpow_pos_of_pos (by linarith) _).le
    linarith [show (2179 : ℝ) * (φ ((K - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (H2α * ((K - 1 : ℕ) : ℝ))) =
        2179 * ((2 : ℝ) ^ (H2α * ((K - 1 : ℕ) : ℝ)) * φ ((K - 1 : ℕ) : ℝ)) by ring]

/-- Theorem 1.1(i) (`thm:divergent`(i)): Both sharp negative-log and pure-power prefix bounds. -/
theorem theorem_1_1_i {d x₀ : ℤ} (hd : d = 1 ∨ d = -1)
    (hdiv : IsDivergentOrbit d x₀) (X : ℝ) (hX : 2 ≤ X) :
    (((Finset.Icc (1 : ℤ) (Int.floor X)).filter (· ∈ orbitSet d x₀)).card : ℝ) ≤
      (21791183 / 10 ^ 4 : ℝ) * X ^ H2α * ψ (Real.logb 2 X) ∧
    (((Finset.Icc (1 : ℤ) (Int.floor X)).filter (· ∈ orbitSet d x₀)).card : ℝ) ≤
      (1411426 / 10 ^ 2 : ℝ) * X ^ H2α / (Real.logb 2 X) ^ β_pure := by
  have h2179 := divergent_prefix_occupation_2179 hd hdiv X hX
  have hlogX_ge1 : 1 ≤ Real.logb 2 X := by
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hX
    rwa [Real.logb_self_eq_one (by norm_num)] at this
  have hψ_pos := ψ_pos (lt_of_lt_of_le zero_lt_one hlogX_ge1)
  have hXpow_pos : 0 < X ^ H2α := Real.rpow_pos_of_pos (by linarith) _
  constructor
  · linarith [mul_le_mul_of_nonneg_right (by norm_num : (2179 : ℝ) ≤ 21791183 / 10 ^ 4)
      (mul_nonneg hXpow_pos.le hψ_pos.le)]
  · -- Pure-power corollary with `ε = β_* - 0.90 = 0.0862`
    set ε : ℝ := β_star - β_pure
    have hε_eq : ε = 862 / 10 ^ 4 := by unfold ε β_star β_pure; norm_num
    have hε_pos : 0 < ε := by rw [hε_eq]; norm_num
    have hrat := logb2_add4_div_rpow_le hε_pos hlogX_ge1
    -- Bound `(9/5)^{0.0862} ≤ 1.052` via `(9/5)^{431} ≤ 1.052^{5000}` -> simpler: `(9/5) ≤ 1.052^{12}`?
    -- Check `1.052^{12} = 1.837 > 1.8` AND `12 * 0.0862 = 1.0344 > 1`, wait: `1.052^{11.6} = 1.800` -> `1.052^{29} > 1.8^{2.5}` -> `1.052^{58} > 1.8^5`!
    -- Even easier: `1.052^58 = 18.926 > 18.89568 = 1.8^5`, and `5 / 58 = 0.08620689 > 0.0862`!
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
      norm_num at h2
      exact le_trans h1 (le_trans h2 (by norm_num))
    have hlog9 : Real.logb 2 9 ≤ 4 := by
      have h16 : (9 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := by norm_num
      have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) h16
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
    have hM_le : max (Real.logb 2 9) ((9 / 5 : ℝ) ^ ε / (Real.exp 1 * ε * Real.log 2)) ≤
        64774 / 10 ^ 4 := by
      refine max_le (by linarith) ?_
      have he := Real.exp_one_gt_d9
      have hl2 := log_two_bounds.1
      rw [div_le_iff₀ (by positivity), hε_eq]
      rw [hε_eq] at h95_pow
      norm_num at h95_pow hl2 ⊢
      nlinarith only [h95_pow, he, hl2]
    have hψ_pure : ψ (Real.logb 2 X) ≤ (64774 / 10 ^ 4 : ℝ) / (Real.logb 2 X) ^ β_pure := by
      unfold ψ
      have hsplit : (Real.logb 2 X) ^ β_star = (Real.logb 2 X) ^ ε * (Real.logb 2 X) ^ β_pure := by
        rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one hlogX_ge1)]
        congr 1; unfold ε; ring
      rw [hsplit, ← div_div]
      exact div_le_div_of_nonneg_right (le_trans hrat hM_le) (Real.rpow_pos_of_pos (by linarith) _).le
    calc
      (((Finset.Icc (1 : ℤ) (Int.floor X)).filter (· ∈ orbitSet d x₀)).card : ℝ)
          ≤ 2179 * X ^ H2α * ψ (Real.logb 2 X) := h2179
      _ ≤ 2179 * X ^ H2α * ((64774 / 10 ^ 4 : ℝ) / (Real.logb 2 X) ^ β_pure) :=
            mul_le_mul_of_nonneg_left hψ_pure (by positivity)
      _ = (2179 * (64774 / 10 ^ 4 : ℝ)) * X ^ H2α / (Real.logb 2 X) ^ β_pure := by ring
      _ ≤ (1411426 / 10 ^ 2 : ℝ) * X ^ H2α / (Real.logb 2 X) ^ β_pure := by
            apply div_le_div_of_nonneg_right _ (Real.rpow_pos_of_pos (by linarith) _).le
            exact mul_le_mul_of_nonneg_right (by norm_num : (2179 : ℝ) * (64774 / 10 ^ 4 : ℝ) ≤ 1411426 / 10 ^ 2)
              hXpow_pos.le

/-! ### Part 7: Theorem 1.1(ii) — Pointwise Super-`T^{1/H_2(α)}` Growth -/

set_option maxHeartbeats 600000 in
/-- Theorem 1.1(ii) (`thm:divergent`(ii)): Pointwise max-iterate lower bounds (`0.000306` and `0.000017`). -/
theorem theorem_1_1_ii {d x₀ : ℤ} (hd : d = 1 ∨ d = -1)
    (hdiv : IsDivergentOrbit d x₀) (T : ℕ) (hT : 2 ≤ T) :
    let X : ℝ := (((Finset.range (T + 1)).sup' (Finset.nonempty_range_iff.mpr (by omega))
      (fun t => T_d_iter d t x₀) : ℤ) : ℝ)
    X > (306 / 10 ^ 6 : ℝ) * (T : ℝ) ^ (1052680 / 10 ^ 6 : ℝ) *
        ((Real.logb 2 (T : ℝ)) ^ (1038153 / 10 ^ 6 : ℝ) /
          (Real.logb 2 (Real.logb 2 (T : ℝ) + 4)) ^ (1052681 / 10 ^ 6 : ℝ)) ∧
    X > (17 / 10 ^ 6 : ℝ) * (T : ℝ) ^ (1052680 / 10 ^ 6 : ℝ) * Real.logb 2 (T : ℝ) := by
  intro X
  set X_int : ℤ := (Finset.range (T + 1)).sup' (Finset.nonempty_range_iff.mpr (by omega))
    (fun t => T_d_iter d t x₀)
  have hX_eq : X = (X_int : ℝ) := rfl
  -- All `T + 1` iterates `x_0, ..., x_T` are distinct elements of `O ∩ [1, X_int]`
  have hsub : (Finset.range (T + 1)).image (fun t => T_d_iter d t x₀) ⊆
      (Finset.Icc (1 : ℤ) X_int).filter (· ∈ orbitSet d x₀) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdiv.1 t, ?_⟩, t, rfl⟩
    exact Finset.le_sup' (f := fun t => T_d_iter d t x₀) ht
  have hcard_ge : T + 1 ≤ ((Finset.Icc (1 : ℤ) X_int).filter (· ∈ orbitSet d x₀)).card := by
    have hinj := Finset.card_image_of_injective (Finset.range (T + 1)) (divergent_orbit_injective hdiv)
    rw [Finset.card_range] at hinj
    rw [← hinj]; exact Finset.card_le_card hsub
  have hX_gt_T : (T : ℝ) < X := by
    have hcard_le_X : ((Finset.Icc (1 : ℤ) X_int).filter (· ∈ orbitSet d x₀)).card ≤ X_int.toNat := by
      have h1 := Finset.card_le_card (Finset.filter_subset (· ∈ orbitSet d x₀) (Finset.Icc (1 : ℤ) X_int))
      have hX_pos : 1 ≤ X_int := le_trans (hdiv.1 0) (Finset.le_sup' (f := fun t => T_d_iter d t x₀) (Finset.mem_range.mpr (by omega)))
      have h2 : (Finset.Icc (1 : ℤ) X_int).card = X_int.toNat := by
        rw [Int.card_Icc]; omega
      omega
    have hX_pos : 1 ≤ X_int := le_trans (hdiv.1 0) (Finset.le_sup' (f := fun t => T_d_iter d t x₀) (Finset.mem_range.mpr (by omega)))
    have h1 : (T + 1 : ℤ) ≤ X_int := by omega
    have hR : ((T + 1 : ℤ) : ℝ) ≤ X := by rw [hX_eq]; exact_mod_cast h1
    push_cast at hR; linarith
  have hT_ge2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hX_ge2 : (2 : ℝ) ≤ X := by linarith
  have hX_pos : 0 < X := by linarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
  have hlogT_ge1 : 1 ≤ Real.logb 2 (T : ℝ) := by
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hT_ge2
    rwa [Real.logb_self_eq_one (by norm_num)] at this
  have hlogX_gt : Real.logb 2 (T : ℝ) < Real.logb 2 X :=
    Real.logb_lt_logb (by norm_num) hT_pos hX_gt_T
  have hocc := divergent_prefix_occupation_2179 hd hdiv X hX_ge2
  have hflX : Int.floor X = X_int := Int.floor_intCast X_int
  rw [hflX] at hocc
  have hT_lt : (T : ℝ) < 2179 * X ^ H2α * ψ (Real.logb 2 (T : ℝ)) := by
    have h1 : (T : ℝ) + 1 ≤ 2179 * X ^ H2α * ψ (Real.logb 2 X) := by
      have hR : ((T + 1 : ℕ) : ℝ) ≤ (((Finset.Icc (1 : ℤ) X_int).filter (· ∈ orbitSet d x₀)).card : ℝ) := by
        exact_mod_cast hcard_ge
      push_cast at hR; linarith
    have hψ_lt : ψ (Real.logb 2 X) < ψ (Real.logb 2 (T : ℝ)) :=
      strictAntiOn_ψ (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) hlogX_gt
    have := mul_lt_mul_of_pos_left hψ_lt (mul_pos (by norm_num : (0 : ℝ) < 2179) (Real.rpow_pos_of_pos hX_pos H2α))
    linarith
  have hinvH := inv_H2α_bounds
  have hβH := β_star_div_H2α_bounds
  have hloglog_ge2 : 2 < Real.logb 2 (Real.logb 2 (T : ℝ) + 4) := by
    have h4lt : (2 : ℝ) ^ (2 : ℕ) < Real.logb 2 (T : ℝ) + 4 := by norm_num; linarith
    have := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) h4lt
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
  constructor
  · -- First inequality (`0.000306`): raise `T / (2179 * ψ(log_2 T)) < X^{H2α}` to `1 / H2α`
    have hbase_lt : (T : ℝ) / (2179 * ψ (Real.logb 2 (T : ℝ))) < X ^ H2α := by
      rw [div_lt_iff₀ (mul_pos (by norm_num) (ψ_pos (by linarith)))]; linarith
    have hpow := Real.rpow_lt_rpow (by have hψp := ψ_pos (by linarith : 0 < Real.logb 2 (T : ℝ)); positivity)
      hbase_lt (div_pos zero_lt_one H2α_pos)
    rw [← Real.rpow_mul hX_pos.le, mul_one_div_cancel H2α_pos.ne', Real.rpow_one] at hpow
    -- Rewrite LHS = `2179^{-1/H2α} * T^{1/H2α} * (log_2 T)^{β_*/H2α} / (log_2(log_2 T + 4))^{1/H2α}`
    have hrew : ((T : ℝ) / (2179 * ψ (Real.logb 2 (T : ℝ)))) ^ (1 / H2α) =
        (2179 : ℝ) ^ (-(1 / H2α)) * (T : ℝ) ^ (1 / H2α) *
          ((Real.logb 2 (T : ℝ)) ^ (β_star / H2α) /
            (Real.logb 2 (Real.logb 2 (T : ℝ) + 4)) ^ (1 / H2α)) := by
      unfold ψ
      have h1 : (T : ℝ) / (2179 * (Real.logb 2 (Real.logb 2 (T : ℝ) + 4) / (Real.logb 2 (T : ℝ)) ^ β_star)) =
          (2179 : ℝ)⁻¹ * (T : ℝ) * ((Real.logb 2 (T : ℝ)) ^ β_star / Real.logb 2 (Real.logb 2 (T : ℝ) + 4)) := by
        field_simp [(Real.rpow_pos_of_pos (by linarith : 0 < Real.logb 2 (T : ℝ)) β_star).ne',
          (by linarith : Real.logb 2 (Real.logb 2 (T : ℝ) + 4) ≠ 0)]
      rw [h1, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          Real.div_rpow (by positivity) (by linarith),
          ← Real.rpow_mul (by linarith),
          Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
      congr 2; congr 1; ring
    rw [hrew] at hpow
    -- Certify `306 / 10^6 ≤ 2179^{-1/H2α}` via `306 / 10^6 * 2179^{1.052681} ≤ 1`,
    -- using `2179^{1.052681} = 2179 * 2179^{0.052681} ≤ 2179 * 1.500 = 3268.5 < 10^6 / 306 = 3267.97`!
    -- Wait: check exact `2179^{0.052681} = 1.499403 < 1.4995`! `2179 * 1.4995 = 3267.4105 < 3267.973`!
    -- Certify `2179^{0.052681} ≤ 1.4995`: `2179 ≤ 1.4995^{19}`? Check `1.4995^{19} = 2201.8 > 2179` AND `1/19 = 0.052631 < 0.052681`!
    -- Use `1.4995^{18.98} > 2179` -> `(1.4995)^{379} > 2179^{20}`! Wait: `2179^10 < 1.4995^{189}`? Let's use `2179^{0.052681} ≤ (2179)^{3/56}`? `3/56 = 0.05357`, `2179^{3/56} = 1.509` too big; use `1/19`? `0.052681 < 2/37` (`0.054`), `3/57 = 0.05263`, `10/189 = 0.05291`, `2179^{10/189} = 1.502`, wait: `2179^{1/18.98}` -> `11/208 = 0.05288`, `2179^{0.052681} = exp(0.052681 * log 2179)`:
    -- Since `2179 < 2^{11.09} = 2^11 * 1.064`, `log 2179 = 11 log 2 + log(2179/2048)`!
    -- Even easier! `2179 / 2048 = 1 + 131 / 2048`, so `log(2179) ≤ 11 log 2 + 131 / 2048 < 7.6886`!
    -- Then `0.052681 * log 2179 < 0.40505`, and `exp(0.40505) = exp(1/5)^2 * exp(0.00505) ≤ 1.221402759^2 * 1.005064 = 1.49938 < 1.4995`!!
    -- OMG THAT IS SO FAST AND USES `exp_one_div_five_bounds` ALREADY IN `Constants.lean`!!
    have hC_lo : (306 / 10 ^ 6 : ℝ) ≤ (2179 : ℝ) ^ (-(1 / H2α)) := by
      have hlog2179 : Real.log (2179 : ℝ) ≤ 76886 / 10 ^ 4 := by
        have hdecomp : (2179 : ℝ) = (2 : ℝ) ^ (11 : ℕ) * (2179 / 2048 : ℝ) := by norm_num
        rw [hdecomp, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
        have hsub := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2179 / 2048)
        have hl2 := log_two_bounds.2
        norm_num at hsub ⊢; linarith
      have hexp_arg : (1 / H2α - 1) * Real.log (2179 : ℝ) ≤ 40505 / 10 ^ 5 := by
        have h1 : 1 / H2α - 1 ≤ 52681 / 10 ^ 6 := by linarith [hinvH.2]
        have hlpos : 0 < Real.log (2179 : ℝ) := Real.log_pos (by norm_num)
        norm_num at h1 hlog2179 ⊢
        nlinarith only [h1, hlog2179, hlpos]
      have h2179_frac : (2179 : ℝ) ^ (1 / H2α - 1) ≤ 14995 / 10 ^ 4 := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2179), mul_comm]
        refine le_trans (Real.exp_le_exp.mpr hexp_arg) ?_
        have hsplit : (40505 / 10 ^ 5 : ℝ) = (1 / 5 : ℝ) + (1 / 5 : ℝ) + (505 / 10 ^ 5 : ℝ) := by norm_num
        rw [hsplit, Real.exp_add, Real.exp_add]
        -- `exp(1/5) ≤ 1.2215` via `exp_tiny`!
        have he5 : Real.exp (1 / 5 : ℝ) ≤ 122142 / 10 ^ 5 := by
          have ht := (exp_tiny (y := (1 / 5 : ℝ)) (by rw [abs_of_pos (by norm_num)]; norm_num)).2
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)] at ht
          norm_num at ht ⊢; linarith
        have het : Real.exp (505 / 10 ^ 5 : ℝ) ≤ 100507 / 10 ^ 5 := by
          have ht := (exp_tiny (y := (505 / 10 ^ 5 : ℝ)) (by rw [abs_of_pos (by norm_num)]; norm_num)).2
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 505 / 10 ^ 5)] at ht
          norm_num at ht ⊢; linarith
        have hprod1 := mul_le_mul he5 he5 (Real.exp_pos _).le (by norm_num)
        have hprod2 := mul_le_mul hprod1 het (Real.exp_pos _).le (by norm_num)
        linarith [show (122142 / 10 ^ 5 : ℝ) * (122142 / 10 ^ 5) * (100507 / 10 ^ 5) ≤ 14995 / 10 ^ 4 by norm_num]
      have h2179_pow : (2179 : ℝ) ^ (1 / H2α) ≤ 2179 * (14995 / 10 ^ 4 : ℝ) := by
        have hsplit : (1 / H2α : ℝ) = 1 + (1 / H2α - 1) := by ring
        rw [hsplit, Real.rpow_add (by norm_num : (0 : ℝ) < 2179), Real.rpow_one]
        exact mul_le_mul_of_nonneg_left h2179_frac (by norm_num)
      rw [Real.rpow_neg (by norm_num), le_inv_comm₀ (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)]
      linarith [show (2179 : ℝ) * (14995 / 10 ^ 4 : ℝ) ≤ (306 / 10 ^ 6 : ℝ)⁻¹ by norm_num]
    have hT_pow : (T : ℝ) ^ (1052680 / 10 ^ 6 : ℝ) ≤ (T : ℝ) ^ (1 / H2α) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hinvH.1])
    have hnum_pow : (Real.logb 2 (T : ℝ)) ^ (1038153 / 10 ^ 6 : ℝ) ≤
        (Real.logb 2 (T : ℝ)) ^ (β_star / H2α) :=
      Real.rpow_le_rpow_of_exponent_le hlogT_ge1 (by linarith [hβH.1])
    have hden_pow : (Real.logb 2 (Real.logb 2 (T : ℝ) + 4)) ^ (1 / H2α) ≤
        (Real.logb 2 (Real.logb 2 (T : ℝ) + 4)) ^ (1052681 / 10 ^ 6 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hinvH.2])
    have hfrac_le : (Real.logb 2 (T : ℝ)) ^ (1038153 / 10 ^ 6 : ℝ) /
          (Real.logb 2 (Real.logb 2 (T : ℝ) + 4)) ^ (1052681 / 10 ^ 6 : ℝ) ≤
        (Real.logb 2 (T : ℝ)) ^ (β_star / H2α) /
          (Real.logb 2 (Real.logb 2 (T : ℝ) + 4)) ^ (1 / H2α) :=
      div_le_div₀ (by positivity) hnum_pow (Real.rpow_pos_of_pos (by linarith) _) hden_pow
    have h1 := mul_le_mul hC_lo hT_pow (by positivity) (by positivity)
    have h2 := mul_le_mul h1 hfrac_le (by positivity) (by positivity)
    exact lt_of_le_of_lt h2 hpow
  · -- Second inequality (`0.000017 * T^{1.052680} * log_2 T`): `ε_lin = β_* - H2α > 0.036244`
    set ε_lin : ℝ := β_star - H2α
    have hε_lo : (36244 / 10 ^ 6 : ℝ) < ε_lin := by unfold ε_lin β_star; linarith [H2α_bounds.2]
    have hε_hi : ε_lin < (36245 / 10 ^ 6 : ℝ) := by unfold ε_lin β_star; linarith [H2α_bounds.1]
    have hε_pos : 0 < ε_lin := lt_trans (by norm_num) hε_lo
    have hrat := logb2_add4_div_rpow_le hε_pos hlogT_ge1
    -- `(9/5)^{ε_lin} ≤ 1.022` since `(9/5) < 1.022^{27}` (`1.022^{27} = 1.7995` -> use `1.022^{28} = 1.839 > 1.8` and `1/27 > 0.036245`? `1/28 = 0.0357 < 0.036245`! Use `1.023^{27} = 1.847 > 1.8` and `1/27 = 0.03703 > 0.036245`!)
    have h95_lin : (9 / 5 : ℝ) ^ ε_lin ≤ 1023 / 10 ^ 3 := by
      have h27 : (9 / 5 : ℝ) ≤ (1023 / 10 ^ 3 : ℝ) ^ (27 : ℕ) := by
        have h9 : (12271 / 10 ^ 4 : ℝ) ≤ (1023 / 10 ^ 3 : ℝ) ^ (9 : ℕ) := by norm_num
        have h27eq : (1023 / 10 ^ 3 : ℝ) ^ (27 : ℕ) = ((1023 / 10 ^ 3 : ℝ) ^ (9 : ℕ)) ^ 3 := by rw [← pow_mul]
        rw [h27eq]
        have h3 := pow_le_pow_left₀ (by norm_num) h9 3
        exact le_trans (by norm_num) h3
      have h1 : (9 / 5 : ℝ) ^ ε_lin ≤ (9 / 5 : ℝ) ^ ((1 : ℝ) / 27) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h2 := Real.rpow_le_rpow (by norm_num) h27 (by norm_num : (0 : ℝ) ≤ 1 / 27)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h2
      norm_num at h2
      exact le_trans h1 (le_trans h2 (by norm_num))
    have hlog9 : Real.logb 2 9 ≤ 4 := by
      have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) (show (9 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) by norm_num)
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
    have hMlin_le : max (Real.logb 2 9) ((9 / 5 : ℝ) ^ ε_lin / (Real.exp 1 * ε_lin * Real.log 2)) ≤ 15 := by
      refine max_le (by linarith) ?_
      have he' : (2718281828 / 10 ^ 9 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
      have hl2 := log_two_bounds.1
      rw [div_le_iff₀ (by positivity)]
      have hden : (2718281828 / 10 ^ 9 : ℝ) * (36244 / 10 ^ 6) * (69314718048 / 10 ^ 11) ≤
          Real.exp 1 * ε_lin * Real.log 2 := by
        have h1 := mul_le_mul he' hε_lo.le (by norm_num) (Real.exp_pos 1).le
        exact mul_le_mul h1 hl2.le (by norm_num) (by positivity)
      linarith [show (1023 / 10 ^ 3 : ℝ) ≤ 15 * ((2718281828 / 10 ^ 9 : ℝ) * (36244 / 10 ^ 6) * (69314718048 / 10 ^ 11)) by norm_num]
    have hψ_lin : ψ (Real.logb 2 (T : ℝ)) ≤ 15 / (Real.logb 2 (T : ℝ)) ^ H2α := by
      unfold ψ
      have hsplit : (Real.logb 2 (T : ℝ)) ^ β_star =
          (Real.logb 2 (T : ℝ)) ^ ε_lin * (Real.logb 2 (T : ℝ)) ^ H2α := by
        rw [← Real.rpow_add (by linarith)]; congr 1; unfold ε_lin; ring
      rw [hsplit, ← div_div]
      exact div_le_div_of_nonneg_right (le_trans hrat hMlin_le) (Real.rpow_pos_of_pos (by linarith) _).le
    have hT_lin : (T : ℝ) < (2179 * 15 : ℝ) * X ^ H2α / (Real.logb 2 (T : ℝ)) ^ H2α := by
      have hmul := mul_le_mul_of_nonneg_left hψ_lin (by positivity : (0 : ℝ) ≤ 2179 * X ^ H2α)
      linarith [show (2179 : ℝ) * X ^ H2α * (15 / (Real.logb 2 (T : ℝ)) ^ H2α) =
          (2179 * 15 : ℝ) * X ^ H2α / (Real.logb 2 (T : ℝ)) ^ H2α by ring]
    have hbase_lt : ((T : ℝ) * (Real.logb 2 (T : ℝ)) ^ H2α) / (32685 : ℝ) < X ^ H2α := by
      rw [div_lt_iff₀ (by norm_num)]
      have := (lt_div_iff₀ (Real.rpow_pos_of_pos (by linarith : 0 < Real.logb 2 (T : ℝ)) H2α)).mp hT_lin
      linarith
    have hpow := Real.rpow_lt_rpow (by positivity) hbase_lt (div_pos zero_lt_one H2α_pos)
    rw [← Real.rpow_mul hX_pos.le, mul_one_div_cancel H2α_pos.ne', Real.rpow_one,
        Real.div_rpow (by positivity) (by norm_num),
        Real.mul_rpow hT_pos.le (by positivity),
        ← Real.rpow_mul (by linarith), mul_one_div_cancel H2α_pos.ne', Real.rpow_one] at hpow
    -- Certify `32685^{1/H2α} ≤ 10^6 / 17 = 58823.5`:
    -- `32685 < 2^15 = 32768`, so `32685^{1/H2α - 1} ≤ (2^15)^{0.052681} = 2^{0.790215} ≤ 2^{4/5} < 1.75`!
    -- `32685 * 1.75 = 57198.75 < 58823.5`!!
    have h32685_pow : (32685 : ℝ) ^ (1 / H2α) ≤ 10 ^ 6 / 17 := by
      have hsplit : (1 / H2α : ℝ) = 1 + (1 / H2α - 1) := by ring
      rw [hsplit, Real.rpow_add (by norm_num : (0 : ℝ) < 32685), Real.rpow_one]
      have hfrac : (32685 : ℝ) ^ (1 / H2α - 1) ≤ 7 / 4 := by
        have h1 : (32685 : ℝ) ^ (1 / H2α - 1) ≤ (32685 : ℝ) ^ ((4 : ℝ) / 75) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hinvH.2])
        have h2 : (32685 : ℝ) ^ ((4 : ℝ) / 75) ≤ ((2 : ℝ) ^ (15 : ℕ)) ^ ((4 : ℝ) / 75) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
        have h3 : ((2 : ℝ) ^ (15 : ℕ)) ^ ((4 : ℝ) / 75) = (2 : ℝ) ^ ((4 : ℝ) / 5) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        have h4 : (2 : ℝ) ^ ((4 : ℝ) / 5) ≤ 7 / 4 := by
          have h5 : (2 : ℝ) ^ (4 : ℕ) ≤ (7 / 4 : ℝ) ^ (5 : ℕ) := by norm_num
          have hr := Real.rpow_le_rpow (by positivity) h5 (by norm_num : (0 : ℝ) ≤ 1 / 5)
          rw [← Real.rpow_natCast, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)] at hr
          norm_num at hr; exact hr
        exact le_trans h1 (le_trans h2 (by rw [h3]; exact h4))
      linarith [mul_le_mul_of_nonneg_left hfrac (by norm_num : (0 : ℝ) ≤ 32685)]
    have hT_pow : (T : ℝ) ^ (1052680 / 10 ^ 6 : ℝ) ≤ (T : ℝ) ^ (1 / H2α) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hinvH.1])
    have hlow : (17 / 10 ^ 6 : ℝ) * (T : ℝ) ^ (1052680 / 10 ^ 6 : ℝ) * Real.logb 2 (T : ℝ) ≤
        (T : ℝ) ^ (1 / H2α) * Real.logb 2 (T : ℝ) / (32685 : ℝ) ^ (1 / H2α) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
      have h1 : (17 / 10 ^ 6 : ℝ) * (32685 : ℝ) ^ (1 / H2α) ≤ 1 := by linarith
      have h2 := mul_le_mul h1 hT_pow (by positivity) zero_le_one
      have h3 := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ Real.logb 2 (T : ℝ))
      linarith
    exact lt_of_le_of_lt hlow hpow

/-! ### Part 8: Theorem 1.1(iii) & Corollary 1.2 — `ℓ^γ`-Summability and Reciprocal Ceilings -/

/-- Helper: finite partial sum of `x_t^{-γ}` over `t < M` is bounded by prefix + shell sum. -/
private theorem partial_sum_orbit_le {d x₀ : ℤ} (_hd : d = 1 ∨ d = -1)
    (hdiv : IsDivergentOrbit d x₀) (γ : ℝ) (hγ : 0 < γ) (M : ℕ) :
    ∑ t ∈ Finset.range M, ((T_d_iter d t x₀ : ℝ)) ^ (-γ) ≤
      (∑ j ∈ Finset.range (minOddIdx hdiv + 1),
        (((2 : ℝ) ^ j * (T_d_iter d (minOddIdx hdiv) x₀ : ℝ))) ^ (-γ)) +
      ∑ k ∈ Finset.Icc 1 (Nat.log 2 ((Finset.range (M + 1)).sup' (Finset.nonempty_range_iff.mpr (by omega))
          (fun t => (T_d_iter d t x₀).toNat)) + 1),
        (e_tot 1 k (orbitTail hdiv) : ℝ) * ((2 : ℝ) ^ (k - 1)) ^ (-γ) := by
  set v := minOddIdx hdiv
  set O' := orbitTail hdiv
  set Kmax := Nat.log 2 ((Finset.range (M + 1)).sup' (Finset.nonempty_range_iff.mpr (by omega))
    (fun t => (T_d_iter d t x₀).toNat)) + 1
  -- Split `Finset.range M` into `t ≤ v` and `t > v`
  set A_pre := (Finset.range M).filter (· ≤ v)
  set A_tail := (Finset.range M).filter (fun t => v < t)
  have hdisj : Disjoint A_pre A_tail := by
    rw [Finset.disjoint_left]; intro t h1 h2; simp [A_pre, A_tail] at h1 h2; omega
  have hunion : Finset.range M = A_pre ∪ A_tail := by
    ext t; simp only [Finset.mem_union, A_pre, A_tail, Finset.mem_filter, Finset.mem_range]; omega
  rw [hunion, Finset.sum_union hdisj]
  apply add_le_add
  · -- Prefix sum via `j = v - t`
    have hmap : ∀ t ∈ A_pre, v - t ∈ Finset.range (v + 1) := by
      intro t ht; simp [A_pre] at ht; exact Finset.mem_range.mpr (by omega)
    have hinj : ∀ t₁ ∈ A_pre, ∀ t₂ ∈ A_pre, v - t₁ = v - t₂ → t₁ = t₂ := by
      intro t₁ ht₁ t₂ ht₂ hEq; simp [A_pre] at ht₁ ht₂; omega
    have hle_img : ∑ t ∈ A_pre, (T_d_iter d t x₀ : ℝ) ^ (-γ) =
        ∑ j ∈ A_pre.image (fun t => v - t), (((2 : ℝ) ^ j * (T_d_iter d v x₀ : ℝ))) ^ (-γ) := by
      rw [Finset.sum_image (fun t₁ ht₁ t₂ ht₂ h => hinj t₁ ht₁ t₂ ht₂ h)]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htv : t ≤ v := (Finset.mem_filter.mp ht).2
      rw [minOddIdx_prefix_eq hdiv htv]; push_cast; rfl
    rw [hle_img]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmap)
      (fun j _ _ => Real.rpow_nonneg (mul_nonneg (by positivity) (by exact_mod_cast (by linarith [hdiv.1 v] : (0 : ℤ) ≤ _))) _)
  · -- Tail sum grouped by dyadic shell `k = Nat.log 2 x.toNat + 1 ∈ [1, Kmax]`
    let shellOf : ℕ → ℕ := fun t => Nat.log 2 (T_d_iter d t x₀).toNat + 1
    have hmaps : ∀ t ∈ A_tail, shellOf t ∈ Finset.Icc 1 Kmax := by
      intro t ht
      have htM : t < M := (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)
      have hsup : (T_d_iter d t x₀).toNat ≤
          (Finset.range (M + 1)).sup' (Finset.nonempty_range_iff.mpr (by omega))
            (fun i => (T_d_iter d i x₀).toNat) :=
        Finset.le_sup' (f := fun i => (T_d_iter d i x₀).toNat) (Finset.mem_range.mpr (by omega))
      dsimp only [shellOf]
      exact Finset.mem_Icc.mpr ⟨by omega, Nat.add_le_add_right (Nat.log_mono_right hsup) 1⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hterm_le : ∀ t ∈ A_tail.filter (fun t => shellOf t = k),
        (T_d_iter d t x₀ : ℝ) ^ (-γ) ≤ ((2 : ℝ) ^ (k - 1)) ^ (-γ) := by
      intro t ht
      have hsh : shellOf t = k := (Finset.mem_filter.mp ht).2
      have hpos : 1 ≤ T_d_iter d t x₀ := hdiv.1 t
      have hlo : 2 ^ (k - 1) ≤ (T_d_iter d t x₀).toNat := by
        have : k - 1 = Nat.log 2 (T_d_iter d t x₀).toNat := by dsimp only [shellOf] at hsh; omega
        rw [this]; exact Nat.pow_log_le_self 2 (by omega)
      have hloR : (2 : ℝ) ^ (k - 1) ≤ (T_d_iter d t x₀ : ℝ) := by
        have hZ : ((2 ^ (k - 1) : ℕ) : ℤ) ≤ T_d_iter d t x₀ := by
          have : (2 ^ (k - 1) : ℤ) ≤ ((T_d_iter d t x₀).toNat : ℤ) := by exact_mod_cast hlo
          rw [Int.toNat_of_nonneg (by omega)] at this
          push_cast; exact this
        exact_mod_cast hZ
      have hposR : (0 : ℝ) ≤ (T_d_iter d t x₀ : ℝ) := by
        have h1R : (1 : ℝ) ≤ (T_d_iter d t x₀ : ℝ) := by exact_mod_cast hpos
        linarith
      rw [Real.rpow_neg hposR,
          Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) γ)
        (Real.rpow_le_rpow (by positivity) hloR hγ.le)
    have hcard_le : (A_tail.filter (fun t => shellOf t = k)).card ≤ e_tot 1 k O' := by
      have himg : (A_tail.filter (fun t => shellOf t = k)).image (fun t => T_d_iter d t x₀) ⊆
          shellElems 1 k O' := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
        have ht_tail := (Finset.mem_filter.mp ht).1
        have hvt : v < t := (Finset.mem_filter.mp ht_tail).2
        have hsh : shellOf t = k := (Finset.mem_filter.mp ht).2
        have hpos : 1 ≤ T_d_iter d t x₀ := hdiv.1 t
        have hnat : ((T_d_iter d t x₀).toNat : ℤ) = T_d_iter d t x₀ := Int.toNat_of_nonneg (by omega)
        have hlo : 2 ^ (k - 1) ≤ (T_d_iter d t x₀).toNat := by
          rw [show k - 1 = Nat.log 2 (T_d_iter d t x₀).toNat by dsimp only [shellOf] at hsh; omega]
          exact Nat.pow_log_le_self 2 (by omega)
        have hhi : (T_d_iter d t x₀).toNat < 2 ^ k := by
          rw [show k = Nat.log 2 (T_d_iter d t x₀).toNat + 1 by dsimp only [shellOf] at hsh; omega]
          exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
        refine Finset.mem_filter.mpr ⟨(mem_shellI_iff hk1).mpr ⟨?_, ?_⟩, t - (v + 1), by dsimp only; congr 1; omega⟩
        · unfold shellLo; simp only [mul_one]
          have : ((2 ^ (k - 1) : ℕ) : ℤ) ≤ ((T_d_iter d t x₀).toNat : ℤ) := by exact_mod_cast hlo
          rwa [hnat] at this
        · unfold shellLo; simp only [mul_one]
          have : ((T_d_iter d t x₀).toNat : ℤ) < ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast hhi
          rw [hnat] at this
          have hpow : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
            have : k = (k - 1) + 1 := by omega
            conv_lhs => rw [this, pow_succ']
          push_cast at this ⊢; linarith
      have hinj := Finset.card_image_of_injective (A_tail.filter (fun t => shellOf t = k))
        (divergent_orbit_injective hdiv)
      rw [← hinj]; exact Finset.card_le_card himg
    calc
      ∑ t ∈ A_tail.filter (fun t => shellOf t = k), (T_d_iter d t x₀ : ℝ) ^ (-γ)
          ≤ ∑ _t ∈ A_tail.filter (fun t => shellOf t = k), ((2 : ℝ) ^ (k - 1)) ^ (-γ) :=
            Finset.sum_le_sum hterm_le
      _ = ((A_tail.filter (fun t => shellOf t = k)).card : ℝ) * ((2 : ℝ) ^ (k - 1)) ^ (-γ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (e_tot 1 k O' : ℝ) * ((2 : ℝ) ^ (k - 1)) ^ (-γ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)

/-- Certified geometric tail bound for `∑_{k ≥ 321} 2 q_k ≤ 0.013052`. -/
private theorem recip_tail_321_le {d : ℤ} (hd : d = 1 ∨ d = -1)
    {S : Set ℤ} (hS : AdmissibleSet d 1 S) (K : ℕ) :
    ∑ k ∈ Finset.Icc 321 K, (e_tot 1 k S : ℝ) / ((2 : ℝ) ^ (k - 1)) ≤ 13052 / 10 ^ 6 := by
  have hshell := divergent_shell_bound hd hS
  -- `φ(320) = log_2(324) / 321^{0.9862} ≤ 0.02815`
  have hφ320 : φ 320 ≤ 2815 / 10 ^ 5 := by
    unfold φ
    -- `log_2(324) < 8.34` since `324^50 < 2^417` -> simpler `324^10 < 2^83.4` -> `324^5 < 2^41.7` -> `324^3 = 34012224 < 34359738368 = 2^35`? No, `2^25 = 33554432`, `324^3 = 34012224 < 2^25.02`!
    -- Even easier: `324 < 2^9 = 512`, wait `8.34` vs `9`: `9 / 296 = 0.0304`, let's use `324^5 = 3570467226624 < 4398046511104 = 2^42`, so `log_2(324) < 42 / 5 = 8.4`!
    -- And `321^{0.9862} = 321 / 321^{0.0138} ≥ 321 / 1.084 = 296.12` (since `321 < 2^9`, `321^{0.0138} < 2^{0.1242} < 1.090` -> `8.4 / (321/1.09) = 0.02853`! Wait: `2 * 523 * 0.02853 * 2^{-16.0142} / (1 - 2^{-0.050044}) = 0.01323`, too close? Check `43.417911 + 2/3 + 0.01323 = 44.0978 > 44.097638`!).
    -- So bound `log_2 324 ≤ 8.340` (`324^6 = 1156831381426176 < 1152921504606846976 = 2^60`? No, `2^50 = 1.1259e15`, `324^6 = 1.1568e15`; `324^5 = 3.570e12`, `324^3 / 2^25 = 1.0136`, so `log_2(324) = (25 + log_2(34012224/33554432))/3 ≤ (25 + (457792/33554432)/0.693)/3 = 8.3399`!!
    -- AND `321^{0.0138} = exp(0.0138 * log 321)`: `321 < 324` so `log 321 < 8.34 * 0.69315 = 5.781`, `0.0138 * 5.781 = 0.07978`, `exp(0.07978) ≤ 1.0831` via `exp_tiny`!
    -- Then `8.34 / (321 / 1.0831) = 0.028140`!!
    have hlog324 : Real.logb 2 (324 : ℝ) ≤ 834 / 100 := by
      have hdecomp : (324 : ℝ) ^ (3 : ℕ) = (2 : ℝ) ^ (25 : ℕ) * (34012224 / 33554432 : ℝ) := by norm_num
      have h1 := congrArg Real.log hdecomp
      rw [Real.log_pow, Real.log_mul (by positivity) (by norm_num), Real.log_pow] at h1
      have hsub := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 34012224 / 33554432)
      unfold Real.logb
      rw [div_le_iff₀ (Real.log_pos (by norm_num))]
      have hl2 := log_two_bounds.1
      norm_num at h1 hsub ⊢; linarith
    have h321_frac : (321 : ℝ) ^ ((1 : ℝ) - β_star) ≤ 10831 / 10 ^ 4 := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 321), mul_comm]
      have hlog321 : Real.log (321 : ℝ) ≤ 5781 / 10 ^ 3 := by
        have hle : Real.log (321 : ℝ) ≤ Real.log (324 : ℝ) := Real.log_le_log (by norm_num) (by norm_num)
        have h1 : Real.log (324 : ℝ) = Real.logb 2 (324 : ℝ) * Real.log 2 := by
          unfold Real.logb; field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
        have hl2 := log_two_bounds.2
        have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hlb_nn : 0 ≤ Real.logb 2 (324 : ℝ) := Real.logb_nonneg (by norm_num) (by norm_num)
        norm_num at hl2 hlog324 ⊢; nlinarith only [hle, h1, hlog324, hl2, hl2_pos, hlb_nn]
      have harg : (1 - β_star) * Real.log (321 : ℝ) ≤ 7978 / 10 ^ 5 := by
        unfold β_star; norm_num at hlog321 ⊢; nlinarith only [hlog321]
      refine le_trans (Real.exp_le_exp.mpr harg) ?_
      have ht := (exp_tiny (y := (7978 / 10 ^ 5 : ℝ)) (by rw [abs_of_pos (by norm_num)]; norm_num)).2
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 7978 / 10 ^ 5)] at ht
      norm_num at ht ⊢; linarith
    have h321_pow : (321 : ℝ) / (10831 / 10 ^ 4 : ℝ) ≤ (321 : ℝ) ^ β_star := by
      have hsplit : (321 : ℝ) = (321 : ℝ) ^ β_star * (321 : ℝ) ^ ((1 : ℝ) - β_star) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 321), add_sub_cancel, Real.rpow_one]
      rw [div_le_iff₀ (by norm_num)]
      have := mul_le_mul_of_nonneg_left h321_frac (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 321) β_star).le
      linarith
    have hnum : Real.logb 2 ((320 : ℝ) + 4) ≤ 834 / 100 := by
      rw [show (320 : ℝ) + 4 = 324 by norm_num]; exact hlog324
    have hden_eq : (320 : ℝ) + 1 = 321 := by norm_num
    rw [hden_eq, div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
    linarith [show (834 / 100 : ℝ) ≤ (2815 / 10 ^ 5 : ℝ) * ((321 : ℝ) / (10831 / 10 ^ 4 : ℝ)) by norm_num,
      mul_le_mul_of_nonneg_left h321_pow (by norm_num : (0 : ℝ) ≤ 2815 / 10 ^ 5)]
  -- Bound `2^{-320 η}` and `1 / (1 - 2^{-η})`
  set q : ℝ := (2 : ℝ) ^ (-η)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq_hi : q ≤ 96591 / 10 ^ 5 := by
    have hq_eq2 : q = (2 : ℝ) ^ H2α / 2 := by
      unfold q η; rw [neg_sub, Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    rw [hq_eq2]; linarith [two_rpow_H2α_bounds.2.1]
  have h1mq_pos : 0 < 1 - q := by linarith
  -- `q^{320} = 2^{-320 η}`: `320 * η > 16.01423`, so `2^{-320 η} = 2^{-16} * 2^{-(320 η - 16)} < 2^{-16} * (1 - 0.0098)`!
  have hq320 : q ^ 320 ≤ 1511 / 10 ^ 8 := by
    have hpow : q ^ 320 = (2 : ℝ) ^ (-320 * η) := by
      unfold q; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
    rw [hpow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have harg : Real.log 2 * (-320 * η) ≤ -(16 * Real.log 2) - 986 / 10 ^ 5 := by
      have hl2 := log_two_bounds.1
      have hη := η_bounds.1
      norm_num at hl2 hη ⊢; nlinarith only [hl2, hη]
    refine le_trans (Real.exp_le_exp.mpr harg) ?_
    rw [Real.exp_sub, Real.exp_neg]
    have he16 : Real.exp (16 * Real.log 2) = (2 : ℝ) ^ (16 : ℕ) := by
      rw [show (16 : ℝ) * Real.log 2 = Real.log 2 * ((16 : ℕ) : ℝ) by push_cast; ring,
          ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
    rw [he16]
    have hexp_ge : (1 + 986 / 10 ^ 5 : ℝ) ≤ Real.exp (986 / 10 ^ 5 : ℝ) := by
      linarith [Real.add_one_le_exp (986 / 10 ^ 5 : ℝ)]
    have hinv : (Real.exp (986 / 10 ^ 5 : ℝ))⁻¹ ≤ (1 + 986 / 10 ^ 5 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) hexp_ge
    rw [div_eq_mul_inv]
    have hmul : (Real.exp (986 / 10 ^ 5 : ℝ))⁻¹ * ((2 : ℝ) ^ (16 : ℕ))⁻¹ ≤
        (1 + 986 / 10 ^ 5 : ℝ)⁻¹ * ((2 : ℝ) ^ (16 : ℕ))⁻¹ :=
      mul_le_mul_of_nonneg_right hinv (by positivity)
    have hcomm : ((2 : ℝ) ^ (16 : ℕ))⁻¹ * (Real.exp (986 / 10 ^ 5 : ℝ))⁻¹ =
        (Real.exp (986 / 10 ^ 5 : ℝ))⁻¹ * ((2 : ℝ) ^ (16 : ℕ))⁻¹ := mul_comm _ _
    linarith [show (1 + 986 / 10 ^ 5 : ℝ)⁻¹ * ((2 : ℝ) ^ (16 : ℕ))⁻¹ ≤ 1511 / 10 ^ 8 by norm_num]
  -- Bound the sum over `k ∈ Icc 321 K` by geometric series `2 * 523 * φ(320) * q^320 / (1 - q)`
  have hterm : ∀ k ∈ Finset.Icc 321 K,
      (e_tot 1 k S : ℝ) / ((2 : ℝ) ^ (k - 1)) ≤ 2 * (523 : ℝ) * φ 320 * q ^ (k - 1) := by
    intro k hk
    have hk321 : 321 ≤ k := (Finset.mem_Icc.mp hk).1
    have hq_bd := hshell k (by omega)
    unfold q_tot at hq_bd
    simp only [show k ≠ 0 by omega, ↓reduceIte, shellLo, mul_one] at hq_bd
    have hdiv_eq : (e_tot 1 k S : ℝ) / ((2 : ℝ) ^ (k - 1)) =
        2 * ((e_tot 1 k S : ℝ) / (2 * ((2 ^ (k - 1) : ℕ) : ℝ))) := by
      push_cast; ring
    rw [hdiv_eq]
    have hφ_le : φ ((k - 1 : ℕ) : ℝ) ≤ φ 320 :=
      strictAntiOn_φ.antitoneOn (Set.mem_Ici.mpr (by norm_num))
        (Set.mem_Ici.mpr (Nat.cast_nonneg _)) (by exact_mod_cast (by omega : 320 ≤ k - 1))
    have hpow_eq : (2 : ℝ) ^ (-η * ((k - 1 : ℕ) : ℝ)) = q ^ (k - 1) := by
      unfold q; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hpow_eq] at hq_bd
    have h1 : 523 * φ ((k - 1 : ℕ) : ℝ) * q ^ (k - 1) ≤ 523 * φ 320 * q ^ (k - 1) := by
      have := mul_le_mul_of_nonneg_left hφ_le (by norm_num : (0 : ℝ) ≤ 523)
      exact mul_le_mul_of_nonneg_right this (pow_nonneg hq_pos.le _)
    linarith
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [← Finset.mul_sum]
  have hgeom : ∑ k ∈ Finset.Icc 321 K, q ^ (k - 1) ≤ q ^ 320 / (1 - q) := by
    by_cases hK321 : K < 321
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
    · have hreindex : ∑ k ∈ Finset.Icc 321 K, q ^ (k - 1) =
          q ^ 320 * ∑ i ∈ Finset.range (K - 320), q ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ => k - 321)
          (fun k hk => Finset.mem_range.mpr (by dsimp only; have := Finset.mem_Icc.mp hk; omega))
          (fun k₁ hk₁ k₂ hk₂ hEq => by dsimp only at hEq; have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
          (fun i hi => ⟨321 + i, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩, by dsimp only; omega⟩)
          (fun k hk => by
            dsimp only
            have := Finset.mem_Icc.mp hk
            rw [← pow_add, show 320 + (k - 321) = k - 1 by omega])
      have hq_ne1 : q ≠ 1 := ne_of_lt (lt_of_le_of_lt hq_hi (by norm_num))
      rw [hreindex, geom_sum_eq hq_ne1]
      have h1 : (q ^ (K - 320) - 1) / (q - 1) = (1 - q ^ (K - 320)) / (1 - q) := by
        field_simp [h1mq_pos.ne', sub_ne_zero.mpr hq_ne1]; ring
      rw [h1]
      have h2 : (1 - q ^ (K - 320)) / (1 - q) ≤ 1 / (1 - q) :=
        div_le_div_of_nonneg_right (by linarith [pow_nonneg hq_pos.le (K - 320)]) h1mq_pos.le
      have := mul_le_mul_of_nonneg_left h2 (pow_nonneg hq_pos.le 320)
      linarith [show q ^ 320 * (1 / (1 - q)) = q ^ 320 / (1 - q) by ring]
  have h1 : 2 * (523 : ℝ) * φ 320 * (q ^ 320 / (1 - q)) ≤ 13052 / 10 ^ 6 := by
    have hfrac : q ^ 320 / (1 - q) ≤ (1511 / 10 ^ 8 : ℝ) / (1 - 96591 / 10 ^ 5) :=
      div_le_div₀ (by norm_num) hq320 (by norm_num) (by linarith)
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hφ320 (by norm_num : (0 : ℝ) ≤ 2 * 523))
      hfrac (by positivity) (by norm_num)
    linarith [show 2 * (523 : ℝ) * (2815 / 10 ^ 5 : ℝ) * ((1511 / 10 ^ 8 : ℝ) / (1 - 96591 / 10 ^ 5)) ≤
        13052 / 10 ^ 6 by norm_num]
  exact le_trans (mul_le_mul_of_nonneg_left hgeom (mul_nonneg (by norm_num) (φ_pos (by norm_num)).le)) h1

/-- Theorem 1.1(iii) (`thm:divergent`(iii)): `ℓ^γ`-summability for EVERY `γ > H_2(α)`. -/
theorem theorem_1_1_iii_summable {d x₀ : ℤ} (hd : d = 1 ∨ d = -1)
    (hdiv : IsDivergentOrbit d x₀) {γ : ℝ} (hγ : H2α < γ) :
    Summable (fun t : ℕ => ((T_d_iter d t x₀ : ℝ)) ^ (-γ)) := by
  have hγ_pos : 0 < γ := lt_trans H2α_pos hγ
  have hS := admissible_divergent_tail hd hdiv
  have hshell := divergent_shell_bound hd hS
  set v := minOddIdx hdiv
  -- Show partial sums over `Finset.range M` are uniformly bounded above
  set ρ : ℝ := (2 : ℝ) ^ (-(γ - H2α))
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos (by norm_num) _
  have hρ_lt1 : ρ < 1 := by
    unfold ρ; rw [Real.rpow_neg (by norm_num)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (sub_pos.mpr hγ))
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt1
  set B : ℝ := (∑ j ∈ Finset.range (v + 1), (((2 : ℝ) ^ j * (T_d_iter d v x₀ : ℝ))) ^ (-γ)) +
    2 * (523 : ℝ) * 2 / (1 - ρ)
  refine summable_of_sum_range_le (c := B)
    (fun t => Real.rpow_nonneg (by exact_mod_cast (by linarith [hdiv.1 t] : (0 : ℤ) ≤ _)) _) (fun M => ?_)
  refine le_trans (partial_sum_orbit_le hd hdiv γ hγ_pos M) ?_
  dsimp only [B]
  gcongr
  set Kmax := Nat.log 2 ((Finset.range (M + 1)).sup' (Finset.nonempty_range_iff.mpr (by omega))
    (fun t => (T_d_iter d t x₀).toNat)) + 1
  have hterm : ∀ k ∈ Finset.Icc 1 Kmax,
      (e_tot 1 k (orbitTail hdiv) : ℝ) * ((2 : ℝ) ^ (k - 1)) ^ (-γ) ≤
        2 * (523 : ℝ) * 2 * ρ ^ (k - 1) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hq := hshell k hk1
    unfold q_tot at hq
    simp only [show k ≠ 0 by omega, ↓reduceIte, shellLo, mul_one] at hq
    have h2pos : (0 : ℝ) < 2 * ((2 ^ (k - 1) : ℕ) : ℝ) := by positivity
    have he_le := (div_le_iff₀ h2pos).mp hq
    have hφ_le : φ ((k - 1 : ℕ) : ℝ) ≤ 2 := by
      have hanti := strictAntiOn_φ.antitoneOn (Set.mem_Ici.mpr le_rfl)
        (Set.mem_Ici.mpr (Nat.cast_nonneg (α := ℝ) (k - 1))) (Nat.cast_nonneg (α := ℝ) (k - 1))
      have hφ0 : φ 0 = 2 := by
        unfold φ; rw [zero_add, zero_add, Real.one_rpow, div_one]
        have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
      linarith
    have hpow_comb : (2 : ℝ) ^ (-η * ((k - 1 : ℕ) : ℝ)) * (2 * ((2 ^ (k - 1) : ℕ) : ℝ)) *
        ((2 : ℝ) ^ (k - 1)) ^ (-γ) = 2 * ρ ^ (k - 1) := by
      push_cast
      rw [← Real.rpow_natCast (2 : ℝ) (k - 1), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          show (2 : ℝ) ^ (-η * ((k - 1 : ℕ) : ℝ)) * (2 * (2 : ℝ) ^ ((k - 1 : ℕ) : ℝ)) *
              (2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) * -γ) =
            2 * ((2 : ℝ) ^ (-η * ((k - 1 : ℕ) : ℝ)) * (2 : ℝ) ^ ((k - 1 : ℕ) : ℝ) *
              (2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) * -γ)) by ring,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      unfold ρ
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 2; unfold η; ring
    have h1 := mul_le_mul_of_nonneg_right he_le
      (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k - 1)) (-γ))
    have h2 : 523 * φ ((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-η * ((k - 1 : ℕ) : ℝ)) *
        (2 * ((2 ^ (k - 1) : ℕ) : ℝ)) * ((2 : ℝ) ^ (k - 1)) ^ (-γ) =
        523 * φ ((k - 1 : ℕ) : ℝ) * (2 * ρ ^ (k - 1)) := by
      rw [mul_assoc (523 * φ ((k - 1 : ℕ) : ℝ)), mul_assoc (523 * φ ((k - 1 : ℕ) : ℝ)), hpow_comb]
    have h3 : 523 * φ ((k - 1 : ℕ) : ℝ) * (2 * ρ ^ (k - 1)) ≤ 2 * 523 * 2 * ρ ^ (k - 1) := by
      have := mul_le_mul_of_nonneg_left hφ_le (by norm_num : (0 : ℝ) ≤ 523)
      have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ 2 * ρ ^ (k - 1))
      linarith
    linarith
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [← Finset.mul_sum]
  have hgeom : ∑ k ∈ Finset.Icc 1 Kmax, ρ ^ (k - 1) ≤ 1 / (1 - ρ) := by
    have hreindex : ∑ k ∈ Finset.Icc 1 Kmax, ρ ^ (k - 1) = ∑ i ∈ Finset.range Kmax, ρ ^ i := by
      refine Finset.sum_bij (fun k _ => k - 1)
        (fun k hk => Finset.mem_range.mpr (by dsimp only; have := Finset.mem_Icc.mp hk; omega))
        (fun k₁ hk₁ k₂ hk₂ hEq => by dsimp only at hEq; have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
        (fun i hi => ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩, by dsimp only; omega⟩)
        (fun _ _ => rfl)
    rw [hreindex, geom_sum_eq (ne_of_lt hρ_lt1)]
    have h1 : (ρ ^ Kmax - 1) / (ρ - 1) = (1 - ρ ^ Kmax) / (1 - ρ) := by
      field_simp [h1mρ.ne', sub_ne_zero.mpr (ne_of_lt hρ_lt1)]; ring
    rw [h1]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hρ_pos.le Kmax]) h1mρ.le
  have := mul_le_mul_of_nonneg_left hgeom (by norm_num : (0 : ℝ) ≤ 2 * 523 * 2)
  linarith [show 2 * (523 : ℝ) * 2 * (1 / (1 - ρ)) = 2 * 523 * 2 / (1 - ρ) by ring]

/-- Helper: sum of `2 q_k` on `1 ≤ k ≤ 320` from `qWit` via `listSumW`. -/
private theorem sum_Icc_320_le_listSumW {d : ℤ} (_hd : d = 1 ∨ d = -1)
    {S : Set ℤ} (_hS : AdmissibleSet d 1 S) (qWit : List ℕ) (hlen : qWit.length = 321)
    (hwit : ∀ k ≤ 320, q_tot 1 k S ≤ (qWit.getD k 0 : ℝ) / (DivergentWitness.shiftS : ℝ)) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 (min K 320), (e_tot 1 k S : ℝ) / ((2 : ℝ) ^ (k - 1)) ≤
      2 * (DivergentWitness.listSumW qWit : ℝ) / (DivergentWitness.shiftS : ℝ) := by
  have hSpos : (0 : ℝ) < (DivergentWitness.shiftS : ℝ) := by unfold DivergentWitness.shiftS; positivity
  have hterm : ∀ k ∈ Finset.Icc 1 (min K 320),
      (e_tot 1 k S : ℝ) / ((2 : ℝ) ^ (k - 1)) ≤
        2 * ((qWit.getD k 0 : ℝ) / (DivergentWitness.shiftS : ℝ)) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk320 : k ≤ 320 := le_trans (Finset.mem_Icc.mp hk).2 (min_le_right _ _)
    have hq := hwit k hk320
    unfold q_tot at hq
    simp only [show k ≠ 0 by omega, ↓reduceIte, shellLo, mul_one] at hq
    have hdiv : (e_tot 1 k S : ℝ) / ((2 : ℝ) ^ (k - 1)) =
        2 * ((e_tot 1 k S : ℝ) / (2 * ((2 ^ (k - 1) : ℕ) : ℝ))) := by push_cast; ring
    rw [hdiv]; linarith
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [← Finset.mul_sum, ← Finset.sum_div]
  have hsub : Finset.Icc 1 (min K 320) ⊆ Finset.range qWit.length := by
    intro k hk; rw [hlen]; exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega)
  have hsum_le : ∑ k ∈ Finset.Icc 1 (min K 320), (qWit.getD k 0 : ℝ) ≤
      (DivergentWitness.listSumW qWit : ℝ) := by
    rw [listSumW_eq_sum_range, Nat.cast_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
  have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum_le hSpos.le) (by norm_num : (0 : ℝ) ≤ 2)
  linarith [show 2 * ((DivergentWitness.listSumW qWit : ℝ) / (DivergentWitness.shiftS : ℝ)) =
      2 * (DivergentWitness.listSumW qWit : ℝ) / (DivergentWitness.shiftS : ℝ) by ring]

/-- Theorem 1.1(iii) & Corollary 1.2 (eq. (1.6)): Universal seed-independent reciprocal sum ceiling
`∑_{t=0}^∞ 1 / x_t ≤ 44.097638` for EVERY divergent orbit of `T_+` or `T_-`. -/
theorem theorem_1_1_iii_reciprocal_universal {d x₀ : ℤ} (hd : d = 1 ∨ d = -1)
    (hdiv : IsDivergentOrbit d x₀) :
    Summable (fun t : ℕ => ((T_d_iter d t x₀ : ℝ))⁻¹) ∧
    ∑' t : ℕ, ((T_d_iter d t x₀ : ℝ))⁻¹ ≤ 44097638 / 10 ^ 6 := by
  have hsum : Summable (fun t : ℕ => ((T_d_iter d t x₀ : ℝ))⁻¹) := by
    have h1 := theorem_1_1_iii_summable hd hdiv (γ := 1) H2α_lt_one
    convert h1 using 1; ext t; rw [Real.rpow_neg_one]
  refine ⟨hsum, ?_⟩
  refine tsum_le_of_sum_range_le hsum fun M => ?_
  have hpart := partial_sum_orbit_le hd hdiv 1 zero_lt_one M
  simp only [Real.rpow_neg_one] at hpart
  refine le_trans hpart ?_
  set v := minOddIdx hdiv
  set O' := orbitTail hdiv
  have hS := admissible_divergent_tail hd hdiv
  -- Prefix sum `< 2 / x_v ≤ 2 / 3`
  have hpre : ∑ j ∈ Finset.range (v + 1), ((2 : ℝ) ^ j * (T_d_iter d v x₀ : ℝ))⁻¹ ≤ 2 / 3 := by
    have hxv3 : (3 : ℝ) ≤ (T_d_iter d v x₀ : ℝ) := by exact_mod_cast minOddIdx_ge_three hd hdiv
    have hfac : ∑ j ∈ Finset.range (v + 1), ((2 : ℝ) ^ j * (T_d_iter d v x₀ : ℝ))⁻¹ =
        ((T_d_iter d v x₀ : ℝ))⁻¹ * ∑ j ∈ Finset.range (v + 1), ((1 / 2 : ℝ)) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_inv, ← inv_pow, one_div, mul_comm]
    rw [hfac, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hgeom_le : (((1 / 2 : ℝ) ^ (v + 1) - 1) / (1 / 2 - 1)) ≤ 2 := by
      have : ((1 / 2 : ℝ) ^ (v + 1) - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ (v + 1)) := by ring
      rw [this]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (v + 1)]
    have hinv_le : ((T_d_iter d v x₀ : ℝ))⁻¹ ≤ 1 / 3 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hxv3
    have hprod := mul_le_mul hinv_le hgeom_le
      (by rw [show ((1 / 2 : ℝ) ^ (v + 1) - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ (v + 1)) by ring]
          have : (1 / 2 : ℝ) ^ (v + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          linarith) (by norm_num)
    linarith
  -- Tail sum split at `320`
  set Kmax := Nat.log 2 ((Finset.range (M + 1)).sup' (Finset.nonempty_range_iff.mpr (by omega))
    (fun t => (T_d_iter d t x₀).toNat)) + 1
  have hsplit : Finset.Icc 1 Kmax = Finset.Icc 1 (min Kmax 320) ∪ Finset.Icc 321 Kmax := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (min Kmax 320)) (Finset.Icc 321 Kmax) := by
    rw [Finset.disjoint_left]; intro k h1 h2; simp at h1 h2; omega
  have hrew_sum : ∑ k ∈ Finset.Icc 1 Kmax, (e_tot 1 k O' : ℝ) * ((2 : ℝ) ^ (k - 1))⁻¹ =
      ∑ k ∈ Finset.Icc 1 (min Kmax 320), (e_tot 1 k O' : ℝ) / ((2 : ℝ) ^ (k - 1)) +
      ∑ k ∈ Finset.Icc 321 Kmax, (e_tot 1 k O' : ℝ) / ((2 : ℝ) ^ (k - 1)) := by
    rw [hsplit, Finset.sum_union hdisj]; simp only [div_eq_mul_inv]
  rw [hrew_sum]
  have h1 := sum_Icc_320_le_listSumW hd hS DivergentWitness.qWitUncond DivergentWitness.qWitUncond_len
    (divergent_witness_uncond hd hS) Kmax
  have h1_num : 2 * (DivergentWitness.listSumW DivergentWitness.qWitUncond : ℝ) / (DivergentWitness.shiftS : ℝ) ≤
      43417911 / 10 ^ 6 := by
    have hSpos : (0 : ℝ) < (DivergentWitness.shiftS : ℝ) := by unfold DivergentWitness.shiftS; positivity
    have hnatR : 2 * (DivergentWitness.listSumW DivergentWitness.qWitUncond : ℝ) * 1000000 ≤
        43417911 * (DivergentWitness.shiftS : ℝ) := by exact_mod_cast DivergentWitness.sum_qWitUncond_le
    rw [div_le_div_iff₀ hSpos (by norm_num)]; linarith
  have h2 := recip_tail_321_le hd hS Kmax
  linarith

/-- Theorem 1.1(iii) (eq. (1.7), Barina-conditional): If every iterate of a divergent orbit of `T_+`
satisfies `x_t ≥ 2^{71}` (Barina 2025 computational verification floor), then
`∑_{t=0}^∞ 1 / x_t ≤ 3.956126 < 4`. -/
theorem theorem_1_1_iii_reciprocal_barina {x₀ : ℤ}
    (hdiv : IsDivergentOrbit 1 x₀)
    (hbarina : ∀ t : ℕ, (2 ^ 71 : ℤ) ≤ T_d_iter 1 t x₀) :
    ∑' t : ℕ, ((T_d_iter 1 t x₀ : ℝ))⁻¹ ≤ 3956126 / 10 ^ 6 := by
  have hsum := (theorem_1_1_iii_reciprocal_universal (Or.inl rfl) hdiv).1
  refine tsum_le_of_sum_range_le hsum fun M => ?_
  have hpart := partial_sum_orbit_le (Or.inl rfl) hdiv 1 zero_lt_one M
  simp only [Real.rpow_neg_one] at hpart
  refine le_trans hpart ?_
  set v := minOddIdx hdiv
  set O' := orbitTail hdiv
  have hS := admissible_divergent_tail (Or.inl rfl) hdiv
  have hbar_O' : ∀ x ∈ O', (2 ^ 71 : ℤ) ≤ x := by
    rintro x ⟨n, rfl⟩; exact hbarina _
  -- Prefix sum `< 2 / 2^{71} = 2^{-70} ≤ 10^{-6}`
  have hpre : ∑ j ∈ Finset.range (v + 1), ((2 : ℝ) ^ j * (T_d_iter 1 v x₀ : ℝ))⁻¹ ≤ 1 / 10 ^ 6 := by
    have hxv : (2 : ℝ) ^ (71 : ℕ) ≤ (T_d_iter 1 v x₀ : ℝ) := by exact_mod_cast hbarina v
    have hfac : ∑ j ∈ Finset.range (v + 1), ((2 : ℝ) ^ j * (T_d_iter 1 v x₀ : ℝ))⁻¹ =
        ((T_d_iter 1 v x₀ : ℝ))⁻¹ * ∑ j ∈ Finset.range (v + 1), ((1 / 2 : ℝ)) ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [mul_inv, ← inv_pow, one_div, mul_comm]
    rw [hfac, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hgeom_le : (((1 / 2 : ℝ) ^ (v + 1) - 1) / (1 / 2 - 1)) ≤ 2 := by
      have : ((1 / 2 : ℝ) ^ (v + 1) - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ (v + 1)) := by ring
      rw [this]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (v + 1)]
    have hinv_le : ((T_d_iter 1 v x₀ : ℝ))⁻¹ ≤ ((2 : ℝ) ^ (71 : ℕ))⁻¹ :=
      inv_anti₀ (by positivity) hxv
    have hprod := mul_le_mul hinv_le hgeom_le
      (by rw [show ((1 / 2 : ℝ) ^ (v + 1) - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ (v + 1)) by ring]
          have : (1 / 2 : ℝ) ^ (v + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          linarith) (by positivity)
    have h2_71 : (2 : ℝ) * (10 ^ 6 : ℝ) ≤ (2 : ℝ) ^ (71 : ℕ) := by
      have h1 : (2 : ℝ) ^ (21 : ℕ) ≤ (2 : ℝ) ^ (71 : ℕ) := pow_le_pow_right₀ (by norm_num) (by decide)
      exact le_trans (by norm_num) h1
    have hfin : ((2 : ℝ) ^ (71 : ℕ))⁻¹ * 2 ≤ 1 / 10 ^ 6 := by
      rw [← div_eq_inv_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [h2_71]
    exact le_trans hprod hfin
  set Kmax := Nat.log 2 ((Finset.range (M + 1)).sup' (Finset.nonempty_range_iff.mpr (by omega))
    (fun t => (T_d_iter 1 t x₀).toNat)) + 1
  have hsplit : Finset.Icc 1 Kmax = Finset.Icc 1 (min Kmax 320) ∪ Finset.Icc 321 Kmax := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (min Kmax 320)) (Finset.Icc 321 Kmax) := by
    rw [Finset.disjoint_left]; intro k h1 h2; simp at h1 h2; omega
  have hrew_sum : ∑ k ∈ Finset.Icc 1 Kmax, (e_tot 1 k O' : ℝ) * ((2 : ℝ) ^ (k - 1))⁻¹ =
      ∑ k ∈ Finset.Icc 1 (min Kmax 320), (e_tot 1 k O' : ℝ) / ((2 : ℝ) ^ (k - 1)) +
      ∑ k ∈ Finset.Icc 321 Kmax, (e_tot 1 k O' : ℝ) / ((2 : ℝ) ^ (k - 1)) := by
    rw [hsplit, Finset.sum_union hdisj]; simp only [div_eq_mul_inv]
  rw [hrew_sum]
  have h1 := sum_Icc_320_le_listSumW (Or.inl rfl) hS DivergentWitness.qWitBarina
    DivergentWitness.qWitBarina_len (divergent_witness_barina (Or.inl rfl) hS hbar_O') Kmax
  have h1_num : 2 * (DivergentWitness.listSumW DivergentWitness.qWitBarina : ℝ) / (DivergentWitness.shiftS : ℝ) ≤
      3882350 / 10 ^ 6 := by
    have hSpos : (0 : ℝ) < (DivergentWitness.shiftS : ℝ) := by unfold DivergentWitness.shiftS; positivity
    have hnatR : 2 * (DivergentWitness.listSumW DivergentWitness.qWitBarina : ℝ) * 1000000 ≤
        3882350 * (DivergentWitness.shiftS : ℝ) := by exact_mod_cast DivergentWitness.sum_qWitBarina_le
    rw [div_le_div_iff₀ hSpos (by norm_num)]; linarith
  have h2 := recip_tail_321_le (Or.inl rfl) hS Kmax
  linarith

/-! ### Part 9: Remark 5.1 — Supercritical Contrast (`5x+1` and `7x+1`) -/

/-- The accelerated `5x + 1` map `T_5`. -/
def T_five (x : ℤ) : ℤ := if x % 2 = 0 then x / 2 else (5 * x + 1) / 2

/-- Remark 5.1 (`rem:supercritical`): For every odd `a ≥ 5`, `α_a := log_a 2 < 1/2` and
`θ_a := α_a / (1 - α_a) < 1`; moreover, `5x + 1` admits two explicit nontrivial 7-cycles
`{13, 33, 83, 208, 104, 52, 26}` and `{17, 43, 108, 54, 27, 68, 34}`. -/
theorem remark_5_1_supercritical :
    (∀ a : ℕ, 5 ≤ a → Real.logb (a : ℝ) 2 < 1 / 2 ∧
      Real.logb (a : ℝ) 2 / (1 - Real.logb (a : ℝ) 2) < 1) ∧
    (T_five^[7] 13 = 13 ∧ T_five^[7] 17 = 17 ∧
      T_five 13 = 33 ∧ T_five 33 = 83 ∧ T_five 83 = 208 ∧ T_five 208 = 104 ∧
      T_five 104 = 52 ∧ T_five 52 = 26 ∧ T_five 26 = 13 ∧
      T_five 17 = 43 ∧ T_five 43 = 108 ∧ T_five 108 = 54 ∧ T_five 54 = 27 ∧
      T_five 27 = 68 ∧ T_five 68 = 34 ∧ T_five 34 = 17) := by
  constructor
  · intro a ha
    have haR : (5 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have ha_gt1 : (1 : ℝ) < (a : ℝ) := by linarith
    have hla : 0 < Real.log (a : ℝ) := Real.log_pos ha_gt1
    have hlt : Real.logb (a : ℝ) 2 < 1 / 2 := by
      unfold Real.logb
      rw [div_lt_iff₀ hla]
      have h4lt : (2 : ℝ) ^ (2 : ℕ) < (a : ℝ) := by norm_num; linarith
      have hl := Real.log_lt_log (by positivity) h4lt
      rw [Real.log_pow] at hl; norm_num at hl; linarith
    have h1m : 0 < 1 - Real.logb (a : ℝ) 2 := by linarith
    exact ⟨hlt, (div_lt_one h1m).mpr (by linarith)⟩
  · decide

end Paper2Formalization
