import CollatzResearch.Core
import CollatzResearch.Bernstein
import CollatzResearch.DualCharSeries
import CollatzResearch.CartierMahler
import CollatzResearch.DualCharEventuallyPeriodicCollapse
import CollatzResearch.WittMod9AndAdjointCartierRigidity
import CollatzResearch.StewartSparsityRepulsionAndOrbitMinimumInEK

/-!
# Module 64: `LMinus` Bifurcations & Non-Eventually-Periodic Quasi-Periodic Collapse

Pure `Init` Lean 4 formalization (`leanprover/lean4:v4.14.0`, zero Mathlib, zero `sorryAx`,
zero custom axioms, zero `native_decide`, zero large enumeration) of:
1. **`S3-A1.1` (`LMinus_live_fixed_points_P5_and_P17`)**: Twin `3n-1` adjoint Cartier operator
   `LMinus` and its two live nonzero idempotent finite-support fixed points `P5Seq` (`{5,7,10}`)
   and `P17Seq` (`{17,25,37,55,82,41,61,91,136,68,34}`).
2. **`S3-A1.2-rev` (`LPlus_vs_LMinus_support_boundary_bifurcation`)**: Exact lower & upper
   support boundary bifurcation (`LPlus`: `27 ≤ xmin ∧ xmin % 4 = 3 ∧ xmin % 3 ≠ 0 ∧ 5 ≤ hw ∧ xmax % 6 = 2`
   vs `LMinus`: `5 ≤ xmin ∧ xmin % 4 = 1 ∧ xmin % 3 ≠ 0 ∧ xmax % 6 = 4`).
3. **`S3-A1.3` (`LPlus_vs_LMinus_moment_poly_mod4_mod9_bifurcation`)**: Exact moment sign-flip,
   polynomial `z = -1` / mod-4 parity (`P17Seq` separation), mod-3 residue mass inversion, and
   mod-9 dead-channel switch between `LPlus` and `LMinus` for arbitrary finite-support fixed points.
4. **`S3-A2.1` (`coupled_quasiPeriodic_background_collapse` & `coupled_quasiPeriodic_zeroDensity_collapse`)**:
   Collapse of coupled Collatz solutions that are quasi-periodic off an arbitrary `< 1/(16P)`-density
   or zero-density `2-3`-escapable defect set.
5. **`S3-A2.2` (`lacunary_pow2_strictly_non_eventually_periodic_and_collapses`)**:
   Strict non-eventually-periodic witness `gLac` (`∑ z^{2^k}`), `HasNaturalDensityZero EPow2`,
   `Has23Escape 1 EPow2`, and quasi-periodic collapse specializations to `FPS2.CollatzEq`,
   `FPS3.CollatzDiffEq`, `FPSZ.Char0CollatzEq`, and `CartierMahler.IsFixedShift`.
-/

namespace CollatzResearch

/-! ## Part A1.1: `LMinus`, Live Fixed Points `P5Seq` and `P17Seq` -/

/-- Twin `3n - 1` adjoint Cartier transfer operator `L_-` on sequences `Nat → Nat`. -/
def LMinus (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | y + 1 =>
    let y1 := y + 1
    a (2 * y1) + (if y1 % 3 = 1 then a (2 * (y1 / 3) + 1) else 0)

/-- Live `3n - 1` cycle indicator `P5Seq` on `{5, 7, 10}`. -/
def P5Seq (n : Nat) : Nat :=
  if n = 5 ∨ n = 7 ∨ n = 10 then 1 else 0

/-- Live `3n - 1` cycle indicator `P17Seq` on the 11-element cycle `{17, ..., 136}`. -/
def P17Seq (n : Nat) : Nat :=
  if n = 17 ∨ n = 25 ∨ n = 37 ∨ n = 55 ∨ n = 82 ∨ n = 41 ∨
     n = 61 ∨ n = 91 ∨ n = 136 ∨ n = 68 ∨ n = 34 then 1 else 0

private theorem LMinus_P5Seq_fixed : ∀ y : Nat, LMinus P5Seq y = P5Seq y := by
  intro y
  cases y with
  | zero => rfl
  | succ y' =>
    change P5Seq (2 * (y' + 1)) +
      (if (y' + 1) % 3 = 1 then P5Seq (2 * ((y' + 1) / 3) + 1) else 0) = P5Seq (y' + 1)
    dsimp only [P5Seq]
    by_cases h5 : y' + 1 = 5
    · rw [h5]; decide
    · by_cases h7 : y' + 1 = 7
      · rw [h7]; decide
      · by_cases h10 : y' + 1 = 10
        · rw [h10]; decide
        · have he : (if 2 * (y' + 1) = 5 ∨ 2 * (y' + 1) = 7 ∨ 2 * (y' + 1) = 10 then 1 else 0) = 0 :=
            if_neg (by omega)
          have ho : (if (y' + 1) % 3 = 1 then
              if 2 * ((y' + 1) / 3) + 1 = 5 ∨ 2 * ((y' + 1) / 3) + 1 = 7 ∨
                 2 * ((y' + 1) / 3) + 1 = 10 then 1 else 0 else 0) = 0 := by
            by_cases hm : (y' + 1) % 3 = 1
            · rw [if_pos hm, if_neg (by omega)]
            · rw [if_neg hm]
          have hr : (if y' + 1 = 5 ∨ y' + 1 = 7 ∨ y' + 1 = 10 then 1 else 0) = 0 :=
            if_neg (by omega)
          rw [he, ho, hr]

private theorem LMinus_P17Seq_fixed : ∀ y : Nat, LMinus P17Seq y = P17Seq y := by
  intro y
  cases y with
  | zero => rfl
  | succ y' =>
    change P17Seq (2 * (y' + 1)) +
      (if (y' + 1) % 3 = 1 then P17Seq (2 * ((y' + 1) / 3) + 1) else 0) = P17Seq (y' + 1)
    dsimp only [P17Seq]
    by_cases h17 : y' + 1 = 17
    · rw [h17]; decide
    · by_cases h25 : y' + 1 = 25
      · rw [h25]; decide
      · by_cases h37 : y' + 1 = 37
        · rw [h37]; decide
        · by_cases h55 : y' + 1 = 55
          · rw [h55]; decide
          · by_cases h82 : y' + 1 = 82
            · rw [h82]; decide
            · by_cases h41 : y' + 1 = 41
              · rw [h41]; decide
              · by_cases h61 : y' + 1 = 61
                · rw [h61]; decide
                · by_cases h91 : y' + 1 = 91
                  · rw [h91]; decide
                  · by_cases h136 : y' + 1 = 136
                    · rw [h136]; decide
                    · by_cases h68 : y' + 1 = 68
                      · rw [h68]; decide
                      · by_cases h34 : y' + 1 = 34
                        · rw [h34]; decide
                        · have he : (if 2 * (y' + 1) = 17 ∨ 2 * (y' + 1) = 25 ∨ 2 * (y' + 1) = 37 ∨
                              2 * (y' + 1) = 55 ∨ 2 * (y' + 1) = 82 ∨ 2 * (y' + 1) = 41 ∨ 2 * (y' + 1) = 61 ∨
                              2 * (y' + 1) = 91 ∨ 2 * (y' + 1) = 136 ∨ 2 * (y' + 1) = 68 ∨
                              2 * (y' + 1) = 34 then 1 else 0) = 0 := if_neg (by omega)
                          have ho : (if (y' + 1) % 3 = 1 then
                              if 2 * ((y' + 1) / 3) + 1 = 17 ∨ 2 * ((y' + 1) / 3) + 1 = 25 ∨
                                 2 * ((y' + 1) / 3) + 1 = 37 ∨ 2 * ((y' + 1) / 3) + 1 = 55 ∨
                                 2 * ((y' + 1) / 3) + 1 = 82 ∨ 2 * ((y' + 1) / 3) + 1 = 41 ∨
                                 2 * ((y' + 1) / 3) + 1 = 61 ∨ 2 * ((y' + 1) / 3) + 1 = 91 ∨
                                 2 * ((y' + 1) / 3) + 1 = 136 ∨ 2 * ((y' + 1) / 3) + 1 = 68 ∨
                                 2 * ((y' + 1) / 3) + 1 = 34 then 1 else 0 else 0) = 0 := by
                            by_cases hm : (y' + 1) % 3 = 1
                            · rw [if_pos hm, if_neg (by omega)]
                            · rw [if_neg hm]
                          have hr : (if y' + 1 = 17 ∨ y' + 1 = 25 ∨ y' + 1 = 37 ∨ y' + 1 = 55 ∨
                              y' + 1 = 82 ∨ y' + 1 = 41 ∨ y' + 1 = 61 ∨ y' + 1 = 91 ∨
                              y' + 1 = 136 ∨ y' + 1 = 68 ∨ y' + 1 = 34 then 1 else 0) = 0 := if_neg (by omega)
                          rw [he, ho, hr]

/-- **`S3-A1.1`**: Both `P5Seq` and `P17Seq` are nonzero idempotent finite-support fixed points of `LMinus`. -/
theorem LMinus_live_fixed_points_P5_and_P17 :
    (P5Seq 0 = 0 ∧ P5Seq 1 = 0 ∧ P5Seq 2 = 0 ∧
      (∀ n : Nat, P5Seq n = 0 ∨ P5Seq n = 1) ∧
      (∀ n : Nat, 10 < n → P5Seq n = 0) ∧
      (∀ y : Nat, LMinus P5Seq y = P5Seq y)) ∧
    (P17Seq 0 = 0 ∧ P17Seq 1 = 0 ∧ P17Seq 2 = 0 ∧
      (∀ n : Nat, P17Seq n = 0 ∨ P17Seq n = 1) ∧
      (∀ n : Nat, 136 < n → P17Seq n = 0) ∧
      (∀ y : Nat, LMinus P17Seq y = P17Seq y)) := by
  refine ⟨⟨rfl, rfl, rfl, ?_, ?_, LMinus_P5Seq_fixed⟩,
          ⟨rfl, rfl, rfl, ?_, ?_, LMinus_P17Seq_fixed⟩⟩
  · intro n; dsimp only [P5Seq]; split <;> simp
  · intro n hn; dsimp only [P5Seq]; rw [if_neg (by omega)]
  · intro n; dsimp only [P17Seq]; split <;> simp
  · intro n hn; dsimp only [P17Seq]; rw [if_neg (by omega)]

/-! ## Part A1.2-rev: `LPlus` vs `LMinus` Support Boundary Bifurcation -/

private theorem pow2_gt_self_m64 (t : Nat) : t < 2 ^ t := by
  induction t with
  | zero => decide
  | succ t ih =>
    have hp : 1 ≤ 2 ^ t := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]; omega

private theorem LMinus_finite_support_C3_zero (a : Nat → Nat)
    (ha0 : a 0 = 0) (hsupp : ∃ N : Nat, ∀ n : Nat, N < n → a n = 0)
    (hfix : ∀ y : Nat, LMinus a y = a y) :
    ∀ m : Nat, a (3 * m) = 0 := by
  intro m
  by_cases hm0 : m = 0
  · subst hm0; simpa using ha0
  · obtain ⟨N, hN⟩ := hsupp
    have hshift : ∀ t : Nat, a (3 * m) = a (2 ^ t * (3 * m)) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [ih]
        have hpos : 1 ≤ 2 ^ t * (3 * m) := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
        let y := 2 ^ t * (3 * m)
        have hy_eq : y = (y - 1) + 1 := by omega
        have hL := hfix y
        have hmod3 : y % 3 ≠ 1 := by
          have hy3 : y = 3 * (2 ^ t * m) := by dsimp only [y]; ac_rfl
          rw [hy3]; omega
        have hL_eval : LMinus a y = a (2 * y) := by
          conv => lhs; rw [hy_eq]
          simp only [LMinus]
          rw [← hy_eq, if_neg hmod3, Nat.add_zero]
        rw [hL_eval] at hL
        have h2y : 2 ^ (t + 1) * (3 * m) = 2 * y := by
          dsimp only [y]; rw [Nat.pow_succ]; ac_rfl
        rw [h2y, hL]
    rw [hshift (N + 1)]
    apply hN
    have hlt := pow2_gt_self_m64 (N + 1)
    have hmul : 2 ^ (N + 1) ≤ 2 ^ (N + 1) * (3 * m) := Nat.le_mul_of_pos_right _ (by omega)
    omega

private theorem min_pos_witness_idem_m64 (a : Nat → Nat)
    (hidem : ∀ n : Nat, a n = 0 ∨ a n = 1) :
    ∀ n₀ : Nat, 1 ≤ n₀ → a n₀ = 1 →
      ∃ xmin : Nat, 1 ≤ xmin ∧ a xmin = 1 ∧ (∀ j : Nat, 1 ≤ j → j < xmin → a j = 0) := by
  intro n₀
  induction n₀ using Nat.strongRecOn with
  | _ n₀ ih =>
    intro hn₀ ha_n₀
    by_cases hmin : ∀ j : Nat, 1 ≤ j → j < n₀ → a j = 0
    · exact ⟨n₀, hn₀, ha_n₀, hmin⟩
    · have hex : ∃ j : Nat, 1 ≤ j ∧ j < n₀ ∧ a j = 1 := by
        apply Classical.byContradiction
        intro hno
        apply hmin
        intro j hj1 hj2
        rcases hidem j with h0 | h1
        · exact h0
        · exfalso; exact hno ⟨j, hj1, hj2, h1⟩
      rcases hex with ⟨j, hj1, hj2, hj_eq⟩
      exact ih j hj2 hj1 hj_eq

private theorem max_pos_witness_idem_m64 (a : Nat → Nat)
    (hidem : ∀ n : Nat, a n = 0 ∨ a n = 1)
    (N : Nat) (hN : ∀ n : Nat, N < n → a n = 0)
    (hnz : ∃ n₀ : Nat, 1 ≤ n₀ ∧ a n₀ = 1) :
    ∃ xmax : Nat, 1 ≤ xmax ∧ a xmax = 1 ∧ (∀ j : Nat, xmax < j → a j = 0) := by
  have hex_below : ∀ K : Nat, (∃ n₀ : Nat, 1 ≤ n₀ ∧ n₀ ≤ K ∧ a n₀ = 1) →
      (∀ j : Nat, K < j → a j = 0) →
      ∃ xmax : Nat, 1 ≤ xmax ∧ a xmax = 1 ∧ (∀ j : Nat, xmax < j → a j = 0) := by
    intro K
    induction K with
    | zero =>
      rintro ⟨n₀, hn₀, hle, _⟩ _
      omega
    | succ K ih =>
      rintro ⟨n₀, hn₀, hle, ha0⟩ habove
      by_cases htop : a (K + 1) = 1
      · exact ⟨K + 1, by omega, htop, habove⟩
      · have hK1_zero : a (K + 1) = 0 := by
          rcases hidem (K + 1) with h0 | h1
          · exact h0
          · contradiction
        have hle_K : n₀ ≤ K := by
          by_cases heq : n₀ = K + 1
          · subst heq; omega
          · omega
        apply ih ⟨n₀, hn₀, hle_K, ha0⟩
        intro j hj
        by_cases heq : j = K + 1
        · subst heq; exact hK1_zero
        · exact habove j (by omega)
  rcases hnz with ⟨n₀, hn₀, ha0⟩
  have hle_N : n₀ ≤ N := by
    rcases Nat.lt_or_ge N n₀ with hgt | hle
    · have := hN n₀ hgt; omega
    · exact hle
  exact hex_below N ⟨n₀, hn₀, hle_N, ha0⟩ hN

private theorem LPlus_forward_idem_m64 (a : Nat → Nat)
    (hidem : ∀ n : Nat, a n = 0 ∨ a n = 1)
    (hfix : ∀ y : Nat, LPlus a y = a y) :
    ∀ x : Nat, 1 ≤ x → a x = 1 → a (T x) = 1 := by
  intro x hx hax
  have hTx_pos : 1 ≤ T x := T_pos hx
  have hL := hfix (T x)
  have hTx_eq : T x = (T x - 1) + 1 := by omega
  have hge1 : 1 ≤ LPlus a (T x) := by
    by_cases hev : x % 2 = 0
    · have hTx_val : T x = x / 2 := by unfold T; simp [hev]
      have h2T : 2 * T x = x := by omega
      conv => rhs; rw [hTx_eq]
      simp only [LPlus]
      rw [← hTx_eq, h2T, hax]; omega
    · have hodd : x % 2 = 1 := by omega
      let m := x / 2
      have hx_val : x = 2 * m + 1 := by omega
      have hTx_val : T x = 3 * m + 2 := by unfold T; simp [hev]; omega
      have hmod3 : T x % 3 = 2 := by omega
      have hdiv3 : 2 * (T x / 3) + 1 = x := by omega
      conv => rhs; rw [hTx_eq]
      simp only [LPlus]
      rw [← hTx_eq, if_pos hmod3, hdiv3, hax]; omega
  rcases hidem (T x) with h0 | h1
  · omega
  · exact h1

private theorem LMinus_forward_idem_m64 (a : Nat → Nat)
    (hidem : ∀ n : Nat, a n = 0 ∨ a n = 1)
    (hfix : ∀ y : Nat, LMinus a y = a y) :
    ∀ x : Nat, 1 ≤ x → a x = 1 → a (TMinus x) = 1 := by
  intro x hx hax
  have hTm_pos : 1 ≤ TMinus x := by
    unfold TMinus
    by_cases hev : x % 2 = 0 <;> simp [hev] <;> omega
  have hL := hfix (TMinus x)
  have hTm_eq : TMinus x = (TMinus x - 1) + 1 := by omega
  have hge1 : 1 ≤ LMinus a (TMinus x) := by
    by_cases hev : x % 2 = 0
    · have hTm_val : TMinus x = x / 2 := by unfold TMinus; simp [hev]
      have h2T : 2 * TMinus x = x := by omega
      conv => rhs; rw [hTm_eq]
      simp only [LMinus]
      rw [← hTm_eq, h2T, hax]; omega
    · have hodd : x % 2 = 1 := by omega
      let m := x / 2
      have hx_val : x = 2 * m + 1 := by omega
      have hTm_val : TMinus x = 3 * m + 1 := by unfold TMinus; simp [hev]; omega
      have hmod3 : TMinus x % 3 = 1 := by omega
      have hdiv3 : 2 * (TMinus x / 3) + 1 = x := by omega
      conv => rhs; rw [hTm_eq]
      simp only [LMinus]
      rw [← hTm_eq, if_pos hmod3, hdiv3, hax]; omega
  rcases hidem (TMinus x) with h0 | h1
  · omega
  · exact h1

/-- **`S3-A1.2-rev`**: Exact lower & upper support boundary bifurcation between `LPlus` and `LMinus`
    for nonzero idempotent finite-support fixed points (`xmin % 4 = 3, xmin % 3 ≠ 0, xmax % 6 = 2`
    vs `xmin % 4 = 1, xmin % 3 ≠ 0, xmax % 6 = 4`). -/
theorem LPlus_vs_LMinus_support_boundary_bifurcation (a : Nat → Nat)
    (ha0 : a 0 = 0) (ha1 : a 1 = 0) (ha2 : a 2 = 0)
    (hidem : ∀ n : Nat, a n = 0 ∨ a n = 1)
    (hsupp : ∃ N : Nat, ∀ n : Nat, N < n → a n = 0)
    (hnz : ∃ n₀ : Nat, 1 ≤ n₀ ∧ a n₀ = 1) :
    ((∀ y : Nat, LPlus a y = a y) →
      ∃ xmin xmax : Nat,
        a xmin = 1 ∧ (∀ j, 1 ≤ j → j < xmin → a j = 0) ∧
        a xmax = 1 ∧ (∀ j, xmax < j → a j = 0) ∧
        27 ≤ xmin ∧ xmin % 4 = 3 ∧ xmin % 3 ≠ 0 ∧ 5 ≤ hammingWeight xmin ∧ xmax % 6 = 2) ∧
    ((∀ y : Nat, LMinus a y = a y) →
      ∃ xmin xmax : Nat,
        a xmin = 1 ∧ (∀ j, 1 ≤ j → j < xmin → a j = 0) ∧
        a xmax = 1 ∧ (∀ j, xmax < j → a j = 0) ∧
        5 ≤ xmin ∧ xmin % 4 = 1 ∧ xmin % 3 ≠ 0 ∧ xmax % 6 = 4) := by
  rcases hsupp with ⟨N, hN⟩
  obtain ⟨xmax, hxmax_pos, haxmax, hxmax_max⟩ :=
    max_pos_witness_idem_m64 a hidem N hN hnz
  constructor
  · intro hfix
    obtain ⟨xmin, haxmin, hxmin_min, h27, hmod4, hhw, hC3⟩ :=
      LPlus_nonzero_idempotent_rigidity a ha0 ha1 ha2 hidem ⟨N, hN⟩ hfix hnz
    have hxmin_n3 : xmin % 3 ≠ 0 := by
      intro hm
      have hmul : xmin = 3 * (xmin / 3) := by omega
      have h0 := hC3 (xmin / 3)
      rw [← hmul] at h0
      omega
    have hxmax_ge27 : 27 ≤ xmax := by
      rcases Nat.lt_or_ge xmax xmin with hbad | hok
      · exfalso
        have := hxmax_max xmin hbad
        omega
      · omega
    have hxmax_even : xmax % 2 = 0 := by
      by_cases hev : xmax % 2 = 0
      · exact hev
      · exfalso
        have hodd : xmax % 2 = 1 := by omega
        let m := xmax / 2
        have hm_pos : 1 ≤ m := by omega
        have hTx_eq : T xmax = 3 * m + 2 := by unfold T; simp [hev]; omega
        have hTx_gt : xmax < T xmax := by omega
        have hax_T := LPlus_forward_idem_m64 a hidem hfix xmax hxmax_pos haxmax
        have h0 := hxmax_max (T xmax) hTx_gt
        omega
    have hxmax_mod3 : xmax % 3 = 2 := by
      have hL := hfix xmax
      have hx_eq : xmax = (xmax - 1) + 1 := by omega
      have h2x0 : a (2 * xmax) = 0 := hxmax_max (2 * xmax) (by omega)
      by_cases hm3 : xmax % 3 = 2
      · exact hm3
      · exfalso
        have hL_eval : LPlus a xmax = a (2 * xmax) := by
          conv => lhs; rw [hx_eq]
          simp only [LPlus]
          rw [← hx_eq, if_neg hm3, Nat.add_zero]
        omega
    have hxmax_mod6 : xmax % 6 = 2 := by omega
    exact ⟨xmin, xmax, haxmin, hxmin_min, haxmax, hxmax_max, h27, hmod4, hxmin_n3, hhw, hxmax_mod6⟩
  · intro hfix
    have hC3 := LMinus_finite_support_C3_zero a ha0 ⟨N, hN⟩ hfix
    rcases hnz with ⟨n₀, hn₀, ha_n₀⟩
    obtain ⟨xmin, hxmin_pos, haxmin, hxmin_min⟩ :=
      min_pos_witness_idem_m64 a hidem n₀ hn₀ ha_n₀
    have hxmin_ge3 : 3 ≤ xmin := by
      by_cases h1 : xmin = 1
      · subst h1; omega
      · by_cases h2 : xmin = 2
        · subst h2; omega
        · omega
    have hxmin_n3 : xmin % 3 ≠ 0 := by
      intro hm
      have hmul : xmin = 3 * (xmin / 3) := by omega
      have h0 := hC3 (xmin / 3)
      rw [← hmul] at h0
      omega
    have hxmin_ge4 : 4 ≤ xmin := by omega
    have hxmin_odd : xmin % 2 = 1 := by
      by_cases hev : xmin % 2 = 0
      · exfalso
        have hTm_val : TMinus xmin = xmin / 2 := by unfold TMinus; simp [hev]
        have h1 : 1 ≤ TMinus xmin := by omega
        have hlt : TMinus xmin < xmin := by omega
        have hax_T := LMinus_forward_idem_m64 a hidem hfix xmin hxmin_pos haxmin
        have h0 := hxmin_min (TMinus xmin) h1 hlt
        omega
      · omega
    have hxmin_mod4 : xmin % 4 = 1 := by
      by_cases hm1 : xmin % 4 = 1
      · exact hm1
      · exfalso
        have hm3 : xmin % 4 = 3 := by omega
        let t := xmin / 4
        have ht_pos : 1 ≤ t := by omega
        have hx_eq : xmin = 4 * t + 3 := by omega
        have hT1 : TMinus xmin = 6 * t + 4 := by
          unfold TMinus; simp [show xmin % 2 ≠ 0 by omega]; omega
        have hT1_ax : a (6 * t + 4) = 1 := by
          rw [← hT1]
          exact LMinus_forward_idem_m64 a hidem hfix xmin hxmin_pos haxmin
        have hT2 : TMinus (6 * t + 4) = 3 * t + 2 := by
          unfold TMinus; simp [show (6 * t + 4) % 2 = 0 by omega]; omega
        have hT2_ax : a (3 * t + 2) = 1 := by
          rw [← hT2]
          exact LMinus_forward_idem_m64 a hidem hfix (6 * t + 4) (by omega) hT1_ax
        have h0 := hxmin_min (3 * t + 2) (by omega) (by omega)
        omega
    have hxmin_ge5 : 5 ≤ xmin := by omega
    have hxmax_ge5 : 5 ≤ xmax := by
      rcases Nat.lt_or_ge xmax xmin with hbad | hok
      · exfalso; have := hxmax_max xmin hbad; omega
      · omega
    have hxmax_even : xmax % 2 = 0 := by
      by_cases hev : xmax % 2 = 0
      · exact hev
      · exfalso
        have hodd : xmax % 2 = 1 := by omega
        let m := xmax / 2
        have hm_pos : 1 ≤ m := by omega
        have hTm_eq : TMinus xmax = 3 * m + 1 := by unfold TMinus; simp [hev]; omega
        have hTm_gt : xmax < TMinus xmax := by omega
        have hax_T := LMinus_forward_idem_m64 a hidem hfix xmax hxmax_pos haxmax
        have h0 := hxmax_max (TMinus xmax) hTm_gt
        omega
    have hxmax_mod3 : xmax % 3 = 1 := by
      have hL := hfix xmax
      have hx_eq : xmax = (xmax - 1) + 1 := by omega
      have h2x0 : a (2 * xmax) = 0 := hxmax_max (2 * xmax) (by omega)
      by_cases hm3 : xmax % 3 = 1
      · exact hm3
      · exfalso
        have hL_eval : LMinus a xmax = a (2 * xmax) := by
          conv => lhs; rw [hx_eq]
          simp only [LMinus]
          rw [← hx_eq, if_neg hm3, Nat.add_zero]
        omega
    have hxmax_mod6 : xmax % 6 = 4 := by omega
    exact ⟨xmin, xmax, haxmin, hxmin_min, haxmax, hxmax_max, hxmin_ge5, hxmin_mod4, hxmin_n3, hxmax_mod6⟩

/-! ## Part A1.3: Non-Tautological Moment, Polynomial (`z = -1`), Mod-3, Mod-4 & Mod-9 Bifurcation -/

/-- Sum `∑_{n=1}^N f n`. -/
def sum1To (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => sum1To f N + f (N + 1)

/-- Integer sum `∑_{n=1}^N f n`. -/
def sum1ToZ (f : Nat → Int) : Nat → Int
  | 0 => 0
  | N + 1 => sum1ToZ f N + f (N + 1)

def evenMass (a : Nat → Nat) (N : Nat) : Nat :=
  sum1To (fun n => if n % 2 = 0 then a n else 0) N

def oddMass (a : Nat → Nat) (N : Nat) : Nat :=
  sum1To (fun n => if n % 2 = 1 then a n else 0) N

def evenSum1 (a : Nat → Nat) (N : Nat) : Nat :=
  sum1To (fun n => if n % 2 = 0 then n * a n else 0) N

def oddSum1 (a : Nat → Nat) (N : Nat) : Nat :=
  sum1To (fun n => if n % 2 = 1 then n * a n else 0) N

def evenSum2 (a : Nat → Nat) (N : Nat) : Nat :=
  sum1To (fun n => if n % 2 = 0 then n * n * a n else 0) N

def oddSum2 (a : Nat → Nat) (N : Nat) : Nat :=
  sum1To (fun n => if n % 2 = 1 then n * n * a n else 0) N

def resMass (r M : Nat) (a : Nat → Nat) (N : Nat) : Nat :=
  sum1To (fun n => if n % M = r then a n else 0) N

def evenResMass (r M : Nat) (a : Nat → Nat) (N : Nat) : Nat :=
  sum1To (fun n => if n % 2 = 0 ∧ n % M = r then a n else 0) N

def oddResMass (r M : Nat) (a : Nat → Nat) (N : Nat) : Nat :=
  sum1To (fun n => if n % 2 = 1 ∧ n % M = r then a n else 0) N

def polyEvalZ (a : Nat → Nat) (N : Nat) (z : Int) : Int :=
  sum1ToZ (fun n => (a n : Int) * z ^ n) N

private theorem sum1To_congr {f g : Nat → Nat} (N : Nat)
    (hfg : ∀ n : Nat, 1 ≤ n → n ≤ N → f n = g n) :
    sum1To f N = sum1To g N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [sum1To]
    rw [ih (fun n hn1 hn2 => hfg n hn1 (by omega)), hfg (N + 1) (by omega) (by omega)]

private theorem sum1To_add (f g : Nat → Nat) (N : Nat) :
    sum1To (fun n => f n + g n) N = sum1To f N + sum1To g N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [sum1To, ih]; omega

private theorem sum1To_mul_left (c : Nat) (f : Nat → Nat) (N : Nat) :
    c * sum1To f N = sum1To (fun n => c * f n) N := by
  induction N with
  | zero => simp [sum1To]
  | succ N ih =>
    simp only [sum1To, Nat.mul_add, ih]

private theorem sum1To_zero_fn (N : Nat) : sum1To (fun _ => 0) N = 0 := by
  induction N with
  | zero => rfl
  | succ N ih => simp [sum1To, ih]

private theorem sum1To_ge_const {f : Nat → Nat} {N M : Nat} (hNM : N ≤ M)
    (hz : ∀ n : Nat, N < n → f n = 0) :
    sum1To f M = sum1To f N := by
  induction M with
  | zero =>
    have : N = 0 := by omega
    subst this; rfl
  | succ M ih =>
    rcases Nat.eq_or_lt_of_le hNM with rfl | hlt
    · rfl
    · simp only [sum1To, ih (by omega), hz (M + 1) (by omega), Nat.add_zero]

private theorem sum1To_range_zero {f : Nat → Nat} {a b : Nat} (hab : a ≤ b)
    (hz : ∀ n : Nat, a < n → n ≤ b → f n = 0) :
    sum1To f b = sum1To f a := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with heq | hlt
    · subst heq; rfl
    · simp only [sum1To, ih (by omega) (fun n h1 h2 => hz n h1 (by omega)),
                 hz (b + 1) (by omega) (by omega), Nat.add_zero]

private theorem sum1To_even_reindex (w a : Nat → Nat) (K : Nat) :
    sum1To (fun y => w y * a (2 * y)) K =
      sum1To (fun x => if x % 2 = 0 then w (x / 2) * a x else 0) (2 * K) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    have h2K : 2 * (K + 1) = (2 * K + 1) + 1 := by omega
    rw [h2K]
    change sum1To (fun y => w y * a (2 * y)) K + w (K + 1) * a (2 * (K + 1)) =
      sum1To (fun x => if x % 2 = 0 then w (x / 2) * a x else 0) (2 * K) +
        (if (2 * K + 1) % 2 = 0 then w ((2 * K + 1) / 2) * a (2 * K + 1) else 0) +
        (if (2 * K + 2) % 2 = 0 then w ((2 * K + 2) / 2) * a (2 * K + 2) else 0)
    rw [ih]
    have hodd : (2 * K + 1) % 2 ≠ 0 := by omega
    have heven : (2 * (K + 1)) % 2 = 0 := by omega
    have hdiv : (2 * (K + 1)) / 2 = K + 1 := by omega
    have hmul : 2 * K + 2 = 2 * (K + 1) := by omega
    rw [hmul, if_neg hodd, if_pos heven, hdiv]
    omega

private theorem sum1To_LPlus_odd_reindex (w a : Nat → Nat) (K : Nat) :
    sum1To (fun y => if y % 3 = 2 then w y * a (2 * (y / 3) + 1) else 0) (3 * K) =
      sum1To (fun m => if m % 2 = 1 then w ((3 * m + 1) / 2) * a m else 0) (2 * K) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    have h3K : 3 * (K + 1) = (3 * K + 2) + 1 := by omega
    have h2K : 2 * (K + 1) = (2 * K + 1) + 1 := by omega
    rw [h3K, h2K]
    change sum1To (fun y => if y % 3 = 2 then w y * a (2 * (y / 3) + 1) else 0) (3 * K) +
        (if (3 * K + 1) % 3 = 2 then w (3 * K + 1) * a (2 * ((3 * K + 1) / 3) + 1) else 0) +
        (if (3 * K + 2) % 3 = 2 then w (3 * K + 2) * a (2 * ((3 * K + 2) / 3) + 1) else 0) +
        (if (3 * K + 3) % 3 = 2 then w (3 * K + 3) * a (2 * ((3 * K + 3) / 3) + 1) else 0) =
      sum1To (fun m => if m % 2 = 1 then w ((3 * m + 1) / 2) * a m else 0) (2 * K) +
        (if (2 * K + 1) % 2 = 1 then w ((3 * (2 * K + 1) + 1) / 2) * a (2 * K + 1) else 0) +
        (if (2 * K + 2) % 2 = 1 then w ((3 * (2 * K + 2) + 1) / 2) * a (2 * K + 2) else 0)
    rw [ih]
    have a1 : (3 * K + 1) % 3 ≠ 2 := by omega
    have a2 : (3 * K + 2) % 3 = 2 := by omega
    have a3 : (3 * K + 3) % 3 ≠ 2 := by omega
    have a4 : 2 * ((3 * K + 2) / 3) + 1 = 2 * K + 1 := by omega
    have b1 : (2 * K + 1) % 2 = 1 := by omega
    have b2 : (2 * K + 2) % 2 ≠ 1 := by omega
    have b3 : (3 * (2 * K + 1) + 1) / 2 = 3 * K + 2 := by omega
    simp only [a1, a2, a3, a4, b1, b2, b3, ite_false, ite_true, Nat.add_zero]

private theorem sum1To_LMinus_odd_reindex (w a : Nat → Nat) (K : Nat) :
    sum1To (fun y => if y % 3 = 1 then w y * a (2 * (y / 3) + 1) else 0) (3 * K) =
      sum1To (fun m => if m % 2 = 1 then w ((3 * m - 1) / 2) * a m else 0) (2 * K) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    have h3K : 3 * (K + 1) = (3 * K + 2) + 1 := by omega
    have h2K : 2 * (K + 1) = (2 * K + 1) + 1 := by omega
    rw [h3K, h2K]
    change sum1To (fun y => if y % 3 = 1 then w y * a (2 * (y / 3) + 1) else 0) (3 * K) +
        (if (3 * K + 1) % 3 = 1 then w (3 * K + 1) * a (2 * ((3 * K + 1) / 3) + 1) else 0) +
        (if (3 * K + 2) % 3 = 1 then w (3 * K + 2) * a (2 * ((3 * K + 2) / 3) + 1) else 0) +
        (if (3 * K + 3) % 3 = 1 then w (3 * K + 3) * a (2 * ((3 * K + 3) / 3) + 1) else 0) =
      sum1To (fun m => if m % 2 = 1 then w ((3 * m - 1) / 2) * a m else 0) (2 * K) +
        (if (2 * K + 1) % 2 = 1 then w ((3 * (2 * K + 1) - 1) / 2) * a (2 * K + 1) else 0) +
        (if (2 * K + 2) % 2 = 1 then w ((3 * (2 * K + 2) - 1) / 2) * a (2 * K + 2) else 0)
    rw [ih]
    have a1 : (3 * K + 1) % 3 = 1 := by omega
    have a2 : (3 * K + 2) % 3 ≠ 1 := by omega
    have a3 : (3 * K + 3) % 3 ≠ 1 := by omega
    have a4 : 2 * ((3 * K + 1) / 3) + 1 = 2 * K + 1 := by omega
    have b1 : (2 * K + 1) % 2 = 1 := by omega
    have b2 : (2 * K + 2) % 2 ≠ 1 := by omega
    have b3 : (3 * (2 * K + 1) - 1) / 2 = 3 * K + 1 := by omega
    simp only [a1, a2, a3, a4, b1, b2, b3, ite_false, ite_true, Nat.add_zero]

private theorem LPlus_sum1To_master (a : Nat → Nat) {N : Nat}
    (hsupp : ∀ n : Nat, N < n → a n = 0) (hfix : ∀ y : Nat, LPlus a y = a y)
    (w : Nat → Nat) :
    sum1To (fun y => w y * a y) N =
      sum1To (fun x => if x % 2 = 0 then w (x / 2) * a x else 0) N +
      sum1To (fun m => if m % 2 = 1 then w ((3 * m + 1) / 2) * a m else 0) N := by
  have hL_eq : sum1To (fun y => w y * a y) N =
      sum1To (fun y => w y * a (2 * y)) N +
      sum1To (fun y => if y % 3 = 2 then w y * a (2 * (y / 3) + 1) else 0) N := by
    rw [← sum1To_add]
    apply sum1To_congr
    intro y hy1 hyN
    have hy_eq : y = (y - 1) + 1 := by omega
    have hLy := hfix y
    conv at hLy => lhs; rw [hy_eq]; simp only [LPlus]
    rw [← hy_eq] at hLy
    rw [← hLy, Nat.mul_add]
    by_cases hm3 : y % 3 = 2 <;> simp [hm3]
  have hev : sum1To (fun y => w y * a (2 * y)) N =
      sum1To (fun x => if x % 2 = 0 then w (x / 2) * a x else 0) N := by
    rw [sum1To_even_reindex]
    exact sum1To_ge_const (by omega : N ≤ 2 * N) (fun x hx => by
      by_cases h2 : x % 2 = 0 <;> simp [h2, hsupp x hx])
  have hodd : sum1To (fun y => if y % 3 = 2 then w y * a (2 * (y / 3) + 1) else 0) N =
      sum1To (fun m => if m % 2 = 1 then w ((3 * m + 1) / 2) * a m else 0) N := by
    have h1 : sum1To (fun y => if y % 3 = 2 then w y * a (2 * (y / 3) + 1) else 0) (3 * N) =
        sum1To (fun y => if y % 3 = 2 then w y * a (2 * (y / 3) + 1) else 0) N :=
      sum1To_ge_const (by omega : N ≤ 3 * N) (fun y hy => by
        by_cases hm : y % 3 = 2
        · have hy_pos : 1 ≤ y := by omega
          have hy_eq : y = (y - 1) + 1 := by omega
          have hLy := hfix y
          conv at hLy => lhs; rw [hy_eq]; simp only [LPlus]
          rw [← hy_eq, if_pos hm] at hLy
          have ha0 : a y = 0 := hsupp y hy
          have hsub : a (2 * (y / 3) + 1) = 0 := by omega
          simp [hm, hsub]
        · simp [hm])
    have h2 : sum1To (fun m => if m % 2 = 1 then w ((3 * m + 1) / 2) * a m else 0) (2 * N) =
        sum1To (fun m => if m % 2 = 1 then w ((3 * m + 1) / 2) * a m else 0) N :=
      sum1To_ge_const (by omega : N ≤ 2 * N) (fun m hm => by
        by_cases h2 : m % 2 = 1 <;> simp [h2, hsupp m hm])
    rw [← h1, sum1To_LPlus_odd_reindex, h2]
  rw [hL_eq, hev, hodd]

private theorem LMinus_sum1To_master (a : Nat → Nat) {N : Nat}
    (hsupp : ∀ n : Nat, N < n → a n = 0) (hfix : ∀ y : Nat, LMinus a y = a y)
    (w : Nat → Nat) :
    sum1To (fun y => w y * a y) N =
      sum1To (fun x => if x % 2 = 0 then w (x / 2) * a x else 0) N +
      sum1To (fun m => if m % 2 = 1 then w ((3 * m - 1) / 2) * a m else 0) N := by
  have hL_eq : sum1To (fun y => w y * a y) N =
      sum1To (fun y => w y * a (2 * y)) N +
      sum1To (fun y => if y % 3 = 1 then w y * a (2 * (y / 3) + 1) else 0) N := by
    rw [← sum1To_add]
    apply sum1To_congr
    intro y hy1 hyN
    have hy_eq : y = (y - 1) + 1 := by omega
    have hLy := hfix y
    conv at hLy => lhs; rw [hy_eq]; simp only [LMinus]
    rw [← hy_eq] at hLy
    rw [← hLy, Nat.mul_add]
    by_cases hm3 : y % 3 = 1 <;> simp [hm3]
  have hev : sum1To (fun y => w y * a (2 * y)) N =
      sum1To (fun x => if x % 2 = 0 then w (x / 2) * a x else 0) N := by
    rw [sum1To_even_reindex]
    exact sum1To_ge_const (by omega : N ≤ 2 * N) (fun x hx => by
      by_cases h2 : x % 2 = 0 <;> simp [h2, hsupp x hx])
  have hodd : sum1To (fun y => if y % 3 = 1 then w y * a (2 * (y / 3) + 1) else 0) N =
      sum1To (fun m => if m % 2 = 1 then w ((3 * m - 1) / 2) * a m else 0) N := by
    have h1 : sum1To (fun y => if y % 3 = 1 then w y * a (2 * (y / 3) + 1) else 0) (3 * N) =
        sum1To (fun y => if y % 3 = 1 then w y * a (2 * (y / 3) + 1) else 0) N :=
      sum1To_ge_const (by omega : N ≤ 3 * N) (fun y hy => by
        by_cases hm : y % 3 = 1
        · have hy_pos : 1 ≤ y := by omega
          have hy_eq : y = (y - 1) + 1 := by omega
          have hLy := hfix y
          conv at hLy => lhs; rw [hy_eq]; simp only [LMinus]
          rw [← hy_eq, if_pos hm] at hLy
          have ha0 : a y = 0 := hsupp y hy
          have hsub : a (2 * (y / 3) + 1) = 0 := by omega
          simp [hm, hsub]
        · simp [hm])
    have h2 : sum1To (fun m => if m % 2 = 1 then w ((3 * m - 1) / 2) * a m else 0) (2 * N) =
        sum1To (fun m => if m % 2 = 1 then w ((3 * m - 1) / 2) * a m else 0) N :=
      sum1To_ge_const (by omega : N ≤ 2 * N) (fun m hm => by
        by_cases h2 : m % 2 = 1 <;> simp [h2, hsupp m hm])
    rw [← h1, sum1To_LMinus_odd_reindex, h2]
  rw [hL_eq, hev, hodd]

private theorem sum1To_even_add_odd (f : Nat → Nat) (N : Nat) :
    sum1To (fun y => f y) N =
      sum1To (fun y => if y % 2 = 0 then f y else 0) N +
      sum1To (fun y => if y % 2 = 1 then f y else 0) N := by
  rw [← sum1To_add]
  apply sum1To_congr
  intro y _ _
  by_cases hev : y % 2 = 0
  · simp [hev]
  · have hodd : y % 2 = 1 := by omega
    simp [hev, hodd]

private theorem resMass_eq_even_add_odd (r M : Nat) (a : Nat → Nat) (N : Nat) :
    resMass r M a N = evenResMass r M a N + oddResMass r M a N := by
  unfold resMass evenResMass oddResMass
  rw [← sum1To_add]
  apply sum1To_congr
  intro y _ _
  by_cases hm : y % M = r <;> by_cases h2 : y % 2 = 0
  · simp [hm, h2]
  · have h1 : y % 2 = 1 := by omega
    simp [hm, h2, h1]
  · simp [hm, h2]
  · simp [hm, h2]

private theorem oddMass_eq_res4 (a : Nat → Nat) (N : Nat) :
    oddMass a N = resMass 1 4 a N + resMass 3 4 a N := by
  unfold oddMass resMass
  rw [← sum1To_add]
  apply sum1To_congr
  intro y _ _
  have hrem : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
  rcases hrem with h0 | h1 | h2 | h3
  · simp [show y % 2 ≠ 1 by omega, h0]
  · simp [show y % 2 = 1 by omega, h1]
  · simp [show y % 2 ≠ 1 by omega, h2]
  · simp [show y % 2 = 1 by omega, h3]

private theorem evenMass_eq_res4 (a : Nat → Nat) (N : Nat) :
    evenMass a N = resMass 0 4 a N + resMass 2 4 a N := by
  unfold evenMass resMass
  rw [← sum1To_add]
  apply sum1To_congr
  intro y _ _
  have hrem : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
  rcases hrem with h0 | h1 | h2 | h3
  · simp [show y % 2 = 0 by omega, h0]
  · simp [show y % 2 ≠ 0 by omega, h1]
  · simp [show y % 2 = 0 by omega, h2]
  · simp [show y % 2 ≠ 0 by omega, h3]

private theorem polyEvalZ_neg_one_eq (a : Nat → Nat) (N : Nat) :
    polyEvalZ a N (-1) = (evenMass a N : Int) - (oddMass a N : Int) := by
  unfold polyEvalZ evenMass oddMass
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [sum1ToZ, sum1To] at ih ⊢
    have hp : ((-1 : Int) ^ (N + 1)) = if (N + 1) % 2 = 0 then 1 else -1 := by
      clear ih
      induction (N + 1) with
      | zero => decide
      | succ k ihk =>
        rw [Int.pow_succ, ihk]
        by_cases hk : k % 2 = 0
        · simp [hk, show (k + 1) % 2 ≠ 0 by omega]
        · simp [hk, show (k + 1) % 2 = 0 by omega]
    by_cases hev : (N + 1) % 2 = 0
    · have hn1 : (N + 1) % 2 ≠ 1 := by omega
      rw [hp, if_pos hev, if_neg hn1, if_pos hev]
      omega
    · have hodd : (N + 1) % 2 = 1 := by omega
      rw [hp, if_neg hev, if_pos hodd, if_neg hev]
      omega

private theorem P17Seq_res4_witness :
    resMass 2 4 P17Seq 136 = 2 ∧
    resMass 3 4 P17Seq 136 = 2 ∧
    resMass 1 4 P17Seq 136 = 5 := by
  have eval_res4 : ∀ r : Nat, ∀ K : Nat,
      resMass r 4 P17Seq K =
        sum1To (fun n => if n % 4 = r ∧
          (n = 17 ∨ n = 25 ∨ n = 37 ∨ n = 55 ∨ n = 82 ∨ n = 41 ∨
           n = 61 ∨ n = 91 ∨ n = 136 ∨ n = 68 ∨ n = 34) then 1 else 0) K := by
    intro r K
    unfold resMass P17Seq
    apply sum1To_congr
    intro n _ _
    by_cases h1 : n % 4 = r <;> by_cases h2 : n = 17 ∨ n = 25 ∨ n = 37 ∨ n = 55 ∨ n = 82 ∨
      n = 41 ∨ n = 61 ∨ n = 91 ∨ n = 136 ∨ n = 68 ∨ n = 34 <;> simp [h1, h2]
  have step_at : ∀ (f : Nat → Nat) (k : Nat), sum1To f (k + 1) = sum1To f k + f (k + 1) :=
    fun _ _ => rfl
  have collapse : ∀ (r : Nat),
      resMass r 4 P17Seq 136 =
        (if 17 % 4 = r then 1 else 0) + (if 25 % 4 = r then 1 else 0) +
        (if 34 % 4 = r then 1 else 0) + (if 37 % 4 = r then 1 else 0) +
        (if 41 % 4 = r then 1 else 0) + (if 55 % 4 = r then 1 else 0) +
        (if 61 % 4 = r then 1 else 0) + (if 68 % 4 = r then 1 else 0) +
        (if 82 % 4 = r then 1 else 0) + (if 91 % 4 = r then 1 else 0) +
        (if 136 % 4 = r then 1 else 0) := by
    intro r
    let f : Nat → Nat := fun n => if n % 4 = r then P17Seq n else 0
    change sum1To f 136 = _
    have hf0 : ∀ a b : Nat, a ≤ b →
        (∀ n : Nat, a < n → n ≤ b → n ≠ 17 ∧ n ≠ 25 ∧ n ≠ 34 ∧ n ≠ 37 ∧ n ≠ 41 ∧
          n ≠ 55 ∧ n ≠ 61 ∧ n ≠ 68 ∧ n ≠ 82 ∧ n ≠ 91 ∧ n ≠ 136) →
        sum1To f b = sum1To f a := by
      intro a b hab hall
      apply sum1To_range_zero hab
      intro n h1 h2
      have hne := hall n h1 h2
      dsimp only [f, P17Seq]
      have hnot : ¬ (n = 17 ∨ n = 25 ∨ n = 37 ∨ n = 55 ∨ n = 82 ∨ n = 41 ∨
                     n = 61 ∨ n = 91 ∨ n = 136 ∨ n = 68 ∨ n = 34) := by omega
      simp [hnot]
    have h16 : sum1To f 16 = 0 := by
      rw [hf0 0 16 (by decide) (fun n h1 h2 => by omega)]; rfl
    have h17 : sum1To f 17 = if 17 % 4 = r then 1 else 0 := by
      rw [step_at f 16, h16]; dsimp only [f, P17Seq]; simp
    have h24 : sum1To f 24 = sum1To f 17 := hf0 17 24 (by decide) (fun n h1 h2 => by omega)
    have h25 : sum1To f 25 = sum1To f 17 + (if 25 % 4 = r then 1 else 0) := by
      rw [step_at f 24, h24]; dsimp only [f, P17Seq]; simp
    have h33 : sum1To f 33 = sum1To f 25 := hf0 25 33 (by decide) (fun n h1 h2 => by omega)
    have h34 : sum1To f 34 = sum1To f 25 + (if 34 % 4 = r then 1 else 0) := by
      rw [step_at f 33, h33]; dsimp only [f, P17Seq]; simp
    have h36 : sum1To f 36 = sum1To f 34 := hf0 34 36 (by decide) (fun n h1 h2 => by omega)
    have h37 : sum1To f 37 = sum1To f 34 + (if 37 % 4 = r then 1 else 0) := by
      rw [step_at f 36, h36]; dsimp only [f, P17Seq]; simp
    have h40 : sum1To f 40 = sum1To f 37 := hf0 37 40 (by decide) (fun n h1 h2 => by omega)
    have h41 : sum1To f 41 = sum1To f 37 + (if 41 % 4 = r then 1 else 0) := by
      rw [step_at f 40, h40]; dsimp only [f, P17Seq]; simp
    have h54 : sum1To f 54 = sum1To f 41 := hf0 41 54 (by decide) (fun n h1 h2 => by omega)
    have h55 : sum1To f 55 = sum1To f 41 + (if 55 % 4 = r then 1 else 0) := by
      rw [step_at f 54, h54]; dsimp only [f, P17Seq]; simp
    have h60 : sum1To f 60 = sum1To f 55 := hf0 55 60 (by decide) (fun n h1 h2 => by omega)
    have h61 : sum1To f 61 = sum1To f 55 + (if 61 % 4 = r then 1 else 0) := by
      rw [step_at f 60, h60]; dsimp only [f, P17Seq]; simp
    have h67 : sum1To f 67 = sum1To f 61 := hf0 61 67 (by decide) (fun n h1 h2 => by omega)
    have h68 : sum1To f 68 = sum1To f 61 + (if 68 % 4 = r then 1 else 0) := by
      rw [step_at f 67, h67]; dsimp only [f, P17Seq]; simp
    have h81 : sum1To f 81 = sum1To f 68 := hf0 68 81 (by decide) (fun n h1 h2 => by omega)
    have h82 : sum1To f 82 = sum1To f 68 + (if 82 % 4 = r then 1 else 0) := by
      rw [step_at f 81, h81]; dsimp only [f, P17Seq]; simp
    have h90 : sum1To f 90 = sum1To f 82 := hf0 82 90 (by decide) (fun n h1 h2 => by omega)
    have h91 : sum1To f 91 = sum1To f 82 + (if 91 % 4 = r then 1 else 0) := by
      rw [step_at f 90, h90]; dsimp only [f, P17Seq]; simp
    have h135 : sum1To f 135 = sum1To f 91 := hf0 91 135 (by decide) (fun n h1 h2 => by omega)
    have h136 : sum1To f 136 = sum1To f 91 + (if 136 % 4 = r then 1 else 0) := by
      rw [step_at f 135, h135]; dsimp only [f, P17Seq]; simp
    rw [h136, h91, h82, h68, h61, h55, h41, h37, h34, h25, h17]
  refine ⟨?_, ?_, ?_⟩
  · rw [collapse 2]; decide
  · rw [collapse 3]; decide
  · rw [collapse 1]; decide

/-- **`S3-A1.3`**: Exact non-tautological moment sign-flips, `z = -1` / mod-4 parity conservation
    (with explicit `P17Seq` witness separation), mod-3 residue mass inversion, and mod-9
    dead-channel switch between `LPlus` and `LMinus` for arbitrary finite-support fixed points. -/
theorem LPlus_vs_LMinus_moment_poly_mod4_mod9_bifurcation
    (a : Nat → Nat) (N : Nat) (ha0 : a 0 = 0) (hsupp : ∀ n : Nat, N < n → a n = 0) :
    ((∀ y : Nat, LPlus a y = a y) →
      evenSum1 a N = oddSum1 a N + oddMass a N ∧
      3 * evenSum2 a N = 5 * oddSum2 a N + 6 * oddSum1 a N + oddMass a N ∧
      resMass 2 4 a N = resMass 1 4 a N ∧
      polyEvalZ a N (-1) = (resMass 0 4 a N : Int) - (resMass 3 4 a N : Int) ∧
      resMass 1 3 a N + oddResMass 2 3 a N = resMass 2 3 a N ∧
      evenResMass 1 3 a N + oddResMass 1 3 a N = evenResMass 2 3 a N ∧
      resMass 5 9 a N = evenResMass 1 9 a N) ∧
    ((∀ y : Nat, LMinus a y = a y) →
      evenSum1 a N + oddMass a N = oddSum1 a N ∧
      3 * evenSum2 a N + 6 * oddSum1 a N = 5 * oddSum2 a N + oddMass a N ∧
      resMass 2 4 a N = resMass 3 4 a N ∧
      polyEvalZ a N (-1) = (resMass 0 4 a N : Int) - (resMass 1 4 a N : Int) ∧
      resMass 2 3 a N + oddResMass 1 3 a N = resMass 1 3 a N ∧
      evenResMass 2 3 a N + oddResMass 2 3 a N = evenResMass 1 3 a N ∧
      resMass 4 9 a N = evenResMass 8 9 a N) ∧
    (resMass 2 4 P17Seq 136 = 2 ∧
     resMass 3 4 P17Seq 136 = 2 ∧
     resMass 1 4 P17Seq 136 = 5) := by
  refine ⟨?_, ?_, P17Seq_res4_witness⟩
  · intro hfix
    have hC3 := LPlus_finite_support_C3_zero a ha0 ⟨N, hsupp⟩ hfix
    -- 1. First moment: evenSum1 = oddSum1 + oddMass
    have hm1 : evenSum1 a N = oddSum1 a N + oddMass a N := by
      have hm := LPlus_sum1To_master a hsupp hfix (fun y => y)
      have h2m : 2 * sum1To (fun y => y * a y) N =
          2 * (sum1To (fun x => if x % 2 = 0 then (x / 2) * a x else 0) N +
               sum1To (fun m => if m % 2 = 1 then ((3 * m + 1) / 2) * a m else 0) N) := by rw [hm]
      rw [Nat.mul_add, sum1To_mul_left, sum1To_mul_left, sum1To_mul_left] at h2m
      have hL_eq : sum1To (fun y => 2 * (y * a y)) N = 2 * (evenSum1 a N + oddSum1 a N) := by
        unfold evenSum1 oddSum1
        rw [← sum1To_add, sum1To_mul_left]
        apply sum1To_congr; intro y _ _
        by_cases h2 : y % 2 = 0
        · simp [h2, show y % 2 ≠ 1 by omega]
        · have h1 : y % 2 = 1 := by omega
          simp [h2, h1, Nat.add_zero]
      have hR1 : sum1To (fun x => 2 * (if x % 2 = 0 then (x / 2) * a x else 0)) N = evenSum1 a N := by
        unfold evenSum1
        apply sum1To_congr; intro x _ _
        by_cases h2 : x % 2 = 0
        · simp [h2]; rw [← Nat.mul_assoc, show 2 * (x / 2) = x by omega]
        · simp [h2]
      have hR2 : sum1To (fun m => 2 * (if m % 2 = 1 then ((3 * m + 1) / 2) * a m else 0)) N =
          3 * oddSum1 a N + oddMass a N := by
        unfold oddSum1 oddMass
        rw [sum1To_mul_left 3, ← sum1To_add]
        apply sum1To_congr; intro m hm1 _
        by_cases h2 : m % 2 = 1
        · simp only [h2, ite_true]
          rw [← Nat.mul_assoc, show 2 * ((3 * m + 1) / 2) = 3 * m + 1 by omega,
              Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
        · simp [h2]
      rw [hL_eq, hR1, hR2] at h2m
      omega
    -- 2. Second moment: 3 * evenSum2 = 5 * oddSum2 + 6 * oddSum1 + oddMass
    have hm2 : 3 * evenSum2 a N = 5 * oddSum2 a N + 6 * oddSum1 a N + oddMass a N := by
      have hm := LPlus_sum1To_master a hsupp hfix (fun y => y * y)
      have h4m : 4 * sum1To (fun y => y * y * a y) N =
          4 * (sum1To (fun x => if x % 2 = 0 then (x / 2) * (x / 2) * a x else 0) N +
               sum1To (fun m => if m % 2 = 1 then ((3 * m + 1) / 2) * ((3 * m + 1) / 2) * a m else 0) N) := by rw [hm]
      rw [Nat.mul_add, sum1To_mul_left, sum1To_mul_left, sum1To_mul_left] at h4m
      have hL_eq : sum1To (fun y => 4 * (y * y * a y)) N = 4 * (evenSum2 a N + oddSum2 a N) := by
        unfold evenSum2 oddSum2
        rw [← sum1To_add, sum1To_mul_left]
        apply sum1To_congr; intro y _ _
        by_cases h2 : y % 2 = 0
        · simp [h2, show y % 2 ≠ 1 by omega]
        · have h1 : y % 2 = 1 := by omega
          simp [h2, h1, Nat.add_zero]
      have hR1 : sum1To (fun x => 4 * (if x % 2 = 0 then (x / 2) * (x / 2) * a x else 0)) N =
          evenSum2 a N := by
        unfold evenSum2
        apply sum1To_congr; intro x _ _
        by_cases h2 : x % 2 = 0
        · simp only [h2, ite_true]
          have h2x : 2 * (x / 2) = x := by omega
          calc 4 * ((x / 2) * (x / 2) * a x)
              = (2 * (x / 2)) * (2 * (x / 2)) * a x := by rw [show (4 : Nat) = 2 * 2 by rfl]; ac_rfl
            _ = x * x * a x := by rw [h2x]
        · simp [h2]
      have hR2 : sum1To (fun m => 4 * (if m % 2 = 1 then ((3 * m + 1) / 2) * ((3 * m + 1) / 2) * a m else 0)) N =
          9 * oddSum2 a N + 6 * oddSum1 a N + oddMass a N := by
        unfold oddSum2 oddSum1 oddMass
        rw [sum1To_mul_left 9, sum1To_mul_left 6, ← sum1To_add, ← sum1To_add]
        apply sum1To_congr; intro m hm1 _
        by_cases h2 : m % 2 = 1
        · simp only [h2, ite_true]
          have h2m : 2 * ((3 * m + 1) / 2) = 3 * m + 1 := by omega
          calc 4 * (((3 * m + 1) / 2) * ((3 * m + 1) / 2) * a m)
              = (2 * ((3 * m + 1) / 2)) * (2 * ((3 * m + 1) / 2)) * a m := by
                  rw [show (4 : Nat) = 2 * 2 by rfl]; ac_rfl
            _ = (3 * m + 1) * (3 * m + 1) * a m := by rw [h2m]
            _ = (9 * (m * m) + 6 * m + 1) * a m := by
                have hid : (3 * m + 1) * (3 * m + 1) = 9 * (m * m) + 6 * m + 1 := by
                  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
                  have h9 : 3 * m * (3 * m) = 9 * (m * m) := by ac_rfl
                  omega
                rw [hid]
            _ = 9 * (m * m * a m) + 6 * (m * a m) + a m := by
                rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc 9, Nat.mul_assoc 6]
        · simp [h2]
      rw [hL_eq, hR1, hR2] at h4m
      omega
    -- 3. Mod-4 parity: resMass 2 4 = resMass 1 4
    have hm4 : resMass 2 4 a N = resMass 1 4 a N := by
      have hm := LPlus_sum1To_master a hsupp hfix (fun y => if y % 2 = 1 then 1 else 0)
      have hL : sum1To (fun y => (if y % 2 = 1 then 1 else 0) * a y) N = oddMass a N := by
        unfold oddMass; apply sum1To_congr; intro y _ _; by_cases h : y % 2 = 1 <;> simp [h]
      have hR1 : sum1To (fun x => if x % 2 = 0 then (if (x / 2) % 2 = 1 then 1 else 0) * a x else 0) N =
          resMass 2 4 a N := by
        unfold resMass; apply sum1To_congr; intro x _ _
        have hrem : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
        rcases hrem with h0 | h1 | h2 | h3
        · simp [show x % 2 = 0 by omega, show (x / 2) % 2 ≠ 1 by omega, h0]
        · simp [show x % 2 ≠ 0 by omega, h1]
        · simp [show x % 2 = 0 by omega, show (x / 2) % 2 = 1 by omega, h2]
        · simp [show x % 2 ≠ 0 by omega, h3]
      have hR2 : sum1To (fun m => if m % 2 = 1 then (if ((3 * m + 1) / 2) % 2 = 1 then 1 else 0) * a m else 0) N =
          resMass 3 4 a N := by
        unfold resMass; apply sum1To_congr; intro m _ _
        have hrem : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
        rcases hrem with h0 | h1 | h2 | h3
        · simp [show m % 2 ≠ 1 by omega, h0]
        · simp [show m % 2 = 1 by omega, show ((3 * m + 1) / 2) % 2 ≠ 1 by omega, h1]
        · simp [show m % 2 ≠ 1 by omega, h2]
        · simp [show m % 2 = 1 by omega, show ((3 * m + 1) / 2) % 2 = 1 by omega, h3]
      rw [hL, hR1, hR2, oddMass_eq_res4] at hm
      omega
    -- 4. Polynomial z = -1
    have hpoly : polyEvalZ a N (-1) = (resMass 0 4 a N : Int) - (resMass 3 4 a N : Int) := by
      rw [polyEvalZ_neg_one_eq, evenMass_eq_res4, oddMass_eq_res4, hm4]
      omega
    -- 5 & 6. Mod-3 residue mass inversion
    have hres13_eq : resMass 1 3 a N = evenResMass 2 3 a N := by
      have hm := LPlus_sum1To_master a hsupp hfix (fun y => if y % 3 = 1 then 1 else 0)
      have hL : sum1To (fun y => (if y % 3 = 1 then 1 else 0) * a y) N = resMass 1 3 a N := by
        unfold resMass; apply sum1To_congr; intro y _ _; by_cases h : y % 3 = 1 <;> simp [h]
      have hR1 : sum1To (fun x => if x % 2 = 0 then (if (x / 2) % 3 = 1 then 1 else 0) * a x else 0) N =
          evenResMass 2 3 a N := by
        unfold evenResMass; apply sum1To_congr; intro x _ _
        by_cases h2 : x % 2 = 0
        · have hiff : (x / 2) % 3 = 1 ↔ x % 3 = 2 := by omega
          by_cases hm3 : x % 3 = 2
          · simp [h2, hm3, hiff.mpr hm3]
          · have hnd : (x / 2) % 3 ≠ 1 := fun h => hm3 (hiff.mp h)
            simp [h2, hm3, hnd]
        · simp [h2]
      have hR2 : sum1To (fun m => if m % 2 = 1 then (if ((3 * m + 1) / 2) % 3 = 1 then 1 else 0) * a m else 0) N = 0 := by
        have hz : ∀ m : Nat, 1 ≤ m → m ≤ N →
            (if m % 2 = 1 then (if ((3 * m + 1) / 2) % 3 = 1 then 1 else 0) * a m else 0) = 0 := by
          intro m _ _
          by_cases h2 : m % 2 = 1
          · have hne : ((3 * m + 1) / 2) % 3 ≠ 1 := by omega
            simp [h2, hne]
          · simp [h2]
        rw [sum1To_congr N hz]
        exact sum1To_zero_fn N
      rw [hL, hR1, hR2, Nat.add_zero] at hm
      exact hm
    have hm3a : resMass 1 3 a N + oddResMass 2 3 a N = resMass 2 3 a N := by
      rw [hres13_eq, resMass_eq_even_add_odd 2 3 a N]
    have hm3b : evenResMass 1 3 a N + oddResMass 1 3 a N = evenResMass 2 3 a N := by
      rw [← hres13_eq, ← resMass_eq_even_add_odd 1 3 a N]
    -- 7. Mod-9 dead-channel switch: resMass 5 9 = evenResMass 1 9
    have hm9 : resMass 5 9 a N = evenResMass 1 9 a N := by
      have hm := LPlus_sum1To_master a hsupp hfix (fun y => if y % 9 = 5 then 1 else 0)
      have hL : sum1To (fun y => (if y % 9 = 5 then 1 else 0) * a y) N = resMass 5 9 a N := by
        unfold resMass; apply sum1To_congr; intro y _ _; by_cases h : y % 9 = 5 <;> simp [h]
      have hR1 : sum1To (fun x => if x % 2 = 0 then (if (x / 2) % 9 = 5 then 1 else 0) * a x else 0) N =
          evenResMass 1 9 a N := by
        unfold evenResMass; apply sum1To_congr; intro x _ _
        by_cases h2 : x % 2 = 0
        · have hiff : (x / 2) % 9 = 5 ↔ x % 9 = 1 := by omega
          by_cases hm9' : x % 9 = 1
          · simp [h2, hm9', hiff.mpr hm9']
          · have hnd : (x / 2) % 9 ≠ 5 := fun h => hm9' (hiff.mp h)
            simp [h2, hm9', hnd]
        · simp [h2]
      have hR2 : sum1To (fun m => if m % 2 = 1 then (if ((3 * m + 1) / 2) % 9 = 5 then 1 else 0) * a m else 0) N = 0 := by
        have hz : ∀ m : Nat, 1 ≤ m → m ≤ N →
            (if m % 2 = 1 then (if ((3 * m + 1) / 2) % 9 = 5 then 1 else 0) * a m else 0) = 0 := by
          intro m _ _
          by_cases h2 : m % 2 = 1
          · by_cases hm9' : ((3 * m + 1) / 2) % 9 = 5
            · have hm3 : m = 3 * (m / 3) := by omega
              have ha0' : a m = 0 := by rw [hm3]; exact hC3 (m / 3)
              simp [h2, hm9', ha0']
            · simp [h2, hm9']
          · simp [h2]
        rw [sum1To_congr N hz]
        exact sum1To_zero_fn N
      rw [hL, hR1, hR2, Nat.add_zero] at hm
      exact hm
    exact ⟨hm1, hm2, hm4, hpoly, hm3a, hm3b, hm9⟩
  · intro hfix
    have hC3 := LMinus_finite_support_C3_zero a ha0 ⟨N, hsupp⟩ hfix
    -- 1. First moment: evenSum1 + oddMass = oddSum1
    have hm1 : evenSum1 a N + oddMass a N = oddSum1 a N := by
      have hm := LMinus_sum1To_master a hsupp hfix (fun y => y)
      have h2m : 2 * sum1To (fun y => y * a y) N =
          2 * (sum1To (fun x => if x % 2 = 0 then (x / 2) * a x else 0) N +
               sum1To (fun m => if m % 2 = 1 then ((3 * m - 1) / 2) * a m else 0) N) := by rw [hm]
      rw [Nat.mul_add, sum1To_mul_left, sum1To_mul_left, sum1To_mul_left] at h2m
      have hL_eq : sum1To (fun y => 2 * (y * a y)) N = 2 * (evenSum1 a N + oddSum1 a N) := by
        unfold evenSum1 oddSum1
        rw [← sum1To_add, sum1To_mul_left]
        apply sum1To_congr; intro y _ _
        by_cases h2 : y % 2 = 0
        · simp [h2, show y % 2 ≠ 1 by omega]
        · have h1 : y % 2 = 1 := by omega
          simp [h2, h1, Nat.add_zero]
      have hR1 : sum1To (fun x => 2 * (if x % 2 = 0 then (x / 2) * a x else 0)) N = evenSum1 a N := by
        unfold evenSum1
        apply sum1To_congr; intro x _ _
        by_cases h2 : x % 2 = 0
        · simp [h2]; rw [← Nat.mul_assoc, show 2 * (x / 2) = x by omega]
        · simp [h2]
      have hR2 : sum1To (fun m => 2 * (if m % 2 = 1 then ((3 * m - 1) / 2) * a m else 0)) N +
          oddMass a N = 3 * oddSum1 a N := by
        unfold oddSum1 oddMass
        rw [sum1To_mul_left 3, ← sum1To_add]
        apply sum1To_congr; intro m hm1 _
        by_cases h2 : m % 2 = 1
        · simp only [h2, ite_true]
          have h2m : 2 * ((3 * m - 1) / 2) = 3 * m - 1 := by omega
          calc 2 * (((3 * m - 1) / 2) * a m) + a m
              = (2 * ((3 * m - 1) / 2)) * a m + 1 * a m := by rw [← Nat.mul_assoc, Nat.one_mul]
            _ = (3 * m - 1) * a m + 1 * a m := by rw [h2m]
            _ = ((3 * m - 1) + 1) * a m := by rw [← Nat.add_mul]
            _ = 3 * (m * a m) := by rw [show (3 * m - 1) + 1 = 3 * m by omega, Nat.mul_assoc]
        · simp [h2]
      rw [hL_eq, hR1] at h2m
      omega
    -- 2. Second moment: 3 * evenSum2 + 6 * oddSum1 = 5 * oddSum2 + oddMass
    have hm2 : 3 * evenSum2 a N + 6 * oddSum1 a N = 5 * oddSum2 a N + oddMass a N := by
      have hm := LMinus_sum1To_master a hsupp hfix (fun y => y * y)
      have h4m : 4 * sum1To (fun y => y * y * a y) N =
          4 * (sum1To (fun x => if x % 2 = 0 then (x / 2) * (x / 2) * a x else 0) N +
               sum1To (fun m => if m % 2 = 1 then ((3 * m - 1) / 2) * ((3 * m - 1) / 2) * a m else 0) N) := by rw [hm]
      rw [Nat.mul_add, sum1To_mul_left, sum1To_mul_left, sum1To_mul_left] at h4m
      have hL_eq : sum1To (fun y => 4 * (y * y * a y)) N = 4 * (evenSum2 a N + oddSum2 a N) := by
        unfold evenSum2 oddSum2
        rw [← sum1To_add, sum1To_mul_left]
        apply sum1To_congr; intro y _ _
        by_cases h2 : y % 2 = 0
        · simp [h2, show y % 2 ≠ 1 by omega]
        · have h1 : y % 2 = 1 := by omega
          simp [h2, h1, Nat.add_zero]
      have hR1 : sum1To (fun x => 4 * (if x % 2 = 0 then (x / 2) * (x / 2) * a x else 0)) N =
          evenSum2 a N := by
        unfold evenSum2
        apply sum1To_congr; intro x _ _
        by_cases h2 : x % 2 = 0
        · simp only [h2, ite_true]
          have h2x : 2 * (x / 2) = x := by omega
          calc 4 * ((x / 2) * (x / 2) * a x)
              = (2 * (x / 2)) * (2 * (x / 2)) * a x := by rw [show (4 : Nat) = 2 * 2 by rfl]; ac_rfl
            _ = x * x * a x := by rw [h2x]
        · simp [h2]
      have hR2 : sum1To (fun m => 4 * (if m % 2 = 1 then ((3 * m - 1) / 2) * ((3 * m - 1) / 2) * a m else 0)) N +
          6 * oddSum1 a N = 9 * oddSum2 a N + oddMass a N := by
        unfold oddSum1 oddSum2 oddMass
        rw [sum1To_mul_left 6, sum1To_mul_left 9, ← sum1To_add, ← sum1To_add]
        apply sum1To_congr; intro m hm1 _
        by_cases h2 : m % 2 = 1
        · simp only [h2, ite_true]
          have h2m : 2 * ((3 * m - 1) / 2) = 3 * m - 1 := by omega
          have hid : (3 * m - 1) * (3 * m - 1) + 6 * m = 9 * (m * m) + 1 := by
            have hge1 : 1 ≤ 3 * m := by omega
            have heq : (3 * m - 1) + 1 = 3 * m := by omega
            have hexp : (3 * m - 1) * (3 * m - 1) + 2 * (3 * m - 1) + 1 = (3 * m) * (3 * m) := by
              calc (3 * m - 1) * (3 * m - 1) + 2 * (3 * m - 1) + 1
                  = ((3 * m - 1) + 1) * ((3 * m - 1) + 1) := by
                      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
                _ = (3 * m) * (3 * m) := by rw [heq]
            have h9 : (3 * m) * (3 * m) = 9 * (m * m) := by ac_rfl
            omega
          calc 4 * (((3 * m - 1) / 2) * ((3 * m - 1) / 2) * a m) + 6 * (m * a m)
              = (2 * ((3 * m - 1) / 2)) * (2 * ((3 * m - 1) / 2)) * a m + (6 * m) * a m := by
                  rw [show (4 : Nat) = 2 * 2 by rfl]; ac_rfl
            _ = ((3 * m - 1) * (3 * m - 1) + 6 * m) * a m := by
                rw [h2m, Nat.add_mul]
            _ = (9 * (m * m) + 1) * a m := by rw [hid]
            _ = 9 * (m * m * a m) + a m := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
        · simp [h2]
      rw [hL_eq, hR1] at h4m
      omega
    -- 3. Mod-4 parity: resMass 2 4 = resMass 3 4
    have hm4 : resMass 2 4 a N = resMass 3 4 a N := by
      have hm := LMinus_sum1To_master a hsupp hfix (fun y => if y % 2 = 1 then 1 else 0)
      have hL : sum1To (fun y => (if y % 2 = 1 then 1 else 0) * a y) N = oddMass a N := by
        unfold oddMass; apply sum1To_congr; intro y _ _; by_cases h : y % 2 = 1 <;> simp [h]
      have hR1 : sum1To (fun x => if x % 2 = 0 then (if (x / 2) % 2 = 1 then 1 else 0) * a x else 0) N =
          resMass 2 4 a N := by
        unfold resMass; apply sum1To_congr; intro x _ _
        have hrem : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
        rcases hrem with h0 | h1 | h2 | h3
        · simp [show x % 2 = 0 by omega, show (x / 2) % 2 ≠ 1 by omega, h0]
        · simp [show x % 2 ≠ 0 by omega, h1]
        · simp [show x % 2 = 0 by omega, show (x / 2) % 2 = 1 by omega, h2]
        · simp [show x % 2 ≠ 0 by omega, h3]
      have hR2 : sum1To (fun m => if m % 2 = 1 then (if ((3 * m - 1) / 2) % 2 = 1 then 1 else 0) * a m else 0) N =
          resMass 1 4 a N := by
        unfold resMass; apply sum1To_congr; intro m _ _
        have hrem : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
        rcases hrem with h0 | h1 | h2 | h3
        · simp [show m % 2 ≠ 1 by omega, h0]
        · simp [show m % 2 = 1 by omega, show ((3 * m - 1) / 2) % 2 = 1 by omega, h1]
        · simp [show m % 2 ≠ 1 by omega, h2]
        · simp [show m % 2 = 1 by omega, show ((3 * m - 1) / 2) % 2 ≠ 1 by omega, h3]
      rw [hL, hR1, hR2, oddMass_eq_res4] at hm
      omega
    -- 4. Polynomial z = -1
    have hpoly : polyEvalZ a N (-1) = (resMass 0 4 a N : Int) - (resMass 1 4 a N : Int) := by
      rw [polyEvalZ_neg_one_eq, evenMass_eq_res4, oddMass_eq_res4, hm4]
      omega
    -- 5 & 6. Mod-3 residue mass inversion
    have hres23_eq : resMass 2 3 a N = evenResMass 1 3 a N := by
      have hm := LMinus_sum1To_master a hsupp hfix (fun y => if y % 3 = 2 then 1 else 0)
      have hL : sum1To (fun y => (if y % 3 = 2 then 1 else 0) * a y) N = resMass 2 3 a N := by
        unfold resMass; apply sum1To_congr; intro y _ _; by_cases h : y % 3 = 2 <;> simp [h]
      have hR1 : sum1To (fun x => if x % 2 = 0 then (if (x / 2) % 3 = 2 then 1 else 0) * a x else 0) N =
          evenResMass 1 3 a N := by
        unfold evenResMass; apply sum1To_congr; intro x _ _
        by_cases h2 : x % 2 = 0
        · have hiff : (x / 2) % 3 = 2 ↔ x % 3 = 1 := by omega
          by_cases hm3 : x % 3 = 1
          · simp [h2, hm3, hiff.mpr hm3]
          · have hnd : (x / 2) % 3 ≠ 2 := fun h => hm3 (hiff.mp h)
            simp [h2, hm3, hnd]
        · simp [h2]
      have hR2 : sum1To (fun m => if m % 2 = 1 then (if ((3 * m - 1) / 2) % 3 = 2 then 1 else 0) * a m else 0) N = 0 := by
        have hz : ∀ m : Nat, 1 ≤ m → m ≤ N →
            (if m % 2 = 1 then (if ((3 * m - 1) / 2) % 3 = 2 then 1 else 0) * a m else 0) = 0 := by
          intro m hm1 _
          by_cases h2 : m % 2 = 1
          · have hne : ((3 * m - 1) / 2) % 3 ≠ 2 := by omega
            simp [h2, hne]
          · simp [h2]
        rw [sum1To_congr N hz]
        exact sum1To_zero_fn N
      rw [hL, hR1, hR2, Nat.add_zero] at hm
      exact hm
    have hm3a : resMass 2 3 a N + oddResMass 1 3 a N = resMass 1 3 a N := by
      rw [hres23_eq, resMass_eq_even_add_odd 1 3 a N]
    have hm3b : evenResMass 2 3 a N + oddResMass 2 3 a N = evenResMass 1 3 a N := by
      rw [← hres23_eq, ← resMass_eq_even_add_odd 2 3 a N]
    -- 7. Mod-9 dead-channel switch: resMass 4 9 = evenResMass 8 9
    have hm9 : resMass 4 9 a N = evenResMass 8 9 a N := by
      have hm := LMinus_sum1To_master a hsupp hfix (fun y => if y % 9 = 4 then 1 else 0)
      have hL : sum1To (fun y => (if y % 9 = 4 then 1 else 0) * a y) N = resMass 4 9 a N := by
        unfold resMass; apply sum1To_congr; intro y _ _; by_cases h : y % 9 = 4 <;> simp [h]
      have hR1 : sum1To (fun x => if x % 2 = 0 then (if (x / 2) % 9 = 4 then 1 else 0) * a x else 0) N =
          evenResMass 8 9 a N := by
        unfold evenResMass; apply sum1To_congr; intro x _ _
        by_cases h2 : x % 2 = 0
        · have hiff : (x / 2) % 9 = 4 ↔ x % 9 = 8 := by omega
          by_cases hm9' : x % 9 = 8
          · simp [h2, hm9', hiff.mpr hm9']
          · have hnd : (x / 2) % 9 ≠ 4 := fun h => hm9' (hiff.mp h)
            simp [h2, hm9', hnd]
        · simp [h2]
      have hR2 : sum1To (fun m => if m % 2 = 1 then (if ((3 * m - 1) / 2) % 9 = 4 then 1 else 0) * a m else 0) N = 0 := by
        have hz : ∀ m : Nat, 1 ≤ m → m ≤ N →
            (if m % 2 = 1 then (if ((3 * m - 1) / 2) % 9 = 4 then 1 else 0) * a m else 0) = 0 := by
          intro m hm1 _
          by_cases h2 : m % 2 = 1
          · by_cases hm9' : ((3 * m - 1) / 2) % 9 = 4
            · have hm3 : m = 3 * (m / 3) := by omega
              have ha0' : a m = 0 := by rw [hm3]; exact hC3 (m / 3)
              simp [h2, hm9', ha0']
            · simp [h2, hm9']
          · simp [h2]
        rw [sum1To_congr N hz]
        exact sum1To_zero_fn N
      rw [hL, hR1, hR2, Nat.add_zero] at hm
      exact hm
    exact ⟨hm1, hm2, hm4, hpoly, hm3a, hm3b, hm9⟩

/-! ## Part A2.1: Quasi-Periodic Coupled Collatz Collapse -/

def countPred (E : Nat → Prop) [DecidablePred E] : Nat → Nat
  | 0 => 0
  | X + 1 => countPred E X + if E X then 1 else 0

def HasNaturalDensityZero (E : Nat → Prop) [DecidablePred E] : Prop :=
  ∀ M : Nat, 1 ≤ M → ∃ X₀ : Nat, ∀ X : Nat, X₀ ≤ X → M * countPred E X ≤ X

def HasSmallDensityForPeriod (E : Nat → Prop) [DecidablePred E] (P : Nat) : Prop :=
  ∃ X₀ : Nat, ∀ X : Nat, X₀ ≤ X → 16 * P * countPred E X < X

def IsQuasiPeriodicWithDefect {α : Type _} (g g_per : Nat → α) (P N₀ : Nat) (E : Nat → Prop) : Prop :=
  1 ≤ P ∧ (∀ n : Nat, N₀ ≤ n → g_per (n + P) = g_per n) ∧
    (∀ n : Nat, N₀ ≤ n → ¬ E n → g n = g_per n)

def Has23Escape (N₀ : Nat) (E : Nat → Prop) : Prop :=
  ∀ y : Nat, 1 ≤ y → y % 3 ≠ 0 →
    ∃ a : Nat, N₀ ≤ 2 ^ a * y ∧
      (¬ E (2 ^ a * y) ∨
        ∃ m : Nat, N₀ ≤ 2 * m + 1 ∧ ¬ E (2 * m + 1) ∧ 3 * m + 2 = 2 ^ a * y)

private def sum0To (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | T + 1 => sum0To f T + f T

private theorem countPred_mono (E : Nat → Prop) [DecidablePred E] :
    ∀ {X Y : Nat}, X ≤ Y → countPred E X ≤ countPred E Y := by
  intro X Y hXY
  induction Y with
  | zero =>
    have : X = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ Y ih =>
    rcases Nat.eq_or_lt_of_le hXY with heq | hlt
    · subst heq; exact Nat.le_refl _
    · have := ih (by omega)
      simp only [countPred]; omega

private theorem sum0To_inc_le_countPred (E : Nat → Prop) [DecidablePred E]
    (f : Nat → Nat) (hf_inc : ∀ t : Nat, f t < f (t + 1)) :
    ∀ (B T : Nat), (∀ t : Nat, t < T → f t < B) →
      sum0To (fun t => if E (f t) then 1 else 0) T ≤ countPred E B := by
  intro B
  induction B with
  | zero =>
    intro T hlt
    cases T with
    | zero => simp [sum0To]
    | succ T => exfalso; exact Nat.not_lt_zero _ (hlt 0 (by omega))
  | succ B ih =>
    intro T hlt
    cases T with
    | zero => simp [sum0To]
    | succ T =>
      have hf_all_lt : ∀ t : Nat, t < T → f t < B := by
        intro t ht
        have hstep : f t < f T := by
          have hgen : ∀ d : Nat, f t < f (t + d + 1) := by
            intro d
            induction d with
            | zero => exact hf_inc t
            | succ d ihd => exact Nat.lt_trans ihd (hf_inc (t + d + 1))
          have hTd : T = t + (T - t - 1) + 1 := by omega
          rw [hTd]; exact hgen (T - t - 1)
        have hTB : f T < B + 1 := hlt T (by omega)
        omega
      have hTB : f T ≤ B := by have := hlt T (by omega); omega
      rcases Nat.lt_or_eq_of_le hTB with hltB | heqB
      · have hle := ih (T + 1) (fun t ht => by
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with h1 | h2
          · exact hf_all_lt t h1
          · rw [h2]; exact hltB)
        exact Nat.le_trans hle (countPred_mono E (by omega))
      · have hle := ih T hf_all_lt
        simp only [sum0To, countPred, heqB]
        omega

private theorem sum0To_add (f g : Nat → Nat) (T : Nat) :
    sum0To (fun t => f t + g t) T = sum0To f T + sum0To g T := by
  induction T with
  | zero => rfl
  | succ T ih => simp only [sum0To, ih]; omega

private theorem sum0To_pigeonhole (f : Nat → Nat) (T : Nat)
    (hf : ∀ t : Nat, t < T → 1 ≤ f t) :
    T ≤ sum0To f T := by
  induction T with
  | zero => simp [sum0To]
  | succ T ih =>
    simp only [sum0To]
    have := ih (fun t ht => hf t (by omega))
    have := hf T (by omega)
    omega

private theorem four_progression_avoid_defect (E : Nat → Prop) [DecidablePred E]
    {P : Nat} (hden : HasSmallDensityForPeriod E P) (hP : 1 ≤ P) (N₀ r : Nat) (hr : r < P) :
    ∃ x : Nat, N₀ ≤ x ∧ 1 ≤ x ∧ x % P = r ∧
      ¬ E x ∧ ¬ E (2 * x) ∧ ¬ E (2 * x + 1) ∧ ¬ E (3 * x + 2) := by
  obtain ⟨X₀, hX₀⟩ := hden
  let base := r + (N₀ + 1) * P
  let T := max X₀ (3 * base + 4)
  let B := 3 * (base + T * P) + 3
  have hTB : X₀ ≤ B := by
    have h1 : X₀ ≤ T := Nat.le_max_left _ _
    have h2 : T ≤ T * P := Nat.le_mul_of_pos_right T hP
    omega
  have hdenB := hX₀ B hTB
  have hB_le : B ≤ 4 * P * T := by
    have hbase : 3 * base + 3 < T := by
      have : 3 * base + 4 ≤ T := Nat.le_max_right _ _
      omega
    have h3TP : 3 * (T * P) = 3 * P * T := by ac_rfl
    have h4TP : T + 3 * P * T ≤ P * T + 3 * P * T := by
      have h1 : T ≤ P * T := by rw [Nat.mul_comm P T]; exact Nat.le_mul_of_pos_right T hP
      exact Nat.add_le_add_right h1 (3 * P * T)
    have hadd : P * T + 3 * P * T = 4 * P * T := by
      calc P * T + 3 * P * T
          = 1 * (P * T) + 3 * (P * T) := by rw [Nat.one_mul, Nat.mul_assoc]
        _ = (1 + 3) * (P * T) := (Nat.add_mul 1 3 (P * T)).symm
        _ = 4 * P * T := by rw [show (1 + 3 : Nat) = 4 by rfl, Nat.mul_assoc]
    dsimp only [B]
    rw [Nat.mul_add 3 base (T * P), h3TP]
    omega
  have h4cnt_lt_T : 4 * countPred E B < T := by
    have hlt : 16 * P * countPred E B < 4 * P * T := Nat.lt_of_lt_of_le hdenB hB_le
    have h1 : (4 * P) * (4 * countPred E B) < (4 * P) * T := by
      have heq : (4 * P) * (4 * countPred E B) = 16 * P * countPred E B := by ac_rfl
      rw [heq]; exact hlt
    exact Nat.lt_of_mul_lt_mul_left h1
  let f₀ : Nat → Nat := fun t => base + t * P
  let f₁ : Nat → Nat := fun t => 2 * f₀ t
  let f₂ : Nat → Nat := fun t => 2 * f₀ t + 1
  let f₃ : Nat → Nat := fun t => 3 * f₀ t + 2
  have hinc₀ : ∀ t, f₀ t < f₀ (t + 1) := fun t => by
    dsimp only [f₀]; rw [Nat.add_mul, Nat.one_mul]; omega
  have hinc₁ : ∀ t, f₁ t < f₁ (t + 1) := fun t => by
    dsimp only [f₁]; have := hinc₀ t; omega
  have hinc₂ : ∀ t, f₂ t < f₂ (t + 1) := fun t => by
    dsimp only [f₂]; have := hinc₀ t; omega
  have hinc₃ : ∀ t, f₃ t < f₃ (t + 1) := fun t => by
    dsimp only [f₃]; have := hinc₀ t; omega
  have hbd : ∀ t, t < T → f₃ t < B := fun t ht => by
    dsimp only [f₃, f₀, B]
    have htp : t * P ≤ T * P := Nat.mul_le_mul_right P (Nat.le_of_lt ht)
    omega
  have hs₀ := sum0To_inc_le_countPred E f₀ hinc₀ B T (fun t ht => Nat.lt_trans (by dsimp only [f₃, f₀]; omega) (hbd t ht))
  have hs₁ := sum0To_inc_le_countPred E f₁ hinc₁ B T (fun t ht => Nat.lt_trans (by dsimp only [f₃, f₁]; omega) (hbd t ht))
  have hs₂ := sum0To_inc_le_countPred E f₂ hinc₂ B T (fun t ht => Nat.lt_trans (by dsimp only [f₃, f₂]; omega) (hbd t ht))
  have hs₃ := sum0To_inc_le_countPred E f₃ hinc₃ B T hbd
  have hex_t : ∃ t : Nat, t < T ∧ ¬ E (f₀ t) ∧ ¬ E (f₁ t) ∧ ¬ E (f₂ t) ∧ ¬ E (f₃ t) := by
    apply Classical.byContradiction
    intro hno
    have hall : ∀ t : Nat, t < T →
        1 ≤ (if E (f₀ t) then 1 else 0) + (if E (f₁ t) then 1 else 0) +
            ((if E (f₂ t) then 1 else 0) + (if E (f₃ t) then 1 else 0)) := by
      intro t ht
      by_cases h0 : E (f₀ t) <;> by_cases h1 : E (f₁ t) <;>
      by_cases h2 : E (f₂ t) <;> by_cases h3 : E (f₃ t)
      all_goals try simp [h0, h1, h2, h3]
      exfalso; exact hno ⟨t, ht, h0, h1, h2, h3⟩
    have hge := sum0To_pigeonhole _ T hall
    rw [sum0To_add, sum0To_add, sum0To_add] at hge
    omega
  rcases hex_t with ⟨t, _, hn0, hn1, hn2, hn3⟩
  refine ⟨f₀ t, ?_, ?_, ?_, hn0, hn1, hn2, hn3⟩
  · dsimp only [f₀, base]
    have h1 : P ≤ (N₀ + 1 + t) * P := Nat.le_mul_of_pos_left P (by omega)
    have h2 : N₀ ≤ (N₀ + 1) * P := Nat.le_trans (by omega) (Nat.le_mul_of_pos_right (N₀ + 1) hP)
    omega
  · dsimp only [f₀, base]
    have h1 : P ≤ (N₀ + 1) * P := Nat.le_mul_of_pos_left P (by omega)
    omega
  · dsimp only [f₀, base]
    rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt hr

private theorem gper_step_mul {α : Type _} (g_per : Nat → α) {P N₀ : Nat}
    (hper : ∀ n : Nat, N₀ ≤ n → g_per (n + P) = g_per n) :
    ∀ t n : Nat, N₀ ≤ n → g_per (n + t * P) = g_per n := by
  intro t
  induction t with
  | zero => intro n _; simp
  | succ t ih =>
    intro n hn
    have hadd : n + (t + 1) * P = (n + t * P) + P := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rw [hadd, hper (n + t * P) (by omega), ih n hn]

/-- **`S3-A2.1` (Part 1 — Small-Density Quasi-Periodic Background Collapse)**:
    Any coupled Collatz sequence `g` agreeing with a `P`-periodic background `g_per` on `n ≥ N₀`
    outside a defect set `E` with density `< 1 / (16 * P)` forces `g_per` (and `g` outside `E`)
    to be constant on `n ≥ N₀`. -/
theorem coupled_quasiPeriodic_background_collapse {α : Type _}
    (g g_per : Nat → α) (P N₀ : Nat) (E : Nat → Prop) [DecidablePred E]
    (heven : ∀ m : Nat, 1 ≤ m → g (2 * m) = g m)
    (hodd : ∀ m : Nat, g (2 * m + 1) = g (3 * m + 2))
    (hqp : IsQuasiPeriodicWithDefect g g_per P N₀ E)
    (hden : HasSmallDensityForPeriod E P) :
    ∃ c : α, (∀ n : Nat, N₀ ≤ n → g_per n = c) ∧
             (∀ n : Nat, N₀ ≤ n → ¬ E n → g n = c) := by
  rcases hqp with ⟨hP, hper, hagree⟩
  let h : Nat → α := fun n => g_per (n + N₀ * P)
  have hN₀_le_NP : N₀ ≤ N₀ * P := Nat.le_mul_of_pos_right N₀ hP
  have hh_per : ∀ n : Nat, 0 ≤ n → h (n + P) = h n := by
    intro n _
    dsimp only [h]
    rw [show (n + P) + N₀ * P = (n + N₀ * P) + P by omega]
    exact hper (n + N₀ * P) (by omega)
  have hh_even : ∀ m : Nat, 1 ≤ m → h (2 * m) = h m := by
    intro m hm
    obtain ⟨x, hx_N, hx_pos, hx_mod, hn0, hn1, hn2, hn3⟩ :=
      four_progression_avoid_defect E hden hP N₀ (m % P) (Nat.mod_lt m hP)
    have hx_eq : x = m % P + (x / P) * P := by
      have := Nat.div_add_mod x P
      rw [Nat.mul_comm, hx_mod] at this; omega
    have hm_eq : m = m % P + (m / P) * P := by
      have := Nat.div_add_mod m P
      rw [Nat.mul_comm] at this; omega
    have h_hx : h m = g_per x := by
      dsimp only [h]
      have hL := gper_step_mul g_per hper (m / P + N₀) (m % P + N₀ * P) (by omega)
      have hR := gper_step_mul g_per hper (x / P) (m % P + N₀ * P) (by omega)
      -- Wait: x may be ≥ m%P + N₀*P, let's reduce both to m%P + N₀*P directly!
      have heq1 : m + N₀ * P = (m % P + N₀ * P) + (m / P) * P := by
        calc m + N₀ * P = m % P + (m / P) * P + N₀ * P := by rw [← hm_eq]
          _ = (m % P + N₀ * P) + (m / P) * P := by omega
      have heq2 : x + N₀ * P = (m % P + N₀ * P) + (x / P) * P := by
        calc x + N₀ * P = m % P + (x / P) * P + N₀ * P := by rw [← hx_eq]
          _ = (m % P + N₀ * P) + (x / P) * P := by omega
      have ha := gper_step_mul g_per hper (m / P) (m % P + N₀ * P) (by omega)
      have hb := gper_step_mul g_per hper (x / P) (m % P + N₀ * P) (by omega)
      have hc := gper_step_mul g_per hper N₀ x hx_N
      rw [← heq1] at ha
      rw [← heq2] at hb
      rw [ha, ← hb, hc]
    have h_h2x : h (2 * m) = g_per (2 * x) := by
      dsimp only [h]
      have heq1 : 2 * m + N₀ * P = (2 * (m % P) + N₀ * P) + (2 * (m / P)) * P := by
        have : 2 * m = 2 * (m % P) + (2 * (m / P)) * P := by
          conv => lhs; rw [hm_eq]
          rw [Nat.mul_add, Nat.mul_assoc]
        omega
      have heq2 : 2 * x + N₀ * P = (2 * (m % P) + N₀ * P) + (2 * (x / P)) * P := by
        have : 2 * x = 2 * (m % P) + (2 * (x / P)) * P := by
          conv => lhs; rw [hx_eq]
          rw [Nat.mul_add, Nat.mul_assoc]
        omega
      have ha := gper_step_mul g_per hper (2 * (m / P)) (2 * (m % P) + N₀ * P) (by omega)
      have hb := gper_step_mul g_per hper (2 * (x / P)) (2 * (m % P) + N₀ * P) (by omega)
      have hc := gper_step_mul g_per hper N₀ (2 * x) (by omega)
      rw [← heq1] at ha
      rw [← heq2] at hb
      rw [ha, ← hb, hc]
    rw [h_h2x, h_hx, ← hagree (2 * x) (by omega) hn1, ← hagree x hx_N hn0, heven x hx_pos]
  have hh_odd : ∀ m : Nat, h (2 * m + 1) = h (3 * m + 2) := by
    intro m
    obtain ⟨x, hx_N, _, hx_mod, _, _, hn2, hn3⟩ :=
      four_progression_avoid_defect E hden hP N₀ (m % P) (Nat.mod_lt m hP)
    have hx_eq : x = m % P + (x / P) * P := by
      have := Nat.div_add_mod x P
      rw [Nat.mul_comm, hx_mod] at this; omega
    have hm_eq : m = m % P + (m / P) * P := by
      have := Nat.div_add_mod m P
      rw [Nat.mul_comm] at this; omega
    have h_h2x1 : h (2 * m + 1) = g_per (2 * x + 1) := by
      dsimp only [h]
      have heq1 : (2 * m + 1) + N₀ * P = (2 * (m % P) + 1 + N₀ * P) + (2 * (m / P)) * P := by
        have : 2 * m + 1 = 2 * (m % P) + 1 + (2 * (m / P)) * P := by
          conv => lhs; lhs; rw [hm_eq]
          rw [Nat.mul_add, Nat.mul_assoc]; omega
        omega
      have heq2 : (2 * x + 1) + N₀ * P = (2 * (m % P) + 1 + N₀ * P) + (2 * (x / P)) * P := by
        have : 2 * x + 1 = 2 * (m % P) + 1 + (2 * (x / P)) * P := by
          conv => lhs; lhs; rw [hx_eq]
          rw [Nat.mul_add, Nat.mul_assoc]; omega
        omega
      have ha := gper_step_mul g_per hper (2 * (m / P)) (2 * (m % P) + 1 + N₀ * P) (by omega)
      have hb := gper_step_mul g_per hper (2 * (x / P)) (2 * (m % P) + 1 + N₀ * P) (by omega)
      have hc := gper_step_mul g_per hper N₀ (2 * x + 1) (by omega)
      rw [← heq1] at ha
      rw [← heq2] at hb
      rw [ha, ← hb, hc]
    have h_h3x2 : h (3 * m + 2) = g_per (3 * x + 2) := by
      dsimp only [h]
      have heq1 : (3 * m + 2) + N₀ * P = (3 * (m % P) + 2 + N₀ * P) + (3 * (m / P)) * P := by
        have : 3 * m + 2 = 3 * (m % P) + 2 + (3 * (m / P)) * P := by
          conv => lhs; lhs; rw [hm_eq]
          rw [Nat.mul_add, Nat.mul_assoc]; omega
        omega
      have heq2 : (3 * x + 2) + N₀ * P = (3 * (m % P) + 2 + N₀ * P) + (3 * (x / P)) * P := by
        have : 3 * x + 2 = 3 * (m % P) + 2 + (3 * (x / P)) * P := by
          conv => lhs; lhs; rw [hx_eq]
          rw [Nat.mul_add, Nat.mul_assoc]; omega
        omega
      have ha := gper_step_mul g_per hper (3 * (m / P)) (3 * (m % P) + 2 + N₀ * P) (by omega)
      have hb := gper_step_mul g_per hper (3 * (x / P)) (3 * (m % P) + 2 + N₀ * P) (by omega)
      have hc := gper_step_mul g_per hper N₀ (3 * x + 2) (by omega)
      rw [← heq1] at ha
      rw [← heq2] at hb
      rw [ha, ← hb, hc]
    rw [h_h2x1, h_h3x2, ← hagree (2 * x + 1) (by omega) hn2, ← hagree (3 * x + 2) (by omega) hn3,
        hodd x]
  have hconst := coupled_eventuallyPeriodic_const h hh_even hh_odd hP hh_per
  refine ⟨h 1, ?_, ?_⟩
  · intro n hn
    have heq := gper_step_mul g_per hper (N₀ + 1) n hn
    have hge : 1 ≤ n + (N₀ + 1) * P - N₀ * P := by
      have : P ≤ (N₀ + 1) * P - N₀ * P := by rw [Nat.add_mul, Nat.one_mul]; omega
      omega
    have hsplit : n + (N₀ + 1) * P = (n + (N₀ + 1) * P - N₀ * P) + N₀ * P := by
      have : N₀ * P ≤ (N₀ + 1) * P := Nat.mul_le_mul_right P (by omega)
      omega
    rw [← heq, hsplit]
    exact hconst _ hge
  · intro n hn hne
    rw [hagree n hn hne]
    have heq := gper_step_mul g_per hper (N₀ + 1) n hn
    have hge : 1 ≤ n + (N₀ + 1) * P - N₀ * P := by
      have : P ≤ (N₀ + 1) * P - N₀ * P := by rw [Nat.add_mul, Nat.one_mul]; omega
      omega
    have hsplit : n + (N₀ + 1) * P = (n + (N₀ + 1) * P - N₀ * P) + N₀ * P := by
      have : N₀ * P ≤ (N₀ + 1) * P := Nat.mul_le_mul_right P (by omega)
      omega
    rw [← heq, hsplit]
    exact hconst _ hge

private theorem coupled_iter_pow2_m64 {α : Type _} (g : Nat → α)
    (heven : ∀ m : Nat, 1 ≤ m → g (2 * m) = g m) :
    ∀ a n : Nat, 1 ≤ n → g (2 ^ a * n) = g n := by
  intro a
  induction a with
  | zero => intro n _; simp
  | succ a ih =>
    intro n hn
    have hmul : 2 ^ (a + 1) * n = 2 * (2 ^ a * n) := by rw [Nat.pow_succ]; ac_rfl
    have hpos : 1 ≤ 2 ^ a * n := Nat.mul_pos (Nat.pow_pos (by decide)) hn
    rw [hmul, heven (2 ^ a * n) hpos, ih n hn]

private theorem twoAdic_factor_m64 : ∀ n : Nat, 1 ≤ n →
    ∃ v u : Nat, 1 ≤ u ∧ u % 2 = 1 ∧ n = 2 ^ v * u := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    by_cases hev : n % 2 = 0
    · have hhalf_pos : 1 ≤ n / 2 := by omega
      have hhalf_lt : n / 2 < n := by omega
      obtain ⟨v, u, hu_pos, hu_odd, heq⟩ := ih (n / 2) hhalf_lt hhalf_pos
      refine ⟨v + 1, u, hu_pos, hu_odd, ?_⟩
      have h2 : n = 2 * (n / 2) := by omega
      rw [h2, heq, Nat.pow_succ]; ac_rfl
    · exact ⟨0, n, hn, by omega, by simp⟩

/-- **`S3-A2.1` (Part 2 — Zero-Density `2-3`-Escapable Quasi-Periodic Collapse)**:
    If `E` has natural density zero and satisfies `Has23Escape N₀ E`, then any quasi-periodic
    coupled Collatz sequence `g` with defect set `E` collapses globally to `g n = g 1` on `Nat ≥ 1`. -/
theorem coupled_quasiPeriodic_zeroDensity_collapse {α : Type _}
    (g g_per : Nat → α) (P N₀ : Nat) (E : Nat → Prop) [DecidablePred E]
    (heven : ∀ m : Nat, 1 ≤ m → g (2 * m) = g m)
    (hodd : ∀ m : Nat, g (2 * m + 1) = g (3 * m + 2))
    (hqp : IsQuasiPeriodicWithDefect g g_per P N₀ E)
    (hden0 : HasNaturalDensityZero E)
    (hesc : Has23Escape N₀ E) :
    ∀ n : Nat, 1 ≤ n → g n = g 1 := by
  have hden : HasSmallDensityForPeriod E P := by
    obtain ⟨X₀, hX₀⟩ := hden0 (16 * P + 1) (by omega)
    refine ⟨max X₀ 1, fun X hX => ?_⟩
    have hle := hX₀ X (Nat.le_trans (Nat.le_max_left _ 1) hX)
    have hX1 : 1 ≤ X := Nat.le_trans (Nat.le_max_right X₀ 1) hX
    rcases Nat.eq_or_lt_of_le (Nat.zero_le (countPred E X)) with h0 | hpos
    · rw [← h0, Nat.mul_zero]; omega
    · rw [Nat.add_mul, Nat.one_mul] at hle
      omega
  obtain ⟨c, _, hgc⟩ := coupled_quasiPeriodic_background_collapse g g_per P N₀ E heven hodd hqp hden
  have h_n3 : ∀ y : Nat, 1 ≤ y → y % 3 ≠ 0 → g y = c := by
    intro y hy hy3
    obtain ⟨a, ha_N, hcases⟩ := hesc y hy hy3
    have h2ay := coupled_iter_pow2_m64 g heven a y hy
    rcases hcases with hnot | ⟨m, hm_N, hnm, h3m2⟩
    · rw [← h2ay]
      exact hgc (2 ^ a * y) ha_N hnot
    · rw [← h2ay, ← h3m2, ← hodd m]
      exact hgc (2 * m + 1) hm_N hnm
  have h_all : ∀ n : Nat, 1 ≤ n → g n = c := by
    intro n hn
    obtain ⟨v, u, hu_pos, hu_odd, hnu⟩ := twoAdic_factor_m64 n hn
    rw [hnu, coupled_iter_pow2_m64 g heven v u hu_pos]
    by_cases h3 : u % 3 = 0
    · let m := u / 2
      have hm_eq : u = 2 * m + 1 := by omega
      rw [hm_eq, hodd m]
      exact h_n3 (3 * m + 2) (by omega) (by omega)
    · exact h_n3 u hu_pos h3
  intro n hn
  rw [h_all n hn, h_all 1 (by decide)]

/-! ## Part A2.2: Non-Rational Witness `∑ z^{2^k}` & Dual-Char Collapse Specializations -/

/-- Decidable test `isPow2Bool n = true ↔ ∃ k, n = 2 ^ k`. -/
def isPow2Bool : Nat → Bool
  | 0 => false
  | 1 => true
  | n + 2 => if (n + 2) % 2 = 0 then isPow2Bool ((n + 2) / 2) else false
decreasing_by all_goals omega

def EPow2 (n : Nat) : Prop := isPow2Bool n = true

instance (n : Nat) : Decidable (EPow2 n) :=
  inferInstanceAs (Decidable (isPow2Bool n = true))

/-- Lacunary non-rational binary series `∑_{k ≥ 0} z^{2^k} ∈ 𝔽₂[[z]]`. -/
def gLac : FPS2 := fun n => isPow2Bool n

private theorem isPow2Bool_pow2 : ∀ k : Nat, isPow2Bool (2 ^ k) = true := by
  intro k
  induction k with
  | zero => rw [Nat.pow_zero]; simp [isPow2Bool]
  | succ k ih =>
    have h2 : 2 ^ (k + 1) = (2 ^ (k + 1) - 2) + 2 := by
      have : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
      rw [Nat.pow_succ]; omega
    conv => lhs; rw [h2]
    unfold isPow2Bool
    have hev : ((2 ^ (k + 1) - 2) + 2) % 2 = 0 := by rw [← h2, Nat.pow_succ]; omega
    have hdiv : ((2 ^ (k + 1) - 2) + 2) / 2 = 2 ^ k := by rw [← h2, Nat.pow_succ]; omega
    rw [if_pos hev, hdiv]
    exact ih

private theorem isPow2Bool_eq_true_iff : ∀ n : Nat, isPow2Bool n = true ↔ ∃ k : Nat, n = 2 ^ k := by
  intro n
  constructor
  · induction n using Nat.strongRecOn with
    | _ n ih =>
      intro hn
      cases n with
      | zero => simp [isPow2Bool] at hn
      | succ n =>
        cases n with
        | zero => exact ⟨0, by decide⟩
        | succ n =>
          unfold isPow2Bool at hn
          by_cases hev : (n + 2) % 2 = 0
          · rw [if_pos hev] at hn
            obtain ⟨k, hk⟩ := ih ((n + 2) / 2) (by omega) hn
            refine ⟨k + 1, ?_⟩
            rw [Nat.pow_succ]; omega
          · rw [if_neg hev] at hn
            contradiction
  · rintro ⟨k, rfl⟩
    exact isPow2Bool_pow2 k

private theorem countPred_EPow2_pow2 : ∀ k : Nat, countPred EPow2 (2 ^ k) = k := by
  intro k
  induction k with
  | zero => rw [Nat.pow_zero]; simp [countPred, EPow2, isPow2Bool]
  | succ k ih =>
    have hstep : countPred EPow2 (2 ^ (k + 1)) = countPred EPow2 (2 ^ k + 1) := by
      apply Nat.le_antisymm
      · have hgen : ∀ n : Nat, 2 ^ k + 1 ≤ n → n ≤ 2 ^ (k + 1) →
            countPred EPow2 n = countPred EPow2 (2 ^ k + 1) := by
          intro n h1 h2
          induction n with
          | zero => omega
          | succ n ihn =>
            rcases Nat.eq_or_lt_of_le h1 with heq | hlt
            · rw [heq]
            · simp only [countPred]
              have hnot : ¬ EPow2 n := by
                intro hp
                obtain ⟨m, hm⟩ := (isPow2Bool_eq_true_iff n).mp hp
                rcases Nat.lt_or_ge k m with hkm | hmk
                · have hle : 2 ^ (k + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) hkm
                  omega
                · have hle : 2 ^ m ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hmk
                  omega
              rw [if_neg hnot, Nat.add_zero]
              exact ihn (by omega) (by omega)
        exact Nat.le_of_eq (hgen (2 ^ (k + 1)) (by rw [Nat.pow_succ]; have := Nat.pow_pos (by decide : 0 < 2) (n := k); omega) (Nat.le_refl _))
      · exact countPred_mono EPow2 (by rw [Nat.pow_succ]; have := Nat.pow_pos (by decide : 0 < 2) (n := k); omega)
    rw [hstep]
    simp only [countPred, ih]
    have hpow : EPow2 (2 ^ k) := isPow2Bool_pow2 k
    rw [if_pos hpow]

private theorem exists_pow2_sandwich_m64 : ∀ X : Nat, 1 ≤ X →
    ∃ k : Nat, 2 ^ k ≤ X ∧ X < 2 ^ (k + 1) := by
  intro X hX
  induction X with
  | zero => omega
  | succ X ih =>
    cases X with
    | zero => exact ⟨0, by decide, by decide⟩
    | succ X' =>
      obtain ⟨k, h1, h2⟩ := ih (by omega)
      rcases Nat.lt_or_ge (X' + 1 + 1) (2 ^ (k + 1)) with hlt | hge
      · exact ⟨k, by omega, hlt⟩
      · have heq : X' + 1 + 1 = 2 ^ (k + 1) := by omega
        refine ⟨k + 1, by omega, ?_⟩
        rw [heq, Nat.pow_succ]
        have := Nat.pow_pos (by decide : 0 < 2) (n := k + 1)
        omega

private theorem mul_linear_le_pow2_m64 (M : Nat) :
    ∀ k : Nat, 2 * M + 4 ≤ k → M * (k + 1) ≤ 2 ^ k := by
  have hbase : M * (2 * M + 4 + 1) ≤ 2 ^ (2 * M + 4) := by
    induction M with
    | zero => decide
    | succ M ih =>
      have h4M7 : 4 * M + 7 ≤ 3 * 2 ^ (2 * M + 4) := by
        clear ih
        induction M with
        | zero => decide
        | succ M ih2 =>
          have hpow : 2 ^ (2 * (M + 1) + 4) = 4 * 2 ^ (2 * M + 4) := by
            rw [show 2 * (M + 1) + 4 = (2 * M + 4) + 2 by omega, Nat.pow_add,
                show (2 ^ 2 : Nat) = 4 by decide, Nat.mul_comm]
          rw [hpow]; omega
      have hLHS : (M + 1) * (2 * (M + 1) + 4 + 1) = M * (2 * M + 4 + 1) + (4 * M + 7) := by
        rw [show 2 * (M + 1) + 4 + 1 = (2 * M + 4 + 1) + 2 by omega, Nat.add_mul, Nat.mul_add, Nat.one_mul]
        omega
      have hRHS : 2 ^ (2 * (M + 1) + 4) = 4 * 2 ^ (2 * M + 4) := by
        rw [show 2 * (M + 1) + 4 = (2 * M + 4) + 2 by omega, Nat.pow_add,
            show (2 ^ 2 : Nat) = 4 by decide, Nat.mul_comm]
      rw [hLHS, hRHS]
      omega
  intro k hk
  have hdiff : ∃ d : Nat, k = (2 * M + 4) + d := ⟨k - (2 * M + 4), by omega⟩
  rcases hdiff with ⟨d, rfl⟩
  induction d with
  | zero => simpa using hbase
  | succ d ih =>
    have hlt : M * ((2 * M + 4 + d) + 1 + 1) ≤ 2 * (M * ((2 * M + 4 + d) + 1)) := by
      have h1 : (2 * M + 4 + d) + 1 + 1 ≤ 2 * ((2 * M + 4 + d) + 1) := by omega
      have h2 := Nat.mul_le_mul_left M h1
      rwa [← Nat.mul_assoc, Nat.mul_comm M 2, Nat.mul_assoc] at h2
    have h2pow : 2 ^ (2 * M + 4 + (d + 1)) = 2 * 2 ^ (2 * M + 4 + d) := by
      rw [← Nat.add_assoc, Nat.pow_succ]; ac_rfl
    rw [h2pow, show (2 * M + 4 + (d + 1) + 1) = (2 * M + 4 + d) + 1 + 1 by omega]
    omega

private theorem pow2_odd_mod3_eq2 : ∀ t : Nat, (2 ^ (2 * t + 1)) % 3 = 2 := by
  intro t
  induction t with
  | zero => decide
  | succ t ih =>
    have h1 : 2 ^ (2 * (t + 1) + 1) = 4 * 2 ^ (2 * t + 1) := by
      rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by omega, Nat.pow_add,
          show (2 ^ 2 : Nat) = 4 by decide, Nat.mul_comm]
    rw [h1]; omega

/-- **`S3-A2.2`**: `gLac` (`∑ z^{2^k}`) is strictly non-eventually-periodic (`¬ EventuallyPeriodic`),
    its support `EPow2` satisfies `HasNaturalDensityZero` and `Has23Escape 1`, and any
    quasi-periodic coupled solution in `FPS2.CollatzEq`, `FPS3.CollatzDiffEq`,
    `FPSZ.Char0CollatzEq`, or `CartierMahler.IsFixedShift` with small-density or zero-density
    `2-3`-escapable defect collapses to a constant. -/
theorem lacunary_pow2_strictly_non_eventually_periodic_and_collapses :
    (¬ ∃ N₀ P : Nat, 1 ≤ P ∧ ∀ n : Nat, N₀ ≤ n → gLac (n + P) = gLac n) ∧
    HasNaturalDensityZero EPow2 ∧
    Has23Escape 1 EPow2 ∧
    (∀ (g g_per : FPS2) (P N₀ : Nat) (E : Nat → Prop) [DecidablePred E],
      g 0 = false → FPS2.CollatzEq g →
      IsQuasiPeriodicWithDefect g g_per P N₀ E →
      HasNaturalDensityZero E → Has23Escape N₀ E →
      ∀ n : Nat, 1 ≤ n → g n = g 1) ∧
    (∀ (g g_per : FPS3) (P N₀ : Nat) (E : Nat → Prop) [DecidablePred E],
      g 0 = 0 → FPS3.CollatzDiffEq g →
      IsQuasiPeriodicWithDefect g g_per P N₀ E →
      HasNaturalDensityZero E → Has23Escape N₀ E →
      ∀ n : Nat, 1 ≤ n → g n = g 1) ∧
    (∀ (a a_per : FPSZ) (P N₀ : Nat) (E : Nat → Prop) [DecidablePred E],
      a 0 = 0 → FPSZ.Char0CollatzEq a →
      IsQuasiPeriodicWithDefect a a_per P N₀ E →
      HasNaturalDensityZero E → Has23Escape N₀ E →
      ∀ n : Nat, 1 ≤ n → a n = a 1) ∧
    (∀ (F f_per : FPS3) (P N₀ : Nat) (E : Nat → Prop) [DecidablePred E],
      CartierMahler.IsFixedShift F →
      IsQuasiPeriodicWithDefect (fun k => F (k + 1)) f_per P N₀ E →
      HasNaturalDensityZero E → Has23Escape N₀ E →
      ∀ n : Nat, 1 ≤ n → F (n + 1) = F 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨N₀, P, hP, hper⟩
    let k := max N₀ P + 1
    have hNk : N₀ ≤ 2 ^ k := by
      have h1 : N₀ ≤ k := by dsimp only [k]; have := Nat.le_max_left N₀ P; omega
      exact Nat.le_trans h1 (Nat.le_of_lt (pow2_gt_self_m64 k))
    have hPk : P < 2 ^ k := by
      have h1 : P < k := by dsimp only [k]; have := Nat.le_max_right N₀ P; omega
      exact Nat.lt_of_lt_of_le h1 (Nat.le_of_lt (pow2_gt_self_m64 k))
    have heq := hper (2 ^ k) hNk
    have ht1 : gLac (2 ^ k) = true := isPow2Bool_pow2 k
    rw [ht1] at heq
    obtain ⟨m, hm⟩ := (isPow2Bool_eq_true_iff (2 ^ k + P)).mp heq
    have hlt1 : 2 ^ k < 2 ^ m := by omega
    have hlt2 : 2 ^ m < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    have hkm : k < m := by
      rcases Nat.lt_or_ge k m with hok | hbad
      · exact hok
      · have := Nat.pow_le_pow_right (by decide : 0 < 2) hbad; omega
    have hmk1 : m < k + 1 := by
      rcases Nat.lt_or_ge m (k + 1) with hok | hbad
      · exact hok
      · have := Nat.pow_le_pow_right (by decide : 0 < 2) hbad; omega
    omega
  · intro M hM
    refine ⟨2 ^ (2 * M + 4), fun X hX => ?_⟩
    have hX_pos : 1 ≤ X := Nat.le_trans (Nat.pow_pos (by decide)) hX
    obtain ⟨k, h2k_le, hX_lt⟩ := exists_pow2_sandwich_m64 X hX_pos
    have hk_ge : 2 * M + 4 ≤ k := by
      rcases Nat.lt_or_ge k (2 * M + 4) with hbad | hok
      · exfalso
        have : 2 ^ (k + 1) ≤ 2 ^ (2 * M + 4) := Nat.pow_le_pow_right (by decide : 0 < 2) hbad
        omega
      · exact hok
    have hcnt : countPred EPow2 X ≤ k + 1 := by
      have h1 := countPred_mono EPow2 (Nat.le_of_lt hX_lt)
      rw [countPred_EPow2_pow2] at h1
      exact h1
    have hM_le := mul_linear_le_pow2_m64 M k hk_ge
    exact Nat.le_trans (Nat.mul_le_mul_left M hcnt) (Nat.le_trans hM_le h2k_le)
  · intro y hy hy3
    by_cases hpow : EPow2 y
    · obtain ⟨r, rfl⟩ := (isPow2Bool_eq_true_iff y).mp hpow
      let s := max r 5
      let t := if s % 2 = 1 then s else s + 1
      let a := t - r
      have hs_ge5 : 5 ≤ s := Nat.le_max_right r 5
      have hr_le_s : r ≤ s := Nat.le_max_left r 5
      have ht_ge_s : s ≤ t := by dsimp only [t]; split <;> omega
      have ht_odd : t % 2 = 1 := by dsimp only [t]; split <;> omega
      have ha_add : r + a = t := by dsimp only [a]; omega
      have ht_ge5 : 5 ≤ t := by omega
      have hpow_eq : 2 ^ a * 2 ^ r = 2 ^ t := by rw [← Nat.pow_add, Nat.add_comm a r, ha_add]
      have h2t_ge32 : 32 ≤ 2 ^ t := by
        have : 2 ^ 5 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide : 0 < 2) ht_ge5
        omega
      have h2t_mod3 : 2 ^ t % 3 = 2 := by
        rw [show t = 2 * (t / 2) + 1 by omega]
        exact pow2_odd_mod3_eq2 (t / 2)
      let m := (2 ^ t - 2) / 3
      have haux : ∀ X : Nat, 32 ≤ X → X % 3 = 2 → 3 * ((X - 2) / 3) + 2 = X ∧ 10 ≤ (X - 2) / 3 := by
        intro X h1 h2; omega
      have haux_t := haux (2 ^ t) h2t_ge32 h2t_mod3
      have h3m2 : 3 * m + 2 = 2 ^ a * 2 ^ r := by rw [hpow_eq]; exact haux_t.1
      have hm_ge10 : 10 ≤ m := haux_t.2
      have hm_not : ¬ EPow2 (2 * m + 1) := by
        intro hp
        obtain ⟨k, hk⟩ := (isPow2Bool_eq_true_iff (2 * m + 1)).mp hp
        cases k with
        | zero => omega
        | succ k => rw [Nat.pow_succ] at hk; omega
      exact ⟨a, by rw [hpow_eq]; omega, Or.inr ⟨m, by omega, hm_not, h3m2⟩⟩
    · exact ⟨0, by simp; exact hy, Or.inl (by simp [hpow])⟩
  · intro g g_per P N₀ E _ hg0 heq hqp hden0 hesc
    have hinv : IsTInvariant (fun n => g n = true) := (FPS2.collatzEq_iff_isTInvariant g hg0).mp heq
    have hc := (isTInvariant_iff_coupled (fun n => g n = true)).mp hinv
    have heven : ∀ m : Nat, 1 ≤ m → g (2 * m) = g m := by
      intro m hm; have hiff := hc.1 m hm
      cases h2 : g (2 * m) <;> cases h1 : g m <;> simp [h2, h1] at hiff ⊢
    have hodd : ∀ m : Nat, g (2 * m + 1) = g (3 * m + 2) := by
      intro m; have hiff := hc.2 m
      cases h2 : g (2 * m + 1) <;> cases h1 : g (3 * m + 2) <;> simp [h2, h1] at hiff ⊢
    exact coupled_quasiPeriodic_zeroDensity_collapse g g_per P N₀ E heven hodd hqp hden0 hesc
  · intro g g_per P N₀ E _ hg0 heq hqp hden0 hesc
    have hc := (FPS3.collatzDiffEq_iff_coupled g hg0).mp heq
    exact coupled_quasiPeriodic_zeroDensity_collapse g g_per P N₀ E hc.1 hc.2 hqp hden0 hesc
  · intro a a_per P N₀ E _ ha0 heq hqp hden0 hesc
    have hc := (FPSZ.char0Eq_iff_coupled a ha0).mp heq
    exact coupled_quasiPeriodic_zeroDensity_collapse a a_per P N₀ E hc.1 hc.2 hqp hden0 hesc
  · intro F f_per P N₀ E _ hfix hqp hden0 hesc
    rcases hfix with ⟨hF0, hF1, hM⟩
    have hc := (CartierMahler.isFixedShift_iff_coupled F hF0 hF1).mp ⟨hF0, hF1, hM⟩
    let g : Nat → Fin 3 := fun k => F (k + 1)
    have heven : ∀ m : Nat, 1 ≤ m → g (2 * m) = g m := fun m hm => hc.1 m hm
    have hodd : ∀ m : Nat, g (2 * m + 1) = g (3 * m + 2) := by
      intro m; dsimp only [g]
      have h1 : 2 * m + 1 + 1 = 2 * m + 2 := by omega
      have h2 : 3 * m + 2 + 1 = 3 * m + 3 := by omega
      rw [h1, h2]; exact hc.2 m
    exact coupled_quasiPeriodic_zeroDensity_collapse g f_per P N₀ E heven hodd hqp hden0 hesc

end CollatzResearch
