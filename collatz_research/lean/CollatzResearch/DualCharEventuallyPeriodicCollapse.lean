import CollatzResearch.Core
import CollatzResearch.DualCharSeries
import CollatzResearch.CartierMahler

/-!
# Round 2 Draft 1 (Route A1): Rational & Eventually Periodic Solution Collapse

Pure `Init` Lean 4 formalization (zero Mathlib, zero `sorryAx`, zero custom axioms,
zero `native_decide`, zero enumeration) of:
1. `coupled_eventuallyPeriodic_const`: Any eventually periodic sequence `g : Nat → α`
   satisfying the coupled Collatz invariance equations `g (2*m) = g m` (`1 ≤ m`) and
   `g (2*m + 1) = g (3*m + 2)` is constant on `Nat ≥ 1`.
2. `FPS2.collatzEq_eventuallyPeriodic_const`: Specialization to `𝔽₂[[z]]` Artin–Schreier solutions.
3. `FPS3.collatzDiffEq_eventuallyPeriodic_const`: Specialization to `𝔽₃[[z]]` Diff-Mahler solutions.
4. `CartierMahler.isFixedShift_eventuallyPeriodic_const`: Specialization to `CartierMahler.IsFixedShift`.
-/

namespace CollatzResearch

private theorem pow2_gt_self_r2 (a : Nat) : a < 2 ^ a := by
  induction a with
  | zero => decide
  | succ a ih =>
    have hp : 1 ≤ 2 ^ a := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]
    omega

private theorem coupled_iter_pow2 {α : Type _} (g : Nat → α)
    (heven : ∀ m : Nat, 1 ≤ m → g (2 * m) = g m) :
    ∀ a n : Nat, 1 ≤ n → g (2 ^ a * n) = g n := by
  intro a
  induction a with
  | zero => intro n _; simp
  | succ a ih =>
    intro n hn
    have hmul : 2 ^ (a + 1) * n = 2 * (2 ^ a * n) := by
      rw [Nat.pow_succ]; ac_rfl
    have hpos : 1 ≤ 2 ^ a * n := Nat.mul_pos (Nat.pow_pos (by decide)) hn
    rw [hmul, heven (2 ^ a * n) hpos, ih n hn]

private theorem eventuallyPeriodic_step_mul {α : Type _} (g : Nat → α)
    {N₀ P : Nat} (hper : ∀ n : Nat, N₀ ≤ n → g (n + P) = g n) :
    ∀ t n : Nat, N₀ ≤ n → g (n + t * P) = g n := by
  intro t
  induction t with
  | zero => intro n _; simp
  | succ t ih =>
    intro n hn
    have hadd : n + (t + 1) * P = (n + t * P) + P := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rw [hadd, hper (n + t * P) (by omega), ih n hn]

private theorem strip_pow2_period {α : Type _} (g : Nat → α)
    (heven : ∀ m : Nat, 1 ≤ m → g (2 * m) = g m) :
    ∀ v Q : Nat, (∀ n : Nat, 1 ≤ n → g (n + 2 ^ v * Q) = g n) →
      ∀ n : Nat, 1 ≤ n → g (n + Q) = g n := by
  intro v
  induction v with
  | zero =>
    intro Q hper n hn
    simpa using hper n hn
  | succ v ih =>
    intro Q hper n hn
    apply ih Q
    intro m hm
    have h2m : 1 ≤ 2 * m := by omega
    have hstep := hper (2 * m) h2m
    have heq1 : 2 * m + 2 ^ (v + 1) * Q = 2 * (m + 2 ^ v * Q) := by
      rw [Nat.pow_succ, Nat.mul_add]; ac_rfl
    rw [heq1, heven (m + 2 ^ v * Q) (by omega), heven m hm] at hstep
    exact hstep
    exact hn

private theorem factor_pow2_odd_r2 :
    ∀ P : Nat, 1 ≤ P → ∃ v P₀ : Nat, 1 ≤ P₀ ∧ P₀ % 2 = 1 ∧ P = 2 ^ v * P₀ := by
  intro P
  induction P using Nat.strongRecOn with
  | _ P ih =>
    intro hP
    by_cases hodd : P % 2 = 1
    · exact ⟨0, P, hP, hodd, by simp⟩
    · have hhalf_lt : P / 2 < P := by omega
      have hhalf_ge : 1 ≤ P / 2 := by omega
      obtain ⟨v, P₀, hP₀_pos, hP₀_odd, hfac⟩ := ih (P / 2) hhalf_lt hhalf_ge
      refine ⟨v + 1, P₀, hP₀_pos, hP₀_odd, ?_⟩
      have hP_eq : P = 2 * (P / 2) := by omega
      rw [hP_eq, hfac, Nat.pow_succ]
      ac_rfl

private theorem factor_pow3_not_dvd3_r2 :
    ∀ P₀ : Nat, 1 ≤ P₀ → ∃ w P₁ : Nat, 1 ≤ P₁ ∧ P₁ % 3 ≠ 0 ∧ P₀ = 3 ^ w * P₁ := by
  intro P₀
  induction P₀ using Nat.strongRecOn with
  | _ P₀ ih =>
    intro hP₀
    by_cases h3 : P₀ % 3 = 0
    · have hthird_lt : P₀ / 3 < P₀ := by omega
      have hthird_ge : 1 ≤ P₀ / 3 := by omega
      obtain ⟨w, P₁, hP₁_pos, hP₁_n3, hfac⟩ := ih (P₀ / 3) hthird_lt hthird_ge
      refine ⟨w + 1, P₁, hP₁_pos, hP₁_n3, ?_⟩
      have hP_eq : P₀ = 3 * (P₀ / 3) := by omega
      rw [hP_eq, hfac, Nat.pow_succ]
      ac_rfl
    · exact ⟨0, P₀, hP₀, h3, by simp⟩

private theorem strip_pow3_period {α : Type _} (g : Nat → α)
    (h3x1 : ∀ x : Nat, 1 ≤ x → g (3 * x + 1) = g x) :
    ∀ w Q : Nat, (∀ n : Nat, 1 ≤ n → g (n + 3 ^ w * Q) = g n) →
      ∀ n : Nat, 1 ≤ n → g (n + Q) = g n := by
  intro w
  induction w with
  | zero =>
    intro Q hper n hn
    simpa using hper n hn
  | succ w ih =>
    intro Q hper n hn
    apply ih Q
    intro m hm
    have hstep := hper (3 * m + 1) (by omega)
    have heq1 : 3 * m + 1 + 3 ^ (w + 1) * Q = 3 * (m + 3 ^ w * Q) + 1 := by
      rw [Nat.pow_succ, Nat.mul_add]; ac_rfl
    rw [heq1, h3x1 (m + 3 ^ w * Q) (by omega), h3x1 m hm] at hstep
    exact hstep
    exact hn

/-- Generic coupled T-invariance collapse for eventually periodic sequences. -/
theorem coupled_eventuallyPeriodic_const {α : Type _} (g : Nat → α)
    (heven : ∀ m : Nat, 1 ≤ m → g (2 * m) = g m)
    (hodd : ∀ m : Nat, g (2 * m + 1) = g (3 * m + 2))
    {N₀ P : Nat} (hP : 1 ≤ P) (hper : ∀ n : Nat, N₀ ≤ n → g (n + P) = g n) :
    ∀ n : Nat, 1 ≤ n → g n = g 1 := by
  -- Step 1: eliminate pre-period N₀
  have hpure_P : ∀ n : Nat, 1 ≤ n → g (n + P) = g n := by
    intro n hn
    let a := N₀ + 1
    have h2a_ge : N₀ ≤ 2 ^ a * n := by
      have hlt := pow2_gt_self_r2 N₀
      have hpow : 2 ^ a = 2 * 2 ^ N₀ := by dsimp only [a]; rw [Nat.pow_succ]; ac_rfl
      have h1 : N₀ ≤ 2 ^ a := by rw [hpow]; omega
      have h2 : 2 ^ a ≤ 2 ^ a * n := Nat.le_mul_of_pos_right _ hn
      omega
    have hmul := eventuallyPeriodic_step_mul g hper (2 ^ a) (2 ^ a * n) h2a_ge
    have heq : 2 ^ a * n + 2 ^ a * P = 2 ^ a * (n + P) := by rw [Nat.mul_add]
    rw [heq] at hmul
    rw [coupled_iter_pow2 g heven a (n + P) (by omega),
        coupled_iter_pow2 g heven a n hn] at hmul
    exact hmul
  -- Step 2: strip powers of 2 from P
  obtain ⟨v, P₀, hP₀_pos, hP₀_odd, hP_fac⟩ := factor_pow2_odd_r2 P hP
  have hpure_P₀ : ∀ n : Nat, 1 ≤ n → g (n + P₀) = g n := by
    apply strip_pow2_period g heven v P₀
    intro n hn
    rw [← hP_fac]
    exact hpure_P n hn
  -- Step 3: derive g (3*x + 1) = g x for all x ≥ 1
  have h3x1 : ∀ x : Nat, 1 ≤ x → g (3 * x + 1) = g x := by
    intro x hx
    by_cases hx_odd : x % 2 = 1
    · let m := x / 2
      have hx_eq : x = 2 * m + 1 := by omega
      have h2_eq : 3 * x + 1 = 2 * (3 * m + 2) := by omega
      rw [h2_eq, heven (3 * m + 2) (by omega), ← hodd m, ← hx_eq]
    · have hx_even : x % 2 = 0 := by omega
      have hy_odd : (x + P₀) % 2 = 1 := by omega
      let m := (x + P₀) / 2
      have hy_eq : x + P₀ = 2 * m + 1 := by omega
      have h2_eq : 3 * (x + P₀) + 1 = 2 * (3 * m + 2) := by omega
      have hstep1 : g (3 * (x + P₀) + 1) = g (x + P₀) := by
        calc g (3 * (x + P₀) + 1) = g (2 * (3 * m + 2)) := by rw [h2_eq]
          _ = g (3 * m + 2) := heven (3 * m + 2) (by omega)
          _ = g (2 * m + 1) := (hodd m).symm
          _ = g (x + P₀) := by rw [hy_eq]
      have hper3 : g ((3 * x + 1) + 3 * P₀) = g (3 * x + 1) :=
        eventuallyPeriodic_step_mul g (N₀ := 1) hpure_P₀ 3 (3 * x + 1) (by omega)
      have hadd_eq : 3 * (x + P₀) + 1 = (3 * x + 1) + 3 * P₀ := by omega
      rw [hadd_eq] at hstep1
      rw [hper3, hpure_P₀ x hx] at hstep1
      exact hstep1
  -- Step 4: strip powers of 3 from P₀
  obtain ⟨w, P₁, hP₁_pos, hP₁_n3, hP₀_fac⟩ := factor_pow3_not_dvd3_r2 P₀ hP₀_pos
  have hP₁_odd : P₁ % 2 = 1 := by
    by_cases he : P₁ % 2 = 0
    · have hmod : (3 ^ w * P₁) % 2 = ((3 ^ w % 2) * (P₁ % 2)) % 2 := Nat.mul_mod _ _ _
      rw [he, Nat.mul_zero, Nat.zero_mod, ← hP₀_fac] at hmod
      omega
    · omega
  have hpure_P₁ : ∀ n : Nat, 1 ≤ n → g (n + P₁) = g n := by
    apply strip_pow3_period g h3x1 w P₁
    intro n hn
    rw [← hP₀_fac]
    exact hpure_P₀ n hn
  -- Step 5: g (6*x + 1) = g (6*x + 2)
  have h6eq : ∀ x : Nat, 1 ≤ x → g (6 * x + 1) = g (6 * x + 2) := by
    intro x hx
    have h1 : g (6 * x + 1) = g (2 * x) := by
      have he : 6 * x + 1 = 3 * (2 * x) + 1 := by omega
      rw [he, h3x1 (2 * x) (by omega)]
    have h2 : g (6 * x + 2) = g (3 * x + 1) := by
      have he : 6 * x + 2 = 2 * (3 * x + 1) := by omega
      rw [he, heven (3 * x + 1) (by omega)]
    rw [h1, h2, heven x hx, h3x1 x hx]
  -- Step 6: explicit Nat inverse of 6 mod P₁
  have hinv6 : ∃ u k_u : Nat, 1 ≤ u ∧ 6 * u = k_u * P₁ + 1 := by
    have hrem : P₁ % 6 = 1 ∨ P₁ % 6 = 5 := by omega
    rcases hrem with h1 | h5
    · refine ⟨(5 * P₁ + 1) / 6, 5, by omega, by omega⟩
    · refine ⟨(P₁ + 1) / 6, 1, by omega, by omega⟩
  rcases hinv6 with ⟨u, k_u, hu_pos, h6u⟩
  have hstep_one : ∀ n : Nat, 1 ≤ n → g (n + 1) = g n := by
    intro n hn
    let x := u * (n - 1) + P₁
    have hx_pos : 1 ≤ x := by omega
    have hmul_step := eventuallyPeriodic_step_mul g (N₀ := 1) hpure_P₁ (k_u * (n - 1) + 6)
    have h6x1 : 6 * x + 1 = n + (k_u * (n - 1) + 6) * P₁ := by
      dsimp only [x]
      calc 6 * (u * (n - 1) + P₁) + 1
          = (6 * u) * (n - 1) + 6 * P₁ + 1 := by rw [Nat.mul_add, Nat.mul_assoc]
        _ = (k_u * P₁ + 1) * (n - 1) + 6 * P₁ + 1 := by rw [h6u]
        _ = (k_u * (n - 1) * P₁ + (n - 1)) + 6 * P₁ + 1 := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_right_comm k_u P₁ (n - 1)]
        _ = n + (k_u * (n - 1) + 6) * P₁ := by
            rw [Nat.add_mul]; omega
    have h6x2 : 6 * x + 2 = (n + 1) + (k_u * (n - 1) + 6) * P₁ := by
      rw [show 6 * x + 2 = (6 * x + 1) + 1 by omega, h6x1]
      omega
    have hg1 : g (6 * x + 1) = g n := by
      rw [h6x1]
      exact hmul_step n hn
    have hg2 : g (6 * x + 2) = g (n + 1) := by
      rw [h6x2]
      exact hmul_step (n + 1) (by omega)
    rw [← hg2, ← h6eq x hx_pos, hg1]
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n' =>
      rw [hstep_one (n' + 1) (by omega)]
      exact ih (by omega)

/-- FPS2 specialization: any eventually periodic (in particular rational over 𝔽₂) solution
    of `FPS2.CollatzEq` with `g 0 = false` is constant (`0` or `z/(1+z)`). -/
theorem FPS2.collatzEq_eventuallyPeriodic_const (g : FPS2)
    (hg0 : g 0 = false) (heq : FPS2.CollatzEq g)
    {N₀ P : Nat} (hP : 1 ≤ P) (hper : ∀ n : Nat, N₀ ≤ n → g (n + P) = g n) :
    ∀ n : Nat, 1 ≤ n → g n = g 1 := by
  have hinv : IsTInvariant (fun n => g n = true) :=
    (FPS2.collatzEq_iff_isTInvariant g hg0).mp heq
  have hc := (isTInvariant_iff_coupled (fun n => g n = true)).mp hinv
  have heven : ∀ m : Nat, 1 ≤ m → g (2 * m) = g m := by
    intro m hm
    have hiff := hc.1 m hm
    cases h2 : g (2 * m) <;> cases h1 : g m <;> simp [h2, h1] at hiff ⊢
  have hodd : ∀ m : Nat, g (2 * m + 1) = g (3 * m + 2) := by
    intro m
    have hiff := hc.2 m
    cases h2 : g (2 * m + 1) <;> cases h1 : g (3 * m + 2) <;> simp [h2, h1] at hiff ⊢
  exact coupled_eventuallyPeriodic_const g heven hodd hP hper

/-- FPS3 specialization: any eventually periodic (in particular rational over 𝔽₃) solution
    of `FPS3.CollatzDiffEq` with `g 0 = 0` is `c · z/(1-z)`. -/
theorem FPS3.collatzDiffEq_eventuallyPeriodic_const (g : FPS3)
    (hg0 : g 0 = 0) (heq : FPS3.CollatzDiffEq g)
    {N₀ P : Nat} (hP : 1 ≤ P) (hper : ∀ n : Nat, N₀ ≤ n → g (n + P) = g n) :
    ∀ n : Nat, 1 ≤ n → g n = g 1 := by
  have hc := (FPS3.collatzDiffEq_iff_coupled g hg0).mp heq
  exact coupled_eventuallyPeriodic_const g hc.1 hc.2 hP hper

/-- Cartier–Mahler specialization: any eventually periodic fixed shift of `M_+`
    is `c · z²/(1-z)`. -/
theorem CartierMahler.isFixedShift_eventuallyPeriodic_const (F : FPS3)
    (hfix : CartierMahler.IsFixedShift F)
    {N₀ P : Nat} (hP : 1 ≤ P) (hper : ∀ d : Nat, N₀ ≤ d → F (d + P) = F d) :
    ∀ n : Nat, 1 ≤ n → F (n + 1) = F 2 := by
  rcases hfix with ⟨hF0, hF1, hM⟩
  have hc := (CartierMahler.isFixedShift_iff_coupled F hF0 hF1).mp ⟨hF0, hF1, hM⟩
  let g : Nat → Fin 3 := fun k => F (k + 1)
  have heven : ∀ m : Nat, 1 ≤ m → g (2 * m) = g m := fun m hm => hc.1 m hm
  have hodd : ∀ m : Nat, g (2 * m + 1) = g (3 * m + 2) := by
    intro m
    dsimp only [g]
    have h1 : 2 * m + 1 + 1 = 2 * m + 2 := by omega
    have h2 : 3 * m + 2 + 1 = 3 * m + 3 := by omega
    rw [h1, h2]
    exact hc.2 m
  have hg_per : ∀ d : Nat, N₀ ≤ d → g (d + P) = g d := by
    intro d hd
    dsimp only [g]
    have h1 : d + P + 1 = (d + 1) + P := by omega
    rw [h1]
    exact hper (d + 1) (by omega)
  exact coupled_eventuallyPeriodic_const g heven hodd hP hg_per

end CollatzResearch
