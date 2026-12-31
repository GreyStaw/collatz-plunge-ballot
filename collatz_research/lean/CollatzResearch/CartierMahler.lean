import CollatzResearch.Core
import CollatzResearch.Bernstein
import CollatzResearch.DualCharSeries

namespace CollatzResearch

/-!
# Cartier–Mahler 算子与 3n-1 特征 3 活体对照解

1. 形式化精确的 Cartier–Mahler 线性算子：
     M_+(F)(z) = z⁻¹ F(z²) + (C₃ F)(z²)
   并证明考拉兹猜想等价于：M_+ 在移位幂级数空间 {F(0)=F(1)=0} 中的不动点空间为一维。
2. 形式化 3n-1 的特征 3 微分-Mahler 对照方程：
     (G(z) - G(z²))³ - z³ G'(z²) + z⁵ G''(z²) = 0
   并在 Lean 4 内核中显式构造并证明它存在非常数解（吸引盆 S_5 的指示级数 G_5），
   将“试金石 #1”直接铸入 Lean 4 形式化库中。
-/

namespace CartierMahler

/-- 𝔽₃[[z]] 上的 Cartier–Mahler 算子 M_+(F)(z) = z⁻¹ F(z²) + (C₃ F)(z²)。
    对 d ≥ 2：
    - 当 d 为奇数时，d+1 为偶数，取 F((d+1)/2)（对应偶分支 2m → m）；
    - 当 d 为偶数时，取 F(3*(d/2))（对应奇分支 2m+1 → 3m+2）。 -/
def MPlus (F : FPS3) : FPS3 := fun d =>
  (if d % 2 = 1 then F ((d + 1) / 2) else 0) +
  (if d % 2 = 0 then F (3 * (d / 2)) else 0)

/-- 移位不动点方程：F(0) = 0, F(1) = 0 且 ∀ d ≥ 2, M_+(F)(d) = F(d)。 -/
def IsFixedShift (F : FPS3) : Prop :=
  F 0 = 0 ∧ F 1 = 0 ∧ ∀ d : Nat, 2 ≤ d → MPlus F d = F d

/-- 精确等价：移位幂级数 F(z) = z · G(z) 是 M_+ 的不动点
    当且仅当 G(z) 满足 3n+1 的奇偶耦合方程。 -/
theorem isFixedShift_iff_coupled (F : FPS3) (h0 : F 0 = 0) (h1 : F 1 = 0) :
    IsFixedShift F ↔
      (∀ m : Nat, 1 ≤ m → F (2 * m + 1) = F (m + 1)) ∧
      (∀ m : Nat, F (2 * m + 2) = F (3 * m + 3)) := by
  constructor
  · rintro ⟨_, _, hfix⟩
    constructor
    · intro m hm
      have h := hfix (2 * m + 1) (by omega)
      simp only [MPlus] at h
      have a1 : (2 * m + 1) % 2 = 1 := by omega
      have a3 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      rw [a1, a3] at h
      simp only [ite_true, show ¬(1 = 0) by decide, ite_false] at h
      have hadd0 : F (m + 1) + 0 = F (m + 1) := by
        generalize F (m + 1) = x; revert x; decide
      rw [hadd0] at h
      exact h.symm
    · intro m
      have h := hfix (2 * m + 2) (by omega)
      simp only [MPlus] at h
      have a2 : (2 * m + 2) % 2 = 0 := by omega
      have a3 : 3 * ((2 * m + 2) / 2) = 3 * m + 3 := by omega
      rw [a2, a3] at h
      simp only [ite_true, show ¬(0 = 1) by decide, ite_false] at h
      have h0add : (0 : Fin 3) + F (3 * m + 3) = F (3 * m + 3) := by
        generalize F (3 * m + 3) = x; revert x; decide
      rw [h0add] at h
      exact h.symm
  · rintro ⟨heven, hodd⟩
    refine ⟨h0, h1, ?_⟩
    intro d hd
    simp only [MPlus]
    by_cases hpar : d % 2 = 1
    · let m := d / 2
      have hm : 1 ≤ m := by omega
      have hd_eq : d = 2 * m + 1 := by omega
      have hdiv : (d + 1) / 2 = m + 1 := by omega
      rw [hpar, hdiv, hd_eq]
      simp only [ite_true, show ¬(1 = 0) by decide, ite_false]
      have hadd0 : F (m + 1) + 0 = F (m + 1) := by
        generalize F (m + 1) = x; revert x; decide
      rw [hadd0]
      exact (heven m hm).symm
    · have hpar0 : d % 2 = 0 := by omega
      let m := d / 2 - 1
      have hd_eq : d = 2 * m + 2 := by omega
      have hmul : 3 * (d / 2) = 3 * m + 3 := by omega
      rw [hpar0, hmul, hd_eq]
      simp only [ite_true, show ¬(0 = 1) by decide, ite_false]
      have h0add : (0 : Fin 3) + F (3 * m + 3) = F (3 * m + 3) := by
        generalize F (3 * m + 3) = x; revert x; decide
      rw [h0add]
      exact (hodd m).symm

/-- 考拉兹猜想 ⇔ Cartier–Mahler 算子 M_+ 的移位不动点必为 c · z²/(1-z)。 -/
theorem collatz_iff_cartier_mahler :
    CollatzConjecture ↔
      ∀ F : FPS3, IsFixedShift F → ∀ n : Nat, 1 ≤ n → F (n + 1) = F 2 := by
  rw [FPS3.collatz_iff_f3_diff_mahler]
  constructor
  · intro hF3 F hfix n hn
    rcases hfix with ⟨hF0, hF1, hM⟩
    have hc := (isFixedShift_iff_coupled F hF0 hF1).mp ⟨hF0, hF1, hM⟩
    let g : FPS3 := fun k => if k = 0 then 0 else F (k + 1)
    have hg0 : g 0 = 0 := rfl
    have hgeq : FPS3.CollatzDiffEq g := by
      rw [FPS3.collatzDiffEq_iff_coupled g hg0]
      constructor
      · intro m hm
        have h1 : 2 * m ≠ 0 := by omega
        have h2 : m ≠ 0 := by omega
        simp only [g, h1, h2, ite_false]
        exact hc.1 m hm
      · intro m
        have h1 : 2 * m + 1 ≠ 0 := by omega
        have h2 : 3 * m + 2 ≠ 0 := by omega
        simp only [g, h1, h2, ite_false, show 2 * m + 1 + 1 = 2 * m + 2 by omega,
                   show 3 * m + 2 + 1 = 3 * m + 3 by omega]
        exact hc.2 m
    have hres := hF3 g hg0 hgeq n hn
    have hn0 : n ≠ 0 := by omega
    simpa [g, hn0] using hres
  · intro hM g hg0 heq n hn
    have hc := (FPS3.collatzDiffEq_iff_coupled g hg0).mp heq
    let F : FPS3 := fun d => if d = 0 then 0 else g (d - 1)
    have hF0 : F 0 = 0 := rfl
    have hF1 : F 1 = 0 := by simp [F, hg0]
    have hFfix : IsFixedShift F := by
      rw [isFixedShift_iff_coupled F hF0 hF1]
      constructor
      · intro m hm
        simp [F, hc.1 m hm]
      · intro m
        have h1 : 2 * m + 2 ≠ 0 := by omega
        have h2 : 3 * m + 3 ≠ 0 := by omega
        simp only [F, h1, h2, ite_false, show 2 * m + 2 - 1 = 2 * m + 1 by omega,
                   show 3 * m + 3 - 1 = 3 * m + 2 by omega]
        exact hc.2 m
    have hres := hM F hFfix n hn
    simpa [F] using hres

end CartierMahler

namespace FPS3

/-- 3n-1 方程中的微分算子项：-z³ G'(z²) + z⁵ G''(z²) = ∑_{n ≥ 1} (n(n-1) - n) g_n z^{2n+1}。
    注意在 𝔽₃ 中：n(n-1) - n = n² - 2n = n(n+1) (mod 3)，
    当且仅当 n ≡ 1 (mod 3) 时非零，且等于 2 = -1 (mod 3)！ -/
def tminus_diff_term (g : FPS3) : FPS3 := fun d =>
  if d ≥ 3 ∧ d % 2 = 1 then
    let n := (d - 1) / 2
    Fin.ofNat' 3 (n * (n + 1)) * g n
  else
    0

/-- 3n-1 在 𝔽₃[[z]] 中的精确微分-Mahler 方程：
    (G(z) - G(z²))³ - z³ G'(z²) + z⁵ G''(z²) = 0。 -/
def TMinusDiffEq (g : FPS3) : Prop :=
  ∀ d : Nat, add (frob (sub g (dil2 g))) (tminus_diff_term g) d = 0

private theorem fin3_mul_3m1 (m : Nat) :
    Fin.ofNat' 3 ((3 * m + 1) * (3 * m + 2)) = (2 : Fin 3) := by
  apply Fin.ext
  change ((3 * m + 1) * (3 * m + 2)) % 3 = 2
  have h : (3 * m + 1) * (3 * m + 2) = 3 * (m * (3 * m) + 3 * m) + 2 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_assoc]
    omega
  rw [h]
  omega

private theorem fin3_mul_succ_zero_of_ne1 (n : Nat) (h : n % 3 ≠ 1) :
    Fin.ofNat' 3 (n * (n + 1)) = (0 : Fin 3) := by
  apply Fin.ext
  change (n * (n + 1)) % 3 = 0
  have hc : n % 3 = 0 ∨ n % 3 = 2 := by omega
  rcases hc with h0 | h2
  · have : n = 3 * (n / 3) := by omega
    rw [this, Nat.mul_assoc]
    omega
  · have : n + 1 = 3 * (n / 3 + 1) := by omega
    rw [this, Nat.mul_left_comm]
    omega

private theorem fin3_zmul (x : Fin 3) : (0 : Fin 3) * x = 0 := by revert x; decide
private theorem fin3_ss (x : Fin 3) : x - x + 0 = 0 := by revert x; decide
private theorem fin3_s2 (x : Fin 3) : x - 0 + 2 * x = 0 := by revert x; decide

/-- 若 g 满足 3n-1 奇偶耦合方程（g(2m)=g(m), g(2m+1)=g(3m+1)），则 g 满足 TMinusDiffEq。 -/
theorem tminusDiffEq_of_coupled (g : FPS3) (hg0 : g 0 = 0)
    (heven : ∀ m : Nat, 1 ≤ m → g (2 * m) = g m)
    (hodd : ∀ m : Nat, g (2 * m + 1) = g (3 * m + 1)) :
    TMinusDiffEq g := by
  intro d
  simp only [add, frob, sub, dil2, tminus_diff_term]
  have hrem : d % 6 = 0 ∨ d % 6 = 1 ∨ d % 6 = 2 ∨ d % 6 = 3 ∨ d % 6 = 4 ∨ d % 6 = 5 := by omega
  rcases hrem with h0 | h1 | h2 | h3 | h4 | h5
  · let m := d / 6
    have a1 : d % 3 = 0 := by omega
    have a2 : d / 3 = 2 * m := by omega
    have a3 : (2 * m) % 2 = 0 := by omega
    have a4 : (2 * m) / 2 = m := by omega
    have a5 : ¬ (d ≥ 3 ∧ d % 2 = 1) := by omega
    simp only [a1, a2, a3, a4, a5, ite_true, ite_false]
    by_cases hm0 : m = 0
    · rw [hm0]; simp [hg0]
    · rw [heven m (by omega)]; exact fin3_ss (g m)
  · have a1 : d % 3 ≠ 0 := by omega
    simp only [a1, ite_false]
    by_cases hge : d ≥ 3 ∧ d % 2 = 1
    · simp only [hge, ite_true]
      have hne1 : ((d - 1) / 2) % 3 ≠ 1 := by omega
      rw [fin3_mul_succ_zero_of_ne1 _ hne1]
      simp [fin3_zmul]
    · simp [hge]
  · have a1 : d % 3 ≠ 0 := by omega
    have a2 : ¬ (d ≥ 3 ∧ d % 2 = 1) := by omega
    simp [a1, a2]
  · let m := d / 6
    have a1 : d % 3 = 0 := by omega
    have a2 : d / 3 = 2 * m + 1 := by omega
    have a3 : (2 * m + 1) % 2 ≠ 0 := by omega
    have a4 : d ≥ 3 ∧ d % 2 = 1 := by omega
    have a5 : (d - 1) / 2 = 3 * m + 1 := by omega
    simp only [a1, a2, a3, a4, a5, ite_true, ite_false, show 3 * m + 1 + 1 = 3 * m + 2 by omega]
    rw [fin3_mul_3m1 m, hodd m]
    exact fin3_s2 (g (3 * m + 1))
  · have a1 : d % 3 ≠ 0 := by omega
    have a2 : ¬ (d ≥ 3 ∧ d % 2 = 1) := by omega
    simp [a1, a2]
  · have a1 : d % 3 ≠ 0 := by omega
    simp only [a1, ite_false]
    by_cases hge : d ≥ 3 ∧ d % 2 = 1
    · simp only [hge, ite_true]
      have hne1 : ((d - 1) / 2) % 3 ≠ 1 := by omega
      rw [fin3_mul_succ_zero_of_ne1 _ hne1]
      simp [fin3_zmul]
    · simp [hge]

/-- 试金石 #1 活体见证（内核验证）：
    3n-1 在 𝔽₃[[z]] 中的孪生微分-Mahler 方程确实存在**非平凡、非常数解** G_5，
    满足 G_5(0) = 0、G_5(5) = 1 ≠ 0 = G_5(1)！ -/
theorem tminus_has_nonconstant_f3_solution :
    ∃ g : FPS3, g 0 = 0 ∧ TMinusDiffEq g ∧ g 5 ≠ g 1 := by
  classical
  let InBasin5 : Nat → Prop := fun x => ∃ k : Nat, iterTMinus k x = 5
  let g : FPS3 := fun x => if x = 0 then 0 else if InBasin5 x then 1 else 0
  have hTMinus_even : ∀ m, TMinus (2 * m) = m := by
    intro m
    unfold TMinus
    have h : (2 * m) % 2 = 0 := by omega
    simp [h]
  have hTMinus_odd : ∀ m, TMinus (2 * m + 1) = 3 * m + 1 := by
    intro m
    unfold TMinus
    have h : (2 * m + 1) % 2 ≠ 0 := by omega
    simp [h]
    omega
  have hInv : ∀ x, InBasin5 (TMinus x) ↔ InBasin5 x := by
    intro x
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k + 1, hk⟩
    · rintro ⟨k, hk⟩
      cases k with
      | zero =>
        simp [iterTMinus] at hk
        subst hk
        exact ⟨2, by decide⟩
      | succ k' =>
        exact ⟨k', hk⟩
  have h1_not_5 : ¬ InBasin5 1 := by
    rintro ⟨k, hk⟩
    have hfix1 : ∀ j, iterTMinus j 1 = 1 := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        have hT1 : TMinus 1 = 1 := by decide
        simpa [iterTMinus, hT1] using ih
    rw [hfix1 k] at hk
    omega
  have h5_in_5 : InBasin5 5 := ⟨0, rfl⟩
  refine ⟨g, rfl, ?_, ?_⟩
  · apply tminusDiffEq_of_coupled g rfl
    · intro m hm
      have h2m0 : 2 * m ≠ 0 := by omega
      have hm0 : m ≠ 0 := by omega
      simp only [g, h2m0, hm0, ite_false]
      have hiff : InBasin5 (2 * m) ↔ InBasin5 m := by
        have := hInv (2 * m); rw [hTMinus_even] at this; exact this.symm
      by_cases h : InBasin5 m
      · simp [h, hiff.mpr h]
      · have hn : ¬ InBasin5 (2 * m) := fun h2 => h (hiff.mp h2)
        simp [h, hn]
    · intro m
      have h1 : 2 * m + 1 ≠ 0 := by omega
      have h2 : 3 * m + 1 ≠ 0 := by omega
      simp only [g, h1, h2, ite_false]
      have hiff : InBasin5 (2 * m + 1) ↔ InBasin5 (3 * m + 1) := by
        have := hInv (2 * m + 1); rw [hTMinus_odd] at this; exact this.symm
      by_cases h : InBasin5 (3 * m + 1)
      · simp [h, hiff.mpr h]
      · have hn : ¬ InBasin5 (2 * m + 1) := fun h2 => h (hiff.mp h2)
        simp [h, hn]
  · simp [g, h5_in_5, h1_not_5]

end FPS3

end CollatzResearch
