import CollatzResearch.Core

namespace CollatzResearch

/-!
# 双特征 (2, 3) 形式幂级数等价定理

本模块将考拉兹猜想严格等价地重述为两条跨特征形式幂级数方程：
1. 在 𝔽₂[[z]] 中：Artin–Schreier / Frobenius 方程
     z · (G(z^3) + G(z^3)^2) = (Π_{2 mod 3} G(z))^2
2. 在 𝔽₃[[z]] 中：二阶非线性微分-Mahler 方程
     (G(z) - G(z^2))^3 + z^3 · G''(z^2) = 0

每条等价定理均不依赖外部数学库，直接由 Lean 4 内核从第一性原理验证。
-/

/-- 𝔽₂[[z]] 中的形式幂级数（用系数序列 Nat → Bool 表示）。 -/
abbrev FPS2 := Nat → Bool

namespace FPS2

def add (f g : FPS2) : FPS2 := fun d => xor (f d) (g d)

/-- 特征 2 的 Frobenius 平方：(G(z))^2 = G(z^2)。 -/
def frob (g : FPS2) : FPS2 := fun d =>
  if d % 2 = 0 then g (d / 2) else false

/-- 3 倍稀释：G(z^3)。 -/
def dil3 (g : FPS2) : FPS2 := fun d =>
  if d % 3 = 0 then g (d / 3) else false

/-- 乘以 z：z · G(z)。 -/
def shiftZ (g : FPS2) : FPS2 := fun d =>
  if d = 0 then false else g (d - 1)

/-- 模 3 余 2 投影：Π_{2 mod 3}(G)(z) = ∑_{m ≥ 0} g_{3m+2} z^{3m+2}。 -/
def proj2mod3 (g : FPS2) : FPS2 := fun d =>
  if d % 3 = 2 then g d else false

/-- 𝔽₂[[z]] 上的 Artin–Schreier / Frobenius 考拉兹方程：
    z · (G(z^3) + G(z^3)^2) = (Π_{2 mod 3} G(z))^2。 -/
def CollatzEq (g : FPS2) : Prop :=
  ∀ d : Nat,
    shiftZ (add (dil3 g) (frob (dil3 g))) d = frob (proj2mod3 g) d

/-- 系数等价刻画：g 满足 𝔽₂[[z]] Artin–Schreier 方程（且 g 0 = false）
    当且仅当 g 作为正整数上的谓词是 T-不变的。 -/
theorem collatzEq_iff_isTInvariant (g : FPS2) (hg0 : g 0 = false) :
    CollatzEq g ↔ IsTInvariant (fun n => g n = true) := by
  rw [isTInvariant_iff_coupled]
  constructor
  · intro heq
    constructor
    · intro m hm
      have h := heq (6 * m + 1)
      simp only [CollatzEq, shiftZ, add, dil3, frob, proj2mod3] at h
      have h1 : 6 * m + 1 ≠ 0 := by omega
      have h2 : (6 * m + 1 - 1) % 3 = 0 := by omega
      have h3 : (6 * m + 1 - 1) / 3 = 2 * m := by omega
      have h4 : (6 * m + 1 - 1) % 2 = 0 := by omega
      have h5 : (6 * m + 1 - 1) / 2 % 3 = 0 := by omega
      have h6 : (6 * m + 1 - 1) / 2 / 3 = m := by omega
      have h7 : (6 * m + 1) % 2 ≠ 0 := by omega
      simp only [h1, h2, h3, h4, h5, h6, h7, ite_true, ite_false] at h
      cases hgm2 : g (2 * m) <;> cases hgm : g m <;> simp [hgm2, hgm] at h ⊢
    · intro m
      have h := heq (6 * m + 4)
      simp only [CollatzEq, shiftZ, add, dil3, frob, proj2mod3] at h
      have h1 : 6 * m + 4 ≠ 0 := by omega
      have h2 : (6 * m + 4 - 1) % 3 = 0 := by omega
      have h3 : (6 * m + 4 - 1) / 3 = 2 * m + 1 := by omega
      have h4 : (6 * m + 4 - 1) % 2 ≠ 0 := by omega
      have h5 : (6 * m + 4) % 2 = 0 := by omega
      have h6 : (6 * m + 4) / 2 % 3 = 2 := by omega
      have h7 : (6 * m + 4) / 2 = 3 * m + 2 := by omega
      have h8 : (3 * m + 2) % 3 = 2 := by omega
      simp only [h1, h2, h3, h4, h5, h6, h7, h8, ite_true, ite_false, Bool.xor_false] at h
      simp [h]
  · rintro ⟨heven, hodd⟩ d
    simp only [shiftZ, add, dil3, frob, proj2mod3]
    by_cases hd0 : d = 0
    · subst hd0
      simp
    · simp only [hd0, ite_false]
      have hrem : d % 6 = 0 ∨ d % 6 = 1 ∨ d % 6 = 2 ∨ d % 6 = 3 ∨ d % 6 = 4 ∨ d % 6 = 5 := by omega
      rcases hrem with h0 | h1 | h2 | h3 | h4 | h5
      · have a1 : (d - 1) % 3 ≠ 0 := by omega
        have a2 : (d - 1) % 2 ≠ 0 := by omega
        have a3 : d % 2 = 0 := by omega
        have a4 : d / 2 % 3 ≠ 2 := by omega
        simp [a1, a2, a3, a4]
      · let k := d / 6
        by_cases hk0 : k = 0
        · have hd1 : d = 1 := by omega
          subst hd1
          simp [hg0]
        · have hkpos : 1 ≤ k := by omega
          have a1 : (d - 1) % 3 = 0 := by omega
          have a2 : (d - 1) / 3 = 2 * k := by omega
          have a3 : (d - 1) % 2 = 0 := by omega
          have a4 : (d - 1) / 2 % 3 = 0 := by omega
          have a5 : (d - 1) / 2 / 3 = k := by omega
          have a6 : d % 2 ≠ 0 := by omega
          simp only [a1, a2, a3, a4, a5, a6, ite_true, ite_false]
          have hiff := heven k hkpos
          cases h2k : g (2 * k) <;> cases hk : g k <;> simp [h2k, hk] at hiff ⊢
      · have a1 : (d - 1) % 3 ≠ 0 := by omega
        have a2 : (d - 1) % 2 ≠ 0 := by omega
        have a3 : d % 2 = 0 := by omega
        have a4 : d / 2 % 3 ≠ 2 := by omega
        simp [a1, a2, a3, a4]
      · have a1 : (d - 1) % 3 ≠ 0 := by omega
        have a2 : (d - 1) % 2 = 0 := by omega
        have a3 : (d - 1) / 2 % 3 ≠ 0 := by omega
        have a4 : d % 2 ≠ 0 := by omega
        simp [a1, a2, a3, a4]
      · let m := d / 6
        have a1 : (d - 1) % 3 = 0 := by omega
        have a2 : (d - 1) / 3 = 2 * m + 1 := by omega
        have a3 : (d - 1) % 2 ≠ 0 := by omega
        have a4 : d % 2 = 0 := by omega
        have a5 : d / 2 % 3 = 2 := by omega
        have a6 : d / 2 = 3 * m + 2 := by omega
        simp only [a1, a2, a3, a4, a5, a6, ite_true, ite_false, Bool.xor_false]
        have hiff := hodd m
        cases h1m : g (2 * m + 1) <;> cases h2m : g (3 * m + 2) <;> simp [h1m, h2m] at hiff ⊢ <;> omega
      · have a1 : (d - 1) % 3 ≠ 0 := by omega
        have a2 : (d - 1) % 2 = 0 := by omega
        have a3 : (d - 1) / 2 % 3 ≠ 0 := by omega
        have a4 : d % 2 ≠ 0 := by omega
        simp [a1, a2, a3, a4]

/-- 考拉兹猜想与 𝔽₂[[z]] Artin–Schreier 方程唯一性等价。 -/
theorem collatz_iff_f2_artin_schreier :
    CollatzConjecture ↔
      ∀ g : FPS2, g 0 = false → CollatzEq g → ∀ n : Nat, 1 ≤ n → g n = g 1 := by
  rw [collatz_iff_unique_invariant]
  constructor
  · intro huniq g hg0 heq n hn
    have hinv := (collatzEq_iff_isTInvariant g hg0).mp heq
    have hiff := huniq (fun x => g x = true) hinv n hn
    cases hgn : g n <;> cases hg1 : g 1 <;> simp [hgn, hg1] at hiff ⊢
  · intro hf2 P hinv n hn
    classical
    let g : FPS2 := fun x => if x = 0 then false else decide (P x)
    have hg0 : g 0 = false := rfl
    have hgInv : IsTInvariant (fun x => g x = true) := by
      intro x hx
      have hx0 : x ≠ 0 := by omega
      have hTx0 : T x ≠ 0 := by
        have := T_pos hx
        omega
      simp only [g, hx0, hTx0, ite_false, decide_eq_true_eq]
      exact hinv x hx
    have heq := (collatzEq_iff_isTInvariant g hg0).mpr hgInv
    have hgn := hf2 g hg0 heq n hn
    have hn0 : n ≠ 0 := by omega
    simp only [g, hn0, ite_false, show (1 : Nat) ≠ 0 by decide] at hgn
    constructor
    · intro hPn
      have : decide (P 1) = true := by rw [← hgn]; exact decide_eq_true hPn
      exact of_decide_eq_true this
    · intro hP1
      have : decide (P n) = true := by rw [hgn]; exact decide_eq_true hP1
      exact of_decide_eq_true this

end FPS2

/-- 𝔽₃[[z]] 中的形式幂级数（用系数序列 Nat → Fin 3 表示）。 -/
abbrev FPS3 := Nat → Fin 3

namespace FPS3

def add (f g : FPS3) : FPS3 := fun d => f d + g d
def sub (f g : FPS3) : FPS3 := fun d => f d - g d

/-- 2 倍稀释：G(z^2)。 -/
def dil2 (g : FPS3) : FPS3 := fun d =>
  if d % 2 = 0 then g (d / 2) else 0

/-- 特征 3 的 Frobenius 立方：(H(z))^3 = H(z^3)（因在 𝔽₃ 中 a^3 = a）。 -/
def frob (h : FPS3) : FPS3 := fun d =>
  if d % 3 = 0 then h (d / 3) else 0

/-- 特征 3 的二阶导数复合项 z^3 · G''(z^2)：
    G''(w) = ∑_{n ≥ 2} n(n-1) g_n w^{n-2}，
    代入 w = z^2 再乘 z^3 得 ∑_{n ≥ 2} (n(n-1) mod 3) · g_n · z^{2n-1}。 -/
def z3_deriv2_dil2 (g : FPS3) : FPS3 := fun d =>
  if d ≥ 3 ∧ d % 2 = 1 then
    let n := (d + 1) / 2
    Fin.ofNat' 3 (n * (n - 1)) * g n
  else
    0

/-- 𝔽₃[[z]] 上的二阶非线性微分-Mahler 考拉兹方程：
    (G(z) - G(z^2))^3 + z^3 · G''(z^2) = 0。 -/
def CollatzDiffEq (g : FPS3) : Prop :=
  ∀ d : Nat, add (frob (sub g (dil2 g))) (z3_deriv2_dil2 g) d = 0

/-- 在 𝔽₃ 中，(3m+2)(3m+1) ≡ 2 (mod 3)。 -/
private theorem fin3_mul_3m2 (m : Nat) :
    Fin.ofNat' 3 ((3 * m + 2) * (3 * m + 1)) = (2 : Fin 3) := by
  apply Fin.ext
  change ((3 * m + 2) * (3 * m + 1)) % 3 = 2
  have h : (3 * m + 2) * (3 * m + 1) = 3 * (m * (3 * m) + 3 * m) + 2 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_assoc]
    omega
  rw [h]
  omega

private theorem fin3_zero_mul (x : Fin 3) : (0 : Fin 3) * x = 0 := by
  revert x; decide

private theorem fin3_eq_of_sub_eq_zero (x y : Fin 3) : x - y + 0 = 0 → x = y := by
  revert x y; decide

private theorem fin3_eq_of_add_two_mul (x y : Fin 3) : x - 0 + 2 * y = 0 → x = y := by
  revert x y; decide

private theorem fin3_sub_self_add_zero (x : Fin 3) : x - x + 0 = 0 := by
  revert x; decide

private theorem fin3_sub_zero_add_two_self (x : Fin 3) : x - 0 + 2 * x = 0 := by
  revert x; decide

/-- 在 𝔽₃ 中，若 n % 3 ≠ 2，则 n(n-1) ≡ 0 (mod 3)。 -/
private theorem fin3_mul_zero_of_ne2 (n : Nat) (h : n % 3 ≠ 2) :
    Fin.ofNat' 3 (n * (n - 1)) = (0 : Fin 3) := by
  apply Fin.ext
  change (n * (n - 1)) % 3 = 0
  have hcases : n % 3 = 0 ∨ n % 3 = 1 := by omega
  rcases hcases with h0 | h1
  · have : n = 3 * (n / 3) := by omega
    rw [this, Nat.mul_assoc]
    omega
  · have : n - 1 = 3 * (n / 3) := by omega
    rw [this, Nat.mul_left_comm]
    omega

/-- 系数级精确等价：g ∈ 𝔽₃[[z]] 满足微分-Mahler 方程（且 g 0 = 0）
    当且仅当 ∀ m ≥ 1, g(2m) = g(m) 且 ∀ m, g(2m+1) = g(3m+2)。 -/
theorem collatzDiffEq_iff_coupled (g : FPS3) (hg0 : g 0 = 0) :
    CollatzDiffEq g ↔
      (∀ m : Nat, 1 ≤ m → g (2 * m) = g m) ∧
      (∀ m : Nat, g (2 * m + 1) = g (3 * m + 2)) := by
  constructor
  · intro heq
    constructor
    · intro m hm
      have h := heq (6 * m)
      simp only [add, frob, sub, dil2, z3_deriv2_dil2] at h
      have a1 : (6 * m) % 3 = 0 := by omega
      have a2 : (6 * m) / 3 = 2 * m := by omega
      have a3 : (2 * m) % 2 = 0 := by omega
      have a4 : (2 * m) / 2 = m := by omega
      have a5 : ¬ (6 * m ≥ 3 ∧ (6 * m) % 2 = 1) := by omega
      simp only [a1, a2, a3, a4, a5, ite_true, ite_false] at h
      exact fin3_eq_of_sub_eq_zero _ _ h
    · intro m
      have h := heq (6 * m + 3)
      simp only [add, frob, sub, dil2, z3_deriv2_dil2] at h
      have a1 : (6 * m + 3) % 3 = 0 := by omega
      have a2 : (6 * m + 3) / 3 = 2 * m + 1 := by omega
      have a3 : (2 * m + 1) % 2 ≠ 0 := by omega
      have a4 : 6 * m + 3 ≥ 3 ∧ (6 * m + 3) % 2 = 1 := by omega
      have a5 : (6 * m + 3 + 1) / 2 = 3 * m + 2 := by omega
      simp only [a1, a2, a3, a4, a5, ite_true, ite_false, show 3 * m + 2 - 1 = 3 * m + 1 by omega] at h
      rw [fin3_mul_3m2 m] at h
      exact fin3_eq_of_add_two_mul _ _ h
  · rintro ⟨heven, hodd⟩ d
    simp only [add, frob, sub, dil2, z3_deriv2_dil2]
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
      · rw [hm0]
        simp [hg0]
      · rw [heven m (by omega)]
        exact fin3_sub_self_add_zero (g m)
    · have a1 : d % 3 ≠ 0 := by omega
      simp only [a1, ite_false]
      by_cases hge : d ≥ 3 ∧ d % 2 = 1
      · simp only [hge, ite_true]
        have hne2 : ((d + 1) / 2) % 3 ≠ 2 := by omega
        rw [fin3_mul_zero_of_ne2 _ hne2]
        simp [fin3_zero_mul]
      · simp [hge]
    · have a1 : d % 3 ≠ 0 := by omega
      have a2 : ¬ (d ≥ 3 ∧ d % 2 = 1) := by omega
      simp [a1, a2]
    · let m := d / 6
      have a1 : d % 3 = 0 := by omega
      have a2 : d / 3 = 2 * m + 1 := by omega
      have a3 : (2 * m + 1) % 2 ≠ 0 := by omega
      have a4 : d ≥ 3 ∧ d % 2 = 1 := by omega
      have a5 : (d + 1) / 2 = 3 * m + 2 := by omega
      simp only [a1, a2, a3, a4, a5, ite_true, ite_false, show 3 * m + 2 - 1 = 3 * m + 1 by omega]
      rw [fin3_mul_3m2 m, hodd m]
      exact fin3_sub_zero_add_two_self (g (3 * m + 2))
    · have a1 : d % 3 ≠ 0 := by omega
      have a2 : ¬ (d ≥ 3 ∧ d % 2 = 1) := by omega
      simp [a1, a2]
    · have a1 : d % 3 ≠ 0 := by omega
      simp only [a1, ite_false]
      by_cases hge : d ≥ 3 ∧ d % 2 = 1
      · simp only [hge, ite_true]
        have hne2 : ((d + 1) / 2) % 3 ≠ 2 := by omega
        rw [fin3_mul_zero_of_ne2 _ hne2]
        simp [fin3_zero_mul]
      · simp [hge]

/-- 考拉兹猜想与 𝔽₃[[z]] 二阶非线性微分-Mahler 方程唯一性等价：
    Collatz ⇔ 方程 (G(z) - G(z^2))^3 + z^3 G''(z^2) = 0（G(0)=0）
    的解仅为 c · z/(1-z)（c ∈ 𝔽₃）。 -/
theorem collatz_iff_f3_diff_mahler :
    CollatzConjecture ↔
      ∀ g : FPS3, g 0 = 0 → CollatzDiffEq g → ∀ n : Nat, 1 ≤ n → g n = g 1 := by
  rw [collatz_iff_unique_invariant]
  constructor
  · intro huniq g hg0 heq n hn
    have hcoupled := (collatzDiffEq_iff_coupled g hg0).mp heq
    have hinv : IsTInvariant (fun x => g x = g 1) := by
      rw [isTInvariant_iff_coupled]
      constructor
      · intro m hm
        rw [hcoupled.1 m hm]
      · intro m
        rw [hcoupled.2 m]
    have hiff := huniq (fun x => g x = g 1) hinv n hn
    exact hiff.mpr rfl
  · intro hf3 P hinv n hn
    classical
    let g : FPS3 := fun x => if x = 0 then 0 else if P x then 1 else 0
    have hg0 : g 0 = 0 := rfl
    have hcoupled := (isTInvariant_iff_coupled P).mp hinv
    have hgCoupled : (∀ m, 1 ≤ m → g (2 * m) = g m) ∧ (∀ m, g (2 * m + 1) = g (3 * m + 2)) := by
      constructor
      · intro m hm
        have h2m0 : 2 * m ≠ 0 := by omega
        have hm0 : m ≠ 0 := by omega
        simp only [g, h2m0, hm0, ite_false]
        by_cases hPm : P m
        · have hP2m : P (2 * m) := (hcoupled.1 m hm).mpr hPm
          simp [hPm, hP2m]
        · have hP2m : ¬ P (2 * m) := fun h => hPm ((hcoupled.1 m hm).mp h)
          simp [hPm, hP2m]
      · intro m
        have h1 : 2 * m + 1 ≠ 0 := by omega
        have h2 : 3 * m + 2 ≠ 0 := by omega
        simp only [g, h1, h2, ite_false]
        by_cases hP : P (3 * m + 2)
        · have hP1 : P (2 * m + 1) := (hcoupled.2 m).mpr hP
          simp [hP, hP1]
        · have hP1 : ¬ P (2 * m + 1) := fun h => hP ((hcoupled.2 m).mp h)
          simp [hP, hP1]
    have heq := (collatzDiffEq_iff_coupled g hg0).mpr hgCoupled
    have hgn := hf3 g hg0 heq n hn
    have hn0 : n ≠ 0 := by omega
    simp only [g, hn0, ite_false, show (1 : Nat) ≠ 0 by decide] at hgn
    by_cases hPn : P n <;> by_cases hP1 : P 1 <;> simp [hPn, hP1] at hgn ⊢

end FPS3

end CollatzResearch
