import CollatzResearch.Core
import CollatzResearch.Bernstein

namespace CollatzResearch

/-- 奇数步数不超过总步数：S_k(n) ≤ k。 -/
theorem oddCount_le (k n : Nat) : oddCount k n ≤ k := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    unfold oddCount parity
    have hmod : iterT k n % 2 ≤ 1 := by omega
    omega

/-- 精确下界（无 Nat 减法下溢形式）：3^(S_k(n)) ≤ C_k(n) + 2^(S_k(n))，
    即 C_k(n) ≥ 3^(S_k(n)) - 2^(S_k(n))。对 1-cycle 精确取等。 -/
theorem correctionTerm_lower_bound (k n : Nat) :
    3 ^ (oddCount k n) ≤ correctionTerm k n + 2 ^ (oddCount k n) := by
  induction k with
  | zero =>
    simp [oddCount, correctionTerm]
  | succ k ih =>
    unfold oddCount correctionTerm
    by_cases hp : parity k n = 0
    · simp [hp]
      exact ih
    · have hp1 : parity k n = 1 := by
        unfold parity at hp ⊢
        omega
      have hle : oddCount k n ≤ k := oddCount_le k n
      have hpow_le : 2 ^ oddCount k n ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hle
      simp only [hp, ite_false]
      rw [hp1, Nat.pow_succ, Nat.pow_succ]
      omega

/-- 精确上界（无 Nat 减法下溢形式）：C_k(n) + 2^k ≤ 2^(k - S_k(n)) * 3^(S_k(n))，
    即 C_k(n) ≤ 2^(k - S_k(n)) * (3^(S_k(n)) - 2^(S_k(n)))。 -/
theorem correctionTerm_upper_bound (k n : Nat) :
    correctionTerm k n + 2 ^ k ≤ 2 ^ (k - oddCount k n) * 3 ^ (oddCount k n) := by
  induction k with
  | zero =>
    simp [oddCount, correctionTerm]
  | succ k ih =>
    have hle : oddCount k n ≤ k := oddCount_le k n
    unfold oddCount correctionTerm
    by_cases hp : parity k n = 0
    · simp only [hp, ite_true, Nat.add_zero]
      have hsub : k + 1 - oddCount k n = (k - oddCount k n) + 1 := by omega
      rw [hsub, Nat.pow_succ, Nat.pow_succ]
      have hmul : 2 ^ (k - oddCount k n) * 2 * 3 ^ oddCount k n =
          2 * (2 ^ (k - oddCount k n) * 3 ^ oddCount k n) := by
        rw [Nat.mul_comm (2 ^ (k - oddCount k n)) 2, Nat.mul_assoc]
      rw [hmul]
      omega
    · have hp1 : parity k n = 1 := by
        unfold parity at hp ⊢
        omega
      simp only [hp, ite_false]
      rw [hp1]
      have hsub : k + 1 - (oddCount k n + 1) = k - oddCount k n := by omega
      rw [hsub, Nat.pow_succ, Nat.pow_succ]
      have hmul : 2 ^ (k - oddCount k n) * (3 ^ oddCount k n * 3) =
          3 * (2 ^ (k - oddCount k n) * 3 ^ oddCount k n) := by
        rw [← Nat.mul_assoc, Nat.mul_comm _ 3]
      rw [hmul]
      omega

/-- 周期轨道的双边精确夹逼界：
    对任意周期 k 的轨道 T^k(n) = n，精确满足
      3^S ≤ (2^k - 3^S) * n + 2^S
      (2^k - 3^S) * n + 2^k ≤ 2^(k - S) * 3^S。 -/
theorem cycle_exact_sandwich {k n : Nat} (hcyc : iterT k n = n) :
    3 ^ oddCount k n + 3 ^ oddCount k n * n ≤ 2 ^ k * n + 2 ^ oddCount k n ∧
    2 ^ k * n + 2 ^ k ≤ 3 ^ oddCount k n * n + 2 ^ (k - oddCount k n) * 3 ^ oddCount k n := by
  have heq := cycle_diophantine_eq hcyc
  have hlo := correctionTerm_lower_bound k n
  have hhi := correctionTerm_upper_bound k n
  constructor <;> omega

/-- 可达 1 谓词。 -/
def ReachesOne (n : Nat) : Prop :=
  ∃ k : Nat, iterT k n = 1

/-- 极小反例定义：n₀ ≥ 1 不到达 1，且所有 1 ≤ m < n₀ 均到达 1。 -/
def IsMinCounterexample (n₀ : Nat) : Prop :=
  1 ≤ n₀ ∧ ¬ ReachesOne n₀ ∧ ∀ m : Nat, 1 ≤ m → m < n₀ → ReachesOne m

/-- 若 T^j(n) 到达 1，则 n 到达 1。 -/
theorem reachesOne_of_iterT {j n : Nat} (h : ReachesOne (iterT j n)) : ReachesOne n := by
  obtain ⟨k, hk⟩ := h
  refine ⟨j + k, ?_⟩
  have hcomp : ∀ a b x, iterT (a + b) x = iterT b (iterT a x) := by
    intro a
    induction a with
    | zero =>
      intro b x
      simp [iterT]
    | succ a ih =>
      intro b x
      rw [Nat.succ_add, iterT, iterT, ih]
  rw [hcomp]
  exact hk

/-- 若 x 到达 1 且 T^j(x) = y（且 x ≥ 1），则 y 也到达 1。 -/
theorem reachesOne_iterT {j x : Nat} (hx : ReachesOne x) : ReachesOne (iterT j x) := by
  induction j generalizing x with
  | zero => exact hx
  | succ j ih =>
    rw [iterT]
    apply ih
    obtain ⟨k, hk⟩ := hx
    cases k with
    | zero =>
      simp [iterT] at hk
      subst hk
      exact ⟨1, by simp [iterT, T_one, T_two]⟩
    | succ k' =>
      exact ⟨k', hk⟩

/-- 极小反例必满足 n₀ ≥ 2。 -/
theorem min_ce_ge_two {n₀ : Nat} (h : IsMinCounterexample n₀) : 2 ≤ n₀ := by
  rcases h with ⟨hpos, hno, _⟩
  by_cases h1 : n₀ = 1
  · subst h1
    exact absurd ⟨0, rfl⟩ hno
  · omega

/-- 前向 2-adic 筛：极小反例必满足 n₀ ≡ 3 (mod 4)。 -/
theorem min_ce_mod4 {n₀ : Nat} (h : IsMinCounterexample n₀) : n₀ % 4 = 3 := by
  have hge2 := min_ce_ge_two h
  rcases h with ⟨_, hno, hmin⟩
  by_cases heven : n₀ % 2 = 0
  · have hlt : T n₀ < n₀ := by
      unfold T
      simp [heven]
      omega
    have hpos : 1 ≤ T n₀ := T_pos (by omega)
    exact absurd (reachesOne_of_iterT (j := 1) (hmin (T n₀) hpos hlt)) hno
  · by_cases h1mod4 : n₀ % 4 = 1
    · have hlt : iterT 2 n₀ < n₀ := by
        have hm : n₀ = 4 * (n₀ / 4) + 1 := by omega
        have hstep1 : T n₀ = 6 * (n₀ / 4) + 2 := by
          unfold T
          have : n₀ % 2 ≠ 0 := heven
          simp [this]
          omega
        have hstep2 : T (T n₀) = 3 * (n₀ / 4) + 1 := by
          rw [hstep1]
          unfold T
          have : (6 * (n₀ / 4) + 2) % 2 = 0 := by omega
          simp [this]
          omega
        change T (T n₀) < n₀
        rw [hstep2]
        omega
      have hpos : 1 ≤ iterT 2 n₀ := iterT_pos 2 (by omega)
      exact absurd (reachesOne_of_iterT (j := 2) (hmin (iterT 2 n₀) hpos hlt)) hno
    · omega

/-- 后向 3-adic 筛（深度 1）：极小反例绝不满足 n₀ ≡ 2 (mod 3)。 -/
theorem min_ce_not_2mod3 {n₀ : Nat} (h : IsMinCounterexample n₀) : n₀ % 3 ≠ 2 := by
  have hge2 := min_ce_ge_two h
  rcases h with ⟨_, hno, hmin⟩
  intro h2
  let m := n₀ / 3
  let x := 2 * m + 1
  have hxpos : 1 ≤ x := by omega
  have hxlt : x < n₀ := by omega
  have hTx : T x = n₀ := by
    change T (2 * m + 1) = n₀
    rw [T_odd]
    omega
  have hxReach : ReachesOne x := hmin x hxpos hxlt
  have hnReach : ReachesOne n₀ := by
    have := reachesOne_iterT (j := 1) hxReach
    simpa [iterT, hTx] using this
  exact hno hnReach

/-- 后向 3-adic 筛（深度 2）：极小反例绝不满足 n₀ ≡ 4 (mod 9)。 -/
theorem min_ce_not_4mod9 {n₀ : Nat} (h : IsMinCounterexample n₀) : n₀ % 9 ≠ 4 := by
  have hge2 := min_ce_ge_two h
  rcases h with ⟨_, hno, hmin⟩
  intro h4
  let t := n₀ / 9
  let x := 8 * t + 3
  have hxpos : 1 ≤ x := by omega
  have hxlt : x < n₀ := by omega
  have hT1 : T x = 12 * t + 5 := by
    have : x = 2 * (4 * t + 1) + 1 := by omega
    rw [this, T_odd]
    omega
  have hT2 : T (12 * t + 5) = 18 * t + 8 := by
    have : 12 * t + 5 = 2 * (6 * t + 2) + 1 := by omega
    rw [this, T_odd]
    omega
  have hT3 : T (18 * t + 8) = n₀ := by
    have : 18 * t + 8 = 2 * (9 * t + 4) := by omega
    rw [this, T_even]
    omega
  have hiter3 : iterT 3 x = n₀ := by
    simp [iterT, hT1, hT2, hT3]
  have hxReach : ReachesOne x := hmin x hxpos hxlt
  have hnReach : ReachesOne n₀ := by
    have := reachesOne_iterT (j := 3) hxReach
    simpa [hiter3] using this
  exact hno hnReach

end CollatzResearch
