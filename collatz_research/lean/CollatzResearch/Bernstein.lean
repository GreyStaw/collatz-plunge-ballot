import CollatzResearch.Core

namespace CollatzResearch

/-- 非平凡周期轨道的精确丢番图方程：
    若 iterT k n = n（k ≥ 1, n ≥ 1），则 2^k * n = 3^(S_k(n)) * n + C_k(n)，
    从而 (2^k - 3^(S_k(n))) * n = C_k(n)。 -/
theorem cycle_diophantine_eq {k n : Nat} (hcyc : iterT k n = n) :
    2 ^ k * n = 3 ^ (oddCount k n) * n + correctionTerm k n := by
  have h := trajectory_identity k n
  rw [hcyc] at h
  exact h

/-- 若 n ≥ 1 在周期 k 上闭合，且至少含 1 个奇数步，则 C_k(n) > 0 且 3^(S_k(n)) < 2^k。 -/
theorem correctionTerm_pos_of_odd {k n : Nat} (hodd : 1 ≤ oddCount k n) :
    1 ≤ correctionTerm k n := by
  induction k with
  | zero =>
    simp [oddCount] at hodd
  | succ k ih =>
    unfold oddCount at hodd
    unfold correctionTerm
    by_cases hp : parity k n = 0
    · simp [hp] at hodd ⊢
      exact ih hodd
    · simp [hp]
      have h2pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
      omega

theorem cycle_growth_bound {k n : Nat}
    (hcyc : iterT k n = n) (hodd : 1 ≤ oddCount k n) :
    3 ^ (oddCount k n) < 2 ^ k := by
  have heq := cycle_diophantine_eq hcyc
  have hcpos := correctionTerm_pos_of_odd hodd
  have hlt : 3 ^ oddCount k n * n < 2 ^ k * n := by omega
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- 对照试金石系统 T_-（对应负整数上的 3n+1，即正整数上的 3n-1）：
    用于严格检验任何候选新工具是否误杀真实存在的非平凡循环。 -/
def TMinus (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n - 1) / 2

def iterTMinus : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iterTMinus k (TMinus n)

/-- 对照反例 1：5 在 3n-1 下形成周期为 3 的非平凡循环 (5 → 7 → 10 → 5)。 -/
theorem TMinus_cycle_5 : iterTMinus 3 5 = 5 := by decide

/-- 对照反例 2：17 在 3n-1 下形成周期为 11 的非平凡循环。 -/
theorem TMinus_cycle_17 : iterTMinus 11 17 = 17 := by decide

end CollatzResearch
