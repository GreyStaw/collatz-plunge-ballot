namespace CollatzResearch

/-- 全整数 ℤ 上的压缩 3n+1 映射（使用欧几里得余数/整除，保证偶数精确折半、奇数精确 (3z+1)/2）。 -/
def TZ (z : Int) : Int :=
  if z % 2 = 0 then z / 2 else (3 * z + 1) / 2

/-- 全整数 ℤ 上的压缩 3n-1 映射。 -/
def TZMinus (z : Int) : Int :=
  if z % 2 = 0 then z / 2 else (3 * z - 1) / 2

def iterTZ : Nat → Int → Int
  | 0, z => z
  | k + 1, z => iterTZ k (TZ z)

def iterTZMinus : Nat → Int → Int
  | 0, z => z
  | k + 1, z => iterTZMinus k (TZMinus z)

/-- 精确交织定理（障碍 II 的形式化根源）：
    在 ℤ 上，取负映射 z ↦ -z 精确共轭 T_+ 与 T_-，即 T_+(-z) = -T_-(z)。 -/
theorem TZ_neg_intertwine (z : Int) : TZ (-z) = - TZMinus z := by
  unfold TZ TZMinus
  by_cases h : z % 2 = 0
  · have hneg : (-z) % 2 = 0 := by omega
    simp [h, hneg]
    omega
  · have hneg : (-z) % 2 ≠ 0 := by omega
    simp [h, hneg]
    omega

/-- 任意 k 步迭代的全局交织定理：T_+^k(-z) = -T_-^k(z)。 -/
theorem iterTZ_neg_intertwine (k : Nat) (z : Int) :
    iterTZ k (-z) = - iterTZMinus k z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    simp only [iterTZ, iterTZMinus, TZ_neg_intertwine]
    exact ih (TZMinus z)

/-- 模算术 No-Go 推论：对任意模数 M ≥ 1 与任意迭代步数 k，
    T_+^k(-z) ≡ -T_-^k(z) (mod M)。
    这说明任何仅依赖有限模同余类或射影极限 ℤ̂ = ∏_p ℤ_p 的纯局部论证，
    都无法区分 3n+1 与存在非平凡循环的 3n-1。 -/
theorem modular_symmetry_no_go (M k : Nat) (z : Int) :
    (iterTZ k (-z) + iterTZMinus k z) % (M : Int) = 0 := by
  rw [iterTZ_neg_intertwine]
  have h : -iterTZMinus k z + iterTZMinus k z = 0 := by omega
  rw [h]
  simp

/-- 负整数上的真实非平凡循环（直接由 Lean 内核归约验证）。 -/
theorem TZ_neg_cycle_1 : iterTZ 1 (-1) = -1 := by decide
theorem TZ_neg_cycle_5 : iterTZ 3 (-5) = -5 := by decide
theorem TZ_neg_cycle_17 : iterTZ 11 (-17) = -17 := by decide

end CollatzResearch
