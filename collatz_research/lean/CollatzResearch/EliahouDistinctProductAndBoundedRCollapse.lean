import CollatzResearch.SharpHotPowerLawAndPeakRefinement

/-!
# Round 26（半壁 II 零乞题深化）：纯 `Nat` 互异元素 Eliahou–Hercher 9 次/3 次模 6 望远镜、`S ≥ c·x_min^(1/15)` 指数突破与 `b.r ≤ 28` 峰值 7.9 倍坍缩

本模块完全在纯 Lean 4 内核（仅依赖 `Init`，零 Mathlib、零 `sorry`、零穷举、零 `PolyMinEKGrowth`）中，
针对半壁 II 剩余高极大值简单循环前沿建立三组核心非平凡结构定理（涉及 Rhin 1987 `Log23IrrationalityMeasure A C₁`
的定理均保持参数显式化，可取已严谨证明的 `A = 14, C₁ = 458`）：

1. **纯 `Nat` 互异模 6 列表排序与 3 次代数因子分解（零对数、零实数！）**：
   - 对任意两两互异（`Pairwise (· ≠ ·)`）的正整数列表进行纯结构插入排序 `sortAsc`，保长度、保成员、保乘积；
   - 任何严格递增且全员落在 `{1, 5} (mod 6)` 的列表必满足模 6 配对递进 `a + 2 ≤ b ∧ a + 6 ≤ c`；
   - 用纯 3 次代数分解（零高次展开！）：
     - 块级：`∀ c ≥ 2, (c + 1)^3 * (2*c - 3) < c^3 * (2*c + 3)`；
     - 步级：`∀ c ≥ 1, (3*c + 1)^3 * (2*c - 1) < (3*c)^3 * (2*c + 1)` 与
       `∀ c ≥ 2, (2*c + 1)^3 * (2*c - 3) < (2*c - 1)^3 * (2*c + 3)`，
       立方相乘 5 行即得 9 次精确步进不等式 `∀ c ≥ 2, (3*c + 1)^9 * (2*c - 3) < (3*c)^9 * (2*c + 3)`！
2. **无条件纯 `Nat` 块级 3 次 & 步级 9 次 Eliahou–Hercher 望远镜定理（零 Rhin、零 `m < x_min`！）**：
   - `simple_cycle_block_cube_telescoping`：对一切简单非平凡 `m`-块循环，
     `2 ^ (3 * sumRE) * (2 * x_min - 5) < 3 ^ (3 * sumR) * (2 * x_min + 6 * m - 5)`，
     且无条件（无需 `m < x_min`！）导出 `(2 ^ sumRE - 3 ^ sumR) * (2 * x_min - 5) < 3 ^ sumR * (2 * m)`；
   - `simple_cycle_block_rhin_direct_bound`：联合 Rhin 1987 与 Module 31 精确 `sumRE ≤ 2 * sumR`，
     `2 * x_min - 5 < C₁ * (2 * sumR) ^ A * (2 * m)`；
   - `cycle_odd_product_identity`：任意闭合循环精确奇数乘积恒等式 `2 ^ k * ∏ y_j = ∏ (3 * y_j + 1)`；
   - `simple_cycle_eliahou_pow9_bound`：对一切简单非平凡闭合循环（`x_min ≥ 3`），无条件成立
     `2 ^ (9 * k) * (2 * x_min - 5) < 3 ^ (9 * S) * (2 * x_min + 6 * S - 5)` 及
     `3 * (2 ^ k - 3 ^ S) * (2 * x_min - 5) < 3 ^ S * (2 * S)`；
   - `simple_cycle_oddCount_power_law_of_log23`：联合 Rhin 1987 与 `k ≤ 2 * S`，
     将一般非平凡简单循环的奇数步计数幂律指数从 `239` / `29` 彻底压至 **`A + 1 = 15`**：
     **`3 * (2 * x_min - 5) < C₁ * (2 * oddCount k n) ^ (A + 1)`**！
3. **一般收缩-冷等价坍缩与 `b.r ≤ 28` 循环指数 `239 → 29` / 峰值 `L/163.5 → L/20.7` 7.9 倍锐化**：
   - `hot_eq_exp_of_all_contractive_cold`：凡循环内所有收缩块皆为 `c`-冷块，则 `hotBlockCount c = expansiveBlockCount` 且 `hotCSumR c = expSumR`；
   - `contractive_r_le_28_is_cold26`：由 `log₂ 3` 渐近分数 `2^46 / 3^29` 是首个进入 `(1, 27/26)` 的上渐近收敛值，
     一切满足 `1 ≤ b.r ≤ 28` 的收缩块自动为 `26`-冷块；
   - `bounded_r28_cycle_expSumR_power_law_29_of_log23` & `bounded_r28_cycle_expBlockCount_sharp_20_of_log23`：
     对一切满足 `∀ b, b.r ≤ 28` 的非平凡循环（零冷度限制！），扩张游程和幂律指数由 `239` 坍缩 8.2 倍至 **`29`**，
     且扩张峰值个数下界由 `L / 163.52` 锐化 **7.9 倍**至 **`P_exp ≥ L / 20.72`**！
-/

namespace CollatzResearch

/-! ## 第一节：纯 `Nat` 互异列表排序、乘积保持与模 6 配对递进 -/

/-- 自然数列表元素连乘积 `∏ x`。 -/
def prodList : List Nat → Nat
  | [] => 1
  | a :: l => a * prodList l

/-- 自然数列表 `(x + 1)` 连乘积 `∏ (x + 1)`。 -/
def prodSuccList : List Nat → Nat
  | [] => 1
  | a :: l => (a + 1) * prodSuccList l

/-- 自然数列表 `(3*x + 1)` 连乘积 `∏ (3*x + 1)`。 -/
def prodThreeMulAddOne : List Nat → Nat
  | [] => 1
  | a :: l => (3 * a + 1) * prodThreeMulAddOne l

/-- 严格递增自然数列表谓词。 -/
inductive SortedLt : List Nat → Prop
  | nil : SortedLt []
  | cons {a : Nat} {l : List Nat} : (∀ x ∈ l, a < x) → SortedLt l → SortedLt (a :: l)

private def insertAsc (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: insertAsc a l

private def sortAsc : List Nat → List Nat
  | [] => []
  | a :: l => insertAsc a (sortAsc l)

private theorem mem_insertAsc (a x : Nat) : ∀ l : List Nat, x ∈ insertAsc a l ↔ x = a ∨ x ∈ l := by
  intro l
  induction l with
  | nil => simp [insertAsc]
  | cons b rest ih =>
    simp only [insertAsc]
    by_cases hle : a ≤ b
    · simp only [hle, ↓reduceIte, List.mem_cons]
    · simp only [hle, ↓reduceIte, List.mem_cons, ih]
      constructor
      · intro h; rcases h with rfl | rfl | hr
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hr)
      · intro h; rcases h with rfl | (rfl | hr)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hr)

private theorem length_insertAsc (a : Nat) : ∀ l : List Nat, (insertAsc a l).length = l.length + 1 := by
  intro l
  induction l with
  | nil => rfl
  | cons b rest ih =>
    simp only [insertAsc]
    by_cases hle : a ≤ b
    · simp only [hle, ↓reduceIte, List.length_cons]
    · simp only [hle, ↓reduceIte, List.length_cons, ih]

private theorem prodList_insertAsc (a : Nat) : ∀ l : List Nat, prodList (insertAsc a l) = a * prodList l := by
  intro l
  induction l with
  | nil => simp [insertAsc, prodList]
  | cons b rest ih =>
    simp only [insertAsc]
    by_cases hle : a ≤ b
    · simp only [hle, ↓reduceIte, prodList]
    · simp only [hle, ↓reduceIte, prodList, ih]
      ac_rfl

private theorem prodSuccList_insertAsc (a : Nat) :
    ∀ l : List Nat, prodSuccList (insertAsc a l) = (a + 1) * prodSuccList l := by
  intro l
  induction l with
  | nil => simp [insertAsc, prodSuccList]
  | cons b rest ih =>
    simp only [insertAsc]
    by_cases hle : a ≤ b
    · simp only [hle, ↓reduceIte, prodSuccList]
    · simp only [hle, ↓reduceIte, prodSuccList, ih]
      ac_rfl

private theorem prodThreeMulAddOne_insertAsc (a : Nat) :
    ∀ l : List Nat, prodThreeMulAddOne (insertAsc a l) = (3 * a + 1) * prodThreeMulAddOne l := by
  intro l
  induction l with
  | nil => simp [insertAsc, prodThreeMulAddOne]
  | cons b rest ih =>
    simp only [insertAsc]
    by_cases hle : a ≤ b
    · simp only [hle, ↓reduceIte, prodThreeMulAddOne]
    · simp only [hle, ↓reduceIte, prodThreeMulAddOne, ih]
      ac_rfl

private theorem sortedLt_insertAsc (a : Nat) :
    ∀ {l : List Nat}, SortedLt l → (∀ x ∈ l, a ≠ x) → SortedLt (insertAsc a l) := by
  intro l hs hne
  induction hs with
  | nil =>
    exact SortedLt.cons (fun _ h => by cases h) SortedLt.nil
  | @cons b rest hlt hrest ih =>
    simp only [insertAsc]
    by_cases hle : a ≤ b
    · simp only [hle, ↓reduceIte]
      have hab : a < b := by
        have h1 : a ≠ b := hne b (List.mem_cons_self _ _)
        omega
      refine SortedLt.cons ?_ (SortedLt.cons hlt hrest)
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hr
      · exact hab
      · exact Nat.lt_trans hab (hlt x hr)
    · simp only [hle, ↓reduceIte]
      have hba : b < a := by omega
      have hne_rest : ∀ x ∈ rest, a ≠ x := fun x hx => hne x (List.mem_cons_of_mem _ hx)
      refine SortedLt.cons ?_ (ih hne_rest)
      intro x hx
      rw [mem_insertAsc] at hx
      rcases hx with rfl | hr
      · exact hba
      · exact hlt x hr

private theorem sortAsc_spec :
    ∀ {l : List Nat}, l.Pairwise (· ≠ ·) →
      SortedLt (sortAsc l) ∧
        (sortAsc l).length = l.length ∧
        (∀ x, x ∈ sortAsc l ↔ x ∈ l) ∧
        prodList (sortAsc l) = prodList l ∧
        prodSuccList (sortAsc l) = prodSuccList l ∧
        prodThreeMulAddOne (sortAsc l) = prodThreeMulAddOne l := by
  intro l hpw
  induction hpw with
  | nil =>
    exact ⟨SortedLt.nil, rfl, fun _ => Iff.rfl, rfl, rfl, rfl⟩
  | @cons a rest hne _ ih =>
    rcases ih with ⟨hsort, hlen, hmem, hp1, hp2, hp3⟩
    have hne_s : ∀ x ∈ sortAsc rest, a ≠ x := fun x hx => hne x ((hmem x).mp hx)
    refine ⟨sortedLt_insertAsc a hsort hne_s, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [sortAsc, length_insertAsc, hlen, List.length_cons]
    · intro x
      simp only [sortAsc, mem_insertAsc, List.mem_cons, hmem]
    · simp only [sortAsc, prodList_insertAsc, prodList, hp1]
    · simp only [sortAsc, prodSuccList_insertAsc, prodSuccList, hp2]
    · simp only [sortAsc, prodThreeMulAddOne_insertAsc, prodThreeMulAddOne, hp3]

private theorem prodList_pos : ∀ {l : List Nat}, (∀ x ∈ l, 1 ≤ x) → 1 ≤ prodList l := by
  intro l hpos
  induction l with
  | nil => simp [prodList]
  | cons a rest ih =>
    simp only [prodList]
    exact Nat.mul_pos (hpos a (List.mem_cons_self _ _))
      (ih (fun x hx => hpos x (List.mem_cons_of_mem _ hx)))

/-- **模 6 配对递进引理**：若 `a < b < c` 均与 `6` 互素（奇数且不被 `3` 整除），则 `a + 2 ≤ b ∧ a + 6 ≤ c`。 -/
theorem mod6_pair_step {a b c : Nat}
    (hab : a < b) (hbc : b < c)
    (ha2 : a % 2 = 1) (ha3 : a % 3 ≠ 0)
    (hb2 : b % 2 = 1) (hb3 : b % 3 ≠ 0)
    (hc2 : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    a + 2 ≤ b ∧ a + 6 ≤ c := by
  have ha6 : a % 6 = 1 ∨ a % 6 = 5 := by omega
  have hb6 : b % 6 = 1 ∨ b % 6 = 5 := by omega
  have hc6 : c % 6 = 1 ∨ c % 6 = 5 := by omega
  omega

/-! ## 第二节：3 次代数分解与 3 次/9 次模 6 望远镜核心不等式 -/

private theorem pow3_expand (a : Nat) : a ^ 3 = a * a * a := by
  rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]

private theorem poly_cube_mul_lin (a b c d t : Nat) :
    (a * t + b) ^ 3 * (c * t + d) =
      (a * a * a * c) * (t * t * t * t) +
      (a * a * a * d + 3 * a * a * b * c) * (t * t * t) +
      (3 * a * a * b * d + 3 * a * b * b * c) * (t * t) +
      (3 * a * b * b * d + b * b * b * c) * t +
      b * b * b * d := by
  have hsq : (a * t + b) * (a * t + b) = a * a * (t * t) + 2 * (a * b) * t + b * b := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have t1 : a * t * (a * t) = a * a * (t * t) := by ac_rfl
    have t2 : a * t * b = a * b * t := by ac_rfl
    have t3 : b * (a * t) = a * b * t := by ac_rfl
    have t4 : 2 * (a * b) * t = a * b * t + a * b * t := by
      have : (2 : Nat) = 1 + 1 := rfl
      rw [this, Nat.add_mul, Nat.one_mul, Nat.add_mul]
    rw [t1, t2, t3, t4]; omega
  have hcu : (a * t + b) ^ 3 =
      a * a * a * (t * t * t) + (3 * a * a * b) * (t * t) + (3 * a * b * b) * t + b * b * b := by
    rw [pow3_expand, hsq, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have u1 : a * a * (t * t) * (a * t) = a * a * a * (t * t * t) := by ac_rfl
    have u2 : a * a * (t * t) * b = a * a * b * (t * t) := by ac_rfl
    have u3 : 2 * (a * b) * t * (a * t) = 2 * (a * a * b * (t * t)) := by ac_rfl
    have u4 : 2 * (a * b) * t * b = 2 * (a * b * b * t) := by ac_rfl
    have u5 : b * b * (a * t) = a * b * b * t := by ac_rfl
    have u6 : 3 * a * a * b * (t * t) = 3 * (a * a * b * (t * t)) := by ac_rfl
    have u7 : 3 * a * b * b * t = 3 * (a * b * b * t) := by ac_rfl
    rw [u1, u2, u3, u4, u5, u6, u7]; omega
  rw [hcu, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  have v1 : a * a * a * (t * t * t) * (c * t) = a * a * a * c * (t * t * t * t) := by ac_rfl
  have v2 : a * a * a * (t * t * t) * d = a * a * a * d * (t * t * t) := by ac_rfl
  have v3 : 3 * a * a * b * (t * t) * (c * t) = 3 * a * a * b * c * (t * t * t) := by ac_rfl
  have v4 : 3 * a * a * b * (t * t) * d = 3 * a * a * b * d * (t * t) := by ac_rfl
  have v5 : 3 * a * b * b * t * (c * t) = 3 * a * b * b * c * (t * t) := by ac_rfl
  have v6 : 3 * a * b * b * t * d = 3 * a * b * b * d * t := by ac_rfl
  have v7 : b * b * b * (c * t) = b * b * b * c * t := by ac_rfl
  rw [v1, v2, v3, v4, v5, v6, v7, Nat.add_mul, Nat.add_mul, Nat.add_mul]
  omega

private theorem block_cube_step_ge2 {c : Nat} (hc : 2 ≤ c) :
    (c + 1) ^ 3 * (2 * c - 3) < c ^ 3 * (2 * c + 3) := by
  obtain ⟨t, rfl⟩ : ∃ t, c = t + 2 := ⟨c - 2, by omega⟩
  have hsub : 2 * (t + 2) - 3 = 2 * t + 1 := by omega
  have hadd : 2 * (t + 2) + 3 = 2 * t + 7 := by omega
  have h1 : t + 2 + 1 = 1 * t + 3 := by omega
  have h2 : t + 2 = 1 * t + 2 := by omega
  rw [hsub, hadd, h1]
  conv => rhs; rw [h2]
  rw [poly_cube_mul_lin 1 3 2 1 t, poly_cube_mul_lin 1 2 2 7 t]
  omega

private theorem shift_2b_sub5_lt {b : Nat} (hb : 3 ≤ b) :
    (2 * b - 5) * (2 * b + 3) < (2 * b - 3) * (2 * b + 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, b = t + 3 := ⟨b - 3, by omega⟩
  have h1 : 2 * (t + 3) - 5 = 2 * t + 1 := by omega
  have h2 : 2 * (t + 3) + 3 = 2 * t + 9 := by omega
  have h3 : 2 * (t + 3) - 3 = 2 * t + 3 := by omega
  have h4 : 2 * (t + 3) + 1 = 2 * t + 7 := by omega
  rw [h1, h2, h3, h4]
  simp only [Nat.mul_add, Nat.add_mul]
  omega

private theorem block_cube_step_ge3_shifted {b : Nat} (hb : 3 ≤ b) :
    (b + 1) ^ 3 * (2 * b - 5) < b ^ 3 * (2 * b + 1) := by
  have h1 := block_cube_step_ge2 (by omega : 2 ≤ b)
  have h2 := shift_2b_sub5_lt hb
  have hm1 := Nat.mul_lt_mul_of_pos_right h1 (by omega : 0 < 2 * b - 5)
  have hm2 := Nat.mul_lt_mul_of_pos_left h2 (Nat.pow_pos (by omega : 0 < b) : 0 < b ^ 3)
  have hL : (b + 1) ^ 3 * (2 * b - 3) * (2 * b - 5) =
      (b + 1) ^ 3 * (2 * b - 5) * (2 * b - 3) := by ac_rfl
  have hM : b ^ 3 * (2 * b + 3) * (2 * b - 5) = b ^ 3 * ((2 * b - 5) * (2 * b + 3)) := by ac_rfl
  have hR : b ^ 3 * ((2 * b - 3) * (2 * b + 1)) = b ^ 3 * (2 * b + 1) * (2 * b - 3) := by ac_rfl
  rw [hL, hM] at hm1
  rw [hR] at hm2
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_trans hm1 hm2)

private theorem step_pow3_ge1 {c : Nat} (hc : 1 ≤ c) :
    (3 * c + 1) ^ 3 * (2 * c - 1) < (3 * c) ^ 3 * (2 * c + 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, c = t + 1 := ⟨c - 1, by omega⟩
  have hsub : 2 * (t + 1) - 1 = 2 * t + 1 := by omega
  have hadd : 2 * (t + 1) + 1 = 2 * t + 3 := by omega
  have h3a : 3 * (t + 1) + 1 = 3 * t + 4 := by omega
  have h3b : 3 * (t + 1) = 3 * t + 3 := by omega
  rw [hsub, hadd, h3a, h3b, poly_cube_mul_lin 3 4 2 1 t, poly_cube_mul_lin 3 3 2 3 t]
  omega

private theorem step_cubic_bridge_ge2 {c : Nat} (hc : 2 ≤ c) :
    (2 * c + 1) ^ 3 * (2 * c - 3) < (2 * c - 1) ^ 3 * (2 * c + 3) := by
  obtain ⟨t, rfl⟩ : ∃ t, c = t + 2 := ⟨c - 2, by omega⟩
  have h1 : 2 * (t + 2) + 1 = 2 * t + 5 := by omega
  have h2 : 2 * (t + 2) - 3 = 2 * t + 1 := by omega
  have h3 : 2 * (t + 2) - 1 = 2 * t + 3 := by omega
  have h4 : 2 * (t + 2) + 3 = 2 * t + 7 := by omega
  rw [h1, h2, h3, h4, poly_cube_mul_lin 2 5 2 1 t, poly_cube_mul_lin 2 3 2 7 t]
  omega

/-- **2a. 步级 9 次望远镜核心引理（仅靠 3 次分解 5 行证出！）**：
    对一切 `c ≥ 2`，精确成立 `(3 * c + 1) ^ 9 * (2 * c - 3) < (3 * c) ^ 9 * (2 * c + 3)`。 -/
theorem step_pow9_ge2 {c : Nat} (hc : 2 ≤ c) :
    (3 * c + 1) ^ 9 * (2 * c - 3) < (3 * c) ^ 9 * (2 * c + 3) := by
  have h3 := step_pow3_ge1 (by omega : 1 ≤ c)
  have h3cube : ((3 * c + 1) ^ 3 * (2 * c - 1)) ^ 3 < ((3 * c) ^ 3 * (2 * c + 1)) ^ 3 := by
    have hpos : 0 < (3 * c + 1) ^ 3 * (2 * c - 1) :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    have hsq := Nat.mul_lt_mul_of_lt_of_le h3 (Nat.le_of_lt h3) (Nat.lt_trans hpos h3)
    have hcu := Nat.mul_lt_mul_of_lt_of_le hsq (Nat.le_of_lt h3) (Nat.lt_trans hpos h3)
    simpa only [pow3_expand] using hcu
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h3cube
  have h9 : (3 : Nat) * 3 = 9 := rfl
  rw [h9] at h3cube
  have hbr := step_cubic_bridge_ge2 hc
  have hm1 := Nat.mul_lt_mul_of_pos_right h3cube (by omega : 0 < 2 * c - 3)
  have hm2 := Nat.mul_lt_mul_of_pos_left hbr (Nat.pow_pos (by omega : 0 < 3 * c) : 0 < (3 * c) ^ 9)
  have hL : (3 * c + 1) ^ 9 * (2 * c - 1) ^ 3 * (2 * c - 3) =
      (3 * c + 1) ^ 9 * (2 * c - 3) * (2 * c - 1) ^ 3 := by ac_rfl
  have hM : (3 * c) ^ 9 * (2 * c + 1) ^ 3 * (2 * c - 3) =
      (3 * c) ^ 9 * ((2 * c + 1) ^ 3 * (2 * c - 3)) := by ac_rfl
  have hR : (3 * c) ^ 9 * ((2 * c - 1) ^ 3 * (2 * c + 3)) =
      (3 * c) ^ 9 * (2 * c + 3) * (2 * c - 1) ^ 3 := by ac_rfl
  rw [hL, hM] at hm1
  rw [hR] at hm2
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_trans hm1 hm2)

private theorem step_pow9_ge3_shifted {b : Nat} (hb : 3 ≤ b) :
    (3 * b + 1) ^ 9 * (2 * b - 5) < (3 * b) ^ 9 * (2 * b + 1) := by
  have h1 := step_pow9_ge2 (by omega : 2 ≤ b)
  have h2 := shift_2b_sub5_lt hb
  have hm1 := Nat.mul_lt_mul_of_pos_right h1 (by omega : 0 < 2 * b - 5)
  have hm2 := Nat.mul_lt_mul_of_pos_left h2 (Nat.pow_pos (by omega : 0 < 3 * b) : 0 < (3 * b) ^ 9)
  have hL : (3 * b + 1) ^ 9 * (2 * b - 3) * (2 * b - 5) =
      (3 * b + 1) ^ 9 * (2 * b - 5) * (2 * b - 3) := by ac_rfl
  have hM : (3 * b) ^ 9 * (2 * b + 3) * (2 * b - 5) =
      (3 * b) ^ 9 * ((2 * b - 5) * (2 * b + 3)) := by ac_rfl
  have hR : (3 * b) ^ 9 * ((2 * b - 3) * (2 * b + 1)) =
      (3 * b) ^ 9 * (2 * b + 1) * (2 * b - 3) := by ac_rfl
  rw [hL, hM] at hm1
  rw [hR] at hm2
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_trans hm1 hm2)

private theorem mono_succ_pow3 {x y : Nat} (hxy : x ≤ y) :
    (y + 1) ^ 3 * x ^ 3 ≤ y ^ 3 * (x + 1) ^ 3 := by
  have h1 : (y + 1) * x ≤ y * (x + 1) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]; omega
  have h3 := Nat.pow_le_pow_left h1 3
  rwa [Nat.mul_pow, Nat.mul_pow] at h3

private theorem mono_three_mul_add_one_pow9 {x y : Nat} (hxy : x ≤ y) :
    (3 * y + 1) ^ 9 * (3 * x) ^ 9 ≤ (3 * y) ^ 9 * (3 * x + 1) ^ 9 := by
  have h1 : (3 * y + 1) * (3 * x) ≤ (3 * y) * (3 * x + 1) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
    have hcomm : 3 * y * (3 * x) = 3 * x * (3 * y) := by ac_rfl
    omega
  have h9 := Nat.pow_le_pow_left h1 9
  rw [Nat.mul_pow (3 * y + 1) (3 * x) 9, Nat.mul_pow (3 * y) (3 * x + 1) 9] at h9
  exact h9

private theorem sortedLt_block_cube_telescope :
    ∀ N (l : List Nat) (xmin : Nat),
      l.length ≤ N → 1 ≤ l.length → 3 ≤ xmin →
      SortedLt l →
      (∀ x ∈ l, xmin ≤ x ∧ x % 2 = 1 ∧ x % 3 ≠ 0) →
      (prodSuccList l) ^ 3 * (2 * xmin - 5) <
        (prodList l) ^ 3 * (2 * xmin + 6 * l.length - 5) := by
  intro N
  induction N with
  | zero => intro l _ hN h1; omega
  | succ N ih =>
    intro l xmin hN hlen hxm hsort hall
    cases l with
    | nil => simp at hlen
    | cons a l1 =>
      cases hsort with
      | cons hlt_a hsort1 =>
        have ha := hall a (List.mem_cons_self _ _)
        -- 单元素：用 (a+1)^3 / a^3 ≤ (xmin+1)^3 / xmin^3 与 block_cube_step_ge3_shifted
        have hstep_a : (a + 1) ^ 3 * (2 * xmin - 5) < a ^ 3 * (2 * xmin + 1) := by
          have hm := mono_succ_pow3 ha.1
          have hb := block_cube_step_ge3_shifted hxm
          have h1 := Nat.mul_le_mul_right (2 * xmin - 5) hm
          have h2 := Nat.mul_lt_mul_of_pos_left hb (Nat.pow_pos (by omega : 0 < a) : 0 < a ^ 3)
          have hL : (a + 1) ^ 3 * xmin ^ 3 * (2 * xmin - 5) =
              (a + 1) ^ 3 * (2 * xmin - 5) * xmin ^ 3 := by ac_rfl
          have hM : a ^ 3 * (xmin + 1) ^ 3 * (2 * xmin - 5) =
              a ^ 3 * ((xmin + 1) ^ 3 * (2 * xmin - 5)) := by ac_rfl
          have hR : a ^ 3 * (xmin ^ 3 * (2 * xmin + 1)) =
              a ^ 3 * (2 * xmin + 1) * xmin ^ 3 := by ac_rfl
          rw [hL, hM] at h1
          rw [hR] at h2
          exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h1 h2)
        cases l1 with
        | nil =>
          simp only [prodSuccList, prodList, Nat.mul_one, List.length_cons, List.length_nil]
          have heq : 2 * xmin + 6 * (0 + 1) - 5 = 2 * xmin + 1 := by omega
          rw [heq]
          exact hstep_a
        | cons b l2 =>
          cases hsort1 with
          | cons hlt_b hsort2 =>
            have hb := hall b (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
            have hab_lt : a < b := hlt_a b (List.mem_cons_self _ _)
            have hxb : xmin + 2 ≤ b := by omega
            have hstep_b : (b + 1) ^ 3 * (2 * xmin + 1) < b ^ 3 * (2 * xmin + 7) := by
              have hm := mono_succ_pow3 hxb
              have hbc := block_cube_step_ge2 (by omega : 2 ≤ xmin + 2)
              have hs1 : 2 * (xmin + 2) - 3 = 2 * xmin + 1 := by omega
              have hs2 : 2 * (xmin + 2) + 3 = 2 * xmin + 7 := by omega
              rw [hs1, hs2] at hbc
              have h1 := Nat.mul_le_mul_right (2 * xmin + 1) hm
              have h2 := Nat.mul_lt_mul_of_pos_left hbc (Nat.pow_pos (by omega : 0 < b) : 0 < b ^ 3)
              have hL : (b + 1) ^ 3 * (xmin + 2) ^ 3 * (2 * xmin + 1) =
                  (b + 1) ^ 3 * (2 * xmin + 1) * (xmin + 2) ^ 3 := by ac_rfl
              have hM : b ^ 3 * (xmin + 2 + 1) ^ 3 * (2 * xmin + 1) =
                  b ^ 3 * ((xmin + 2 + 1) ^ 3 * (2 * xmin + 1)) := by ac_rfl
              have hR : b ^ 3 * ((xmin + 2) ^ 3 * (2 * xmin + 7)) =
                  b ^ 3 * (2 * xmin + 7) * (xmin + 2) ^ 3 := by ac_rfl
              rw [hL, hM] at h1
              rw [hR] at h2
              exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h1 h2)
            -- 合并配对 (a, b): ((a+1)*(b+1))^3 * (2*xmin - 5) < (a*b)^3 * (2*xmin + 7)
            have hpair : ((a + 1) * (b + 1)) ^ 3 * (2 * xmin - 5) <
                (a * b) ^ 3 * (2 * xmin + 7) := by
              rw [Nat.mul_pow, Nat.mul_pow]
              have hm1 := Nat.mul_lt_mul_of_pos_right hstep_a
                (Nat.mul_pos (Nat.pow_pos (by omega : 0 < b + 1) : 0 < (b + 1) ^ 3)
                  (by omega : 0 < 2 * xmin + 1))
              have hm2 := Nat.mul_lt_mul_of_pos_left hstep_b
                (Nat.mul_pos (Nat.pow_pos (by omega : 0 < a) : 0 < a ^ 3)
                  (by omega : 0 < 2 * xmin + 1))
              have hL : (a + 1) ^ 3 * (2 * xmin - 5) * ((b + 1) ^ 3 * (2 * xmin + 1)) =
                  (a + 1) ^ 3 * (b + 1) ^ 3 * (2 * xmin - 5) * (2 * xmin + 1) := by ac_rfl
              have hM1 : a ^ 3 * (2 * xmin + 1) * ((b + 1) ^ 3 * (2 * xmin + 1)) =
                  a ^ 3 * (2 * xmin + 1) * ((b + 1) ^ 3 * (2 * xmin + 1)) := rfl
              have hR : a ^ 3 * (2 * xmin + 1) * (b ^ 3 * (2 * xmin + 7)) =
                  a ^ 3 * b ^ 3 * (2 * xmin + 7) * (2 * xmin + 1) := by ac_rfl
              rw [hL] at hm1
              rw [hR] at hm2
              exact Nat.lt_of_mul_lt_mul_right (Nat.lt_trans hm1 hm2)
            cases l2 with
            | nil =>
              simp only [prodSuccList, prodList, Nat.mul_one, List.length_cons, List.length_nil]
              have heq : 2 * xmin + 6 * (0 + 1 + 1) - 5 = 2 * xmin + 7 := by omega
              rw [heq]
              exact hpair
            | cons c l3 =>
              have hall2 : ∀ x ∈ c :: l3, xmin + 6 ≤ x ∧ x % 2 = 1 ∧ x % 3 ≠ 0 := by
                intro x hx
                have hx_all := hall x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
                have hbx : b < x := hlt_b x hx
                have hpair6 := mod6_pair_step hab_lt hbx ha.2.1 ha.2.2 hb.2.1 hb.2.2 hx_all.2.1 hx_all.2.2
                exact ⟨by omega, hx_all.2.1, hx_all.2.2⟩
              have hrec := ih (c :: l3) (xmin + 6)
                (by simp only [List.length_cons] at hN ⊢; omega)
                (by simp only [List.length_cons]; omega)
                (by omega) hsort2 hall2
              have hsh1 : 2 * (xmin + 6) - 5 = 2 * xmin + 7 := by omega
              have hsh2 : 2 * (xmin + 6) + 6 * (c :: l3).length - 5 =
                  2 * xmin + 6 * (a :: b :: c :: l3).length - 5 := by
                simp only [List.length_cons]; omega
              rw [hsh1, hsh2] at hrec
              change ((a + 1) * ((b + 1) * prodSuccList (c :: l3))) ^ 3 * (2 * xmin - 5) <
                  (a * (b * prodList (c :: l3))) ^ 3 * (2 * xmin + 6 * (a :: b :: c :: l3).length - 5)
              have hmul1 : ((a + 1) * ((b + 1) * prodSuccList (c :: l3))) ^ 3 =
                  ((a + 1) * (b + 1)) ^ 3 * (prodSuccList (c :: l3)) ^ 3 := by
                rw [← Nat.mul_assoc, Nat.mul_pow]
              have hmul2 : (a * (b * prodList (c :: l3))) ^ 3 =
                  (a * b) ^ 3 * (prodList (c :: l3)) ^ 3 := by
                rw [← Nat.mul_assoc, Nat.mul_pow]
              rw [hmul1, hmul2]
              have hp_pos : 0 < (prodSuccList (c :: l3)) ^ 3 := by
                have h1 : 1 ≤ prodSuccList (c :: l3) := by
                  clear hrec
                  induction (c :: l3) with
                  | nil => simp [prodSuccList]
                  | cons u us ihu => simp only [prodSuccList]; exact Nat.mul_pos (by omega) ihu
                exact Nat.pow_pos h1
              have ha_pos : 0 < (a * b) ^ 3 := Nat.pow_pos (Nat.mul_pos (by omega) (by omega))
              have hm1 := Nat.mul_lt_mul_of_pos_right hpair
                (Nat.mul_pos hp_pos (by omega : 0 < 2 * xmin + 7))
              have hm2 := Nat.mul_lt_mul_of_pos_left hrec
                (Nat.mul_pos ha_pos (by omega : 0 < 2 * xmin + 7))
              have hL : ((a + 1) * (b + 1)) ^ 3 * (2 * xmin - 5) *
                  ((prodSuccList (c :: l3)) ^ 3 * (2 * xmin + 7)) =
                  ((a + 1) * (b + 1)) ^ 3 * (prodSuccList (c :: l3)) ^ 3 *
                    (2 * xmin - 5) * (2 * xmin + 7) := by ac_rfl
              have hR : (a * b) ^ 3 * (2 * xmin + 7) *
                  ((prodList (c :: l3)) ^ 3 * (2 * xmin + 6 * (a :: b :: c :: l3).length - 5)) =
                  (a * b) ^ 3 * (prodList (c :: l3)) ^ 3 *
                    (2 * xmin + 6 * (a :: b :: c :: l3).length - 5) * (2 * xmin + 7) := by ac_rfl
              rw [hL] at hm1
              rw [hR] at hm2
              exact Nat.lt_of_mul_lt_mul_right (Nat.lt_trans hm1 hm2)

private theorem sortedLt_step_pow9_telescope :
    ∀ N (l : List Nat) (xmin : Nat),
      l.length ≤ N → 1 ≤ l.length → 3 ≤ xmin →
      SortedLt l →
      (∀ x ∈ l, xmin ≤ x ∧ x % 2 = 1 ∧ x % 3 ≠ 0) →
      (prodThreeMulAddOne l) ^ 9 * (2 * xmin - 5) <
        (3 ^ l.length * prodList l) ^ 9 * (2 * xmin + 6 * l.length - 5) := by
  intro N
  induction N with
  | zero => intro l _ hN h1; omega
  | succ N ih =>
    intro l xmin hN hlen hxm hsort hall
    cases l with
    | nil => simp at hlen
    | cons a l1 =>
      cases hsort with
      | cons hlt_a hsort1 =>
        have ha := hall a (List.mem_cons_self _ _)
        have hstep_a : (3 * a + 1) ^ 9 * (2 * xmin - 5) < (3 * a) ^ 9 * (2 * xmin + 1) := by
          have hm := mono_three_mul_add_one_pow9 ha.1
          have hb := step_pow9_ge3_shifted hxm
          have h1 := Nat.mul_le_mul_right (2 * xmin - 5) hm
          have h2 := Nat.mul_lt_mul_of_pos_left hb (Nat.pow_pos (by omega : 0 < 3 * a) : 0 < (3 * a) ^ 9)
          have hL : (3 * a + 1) ^ 9 * (3 * xmin) ^ 9 * (2 * xmin - 5) =
              (3 * a + 1) ^ 9 * (2 * xmin - 5) * (3 * xmin) ^ 9 := by ac_rfl
          have hM : (3 * a) ^ 9 * (3 * xmin + 1) ^ 9 * (2 * xmin - 5) =
              (3 * a) ^ 9 * ((3 * xmin + 1) ^ 9 * (2 * xmin - 5)) := by ac_rfl
          have hR : (3 * a) ^ 9 * ((3 * xmin) ^ 9 * (2 * xmin + 1)) =
              (3 * a) ^ 9 * (2 * xmin + 1) * (3 * xmin) ^ 9 := by ac_rfl
          rw [hL, hM] at h1
          rw [hR] at h2
          exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h1 h2)
        cases l1 with
        | nil =>
          simp only [prodThreeMulAddOne, prodList, Nat.mul_one, List.length_cons, List.length_nil,
            Nat.zero_add, Nat.pow_one]
          have heq : 2 * xmin + 6 * 1 - 5 = 2 * xmin + 1 := by omega
          rw [heq]
          exact hstep_a
        | cons b l2 =>
          cases hsort1 with
          | cons hlt_b hsort2 =>
            have hb := hall b (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
            have hab_lt : a < b := hlt_a b (List.mem_cons_self _ _)
            have hxb : xmin + 2 ≤ b := by omega
            have hstep_b : (3 * b + 1) ^ 9 * (2 * xmin + 1) < (3 * b) ^ 9 * (2 * xmin + 7) := by
              have hm := mono_three_mul_add_one_pow9 hxb
              have hbc := step_pow9_ge2 (by omega : 2 ≤ xmin + 2)
              have hs1 : 2 * (xmin + 2) - 3 = 2 * xmin + 1 := by omega
              have hs2 : 2 * (xmin + 2) + 3 = 2 * xmin + 7 := by omega
              rw [hs1, hs2] at hbc
              have h1 := Nat.mul_le_mul_right (2 * xmin + 1) hm
              have h2 := Nat.mul_lt_mul_of_pos_left hbc (Nat.pow_pos (by omega : 0 < 3 * b) : 0 < (3 * b) ^ 9)
              have hL : (3 * b + 1) ^ 9 * (3 * (xmin + 2)) ^ 9 * (2 * xmin + 1) =
                  (3 * b + 1) ^ 9 * (2 * xmin + 1) * (3 * (xmin + 2)) ^ 9 := by ac_rfl
              have hM : (3 * b) ^ 9 * (3 * (xmin + 2) + 1) ^ 9 * (2 * xmin + 1) =
                  (3 * b) ^ 9 * ((3 * (xmin + 2) + 1) ^ 9 * (2 * xmin + 1)) := by ac_rfl
              have hR : (3 * b) ^ 9 * ((3 * (xmin + 2)) ^ 9 * (2 * xmin + 7)) =
                  (3 * b) ^ 9 * (2 * xmin + 7) * (3 * (xmin + 2)) ^ 9 := by ac_rfl
              rw [hL, hM] at h1
              rw [hR] at h2
              exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h1 h2)
            have hpair : ((3 * a + 1) * (3 * b + 1)) ^ 9 * (2 * xmin - 5) <
                (3 ^ 2 * (a * b)) ^ 9 * (2 * xmin + 7) := by
              have h32 : 3 ^ 2 * (a * b) = (3 * a) * (3 * b) := by
                have : (3 : Nat) ^ 2 = 3 * 3 := by decide
                rw [this]; ac_rfl
              rw [h32, Nat.mul_pow, Nat.mul_pow]
              have hm1 := Nat.mul_lt_mul_of_pos_right hstep_a
                (Nat.mul_pos (Nat.pow_pos (by omega : 0 < 3 * b + 1) : 0 < (3 * b + 1) ^ 9)
                  (by omega : 0 < 2 * xmin + 1))
              have hm2 := Nat.mul_lt_mul_of_pos_left hstep_b
                (Nat.mul_pos (Nat.pow_pos (by omega : 0 < 3 * a) : 0 < (3 * a) ^ 9)
                  (by omega : 0 < 2 * xmin + 1))
              have hL : (3 * a + 1) ^ 9 * (2 * xmin - 5) * ((3 * b + 1) ^ 9 * (2 * xmin + 1)) =
                  (3 * a + 1) ^ 9 * (3 * b + 1) ^ 9 * (2 * xmin - 5) * (2 * xmin + 1) := by ac_rfl
              have hR : (3 * a) ^ 9 * (2 * xmin + 1) * ((3 * b) ^ 9 * (2 * xmin + 7)) =
                  (3 * a) ^ 9 * (3 * b) ^ 9 * (2 * xmin + 7) * (2 * xmin + 1) := by ac_rfl
              rw [hL] at hm1
              rw [hR] at hm2
              exact Nat.lt_of_mul_lt_mul_right (Nat.lt_trans hm1 hm2)
            cases l2 with
            | nil =>
              simp only [prodThreeMulAddOne, prodList, Nat.mul_one, List.length_cons, List.length_nil]
              have heq : 2 * xmin + 6 * (0 + 1 + 1) - 5 = 2 * xmin + 7 := by omega
              rw [heq]
              exact hpair
            | cons c l3 =>
              have hall2 : ∀ x ∈ c :: l3, xmin + 6 ≤ x ∧ x % 2 = 1 ∧ x % 3 ≠ 0 := by
                intro x hx
                have hx_all := hall x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
                have hbx : b < x := hlt_b x hx
                have hpair6 := mod6_pair_step hab_lt hbx ha.2.1 ha.2.2 hb.2.1 hb.2.2 hx_all.2.1 hx_all.2.2
                exact ⟨by omega, hx_all.2.1, hx_all.2.2⟩
              have hrec := ih (c :: l3) (xmin + 6)
                (by simp only [List.length_cons] at hN ⊢; omega)
                (by simp only [List.length_cons]; omega)
                (by omega) hsort2 hall2
              have hsh1 : 2 * (xmin + 6) - 5 = 2 * xmin + 7 := by omega
              have hsh2 : 2 * (xmin + 6) + 6 * (c :: l3).length - 5 =
                  2 * xmin + 6 * (a :: b :: c :: l3).length - 5 := by
                simp only [List.length_cons]; omega
              rw [hsh1, hsh2] at hrec
              change ((3 * a + 1) * ((3 * b + 1) * prodThreeMulAddOne (c :: l3))) ^ 9 * (2 * xmin - 5) <
                  (3 ^ (a :: b :: c :: l3).length * (a * (b * prodList (c :: l3)))) ^ 9 *
                    (2 * xmin + 6 * (a :: b :: c :: l3).length - 5)
              have hmul1 : ((3 * a + 1) * ((3 * b + 1) * prodThreeMulAddOne (c :: l3))) ^ 9 =
                  ((3 * a + 1) * (3 * b + 1)) ^ 9 * (prodThreeMulAddOne (c :: l3)) ^ 9 := by
                rw [← Nat.mul_assoc, Nat.mul_pow]
              have hlen_add : (a :: b :: c :: l3).length = 2 + (c :: l3).length := by
                simp only [List.length_cons]; omega
              have hmul2 : (3 ^ (a :: b :: c :: l3).length * (a * (b * prodList (c :: l3)))) ^ 9 =
                  (3 ^ 2 * (a * b)) ^ 9 * (3 ^ (c :: l3).length * prodList (c :: l3)) ^ 9 := by
                rw [hlen_add, Nat.pow_add 3 2 (c :: l3).length]
                have hre : 3 ^ 2 * 3 ^ (c :: l3).length * (a * (b * prodList (c :: l3))) =
                    (3 ^ 2 * (a * b)) * (3 ^ (c :: l3).length * prodList (c :: l3)) := by ac_rfl
                rw [hre, Nat.mul_pow]
              rw [hmul1, hmul2]
              have hp_pos : 0 < (prodThreeMulAddOne (c :: l3)) ^ 9 := by
                have h1 : 1 ≤ prodThreeMulAddOne (c :: l3) := by
                  clear hrec
                  induction (c :: l3) with
                  | nil => simp [prodThreeMulAddOne]
                  | cons u us ihu => simp only [prodThreeMulAddOne]; exact Nat.mul_pos (by omega) ihu
                exact Nat.pow_pos h1
              have ha_pos : 0 < (3 ^ 2 * (a * b)) ^ 9 :=
                Nat.pow_pos (Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega)))
              have hm1 := Nat.mul_lt_mul_of_pos_right hpair
                (Nat.mul_pos hp_pos (by omega : 0 < 2 * xmin + 7))
              have hm2 := Nat.mul_lt_mul_of_pos_left hrec
                (Nat.mul_pos ha_pos (by omega : 0 < 2 * xmin + 7))
              have hL : ((3 * a + 1) * (3 * b + 1)) ^ 9 * (2 * xmin - 5) *
                  ((prodThreeMulAddOne (c :: l3)) ^ 9 * (2 * xmin + 7)) =
                  ((3 * a + 1) * (3 * b + 1)) ^ 9 * (prodThreeMulAddOne (c :: l3)) ^ 9 *
                    (2 * xmin - 5) * (2 * xmin + 7) := by ac_rfl
              have hR : (3 ^ 2 * (a * b)) ^ 9 * (2 * xmin + 7) *
                  ((3 ^ (c :: l3).length * prodList (c :: l3)) ^ 9 *
                    (2 * xmin + 6 * (a :: b :: c :: l3).length - 5)) =
                  (3 ^ 2 * (a * b)) ^ 9 * (3 ^ (c :: l3).length * prodList (c :: l3)) ^ 9 *
                    (2 * xmin + 6 * (a :: b :: c :: l3).length - 5) * (2 * xmin + 7) := by ac_rfl
              rw [hL] at hm1
              rw [hR] at hm2
              exact Nat.lt_of_mul_lt_mul_right (Nat.lt_trans hm1 hm2)

/-- 纯 `Nat` Bernoulli 幂差下界：`q ^ k + k * q ^ (k - 1) * (p - q) ≤ p ^ k`（对 `q ≤ p, 1 ≤ k`）。 -/
private theorem pow_sub_ge_mul_bernoulli :
    ∀ k p q : Nat, q ≤ p → q ^ k + k * q ^ (k - 1) * (p - q) ≤ p ^ k := by
  intro k
  induction k with
  | zero => intro p q _; simp
  | succ k ih =>
    intro p q hqp
    cases k with
    | zero =>
      simp only [Nat.zero_add, Nat.pow_one, Nat.sub_self, Nat.pow_zero, Nat.one_mul]
      omega
    | succ k' =>
      have hk := ih p q hqp
      have hk1 : k' + 1 - 1 = k' := by omega
      rw [hk1] at hk
      have hpow_p : p ^ (k' + 1 + 1) = p ^ (k' + 1) * p := Nat.pow_succ p (k' + 1)
      have hpow_q : q ^ (k' + 1 + 1) = q ^ (k' + 1) * q := Nat.pow_succ q (k' + 1)
      have hmul := Nat.mul_le_mul_right p hk
      rw [← hpow_p, Nat.add_mul] at hmul
      have h1 : q ^ (k' + 1) * q + q ^ (k' + 1) * (p - q) = q ^ (k' + 1) * p := by
        rw [← Nat.mul_add]; congr 1; omega
      have h2 : (k' + 1) * q ^ k' * (p - q) * q ≤ (k' + 1) * q ^ k' * (p - q) * p :=
        Nat.mul_le_mul_left _ hqp
      have h3 : (k' + 1) * q ^ k' * (p - q) * q = (k' + 1) * q ^ (k' + 1) * (p - q) := by
        rw [Nat.pow_succ q k']; ac_rfl
      have h4 : (k' + 1 + 1) * q ^ (k' + 1) * (p - q) =
          q ^ (k' + 1) * (p - q) + (k' + 1) * q ^ (k' + 1) * (p - q) := by
        have : k' + 1 + 1 = 1 + (k' + 1) := by omega
        rw [this, Nat.add_mul, Nat.add_mul, Nat.one_mul]
      have hsub_eq : k' + 1 + 1 - 1 = k' + 1 := by omega
      rw [hsub_eq, hpow_q, h4]
      omega

/-! ## 第三节：块级 3 次 & 步级 9 次 Eliahou–Hercher 旗舰定理与 Rhin `A + 1 = 15` 幂律 -/

private theorem prodU_pos_r26 : ∀ {l : List Block}, (∀ b ∈ l, 1 ≤ b.u) → 0 < prodU l := by
  intro l h
  induction l with
  | nil => simp [prodU]
  | cons x xs ih =>
    simp only [prodU]
    exact Nat.mul_pos (h x (List.mem_cons_self _ _)) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private theorem prodFactor_gt_pow3_mul_prodU :
    ∀ (b0 : Block) (bs : List Block),
      (∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
      3 ^ sumR (b0 :: bs) * prodU (b0 :: bs) < prodFactor (b0 :: bs) := by
  intro b0 bs
  induction bs generalizing b0 with
  | nil =>
    intro hpos
    have hb0 := hpos b0 (List.mem_cons_self _ _)
    simp only [sumR, prodU, prodFactor, Nat.add_zero, Nat.mul_one]
    have h2e : 2 ≤ 2 ^ b0.e := by
      have : 2 ^ 1 ≤ 2 ^ b0.e := Nat.pow_le_pow_right (by decide : 0 < 2) hb0.2.1
      simpa using this
    omega
  | cons b1 rest ih =>
    intro hpos
    have hb0 := hpos b0 (List.mem_cons_self _ _)
    have htail := ih b1 (fun b hb => hpos b (List.mem_cons_of_mem _ hb))
    have h2e : 2 ≤ 2 ^ b0.e := by
      have : 2 ^ 1 ≤ 2 ^ b0.e := Nat.pow_le_pow_right (by decide : 0 < 2) hb0.2.1
      simpa using this
    have hhead : 3 ^ b0.r * b0.u < 3 ^ b0.r * b0.u + 2 ^ b0.e - 1 := by omega
    have hpos_r : 0 < prodFactor (b1 :: rest) := by
      have hp : 0 < 3 ^ sumR (b1 :: rest) * prodU (b1 :: rest) :=
        Nat.mul_pos (Nat.pow_pos (by decide))
          (prodU_pos_r26 (fun b hb => (hpos b (List.mem_cons_of_mem _ hb)).2.2))
      exact Nat.lt_trans hp htail
    have hm := Nat.mul_lt_mul_of_lt_of_le hhead (Nat.le_of_lt htail) hpos_r
    change 3 ^ (b0.r + sumR (b1 :: rest)) * (b0.u * prodU (b1 :: rest)) <
      (3 ^ b0.r * b0.u + 2 ^ b0.e - 1) * prodFactor (b1 :: rest)
    rw [Nat.pow_add]
    have hL : 3 ^ b0.r * 3 ^ sumR (b1 :: rest) * (b0.u * prodU (b1 :: rest)) =
        (3 ^ b0.r * b0.u) * (3 ^ sumR (b1 :: rest) * prodU (b1 :: rest)) := by ac_rfl
    rw [hL]
    exact hm

private theorem validChain_pow3_lt_pow2_r26 (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u) :
    3 ^ sumR (b0 :: bs) < 2 ^ sumRE (b0 :: bs) := by
  have hprod := m_block_circuit_product b0 bs (hpos b0 (List.mem_cons_self _ _)).2.2 hcyc
  have hgt := prodFactor_gt_pow3_mul_prodU b0 bs hpos
  rw [← hprod] at hgt
  exact Nat.lt_of_mul_lt_mul_right hgt

private theorem validChain_blockX_prod_lt :
    ∀ (bs : List Block) (r_end u_end : Nat),
      ValidChain bs r_end u_end →
      1 ≤ r_end → 1 ≤ u_end →
      (∀ b ∈ bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
      ∀ b0 rest, bs = b0 :: rest →
        2 ^ sumRE bs * prodList (rest.map blockX ++ [2 ^ r_end * u_end - 1]) <
          3 ^ sumR bs * prodSuccList (bs.map blockX) := by
  intro bs
  induction bs with
  | nil => intro _ _ _ _ _ _ _ _ h; cases h
  | cons b rest ih =>
    intro r_end u_end hvc hr_end hu_end hpos b0 rest' heq
    cases heq
    have hb := hpos b (List.mem_cons_self _ _)
    have h2r_pos : 1 ≤ 2 ^ b.r := Nat.pow_pos (by decide)
    have h3r_pos : 1 ≤ 3 ^ b.r := Nat.pow_pos (by decide)
    have hstep_gen : ∀ r' u', 1 ≤ u' → 2 ^ (b.e + r') * u' + 1 = 3 ^ b.r * b.u + 2 ^ b.e →
        2 ^ (b.r + b.e) * (2 ^ r' * u' - 1) < 3 ^ b.r * (blockX b + 1) := by
      intro r' u' hu' htr
      have h1 : 2 ^ (b.r + b.e) * (2 ^ r' * u' - 1) =
          2 ^ b.r * (2 ^ (b.e + r') * u' - 2 ^ b.e) := by
        rw [Nat.pow_add 2 b.r b.e, Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib,
          Nat.pow_add 2 b.e r', Nat.mul_one]
        congr 1; ac_rfl
      have h2 : 2 ^ (b.e + r') * u' - 2 ^ b.e = 3 ^ b.r * b.u - 1 := by omega
      have h3 : 2 ^ b.r * (3 ^ b.r * b.u - 1) < 3 ^ b.r * (2 ^ b.r * b.u) := by
        have h3u : 1 ≤ 3 ^ b.r * b.u := Nat.mul_pos h3r_pos hb.2.2
        have hle' : 2 ^ b.r ≤ 2 ^ b.r * (3 ^ b.r * b.u) := Nat.le_mul_of_pos_right _ h3u
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
        have heq' : 2 ^ b.r * (3 ^ b.r * b.u) = 3 ^ b.r * (2 ^ b.r * b.u) := by ac_rfl
        omega
      have h4 : blockX b + 1 = 2 ^ b.r * b.u := by
        dsimp only [blockX]
        have : 1 ≤ 2 ^ b.r * b.u := Nat.mul_pos h2r_pos hb.2.2
        omega
      rw [h1, h2, h4]
      exact h3
    cases rest with
    | nil =>
      simp only [ValidChain] at hvc
      simp only [sumRE, sumR, List.map, List.nil_append, prodList, prodSuccList, Nat.add_zero,
        Nat.mul_one]
      exact hstep_gen r_end u_end hu_end hvc.2
    | cons b1 rest1 =>
      rcases hvc with ⟨_, htr, hvc1⟩
      have hb1 := hpos b1 (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
      have hhead : 2 ^ (b.r + b.e) * blockX b1 < 3 ^ b.r * (blockX b + 1) :=
        hstep_gen b1.r b1.u hb1.2.2 htr
      have htail := ih r_end u_end hvc1 hr_end hu_end
        (fun x hx => hpos x (List.mem_cons_of_mem _ hx)) b1 rest1 rfl
      have htail_pos : 0 < 3 ^ sumR (b1 :: rest1) * prodSuccList ((b1 :: rest1).map blockX) := by
        refine Nat.mul_pos (Nat.pow_pos (by decide)) ?_
        clear htail
        induction (b1 :: rest1) with
        | nil => simp [prodSuccList]
        | cons u us ihu => simp only [List.map, prodSuccList]; exact Nat.mul_pos (by omega) ihu
      have hhead_pos : 0 < 3 ^ b.r * (blockX b + 1) := Nat.mul_pos h3r_pos (by omega)
      have hmul := Nat.mul_lt_mul_of_lt_of_le hhead (Nat.le_of_lt htail) htail_pos
      have hmul2 : (2 ^ (b.r + b.e) * blockX b1) *
          (2 ^ sumRE (b1 :: rest1) * prodList (rest1.map blockX ++ [2 ^ r_end * u_end - 1])) <
          (3 ^ b.r * (blockX b + 1)) *
            (3 ^ sumR (b1 :: rest1) * prodSuccList ((b1 :: rest1).map blockX)) := by
        have h1 := Nat.mul_lt_mul_of_pos_right hhead
          (show 0 < 2 ^ sumRE (b1 :: rest1) * prodList (rest1.map blockX ++ [2 ^ r_end * u_end - 1]) by
            refine Nat.mul_pos (Nat.pow_pos (by decide)) (prodList_pos ?_)
            intro x hx
            rw [List.mem_append] at hx
            rcases hx with hm | hlast
            · rcases List.mem_map.mp hm with ⟨y, hy, rfl⟩
              have hypos := hpos y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))
              dsimp only [blockX]
              have h2y : 2 ≤ 2 ^ y.r := by
                have : 2 ^ 1 ≤ 2 ^ y.r := Nat.pow_le_pow_right (by decide : 0 < 2) hypos.1
                simpa using this
              have hmu : 2 * 1 ≤ 2 ^ y.r * y.u := Nat.mul_le_mul h2y hypos.2.2
              omega
            · simp only [List.mem_singleton] at hlast
              subst hlast
              have h2e : 2 ≤ 2 ^ r_end := by
                have : 2 ^ 1 ≤ 2 ^ r_end := Nat.pow_le_pow_right (by decide : 0 < 2) hr_end
                simpa using this
              have hmu : 2 * 1 ≤ 2 ^ r_end * u_end := Nat.mul_le_mul h2e hu_end
              omega)
        have h2 := Nat.mul_lt_mul_of_pos_left htail hhead_pos
        exact Nat.lt_trans h1 h2
      have hL : 2 ^ sumRE (b :: b1 :: rest1) *
          prodList ((b1 :: rest1).map blockX ++ [2 ^ r_end * u_end - 1]) =
          (2 ^ (b.r + b.e) * blockX b1) *
            (2 ^ sumRE (b1 :: rest1) * prodList (rest1.map blockX ++ [2 ^ r_end * u_end - 1])) := by
        simp only [sumRE, List.map, List.cons_append, prodList, Nat.pow_add]
        ac_rfl
      have hR : 3 ^ sumR (b :: b1 :: rest1) * prodSuccList ((b :: b1 :: rest1).map blockX) =
          (3 ^ b.r * (blockX b + 1)) *
            (3 ^ sumR (b1 :: rest1) * prodSuccList ((b1 :: rest1).map blockX)) := by
        simp only [sumR, List.map, prodSuccList, Nat.pow_add]
        ac_rfl
      rw [hL, hR]
      exact hmul2

private theorem prodList_append_singleton (l : List Nat) (a : Nat) :
    prodList (l ++ [a]) = prodList l * a := by
  induction l with
  | nil => simp [prodList]
  | cons x xs ih =>
    change prodList (x :: (xs ++ [a])) = x * prodList xs * a
    simp only [prodList, ih]
    ac_rfl

private theorem iterT_add_r26 (a b n : Nat) : iterT (a + b) n = iterT b (iterT a n) := by
  induction a generalizing n with
  | zero => simp [iterT]
  | succ a ih => rw [Nat.succ_add, iterT, iterT, ih]

private theorem validChain_mem_mod6 (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u) :
    ∀ b ∈ b0 :: bs, blockX b % 2 = 1 ∧ blockX b % 3 ≠ 0 := by
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have htraj := validChain_trajectory_eq_waveSum b0 bs b0.r b0.u hcyc hpos hb0.1 hb0.2.2
  have hS_pos : 1 ≤ oddCount (sumRE (b0 :: bs)) (blockX b0) := by
    dsimp only [blockX]
    rw [htraj.2.1]; simp only [sumR]; omega
  have hmem_orbit : ∀ (l : List Block) (r_e u_e : Nat),
      ValidChain l r_e u_e → 1 ≤ r_e → 1 ≤ u_e →
      (∀ b ∈ l, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
      ∀ b1 rest1, l = b1 :: rest1 →
      ∀ b ∈ l, ∃ j, iterT j (blockX b1) = blockX b := by
    intro l
    induction l with
    | nil => intro _ _ _ _ _ _ _ _ h; cases h
    | cons a rest ihl =>
      intro r_e u_e hvc hr_e hu_e hp b1 rest1 heq b hb
      cases heq
      rcases List.mem_cons.mp hb with rfl | hrest
      · exact ⟨0, rfl⟩
      · cases rest with
        | nil => cases hrest
        | cons a2 rest2 =>
          rcases hvc with ⟨he1, htr, hvc2⟩
          have ha := hp a (List.mem_cons_self _ _)
          have ha2 := hp a2 (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
          have hstep_full := validChain_trajectory_eq_waveSum a [] a2.r a2.u
            ⟨he1, htr⟩ (fun y hy => by simp at hy; subst hy; exact ha) ha2.1 ha2.2.2
          have hstep : iterT (a.r + a.e) (blockX a) = blockX a2 := by
            have h1 := hstep_full.1
            simpa only [sumRE, Nat.add_zero, blockX] using h1
          rcases ihl r_e u_e hvc2 hr_e hu_e (fun x hx => hp x (List.mem_cons_of_mem _ hx))
            a2 rest2 rfl b hrest with ⟨j, hj⟩
          refine ⟨a.r + a.e + j, ?_⟩
          rw [iterT_add_r26, hstep, hj]
  intro b hb
  have hbp := hpos b hb
  have hodd : blockX b % 2 = 1 := by
    dsimp only [blockX]
    have h2r : 2 ∣ 2 ^ b.r := by
      obtain ⟨r', hr'⟩ : ∃ r', b.r = r' + 1 := ⟨b.r - 1, by omega⟩
      rw [hr', Nat.pow_succ]; exact ⟨2 ^ r', by ac_rfl⟩
    rcases h2r with ⟨q, hq⟩
    have hpos_m : 1 ≤ 2 ^ b.r * b.u := Nat.mul_pos (Nat.pow_pos (by decide)) hbp.2.2
    rw [hq] at hpos_m ⊢
    have hmul2 : 2 * q * b.u = 2 * (q * b.u) := by ac_rfl
    rw [hmul2] at hpos_m ⊢
    omega
  have hnd3 : blockX b % 3 ≠ 0 := by
    rcases hmem_orbit (b0 :: bs) b0.r b0.u hcyc hb0.1 hb0.2.2 hpos b0 bs rfl b hb with ⟨j, hj⟩
    intro h0
    have hdvd : 3 ∣ iterT j (blockX b0) := by rw [hj]; exact ⟨blockX b / 3, by omega⟩
    exact cycle_no_element_dvd3 htraj.1 hS_pos j hdvd
  exact ⟨hodd, hnd3⟩

/-- **3a. 旗舰定理 1（块级模 6 立方望远镜与无条件零 `m < x_min` Simons–de Weger 界）**：
    对一切简单非平凡 `m`-块 Collatz 循环（`((b0 :: bs).map blockX).Pairwise (· ≠ ·)`, `1 < blockX b0`），
    无条件（零 Rhin、零 `m < x_min` 假设！）精确成立：
    1. `2 ^ (3 * sumRE (b0 :: bs)) * (2 * blockX b0 - 5) < 3 ^ (3 * sumR (b0 :: bs)) * (2 * blockX b0 + 6 * (b0 :: bs).length - 5)`；
    2. `(2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) * (2 * blockX b0 - 5) < 3 ^ sumR (b0 :: bs) * (2 * (b0 :: bs).length)`！ -/
theorem simple_cycle_block_cube_telescoping (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hnt : 1 < blockX b0)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b)
    (hpw : ((b0 :: bs).map blockX).Pairwise (· ≠ ·)) :
    2 ^ (3 * sumRE (b0 :: bs)) * (2 * blockX b0 - 5) <
        3 ^ (3 * sumR (b0 :: bs)) * (2 * blockX b0 + 6 * (b0 :: bs).length - 5) ∧
      (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) * (2 * blockX b0 - 5) <
        3 ^ sumR (b0 :: bs) * (2 * (b0 :: bs).length) := by
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hge27 := (nontrivial_cycle_min_ge_27 b0 bs hpos hcyc hnt hmin).2.2.2
  have hprod_raw := validChain_blockX_prod_lt (b0 :: bs) b0.r b0.u hcyc hb0.1 hb0.2.2 hpos b0 bs rfl
  have hprod : 2 ^ sumRE (b0 :: bs) * prodList ((b0 :: bs).map blockX) <
      3 ^ sumR (b0 :: bs) * prodSuccList ((b0 :: bs).map blockX) := by
    have heq : prodList (bs.map blockX ++ [2 ^ b0.r * b0.u - 1]) = prodList ((b0 :: bs).map blockX) := by
      rw [prodList_append_singleton]
      simp only [List.map, prodList, blockX]
      ac_rfl
    rwa [heq] at hprod_raw
  have hsort := sortAsc_spec hpw
  rcases hsort with ⟨hs_lt, hs_len, hs_mem, hs_p1, hs_p2, _⟩
  have hmod6 := validChain_mem_mod6 b0 bs hpos hcyc
  have hall : ∀ x ∈ sortAsc ((b0 :: bs).map blockX), blockX b0 ≤ x ∧ x % 2 = 1 ∧ x % 3 ≠ 0 := by
    intro x hx
    have hm := (hs_mem x).mp hx
    rcases List.mem_map.mp hm with ⟨b, hb, rfl⟩
    exact ⟨hmin b hb, (hmod6 b hb).1, (hmod6 b hb).2⟩
  have htele := sortedLt_block_cube_telescope (sortAsc ((b0 :: bs).map blockX)).length
    (sortAsc ((b0 :: bs).map blockX)) (blockX b0) (Nat.le_refl _)
    (by rw [hs_len, List.length_map, List.length_cons]; omega)
    (by omega) hs_lt hall
  rw [hs_p1, hs_p2, hs_len, List.length_map] at htele
  -- 立方 hprod 并消去 (prodList)^3 * (prodSuccList)^3
  have hprod_cube : 2 ^ (3 * sumRE (b0 :: bs)) * (prodList ((b0 :: bs).map blockX)) ^ 3 <
      3 ^ (3 * sumR (b0 :: bs)) * (prodSuccList ((b0 :: bs).map blockX)) ^ 3 := by
    have h1 := Nat.pow_le_pow_left (Nat.le_of_lt hprod) 3
    have hpos_L : 0 < 2 ^ sumRE (b0 :: bs) * prodList ((b0 :: bs).map blockX) := by
      refine Nat.mul_pos (Nat.pow_pos (by decide)) (prodList_pos ?_)
      intro x hx
      rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
      have := hmin b hb; omega
    have hsq := Nat.mul_lt_mul_of_lt_of_le hprod (Nat.le_of_lt hprod) (Nat.lt_trans hpos_L hprod)
    have hcu := Nat.mul_lt_mul_of_lt_of_le hsq (Nat.le_of_lt hprod) (Nat.lt_trans hpos_L hprod)
    have hlt3 : (2 ^ sumRE (b0 :: bs) * prodList ((b0 :: bs).map blockX)) ^ 3 <
        (3 ^ sumR (b0 :: bs) * prodSuccList ((b0 :: bs).map blockX)) ^ 3 := by
      simpa only [pow3_expand] using hcu
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
      Nat.mul_comm (sumRE _) 3, Nat.mul_comm (sumR _) 3] at hlt3
    exact hlt3
  have hp_pos : 0 < (prodList ((b0 :: bs).map blockX)) ^ 3 := by
    refine Nat.pow_pos (prodList_pos ?_)
    intro x hx
    rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
    have := hmin b hb; omega
  have hcube : 2 ^ (3 * sumRE (b0 :: bs)) * (2 * blockX b0 - 5) <
      3 ^ (3 * sumR (b0 :: bs)) * (2 * blockX b0 + 6 * (b0 :: bs).length - 5) := by
    have hm1 := Nat.mul_lt_mul_of_pos_right hprod_cube (by omega : 0 < 2 * blockX b0 - 5)
    have hm2 := Nat.mul_lt_mul_of_pos_left htele (Nat.pow_pos (by decide : 0 < 3) : 0 < 3 ^ (3 * sumR (b0 :: bs)))
    have hL : 2 ^ (3 * sumRE (b0 :: bs)) * (prodList ((b0 :: bs).map blockX)) ^ 3 * (2 * blockX b0 - 5) =
        2 ^ (3 * sumRE (b0 :: bs)) * (2 * blockX b0 - 5) * (prodList ((b0 :: bs).map blockX)) ^ 3 := by ac_rfl
    have hM : 3 ^ (3 * sumR (b0 :: bs)) * (prodSuccList ((b0 :: bs).map blockX)) ^ 3 * (2 * blockX b0 - 5) =
        3 ^ (3 * sumR (b0 :: bs)) * ((prodSuccList ((b0 :: bs).map blockX)) ^ 3 * (2 * blockX b0 - 5)) := by ac_rfl
    have hR : 3 ^ (3 * sumR (b0 :: bs)) *
        ((prodList ((b0 :: bs).map blockX)) ^ 3 * (2 * blockX b0 + 6 * (b0 :: bs).length - 5)) =
        3 ^ (3 * sumR (b0 :: bs)) * (2 * blockX b0 + 6 * (b0 :: bs).length - 5) *
          (prodList ((b0 :: bs).map blockX)) ^ 3 := by ac_rfl
    rw [hL, hM] at hm1
    rw [hR] at hm2
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_trans hm1 hm2)
  -- Bernoulli 推出线性界
  have h3_lt_2 : 3 ^ sumR (b0 :: bs) ≤ 2 ^ sumRE (b0 :: bs) :=
    Nat.le_of_lt (validChain_pow3_lt_pow2_r26 b0 bs hpos hcyc)
  have hbern := pow_sub_ge_mul_bernoulli 3 (2 ^ sumRE (b0 :: bs)) (3 ^ sumR (b0 :: bs)) h3_lt_2
  have h3sub : (3 : Nat) - 1 = 2 := rfl
  have h2_3 : (2 ^ sumRE (b0 :: bs)) ^ 3 = 2 ^ (3 * sumRE (b0 :: bs)) := by
    rw [← Nat.pow_mul, Nat.mul_comm]
  have h3_3 : (3 ^ sumR (b0 :: bs)) ^ 3 = 3 ^ (3 * sumR (b0 :: bs)) := by
    rw [← Nat.pow_mul, Nat.mul_comm]
  rw [h3sub, h2_3, h3_3] at hbern
  have hmul_b := Nat.mul_le_mul_right (2 * blockX b0 - 5) hbern
  have hcomb := Nat.lt_of_le_of_lt hmul_b hcube
  have hsplit_R : 3 ^ (3 * sumR (b0 :: bs)) * (2 * blockX b0 + 6 * (b0 :: bs).length - 5) =
      3 ^ (3 * sumR (b0 :: bs)) * (2 * blockX b0 - 5) +
        3 ^ (3 * sumR (b0 :: bs)) * (6 * (b0 :: bs).length) := by
    rw [← Nat.mul_add]; congr 1; omega
  rw [Nat.add_mul, hsplit_R] at hcomb
  have hcancel : 3 * (3 ^ sumR (b0 :: bs)) ^ 2 * (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) *
      (2 * blockX b0 - 5) < 3 ^ (3 * sumR (b0 :: bs)) * (6 * (b0 :: bs).length) := by omega
  have h3pow_eq : 3 ^ (3 * sumR (b0 :: bs)) * (6 * (b0 :: bs).length) =
      (3 * (3 ^ sumR (b0 :: bs)) ^ 2) * (3 ^ sumR (b0 :: bs) * (2 * (b0 :: bs).length)) := by
    have h3s : 3 ^ (3 * sumR (b0 :: bs)) = (3 ^ sumR (b0 :: bs)) ^ 2 * 3 ^ sumR (b0 :: bs) := by
      rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; omega
    have h6 : (6 : Nat) = 3 * 2 := rfl
    rw [h3s, h6]; ac_rfl
  rw [h3pow_eq, Nat.mul_assoc] at hcancel
  have hlin := Nat.lt_of_mul_lt_mul_left hcancel
  exact ⟨hcube, hlin⟩

/-- **3b. 旗舰定理 2（零 `m < x_min` 块级直接 Rhin 1987 界）**：
    对一切简单非平凡 `m`-块循环，在 Rhin 1987 `Log23IrrationalityMeasure A C₁` 下直接成立：
      `2 * blockX b0 - 5 < C₁ * (2 * sumR (b0 :: bs)) ^ A * (2 * (b0 :: bs).length)`！ -/
theorem simple_cycle_block_rhin_direct_bound {A C₁ : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hnt : 1 < blockX b0)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b)
    (hpw : ((b0 :: bs).map blockX).Pairwise (· ≠ ·)) :
    2 * blockX b0 - 5 < C₁ * (2 * sumR (b0 :: bs)) ^ A * (2 * (b0 :: bs).length) := by
  have hlin := (simple_cycle_block_cube_telescoping b0 bs hpos hcyc hnt hmin hpw).2
  have h3lt2 := validChain_pow3_lt_pow2_r26 b0 bs hpos hcyc
  have hk_ge2 : 2 ≤ sumRE (b0 :: bs) := by
    have := hpos b0 (List.mem_cons_self _ _); simp only [sumRE]; omega
  have hS_pos : 1 ≤ sumR (b0 :: bs) := by
    have := hpos b0 (List.mem_cons_self _ _); simp only [sumR]; omega
  have hrhin := hlog.2 (sumRE (b0 :: bs)) (sumR (b0 :: bs)) hk_ge2 hS_pos h3lt2
  have hk_le := cycle_sumRE_le_two_mul_sumR b0 bs hpos hcyc
  have hpow_le : (sumRE (b0 :: bs)) ^ A ≤ (2 * sumR (b0 :: bs)) ^ A :=
    Nat.pow_le_pow_left hk_le A
  have hrhin2 : 3 ^ sumR (b0 :: bs) ≤
      C₁ * (2 * sumR (b0 :: bs)) ^ A * (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) :=
    Nat.le_trans hrhin (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C₁ hpow_le))
  have hdiff_pos : 0 < 2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs) := by omega
  have hcomb : (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) * (2 * blockX b0 - 5) <
      (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) *
        (C₁ * (2 * sumR (b0 :: bs)) ^ A * (2 * (b0 :: bs).length)) := by
    have h1 := Nat.mul_le_mul_right (2 * (b0 :: bs).length) hrhin2
    have ha : C₁ * (2 * sumR (b0 :: bs)) ^ A * (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) *
        (2 * (b0 :: bs).length) =
        (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) *
          (C₁ * (2 * sumR (b0 :: bs)) ^ A * (2 * (b0 :: bs).length)) := by ac_rfl
    rw [ha] at h1
    exact Nat.lt_of_lt_of_le hlin h1
  exact Nat.lt_of_mul_lt_mul_left hcomb

/-- 沿轨道前 `k` 步收集的全部奇数元素列表（逆序）。 -/
def orbitOddList : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, n =>
      if iterT k n % 2 = 1 then iterT k n :: orbitOddList k n else orbitOddList k n

private theorem orbitOddList_length (k n : Nat) :
    (orbitOddList k n).length = oddCount k n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [orbitOddList, oddCount, parity]
    by_cases h : iterT k n % 2 = 1
    · simp only [h, ↓reduceIte, List.length_cons, ih]
    · have h0 : iterT k n % 2 = 0 := by omega
      rw [if_neg h, h0, ih]; omega

private theorem mem_orbitOddList (k n x : Nat) :
    x ∈ orbitOddList k n ↔ ∃ j < k, iterT j n = x ∧ x % 2 = 1 := by
  induction k with
  | zero => simp [orbitOddList]
  | succ k ih =>
    simp only [orbitOddList]
    by_cases h : iterT k n % 2 = 1
    · simp only [h, ↓reduceIte, List.mem_cons, ih]
      constructor
      · intro hm
        rcases hm with rfl | ⟨j, hj, hjeq, hodd⟩
        · exact ⟨k, by omega, rfl, h⟩
        · exact ⟨j, by omega, hjeq, hodd⟩
      · intro ⟨j, hj, hjeq, hodd⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
        · exact Or.inr ⟨j, hlt, hjeq, hodd⟩
        · exact Or.inl hjeq.symm
    · simp only [h, ↓reduceIte, ih]
      constructor
      · intro ⟨j, hj, hjeq, hodd⟩
        exact ⟨j, by omega, hjeq, hodd⟩
      · intro ⟨j, hj, hjeq, hodd⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
        · exact ⟨j, hlt, hjeq, hodd⟩
        · rw [← hjeq] at hodd; contradiction

private theorem orbitOddList_pairwise (k n : Nat)
    (hsim : ∀ i j, i < j → j < k → iterT i n ≠ iterT j n) :
    (orbitOddList k n).Pairwise (· ≠ ·) := by
  induction k with
  | zero => simp [orbitOddList]
  | succ k ih =>
    have hprev := ih (fun i j hij hjk => hsim i j hij (by omega))
    simp only [orbitOddList]
    by_cases h : iterT k n % 2 = 1
    · simp only [h, ↓reduceIte]
      refine List.Pairwise.cons ?_ hprev
      intro y hy heq
      rw [mem_orbitOddList] at hy
      rcases hy with ⟨j, hjk, hjeq, _⟩
      exact hsim j k hjk (by omega) (by rw [hjeq, ← heq])
    · simp only [h, ↓reduceIte]
      exact hprev

private theorem iterT_succ_right_r26 (k n : Nat) : iterT (k + 1) n = T (iterT k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [iterT]; exact ih (T n)

/-- 轨道精确奇数乘积恒等式（对一切 `k, n ∈ ℕ` 成立！）：
    `2 ^ k * iterT k n * prodList (orbitOddList k n) = n * prodThreeMulAddOne (orbitOddList k n)`。 -/
theorem trajectory_odd_product_identity (k n : Nat) :
    2 ^ k * iterT k n * prodList (orbitOddList k n) =
      n * prodThreeMulAddOne (orbitOddList k n) := by
  induction k with
  | zero => simp [iterT, orbitOddList, prodList, prodThreeMulAddOne]
  | succ k ih =>
    rw [iterT_succ_right_r26]
    simp only [orbitOddList]
    by_cases h : iterT k n % 2 = 1
    · simp only [h, ↓reduceIte, prodList, prodThreeMulAddOne]
      have h2T : 2 * T (iterT k n) = 3 * iterT k n + 1 := by
        unfold T; simp only [show iterT k n % 2 ≠ 0 by omega, ite_false]; omega
      calc 2 ^ (k + 1) * T (iterT k n) * (iterT k n * prodList (orbitOddList k n))
          = (2 * T (iterT k n)) * (2 ^ k * iterT k n * prodList (orbitOddList k n)) := by
              rw [Nat.pow_succ]; ac_rfl
        _ = (3 * iterT k n + 1) * (n * prodThreeMulAddOne (orbitOddList k n)) := by
              rw [h2T, ih]
        _ = n * ((3 * iterT k n + 1) * prodThreeMulAddOne (orbitOddList k n)) := by ac_rfl
    · simp only [h, ↓reduceIte]
      have h2T : 2 * T (iterT k n) = iterT k n := by
        unfold T; simp only [show iterT k n % 2 = 0 by omega, ite_true]; omega
      calc 2 ^ (k + 1) * T (iterT k n) * prodList (orbitOddList k n)
          = 2 ^ k * (2 * T (iterT k n)) * prodList (orbitOddList k n) := by
              rw [Nat.pow_succ]; ac_rfl
        _ = 2 ^ k * iterT k n * prodList (orbitOddList k n) := by rw [h2T]
        _ = n * prodThreeMulAddOne (orbitOddList k n) := ih

/-- **3c. 闭合循环精确奇数乘积恒等式**：
    对一切正整数闭合循环（`1 ≤ n, iterT k n = n`），精确成立：
      `2 ^ k * prodList (orbitOddList k n) = prodThreeMulAddOne (orbitOddList k n)`！ -/
theorem cycle_odd_product_identity {k n : Nat} (hn : 1 ≤ n) (hcyc : iterT k n = n) :
    2 ^ k * prodList (orbitOddList k n) = prodThreeMulAddOne (orbitOddList k n) := by
  have h := trajectory_odd_product_identity k n
  rw [hcyc] at h
  have hL : 2 ^ k * n * prodList (orbitOddList k n) = n * (2 ^ k * prodList (orbitOddList k n)) := by ac_rfl
  rw [hL] at h
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) h

private theorem prodList_mul_pow3_lt_prodThreeMulAddOne :
    ∀ {l : List Nat}, 1 ≤ l.length → (∀ x ∈ l, 1 ≤ x) →
      3 ^ l.length * prodList l < prodThreeMulAddOne l := by
  intro l hlen hpos
  induction l with
  | nil => simp at hlen
  | cons a rest ih =>
    simp only [List.length_cons, prodList, prodThreeMulAddOne, Nat.pow_succ]
    cases rest with
    | nil =>
      simp only [List.length_nil, Nat.pow_zero, Nat.one_mul, prodList, prodThreeMulAddOne, Nat.mul_one]
      omega
    | cons b rest' =>
      have hrec := ih (by simp only [List.length_cons]; omega)
        (fun x hx => hpos x (List.mem_cons_of_mem _ hx))
      have ha : 1 ≤ a := hpos a (List.mem_cons_self _ _)
      have h1 : 3 * a < 3 * a + 1 := by omega
      have hrec_pos : 0 < prodThreeMulAddOne (b :: rest') := by
        have hp : 0 < 3 ^ (b :: rest').length * prodList (b :: rest') :=
          Nat.mul_pos (Nat.pow_pos (by decide))
            (prodList_pos (fun x hx => hpos x (List.mem_cons_of_mem _ hx)))
        exact Nat.lt_trans hp hrec
      have hm := Nat.mul_lt_mul_of_lt_of_le h1 (Nat.le_of_lt hrec) hrec_pos
      have hL : 3 ^ (b :: rest').length * 3 * (a * prodList (b :: rest')) =
          3 * a * (3 ^ (b :: rest').length * prodList (b :: rest')) := by ac_rfl
      rw [hL]
      exact hm

/-- **3d. 旗舰定理 3（纯 `Nat` 步级 9 次 Eliahou–Hercher 主定理，零 Rhin！）**：
    对一切简单闭合 Collatz 循环（`iterT k n = n`, `1 ≤ oddCount k n`,
    `∀ i < j < k, iterT i n ≠ iterT j n`, `3 ≤ xmin`, `∀ j < k, xmin ≤ iterT j n`），
    无条件精确成立：
    1. `2 ^ (9 * k) * (2 * xmin - 5) < 3 ^ (9 * oddCount k n) * (2 * xmin + 6 * oddCount k n - 5)`；
    2. `3 * (2 ^ k - 3 ^ oddCount k n) * (2 * xmin - 5) < 3 ^ oddCount k n * (2 * oddCount k n)`！ -/
theorem simple_cycle_eliahou_pow9_bound {k n xmin : Nat}
    (hcyc : iterT k n = n) (hS : 1 ≤ oddCount k n)
    (hsim : ∀ i j, i < j → j < k → iterT i n ≠ iterT j n)
    (hxm : 3 ≤ xmin) (hmin : ∀ j < k, xmin ≤ iterT j n) :
    2 ^ (9 * k) * (2 * xmin - 5) <
        3 ^ (9 * oddCount k n) * (2 * xmin + 6 * oddCount k n - 5) ∧
      3 * (2 ^ k - 3 ^ oddCount k n) * (2 * xmin - 5) <
        3 ^ oddCount k n * (2 * oddCount k n) := by
  have hk_pos : 1 ≤ k := by
    cases k with
    | zero => simp [oddCount] at hS
    | succ _ => omega
  have hn_ge : 3 ≤ n := by
    have := hmin 0 hk_pos
    simpa [iterT] using (by omega : 3 ≤ iterT 0 n)
  have hprod := cycle_odd_product_identity (by omega : 1 ≤ n) hcyc
  have hpw := orbitOddList_pairwise k n hsim
  have hsort := sortAsc_spec hpw
  rcases hsort with ⟨hs_lt, hs_len, hs_mem, hs_p1, _, hs_p3⟩
  have hlen_eq : (sortAsc (orbitOddList k n)).length = oddCount k n := by
    rw [hs_len, orbitOddList_length]
  have hall : ∀ x ∈ sortAsc (orbitOddList k n), xmin ≤ x ∧ x % 2 = 1 ∧ x % 3 ≠ 0 := by
    intro x hx
    have hm := (hs_mem x).mp hx
    rw [mem_orbitOddList] at hm
    rcases hm with ⟨j, hjk, rfl, hodd⟩
    have hnd3 : iterT j n % 3 ≠ 0 := by
      intro h0
      exact cycle_no_element_dvd3 hcyc hS j ⟨iterT j n / 3, by omega⟩
    exact ⟨hmin j hjk, hodd, hnd3⟩
  have htele := sortedLt_step_pow9_telescope (sortAsc (orbitOddList k n)).length
    (sortAsc (orbitOddList k n)) xmin (Nat.le_refl _) (by rw [hlen_eq]; exact hS) hxm hs_lt hall
  rw [hs_p1, hs_p3, hlen_eq] at htele
  -- 将 hprod 取 9 次幂并消去 (prodList)^9
  have hprod9 : 2 ^ (9 * k) * (prodList (orbitOddList k n)) ^ 9 =
      (prodThreeMulAddOne (orbitOddList k n)) ^ 9 := by
    have h := congrArg (· ^ 9) hprod
    dsimp only at h
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm k 9] at h
    exact h
  have hcomb_raw : 2 ^ (9 * k) * (prodList (orbitOddList k n)) ^ 9 * (2 * xmin - 5) <
      3 ^ (9 * oddCount k n) * (prodList (orbitOddList k n)) ^ 9 *
        (2 * xmin + 6 * oddCount k n - 5) := by
    rw [hprod9]
    have h3eq : (3 ^ oddCount k n * prodList (orbitOddList k n)) ^ 9 =
        3 ^ (9 * oddCount k n) * (prodList (orbitOddList k n)) ^ 9 := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (oddCount k n) 9]
    rwa [h3eq] at htele
  have hp_pos : 0 < (prodList (orbitOddList k n)) ^ 9 := by
    refine Nat.pow_pos (prodList_pos ?_)
    intro x hx
    rw [mem_orbitOddList] at hx
    rcases hx with ⟨j, hjk, rfl, _⟩
    have := hmin j hjk; omega
  have hL : 2 ^ (9 * k) * (prodList (orbitOddList k n)) ^ 9 * (2 * xmin - 5) =
      2 ^ (9 * k) * (2 * xmin - 5) * (prodList (orbitOddList k n)) ^ 9 := by ac_rfl
  have hR : 3 ^ (9 * oddCount k n) * (prodList (orbitOddList k n)) ^ 9 *
      (2 * xmin + 6 * oddCount k n - 5) =
      3 ^ (9 * oddCount k n) * (2 * xmin + 6 * oddCount k n - 5) *
        (prodList (orbitOddList k n)) ^ 9 := by ac_rfl
  rw [hL, hR] at hcomb_raw
  have hpow9 := Nat.lt_of_mul_lt_mul_right hcomb_raw
  -- 证明 3 ^ S < 2 ^ k
  have h3_lt_2 : 3 ^ oddCount k n < 2 ^ k := by
    have hlt := prodList_mul_pow3_lt_prodThreeMulAddOne (l := orbitOddList k n)
      (by rw [orbitOddList_length]; exact hS)
      (by
        intro x hx; rw [mem_orbitOddList] at hx
        rcases hx with ⟨j, hjk, rfl, _⟩
        have := hmin j hjk; omega)
    rw [orbitOddList_length, ← hprod] at hlt
    exact Nat.lt_of_mul_lt_mul_right hlt
  -- Bernoulli (k = 9) 推出线性界 3 * (2^k - 3^S) * (2*xmin - 5) < 3^S * (2*S)
  have hbern := pow_sub_ge_mul_bernoulli 9 (2 ^ k) (3 ^ oddCount k n) (Nat.le_of_lt h3_lt_2)
  have h9sub : (9 : Nat) - 1 = 8 := rfl
  have h2_9 : (2 ^ k) ^ 9 = 2 ^ (9 * k) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have h3_9 : (3 ^ oddCount k n) ^ 9 = 3 ^ (9 * oddCount k n) := by rw [← Nat.pow_mul, Nat.mul_comm]
  rw [h9sub, h2_9, h3_9] at hbern
  have hmul_b := Nat.mul_le_mul_right (2 * xmin - 5) hbern
  have hcomb := Nat.lt_of_le_of_lt hmul_b hpow9
  have hsplit_R : 3 ^ (9 * oddCount k n) * (2 * xmin + 6 * oddCount k n - 5) =
      3 ^ (9 * oddCount k n) * (2 * xmin - 5) +
        3 ^ (9 * oddCount k n) * (6 * oddCount k n) := by
    rw [← Nat.mul_add]; congr 1; omega
  rw [Nat.add_mul, hsplit_R] at hcomb
  have hcancel : 9 * (3 ^ oddCount k n) ^ 8 * (2 ^ k - 3 ^ oddCount k n) * (2 * xmin - 5) <
      3 ^ (9 * oddCount k n) * (6 * oddCount k n) := by omega
  have hL_fac : 9 * (3 ^ oddCount k n) ^ 8 * (2 ^ k - 3 ^ oddCount k n) * (2 * xmin - 5) =
      (3 * (3 ^ oddCount k n) ^ 8) * (3 * (2 ^ k - 3 ^ oddCount k n) * (2 * xmin - 5)) := by
    have h9 : (9 : Nat) = 3 * 3 := rfl
    rw [h9]; ac_rfl
  have hR_fac : 3 ^ (9 * oddCount k n) * (6 * oddCount k n) =
      (3 * (3 ^ oddCount k n) ^ 8) * (3 ^ oddCount k n * (2 * oddCount k n)) := by
    have h3s : 3 ^ (9 * oddCount k n) = (3 ^ oddCount k n) ^ 8 * 3 ^ oddCount k n := by
      rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; omega
    have h6 : (6 : Nat) = 3 * 2 := rfl
    rw [h3s, h6]; ac_rfl
  rw [hL_fac, hR_fac] at hcancel
  have hlin := Nat.lt_of_mul_lt_mul_left hcancel
  exact ⟨hpow9, hlin⟩

/-- **3e. 旗舰定理 4（Rhin 1987 `A + 1 = 15` 奇数步计数直接幂律下界！）**：
    在 Rhin 1987 `Log23IrrationalityMeasure A C₁`（可取 `A = 14, C₁ = 458`）下，
    联合 `simple_cycle_eliahou_pow9_bound` 与 Module 31 的无条件 `k ≤ 2 * S`，
    对一切简单非平凡闭合循环（`3 ≤ xmin`），直接证出：
      **`3 * (2 * xmin - 5) < C₁ * (2 * oddCount k n) ^ (A + 1)`**
    （即 **`S > 0.5 * (6 * xmin / C₁) ^ (1 / 15)`**，较 `239` / `29` 再次指数级突破至 **`15`**！）！ -/
theorem simple_cycle_oddCount_power_law_of_log23 {A C₁ k n xmin : Nat}
    (hlog : Log23IrrationalityMeasure A C₁)
    (hcyc : iterT k n = n) (hS : 1 ≤ oddCount k n)
    (hsim : ∀ i j, i < j → j < k → iterT i n ≠ iterT j n)
    (hxm : 3 ≤ xmin) (hmin : ∀ j < k, xmin ≤ iterT j n) :
    3 * (2 * xmin - 5) < C₁ * (2 * oddCount k n) ^ (A + 1) := by
  have hk_pos : 1 ≤ k := by
    cases k with
    | zero => simp [oddCount] at hS
    | succ _ => omega
  have hn_ge : 3 ≤ n := by
    have := hmin 0 hk_pos
    simpa [iterT] using (by omega : 3 ≤ iterT 0 n)
  have hlin := (simple_cycle_eliahou_pow9_bound hcyc hS hsim hxm hmin).2
  have h3lt2 : 3 ^ oddCount k n < 2 ^ k := by
    have hprod := cycle_odd_product_identity (by omega : 1 ≤ n) hcyc
    have hlt := prodList_mul_pow3_lt_prodThreeMulAddOne (l := orbitOddList k n)
      (by rw [orbitOddList_length]; exact hS)
      (by
        intro x hx; rw [mem_orbitOddList] at hx
        rcases hx with ⟨j, hjk, rfl, _⟩
        have := hmin j hjk; omega)
    rw [orbitOddList_length, ← hprod] at hlt
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hk_ge2 : 2 ≤ k := by
    have h3ge : 3 ≤ 3 ^ oddCount k n := by
      have : 3 ^ 1 ≤ 3 ^ oddCount k n := Nat.pow_le_pow_right (by decide : 0 < 3) hS
      simpa using this
    rcases Nat.lt_or_ge k 2 with hlt | hge
    · have hk1 : k = 1 := by omega
      rw [hk1] at h3lt2 h3ge
      omega
    · exact hge
  have hrhin := hlog.2 k (oddCount k n) hk_ge2 hS h3lt2
  have hk_le := cycle_k_le_two_mul_oddCount (by omega : 1 ≤ n) hcyc
  have hpow_le : k ^ A ≤ (2 * oddCount k n) ^ A := Nat.pow_le_pow_left hk_le A
  have hrhin2 : 3 ^ oddCount k n ≤
      C₁ * (2 * oddCount k n) ^ A * (2 ^ k - 3 ^ oddCount k n) :=
    Nat.le_trans hrhin (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C₁ hpow_le))
  have hcomb : (2 ^ k - 3 ^ oddCount k n) * (3 * (2 * xmin - 5)) <
      (2 ^ k - 3 ^ oddCount k n) * (C₁ * (2 * oddCount k n) ^ (A + 1)) := by
    have h1 := Nat.mul_le_mul_right (2 * oddCount k n) hrhin2
    have hL : (2 ^ k - 3 ^ oddCount k n) * (3 * (2 * xmin - 5)) =
        3 * (2 ^ k - 3 ^ oddCount k n) * (2 * xmin - 5) := by ac_rfl
    have hR : C₁ * (2 * oddCount k n) ^ A * (2 ^ k - 3 ^ oddCount k n) * (2 * oddCount k n) =
        (2 ^ k - 3 ^ oddCount k n) * (C₁ * (2 * oddCount k n) ^ (A + 1)) := by
      rw [Nat.pow_succ]; ac_rfl
    rw [hL]
    rw [hR] at h1
    exact Nat.lt_of_lt_of_le hlin h1
  exact Nat.lt_of_mul_lt_mul_left hcomb

/-! ## 第四节：一般收缩-冷等价定理与 `b.r ≤ 28` 循环指数 `239 → 29` / 峰值 `L/20.72` 7.9 倍锐化 -/

/-- **4a. 一般收缩-冷等价主定理**：
    只要列表中每个块 `b` 满足 `1 ≤ b.r, 1 ≤ b.e` 且“若斜率收缩则必为 `c`-冷块”，
    则 `hotBlockCount c` 与 `expansiveBlockCount`、`hotCSumR c` 与 `expSumR` 精确相等！ -/
theorem hot_eq_exp_of_all_contractive_cold (c : Nat) :
    ∀ bs : List Block,
      (∀ b ∈ bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ (3 ^ b.r < 2 ^ (b.r + b.e) → IsColdBlock c b)) →
      hotBlockCount c bs = expansiveBlockCount bs ∧ hotCSumR c bs = expSumR bs := by
  intro bs hall
  induction bs with
  | nil => simp [hotBlockCount, expansiveBlockCount, hotCSumR, expSumR]
  | cons b rest ih =>
    have hb := hall b (List.mem_cons_self _ _)
    have hrec := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [hotBlockCount, expansiveBlockCount, hotCSumR, expSumR]
    have hne := pow2_ne_pow3_of_pos (e := b.e) hb.1
    rcases Nat.lt_or_gt_of_ne hne with hexp | hcon
    · -- 扩张块：2^(r+e) < 3^r ⇒ 必非 c-冷块（因 2^r < 2^(r+e) < 3^r）
      have h2r_lt : 2 ^ b.r < 2 ^ (b.r + b.e) := by
        have h1 : 2 ^ b.r * 1 < 2 ^ b.r * 2 ^ b.e := by
          have h2e : 2 ≤ 2 ^ b.e := by
            have : 2 ^ 1 ≤ 2 ^ b.e := Nat.pow_le_pow_right (by decide : 0 < 2) hb.2.1
            simpa using this
          exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by decide))
        rwa [Nat.mul_one, ← Nat.pow_add] at h1
      have hnot_cold : ¬ ((c + 1) * 3 ^ b.r ≤ 2 ^ b.r + c * 2 ^ (b.r + b.e)) := by
        have hcmul : c * 2 ^ (b.r + b.e) ≤ c * 3 ^ b.r := Nat.mul_le_mul_left c (Nat.le_of_lt hexp)
        rw [Nat.add_mul, Nat.one_mul]
        omega
      simp only [hnot_cold, hexp, ↓reduceIte]
      omega
    · -- 收缩块：3^r < 2^(r+e) ⇒ 由假设必为 c-冷块
      have hcold : (c + 1) * 3 ^ b.r ≤ 2 ^ b.r + c * 2 ^ (b.r + b.e) := hb.2.2 hcon
      have hnot_exp : ¬ (2 ^ (b.r + b.e) < 3 ^ b.r) := by omega
      simp only [hcold, hnot_exp, ↓reduceIte]
      omega

private theorem contractive_single_r_cold26 {r k0 e : Nat}
    (hlo : 2 ^ (k0 - 1) ≤ 3 ^ r) (hhi : 27 * 3 ^ r ≤ 26 * 2 ^ k0)
    (hcon : 3 ^ r < 2 ^ (r + e)) :
    27 * 3 ^ r ≤ 26 * 2 ^ (r + e) := by
  have hk0_le : k0 ≤ r + e := by
    rcases Nat.lt_or_ge (r + e) k0 with hlt | hok
    · exfalso
      have hle : r + e ≤ k0 - 1 := by omega
      have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hle
      omega
    · exact hok
  exact Nat.le_trans hhi (Nat.mul_le_mul_left 26 (Nat.pow_le_pow_right (by decide : 0 < 2) hk0_le))

/-- **4b. `log₂ 3` 渐近分数 `r ≤ 28` 收缩-冷引理**：
    因首个落入 `(1, 27/26)` 的上渐近收敛值为 `2^46 / 3^29`，故一切满足 `1 ≤ r ≤ 28`
    的斜率收缩块（`3^r < 2^(r+e)`）自动满足 `27 * 3^r ≤ 26 * 2^(r+e)`（从而为 `26`-冷块）！ -/
theorem contractive_r_le_28_is_cold26 (b : Block)
    (hr1 : 1 ≤ b.r) (hr28 : b.r ≤ 28) (hcon : 3 ^ b.r < 2 ^ (b.r + b.e)) :
    IsColdBlock 26 b := by
  suffices h : 27 * 3 ^ b.r ≤ 26 * 2 ^ (b.r + b.e) by
    unfold IsColdBlock
    exact Nat.le_trans h (Nat.le_add_left _ _)
  match hrv : b.r with
  | 0 => omega
  | 1  => rw [hrv] at hcon; exact contractive_single_r_cold26 (k0 := 2)  (by decide) (by decide) hcon
  | 2  => rw [hrv] at hcon; exact contractive_single_r_cold26 (k0 := 4)  (by decide) (by decide) hcon
  | 3  => rw [hrv] at hcon; exact contractive_single_r_cold26 (k0 := 5)  (by decide) (by decide) hcon
  | 4  => rw [hrv] at hcon; exact contractive_single_r_cold26 (k0 := 7)  (by decide) (by decide) hcon
  | 5  => rw [hrv] at hcon; exact contractive_single_r_cold26 (k0 := 8)  (by decide) (by decide) hcon
  | 6  => rw [hrv] at hcon; exact contractive_single_r_cold26 (k0 := 10) (by decide) (by decide) hcon
  | 7  => rw [hrv] at hcon; exact contractive_single_r_cold26 (k0 := 12) (by decide) (by decide) hcon
  | 8  => rw [hrv] at hcon; exact contractive_single_r_cold26 (k0 := 13) (by decide) (by decide) hcon
  | 9  => rw [hrv] at hcon; exact contractive_single_r_cold26 (k0 := 15) (by decide) (by decide) hcon
  | 10 => rw [hrv] at hcon; exact contractive_single_r_cold26 (k0 := 16) (by decide) (by decide) hcon
  | 11 => rw [hrv] at hcon; exact contractive_single_r_cold26 (k0 := 18) (by decide) (by decide) hcon
  | 12 => rw [hrv] at hcon; exact contractive_single_r_cold26 (k0 := 20) (by decide) (by decide) hcon
  | 13 => rw [hrv] at hcon; exact contractive_single_r_cold26 (k0 := 21) (by decide) (by decide) hcon
  | 14 => rw [hrv] at hcon; exact contractive_single_r_cold26 (k0 := 23) (by decide) (by decide) hcon
  | 15 => rw [hrv] at hcon; exact contractive_single_r_cold26 (k0 := 24) (by decide) (by decide) hcon
  | 16 => rw [hrv] at hcon; exact contractive_single_r_cold26 (k0 := 26) (by decide) (by decide) hcon
  | 17 => rw [hrv] at hcon; exact contractive_single_r_cold26 (k0 := 27) (by decide) (by decide) hcon
  | 18 => rw [hrv] at hcon; exact contractive_single_r_cold26 (k0 := 29) (by decide) (by decide) hcon
  | 19 => rw [hrv] at hcon; exact contractive_single_r_cold26 (k0 := 31) (by decide) (by decide) hcon
  | 20 => rw [hrv] at hcon; exact contractive_single_r_cold26 (k0 := 32) (by decide) (by decide) hcon
  | 21 => rw [hrv] at hcon; exact contractive_single_r_cold26 (k0 := 34) (by decide) (by decide) hcon
  | 22 => rw [hrv] at hcon; exact contractive_single_r_cold26 (k0 := 35) (by decide) (by decide) hcon
  | 23 => rw [hrv] at hcon; exact contractive_single_r_cold26 (k0 := 37) (by decide) (by decide) hcon
  | 24 => rw [hrv] at hcon; exact contractive_single_r_cold26 (k0 := 39) (by decide) (by decide) hcon
  | 25 => rw [hrv] at hcon; exact contractive_single_r_cold26 (k0 := 40) (by decide) (by decide) hcon
  | 26 => rw [hrv] at hcon; exact contractive_single_r_cold26 (k0 := 42) (by decide) (by decide) hcon
  | 27 => rw [hrv] at hcon; exact contractive_single_r_cold26 (k0 := 43) (by decide) (by decide) hcon
  | 28 => rw [hrv] at hcon; exact contractive_single_r_cold26 (k0 := 45) (by decide) (by decide) hcon
  | n + 29 => omega

/-- **4c. 旗舰定理 5（`b.r ≤ 28` 循环扩张游程幂律指数 `239 → 29` 8.2 倍坍缩！）**：
    对一切满足 `∀ b ∈ b0 :: bs, b.r ≤ 28` 的高位长非平凡循环（零冷度限制！），
    在 Rhin 1987 `Log23IrrationalityMeasure A C₁` 下直接成立：
      `blockX b0 ≤ C_pow * (expSumR (b0 :: bs)) ^ (2 * A + 1)`！ -/
theorem bounded_r28_cycle_expSumR_power_law_29_of_log23 {A C₁ : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) :
    ∃ L₀ C_pow : Nat, 1 ≤ C_pow ∧
      ∀ (b0 : Block) (bs : List Block),
        (∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
        ValidChain (b0 :: bs) b0.r b0.u →
        1 < blockX b0 →
        (∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b) →
        (∀ b ∈ b0 :: bs, b.r ≤ 28) →
        L₀ ≤ len2 (blockX b0) →
        blockX b0 ≤ C_pow * (expSumR (b0 :: bs)) ^ (2 * A + 1) := by
  rcases cycle_hot26_sumR_power_law_of_log23 hlog with ⟨L₀, C_pow, hCpos, hbound⟩
  refine ⟨L₀, C_pow, hCpos, ?_⟩
  intro b0 bs hpos hcyc hnt hmin hr28 hL
  have heq := (hot_eq_exp_of_all_contractive_cold 26 (b0 :: bs)
    (fun b hb => ⟨(hpos b hb).1, (hpos b hb).2.1,
      fun hcon => contractive_r_le_28_is_cold26 b (hpos b hb).1 (hr28 b hb) hcon⟩)).2
  rw [← heq]
  exact hbound b0 bs hpos hcyc hnt hmin hL

/-- **4d. 旗舰定理 6（`b.r ≤ 28` 循环扩张峰值个数 `L/163.52 → L/20.72` 7.9 倍锐化！）**：
    对一切满足 `∀ b ∈ b0 :: bs, b.r ≤ 28` 的高位长非平凡循环（零冷度限制！），
    在 Rhin 1987 `Log23IrrationalityMeasure A C₁` 下直接成立：
      `25 * len2 (blockX b0) ≤ (17 * (2 * A + 1) + 25) * expansiveBlockCount (b0 :: bs)`！ -/
theorem bounded_r28_cycle_expBlockCount_sharp_20_of_log23 {A C₁ : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) :
    ∃ L₁ : Nat, ∀ (b0 : Block) (bs : List Block),
      (∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
      ValidChain (b0 :: bs) b0.r b0.u →
      1 < blockX b0 →
      (∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b) →
      (∀ b ∈ b0 :: bs, b.r ≤ 28) →
      L₁ ≤ len2 (blockX b0) →
      25 * len2 (blockX b0) ≤ (17 * (2 * A + 1) + 25) * expansiveBlockCount (b0 :: bs) := by
  rcases cycle_hot26_blockCount_linear_in_len2_of_log23 hlog with ⟨L₁, hbound⟩
  refine ⟨L₁, ?_⟩
  intro b0 bs hpos hcyc hnt hmin hr28 hL
  have heq := (hot_eq_exp_of_all_contractive_cold 26 (b0 :: bs)
    (fun b hb => ⟨(hpos b hb).1, (hpos b hb).2.1,
      fun hcon => contractive_r_le_28_is_cold26 b (hpos b hb).1 (hr28 b hb) hcon⟩)).1
  rw [← heq]
  exact hbound b0 bs hpos hcyc hnt hmin hL

end CollatzResearch
