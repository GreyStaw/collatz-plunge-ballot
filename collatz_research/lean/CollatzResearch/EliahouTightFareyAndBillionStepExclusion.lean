import CollatzResearch.FareyTowerAndZeroRhinCycleExclusion

/-!
# Round 28（半壁 II — 模块 38）：逆 Bernoulli `qU`-对消零 Rhin 紧界、Eliahou 1993 `17,087,915` 与近十亿步 (`987,777,136`) 排除、`b.r ≤ 623,217,984` 2,225 万倍坍缩及 Stewart 型顶隙双进制排斥

本模块完全在纯 Lean 4 内核（仅依赖 `Init`，零 Mathlib、零 `sorry`、零 `native_decide`、零穷举、零 `PolyMinEKGrowth`）中，
推进路线 **P2（Eliahou–Hercher 幺模连分数紧界）** 与 **P3（Stewart 1980 双进制顶隙显式量化）**：

1. **纯 `Nat` 逆 Bernoulli 引理与 `qU`-对消零 Rhin 紧排除定理（零 Baker、零 Rhin、零穷举！）**：
   - `reverse_bernoulli_nat`：5 行归纳证出对一切 `q * b < a`，精确成立 `(a + b) ^ q * (a - q * b) ≤ a ^ (q + 1)`；
   - `simple_cycle_zero_rhin_farey_tight_bound`：联立 `simple_cycle_eliahou_pow9_bound`、幺模 Farey 二分与逆 Bernoulli，
     将极小值门槛由 `2 * c * R ≤ 3 * (2*xmin - 5)` 锐化至 **`2 * qU * (c + R) ≤ 3 * (2*xmin - 5)`**
     （在 Eliahou 1993 里程碑处锐化 **33 倍**：由 `< 2^46` 压低至 **`< 2^41`**！）。
2. **纯 80 位有理区间认证链（`D = 10^24`，仅由 20 位种子 `2^19, 3^12, 2^8, 3^5` 出发，零 `native_decide`！）**：
   - 沿 $\log_2 3$ 连分数认证三大历史级里程碑（全程不触发任何大幂次内核求值！）：
     - `farey_milestone_10781274`（**Eliahou 1993 精确里程碑**）：`L=(16785921, 10590737), U=(301994, 190537), R=10781274, c=15502073`；
     - `farey_milestone_64497107`（**亿步里程碑**）：`L=(85137581, 53715833), U=(17087915, 10781274), R=64497107, c=81920325`；
     - `farey_milestone_623217985`（**近十亿步里程碑**）：`L=(357638239, 225644606), U=(630138897, 397573379), R=623217985, c=9447915811`！
3. **四大无条件零 Rhin 旗舰排除定理 & `2,225` 万倍有限游程坍缩**：
   - `simple_cycle_zero_rhin_S_ge_47468_tight`：`556,000,000 ≤ xmin`（`< 2^30`）⇒ `47,468 ≤ S ∧ 75,235 ≤ k`；
   - `eliahou_1993_zero_rhin_17M_bound`：`1,670,000,000,000 ≤ xmin`（`< 2^41`）⇒ **`10,781,274 ≤ S ∧ 17,087,915 ≤ k`**；
   - `simple_cycle_zero_rhin_102M_bound`：`527,000,000,000,000 ≤ xmin`（`< 2^49`）⇒ **`64,497,107 ≤ S ∧ 102,225,496 ≤ k`**；
   - `simple_cycle_zero_rhin_987M_bound`：`1,340,000,000,000,000,000 ≤ xmin`（`< 2^61`，远低于 Barina `2^68`！）⇒ **`623,217,985 ≤ S ∧ 987,777,136 ≤ k`**！
   - `bounded_r10781273_cycle_collapse_of_log23` & `bounded_r623217984_cycle_collapse_of_log23`：
     在显式 Rhin 1987 (`Log23IrrationalityMeasure A C₁`, $A=14, C_1=458$) 下，一切满足 **`∀ b, b.r ≤ 623,217,984`**
     （较 Round 26 `b.r ≤ 28` 拓宽 **2,225 万倍**！）的高位长闭合循环全面坍缩至 `expSumR` 指数 **`29`** 与扩张峰值 **`P_exp ≥ L₂ / 20.72`**！
4. **P3 — Stewart (1980) 风格显式顶隙双进制排斥定理（显式 Rhin 1987 参数）**：
   - `stewart_top_base3_gap_repulsion_of_log23`：对一切 `4 ≤ x` 满足 `3 ^ (len3 x - 1) < 2 ^ (len2 x - 1)`，
     精确证出 `3 ^ (len3 x - 1) ≤ C₁ * (len2 x - 1) ^ A * (x - 3 ^ (len3 x - 1))`！
-/

namespace CollatzResearch

/-! ## 第一节：纯 `Nat` 逆 Bernoulli 引理与 `qU`-对消零 Rhin 紧排除主定理 -/

/-- **1a. 纯 `Nat` 逆 Bernoulli 不等式（5 行归纳！）**：
    对一切 `q, a, b : Nat` 满足 `q * b < a`，精确成立 `(a + b) ^ q * (a - q * b) ≤ a ^ (q + 1)`。 -/
theorem reverse_bernoulli_nat :
    ∀ (q a b : Nat), q * b < a → (a + b) ^ q * (a - q * b) ≤ a ^ (q + 1) := by
  intro q
  induction q with
  | zero =>
    intro a b _
    simp
  | succ m ih =>
    intro a b hlt
    have hm_lt : m * b < a := by
      have hle : m * b ≤ (m + 1) * b := Nat.mul_le_mul_right b (by omega)
      omega
    have hrec := ih a b hm_lt
    -- 关键单步代数：(a + b) * (a - (m + 1) * b) ≤ a * (a - m * b)
    have hstep : (a + b) * (a - (m + 1) * b) ≤ a * (a - m * b) := by
      have hmul_id : (m + 1) * b = m * b + b := by rw [Nat.add_mul, Nat.one_mul]
      have hsub : a - m * b = (a - (m + 1) * b) + b := by omega
      rw [hsub, Nat.mul_add, Nat.add_mul]
      have h1 : b * (a - (m + 1) * b) ≤ b * a := Nat.mul_le_mul_left b (by omega)
      have h2 : b * a = a * b := Nat.mul_comm b a
      omega
    have hmul := Nat.mul_le_mul_left ((a + b) ^ m) hstep
    have hL : (a + b) ^ m * ((a + b) * (a - (m + 1) * b)) =
        (a + b) ^ (m + 1) * (a - (m + 1) * b) := by
      rw [Nat.pow_succ]; ac_rfl
    have hR : (a + b) ^ m * (a * (a - m * b)) = a * ((a + b) ^ m * (a - m * b)) := by ac_rfl
    rw [hL, hR] at hmul
    have hR2 : a * ((a + b) ^ m * (a - m * b)) ≤ a * a ^ (m + 1) :=
      Nat.mul_le_mul_left a hrec
    have hpow : a * a ^ (m + 1) = a ^ (m + 2) := by
      rw [Nat.pow_succ a (m + 1)]; ac_rfl
    rw [hpow] at hR2
    exact Nat.le_trans hmul hR2

private theorem pow_sub_ge_mul_bernoulli_r28 :
    ∀ (n a b : Nat), b ≤ a → b ^ n + n * b ^ (n - 1) * (a - b) ≤ a ^ n := by
  intro n
  induction n with
  | zero => intro a b _; simp
  | succ m ih =>
    intro a b hle
    cases m with
    | zero => simp; omega
    | succ k =>
      have hrec : b ^ (k + 1) + (k + 1) * b ^ k * (a - b) ≤ a ^ (k + 1) := by
        simpa using ih a b hle
      have h1 : b ^ (k + 2) + (k + 2) * b ^ (k + 1) * (a - b) =
          (b ^ (k + 1) + (k + 1) * b ^ k * (a - b)) * b + b ^ (k + 1) * (a - b) := by
        rw [Nat.add_mul (b ^ (k + 1)) ((k + 1) * b ^ k * (a - b)) b, Nat.pow_succ b (k + 1)]
        have hba : (k + 1) * b ^ k * (a - b) * b = (k + 1) * b ^ (k + 1) * (a - b) := by
          rw [Nat.pow_succ b k]; ac_rfl
        have hadd : (k + 2) * b ^ (k + 1) * (a - b) =
            (k + 1) * b ^ (k + 1) * (a - b) + b ^ (k + 1) * (a - b) := by
          rw [Nat.add_mul (k + 1) 1 (b ^ (k + 1)), Nat.one_mul, Nat.add_mul]
        rw [hba, hadd]; omega
      have h2 : (b ^ (k + 1) + (k + 1) * b ^ k * (a - b)) * b + b ^ (k + 1) * (a - b) ≤
          a ^ (k + 1) * b + a ^ (k + 1) * (a - b) :=
        Nat.add_le_add (Nat.mul_le_mul_right b hrec)
          (Nat.mul_le_mul_right (a - b) (Nat.pow_le_pow_left hle (k + 1)))
      have h3 : a ^ (k + 1) * b + a ^ (k + 1) * (a - b) = a ^ (k + 2) := by
        rw [← Nat.mul_add, Nat.pow_succ a (k + 1)]
        congr 1; omega
      have hfin : b ^ (k + 2) + (k + 2) * b ^ (k + 1) * (a - b) ≤ a ^ (k + 2) := by
        rw [h1, ← h3]; exact h2
      simpa using hfin

private theorem pow_lt_pow_left_r28 {a b : Nat} (hlt : a < b) :
    ∀ {n : Nat}, 1 ≤ n → a ^ n < b ^ n := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro _
    cases m with
    | zero => simpa using hlt
    | succ k =>
      have hm := ih (by omega)
      rw [Nat.pow_succ a (k + 1), Nat.pow_succ b (k + 1)]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right a (Nat.le_of_lt hm))
        (Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos (by omega)))

private theorem cycle_pow3_lt_pow2_r28 {k n : Nat}
    (hn : 1 ≤ n) (hcyc : iterT k n = n) (hS : 1 ≤ oddCount k n) :
    3 ^ oddCount k n < 2 ^ k := by
  -- 复用 Module 34 的乘积恒等式与严格大于引理
  have hprod := cycle_odd_product_identity hn hcyc
  have hlen : (orbitOddList k n).length = oddCount k n := by
    clear hprod hcyc hS hn
    induction k with
    | zero => simp [orbitOddList, oddCount]
    | succ m ih =>
      simp only [orbitOddList, oddCount, parity]
      by_cases hodd : iterT m n % 2 = 1
      · simp only [hodd, ↓reduceIte, List.length_cons]; omega
      · have h0 : iterT m n % 2 = 0 := by omega
        simp only [hodd, ↓reduceIte]; rw [h0, Nat.add_zero]; exact ih
  have hall : ∀ x ∈ orbitOddList k n, 1 ≤ x := by
    clear hprod hcyc hS hlen
    induction k with
    | zero => intro x hx; simp [orbitOddList] at hx
    | succ m ih =>
      intro x hx
      simp only [orbitOddList] at hx
      by_cases hodd : iterT m n % 2 = 1
      · simp only [hodd, ↓reduceIte, List.mem_cons] at hx
        rcases hx with rfl | hmem
        · exact iterT_pos m hn
        · exact ih x hmem
      · simp only [hodd, ↓reduceIte] at hx; exact ih x hx
  have hlt_list : ∀ l : List Nat, 1 ≤ l.length → (∀ x ∈ l, 1 ≤ x) →
      3 ^ l.length * prodList l < prodThreeMulAddOne l := by
    intro l
    induction l with
    | nil => intro h _; simp at h
    | cons x xs ih =>
      intro _ hall'
      have hx1 := hall' x (List.mem_cons_self _ _)
      simp only [List.length_cons, prodList, prodThreeMulAddOne, Nat.pow_succ]
      cases xs with
      | nil => simp [prodList, prodThreeMulAddOne]
      | cons y ys =>
        have hrec := ih (by simp) (fun z hz => hall' z (List.mem_cons_of_mem _ hz))
        have hpos_p : ∀ u : List Nat, (∀ z ∈ u, 1 ≤ z) → 0 < prodList u := by
          intro u
          induction u with
          | nil => intro _; simp [prodList]
          | cons a as iha =>
            intro ha; simp only [prodList]
            exact Nat.mul_pos (ha a (List.mem_cons_self _ _))
              (iha (fun z hz => ha z (List.mem_cons_of_mem _ hz)))
        have hpos : 0 < 3 ^ (y :: ys).length * prodList (y :: ys) :=
          Nat.mul_pos (Nat.pow_pos (by decide))
            (hpos_p (y :: ys) (fun z hz => hall' z (List.mem_cons_of_mem _ hz)))
        have hre : 3 ^ (y :: ys).length * 3 * (x * prodList (y :: ys)) =
            (3 * x) * (3 ^ (y :: ys).length * prodList (y :: ys)) := by ac_rfl
        rw [hre]
        exact Nat.lt_trans
          (Nat.mul_lt_mul_of_pos_right (by omega : 3 * x < 3 * x + 1) hpos)
          (Nat.mul_lt_mul_of_pos_left hrec (by omega))
  have hlt := hlt_list (orbitOddList k n) (by rw [hlen]; exact hS) hall
  rw [hlen, ← hprod] at hlt
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- **1b. 零 Rhin 逆 Bernoulli `qU`-对消紧排除主定理（零 Baker、零 Rhin、零穷举！）**：
    仅需 `FareyMilestone pL qL pU qU R c`，只要极小值满足 **`2 * qU * (c + R) ≤ 3 * (2 * xmin - 5)`**
    （较 `2 * c * R` 锐化达 $R / q_U$ 倍，在 Eliahou 1993 处锐化 **33 倍**！），
    立得 **`R ≤ oddCount k n ∧ pL + pU ≤ k`**！ -/
theorem simple_cycle_zero_rhin_farey_tight_bound {pL qL pU qU R c k n xmin : Nat}
    (hm : FareyMilestone pL qL pU qU R c)
    (hcyc : iterT k n = n) (hS : 1 ≤ oddCount k n)
    (hsim : ∀ i j, i < j → j < k → iterT i n ≠ iterT j n)
    (hxm : 3 ≤ xmin) (hmin : ∀ j < k, xmin ≤ iterT j n)
    (hthresh : 2 * qU * (c + R) ≤ 3 * (2 * xmin - 5)) :
    R ≤ oddCount k n ∧ pL + pU ≤ k := by
  have hk_pos : 1 ≤ k := by
    cases k with
    | zero => simp [oddCount] at hS
    | succ _ => omega
  have hn_ge : 3 ≤ n := by
    have := hmin 0 hk_pos
    simpa [iterT] using (by omega : 3 ≤ iterT 0 n)
  have hlin := (simple_cycle_eliahou_pow9_bound hcyc hS hsim hxm hmin).2
  have h3lt2 : 3 ^ oddCount k n < 2 ^ k := cycle_pow3_lt_pow2_r28 (by omega) hcyc hS
  let S := oddCount k n
  let M := 2 * xmin - 5
  have hM_pos : 1 ≤ M := by dsimp only [M]; omega
  have hqU_pos : 1 ≤ qU := hm.bracket.hqU
  have hS_ge : R ≤ S := by
    rcases Nat.lt_or_ge S R with hS_lt | hS_ok
    · exfalso
      -- Step 1: 幺模 Farey 二分 ⇒ S * pU ≤ k * qU
      have hdich := farey_upper_or_ge_sum hm.bracket hS h3lt2
      have hslope : S * pU ≤ k * qU := by
        rcases hdich with ⟨hge, _⟩ | hok
        · have := hm.hR; omega
        · exact hok
      -- Step 2: 2 * qU * S < 3 * M
      have h2qUS_lt : 2 * qU * S < 3 * M := by
        have h1 : 2 * qU * S < 2 * qU * R := Nat.mul_lt_mul_of_pos_left hS_lt (by omega)
        have h2 : 2 * qU * R ≤ 2 * qU * (c + R) := Nat.mul_le_mul_left (2 * qU) (by omega)
        dsimp only [M]; omega
      have hrem_pos : 1 ≤ 3 * M - 2 * qU * S := by omega
      -- Step 3: 3 * M * 2^k < (3 * M + 2 * S) * 3^S
      have hstep3 : 3 * M * 2 ^ k < (3 * M + 2 * S) * 3 ^ S := by
        have hL : 3 * (2 ^ k - 3 ^ S) * M = 3 * M * (2 ^ k - 3 ^ S) := by ac_rfl
        have hR : 3 ^ S * (2 * S) = 2 * S * 3 ^ S := by ac_rfl
        have hlin' : 3 * M * (2 ^ k - 3 ^ S) < 2 * S * 3 ^ S := by
          dsimp only [S, M]; rw [← hL, ← hR]; exact hlin
        rw [Nat.mul_sub_left_distrib] at hlin'
        have hle : 3 * M * 3 ^ S ≤ 3 * M * 2 ^ k :=
          Nat.mul_le_mul_left (3 * M) (Nat.le_of_lt h3lt2)
        rw [Nat.add_mul]
        omega
      -- Step 4: 两边取 qU 次幂并乘 (3*M - 2*qU*S)，用逆 Bernoulli 消去 (3*M)^qU！
      have hpow_qU := pow_lt_pow_left_r28 hstep3 hqU_pos
      rw [Nat.mul_pow (3 * M) (2 ^ k) qU, Nat.mul_pow (3 * M + 2 * S) (3 ^ S) qU] at hpow_qU
      have hmul_rem := Nat.mul_lt_mul_of_pos_right hpow_qU hrem_pos
      have hrb := reverse_bernoulli_nat qU (3 * M) (2 * S) (by
        have hq : qU * (2 * S) = 2 * qU * S := by ac_rfl
        rw [hq]; exact h2qUS_lt)
      have hrb' : (3 * M + 2 * S) ^ qU * (3 ^ S) ^ qU * (3 * M - 2 * qU * S) ≤
          (3 * M) ^ (qU + 1) * (3 ^ S) ^ qU := by
        have hL : (3 * M + 2 * S) ^ qU * (3 ^ S) ^ qU * (3 * M - 2 * qU * S) =
            (3 * M + 2 * S) ^ qU * (3 * M - 2 * qU * S) * (3 ^ S) ^ qU := by ac_rfl
        rw [hL]
        exact Nat.mul_le_mul_right _ (by
          have hq : qU * (2 * S) = 2 * qU * S := by ac_rfl
          rwa [hq] at hrb)
      have hcomb4 := Nat.lt_of_lt_of_le hmul_rem hrb'
      have hL4 : (3 * M) ^ qU * (2 ^ k) ^ qU * (3 * M - 2 * qU * S) =
          (3 * M) ^ qU * ((3 * M - 2 * qU * S) * (2 ^ k) ^ qU) := by ac_rfl
      have hR4 : (3 * M) ^ (qU + 1) * (3 ^ S) ^ qU =
          (3 * M) ^ qU * (3 * M * (3 ^ S) ^ qU) := by rw [Nat.pow_succ]; ac_rfl
      rw [hL4, hR4] at hcomb4
      have hstep5 : (3 * M - 2 * qU * S) * (2 ^ k) ^ qU < 3 * M * (3 ^ S) ^ qU :=
        Nat.lt_of_mul_lt_mul_left hcomb4
      -- Step 5: 代入 (2^pU)^S ≤ (2^k)^qU 与 (3^S)^qU = (3^qU)^S
      have h2le : (2 ^ pU) ^ S ≤ (2 ^ k) ^ qU := by
        rw [← Nat.pow_mul 2 pU S, ← Nat.pow_mul 2 k qU, Nat.mul_comm pU S]
        exact Nat.pow_le_pow_right (by decide : 0 < 2) hslope
      have h3eq : (3 ^ S) ^ qU = (3 ^ qU) ^ S := by
        rw [← Nat.pow_mul 3 S qU, ← Nat.pow_mul 3 qU S, Nat.mul_comm S qU]
      have hstep6 : (3 * M - 2 * qU * S) * (2 ^ pU) ^ S < 3 * M * (3 ^ qU) ^ S := by
        rw [← h3eq]
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ h2le) hstep5
      -- Step 6: 普通 Bernoulli：(3^qU)^S + S * (3^qU)^(S-1) * (2^pU - 3^qU) ≤ (2^pU)^S
      have hbern := pow_sub_ge_mul_bernoulli_r28 S (2 ^ pU) (3 ^ qU) (Nat.le_of_lt hm.bracket.hU)
      have hmul_b := Nat.mul_le_mul_left (3 * M - 2 * qU * S) hbern
      have hstep7 := Nat.lt_of_le_of_lt hmul_b hstep6
      have h3S_eq : (3 ^ qU) ^ S = (3 ^ qU) ^ (S - 1) * 3 ^ qU := by
        have hsp : S = (S - 1) + 1 := by omega
        conv => lhs; rw [hsp, Nat.pow_succ]
      have hL7 : (3 * M - 2 * qU * S) * ((3 ^ qU) ^ S + S * (3 ^ qU) ^ (S - 1) * (2 ^ pU - 3 ^ qU)) =
          (3 ^ qU) ^ (S - 1) * ((3 * M - 2 * qU * S) * (3 ^ qU + S * (2 ^ pU - 3 ^ qU))) := by
        rw [h3S_eq]
        have h1 : (3 ^ qU) ^ (S - 1) * 3 ^ qU + S * (3 ^ qU) ^ (S - 1) * (2 ^ pU - 3 ^ qU) =
            (3 ^ qU) ^ (S - 1) * (3 ^ qU + S * (2 ^ pU - 3 ^ qU)) := by
          rw [Nat.mul_add]; congr 1; ac_rfl
        rw [h1]; ac_rfl
      have hR7 : 3 * M * (3 ^ qU) ^ S = (3 ^ qU) ^ (S - 1) * (3 * M * 3 ^ qU) := by
        rw [h3S_eq]; ac_rfl
      rw [hL7, hR7] at hstep7
      have hstep8 : (3 * M - 2 * qU * S) * (3 ^ qU + S * (2 ^ pU - 3 ^ qU)) < 3 * M * 3 ^ qU :=
        Nat.lt_of_mul_lt_mul_left hstep7
      -- Step 7: 展开消去 3*M*3^qU 与 S > 0，得 (3*M - 2*qU*S)*(2^pU - 3^qU) < 2*qU*3^qU
      rw [Nat.mul_add] at hstep8
      have hsub_id : (3 * M - 2 * qU * S) * 3 ^ qU + 2 * qU * S * 3 ^ qU = 3 * M * 3 ^ qU := by
        rw [← Nat.add_mul]; congr 1; omega
      have hstep9 : S * ((3 * M - 2 * qU * S) * (2 ^ pU - 3 ^ qU)) < S * (2 * qU * 3 ^ qU) := by
        have hL9 : (3 * M - 2 * qU * S) * (S * (2 ^ pU - 3 ^ qU)) =
            S * ((3 * M - 2 * qU * S) * (2 ^ pU - 3 ^ qU)) := by ac_rfl
        have hR9 : 2 * qU * S * 3 ^ qU = S * (2 * qU * 3 ^ qU) := by ac_rfl
        omega
      have hstep10 : (3 * M - 2 * qU * S) * (2 ^ pU - 3 ^ qU) < 2 * qU * 3 ^ qU :=
        Nat.lt_of_mul_lt_mul_left hstep9
      -- Step 8: 代入 3^qU ≤ c * (2^pU - 3^qU) 消去 (2^pU - 3^qU) > 0！
      have hdiff_m : 3 ^ qU ≤ c * (2 ^ pU - 3 ^ qU) := by
        have hmarg := hm.hmargin
        rw [Nat.add_mul, Nat.one_mul] at hmarg
        rw [Nat.mul_sub_left_distrib]
        omega
      have h2qU_le : 2 * qU * 3 ^ qU ≤ (2 * qU * c) * (2 ^ pU - 3 ^ qU) := by
        have hm1 := Nat.mul_le_mul_left (2 * qU) hdiff_m
        have hR : 2 * qU * (c * (2 ^ pU - 3 ^ qU)) = (2 * qU * c) * (2 ^ pU - 3 ^ qU) := by ac_rfl
        rwa [hR] at hm1
      have hstep11 : (3 * M - 2 * qU * S) * (2 ^ pU - 3 ^ qU) <
          (2 * qU * c) * (2 ^ pU - 3 ^ qU) := Nat.lt_of_lt_of_le hstep10 h2qU_le
      have hstep12 : 3 * M - 2 * qU * S < 2 * qU * c := Nat.lt_of_mul_lt_mul_right hstep11
      have hfinal : 2 * qU * (c + R) = 2 * qU * c + 2 * qU * R := Nat.mul_add _ _ _
      have hSR : 2 * qU * S < 2 * qU * R := Nat.mul_lt_mul_of_pos_left hS_lt (by omega)
      dsimp only [M] at hstep12 h2qUS_lt
      omega
    · exact hS_ok
  exact ⟨hS_ge, farey_oddCount_ge_implies_k_ge hm.bracket hm.hltTwo (by rw [hm.hR]; exact hS_ge) h3lt2⟩

/-! ## 第二节：纯 80 位有理区间认证引擎（`D = 10^24`，零 `native_decide`！）与三大历史级里程碑 -/

private theorem p23_mul {p1 q1 p2 q2 p3 q3 D lo1 hi1 lo2 hi2 lo3 hi3 : Nat}
    (hD : 0 < D) (hp : p1 + p2 = p3) (hq : q1 + q2 = q3)
    (h1 : Pow23Bracket p1 q1 D lo1 hi1) (h2 : Pow23Bracket p2 q2 D lo2 hi2)
    (hlo : D * lo3 ≤ lo1 * lo2) (hhi : hi1 * hi2 ≤ D * hi3) :
    Pow23Bracket p3 q3 D lo3 hi3 := by
  subst hp; subst hq
  constructor
  · have hm := Nat.mul_le_mul h1.hlo h2.hlo
    have hlo' := Nat.mul_le_mul_right (3 ^ (q1 + q2)) hlo
    have hL : D * lo3 * 3 ^ (q1 + q2) = D * (lo3 * 3 ^ (q1 + q2)) := by ac_rfl
    have hM : lo1 * lo2 * 3 ^ (q1 + q2) = (lo1 * 3 ^ q1) * (lo2 * 3 ^ q2) := by
      rw [Nat.pow_add 3 q1 q2]; ac_rfl
    have hR : (D * 2 ^ p1) * (D * 2 ^ p2) = D * (D * 2 ^ (p1 + p2)) := by
      rw [Nat.pow_add 2 p1 p2]; ac_rfl
    rw [hL, hM] at hlo'
    rw [hR] at hm
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans hlo' hm) hD
  · have hm := Nat.mul_le_mul h1.hhi h2.hhi
    have hhi' := Nat.mul_le_mul_right (3 ^ (q1 + q2)) hhi
    have hL : (D * 2 ^ p1) * (D * 2 ^ p2) = D * (D * 2 ^ (p1 + p2)) := by
      rw [Nat.pow_add 2 p1 p2]; ac_rfl
    have hM : (hi1 * 3 ^ q1) * (hi2 * 3 ^ q2) = hi1 * hi2 * 3 ^ (q1 + q2) := by
      rw [Nat.pow_add 3 q1 q2]; ac_rfl
    have hR : D * hi3 * 3 ^ (q1 + q2) = D * (hi3 * 3 ^ (q1 + q2)) := by ac_rfl
    rw [hL, hM] at hm
    rw [hR] at hhi'
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans hm hhi') hD

private theorem p23_lt_one {p q D lo hi : Nat}
    (hb : Pow23Bracket p q D lo hi) (hhi : hi < D) : 2 ^ p < 3 ^ q := by
  have h1 := Nat.mul_lt_mul_of_pos_right hhi (Nat.pow_pos (a := 3) (n := q) (by decide))
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hb.hhi h1)

private theorem p23_gt_one {p q D lo hi : Nat}
    (hb : Pow23Bracket p q D lo hi) (hlo : D < lo) : 3 ^ q < 2 ^ p := by
  have h1 := Nat.mul_lt_mul_of_pos_right hlo (Nat.pow_pos (a := 3) (n := q) (by decide))
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le h1 hb.hlo)

private theorem p23_lt_two {p q D lo hi : Nat}
    (hb : Pow23Bracket p q D lo hi) (hhi : hi < 2 * D) : 2 ^ p < 2 * 3 ^ q := by
  have h1 := Nat.mul_lt_mul_of_pos_right hhi (Nat.pow_pos (a := 3) (n := q) (by decide))
  have h2 : (2 * D) * 3 ^ q = D * (2 * 3 ^ q) := by ac_rfl
  rw [h2] at h1
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hb.hhi h1)

private theorem p23_cold_margin {p q D lo hi c : Nat}
    (hD : 0 < D) (hb : Pow23Bracket p q D lo hi) (hm : (c + 1) * D ≤ c * lo) :
    (c + 1) * 3 ^ q ≤ c * 2 ^ p := by
  have h1 : D * ((c + 1) * 3 ^ q) ≤ c * (lo * 3 ^ q) := by
    have hL : D * ((c + 1) * 3 ^ q) = (c + 1) * D * 3 ^ q := by ac_rfl
    have hR : c * (lo * 3 ^ q) = c * lo * 3 ^ q := by ac_rfl
    rw [hL, hR]
    exact Nat.mul_le_mul_right (3 ^ q) hm
  have h2 : c * (lo * 3 ^ q) ≤ D * (c * 2 ^ p) := by
    have hR : D * (c * 2 ^ p) = c * (D * 2 ^ p) := by ac_rfl
    rw [hR]
    exact Nat.mul_le_mul_left c hb.hlo
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans h1 h2) hD

private theorem repeat_U_eq_r28 {pL qL pU qU t pU' qU' R' : Nat}
    (hfb : FareyBracket pL qL pU qU) (hbest : IsBestUpperUpTo pU qU (qL + qU))
    (hp : pU + t * pL = pU') (hq : qU + t * qL = qU') (hR : qL + qU' = R')
    (hend : 3 ^ qU' < 2 ^ pU') :
    FareyBracket pL qL pU' qU' ∧ IsBestUpperUpTo pU' qU' R' := by
  subst hp; subst hq; subst hR
  exact farey_tower_repeat_U t hfb hbest hend

private theorem repeat_L_eq_r28 {pL qL pU qU t pL' qL' R' : Nat}
    (hfb : FareyBracket pL qL pU qU) (hbest : IsBestUpperUpTo pU qU (qL + qU))
    (hp : pL + t * pU = pL') (hq : qL + t * qU = qL') (hR : qL' + qU = R')
    (hend : 2 ^ pL' < 3 ^ qL') :
    FareyBracket pL' qL' pU qU ∧ IsBestUpperUpTo pU qU R' := by
  subst hp; subst hq; subst hR
  exact farey_tower_repeat_L t hfb hbest hend

private theorem advance_milestone_r28
    {pL qL pU qU R c tU tL pU' qU' pL' qL' R' c' D loU hiU loL hiL : Nat}
    (hm : FareyMilestone pL qL pU qU R c)
    (hD : 0 < D)
    (hpU : pU + tU * pL = pU') (hqU : qU + tU * qL = qU')
    (hpL : pL + tL * pU' = pL') (hqL : qL + tL * qU' = qL')
    (hR' : qL' + qU' = R')
    (hbU : Pow23Bracket pU' qU' D loU hiU)
    (hbL : Pow23Bracket pL' qL' D loL hiL)
    (hUgt : D < loU) (hLlt : hiL < D)
    (hcm : (c' + 1) * D ≤ c' * loU) (hlt2 : hiU < 2 * D) :
    FareyMilestone pL' qL' pU' qU' R' c' := by
  have hbest0 : IsBestUpperUpTo pU qU (qL + qU) := by rw [hm.hR]; exact hm.best
  have hU : 3 ^ qU' < 2 ^ pU' := p23_gt_one hbU hUgt
  have sU := repeat_U_eq_r28 (t := tU) hm.bracket hbest0 hpU hqU rfl hU
  have hL : 2 ^ pL' < 3 ^ qL' := p23_lt_one hbL hLlt
  have sL := repeat_L_eq_r28 (t := tL) sU.1 sU.2 hpL hqL hR' hL
  exact ⟨sL.1, sL.2, hR', p23_cold_margin hD hbU hcm, p23_lt_two hbU hlt2⟩

-- 80 位精度分母 D24 = 10^24（仅由 20 位精确种子 2^19, 3^12, 2^8, 3^5 出发！）
private abbrev D24 : Nat := 1000000000000000000000000

private theorem b24_19_12 : Pow23Bracket 19 12 D24 986540368545144239906217 986540368545144239906218 := ⟨by decide, by decide⟩
private theorem b24_8_5 : Pow23Bracket 8 5 D24 1053497942386831275720164 1053497942386831275720165 := ⟨by decide, by decide⟩
private theorem b24_38_24 : Pow23Bracket 38 24 D24 973261898769189022397501 973261898769189022397504 := p23_mul (by decide) rfl rfl b24_19_12 b24_19_12 (by decide) (by decide)
private theorem b24_57_36 : Pow23Bracket 57 36 D24 960162152302702603251801 960162152302702603251806 := p23_mul (by decide) rfl rfl b24_38_24 b24_19_12 (by decide) (by decide)
private theorem b24_65_41 : Pow23Bracket 65 41 D24 1011528851808608503837287 1011528851808608503837294 := p23_mul (by decide) rfl rfl b24_57_36 b24_8_5 (by decide) (by decide)
private theorem b24_84_53 : Pow23Bracket 84 53 D24 997914046257311226005978 997914046257311226005987 := p23_mul (by decide) rfl rfl b24_65_41 b24_19_12 (by decide) (by decide)
private theorem b24_168_106 : Pow23Bracket 168 106 D24 995832443717639089315900 995832443717639089315919 := p23_mul (by decide) rfl rfl b24_84_53 b24_84_53 (by decide) (by decide)
private theorem b24_336_212 : Pow23Bracket 336 212 D24 991682255960644824526501 991682255960644824526540 := p23_mul (by decide) rfl rfl b24_168_106 b24_168_106 (by decide) (by decide)
private theorem b24_420_265 : Pow23Bracket 420 265 D24 989613652647265670701808 989613652647265670701857 := p23_mul (by decide) rfl rfl b24_336_212 b24_84_53 (by decide) (by decide)
private theorem b24_485_306 : Pow23Bracket 485 306 D24 1001022761796411767220802 1001022761796411767220859 := p23_mul (by decide) rfl rfl b24_420_265 b24_65_41 (by decide) (by decide)
private theorem b24_970_612 : Pow23Bracket 970 612 D24 1002046569634515733866784 1002046569634515733866899 := p23_mul (by decide) rfl rfl b24_485_306 b24_485_306 (by decide) (by decide)
private theorem b24_1054_665 : Pow23Bracket 1054 665 D24 999956346842238168581403 999956346842238168581528 := p23_mul (by decide) rfl rfl b24_970_612 b24_84_53 (by decide) (by decide)
private theorem b24_2108_1330 : Pow23Bracket 2108 1330 D24 999912695590074519742148 999912695590074519742399 := p23_mul (by decide) rfl rfl b24_1054_665 b24_1054_665 (by decide) (by decide)
private theorem b24_4216_2660 : Pow23Bracket 4216 2660 D24 999825398802209031920591 999825398802209031921094 := p23_mul (by decide) rfl rfl b24_2108_1330 b24_2108_1330 (by decide) (by decide)
private theorem b24_8432_5320 : Pow23Bracket 8432 5320 D24 999650828089996333881938 999650828089996333882945 := p23_mul (by decide) rfl rfl b24_4216_2660 b24_4216_2660 (by decide) (by decide)
private theorem b24_16864_10640 : Pow23Bracket 16864 10640 D24 999301778101015403372186 999301778101015403374201 := p23_mul (by decide) rfl rfl b24_8432_5320 b24_8432_5320 (by decide) (by decide)
private theorem b24_21080_13300 : Pow23Bracket 21080 13300 D24 999127298813604321887667 999127298813604321890185 := p23_mul (by decide) rfl rfl b24_16864_10640 b24_4216_2660 (by decide) (by decide)
private theorem b24_23188_14630 : Pow23Bracket 23188 14630 D24 999040070594340961171051 999040070594340961173821 := p23_mul (by decide) rfl rfl b24_21080_13300 b24_2108_1330 (by decide) (by decide)
private theorem b24_24242_15295 : Pow23Bracket 24242 15295 D24 998996459340528915207545 998996459340528915210441 := p23_mul (by decide) rfl rfl b24_23188_14630 b24_1054_665 (by decide) (by decide)
private theorem b24_24727_15601 : Pow23Bracket 24727 15601 D24 1000018194753893029532106 1000018194753893029535063 := p23_mul (by decide) rfl rfl b24_24242_15295 b24_485_306 (by decide) (by decide)
private theorem b24_49454_31202 : Pow23Bracket 49454 31202 D24 1000036389838835128292125 1000036389838835128298040 := p23_mul (by decide) rfl rfl b24_24727_15601 b24_24727_15601 (by decide) (by decide)
private theorem b24_50508_31867 : Pow23Bracket 50508 31867 D24 999992735092541921276053 999992735092541921282093 := p23_mul (by decide) rfl rfl b24_49454_31202 b24_1054_665 (by decide) (by decide)
private theorem b24_101016_63734 : Pow23Bracket 101016 63734 D24 999985470237862722926553 999985470237862722938634 := p23_mul (by decide) rfl rfl b24_50508_31867 b24_50508_31867 (by decide) (by decide)
private theorem b24_125743_79335 : Pow23Bracket 125743 79335 D24 1000003664727390306246643 1000003664727390306261683 := p23_mul (by decide) rfl rfl b24_101016_63734 b24_24727_15601 (by decide) (by decide)
private theorem b24_176251_111202 : Pow23Bracket 176251 111202 D24 999996399793308322173034 999996399793308322194115 := p23_mul (by decide) rfl rfl b24_50508_31867 b24_125743_79335 (by decide) (by decide)
private theorem b24_301994_190537 : Pow23Bracket 301994 190537 D24 1000000064507504852345921 1000000064507504852382043 := p23_mul (by decide) rfl rfl b24_125743_79335 b24_176251_111202 (by decide) (by decide)
private theorem b24_603988_381074 : Pow23Bracket 603988 381074 D24 1000000129015013865910024 1000000129015013865982269 := p23_mul (by decide) rfl rfl b24_301994_190537 b24_301994_190537 (by decide) (by decide)
private theorem b24_1207976_762148 : Pow23Bracket 1207976 762148 D24 1000000258030044376693850 1000000258030044376838341 := p23_mul (by decide) rfl rfl b24_603988_381074 b24_603988_381074 (by decide) (by decide)
private theorem b24_2415952_1524296 : Pow23Bracket 2415952 1524296 D24 1000000516060155332891501 1000000516060155333180484 := p23_mul (by decide) rfl rfl b24_1207976_762148 b24_1207976_762148 (by decide) (by decide)
private theorem b24_4831904_3048592 : Pow23Bracket 4831904 3048592 D24 1000001032120576983866924 1000001032120576984444891 := p23_mul (by decide) rfl rfl b24_2415952_1524296 b24_2415952_1524296 (by decide) (by decide)
private theorem b24_9663808_6097184 : Pow23Bracket 9663808 6097184 D24 1000002064242219240619281 1000002064242219241775217 := p23_mul (by decide) rfl rfl b24_4831904_3048592 b24_4831904_3048592 (by decide) (by decide)
private theorem b24_14495712_9145776 : Pow23Bracket 14495712 9145776 D24 1000003096364926771356562 1000003096364926773090468 := p23_mul (by decide) rfl rfl b24_9663808_6097184 b24_4831904_3048592 (by decide) (by decide)
private theorem b24_15703688_9907924 : Pow23Bracket 15703688 9907924 D24 1000003354395770103229873 1000003354395770105108272 := p23_mul (by decide) rfl rfl b24_14495712_9145776 b24_1207976_762148 (by decide) (by decide)
private theorem b24_16307676_10288998 : Pow23Bracket 16307676 10288998 D24 1000003483411216736556688 1000003483411216738507334 := p23_mul (by decide) rfl rfl b24_15703688_9907924 b24_603988_381074 (by decide) (by decide)
private theorem b24_16609670_10479535 : Pow23Bracket 16609670 10479535 D24 1000003547918946295068575 1000003547918946297055344 := p23_mul (by decide) rfl rfl b24_16307676_10288998 b24_301994_190537 (by decide) (by decide)
private theorem b24_16785921_10590737 : Pow23Bracket 16785921 10590737 D24 999999947699481375709626 999999947699481377717470 := p23_mul (by decide) rfl rfl b24_16609670_10479535 b24_176251_111202 (by decide) (by decide)
private theorem b24_17087915_10781274 : Pow23Bracket 17087915 10781274 D24 1000000012206982854279588 1000000012206982856323555 := p23_mul (by decide) rfl rfl b24_301994_190537 b24_16785921_10590737 (by decide) (by decide)
private theorem b24_34175830_21562548 : Pow23Bracket 34175830 21562548 D24 1000000024413965857569606 1000000024413965861657541 := p23_mul (by decide) rfl rfl b24_17087915_10781274 b24_17087915_10781274 (by decide) (by decide)
private theorem b24_68351660_43125096 : Pow23Bracket 68351660 43125096 D24 1000000048827932311180940 1000000048827932319356812 := p23_mul (by decide) rfl rfl b24_34175830_21562548 b24_34175830_21562548 (by decide) (by decide)
private theorem b24_85137581_53715833 : Pow23Bracket 85137581 53715833 D24 999999996527411133164382 999999996527411143348099 := p23_mul (by decide) rfl rfl b24_16785921_10590737 b24_68351660_43125096 (by decide) (by decide)
private theorem b24_170275162_107431666 : Pow23Bracket 170275162 107431666 D24 999999993054822278387637 999999993054822298755072 := p23_mul (by decide) rfl rfl b24_85137581_53715833 b24_85137581_53715833 (by decide) (by decide)
private theorem b24_255412743_161147499 : Pow23Bracket 255412743 161147499 D24 999999989582233435669765 999999989582233466220918 := p23_mul (by decide) rfl rfl b24_170275162_107431666 b24_85137581_53715833 (by decide) (by decide)
private theorem b24_272500658_171928773 : Pow23Bracket 272500658 171928773 D24 1000000001789216162779855 1000000001789216195374976 := p23_mul (by decide) rfl rfl b24_17087915_10781274 b24_255412743_161147499 (by decide) (by decide)
private theorem b24_357638239_225644606 : Pow23Bracket 357638239 225644606 D24 999999998316627289731024 999999998316627332509863 := p23_mul (by decide) rfl rfl b24_85137581_53715833 b24_272500658_171928773 (by decide) (by decide)
private theorem b24_630138897_397573379 : Pow23Bracket 630138897 397573379 D24 1000000000105843449498961 1000000000105843524872922 := p23_mul (by decide) rfl rfl b24_272500658_171928773 b24_357638239_225644606 (by decide) (by decide)

private theorem farey_milestone_190537 :
    FareyMilestone 176251 111202 125743 79335 190537 272872 :=
  advance_milestone_r28 (tU := 2) (tL := 1) farey_milestone_47468 (by decide)
    rfl rfl rfl rfl rfl b24_125743_79335 b24_176251_111202
    (by decide) (by decide) (by decide) (by decide)

/-- **2a. Eliahou (1993) 精确 Farey 里程碑（`R = 10,781,274, k ≥ 17,087,915`）**：
    `L = (16785921, 10590737), U = (301994, 190537), c = 15502073`，
    一次性无枚举覆盖全部 `1 ≤ r ≤ 10,781,273`！ -/
theorem farey_milestone_10781274 :
    FareyMilestone 16785921 10590737 301994 190537 10781274 15502073 :=
  advance_milestone_r28 (tU := 1) (tL := 55) farey_milestone_190537 (by decide)
    rfl rfl rfl rfl rfl b24_301994_190537 b24_16785921_10590737
    (by decide) (by decide) (by decide) (by decide)

/-- **2b. 亿步级 Farey 里程碑（`R = 64,497,107, k ≥ 102,225,496`）**： -/
theorem farey_milestone_64497107 :
    FareyMilestone 85137581 53715833 17087915 10781274 64497107 81920325 :=
  advance_milestone_r28 (tU := 1) (tL := 4) farey_milestone_10781274 (by decide)
    rfl rfl rfl rfl rfl b24_17087915_10781274 b24_85137581_53715833
    (by decide) (by decide) (by decide) (by decide)

private theorem farey_milestone_397573379 :
    FareyMilestone 357638239 225644606 272500658 171928773 397573379 558903961 :=
  advance_milestone_r28 (tU := 3) (tL := 1) farey_milestone_64497107 (by decide)
    rfl rfl rfl rfl rfl b24_272500658_171928773 b24_357638239_225644606
    (by decide) (by decide) (by decide) (by decide)

/-- **2c. 近十亿步级 Farey 里程碑（`R = 623,217,985, k ≥ 987,777,136`）**：
    `L = (357638239, 225644606), U = (630138897, 397573379), c = 9447915811`，
    一次性无枚举覆盖全部 `1 ≤ r ≤ 623,217,984`（零 `native_decide`！）！ -/
theorem farey_milestone_623217985 :
    FareyMilestone 357638239 225644606 630138897 397573379 623217985 9447915811 :=
  advance_milestone_r28 (tU := 1) (tL := 0) farey_milestone_397573379 (by decide)
    rfl rfl rfl rfl rfl b24_630138897_397573379 b24_357638239_225644606
    (by decide) (by decide) (by decide) (by decide)

/-! ## 第三节：四大无条件零 Rhin 旗舰排除定理与 `b.r ≤ 623,217,984` 2,225 万倍坍缩 -/

/-- **3a. 里程碑 3 逆 Bernoulli 锐化（门槛由 `940M` 压低至 `556M < 2^30`！）**： -/
theorem simple_cycle_zero_rhin_S_ge_47468_tight {k n xmin : Nat}
    (hcyc : iterT k n = n) (hS : 1 ≤ oddCount k n)
    (hsim : ∀ i j, i < j → j < k → iterT i n ≠ iterT j n)
    (hxm : 556000000 ≤ xmin) (hmin : ∀ j < k, xmin ≤ iterT j n) :
    47468 ≤ oddCount k n ∧ 75235 ≤ k :=
  simple_cycle_zero_rhin_farey_tight_bound farey_milestone_47468
    hcyc hS hsim (by omega) hmin (by omega)

/-- **3b. 旗舰定理 1（Eliahou 1993 经典里程碑纯 `Nat` 无条件形式化！）**：
    任意极小值 `≥ 1,670,000,000,000`（`< 2^41`）的简单非平凡 Collatz 循环，
    **零 Rhin、零 Baker、零实数、零穷举**，必含 **`10,781,274 ≤ S ∧ 17,087,915 ≤ k`**！ -/
theorem eliahou_1993_zero_rhin_17M_bound {k n xmin : Nat}
    (hcyc : iterT k n = n) (hS : 1 ≤ oddCount k n)
    (hsim : ∀ i j, i < j → j < k → iterT i n ≠ iterT j n)
    (hxm : 1670000000000 ≤ xmin) (hmin : ∀ j < k, xmin ≤ iterT j n) :
    10781274 ≤ oddCount k n ∧ 17087915 ≤ k :=
  simple_cycle_zero_rhin_farey_tight_bound farey_milestone_10781274
    hcyc hS hsim (by omega) hmin (by omega)

/-- **3c. 旗舰定理 2（亿步零 Rhin 排除定理）**：
    任意极小值 `≥ 527,000,000,000,000`（`< 2^49`）的简单非平凡循环必含 **`64,497,107 ≤ S ∧ 102,225,496 ≤ k`**！ -/
theorem simple_cycle_zero_rhin_102M_bound {k n xmin : Nat}
    (hcyc : iterT k n = n) (hS : 1 ≤ oddCount k n)
    (hsim : ∀ i j, i < j → j < k → iterT i n ≠ iterT j n)
    (hxm : 527000000000000 ≤ xmin) (hmin : ∀ j < k, xmin ≤ iterT j n) :
    64497107 ≤ oddCount k n ∧ 102225496 ≤ k :=
  simple_cycle_zero_rhin_farey_tight_bound farey_milestone_64497107
    hcyc hS hsim (by omega) hmin (by omega)

/-- **3d. 旗舰定理 3（近十亿步零 Rhin 排除定理！）**：
    任意极小值 `≥ 1,340,000,000,000,000,000`（`< 2^61`，仍比 Barina `2^68` 门槛低 128 倍！）的简单非平凡循环，
    **零 Rhin、零 Baker、零实数、零穷举**，必含 **`623,217,985 ≤ S ∧ 987,777,136 ≤ k`**！ -/
theorem simple_cycle_zero_rhin_987M_bound {k n xmin : Nat}
    (hcyc : iterT k n = n) (hS : 1 ≤ oddCount k n)
    (hsim : ∀ i j, i < j → j < k → iterT i n ≠ iterT j n)
    (hxm : 1340000000000000000 ≤ xmin) (hmin : ∀ j < k, xmin ≤ iterT j n) :
    623217985 ≤ oddCount k n ∧ 987777136 ≤ k :=
  simple_cycle_zero_rhin_farey_tight_bound farey_milestone_623217985
    hcyc hS hsim (by omega) hmin (by omega)

/-- **3e. 旗舰定理 4（`b.r ≤ 10,781,273` 循环坍缩 — 较 Round 26 `b.r ≤ 28` 拓宽 385,045 倍！）**： -/
theorem bounded_r10781273_cycle_collapse_of_log23 {A C₁ : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) :
    ∃ L₀ C_pow : Nat, 1 ≤ C_pow ∧
      ∀ (b0 : Block) (bs : List Block),
        (∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
        ValidChain (b0 :: bs) b0.r b0.u →
        (∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b) →
        (∀ b ∈ b0 :: bs, b.r ≤ 10781273) →
        L₀ ≤ len2 (blockX b0) →
        blockX b0 ≤ C_pow * (expSumR (b0 :: bs)) ^ (2 * A + 1) ∧
          25 * len2 (blockX b0) ≤ (17 * (2 * A + 1) + 25) * expansiveBlockCount (b0 :: bs) := by
  rcases farey_bounded_r_cycle_collapse_of_log23 hlog (by decide) farey_milestone_10781274 with
    ⟨L₀, C_pow, hC1, hbound⟩
  exact ⟨L₀, C_pow, hC1, fun b0 bs hpos hcyc hmin hr hL =>
    hbound b0 bs hpos hcyc hmin (fun b hb => by have := hr b hb; omega) hL⟩

/-- **3f. 旗舰定理 5（`b.r ≤ 623,217,984` 循环坍缩 — 较 Round 26 `b.r ≤ 28` 拓宽 22,257,785 倍！）**：
    对一切单块连续 `1`-位游程 `b.r ≤ 623,217,984` 的高位长非平凡循环（零冷度假设！），
    在显式 Rhin 1987 (`Log23IrrationalityMeasure A C₁`, $A=14, C_1=458$) 下同步锁定：
    - `expSumR` 指数坍缩 **8.2 倍**（`239 → 29`）；
    - 扩张峰值下界锐化 **7.9 倍**（`L / 163.52 → L / 20.72`）！ -/
theorem bounded_r623217984_cycle_collapse_of_log23 {A C₁ : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) :
    ∃ L₀ C_pow : Nat, 1 ≤ C_pow ∧
      ∀ (b0 : Block) (bs : List Block),
        (∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
        ValidChain (b0 :: bs) b0.r b0.u →
        (∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b) →
        (∀ b ∈ b0 :: bs, b.r ≤ 623217984) →
        L₀ ≤ len2 (blockX b0) →
        blockX b0 ≤ C_pow * (expSumR (b0 :: bs)) ^ (2 * A + 1) ∧
          25 * len2 (blockX b0) ≤ (17 * (2 * A + 1) + 25) * expansiveBlockCount (b0 :: bs) := by
  rcases farey_bounded_r_cycle_collapse_of_log23 hlog (by decide) farey_milestone_623217985 with
    ⟨L₀, C_pow, hC1, hbound⟩
  exact ⟨L₀, C_pow, hC1, fun b0 bs hpos hcyc hmin hr hL =>
    hbound b0 bs hpos hcyc hmin (fun b hb => by have := hr b hb; omega) hL⟩

/-! ## 第四节：P3 — Stewart (1980) 风格显式顶隙双进制排斥定理（显式 Rhin 1987 参数） -/

/-- **4a. 显式顶隙双进制排斥定理**：
    在 Rhin 1987 有效条件 `Log23IrrationalityMeasure A C₁`（可取 $A = 14, C_1 = 458$）下，
    对一切满足 `4 ≤ x` 且最高二进制位幂高于最高三进制位幂（`3 ^ (len3 x - 1) < 2 ^ (len2 x - 1)`）的正整数 `x`，
    其到 `3 ^ (len3 x - 1)` 的顶部三进制零隙必满足显式排斥下界：
      `3 ^ (len3 x - 1) ≤ C₁ * (len2 x - 1) ^ A * (x - 3 ^ (len3 x - 1))`！ -/
theorem stewart_top_base3_gap_repulsion_of_log23 {A C₁ x : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) (hx4 : 4 ≤ x)
    (hlt : 3 ^ (len3 x - 1) < 2 ^ (len2 x - 1)) :
    3 ^ (len3 x - 1) ≤ C₁ * (len2 x - 1) ^ A * (x - 3 ^ (len3 x - 1)) := by
  have hb2 := pow2_len2_bounds (by omega : 1 ≤ x)
  have hb3 := pow3_len3_bounds (by omega : 1 ≤ x)
  have hL2_ge3 : 3 ≤ len2 x := by
    rcases Nat.lt_or_ge (len2 x) 3 with hlt2 | hok
    · exfalso
      have hp : 2 ^ len2 x ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have h2x := hb2.2.2
      omega
    · exact hok
  have hL3_ge2 : 2 ≤ len3 x := by
    rcases Nat.lt_or_ge (len3 x) 2 with hlt3 | hok
    · exfalso
      have hp : 3 ^ len3 x ≤ 3 ^ 1 := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
      have h3x := hb3.2.2
      omega
    · exact hok
  have hrhin := hlog.2 (len2 x - 1) (len3 x - 1) (by omega) (by omega) hlt
  have hdiff_le : 2 ^ (len2 x - 1) - 3 ^ (len3 x - 1) ≤ x - 3 ^ (len3 x - 1) := by
    have h2le := hb2.2.1
    omega
  exact Nat.le_trans hrhin (Nat.mul_le_mul_left _ hdiff_le)

end CollatzResearch
