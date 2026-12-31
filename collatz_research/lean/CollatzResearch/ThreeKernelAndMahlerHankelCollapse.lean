import CollatzResearch.CyclotomicOperatorAndTwoKernelCollapse
import CollatzResearch.DualCharSeries
import CollatzResearch.DualCharEventuallyPeriodicCollapse
import CollatzResearch.CartierMahler

/-!
# Stage 5 Track S5-A: Non-Exhaustive `3`-Kernel Collapse, `𝔽₂`-Hankel Rank, & Mahler Recurrences

Pure `Init` Lean 4.14.0 formalization (zero Mathlib, zero `sorryAx`, zero custom axioms,
zero `native_decide`, zero `{1..2^{K+1}-1}` brute-force enumeration) of:
1. **`S5-A1.1`** (`coupled_threeAdicAP_const_collapse`, `tminus_threeAdicAP_const_collapse`,
   `tminus_G5_no_constant_threeAdicAP`):
   Arbitrary-depth `3`-adic AP constancy collapse (`g(3^a t + b) = c` for `t ≥ N₀`) for both
   `3n+1` and `3n-1`, plus explicit proof that the `3n-1` transcendental witness `G_5`
   admits zero constant `3`-adic APs at any depth `a`.
2. **`S5-A1.2`** (`coupled_threeAdic_absorbing_twoKernel_collapse`,
   `tminus_G5_no_threeAdic_absorbing_twoKernel`):
   Arbitrary-depth `2`-kernel branch with a `3`-adic absorbing state (`2^a (3^c s + r) + b`)
   collapses globally via `iterT_affine_step` + `S5-A1.1`; `G_5` has no such branch.
3. **`S5-A1.3`** (`finite_threeKernel_closure_under_twoKernel`,
   `coupled_depth1_threeKernel_collapse`, `coupled_depth2_threeKernel_collapse`):
   Exact 4-branch closure of the `3`-kernel under `n ↦ 2n` and `n ↦ 2n + 1`, arbitrary-depth `K`
   finite `3`-kernel implies finite `2`-kernel of depth `(3^{K+1}-1)/2`, and non-exhaustive
   `T`-DAG + `Nat.strongRecOn` collapse for depths `K = 1` and `K = 2`.
4. **`S5-A2.1`** (`xorFin`, `HasFiniteHankelRank2`, `fps2_finite_hankel_rank_collapse`):
   Any `FPS2.CollatzEq` solution with finite `𝔽₂`-Hankel rank (`g(n+d) = ∑ c_j g(n+j)`)
   collapses globally via `2^d`-state Pigeonhole + `FPS2.collatzEq_eventuallyPeriodic_const`.
5. **`S5-A2.2`** (`pow2_pow3_interval_overlap`, `coupled_order1_mahler_1_plus_z_collapse`):
   Order-1 Mahler recurrence `g(2m+1) = g(m)` (`m ≥ N₀`, arbitrary `deg Q`) collapses
   globally with zero enumeration via multiplicative `2^k / 3^l` interval overlap.
6. **`S5-A2.3`** (`fps2_additive_23_mahler_collapse`, `fps3_additive_23_mahler_collapse`,
   `fps2_missing_residue_3mahler_collapse`, `fps3_missing_residue_3mahler_collapse`):
   Additive `(2, 3)`-Mahler `G(z) + G(z^2) + G(z^3) = Q(z)` (`deg Q < N₀`) and arbitrary-depth
   missing-residue `3`-Mahler `G(z) = R(z) G(z^{3^a}) + Q(z)` collapse in `FPS2` and `FPS3`
   (both `CollatzDiffEq` and `TMinusDiffEq`).
-/

namespace CollatzResearch

/-! ## Definitions (`S5-A1` & `S5-A2`) -/

/-- `g` is eventually constant on some `3`-adic arithmetic progression `3^a * t + b` (`t ≥ N₀`). -/
def HasConstantThreeAdicAP {α : Type _} (g : Nat → α) : Prop :=
  ∃ (a b N₀ : Nat) (c : α), ∀ t : Nat, N₀ ≤ t → g (3 ^ a * t + b) = c

/-- Constant `3`-kernel branch: `b < 3^a` and `g (3^a * t + b) = c` for `t ≥ N₀`. -/
def HasConstantThreeKernelBranch {α : Type _} (g : Nat → α) : Prop :=
  ∃ (a b N₀ : Nat) (c : α), b < 3 ^ a ∧ ∀ t : Nat, N₀ ≤ t → g (3 ^ a * t + b) = c

/-- `g` has finite `3`-kernel depth `≤ K`: every branch `(a, b)` (`b < 3^a`) equals
    some branch `(a', b')` with `a' ≤ K`, `b' < 3^{a'}` on all `n ≥ 1`. -/
def HasFiniteThreeKernelDepth {α : Type _} (K : Nat) (g : Nat → α) : Prop :=
  ∀ a b : Nat, b < 3 ^ a →
    ∃ a' b' : Nat, a' ≤ K ∧ b' < 3 ^ a' ∧
      ∀ n : Nat, 1 ≤ n → g (3 ^ a * n + b) = g (3 ^ a' * n + b')

/-- Arbitrary-depth `2`-kernel branch with a `3`-adic absorbing state (`2^a (3^c s + r) + b` constant). -/
def HasThreeAdicAbsorbingTwoKernelBranch {α : Type _} (g : Nat → α) : Prop :=
  ∃ (a b c r N₀ : Nat) (v : α), b < 2 ^ a ∧ r < 3 ^ c ∧
    ∀ s : Nat, N₀ ≤ s → g (2 ^ a * (3 ^ c * s + r) + b) = v

/-- Finite XOR over `j < d` in `𝔽₂`. -/
def xorFin : (d : Nat) → (Nat → Bool) → Bool
  | 0, _ => false
  | d + 1, f => xor (xorFin d f) (f d)

/-- `g : FPS2` has finite `𝔽₂`-Hankel rank `≤ R` (eventually satisfies an order-`d` linear
    recurrence over `𝔽₂` with `1 ≤ d ≤ R`). -/
def HasFiniteHankelRank2 (R : Nat) (g : FPS2) : Prop :=
  ∃ (d N₀ : Nat) (c : Nat → Bool), 1 ≤ d ∧ d ≤ R ∧
    ∀ n : Nat, N₀ ≤ n → g (n + d) = xorFin d (fun j => c j && g (n + j))

/-- `G(z^{3^a})` in `𝔽₂[[z]]`. -/
def dilPow32 (a : Nat) (g : FPS2) : FPS2 := fun d =>
  if d % 3 ^ a = 0 then g (d / 3 ^ a) else false

/-- Cauchy product `(R * F)` in `𝔽₂[[z]]`. -/
def cauchyMul2 (R F : FPS2) : FPS2 := fun d =>
  xorFin (d + 1) (fun j => R j && F (d - j))

/-- `G(z^{3^a})` in `𝔽₃[[z]]`. -/
def dilPow33 (a : Nat) (g : FPS3) : FPS3 := fun d =>
  if d % 3 ^ a = 0 then g (d / 3 ^ a) else 0

/-- Finite sum `∑_{j < k} f j` in `𝔽₃`. -/
def sumFin3 : Nat → (Nat → Fin 3) → Fin 3
  | 0, _ => 0
  | k + 1, f => sumFin3 k f + f k

/-- Cauchy product `(R * F)` in `𝔽₃[[z]]`. -/
def cauchyMul3 (R F : FPS3) : FPS3 := fun d =>
  sumFin3 (d + 1) (fun j => R j * F (d - j))

/-! ## Private Arithmetic & Pigeonhole Helpers -/

private theorem pow2_gt_self_s5a (a : Nat) : a < 2 ^ a := by
  induction a with
  | zero => decide
  | succ a ih =>
    have hp : 1 ≤ 2 ^ a := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]; omega

private theorem pow3_pos_s5a (k : Nat) : 1 ≤ 3 ^ k := Nat.pow_pos (by decide)

private theorem pow2_mod3_ne0_s5a (k : Nat) : (2 ^ k) % 3 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

private theorem pow3_odd_s5a (k : Nat) : (3 ^ k) % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

private theorem coupled_iter_pow2_s5a {α : Type _} (g : Nat → α)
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

private theorem twoAdic_factor_s5a : ∀ n : Nat, 1 ≤ n →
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

private theorem pigeonhole_nat_s5a :
    ∀ (N : Nat) (f : Nat → Nat), (∀ i : Nat, i ≤ N → f i < N) →
      ∃ i j : Nat, i < j ∧ j ≤ N ∧ f i = f j := by
  intro N
  induction N with
  | zero =>
    intro f hf
    have := hf 0 (Nat.le_refl 0)
    omega
  | succ N ih =>
    intro f hf
    classical
    by_cases hexN : ∃ i : Nat, i ≤ N ∧ f i = N
    · obtain ⟨i₀, hi₀_le, hi₀_eq⟩ := hexN
      by_cases hex2 : ∃ j : Nat, j ≤ N ∧ j ≠ i₀ ∧ f j = N
      · obtain ⟨j, hj_le, hj_ne, hj_eq⟩ := hex2
        rcases Nat.lt_trichotomy i₀ j with hij | rfl | hji
        · exact ⟨i₀, j, hij, Nat.le_succ_of_le hj_le, hi₀_eq.trans hj_eq.symm⟩
        · exact absurd rfl hj_ne
        · exact ⟨j, i₀, hji, Nat.le_succ_of_le hi₀_le, hj_eq.trans hi₀_eq.symm⟩
      · by_cases hlast : f (N + 1) = N
        · exact ⟨i₀, N + 1, by omega, Nat.le_refl _, hi₀_eq.trans hlast.symm⟩
        · let g : Nat → Nat := fun i => if i < i₀ then f i else f (i + 1)
          have hg_lt : ∀ i : Nat, i ≤ N → g i < N := by
            intro i hi
            dsimp only [g]
            by_cases hlt : i < i₀
            · rw [if_pos hlt]
              have hne : f i ≠ N := by
                intro heq
                exact hex2 ⟨i, hi, by omega, heq⟩
              have := hf i (Nat.le_succ_of_le hi)
              omega
            · rw [if_neg hlt]
              have h1 : i + 1 ≤ N + 1 := by omega
              have hlt1 := hf (i + 1) h1
              by_cases hiN : i = N
              · subst hiN; omega
              · have hne : f (i + 1) ≠ N := by
                  intro heq
                  exact hex2 ⟨i + 1, by omega, by omega, heq⟩
                omega
          obtain ⟨a, b, hab, hb_le, hgeq⟩ := ih g hg_lt
          let ia := if a < i₀ then a else a + 1
          let ib := if b < i₀ then b else b + 1
          have hia_ib : ia < ib := by
            dsimp only [ia, ib]
            by_cases ha : a < i₀ <;> by_cases hb : b < i₀ <;> simp [ha, hb] <;> omega
          have hib_le : ib ≤ N + 1 := by
            dsimp only [ib]
            by_cases hb : b < i₀ <;> simp [hb] <;> omega
          have hfeq : f ia = f ib := by
            dsimp only [ia, ib, g] at hgeq ⊢
            by_cases ha : a < i₀ <;> by_cases hb : b < i₀ <;> simp [ha, hb] at hgeq ⊢ <;> exact hgeq
          exact ⟨ia, ib, hia_ib, hib_le, hfeq⟩
    · have hf' : ∀ i : Nat, i ≤ N → f i < N := by
        intro i hi
        have hlt := hf i (Nat.le_succ_of_le hi)
        have hne : f i ≠ N := fun heq => hexN ⟨i, hi, heq⟩
        omega
      obtain ⟨i, j, hij, hj_le, heq⟩ := ih f hf'
      exact ⟨i, j, hij, Nat.le_succ_of_le hj_le, heq⟩

private theorem pow2_lift_mod_pow3_s5a (S : Nat) (hS : 1 ≤ S) :
    (2 ^ (2 * 3 ^ (S - 1))) % 3 ^ S = 1 ∧
    ∃ u : Nat, u % 3 ≠ 0 ∧ (2 ^ (2 * 3 ^ (S - 1))) % 3 ^ (S + 1) = 1 + u * 3 ^ S := by
  induction S with
  | zero => omega
  | succ S' ih =>
    cases S' with
    | zero => refine ⟨by decide, 1, by decide, by decide⟩
    | succ S'' =>
      have hS1 : 1 ≤ S'' + 1 := by omega
      obtain ⟨_, u, _hu3, hmod⟩ := ih hS1
      simp only [Nat.add_sub_cancel] at hmod
      let P := 2 * 3 ^ S''
      have hlt : 1 + u * 3 ^ (S'' + 1) < 3 ^ (S'' + 1 + 1) := by
        have hmod_lt : (2 ^ P) % 3 ^ (S'' + 1 + 1) < 3 ^ (S'' + 1 + 1) :=
          Nat.mod_lt _ (pow3_pos_s5a _)
        dsimp only [P] at hmod_lt
        rw [hmod] at hmod_lt
        exact hmod_lt
      let q := 2 ^ P / 3 ^ (S'' + 1 + 1)
      have h2P_eq : 2 ^ P = 1 + (u + 3 * q) * 3 ^ (S'' + 1) := by
        have hdiv : 3 ^ (S'' + 1 + 1) * q + (1 + u * 3 ^ (S'' + 1)) = 2 ^ P := by
          have := Nat.div_add_mod (2 ^ P) (3 ^ (S'' + 1 + 1))
          rw [hmod] at this
          exact this
        have h3pow : 3 ^ (S'' + 1 + 1) = 3 * 3 ^ (S'' + 1) := by
          conv => lhs; rw [Nat.pow_succ]
          ac_rfl
        rw [← hdiv, h3pow, Nat.add_mul]
        ac_rfl
      let A := u + 3 * q
      have _hA3 : A % 3 ≠ 0 := by dsimp only [A]; omega
      let M := 3 ^ (S'' + 1)
      have hM_mul : M = 3 * 3 ^ S'' := by dsimp only [M]; rw [Nat.pow_succ]; ac_rfl
      have hM_sq : M * M = 3 ^ S'' * (3 * M) := by
        conv => lhs; lhs; rw [hM_mul]
        ac_rfl
      have hM_cb : M * M * M = 3 ^ (2 * S'') * (3 * (3 * M)) := by
        have h2S : 3 ^ (2 * S'') = 3 ^ S'' * 3 ^ S'' := by
          rw [show 2 * S'' = S'' + S'' by omega, Nat.pow_add]
        rw [h2S]
        calc M * M * M
            = (3 * 3 ^ S'') * (3 * 3 ^ S'') * M := by conv => lhs; lhs; rw [hM_mul]
          _ = 3 ^ S'' * 3 ^ S'' * (3 * (3 * M)) := by ac_rfl
      have hcube : (1 + A * M) ^ 3 = 1 + A * (3 * M) + (A ^ 2 * 3 ^ S'' + A ^ 3 * 3 ^ (2 * S'')) * (3 * (3 * M)) := by
        have h3pow_expand : (1 + A * M) ^ 3 =
            1 + 3 * (A * M) + 3 * (A ^ 2 * (M * M)) + A ^ 3 * (M * M * M) := by
          have h1 : (1 + A * M) ^ 3 = (1 + A * M) * (1 + A * M) * (1 + A * M) := by
            simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
          have h2 : A ^ 2 = A * A := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
          have h3 : A ^ 3 = A * A * A := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
          have hsq_step : (1 + A * M) * (1 + A * M) = 1 + 2 * (A * M) + (A * M) * (A * M) := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
            omega
          rw [h1, h2, h3, hsq_step]
          rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          have hsq : 2 * (A * M) * (A * M) + (A * M) * (A * M) = 3 * (A * A * (M * M)) := by
            have haa : (A * M) * (A * M) = A * A * (M * M) := by ac_rfl
            rw [Nat.mul_assoc 2, haa]; omega
          have hcb : (A * M) * (A * M) * (A * M) = A * A * A * (M * M * M) := by ac_rfl
          rw [hcb]
          omega
        rw [h3pow_expand, hM_cb]
        have hmid : 3 * (A ^ 2 * (M * M)) = A ^ 2 * 3 ^ S'' * (3 * (3 * M)) := by
          rw [hM_sq]; ac_rfl
        have h3am : 3 * (A * M) = A * (3 * M) := by ac_rfl
        have hdist : (A ^ 2 * 3 ^ S'' + A ^ 3 * 3 ^ (2 * S'')) * (3 * (3 * M)) =
            A ^ 2 * 3 ^ S'' * (3 * (3 * M)) + A ^ 3 * 3 ^ (2 * S'') * (3 * (3 * M)) :=
          Nat.add_mul _ _ _
        rw [hmid, h3am, hdist]
        ac_rfl
      have hP_next : 2 * 3 ^ (S'' + 1 + 1 - 1) = 3 * P := by
        dsimp only [P]
        rw [show S'' + 1 + 1 - 1 = S'' + 1 by omega, Nat.pow_succ]
        ac_rfl
      have hpow_cube : 2 ^ (3 * P) = (2 ^ P) ^ 3 := by
        rw [Nat.mul_comm 3 P, Nat.pow_mul]
      rw [hP_next, hpow_cube, h2P_eq, hcube]
      have h3M_eq : 3 * M = 3 ^ (S'' + 1 + 1) := by
        dsimp only [M]
        conv => rhs; rw [Nat.pow_succ]
        ac_rfl
      have h9M_eq : 3 * (3 * M) = 3 ^ (S'' + 1 + 1 + 1) := by
        rw [h3M_eq]
        conv => rhs; rw [Nat.pow_succ]
        ac_rfl
      have hmod1 : (1 + A * (3 * M) + (A ^ 2 * 3 ^ S'' + A ^ 3 * 3 ^ (2 * S'')) * (3 * (3 * M))) % 3 ^ (S'' + 1 + 1) = 1 := by
        rw [h3M_eq]
        have hfac : 1 + A * 3 ^ (S'' + 1 + 1) +
            (A ^ 2 * 3 ^ S'' + A ^ 3 * 3 ^ (2 * S'')) * (3 * 3 ^ (S'' + 1 + 1)) =
            1 + (A + (A ^ 2 * 3 ^ S'' + A ^ 3 * 3 ^ (2 * S'')) * 3) * 3 ^ (S'' + 1 + 1) := by
          rw [Nat.add_mul A ((A ^ 2 * 3 ^ S'' + A ^ 3 * 3 ^ (2 * S'')) * 3) (3 ^ (S'' + 1 + 1)),
              Nat.mul_assoc (A ^ 2 * 3 ^ S'' + A ^ 3 * 3 ^ (2 * S'')) 3 (3 ^ (S'' + 1 + 1))]
          ac_rfl
        rw [hfac, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by
          have := Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ S'' + 1 + 1 by omega)
          omega)]
      refine ⟨hmod1, A % 3, by omega, ?_⟩
      rw [h9M_eq, h3M_eq]
      have hA_split : A = A % 3 + 3 * (A / 3) := by omega
      have hpow_step : 3 ^ (S'' + 1 + 1 + 1) = 3 * 3 ^ (S'' + 1 + 1) := by
        conv => lhs; rw [Nat.pow_succ]
        ac_rfl
      have hfac2 : 1 + A * 3 ^ (S'' + 1 + 1) +
          (A ^ 2 * 3 ^ S'' + A ^ 3 * 3 ^ (2 * S'')) * 3 ^ (S'' + 1 + 1 + 1) =
          (1 + (A % 3) * 3 ^ (S'' + 1 + 1)) +
          ((A / 3) + (A ^ 2 * 3 ^ S'' + A ^ 3 * 3 ^ (2 * S''))) * 3 ^ (S'' + 1 + 1 + 1) := by
        conv => lhs; lhs; rhs; lhs; rw [hA_split]
        rw [Nat.add_mul (A % 3) (3 * (A / 3)) (3 ^ (S'' + 1 + 1)),
            hpow_step,
            Nat.add_mul (A / 3) (A ^ 2 * 3 ^ S'' + A ^ 3 * 3 ^ (2 * S'')) (3 * 3 ^ (S'' + 1 + 1))]
        have h3a : 3 * (A / 3) * 3 ^ (S'' + 1 + 1) = (A / 3) * (3 * 3 ^ (S'' + 1 + 1)) := by ac_rfl
        rw [h3a]
        ac_rfl
      rw [hfac2, Nat.add_mul_mod_self_right]
      have hlt2 : 1 + (A % 3) * 3 ^ (S'' + 1 + 1) < 3 ^ (S'' + 1 + 1 + 1) := by
        rw [hpow_step]
        have : A % 3 ≤ 2 := by omega
        have hp : 1 ≤ 3 ^ (S'' + 1 + 1) := pow3_pos_s5a _
        have hm : (A % 3) * 3 ^ (S'' + 1 + 1) ≤ 2 * 3 ^ (S'' + 1 + 1) := Nat.mul_le_mul_right _ this
        omega
      rw [Nat.mod_eq_of_lt hlt2]

private theorem nat_lt3_cases_s5a (n : Nat) (hn : n < 3) : n = 0 ∨ n = 1 ∨ n = 2 := by omega

private theorem pow2_primitive_root_mod_pow3_s5a (S : Nat) (hS : 1 ≤ S) :
    ∀ x : Nat, x % 3 ≠ 0 → ∃ k : Nat, (2 ^ k) % 3 ^ S = x % 3 ^ S := by
  induction S with
  | zero => omega
  | succ S' ih =>
    cases S' with
    | zero =>
      intro x hx
      have hrem : x % 3 = 1 ∨ x % 3 = 2 := by omega
      rcases hrem with h1 | h2
      · exact ⟨0, by simp [h1]⟩
      · exact ⟨1, by simp [h2]⟩
    | succ S'' =>
      intro x hx
      have hS1 : 1 ≤ S'' + 1 := by omega
      obtain ⟨k, hk⟩ := ih hS1 x hx
      obtain ⟨_, u, hu3, hmod⟩ := pow2_lift_mod_pow3_s5a (S'' + 1) hS1
      simp only [Nat.add_sub_cancel] at hmod
      let P := 2 * 3 ^ S''
      let M := 3 ^ (S'' + 1)
      have hM3 : 3 ^ (S'' + 1 + 1) = 3 * M := by
        dsimp only [M]
        conv => lhs; rw [Nat.pow_succ]
        ac_rfl
      have hdiff_modM : (x % (3 * M)) % M = ((2 ^ k) % (3 * M)) % M := by
        have h1 : (x % (3 * M)) % M = x % M := Nat.mod_mod_of_dvd x (by exact ⟨3, by ac_rfl⟩)
        have h2 : ((2 ^ k) % (3 * M)) % M = (2 ^ k) % M := Nat.mod_mod_of_dvd (2 ^ k) (by exact ⟨3, by ac_rfl⟩)
        rw [h1, h2]; exact hk.symm
      have hpow_lin : ∀ t : Nat, ((2 ^ P) ^ t) % (3 * M) = (1 + t * u * M) % (3 * M) := by
        intro t
        induction t with
        | zero =>
          have h1 : 1 < 3 * M := by
            have := pow3_pos_s5a (S'' + 1)
            dsimp only [M]; omega
          simp [Nat.mod_eq_of_lt h1]
        | succ t iht =>
          rw [Nat.pow_succ, Nat.mul_mod ((2 ^ P) ^ t) (2 ^ P), iht]
          have h2P_mod : (2 ^ P) % (3 * M) = (1 + u * M) % (3 * M) := by
            rw [← hM3]
            dsimp only [P, M]
            rw [hmod]
            have hlt' : 1 + u * 3 ^ (S'' + 1) < 3 ^ (S'' + 1 + 1) := by
              have := Nat.mod_lt (2 ^ (2 * 3 ^ S'')) (pow3_pos_s5a (S'' + 1 + 1))
              rw [hmod] at this
              exact this
            exact (Nat.mod_eq_of_lt hlt').symm
          rw [h2P_mod, ← Nat.mul_mod]
          have hexp : (1 + t * u * M) * (1 + u * M) =
              (1 + (t + 1) * u * M) + (t * u * u) * (M * M) := by
            rw [Nat.add_mul 1 (t * u * M) (1 + u * M),
                Nat.mul_add 1 1 (u * M), Nat.mul_add (t * u * M) 1 (u * M),
                Nat.add_mul t 1 u]
            simp only [Nat.one_mul, Nat.mul_one]
            rw [Nat.add_mul (t * u) u M]
            ac_rfl
          have hMM : M * M = (3 ^ S'') * (3 * M) := by
            have hM_eq : M = 3 * 3 ^ S'' := by dsimp only [M]; rw [Nat.pow_succ]; ac_rfl
            conv => lhs; lhs; rw [hM_eq]
            ac_rfl
          have hM3_eq : (1 + (t + 1) * u * M) + (t * u * u) * (M * M) =
              (1 + (t + 1) * u * M) + (t * u * u * 3 ^ S'') * (3 * M) := by
            rw [hMM]; ac_rfl
          rw [hexp, hM3_eq, Nat.add_mul_mod_self_right]
      have hpow_t : ∀ t : Nat, (2 ^ (k + t * P)) % (3 * M) =
          ((2 ^ k) * (1 + t * u * M)) % (3 * M) := by
        intro t
        rw [Nat.pow_add, Nat.mul_comm t P, Nat.pow_mul, Nat.mul_mod, hpow_lin t, ← Nat.mul_mod]
      let r0 := (2 ^ k) % M
      have hq1 : (2 ^ k) % (3 * M) = r0 + (((2 ^ k) % (3 * M)) / M) * M := by
        have hdiv := Nat.div_add_mod (2 ^ k % (3 * M)) M
        have hrm : (2 ^ k % (3 * M)) % M = r0 := Nat.mod_mod_of_dvd (2 ^ k) ⟨3, by ac_rfl⟩
        rw [hrm, Nat.mul_comm M] at hdiv
        dsimp only [r0]; omega
      have hq2 : x % (3 * M) = r0 + ((x % (3 * M)) / M) * M := by
        have hdiv := Nat.div_add_mod (x % (3 * M)) M
        rw [hdiff_modM] at hdiv
        have hrm : (2 ^ k % (3 * M)) % M = r0 := Nat.mod_mod_of_dvd (2 ^ k) ⟨3, by ac_rfl⟩
        rw [hrm, Nat.mul_comm M] at hdiv
        dsimp only [r0]; omega
      let a1 := ((2 ^ k) % (3 * M)) / M
      let a2 := (x % (3 * M)) / M
      let d := (a2 + 3 - a1) % 3
      have ha1_lt : a1 < 3 := by
        dsimp only [a1]
        apply Nat.div_lt_of_lt_mul
        rw [Nat.mul_comm M 3]
        exact Nat.mod_lt _ (by have := pow3_pos_s5a (S'' + 1); dsimp only [M]; omega)
      have ha2_lt : a2 < 3 := by
        dsimp only [a2]
        apply Nat.div_lt_of_lt_mul
        rw [Nat.mul_comm M 3]
        exact Nat.mod_lt _ (by have := pow3_pos_s5a (S'' + 1); dsimp only [M]; omega)
      have hex_t : ∃ t : Nat, (2 ^ k * u * t) % 3 = d := by
        have h2k_mod : (2 ^ k) % 3 ≠ 0 := pow2_mod3_ne0_s5a k
        have hrem : (2 ^ k * u) % 3 = 1 ∨ (2 ^ k * u) % 3 = 2 := by
          have : (2 ^ k * u) % 3 ≠ 0 := by
            intro h0
            have hm := Nat.mul_mod (2 ^ k) u 3
            rw [h0] at hm
            have h1 : (2 ^ k) % 3 = 1 ∨ (2 ^ k) % 3 = 2 := by omega
            have h2 : u % 3 = 1 ∨ u % 3 = 2 := by omega
            rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> simp [h1, h2] at hm
          omega
        rcases hrem with h1 | h2
        · refine ⟨d, ?_⟩
          rw [Nat.mul_mod (2 ^ k * u) d 3, h1, Nat.one_mul, Nat.mod_mod_of_dvd _ (Nat.dvd_refl 3)]
          dsimp only [d]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
        · refine ⟨(2 * d) % 3, ?_⟩
          rw [Nat.mul_mod (2 ^ k * u) ((2 * d) % 3) 3, h2]
          dsimp only [d]
          omega
      obtain ⟨t, ht⟩ := hex_t
      refine ⟨k + t * P, ?_⟩
      rw [hM3, hpow_t t]
      have hmul_expand : 2 ^ k * (1 + t * u * M) = 2 ^ k + (2 ^ k * u * t) * M := by
        rw [Nat.mul_add, Nat.mul_one]; ac_rfl
      rw [hmul_expand]
      have hsplit_2k : 2 ^ k = (2 ^ k % (3 * M)) + (2 ^ k / (3 * M)) * (3 * M) := by
        have hdiv := Nat.div_add_mod (2 ^ k) (3 * M)
        rw [Nat.mul_comm (3 * M)] at hdiv; omega
      have hsplit_t : 2 ^ k * u * t = d + 3 * ((2 ^ k * u * t) / 3) := by
        have hdiv := Nat.div_add_mod (2 ^ k * u * t) 3
        rw [ht] at hdiv; omega
      have hcomb : 2 ^ k + (2 ^ k * u * t) * M =
          (r0 + (a1 + d) * M) + (2 ^ k / (3 * M) + (2 ^ k * u * t) / 3) * (3 * M) := by
        conv => lhs; lhs; rw [hsplit_2k]
        conv => lhs; rhs; lhs; rw [hsplit_t]
        rw [hq1]
        change r0 + a1 * M + 2 ^ k / (3 * M) * (3 * M) + (d + 3 * ((2 ^ k * u * t) / 3)) * M = _
        rw [Nat.add_mul, Nat.add_mul]
        have h3M : 3 * ((2 ^ k * u * t) / 3) * M = ((2 ^ k * u * t) / 3) * (3 * M) := by ac_rfl
        rw [h3M, Nat.add_mul (2 ^ k / (3 * M)) ((2 ^ k * u * t) / 3) (3 * M)]
        ac_rfl
      rw [hcomb, Nat.add_mul_mod_self_right]
      have ha1d : (a1 + d) % 3 = a2 := by
        dsimp only [d]
        have ha1' := nat_lt3_cases_s5a a1 ha1_lt
        have ha2' := nat_lt3_cases_s5a a2 ha2_lt
        rcases ha1' with h1 | h1 | h1 <;> rcases ha2' with h2 | h2 | h2 <;> simp [h1, h2]
      have hsplit_a : a1 + d = a2 + 3 * ((a1 + d) / 3) := by
        have hdiv := Nat.div_add_mod (a1 + d) 3
        rw [ha1d] at hdiv; omega
      have hcomb2 : r0 + (a1 + d) * M = (r0 + a2 * M) + ((a1 + d) / 3) * (3 * M) := by
        conv => lhs; rhs; lhs; rw [hsplit_a]
        rw [Nat.add_mul]
        have h3M : 3 * ((a1 + d) / 3) * M = ((a1 + d) / 3) * (3 * M) := by ac_rfl
        rw [h3M]
        ac_rfl
      rw [hcomb2, Nat.add_mul_mod_self_right, ← hq2, Nat.mod_mod_of_dvd x (Nat.dvd_refl (3 * M))]

/-! ## Part 1 (`S5-A1.1` & `S5-A1.2`): Arbitrary-Depth `3`-Adic AP & Absorbing `2`-Kernel Collapse -/

private theorem threeAdicAP_const_collapse_pos_gen {α : Type _} (g : Nat → α)
    (heven : ∀ m : Nat, 1 ≤ m → g (2 * m) = g m)
    (step : Nat → Nat)
    (hstep_pos : ∀ x, 1 ≤ x → 1 ≤ step x)
    (hstep_inv : ∀ x, 1 ≤ x → g (step x) = g x)
    (hstep_odd_n3 : ∀ m : Nat, (step (2 * m + 1)) % 3 ≠ 0)
    (hstep_3m0 : ∀ S : Nat, 1 ≤ S →
      ∃ r0 : Nat, 1 ≤ r0 ∧ r0 % 3 ≠ 0 ∧ ∀ s : Nat, step (3 ^ S * (2 * s + 1)) = 3 ^ (S + 1) * s + r0)
    (hstep_3m : ∀ S r : Nat, 1 ≤ S → r % 2 = 1 →
      ∃ r1 : Nat, 1 ≤ r1 ∧ r1 % 3 ≠ 0 ∧ ∀ m : Nat, step (3 ^ S * (2 * m) + r) = 3 ^ (S + 1) * m + r1)
    {a b N₀ : Nat} (ha : 1 ≤ a) (c : α)
    (hap : ∀ t : Nat, N₀ ≤ t → g (3 ^ a * t + b) = c) :
    ∀ n : Nat, 1 ≤ n → g n = g 1 := by
  have hclean : ∃ S₁ r₁ N₁ : Nat, 1 ≤ S₁ ∧ 1 ≤ r₁ ∧ r₁ % 3 ≠ 0 ∧
      ∀ m : Nat, N₁ ≤ m → g (3 ^ S₁ * m + r₁) = c := by
    by_cases hb0 : b = 0
    · rw [hb0] at hap
      obtain ⟨r0, hr0_pos, hr0_n3, hst⟩ := hstep_3m0 a ha
      refine ⟨a + 1, r0, N₀, by omega, hr0_pos, hr0_n3, fun s hs => ?_⟩
      have hpos : 1 ≤ 3 ^ a * (2 * s + 1) := Nat.mul_pos (pow3_pos_s5a a) (by omega)
      have hg_eq := hstep_inv (3 ^ a * (2 * s + 1)) hpos
      rw [hst s] at hg_eq
      have h2s : N₀ ≤ 2 * s + 1 := by omega
      have hval := hap (2 * s + 1) h2s
      rw [Nat.add_zero] at hval
      rw [hg_eq, hval]
    · have hb_pos : 1 ≤ b := by omega
      obtain ⟨w, r₀, hr₀_pos, hr₀_odd, hbfac⟩ := twoAdic_factor_s5a b hb_pos
      have hap_odd : ∀ u : Nat, N₀ ≤ u → g (3 ^ a * u + r₀) = c := by
        intro u hu
        have h2w_pos : 1 ≤ 2 ^ w := Nat.pow_pos (by decide)
        have htu : N₀ ≤ 2 ^ w * u := Nat.le_trans hu (Nat.le_mul_of_pos_left u h2w_pos)
        have hval := hap (2 ^ w * u) htu
        have heq : 3 ^ a * (2 ^ w * u) + b = 2 ^ w * (3 ^ a * u + r₀) := by
          rw [hbfac, Nat.mul_add]; ac_rfl
        rw [heq, coupled_iter_pow2_s5a g heven w (3 ^ a * u + r₀) (by omega)] at hval
        exact hval
      by_cases hr3 : r₀ % 3 = 0
      · obtain ⟨r₁, hr₁_pos, hr₁_n3, hst⟩ := hstep_3m a r₀ ha hr₀_odd
        refine ⟨a + 1, r₁, N₀, by omega, hr₁_pos, hr₁_n3, fun m hm => ?_⟩
        have hpos : 1 ≤ 3 ^ a * (2 * m) + r₀ := by omega
        have hg_eq := hstep_inv (3 ^ a * (2 * m) + r₀) hpos
        rw [hst m, hap_odd (2 * m) (by omega)] at hg_eq
        exact hg_eq
      · exact ⟨a, r₀, N₀, ha, hr₀_pos, hr3, hap_odd⟩
  obtain ⟨S₁, r₁, N₁, hS₁_pos, hr₁_pos, hr₁_n3, hap_final⟩ := hclean
  have h_n3_c : ∀ n : Nat, 1 ≤ n → n % 3 ≠ 0 → g n = c := by
    intro n hn hn3
    obtain ⟨kn, hkn⟩ := pow2_primitive_root_mod_pow3_s5a S₁ hS₁_pos n hn3
    obtain ⟨kr, hkr⟩ := pow2_primitive_root_mod_pow3_s5a S₁ hS₁_pos r₁ hr₁_n3
    let P := 2 * 3 ^ (S₁ - 1)
    have hP_mod : (2 ^ P) % 3 ^ S₁ = 1 := (pow2_lift_mod_pow3_s5a S₁ hS₁_pos).1
    have hP_pos : 1 ≤ P := by dsimp only [P]; have := pow3_pos_s5a (S₁ - 1); omega
    let M := kn + 3 ^ S₁ * N₁ + r₁ + 1
    let e := M * P - kn + kr
    have hMP_ge : kn ≤ M * P := by
      have h1 : kn ≤ M := by dsimp only [M]; omega
      have h2 : M ≤ M * P := Nat.le_mul_of_pos_right M hP_pos
      omega
    have he_ge : 3 ^ S₁ * N₁ + r₁ ≤ e := by
      have h1 : 3 ^ S₁ * N₁ + r₁ + kn ≤ M := by dsimp only [M]; omega
      have h2 : M ≤ M * P := Nat.le_mul_of_pos_right M hP_pos
      dsimp only [e]; omega
    have h2e_ge : 3 ^ S₁ * N₁ + r₁ ≤ 2 ^ e * n := by
      have hlt := pow2_gt_self_s5a e
      have hmul : 2 ^ e ≤ 2 ^ e * n := Nat.le_mul_of_pos_right _ hn
      omega
    have h2e_mod : (2 ^ e * n) % 3 ^ S₁ = r₁ % 3 ^ S₁ := by
      have h_add : kn + e = M * P + kr := by dsimp only [e]; omega
      have h_powM : (2 ^ (M * P)) % 3 ^ S₁ = 1 := by
        rw [Nat.pow_mul]
        clear h_add he_ge h2e_ge hMP_ge
        induction M with
        | zero =>
          have : 1 < 3 ^ S₁ := by
            have := Nat.pow_le_pow_right (by decide : 0 < 3) hS₁_pos; omega
          simp [Nat.mod_eq_of_lt this]
        | succ m ihm =>
          rw [Nat.pow_succ, Nat.mul_pow, Nat.mul_mod, ihm, hP_mod, Nat.mul_one, Nat.mod_eq_of_lt (by
            have := Nat.pow_le_pow_right (by decide : 0 < 3) hS₁_pos; omega)]
      have h_rhs : (2 ^ kr) % 3 ^ S₁ = (2 ^ (M * P + kr)) % 3 ^ S₁ := by
        rw [Nat.pow_add, Nat.mul_mod, h_powM, Nat.one_mul,
            Nat.mod_mod_of_dvd (2 ^ kr) (Nat.dvd_refl _)]
      rw [Nat.mul_mod, ← hkn, ← Nat.mul_mod, ← Nat.pow_add, Nat.add_comm e kn, h_add,
          ← h_rhs, hkr]
    have hdiv3 : (2 ^ e * n - r₁) % 3 ^ S₁ = 0 := by
      have hge_r : r₁ ≤ 2 ^ e * n := by omega
      have hs1 : (2 ^ e * n) = 3 ^ S₁ * (2 ^ e * n / 3 ^ S₁) + (2 ^ e * n) % 3 ^ S₁ := by
        have := Nat.div_add_mod (2 ^ e * n) (3 ^ S₁); omega
      have hs2 : r₁ = 3 ^ S₁ * (r₁ / 3 ^ S₁) + r₁ % 3 ^ S₁ := by
        have := Nat.div_add_mod r₁ (3 ^ S₁); omega
      have hq_ge : r₁ / 3 ^ S₁ ≤ 2 ^ e * n / 3 ^ S₁ := by
        apply (Nat.le_div_iff_mul_le (pow3_pos_s5a S₁)).mpr
        have hmul : (r₁ / 3 ^ S₁) * 3 ^ S₁ ≤ r₁ := by rw [Nat.mul_comm]; omega
        omega
      have hsub : 2 ^ e * n - r₁ = (2 ^ e * n / 3 ^ S₁ - r₁ / 3 ^ S₁) * 3 ^ S₁ := by
        have hmul_sub : (2 ^ e * n / 3 ^ S₁ - r₁ / 3 ^ S₁) * 3 ^ S₁ =
            3 ^ S₁ * (2 ^ e * n / 3 ^ S₁) - 3 ^ S₁ * (r₁ / 3 ^ S₁) := by
          have hle_m : 3 ^ S₁ * (r₁ / 3 ^ S₁) ≤ 3 ^ S₁ * (2 ^ e * n / 3 ^ S₁) :=
            Nat.mul_le_mul_left _ hq_ge
          have hadd_m : (2 ^ e * n / 3 ^ S₁ - r₁ / 3 ^ S₁) * 3 ^ S₁ + 3 ^ S₁ * (r₁ / 3 ^ S₁) =
              3 ^ S₁ * (2 ^ e * n / 3 ^ S₁) := by
            rw [Nat.mul_comm (3 ^ S₁) (r₁ / 3 ^ S₁), ← Nat.add_mul,
                show (2 ^ e * n / 3 ^ S₁ - r₁ / 3 ^ S₁) + r₁ / 3 ^ S₁ = 2 ^ e * n / 3 ^ S₁ by omega,
                Nat.mul_comm]
          omega
        rw [hmul_sub]
        conv => lhs; lhs; rw [hs1]
        conv => lhs; rhs; rw [hs2]
        rw [h2e_mod]
        omega
      rw [hsub, Nat.mul_mod_left]
    let u := (2 ^ e * n - r₁) / 3 ^ S₁
    have hu_ge : N₁ ≤ u := by
      dsimp only [u]
      have h1 : 3 ^ S₁ * N₁ ≤ 2 ^ e * n - r₁ := by omega
      have h2 : N₁ * 3 ^ S₁ ≤ 2 ^ e * n - r₁ := by rw [Nat.mul_comm]; exact h1
      exact (Nat.le_div_iff_mul_le (pow3_pos_s5a S₁)).mpr h2
    have h2en_eq : 2 ^ e * n = 3 ^ S₁ * u + r₁ := by
      have hdiv := Nat.div_add_mod (2 ^ e * n - r₁) (3 ^ S₁)
      rw [hdiv3, Nat.add_zero] at hdiv
      dsimp only [u]
      omega
    rw [← coupled_iter_pow2_s5a g heven e n hn, h2en_eq]
    exact hap_final u hu_ge
  have hall_c : ∀ n : Nat, 1 ≤ n → g n = c := by
    intro n hn
    obtain ⟨vn, w, hw_pos, _hw_odd, hnu⟩ := twoAdic_factor_s5a n hn
    rw [hnu, coupled_iter_pow2_s5a g heven vn w hw_pos]
    by_cases hw3 : w % 3 = 0
    · let m := w / 2
      have hm_eq : w = 2 * m + 1 := by omega
      rw [← hstep_inv w hw_pos, hm_eq]
      exact h_n3_c (step (2 * m + 1)) (by rw [← hm_eq]; exact hstep_pos w hw_pos) (hstep_odd_n3 m)
    · exact h_n3_c w hw_pos hw3
  intro n hn
  rw [hall_c n hn, hall_c 1 (by decide)]

/-- **`S5-A1.1` (Part a, `3n+1`)**: Any coupled `3n+1` Collatz sequence constant on ANY
    `3`-adic arithmetic progression `3^a * t + b` (`t ≥ N₀`) collapses globally on `Nat ≥ 1`
    with zero enumeration. -/
theorem coupled_threeAdicAP_const_collapse {α : Type _} (g : Nat → α)
    (heven : ∀ m : Nat, 1 ≤ m → g (2 * m) = g m)
    (hodd : ∀ m : Nat, g (2 * m + 1) = g (3 * m + 2))
    (hap : HasConstantThreeAdicAP g) :
    ∀ n : Nat, 1 ≤ n → g n = g 1 := by
  obtain ⟨a, b, N₀, c, hap_eq⟩ := hap
  cases a with
  | zero =>
    apply coupled_twoAdicAP_const_collapse g heven hodd
    exact ⟨0, b, N₀, c, fun t ht => by simpa using hap_eq t ht⟩
  | succ a' =>
    refine threeAdicAP_const_collapse_pos_gen g heven T ?_ ?_ ?_ ?_ ?_ (by omega : 1 ≤ a' + 1) c hap_eq
    · intro x hx; exact T_pos hx
    · intro x hx
      by_cases hev : x % 2 = 0
      · have h1 : T x = x / 2 := by unfold T; simp [hev]
        have h2 : x = 2 * (x / 2) := by omega
        rw [h1]; conv => rhs; rw [h2]
        exact (heven (x / 2) (by omega)).symm
      · have h1 : T x = 3 * (x / 2) + 2 := by unfold T; simp [hev]; omega
        have h2 : x = 2 * (x / 2) + 1 := by omega
        rw [h1]; conv => rhs; rw [h2]
        exact (hodd (x / 2)).symm
    · intro m; unfold T; simp [show (2 * m + 1) % 2 ≠ 0 by omega]; omega
    · intro S hS
      have h3S_odd : 3 ^ S % 2 = 1 := pow3_odd_s5a S
      have h3S1_pos : 1 ≤ 3 ^ (S + 1) := pow3_pos_s5a (S + 1)
      refine ⟨(3 ^ (S + 1) + 1) / 2, by omega, ?_, fun s => ?_⟩
      · have h2r : 2 * ((3 ^ (S + 1) + 1) / 2) = 3 ^ (S + 1) + 1 := by
          have : 3 ^ (S + 1) % 2 = 1 := pow3_odd_s5a (S + 1)
          omega
        have h3_dvd : 3 ^ (S + 1) % 3 = 0 := by rw [Nat.pow_succ]; omega
        omega
      · have hodd_x : (3 ^ S * (2 * s + 1)) % 2 ≠ 0 := by
          rw [Nat.mul_mod, h3S_odd]; omega
        unfold T
        rw [if_neg hodd_x, Nat.pow_succ]
        have h3_eq : 3 * (3 ^ S * (2 * s + 1)) + 1 =
            2 * (3 ^ S * 3 * s + (3 ^ S * 3 + 1) / 2) := by
          have h3_odd : (3 ^ S * 3) % 2 = 1 := by rw [Nat.mul_mod, h3S_odd]
          have h1 : 3 * (3 ^ S * (2 * s + 1)) = 2 * (3 ^ S * 3 * s) + 3 ^ S * 3 := by
            rw [Nat.mul_add (3 ^ S) (2 * s) 1, Nat.mul_one, Nat.mul_add 3]
            have ha : 3 * (3 ^ S * (2 * s)) = 2 * (3 ^ S * 3 * s) := by ac_rfl
            have hb : 3 * (3 ^ S) = 3 ^ S * 3 := by ac_rfl
            rw [ha, hb]
          omega
        rw [h3_eq, Nat.mul_div_right _ (by decide)]
    · intro S r _hS hr
      refine ⟨3 * (r / 2) + 2, by omega, by omega, fun m => ?_⟩
      have hodd_x : (3 ^ S * (2 * m) + r) % 2 ≠ 0 := by
        have h3e : (3 ^ S * (2 * m)) % 2 = 0 := by
          rw [← Nat.mul_assoc, Nat.mul_comm (3 ^ S) 2, Nat.mul_assoc]; omega
        omega
      unfold T
      rw [if_neg hodd_x, Nat.pow_succ]
      have hr_eq : r = 2 * (r / 2) + 1 := by omega
      have h3m_eq : 3 * (3 ^ S * (2 * m) + r) + 1 = 2 * (3 ^ S * 3 * m + (3 * (r / 2) + 2)) := by
        have h3s : 3 * (3 ^ S * (2 * m)) = 2 * (3 ^ S * 3 * m) := by ac_rfl
        rw [hr_eq, Nat.mul_add, Nat.mul_add, h3s]
        omega
      rw [h3m_eq, Nat.mul_div_right _ (by decide)]

/-- **`S5-A1.1` (Part b, `3n-1`)**: Exact twin collapse for `TMinus`-coupled sequences
    constant on ANY `3`-adic arithmetic progression. -/
theorem tminus_threeAdicAP_const_collapse {α : Type _} (g : Nat → α)
    (heven : ∀ m : Nat, 1 ≤ m → g (2 * m) = g m)
    (hodd : ∀ m : Nat, g (2 * m + 1) = g (3 * m + 1))
    (hap : HasConstantThreeAdicAP g) :
    ∀ n : Nat, 1 ≤ n → g n = g 1 := by
  obtain ⟨a, b, N₀, c, hap_eq⟩ := hap
  cases a with
  | zero =>
    apply tminus_twoAdicAP_const_collapse g heven hodd
    exact ⟨0, b, N₀, c, fun t ht => by simpa using hap_eq t ht⟩
  | succ a' =>
    refine threeAdicAP_const_collapse_pos_gen g heven TMinus ?_ ?_ ?_ ?_ ?_ (by omega : 1 ≤ a' + 1) c hap_eq
    · intro x hx
      unfold TMinus
      by_cases hev : x % 2 = 0 <;> simp [hev] <;> omega
    · intro x hx
      by_cases hev : x % 2 = 0
      · have h1 : TMinus x = x / 2 := by unfold TMinus; simp [hev]
        have h2 : x = 2 * (x / 2) := by omega
        rw [h1]; conv => rhs; rw [h2]
        exact (heven (x / 2) (by omega)).symm
      · have h1 : TMinus x = 3 * (x / 2) + 1 := by unfold TMinus; simp [hev]; omega
        have h2 : x = 2 * (x / 2) + 1 := by omega
        rw [h1]; conv => rhs; rw [h2]
        exact (hodd (x / 2)).symm
    · intro m; unfold TMinus; simp [show (2 * m + 1) % 2 ≠ 0 by omega]; omega
    · intro S hS
      have h3S_odd : 3 ^ S % 2 = 1 := pow3_odd_s5a S
      have h3S1_ge3 : 3 ≤ 3 ^ (S + 1) := by
        have : 3 ^ 1 ≤ 3 ^ (S + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        simpa using this
      refine ⟨(3 ^ (S + 1) - 1) / 2, by omega, ?_, fun s => ?_⟩
      · have h2r : 2 * ((3 ^ (S + 1) - 1) / 2) = 3 ^ (S + 1) - 1 := by
          have : 3 ^ (S + 1) % 2 = 1 := pow3_odd_s5a (S + 1)
          omega
        have h3_dvd : 3 ^ (S + 1) % 3 = 0 := by rw [Nat.pow_succ]; omega
        omega
      · have hodd_x : (3 ^ S * (2 * s + 1)) % 2 ≠ 0 := by
          rw [Nat.mul_mod, h3S_odd]; omega
        unfold TMinus
        rw [if_neg hodd_x, Nat.pow_succ]
        have h3_eq : 3 * (3 ^ S * (2 * s + 1)) - 1 =
            2 * (3 ^ S * 3 * s + (3 ^ S * 3 - 1) / 2) := by
          have h3_odd : (3 ^ S * 3) % 2 = 1 := by rw [Nat.mul_mod, h3S_odd]
          have h1 : 3 * (3 ^ S * (2 * s + 1)) = 2 * (3 ^ S * 3 * s) + 3 ^ S * 3 := by
            rw [Nat.mul_add (3 ^ S) (2 * s) 1, Nat.mul_one, Nat.mul_add 3]
            have ha : 3 * (3 ^ S * (2 * s)) = 2 * (3 ^ S * 3 * s) := by ac_rfl
            have hb : 3 * (3 ^ S) = 3 ^ S * 3 := by ac_rfl
            rw [ha, hb]
          have h3S_pos : 1 ≤ 3 ^ S := pow3_pos_s5a S
          omega
        rw [h3_eq, Nat.mul_div_right _ (by decide)]
    · intro S r _hS hr
      refine ⟨3 * (r / 2) + 1, by omega, by omega, fun m => ?_⟩
      have hodd_x : (3 ^ S * (2 * m) + r) % 2 ≠ 0 := by
        have h3e : (3 ^ S * (2 * m)) % 2 = 0 := by
          rw [← Nat.mul_assoc, Nat.mul_comm (3 ^ S) 2, Nat.mul_assoc]; omega
        omega
      unfold TMinus
      rw [if_neg hodd_x, Nat.pow_succ]
      have hr_eq : r = 2 * (r / 2) + 1 := by omega
      have h3m_eq : 3 * (3 ^ S * (2 * m) + r) - 1 = 2 * (3 ^ S * 3 * m + (3 * (r / 2) + 1)) := by
        have h3s : 3 * (3 ^ S * (2 * m)) = 2 * (3 ^ S * 3 * m) := by ac_rfl
        rw [hr_eq, Nat.mul_add, Nat.mul_add, h3s]
        omega
      rw [h3m_eq, Nat.mul_div_right _ (by decide)]

private theorem G5_witness_data :
    ∃ g : FPS3, g 0 = 0 ∧
      (∀ m : Nat, 1 ≤ m → g (2 * m) = g m) ∧
      (∀ m : Nat, g (2 * m + 1) = g (3 * m + 1)) ∧
      FPS3.TMinusDiffEq g ∧ g 5 ≠ g 1 := by
  classical
  let InBasin5 : Nat → Prop := fun x => ∃ k : Nat, iterTMinus k x = 5
  let g : FPS3 := fun x => if x = 0 then 0 else if InBasin5 x then 1 else 0
  have hTMinus_even : ∀ m, TMinus (2 * m) = m := by
    intro m; unfold TMinus; simp
  have hTMinus_odd : ∀ m, TMinus (2 * m + 1) = 3 * m + 1 := by
    intro m; unfold TMinus; simp [show (2 * m + 1) % 2 ≠ 0 by omega]; omega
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
      | succ k' => exact ⟨k', hk⟩
  have heven : ∀ m : Nat, 1 ≤ m → g (2 * m) = g m := by
    intro m hm
    have h2m0 : 2 * m ≠ 0 := by omega
    have hm0 : m ≠ 0 := by omega
    simp only [g, h2m0, hm0, ite_false]
    have hiff : InBasin5 (2 * m) ↔ InBasin5 m := by
      have := hInv (2 * m); rw [hTMinus_even] at this; exact this.symm
    by_cases h : InBasin5 m
    · simp [h, hiff.mpr h]
    · have hn : ¬ InBasin5 (2 * m) := fun h2 => h (hiff.mp h2)
      simp [h, hn]
  have hodd : ∀ m : Nat, g (2 * m + 1) = g (3 * m + 1) := by
    intro m
    have h1 : 2 * m + 1 ≠ 0 := by omega
    have h2 : 3 * m + 1 ≠ 0 := by omega
    simp only [g, h1, h2, ite_false]
    have hiff : InBasin5 (2 * m + 1) ↔ InBasin5 (3 * m + 1) := by
      have := hInv (2 * m + 1); rw [hTMinus_odd] at this; exact this.symm
    by_cases h : InBasin5 (3 * m + 1)
    · simp [h, hiff.mpr h]
    · have hn : ¬ InBasin5 (2 * m + 1) := fun h2 => h (hiff.mp h2)
      simp [h, hn]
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
  have h5_ne_1 : g 5 ≠ g 1 := by simp [g, h5_in_5, h1_not_5]
  exact ⟨g, rfl, heven, hodd, FPS3.tminusDiffEq_of_coupled g rfl heven hodd, h5_ne_1⟩

/-- **`S5-A1.1` (Part c, `G_5` separation)**: `G_5` (`TMinusDiffEq` live non-constant witness)
    is NOT constant on any `3`-adic arithmetic progression `3^a * t + b` (`t ≥ N₀`). -/
theorem tminus_G5_no_constant_threeAdicAP :
    ∃ g : FPS3, g 0 = 0 ∧ FPS3.TMinusDiffEq g ∧ g 5 ≠ g 1 ∧
      ∀ (a b N₀ : Nat) (c : Fin 3), ∃ t : Nat, N₀ ≤ t ∧ g (3 ^ a * t + b) ≠ c := by
  obtain ⟨g, hg0, heven, hodd, hdiff, h51⟩ := G5_witness_data
  refine ⟨g, hg0, hdiff, h51, ?_⟩
  intro a b N₀ c
  apply Classical.byContradiction
  intro hno
  have hall : ∀ t : Nat, N₀ ≤ t → g (3 ^ a * t + b) = c := fun t ht => by
    by_cases heq : g (3 ^ a * t + b) = c
    · exact heq
    · exfalso; exact hno ⟨t, ht, heq⟩
  exact h51 (tminus_threeAdicAP_const_collapse g heven hodd ⟨a, b, N₀, c, hall⟩ 5 (by decide))

private theorem oddCount_succ_left_s5a (k n : Nat) :
    oddCount (k + 1) n = n % 2 + oddCount k (T n) := by
  induction k with
  | zero => simp [oddCount, parity, iterT]
  | succ k ih =>
    rw [oddCount, ih, oddCount]
    have hp : parity (k + 1) n = parity k (T n) := rfl
    rw [hp]
    omega

private theorem iterT_affine_step_s5a (a : Nat) :
    ∀ t b : Nat, iterT a (2 ^ a * t + b) = 3 ^ oddCount a b * t + iterT a b := by
  induction a with
  | zero => intro t b; simp [iterT, oddCount]
  | succ a ih =>
    intro t b
    have hpow : 2 ^ (a + 1) * t + b = 2 * (2 ^ a * t + b / 2) + b % 2 := by
      rw [Nat.pow_succ, Nat.mul_right_comm]; omega
    by_cases hb : b % 2 = 0
    · have hT1 : T (2 ^ (a + 1) * t + b) = 2 ^ a * t + T b := by
        unfold T
        have hp : (2 ^ (a + 1) * t + b) % 2 = 0 := by rw [hpow, hb]; omega
        rw [if_pos hp, if_pos hb, hpow, hb]; omega
      rw [iterT, hT1, ih t (T b), oddCount_succ_left_s5a a b, hb, Nat.zero_add]
      rfl
    · have hb1 : b % 2 = 1 := by omega
      have hpow1 : 2 ^ (a + 1) * t + b = 2 * (2 ^ a * t + b / 2) + 1 := by
        rw [Nat.pow_succ, Nat.mul_right_comm]; omega
      have hT1 : T (2 ^ (a + 1) * t + b) = 2 ^ a * (3 * t) + T b := by
        unfold T
        have hp : (2 ^ (a + 1) * t + b) % 2 ≠ 0 := by rw [hpow1]; omega
        rw [if_neg hp, if_neg hb, hpow1]
        have h1 : (3 * (2 * (2 ^ a * t + b / 2) + 1) + 1) / 2 =
            3 * (2 ^ a * t + b / 2) + 2 := by omega
        have h2 : (3 * b + 1) / 2 = 3 * (b / 2) + 2 := by omega
        rw [h1, h2, Nat.mul_add]
        ac_rfl
      rw [iterT, hT1, ih (3 * t) (T b), oddCount_succ_left_s5a a b, hb1]
      have h3p : 3 ^ (1 + oddCount a (T b)) = 3 ^ oddCount a (T b) * 3 := by
        rw [Nat.add_comm 1, Nat.pow_succ]
      rw [h3p]
      change 3 ^ oddCount a (T b) * (3 * t) + iterT a (T b) =
          3 ^ oddCount a (T b) * 3 * t + iterT (a + 1) b
      rw [Nat.mul_assoc]
      rfl

private def oddCountMinus_s5a : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => oddCountMinus_s5a k n + (iterTMinus k n) % 2

private theorem oddCountMinus_succ_left_s5a (k n : Nat) :
    oddCountMinus_s5a (k + 1) n = n % 2 + oddCountMinus_s5a k (TMinus n) := by
  induction k with
  | zero => simp [oddCountMinus_s5a, iterTMinus]
  | succ k ih =>
    rw [oddCountMinus_s5a, ih, oddCountMinus_s5a]
    have hp : (iterTMinus (k + 1) n) % 2 = (iterTMinus k (TMinus n)) % 2 := rfl
    rw [hp]
    omega

private theorem iterTMinus_affine_step_s5a (a : Nat) :
    ∀ t b : Nat, iterTMinus a (2 ^ a * t + b) = 3 ^ oddCountMinus_s5a a b * t + iterTMinus a b := by
  induction a with
  | zero => intro t b; simp [iterTMinus, oddCountMinus_s5a]
  | succ a ih =>
    intro t b
    have hpow : 2 ^ (a + 1) * t + b = 2 * (2 ^ a * t + b / 2) + b % 2 := by
      rw [Nat.pow_succ, Nat.mul_right_comm]; omega
    by_cases hb : b % 2 = 0
    · have hT1 : TMinus (2 ^ (a + 1) * t + b) = 2 ^ a * t + TMinus b := by
        unfold TMinus
        have hp : (2 ^ (a + 1) * t + b) % 2 = 0 := by rw [hpow, hb]; omega
        rw [if_pos hp, if_pos hb, hpow, hb]; omega
      rw [iterTMinus, hT1, ih t (TMinus b), oddCountMinus_succ_left_s5a a b, hb, Nat.zero_add]
      rfl
    · have hb1 : b % 2 = 1 := by omega
      have hpow1 : 2 ^ (a + 1) * t + b = 2 * (2 ^ a * t + b / 2) + 1 := by
        rw [Nat.pow_succ, Nat.mul_right_comm]; omega
      have hT1 : TMinus (2 ^ (a + 1) * t + b) = 2 ^ a * (3 * t) + TMinus b := by
        unfold TMinus
        have hp : (2 ^ (a + 1) * t + b) % 2 ≠ 0 := by rw [hpow1]; omega
        rw [if_neg hp, if_neg hb, hpow1]
        have h1 : (3 * (2 * (2 ^ a * t + b / 2) + 1) - 1) / 2 =
            3 * (2 ^ a * t + b / 2) + 1 := by omega
        have h2 : (3 * b - 1) / 2 = 3 * (b / 2) + 1 := by omega
        rw [h1, h2, Nat.mul_add]
        ac_rfl
      rw [iterTMinus, hT1, ih (3 * t) (TMinus b), oddCountMinus_succ_left_s5a a b, hb1]
      rw [show 1 + oddCountMinus_s5a a (TMinus b) = oddCountMinus_s5a a (TMinus b) + 1 by omega, Nat.pow_succ]
      have hr : 3 ^ oddCountMinus_s5a a (TMinus b) * (3 * t) = 3 ^ oddCountMinus_s5a a (TMinus b) * 3 * t := by ac_rfl
      rw [hr]
      rfl

/-- **`S5-A1.2` (Part a)**: Arbitrary-depth `2`-kernel branch with a `3`-adic absorbing state
    (`2^a (3^c s + r) + b` constant) collapses globally on `Nat ≥ 1` with zero enumeration. -/
theorem coupled_threeAdic_absorbing_twoKernel_collapse {α : Type _} (g : Nat → α)
    (heven : ∀ m : Nat, 1 ≤ m → g (2 * m) = g m)
    (hodd : ∀ m : Nat, g (2 * m + 1) = g (3 * m + 2))
    (habs : HasThreeAdicAbsorbingTwoKernelBranch g) :
    ∀ n : Nat, 1 ≤ n → g n = g 1 := by
  obtain ⟨a, b, c, r, N₀, v, _hb, _hr, hconst⟩ := habs
  have hT_inv : ∀ x, 1 ≤ x → g (T x) = g x := by
    intro x hx
    by_cases hev : x % 2 = 0
    · have h1 : T x = x / 2 := by unfold T; simp [hev]
      have h2 : x = 2 * (x / 2) := by omega
      rw [h1]; conv => rhs; rw [h2]
      exact (heven (x / 2) (by omega)).symm
    · have h1 : T x = 3 * (x / 2) + 2 := by unfold T; simp [hev]; omega
      have h2 : x = 2 * (x / 2) + 1 := by omega
      rw [h1]; conv => rhs; rw [h2]
      exact (hodd (x / 2)).symm
  have hiter_inv : ∀ k x, 1 ≤ x → g (iterT k x) = g x := by
    intro k
    induction k with
    | zero => intro x _; rfl
    | succ k ih =>
      intro x hx
      rw [iterT, ih (T x) (T_pos hx), hT_inv x hx]
  have hap : HasConstantThreeAdicAP g := by
    refine ⟨c + oddCount a b, 3 ^ oddCount a b * r + iterT a b, N₀ + 1, v, fun s hs => ?_⟩
    have h1 : 1 ≤ 2 ^ a * (3 ^ c * s + r) + b := by
      have h2a : 1 ≤ 2 ^ a := Nat.pow_pos (by decide)
      have h3c : 1 ≤ 3 ^ c := pow3_pos_s5a c
      have hs1 : 1 ≤ s := by omega
      have h3cs : 1 ≤ 3 ^ c * s := Nat.mul_pos h3c hs1
      have hprod : 1 ≤ 2 ^ a * (3 ^ c * s + r) := Nat.mul_pos h2a (by omega)
      omega
    have haff := iterT_affine_step_s5a a (3 ^ c * s + r) b
    have heq_idx : 3 ^ (c + oddCount a b) * s + (3 ^ oddCount a b * r + iterT a b) =
        iterT a (2 ^ a * (3 ^ c * s + r) + b) := by
      rw [haff, Nat.pow_add, Nat.mul_comm (3 ^ c) (3 ^ oddCount a b), Nat.mul_add]
      ac_rfl
    rw [heq_idx, hiter_inv a _ h1]
    exact hconst s (by omega)
  exact coupled_threeAdicAP_const_collapse g heven hodd hap

/-- **`S5-A1.2` (Part b, `G_5` separation)**: `G_5` has no `3`-adic absorbing `2`-kernel branch. -/
theorem tminus_G5_no_threeAdic_absorbing_twoKernel :
    ∃ g : FPS3, g 0 = 0 ∧ FPS3.TMinusDiffEq g ∧ g 5 ≠ g 1 ∧
      ¬ HasThreeAdicAbsorbingTwoKernelBranch g := by
  obtain ⟨g, hg0, heven, hodd, hdiff, h51⟩ := G5_witness_data
  refine ⟨g, hg0, hdiff, h51, ?_⟩
  rintro ⟨a, b, c, r, N₀, v, _hb, _hr, hconst⟩
  have hT_pos : ∀ x, 1 ≤ x → 1 ≤ TMinus x := by
    intro x hx; unfold TMinus; by_cases hev : x % 2 = 0 <;> simp [hev] <;> omega
  have hT_inv : ∀ x, 1 ≤ x → g (TMinus x) = g x := by
    intro x hx
    by_cases hev : x % 2 = 0
    · have h1 : TMinus x = x / 2 := by unfold TMinus; simp [hev]
      have h2 : x = 2 * (x / 2) := by omega
      rw [h1]; conv => rhs; rw [h2]
      exact (heven (x / 2) (by omega)).symm
    · have h1 : TMinus x = 3 * (x / 2) + 1 := by unfold TMinus; simp [hev]; omega
      have h2 : x = 2 * (x / 2) + 1 := by omega
      rw [h1]; conv => rhs; rw [h2]
      exact (hodd (x / 2)).symm
  have hiter_inv : ∀ k x, 1 ≤ x → g (iterTMinus k x) = g x := by
    intro k
    induction k with
    | zero => intro x _; rfl
    | succ k ih =>
      intro x hx
      rw [iterTMinus, ih (TMinus x) (hT_pos x hx), hT_inv x hx]
  have hap : HasConstantThreeAdicAP g := by
    refine ⟨c + oddCountMinus_s5a a b, 3 ^ oddCountMinus_s5a a b * r + iterTMinus a b, N₀ + 1, v, fun s hs => ?_⟩
    have h1 : 1 ≤ 2 ^ a * (3 ^ c * s + r) + b := by
      have h2a : 1 ≤ 2 ^ a := Nat.pow_pos (by decide)
      have h3c : 1 ≤ 3 ^ c := pow3_pos_s5a c
      have hs1 : 1 ≤ s := by omega
      have h3cs : 1 ≤ 3 ^ c * s := Nat.mul_pos h3c hs1
      have hprod : 1 ≤ 2 ^ a * (3 ^ c * s + r) := Nat.mul_pos h2a (by omega)
      omega
    have haff := iterTMinus_affine_step_s5a a (3 ^ c * s + r) b
    have heq_idx : 3 ^ (c + oddCountMinus_s5a a b) * s + (3 ^ oddCountMinus_s5a a b * r + iterTMinus a b) =
        iterTMinus a (2 ^ a * (3 ^ c * s + r) + b) := by
      rw [haff, Nat.pow_add, Nat.mul_comm (3 ^ c) (3 ^ oddCountMinus_s5a a b), Nat.mul_add]
      ac_rfl
    rw [heq_idx, hiter_inv a _ h1]
    exact hconst s (by omega)
  exact h51 (tminus_threeAdicAP_const_collapse g heven hodd hap 5 (by decide))

/-! ## Part 2 (`S5-A1.3`): Finite `3`-Kernel Closure Under `2`-Kernel & Non-Exhaustive `K = 1, 2` Collapse -/

private theorem pow3_sub_one_even (a : Nat) : (3 ^ a - 1) % 2 = 0 := by
  have := pow3_odd_s5a a
  omega

private def rank3Pair (a b : Nat) : Nat := (3 ^ a - 1) / 2 + b

private theorem rank3Pair_lt {a b K : Nat} (ha : a ≤ K) (hb : b < 3 ^ a) :
    rank3Pair a b < (3 ^ (K + 1) - 1) / 2 := by
  dsimp only [rank3Pair]
  have h3a_odd : 3 ^ a % 2 = 1 := pow3_odd_s5a a
  have h3a_pos : 1 ≤ 3 ^ a := pow3_pos_s5a a
  have hsum : (3 ^ a - 1) / 2 + 3 ^ a = (3 ^ (a + 1) - 1) / 2 := by
    have hpow : 3 ^ (a + 1) = 3 * 3 ^ a := by rw [Nat.pow_succ]; ac_rfl
    omega
  have hle : (3 ^ (a + 1) - 1) / 2 ≤ (3 ^ (K + 1) - 1) / 2 := by
    have hp := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : a + 1 ≤ K + 1)
    omega
  omega

private theorem rank3Pair_inj {a1 b1 a2 b2 : Nat}
    (hb1 : b1 < 3 ^ a1) (hb2 : b2 < 3 ^ a2)
    (heq : rank3Pair a1 b1 = rank3Pair a2 b2) : a1 = a2 ∧ b1 = b2 := by
  have hord : ∀ x y bx by_, bx < 3 ^ x → by_ < 3 ^ y → x < y →
      rank3Pair x bx < rank3Pair y by_ := by
    intro x y bx by_ hbx hby hxy
    have h1 := rank3Pair_lt (Nat.le_refl x) hbx
    have hp : 3 ^ (x + 1) ≤ 3 ^ y := Nat.pow_le_pow_right (by decide : 0 < 3) hxy
    have h2 : (3 ^ (x + 1) - 1) / 2 ≤ (3 ^ y - 1) / 2 := by omega
    dsimp only [rank3Pair] at h1 ⊢
    omega
  rcases Nat.lt_trichotomy a1 a2 with hlt | rfl | hgt
  · exfalso; have := hord a1 a2 b1 b2 hb1 hb2 hlt; omega
  · dsimp only [rank3Pair] at heq; exact ⟨rfl, by omega⟩
  · exfalso; have := hord a2 a1 b2 b1 hb2 hb1 hgt; omega

/-- **`S5-A1.3` (Part a)**: Exact 4-branch closure of the `3`-kernel under `n ↦ 2n` and `n ↦ 2n + 1`,
    plus arbitrary-depth `K` finite `3`-kernel implies finite `2`-kernel of depth `(3^{K+1} - 1) / 2`. -/
theorem finite_threeKernel_closure_under_twoKernel {α : Type _} (g : Nat → α)
    (heven : ∀ m : Nat, 1 ≤ m → g (2 * m) = g m)
    (hodd : ∀ m : Nat, g (2 * m + 1) = g (3 * m + 2)) :
    (∀ a b : Nat, b < 3 ^ a →
      (b % 2 = 0 →
        b / 2 < 3 ^ a ∧
        (3 ^ (a + 1) + 3 * b + 1) / 2 < 3 ^ (a + 1) ∧
        (∀ n : Nat, 1 ≤ n → g (3 ^ a * (2 * n) + b) = g (3 ^ a * n + b / 2)) ∧
        (∀ n : Nat, g (3 ^ a * (2 * n + 1) + b) =
          g (3 ^ (a + 1) * n + (3 ^ (a + 1) + 3 * b + 1) / 2))) ∧
      (b % 2 = 1 →
        (3 * b + 1) / 2 < 3 ^ (a + 1) ∧
        (3 ^ a + b) / 2 < 3 ^ a ∧
        (∀ n : Nat, 1 ≤ n → g (3 ^ a * (2 * n) + b) =
          g (3 ^ (a + 1) * n + (3 * b + 1) / 2)) ∧
        (∀ n : Nat, 1 ≤ n → g (3 ^ a * (2 * n + 1) + b) =
          g (3 ^ a * n + (3 ^ a + b) / 2)))) ∧
    (∀ K : Nat, HasFiniteThreeKernelDepth K g →
      HasFiniteTwoKernelDepth ((3 ^ (K + 1) - 1) / 2) g) := by
  have hclosure : ∀ a b : Nat, b < 3 ^ a →
      (b % 2 = 0 →
        b / 2 < 3 ^ a ∧
        (3 ^ (a + 1) + 3 * b + 1) / 2 < 3 ^ (a + 1) ∧
        (∀ n : Nat, 1 ≤ n → g (3 ^ a * (2 * n) + b) = g (3 ^ a * n + b / 2)) ∧
        (∀ n : Nat, g (3 ^ a * (2 * n + 1) + b) =
          g (3 ^ (a + 1) * n + (3 ^ (a + 1) + 3 * b + 1) / 2))) ∧
      (b % 2 = 1 →
        (3 * b + 1) / 2 < 3 ^ (a + 1) ∧
        (3 ^ a + b) / 2 < 3 ^ a ∧
        (∀ n : Nat, 1 ≤ n → g (3 ^ a * (2 * n) + b) =
          g (3 ^ (a + 1) * n + (3 * b + 1) / 2)) ∧
        (∀ n : Nat, 1 ≤ n → g (3 ^ a * (2 * n + 1) + b) =
          g (3 ^ a * n + (3 ^ a + b) / 2))) := by
    intro a b hb
    have h3a_odd : 3 ^ a % 2 = 1 := pow3_odd_s5a a
    have h3a_pos : 1 ≤ 3 ^ a := pow3_pos_s5a a
    have h3a1_eq : 3 ^ (a + 1) = 3 * 3 ^ a := by rw [Nat.pow_succ]; ac_rfl
    constructor
    · intro hb0
      refine ⟨by omega, by omega, ?_, ?_⟩
      · intro n hn
        have hpos : 1 ≤ 3 ^ a * n + b / 2 := by
          have := Nat.mul_pos h3a_pos hn; omega
        have heq : 3 ^ a * (2 * n) + b = 2 * (3 ^ a * n + b / 2) := by
          have hmul2 : 3 ^ a * (2 * n) = 2 * (3 ^ a * n) := by ac_rfl
          rw [hmul2]; omega
        rw [heq, heven _ hpos]
      · intro n
        let m := 3 ^ a * n + (3 ^ a - 1 + b) / 2
        have hm_eq : 2 * m + 1 = 3 ^ a * (2 * n + 1) + b := by
          dsimp only [m]
          have h2div : (3 ^ a - 1 + b) % 2 = 0 := by omega
          have hmul2 : 3 ^ a * (2 * n) = 2 * (3 ^ a * n) := by ac_rfl
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, hmul2]
          omega
        have hr_eq : 3 * m + 2 = 3 ^ (a + 1) * n + (3 ^ (a + 1) + 3 * b + 1) / 2 := by
          dsimp only [m]
          have h2div : (3 ^ a - 1 + b) % 2 = 0 := by omega
          have h3a1_odd : 3 ^ (a + 1) % 2 = 1 := pow3_odd_s5a (a + 1)
          have hmul3 : 3 * (3 ^ a * n) = 3 ^ (a + 1) * n := by rw [h3a1_eq]; ac_rfl
          rw [Nat.mul_add, hmul3, h3a1_eq]
          omega
        rw [← hm_eq, hodd m, hr_eq]
    · intro hb1
      refine ⟨by omega, by omega, ?_, ?_⟩
      · intro n _hn
        let m := 3 ^ a * n + (b - 1) / 2
        have hm_eq : 2 * m + 1 = 3 ^ a * (2 * n) + b := by
          dsimp only [m]
          have hmul2 : 3 ^ a * (2 * n) = 2 * (3 ^ a * n) := by ac_rfl
          rw [Nat.mul_add, hmul2]; omega
        have hr_eq : 3 * m + 2 = 3 ^ (a + 1) * n + (3 * b + 1) / 2 := by
          dsimp only [m]
          have hmul3 : 3 * (3 ^ a * n) = 3 ^ (a + 1) * n := by rw [h3a1_eq]; ac_rfl
          rw [Nat.mul_add, hmul3]; omega
        rw [← hm_eq, hodd m, hr_eq]
      · intro n hn
        have hpos : 1 ≤ 3 ^ a * n + (3 ^ a + b) / 2 := by
          have := Nat.mul_pos h3a_pos hn; omega
        have heq : 3 ^ a * (2 * n + 1) + b = 2 * (3 ^ a * n + (3 ^ a + b) / 2) := by
          have hsum_even : (3 ^ a + b) % 2 = 0 := by omega
          have hmul2 : 3 ^ a * (2 * n) = 2 * (3 ^ a * n) := by ac_rfl
          rw [Nat.mul_add, Nat.mul_one, hmul2]; omega
        rw [heq, heven _ hpos]
  refine ⟨hclosure, fun K hker => ?_⟩
  let M := (3 ^ (K + 1) - 1) / 2
  have h2_to_3 : ∀ j d : Nat, d < 2 ^ j →
      ∃ a' b' : Nat, a' ≤ K ∧ b' < 3 ^ a' ∧
        ∀ n : Nat, 1 ≤ n → g (2 ^ j * n + d) = g (3 ^ a' * n + b') := by
    intro j
    induction j with
    | zero =>
      intro d hd
      have hd0 : d = 0 := by omega
      subst hd0
      obtain ⟨a', b', ha', hb', hbr⟩ := hker 0 0 (by decide)
      exact ⟨a', b', ha', hb', fun n hn => by simpa using hbr n hn⟩
    | succ j ih =>
      intro d hd
      have h2j_pos : 1 ≤ 2 ^ j := Nat.pow_pos (by decide)
      let q := d / 2 ^ j
      let r := d % 2 ^ j
      have hr_lt : r < 2 ^ j := Nat.mod_lt d h2j_pos
      have hq_cases : q = 0 ∨ q = 1 := by
        have hlt2 : d < 2 * 2 ^ j := by
          rw [Nat.pow_succ, Nat.mul_comm] at hd; exact hd
        have hq2 : q < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm 2 (2 ^ j)] at hlt2; exact hlt2)
        by_cases hq0 : q = 0
        · exact Or.inl hq0
        · exact Or.inr (Nat.le_antisymm (Nat.lt_succ_iff.mp hq2) (Nat.pos_of_ne_zero hq0))
      obtain ⟨a0, b0, _ha0, hb0, hbr0⟩ := ih r hr_lt
      have hsplit : ∀ n : Nat, 2 ^ (j + 1) * n + d = 2 ^ j * (2 * n + q) + r := by
        intro n
        have hpow : 2 ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ 2 j
        have hdiv : d = 2 ^ j * q + r := by dsimp only [q, r]; rw [Nat.div_add_mod]
        rw [hpow, hdiv, Nat.mul_add, Nat.mul_assoc]
        omega
      rcases hq_cases with hq0 | hq1
      · have hbr_n : ∀ n : Nat, 1 ≤ n → g (2 ^ (j + 1) * n + d) = g (3 ^ a0 * (2 * n) + b0) := by
          intro n hn
          rw [hsplit n, hq0, Nat.add_zero]
          exact hbr0 (2 * n) (by omega)
        by_cases hb0_par : b0 % 2 = 0
        · obtain ⟨hb', _, heq', _⟩ := (hclosure a0 b0 hb0).1 hb0_par
          obtain ⟨a', b', ha', hb'', hfin⟩ := hker a0 (b0 / 2) hb'
          exact ⟨a', b', ha', hb'', fun n hn => by
            rw [hbr_n n hn, heq' n hn, hfin n hn]⟩
        · have hb0_odd : b0 % 2 = 1 := by omega
          obtain ⟨hb', _, heq', _⟩ := (hclosure a0 b0 hb0).2 hb0_odd
          obtain ⟨a', b', ha', hb'', hfin⟩ := hker (a0 + 1) ((3 * b0 + 1) / 2) hb'
          exact ⟨a', b', ha', hb'', fun n hn => by
            rw [hbr_n n hn, heq' n hn, hfin n hn]⟩
      · have hbr_n : ∀ n : Nat, 1 ≤ n → g (2 ^ (j + 1) * n + d) = g (3 ^ a0 * (2 * n + 1) + b0) := by
          intro n hn
          rw [hsplit n, hq1]
          exact hbr0 (2 * n + 1) (by omega)
        by_cases hb0_par : b0 % 2 = 0
        · obtain ⟨_, hb', _, heq'⟩ := (hclosure a0 b0 hb0).1 hb0_par
          obtain ⟨a', b', ha', hb'', hfin⟩ := hker (a0 + 1) ((3 ^ (a0 + 1) + 3 * b0 + 1) / 2) hb'
          exact ⟨a', b', ha', hb'', fun n hn => by
            rw [hbr_n n hn, heq', hfin n hn]⟩
        · have hb0_odd : b0 % 2 = 1 := by omega
          obtain ⟨_, hb', _, heq'⟩ := (hclosure a0 b0 hb0).2 hb0_odd
          obtain ⟨a', b', ha', hb'', hfin⟩ := hker a0 ((3 ^ a0 + b0) / 2) hb'
          exact ⟨a', b', ha', hb'', fun n hn => by
            rw [hbr_n n hn, heq' n hn, hfin n hn]⟩
  intro c
  induction c using Nat.strongRecOn with
  | _ c ih =>
    intro d hd
    by_cases hcM : c ≤ M
    · exact ⟨c, d, hcM, hd, fun _ _ => rfl⟩
    · have hMc : M < c := by omega
      let rep : Nat → Nat × Nat := fun j =>
        if hj : j ≤ M then
          let r := d % 2 ^ j
          have hr : r < 2 ^ j := Nat.mod_lt d (Nat.pow_pos (by decide))
          let hex := h2_to_3 j r hr
          (Classical.choose hex, Classical.choose (Classical.choose_spec hex))
        else (0, 0)
      have hrep_spec : ∀ j : Nat, j ≤ M →
          (rep j).1 ≤ K ∧ (rep j).2 < 3 ^ (rep j).1 ∧
          ∀ n : Nat, 1 ≤ n → g (2 ^ j * n + d % 2 ^ j) = g (3 ^ (rep j).1 * n + (rep j).2) := by
        intro j hj
        dsimp only [rep]
        rw [dif_pos hj]
        have hr : d % 2 ^ j < 2 ^ j := Nat.mod_lt d (Nat.pow_pos (by decide))
        exact Classical.choose_spec (Classical.choose_spec (h2_to_3 j (d % 2 ^ j) hr))
      let f : Nat → Nat := fun j => rank3Pair (rep j).1 (rep j).2
      have hf_lt : ∀ j : Nat, j ≤ M → f j < M := by
        intro j hj
        obtain ⟨ha', hb', _⟩ := hrep_spec j hj
        exact rank3Pair_lt ha' hb'
      obtain ⟨j1, j2, hj12, hj2M, hfeq⟩ := pigeonhole_nat_s5a M f hf_lt
      have hj1M : j1 ≤ M := Nat.le_trans (Nat.le_of_lt hj12) hj2M
      obtain ⟨_, hb1, hbr1⟩ := hrep_spec j1 hj1M
      obtain ⟨_, hb2, hbr2⟩ := hrep_spec j2 hj2M
      obtain ⟨ha_eq, hb_eq⟩ := rank3Pair_inj hb1 hb2 hfeq
      have hagree : ∀ n : Nat, 1 ≤ n →
          g (2 ^ j2 * n + d % 2 ^ j2) = g (2 ^ j1 * n + d % 2 ^ j1) := by
        intro n hn
        rw [hbr2 n hn, hbr1 n hn, ha_eq, hb_eq]
      let q := d / 2 ^ j2
      let r2 := d % 2 ^ j2
      let r1 := d % 2 ^ j1
      let c' := j1 + (c - j2)
      let d' := 2 ^ j1 * q + r1
      have hc'_lt : c' < c := by dsimp only [c']; omega
      have h2j1_pos : 1 ≤ 2 ^ j1 := Nat.pow_pos (by decide)
      have h2j2_pos : 1 ≤ 2 ^ j2 := Nat.pow_pos (by decide)
      have hpow_split : 2 ^ c = 2 ^ j2 * 2 ^ (c - j2) := by
        rw [← Nat.pow_add, show j2 + (c - j2) = c by omega]
      have hq_lt : q < 2 ^ (c - j2) := by
        apply Nat.div_lt_of_lt_mul
        rw [← hpow_split]
        exact hd
      have hd'_lt : d' < 2 ^ c' := by
        dsimp only [d', c']
        rw [Nat.pow_add]
        have hr1_lt : r1 < 2 ^ j1 := Nat.mod_lt d h2j1_pos
        have hq1 : q + 1 ≤ 2 ^ (c - j2) := hq_lt
        have hmul : 2 ^ j1 * (q + 1) ≤ 2 ^ j1 * 2 ^ (c - j2) := Nat.mul_le_mul_left _ hq1
        rw [Nat.mul_add, Nat.mul_one] at hmul
        omega
      obtain ⟨a', b', ha', hb', hrec⟩ := ih c' hc'_lt d' hd'_lt
      refine ⟨a', b', ha', hb', fun n hn => ?_⟩
      have h1 : 2 ^ c * n + d = 2 ^ j2 * (2 ^ (c - j2) * n + q) + r2 := by
        have hdiv : d = 2 ^ j2 * q + r2 := by dsimp only [q, r2]; rw [Nat.div_add_mod]
        rw [hpow_split, hdiv, Nat.mul_add, Nat.mul_assoc]
        omega
      have h2 : 2 ^ j1 * (2 ^ (c - j2) * n + q) + r1 = 2 ^ c' * n + d' := by
        dsimp only [c', d']
        rw [Nat.pow_add, Nat.mul_add, Nat.mul_assoc]
        omega
      have harg_pos : 1 ≤ 2 ^ (c - j2) * n + q :=
        Nat.le_trans (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) hn) (Nat.le_add_right _ q)
      rw [h1, hagree _ harg_pos, h2, hrec n hn]

private theorem dag_1_to_8 {α : Type _} (g : Nat → α)
    (heven : ∀ m : Nat, 1 ≤ m → g (2 * m) = g m)
    (hodd : ∀ m : Nat, g (2 * m + 1) = g (3 * m + 2)) :
    g 2 = g 1 ∧ g 3 = g 1 ∧ g 4 = g 1 ∧ g 5 = g 1 ∧ g 6 = g 1 ∧ g 7 = g 1 ∧ g 8 = g 1 := by
  have hg2 : g 2 = g 1 := heven 1 (by decide)
  have hg4 : g 4 = g 1 := by rw [show (4 : Nat) = 2 * 2 by rfl, heven 2 (by decide), hg2]
  have hg8 : g 8 = g 1 := by rw [show (8 : Nat) = 2 * 4 by rfl, heven 4 (by decide), hg4]
  have hg5 : g 5 = g 1 := by rw [show (5 : Nat) = 2 * 2 + 1 by rfl, hodd 2, hg8]
  have hg3 : g 3 = g 1 := by rw [show (3 : Nat) = 2 * 1 + 1 by rfl, hodd 1, hg5]
  have hg6 : g 6 = g 1 := by rw [show (6 : Nat) = 2 * 3 by rfl, heven 3 (by decide), hg3]
  have hg10 : g 10 = g 1 := by rw [show (10 : Nat) = 2 * 5 by rfl, heven 5 (by decide), hg5]
  have hg20 : g 20 = g 1 := by rw [show (20 : Nat) = 2 * 10 by rfl, heven 10 (by decide), hg10]
  have hg13 : g 13 = g 1 := by rw [show (13 : Nat) = 2 * 6 + 1 by rfl, hodd 6, hg20]
  have hg26 : g 26 = g 1 := by rw [show (26 : Nat) = 2 * 13 by rfl, heven 13 (by decide), hg13]
  have hg17 : g 17 = g 1 := by rw [show (17 : Nat) = 2 * 8 + 1 by rfl, hodd 8, hg26]
  have hg11 : g 11 = g 1 := by rw [show (11 : Nat) = 2 * 5 + 1 by rfl, hodd 5, hg17]
  have hg7 : g 7 = g 1 := by rw [show (7 : Nat) = 2 * 3 + 1 by rfl, hodd 3, hg11]
  exact ⟨hg2, hg3, hg4, hg5, hg6, hg7, hg8⟩

/-- **`S5-A1.3` (Part b)**: Non-exhaustive `K = 1` finite `3`-kernel collapse
    via `1..8` `T`-DAG + `3^2 = 9` `Nat.strongRecOn`. -/
theorem coupled_depth1_threeKernel_collapse {α : Type _} (g : Nat → α)
    (heven : ∀ m : Nat, 1 ≤ m → g (2 * m) = g m)
    (hodd : ∀ m : Nat, g (2 * m + 1) = g (3 * m + 2))
    (hker : HasFiniteThreeKernelDepth 1 g) :
    ∀ n : Nat, 1 ≤ n → g n = g 1 := by
  obtain ⟨hg2, hg3, hg4, hg5, hg6, hg7, hg8⟩ := dag_1_to_8 g heven hodd
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    by_cases hlt9 : n < 9
    · have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
      rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · rfl
      · exact hg2
      · exact hg3
      · exact hg4
      · exact hg5
      · exact hg6
      · exact hg7
      · exact hg8
    · let q := n / 9
      let b := n % 9
      have hq1 : 1 ≤ q := by dsimp only [q]; omega
      have hb_lt : b < 3 ^ 2 := by dsimp only [b]; omega
      have hn_eq : n = 3 ^ 2 * q + b := by dsimp only [q, b]; omega
      obtain ⟨a', b', ha', hb', hbranch⟩ := hker 2 b hb_lt
      have heq := hbranch q hq1
      have h3a_le : 3 ^ a' ≤ 3 := by
        have : a' = 0 ∨ a' = 1 := by omega
        rcases this with rfl|rfl <;> decide
      have h1_le : 1 ≤ 3 ^ a' * q + b' := by
        have := Nat.mul_pos (pow3_pos_s5a a') hq1
        omega
      have hlt_n : 3 ^ a' * q + b' < n := by
        have hmul : 3 ^ a' * q ≤ 3 * q := Nat.mul_le_mul_right q h3a_le
        have hb'_lt3 : b' < 3 := by
          have : 3 ^ a' ≤ 3 := h3a_le
          omega
        omega
      rw [hn_eq, heq]
      exact ih (3 ^ a' * q + b') hlt_n h1_le

/-- **`S5-A1.3` (Part c)**: Non-exhaustive `K = 2` finite `3`-kernel collapse
    via `1..26` `T`-DAG (`max = 80`) + `3^3 = 27` `Nat.strongRecOn`. -/
theorem coupled_depth2_threeKernel_collapse {α : Type _} (g : Nat → α)
    (heven : ∀ m : Nat, 1 ≤ m → g (2 * m) = g m)
    (hodd : ∀ m : Nat, g (2 * m + 1) = g (3 * m + 2))
    (hker : HasFiniteThreeKernelDepth 2 g) :
    ∀ n : Nat, 1 ≤ n → g n = g 1 := by
  have hg2 : g 2 = g 1 := heven 1 (by decide)
  have hg4 : g 4 = g 1 := by rw [show (4 : Nat) = 2 * 2 by rfl, heven 2 (by decide), hg2]
  have hg8 : g 8 = g 1 := by rw [show (8 : Nat) = 2 * 4 by rfl, heven 4 (by decide), hg4]
  have hg5 : g 5 = g 1 := by rw [show (5 : Nat) = 2 * 2 + 1 by rfl, hodd 2, hg8]
  have hg3 : g 3 = g 1 := by rw [show (3 : Nat) = 2 * 1 + 1 by rfl, hodd 1, hg5]
  have hg6 : g 6 = g 1 := by rw [show (6 : Nat) = 2 * 3 by rfl, heven 3 (by decide), hg3]
  have hg10 : g 10 = g 1 := by rw [show (10 : Nat) = 2 * 5 by rfl, heven 5 (by decide), hg5]
  have hg20 : g 20 = g 1 := by rw [show (20 : Nat) = 2 * 10 by rfl, heven 10 (by decide), hg10]
  have hg13 : g 13 = g 1 := by rw [show (13 : Nat) = 2 * 6 + 1 by rfl, hodd 6, hg20]
  have hg26 : g 26 = g 1 := by rw [show (26 : Nat) = 2 * 13 by rfl, heven 13 (by decide), hg13]
  have hg17 : g 17 = g 1 := by rw [show (17 : Nat) = 2 * 8 + 1 by rfl, hodd 8, hg26]
  have hg11 : g 11 = g 1 := by rw [show (11 : Nat) = 2 * 5 + 1 by rfl, hodd 5, hg17]
  have hg7 : g 7 = g 1 := by rw [show (7 : Nat) = 2 * 3 + 1 by rfl, hodd 3, hg11]
  have hg14 : g 14 = g 1 := by rw [show (14 : Nat) = 2 * 7 by rfl, heven 7 (by decide), hg7]
  have hg9 : g 9 = g 1 := by rw [show (9 : Nat) = 2 * 4 + 1 by rfl, hodd 4, hg14]
  have hg12 : g 12 = g 1 := by rw [show (12 : Nat) = 2 * 6 by rfl, heven 6 (by decide), hg6]
  have hg40 : g 40 = g 1 := by rw [show (40 : Nat) = 2 * 20 by rfl, heven 20 (by decide), hg20]
  have hg80 : g 80 = g 1 := by rw [show (80 : Nat) = 2 * 40 by rfl, heven 40 (by decide), hg40]
  have hg53 : g 53 = g 1 := by rw [show (53 : Nat) = 2 * 26 + 1 by rfl, hodd 26, hg80]
  have hg35 : g 35 = g 1 := by rw [show (35 : Nat) = 2 * 17 + 1 by rfl, hodd 17, hg53]
  have hg23 : g 23 = g 1 := by rw [show (23 : Nat) = 2 * 11 + 1 by rfl, hodd 11, hg35]
  have hg15 : g 15 = g 1 := by rw [show (15 : Nat) = 2 * 7 + 1 by rfl, hodd 7, hg23]
  have hg16 : g 16 = g 1 := by rw [show (16 : Nat) = 2 * 8 by rfl, heven 8 (by decide), hg8]
  have hg18 : g 18 = g 1 := by rw [show (18 : Nat) = 2 * 9 by rfl, heven 9 (by decide), hg9]
  have hg22 : g 22 = g 1 := by rw [show (22 : Nat) = 2 * 11 by rfl, heven 11 (by decide), hg11]
  have hg44 : g 44 = g 1 := by rw [show (44 : Nat) = 2 * 22 by rfl, heven 22 (by decide), hg22]
  have hg29 : g 29 = g 1 := by rw [show (29 : Nat) = 2 * 14 + 1 by rfl, hodd 14, hg44]
  have hg19 : g 19 = g 1 := by rw [show (19 : Nat) = 2 * 9 + 1 by rfl, hodd 9, hg29]
  have hg32 : g 32 = g 1 := by rw [show (32 : Nat) = 2 * 16 by rfl, heven 16 (by decide), hg16]
  have hg21 : g 21 = g 1 := by rw [show (21 : Nat) = 2 * 10 + 1 by rfl, hodd 10, hg32]
  have hg24 : g 24 = g 1 := by rw [show (24 : Nat) = 2 * 12 by rfl, heven 12 (by decide), hg12]
  have hg38 : g 38 = g 1 := by rw [show (38 : Nat) = 2 * 19 by rfl, heven 19 (by decide), hg19]
  have hg25 : g 25 = g 1 := by rw [show (25 : Nat) = 2 * 12 + 1 by rfl, hodd 12, hg38]
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    by_cases hlt27 : n < 27
    · have hcases :
          n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨
          n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨
          n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 := by omega
      rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
        rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · rfl
      · exact hg2
      · exact hg3
      · exact hg4
      · exact hg5
      · exact hg6
      · exact hg7
      · exact hg8
      · exact hg9
      · exact hg10
      · exact hg11
      · exact hg12
      · exact hg13
      · exact hg14
      · exact hg15
      · exact hg16
      · exact hg17
      · exact hg18
      · exact hg19
      · exact hg20
      · exact hg21
      · exact hg22
      · exact hg23
      · exact hg24
      · exact hg25
      · exact hg26
    · let q := n / 27
      let b := n % 27
      have hq1 : 1 ≤ q := by dsimp only [q]; omega
      have hb_lt : b < 3 ^ 3 := by dsimp only [b]; omega
      have hn_eq : n = 3 ^ 3 * q + b := by dsimp only [q, b]; omega
      obtain ⟨a', b', ha', hb', hbranch⟩ := hker 3 b hb_lt
      have heq := hbranch q hq1
      have h3a_le : 3 ^ a' ≤ 9 := by
        have : a' = 0 ∨ a' = 1 ∨ a' = 2 := by omega
        rcases this with rfl|rfl|rfl <;> decide
      have h1_le : 1 ≤ 3 ^ a' * q + b' := by
        have := Nat.mul_pos (pow3_pos_s5a a') hq1
        omega
      have hlt_n : 3 ^ a' * q + b' < n := by
        have hmul : 3 ^ a' * q ≤ 9 * q := Nat.mul_le_mul_right q h3a_le
        have hb'_lt9 : b' < 9 := by
          have : 3 ^ a' ≤ 9 := h3a_le
          omega
        omega
      rw [hn_eq, heq]
      exact ih (3 ^ a' * q + b') hlt_n h1_le

/-! ## Part 3 (`S5-A2.1`): Finite `𝔽₂`-Hankel Rank Collapse -/

private def winPack2 (g : FPS2) : Nat → Nat → Nat
  | 0, _ => 0
  | d + 1, n => winPack2 g d n + (if g (n + d) then 2 ^ d else 0)

private theorem winPack2_lt (g : FPS2) : ∀ d n : Nat, winPack2 g d n < 2 ^ d
  | 0, _ => by simp [winPack2]
  | d + 1, n => by
    have ih := winPack2_lt g d n
    simp only [winPack2, Nat.pow_succ]
    by_cases hg : g (n + d) = true
    · simp [hg]; omega
    · have hfalse : g (n + d) = false := by cases h : g (n + d) <;> simp_all
      simp [hfalse]; omega

private theorem winPack2_eq_imp (g : FPS2) :
    ∀ (d i j : Nat), winPack2 g d i = winPack2 g d j → ∀ k : Nat, k < d → g (i + k) = g (j + k)
  | 0, _, _, _, _, hk => by omega
  | d + 1, i, j, heq, k, hk => by
    simp only [winPack2] at heq
    have hi := winPack2_lt g d i
    have hj := winPack2_lt g d j
    have hlow : winPack2 g d i = winPack2 g d j := by
      by_cases hgi : g (i + d) = true <;> by_cases hgj : g (j + d) = true <;> simp_all <;> omega
    have hlast : g (i + d) = g (j + d) := by
      by_cases hgi : g (i + d) = true <;> by_cases hgj : g (j + d) = true
      · exact hgi.trans hgj.symm
      · have : g (j + d) = false := by cases h : g (j + d) <;> simp_all
        simp [hgi, this] at heq; omega
      · have : g (i + d) = false := by cases h : g (i + d) <;> simp_all
        simp [this, hgj] at heq; omega
      · have hi_f : g (i + d) = false := by cases h : g (i + d) <;> simp_all
        have hj_f : g (j + d) = false := by cases h : g (j + d) <;> simp_all
        exact hi_f.trans hj_f.symm
    by_cases hkd : k < d
    · exact winPack2_eq_imp g d i j hlow k hkd
    · have hkeq : k = d := by omega
      subst hkeq; exact hlast

private theorem xorFin_congr :
    ∀ (d : Nat) (f1 f2 : Nat → Bool), (∀ j : Nat, j < d → f1 j = f2 j) → xorFin d f1 = xorFin d f2
  | 0, _, _, _ => rfl
  | d + 1, f1, f2, h => by
    simp only [xorFin]
    rw [xorFin_congr d f1 f2 (fun j hj => h j (by omega)), h d (by omega)]

/-- **`S5-A2.1`**: Any `FPS2.CollatzEq` solution with finite `𝔽₂`-Hankel rank collapses globally. -/
theorem fps2_finite_hankel_rank_collapse (R : Nat) (g : FPS2)
    (hg0 : g 0 = false) (heq : FPS2.CollatzEq g) (hrank : HasFiniteHankelRank2 R g) :
    ∀ n : Nat, 1 ≤ n → g n = g 1 := by
  obtain ⟨d, N₀, c, hd1, _hdR, hrec⟩ := hrank
  let f : Nat → Nat := fun t => winPack2 g d (N₀ + t)
  have hf_lt : ∀ t : Nat, t ≤ 2 ^ d → f t < 2 ^ d := fun t _ => winPack2_lt g d (N₀ + t)
  obtain ⟨t1, t2, ht12, _ht2, hpack⟩ := pigeonhole_nat_s5a (2 ^ d) f hf_lt
  have hwin := winPack2_eq_imp g d (N₀ + t1) (N₀ + t2) hpack
  have hshift : ∀ t : Nat, g (N₀ + t1 + t) = g (N₀ + t2 + t) := by
    intro t
    induction t using Nat.strongRecOn with
    | _ t ih =>
      by_cases htd : t < d
      · simpa [Nat.add_assoc] using hwin t htd
      · have h1 : N₀ + t1 + t = (N₀ + t1 + (t - d)) + d := by omega
        have h2 : N₀ + t2 + t = (N₀ + t2 + (t - d)) + d := by omega
        rw [h1, h2, hrec (N₀ + t1 + (t - d)) (by omega), hrec (N₀ + t2 + (t - d)) (by omega)]
        apply xorFin_congr d
        intro j hj
        have hlt_t : t - d + j < t := by omega
        have hij := ih (t - d + j) hlt_t
        have ha1 : N₀ + t1 + (t - d) + j = N₀ + t1 + (t - d + j) := by omega
        have ha2 : N₀ + t2 + (t - d) + j = N₀ + t2 + (t - d + j) := by omega
        rw [ha1, ha2, hij]
  let P := t2 - t1
  have hP_pos : 1 ≤ P := by dsimp only [P]; omega
  have hper : ∀ n : Nat, N₀ + t1 ≤ n → g (n + P) = g n := by
    intro n hn
    have h1 : n = N₀ + t1 + (n - (N₀ + t1)) := by omega
    have h2 : n + P = N₀ + t2 + (n - (N₀ + t1)) := by dsimp only [P]; omega
    rw [h2, ← hshift (n - (N₀ + t1)), ← h1]
  exact FPS2.collatzEq_eventuallyPeriodic_const g hg0 heq hP_pos hper

/-! ## Part 4 (`S5-A2.2`): Arbitrary-`deg Q` Order-1 Mahler `(1 + z)` Recurrence Collapse -/

private theorem exists_pow2_sandwich (m : Nat) (hm : 1 ≤ m) :
    ∃ b : Nat, m ≤ 2 ^ b ∧ 2 ^ b < 2 * m := by
  induction m using Nat.strongRecOn with
  | _ m _ih =>
    let P : Nat → Prop := fun b => m ≤ 2 ^ b
    have hex : ∃ b : Nat, P b := ⟨m, Nat.le_of_lt (pow2_gt_self_s5a m)⟩
    have hmin : ∃ b : Nat, P b ∧ ∀ b' < b, ¬ P b' := by
      classical
      obtain ⟨b, hb⟩ := hex
      induction b using Nat.strongRecOn with
      | _ b ihb =>
        by_cases hprev : ∃ b' < b, P b'
        · obtain ⟨b', hb'lt, hb'⟩ := hprev
          exact ihb b' hb'lt hb'
        · exact ⟨b, hb, fun b' hb'lt hP => hprev ⟨b', hb'lt, hP⟩⟩
    obtain ⟨b, hb_ge, hb_min⟩ := hmin
    refine ⟨b, hb_ge, ?_⟩
    cases b with
    | zero => change m ≤ 1 at hb_ge; omega
    | succ b' =>
      have hnot : ¬ (m ≤ 2 ^ b') := hb_min b' (by omega)
      rw [Nat.pow_succ, Nat.mul_comm]
      omega

/-- **`S5-A2.2` (Part a)**: Multiplicative `2^k / 3^l` interval-overlap lemma in pure `Nat`. -/
theorem pow2_pow3_interval_overlap (x : Nat) (hx : 1 ≤ x) :
    ∃ k l : Nat, 1 ≤ l ∧
      ((2 ^ k < 3 ^ l ∧ 3 ^ l * x < 2 ^ k * (x + 1)) ∨
       (3 ^ l < 2 ^ k ∧ 2 ^ k * x < 3 ^ l * (x + 1))) := by
  classical
  let b : Nat → Nat := fun j => Classical.choose (exists_pow2_sandwich (3 ^ j) (pow3_pos_s5a j))
  have hb_spec : ∀ j : Nat, 3 ^ j ≤ 2 ^ b j ∧ 2 ^ b j < 2 * 3 ^ j :=
    fun j => Classical.choose_spec (exists_pow2_sandwich (3 ^ j) (pow3_pos_s5a j))
  let bucket : Nat → Nat := fun j => ((x + 1) * (2 ^ b j - 3 ^ j)) / 3 ^ j
  have hbucket_lt : ∀ j : Nat, j ≤ x + 1 → bucket j < x + 1 := by
    intro j _
    dsimp only [bucket]
    apply Nat.div_lt_of_lt_mul
    have hdiff : 2 ^ b j - 3 ^ j < 3 ^ j := by have := hb_spec j; omega
    have hmul : (x + 1) * (2 ^ b j - 3 ^ j) < (x + 1) * 3 ^ j :=
      Nat.mul_lt_mul_of_pos_left hdiff (by omega)
    rwa [Nat.mul_comm (3 ^ j) (x + 1)]
  obtain ⟨j1, j2, hj12, _hj2, hbeq⟩ := pigeonhole_nat_s5a (x + 1) bucket hbucket_lt
  let l := j2 - j1
  have hl_pos : 1 ≤ l := by omega
  have hb12 : b j1 < b j2 := by
    have hs1 := (hb_spec j1).2
    have hs2 := (hb_spec j2).1
    have h3le : 2 * 3 ^ j1 < 3 ^ j2 := by
      have hp : 3 ^ (j1 + 1) ≤ 3 ^ j2 := Nat.pow_le_pow_right (by decide : 0 < 3) hj12
      rw [Nat.pow_succ] at hp
      have := pow3_pos_s5a j1
      omega
    have hpow_lt : 2 ^ b j1 < 2 ^ b j2 := by omega
    by_cases hle : b j2 ≤ b j1
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) hle
      omega
    · omega
  let k := b j2 - b j1
  have hj2_eq : j2 = j1 + l := by dsimp only [l]; omega
  have hb2_eq : b j2 = b j1 + k := by dsimp only [k]; omega
  have h3_pow : 3 ^ j2 = 3 ^ j1 * 3 ^ l := by rw [hj2_eq, Nat.pow_add]
  have h2_pow : 2 ^ b j2 = 2 ^ b j1 * 2 ^ k := by rw [hb2_eq, Nat.pow_add]
  let q := bucket j1
  have hq1_lo : q * 3 ^ j1 ≤ (x + 1) * (2 ^ b j1 - 3 ^ j1) := by
    dsimp only [q, bucket]
    exact Nat.div_mul_le_self _ _
  have hq1_hi : (x + 1) * (2 ^ b j1 - 3 ^ j1) < q * 3 ^ j1 + 3 ^ j1 := by
    have hdiv := Nat.div_add_mod ((x + 1) * (2 ^ b j1 - 3 ^ j1)) (3 ^ j1)
    have hmod := Nat.mod_lt ((x + 1) * (2 ^ b j1 - 3 ^ j1)) (pow3_pos_s5a j1)
    have hq_def : q * 3 ^ j1 + ((x + 1) * (2 ^ b j1 - 3 ^ j1)) % 3 ^ j1 =
        (x + 1) * (2 ^ b j1 - 3 ^ j1) := by
      dsimp only [q, bucket]; rw [Nat.mul_comm _ (3 ^ j1)]; exact hdiv
    omega
  have hq2_lo : q * 3 ^ j2 ≤ (x + 1) * (2 ^ b j2 - 3 ^ j2) := by
    dsimp only [q]; rw [hbeq]
    dsimp only [bucket]
    exact Nat.div_mul_le_self _ _
  have hq2_hi : (x + 1) * (2 ^ b j2 - 3 ^ j2) < q * 3 ^ j2 + 3 ^ j2 := by
    have hdiv := Nat.div_add_mod ((x + 1) * (2 ^ b j2 - 3 ^ j2)) (3 ^ j2)
    have hmod := Nat.mod_lt ((x + 1) * (2 ^ b j2 - 3 ^ j2)) (pow3_pos_s5a j2)
    have hq_def : q * 3 ^ j2 + ((x + 1) * (2 ^ b j2 - 3 ^ j2)) % 3 ^ j2 =
        (x + 1) * (2 ^ b j2 - 3 ^ j2) := by
      dsimp only [q]; rw [hbeq]; dsimp only [bucket]
      rw [Nat.mul_comm _ (3 ^ j2)]; exact hdiv
    omega
  have hq1_lo' : q * 3 ^ j2 ≤ (x + 1) * (3 ^ l * 2 ^ b j1 - 3 ^ j2) := by
    have h1 := Nat.mul_le_mul_right (3 ^ l) hq1_lo
    have h3_eq1 : q * 3 ^ j1 * 3 ^ l = q * 3 ^ j2 := by rw [h3_pow]; ac_rfl
    have h3_eq2 : (x + 1) * (2 ^ b j1 - 3 ^ j1) * 3 ^ l = (x + 1) * (3 ^ l * 2 ^ b j1 - 3 ^ j2) := by
      rw [Nat.mul_assoc, Nat.mul_sub_right_distrib, h3_pow]
      have hcomm : 2 ^ b j1 * 3 ^ l = 3 ^ l * 2 ^ b j1 := by ac_rfl
      rw [hcomm, Nat.mul_comm (3 ^ j1) (3 ^ l)]
    rw [h3_eq1, h3_eq2] at h1
    exact h1
  have hq1_hi' : (x + 1) * (3 ^ l * 2 ^ b j1 - 3 ^ j2) < q * 3 ^ j2 + 3 ^ j2 := by
    have h1 := Nat.mul_lt_mul_of_pos_right hq1_hi (pow3_pos_s5a l)
    have h3_eq1 : (q * 3 ^ j1 + 3 ^ j1) * 3 ^ l = q * 3 ^ j2 + 3 ^ j2 := by
      rw [Nat.add_mul, Nat.mul_assoc, ← h3_pow]
    have h3_eq2 : (x + 1) * (2 ^ b j1 - 3 ^ j1) * 3 ^ l = (x + 1) * (3 ^ l * 2 ^ b j1 - 3 ^ j2) := by
      rw [Nat.mul_assoc, Nat.mul_sub_right_distrib, h3_pow]
      have hcomm : 2 ^ b j1 * 3 ^ l = 3 ^ l * 2 ^ b j1 := by ac_rfl
      rw [hcomm, Nat.mul_comm (3 ^ j1) (3 ^ l)]
    rw [h3_eq1, h3_eq2] at h1
    exact h1
  have hne : 2 ^ k ≠ 3 ^ l := by
    intro heq
    have h3dvd : 3 ∣ 3 ^ l := by
      have : l = (l - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 3 _
    rw [← heq] at h3dvd
    have := pow2_mod3_ne0_s5a k
    omega
  refine ⟨k, l, hl_pos, ?_⟩
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · left
    refine ⟨hlt, ?_⟩
    have h3_ge : 3 ^ j2 ≤ 3 ^ l * 2 ^ b j1 := by
      rw [h3_pow, Nat.mul_comm (3 ^ j1) (3 ^ l)]
      exact Nat.mul_le_mul_left (3 ^ l) (hb_spec j1).1
    have h2_ge : 3 ^ j2 ≤ 2 ^ b j2 := (hb_spec j2).1
    have hle_b : 2 ^ b j2 ≤ 3 ^ l * 2 ^ b j1 := by
      rw [h2_pow, Nat.mul_comm (3 ^ l) (2 ^ b j1)]
      exact Nat.mul_le_mul_left (2 ^ b j1) (Nat.le_of_lt hlt)
    have hdiff_lt : (x + 1) * (3 ^ l * 2 ^ b j1 - 2 ^ b j2) < 3 ^ j2 := by
      have hsub1 : (x + 1) * (3 ^ l * 2 ^ b j1 - 3 ^ j2) - (x + 1) * (2 ^ b j2 - 3 ^ j2) < 3 ^ j2 := by
        omega
      have heq_sub : (x + 1) * (3 ^ l * 2 ^ b j1 - 3 ^ j2) - (x + 1) * (2 ^ b j2 - 3 ^ j2) =
          (x + 1) * (3 ^ l * 2 ^ b j1 - 2 ^ b j2) := by
        rw [← Nat.mul_sub_left_distrib]
        congr 1; omega
      rwa [heq_sub] at hsub1
    have hfac : 3 ^ l * 2 ^ b j1 - 2 ^ b j2 = 2 ^ b j1 * (3 ^ l - 2 ^ k) := by
      rw [h2_pow, Nat.mul_sub_left_distrib, Nat.mul_comm (2 ^ b j1) (3 ^ l)]
    have h3_mul : (x + 1) * (3 ^ j1 * (3 ^ l - 2 ^ k)) ≤ (x + 1) * (2 ^ b j1 * (3 ^ l - 2 ^ k)) :=
      Nat.mul_le_mul_left (x + 1) (Nat.mul_le_mul_right (3 ^ l - 2 ^ k) (hb_spec j1).1)
    have hlt_main : 3 ^ j1 * ((x + 1) * (3 ^ l - 2 ^ k)) < 3 ^ j1 * 3 ^ l := by
      have hL : 3 ^ j1 * ((x + 1) * (3 ^ l - 2 ^ k)) = (x + 1) * (3 ^ j1 * (3 ^ l - 2 ^ k)) := by ac_rfl
      rw [hL, ← h3_pow]
      rw [hfac] at hdiff_lt
      omega
    have hred : (x + 1) * (3 ^ l - 2 ^ k) < 3 ^ l := Nat.lt_of_mul_lt_mul_left hlt_main
    have hle_mul : 2 ^ k * (x + 1) ≤ 3 ^ l * (x + 1) := Nat.mul_le_mul_right (x + 1) (Nat.le_of_lt hlt)
    rw [Nat.mul_sub_left_distrib, Nat.mul_comm (x + 1) (3 ^ l), Nat.mul_comm (x + 1) (2 ^ k)] at hred
    rw [Nat.mul_add (3 ^ l) x 1, Nat.mul_one] at hred
    omega
  · right
    refine ⟨hgt, ?_⟩
    have h3_ge : 3 ^ j2 ≤ 3 ^ l * 2 ^ b j1 := by
      rw [h3_pow, Nat.mul_comm (3 ^ j1) (3 ^ l)]
      exact Nat.mul_le_mul_left (3 ^ l) (hb_spec j1).1
    have h2_ge : 3 ^ j2 ≤ 2 ^ b j2 := (hb_spec j2).1
    have hle_b : 3 ^ l * 2 ^ b j1 ≤ 2 ^ b j2 := by
      rw [h2_pow, Nat.mul_comm (3 ^ l) (2 ^ b j1)]
      exact Nat.mul_le_mul_left (2 ^ b j1) (Nat.le_of_lt hgt)
    have hdiff_lt : (x + 1) * (2 ^ b j2 - 3 ^ l * 2 ^ b j1) < 3 ^ j2 := by
      have hsub1 : (x + 1) * (2 ^ b j2 - 3 ^ j2) - (x + 1) * (3 ^ l * 2 ^ b j1 - 3 ^ j2) < 3 ^ j2 := by
        omega
      have heq_sub : (x + 1) * (2 ^ b j2 - 3 ^ j2) - (x + 1) * (3 ^ l * 2 ^ b j1 - 3 ^ j2) =
          (x + 1) * (2 ^ b j2 - 3 ^ l * 2 ^ b j1) := by
        rw [← Nat.mul_sub_left_distrib]
        congr 1; omega
      rwa [heq_sub] at hsub1
    have hfac : 2 ^ b j2 - 3 ^ l * 2 ^ b j1 = 2 ^ b j1 * (2 ^ k - 3 ^ l) := by
      rw [h2_pow, Nat.mul_sub_left_distrib, Nat.mul_comm (3 ^ l) (2 ^ b j1)]
    have h3_mul : (x + 1) * (3 ^ j1 * (2 ^ k - 3 ^ l)) ≤ (x + 1) * (2 ^ b j1 * (2 ^ k - 3 ^ l)) :=
      Nat.mul_le_mul_left (x + 1) (Nat.mul_le_mul_right (2 ^ k - 3 ^ l) (hb_spec j1).1)
    have hlt_main : 3 ^ j1 * ((x + 1) * (2 ^ k - 3 ^ l)) < 3 ^ j1 * 3 ^ l := by
      have hL : 3 ^ j1 * ((x + 1) * (2 ^ k - 3 ^ l)) = (x + 1) * (3 ^ j1 * (2 ^ k - 3 ^ l)) := by ac_rfl
      rw [hL, ← h3_pow]
      rw [hfac] at hdiff_lt
      omega
    have hred : (x + 1) * (2 ^ k - 3 ^ l) < 3 ^ l := Nat.lt_of_mul_lt_mul_left hlt_main
    have hx_le : x * (2 ^ k - 3 ^ l) ≤ (x + 1) * (2 ^ k - 3 ^ l) :=
      Nat.mul_le_mul_right _ (by omega)
    have hredx : x * (2 ^ k - 3 ^ l) < 3 ^ l := Nat.lt_of_le_of_lt hx_le hred
    have hle_mul : 3 ^ l * x ≤ 2 ^ k * x := Nat.mul_le_mul_right x (Nat.le_of_lt hgt)
    rw [Nat.mul_sub_left_distrib, Nat.mul_comm x (2 ^ k), Nat.mul_comm x (3 ^ l)] at hredx
    rw [Nat.mul_add (3 ^ l) x 1, Nat.mul_one]
    omega

/-- **`S5-A2.2` (Part b)**: Any coupled `3n+1` sequence satisfying `g(2m + 1) = g m` for all
    `m ≥ N₀` (arbitrary-degree Mahler polynomial `Q`) collapses globally on `Nat ≥ 1`. -/
theorem coupled_order1_mahler_1_plus_z_collapse {α : Type _} (g : Nat → α) (N₀ : Nat)
    (heven : ∀ m : Nat, 1 ≤ m → g (2 * m) = g m)
    (hodd : ∀ m : Nat, g (2 * m + 1) = g (3 * m + 2))
    (hmahler : ∀ m : Nat, N₀ ≤ m → g (2 * m + 1) = g m) :
    ∀ n : Nat, 1 ≤ n → g n = g 1 := by
  let M := max 1 N₀
  have hM1 : 1 ≤ M := Nat.le_max_left 1 N₀
  have hMN : N₀ ≤ M := Nat.le_max_right 1 N₀
  have h2_const : ∀ k x : Nat, M ≤ x → ∀ r : Nat, r < 2 ^ k → g (2 ^ k * x + r) = g x := by
    intro k
    induction k with
    | zero => intro x _ r hr; have hr0 : r = 0 := by omega
              simp [hr0]
    | succ k ih =>
      intro x hx r hr
      have h2k_pos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
      let q := r / 2 ^ k
      let r' := r % 2 ^ k
      have hr'_lt : r' < 2 ^ k := Nat.mod_lt r h2k_pos
      have hq_cases : q = 0 ∨ q = 1 := by
        have hlt2 : r < 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm] at hr; exact hr
        have hq2 : q < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm 2 (2 ^ k)] at hlt2; exact hlt2)
        by_cases hq0 : q = 0
        · exact Or.inl hq0
        · exact Or.inr (Nat.le_antisymm (Nat.lt_succ_iff.mp hq2) (Nat.pos_of_ne_zero hq0))
      have hsplit : 2 ^ (k + 1) * x + r = 2 ^ k * (2 * x + q) + r' := by
        have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
        have hdiv : r = 2 ^ k * q + r' := by dsimp only [q, r']; rw [Nat.div_add_mod]
        rw [hpow, hdiv, Nat.mul_add, Nat.mul_assoc]
        omega
      rw [hsplit, ih (2 * x + q) (by omega) r' hr'_lt]
      rcases hq_cases with hq0 | hq1
      · rw [hq0, Nat.add_zero]
        exact heven x (by omega)
      · rw [hq1]
        exact hmahler x (by omega)
  have h3_step : ∀ y : Nat, M ≤ y → g (3 * y) = g y ∧ g (3 * y + 1) = g y ∧ g (3 * y + 2) = g y := by
    intro y hy
    have h2 : g (3 * y + 2) = g y := by
      rw [← hodd y]
      exact hmahler y (by omega)
    have h1 : g (3 * y + 1) = g y := by
      have heq : 2 * (3 * y + 1) = 6 * y + 2 := by omega
      rw [← heven (3 * y + 1) (by omega), heq, show 6 * y + 2 = 2 * (3 * y + 1) by omega]
      rw [show 2 * (3 * y + 1) = 3 * (2 * y) + 2 by omega, ← hodd (2 * y)]
      have heq2 : 2 * (2 * y) + 1 = 2 * (2 * y) + 1 := rfl
      rw [hmahler (2 * y) (by omega), heven y (by omega)]
    have h0 : g (3 * y) = g y := by
      have heq : 2 * (3 * y) + 1 = 3 * (2 * y) + 1 := by omega
      rw [← hmahler (3 * y) (by omega), heq]
      have h1' : g (3 * (2 * y) + 1) = g (2 * y) := by
        have hmul : 2 * (3 * (2 * y) + 1) = 3 * (2 * (2 * y)) + 2 := by omega
        rw [← heven (3 * (2 * y) + 1) (by omega), hmul, ← hodd (2 * (2 * y)),
            hmahler (2 * (2 * y)) (by omega), heven (2 * y) (by omega)]
      rw [h1', heven y (by omega)]
    exact ⟨h0, h1, h2⟩
  have h3_const : ∀ l x : Nat, M ≤ x → ∀ r : Nat, r < 3 ^ l → g (3 ^ l * x + r) = g x := by
    intro l
    induction l with
    | zero => intro x _ r hr; have hr0 : r = 0 := by omega
              simp [hr0]
    | succ l ih =>
      intro x hx r hr
      have h3l_pos : 1 ≤ 3 ^ l := pow3_pos_s5a l
      let q := r / 3 ^ l
      let r' := r % 3 ^ l
      have hr'_lt : r' < 3 ^ l := Nat.mod_lt r h3l_pos
      have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 := by
        have hlt3 : r < 3 * 3 ^ l := by rw [Nat.pow_succ, Nat.mul_comm] at hr; exact hr
        have hq3 : q < 3 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm 3 (3 ^ l)] at hlt3; exact hlt3)
        by_cases hq0 : q = 0
        · exact Or.inl hq0
        · by_cases hq1 : q = 1
          · exact Or.inr (Or.inl hq1)
          · exact Or.inr (Or.inr (Nat.le_antisymm (Nat.lt_succ_iff.mp hq3) (by
              have : q ≠ 0 := hq0
              have : q ≠ 1 := hq1
              have : 1 ≤ q := Nat.pos_of_ne_zero hq0
              have : 2 ≤ q := Nat.lt_of_le_of_ne this (Ne.symm hq1)
              exact this)))
      have hsplit : 3 ^ (l + 1) * x + r = 3 ^ l * (3 * x + q) + r' := by
        have hpow : 3 ^ (l + 1) = 3 ^ l * 3 := Nat.pow_succ 3 l
        have hdiv : r = 3 ^ l * q + r' := by dsimp only [q, r']; rw [Nat.div_add_mod]
        rw [hpow, hdiv, Nat.mul_add, Nat.mul_assoc]
        omega
      rw [hsplit, ih (3 * x + q) (by omega) r' hr'_lt]
      rcases hq_cases with hq0 | hq1 | hq2
      · rw [hq0, Nat.add_zero]; exact (h3_step x hx).1
      · rw [hq1]; exact (h3_step x hx).2.1
      · rw [hq2]; exact (h3_step x hx).2.2
  have hstep_one : ∀ x : Nat, M ≤ x → g (x + 1) = g x := by
    intro x hx
    obtain ⟨k, l, _hl, hcases⟩ := pow2_pow3_interval_overlap x (by omega)
    rcases hcases with ⟨hk_lt, h3x_lt⟩ | ⟨hl_lt, h2x_lt⟩
    · have h2x1_lt : 2 ^ k * (x + 1) < 3 ^ l * (x + 1) :=
        Nat.mul_lt_mul_of_pos_right hk_lt (by omega)
      let r := 2 ^ k * (x + 1) - 3 ^ l * x
      have hr_lt : r < 3 ^ l := by
        rw [Nat.mul_add (2 ^ k) x 1, Nat.mul_one] at h2x1_lt h3x_lt
        rw [Nat.mul_add (3 ^ l) x 1, Nat.mul_one] at h2x1_lt
        dsimp only [r]
        rw [Nat.mul_add (2 ^ k) x 1, Nat.mul_one]
        omega
      have hsplit : 2 ^ k * (x + 1) = 3 ^ l * x + r := by dsimp only [r]; omega
      have hg_lhs : g (2 ^ k * (x + 1)) = g (x + 1) := coupled_iter_pow2_s5a g heven k (x + 1) (by omega)
      have hg_rhs : g (3 ^ l * x + r) = g x := h3_const l x hx r hr_lt
      rw [← hg_lhs, hsplit, hg_rhs]
    · have h3x1_lt : 3 ^ l * (x + 1) < 2 ^ k * (x + 1) :=
        Nat.mul_lt_mul_of_pos_right hl_lt (by omega)
      let r := 3 ^ l * (x + 1) - 2 ^ k * x
      have hr_lt : r < 2 ^ k := by
        rw [Nat.mul_add (3 ^ l) x 1, Nat.mul_one] at h3x1_lt h2x_lt
        rw [Nat.mul_add (2 ^ k) x 1, Nat.mul_one] at h3x1_lt
        dsimp only [r]
        rw [Nat.mul_add (3 ^ l) x 1, Nat.mul_one]
        omega
      have hsplit : 3 ^ l * (x + 1) = 2 ^ k * x + r := by dsimp only [r]; omega
      have hg_lhs : g (3 ^ l * (x + 1)) = g (x + 1) := by
        simpa using h3_const l (x + 1) (by omega) 0 (pow3_pos_s5a l)
      have hg_rhs : g (2 ^ k * x + r) = g x := h2_const k x hx r hr_lt
      rw [← hg_lhs, hsplit, hg_rhs]
  have hap : HasConstantTwoAdicAP g := by
    refine ⟨0, 0, M, g M, fun t ht => ?_⟩
    simp only [Nat.pow_zero, Nat.one_mul, Nat.add_zero]
    have hd : ∀ d : Nat, g (M + d) = g M := by
      intro d
      induction d with
      | zero => rfl
      | succ d ih => rw [← Nat.add_assoc, hstep_one (M + d) (by omega), ih]
    have ht_eq : t = M + (t - M) := by omega
    rw [ht_eq]; exact hd (t - M)
  exact coupled_twoAdicAP_const_collapse g heven hodd hap

/-! ## Part 5 (`S5-A2.3`): Additive `(2, 3)`-Mahler & Missing-Residue `3`-Mahler Collapse -/

private theorem fps3_tminusDiffEq_imp_coupled (g : FPS3) (hg0 : g 0 = 0)
    (heq : FPS3.TMinusDiffEq g) :
    (∀ m : Nat, 1 ≤ m → g (2 * m) = g m) ∧
    (∀ m : Nat, g (2 * m + 1) = g (3 * m + 1)) := by
  have _ := hg0
  constructor
  · intro m _hm
    have h := heq (6 * m)
    simp only [FPS3.TMinusDiffEq, FPS3.add, FPS3.frob, FPS3.sub, FPS3.dil2, FPS3.tminus_diff_term] at h
    have h1 : (6 * m) % 3 = 0 := by omega
    have h2 : (6 * m) / 3 = 2 * m := by omega
    have h3 : (2 * m) % 2 = 0 := by omega
    have h4 : (2 * m) / 2 = m := by omega
    have h5 : ¬ (6 * m ≥ 3 ∧ (6 * m) % 2 = 1) := by omega
    simp only [h1, h2, h3, h4, h5, ite_true, ite_false, and_self] at h
    have hz : g (2 * m) - g m + 0 = 0 := h
    clear h h1 h2 h3 h4 h5
    generalize g (2 * m) = a at hz
    generalize g m = b at hz
    revert a b hz; decide
  · intro m
    have h := heq (6 * m + 3)
    simp only [FPS3.TMinusDiffEq, FPS3.add, FPS3.frob, FPS3.sub, FPS3.dil2, FPS3.tminus_diff_term] at h
    have h1 : (6 * m + 3) % 3 = 0 := by omega
    have h2 : (6 * m + 3) / 3 = 2 * m + 1 := by omega
    have h3 : (2 * m + 1) % 2 ≠ 0 := by omega
    have h4 : 6 * m + 3 ≥ 3 ∧ (6 * m + 3) % 2 = 1 := by omega
    have h5 : (6 * m + 3 - 1) / 2 = 3 * m + 1 := by omega
    simp only [h1, h2, h3, h4, h5, ite_true, ite_false, and_self] at h
    have hfin : Fin.ofNat' 3 ((3 * m + 1) * (3 * m + 1 + 1)) = (2 : Fin 3) := by
      apply Fin.ext
      change ((3 * m + 1) * (3 * m + 1 + 1)) % 3 = 2
      have hexp : (3 * m + 1) * (3 * m + 1 + 1) = 3 * (m * (3 * m) + 3 * m) + 2 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_assoc]
        omega
      rw [hexp]; omega
    rw [hfin] at h
    clear h1 h2 h3 h4 h5 hfin
    generalize g (2 * m + 1) = a at h
    generalize g (3 * m + 1) = b at h
    revert a b h; decide

private theorem fps2_coupled_of_eq (g : FPS2) (hg0 : g 0 = false) (heq : FPS2.CollatzEq g) :
    (∀ m : Nat, 1 ≤ m → g (2 * m) = g m) ∧
    (∀ m : Nat, g (2 * m + 1) = g (3 * m + 2)) := by
  have hinv := (FPS2.collatzEq_iff_isTInvariant g hg0).mp heq
  have hc := (isTInvariant_iff_coupled (fun n => g n = true)).mp hinv
  refine ⟨fun m hm => ?_, fun m => ?_⟩
  · have hiff := hc.1 m hm
    cases h2 : g (2 * m) <;> cases h1 : g m <;> simp [h2, h1] at hiff ⊢
  · have hiff := hc.2 m
    cases h2 : g (2 * m + 1) <;> cases h1 : g (3 * m + 2) <;> simp [h2, h1] at hiff ⊢

private theorem xorFin_zero_of_all_false :
    ∀ (k : Nat) (f : Nat → Bool), (∀ j : Nat, j < k → f j = false) → xorFin k f = false
  | 0, _, _ => rfl
  | k + 1, f, hf => by
    simp only [xorFin, xorFin_zero_of_all_false k f (fun j hj => hf j (by omega)), hf k (by omega)]
    rfl

private theorem sumFin3_zero_of_all_zero :
    ∀ (k : Nat) (f : Nat → Fin 3), (∀ j : Nat, j < k → f j = 0) → sumFin3 k f = 0
  | 0, _, _ => rfl
  | k + 1, f, hf => by
    simp only [sumFin3, sumFin3_zero_of_all_zero k f (fun j hj => hf j (by omega)), hf k (by omega)]
    decide

private theorem sub_mod_eq_zero_imp_mod_eq {M t r j : Nat} (hr : r < M)
    (hle : j ≤ M * t + r) (hdiv : (M * t + r - j) % M = 0) :
    j % M = r := by
  have hM_pos : 0 < M := by omega
  have hq : M * t + r - j = M * ((M * t + r - j) / M) := by
    have := Nat.div_add_mod (M * t + r - j) M
    omega
  have hsum : j + M * ((M * t + r - j) / M) = M * t + r := by omega
  have hm := congrArg (· % M) hsum
  dsimp only at hm
  rw [Nat.add_mul_mod_self_left, Nat.mul_comm M t, Nat.add_comm (t * M) r,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr] at hm
  exact hm

/-- **`S5-A2.3` (Part a)**: Additive `(2, 3)`-Mahler collapse in `𝔽₂[[z]]`:
    `G(z) + G(z^2) + G(z^3) = Q(z)` (`deg Q < N₀`). -/
theorem fps2_additive_23_mahler_collapse (N₀ : Nat) (g : FPS2)
    (hg0 : g 0 = false) (heq : FPS2.CollatzEq g)
    (hmahler : ∀ d : Nat, N₀ ≤ d →
      FPS2.add g (FPS2.add (FPS2.frob g) (FPS2.dil3 g)) d = false) :
    ∀ n : Nat, 1 ≤ n → g n = false := by
  obtain ⟨heven, hodd⟩ := fps2_coupled_of_eq g hg0 heq
  let M := max 1 N₀
  have hvan : ∀ n : Nat, M ≤ n → g n = false := by
    intro n hn
    have h6 := hmahler (6 * n) (by omega)
    simp only [FPS2.add, FPS2.frob, FPS2.dil3] at h6
    have a1 : (6 * n) % 2 = 0 := by omega
    have a2 : (6 * n) / 2 = 3 * n := by omega
    have a3 : (6 * n) % 3 = 0 := by omega
    have a4 : (6 * n) / 3 = 2 * n := by omega
    simp only [a1, a2, a3, a4, ite_true] at h6
    have h3n_pos : 1 ≤ 3 * n := by omega
    have h6n_eq : g (6 * n) = g (3 * n) := by
      rw [show 6 * n = 2 * (3 * n) by omega, heven (3 * n) h3n_pos]
    have h2n_eq : g (2 * n) = g n := heven n (by omega)
    rw [h6n_eq, h2n_eq] at h6
    cases h3 : g (3 * n) <;> cases hn_v : g n <;> simp [h3, hn_v] at h6 ⊢
  have hconst := coupled_twoAdicAP_const_collapse g heven hodd
    ⟨0, 0, M, false, fun t ht => by simpa using hvan t ht⟩
  intro n hn
  rw [hconst n hn, ← hconst M (by omega), hvan M (Nat.le_refl M)]

/-- **`S5-A2.3` (Part b)**: Additive `(2, 3)`-Mahler collapse in `𝔽₃[[z]]`
    (both `CollatzDiffEq` and `TMinusDiffEq`). -/
theorem fps3_additive_23_mahler_collapse (N₀ : Nat) (g : FPS3)
    (hg0 : g 0 = 0)
    (hmahler : ∀ d : Nat, N₀ ≤ d →
      FPS3.add g (FPS3.add (FPS3.dil2 g) (FPS3.frob g)) d = 0) :
    (FPS3.CollatzDiffEq g → ∀ n : Nat, 1 ≤ n → g n = 0) ∧
    (FPS3.TMinusDiffEq g → ∀ n : Nat, 1 ≤ n → g n = 0) := by
  have h3n1_zero : ∀ n : Nat, N₀ ≤ n → (∀ m, 1 ≤ m → g (2 * m) = g m) → g (3 * n + 1) = 0 := by
    intro n hn heven
    have h := hmahler (6 * n + 2) (by omega)
    simp only [FPS3.add, FPS3.dil2, FPS3.frob] at h
    have a1 : (6 * n + 2) % 2 = 0 := by omega
    have a2 : (6 * n + 2) / 2 = 3 * n + 1 := by omega
    have a3 : (6 * n + 2) % 3 ≠ 0 := by omega
    simp only [a1, a2, a3, ite_true, ite_false] at h
    have h6n2 : g (6 * n + 2) = g (3 * n + 1) := by
      rw [show 6 * n + 2 = 2 * (3 * n + 1) by omega, heven (3 * n + 1) (by omega)]
    rw [h6n2] at h
    generalize g (3 * n + 1) = v at h
    revert v h; decide
  constructor
  · intro heq
    obtain ⟨heven, hodd⟩ := (FPS3.collatzDiffEq_iff_coupled g hg0).mp heq
    have hap : HasConstantThreeAdicAP g := ⟨1, 1, N₀, 0, fun t ht => by
      simpa using h3n1_zero t ht heven⟩
    have hconst := coupled_threeAdicAP_const_collapse g heven hodd hap
    intro n hn
    rw [hconst n hn, ← hconst (3 * N₀ + 1) (by omega), h3n1_zero N₀ (Nat.le_refl N₀) heven]
  · intro heq
    obtain ⟨heven, hodd⟩ := fps3_tminusDiffEq_imp_coupled g hg0 heq
    have hap : HasConstantThreeAdicAP g := ⟨1, 1, N₀, 0, fun t ht => by
      simpa using h3n1_zero t ht heven⟩
    have hconst := tminus_threeAdicAP_const_collapse g heven hodd hap
    intro n hn
    rw [hconst n hn, ← hconst (3 * N₀ + 1) (by omega), h3n1_zero N₀ (Nat.le_refl N₀) heven]

/-- **`S5-A2.3` (Part c)**: Missing-residue `3`-Mahler collapse in `𝔽₂[[z]]`:
    `G(z) = R(z) * G(z^{3^a}) + Q(z)` (`deg Q < N₀`) with `R` omitting residue `r mod 3^a`. -/
theorem fps2_missing_residue_3mahler_collapse (a r N₀ : Nat) (hr : r < 3 ^ a)
    (g R : FPS2) (hg0 : g 0 = false) (heq : FPS2.CollatzEq g)
    (hmiss : ∀ k : Nat, R (3 ^ a * k + r) = false)
    (hmahler : ∀ d : Nat, N₀ ≤ d → g d = cauchyMul2 R (dilPow32 a g) d) :
    ∀ n : Nat, 1 ≤ n → g n = false := by
  obtain ⟨heven, hodd⟩ := fps2_coupled_of_eq g hg0 heq
  have hap_zero : ∀ t : Nat, N₀ ≤ t → g (3 ^ a * t + r) = false := by
    intro t ht
    have h3a : 1 ≤ 3 ^ a := pow3_pos_s5a a
    have hge : N₀ ≤ 3 ^ a * t + r := by
      have := Nat.le_mul_of_pos_left t h3a
      omega
    rw [hmahler (3 ^ a * t + r) hge]
    apply xorFin_zero_of_all_false
    intro j hj
    dsimp only [dilPow32]
    by_cases hdiv : (3 ^ a * t + r - j) % 3 ^ a = 0
    · have hj_lt : j ≤ 3 ^ a * t + r := by omega
      have hmod : j % 3 ^ a = r := sub_mod_eq_zero_imp_mod_eq hr hj_lt hdiv
      have hsplit : j = 3 ^ a * (j / 3 ^ a) + r := by
        have := Nat.div_add_mod j (3 ^ a)
        omega
      rw [hsplit, hmiss (j / 3 ^ a)]
      rfl
    · simp [hdiv]
  have hconst := coupled_threeAdicAP_const_collapse g heven hodd ⟨a, r, N₀, false, hap_zero⟩
  intro n hn
  have hge1 : 1 ≤ 3 ^ a * (N₀ + 1) + r := by
    have := pow3_pos_s5a a
    have := Nat.le_mul_of_pos_left (N₀ + 1) this
    omega
  rw [hconst n hn, ← hconst (3 ^ a * (N₀ + 1) + r) hge1, hap_zero (N₀ + 1) (by omega)]

/-- **`S5-A2.3` (Part d)**: Missing-residue `3`-Mahler collapse in `𝔽₃[[z]]`
    (both `CollatzDiffEq` and `TMinusDiffEq`). -/
theorem fps3_missing_residue_3mahler_collapse (a r N₀ : Nat) (hr : r < 3 ^ a)
    (g R : FPS3) (hg0 : g 0 = 0)
    (hmiss : ∀ k : Nat, R (3 ^ a * k + r) = 0)
    (hmahler : ∀ d : Nat, N₀ ≤ d → g d = cauchyMul3 R (dilPow33 a g) d) :
    (FPS3.CollatzDiffEq g → ∀ n : Nat, 1 ≤ n → g n = 0) ∧
    (FPS3.TMinusDiffEq g → ∀ n : Nat, 1 ≤ n → g n = 0) := by
  have hap_zero : ∀ t : Nat, N₀ ≤ t → g (3 ^ a * t + r) = 0 := by
    intro t ht
    have h3a : 1 ≤ 3 ^ a := pow3_pos_s5a a
    have hge : N₀ ≤ 3 ^ a * t + r := by
      have := Nat.le_mul_of_pos_left t h3a
      omega
    rw [hmahler (3 ^ a * t + r) hge]
    apply sumFin3_zero_of_all_zero
    intro j hj
    dsimp only [dilPow33]
    by_cases hdiv : (3 ^ a * t + r - j) % 3 ^ a = 0
    · have hj_lt : j ≤ 3 ^ a * t + r := by omega
      have hmod : j % 3 ^ a = r := sub_mod_eq_zero_imp_mod_eq hr hj_lt hdiv
      have hsplit : j = 3 ^ a * (j / 3 ^ a) + r := by
        have := Nat.div_add_mod j (3 ^ a)
        omega
      rw [hsplit, hmiss (j / 3 ^ a)]
      generalize (if (3 ^ a * t + r - (3 ^ a * (j / 3 ^ a) + r)) % 3 ^ a = 0 then
          g ((3 ^ a * t + r - (3 ^ a * (j / 3 ^ a) + r)) / 3 ^ a) else 0) = v
      revert v; decide
    · simp only [hdiv, ite_false]
      generalize R j = v
      revert v; decide
  have hge1 : 1 ≤ 3 ^ a * (N₀ + 1) + r := by
    have := pow3_pos_s5a a
    have := Nat.le_mul_of_pos_left (N₀ + 1) this
    omega
  constructor
  · intro heq
    obtain ⟨heven, hodd⟩ := (FPS3.collatzDiffEq_iff_coupled g hg0).mp heq
    have hconst := coupled_threeAdicAP_const_collapse g heven hodd ⟨a, r, N₀, 0, hap_zero⟩
    intro n hn
    rw [hconst n hn, ← hconst (3 ^ a * (N₀ + 1) + r) hge1, hap_zero (N₀ + 1) (by omega)]
  · intro heq
    obtain ⟨heven, hodd⟩ := fps3_tminusDiffEq_imp_coupled g hg0 heq
    have hconst := tminus_threeAdicAP_const_collapse g heven hodd ⟨a, r, N₀, 0, hap_zero⟩
    intro n hn
    rw [hconst n hn, ← hconst (3 ^ a * (N₀ + 1) + r) hge1, hap_zero (N₀ + 1) (by omega)]

end CollatzResearch
