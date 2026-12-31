import CollatzResearch.Stage16DivergenceReduction

/-!
# Stage 17 Phase 0: `K = 5` CW Upgrade (`β_up = 29/50 = 0.58`) & `[Y, x]` KL Farkas Duals (`Stage17UpwardKL.lean`)

Pure-`Init` Lean `v4.14.0` formalization (zero Mathlib, zero `sorry`, zero custom axioms) of
`ADMITTED_FOR_LEAN.lean_kl_upward`:

1. **`S17-KL-Obj1`**: Optimized `K = 5, d_max = 4, p = 29, q = 50, prec = 1000` (`162` states, `1439` edges)
   CW certificate `certK5` verified via precomputed 5-level `certK5_liftTable`, `checkLiftTable -> checkTreeFast -> checkTree`
   bridge, and `18` chunked `decide` lemmas (`9` states/chunk), yielding
   `upward_macro_tree_B1_K5_lower_bound` (`β_up = 29/50 = 0.58`) and `eDiv_empty_of_sparse_A_Y_B1_K5`.
2. **`S17-KL-Thm2.1`**: KL Farkas dual sign-change impossibility (`λ_r ≥ 0` impossible on `y ≡ 1` across
   rational-bracketed `β ∈ [0, 0.85]`), exact `10^12`-bracket non-positive potential certificates (`λ_r = -μ_r ≤ 0`,
   `ν_j ≥ 0`, slack `≥ 1/1000`) for `K = 2 (3/5)`, `K = 3 (17/25)`, `K = 4 (18/25, 73/100, 11/15)`,
   and `K = 4 (37/50)` primal ray infeasibility certificate.
3. **`S17-KL-Thm2.2`**: Exact `Nat` recurrence on `U_Y(a')`, difference cancellation, integer-cleared
   discrete telescoping inequality over `[x_0, X]`, and uniform-in-`Y` base-window obstruction
   (`B * e^{-βB} < 5/3 ≪ C_bot` via Taylor `e^z ≥ 1 + z + z^2/2`, showing `0.58` CW cannot absorb `C_bot` at `β ≥ 3/5`).
-/

namespace CollatzResearch

/-! ## Shared Pure-`Init` Helpers -/

private theorem mod_pow3_of_le_s17 {a b x : Nat} (hab : a ≤ b) :
    (x % 3 ^ b) % 3 ^ a = x % 3 ^ a := by
  have hdvd : 3 ^ a ∣ 3 ^ b := by
    refine ⟨3 ^ (b - a), ?_⟩
    rw [← Nat.pow_add, Nat.add_sub_cancel' hab]
  exact Nat.mod_mod_of_dvd x hdvd

private theorem list_all_getD_s17 {α : Type} (xs : List α) (p : α → Bool) (d : α)
    (h : xs.all p = true) : ∀ i : Nat, i < xs.length → p (xs.getD i d) = true := by
  intro i hi
  rw [List.all_eq_true] at h
  have hmem : xs.getD i d ∈ xs := by
    induction xs generalizing i with
    | nil => simp at hi
    | cons x ys ih =>
      cases i with
      | zero => simp [List.getD]
      | succ i' =>
        simp only [List.getD_cons_succ]
        exact List.mem_cons_of_mem x (ih (fun _ hmem => h _ (List.mem_cons_of_mem x hmem)) i'
          (by simp at hi; omega))
  exact h _ hmem

private theorem list_foldl_max_ge_init_s17 :
    ∀ (zs : List Nat) (a : Nat), a ≤ zs.foldl Nat.max a
  | [], a => Nat.le_refl a
  | z :: zs, a => Nat.le_trans (Nat.le_max_left a z) (list_foldl_max_ge_init_s17 zs (Nat.max a z))

/-! ## Section 1: `S17-KL-Obj1` (`K = 5, d_max = 4, β_up = 29/50 = 0.58` CW Upgrade) -/

private def certK5_t0 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1, 1] 32]
private def certK5_t1 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1, 1] 31, MacroEdge.mk [9, 1, 3, 1] 45, MacroEdge.mk [9, 1, 3, 3] 47, MacroEdge.mk [9, 1, 7] 37, MacroEdge.mk [9, 5] 23]
private def certK5_t2 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1, 1] 30, MacroEdge.mk [8, 1, 3, 1] 44, MacroEdge.mk [8, 1, 3, 3] 46, MacroEdge.mk [8, 1, 7] 36, MacroEdge.mk [8, 5] 22, MacroEdge.mk [12] 10]
private def certK5_t3 : List MacroEdge := [MacroEdge.mk [3, 2, 1, 1] 38, MacroEdge.mk [3, 2, 1, 3] 40, MacroEdge.mk [3, 2, 1, 7] 44, MacroEdge.mk [3, 2, 1, 9] 46, MacroEdge.mk [3, 2, 5] 30, MacroEdge.mk [3, 2, 7] 32, MacroEdge.mk [3, 6] 18, MacroEdge.mk [3, 8, 1] 32, MacroEdge.mk [3, 8, 3] 34, MacroEdge.mk [5, 1, 1] 27, MacroEdge.mk [5, 1, 5] 31, MacroEdge.mk [5, 1, 7, 1] 45, MacroEdge.mk [5, 5] 19, MacroEdge.mk [5, 7, 1] 33, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 21, MacroEdge.mk [11, 3, 1] 35]
private def certK5_t4 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10, 2, 1, 1] 45, MacroEdge.mk [10, 2, 1, 5] 49, MacroEdge.mk [12, 1, 1, 1] 46]
private def certK5_t5 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1, 1] 29, MacroEdge.mk [7, 1, 3, 1] 43, MacroEdge.mk [7, 1, 3, 3] 45, MacroEdge.mk [7, 1, 7] 35, MacroEdge.mk [7, 1, 9] 37, MacroEdge.mk [7, 5] 21, MacroEdge.mk [7, 7] 23, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1] 23]
private def certK5_t6 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 1] 26, MacroEdge.mk [4, 1, 5] 30, MacroEdge.mk [4, 1, 7, 1] 44, MacroEdge.mk [4, 5] 18, MacroEdge.mk [4, 7, 1] 32, MacroEdge.mk [4, 7, 3, 1] 46, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 20, MacroEdge.mk [10, 3, 1] 34, MacroEdge.mk [10, 3, 3] 36]
private def certK5_t7 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 3] 15, MacroEdge.mk [3, 7, 2, 1] 44, MacroEdge.mk [3, 7, 2, 3] 46, MacroEdge.mk [3, 7, 6] 36, MacroEdge.mk [3, 9, 1] 33, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7]
private def certK5_t8 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 18, MacroEdge.mk [8, 3] 20, MacroEdge.mk [12] 10]
private def certK5_t9 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9, 2, 1, 1] 44, MacroEdge.mk [9, 2, 1, 5] 48, MacroEdge.mk [9, 6] 24, MacroEdge.mk [11, 1, 1, 1] 45]
private def certK5_t10 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1, 1] 28, MacroEdge.mk [6, 1, 3, 1] 42, MacroEdge.mk [6, 1, 3, 3] 44, MacroEdge.mk [6, 1, 7] 34, MacroEdge.mk [6, 1, 9] 36, MacroEdge.mk [6, 5] 20, MacroEdge.mk [6, 7] 22, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 22, MacroEdge.mk [12, 3] 24]
private def certK5_t11 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11, 2, 1] 34, MacroEdge.mk [13, 1] 23]
private def certK5_t12 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 2, 1] 39, MacroEdge.mk [4, 1, 2, 5] 43, MacroEdge.mk [4, 1, 2, 7] 45, MacroEdge.mk [4, 1, 6] 31, MacroEdge.mk [4, 1, 8, 1] 45, MacroEdge.mk [4, 3, 1, 1] 40, MacroEdge.mk [4, 3, 1, 5] 44, MacroEdge.mk [4, 3, 1, 7] 46, MacroEdge.mk [4, 3, 5] 32, MacroEdge.mk [4, 3, 7, 1] 46, MacroEdge.mk [4, 7] 20, MacroEdge.mk [4, 9, 1] 34, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8, MacroEdge.mk [14] 12]
private def certK5_t13 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 5] 17, MacroEdge.mk [3, 7, 1] 31, MacroEdge.mk [3, 7, 3, 1] 45, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 19, MacroEdge.mk [9, 3, 1] 33, MacroEdge.mk [9, 3, 3] 35, MacroEdge.mk [9, 7] 25, MacroEdge.mk [13] 11]
private def certK5_t14 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6, MacroEdge.mk [12, 2, 1] 35]
private def certK5_t15 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 15, MacroEdge.mk [5, 3] 17, MacroEdge.mk [5, 7] 21, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK5_t16 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 16, MacroEdge.mk [6, 3, 1, 1] 42, MacroEdge.mk [6, 3, 1, 3] 44, MacroEdge.mk [6, 3, 5] 34, MacroEdge.mk [6, 3, 7] 36, MacroEdge.mk [6, 7] 22, MacroEdge.mk [6, 9, 1] 36, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK5_t17 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 17, MacroEdge.mk [7, 3] 19, MacroEdge.mk [7, 7] 23, MacroEdge.mk [11] 9, MacroEdge.mk [13] 11]
private def certK5_t18 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8, 2, 1, 1] 43, MacroEdge.mk [8, 2, 1, 5] 47, MacroEdge.mk [8, 2, 5] 35, MacroEdge.mk [8, 6] 23, MacroEdge.mk [10, 1, 1, 1] 44, MacroEdge.mk [10, 1, 1, 5] 48]
private def certK5_t19 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7, 2, 1] 30, MacroEdge.mk [7, 2, 3] 32, MacroEdge.mk [7, 6] 22, MacroEdge.mk [7, 8] 24, MacroEdge.mk [9, 1] 19, MacroEdge.mk [9, 5] 23, MacroEdge.mk [13] 11]
private def certK5_t20 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1, 1] 41, MacroEdge.mk [6, 2, 1, 3] 43, MacroEdge.mk [6, 2, 1, 7] 47, MacroEdge.mk [6, 2, 5] 33, MacroEdge.mk [6, 2, 7] 35, MacroEdge.mk [6, 6] 21, MacroEdge.mk [6, 8, 1] 35, MacroEdge.mk [8, 1, 1] 30, MacroEdge.mk [8, 1, 5] 34, MacroEdge.mk [8, 5] 22, MacroEdge.mk [12] 10, MacroEdge.mk [14] 12]
private def certK5_t21 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1, 1] 27, MacroEdge.mk [5, 1, 3, 1] 41, MacroEdge.mk [5, 1, 3, 3] 43, MacroEdge.mk [5, 1, 7] 33, MacroEdge.mk [5, 1, 9] 35, MacroEdge.mk [5, 5] 19, MacroEdge.mk [5, 7] 21, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 21, MacroEdge.mk [11, 3] 23]
private def certK5_t22 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10, 2, 1] 33, MacroEdge.mk [10, 2, 3] 35, MacroEdge.mk [12, 1] 22]
private def certK5_t23 : List MacroEdge := [MacroEdge.mk [5, 2, 1] 28, MacroEdge.mk [5, 2, 3, 1] 42, MacroEdge.mk [5, 2, 3, 3] 44, MacroEdge.mk [5, 2, 3, 7] 48, MacroEdge.mk [5, 2, 7] 34, MacroEdge.mk [5, 2, 9] 36, MacroEdge.mk [5, 6] 20, MacroEdge.mk [5, 8] 22, MacroEdge.mk [7, 1] 17, MacroEdge.mk [7, 5] 21, MacroEdge.mk [7, 7, 1] 35, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1] 23]
private def certK5_t24 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 14, MacroEdge.mk [4, 5, 2, 1] 43, MacroEdge.mk [4, 5, 2, 3] 45, MacroEdge.mk [4, 5, 6] 35, MacroEdge.mk [4, 7, 1] 32, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1, 2, 1] 45, MacroEdge.mk [10, 1, 6] 37, MacroEdge.mk [10, 3, 1] 34, MacroEdge.mk [14] 12]
private def certK5_t25 : List MacroEdge := [MacroEdge.mk [3, 1, 2, 1] 38, MacroEdge.mk [3, 1, 2, 5] 42, MacroEdge.mk [3, 1, 2, 7] 44, MacroEdge.mk [3, 1, 6] 30, MacroEdge.mk [3, 1, 8, 1] 44, MacroEdge.mk [3, 1, 8, 3] 46, MacroEdge.mk [3, 3, 1, 1] 39, MacroEdge.mk [3, 3, 1, 5] 43, MacroEdge.mk [3, 3, 1, 7] 45, MacroEdge.mk [3, 3, 5] 31, MacroEdge.mk [3, 3, 7, 1] 45, MacroEdge.mk [3, 7] 19, MacroEdge.mk [3, 9, 1] 33, MacroEdge.mk [3, 9, 3, 1] 47, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7, MacroEdge.mk [13] 11]
private def certK5_t26 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 18, MacroEdge.mk [8, 3, 1] 32, MacroEdge.mk [8, 3, 3] 34, MacroEdge.mk [8, 7] 24, MacroEdge.mk [12] 10]
private def certK5_t27 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1, 1] 33]
private def certK5_t28 : List MacroEdge := [MacroEdge.mk [4, 2, 1] 27, MacroEdge.mk [4, 2, 5] 31, MacroEdge.mk [4, 2, 7, 1] 45, MacroEdge.mk [4, 6] 19, MacroEdge.mk [4, 8, 1] 33, MacroEdge.mk [4, 8, 3, 1] 47, MacroEdge.mk [6, 1, 1, 1] 40, MacroEdge.mk [6, 1, 1, 3] 42, MacroEdge.mk [6, 1, 1, 7] 46, MacroEdge.mk [6, 1, 5] 32, MacroEdge.mk [6, 1, 7] 34, MacroEdge.mk [6, 5] 20, MacroEdge.mk [6, 7, 1] 34, MacroEdge.mk [6, 7, 3] 36, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 22, MacroEdge.mk [12, 3] 24]
private def certK5_t29 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11, 2, 1] 34, MacroEdge.mk [13, 1, 1, 1] 47]
private def certK5_t30 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 14, MacroEdge.mk [4, 3] 16, MacroEdge.mk [4, 7] 20, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK5_t31 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 5] 17, MacroEdge.mk [3, 7] 19, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 19, MacroEdge.mk [9, 3] 21, MacroEdge.mk [13] 11]
private def certK5_t32 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6, MacroEdge.mk [12] 10]
private def certK5_t33 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 15, MacroEdge.mk [5, 3, 1, 1] 41, MacroEdge.mk [5, 3, 1, 3] 43, MacroEdge.mk [5, 3, 5] 33, MacroEdge.mk [5, 3, 7] 35, MacroEdge.mk [5, 7] 21, MacroEdge.mk [5, 9, 1] 35, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK5_t34 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 16, MacroEdge.mk [6, 3] 18, MacroEdge.mk [6, 7] 22, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK5_t35 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1, 2, 1] 42, MacroEdge.mk [7, 1, 2, 3] 44, MacroEdge.mk [7, 1, 2, 7] 48, MacroEdge.mk [7, 1, 6] 34, MacroEdge.mk [7, 1, 8] 36, MacroEdge.mk [7, 3, 1] 31, MacroEdge.mk [7, 3, 5] 35, MacroEdge.mk [7, 7] 23, MacroEdge.mk [7, 9, 1] 37, MacroEdge.mk [11] 9, MacroEdge.mk [13] 11]
private def certK5_t36 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8, 2, 1] 31, MacroEdge.mk [8, 2, 3, 1] 45, MacroEdge.mk [8, 6] 23, MacroEdge.mk [10, 1] 20]
private def certK5_t37 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7, 2, 1, 1] 42, MacroEdge.mk [7, 2, 1, 5] 46, MacroEdge.mk [7, 2, 5] 34, MacroEdge.mk [7, 2, 7, 1] 48, MacroEdge.mk [7, 6] 22, MacroEdge.mk [7, 8] 24, MacroEdge.mk [9, 1, 1, 1] 43, MacroEdge.mk [9, 1, 1, 5] 47, MacroEdge.mk [9, 1, 5] 35, MacroEdge.mk [9, 1, 7, 1] 49, MacroEdge.mk [9, 5] 23, MacroEdge.mk [9, 7] 25, MacroEdge.mk [13] 11]
private def certK5_t38 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1] 29, MacroEdge.mk [6, 2, 3] 31, MacroEdge.mk [6, 2, 7] 35, MacroEdge.mk [6, 6] 21, MacroEdge.mk [6, 8] 23, MacroEdge.mk [8, 1] 18, MacroEdge.mk [8, 5] 22, MacroEdge.mk [12] 10]
private def certK5_t39 : List MacroEdge := [MacroEdge.mk [3, 2, 1] 26, MacroEdge.mk [3, 2, 3, 1] 40, MacroEdge.mk [3, 2, 3, 5] 44, MacroEdge.mk [3, 2, 3, 7] 46, MacroEdge.mk [3, 2, 7] 32, MacroEdge.mk [3, 2, 9, 1] 46, MacroEdge.mk [3, 6] 18, MacroEdge.mk [3, 8] 20, MacroEdge.mk [5, 1] 15, MacroEdge.mk [5, 5, 2, 1] 44, MacroEdge.mk [5, 5, 2, 5] 48, MacroEdge.mk [5, 7, 1, 1] 45, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 21, MacroEdge.mk [11, 3, 1, 1] 47]
private def certK5_t40 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1, 1] 34]
private def certK5_t41 : List MacroEdge := [MacroEdge.mk [5, 2, 1, 1] 40, MacroEdge.mk [5, 2, 1, 3] 42, MacroEdge.mk [5, 2, 1, 7] 46, MacroEdge.mk [5, 2, 5] 32, MacroEdge.mk [5, 2, 7] 34, MacroEdge.mk [5, 6] 20, MacroEdge.mk [5, 8, 1] 34, MacroEdge.mk [5, 8, 3] 36, MacroEdge.mk [7, 1, 1] 29, MacroEdge.mk [7, 1, 5] 33, MacroEdge.mk [7, 1, 7, 1] 47, MacroEdge.mk [7, 5] 21, MacroEdge.mk [7, 7, 1] 35, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1] 23, MacroEdge.mk [13, 3, 1] 37]
private def certK5_t42 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 1] 26, MacroEdge.mk [4, 1, 3, 1] 40, MacroEdge.mk [4, 1, 3, 3] 42, MacroEdge.mk [4, 1, 7] 32, MacroEdge.mk [4, 1, 9] 34, MacroEdge.mk [4, 5] 18, MacroEdge.mk [4, 7] 20, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 20, MacroEdge.mk [10, 3] 22]
private def certK5_t43 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 3, 1] 27, MacroEdge.mk [3, 3, 3] 29, MacroEdge.mk [3, 3, 7] 33, MacroEdge.mk [3, 7] 19, MacroEdge.mk [3, 9] 21, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7]
private def certK5_t44 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 18, MacroEdge.mk [8, 3, 1, 1] 44, MacroEdge.mk [8, 3, 1, 3] 46, MacroEdge.mk [8, 3, 5] 36, MacroEdge.mk [12] 10, MacroEdge.mk [14] 12]
private def certK5_t45 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9, 2, 1] 32, MacroEdge.mk [9, 2, 3] 34, MacroEdge.mk [11, 1] 21]
private def certK5_t46 : List MacroEdge := [MacroEdge.mk [4, 2, 1] 27, MacroEdge.mk [4, 2, 3, 1] 41, MacroEdge.mk [4, 2, 3, 3] 43, MacroEdge.mk [4, 2, 3, 7] 47, MacroEdge.mk [4, 2, 7] 33, MacroEdge.mk [4, 2, 9] 35, MacroEdge.mk [4, 6] 19, MacroEdge.mk [4, 8] 21, MacroEdge.mk [6, 1] 16, MacroEdge.mk [6, 5, 2, 1] 45, MacroEdge.mk [6, 5, 6] 37, MacroEdge.mk [6, 7, 1] 34, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 22, MacroEdge.mk [12, 3, 1] 36]
private def certK5_t47 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1, 1] 35]
private def certK5_t48 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 14, MacroEdge.mk [4, 3, 1] 28, MacroEdge.mk [4, 3, 3, 1] 42, MacroEdge.mk [4, 3, 3, 3] 44, MacroEdge.mk [4, 3, 7] 34, MacroEdge.mk [4, 7] 20, MacroEdge.mk [4, 9] 22, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK5_t49 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 5, 2, 1] 42, MacroEdge.mk [3, 5, 2, 3] 44, MacroEdge.mk [3, 5, 2, 7] 48, MacroEdge.mk [3, 5, 6] 34, MacroEdge.mk [3, 5, 8] 36, MacroEdge.mk [3, 7, 1] 31, MacroEdge.mk [3, 7, 5] 35, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1, 2, 1] 44, MacroEdge.mk [9, 1, 2, 3] 46, MacroEdge.mk [9, 1, 6] 36, MacroEdge.mk [9, 3, 1] 33, MacroEdge.mk [13] 11]
private def certK5_t50 : List MacroEdge := [MacroEdge.mk [2, 3, 1, 1] 38, MacroEdge.mk [2, 3, 1, 5] 42, MacroEdge.mk [2, 3, 1, 7] 44, MacroEdge.mk [2, 3, 5] 30, MacroEdge.mk [2, 3, 7, 1] 44, MacroEdge.mk [2, 3, 7, 3] 46, MacroEdge.mk [2, 7] 18, MacroEdge.mk [2, 9, 1] 32, MacroEdge.mk [2, 9, 3, 1] 46, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6, MacroEdge.mk [12] 10]
private def certK5_t51 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 15, MacroEdge.mk [5, 3, 1] 29, MacroEdge.mk [5, 3, 3] 31, MacroEdge.mk [5, 7] 21, MacroEdge.mk [5, 9] 23, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK5_t52 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 16, MacroEdge.mk [6, 3, 1] 30, MacroEdge.mk [6, 3, 3, 1] 44, MacroEdge.mk [6, 3, 3, 3] 46, MacroEdge.mk [6, 3, 7] 36, MacroEdge.mk [6, 7] 22, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK5_t53 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 17, MacroEdge.mk [7, 3, 1] 31, MacroEdge.mk [7, 3, 3] 33, MacroEdge.mk [7, 7] 23, MacroEdge.mk [7, 9] 25, MacroEdge.mk [11] 9, MacroEdge.mk [13] 11]
private def certK5_t54 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1, 1] 32]
private def certK5_t55 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1, 1] 31, MacroEdge.mk [9, 1, 3, 1] 45, MacroEdge.mk [9, 5] 23, MacroEdge.mk [13] 11]
private def certK5_t56 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1, 1] 30, MacroEdge.mk [8, 1, 3] 32, MacroEdge.mk [8, 5] 22, MacroEdge.mk [12] 10, MacroEdge.mk [14, 1] 24]
private def certK5_t57 : List MacroEdge := [MacroEdge.mk [3, 2, 1] 26, MacroEdge.mk [3, 2, 5] 30, MacroEdge.mk [3, 2, 7, 1] 44, MacroEdge.mk [3, 6] 18, MacroEdge.mk [3, 8, 1] 32, MacroEdge.mk [3, 8, 3, 1] 46, MacroEdge.mk [5, 1, 1, 1] 39, MacroEdge.mk [5, 1, 1, 3] 41, MacroEdge.mk [5, 1, 1, 7] 45, MacroEdge.mk [5, 1, 5] 31, MacroEdge.mk [5, 1, 7] 33, MacroEdge.mk [5, 5] 19, MacroEdge.mk [5, 7, 1] 33, MacroEdge.mk [5, 7, 3] 35, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 21, MacroEdge.mk [11, 3] 23]
private def certK5_t58 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10, 2, 1] 33, MacroEdge.mk [12, 1, 1, 1] 46]
private def certK5_t59 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1, 1] 29, MacroEdge.mk [7, 1, 3, 1] 43, MacroEdge.mk [7, 1, 3, 5] 47, MacroEdge.mk [7, 1, 7] 35, MacroEdge.mk [7, 1, 9, 1] 49, MacroEdge.mk [7, 5] 21, MacroEdge.mk [7, 7] 23, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1] 23]
private def certK5_t60 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 1, 1] 38, MacroEdge.mk [4, 1, 1, 5] 42, MacroEdge.mk [4, 1, 1, 7] 44, MacroEdge.mk [4, 1, 5] 30, MacroEdge.mk [4, 1, 7, 1] 44, MacroEdge.mk [4, 1, 7, 3] 46, MacroEdge.mk [4, 5] 18, MacroEdge.mk [4, 7, 1] 32, MacroEdge.mk [4, 7, 3, 1] 46, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 20, MacroEdge.mk [10, 3, 1] 34, MacroEdge.mk [14] 12]
private def certK5_t61 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 3] 15, MacroEdge.mk [3, 7] 19, MacroEdge.mk [3, 9, 1, 1] 45, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7]
private def certK5_t62 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 18, MacroEdge.mk [8, 3] 20, MacroEdge.mk [8, 7] 24, MacroEdge.mk [12] 10]
private def certK5_t63 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9, 2, 1, 1] 44, MacroEdge.mk [9, 2, 1, 3] 46, MacroEdge.mk [9, 2, 5] 36, MacroEdge.mk [11, 1, 1] 33]
private def certK5_t64 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1, 1] 28, MacroEdge.mk [6, 1, 3] 30, MacroEdge.mk [6, 1, 7] 34, MacroEdge.mk [6, 5] 20, MacroEdge.mk [6, 7] 22, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 22]
private def certK5_t65 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1] 23]
private def certK5_t66 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 14, MacroEdge.mk [4, 3, 1, 1] 40, MacroEdge.mk [4, 3, 1, 3] 42, MacroEdge.mk [4, 3, 1, 7] 46, MacroEdge.mk [4, 3, 5] 32, MacroEdge.mk [4, 3, 7] 34, MacroEdge.mk [4, 7] 20, MacroEdge.mk [4, 9, 1] 34, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK5_t67 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 5] 17, MacroEdge.mk [3, 7, 1] 31, MacroEdge.mk [3, 7, 3] 33, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 19, MacroEdge.mk [9, 3, 1] 33, MacroEdge.mk [9, 3, 3, 1] 47, MacroEdge.mk [9, 7] 25, MacroEdge.mk [13] 11]
private def certK5_t68 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6, MacroEdge.mk [12, 2, 1, 1] 47]
private def certK5_t69 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 15, MacroEdge.mk [5, 3] 17, MacroEdge.mk [5, 7] 21, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK5_t70 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1, 2, 1] 41, MacroEdge.mk [6, 1, 2, 3] 43, MacroEdge.mk [6, 1, 2, 7] 47, MacroEdge.mk [6, 1, 6] 33, MacroEdge.mk [6, 1, 8] 35, MacroEdge.mk [6, 3, 1] 30, MacroEdge.mk [6, 3, 5] 34, MacroEdge.mk [6, 7] 22, MacroEdge.mk [6, 9, 1] 36, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK5_t71 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 17, MacroEdge.mk [7, 3] 19, MacroEdge.mk [7, 7] 23, MacroEdge.mk [11] 9, MacroEdge.mk [13] 11]
private def certK5_t72 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8, 2, 1] 31, MacroEdge.mk [8, 2, 5] 35, MacroEdge.mk [10, 1, 1, 1] 44, MacroEdge.mk [10, 1, 1, 3] 46, MacroEdge.mk [10, 1, 5] 36]
private def certK5_t73 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7, 2, 1] 30, MacroEdge.mk [7, 2, 3, 1] 44, MacroEdge.mk [7, 2, 3, 5] 48, MacroEdge.mk [7, 2, 7] 36, MacroEdge.mk [7, 6] 22, MacroEdge.mk [7, 8] 24, MacroEdge.mk [9, 1] 19, MacroEdge.mk [9, 5] 23]
private def certK5_t74 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1, 1] 41, MacroEdge.mk [6, 2, 1, 5] 45, MacroEdge.mk [6, 2, 1, 7] 47, MacroEdge.mk [6, 2, 5] 33, MacroEdge.mk [6, 2, 7, 1] 47, MacroEdge.mk [6, 6] 21, MacroEdge.mk [6, 8] 23, MacroEdge.mk [8, 1, 1, 1] 42, MacroEdge.mk [8, 1, 1, 5] 46, MacroEdge.mk [8, 1, 5] 34, MacroEdge.mk [8, 1, 7, 1] 48, MacroEdge.mk [8, 5] 22, MacroEdge.mk [8, 7] 24, MacroEdge.mk [12] 10]
private def certK5_t75 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1, 1] 27, MacroEdge.mk [5, 1, 3, 1] 41, MacroEdge.mk [5, 1, 3, 5] 45, MacroEdge.mk [5, 1, 7] 33, MacroEdge.mk [5, 1, 9, 1] 47, MacroEdge.mk [5, 5] 19, MacroEdge.mk [5, 7] 21, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 21]
private def certK5_t76 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 22]
private def certK5_t77 : List MacroEdge := [MacroEdge.mk [5, 2, 1] 28, MacroEdge.mk [5, 2, 3] 30, MacroEdge.mk [5, 2, 7] 34, MacroEdge.mk [5, 6] 20, MacroEdge.mk [5, 8] 22, MacroEdge.mk [7, 1] 17, MacroEdge.mk [7, 5] 21, MacroEdge.mk [7, 7, 1, 1] 47, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1] 23]
private def certK5_t78 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 14, MacroEdge.mk [4, 5, 2, 1] 43, MacroEdge.mk [4, 5, 2, 5] 47, MacroEdge.mk [4, 5, 6] 35, MacroEdge.mk [4, 7, 1, 1] 44, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 20, MacroEdge.mk [10, 3, 1, 1] 46, MacroEdge.mk [14] 12]
private def certK5_t79 : List MacroEdge := [MacroEdge.mk [3, 1, 2, 1] 38, MacroEdge.mk [3, 1, 2, 3] 40, MacroEdge.mk [3, 1, 2, 7] 44, MacroEdge.mk [3, 1, 2, 9] 46, MacroEdge.mk [3, 1, 6] 30, MacroEdge.mk [3, 1, 8] 32, MacroEdge.mk [3, 3, 1] 27, MacroEdge.mk [3, 3, 5] 31, MacroEdge.mk [3, 3, 7, 1] 45, MacroEdge.mk [3, 7] 19, MacroEdge.mk [3, 9, 1] 33, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7]
private def certK5_t80 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 18, MacroEdge.mk [8, 3, 1] 32, MacroEdge.mk [8, 3, 3, 1] 46, MacroEdge.mk [8, 7] 24, MacroEdge.mk [12] 10]
private def certK5_t81 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1, 1] 33]
private def certK5_t82 : List MacroEdge := [MacroEdge.mk [4, 2, 1, 1] 39, MacroEdge.mk [4, 2, 1, 3] 41, MacroEdge.mk [4, 2, 1, 7] 45, MacroEdge.mk [4, 2, 5] 31, MacroEdge.mk [4, 2, 7] 33, MacroEdge.mk [4, 6] 19, MacroEdge.mk [4, 8, 1] 33, MacroEdge.mk [4, 8, 3] 35, MacroEdge.mk [6, 1, 1] 28, MacroEdge.mk [6, 1, 5] 32, MacroEdge.mk [6, 1, 7, 1] 46, MacroEdge.mk [6, 5] 20, MacroEdge.mk [6, 7, 1] 34, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 22, MacroEdge.mk [12, 3, 1] 36]
private def certK5_t83 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11, 2, 1, 1] 46, MacroEdge.mk [13, 1, 1, 1] 47]
private def certK5_t84 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 14, MacroEdge.mk [4, 3] 16, MacroEdge.mk [4, 7, 2, 1] 45, MacroEdge.mk [4, 9, 1] 34, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK5_t85 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 5] 17, MacroEdge.mk [3, 7] 19, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 19, MacroEdge.mk [9, 3] 21]
private def certK5_t86 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6, MacroEdge.mk [12, 2, 1] 35]
private def certK5_t87 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1, 2, 1] 40, MacroEdge.mk [5, 1, 2, 5] 44, MacroEdge.mk [5, 1, 2, 7] 46, MacroEdge.mk [5, 1, 6] 32, MacroEdge.mk [5, 1, 8, 1] 46, MacroEdge.mk [5, 3, 1, 1] 41, MacroEdge.mk [5, 3, 1, 5] 45, MacroEdge.mk [5, 3, 1, 7] 47, MacroEdge.mk [5, 3, 5] 33, MacroEdge.mk [5, 3, 7, 1] 47, MacroEdge.mk [5, 7] 21, MacroEdge.mk [5, 9] 23, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK5_t88 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 16, MacroEdge.mk [6, 3] 18, MacroEdge.mk [6, 7] 22, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK5_t89 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 17, MacroEdge.mk [7, 3, 1, 1] 43, MacroEdge.mk [7, 3, 1, 3] 45, MacroEdge.mk [7, 3, 5] 35, MacroEdge.mk [7, 3, 7] 37, MacroEdge.mk [7, 7] 23, MacroEdge.mk [7, 9, 1] 37, MacroEdge.mk [11] 9, MacroEdge.mk [13] 11]
private def certK5_t90 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8, 2, 1] 31, MacroEdge.mk [8, 2, 3] 33, MacroEdge.mk [8, 6] 23, MacroEdge.mk [10, 1] 20]
private def certK5_t91 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7, 2, 1, 1] 42, MacroEdge.mk [7, 2, 1, 3] 44, MacroEdge.mk [7, 2, 1, 7] 48, MacroEdge.mk [7, 2, 5] 34, MacroEdge.mk [7, 2, 7] 36, MacroEdge.mk [7, 6] 22, MacroEdge.mk [7, 8, 1] 36, MacroEdge.mk [9, 1, 1] 31, MacroEdge.mk [9, 1, 5] 35, MacroEdge.mk [13] 11]
private def certK5_t92 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1] 29, MacroEdge.mk [6, 2, 3, 1] 43, MacroEdge.mk [6, 2, 3, 3] 45, MacroEdge.mk [6, 2, 7] 35, MacroEdge.mk [6, 6] 21, MacroEdge.mk [6, 8] 23, MacroEdge.mk [8, 1] 18, MacroEdge.mk [8, 5] 22, MacroEdge.mk [8, 7, 1] 36, MacroEdge.mk [12] 10]
private def certK5_t93 : List MacroEdge := [MacroEdge.mk [3, 2, 1] 26, MacroEdge.mk [3, 2, 3, 1] 40, MacroEdge.mk [3, 2, 3, 3] 42, MacroEdge.mk [3, 2, 3, 7] 46, MacroEdge.mk [3, 2, 7] 32, MacroEdge.mk [3, 2, 9] 34, MacroEdge.mk [3, 6] 18, MacroEdge.mk [3, 8] 20, MacroEdge.mk [5, 1] 15, MacroEdge.mk [5, 5, 2, 1] 44, MacroEdge.mk [5, 5, 2, 3] 46, MacroEdge.mk [5, 5, 6] 36, MacroEdge.mk [5, 7, 1] 33, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 21, MacroEdge.mk [11, 3, 1] 35]
private def certK5_t94 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1, 1] 34]
private def certK5_t95 : List MacroEdge := [MacroEdge.mk [5, 2, 1] 28, MacroEdge.mk [5, 2, 5] 32, MacroEdge.mk [5, 2, 7, 1] 46, MacroEdge.mk [5, 6] 20, MacroEdge.mk [5, 8, 1] 34, MacroEdge.mk [5, 8, 3, 1] 48, MacroEdge.mk [7, 1, 1, 1] 41, MacroEdge.mk [7, 1, 1, 3] 43, MacroEdge.mk [7, 1, 1, 7] 47, MacroEdge.mk [7, 1, 5] 33, MacroEdge.mk [7, 1, 7] 35, MacroEdge.mk [7, 5] 21, MacroEdge.mk [7, 7, 1] 35, MacroEdge.mk [7, 7, 3] 37, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1] 23, MacroEdge.mk [13, 3] 25]
private def certK5_t96 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 1] 26, MacroEdge.mk [4, 1, 3] 28, MacroEdge.mk [4, 1, 7] 32, MacroEdge.mk [4, 5] 18, MacroEdge.mk [4, 7] 20, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 20, MacroEdge.mk [10, 3] 22]
private def certK5_t97 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 3, 1] 27, MacroEdge.mk [3, 3, 3, 1] 41, MacroEdge.mk [3, 3, 3, 3] 43, MacroEdge.mk [3, 3, 3, 7] 47, MacroEdge.mk [3, 3, 7] 33, MacroEdge.mk [3, 3, 9] 35, MacroEdge.mk [3, 7] 19, MacroEdge.mk [3, 9] 21, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7]
private def certK5_t98 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1, 2, 1] 43, MacroEdge.mk [8, 1, 2, 3] 45, MacroEdge.mk [8, 1, 6] 35, MacroEdge.mk [8, 1, 8] 37, MacroEdge.mk [8, 3, 1] 32, MacroEdge.mk [8, 3, 5] 36, MacroEdge.mk [12] 10, MacroEdge.mk [14] 12]
private def certK5_t99 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9, 2, 1] 32, MacroEdge.mk [9, 6] 24, MacroEdge.mk [11, 1] 21]
private def certK5_t100 : List MacroEdge := [MacroEdge.mk [4, 2, 1] 27, MacroEdge.mk [4, 2, 3, 1] 41, MacroEdge.mk [4, 2, 3, 5] 45, MacroEdge.mk [4, 2, 3, 7] 47, MacroEdge.mk [4, 2, 7] 33, MacroEdge.mk [4, 2, 9, 1] 47, MacroEdge.mk [4, 6] 19, MacroEdge.mk [4, 8] 21, MacroEdge.mk [6, 1] 16, MacroEdge.mk [6, 5] 20, MacroEdge.mk [6, 7, 1, 1] 46, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 22]
private def certK5_t101 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1] 23]
private def certK5_t102 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 14, MacroEdge.mk [4, 3, 1] 28, MacroEdge.mk [4, 3, 3] 30, MacroEdge.mk [4, 7] 20, MacroEdge.mk [4, 9] 22, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK5_t103 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 5] 17, MacroEdge.mk [3, 7, 1, 1] 43, MacroEdge.mk [3, 7, 1, 3] 45, MacroEdge.mk [3, 7, 5] 35, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 19, MacroEdge.mk [9, 3, 1, 1] 45, MacroEdge.mk [9, 3, 5] 37, MacroEdge.mk [13] 11]
private def certK5_t104 : List MacroEdge := [MacroEdge.mk [2, 3, 1, 1] 38, MacroEdge.mk [2, 3, 1, 3] 40, MacroEdge.mk [2, 3, 1, 7] 44, MacroEdge.mk [2, 3, 5] 30, MacroEdge.mk [2, 3, 7] 32, MacroEdge.mk [2, 7] 18, MacroEdge.mk [2, 9, 1] 32, MacroEdge.mk [2, 9, 3] 34, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6, MacroEdge.mk [12] 10]
private def certK5_t105 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 15, MacroEdge.mk [5, 3, 1] 29, MacroEdge.mk [5, 3, 3, 1] 43, MacroEdge.mk [5, 3, 3, 3] 45, MacroEdge.mk [5, 3, 7] 35, MacroEdge.mk [5, 7] 21, MacroEdge.mk [5, 9] 23, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK5_t106 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 16, MacroEdge.mk [6, 3, 1] 30, MacroEdge.mk [6, 3, 3] 32, MacroEdge.mk [6, 7] 22, MacroEdge.mk [6, 9] 24, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK5_t107 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 17, MacroEdge.mk [7, 3, 1] 31, MacroEdge.mk [7, 3, 3, 1] 45, MacroEdge.mk [7, 3, 3, 3] 47, MacroEdge.mk [7, 3, 7] 37, MacroEdge.mk [7, 7] 23, MacroEdge.mk [11] 9, MacroEdge.mk [13] 11]
private def certK5_t108 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1, 1] 32]
private def certK5_t109 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1, 1] 31, MacroEdge.mk [9, 1, 3] 33, MacroEdge.mk [9, 5] 23, MacroEdge.mk [13] 11]
private def certK5_t110 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1, 1] 30, MacroEdge.mk [8, 1, 3, 1] 44, MacroEdge.mk [8, 5] 22, MacroEdge.mk [12] 10, MacroEdge.mk [14, 1] 24]
private def certK5_t111 : List MacroEdge := [MacroEdge.mk [3, 2, 1, 1] 38, MacroEdge.mk [3, 2, 1, 5] 42, MacroEdge.mk [3, 2, 1, 7] 44, MacroEdge.mk [3, 2, 5] 30, MacroEdge.mk [3, 2, 7, 1] 44, MacroEdge.mk [3, 2, 7, 3] 46, MacroEdge.mk [3, 6] 18, MacroEdge.mk [3, 8, 1] 32, MacroEdge.mk [3, 8, 3, 1] 46, MacroEdge.mk [5, 1, 1, 1] 39, MacroEdge.mk [5, 1, 1, 5] 43, MacroEdge.mk [5, 1, 1, 7] 45, MacroEdge.mk [5, 1, 5] 31, MacroEdge.mk [5, 1, 7, 1] 45, MacroEdge.mk [5, 1, 7, 3] 47, MacroEdge.mk [5, 5] 19, MacroEdge.mk [5, 7, 1] 33, MacroEdge.mk [5, 7, 3, 1] 47, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 21, MacroEdge.mk [11, 3, 1] 35]
private def certK5_t112 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10, 2, 1, 1] 45, MacroEdge.mk [10, 2, 5] 37, MacroEdge.mk [12, 1, 1] 34]
private def certK5_t113 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1, 1] 29, MacroEdge.mk [7, 1, 3] 31, MacroEdge.mk [7, 1, 7] 35, MacroEdge.mk [7, 5] 21, MacroEdge.mk [7, 7] 23, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1] 23]
private def certK5_t114 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 1, 1] 38, MacroEdge.mk [4, 1, 1, 3] 40, MacroEdge.mk [4, 1, 1, 7] 44, MacroEdge.mk [4, 1, 1, 9] 46, MacroEdge.mk [4, 1, 5] 30, MacroEdge.mk [4, 1, 7] 32, MacroEdge.mk [4, 5] 18, MacroEdge.mk [4, 7, 1] 32, MacroEdge.mk [4, 7, 3] 34, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 20, MacroEdge.mk [10, 3, 1] 34]
private def certK5_t115 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 3] 15, MacroEdge.mk [3, 7, 2, 1] 44, MacroEdge.mk [3, 9, 1, 1] 45, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7, MacroEdge.mk [13, 2, 1, 1] 48]
private def certK5_t116 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 18, MacroEdge.mk [8, 3] 20, MacroEdge.mk [8, 7] 24, MacroEdge.mk [12] 10]
private def certK5_t117 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9, 2, 1] 32, MacroEdge.mk [11, 1, 1, 1] 45, MacroEdge.mk [11, 1, 5] 37]
private def certK5_t118 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1, 1] 28, MacroEdge.mk [6, 1, 3, 1] 42, MacroEdge.mk [6, 1, 3, 5] 46, MacroEdge.mk [6, 1, 7] 34, MacroEdge.mk [6, 1, 9, 1] 48, MacroEdge.mk [6, 5] 20, MacroEdge.mk [6, 7] 22, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 22]
private def certK5_t119 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1] 23]
private def certK5_t120 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 2, 1] 39, MacroEdge.mk [4, 1, 2, 3] 41, MacroEdge.mk [4, 1, 2, 7] 45, MacroEdge.mk [4, 1, 6] 31, MacroEdge.mk [4, 1, 8] 33, MacroEdge.mk [4, 3, 1] 28, MacroEdge.mk [4, 3, 5] 32, MacroEdge.mk [4, 3, 7, 1] 46, MacroEdge.mk [4, 7] 20, MacroEdge.mk [4, 9, 1] 34, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK5_t121 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 5] 17, MacroEdge.mk [3, 7, 1] 31, MacroEdge.mk [3, 7, 3, 1] 45, MacroEdge.mk [3, 7, 7] 37, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 19, MacroEdge.mk [9, 3, 1] 33, MacroEdge.mk [9, 3, 3, 1] 47, MacroEdge.mk [9, 7] 25, MacroEdge.mk [13] 11]
private def certK5_t122 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6]
private def certK5_t123 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 15, MacroEdge.mk [5, 3] 17, MacroEdge.mk [5, 7] 21, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK5_t124 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1, 2, 1] 41, MacroEdge.mk [6, 1, 2, 5] 45, MacroEdge.mk [6, 1, 2, 7] 47, MacroEdge.mk [6, 1, 6] 33, MacroEdge.mk [6, 1, 8, 1] 47, MacroEdge.mk [6, 3, 1, 1] 42, MacroEdge.mk [6, 3, 1, 5] 46, MacroEdge.mk [6, 3, 1, 7] 48, MacroEdge.mk [6, 3, 5] 34, MacroEdge.mk [6, 3, 7, 1] 48, MacroEdge.mk [6, 7] 22, MacroEdge.mk [6, 9] 24, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK5_t125 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 17, MacroEdge.mk [7, 3] 19, MacroEdge.mk [7, 7] 23, MacroEdge.mk [11] 9, MacroEdge.mk [13] 11]
private def certK5_t126 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8, 2, 1, 1] 43, MacroEdge.mk [8, 2, 1, 3] 45, MacroEdge.mk [8, 2, 5] 35, MacroEdge.mk [8, 6] 23, MacroEdge.mk [8, 8, 1] 37, MacroEdge.mk [10, 1, 1] 32]
private def certK5_t127 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7, 2, 1] 30, MacroEdge.mk [7, 2, 3, 1] 44, MacroEdge.mk [7, 2, 3, 3] 46, MacroEdge.mk [7, 2, 7] 36, MacroEdge.mk [7, 6] 22, MacroEdge.mk [7, 8] 24, MacroEdge.mk [9, 1] 19, MacroEdge.mk [9, 5] 23, MacroEdge.mk [13] 11]
private def certK5_t128 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1] 29, MacroEdge.mk [6, 2, 5] 33, MacroEdge.mk [6, 2, 7, 1] 47, MacroEdge.mk [6, 6] 21, MacroEdge.mk [6, 8, 1] 35, MacroEdge.mk [8, 1, 1, 1] 42, MacroEdge.mk [8, 1, 1, 3] 44, MacroEdge.mk [8, 1, 5] 34, MacroEdge.mk [8, 1, 7] 36, MacroEdge.mk [8, 5] 22, MacroEdge.mk [8, 7, 1] 36, MacroEdge.mk [12] 10]
private def certK5_t129 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1, 1] 27, MacroEdge.mk [5, 1, 3] 29, MacroEdge.mk [5, 1, 7] 33, MacroEdge.mk [5, 5] 19, MacroEdge.mk [5, 7] 21, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 21]
private def certK5_t130 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10, 2, 1] 33, MacroEdge.mk [10, 6] 25, MacroEdge.mk [12, 1] 22]
private def certK5_t131 : List MacroEdge := [MacroEdge.mk [5, 2, 1] 28, MacroEdge.mk [5, 2, 3, 1] 42, MacroEdge.mk [5, 2, 3, 5] 46, MacroEdge.mk [5, 2, 3, 7] 48, MacroEdge.mk [5, 2, 7] 34, MacroEdge.mk [5, 2, 9, 1] 48, MacroEdge.mk [5, 6] 20, MacroEdge.mk [5, 8] 22, MacroEdge.mk [7, 1] 17, MacroEdge.mk [7, 5] 21, MacroEdge.mk [7, 7, 1, 1] 47, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1] 23]
private def certK5_t132 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 14, MacroEdge.mk [4, 5] 18, MacroEdge.mk [4, 7, 1, 1] 44, MacroEdge.mk [4, 7, 1, 3] 46, MacroEdge.mk [4, 7, 5] 36, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 20, MacroEdge.mk [10, 3, 1, 1] 46]
private def certK5_t133 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 3, 1, 1] 39, MacroEdge.mk [3, 3, 1, 3] 41, MacroEdge.mk [3, 3, 1, 7] 45, MacroEdge.mk [3, 3, 5] 31, MacroEdge.mk [3, 3, 7] 33, MacroEdge.mk [3, 7] 19, MacroEdge.mk [3, 9, 1] 33, MacroEdge.mk [3, 9, 3] 35, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7]
private def certK5_t134 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 18, MacroEdge.mk [8, 3, 1] 32, MacroEdge.mk [8, 3, 3, 1] 46, MacroEdge.mk [8, 7] 24, MacroEdge.mk [12] 10]
private def certK5_t135 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1, 1] 33]
private def certK5_t136 : List MacroEdge := [MacroEdge.mk [4, 2, 1, 1] 39, MacroEdge.mk [4, 2, 1, 5] 43, MacroEdge.mk [4, 2, 1, 7] 45, MacroEdge.mk [4, 2, 5] 31, MacroEdge.mk [4, 2, 7, 1] 45, MacroEdge.mk [4, 2, 7, 3] 47, MacroEdge.mk [4, 6] 19, MacroEdge.mk [4, 8, 1] 33, MacroEdge.mk [4, 8, 3, 1] 47, MacroEdge.mk [6, 1, 1, 1] 40, MacroEdge.mk [6, 1, 1, 5] 44, MacroEdge.mk [6, 1, 1, 7] 46, MacroEdge.mk [6, 1, 5] 32, MacroEdge.mk [6, 1, 7, 1] 46, MacroEdge.mk [6, 5] 20, MacroEdge.mk [6, 7, 1] 34, MacroEdge.mk [6, 7, 3, 1] 48, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK5_t137 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11, 2, 1, 1] 46, MacroEdge.mk [13, 1, 1] 35]
private def certK5_t138 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 14, MacroEdge.mk [4, 3] 16, MacroEdge.mk [4, 7] 20, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK5_t139 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 5] 17, MacroEdge.mk [3, 7] 19, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 19, MacroEdge.mk [9, 3] 21, MacroEdge.mk [13] 11]
private def certK5_t140 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6, MacroEdge.mk [12] 10]
private def certK5_t141 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1, 2, 1] 40, MacroEdge.mk [5, 1, 2, 3] 42, MacroEdge.mk [5, 1, 2, 7] 46, MacroEdge.mk [5, 1, 6] 32, MacroEdge.mk [5, 1, 8] 34, MacroEdge.mk [5, 3, 1] 29, MacroEdge.mk [5, 3, 5] 33, MacroEdge.mk [5, 7] 21, MacroEdge.mk [5, 9, 1] 35, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK5_t142 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 16, MacroEdge.mk [6, 3] 18, MacroEdge.mk [6, 7] 22, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK5_t143 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1, 2, 1] 42, MacroEdge.mk [7, 1, 2, 5] 46, MacroEdge.mk [7, 1, 2, 7] 48, MacroEdge.mk [7, 1, 6] 34, MacroEdge.mk [7, 1, 8, 1] 48, MacroEdge.mk [7, 3, 1, 1] 43, MacroEdge.mk [7, 3, 1, 5] 47, MacroEdge.mk [7, 3, 5] 35, MacroEdge.mk [7, 3, 7, 1] 49, MacroEdge.mk [7, 7] 23, MacroEdge.mk [7, 9] 25, MacroEdge.mk [11] 9, MacroEdge.mk [13] 11]
private def certK5_t144 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8, 2, 1] 31, MacroEdge.mk [8, 2, 3, 1] 45, MacroEdge.mk [8, 6] 23, MacroEdge.mk [10, 1] 20]
private def certK5_t145 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7, 2, 1] 30, MacroEdge.mk [7, 2, 5] 34, MacroEdge.mk [7, 6] 22, MacroEdge.mk [7, 8, 1] 36, MacroEdge.mk [9, 1, 1, 1] 43, MacroEdge.mk [9, 1, 1, 3] 45, MacroEdge.mk [9, 1, 5] 35, MacroEdge.mk [9, 5] 23, MacroEdge.mk [9, 7, 1] 37, MacroEdge.mk [13] 11]
private def certK5_t146 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1] 29, MacroEdge.mk [6, 2, 3, 1] 43, MacroEdge.mk [6, 2, 3, 5] 47, MacroEdge.mk [6, 2, 7] 35, MacroEdge.mk [6, 6] 21, MacroEdge.mk [6, 8] 23, MacroEdge.mk [8, 1] 18, MacroEdge.mk [8, 5] 22, MacroEdge.mk [12] 10]
private def certK5_t147 : List MacroEdge := [MacroEdge.mk [3, 2, 1] 26, MacroEdge.mk [3, 2, 3] 28, MacroEdge.mk [3, 2, 7] 32, MacroEdge.mk [3, 2, 9, 1] 46, MacroEdge.mk [3, 6] 18, MacroEdge.mk [3, 8] 20, MacroEdge.mk [5, 1] 15, MacroEdge.mk [5, 5] 19, MacroEdge.mk [5, 7, 1, 1] 45, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 21, MacroEdge.mk [11, 3, 1, 1] 47]
private def certK5_t148 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1, 1] 34]
private def certK5_t149 : List MacroEdge := [MacroEdge.mk [5, 2, 1, 1] 40, MacroEdge.mk [5, 2, 1, 5] 44, MacroEdge.mk [5, 2, 1, 7] 46, MacroEdge.mk [5, 2, 5] 32, MacroEdge.mk [5, 2, 7, 1] 46, MacroEdge.mk [5, 2, 7, 3] 48, MacroEdge.mk [5, 6] 20, MacroEdge.mk [5, 8, 1] 34, MacroEdge.mk [5, 8, 3, 1] 48, MacroEdge.mk [7, 1, 1, 1] 41, MacroEdge.mk [7, 1, 1, 5] 45, MacroEdge.mk [7, 1, 1, 7] 47, MacroEdge.mk [7, 1, 5] 33, MacroEdge.mk [7, 1, 7, 1] 47, MacroEdge.mk [7, 5] 21, MacroEdge.mk [7, 7] 23, MacroEdge.mk [11] 9, MacroEdge.mk [13] 11]
private def certK5_t150 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 1] 26, MacroEdge.mk [4, 1, 3, 1] 40, MacroEdge.mk [4, 1, 3, 5] 44, MacroEdge.mk [4, 1, 7] 32, MacroEdge.mk [4, 1, 9, 1] 46, MacroEdge.mk [4, 5] 18, MacroEdge.mk [4, 7] 20, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 20, MacroEdge.mk [10, 3] 22]
private def certK5_t151 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 3, 1] 27, MacroEdge.mk [3, 3, 3, 1] 41, MacroEdge.mk [3, 3, 3, 5] 45, MacroEdge.mk [3, 3, 7] 33, MacroEdge.mk [3, 3, 9, 1] 47, MacroEdge.mk [3, 7] 19, MacroEdge.mk [3, 9] 21, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7, MacroEdge.mk [13] 11]
private def certK5_t152 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1, 2, 1] 43, MacroEdge.mk [8, 1, 2, 5] 47, MacroEdge.mk [8, 1, 6] 35, MacroEdge.mk [8, 3, 1, 1] 44, MacroEdge.mk [8, 3, 1, 5] 48, MacroEdge.mk [8, 3, 5] 36, MacroEdge.mk [8, 7] 24, MacroEdge.mk [12] 10, MacroEdge.mk [14] 12]
private def certK5_t153 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 21]
private def certK5_t154 : List MacroEdge := [MacroEdge.mk [4, 2, 1] 27, MacroEdge.mk [4, 2, 3] 29, MacroEdge.mk [4, 2, 7] 33, MacroEdge.mk [4, 2, 9, 1] 47, MacroEdge.mk [4, 6] 19, MacroEdge.mk [4, 8] 21, MacroEdge.mk [6, 1] 16, MacroEdge.mk [6, 5] 20, MacroEdge.mk [6, 7, 1, 1] 46, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 22]
private def certK5_t155 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1, 1] 35]
private def certK5_t156 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 14, MacroEdge.mk [4, 3, 1] 28, MacroEdge.mk [4, 3, 3, 1] 42, MacroEdge.mk [4, 3, 3, 5] 46, MacroEdge.mk [4, 3, 7] 34, MacroEdge.mk [4, 7] 20, MacroEdge.mk [4, 9] 22, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK5_t157 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 5, 2, 1] 42, MacroEdge.mk [3, 5, 2, 5] 46, MacroEdge.mk [3, 5, 2, 7] 48, MacroEdge.mk [3, 5, 6] 34, MacroEdge.mk [3, 5, 8, 1] 48, MacroEdge.mk [3, 7, 1, 1] 43, MacroEdge.mk [3, 7, 1, 5] 47, MacroEdge.mk [3, 7, 5] 35, MacroEdge.mk [3, 7, 7, 1] 49, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1, 2, 1] 44, MacroEdge.mk [9, 1, 2, 5] 48, MacroEdge.mk [9, 1, 6] 36, MacroEdge.mk [9, 3, 1, 1] 45, MacroEdge.mk [9, 3, 1, 5] 49, MacroEdge.mk [13] 11]
private def certK5_t158 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6]
private def certK5_t159 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 15, MacroEdge.mk [5, 3, 1] 29, MacroEdge.mk [5, 3, 3, 1] 43, MacroEdge.mk [5, 3, 3, 5] 47, MacroEdge.mk [5, 3, 7] 35, MacroEdge.mk [5, 7] 21, MacroEdge.mk [5, 9] 23, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK5_t160 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 16, MacroEdge.mk [6, 3, 1] 30, MacroEdge.mk [6, 3, 3, 1] 44, MacroEdge.mk [6, 3, 3, 5] 48, MacroEdge.mk [6, 7] 22, MacroEdge.mk [6, 9] 24, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK5_t161 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 17, MacroEdge.mk [7, 3, 1] 31, MacroEdge.mk [7, 3, 3, 1] 45, MacroEdge.mk [7, 3, 3, 5] 49, MacroEdge.mk [7, 7] 23, MacroEdge.mk [7, 9] 25, MacroEdge.mk [11] 9, MacroEdge.mk [13] 11]
private def certK5_chunk_0 : List (List MacroEdge) := [certK5_t0, certK5_t1, certK5_t2, certK5_t3, certK5_t4, certK5_t5, certK5_t6, certK5_t7, certK5_t8]
private def certK5_chunk_1 : List (List MacroEdge) := [certK5_t9, certK5_t10, certK5_t11, certK5_t12, certK5_t13, certK5_t14, certK5_t15, certK5_t16, certK5_t17]
private def certK5_chunk_2 : List (List MacroEdge) := [certK5_t18, certK5_t19, certK5_t20, certK5_t21, certK5_t22, certK5_t23, certK5_t24, certK5_t25, certK5_t26]
private def certK5_chunk_3 : List (List MacroEdge) := [certK5_t27, certK5_t28, certK5_t29, certK5_t30, certK5_t31, certK5_t32, certK5_t33, certK5_t34, certK5_t35]
private def certK5_chunk_4 : List (List MacroEdge) := [certK5_t36, certK5_t37, certK5_t38, certK5_t39, certK5_t40, certK5_t41, certK5_t42, certK5_t43, certK5_t44]
private def certK5_chunk_5 : List (List MacroEdge) := [certK5_t45, certK5_t46, certK5_t47, certK5_t48, certK5_t49, certK5_t50, certK5_t51, certK5_t52, certK5_t53]
private def certK5_chunk_6 : List (List MacroEdge) := [certK5_t54, certK5_t55, certK5_t56, certK5_t57, certK5_t58, certK5_t59, certK5_t60, certK5_t61, certK5_t62]
private def certK5_chunk_7 : List (List MacroEdge) := [certK5_t63, certK5_t64, certK5_t65, certK5_t66, certK5_t67, certK5_t68, certK5_t69, certK5_t70, certK5_t71]
private def certK5_chunk_8 : List (List MacroEdge) := [certK5_t72, certK5_t73, certK5_t74, certK5_t75, certK5_t76, certK5_t77, certK5_t78, certK5_t79, certK5_t80]
private def certK5_chunk_9 : List (List MacroEdge) := [certK5_t81, certK5_t82, certK5_t83, certK5_t84, certK5_t85, certK5_t86, certK5_t87, certK5_t88, certK5_t89]
private def certK5_chunk_10 : List (List MacroEdge) := [certK5_t90, certK5_t91, certK5_t92, certK5_t93, certK5_t94, certK5_t95, certK5_t96, certK5_t97, certK5_t98]
private def certK5_chunk_11 : List (List MacroEdge) := [certK5_t99, certK5_t100, certK5_t101, certK5_t102, certK5_t103, certK5_t104, certK5_t105, certK5_t106, certK5_t107]
private def certK5_chunk_12 : List (List MacroEdge) := [certK5_t108, certK5_t109, certK5_t110, certK5_t111, certK5_t112, certK5_t113, certK5_t114, certK5_t115, certK5_t116]
private def certK5_chunk_13 : List (List MacroEdge) := [certK5_t117, certK5_t118, certK5_t119, certK5_t120, certK5_t121, certK5_t122, certK5_t123, certK5_t124, certK5_t125]
private def certK5_chunk_14 : List (List MacroEdge) := [certK5_t126, certK5_t127, certK5_t128, certK5_t129, certK5_t130, certK5_t131, certK5_t132, certK5_t133, certK5_t134]
private def certK5_chunk_15 : List (List MacroEdge) := [certK5_t135, certK5_t136, certK5_t137, certK5_t138, certK5_t139, certK5_t140, certK5_t141, certK5_t142, certK5_t143]
private def certK5_chunk_16 : List (List MacroEdge) := [certK5_t144, certK5_t145, certK5_t146, certK5_t147, certK5_t148, certK5_t149, certK5_t150, certK5_t151, certK5_t152]
private def certK5_chunk_17 : List (List MacroEdge) := [certK5_t153, certK5_t154, certK5_t155, certK5_t156, certK5_t157, certK5_t158, certK5_t159, certK5_t160, certK5_t161]
private def certK5_weights : List Nat := [5858, 2333, 3527, 3969, 2159, 1629, 3783, 4036, 1875, 3258, 2449, 1260, 3371, 1866, 2632, 3439, 1968, 1256, 4920, 2304, 4039, 3672, 1905, 1497, 4639, 3215, 1646, 3644, 2493, 1617, 5155, 2628, 3449, 2968, 1879, 1209, 4471, 2154, 3482, 3314, 2598, 1754, 5513, 3965, 2021, 2868, 2248, 1619, 4063, 2700, 2825, 2845, 1791, 1263, 5464, 2439, 3876, 3751, 2435, 1415, 3335, 4885, 2093, 2999, 2781, 1311, 4461, 2015, 2659, 2814, 1812, 1286, 5544, 1870, 3249, 3192, 2192, 2014, 4223, 4016, 1691, 3910, 2640, 1425, 4332, 3333, 4153, 2233, 2296, 1312, 4326, 2671, 3321, 3384, 2420, 1662, 6264, 3444, 2005, 2967, 2206, 1734, 4282, 3300, 3573, 2699, 1894, 1189, 5205, 2567, 3684, 2960, 1984, 1854, 4256, 3985, 2123, 3680, 2129, 1465, 4104, 1677, 2888, 2885, 1489, 1531, 4536, 2195, 3576, 4164, 1969, 1464, 4352, 4353, 1813, 3467, 1966, 1305, 4233, 2527, 3650, 2725, 1925, 988, 4962, 2368, 2823, 4559, 2299, 1306, 4804, 3096, 1721, 3296, 3024, 1538, 3895, 2854, 3263, 2584, 1716, 1140]
private def certK5_uTable : List (Nat × Nat × Nat) := [(3, 4, 846), (3, 8, 566), (3, 16, 378), (3, 32, 253), (3, 64, 169), (3, 128, 113), (3, 256, 75), (3, 512, 50), (3, 1024, 33), (3, 2048, 22), (3, 4096, 15), (3, 8192, 10), (3, 16384, 6), (9, 16, 716), (9, 32, 479), (9, 64, 320), (9, 128, 214), (9, 256, 143), (9, 512, 95), (9, 1024, 64), (9, 2048, 42), (9, 4096, 28), (9, 8192, 19), (9, 16384, 12), (9, 32768, 8), (9, 65536, 5), (27, 64, 606), (27, 128, 405), (27, 256, 271), (27, 512, 181), (27, 1024, 121), (27, 2048, 81), (27, 4096, 54), (27, 8192, 36), (27, 16384, 24), (27, 32768, 16), (27, 65536, 10), (27, 131072, 7), (81, 128, 766), (81, 256, 513), (81, 512, 343), (81, 1024, 229), (81, 2048, 153), (81, 4096, 102), (81, 8192, 68), (81, 16384, 45), (81, 32768, 30), (81, 65536, 20), (81, 131072, 13), (81, 262144, 9)]
private def certK5_lift_0 : List Nat := [5858, 2333, 3527, 3969, 2159, 1629, 3783, 4036, 1875, 3258, 2449, 1260, 3371, 1866, 2632, 3439, 1968, 1256, 4920, 2304, 4039, 3672, 1905, 1497, 4639, 3215, 1646, 3644, 2493, 1617, 5155, 2628, 3449, 2968, 1879, 1209, 4471, 2154, 3482, 3314, 2598, 1754, 5513, 3965, 2021, 2868, 2248, 1619, 4063, 2700, 2825, 2845, 1791, 1263, 5464, 2439, 3876, 3751, 2435, 1415, 3335, 4885, 2093, 2999, 2781, 1311, 4461, 2015, 2659, 2814, 1812, 1286, 5544, 1870, 3249, 3192, 2192, 2014, 4223, 4016, 1691, 3910, 2640, 1425, 4332, 3333, 4153, 2233, 2296, 1312, 4326, 2671, 3321, 3384, 2420, 1662, 6264, 3444, 2005, 2967, 2206, 1734, 4282, 3300, 3573, 2699, 1894, 1189, 5205, 2567, 3684, 2960, 1984, 1854, 4256, 3985, 2123, 3680, 2129, 1465, 4104, 1677, 2888, 2885, 1489, 1531, 4536, 2195, 3576, 4164, 1969, 1464, 4352, 4353, 1813, 3467, 1966, 1305, 4233, 2527, 3650, 2725, 1925, 988, 4962, 2368, 2823, 4559, 2299, 1306, 4804, 3096, 1721, 3296, 3024, 1538, 3895, 2854, 3263, 2584, 1716, 1140]
private def certK5_lift_1 : List Nat := [5205, 2333, 3527, 2960, 1984, 1415, 3335, 3985, 1875, 2999, 2129, 1260, 3371, 1677, 2632, 2814, 1489, 1256, 4536, 1870, 3249, 3192, 1905, 1464, 4223, 3215, 1646, 3467, 1966, 1305, 4233, 2527, 3449, 2233, 1879, 988, 4326, 2154, 2823, 3314, 2299, 1306, 4804, 3096, 1721, 2868, 2206, 1538, 3895, 2700, 2825, 2584, 1716, 1140]
private def certK5_lift_2 : List Nat := [4326, 1870, 2823, 2960, 1905, 1306, 3335, 3096, 1646, 2868, 1966, 1260, 3371, 1677, 2632, 2233, 1489, 988]
private def certK5_lift_3 : List Nat := [3335, 1677, 1646, 2233, 1489, 988]
private def certK5_lift_4 : List Nat := [1489, 988]

private def certK5_chunks : List (List (List MacroEdge)) :=
  [certK5_chunk_0, certK5_chunk_1, certK5_chunk_2, certK5_chunk_3, certK5_chunk_4, certK5_chunk_5,
   certK5_chunk_6, certK5_chunk_7, certK5_chunk_8, certK5_chunk_9, certK5_chunk_10, certK5_chunk_11,
   certK5_chunk_12, certK5_chunk_13, certK5_chunk_14, certK5_chunk_15, certK5_chunk_16, certK5_chunk_17]

private def certK5_liftTable : List (List Nat) :=
  [certK5_lift_0, certK5_lift_1, certK5_lift_2, certK5_lift_3, certK5_lift_4]

/-- Verified `K = 5, d_max = 4, β_up = 29/50 = 0.58` CW certificate (`162` states, `1439` edges). -/
def certK5 : CWCert := {
  K := 5, p := 29, q := 50, minM := 3, kappa := 3, bThresh := 7282, prec := 1000,
  weights := certK5_weights,
  uTable := certK5_uTable,
  trees := certK5_chunks.flatten
}

/-- One level check for precomputed lift-minimum table `tbl[d]`. -/
def checkLiftStep (K d : Nat) (prev cur : List Nat) : Bool :=
  cur.length == 2 * 3 ^ (K - 1 - d) &&
  (List.range cur.length).all fun i =>
    let r := invUnitIdx i
    let stride := 3 ^ (K - d)
    cur.getD i 0 ==
      Nat.min (prev.getD (unitIdx r) 0)
        (Nat.min (prev.getD (unitIdx (r + stride)) 0)
                 (prev.getD (unitIdx (r + 2 * stride)) 0))

/-- Full precomputed lift-minimum table verifier. -/
def checkLiftTable (c : CWCert) (tbl : List (List Nat)) : Bool :=
  1 <= c.K &&
  tbl.length == c.K &&
  (tbl.getD 0 [] == c.weights) &&
  (List.range (c.K - 1)).all fun d =>
    checkLiftStep c.K (d + 1) (tbl.getD d []) (tbl.getD (d + 1) [])

/-- Accelerated edge loop replacing `minLiftWGo` with O(1)-depth `tbl` lookup. -/
def checkTreeEdgesFast (c : CWCert) (tbl : List (List Nat)) (r wR : Nat) :
    List MacroEdge → Nat → Bool
  | [], acc => wR * c.prec <= acc
  | e :: rest, acc =>
    if e.steps.isEmpty || e.steps.length >= c.K then false else
    match stepCheck c.K c.minM r e.steps with
    | none => false
    | some (sTot, d, _, rNext) =>
      let den := 3 ^ d
      let num := 2 ^ sTot
      match c.uTable[e.uIdx]? with
      | none => false
      | some (uDen, uNum2, uVal) =>
        if uDen != den || uNum2 != num then false else
        if !(num - 1 <= c.kappa * (num - den) && num <= c.bThresh * den) then false else
        let mw := (tbl.getD d []).getD (unitIdx rNext) 0
        if mw == 0 then false else
        checkTreeEdgesFast c tbl r wR rest (acc + mw * uVal)

/-- Accelerated state-level CW tree verifier using `tbl`. -/
def checkTreeFast (c : CWCert) (tbl : List (List Nat)) (i : Nat) (edges : List MacroEdge) : Bool :=
  let r := invUnitIdx i
  let wR := c.weights.getD i 0
  if edges.isEmpty || !noPrefixPairs (edges.map (·.steps)) then false else
  checkTreeEdgesFast c tbl r wR edges 0

/-- Chunked 9-state tree verifier for `certK5`. -/
def checkChunkFast (c : CWCert) (tbl : List (List Nat)) (k : Nat)
    (chunk : List (List MacroEdge)) : Bool :=
  chunk.length == 9 &&
  (List.range 9).all fun j => checkTreeFast c tbl (9 * k + j) (chunk.getD j [])

private theorem minLiftWGo_glb_spec (remMod rNext : Nat) (weights : List Nat) :
    ∀ l : Nat, (∀ j : Nat, j < l → 1 ≤ weights.getD (unitIdx (rNext + j * remMod)) 0) →
      ∀ acc : Nat,
        (1 ≤ acc →
          1 ≤ minLiftWGo remMod rNext weights l acc ∧
          minLiftWGo remMod rNext weights l acc ≤ acc ∧
          (∀ j : Nat, j < l → minLiftWGo remMod rNext weights l acc ≤ weights.getD (unitIdx (rNext + j * remMod)) 0) ∧
          (∀ x : Nat, x ≤ acc → (∀ j : Nat, j < l → x ≤ weights.getD (unitIdx (rNext + j * remMod)) 0) →
            x ≤ minLiftWGo remMod rNext weights l acc)) ∧
        (1 ≤ l → acc = 0 →
          1 ≤ minLiftWGo remMod rNext weights l acc ∧
          (∀ j : Nat, j < l → minLiftWGo remMod rNext weights l acc ≤ weights.getD (unitIdx (rNext + j * remMod)) 0) ∧
          (∀ x : Nat, (∀ j : Nat, j < l → x ≤ weights.getD (unitIdx (rNext + j * remMod)) 0) →
            x ≤ minLiftWGo remMod rNext weights l acc)) := by
  intro l
  induction l with
  | zero =>
    intro _ acc
    refine ⟨fun h => ⟨h, Nat.le_refl _, fun _ hj => by omega, fun x hx _ => hx⟩, fun hl => by omega⟩
  | succ l ih =>
    intro hw acc
    let w := weights.getD (unitIdx (rNext + l * remMod)) 0
    have hw_l : 1 ≤ w := hw l (by omega)
    have hw' : ∀ j : Nat, j < l → 1 ≤ weights.getD (unitIdx (rNext + j * remMod)) 0 :=
      fun j hj => hw j (by omega)
    let acc' := if acc == 0 then w else Nat.min acc w
    have hdef : minLiftWGo remMod rNext weights (l + 1) acc =
        minLiftWGo remMod rNext weights l acc' := rfl
    rw [hdef]
    constructor
    · intro hacc
      have hne : (acc == 0) = false := by simp; omega
      have hacc'_eq : acc' = Nat.min acc w := by dsimp [acc']; simp [hne]
      have hacc'_pos : 1 ≤ acc' := by rw [hacc'_eq]; exact Nat.le_min.mpr ⟨hacc, hw_l⟩
      have hih := (ih hw' acc').1 hacc'_pos
      refine ⟨hih.1, Nat.le_trans hih.2.1 (by rw [hacc'_eq]; exact Nat.min_le_left _ _), ?_, ?_⟩
      · intro j hj
        by_cases hjl : j < l
        · exact hih.2.2.1 j hjl
        · have hj_eq : j = l := by omega
          subst hj_eq
          exact Nat.le_trans hih.2.1 (by rw [hacc'_eq]; exact Nat.min_le_right _ _)
      · intro x hx hxj
        apply hih.2.2.2 x
        · rw [hacc'_eq]; exact Nat.le_min.mpr ⟨hx, hxj l (by omega)⟩
        · intro j hj; exact hxj j (by omega)
    · intro _ hacc0
      subst hacc0
      have hacc'_eq : acc' = w := rfl
      have hacc'_pos : 1 ≤ acc' := by rw [hacc'_eq]; exact hw_l
      have hih := (ih hw' acc').1 hacc'_pos
      refine ⟨hih.1, ?_, ?_⟩
      · intro j hj
        by_cases hjl : j < l
        · exact hih.2.2.1 j hjl
        · have hj_eq : j = l := by omega
          subst hj_eq
          change minLiftWGo remMod rNext weights j acc' ≤ acc'
          exact hih.2.1
      · intro x hxj
        apply hih.2.2.2 x
        · rw [hacc'_eq]; exact hxj l (by omega)
        · intro j hj; exact hxj j (by omega)

private theorem checkLiftTable_spec (c : CWCert) (tbl : List (List Nat))
    (hlift : checkLiftTable c tbl = true)
    (hw_len : c.weights.length = 2 * 3 ^ (c.K - 1))
    (hw_pos : ∀ j : Nat, j < c.weights.length → 1 ≤ c.weights.getD j 0) :
    ∀ d : Nat, d < c.K → ∀ rNext : Nat, rNext < 3 ^ (c.K - d) → rNext % 3 ≠ 0 →
      (tbl.getD d []).getD (unitIdx rNext) 0 =
        minLiftWGo (3 ^ (c.K - d)) rNext c.weights (3 ^ d) 0 := by
  unfold checkLiftTable at hlift
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at hlift
  rcases hlift with ⟨⟨⟨hK1, _htbl_len⟩, htbl0⟩, hsteps⟩
  have hchar : ∀ d : Nat, d < c.K → ∀ rNext : Nat, rNext < 3 ^ (c.K - d) → rNext % 3 ≠ 0 →
      (∀ j : Nat, j < 3 ^ d →
        (tbl.getD d []).getD (unitIdx rNext) 0 ≤ c.weights.getD (unitIdx (rNext + j * 3 ^ (c.K - d))) 0) ∧
      (∀ x : Nat,
        (∀ j : Nat, j < 3 ^ d → x ≤ c.weights.getD (unitIdx (rNext + j * 3 ^ (c.K - d))) 0) →
        x ≤ (tbl.getD d []).getD (unitIdx rNext) 0) := by
    intro d
    induction d with
    | zero =>
      intro _ rNext _ _
      rw [htbl0]
      simp only [Nat.sub_zero, Nat.pow_zero, Nat.zero_mul, Nat.add_zero]
      constructor
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0
        simp
      · intro x hx
        simpa using hx 0 (by decide)
    | succ d ih =>
      intro hd_lt rNext hr_lt hr3
      have hd_step := hsteps d (by omega)
      unfold checkLiftStep at hd_step
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hd_step
      rcases hd_step with ⟨hcur_len, hcur_all⟩
      have hi_lt : unitIdx rNext < (tbl.getD (d + 1) []).length := by
        rw [hcur_len]
        have hu := unitIdx_lt_bound (by omega : 1 ≤ c.K - (d + 1)) hr_lt hr3
        rwa [show c.K - (d + 1) - 1 = c.K - 1 - (d + 1) by omega] at hu
      have hcur_eq := hcur_all (unitIdx rNext) hi_lt
      rw [invUnitIdx_unitIdx hr3] at hcur_eq
      let stride := 3 ^ (c.K - (d + 1))
      have hK_split : c.K - d = (c.K - (d + 1)) + 1 := by omega
      have hpow_split : 3 ^ (c.K - d) = 3 * stride := by
        dsimp [stride]; rw [hK_split, Nat.pow_succ, Nat.mul_comm]
      have hdiv3_stride : 3 ∣ stride := by
        dsimp [stride]
        refine ⟨3 ^ (c.K - (d + 1) - 1), ?_⟩
        have hs1 : c.K - (d + 1) = (c.K - (d + 1) - 1) + 1 := by omega
        conv => lhs; rw [hs1, Nat.pow_succ, Nat.mul_comm]
      have hr_a : ∀ a : Nat, a < 3 →
          rNext + a * stride < 3 ^ (c.K - d) ∧ (rNext + a * stride) % 3 ≠ 0 := by
        intro a ha
        constructor
        · rw [hpow_split]
          have hlt : rNext < stride := hr_lt
          rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;> omega
        · rcases hdiv3_stride with ⟨t, ht⟩
          rw [ht]
          have : a * (3 * t) = 3 * (a * t) := by ac_rfl
          rw [this, Nat.add_mul_mod_self_left]
          exact hr3
      have ih0 := ih (by omega) (rNext + 0 * stride) (hr_a 0 (by decide)).1 (hr_a 0 (by decide)).2
      have ih1 := ih (by omega) (rNext + 1 * stride) (hr_a 1 (by decide)).1 (hr_a 1 (by decide)).2
      have ih2 := ih (by omega) (rNext + 2 * stride) (hr_a 2 (by decide)).1 (hr_a 2 (by decide)).2
      simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at ih0 ih1 ih2
      rw [hcur_eq]
      constructor
      · intro j hj
        have hj3 : j % 3 < 3 := Nat.mod_lt j (by decide)
        have hjd : j / 3 < 3 ^ d := by
          have : 3 ^ (d + 1) = 3 * 3 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
          omega
        have hj_eq : j = j % 3 + 3 * (j / 3) := by omega
        have hidx_eq : rNext + j * stride =
            (rNext + (j % 3) * stride) + (j / 3) * 3 ^ (c.K - d) := by
          rw [hpow_split]
          conv => lhs; rw [hj_eq, Nat.add_mul]
          ac_rfl
        rw [hidx_eq]
        rcases (by omega : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2) with h0 | h1 | h2
        · rw [h0, Nat.zero_mul, Nat.add_zero]
          exact Nat.le_trans (Nat.min_le_left _ _) (ih0.1 (j / 3) hjd)
        · rw [h1, Nat.one_mul]
          exact Nat.le_trans (Nat.min_le_right _ _)
            (Nat.le_trans (Nat.min_le_left _ _) (ih1.1 (j / 3) hjd))
        · rw [h2]
          exact Nat.le_trans (Nat.min_le_right _ _)
            (Nat.le_trans (Nat.min_le_right _ _) (ih2.1 (j / 3) hjd))
      · intro x hx
        have hle0 : x ≤ (tbl.getD d []).getD (unitIdx rNext) 0 := by
          apply ih0.2
          intro b hb
          have hidx_eq : rNext + b * 3 ^ (c.K - d) = rNext + (3 * b) * stride := by
            rw [hpow_split]; ac_rfl
          rw [hidx_eq]
          exact hx (3 * b) (by rw [Nat.pow_succ]; omega)
        have hle1 : x ≤ (tbl.getD d []).getD (unitIdx (rNext + stride)) 0 := by
          apply ih1.2
          intro b hb
          have hidx_eq : rNext + stride + b * 3 ^ (c.K - d) = rNext + (1 + 3 * b) * stride := by
            rw [hpow_split, Nat.add_mul, Nat.one_mul]; ac_rfl
          rw [hidx_eq]
          exact hx (1 + 3 * b) (by rw [Nat.pow_succ]; omega)
        have hle2 : x ≤ (tbl.getD d []).getD (unitIdx (rNext + 2 * stride)) 0 := by
          apply ih2.2
          intro b hb
          have hidx_eq : rNext + 2 * stride + b * 3 ^ (c.K - d) = rNext + (2 + 3 * b) * stride := by
            rw [hpow_split, Nat.add_mul]; ac_rfl
          rw [hidx_eq]
          exact hx (2 + 3 * b) (by rw [Nat.pow_succ]; omega)
        exact Nat.le_min.mpr ⟨hle0, Nat.le_min.mpr ⟨hle1, hle2⟩⟩
  intro d hd rNext hr_lt hr3
  have hw_visit : ∀ j : Nat, j < 3 ^ d → 1 ≤ c.weights.getD (unitIdx (rNext + j * 3 ^ (c.K - d))) 0 := by
    intro j hj
    apply hw_pos
    rw [hw_len]
    apply unitIdx_lt_bound hK1
    · have hpow_split : 3 ^ c.K = 3 ^ d * 3 ^ (c.K - d) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      rw [hpow_split]
      have h1 : (j + 1) * 3 ^ (c.K - d) ≤ 3 ^ d * 3 ^ (c.K - d) := Nat.mul_le_mul_right _ hj
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    · have hK_d : 1 ≤ c.K - d := by omega
      have hsplit : 3 ^ (c.K - d) = 3 * 3 ^ (c.K - d - 1) := by
        conv => lhs; rw [show c.K - d = (c.K - d - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      rw [hsplit]
      have : j * (3 * 3 ^ (c.K - d - 1)) = 3 * (j * 3 ^ (c.K - d - 1)) := by ac_rfl
      rw [this, Nat.add_mul_mod_self_left]
      exact hr3
  have hspec := (minLiftWGo_glb_spec (3 ^ (c.K - d)) rNext c.weights (3 ^ d) hw_visit 0).2
    (Nat.pow_pos (by decide)) rfl
  have hc := hchar d hd rNext hr_lt hr3
  exact Nat.le_antisymm (hspec.2.2 _ hc.1) (hc.2 _ hspec.2.1)

private theorem stepCheckGo_rNext_spec (K minM : Nat) :
    ∀ (steps : List Nat) (rCur curS curD curC sTot dTot cTot rNext : Nat),
      curD + steps.length < K →
      (1 ≤ steps.length ∨ (1 ≤ curD ∧ rCur < 3 ^ (K - curD) ∧ rCur % 3 ≠ 0)) →
      stepCheckGo K minM rCur curS curD curC steps = some (sTot, dTot, cTot, rNext) →
      dTot = curD + steps.length ∧ rNext < 3 ^ (K - dTot) ∧ rNext % 3 ≠ 0 := by
  intro steps
  induction steps with
  | nil =>
    intro rCur curS curD curC sTot dTot cTot rNext hK hcond hsc
    simp only [stepCheckGo, Option.some.injEq, Prod.mk.injEq] at hsc
    rcases hsc with ⟨rfl, rfl, rfl, rfl⟩
    rcases hcond with hlen | ⟨_, hlt, h3⟩
    · simp at hlen
    · exact ⟨by simp, hlt, h3⟩
  | cons s rest ih =>
    intro rCur curS curD curC sTot dTot cTot rNext hK _ hsc
    unfold stepCheckGo at hsc
    by_cases hs0 : s == 0
    · simp [hs0] at hsc
    · simp only [hs0, Bool.false_eq_true, ↓reduceIte] at hsc
      by_cases hcond : (3 ^ (curD + 1) < 2 ^ (curS + s) &&
          curC * 2 ^ s + 3 ^ curD < (2 ^ (curS + s) - 3 ^ (curD + 1)) * minM &&
          (rCur * 2 ^ s) % 3 == 1) = true
      · simp only [hcond, ↓reduceIte] at hsc
        let nxt := ((rCur * 2 ^ s - 1) / 3) % 3 ^ (K - (curD + 1))
        by_cases hnxt3 : (nxt % 3 != 0) = true
        · simp only [hnxt3, ↓reduceIte] at hsc
          have hnxt_mod3 : nxt % 3 ≠ 0 := by simpa using hnxt3
          have hnxt_lt : nxt < 3 ^ (K - (curD + 1)) := Nat.mod_lt _ (Nat.pow_pos (by decide))
          have hih := ih nxt (curS + s) (curD + 1) (curC * 2 ^ s + 3 ^ curD) sTot dTot cTot rNext
            (by simp only [List.length_cons] at hK; omega)
            (Or.inr ⟨by omega, hnxt_lt, hnxt_mod3⟩) hsc
          refine ⟨by simp only [List.length_cons]; omega, hih.2.1, hih.2.2⟩
        · simp [hnxt3] at hsc
      · simp [hcond] at hsc

private theorem checkTreeEdgesFast_eq (c : CWCert) (tbl : List (List Nat))
    (hlift : checkLiftTable c tbl = true)
    (hw_len : c.weights.length = 2 * 3 ^ (c.K - 1))
    (hw_pos : ∀ j : Nat, j < c.weights.length → 1 ≤ c.weights.getD j 0) :
    ∀ (r wR : Nat) (edges : List MacroEdge) (acc : Nat),
      checkTreeEdgesFast c tbl r wR edges acc = checkTreeEdges c r wR edges acc := by
  intro r wR edges
  induction edges with
  | nil => intro acc; rfl
  | cons e rest ih =>
    intro acc
    unfold checkTreeEdgesFast checkTreeEdges
    by_cases he : (e.steps.isEmpty || e.steps.length >= c.K) = true
    · simp [he]
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      have he_len1 : 1 ≤ e.steps.length := by
        cases h : e.steps with
        | nil => exfalso; apply he; simp [h]
        | cons _ _ => simp
      have he_lenK : e.steps.length < c.K := by
        have hnot : ¬ (e.steps.length ≥ c.K) := fun h => he (by simp [h])
        omega
      cases hsc : stepCheck c.K c.minM r e.steps with
      | none => simp
      | some v =>
        rcases v with ⟨sTot, d, cTot, rNext⟩
        simp only []
        cases hu : c.uTable[e.uIdx]? with
        | none => simp
        | some uv =>
          rcases uv with ⟨uDen, uNum2, uVal⟩
          simp only []
          by_cases hmatch : (uDen != 3 ^ d || uNum2 != 2 ^ sTot) = true
          · simp [hmatch]
          · simp only [hmatch, Bool.false_eq_true, ↓reduceIte]
            by_cases hkb : (!(2 ^ sTot - 1 <= c.kappa * (2 ^ sTot - 3 ^ d) &&
                2 ^ sTot <= c.bThresh * 3 ^ d)) = true
            · simp [hkb]
            · simp only [hkb, Bool.false_eq_true, ↓reduceIte]
              have hrspec := stepCheckGo_rNext_spec c.K c.minM e.steps r 0 0 0 sTot d cTot rNext
                (by omega) (Or.inl he_len1) hsc
              have hmw_eq : (tbl.getD d []).getD (unitIdx rNext) 0 =
                  minLiftWGo (3 ^ (c.K - d)) rNext c.weights (3 ^ d) 0 :=
                checkLiftTable_spec c tbl hlift hw_len hw_pos d
                  (by omega) rNext hrspec.2.1 hrspec.2.2
              rw [hmw_eq]
              by_cases hmw0 : (minLiftWGo (3 ^ (c.K - d)) rNext c.weights (3 ^ d) 0 == 0) = true
              · simp [hmw0]
              · simp only [hmw0, Bool.false_eq_true, ↓reduceIte]
                exact ih (acc + minLiftWGo (3 ^ (c.K - d)) rNext c.weights (3 ^ d) 0 * uVal)

private theorem checkTreeFast_eq (c : CWCert) (tbl : List (List Nat))
    (hlift : checkLiftTable c tbl = true)
    (hw_len : c.weights.length = 2 * 3 ^ (c.K - 1))
    (hw_pos : ∀ j : Nat, j < c.weights.length → 1 ≤ c.weights.getD j 0)
    (i : Nat) (edges : List MacroEdge) :
    checkTreeFast c tbl i edges = checkTree c i edges := by
  unfold checkTreeFast checkTree
  by_cases h : (edges.isEmpty || !noPrefixPairs (edges.map (·.steps))) = true
  · simp [h]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact checkTreeEdgesFast_eq c tbl hlift hw_len hw_pos (invUnitIdx i) (c.weights.getD i 0) edges 0

private theorem certK5_weights_ok :
    certK5.weights.all (fun w => decide (1 ≤ w)) = true := by decide

private theorem certK5_uTable_ok :
    certK5.uTable.all (fun (den, num, uVal) =>
      1 <= den && den < num && 1 <= uVal &&
      uVal ^ certK5.q * num ^ certK5.p <= certK5.prec ^ certK5.q * den ^ certK5.p) = true := by decide

private theorem certK5_lift_ok :
    checkLiftTable certK5 certK5_liftTable = true := by decide

private theorem certK5_chunk_0_ok : checkChunkFast certK5 certK5_liftTable 0 certK5_chunk_0 = true := by decide
private theorem certK5_chunk_1_ok : checkChunkFast certK5 certK5_liftTable 1 certK5_chunk_1 = true := by decide
private theorem certK5_chunk_2_ok : checkChunkFast certK5 certK5_liftTable 2 certK5_chunk_2 = true := by decide
private theorem certK5_chunk_3_ok : checkChunkFast certK5 certK5_liftTable 3 certK5_chunk_3 = true := by decide
private theorem certK5_chunk_4_ok : checkChunkFast certK5 certK5_liftTable 4 certK5_chunk_4 = true := by decide
private theorem certK5_chunk_5_ok : checkChunkFast certK5 certK5_liftTable 5 certK5_chunk_5 = true := by decide
private theorem certK5_chunk_6_ok : checkChunkFast certK5 certK5_liftTable 6 certK5_chunk_6 = true := by decide
private theorem certK5_chunk_7_ok : checkChunkFast certK5 certK5_liftTable 7 certK5_chunk_7 = true := by decide
private theorem certK5_chunk_8_ok : checkChunkFast certK5 certK5_liftTable 8 certK5_chunk_8 = true := by decide
private theorem certK5_chunk_9_ok : checkChunkFast certK5 certK5_liftTable 9 certK5_chunk_9 = true := by decide
private theorem certK5_chunk_10_ok : checkChunkFast certK5 certK5_liftTable 10 certK5_chunk_10 = true := by decide
private theorem certK5_chunk_11_ok : checkChunkFast certK5 certK5_liftTable 11 certK5_chunk_11 = true := by decide
private theorem certK5_chunk_12_ok : checkChunkFast certK5 certK5_liftTable 12 certK5_chunk_12 = true := by decide
private theorem certK5_chunk_13_ok : checkChunkFast certK5 certK5_liftTable 13 certK5_chunk_13 = true := by decide
private theorem certK5_chunk_14_ok : checkChunkFast certK5 certK5_liftTable 14 certK5_chunk_14 = true := by decide
private theorem certK5_chunk_15_ok : checkChunkFast certK5 certK5_liftTable 15 certK5_chunk_15 = true := by decide
private theorem certK5_chunk_16_ok : checkChunkFast certK5 certK5_liftTable 16 certK5_chunk_16 = true := by decide
private theorem certK5_chunk_17_ok : checkChunkFast certK5 certK5_liftTable 17 certK5_chunk_17 = true := by decide

private theorem list_getD_append_s17 {α : Type} (xs ys : List α) (d : α) (i : Nat) :
    (xs ++ ys).getD i d = if i < xs.length then xs.getD i d else ys.getD (i - xs.length) d := by
  induction xs generalizing i with
  | nil => simp [List.getD]
  | cons x xs ih =>
    cases i with
    | zero => simp [List.getD]
    | succ i' =>
      simp only [List.cons_append, List.getD_cons_succ, List.length_cons]
      rw [ih i']
      by_cases h : i' < xs.length
      · have h' : i' + 1 < xs.length + 1 := by omega
        simp [h, h']
      · have h' : ¬ (i' + 1 < xs.length + 1) := by omega
        simp [h, h']

private theorem flatten_chunks_getD_eq {α : Type} :
    ∀ (chunks : List (List α)) (k j : Nat) (d : α),
      (∀ ch ∈ chunks, ch.length = 9) →
      k < chunks.length → j < 9 →
      chunks.flatten.getD (9 * k + j) d = (chunks.getD k []).getD j d := by
  intro chunks
  induction chunks with
  | nil => intro k _ _ _ hk; simp at hk
  | cons ch rest ih =>
    intro k j d hlen hk hj
    have hch_len : ch.length = 9 := hlen ch (List.mem_cons_self _ _)
    simp only [List.flatten_cons]
    rw [list_getD_append_s17, hch_len]
    cases k with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, hj, ↓reduceIte]
      rfl
    | succ k' =>
      have hge : ¬ (9 * (k' + 1) + j < 9) := by omega
      simp only [hge, ↓reduceIte, List.getD_cons_succ]
      have hsub : 9 * (k' + 1) + j - 9 = 9 * k' + j := by omega
      rw [hsub]
      exact ih k' j d (fun c hc => hlen c (List.mem_cons_of_mem _ hc)) (by simp at hk; omega) hj

private theorem flatten_chunks_length {α : Type} :
    ∀ (chunks : List (List α)),
      (∀ ch ∈ chunks, ch.length = 9) →
      chunks.flatten.length = 9 * chunks.length := by
  intro chunks hlen
  induction chunks with
  | nil => simp
  | cons ch rest ih =>
    have hch := hlen ch (List.mem_cons_self _ _)
    have hrest := ih (fun c hc => hlen c (List.mem_cons_of_mem _ hc))
    simp only [List.flatten_cons, List.length_append, hch, hrest, List.length_cons]
    omega

private def hasLen_s17 {α : Type} : List α → Nat → Bool
  | [], 0 => true
  | _ :: xs, n + 1 => hasLen_s17 xs n
  | _, _ => false

private theorem hasLen_eq_s17 {α : Type} (xs : List α) (n : Nat) :
    hasLen_s17 xs n = true → xs.length = n := by
  induction xs generalizing n with
  | nil => cases n <;> simp [hasLen_s17]
  | cons _ xs ih =>
    cases n with
    | zero => simp [hasLen_s17]
    | succ n' => simp only [hasLen_s17, List.length_cons]; intro h; exact congrArg Nat.succ (ih n' h)

private theorem certK5_weights_len_ok : hasLen_s17 certK5.weights 162 = true := by decide

/-- Validity of `certK5` (`K = 5, d_max = 4, p = 29, q = 50`) proved via chunked `decide`. -/
theorem certK5_valid : isValidCW certK5 = true := by
  have hw_len : certK5.weights.length = 2 * 3 ^ (certK5.K - 1) :=
    hasLen_eq_s17 certK5.weights 162 certK5_weights_len_ok
  have hchunks_len : certK5_chunks.length = 18 := rfl
  have hchunks_9 : ∀ ch ∈ certK5_chunks, ch.length = 9 := by
    intro ch hch
    simp only [certK5_chunks, List.mem_cons, List.not_mem_nil, or_false] at hch
    rcases hch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have ht_len : certK5.trees.length = 2 * 3 ^ (certK5.K - 1) := by
    rw [show certK5.trees = certK5_chunks.flatten from rfl,
        flatten_chunks_length certK5_chunks hchunks_9, hchunks_len]
    decide
  have hw_pos : ∀ j : Nat, j < certK5.weights.length → 1 ≤ certK5.weights.getD j 0 := by
    intro j hj
    exact decide_eq_true_eq.mp (list_all_getD_s17 certK5.weights (fun w => decide (1 ≤ w)) 0 certK5_weights_ok j hj)
  have hchunk_ok : ∀ k : Nat, k < 18 →
      checkChunkFast certK5 certK5_liftTable k (certK5_chunks.getD k []) = true := by
    intro k hk
    rcases (by omega :
        k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨
        k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certK5_chunk_0_ok
    · exact certK5_chunk_1_ok
    · exact certK5_chunk_2_ok
    · exact certK5_chunk_3_ok
    · exact certK5_chunk_4_ok
    · exact certK5_chunk_5_ok
    · exact certK5_chunk_6_ok
    · exact certK5_chunk_7_ok
    · exact certK5_chunk_8_ok
    · exact certK5_chunk_9_ok
    · exact certK5_chunk_10_ok
    · exact certK5_chunk_11_ok
    · exact certK5_chunk_12_ok
    · exact certK5_chunk_13_ok
    · exact certK5_chunk_14_ok
    · exact certK5_chunk_15_ok
    · exact certK5_chunk_16_ok
    · exact certK5_chunk_17_ok
  have htrees_ok : (List.range certK5.trees.length).all
      (fun i => checkTree certK5 i (certK5.trees.getD i [])) = true := by
    rw [List.all_eq_true]
    intro i hi
    rw [List.mem_range, ht_len] at hi
    change i < 2 * 3 ^ (5 - 1) at hi
    have hk : i / 9 < 18 := by omega
    have hj : i % 9 < 9 := Nat.mod_lt i (by decide)
    have hi_eq : i = 9 * (i / 9) + (i % 9) := by omega
    have htree_get : certK5.trees.getD i [] = (certK5_chunks.getD (i / 9) []).getD (i % 9) [] := by
      change certK5_chunks.flatten.getD i [] = (certK5_chunks.getD (i / 9) []).getD (i % 9) []
      conv => lhs; rw [hi_eq]
      exact flatten_chunks_getD_eq certK5_chunks (i / 9) (i % 9) [] hchunks_9 (by rw [hchunks_len]; exact hk) hj
    have hcf := hchunk_ok (i / 9) hk
    unfold checkChunkFast at hcf
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hcf
    have hfast := hcf.2 (i % 9) hj
    rw [← hi_eq, ← htree_get] at hfast
    rw [checkTreeFast_eq certK5 certK5_liftTable certK5_lift_ok hw_len hw_pos] at hfast
    exact hfast
  unfold isValidCW
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by decide, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩,
    hw_len⟩, ht_len⟩, certK5_weights_ok⟩, certK5_uTable_ok⟩, htrees_ok⟩

/-- Positive upper bound `wMax ≥ 1` for `certK5`. -/
theorem certK5_wMax_pos : 1 ≤ certK5.weights.foldl Nat.max 1 :=
  list_foldl_max_ge_init_s17 certK5.weights 1

/-- **`S17-KL-Obj1` (`K = 5, d_max = 4, β_up = 29/50 = 0.58` All-Scale Lower Bound)**:
    For every divergent orbit `n_div ∈ E_div`, there exist `m0 ≥ 3` and constants `c_num, c_den ≥ 1`
    such that for all `Y ≥ m0` and `x : Nat` with `3 * Y ≤ 2 * x`,
    there is a duplicate-free list `xs` of elements in `A_Y ∩ [1, x]` satisfying
    `c_num * x ^ 29 ≤ c_den * xs.length ^ 50 * Y ^ 29`. -/
theorem upward_macro_tree_B1_K5_lower_bound {n_div : Nat} (hdiv : InEDiv n_div) :
    ∃ m0 c_num c_den : Nat, 3 ≤ m0 ∧ 1 ≤ c_num ∧ 1 ≤ c_den ∧
      ∀ Y x : Nat, m0 ≤ Y → 3 * Y ≤ 2 * x →
        ∃ xs : List Nat, xs.Nodup ∧ (∀ n ∈ xs, NeverBelowY Y n ∧ 1 ≤ n ∧ n ≤ x) ∧
          c_num * x ^ 29 ≤ c_den * xs.length ^ 50 * Y ^ 29 := by
  obtain ⟨m0, hm0, hloc⟩ := eDiv_all_scale_root_localization hdiv
  let wMax := certK5.weights.foldl Nat.max 1
  let K0 := wMax ^ 50 * (certK5.bThresh + 3) ^ 29
  have hK0_pos : 1 ≤ K0 :=
    Nat.mul_pos (Nat.pow_pos certK5_wMax_pos) (Nat.pow_pos (by decide))
  refine ⟨m0, 2 ^ 29, K0 * 3 ^ 29, hm0, by decide,
    Nat.mul_pos hK0_pos (Nat.pow_pos (by decide)), ?_⟩
  intro Y x hY hx
  obtain ⟨a', _, ha'_le, _, ha'_mod4, ha'_min3, ha'_mod3, _, ha'_nb⟩ := hloc Y hY
  have ha'_odd : a' % 2 = 1 := by omega
  have ha'_le_x : a' ≤ x := by omega
  have h2a'_le : 2 * a' ≤ 3 * Y := by omega
  let B := x / a'
  have hB_pos : 1 ≤ B := by
    dsimp [B]
    by_cases h0 : x / a' = 0
    · have hdiv := Nat.div_add_mod x a'
      have hmod := Nat.mod_lt x (by omega : 0 < a')
      rw [h0, Nat.mul_zero, Nat.zero_add] at hdiv
      omega
    · exact Nat.pos_of_ne_zero h0
  have hsound := cw_certificate_sound certK5 certK5_valid Y B a' hB_pos ha'_min3
    ha'_odd ha'_mod3 ha'_nb
  let xs := upMacroTreeBudget certK5 a' B
  refine ⟨xs, hsound.1, fun z hz => ?_, ?_⟩
  · obtain ⟨hz_nb, hz_min, _, _, hz_le, _⟩ := hsound.2.1 z hz
    have hBa' : B * a' ≤ x := by
      dsimp [B]; exact Nat.div_mul_le_self x a'
    exact ⟨hz_nb, by omega, Nat.le_trans hz_le hBa'⟩
  · have hr_lt : a' % 3 ^ 5 < 3 ^ 5 := Nat.mod_lt a' (by decide)
    have hr3 : (a' % 3 ^ 5) % 3 ≠ 0 := by
      have hmod := mod_pow3_of_le_s17 (x := a') (by decide : 1 ≤ 5)
      simp only [Nat.pow_one] at hmod
      rw [hmod]
      exact ha'_mod3
    have hi_lt : unitIdx (a' % 3 ^ 5) < certK5.weights.length := by
      have h := unitIdx_lt_bound (by decide : 1 ≤ 5) hr_lt hr3
      change unitIdx (a' % 3 ^ 5) < 2 * 3 ^ (5 - 1) at h
      have hlen : certK5.weights.length = 2 * 3 ^ (5 - 1) :=
        hasLen_eq_s17 certK5.weights 162 certK5_weights_len_ok
      exact Nat.lt_of_lt_of_eq h hlen.symm
    have hw_ge : 1 ≤ certK5.weights.getD (unitIdx (a' % 3 ^ 5)) 0 :=
      decide_eq_true_eq.mp (list_all_getD_s17 certK5.weights (fun w => decide (1 ≤ w)) 0 certK5_weights_ok _ hi_lt)
    have hw_pow : 1 ≤ certK5.weights.getD (unitIdx (a' % 3 ^ 5)) 0 ^ 50 :=
      Nat.pow_pos hw_ge
    have hB_pow : (B + 3) ^ 29 ≤ K0 * xs.length ^ 50 := by
      have h1 : (B + 3) ^ 29 ≤
          certK5.weights.getD (unitIdx (a' % 3 ^ 5)) 0 ^ 50 * (B + 3) ^ 29 :=
        Nat.le_mul_of_pos_left _ hw_pow
      exact Nat.le_trans h1 hsound.2.2
    have hx_lt : x < (B + 1) * a' := by
      dsimp [B]
      have hdiv := Nat.div_add_mod x a'
      have hmod := Nat.mod_lt x (by omega : 0 < a')
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (x / a') a']
      omega
    have h2x_le : 2 * x ≤ (B + 3) * (3 * Y) := by
      have h1 : 2 * x ≤ 2 * ((B + 1) * a') := by omega
      have h2 : 2 * ((B + 1) * a') = (B + 1) * (2 * a') := by ac_rfl
      have h3 : (B + 1) * (2 * a') ≤ (B + 1) * (3 * Y) := Nat.mul_le_mul_left _ h2a'_le
      have h4 : (B + 1) * (3 * Y) ≤ (B + 3) * (3 * Y) := Nat.mul_le_mul_right _ (by omega)
      omega
    have hpow_x : (2 * x) ^ 29 ≤ ((B + 3) * (3 * Y)) ^ 29 := Nat.pow_le_pow_left h2x_le 29
    rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow] at hpow_x
    have hmul_b : (B + 3) ^ 29 * (3 ^ 29 * Y ^ 29) ≤ (K0 * xs.length ^ 50) * (3 ^ 29 * Y ^ 29) :=
      Nat.mul_le_mul_right _ hB_pow
    have hR : (K0 * xs.length ^ 50) * (3 ^ 29 * Y ^ 29) = (K0 * 3 ^ 29) * xs.length ^ 50 * Y ^ 29 := by
      rw [← Nat.mul_assoc (K0 * xs.length ^ 50) (3 ^ 29) (Y ^ 29),
        Nat.mul_right_comm K0 (xs.length ^ 50) (3 ^ 29)]
    rw [hR] at hmul_b
    exact Nat.le_trans hpow_x hmul_b

/-- **`S17-KL-Obj1` (All-scale `E_div = ∅` reduction at exponent `29/50 = 0.58`)**:
    If `f(x) → ∞`, `3 * f(x) ≤ 2 * x` eventually, and `#(A_{f(x)} ∩ [1, x]) = o((x / f(x))^{29/50})`,
    then `E_div = ∅`. -/
theorem eDiv_empty_of_sparse_A_Y_B1_K5 (f : Nat → Nat)
    (hf_inf : ∀ M : Nat, ∃ X0 : Nat, ∀ x : Nat, X0 ≤ x → M ≤ f x)
    (hf_ceil : ∃ X1 : Nat, ∀ x : Nat, X1 ≤ x → 3 * f x ≤ 2 * x)
    (hf_sparse : ∀ c_num c_den : Nat, 1 ≤ c_num → 1 ≤ c_den →
      ∃ X2 : Nat, ∀ x : Nat, X2 ≤ x →
        ∀ xs : List Nat, xs.Nodup → (∀ n ∈ xs, NeverBelowY (f x) n ∧ 1 ≤ n ∧ n ≤ x) →
          c_den * xs.length ^ 50 * (f x) ^ 29 < c_num * x ^ 29) :
    EDivEmpty :=
  eDiv_empty_of_sparse_A_Y_gen (p := 29) (q := 50) (C_scale := 3)
    (by decide) (by decide) (by decide) (fun _ hdiv => upward_macro_tree_B1_K5_lower_bound hdiv)
    f hf_inf hf_ceil hf_sparse

/-! ## Section 2: `S17-KL-Thm2.1` (KL Farkas Sign-Change Impossibility & Non-Positive Duals) -/

/-- Exact integer-cleared rational power bracket: `lo / prec ≤ (num / den)^(p/q) ≤ hi / prec`. -/
def RatPowBracket (num den p q prec lo hi : Nat) : Prop :=
  lo ^ q * den ^ p ≤ prec ^ q * num ^ p ∧ prec ^ q * num ^ p ≤ hi ^ q * den ^ p

-- 8 rational brackets for lambda_r >= 0 impossibility (prec = 10^12)
private def klBrackets : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(1, 10, 933032991536, 933032991537, 1041379743992, 1041379743993), (2, 5, 757858283255, 757858283256, 1176079022524, 1176079022525), (3, 7, 742997144568, 742997144569, 1189782789484, 1189782789485), (3, 5, 659753955386, 659753955387, 1275424500625, 1275424500626), (17, 25, 624165274450, 624165274451, 1317474008722, 1317474008723), (18, 25, 607097442197, 607097442198, 1339015815194, 1339015815195), (73, 100, 602903913845, 602903913846, 1344456078849, 1344456078850), (21, 25, 558643569036, 558643569037, 1405777725347, 1405777725348)]
private def farkasK2_3_5_a2Lo : Nat := 659753955386
private def farkasK2_3_5_a32Lo : Nat := 1275424500625
private def farkasK2_3_5_mu : List Nat := [216366200, 329468583, 157881632, 141746455, 92515784, 240822555]
private def farkasK2_3_5_nu : List Nat := [32757575, 49651200, 0, 0, 14258563, 0, 0, 0, 37804170, 21611940, 0, 248832545, 0, 0, 164168256, 0, 0, 57300407]
private def farkasK3_17_25_a2Lo : Nat := 624165274450
private def farkasK3_17_25_a32Lo : Nat := 1317474008722
private def farkasK3_17_25_mu : List Nat := [300095604, 482400443, 203724459, 240714387, 115284517, 328000401, 387263435, 434823618, 308500120, 186307254, 149243561, 643823407, 270399802, 622055491, 400850212, 167772166, 103715559, 495865652]
private def farkasK3_17_25_nu : List Nat := [0, 0, 0, 0, 38348580, 0, 0, 0, 259708056, 61439784, 0, 0, 0, 0, 54063375, 0, 0, 416088601, 98435120, 0, 5995239, 0, 0, 0, 60923091, 0, 38549950, 0, 0, 86617082, 0, 0, 0, 0, 0, 0, 0, 157706820, 0, 38026078, 0, 9605211, 0, 0, 0, 0, 23734557, 125740529, 0, 97607306, 78482872, 0, 0, 61762408]
private def farkasK4_18_25_a2Lo : Nat := 607097442197
private def farkasK4_18_25_a32Lo : Nat := 1339015815194
private def farkasK4_18_25_mu : List Nat := [232854213, 385203755, 177966637, 178963858, 107340518, 294793925, 296436529, 324904653, 392083432, 178459850, 104378670, 452236207, 209740051, 489935404, 315350123, 118138919, 75693012, 647483263, 295606337, 340562734, 152589551, 173581148, 74223428, 220237815, 296436529, 347130521, 299070389, 140363196, 107646499, 521089535, 196246783, 475330989, 273549444, 126330647, 70719834, 339852950, 205752764, 488567926, 132703813, 178963858, 84212136, 252993246, 287570226, 304833856, 205321856, 123909976, 107646499, 689279420, 184061853, 489935404, 417457772, 110741479, 66228868, 494273851]
private def farkasK4_18_25_nu : List Nat := [0, 0, 0, 1885118, 0, 0, 3105132, 0, 0, 0, 0, 0, 0, 5114717, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7273400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 71021271, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11980613, 0, 0, 0, 1493163, 7207534, 101565492, 0, 55971770, 0, 0, 0, 0, 0, 57770061, 0, 0, 164441164, 4051262, 0, 0, 0, 0, 0, 116984962, 0, 125530769, 0, 1144450, 58868538, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4415662, 50317230, 0, 0, 0, 0, 43116832, 0, 0, 55971770, 0, 0, 0, 93451925, 0, 19734251, 4375675, 61660150, 0, 0, 0, 0, 99831810, 2459511, 0, 0, 0, 167296854, 35738939, 0, 0, 92195695, 0, 0, 30547461, 0, 0, 39446951, 33980319, 0, 56734424, 0, 37433720, 95157807, 0, 0, 0, 0, 0, 0, 0, 6673166, 23948143, 20629365, 0, 0, 0, 0, 0, 0, 12524034, 16315813, 0, 192695528, 9905288, 0, 0, 206772028]
private def farkasK4_73_100_a2Lo : Nat := 602903913845
private def farkasK4_73_100_a32Lo : Nat := 1344456078849
private def farkasK4_73_100_mu : List Nat := [833963363, 1384906193, 637671548, 765017814, 383948372, 1059328916, 1270550410, 1164375923, 1421458705, 638493737, 373506724, 1628624781, 750542113, 2109046535, 1134332654, 421636537, 271210790, 2359348933, 1060692630, 1225542836, 550055563, 621174811, 266609134, 798052237, 1063879728, 1246540446, 1098229577, 501797775, 460230233, 1883110440, 701004800, 1713322405, 980902254, 451502776, 253204317, 1235458227, 737882571, 1760968218, 480146816, 640415251, 301533841, 914005618, 1031966783, 1092551192, 743860600, 443870289, 385106860, 2540382037, 657701389, 1766254463, 1530604272, 395528740, 237463825, 1823228465]
private def farkasK4_73_100_nu : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 96565197, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 154339594, 0, 0, 0, 0, 0, 0, 29985829, 0, 0, 0, 0, 289237553, 0, 0, 0, 151696735, 98487498, 0, 0, 0, 0, 0, 0, 55140721, 0, 0, 255993685, 0, 0, 0, 8193594, 25867926, 186030735, 0, 195380791, 0, 0, 0, 0, 0, 431025631, 49735668, 0, 582638478, 22541261, 0, 0, 0, 0, 0, 479740713, 0, 464349357, 0, 0, 209317085, 0, 0, 58219535, 0, 0, 163355215, 0, 0, 0, 0, 93051945, 220893776, 0, 0, 0, 0, 174382453, 0, 91458555, 265658932, 0, 0, 33244556, 1232028023, 0, 424601132, 15595874, 112158658, 0, 0, 0, 136826982, 351275019, 13590214, 0, 0, 0, 308557849, 126198090, 0, 0, 324066218, 0, 0, 133177722, 0, 0, 145289711, 160166810, 0, 742794517, 0, 67620894, 714915961, 82493523, 0, 0, 0, 0, 155894227, 0, 37387817, 87595735, 96565197, 0, 0, 0, 0, 93989240, 0, 58219535, 15063446, 0, 795716700, 9081810, 0, 0, 770187996]
private def farkasK4_11_15_a2Lo : Nat := 601512518041
private def farkasK4_11_15_a32Lo : Nat := 1346274407452
private def farkasK4_11_15_mu : List Nat := [11450290972, 19037497357, 8686797913, 10908066694, 5234149525, 14443257045, 18136062621, 15985786140, 19412803382, 8703312681, 5084410696, 22224355829, 10231411205, 30152430878, 15467612815, 5782329412, 3700296956, 32274981485, 14470712447, 16712277154, 7517206111, 8454375502, 3635253314, 10941161896, 14512779311, 17011139251, 15102110499, 6886491354, 6560336663, 25716197671, 9614648473, 23370855956, 13367226236, 6153319916, 3477141524, 16954579186, 10051641912, 24058874943, 6580243841, 8728616426, 4141308754, 12498838988, 14056860414, 14884563908, 10197389618, 6045186436, 5249370044, 34695675300, 8952249515, 24128810085, 20868881014, 5383888147, 3237474115, 25108558920]
private def farkasK4_11_15_nu : List Nat := [0, 0, 0, 1832834790, 0, 0, 3047043469, 0, 0, 0, 0, 1615960397, 2139715164, 5065636005, 0, 0, 0, 0, 0, 1019106945, 830413328, 0, 221796031, 0, 0, 3557224663, 0, 2050877532, 0, 0, 0, 30654202, 0, 0, 439488539, 0, 0, 0, 0, 3989589688, 0, 1380542055, 0, 2571683800, 2111021310, 368730533, 0, 0, 0, 0, 5045377387, 930479713, 0, 0, 3409534250, 0, 0, 0, 115512458, 776672110, 1907926292, 0, 2668682136, 1945650005, 6671508, 0, 0, 0, 6330933836, 730639057, 0, 16525460373, 319256307, 0, 0, 1137263361, 0, 0, 6632596277, 0, 6499649896, 0, 1102473070, 3060902263, 0, 0, 972020408, 1287065456, 0, 3509521824, 613005584, 5377437604, 0, 0, 1233628508, 3163330758, 18438886, 0, 0, 0, 2399788139, 8387817768, 1546899998, 4097502440, 0, 0, 559695195, 20288801861, 0, 5668268153, 467177997, 1147641548, 1170332834, 0, 0, 2019359046, 9940271281, 192036665, 684078148, 2862953960, 0, 3171881275, 1841171027, 0, 774185984, 4436619449, 3234596034, 0, 1902783050, 11091221, 0, 1942957627, 2464699011, 0, 12203968295, 0, 690320758, 10525024246, 1214669744, 3143197773, 1722102645, 0, 0, 2562743365, 0, 530755881, 1168713334, 1482547308, 0, 0, 1890672807, 1257946848, 1541522215, 0, 891770764, 278371255, 756670776, 11026530750, 167443795, 455146944, 273776584, 10805510611]
private def primalK4_37_50_a2Hi : Nat := 598739352310
private def primalK4_37_50_a32Hi : Nat := 1349918445656
private def primalK4_37_50_y : List Nat := [33548, 20258, 12300, 4157, 32058, 7536, 5338, 12854, 220488, 28251, 1004683, 2335, 1941, 3367, 8531, 190465, 5236, 135620, 46903, 672, 1511, 1006096, 1569, 114664, 107841, 1333, 44209, 16456, 11684, 139546, 114210, 277394, 876526, 210247, 183600, 81807, 399780, 47514, 4576, 55320, 92820, 10832, 602560, 5751, 9778, 1111, 72719, 45142, 583669, 70783, 969, 15278, 18284, 41855, 37028, 39301, 500456, 16997, 83723, 22154, 52129, 68553, 166258, 5479, 940512, 707715, 126619, 7039, 23967, 110100, 49152, 1427, 30287, 427569, 402737, 8215, 54316, 2911, 33293, 12431, 18961, 55746, 6657, 24849, 16489, 360948, 3614, 2955, 59875, 6025, 836, 2238, 7352, 73275, 27199, 6836, 361805, 1304651, 42551, 579382, 92109, 751, 9319, 746, 72463, 11119, 25231, 2797, 9900, 22341, 23702, 86779, 8865, 299814, 10348, 39743, 2098, 50299, 13435, 1399, 17894, 31383, 41216, 785, 4650, 99716, 3452, 11993, 11131, 563293, 423908, 153552, 960, 75983, 4386, 16250, 144650, 14521, 66092, 3219, 2050, 29600, 1026, 7481, 19745, 18305, 256173, 1317, 3003, 241305, 5090, 3139, 12209, 32692, 1914, 4730, 4956, 20105, 7614, 7992, 7071, 11524]


/-- Residue classes modulo `M` coprime to `3` (`r < M`, `r % 3 ≠ 0`). -/
def coprime3List (M : Nat) : List Nat :=
  (List.range M).filter (fun r => r % 3 != 0)

private theorem mem_coprime3List (M r : Nat) :
    r ∈ coprime3List M ↔ r < M ∧ r % 3 ≠ 0 := by
  simp [coprime3List, List.mem_filter, List.mem_range]

private theorem nodup_filter_s17 {α : Type} (p : α → Bool) (xs : List α) (h : xs.Nodup) :
    (xs.filter p).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.Nodup, List.pairwise_cons] at h
    simp only [List.filter_cons]
    by_cases hp : p x = true
    · simp only [hp, ↓reduceIte, List.Nodup, List.pairwise_cons]
      refine ⟨fun y hy heq => ?_, ih h.2⟩
      rw [List.mem_filter] at hy
      exact h.1 y hy.1 heq
    · have hpf : p x = false := Bool.eq_false_iff.mpr hp
      simp only [hpf]
      exact ih h.2

private theorem coprime3List_nodup (M : Nat) : (coprime3List M).Nodup :=
  nodup_filter_s17 _ _ (List.nodup_range M)

private theorem list_sum_int_append (xs ys : List Int) :
    (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.sum_cons, ih, Int.add_assoc]

private theorem list_sum_nat_append (xs ys : List Nat) :
    (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.sum_cons, ih, Nat.add_assoc]

private theorem list_sum_int_map_add {α : Type} (xs : List α) (f g : α → Int) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem list_sum_int_map_sub {α : Type} (xs : List α) (f g : α → Int) :
    (xs.map (fun x => f x - g x)).sum = (xs.map f).sum - (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem list_sum_int_map_mul_left {α : Type} (c : Int) (xs : List α) (f : α → Int) :
    (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

private theorem list_sum_int_nonneg {α : Type} (xs : List α) (f : α → Int)
    (hf : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := hf x (List.mem_cons_self _ _)
    have h2 := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    omega

private theorem list_sum_int_pos_of_mem {α : Type} (xs : List α) (f : α → Int)
    (hnn : ∀ x ∈ xs, 0 ≤ f x) (x0 : α) (hx0 : x0 ∈ xs) (hpos : 0 < f x0) :
    0 < (xs.map f).sum := by
  induction xs with
  | nil => simp at hx0
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := hnn x (List.mem_cons_self _ _)
    rcases List.mem_cons.mp hx0 with rfl | hmem
    · have h2 := list_sum_int_nonneg xs f (fun y hy => hnn y (List.mem_cons_of_mem _ hy))
      omega
    · have h2 := ih (fun y hy => hnn y (List.mem_cons_of_mem _ hy)) hmem
      omega

private theorem list_split_mem_s17 {α : Type} :
    ∀ (y : α) (ys : List α), y ∈ ys → ∃ ys₁ ys₂ : List α, ys = ys₁ ++ y :: ys₂ := by
  intro y ys hy
  induction ys with
  | nil => simp at hy
  | cons z zs ih =>
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact ⟨[], zs, rfl⟩
    · obtain ⟨ys₁, ys₂, h⟩ := ih hmem
      exact ⟨z :: ys₁, ys₂, by rw [h]; rfl⟩

private theorem list_nodup_remove_mid {α : Type} {y : α} {ys₁ ys₂ : List α}
    (hnd : (ys₁ ++ y :: ys₂).Nodup) :
    (ys₁ ++ ys₂).Nodup ∧ y ∉ ys₁ ++ ys₂ := by
  induction ys₁ with
  | nil =>
    rw [List.nil_append] at hnd ⊢
    rw [List.Nodup, List.pairwise_cons] at hnd
    exact ⟨hnd.2, fun h => hnd.1 y h rfl⟩
  | cons z zs ih =>
    rw [List.cons_append, List.Nodup, List.pairwise_cons] at hnd
    obtain ⟨hnd_rec, hnot_rec⟩ := ih hnd.2
    rw [List.cons_append, List.Nodup, List.pairwise_cons]
    refine ⟨⟨fun w hw heq => ?_, hnd_rec⟩, ?_⟩
    · apply hnd.1 w _ heq
      rw [List.mem_append] at hw ⊢
      rcases hw with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (List.mem_cons_of_mem _ h2)
    · intro hmem
      rw [List.mem_cons] at hmem
      rcases hmem with rfl | hmem'
      · exact hnd.1 y (by simp) rfl
      · exact hnot_rec hmem'

private theorem list_sum_int_map_bij {f : Nat → Nat} :
    ∀ (xs ys : List Nat),
      xs.Nodup → ys.Nodup →
      (∀ x ∈ xs, f x ∈ ys) →
      (∀ x₁ ∈ xs, ∀ x₂ ∈ xs, f x₁ = f x₂ → x₁ = x₂) →
      (∀ y ∈ ys, ∃ x ∈ xs, f x = y) →
      ∀ (g : Nat → Int), (xs.map (fun x => g (f x))).sum = (ys.map g).sum := by
  intro xs
  induction xs with
  | nil =>
    intro ys _ _ _ _ hsurj g
    cases ys with
    | nil => simp
    | cons y _ =>
      obtain ⟨x, hx, _⟩ := hsurj y (List.mem_cons_self _ _)
      simp at hx
  | cons x xs ih =>
    intro ys hnd_x hnd_y hmap hinj hsurj g
    rw [List.Nodup, List.pairwise_cons] at hnd_x
    have hx_not_xs : x ∉ xs := fun h => hnd_x.1 x h rfl
    have hfx_mem : f x ∈ ys := hmap x (List.mem_cons_self _ _)
    obtain ⟨ys₁, ys₂, hys_eq⟩ := list_split_mem_s17 (f x) ys hfx_mem
    subst hys_eq
    obtain ⟨hnd_rem, hfx_not_rem⟩ := list_nodup_remove_mid hnd_y
    have hmap' : ∀ x' ∈ xs, f x' ∈ ys₁ ++ ys₂ := by
      intro x' hx'
      have hmem := hmap x' (List.mem_cons_of_mem _ hx')
      rw [List.mem_append, List.mem_cons] at hmem
      have hne : f x' ≠ f x := by
        intro heq
        have hxx := hinj x' (List.mem_cons_of_mem _ hx') x (List.mem_cons_self _ _) heq
        subst hxx
        exact hx_not_xs hx'
      rw [List.mem_append]
      rcases hmem with h1 | h2
      · exact Or.inl h1
      · rcases h2 with h2eq | h2rest
        · exact False.elim (hne h2eq)
        · exact Or.inr h2rest
    have hinj' : ∀ x₁ ∈ xs, ∀ x₂ ∈ xs, f x₁ = f x₂ → x₁ = x₂ :=
      fun x₁ h1 x₂ h2 => hinj x₁ (List.mem_cons_of_mem _ h1) x₂ (List.mem_cons_of_mem _ h2)
    have hsurj' : ∀ y ∈ ys₁ ++ ys₂, ∃ x' ∈ xs, f x' = y := by
      intro y hy
      have hy' : y ∈ ys₁ ++ f x :: ys₂ := by
        rw [List.mem_append] at hy ⊢
        rcases hy with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem _ h2)
      obtain ⟨x', hx', hfx'⟩ := hsurj y hy'
      rcases List.mem_cons.mp hx' with rfl | hx'_xs
      · exfalso; rw [← hfx'] at hy; exact hfx_not_rem hy
      · exact ⟨x', hx'_xs, hfx'⟩
    have hih := ih (ys₁ ++ ys₂) hnd_x.2 hnd_rem hmap' hinj' hsurj' g
    simp only [List.map_cons, List.sum_cons, hih]
    simp only [List.map_append, list_sum_int_append, List.map_cons, List.sum_cons]
    omega

private theorem pow3_odd_s17 (k : Nat) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

private theorem pow3_dvd3_s17 {k : Nat} (hk : 1 ≤ k) : 3 ∣ 3 ^ k := by
  refine ⟨3 ^ (k - 1), ?_⟩
  conv => lhs; rw [show k = (k - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]

private theorem list_filter_map_shift_mod3 {M0 : Nat} (hdvd3 : 3 ∣ M0) (c : Nat) :
    ∀ xs : List Nat,
      (xs.map (c * M0 + ·)).filter (fun j => j % 3 != 0) =
        (xs.filter (fun j => j % 3 != 0)).map (c * M0 + ·) := by
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.filter_cons]
    have hmod : (c * M0 + x) % 3 = x % 3 := by
      rcases hdvd3 with ⟨t, ht⟩
      rw [ht, show c * (3 * t) = 3 * (c * t) by ac_rfl, Nat.add_comm, Nat.add_mul_mod_self_left]
    by_cases hx : (x % 3 != 0) = true
    · have hcx : ((c * M0 + x) % 3 != 0) = true := by simpa [hmod] using hx
      simp [hx, hcx, ih]
    · have hxf : (x % 3 != 0) = false := Bool.eq_false_iff.mpr hx
      have hcxf : ((c * M0 + x) % 3 != 0) = false := by simpa [hmod] using hxf
      simp [hxf, hcxf, ih]

private theorem sum_coprime3_mod_M0 (K : Nat) (hK : 1 ≤ K) (g : Nat → Int) :
    ((coprime3List (3 ^ (K + 1))).map (fun j => g (j % 3 ^ K))).sum =
      3 * ((coprime3List (3 ^ K)).map g).sum := by
  let M0 := 3 ^ K
  have hM1 : 3 ^ (K + 1) = M0 + M0 + M0 := by
    change 3 ^ (K + 1) = 3 ^ K + 3 ^ K + 3 ^ K
    rw [Nat.pow_succ]; omega
  have hdvd3 : 3 ∣ M0 := pow3_dvd3_s17 hK
  have hrange : List.range (3 ^ (K + 1)) =
      List.range M0 ++ (List.range M0).map (1 * M0 + ·) ++ (List.range M0).map (2 * M0 + ·) := by
    rw [hM1, List.range_add, List.range_add]
    have hmap1 : (List.range M0).map (M0 + M0 + ·) = (List.range M0).map (2 * M0 + ·) := by
      congr 1; funext x; omega
    have hmap2 : (List.range M0).map (M0 + ·) = (List.range M0).map (1 * M0 + ·) := by
      congr 1; funext x; omega
    rw [hmap1, hmap2]
  have hfilt : coprime3List (3 ^ (K + 1)) =
      coprime3List M0 ++ (coprime3List M0).map (1 * M0 + ·) ++ (coprime3List M0).map (2 * M0 + ·) := by
    unfold coprime3List
    rw [hrange, List.filter_append, List.filter_append,
        list_filter_map_shift_mod3 hdvd3 1, list_filter_map_shift_mod3 hdvd3 2]
  have hsum_c : ∀ c : Nat,
      (((coprime3List M0).map (c * M0 + ·)).map (fun j => g (j % M0))).sum =
        ((coprime3List M0).map g).sum := by
    intro c
    rw [List.map_map]
    change ((coprime3List M0).map (fun x => g ((c * M0 + x) % M0))).sum =
      ((coprime3List M0).map g).sum
    congr 1
    apply List.map_inj_left.mpr
    intro r hr
    have hr_lt := (mem_coprime3List M0 r).mp hr |>.1
    have hmod : (c * M0 + r) % M0 = r := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
    rw [hmod]
  have hsum_0 : ((coprime3List M0).map (fun j => g (j % M0))).sum =
      ((coprime3List M0).map g).sum := by
    congr 1
    apply List.map_inj_left.mpr
    intro r hr
    have hr_lt := (mem_coprime3List M0 r).mp hr |>.1
    rw [Nat.mod_eq_of_lt hr_lt]
  rw [hfilt, List.map_append, List.map_append, list_sum_int_append, list_sum_int_append,
      hsum_0, hsum_c 1, hsum_c 2]
  change ((coprime3List M0).map g).sum + ((coprime3List M0).map g).sum +
      ((coprime3List M0).map g).sum = 3 * ((coprime3List M0).map g).sum
  omega

private theorem sum_coprime3_mul2 (k : Nat) (hk : 1 ≤ k) (g : Nat → Int) :
    ((coprime3List (3 ^ k)).map (fun x => g ((2 * x) % 3 ^ k))).sum =
      ((coprime3List (3 ^ k)).map g).sum := by
  let M := 3 ^ k
  have hM_odd : M % 2 = 1 := pow3_odd_s17 k
  have hM_dvd3 : 3 ∣ M := pow3_dvd3_s17 hk
  have hM_pos : 0 < M := Nat.pow_pos (by decide)
  apply list_sum_int_map_bij (coprime3List M) (coprime3List M)
    (coprime3List_nodup M) (coprime3List_nodup M)
  · intro x hx
    rw [mem_coprime3List] at hx ⊢
    refine ⟨Nat.mod_lt _ hM_pos, ?_⟩
    rw [Nat.mod_mod_of_dvd _ hM_dvd3]
    omega
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [mem_coprime3List] at hx₁ hx₂
    have hdvd_diff : ∀ a b : Nat, a < M → b < M → a ≤ b → (2 * a) % M = (2 * b) % M → a = b := by
      intro a b ha hb hab hmod
      have hdiv_a := Nat.div_add_mod (2 * a) M
      have hdiv_b := Nat.div_add_mod (2 * b) M
      have hsub_le : 2 * a / M ≤ 2 * b / M := by
        apply Classical.byContradiction; intro hlt
        have h1 : 2 * b / M + 1 ≤ 2 * a / M := by omega
        have h2 : M * (2 * b / M + 1) ≤ M * (2 * a / M) := Nat.mul_le_mul_left M h1
        have hm1 : (2 * b) % M < M := Nat.mod_lt _ hM_pos
        rw [Nat.mul_add, Nat.mul_one] at h2
        omega
      let q := 2 * b / M - 2 * a / M
      let A := M * (2 * a / M)
      let B := M * (2 * b / M)
      have hA : A + (2 * a) % M = 2 * a := hdiv_a
      have hB : B + (2 * b) % M = 2 * b := hdiv_b
      have hAle : A ≤ B := Nat.mul_le_mul_left M hsub_le
      have hAB : B - A = M * q := by
        dsimp [A, B, q]; rw [Nat.mul_sub_left_distrib]
      have hq_eq : 2 * (b - a) = M * q := by omega
      have hq_even : q % 2 = 0 := by
        have h1 : (M * q) % 2 = 0 := by rw [← hq_eq]; omega
        have h2 : (M * q) % 2 = ((M % 2) * (q % 2)) % 2 := Nat.mul_mod M q 2
        rw [hM_odd] at h2
        omega
      have hq_lt2 : q < 2 := by
        have h1 : q * M < 2 * M := by rw [Nat.mul_comm, ← hq_eq]; omega
        exact Nat.lt_of_mul_lt_mul_right h1
      have hq0 : q = 0 := by omega
      rw [hq0, Nat.mul_zero] at hq_eq
      omega
    by_cases hle : x₁ ≤ x₂
    · exact hdvd_diff x₁ x₂ hx₁.1 hx₂.1 hle heq
    · exact (hdvd_diff x₂ x₁ hx₂.1 hx₁.1 (by omega) heq.symm).symm
  · intro y hy
    rw [mem_coprime3List] at hy
    let x := if y % 2 = 0 then y / 2 else (y + M) / 2
    refine ⟨x, ?_, ?_⟩
    · rw [mem_coprime3List]
      have hx_lt : x < M := by dsimp [x]; split <;> omega
      have h2x_modM : (2 * x) % M = y := by
        dsimp [x]
        by_cases hy2 : y % 2 = 0
        · simp only [hy2, ↓reduceIte]
          have : 2 * (y / 2) = y := by omega
          rw [this, Nat.mod_eq_of_lt hy.1]
        · simp only [hy2, ↓reduceIte]
          have h2x : 2 * ((y + M) / 2) = y + M := by omega
          rw [h2x, Nat.add_mod_right, Nat.mod_eq_of_lt hy.1]
      have hx3 : x % 3 ≠ 0 := by
        intro hx0
        have h1 : (2 * x) % 3 = 0 := by omega
        have h2 : ((2 * x) % M) % 3 = (2 * x) % 3 := Nat.mod_mod_of_dvd _ hM_dvd3
        rw [h2x_modM] at h2
        omega
      exact ⟨hx_lt, hx3⟩
    · dsimp [x]
      by_cases hy2 : y % 2 = 0
      · simp only [hy2, ↓reduceIte]
        have : 2 * (y / 2) = y := by omega
        rw [this, Nat.mod_eq_of_lt hy.1]
      · simp only [hy2, ↓reduceIte]
        have h2x : 2 * ((y + M) / 2) = y + M := by omega
        rw [h2x, Nat.add_mod_right, Nat.mod_eq_of_lt hy.1]

private theorem sum_coprime3_oddPre (K : Nat) (hK : 1 ≤ K) (lam : Nat → Int)
    (hlam3 : ∀ r : Nat, r % 3 = 0 → lam r = 0) :
    ((coprime3List (3 ^ (K + 1))).map
      (fun j => if j % 3 = 2 then lam (((2 * j - 1) / 3) % 3 ^ K) else 0)).sum =
      ((coprime3List (3 ^ K)).map lam).sum := by
  let M0 := 3 ^ K
  let M1 := 3 ^ (K + 1)
  have hM0_odd : M0 % 2 = 1 := pow3_odd_s17 K
  have hM0_dvd3 : 3 ∣ M0 := pow3_dvd3_s17 hK
  have hM0_pos : 0 < M0 := Nat.pow_pos (by decide)
  have hM1_eq : M1 = 3 * M0 := by
    dsimp [M1, M0]; rw [Nat.pow_succ, Nat.mul_comm]
  let src := (List.range M1).filter (fun j => j % 3 == 2 && (((2 * j - 1) / 3) % 3 != 0))
  have hsrc_nd : src.Nodup := nodup_filter_s17 _ _ (List.nodup_range M1)
  have hmem_src : ∀ j : Nat, j ∈ src ↔ j < M1 ∧ j % 3 = 2 ∧ ((2 * j - 1) / 3) % 3 ≠ 0 := by
    intro j
    simp [src, List.mem_filter, List.mem_range]
  have hsplit_filter : ∀ (xs : List Nat),
      (xs.map (fun j => if j % 3 = 2 then lam (((2 * j - 1) / 3) % M0) else 0)).sum =
      ((xs.filter (fun j => j % 3 == 2 && (((2 * j - 1) / 3) % 3 != 0))).map
        (fun j => lam (((2 * j - 1) / 3) % M0))).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      by_cases hx2 : x % 3 = 2
      · have hx2b : (x % 3 == 2) = true := beq_iff_eq.mpr hx2
        by_cases hq3 : (((2 * x - 1) / 3) % 3 != 0) = true
        · simp [hx2, hx2b, hq3, ih]
        · have hqf : (((2 * x - 1) / 3) % 3 != 0) = false := Bool.eq_false_iff.mpr hq3
          have hq0 : ((2 * x - 1) / 3) % 3 = 0 := by simpa using hqf
          have hmod0 : (((2 * x - 1) / 3) % M0) % 3 = 0 := by
            rw [Nat.mod_mod_of_dvd _ hM0_dvd3]; exact hq0
          simp [hx2, hx2b, hqf, hlam3 _ hmod0, ih]
      · have hx2b : (x % 3 == 2) = false := beq_false_of_ne hx2
        simp [hx2, hx2b, ih]
  have hsrc_filter_eq :
      (coprime3List M1).filter (fun j => j % 3 == 2 && (((2 * j - 1) / 3) % 3 != 0)) = src := by
    unfold coprime3List
    dsimp [src]
    rw [List.filter_filter]
    congr 1; funext j
    cases h : j % 3 == 2 <;> simp_all
  rw [hsplit_filter (coprime3List M1), hsrc_filter_eq]
  apply list_sum_int_map_bij src (coprime3List M0) hsrc_nd (coprime3List_nodup M0)
  · intro j hj
    rw [hmem_src] at hj
    rw [mem_coprime3List]
    refine ⟨Nat.mod_lt _ hM0_pos, ?_⟩
    rw [Nat.mod_mod_of_dvd _ hM0_dvd3]
    exact hj.2.2
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [hmem_src] at hj₁ hj₂
    let q₁ := (2 * j₁ - 1) / 3
    let q₂ := (2 * j₂ - 1) / 3
    have hq₁_eq : 3 * q₁ = 2 * j₁ - 1 := by dsimp [q₁]; omega
    have hq₂_eq : 3 * q₂ = 2 * j₂ - 1 := by dsimp [q₂]; omega
    have hq₁_lt : q₁ < 2 * M0 := by omega
    have hq₂_lt : q₂ < 2 * M0 := by omega
    have hq₁_odd : q₁ % 2 = 1 := by omega
    have hq₂_odd : q₂ % 2 = 1 := by omega
    have hdiv₁ := (Nat.div_add_mod q₁ M0).symm
    have hdiv₂ := (Nat.div_add_mod q₂ M0).symm
    have hd₁_lt : q₁ / M0 < 2 := by
      apply Classical.byContradiction; intro hge
      have h1 : 2 ≤ q₁ / M0 := by omega
      have h2 : M0 * 2 ≤ M0 * (q₁ / M0) := Nat.mul_le_mul_left M0 h1
      omega
    have hd₂_lt : q₂ / M0 < 2 := by
      apply Classical.byContradiction; intro hge
      have h1 : 2 ≤ q₂ / M0 := by omega
      have h2 : M0 * 2 ≤ M0 * (q₂ / M0) := Nat.mul_le_mul_left M0 h1
      omega
    have heq' : q₁ % M0 = q₂ % M0 := heq
    have h01 : ∀ n : Nat, n < 2 → n = 0 ∨ n = 1 := by intro n hn; omega
    have hq_eq : q₁ = q₂ := by
      rcases h01 (q₁ / M0) hd₁_lt with h1 | h1 <;>
        rcases h01 (q₂ / M0) hd₂_lt with h2 | h2
      · rw [h1, Nat.mul_zero, Nat.zero_add] at hdiv₁
        rw [h2, Nat.mul_zero, Nat.zero_add] at hdiv₂
        omega
      · exfalso
        rw [h1, Nat.mul_zero, Nat.zero_add] at hdiv₁
        rw [h2, Nat.mul_one] at hdiv₂
        have hq_diff : q₂ = M0 + q₁ := by
          change (2 * j₁ - 1) / 3 % M0 = (2 * j₂ - 1) / 3 % M0 at heq'
          rw [hdiv₂, ← heq', ← hdiv₁]
        have hmod2 : q₂ % 2 = (M0 + q₁) % 2 := congrArg (· % 2) hq_diff
        have hadd2 := Nat.add_mod M0 q₁ 2
        rw [hM0_odd, hq₁_odd] at hadd2
        omega
      · exfalso
        rw [h1, Nat.mul_one] at hdiv₁
        rw [h2, Nat.mul_zero, Nat.zero_add] at hdiv₂
        have hq_diff : q₁ = M0 + q₂ := by
          change (2 * j₁ - 1) / 3 % M0 = (2 * j₂ - 1) / 3 % M0 at heq'
          rw [hdiv₁, heq', ← hdiv₂]
        have hmod2 : q₁ % 2 = (M0 + q₂) % 2 := congrArg (· % 2) hq_diff
        have hadd2 := Nat.add_mod M0 q₂ 2
        rw [hM0_odd, hq₂_odd] at hadd2
        omega
      · rw [h1, Nat.mul_one] at hdiv₁
        rw [h2, Nat.mul_one] at hdiv₂
        omega
    omega
  · intro r hr
    rw [mem_coprime3List] at hr
    let j := if r % 2 = 1 then (3 * r + 1) / 2 else (3 * (r + M0) + 1) / 2
    refine ⟨j, ?_, ?_⟩
    · rw [hmem_src]
      dsimp [j]
      by_cases hr2 : r % 2 = 1
      · simp only [hr2, ↓reduceIte]
        have hj_eq : 2 * ((3 * r + 1) / 2) = 3 * r + 1 := by omega
        have hq_eq : (2 * ((3 * r + 1) / 2) - 1) / 3 = r := by omega
        refine ⟨by omega, by omega, by rw [hq_eq]; exact hr.2⟩
      · simp only [hr2, ↓reduceIte]
        have hj_eq : 2 * ((3 * (r + M0) + 1) / 2) = 3 * (r + M0) + 1 := by omega
        have hq_eq : (2 * ((3 * (r + M0) + 1) / 2) - 1) / 3 = r + M0 := by omega
        have hrm_3 : (r + M0) % 3 ≠ 0 := by
          rcases hM0_dvd3 with ⟨t, ht⟩; rw [ht]; omega
        refine ⟨by omega, by omega, by rw [hq_eq]; exact hrm_3⟩
    · dsimp [j]
      by_cases hr2 : r % 2 = 1
      · simp only [hr2, ↓reduceIte]
        have hq_eq : (2 * ((3 * r + 1) / 2) - 1) / 3 = r := by omega
        rw [hq_eq, Nat.mod_eq_of_lt hr.1]
      · simp only [hr2, ↓reduceIte]
        have hq_eq : (2 * ((3 * (r + M0) + 1) / 2) - 1) / 3 = r + M0 := by omega
        rw [hq_eq, Nat.add_mod_right, Nat.mod_eq_of_lt hr.1]

/-- **`S17-KL-Thm2.1` (1): Impossibility of non-negative KL potential `λ_r ≥ 0`**.
    Whenever `a2Hi < prec` and `3 * (prec - a2Lo) < a32Lo`, no `λ_r ≥ 0, ν_j ≥ 0`
    (`λ_r = 0` for `3 ∣ r`) can make `c_nonneg j > 0` for all `j ∈ (ℤ/3^{K+1}ℤ)^×`. -/
theorem kl_nonneg_lambda_impossible_gen (K prec a2Lo a2Hi a32Lo : Nat)
    (hK : 1 ≤ K) (ha2_le : a2Lo ≤ prec) (ha2_hi : a2Hi < prec)
    (ha32 : 3 * (prec - a2Lo) < a32Lo)
    (lam nu : Nat → Nat) (hlam3 : ∀ r : Nat, r % 3 = 0 → lam r = 0) :
    let M0 := 3 ^ K
    let M1 := 3 ^ (K + 1)
    let cNonneg : Nat → Int := fun j =>
      ((lam (j % M0) : Int) - (nu j : Int)) * (prec : Int)
      - (a2Lo : Int) * (lam ((2 * j) % M0) : Int)
      + (a2Hi : Int) * (nu ((2 * j) % M1) : Int)
      - (if j % 3 = 2 then (a32Lo : Int) * (lam (((2 * j - 1) / 3) % M0) : Int) else 0)
    ((coprime3List M1).map cNonneg).sum ≤ 0 ∧
    ¬ (∀ j ∈ coprime3List M1, (0 : Int) < cNonneg j) := by
  dsimp only
  let M0 := 3 ^ K
  let M1 := 3 ^ (K + 1)
  let cNonneg : Nat → Int := fun j =>
    ((lam (j % M0) : Int) - (nu j : Int)) * (prec : Int)
    - (a2Lo : Int) * (lam ((2 * j) % M0) : Int)
    + (a2Hi : Int) * (nu ((2 * j) % M1) : Int)
    - (if j % 3 = 2 then (a32Lo : Int) * (lam (((2 * j - 1) / 3) % M0) : Int) else 0)
  let sumLam : Int := ((coprime3List M0).map (fun r => (lam r : Int))).sum
  let sumNu : Int := ((coprime3List M1).map (fun j => (nu j : Int))).sum
  have hsum_lam1 : ((coprime3List M1).map (fun j => (lam (j % M0) : Int))).sum = 3 * sumLam :=
    sum_coprime3_mod_M0 K hK (fun r => (lam r : Int))
  have hsum_lam2 : ((coprime3List M1).map (fun j => (lam ((2 * j) % M0) : Int))).sum = 3 * sumLam := by
    have h2 : ∀ j : Nat, (2 * j) % M0 = (2 * (j % M0)) % M0 := by
      intro j
      have h1 : (2 * j) % M0 = ((2 % M0) * (j % M0)) % M0 := Nat.mul_mod 2 j M0
      have h2' : (2 * (j % M0)) % M0 = ((2 % M0) * ((j % M0) % M0)) % M0 := Nat.mul_mod 2 (j % M0) M0
      rw [Nat.mod_mod] at h2'
      rw [h1, h2']
    have heq : (coprime3List M1).map (fun j => (lam ((2 * j) % M0) : Int)) =
        (coprime3List M1).map (fun j => (lam ((2 * (j % M0)) % M0) : Int)) := by
      apply List.map_inj_left.mpr
      intro j _; rw [h2 j]
    rw [heq, sum_coprime3_mod_M0 K hK (fun r => (lam ((2 * r) % M0) : Int)),
        sum_coprime3_mul2 K hK (fun r => (lam r : Int))]
  have hsum_lam3 : ((coprime3List M1).map
      (fun j => if j % 3 = 2 then (lam (((2 * j - 1) / 3) % M0) : Int) else 0)).sum = sumLam :=
    sum_coprime3_oddPre K hK (fun r => (lam r : Int)) (fun r hr => by simp [hlam3 r hr])
  have hsum_nu2 : ((coprime3List M1).map (fun j => (nu ((2 * j) % M1) : Int))).sum = sumNu :=
    sum_coprime3_mul2 (K + 1) (by omega) (fun j => (nu j : Int))
  have hsum_eq : ((coprime3List M1).map cNonneg).sum =
      ((a2Hi : Int) - (prec : Int)) * sumNu +
      (3 * ((prec : Int) - (a2Lo : Int)) - (a32Lo : Int)) * sumLam := by
    have hdecomp : (coprime3List M1).map cNonneg =
        (coprime3List M1).map (fun j =>
          ((prec : Int) * (lam (j % M0) : Int)
           - (a2Lo : Int) * (lam ((2 * j) % M0) : Int)
           - (if j % 3 = 2 then (a32Lo : Int) * (lam (((2 * j - 1) / 3) % M0) : Int) else 0))
          + ((a2Hi : Int) * (nu ((2 * j) % M1) : Int) - (prec : Int) * (nu j : Int))) := by
      apply List.map_inj_left.mpr
      intro j _
      dsimp [cNonneg]
      rw [Int.sub_mul, Int.mul_comm (lam (j % M0) : Int) (prec : Int),
          Int.mul_comm (nu j : Int) (prec : Int)]
      omega
    rw [hdecomp, list_sum_int_map_add, list_sum_int_map_sub, list_sum_int_map_sub,
        list_sum_int_map_sub, list_sum_int_map_mul_left, list_sum_int_map_mul_left,
        list_sum_int_map_mul_left, list_sum_int_map_mul_left]
    have h3_mul : ((coprime3List M1).map (fun j =>
        if j % 3 = 2 then (a32Lo : Int) * (lam (((2 * j - 1) / 3) % M0) : Int) else 0)).sum =
        (a32Lo : Int) * ((coprime3List M1).map (fun j =>
          if j % 3 = 2 then (lam (((2 * j - 1) / 3) % M0) : Int) else 0)).sum := by
      rw [← list_sum_int_map_mul_left]
      congr 1; apply List.map_inj_left.mpr; intro j _
      split <;> simp
    rw [h3_mul, hsum_lam1, hsum_lam2, hsum_lam3, hsum_nu2]
    have hA : (prec : Int) * (3 * sumLam) - (a2Lo : Int) * (3 * sumLam) - (a32Lo : Int) * sumLam =
        (3 * ((prec : Int) - (a2Lo : Int)) - (a32Lo : Int)) * sumLam := by
      have h1 : (prec : Int) * (3 * sumLam) = (3 * (prec : Int)) * sumLam := by
        rw [← Int.mul_assoc, Int.mul_comm (prec : Int) 3]
      have h2 : (a2Lo : Int) * (3 * sumLam) = (3 * (a2Lo : Int)) * sumLam := by
        rw [← Int.mul_assoc, Int.mul_comm (a2Lo : Int) 3]
      rw [h1, h2]
      rw [← Int.sub_mul (3 * (prec : Int)) (3 * (a2Lo : Int)) sumLam]
      rw [← Int.mul_sub 3 (prec : Int) (a2Lo : Int)]
      rw [← Int.sub_mul (3 * ((prec : Int) - (a2Lo : Int))) (a32Lo : Int) sumLam]
    have hB : (a2Hi : Int) * sumNu - (prec : Int) * sumNu = ((a2Hi : Int) - (prec : Int)) * sumNu :=
      (Int.sub_mul (a2Hi : Int) (prec : Int) sumNu).symm
    change ((prec : Int) * (3 * sumLam) - (a2Lo : Int) * (3 * sumLam) - (a32Lo : Int) * sumLam) +
        ((a2Hi : Int) * sumNu - (prec : Int) * sumNu) =
        ((a2Hi : Int) - (prec : Int)) * sumNu +
        (3 * ((prec : Int) - (a2Lo : Int)) - (a32Lo : Int)) * sumLam
    rw [hA, hB]
    omega
  have hsumLam_nn : 0 ≤ sumLam := list_sum_int_nonneg _ _ (fun _ _ => by omega)
  have hsumNu_nn : 0 ≤ sumNu := list_sum_int_nonneg _ _ (fun _ _ => by omega)
  have hc1_neg : (a2Hi : Int) - (prec : Int) < 0 := by omega
  have hc2_neg : 3 * ((prec : Int) - (a2Lo : Int)) - (a32Lo : Int) < 0 := by omega
  have hp1 : ((a2Hi : Int) - (prec : Int)) * sumNu ≤ 0 :=
    Int.mul_nonpos_of_nonpos_of_nonneg (by omega) hsumNu_nn
  have hp2 : (3 * ((prec : Int) - (a2Lo : Int)) - (a32Lo : Int)) * sumLam ≤ 0 :=
    Int.mul_nonpos_of_nonpos_of_nonneg (by omega) hsumLam_nn
  have hle0 : ((coprime3List M1).map cNonneg).sum ≤ 0 := by rw [hsum_eq]; omega
  refine ⟨hle0, fun hall => ?_⟩
  have h1_mem : 1 ∈ coprime3List M1 := by
    rw [mem_coprime3List]
    have h1_lt : 1 < 3 ^ (K + 1) := by
      have : 3 ^ 2 ≤ 3 ^ (K + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h9 : 3 ^ 2 = 9 := by decide
      omega
    exact ⟨h1_lt, by decide⟩
  have hpos := list_sum_int_pos_of_mem (coprime3List M1) cNonneg
    (fun j hj => Int.le_of_lt (hall j hj)) 1 h1_mem (hall 1 h1_mem)
  omega

private theorem kl_brackets_ok :
    (klBrackets.all fun (p, q, a2Lo, a2Hi, a32Lo, a32Hi) =>
      decide (a2Lo ^ q * 2 ^ p <= 1000000000000 ^ q * 1 ^ p) &&
      decide (1000000000000 ^ q * 1 ^ p <= a2Hi ^ q * 2 ^ p) &&
      decide (a32Lo ^ q * 2 ^ p <= 1000000000000 ^ q * 3 ^ p) &&
      decide (1000000000000 ^ q * 3 ^ p <= a32Hi ^ q * 2 ^ p) &&
      decide (a2Hi < 1000000000000) &&
      decide (3 * (1000000000000 - a2Lo) < a32Lo) &&
      decide (a2Lo ≤ 1000000000000)) = true := by decide

/-- **`S17-KL-Thm2.1` (1b): `10^12`-bracketed non-negative potential impossibility across
    `β ∈ {1/10, 2/5, 3/7, 3/5, 17/25, 18/25, 73/100, 21/25}`**. -/
theorem kl_brackets_sound_and_nonneg_impossible :
    ∀ row ∈ klBrackets,
      let (p, q, a2Lo, a2Hi, a32Lo, a32Hi) := row
      RatPowBracket 1 2 p q 1000000000000 a2Lo a2Hi ∧
      RatPowBracket 3 2 p q 1000000000000 a32Lo a32Hi ∧
      ∀ (K : Nat) (lam nu : Nat → Nat), 1 ≤ K → (∀ r : Nat, r % 3 = 0 → lam r = 0) →
        ¬ (∀ j ∈ coprime3List (3 ^ (K + 1)),
          (0 : Int) < ((lam (j % 3 ^ K) : Int) - (nu j : Int)) * (1000000000000 : Int)
            - (a2Lo : Int) * (lam ((2 * j) % 3 ^ K) : Int)
            + (a2Hi : Int) * (nu ((2 * j) % 3 ^ (K + 1)) : Int)
            - (if j % 3 = 2 then (a32Lo : Int) * (lam (((2 * j - 1) / 3) % 3 ^ K) : Int) else 0)) := by
  intro row hrow
  have h := kl_brackets_ok
  rw [List.all_eq_true] at h
  have hr := h row hrow
  rcases row with ⟨p, q, a2Lo, a2Hi, a32Lo, a32Hi⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
  rcases hr with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hhi⟩, h32⟩, hlo⟩
  refine ⟨⟨h1, h2⟩, ⟨h3, h4⟩, fun K lam nu hK hlam3 => ?_⟩
  exact (kl_nonneg_lambda_impossible_gen K 1000000000000 a2Lo a2Hi a32Lo hK hlo hhi h32 lam nu hlam3).2

/-- Potential weight `α_j = μ_{j mod 3^K} + ν_j` (`0` for `3 ∣ j`). -/
def klAlpha (K : Nat) (mu nu : List Nat) (j : Nat) : Nat :=
  if j % 3 = 0 then 0 else mu.getD (unitIdx (j % 3 ^ K)) 0 + nu.getD (unitIdx j) 0

/-- Upward odd-predecessor weight `β_j = 1_{j ≡ 2 (mod 3)} · μ_{p(j)}`. -/
def klBetaW (K : Nat) (mu : List Nat) (j : Nat) : Nat :=
  if j % 3 = 2 then
    let pj := ((2 * j - 1) / 3) % 3 ^ K
    if pj % 3 = 0 then 0 else mu.getD (unitIdx pj) 0
  else 0

/-- Single-row non-positive Farkas dual inequality check. -/
def checkFarkasRow (K prec D a2Lo a32Lo : Nat) (mu nu : List Nat) (j : Nat) : Bool :=
  if j % 3 == 0 then true else
  let al_j := klAlpha K mu nu j
  let al_2j := klAlpha K mu nu ((2 * j) % 3 ^ (K + 1))
  let bw_j := klBetaW K mu j
  1000 * prec * al_j + 1001 * prec * D <= 1000 * (a2Lo * al_2j + a32Lo * bw_j)

/-- Chunked range checker for `checkFarkasDual` (avoids kernel recursion limits at `K = 4`). -/
def checkFarkasRange (K prec D a2Lo a32Lo : Nat) (mu nu : List Nat) (start len : Nat) : Bool :=
  (List.range len).all fun k => checkFarkasRow K prec D a2Lo a32Lo mu nu (start + k)

/-- Integer-cleared non-positive Farkas dual verifier (`slack ≥ 1/1000`, scale `D`). -/
def checkFarkasDual (K prec D a2Lo a32Lo : Nat) (mu nu : List Nat) : Bool :=
  1 <= K &&
  hasLen_s17 mu (2 * 3 ^ (K - 1)) &&
  hasLen_s17 nu (2 * 3 ^ K) &&
  checkFarkasRange K prec D a2Lo a32Lo mu nu 0 (3 ^ (K + 1))

private theorem checkFarkasRange_split (K prec D a2Lo a32Lo : Nat) (mu nu : List Nat)
    (s n1 n2 : Nat)
    (h1 : checkFarkasRange K prec D a2Lo a32Lo mu nu s n1 = true)
    (h2 : checkFarkasRange K prec D a2Lo a32Lo mu nu (s + n1) n2 = true) :
    checkFarkasRange K prec D a2Lo a32Lo mu nu s (n1 + n2) = true := by
  unfold checkFarkasRange at h1 h2 ⊢
  rw [List.range_add, List.all_append, Bool.and_eq_true]
  refine ⟨h1, ?_⟩
  rw [List.all_eq_true] at h2 ⊢
  intro k hk
  rw [List.mem_map] at hk
  rcases hk with ⟨m, hm, rfl⟩
  have hm' := h2 m hm
  rwa [show s + (n1 + m) = s + n1 + m by omega]

/-- **`S17-KL-Thm2.1` (Soundness of the KL Farkas dual verifier)**:
    If `checkFarkasDual` returns `true`, then `(μ, ν)` has valid lengths and satisfies all `(3^{K+1})` coprime-to-3 rows with slack `≥ 1/1000`. -/
theorem checkFarkasDual_sound (K prec D a2Lo a32Lo : Nat) (mu nu : List Nat)
    (h : checkFarkasDual K prec D a2Lo a32Lo mu nu = true) :
    1 ≤ K ∧
    mu.length = 2 * 3 ^ (K - 1) ∧
    nu.length = 2 * 3 ^ K ∧
    ∀ j : Nat, j < 3 ^ (K + 1) → j % 3 ≠ 0 →
      1000 * prec * klAlpha K mu nu j + 1001 * prec * D ≤
        1000 * (a2Lo * klAlpha K mu nu ((2 * j) % 3 ^ (K + 1)) + a32Lo * klBetaW K mu j) := by
  unfold checkFarkasDual checkFarkasRange at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  rcases h with ⟨⟨⟨hK, hmu⟩, hnu⟩, hall⟩
  refine ⟨hK, hasLen_eq_s17 mu _ hmu, hasLen_eq_s17 nu _ hnu, fun j hj hj3 => ?_⟩
  have h1 := hall j hj
  simp only [Nat.zero_add, checkFarkasRow] at h1
  have hj3b : (j % 3 == 0) = false := beq_false_of_ne hj3
  simp only [hj3b, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h1
  exact h1

private theorem farkasK2_3_5_bracket :
    RatPowBracket 1 2 3 5 1000000000000 farkasK2_3_5_a2Lo (farkasK2_3_5_a2Lo + 1) ∧
    RatPowBracket 3 2 3 5 1000000000000 farkasK2_3_5_a32Lo (farkasK2_3_5_a32Lo + 1) := by
  unfold RatPowBracket; decide

private theorem farkasK2_3_5_ok :
    checkFarkasDual 2 1000000000000 1000000 farkasK2_3_5_a2Lo farkasK2_3_5_a32Lo
      farkasK2_3_5_mu farkasK2_3_5_nu = true := by decide

/-- **`S17-KL-Thm2.1` (`K = 2, β = 3/5 = 0.60` Exact Farkas Certificate, slack `≥ 1/1000`)**. -/
theorem farkasK2_3_5_valid :
    RatPowBracket 1 2 3 5 1000000000000 farkasK2_3_5_a2Lo (farkasK2_3_5_a2Lo + 1) ∧
    RatPowBracket 3 2 3 5 1000000000000 farkasK2_3_5_a32Lo (farkasK2_3_5_a32Lo + 1) ∧
    checkFarkasDual 2 1000000000000 1000000 farkasK2_3_5_a2Lo farkasK2_3_5_a32Lo
      farkasK2_3_5_mu farkasK2_3_5_nu = true :=
  ⟨farkasK2_3_5_bracket.1, farkasK2_3_5_bracket.2, farkasK2_3_5_ok⟩

private theorem farkasK3_17_25_bracket :
    RatPowBracket 1 2 17 25 1000000000000 farkasK3_17_25_a2Lo (farkasK3_17_25_a2Lo + 1) ∧
    RatPowBracket 3 2 17 25 1000000000000 farkasK3_17_25_a32Lo (farkasK3_17_25_a32Lo + 1) := by
  unfold RatPowBracket; decide

private theorem farkasK3_17_25_ok :
    checkFarkasDual 3 1000000000000 1000000 farkasK3_17_25_a2Lo farkasK3_17_25_a32Lo
      farkasK3_17_25_mu farkasK3_17_25_nu = true := by decide

/-- **`S17-KL-Thm2.1` (`K = 3, β = 17/25 = 0.68` Exact Farkas Certificate, slack `≥ 1/1000`)**. -/
theorem farkasK3_17_25_valid :
    RatPowBracket 1 2 17 25 1000000000000 farkasK3_17_25_a2Lo (farkasK3_17_25_a2Lo + 1) ∧
    RatPowBracket 3 2 17 25 1000000000000 farkasK3_17_25_a32Lo (farkasK3_17_25_a32Lo + 1) ∧
    checkFarkasDual 3 1000000000000 1000000 farkasK3_17_25_a2Lo farkasK3_17_25_a32Lo
      farkasK3_17_25_mu farkasK3_17_25_nu = true :=
  ⟨farkasK3_17_25_bracket.1, farkasK3_17_25_bracket.2, farkasK3_17_25_ok⟩

private theorem checkFarkasRange_3chunks (prec D a2Lo a32Lo : Nat) (mu nu : List Nat)
    (h0 : checkFarkasRange 4 prec D a2Lo a32Lo mu nu 0 81 = true)
    (h1 : checkFarkasRange 4 prec D a2Lo a32Lo mu nu 81 81 = true)
    (h2 : checkFarkasRange 4 prec D a2Lo a32Lo mu nu 162 81 = true) :
    checkFarkasRange 4 prec D a2Lo a32Lo mu nu 0 (3 ^ 5) = true := by
  have ha := checkFarkasRange_split 4 prec D a2Lo a32Lo mu nu 0 81 81 h0 h1
  have hb := checkFarkasRange_split 4 prec D a2Lo a32Lo mu nu 0 162 81 ha h2
  simpa [show (3 ^ 5 : Nat) = 162 + 81 by decide] using hb

private theorem checkFarkasRange_81_of_27 (prec D a2Lo a32Lo : Nat) (mu nu : List Nat) (s : Nat)
    (h0 : checkFarkasRange 4 prec D a2Lo a32Lo mu nu s 27 = true)
    (h1 : checkFarkasRange 4 prec D a2Lo a32Lo mu nu (s + 27) 27 = true)
    (h2 : checkFarkasRange 4 prec D a2Lo a32Lo mu nu (s + 54) 27 = true) :
    checkFarkasRange 4 prec D a2Lo a32Lo mu nu s 81 = true := by
  have ha := checkFarkasRange_split 4 prec D a2Lo a32Lo mu nu s 27 27 h0 h1
  have hb := checkFarkasRange_split 4 prec D a2Lo a32Lo mu nu s 54 27 ha (by simpa [Nat.add_assoc] using h2)
  simpa using hb

private theorem farkasK4_18_25_bracket :
    RatPowBracket 1 2 18 25 1000000000000 farkasK4_18_25_a2Lo (farkasK4_18_25_a2Lo + 1) ∧
    RatPowBracket 3 2 18 25 1000000000000 farkasK4_18_25_a32Lo (farkasK4_18_25_a32Lo + 1) := by
  unfold RatPowBracket; decide

private theorem farkasK4_18_25_c0 : checkFarkasRange 4 1000000000000 1000000 farkasK4_18_25_a2Lo farkasK4_18_25_a32Lo farkasK4_18_25_mu farkasK4_18_25_nu 0 27 = true := by decide
private theorem farkasK4_18_25_c1 : checkFarkasRange 4 1000000000000 1000000 farkasK4_18_25_a2Lo farkasK4_18_25_a32Lo farkasK4_18_25_mu farkasK4_18_25_nu 27 27 = true := by decide
private theorem farkasK4_18_25_c2 : checkFarkasRange 4 1000000000000 1000000 farkasK4_18_25_a2Lo farkasK4_18_25_a32Lo farkasK4_18_25_mu farkasK4_18_25_nu 54 27 = true := by decide
private theorem farkasK4_18_25_c3 : checkFarkasRange 4 1000000000000 1000000 farkasK4_18_25_a2Lo farkasK4_18_25_a32Lo farkasK4_18_25_mu farkasK4_18_25_nu 81 27 = true := by decide
private theorem farkasK4_18_25_c4 : checkFarkasRange 4 1000000000000 1000000 farkasK4_18_25_a2Lo farkasK4_18_25_a32Lo farkasK4_18_25_mu farkasK4_18_25_nu 108 27 = true := by decide
private theorem farkasK4_18_25_c5 : checkFarkasRange 4 1000000000000 1000000 farkasK4_18_25_a2Lo farkasK4_18_25_a32Lo farkasK4_18_25_mu farkasK4_18_25_nu 135 27 = true := by decide
private theorem farkasK4_18_25_c6 : checkFarkasRange 4 1000000000000 1000000 farkasK4_18_25_a2Lo farkasK4_18_25_a32Lo farkasK4_18_25_mu farkasK4_18_25_nu 162 27 = true := by decide
private theorem farkasK4_18_25_c7 : checkFarkasRange 4 1000000000000 1000000 farkasK4_18_25_a2Lo farkasK4_18_25_a32Lo farkasK4_18_25_mu farkasK4_18_25_nu 189 27 = true := by decide
private theorem farkasK4_18_25_c8 : checkFarkasRange 4 1000000000000 1000000 farkasK4_18_25_a2Lo farkasK4_18_25_a32Lo farkasK4_18_25_mu farkasK4_18_25_nu 216 27 = true := by decide

private theorem farkasK4_18_25_ok :
    checkFarkasDual 4 1000000000000 1000000 farkasK4_18_25_a2Lo farkasK4_18_25_a32Lo
      farkasK4_18_25_mu farkasK4_18_25_nu = true := by
  unfold checkFarkasDual
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨by decide, by decide⟩, by decide⟩, ?_⟩
  exact checkFarkasRange_3chunks 1000000000000 1000000 farkasK4_18_25_a2Lo farkasK4_18_25_a32Lo
    farkasK4_18_25_mu farkasK4_18_25_nu
    (checkFarkasRange_81_of_27 _ _ _ _ _ _ 0 farkasK4_18_25_c0 farkasK4_18_25_c1 farkasK4_18_25_c2)
    (checkFarkasRange_81_of_27 _ _ _ _ _ _ 81 farkasK4_18_25_c3 farkasK4_18_25_c4 farkasK4_18_25_c5)
    (checkFarkasRange_81_of_27 _ _ _ _ _ _ 162 farkasK4_18_25_c6 farkasK4_18_25_c7 farkasK4_18_25_c8)

/-- **`S17-KL-Thm2.1` (`K = 4, β = 18/25 = 0.72` Exact Farkas Certificate, slack `≥ 1/1000`)**. -/
theorem farkasK4_18_25_valid :
    RatPowBracket 1 2 18 25 1000000000000 farkasK4_18_25_a2Lo (farkasK4_18_25_a2Lo + 1) ∧
    RatPowBracket 3 2 18 25 1000000000000 farkasK4_18_25_a32Lo (farkasK4_18_25_a32Lo + 1) ∧
    checkFarkasDual 4 1000000000000 1000000 farkasK4_18_25_a2Lo farkasK4_18_25_a32Lo
      farkasK4_18_25_mu farkasK4_18_25_nu = true :=
  ⟨farkasK4_18_25_bracket.1, farkasK4_18_25_bracket.2, farkasK4_18_25_ok⟩

private theorem farkasK4_73_100_bracket :
    RatPowBracket 1 2 73 100 1000000000000 farkasK4_73_100_a2Lo (farkasK4_73_100_a2Lo + 1) ∧
    RatPowBracket 3 2 73 100 1000000000000 farkasK4_73_100_a32Lo (farkasK4_73_100_a32Lo + 1) := by
  unfold RatPowBracket; decide

private theorem farkasK4_73_100_c0 : checkFarkasRange 4 1000000000000 1000000 farkasK4_73_100_a2Lo farkasK4_73_100_a32Lo farkasK4_73_100_mu farkasK4_73_100_nu 0 27 = true := by decide
private theorem farkasK4_73_100_c1 : checkFarkasRange 4 1000000000000 1000000 farkasK4_73_100_a2Lo farkasK4_73_100_a32Lo farkasK4_73_100_mu farkasK4_73_100_nu 27 27 = true := by decide
private theorem farkasK4_73_100_c2 : checkFarkasRange 4 1000000000000 1000000 farkasK4_73_100_a2Lo farkasK4_73_100_a32Lo farkasK4_73_100_mu farkasK4_73_100_nu 54 27 = true := by decide
private theorem farkasK4_73_100_c3 : checkFarkasRange 4 1000000000000 1000000 farkasK4_73_100_a2Lo farkasK4_73_100_a32Lo farkasK4_73_100_mu farkasK4_73_100_nu 81 27 = true := by decide
private theorem farkasK4_73_100_c4 : checkFarkasRange 4 1000000000000 1000000 farkasK4_73_100_a2Lo farkasK4_73_100_a32Lo farkasK4_73_100_mu farkasK4_73_100_nu 108 27 = true := by decide
private theorem farkasK4_73_100_c5 : checkFarkasRange 4 1000000000000 1000000 farkasK4_73_100_a2Lo farkasK4_73_100_a32Lo farkasK4_73_100_mu farkasK4_73_100_nu 135 27 = true := by decide
private theorem farkasK4_73_100_c6 : checkFarkasRange 4 1000000000000 1000000 farkasK4_73_100_a2Lo farkasK4_73_100_a32Lo farkasK4_73_100_mu farkasK4_73_100_nu 162 27 = true := by decide
private theorem farkasK4_73_100_c7 : checkFarkasRange 4 1000000000000 1000000 farkasK4_73_100_a2Lo farkasK4_73_100_a32Lo farkasK4_73_100_mu farkasK4_73_100_nu 189 27 = true := by decide
private theorem farkasK4_73_100_c8 : checkFarkasRange 4 1000000000000 1000000 farkasK4_73_100_a2Lo farkasK4_73_100_a32Lo farkasK4_73_100_mu farkasK4_73_100_nu 216 27 = true := by decide

private theorem farkasK4_73_100_ok :
    checkFarkasDual 4 1000000000000 1000000 farkasK4_73_100_a2Lo farkasK4_73_100_a32Lo
      farkasK4_73_100_mu farkasK4_73_100_nu = true := by
  unfold checkFarkasDual
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨by decide, by decide⟩, by decide⟩, ?_⟩
  exact checkFarkasRange_3chunks 1000000000000 1000000 farkasK4_73_100_a2Lo farkasK4_73_100_a32Lo
    farkasK4_73_100_mu farkasK4_73_100_nu
    (checkFarkasRange_81_of_27 _ _ _ _ _ _ 0 farkasK4_73_100_c0 farkasK4_73_100_c1 farkasK4_73_100_c2)
    (checkFarkasRange_81_of_27 _ _ _ _ _ _ 81 farkasK4_73_100_c3 farkasK4_73_100_c4 farkasK4_73_100_c5)
    (checkFarkasRange_81_of_27 _ _ _ _ _ _ 162 farkasK4_73_100_c6 farkasK4_73_100_c7 farkasK4_73_100_c8)

/-- **`S17-KL-Thm2.1` (`K = 4, β = 73/100 = 0.73` Exact Farkas Certificate, slack `≥ 1/1000`)**. -/
theorem farkasK4_73_100_valid :
    RatPowBracket 1 2 73 100 1000000000000 farkasK4_73_100_a2Lo (farkasK4_73_100_a2Lo + 1) ∧
    RatPowBracket 3 2 73 100 1000000000000 farkasK4_73_100_a32Lo (farkasK4_73_100_a32Lo + 1) ∧
    checkFarkasDual 4 1000000000000 1000000 farkasK4_73_100_a2Lo farkasK4_73_100_a32Lo
      farkasK4_73_100_mu farkasK4_73_100_nu = true :=
  ⟨farkasK4_73_100_bracket.1, farkasK4_73_100_bracket.2, farkasK4_73_100_ok⟩

private theorem farkasK4_11_15_bracket :
    RatPowBracket 1 2 11 15 1000000000000 farkasK4_11_15_a2Lo (farkasK4_11_15_a2Lo + 1) ∧
    RatPowBracket 3 2 11 15 1000000000000 farkasK4_11_15_a32Lo (farkasK4_11_15_a32Lo + 1) := by
  unfold RatPowBracket; decide

private theorem farkasK4_11_15_c0 : checkFarkasRange 4 1000000000000 1000000 farkasK4_11_15_a2Lo farkasK4_11_15_a32Lo farkasK4_11_15_mu farkasK4_11_15_nu 0 27 = true := by decide
private theorem farkasK4_11_15_c1 : checkFarkasRange 4 1000000000000 1000000 farkasK4_11_15_a2Lo farkasK4_11_15_a32Lo farkasK4_11_15_mu farkasK4_11_15_nu 27 27 = true := by decide
private theorem farkasK4_11_15_c2 : checkFarkasRange 4 1000000000000 1000000 farkasK4_11_15_a2Lo farkasK4_11_15_a32Lo farkasK4_11_15_mu farkasK4_11_15_nu 54 27 = true := by decide
private theorem farkasK4_11_15_c3 : checkFarkasRange 4 1000000000000 1000000 farkasK4_11_15_a2Lo farkasK4_11_15_a32Lo farkasK4_11_15_mu farkasK4_11_15_nu 81 27 = true := by decide
private theorem farkasK4_11_15_c4 : checkFarkasRange 4 1000000000000 1000000 farkasK4_11_15_a2Lo farkasK4_11_15_a32Lo farkasK4_11_15_mu farkasK4_11_15_nu 108 27 = true := by decide
private theorem farkasK4_11_15_c5 : checkFarkasRange 4 1000000000000 1000000 farkasK4_11_15_a2Lo farkasK4_11_15_a32Lo farkasK4_11_15_mu farkasK4_11_15_nu 135 27 = true := by decide
private theorem farkasK4_11_15_c6 : checkFarkasRange 4 1000000000000 1000000 farkasK4_11_15_a2Lo farkasK4_11_15_a32Lo farkasK4_11_15_mu farkasK4_11_15_nu 162 27 = true := by decide
private theorem farkasK4_11_15_c7 : checkFarkasRange 4 1000000000000 1000000 farkasK4_11_15_a2Lo farkasK4_11_15_a32Lo farkasK4_11_15_mu farkasK4_11_15_nu 189 27 = true := by decide
private theorem farkasK4_11_15_c8 : checkFarkasRange 4 1000000000000 1000000 farkasK4_11_15_a2Lo farkasK4_11_15_a32Lo farkasK4_11_15_mu farkasK4_11_15_nu 216 27 = true := by decide

private theorem farkasK4_11_15_ok :
    checkFarkasDual 4 1000000000000 1000000 farkasK4_11_15_a2Lo farkasK4_11_15_a32Lo
      farkasK4_11_15_mu farkasK4_11_15_nu = true := by
  unfold checkFarkasDual
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨by decide, by decide⟩, by decide⟩, ?_⟩
  exact checkFarkasRange_3chunks 1000000000000 1000000 farkasK4_11_15_a2Lo farkasK4_11_15_a32Lo
    farkasK4_11_15_mu farkasK4_11_15_nu
    (checkFarkasRange_81_of_27 _ _ _ _ _ _ 0 farkasK4_11_15_c0 farkasK4_11_15_c1 farkasK4_11_15_c2)
    (checkFarkasRange_81_of_27 _ _ _ _ _ _ 81 farkasK4_11_15_c3 farkasK4_11_15_c4 farkasK4_11_15_c5)
    (checkFarkasRange_81_of_27 _ _ _ _ _ _ 162 farkasK4_11_15_c6 farkasK4_11_15_c7 farkasK4_11_15_c8)

/-- **`S17-KL-Thm2.1` (`K = 4, β = 11/15 ≈ 0.7333` Exact Farkas Certificate, slack `≥ 1/1000`)**. -/
theorem farkasK4_11_15_valid :
    RatPowBracket 1 2 11 15 1000000000000 farkasK4_11_15_a2Lo (farkasK4_11_15_a2Lo + 1) ∧
    RatPowBracket 3 2 11 15 1000000000000 farkasK4_11_15_a32Lo (farkasK4_11_15_a32Lo + 1) ∧
    checkFarkasDual 4 1000000000000 1000000 farkasK4_11_15_a2Lo farkasK4_11_15_a32Lo
      farkasK4_11_15_mu farkasK4_11_15_nu = true :=
  ⟨farkasK4_11_15_bracket.1, farkasK4_11_15_bracket.2, farkasK4_11_15_ok⟩

private def sumNatTR : List Nat → Nat → Nat
  | [], acc => acc
  | x :: xs, acc => sumNatTR xs (acc + x)

private theorem sumNatTR_eq (xs : List Nat) (acc : Nat) :
    sumNatTR xs acc = acc + xs.sum := by
  induction xs generalizing acc with
  | nil => simp [sumNatTR]
  | cons x xs ih =>
    simp only [sumNatTR, List.sum_cons]
    rw [ih (acc + x)]
    omega

private def sumJRange (y : List Nat) (K r start : Nat) : Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | 0, a1, a2, a3 => (a1, a2, a3)
  | n + 1, a1, a2, a3 =>
    let j := start + n
    if j % 3 == 0 then sumJRange y K r start n a1 a2 a3
    else
      let v := y.getD (unitIdx j) 0
      let a1' := if (2 * j) % 3 ^ K == r then a1 + v else a1
      let a2' := if j % 3 == 2 && ((2 * j - 1) / 3) % 3 ^ K == r then a2 + v else a2
      let a3' := if j % 3 ^ K == r then a3 + v else a3
      sumJRange y K r start n a1' a2' a3'

private theorem sumJRange_split (y : List Nat) (K r start n1 n2 a1 a2 a3 : Nat) :
    sumJRange y K r start (n1 + n2) a1 a2 a3 =
      let p := sumJRange y K r (start + n1) n2 a1 a2 a3
      sumJRange y K r start n1 p.1 p.2.1 p.2.2 := by
  induction n2 generalizing a1 a2 a3 with
  | zero => simp [sumJRange]
  | succ n2 ih =>
    rw [Nat.add_succ]
    simp only [sumJRange]
    have heq : start + (n1 + n2) = start + n1 + n2 := by omega
    rw [heq]
    split <;> exact ih _ _ _

private theorem sumJRange_shift (y : List Nat) (K r start n a1 a2 a3 : Nat) :
    sumJRange y K r start n a1 a2 a3 =
      let p := sumJRange y K r start n 0 0 0
      (a1 + p.1, a2 + p.2.1, a3 + p.2.2) := by
  induction n generalizing a1 a2 a3 with
  | zero => simp [sumJRange]
  | succ n ih =>
    simp only [sumJRange]
    split
    · exact ih a1 a2 a3
    · rw [ih (if (2 * (start + n)) % 3 ^ K == r then a1 + y.getD (unitIdx (start + n)) 0 else a1)
             (if (start + n) % 3 == 2 && ((2 * (start + n) - 1) / 3) % 3 ^ K == r then a2 + y.getD (unitIdx (start + n)) 0 else a2)
             (if (start + n) % 3 ^ K == r then a3 + y.getD (unitIdx (start + n)) 0 else a3)]
      have h0 := ih (if (2 * (start + n)) % 3 ^ K == r then 0 + y.getD (unitIdx (start + n)) 0 else 0)
                    (if (start + n) % 3 == 2 && ((2 * (start + n) - 1) / 3) % 3 ^ K == r then 0 + y.getD (unitIdx (start + n)) 0 else 0)
                    (if (start + n) % 3 ^ K == r then 0 + y.getD (unitIdx (start + n)) 0 else 0)
      rw [h0]
      simp only []
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · cases c : ((2 * (start + n)) % 3 ^ K == r) <;> simp [c, Nat.add_assoc]
      · cases c : ((start + n) % 3 == 2 && ((2 * (start + n) - 1) / 3) % 3 ^ K == r) <;> simp [c, Nat.add_assoc]
      · cases c : ((start + n) % 3 ^ K == r) <;> simp [c, Nat.add_assoc]

private def sumJTree (y : List Nat) (K r : Nat) : Nat → Nat → Nat → Nat × Nat × Nat
  | 0, s, n => sumJRange y K r s n 0 0 0
  | d + 1, s, n =>
    if n <= 9 then sumJRange y K r s n 0 0 0
    else
      let half := n / 2
      let p1 := sumJTree y K r d s half
      let p2 := sumJTree y K r d (s + half) (n - half)
      (p1.1 + p2.1, p1.2.1 + p2.2.1, p1.2.2 + p2.2.2)

private theorem sumJTree_eq (y : List Nat) (K r : Nat) :
    ∀ d s n : Nat, sumJTree y K r d s n = sumJRange y K r s n 0 0 0 := by
  intro d
  induction d with
  | zero => intro s n; rfl
  | succ d ih =>
    intro s n
    simp only [sumJTree]
    split
    · rfl
    · rw [ih s (n / 2), ih (s + n / 2) (n - n / 2)]
      let p2 := sumJRange y K r (s + n / 2) (n - n / 2) 0 0 0
      have hsp := sumJRange_split y K r s (n / 2) (n - n / 2) 0 0 0
      rw [show n / 2 + (n - n / 2) = n by omega] at hsp
      have hsh := sumJRange_shift y K r s (n / 2) p2.1 p2.2.1 p2.2.2
      change sumJRange y K r s n 0 0 0 = sumJRange y K r s (n / 2) p2.1 p2.2.1 p2.2.2 at hsp
      rw [hsp, hsh]
      dsimp only [p2]
      refine Prod.ext (Nat.add_comm _ _) (Prod.ext (Nat.add_comm _ _) (Nat.add_comm _ _))

private theorem list_sum_nat_filter_eq_sumJRange (y : List Nat) (K r : Nat) :
    ∀ n : Nat,
      sumJRange y K r 0 n 0 0 0 =
        ((((List.range n).filter (fun j => j % 3 != 0)).map (fun j =>
          if (2 * j) % 3 ^ K == r then y.getD (unitIdx j) 0 else 0)).sum,
         (((List.range n).filter (fun j => j % 3 != 0)).map (fun j =>
          if j % 3 == 2 && ((2 * j - 1) / 3) % 3 ^ K == r then y.getD (unitIdx j) 0 else 0)).sum,
         (((List.range n).filter (fun j => j % 3 != 0)).map (fun j =>
          if j % 3 ^ K == r then y.getD (unitIdx j) 0 else 0)).sum) := by
  intro n
  induction n with
  | zero => simp [sumJRange]
  | succ n ih =>
    simp only [sumJRange, Nat.zero_add, List.range_succ, List.filter_append]
    by_cases hn3 : n % 3 = 0
    · have hnb : (n % 3 == 0) = true := beq_iff_eq.mpr hn3
      have hnf : (n % 3 != 0) = false := by simp [hn3]
      simp [hnb, hnf, List.filter_cons, ih]
    · have hnb : (n % 3 == 0) = false := beq_false_of_ne hn3
      have hnt : (n % 3 != 0) = true := by simp [hn3]
      simp only [hnb, Bool.false_eq_true, ↓reduceIte, hnt, List.filter_cons, List.filter_nil,
        List.map_append, list_sum_nat_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Nat.add_zero]
      rw [sumJRange_shift, ih]
      simp only [Nat.zero_add]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · cases c : ((2 * n) % 3 ^ K == r) <;> simp [c, Nat.add_comm]
      · cases c : (n % 3 == 2 && ((2 * n - 1) / 3) % 3 ^ K == r) <;> simp [c, Nat.add_comm]
      · cases c : (n % 3 ^ K == r) <;> simp [c, Nat.add_comm]

private theorem list_any_ne_zero_sum_pos (xs : List Nat) :
    xs.any (· != 0) = true → 0 < xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.any_cons, List.sum_cons, Bool.or_eq_true]
    intro h
    rcases h with h1 | h2
    · have hx : x ≠ 0 := by simpa using h1
      omega
    · have := ih h2; omega

private def checkPrimalRChunk (K prec a2Hi a32Hi : Nat) (y : List Nat) (rStart rLen : Nat) : Bool :=
  (List.range rLen).all fun k =>
    let r := rStart + k
    if r % 3 == 0 then true else
    let p := sumJTree y K r 6 0 (3 ^ (K + 1))
    a2Hi * p.1 + a32Hi * p.2.1 <= prec * p.2.2

private def checkPrimalJChunk (K prec a2Hi : Nat) (y : List Nat) (jStart jLen : Nat) : Bool :=
  (List.range jLen).all fun k =>
    let j := jStart + k
    if j % 3 == 0 then true else
    a2Hi * y.getD (unitIdx j) 0 <= prec * y.getD (unitIdx ((2 * j) % 3 ^ (K + 1))) 0

/-- Primal ray verifier refuting non-positive KL Farkas feasibility (`A_hi^T y ≤ 0, ∑ y > 0`). -/
def checkPrimalRay (K prec a2Hi a32Hi : Nat) (y : List Nat) : Bool :=
  1 <= K &&
  hasLen_s17 y (2 * 3 ^ K) &&
  y.any (· != 0) &&
  checkPrimalRChunk K prec a2Hi a32Hi y 0 (3 ^ K) &&
  checkPrimalJChunk K prec a2Hi y 0 (3 ^ (K + 1))

private theorem list_sum_nat_le_of_pointwise {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h x (List.mem_cons_self _ _)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

private theorem list_sum_nat_map_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem list_sum_nat_eq_int {α : Type} (xs : List α) (f : α → Nat) :
    ((xs.map f).sum : Int) = (xs.map (fun x => (f x : Int))).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, Int.natCast_add, ih]

private theorem list_sum_nat_pos_of_unitIdx_sum (K : Nat) (y : List Nat)
    (hy_len : y.length = 2 * 3 ^ K) (hy_pos : 0 < y.sum) :
    0 < ((coprime3List (3 ^ (K + 1))).map (fun j => y.getD (unitIdx j) 0)).sum := by
  let yInt := fun i : Nat => (y.getD i 0 : Int)
  have hbij : ((coprime3List (3 ^ (K + 1))).map (fun j => (y.getD (unitIdx j) 0 : Int))).sum =
      ((List.range y.length).map yInt).sum := by
    change ((coprime3List (3 ^ (K + 1))).map (fun j => yInt (unitIdx j))).sum =
      ((List.range y.length).map yInt).sum
    apply list_sum_int_map_bij (coprime3List (3 ^ (K + 1))) (List.range y.length)
      (coprime3List_nodup _) (List.nodup_range y.length)
    · intro j hj
      rw [mem_coprime3List] at hj
      rw [List.mem_range, hy_len]
      have hu := unitIdx_lt_bound (by omega : 1 ≤ K + 1) hj.1 hj.2
      simpa using hu
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [mem_coprime3List] at hj₁ hj₂
      have h1 := invUnitIdx_unitIdx hj₁.2
      have h2 := invUnitIdx_unitIdx hj₂.2
      rw [← h1, ← h2, heq]
    · intro i hi
      rw [List.mem_range, hy_len] at hi
      refine ⟨invUnitIdx i, ?_, unitIdx_invUnitIdx i⟩
      rw [mem_coprime3List]
      exact ⟨invUnitIdx_lt (by omega : 1 ≤ K + 1) (by simpa using hi), invUnitIdx_mod3_ne_zero i⟩
  have hrange_sum : ((List.range y.length).map (fun i => y.getD i 0)).sum = y.sum := by
    have hgen : ∀ (xs : List Nat), ((List.range xs.length).map (fun i => xs.getD i 0)).sum = xs.sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        rw [List.length_cons, Nat.add_comm xs.length 1, List.range_add]
        simp only [List.map_append, list_sum_nat_append]
        have h1 : ((List.range 1).map (fun i => (x :: xs).getD i 0)).sum = x := by
          simp [show List.range 1 = [0] from rfl, List.getD]
        have h2 : ((List.range xs.length).map (fun x_1 => (x :: xs).getD (1 + x_1) 0)).sum =
            ((List.range xs.length).map (fun i => xs.getD i 0)).sum := by
          congr 1; apply List.map_inj_left.mpr; intro i _
          have : 1 + i = i + 1 := by omega
          rw [this]; rfl
        rw [h1, List.map_map]
        change x + ((List.range xs.length).map (fun x_1 => (x :: xs).getD (1 + x_1) 0)).sum =
          (x :: xs).sum
        rw [h2, ih, List.sum_cons]
    exact hgen y
  have hcast : (((coprime3List (3 ^ (K + 1))).map (fun j => y.getD (unitIdx j) 0)).sum : Int) =
      (y.sum : Int) := by
    rw [list_sum_nat_eq_int, hbij, ← list_sum_nat_eq_int, hrange_sum]
  omega

/-- Soundness of `checkPrimalRay`: refutes existence of any non-negative `(μ, ν)`
    satisfying the KL Farkas dual inequalities at `a2Lo ≤ a2Hi, a32Lo ≤ a32Hi`. -/
theorem checkPrimalRay_refutes_dual (K prec a2Lo a2Hi a32Lo a32Hi : Nat) (y : List Nat)
    (hray : checkPrimalRay K prec a2Hi a32Hi y = true)
    (ha2 : a2Lo ≤ a2Hi) (ha32 : a32Lo ≤ a32Hi)
    (mu nu : Nat → Nat) (hmu3 : ∀ r : Nat, r % 3 = 0 → mu r = 0) :
    ¬ (∀ j ∈ coprime3List (3 ^ (K + 1)),
      prec * (mu (j % 3 ^ K) + nu j) + 1 ≤
        a2Lo * (mu ((2 * j) % 3 ^ K) + nu ((2 * j) % 3 ^ (K + 1))) +
        (if j % 3 = 2 then a32Lo * mu (((2 * j - 1) / 3) % 3 ^ K) else 0)) := by
  unfold checkPrimalRay checkPrimalRChunk checkPrimalJChunk at hray
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hray
  rcases hray with ⟨⟨⟨⟨hK, hy_len_b⟩, hy_sum_tr⟩, hr_raw⟩, hj_raw⟩
  have hy_len := hasLen_eq_s17 y _ hy_len_b
  have hy_sum : 0 < y.sum := list_any_ne_zero_sum_pos y hy_sum_tr
  let M0 := 3 ^ K
  let M1 := 3 ^ (K + 1)
  have hr_all : ∀ r ∈ coprime3List M0,
      a2Hi * ((coprime3List M1).map (fun j =>
        if (2 * j) % M0 == r then y.getD (unitIdx j) 0 else 0)).sum +
      a32Hi * ((coprime3List M1).map (fun j =>
        if j % 3 == 2 && ((2 * j - 1) / 3) % M0 == r then y.getD (unitIdx j) 0 else 0)).sum ≤
      prec * ((coprime3List M1).map (fun j =>
        if j % M0 == r then y.getD (unitIdx j) 0 else 0)).sum := by
    intro r hr
    rw [mem_coprime3List] at hr
    have hr_chk := hr_raw r hr.1
    have hr3b : (r % 3 == 0) = false := beq_false_of_ne hr.2
    simp only [Nat.zero_add, hr3b, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hr_chk
    rw [sumJTree_eq] at hr_chk
    have hsum := list_sum_nat_filter_eq_sumJRange y K r (3 ^ (K + 1))
    change sumJRange y K r 0 (3 ^ (K + 1)) 0 0 0 = _ at hsum
    rw [hsum] at hr_chk
    exact hr_chk
  have hj_all : ∀ j ∈ coprime3List M1,
      a2Hi * y.getD (unitIdx j) 0 ≤ prec * y.getD (unitIdx ((2 * j) % M1)) 0 := by
    intro j hj
    rw [mem_coprime3List] at hj
    have hj_chk := hj_raw j hj.1
    have hj3b : (j % 3 == 0) = false := beq_false_of_ne hj.2
    simp only [Nat.zero_add, hj3b, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hj_chk
    exact hj_chk
  have hy_cop_pos : 0 < ((coprime3List M1).map (fun j => y.getD (unitIdx j) 0)).sum :=
    list_sum_nat_pos_of_unitIdx_sum K y hy_len hy_sum
  intro hdual
  have hLHS_ge :
      ((coprime3List M1).map (fun j => y.getD (unitIdx j) 0 * (prec * (mu (j % M0) + nu j)))).sum +
        ((coprime3List M1).map (fun j => y.getD (unitIdx j) 0)).sum ≤
      ((coprime3List M1).map (fun j =>
        y.getD (unitIdx j) 0 * (a2Lo * (mu ((2 * j) % M0) + nu ((2 * j) % M1)) +
          (if j % 3 = 2 then a32Lo * mu (((2 * j - 1) / 3) % M0) else 0)))).sum := by
    rw [← list_sum_nat_map_add]
    apply list_sum_nat_le_of_pointwise
    intro j hj
    have hd := hdual j hj
    have hmul := Nat.mul_le_mul_left (y.getD (unitIdx j) 0) hd
    rw [Nat.mul_add, Nat.mul_one] at hmul
    exact hmul
  have hRHS_le_hi :
      ((coprime3List M1).map (fun j =>
        y.getD (unitIdx j) 0 * (a2Lo * (mu ((2 * j) % M0) + nu ((2 * j) % M1)) +
          (if j % 3 = 2 then a32Lo * mu (((2 * j - 1) / 3) % M0) else 0)))).sum ≤
      ((coprime3List M1).map (fun j =>
        y.getD (unitIdx j) 0 * (a2Hi * (mu ((2 * j) % M0) + nu ((2 * j) % M1)) +
          (if j % 3 = 2 then a32Hi * mu (((2 * j - 1) / 3) % M0) else 0)))).sum := by
    apply list_sum_nat_le_of_pointwise
    intro j _
    apply Nat.mul_le_mul_left
    apply Nat.add_le_add (Nat.mul_le_mul_right _ ha2)
    split
    · exact Nat.mul_le_mul_right _ ha32
    · exact Nat.le_refl 0
  have hLHS_split :
      ((coprime3List M1).map (fun j => y.getD (unitIdx j) 0 * (prec * (mu (j % M0) + nu j)))).sum =
      ((coprime3List M0).map (fun r => mu r * (prec * ((coprime3List M1).map (fun j =>
        if j % M0 == r then y.getD (unitIdx j) 0 else 0)).sum))).sum +
      ((coprime3List M1).map (fun j => prec * y.getD (unitIdx j) 0 * nu j)).sum := by
    have h1 : (coprime3List M1).map (fun j => y.getD (unitIdx j) 0 * (prec * (mu (j % M0) + nu j))) =
        (coprime3List M1).map (fun j =>
          mu (j % M0) * (prec * y.getD (unitIdx j) 0) + prec * y.getD (unitIdx j) 0 * nu j) := by
      apply List.map_inj_left.mpr; intro j _
      rw [Nat.mul_add, Nat.mul_add]
      congr 1 <;> ac_rfl
    rw [h1, list_sum_nat_map_add]
    congr 1
    have hgroup : ∀ (xs : List Nat), (∀ j ∈ xs, j % M0 ∈ coprime3List M0) →
        (xs.map (fun j => mu (j % M0) * (prec * y.getD (unitIdx j) 0))).sum =
        ((coprime3List M0).map (fun r => mu r * (prec * (xs.map (fun j =>
          if j % M0 == r then y.getD (unitIdx j) 0 else 0)).sum))).sum := by
      intro xs hxs
      induction xs with
      | nil =>
        simp only [List.map_nil, List.sum_nil, Nat.mul_zero]
        have hzero : ∀ (rs : List Nat), (rs.map (fun _ => 0)).sum = 0 := by
          intro rs; induction rs with | nil => simp | cons _ _ ihr => simp [ihr]
        exact (hzero _).symm
      | cons j xs ih =>
        have hj_mem := hxs j (List.mem_cons_self _ _)
        have hih := ih (fun j' hj' => hxs j' (List.mem_cons_of_mem _ hj'))
        simp only [List.map_cons, List.sum_cons, hih]
        have hmap_add : ((coprime3List M0).map (fun r =>
            mu r * (prec * ((if j % M0 == r then y.getD (unitIdx j) 0 else 0) +
              (xs.map (fun j' => if j' % M0 == r then y.getD (unitIdx j') 0 else 0)).sum)))).sum =
            ((coprime3List M0).map (fun r =>
              if j % M0 == r then mu (j % M0) * (prec * y.getD (unitIdx j) 0) else 0)).sum +
            ((coprime3List M0).map (fun r =>
              mu r * (prec * (xs.map (fun j' => if j' % M0 == r then y.getD (unitIdx j') 0 else 0)).sum))).sum := by
          rw [← list_sum_nat_map_add]
          congr 1; apply List.map_inj_left.mpr; intro r _
          by_cases heq : j % M0 = r
          · have hb : (j % M0 == r) = true := beq_iff_eq.mpr heq
            simp only [hb, ↓reduceIte, heq, beq_self_eq_true, Nat.mul_add]
          · have hb : (j % M0 == r) = false := beq_false_of_ne heq
            simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        rw [hmap_add]
        have huniq : ∀ (rs : List Nat), rs.Nodup → j % M0 ∈ rs →
            (rs.map (fun r => if j % M0 == r then mu (j % M0) * (prec * y.getD (unitIdx j) 0) else 0)).sum =
            mu (j % M0) * (prec * y.getD (unitIdx j) 0) := by
          intro rs hnd hmem
          have hrest0 : ∀ (rs' : List Nat), (∀ r' ∈ rs', j % M0 ≠ r') →
              (rs'.map (fun r => if j % M0 == r then mu (j % M0) * (prec * y.getD (unitIdx j) 0) else 0)).sum = 0 := by
            intro rs' hrs'
            induction rs' with
            | nil => simp
            | cons r' rs'' ihr' =>
              simp only [List.map_cons, List.sum_cons]
              have hne : (j % M0 == r') = false :=
                beq_false_of_ne (hrs' r' (List.mem_cons_self _ _))
              simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
              exact ihr' (fun z hz => hrs' z (List.mem_cons_of_mem _ hz))
          induction rs with
          | nil => simp at hmem
          | cons r rs ihr =>
            rw [List.Nodup, List.pairwise_cons] at hnd
            simp only [List.map_cons, List.sum_cons]
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · simp only [beq_self_eq_true, ↓reduceIte]
              rw [hrest0 rs (fun r' hr' he => hnd.1 r' hr' he), Nat.add_zero]
            · have hne : (j % M0 == r) = false :=
                beq_false_of_ne (fun he => hnd.1 (j % M0) hmem' he.symm)
              simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
              exact ihr hnd.2 hmem'
        rw [huniq (coprime3List M0) (coprime3List_nodup M0) hj_mem]
    apply hgroup
    intro j hj
    rw [mem_coprime3List] at hj ⊢
    refine ⟨Nat.mod_lt _ (Nat.pow_pos (by decide)), ?_⟩
    rw [Nat.mod_mod_of_dvd _ (pow3_dvd3_s17 hK)]
    exact hj.2
  have hRHS_mu_nu :
      ((coprime3List M1).map (fun j =>
        y.getD (unitIdx j) 0 * (a2Hi * (mu ((2 * j) % M0) + nu ((2 * j) % M1)) +
          (if j % 3 = 2 then a32Hi * mu (((2 * j - 1) / 3) % M0) else 0)))).sum ≤
      ((coprime3List M0).map (fun r => mu r * (prec * ((coprime3List M1).map (fun j =>
        if j % M0 == r then y.getD (unitIdx j) 0 else 0)).sum))).sum +
      ((coprime3List M1).map (fun j => prec * y.getD (unitIdx j) 0 * nu j)).sum := by
    have hsplit_r : (coprime3List M1).map (fun j =>
        y.getD (unitIdx j) 0 * (a2Hi * (mu ((2 * j) % M0) + nu ((2 * j) % M1)) +
          (if j % 3 = 2 then a32Hi * mu (((2 * j - 1) / 3) % M0) else 0))) =
        (coprime3List M1).map (fun j =>
          (mu ((2 * j) % M0) * (a2Hi * y.getD (unitIdx j) 0) +
           (if j % 3 = 2 then mu (((2 * j - 1) / 3) % M0) * (a32Hi * y.getD (unitIdx j) 0) else 0)) +
          a2Hi * y.getD (unitIdx j) 0 * nu ((2 * j) % M1)) := by
      apply List.map_inj_left.mpr; intro j _
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have h1 : y.getD (unitIdx j) 0 * (a2Hi * mu ((2 * j) % M0)) =
          mu ((2 * j) % M0) * (a2Hi * y.getD (unitIdx j) 0) := by ac_rfl
      have h2 : y.getD (unitIdx j) 0 * (a2Hi * nu ((2 * j) % M1)) =
          a2Hi * y.getD (unitIdx j) 0 * nu ((2 * j) % M1) := by ac_rfl
      have h3 : y.getD (unitIdx j) 0 *
          (if j % 3 = 2 then a32Hi * mu (((2 * j - 1) / 3) % M0) else 0) =
          if j % 3 = 2 then mu (((2 * j - 1) / 3) % M0) * (a32Hi * y.getD (unitIdx j) 0) else 0 := by
        by_cases hj3 : j % 3 = 2 <;> simp [hj3, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc]
      rw [h1, h2, h3]
      ac_rfl
    rw [hsplit_r, list_sum_nat_map_add]
    apply Nat.add_le_add
    · have hgroup2 : ∀ (xs : List Nat),
          (∀ j ∈ xs, (2 * j) % M0 ∈ coprime3List M0) →
          (xs.map (fun j =>
            mu ((2 * j) % M0) * (a2Hi * y.getD (unitIdx j) 0) +
            (if j % 3 = 2 then mu (((2 * j - 1) / 3) % M0) * (a32Hi * y.getD (unitIdx j) 0) else 0))).sum =
          ((coprime3List M0).map (fun r =>
            mu r * (a2Hi * (xs.map (fun j => if (2 * j) % M0 == r then y.getD (unitIdx j) 0 else 0)).sum +
              a32Hi * (xs.map (fun j => if j % 3 == 2 && ((2 * j - 1) / 3) % M0 == r then y.getD (unitIdx j) 0 else 0)).sum))).sum := by
        intro xs hxs
        induction xs with
        | nil =>
          simp only [List.map_nil, List.sum_nil, Nat.mul_zero, Nat.add_zero]
          have h0 : ∀ rs : List Nat, (rs.map (fun _ => 0)).sum = 0 := by
            intro rs; induction rs with | nil => simp | cons _ _ ihr => simp [ihr]
          exact (h0 _).symm
        | cons j xs ih =>
          have hj_mem := hxs j (List.mem_cons_self _ _)
          have hih := ih (fun j' hj' => hxs j' (List.mem_cons_of_mem _ hj'))
          simp only [List.map_cons, List.sum_cons, hih]
          have huniq1 : ∀ (rs : List Nat), rs.Nodup → (2 * j) % M0 ∈ rs →
              (rs.map (fun r => if (2 * j) % M0 == r then mu ((2 * j) % M0) * (a2Hi * y.getD (unitIdx j) 0) else 0)).sum =
              mu ((2 * j) % M0) * (a2Hi * y.getD (unitIdx j) 0) := by
            intro rs hnd hmem
            have hrest0 : ∀ (rs' : List Nat), (∀ r' ∈ rs', (2 * j) % M0 ≠ r') →
                (rs'.map (fun r => if (2 * j) % M0 == r then mu ((2 * j) % M0) * (a2Hi * y.getD (unitIdx j) 0) else 0)).sum = 0 := by
              intro rs' hrs'
              induction rs' with
              | nil => simp
              | cons r' rs'' ihr' =>
                simp only [List.map_cons, List.sum_cons]
                have hne : ((2 * j) % M0 == r') = false :=
                  beq_false_of_ne (hrs' r' (List.mem_cons_self _ _))
                simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                exact ihr' (fun z hz => hrs' z (List.mem_cons_of_mem _ hz))
            induction rs with
            | nil => simp at hmem
            | cons r rs ihr =>
              rw [List.Nodup, List.pairwise_cons] at hnd
              simp only [List.map_cons, List.sum_cons]
              rcases List.mem_cons.mp hmem with rfl | hmem'
              · simp only [beq_self_eq_true, ↓reduceIte]
                rw [hrest0 rs (fun r' hr' he => hnd.1 r' hr' he), Nat.add_zero]
              · have hne : ((2 * j) % M0 == r) = false :=
                  beq_false_of_ne (fun he => hnd.1 ((2 * j) % M0) hmem' he.symm)
                simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                exact ihr hnd.2 hmem'
          have huniq2 : (if j % 3 = 2 then mu (((2 * j - 1) / 3) % M0) * (a32Hi * y.getD (unitIdx j) 0) else 0) =
              ((coprime3List M0).map (fun r =>
                if j % 3 == 2 && ((2 * j - 1) / 3) % M0 == r then mu r * (a32Hi * y.getD (unitIdx j) 0) else 0)).sum := by
            by_cases hj3 : j % 3 = 2
            · have hj3b : (j % 3 == 2) = true := beq_iff_eq.mpr hj3
              simp only [hj3, ↓reduceIte, hj3b, Bool.true_and]
              let pj := ((2 * j - 1) / 3) % M0
              by_cases hpj3 : pj % 3 = 0
              · rw [hmu3 pj hpj3, Nat.zero_mul]
                symm
                have h0 : ∀ rs : List Nat, (∀ r ∈ rs, r % 3 ≠ 0) →
                    (rs.map (fun r => if pj == r then mu r * (a32Hi * y.getD (unitIdx j) 0) else 0)).sum = 0 := by
                  intro rs hrs
                  induction rs with
                  | nil => simp
                  | cons r rs ihr =>
                    simp only [List.map_cons, List.sum_cons]
                    have hr3 := hrs r (List.mem_cons_self _ _)
                    have hne : (pj == r) = false := beq_false_of_ne (fun he => hr3 (by rw [← he]; exact hpj3))
                    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                    exact ihr (fun z hz => hrs z (List.mem_cons_of_mem _ hz))
                exact h0 (coprime3List M0) (fun r hr => (mem_coprime3List M0 r).mp hr |>.2)
              · have hpj_mem : pj ∈ coprime3List M0 :=
                  (mem_coprime3List M0 pj).mpr ⟨Nat.mod_lt _ (Nat.pow_pos (by decide)), hpj3⟩
                symm
                have hhit : ∀ (rs : List Nat), rs.Nodup → pj ∈ rs →
                    (rs.map (fun r => if pj == r then mu r * (a32Hi * y.getD (unitIdx j) 0) else 0)).sum =
                    mu pj * (a32Hi * y.getD (unitIdx j) 0) := by
                  intro rs hnd hmem
                  have hrest0 : ∀ (rs' : List Nat), (∀ r' ∈ rs', pj ≠ r') →
                      (rs'.map (fun r => if pj == r then mu r * (a32Hi * y.getD (unitIdx j) 0) else 0)).sum = 0 := by
                    intro rs' hrs'
                    induction rs' with
                    | nil => simp
                    | cons r' rs'' ihr' =>
                      simp only [List.map_cons, List.sum_cons]
                      have hne : (pj == r') = false :=
                        beq_false_of_ne (hrs' r' (List.mem_cons_self _ _))
                      simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                      exact ihr' (fun z hz => hrs' z (List.mem_cons_of_mem _ hz))
                  induction rs with
                  | nil => simp at hmem
                  | cons r rs ihr =>
                    rw [List.Nodup, List.pairwise_cons] at hnd
                    simp only [List.map_cons, List.sum_cons]
                    rcases List.mem_cons.mp hmem with rfl | hmem'
                    · simp only [beq_self_eq_true, ↓reduceIte]
                      rw [hrest0 rs (fun r' hr' he => hnd.1 r' hr' he), Nat.add_zero]
                    · have hne : (pj == r) = false :=
                        beq_false_of_ne (fun he => hnd.1 pj hmem' he.symm)
                      simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                      exact ihr hnd.2 hmem'
                exact hhit (coprime3List M0) (coprime3List_nodup M0) hpj_mem
            · have hj3b : (j % 3 == 2) = false := beq_false_of_ne hj3
              simp only [hj3, ↓reduceIte, hj3b, Bool.false_and]
              symm
              have h0 : ∀ rs : List Nat, (rs.map (fun _ => 0)).sum = 0 := by
                intro rs; induction rs with | nil => simp | cons _ _ ihr => simp [ihr]
              exact h0 _
          have h1 : mu ((2 * j) % M0) * (a2Hi * y.getD (unitIdx j) 0) =
              ((coprime3List M0).map (fun r =>
                if (2 * j) % M0 == r then mu ((2 * j) % M0) * (a2Hi * y.getD (unitIdx j) 0) else 0)).sum :=
            (huniq1 (coprime3List M0) (coprime3List_nodup M0) hj_mem).symm
          rw [h1, huniq2, ← list_sum_nat_map_add, ← list_sum_nat_map_add]
          congr 1; apply List.map_inj_left.mpr; intro r _
          by_cases hA : (2 * j) % M0 = r <;>
            by_cases hB : (j % 3 == 2 && ((2 * j - 1) / 3) % M0 == r) = true
          · have hAb : ((2 * j) % M0 == r) = true := beq_iff_eq.mpr hA
            simp only [hAb, hB, ↓reduceIte, hA, beq_self_eq_true, Nat.mul_add]
            ac_rfl
          · have hAb : ((2 * j) % M0 == r) = true := beq_iff_eq.mpr hA
            have hBf : (j % 3 == 2 && ((2 * j - 1) / 3) % M0 == r) = false := Bool.eq_false_iff.mpr hB
            simp only [hAb, hBf, Bool.false_eq_true, ↓reduceIte, hA, beq_self_eq_true, Nat.zero_add, Nat.mul_add]
            ac_rfl
          · have hAf : ((2 * j) % M0 == r) = false := beq_false_of_ne hA
            simp only [hAf, hB, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.mul_add]
            ac_rfl
          · have hAf : ((2 * j) % M0 == r) = false := beq_false_of_ne hA
            have hBf : (j % 3 == 2 && ((2 * j - 1) / 3) % M0 == r) = false := Bool.eq_false_iff.mpr hB
            simp only [hAf, hBf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.mul_add]
      rw [hgroup2 (coprime3List M1) (fun j hj => by
        rw [mem_coprime3List] at hj ⊢
        refine ⟨Nat.mod_lt _ (Nat.pow_pos (by decide)), ?_⟩
        rw [Nat.mod_mod_of_dvd _ (pow3_dvd3_s17 hK)]
        omega)]
      apply list_sum_nat_le_of_pointwise
      intro r hr
      apply Nat.mul_le_mul_left
      exact hr_all r hr
    · have hle_j : ((coprime3List M1).map (fun j => a2Hi * y.getD (unitIdx j) 0 * nu ((2 * j) % M1))).sum ≤
          ((coprime3List M1).map (fun j => prec * y.getD (unitIdx ((2 * j) % M1)) 0 * nu ((2 * j) % M1))).sum := by
        apply list_sum_nat_le_of_pointwise
        intro j hj
        exact Nat.mul_le_mul_right _ (hj_all j hj)
      have hbij_j :
          (((coprime3List M1).map (fun j => prec * y.getD (unitIdx ((2 * j) % M1)) 0 * nu ((2 * j) % M1))).sum : Int) =
          (((coprime3List M1).map (fun j => prec * y.getD (unitIdx j) 0 * nu j)).sum : Int) := by
        rw [list_sum_nat_eq_int, list_sum_nat_eq_int]
        have h := sum_coprime3_mul2 (K + 1) (by omega)
          (fun j => ((prec * y.getD (unitIdx j) 0 * nu j : Nat) : Int))
        simpa [Int.natCast_mul] using h
      omega
  omega

private theorem checkPrimalRChunk_split (K prec a2Hi a32Hi : Nat) (y : List Nat) (s n1 n2 : Nat)
    (h1 : checkPrimalRChunk K prec a2Hi a32Hi y s n1 = true)
    (h2 : checkPrimalRChunk K prec a2Hi a32Hi y (s + n1) n2 = true) :
    checkPrimalRChunk K prec a2Hi a32Hi y s (n1 + n2) = true := by
  unfold checkPrimalRChunk at h1 h2 ⊢
  rw [List.range_add, List.all_append, Bool.and_eq_true]
  refine ⟨h1, ?_⟩
  rw [List.all_eq_true] at h2 ⊢
  intro k hk
  rw [List.mem_map] at hk
  rcases hk with ⟨m, hm, rfl⟩
  have hm' := h2 m hm
  rwa [show s + (n1 + m) = s + n1 + m by omega]

private theorem checkPrimalJChunk_split (K prec a2Hi : Nat) (y : List Nat) (s n1 n2 : Nat)
    (h1 : checkPrimalJChunk K prec a2Hi y s n1 = true)
    (h2 : checkPrimalJChunk K prec a2Hi y (s + n1) n2 = true) :
    checkPrimalJChunk K prec a2Hi y s (n1 + n2) = true := by
  unfold checkPrimalJChunk at h1 h2 ⊢
  rw [List.range_add, List.all_append, Bool.and_eq_true]
  refine ⟨h1, ?_⟩
  rw [List.all_eq_true] at h2 ⊢
  intro k hk
  rw [List.mem_map] at hk
  rcases hk with ⟨m, hm, rfl⟩
  have hm' := h2 m hm
  rwa [show s + (n1 + m) = s + n1 + m by omega]

private theorem primalK4_37_50_bracket :
    RatPowBracket 1 2 37 50 1000000000000 (primalK4_37_50_a2Hi - 1) primalK4_37_50_a2Hi ∧
    RatPowBracket 3 2 37 50 1000000000000 (primalK4_37_50_a32Hi - 1) primalK4_37_50_a32Hi := by
  unfold RatPowBracket; decide

private theorem primalK4_37_50_r0 : checkPrimalRChunk 4 1000000000000 primalK4_37_50_a2Hi primalK4_37_50_a32Hi primalK4_37_50_y 0 9 = true := by decide
private theorem primalK4_37_50_r1 : checkPrimalRChunk 4 1000000000000 primalK4_37_50_a2Hi primalK4_37_50_a32Hi primalK4_37_50_y 9 9 = true := by decide
private theorem primalK4_37_50_r2 : checkPrimalRChunk 4 1000000000000 primalK4_37_50_a2Hi primalK4_37_50_a32Hi primalK4_37_50_y 18 9 = true := by decide
private theorem primalK4_37_50_r3 : checkPrimalRChunk 4 1000000000000 primalK4_37_50_a2Hi primalK4_37_50_a32Hi primalK4_37_50_y 27 9 = true := by decide
private theorem primalK4_37_50_r4 : checkPrimalRChunk 4 1000000000000 primalK4_37_50_a2Hi primalK4_37_50_a32Hi primalK4_37_50_y 36 9 = true := by decide
private theorem primalK4_37_50_r5 : checkPrimalRChunk 4 1000000000000 primalK4_37_50_a2Hi primalK4_37_50_a32Hi primalK4_37_50_y 45 9 = true := by decide
private theorem primalK4_37_50_r6 : checkPrimalRChunk 4 1000000000000 primalK4_37_50_a2Hi primalK4_37_50_a32Hi primalK4_37_50_y 54 9 = true := by decide
private theorem primalK4_37_50_r7 : checkPrimalRChunk 4 1000000000000 primalK4_37_50_a2Hi primalK4_37_50_a32Hi primalK4_37_50_y 63 9 = true := by decide
private theorem primalK4_37_50_r8 : checkPrimalRChunk 4 1000000000000 primalK4_37_50_a2Hi primalK4_37_50_a32Hi primalK4_37_50_y 72 9 = true := by decide

private theorem primalK4_37_50_rchunk_ok :
    checkPrimalRChunk 4 1000000000000 primalK4_37_50_a2Hi primalK4_37_50_a32Hi primalK4_37_50_y 0 (3 ^ 4) = true := by
  have h1 := checkPrimalRChunk_split 4 1000000000000 primalK4_37_50_a2Hi primalK4_37_50_a32Hi primalK4_37_50_y 0 9 9 primalK4_37_50_r0 primalK4_37_50_r1
  have h2 := checkPrimalRChunk_split 4 1000000000000 primalK4_37_50_a2Hi primalK4_37_50_a32Hi primalK4_37_50_y 0 18 9 h1 primalK4_37_50_r2
  have h3 := checkPrimalRChunk_split 4 1000000000000 primalK4_37_50_a2Hi primalK4_37_50_a32Hi primalK4_37_50_y 0 27 9 h2 primalK4_37_50_r3
  have h4 := checkPrimalRChunk_split 4 1000000000000 primalK4_37_50_a2Hi primalK4_37_50_a32Hi primalK4_37_50_y 0 36 9 h3 primalK4_37_50_r4
  have h5 := checkPrimalRChunk_split 4 1000000000000 primalK4_37_50_a2Hi primalK4_37_50_a32Hi primalK4_37_50_y 0 45 9 h4 primalK4_37_50_r5
  have h6 := checkPrimalRChunk_split 4 1000000000000 primalK4_37_50_a2Hi primalK4_37_50_a32Hi primalK4_37_50_y 0 54 9 h5 primalK4_37_50_r6
  have h7 := checkPrimalRChunk_split 4 1000000000000 primalK4_37_50_a2Hi primalK4_37_50_a32Hi primalK4_37_50_y 0 63 9 h6 primalK4_37_50_r7
  have h8 := checkPrimalRChunk_split 4 1000000000000 primalK4_37_50_a2Hi primalK4_37_50_a32Hi primalK4_37_50_y 0 72 9 h7 primalK4_37_50_r8
  simpa [show (3 ^ 4 : Nat) = 72 + 9 by decide] using h8

private theorem primalK4_37_50_j0 : checkPrimalJChunk 4 1000000000000 primalK4_37_50_a2Hi primalK4_37_50_y 0 27 = true := by decide
private theorem primalK4_37_50_j1 : checkPrimalJChunk 4 1000000000000 primalK4_37_50_a2Hi primalK4_37_50_y 27 27 = true := by decide
private theorem primalK4_37_50_j2 : checkPrimalJChunk 4 1000000000000 primalK4_37_50_a2Hi primalK4_37_50_y 54 27 = true := by decide
private theorem primalK4_37_50_j3 : checkPrimalJChunk 4 1000000000000 primalK4_37_50_a2Hi primalK4_37_50_y 81 27 = true := by decide
private theorem primalK4_37_50_j4 : checkPrimalJChunk 4 1000000000000 primalK4_37_50_a2Hi primalK4_37_50_y 108 27 = true := by decide
private theorem primalK4_37_50_j5 : checkPrimalJChunk 4 1000000000000 primalK4_37_50_a2Hi primalK4_37_50_y 135 27 = true := by decide
private theorem primalK4_37_50_j6 : checkPrimalJChunk 4 1000000000000 primalK4_37_50_a2Hi primalK4_37_50_y 162 27 = true := by decide
private theorem primalK4_37_50_j7 : checkPrimalJChunk 4 1000000000000 primalK4_37_50_a2Hi primalK4_37_50_y 189 27 = true := by decide
private theorem primalK4_37_50_j8 : checkPrimalJChunk 4 1000000000000 primalK4_37_50_a2Hi primalK4_37_50_y 216 27 = true := by decide

private theorem primalK4_37_50_jchunk_ok :
    checkPrimalJChunk 4 1000000000000 primalK4_37_50_a2Hi primalK4_37_50_y 0 (3 ^ 5) = true := by
  have h1 := checkPrimalJChunk_split 4 1000000000000 primalK4_37_50_a2Hi primalK4_37_50_y 0 27 27 primalK4_37_50_j0 primalK4_37_50_j1
  have h2 := checkPrimalJChunk_split 4 1000000000000 primalK4_37_50_a2Hi primalK4_37_50_y 0 54 27 h1 primalK4_37_50_j2
  have h3 := checkPrimalJChunk_split 4 1000000000000 primalK4_37_50_a2Hi primalK4_37_50_y 0 81 27 h2 primalK4_37_50_j3
  have h4 := checkPrimalJChunk_split 4 1000000000000 primalK4_37_50_a2Hi primalK4_37_50_y 0 108 27 h3 primalK4_37_50_j4
  have h5 := checkPrimalJChunk_split 4 1000000000000 primalK4_37_50_a2Hi primalK4_37_50_y 0 135 27 h4 primalK4_37_50_j5
  have h6 := checkPrimalJChunk_split 4 1000000000000 primalK4_37_50_a2Hi primalK4_37_50_y 0 162 27 h5 primalK4_37_50_j6
  have h7 := checkPrimalJChunk_split 4 1000000000000 primalK4_37_50_a2Hi primalK4_37_50_y 0 189 27 h6 primalK4_37_50_j7
  have h8 := checkPrimalJChunk_split 4 1000000000000 primalK4_37_50_a2Hi primalK4_37_50_y 0 216 27 h7 primalK4_37_50_j8
  simpa [show (3 ^ 5 : Nat) = 216 + 27 by decide] using h8

private theorem primalK4_37_50_ok :
    checkPrimalRay 4 1000000000000 primalK4_37_50_a2Hi primalK4_37_50_a32Hi primalK4_37_50_y = true := by
  unfold checkPrimalRay
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨by decide, by decide⟩, by decide⟩, primalK4_37_50_rchunk_ok⟩, primalK4_37_50_jchunk_ok⟩

/-- **`S17-KL-Thm2.1` (`K = 4, β = 37/50 = 0.74` Primal Ray Infeasibility)**:
    No non-negative `(μ, ν)` (`μ_r = 0` for `3 ∣ r`) can satisfy the `10^12`-bracketed
    KL Farkas dual at `K = 4, β = 37/50`, isolating the `K = 4` threshold in `(11/15, 37/50)`. -/
theorem primalK4_37_50_infeasible :
    RatPowBracket 1 2 37 50 1000000000000 (primalK4_37_50_a2Hi - 1) primalK4_37_50_a2Hi ∧
    RatPowBracket 3 2 37 50 1000000000000 (primalK4_37_50_a32Hi - 1) primalK4_37_50_a32Hi ∧
    ∀ (a2Lo a32Lo : Nat) (mu nu : Nat → Nat),
      a2Lo ≤ primalK4_37_50_a2Hi → a32Lo ≤ primalK4_37_50_a32Hi →
      (∀ r : Nat, r % 3 = 0 → mu r = 0) →
      ¬ (∀ j ∈ coprime3List (3 ^ 5),
        1000000000000 * (mu (j % 3 ^ 4) + nu j) + 1 ≤
          a2Lo * (mu ((2 * j) % 3 ^ 4) + nu ((2 * j) % 3 ^ 5)) +
          (if j % 3 = 2 then a32Lo * mu (((2 * j - 1) / 3) % 3 ^ 4) else 0)) :=
  ⟨primalK4_37_50_bracket.1, primalK4_37_50_bracket.2,
    fun a2Lo a32Lo mu nu ha2 ha32 hmu3 =>
      checkPrimalRay_refutes_dual 4 1000000000000 a2Lo primalK4_37_50_a2Hi a32Lo primalK4_37_50_a32Hi
        primalK4_37_50_y primalK4_37_50_ok ha2 ha32 mu nu hmu3⟩

/-! ## Section 3: `S17-KL-Thm2.2` (`U_Y(a')` Recurrence, Telescoping Inequality, Base-Window Obstruction) -/

private theorem mod_pow3_of_le_sec3 {a b x : Nat} (hab : a ≤ b) :
    (x % 3 ^ b) % 3 ^ a = x % 3 ^ a := by
  have hdvd : 3 ^ a ∣ 3 ^ b := by
    refine ⟨3 ^ (b - a), ?_⟩
    rw [← Nat.pow_add, Nat.add_sub_cancel' hab]
  exact Nat.mod_mod_of_dvd x hdvd

private theorem pow3_odd_sec3 (k : Nat) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

private theorem pow3_dvd3_sec3 {k : Nat} (hk : 1 ≤ k) : 3 ∣ 3 ^ k := by
  refine ⟨3 ^ (k - 1), ?_⟩
  conv => lhs; rw [show k = (k - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]

private theorem mem_coprime3List_sec3 (M r : Nat) :
    r ∈ coprime3List M ↔ r < M ∧ r % 3 ≠ 0 := by
  simp [coprime3List, List.mem_filter, List.mem_range]

private theorem nodup_filter_sec3 {α : Type} (p : α → Bool) (xs : List α) (h : xs.Nodup) :
    (xs.filter p).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.Nodup, List.pairwise_cons] at h
    simp only [List.filter_cons]
    by_cases hp : p x = true
    · simp only [hp, ↓reduceIte, List.Nodup, List.pairwise_cons]
      refine ⟨fun y hy heq => ?_, ih h.2⟩
      rw [List.mem_filter] at hy
      exact h.1 y hy.1 heq
    · have hpf : p x = false := Bool.eq_false_iff.mpr hp
      simp only [hpf]
      exact ih h.2

private theorem coprime3List_nodup_sec3 (M : Nat) : (coprime3List M).Nodup :=
  nodup_filter_sec3 _ _ (List.nodup_range M)

/-- Membership in the upward Collatz tree `U_Y(a')`: `NeverBelowY Y m` and `∃ k, T^k(m) = a'`. -/
def InUY (Y a' m : Nat) : Prop :=
  NeverBelowY Y m ∧ ∃ k : Nat, iterT k m = a'

private theorem inUY_ge_Y {Y a' m : Nat} (hm : InUY Y a' m) : Y ≤ m :=
  hm.1 0

private theorem inUY_even {Y a' k : Nat} (hk : InUY Y a' k) :
    InUY Y a' (2 * k) := by
  have hkY : Y ≤ k := hk.1 0
  refine ⟨?_, ?_⟩
  · intro t
    cases t with
    | zero => simp only [iterT]; omega
    | succ t =>
      simp only [iterT, T_even]
      exact hk.1 t
  · obtain ⟨t, ht⟩ := hk.2
    exact ⟨t + 1, by simp only [iterT, T_even]; exact ht⟩

private theorem inUY_odd_pre {Y a' s : Nat} (hs : InUY Y a' s)
    (hs_gt : (3 * Y) / 2 < s) (hs3 : s % 3 = 2) :
    InUY Y a' ((2 * s - 1) / 3) := by
  let m := (2 * s - 1) / 3
  have hm3 : 3 * m = 2 * s - 1 := by dsimp [m]; omega
  have hm_odd : m % 2 = 1 := by omega
  have hm_geY : Y ≤ m := by omega
  have hTm : T m = s := by
    rw [show m = 2 * (m / 2) + 1 by omega, T_odd]
    omega
  refine ⟨?_, ?_⟩
  · intro t
    cases t with
    | zero => simp only [iterT]; exact hm_geY
    | succ t =>
      simp only [iterT, hTm]
      exact hs.1 t
  · obtain ⟨t, ht⟩ := hs.2
    exact ⟨t + 1, by simp only [iterT, hTm]; exact ht⟩

private theorem inUY_not_eq_root_of_odd_pre {Y a' s : Nat}
    (ha_strict : SigmaInfStrict a') (hs : InUY Y a' s)
    (hs3 : s % 3 = 2) :
    (2 * s - 1) / 3 ≠ a' := by
  intro heq
  let m := (2 * s - 1) / 3
  have hm3 : 3 * m = 2 * s - 1 := by dsimp [m]; omega
  have hm_odd : m % 2 = 1 := by omega
  have hTm : T m = s := by
    rw [show m = 2 * (m / 2) + 1 by omega, T_odd]
    omega
  have ha_eq : m = a' := heq
  rw [ha_eq] at hTm
  obtain ⟨t, ht⟩ := hs.2
  have hiter : iterT (t + 1) a' = a' := by
    simp only [iterT, hTm]; exact ht
  have hlt := ha_strict.2 (t + 1) (by omega)
  omega

private theorem list_sum_nat_append_sec3 (xs ys : List Nat) :
    (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.sum_cons, ih, Nat.add_assoc]

private theorem list_sum_nat_map_add_sec3 {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem ite_cls_pos {P : Prop} {a b : Nat} (h : P) :
    @ite Nat P (Classical.propDecidable P) a b = a := by
  simp only [ite_eq_left_iff]; intro hn; exact absurd h hn

private theorem ite_cls_neg {P : Prop} {a b : Nat} (h : ¬ P) :
    @ite Nat P (Classical.propDecidable P) a b = b := by
  simp only [ite_eq_right_iff]; intro hp; exact absurd hp h

private theorem list_sum_swap_sec3 {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map (fun x => (ys.map (fun y => f x y)).sum)).sum =
      (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction ys with
    | nil => simp
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, Nat.zero_add]; exact ih
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, ← list_sum_nat_map_add_sec3]

private theorem list_sum_map_zero_sec3 {α : Type} (xs : List α) :
    (xs.map (fun _ => (0 : Nat))).sum = 0 := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, Nat.zero_add, ih]

private theorem list_sum_all_ne_zero_sec3 (rs : List Nat) (r0 : Nat) (val : Nat → Nat)
    (hnotin : ∀ r ∈ rs, r0 ≠ r) :
    (rs.map (fun r => if r0 == r then val r else 0)).sum = 0 := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hne : (r0 == r) = false := beq_false_of_ne (hnotin r (List.mem_cons_self _ _))
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact ih (fun z hz => hnotin z (List.mem_cons_of_mem _ hz))

private theorem list_sum_nodup_eq_single_sec3 (rs : List Nat) (r0 : Nat) (val : Nat → Nat)
    (hnd : rs.Nodup) (hmem : r0 ∈ rs) :
    (rs.map (fun r => if r0 == r then val r else 0)).sum = val r0 := by
  induction rs with
  | nil => simp at hmem
  | cons r rs ih =>
    rw [List.Nodup, List.pairwise_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · simp only [beq_self_eq_true, ↓reduceIte]
      rw [list_sum_all_ne_zero_sec3 rs r0 val (fun r' hr' he => hnd.1 r' hr' he), Nat.add_zero]
    · have hne : (r0 == r) = false := beq_false_of_ne (fun he => hnd.1 r0 hmem' he.symm)
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact ih hnd.2 hmem'

private theorem mul2_inv2_mod_pow3_iff (K r k : Nat) (hr : r < 3 ^ K) :
    (2 * k) % 3 ^ K = r ↔ k % 3 ^ K = (if r % 2 = 0 then r / 2 else (r + 3 ^ K) / 2) := by
  let M0 := 3 ^ K
  let inv2r := if r % 2 = 0 then r / 2 else (r + M0) / 2
  change (2 * k) % M0 = r ↔ k % M0 = inv2r
  have hM0_odd : M0 % 2 = 1 := pow3_odd_sec3 K
  have hM0_pos : 0 < M0 := Nat.pow_pos (by decide)
  have hinv_lt : inv2r < M0 := by dsimp [inv2r]; split <;> omega
  have h2inv : (2 * inv2r) % M0 = r := by
    dsimp [inv2r]
    split
    · have : 2 * (r / 2) = r := by omega
      rw [this, Nat.mod_eq_of_lt hr]
    · have : 2 * ((r + M0) / 2) = r + M0 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  have hdvd_eq : ∀ a b : Nat, a < M0 → b < M0 → a ≤ b → (2 * a) % M0 = (2 * b) % M0 → a = b := by
    intro a b ha hb hab hmod
    have hdiv_a := Nat.div_add_mod (2 * a) M0
    have hdiv_b := Nat.div_add_mod (2 * b) M0
    have hsub_le : 2 * a / M0 ≤ 2 * b / M0 := by
      apply Classical.byContradiction; intro hlt
      have h1 : 2 * b / M0 + 1 ≤ 2 * a / M0 := by omega
      have h2 := Nat.mul_le_mul_left M0 h1
      have hm1 := Nat.mod_lt (2 * b) hM0_pos
      rw [Nat.mul_add, Nat.mul_one] at h2; omega
    let q := 2 * b / M0 - 2 * a / M0
    let A := M0 * (2 * a / M0)
    let B := M0 * (2 * b / M0)
    have hA : A + (2 * a) % M0 = 2 * a := hdiv_a
    have hB : B + (2 * b) % M0 = 2 * b := hdiv_b
    have hAle : A ≤ B := Nat.mul_le_mul_left M0 hsub_le
    have hAB : B - A = M0 * q := by dsimp [A, B, q]; rw [Nat.mul_sub_left_distrib]
    have hq_eq : 2 * (b - a) = M0 * q := by omega
    have hq_even : q % 2 = 0 := by
      have h1 : (M0 * q) % 2 = 0 := by rw [← hq_eq]; omega
      have h2 := Nat.mul_mod M0 q 2
      rw [hM0_odd] at h2; omega
    have hq_lt2 : q < 2 := by
      have h1 : q * M0 < 2 * M0 := by rw [Nat.mul_comm, ← hq_eq]; omega
      exact Nat.lt_of_mul_lt_mul_right h1
    have hq0 : q = 0 := by omega
    rw [hq0, Nat.mul_zero] at hq_eq; omega
  constructor
  · intro hk
    have hdiff : (2 * (k % M0)) % M0 = (2 * inv2r) % M0 := by
      rw [Nat.mul_mod 2 (k % M0) M0, Nat.mod_mod, ← Nat.mul_mod 2 k M0, hk, h2inv]
    by_cases hle : k % M0 ≤ inv2r
    · exact hdvd_eq (k % M0) inv2r (Nat.mod_lt k hM0_pos) hinv_lt hle hdiff
    · exact (hdvd_eq inv2r (k % M0) hinv_lt (Nat.mod_lt k hM0_pos) (by omega) hdiff.symm).symm
  · intro hk
    have h2m : (2 % M0 * inv2r) % M0 = (2 * inv2r) % M0 := by
      rw [Nat.mul_mod 2 inv2r M0, Nat.mod_eq_of_lt hinv_lt]
    rw [Nat.mul_mod 2 k M0, hk, h2m, h2inv]

private theorem list_sum_nat_map_mul_left_sec3 {α : Type} (c : Nat) (xs : List α) (f : α → Nat) :
    (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private theorem list_sum_nat_map_mul_right_sec3 {α : Type} (xs : List α) (f : α → Nat) (c : Nat) :
    (xs.map (fun x => f x * c)).sum = (xs.map f).sum * c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]

private theorem list_sum_nat_le_of_pointwise_sec3 {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h x (List.mem_cons_self _ _)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

private theorem list_split_mem_sec3 {α : Type} :
    ∀ (y : α) (ys : List α), y ∈ ys → ∃ ys₁ ys₂ : List α, ys = ys₁ ++ y :: ys₂ := by
  intro y ys hy
  induction ys with
  | nil => simp at hy
  | cons z zs ih =>
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact ⟨[], zs, rfl⟩
    · obtain ⟨ys₁, ys₂, h⟩ := ih hmem
      exact ⟨z :: ys₁, ys₂, by rw [h]; rfl⟩

private theorem list_nodup_remove_mid_sec3 {α : Type} {y : α} {ys₁ ys₂ : List α}
    (hnd : (ys₁ ++ y :: ys₂).Nodup) :
    (ys₁ ++ ys₂).Nodup ∧ y ∉ ys₁ ++ ys₂ := by
  induction ys₁ with
  | nil =>
    rw [List.nil_append] at hnd ⊢
    rw [List.Nodup, List.pairwise_cons] at hnd
    exact ⟨hnd.2, fun h => hnd.1 y h rfl⟩
  | cons z zs ih =>
    rw [List.cons_append, List.Nodup, List.pairwise_cons] at hnd
    obtain ⟨hnd_rec, hnot_rec⟩ := ih hnd.2
    rw [List.cons_append, List.Nodup, List.pairwise_cons]
    refine ⟨⟨fun w hw heq => ?_, hnd_rec⟩, ?_⟩
    · apply hnd.1 w _ heq
      rw [List.mem_append] at hw ⊢
      rcases hw with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (List.mem_cons_of_mem _ h2)
    · intro hmem
      rw [List.mem_cons] at hmem
      rcases hmem with rfl | hmem'
      · exact hnd.1 y (by simp) rfl
      · exact hnot_rec hmem'

private theorem list_sum_nat_map_bij_sec3 {f : Nat → Nat} :
    ∀ (xs ys : List Nat),
      xs.Nodup → ys.Nodup →
      (∀ x ∈ xs, f x ∈ ys) →
      (∀ x₁ ∈ xs, ∀ x₂ ∈ xs, f x₁ = f x₂ → x₁ = x₂) →
      (∀ y ∈ ys, ∃ x ∈ xs, f x = y) →
      ∀ (g : Nat → Nat), (xs.map (fun x => g (f x))).sum = (ys.map g).sum := by
  intro xs
  induction xs with
  | nil =>
    intro ys _ _ _ _ hsurj g
    cases ys with
    | nil => simp
    | cons y _ =>
      obtain ⟨x, hx, _⟩ := hsurj y (List.mem_cons_self _ _)
      simp at hx
  | cons x xs ih =>
    intro ys hnd_x hnd_y hmap hinj hsurj g
    rw [List.Nodup, List.pairwise_cons] at hnd_x
    have hx_not_xs : x ∉ xs := fun h => hnd_x.1 x h rfl
    have hfx_mem : f x ∈ ys := hmap x (List.mem_cons_self _ _)
    obtain ⟨ys₁, ys₂, hys_eq⟩ := list_split_mem_sec3 (f x) ys hfx_mem
    subst hys_eq
    obtain ⟨hnd_rem, hfx_not_rem⟩ := list_nodup_remove_mid_sec3 hnd_y
    have hmap' : ∀ x' ∈ xs, f x' ∈ ys₁ ++ ys₂ := by
      intro x' hx'
      have hmem := hmap x' (List.mem_cons_of_mem _ hx')
      rw [List.mem_append, List.mem_cons] at hmem
      have hne : f x' ≠ f x := by
        intro heq
        have hxx := hinj x' (List.mem_cons_of_mem _ hx') x (List.mem_cons_self _ _) heq
        subst hxx
        exact hx_not_xs hx'
      rw [List.mem_append]
      rcases hmem with h1 | h2
      · exact Or.inl h1
      · rcases h2 with h2eq | h2rest
        · exact False.elim (hne h2eq)
        · exact Or.inr h2rest
    have hinj' : ∀ x₁ ∈ xs, ∀ x₂ ∈ xs, f x₁ = f x₂ → x₁ = x₂ :=
      fun x₁ h1 x₂ h2 => hinj x₁ (List.mem_cons_of_mem _ h1) x₂ (List.mem_cons_of_mem _ h2)
    have hsurj' : ∀ y ∈ ys₁ ++ ys₂, ∃ x' ∈ xs, f x' = y := by
      intro y hy
      have hy' : y ∈ ys₁ ++ f x :: ys₂ := by
        rw [List.mem_append] at hy ⊢
        rcases hy with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem _ h2)
      obtain ⟨x', hx', hfx'⟩ := hsurj y hy'
      rcases List.mem_cons.mp hx' with rfl | hx'_xs
      · exfalso; rw [← hfx'] at hy; exact hfx_not_rem hy
      · exact ⟨x', hx'_xs, hfx'⟩
    have hih := ih (ys₁ ++ ys₂) hnd_x.2 hnd_rem hmap' hinj' hsurj' g
    simp only [List.map_cons, List.sum_cons, hih]
    simp only [List.map_append, list_sum_nat_append_sec3, List.map_cons, List.sum_cons]
    omega

private theorem list_sum_nat_map_inj_le_sec3 {f : Nat → Nat} :
    ∀ (xs ys : List Nat),
      xs.Nodup → ys.Nodup →
      (∀ x ∈ xs, f x ∈ ys) →
      (∀ x₁ ∈ xs, ∀ x₂ ∈ xs, f x₁ = f x₂ → x₁ = x₂) →
      ∀ (g : Nat → Nat), (xs.map (fun x => g (f x))).sum ≤ (ys.map g).sum := by
  intro xs
  induction xs with
  | nil => intro _ _ _ _ _ _; simp
  | cons x xs ih =>
    intro ys hnd_x hnd_y hmap hinj g
    rw [List.Nodup, List.pairwise_cons] at hnd_x
    have hx_not_xs : x ∉ xs := fun h => hnd_x.1 x h rfl
    have hfx_mem : f x ∈ ys := hmap x (List.mem_cons_self _ _)
    obtain ⟨ys₁, ys₂, hys_eq⟩ := list_split_mem_sec3 (f x) ys hfx_mem
    subst hys_eq
    obtain ⟨hnd_rem, _⟩ := list_nodup_remove_mid_sec3 hnd_y
    have hmap' : ∀ x' ∈ xs, f x' ∈ ys₁ ++ ys₂ := by
      intro x' hx'
      have hmem := hmap x' (List.mem_cons_of_mem _ hx')
      rw [List.mem_append, List.mem_cons] at hmem
      have hne : f x' ≠ f x := by
        intro heq
        have hxx := hinj x' (List.mem_cons_of_mem _ hx') x (List.mem_cons_self _ _) heq
        subst hxx
        exact hx_not_xs hx'
      rw [List.mem_append]
      rcases hmem with h1 | h2
      · exact Or.inl h1
      · rcases h2 with h2eq | h2rest
        · exact False.elim (hne h2eq)
        · exact Or.inr h2rest
    have hinj' : ∀ x₁ ∈ xs, ∀ x₂ ∈ xs, f x₁ = f x₂ → x₁ = x₂ :=
      fun x₁ h1 x₂ h2 => hinj x₁ (List.mem_cons_of_mem _ h1) x₂ (List.mem_cons_of_mem _ h2)
    have hih := ih (ys₁ ++ ys₂) hnd_x.2 hnd_rem hmap' hinj' g
    simp only [List.map_cons, List.sum_cons]
    simp only [List.map_append, list_sum_nat_append_sec3, List.map_cons, List.sum_cons] at hih ⊢
    omega

/-- Counting function for `[1..X]` satisfying `P : Nat → Prop`. -/
noncomputable def countUpTo (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n + 1 => countUpTo P n + @ite _ (P (n + 1)) (Classical.propDecidable _) 1 0

private theorem countUpTo_false (n : Nat) : countUpTo (fun _ => False) n = 0 := by
  induction n with
  | zero => simp [countUpTo]
  | succ n ih => rw [countUpTo, ih, ite_cls_neg id]

private theorem countUpTo_mono (P : Nat → Prop) {a b : Nat} (hab : a ≤ b) :
    countUpTo P a ≤ countUpTo P b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ b ih =>
    by_cases hle : a ≤ b
    · have := ih hle
      simp only [countUpTo]
      omega
    · have heq : a = b + 1 := by omega
      subst heq; exact Nat.le_refl _

private theorem countUpTo_add (P : Nat → Prop) (a b : Nat) :
    countUpTo P (a + b) = countUpTo P a +
      ((List.range b).map (fun i => @ite _ (P (a + i + 1)) (Classical.propDecidable _) 1 0)).sum := by
  induction b with
  | zero => simp [countUpTo]
  | succ b ih =>
    rw [Nat.add_succ]
    simp only [countUpTo, List.range_succ, List.map_append, list_sum_nat_append_sec3,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [ih]
    omega

private theorem countUpTo_eq_Ico_sum (P : Nat → Prop) (X : Nat) :
    countUpTo P X =
      (((List.range X).map (· + 1)).map (fun m => @ite _ (P m) (Classical.propDecidable _) 1 0)).sum := by
  have h := countUpTo_add P 0 X
  simp only [Nat.zero_add, countUpTo, List.map_map] at h ⊢
  dsimp only [Function.comp_def] at h ⊢
  rw [h]
  congr 1; apply List.map_inj_left.mpr; intro i _
  rw [Nat.zero_add]

private theorem countUpTo_interval_eq_list (P : Nat → Prop) (a b : Nat) (hab : a ≤ b) :
    countUpTo P b - countUpTo P a =
      (((List.range (b - a)).map (a + 1 + ·)).map
        (fun m => @ite _ (P m) (Classical.propDecidable _) 1 0)).sum := by
  have hb : b = a + (b - a) := by omega
  conv => lhs; lhs; rw [hb]
  rw [countUpTo_add P a (b - a), Nat.add_sub_cancel_left, List.map_map]
  dsimp only [Function.comp_def]
  congr 1; apply List.map_inj_left.mpr; intro i _
  have : a + 1 + i = a + i + 1 := by omega
  rw [this]

private theorem list_sum_ite_eq_filter_sec3 (P : Nat → Prop) (xs : List Nat) :
    (xs.map (fun m => @ite _ (P m) (Classical.propDecidable _) 1 0)).sum =
      ((xs.filter (fun m => @decide (P m) (Classical.propDecidable _))).map (fun _ => 1)).sum := by
  letI := Classical.propDecidable
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases hx : P x
    · have hd : (@decide (P x) (Classical.propDecidable _)) = true := decide_eq_true hx
      simp [hx, hd, ih]
    · have hd : (@decide (P x) (Classical.propDecidable _)) = false := decide_eq_false hx
      simp [hx, hd, ih]

private theorem list_ico_nodup_sec3 (a n : Nat) : ((List.range n).map (a + ·)).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
    rw [List.Nodup, List.pairwise_append]
    refine ⟨ih, by simp, fun x hx y hy heq => ?_⟩
    rw [List.mem_map] at hx
    rw [List.mem_cons] at hy
    rcases hx with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    rcases hy with rfl | hy
    · omega
    · simp at hy

private theorem mem_list_ico_sec3 (a n m : Nat) :
    m ∈ (List.range n).map (a + ·) ↔ a ≤ m ∧ m < a + n := by
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨m - a, ?_, by omega⟩
    rw [List.mem_range]; omega

private theorem list_ico1_nodup_sec3 (n : Nat) : ((List.range n).map (· + 1)).Nodup := by
  have h : (List.range n).map (· + 1) = (List.range n).map (1 + ·) := by
    congr 1; funext i; omega
  rw [h]; exact list_ico_nodup_sec3 1 n

private theorem mem_list_ico1_sec3 (n m : Nat) :
    m ∈ (List.range n).map (· + 1) ↔ 1 ≤ m ∧ m ≤ n := by
  have h : (List.range n).map (· + 1) = (List.range n).map (1 + ·) := by
    congr 1; funext i; omega
  rw [h, mem_list_ico_sec3]
  omega

private theorem countUpTo_split (P Q : Nat → Prop) (X : Nat) :
    countUpTo P X = countUpTo (fun m => P m ∧ Q m) X + countUpTo (fun m => P m ∧ ¬ Q m) X := by
  letI := Classical.propDecidable
  rw [countUpTo_eq_Ico_sum, countUpTo_eq_Ico_sum, countUpTo_eq_Ico_sum, ← list_sum_nat_map_add_sec3]
  congr 1; apply List.map_inj_left.mpr; intro m _
  by_cases hp : P m <;> by_cases hq : Q m <;> simp [hp, hq]

private theorem countUpTo_single (a' X : Nat) (ha' : 1 ≤ a') :
    countUpTo (fun m => m = a') X = if a' ≤ X then 1 else 0 := by
  induction X with
  | zero =>
    have hnot : ¬ (a' ≤ 0) := by omega
    simp [countUpTo, hnot]
  | succ X ih =>
    simp only [countUpTo, ih]
    by_cases h1 : a' ≤ X
    · have h2 : a' ≤ X + 1 := by omega
      have hne : X + 1 ≠ a' := by omega
      simp [h1, h2, hne]
    · by_cases h2 : a' = X + 1
      · have hle : a' ≤ X + 1 := by omega
        simp [h1, hle, h2]
      · have hnot : ¬ (a' ≤ X + 1) := by omega
        have hne : X + 1 ≠ a' := by omega
        simp [h1, hnot, hne]

private theorem countUpTo_eq_iff (P Q : Nat → Prop) (X : Nat)
    (hPQ : ∀ m, 1 ≤ m → m ≤ X → (P m ↔ Q m)) :
    countUpTo P X = countUpTo Q X := by
  rw [countUpTo_eq_Ico_sum, countUpTo_eq_Ico_sum]
  congr 1; apply List.map_inj_left.mpr; intro m hm
  rw [mem_list_ico1_sec3] at hm
  by_cases hp : P m
  · have hq : Q m := (hPQ m hm.1 hm.2).mp hp
    simp [hp, hq]
  · have hnq : ¬ Q m := fun hq => hp ((hPQ m hm.1 hm.2).mpr hq)
    simp [hp, hnq]

/-- Exact residue-class counting function `Π_r(X)` on `U_Y(a')` modulo `3^K`. -/
noncomputable def PiClass (Y a' K r X : Nat) : Nat :=
  countUpTo (fun m => InUY Y a' m ∧ m % 3 ^ K = r) X

/-- Exact lifted residue-class counting function `π_j(X)` on `U_Y(a')` modulo `3^{K+1}`. -/
noncomputable def piClass (Y a' K j X : Nat) : Nat :=
  countUpTo (fun m => InUY Y a' m ∧ m % 3 ^ (K + 1) = j) X

/-- Total coprime-to-3 count `Π_{coprime 3}(X)` on `U_Y(a')`. -/
noncomputable def PiCoprime3 (Y a' X : Nat) : Nat :=
  countUpTo (fun m => InUY Y a' m ∧ m % 3 ≠ 0) X

/-- **`S17-KL-Thm2.2` (Floor 3/2 shift bound)**:
    `0 ≤ ⌊(3x+1)/2⌋ - ⌊3x/2⌋ ≤ 1` for all `x : Nat`. -/
theorem floor_three_halves_shift (x : Nat) :
    (3 * x) / 2 ≤ (3 * x + 1) / 2 ∧ (3 * x + 1) / 2 - (3 * x) / 2 ≤ 1 := by
  omega

/-- Monotonicity of `piClass` in `X`. -/
theorem piClass_mono (Y a' K j : Nat) {X₁ X₂ : Nat} (hX : X₁ ≤ X₂) :
    piClass Y a' K j X₁ ≤ piClass Y a' K j X₂ :=
  countUpTo_mono _ hX

/-- Monotonicity of `PiClass` in `X`. -/
theorem PiClass_mono (Y a' K r : Nat) {X₁ X₂ : Nat} (hX : X₁ ≤ X₂) :
    PiClass Y a' K r X₁ ≤ PiClass Y a' K r X₂ :=
  countUpTo_mono _ hX

/-- Monotonicity of `PiCoprime3` in `X`. -/
theorem PiCoprime3_mono (Y a' : Nat) {X₁ X₂ : Nat} (hX : X₁ ≤ X₂) :
    PiCoprime3 Y a' X₁ ≤ PiCoprime3 Y a' X₂ :=
  countUpTo_mono _ hX

/-- Modulo-3 separation bound: `π_j(3k + 2) - π_j(3k) ≤ 1`. -/
theorem piClass_three_block_diff_le_one (Y a' K j k : Nat) (hK : 1 ≤ K) :
    piClass Y a' K j (3 * k + 2) - piClass Y a' K j (3 * k) ≤ 1 := by
  have hdvd3 : 3 ∣ 3 ^ (K + 1) := pow3_dvd3_sec3 (by omega)
  rw [show 3 * k + 2 = (3 * k + 1) + 1 by omega]
  simp only [piClass, countUpTo]
  by_cases h1 : (InUY Y a' (3 * k + 1) ∧ (3 * k + 1) % 3 ^ (K + 1) = j) <;>
    by_cases h2 : (InUY Y a' (3 * k + 1 + 1) ∧ (3 * k + 1 + 1) % 3 ^ (K + 1) = j)
  · exfalso
    have hm1 : (3 * k + 1) % 3 = ((3 * k + 1) % 3 ^ (K + 1)) % 3 :=
      (Nat.mod_mod_of_dvd _ hdvd3).symm
    have hm2 : (3 * k + 1 + 1) % 3 = ((3 * k + 1 + 1) % 3 ^ (K + 1)) % 3 :=
      (Nat.mod_mod_of_dvd _ hdvd3).symm
    rw [h1.2] at hm1
    rw [h2.2] at hm2
    omega
  · rw [ite_cls_pos h1, ite_cls_neg h2]; omega
  · rw [ite_cls_neg h1, ite_cls_pos h2]; omega
  · rw [ite_cls_neg h1, ite_cls_neg h2]; omega

/-- **`S17-KL-Thm2.2` (Exact even-step inequality for `π_j`)**:
    For all `u ≤ v`, `π_{2j}(2v) - π_{2j}(2u) ≥ π_j(v) - π_j(u)`. -/
theorem piClass_even_diff_le (Y a' K j u v : Nat) (huv : u ≤ v) :
    piClass Y a' K j v - piClass Y a' K j u ≤
      piClass Y a' K ((2 * j) % 3 ^ (K + 1)) (2 * v) -
      piClass Y a' K ((2 * j) % 3 ^ (K + 1)) (2 * u) := by
  let M1 := 3 ^ (K + 1)
  have hL : piClass Y a' K j v - piClass Y a' K j u =
      (((List.range (v - u)).map (u + 1 + ·)).map
        (fun m => @ite _ (InUY Y a' m ∧ m % M1 = j) (Classical.propDecidable _) 1 0)).sum :=
    countUpTo_interval_eq_list _ u v huv
  have hR : piClass Y a' K ((2 * j) % M1) (2 * v) - piClass Y a' K ((2 * j) % M1) (2 * u) =
      (((List.range (2 * v - 2 * u)).map (2 * u + 1 + ·)).map
        (fun m => @ite _ (InUY Y a' m ∧ m % M1 = (2 * j) % M1) (Classical.propDecidable _) 1 0)).sum :=
    countUpTo_interval_eq_list _ (2 * u) (2 * v) (by omega)
  rw [hL, hR, list_sum_ite_eq_filter_sec3, list_sum_ite_eq_filter_sec3]
  let src := ((List.range (v - u)).map (u + 1 + ·)).filter
    (fun k => @decide (InUY Y a' k ∧ k % M1 = j) (Classical.propDecidable _))
  let dst := ((List.range (2 * v - 2 * u)).map (2 * u + 1 + ·)).filter
    (fun m => @decide (InUY Y a' m ∧ m % M1 = (2 * j) % M1) (Classical.propDecidable _))
  have hsrc_nd : src.Nodup := nodup_filter_sec3 _ _ (list_ico_nodup_sec3 (u + 1) (v - u))
  have hdst_nd : dst.Nodup := nodup_filter_sec3 _ _ (list_ico_nodup_sec3 (2 * u + 1) (2 * v - 2 * u))
  change (src.map (fun x => (fun _ => 1) (2 * x))).sum ≤ (dst.map (fun _ => 1)).sum
  exact list_sum_nat_map_inj_le_sec3 (f := fun x => 2 * x) src dst hsrc_nd hdst_nd
    (fun k hk => by
      rw [List.mem_filter, mem_list_ico_sec3] at hk ⊢
      rcases hk with ⟨⟨hk1, hk2⟩, hdec⟩
      have hp : InUY Y a' k ∧ k % M1 = j := @of_decide_eq_true _ (Classical.propDecidable _) hdec
      have h2k_in : InUY Y a' (2 * k) := inUY_even hp.1
      have hM1_pos : 0 < M1 := Nat.pow_pos (by decide)
      have hj_lt : j < M1 := by rw [← hp.2]; exact Nat.mod_lt k hM1_pos
      have hmod : (2 * k) % M1 = (2 * j) % M1 := by
        calc (2 * k) % M1 = (2 % M1 * (k % M1)) % M1 := Nat.mul_mod 2 k M1
          _ = (2 % M1 * j) % M1 := by rw [hp.2]
          _ = (2 % M1 * (j % M1)) % M1 := by rw [Nat.mod_eq_of_lt hj_lt]
          _ = (2 * j) % M1 := (Nat.mul_mod 2 j M1).symm
      dsimp only []
      exact ⟨⟨by omega, by omega⟩, @decide_eq_true _ (Classical.propDecidable _) ⟨h2k_in, hmod⟩⟩)
    (fun k₁ _ k₂ _ heq => by dsimp only [] at heq; omega) (fun _ => 1)

/-- Corollary: `π_j(⌊X/2⌋) ≤ π_{2j}(X)` for all `X`. -/
theorem piClass_half_le (Y a' K j X : Nat) :
    piClass Y a' K j (X / 2) ≤ piClass Y a' K ((2 * j) % 3 ^ (K + 1)) X := by
  have h := piClass_even_diff_le Y a' K j 0 (X / 2) (Nat.zero_le _)
  have hz1 : piClass Y a' K j 0 = 0 := by simp [piClass, countUpTo]
  have hz2 : piClass Y a' K ((2 * j) % 3 ^ (K + 1)) 0 = 0 := by simp [piClass, countUpTo]
  rw [hz1, hz2, Nat.sub_zero, Nat.sub_zero] at h
  exact Nat.le_trans h (piClass_mono Y a' K ((2 * j) % 3 ^ (K + 1)) (by omega : 2 * (X / 2) ≤ X))

private theorem countUpTo_sum_coprime3_split (Y a' K X : Nat) (hK : 1 ≤ K) :
    ((coprime3List (3 ^ (K + 1))).map (fun j => piClass Y a' K j X)).sum = PiCoprime3 Y a' X ∧
    ((coprime3List (3 ^ K)).map (fun r => PiClass Y a' K r X)).sum = PiCoprime3 Y a' X := by
  let M0 := 3 ^ K
  let M1 := 3 ^ (K + 1)
  have hdvd3_0 : 3 ∣ M0 := pow3_dvd3_sec3 hK
  have hdvd3_1 : 3 ∣ M1 := pow3_dvd3_sec3 (by omega)
  have hM0_pos : 0 < M0 := Nat.pow_pos (by decide)
  have hM1_pos : 0 < M1 := Nat.pow_pos (by decide)
  have hgen : ∀ (M : Nat), 3 ∣ M → 0 < M →
      ((coprime3List M).map (fun r => countUpTo (fun m => InUY Y a' m ∧ m % M = r) X)).sum =
      PiCoprime3 Y a' X := by
    intro M hdvd3 hMpos
    have hsum_map : ((coprime3List M).map
        (fun r => countUpTo (fun m => InUY Y a' m ∧ m % M = r) X)).sum =
        (((List.range X).map (· + 1)).map (fun m =>
          ((coprime3List M).map (fun r =>
            @ite _ (InUY Y a' m ∧ m % M = r) (Classical.propDecidable _) 1 0)).sum)).sum := by
      rw [← list_sum_swap_sec3]
      congr 1; apply List.map_inj_left.mpr; intro r _
      exact countUpTo_eq_Ico_sum _ X
    rw [hsum_map, PiCoprime3, countUpTo_eq_Ico_sum]
    congr 1; apply List.map_inj_left.mpr; intro m _
    by_cases hm : InUY Y a' m
    · by_cases hm3 : m % 3 = 0
      · have hnot : ¬ (InUY Y a' m ∧ m % 3 ≠ 0) := fun h => h.2 hm3
        simp only [hnot, ↓reduceIte]
        have h0 : ∀ rs : List Nat, (∀ r ∈ rs, r % 3 ≠ 0) →
            (rs.map (fun r => @ite _ (InUY Y a' m ∧ m % M = r) (Classical.propDecidable _) 1 0)).sum = 0 := by
          intro rs hrs
          induction rs with
          | nil => simp
          | cons r rs ihr =>
            simp only [List.map_cons, List.sum_cons]
            have hr3 := hrs r (List.mem_cons_self _ _)
            have hne : ¬ (InUY Y a' m ∧ m % M = r) := by
              intro h; apply hr3
              rw [← h.2, Nat.mod_mod_of_dvd _ hdvd3]
              exact hm3
            simp only [hne, ↓reduceIte, Nat.zero_add]
            exact ihr (fun z hz => hrs z (List.mem_cons_of_mem _ hz))
        exact h0 (coprime3List M) (fun r hr => (mem_coprime3List_sec3 M r).mp hr |>.2)
      · have hyes : InUY Y a' m ∧ m % 3 ≠ 0 := ⟨hm, hm3⟩
        have hm_mem : m % M ∈ coprime3List M := by
          rw [mem_coprime3List_sec3]
          refine ⟨Nat.mod_lt _ hMpos, ?_⟩
          rw [Nat.mod_mod_of_dvd _ hdvd3]; exact hm3
        have heq_map : (coprime3List M).map (fun r => @ite _ (InUY Y a' m ∧ m % M = r) (Classical.propDecidable _) 1 0) =
            (coprime3List M).map (fun r => if m % M == r then 1 else 0) := by
          apply List.map_inj_left.mpr; intro r _
          by_cases hmr : m % M = r
          · have hb : (m % M == r) = true := beq_iff_eq.mpr hmr
            rw [ite_cls_pos ⟨hm, hmr⟩, if_pos hb]
          · have hb : (m % M == r) = false := beq_false_of_ne hmr
            rw [ite_cls_neg (fun h => hmr h.2), if_neg (by simp [hb])]
        rw [heq_map, ite_cls_pos hyes]
        exact list_sum_nodup_eq_single_sec3 (coprime3List M) (m % M) (fun _ => 1)
          (coprime3List_nodup_sec3 M) hm_mem
    · have hnot : ¬ (InUY Y a' m ∧ m % 3 ≠ 0) := fun h => hm h.1
      simp only [hnot, ↓reduceIte]
      have heq_map : (coprime3List M).map (fun r => @ite _ (InUY Y a' m ∧ m % M = r) (Classical.propDecidable _) 1 0) =
          (coprime3List M).map (fun _ => 0) := by
        apply List.map_inj_left.mpr; intro r _
        rw [ite_cls_neg (fun h => hm h.1)]
      rw [heq_map]
      exact list_sum_map_zero_sec3 _
  exact ⟨hgen M1 hdvd3_1 hM1_pos, hgen M0 hdvd3_0 hM0_pos⟩

private theorem PiClass_sum_piClass_mod (Y a' K r X : Nat) (hK : 1 ≤ K)
    (hr : r ∈ coprime3List (3 ^ K)) :
    PiClass Y a' K r X =
      ((coprime3List (3 ^ (K + 1))).map
        (fun j => if j % 3 ^ K == r then piClass Y a' K j X else 0)).sum := by
  let M0 := 3 ^ K
  let M1 := 3 ^ (K + 1)
  have hdvd01 : M0 ∣ M1 := ⟨3, by dsimp [M0, M1]; rw [Nat.pow_succ]⟩
  have hdvd3_1 : 3 ∣ M1 := pow3_dvd3_sec3 (by omega)
  have hM1_pos : 0 < M1 := Nat.pow_pos (by decide)
  rw [mem_coprime3List_sec3] at hr
  have hswap : ((coprime3List M1).map (fun j =>
      if j % M0 == r then (((List.range X).map (· + 1)).map
        (fun m => @ite _ (InUY Y a' m ∧ m % M1 = j) (Classical.propDecidable _) 1 0)).sum else 0)).sum =
      (((List.range X).map (· + 1)).map (fun m =>
        ((coprime3List M1).map (fun j =>
          if j % M0 == r then @ite _ (InUY Y a' m ∧ m % M1 = j) (Classical.propDecidable _) 1 0 else 0)).sum)).sum := by
    rw [← list_sum_swap_sec3 (coprime3List M1) ((List.range X).map (· + 1))
      (fun j m => if j % M0 == r then @ite _ (InUY Y a' m ∧ m % M1 = j) (Classical.propDecidable _) 1 0 else 0)]
    congr 1; apply List.map_inj_left.mpr; intro j _
    by_cases hjr : (j % M0 == r) = true
    · simp only [hjr, ↓reduceIte]
    · have hjrf : (j % M0 == r) = false := Bool.eq_false_iff.mpr hjr
      simp only [hjrf, Bool.false_eq_true, ↓reduceIte]
      exact (list_sum_map_zero_sec3 _).symm
  have hpi_eq : ((coprime3List M1).map (fun j =>
      if j % M0 == r then piClass Y a' K j X else 0)).sum =
      ((coprime3List M1).map (fun j =>
        if j % M0 == r then (((List.range X).map (· + 1)).map
          (fun m => @ite _ (InUY Y a' m ∧ m % M1 = j) (Classical.propDecidable _) 1 0)).sum else 0)).sum := by
    congr 1; apply List.map_inj_left.mpr; intro j _
    split <;> simp [piClass, countUpTo_eq_Ico_sum]
  rw [hpi_eq, hswap, PiClass, countUpTo_eq_Ico_sum]
  congr 1; apply List.map_inj_left.mpr; intro m _
  by_cases hm : InUY Y a' m ∧ m % M0 = r
  · have hm3 : m % 3 ≠ 0 := by
      intro hm30
      have : r % 3 = 0 := by rw [← hm.2, Nat.mod_mod_of_dvd _ (pow3_dvd3_sec3 hK)]; exact hm30
      exact hr.2 this
    have hm_mem : m % M1 ∈ coprime3List M1 := by
      rw [mem_coprime3List_sec3]
      refine ⟨Nat.mod_lt _ hM1_pos, ?_⟩
      rw [Nat.mod_mod_of_dvd _ hdvd3_1]; exact hm3
    have heq_map : (coprime3List M1).map (fun j =>
        if j % M0 == r then @ite _ (InUY Y a' m ∧ m % M1 = j) (Classical.propDecidable _) 1 0 else 0) =
        (coprime3List M1).map (fun j => if m % M1 == j then 1 else 0) := by
      apply List.map_inj_left.mpr; intro j _
      by_cases hmj : m % M1 = j
      · have hbj : (m % M1 == j) = true := beq_iff_eq.mpr hmj
        have hjr : (j % M0 == r) = true := by
          rw [← hmj, Nat.mod_mod_of_dvd _ hdvd01, hm.2, beq_self_eq_true]
        simp only [hjr, ↓reduceIte, hbj]
        rw [ite_cls_pos ⟨hm.1, hmj⟩]
      · have hbj : (m % M1 == j) = false := beq_false_of_ne hmj
        simp only [hbj, Bool.false_eq_true, ↓reduceIte]
        by_cases hjr : (j % M0 == r) = true
        · simp only [hjr, ↓reduceIte]
          rw [ite_cls_neg (fun h => hmj h.2)]
        · have hjrf : (j % M0 == r) = false := Bool.eq_false_iff.mpr hjr
          simp only [hjrf, Bool.false_eq_true, ↓reduceIte]
    rw [heq_map]
    simp only [hm, ↓reduceIte]
    exact (list_sum_nodup_eq_single_sec3 (coprime3List M1) (m % M1) (fun _ => 1)
      (coprime3List_nodup_sec3 M1) hm_mem).symm
  · simp only [hm, ↓reduceIte]
    have hm_not : ∀ j, ¬ (InUY Y a' m ∧ m % M1 = j ∧ j % M0 = r) := by
      rintro j ⟨h1, h2, h3⟩
      apply hm; refine ⟨h1, ?_⟩
      rw [← h3, ← h2, Nat.mod_mod_of_dvd _ hdvd01]
    have heq_map : (coprime3List M1).map (fun j =>
        if j % M0 == r then @ite _ (InUY Y a' m ∧ m % M1 = j) (Classical.propDecidable _) 1 0 else 0) =
        (coprime3List M1).map (fun _ => 0) := by
      apply List.map_inj_left.mpr; intro j _
      by_cases hjr : (j % M0 == r) = true
      · simp only [hjr, ↓reduceIte]
        rw [ite_cls_neg (fun h => hm_not j ⟨h.1, h.2, beq_iff_eq.mp hjr⟩)]
      · have hjrf : (j % M0 == r) = false := Bool.eq_false_iff.mpr hjr
        simp only [hjrf, Bool.false_eq_true, ↓reduceIte]
    rw [heq_map]
    exact (list_sum_map_zero_sec3 _).symm

/-- **`S17-KL-Thm2.2` (Exact `Nat` recurrence for `Π_r(X)` on `U_Y(a')`)**:
    For all `X ≥ Y`, `Π_r(X) + ∑_{s ∈ OddPre(r)} π_s(⌊3Y/2⌋) = 1_{a' % 3^K = r} + Π_{r·2^{-1}}(⌊X/2⌋) + ∑_{s ∈ OddPre(r)} π_s(⌊(3X+1)/2⌋)`. -/
theorem PiClass_recurrence (Y a' K r X : Nat)
    (hK : 1 ≤ K) (hY : 3 ≤ Y) (haY : Y ≤ a') (ha_odd : a' % 2 = 1) (ha3 : a' % 3 ≠ 0)
    (ha_strict : SigmaInfStrict a') (ha_nb : NeverBelowY Y a')
    (hr : r ∈ coprime3List (3 ^ K)) (hYX : Y ≤ X) :
    let M0 := 3 ^ K
    let M1 := 3 ^ (K + 1)
    let inv2r := if r % 2 = 0 then r / 2 else (r + M0) / 2
    PiClass Y a' K r X + ((coprime3List M1).map (fun s =>
      if s % 3 == 2 && ((2 * s - 1) / 3) % M0 == r then piClass Y a' K s ((3 * Y) / 2) else 0)).sum =
    (if a' ≤ X ∧ a' % M0 = r then 1 else 0) + PiClass Y a' K inv2r (X / 2) +
      ((coprime3List M1).map (fun s =>
        if s % 3 == 2 && ((2 * s - 1) / 3) % M0 == r then piClass Y a' K s ((3 * X + 1) / 2) else 0)).sum := by
  dsimp only
  have _ := hY
  let M0 := 3 ^ K
  let M1 := 3 ^ (K + 1)
  let inv2r := if r % 2 = 0 then r / 2 else (r + M0) / 2
  have hM0_odd : M0 % 2 = 1 := pow3_odd_sec3 K
  have hM0_dvd3 : 3 ∣ M0 := pow3_dvd3_sec3 hK
  have hM0_pos : 0 < M0 := Nat.pow_pos (by decide)
  have hM1_pos : 0 < M1 := Nat.pow_pos (by decide)
  have hdvd01 : M0 ∣ M1 := ⟨3, by dsimp [M0, M1]; rw [Nat.pow_succ]⟩
  have hr' := (mem_coprime3List_sec3 M0 r).mp hr
  have hinv_lt : inv2r < M0 := by dsimp [inv2r]; split <;> omega
  have h2inv : (2 * inv2r) % M0 = r := by
    dsimp [inv2r]
    split
    · have : 2 * (r / 2) = r := by omega
      rw [this, Nat.mod_eq_of_lt hr'.1]
    · have : 2 * ((r + M0) / 2) = r + M0 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hr'.1]
  have hinv_eq_iff : ∀ k : Nat, (2 * k) % M0 = r ↔ k % M0 = inv2r :=
    fun k => mul2_inv2_mod_pow3_iff K r k hr'.1
  -- Split `PiClass Y a' K r X` into even, root `a'`, and odd `≠ a'`
  have hsplit1 : PiClass Y a' K r X =
      countUpTo (fun m => (InUY Y a' m ∧ m % M0 = r) ∧ m % 2 = 0) X +
      countUpTo (fun m => (InUY Y a' m ∧ m % M0 = r) ∧ m % 2 ≠ 0) X :=
    countUpTo_split _ (fun m => m % 2 = 0) X
  have hsplit2 : countUpTo (fun m => (InUY Y a' m ∧ m % M0 = r) ∧ m % 2 ≠ 0) X =
      countUpTo (fun m => ((InUY Y a' m ∧ m % M0 = r) ∧ m % 2 ≠ 0) ∧ m = a') X +
      countUpTo (fun m => ((InUY Y a' m ∧ m % M0 = r) ∧ m % 2 ≠ 0) ∧ m ≠ a') X :=
    countUpTo_split _ (fun m => m = a') X
  -- 1. Root part
  have hroot_eq : countUpTo (fun m => ((InUY Y a' m ∧ m % M0 = r) ∧ m % 2 ≠ 0) ∧ m = a') X =
      if a' ≤ X ∧ a' % M0 = r then 1 else 0 := by
    have hiff : countUpTo (fun m => ((InUY Y a' m ∧ m % M0 = r) ∧ m % 2 ≠ 0) ∧ m = a') X =
        countUpTo (fun m => a' % M0 = r ∧ m = a') X := by
      apply countUpTo_eq_iff
      intro m _ _
      constructor
      · rintro ⟨⟨⟨_, hm⟩, _⟩, rfl⟩; exact ⟨hm, rfl⟩
      · rintro ⟨har, rfl⟩
        exact ⟨⟨⟨⟨ha_nb, ⟨0, rfl⟩⟩, har⟩, by omega⟩, rfl⟩
    rw [hiff]
    by_cases har : a' % M0 = r
    · have h1 : countUpTo (fun m => a' % M0 = r ∧ m = a') X = countUpTo (fun m => m = a') X := by
        apply countUpTo_eq_iff; intro m _ _; simp [har]
      rw [h1, countUpTo_single a' X (by omega)]
      by_cases hax : a' ≤ X <;> simp [har, hax]
    · have h0 : countUpTo (fun m => a' % M0 = r ∧ m = a') X = 0 := by
        have h1 : countUpTo (fun m => a' % M0 = r ∧ m = a') X = countUpTo (fun _ => False) X := by
          apply countUpTo_eq_iff; intro m _ _; simp [har]
        rw [h1, countUpTo_false]
      rw [h0]
      simp [har]
  -- 2. Even part = `PiClass Y a' K inv2r (X / 2)`
  have heven_eq : countUpTo (fun m => (InUY Y a' m ∧ m % M0 = r) ∧ m % 2 = 0) X =
      PiClass Y a' K inv2r (X / 2) := by
    rw [countUpTo_eq_Ico_sum, PiClass, countUpTo_eq_Ico_sum,
        list_sum_ite_eq_filter_sec3, list_sum_ite_eq_filter_sec3]
    let xs := ((List.range (X / 2)).map (· + 1)).filter
      (fun k => @decide (InUY Y a' k ∧ k % M0 = inv2r) (Classical.propDecidable _))
    let ys := ((List.range X).map (· + 1)).filter
      (fun m => @decide ((InUY Y a' m ∧ m % M0 = r) ∧ m % 2 = 0) (Classical.propDecidable _))
    have hxs_nd : xs.Nodup := nodup_filter_sec3 _ _ (list_ico1_nodup_sec3 (X / 2))
    have hys_nd : ys.Nodup := nodup_filter_sec3 _ _ (list_ico1_nodup_sec3 X)
    symm
    exact list_sum_nat_map_bij_sec3 (f := fun x => 2 * x) xs ys hxs_nd hys_nd
      (fun k hk => by
        rw [List.mem_filter, mem_list_ico1_sec3] at hk ⊢
        rcases hk with ⟨⟨hk1, hk2⟩, hdec⟩
        have hp : InUY Y a' k ∧ k % M0 = inv2r := @of_decide_eq_true _ (Classical.propDecidable _) hdec
        dsimp only []
        exact ⟨⟨by omega, by omega⟩, @decide_eq_true _ (Classical.propDecidable _) ⟨⟨inUY_even hp.1, (hinv_eq_iff k).mpr hp.2⟩, by omega⟩⟩)
      (fun k₁ _ k₂ _ heq => by dsimp only [] at heq; omega)
      (fun m hm => by
        rw [List.mem_filter, mem_list_ico1_sec3] at hm
        rcases hm with ⟨⟨hm1, hm2⟩, hdec⟩
        have hp : (InUY Y a' m ∧ m % M0 = r) ∧ m % 2 = 0 := @of_decide_eq_true _ (Classical.propDecidable _) hdec
        refine ⟨m / 2, ?_, by dsimp only []; omega⟩
        rw [List.mem_filter, mem_list_ico1_sec3]
        have hm_eq : m = 2 * (m / 2) := by omega
        have hTm : T m = m / 2 := by rw [hm_eq, T_even]; omega
        have hk_in : InUY Y a' (m / 2) := by
          refine ⟨fun t => ?_, ?_⟩
          · have h := hp.1.1.1 (t + 1)
            simp only [iterT, hTm] at h; exact h
          · obtain ⟨t, ht⟩ := hp.1.1.2
            cases t with
            | zero => simp only [iterT] at ht; exfalso; omega
            | succ t => simp only [iterT, hTm] at ht; exact ⟨t, ht⟩
        have hk_mod : (m / 2) % M0 = inv2r := (hinv_eq_iff (m / 2)).mp (by rw [← hm_eq]; exact hp.1.2)
        exact ⟨⟨by have := inUY_ge_Y hk_in; omega, by omega⟩, @decide_eq_true _ (Classical.propDecidable _) ⟨hk_in, hk_mod⟩⟩)
      (fun _ => 1)
  -- 3. Odd ≠ a' part = sum of `(piClass s ((3X+1)/2) - piClass s (3Y/2))`
  have hcut_le : (3 * Y) / 2 ≤ (3 * X + 1) / 2 := by omega
  have hdiff_eq_s : ∀ s ∈ coprime3List M1,
      piClass Y a' K s ((3 * X + 1) / 2) - piClass Y a' K s ((3 * Y) / 2) =
      (((List.range ((3 * X + 1) / 2 - (3 * Y) / 2)).map ((3 * Y) / 2 + 1 + ·)).map
        (fun m => @ite _ (InUY Y a' m ∧ m % M1 = s) (Classical.propDecidable _) 1 0)).sum := by
    intro s _
    exact countUpTo_interval_eq_list _ ((3 * Y) / 2) ((3 * X + 1) / 2) hcut_le
  have hpi_le_s : ∀ s : Nat, piClass Y a' K s ((3 * Y) / 2) ≤ piClass Y a' K s ((3 * X + 1) / 2) :=
    fun s => piClass_mono Y a' K s hcut_le
  have hsum_add :
      ((coprime3List M1).map (fun s =>
        if s % 3 == 2 && ((2 * s - 1) / 3) % M0 == r then piClass Y a' K s ((3 * X + 1) / 2) else 0)).sum =
      ((coprime3List M1).map (fun s =>
        if s % 3 == 2 && ((2 * s - 1) / 3) % M0 == r then piClass Y a' K s ((3 * Y) / 2) else 0)).sum +
      ((coprime3List M1).map (fun s =>
        if s % 3 == 2 && ((2 * s - 1) / 3) % M0 == r then
          (piClass Y a' K s ((3 * X + 1) / 2) - piClass Y a' K s ((3 * Y) / 2)) else 0)).sum := by
    rw [← list_sum_nat_map_add_sec3]
    congr 1; apply List.map_inj_left.mpr; intro s _
    split
    · have := hpi_le_s s; omega
    · rfl
  have hodd_eq : countUpTo (fun m => ((InUY Y a' m ∧ m % M0 = r) ∧ m % 2 ≠ 0) ∧ m ≠ a') X =
      ((coprime3List M1).map (fun s =>
        if s % 3 == 2 && ((2 * s - 1) / 3) % M0 == r then
          (piClass Y a' K s ((3 * X + 1) / 2) - piClass Y a' K s ((3 * Y) / 2)) else 0)).sum := by
    let oddSrc := ((List.range ((3 * X + 1) / 2 - (3 * Y) / 2)).map ((3 * Y) / 2 + 1 + ·)).filter
      (fun s => @decide (InUY Y a' s ∧ s % 3 = 2 ∧ ((2 * s - 1) / 3) % M0 = r) (Classical.propDecidable _))
    let oddDst := ((List.range X).map (· + 1)).filter
      (fun m => @decide (((InUY Y a' m ∧ m % M0 = r) ∧ m % 2 ≠ 0) ∧ m ≠ a') (Classical.propDecidable _))
    have hsrc_nd : oddSrc.Nodup := nodup_filter_sec3 _ _ (list_ico_nodup_sec3 ((3 * Y) / 2 + 1) ((3 * X + 1) / 2 - (3 * Y) / 2))
    have hdst_nd : oddDst.Nodup := nodup_filter_sec3 _ _ (list_ico1_nodup_sec3 X)
    have hRHS_eq_oddSrc :
        ((coprime3List M1).map (fun s =>
          if s % 3 == 2 && ((2 * s - 1) / 3) % M0 == r then
            (piClass Y a' K s ((3 * X + 1) / 2) - piClass Y a' K s ((3 * Y) / 2)) else 0)).sum =
        (oddSrc.map (fun _ => 1)).sum := by
      have h1 : ((coprime3List M1).map (fun s =>
          if s % 3 == 2 && ((2 * s - 1) / 3) % M0 == r then
            (piClass Y a' K s ((3 * X + 1) / 2) - piClass Y a' K s ((3 * Y) / 2)) else 0)).sum =
          ((coprime3List M1).map (fun s =>
            if s % 3 == 2 && ((2 * s - 1) / 3) % M0 == r then
              (((List.range ((3 * X + 1) / 2 - (3 * Y) / 2)).map ((3 * Y) / 2 + 1 + ·)).map
                (fun x => @ite _ (InUY Y a' x ∧ x % M1 = s) (Classical.propDecidable _) 1 0)).sum else 0)).sum := by
        congr 1; apply List.map_inj_left.mpr; intro s hs
        split
        · exact hdiff_eq_s s hs
        · rfl
      have h1_prep : ((coprime3List M1).map (fun s =>
          if s % 3 == 2 && ((2 * s - 1) / 3) % M0 == r then
            (((List.range ((3 * X + 1) / 2 - (3 * Y) / 2)).map ((3 * Y) / 2 + 1 + ·)).map
              (fun x => @ite _ (InUY Y a' x ∧ x % M1 = s) (Classical.propDecidable _) 1 0)).sum else 0)).sum =
          ((coprime3List M1).map (fun s =>
            (((List.range ((3 * X + 1) / 2 - (3 * Y) / 2)).map ((3 * Y) / 2 + 1 + ·)).map
              (fun x => if s % 3 == 2 && ((2 * s - 1) / 3) % M0 == r then
                @ite _ (InUY Y a' x ∧ x % M1 = s) (Classical.propDecidable _) 1 0 else 0)).sum)).sum := by
        congr 1; apply List.map_inj_left.mpr; intro s _
        by_cases hc : (s % 3 == 2 && ((2 * s - 1) / 3) % M0 == r) = true
        · simp only [hc, ↓reduceIte]
        · have hcf : (s % 3 == 2 && ((2 * s - 1) / 3) % M0 == r) = false := Bool.eq_false_iff.mpr hc
          simp only [hcf, Bool.false_eq_true, ↓reduceIte]
          exact (list_sum_map_zero_sec3 _).symm
      rw [h1, h1_prep, list_sum_swap_sec3]
      rw [← list_sum_ite_eq_filter_sec3]
      congr 1; apply List.map_inj_left.mpr; intro x _
      by_cases hx_all : InUY Y a' x ∧ x % 3 = 2 ∧ ((2 * x - 1) / 3) % M0 = r
      · have hx_mem : x % M1 ∈ coprime3List M1 := by
          rw [mem_coprime3List_sec3]
          refine ⟨Nat.mod_lt _ hM1_pos, ?_⟩
          rw [Nat.mod_mod_of_dvd _ (pow3_dvd3_sec3 (by omega))]
          omega
        have hx_cond : ((x % M1) % 3 == 2 && ((2 * (x % M1) - 1) / 3) % M0 == r) = true := by
          have hxm3 : (x % M1) % 3 = 2 := by
            rw [Nat.mod_mod_of_dvd _ (pow3_dvd3_sec3 (by omega))]; exact hx_all.2.1
          have h2xm : (2 * (x % M1) - 1) % M1 = (2 * x - 1) % M1 := by
            have hx_pos : 1 ≤ x := by have := inUY_ge_Y hx_all.1; omega
            have hxm_pos : 1 ≤ x % M1 := by omega
            have hdiv := Nat.div_add_mod x M1
            have h21 : 2 * x - 1 = 2 * (M1 * (x / M1)) + (2 * (x % M1) - 1) := by omega
            rw [h21, show 2 * (M1 * (x / M1)) = M1 * (2 * (x / M1)) by ac_rfl,
                Nat.add_comm, Nat.add_mul_mod_self_left]
          have hq_mod : ((2 * (x % M1) - 1) / 3) % M0 = ((2 * x - 1) / 3) % M0 := by
            have hx_pos : 1 ≤ x := by have := inUY_ge_Y hx_all.1; omega
            have hxm_pos : 1 ≤ x % M1 := by omega
            have hM1_3 : M1 = 3 * M0 := by dsimp [M1, M0]; rw [Nat.pow_succ, Nat.mul_comm]
            have hdiv := Nat.div_add_mod x M1
            have h_eq : 2 * x - 1 = (2 * (x % M1) - 1) + 3 * (M0 * (2 * (x / M1))) := by
              have h2x : 2 * x = 2 * (x % M1) + 3 * (M0 * (2 * (x / M1))) := by
                calc 2 * x = 2 * (M1 * (x / M1) + x % M1) := by rw [Nat.div_add_mod]
                  _ = 2 * (3 * M0 * (x / M1)) + 2 * (x % M1) := by rw [hM1_3, Nat.mul_add]
                  _ = 2 * (x % M1) + 3 * (M0 * (2 * (x / M1))) := by rw [Nat.add_comm]; congr 1; ac_rfl
              omega
            have hq_eq : (2 * x - 1) / 3 = (2 * (x % M1) - 1) / 3 + M0 * (2 * (x / M1)) := by
              rw [h_eq, Nat.add_mul_div_left _ _ (by decide : 0 < 3)]
            rw [hq_eq, Nat.add_mul_mod_self_left]
          rw [hxm3, hq_mod, hx_all.2.2]
          simp only [beq_self_eq_true, Bool.and_self]
        have heq_map : (coprime3List M1).map (fun s => if s % 3 == 2 && ((2 * s - 1) / 3) % M0 == r then
              @ite _ (InUY Y a' x ∧ x % M1 = s) (Classical.propDecidable _) 1 0 else 0) =
            (coprime3List M1).map (fun s => if x % M1 == s then 1 else 0) := by
          apply List.map_inj_left.mpr; intro s _
          by_cases hxs : x % M1 = s
          · have hbs : (x % M1 == s) = true := beq_iff_eq.mpr hxs
            have hcond : (s % 3 == 2 && ((2 * s - 1) / 3) % M0 == r) = true := by rw [← hxs]; exact hx_cond
            simp only [hcond, ↓reduceIte, hbs]
            rw [ite_cls_pos ⟨hx_all.1, hxs⟩]
          · have hbs : (x % M1 == s) = false := beq_false_of_ne hxs
            simp only [hbs, Bool.false_eq_true, ↓reduceIte]
            by_cases hcond : (s % 3 == 2 && ((2 * s - 1) / 3) % M0 == r) = true
            · simp only [hcond, ↓reduceIte]
              rw [ite_cls_neg (fun h => hxs h.2)]
            · have hcf : (s % 3 == 2 && ((2 * s - 1) / 3) % M0 == r) = false := Bool.eq_false_iff.mpr hcond
              simp only [hcf, Bool.false_eq_true, ↓reduceIte]
        rw [heq_map, ite_cls_pos hx_all]
        exact list_sum_nodup_eq_single_sec3 (coprime3List M1) (x % M1) (fun _ => 1)
          (coprime3List_nodup_sec3 M1) hx_mem
      · simp only [hx_all, ↓reduceIte]
        have heq_map : (coprime3List M1).map (fun s =>
            if s % 3 == 2 && ((2 * s - 1) / 3) % M0 == r then
              @ite _ (InUY Y a' x ∧ x % M1 = s) (Classical.propDecidable _) 1 0 else 0) =
            (coprime3List M1).map (fun _ => 0) := by
          apply List.map_inj_left.mpr; intro s _
          by_cases hc : (s % 3 == 2 && ((2 * s - 1) / 3) % M0 == r) = true
          · have hc' : s % 3 = 2 ∧ ((2 * s - 1) / 3) % M0 = r := by
              simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc
            have hne : ¬ (InUY Y a' x ∧ x % M1 = s) := by
              rintro ⟨hx1, hxs⟩
              apply hx_all
              have hx3 : x % 3 = 2 := by
                rw [← hc'.1, ← hxs, Nat.mod_mod_of_dvd _ (pow3_dvd3_sec3 (by omega))]
              have hx_pos : 1 ≤ x := by have := inUY_ge_Y hx1; omega
              have hs_pos : 1 ≤ s := by
                by_cases h0s : s = 0
                · subst h0s; simp at hc'
                · omega
              have hq_mod : ((2 * x - 1) / 3) % M0 = ((2 * s - 1) / 3) % M0 := by
                have hM1_3 : M1 = 3 * M0 := by dsimp [M1, M0]; rw [Nat.pow_succ, Nat.mul_comm]
                have h_eq : 2 * x - 1 = (2 * s - 1) + 3 * (M0 * (2 * (x / M1))) := by
                  have h2x : 2 * x = 2 * s + 3 * (M0 * (2 * (x / M1))) := by
                    calc 2 * x = 2 * (M1 * (x / M1) + x % M1) := by rw [Nat.div_add_mod]
                      _ = 2 * (3 * M0 * (x / M1)) + 2 * s := by rw [hxs, hM1_3, Nat.mul_add]
                      _ = 2 * s + 3 * (M0 * (2 * (x / M1))) := by rw [Nat.add_comm]; congr 1; ac_rfl
                  omega
                have hq_eq : (2 * x - 1) / 3 = (2 * s - 1) / 3 + M0 * (2 * (x / M1)) := by
                  rw [h_eq, Nat.add_mul_div_left _ _ (by decide : 0 < 3)]
                rw [hq_eq, Nat.add_mul_mod_self_left]
              refine ⟨hx1, hx3, ?_⟩
              rw [hq_mod, hc'.2]
            simp only [hc, ↓reduceIte]
            rw [ite_cls_neg hne]
          · have hcf : (s % 3 == 2 && ((2 * s - 1) / 3) % M0 == r) = false := Bool.eq_false_iff.mpr hc
            simp only [hcf, Bool.false_eq_true, ↓reduceIte]
        rw [heq_map]
        exact list_sum_map_zero_sec3 _
    rw [countUpTo_eq_Ico_sum, list_sum_ite_eq_filter_sec3, hRHS_eq_oddSrc]
    symm
    exact list_sum_nat_map_bij_sec3 (f := fun s => (2 * s - 1) / 3) oddSrc oddDst hsrc_nd hdst_nd
      (fun s hs => by
        rw [List.mem_filter, mem_list_ico_sec3] at hs
        rw [List.mem_filter, mem_list_ico1_sec3]
        rcases hs with ⟨⟨hs1, hs2⟩, hdec⟩
        have hp : InUY Y a' s ∧ s % 3 = 2 ∧ ((2 * s - 1) / 3) % M0 = r :=
          @of_decide_eq_true _ (Classical.propDecidable _) hdec
        let m := (2 * s - 1) / 3
        have hm3 : 3 * m = 2 * s - 1 := by dsimp [m]; omega
        have hm_in : InUY Y a' m := inUY_odd_pre hp.1 (by omega) hp.2.1
        have hm_ne : m ≠ a' := inUY_not_eq_root_of_odd_pre ha_strict hp.1 hp.2.1
        dsimp only []
        exact ⟨⟨by omega, by omega⟩, @decide_eq_true _ (Classical.propDecidable _) ⟨⟨⟨hm_in, hp.2.2⟩, by omega⟩, hm_ne⟩⟩)
      (fun s₁ hs₁ s₂ hs₂ heq => by
        rw [List.mem_filter, mem_list_ico_sec3] at hs₁ hs₂
        have hp₁ := @of_decide_eq_true _ (Classical.propDecidable _) hs₁.2
        have hp₂ := @of_decide_eq_true _ (Classical.propDecidable _) hs₂.2
        have hs1_pos : 1 ≤ s₁ := by omega
        have hs2_pos : 1 ≤ s₂ := by omega
        have h3₁ : 3 * ((2 * s₁ - 1) / 3) = 2 * s₁ - 1 := by omega
        have h3₂ : 3 * ((2 * s₂ - 1) / 3) = 2 * s₂ - 1 := by omega
        dsimp only [] at heq
        omega)
      (fun m hm => by
        rw [List.mem_filter, mem_list_ico1_sec3] at hm
        rcases hm with ⟨⟨hm1, hm2⟩, hdec⟩
        have hp : ((InUY Y a' m ∧ m % M0 = r) ∧ m % 2 ≠ 0) ∧ m ≠ a' :=
          @of_decide_eq_true _ (Classical.propDecidable _) hdec
        let s := (3 * m + 1) / 2
        have hm_geY : Y ≤ m := inUY_ge_Y hp.1.1.1
        have hm_eq : m = 2 * (m / 2) + 1 := by omega
        have hTm : T m = s := by dsimp [s]; rw [hm_eq, T_odd]; omega
        have hs_in : InUY Y a' s := by
          refine ⟨fun t => ?_, ?_⟩
          · have h := hp.1.1.1.1 (t + 1)
            simp only [iterT, hTm] at h; exact h
          · obtain ⟨t, ht⟩ := hp.1.1.1.2
            cases t with
            | zero => simp only [iterT] at ht; exfalso; exact hp.2 ht
            | succ t => simp only [iterT, hTm] at ht; exact ⟨t, ht⟩
        refine ⟨s, ?_, by dsimp only []; dsimp [s]; omega⟩
        rw [List.mem_filter, mem_list_ico_sec3]
        have hms : (2 * s - 1) / 3 = m := by dsimp [s]; omega
        exact ⟨⟨by dsimp [s]; omega, by dsimp [s]; omega⟩,
          @decide_eq_true _ (Classical.propDecidable _) ⟨hs_in, by dsimp [s]; omega, by rw [hms]; exact hp.1.1.2⟩⟩)
      (fun _ => 1)
  rw [hsplit1, hsplit2, hroot_eq, heven_eq, hodd_eq, hsum_add]
  dsimp only [M0, M1, inv2r]
  omega

/-- **`S17-KL-Thm2.2` (Exact difference cancellation on `Π_r(X_2) - Π_r(X_1)`)**:
    For `a' ≤ X₁ ≤ X₂`, both `1_{a' % 3^K = r}` and `-π_s(⌊3Y/2⌋)` cancel identically. -/
theorem piUY_delta_cancel (Y a' K r X₁ X₂ : Nat)
    (hK : 1 ≤ K) (hY : 3 ≤ Y) (haY : Y ≤ a') (ha_odd : a' % 2 = 1) (ha3 : a' % 3 ≠ 0)
    (ha_strict : SigmaInfStrict a') (ha_nb : NeverBelowY Y a')
    (hr : r ∈ coprime3List (3 ^ K)) (haX1 : a' ≤ X₁) (hX12 : X₁ ≤ X₂) :
    let M0 := 3 ^ K
    let M1 := 3 ^ (K + 1)
    let inv2r := if r % 2 = 0 then r / 2 else (r + M0) / 2
    PiClass Y a' K r X₂ - PiClass Y a' K r X₁ =
      (PiClass Y a' K inv2r (X₂ / 2) - PiClass Y a' K inv2r (X₁ / 2)) +
      ((coprime3List M1).map (fun s =>
        if s % 3 == 2 && ((2 * s - 1) / 3) % M0 == r then
          piClass Y a' K s ((3 * X₂ + 1) / 2) - piClass Y a' K s ((3 * X₁ + 1) / 2) else 0)).sum := by
  dsimp only
  let M0 := 3 ^ K
  let M1 := 3 ^ (K + 1)
  let inv2r := if r % 2 = 0 then r / 2 else (r + M0) / 2
  have hrec1 := PiClass_recurrence Y a' K r X₁ hK hY haY ha_odd ha3 ha_strict ha_nb hr (by omega)
  have hrec2 := PiClass_recurrence Y a' K r X₂ hK hY haY ha_odd ha3 ha_strict ha_nb hr (by omega)
  dsimp only at hrec1 hrec2
  have h1_ind : (if a' ≤ X₁ ∧ a' % M0 = r then 1 else 0) = if a' % M0 = r then 1 else 0 := by
    by_cases h : a' % M0 = r <;> simp [haX1, h]
  have h2_ind : (if a' ≤ X₂ ∧ a' % M0 = r then 1 else 0) = if a' % M0 = r then 1 else 0 := by
    have haX2 : a' ≤ X₂ := by omega
    by_cases h : a' % M0 = r <;> simp [haX2, h]
  rw [h1_ind] at hrec1
  rw [h2_ind] at hrec2
  dsimp only [M0, M1, inv2r] at hrec1 hrec2 ⊢
  have hPi_le : PiClass Y a' K r X₁ ≤ PiClass Y a' K r X₂ := PiClass_mono Y a' K r hX12
  have hPi2_le : PiClass Y a' K (if r % 2 = 0 then r / 2 else (r + 3 ^ K) / 2) (X₁ / 2) ≤
      PiClass Y a' K (if r % 2 = 0 then r / 2 else (r + 3 ^ K) / 2) (X₂ / 2) :=
    PiClass_mono Y a' K _ (by omega)
  have hsum_split :
      ((coprime3List (3 ^ (K + 1))).map (fun s =>
        if s % 3 == 2 && ((2 * s - 1) / 3) % 3 ^ K == r then piClass Y a' K s ((3 * X₂ + 1) / 2) else 0)).sum =
      ((coprime3List (3 ^ (K + 1))).map (fun s =>
        if s % 3 == 2 && ((2 * s - 1) / 3) % 3 ^ K == r then piClass Y a' K s ((3 * X₁ + 1) / 2) else 0)).sum +
      ((coprime3List (3 ^ (K + 1))).map (fun s =>
        if s % 3 == 2 && ((2 * s - 1) / 3) % 3 ^ K == r then
          piClass Y a' K s ((3 * X₂ + 1) / 2) - piClass Y a' K s ((3 * X₁ + 1) / 2) else 0)).sum := by
    rw [← list_sum_nat_map_add_sec3]
    congr 1; apply List.map_inj_left.mpr; intro s _
    split
    · have := piClass_mono Y a' K s (by omega : (3 * X₁ + 1) / 2 ≤ (3 * X₂ + 1) / 2); omega
    · rfl
  rw [hsum_split] at hrec2
  omega

private theorem sum_coprime3_mul2_nat_sec3 (k : Nat) (hk : 1 ≤ k) (g : Nat → Nat) :
    ((coprime3List (3 ^ k)).map (fun x => g ((2 * x) % 3 ^ k))).sum =
      ((coprime3List (3 ^ k)).map g).sum := by
  let M := 3 ^ k
  have hM_odd : M % 2 = 1 := pow3_odd_sec3 k
  have hM_dvd3 : 3 ∣ M := pow3_dvd3_sec3 hk
  have hM_pos : 0 < M := Nat.pow_pos (by decide)
  apply list_sum_nat_map_bij_sec3 (coprime3List M) (coprime3List M)
    (coprime3List_nodup_sec3 M) (coprime3List_nodup_sec3 M)
  · intro x hx
    rw [mem_coprime3List_sec3] at hx ⊢
    refine ⟨Nat.mod_lt _ hM_pos, ?_⟩
    rw [Nat.mod_mod_of_dvd _ hM_dvd3]; omega
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [mem_coprime3List_sec3] at hx₁ hx₂
    have hdvd_diff : ∀ a b : Nat, a < M → b < M → a ≤ b → (2 * a) % M = (2 * b) % M → a = b := by
      intro a b ha hb hab hmod
      have hdiv_a := Nat.div_add_mod (2 * a) M
      have hdiv_b := Nat.div_add_mod (2 * b) M
      have hsub_le : 2 * a / M ≤ 2 * b / M := by
        apply Classical.byContradiction; intro hlt
        have h1 : 2 * b / M + 1 ≤ 2 * a / M := by omega
        have h2 : M * (2 * b / M + 1) ≤ M * (2 * a / M) := Nat.mul_le_mul_left M h1
        have hm1 := Nat.mod_lt (2 * b) hM_pos
        rw [Nat.mul_add, Nat.mul_one] at h2; omega
      let q := 2 * b / M - 2 * a / M
      let A := M * (2 * a / M)
      let B := M * (2 * b / M)
      have hA : A + (2 * a) % M = 2 * a := hdiv_a
      have hB : B + (2 * b) % M = 2 * b := hdiv_b
      have hAle : A ≤ B := Nat.mul_le_mul_left M hsub_le
      have hAB : B - A = M * q := by dsimp [A, B, q]; rw [Nat.mul_sub_left_distrib]
      have hq_eq : 2 * (b - a) = M * q := by omega
      have hq_even : q % 2 = 0 := by
        have h1 : (M * q) % 2 = 0 := by rw [← hq_eq]; omega
        have h2 := Nat.mul_mod M q 2
        rw [hM_odd] at h2; omega
      have hq_lt2 : q < 2 := by
        have h1 : q * M < 2 * M := by rw [Nat.mul_comm, ← hq_eq]; omega
        exact Nat.lt_of_mul_lt_mul_right h1
      have hq0 : q = 0 := by omega
      rw [hq0, Nat.mul_zero] at hq_eq; omega
    by_cases hle : x₁ ≤ x₂
    · exact hdvd_diff x₁ x₂ hx₁.1 hx₂.1 hle heq
    · exact (hdvd_diff x₂ x₁ hx₂.1 hx₁.1 (by omega) heq.symm).symm
  · intro y hy
    rw [mem_coprime3List_sec3] at hy
    let x := if y % 2 = 0 then y / 2 else (y + M) / 2
    refine ⟨x, ?_, ?_⟩
    · rw [mem_coprime3List_sec3]
      have hx_lt : x < M := by dsimp [x]; split <;> omega
      have h2x_modM : (2 * x) % M = y := by
        dsimp [x]
        by_cases hy2 : y % 2 = 0
        · simp only [hy2, ↓reduceIte]; have : 2 * (y / 2) = y := by omega
          rw [this, Nat.mod_eq_of_lt hy.1]
        · simp only [hy2, ↓reduceIte]; have h2x : 2 * ((y + M) / 2) = y + M := by omega
          rw [h2x, Nat.add_mod_right, Nat.mod_eq_of_lt hy.1]
      have hx3 : x % 3 ≠ 0 := by
        intro hx0
        have h1 : (2 * x) % 3 = 0 := by omega
        have h2 := Nat.mod_mod_of_dvd (2 * x) hM_dvd3
        rw [h2x_modM] at h2; omega
      exact ⟨hx_lt, hx3⟩
    · dsimp [x]
      by_cases hy2 : y % 2 = 0
      · simp only [hy2, ↓reduceIte]; have : 2 * (y / 2) = y := by omega
        rw [this, Nat.mod_eq_of_lt hy.1]
      · simp only [hy2, ↓reduceIte]; have h2x : 2 * ((y + M) / 2) = y + M := by omega
        rw [h2x, Nat.add_mod_right, Nat.mod_eq_of_lt hy.1]

/-- Pointwise scale inequality for KL potential `S_α(u)` at `u ≥ a'`. -/
private theorem kl_pointwise_scale_ineq (Y a' K : Nat)
    (hK : 1 ≤ K) (hY : 3 ≤ Y) (haY : Y ≤ a') (ha_odd : a' % 2 = 1) (ha3 : a' % 3 ≠ 0)
    (ha_strict : SigmaInfStrict a') (ha_nb : NeverBelowY Y a')
    (mu nu : Nat → Nat) (hmu3 : ∀ r : Nat, r % 3 = 0 → mu r = 0) (u : Nat) (hu : a' ≤ u) :
    let M0 := 3 ^ K
    let M1 := 3 ^ (K + 1)
    let alpha : Nat → Nat := fun j => mu (j % M0) + nu j
    let betaW : Nat → Nat := fun j => if j % 3 = 2 then mu (((2 * j - 1) / 3) % M0) else 0
    ((coprime3List M1).map (fun j => alpha ((2 * j) % M1) * piClass Y a' K j (u / 2))).sum +
    ((coprime3List M1).map (fun j => betaW j * piClass Y a' K j ((3 * u) / 2))).sum ≤
      ((coprime3List M1).map (fun j => alpha j * piClass Y a' K j u)).sum +
      ((coprime3List M1).map (fun j => betaW j * piClass Y a' K j ((3 * Y) / 2))).sum := by
  dsimp only
  let M0 := 3 ^ K
  let M1 := 3 ^ (K + 1)
  let alpha : Nat → Nat := fun j => mu (j % M0) + nu j
  let betaW : Nat → Nat := fun j => if j % 3 = 2 then mu (((2 * j - 1) / 3) % M0) else 0
  have hdvd01 : M0 ∣ M1 := ⟨3, by dsimp [M0, M1]; rw [Nat.pow_succ]⟩
  have hS_split : ∀ X : Nat,
      ((coprime3List M1).map (fun j => alpha j * piClass Y a' K j X)).sum =
      ((coprime3List M0).map (fun r => mu r * PiClass Y a' K r X)).sum +
      ((coprime3List M1).map (fun j => nu j * piClass Y a' K j X)).sum := by
    intro X
    have h1 : (coprime3List M1).map (fun j => alpha j * piClass Y a' K j X) =
        (coprime3List M1).map (fun j =>
          mu (j % M0) * piClass Y a' K j X + nu j * piClass Y a' K j X) := by
      apply List.map_inj_left.mpr; intro j _; dsimp [alpha]; rw [Nat.add_mul]
    rw [h1, list_sum_nat_map_add_sec3]
    congr 1
    have h2 : ((coprime3List M0).map (fun r => mu r * PiClass Y a' K r X)).sum =
        ((coprime3List M0).map (fun r => ((coprime3List M1).map (fun j =>
          if j % M0 == r then mu r * piClass Y a' K j X else 0)).sum)).sum := by
      congr 1; apply List.map_inj_left.mpr; intro r hr
      rw [PiClass_sum_piClass_mod Y a' K r X hK hr, ← list_sum_nat_map_mul_left_sec3]
      congr 1; apply List.map_inj_left.mpr; intro j _
      split <;> simp
    rw [h2]
    rw [list_sum_swap_sec3 (coprime3List M0) (coprime3List M1)
      (fun r j => if j % M0 == r then mu r * piClass Y a' K j X else 0)]
    congr 1; apply List.map_inj_left.mpr; intro j hj
    rw [mem_coprime3List_sec3] at hj
    have hj_mem : j % M0 ∈ coprime3List M0 := by
      rw [mem_coprime3List_sec3]
      refine ⟨Nat.mod_lt _ (Nat.pow_pos (by decide)), ?_⟩
      rw [Nat.mod_mod_of_dvd _ (pow3_dvd3_sec3 hK)]; exact hj.2
    have huniq : (rs : List Nat) → rs.Nodup → j % M0 ∈ rs →
        (rs.map (fun r => if j % M0 == r then mu r * piClass Y a' K j X else 0)).sum =
        mu (j % M0) * piClass Y a' K j X := by
      intro rs hnd hmem
      exact list_sum_nodup_eq_single_sec3 rs (j % M0) (fun r => mu r * piClass Y a' K j X) hnd hmem
    exact (huniq (coprime3List M0) (coprime3List_nodup_sec3 M0) hj_mem).symm
  have hRHS_eq : ((coprime3List M1).map (fun j => alpha ((2 * j) % M1) * piClass Y a' K j (u / 2))).sum =
      ((coprime3List M0).map (fun r => mu ((2 * r) % M0) * PiClass Y a' K r (u / 2))).sum +
      ((coprime3List M1).map (fun j => nu ((2 * j) % M1) * piClass Y a' K j (u / 2))).sum := by
    have h1 : (coprime3List M1).map (fun j => alpha ((2 * j) % M1) * piClass Y a' K j (u / 2)) =
        (coprime3List M1).map (fun j =>
          mu ((2 * (j % M0)) % M0) * piClass Y a' K j (u / 2) + nu ((2 * j) % M1) * piClass Y a' K j (u / 2)) := by
      apply List.map_inj_left.mpr; intro j _
      dsimp [alpha]
      have hmod1 : ((2 * j) % M1) % M0 = (2 * j) % M0 := Nat.mod_mod_of_dvd _ hdvd01
      have hmod2 : (2 * j) % M0 = (2 * (j % M0)) % M0 := by
        rw [Nat.mul_mod 2 j M0, Nat.mul_mod 2 (j % M0) M0, Nat.mod_mod]
      rw [hmod1, hmod2, Nat.add_mul]
    rw [h1, list_sum_nat_map_add_sec3]
    congr 1
    have h2 : ((coprime3List M0).map (fun r => mu ((2 * r) % M0) * PiClass Y a' K r (u / 2))).sum =
        ((coprime3List M0).map (fun r => ((coprime3List M1).map (fun j =>
          if j % M0 == r then mu ((2 * r) % M0) * piClass Y a' K j (u / 2) else 0)).sum)).sum := by
      congr 1; apply List.map_inj_left.mpr; intro r hr
      rw [PiClass_sum_piClass_mod Y a' K r (u / 2) hK hr, ← list_sum_nat_map_mul_left_sec3]
      congr 1; apply List.map_inj_left.mpr; intro j _; split <;> simp
    rw [h2]
    rw [list_sum_swap_sec3 (coprime3List M0) (coprime3List M1)
      (fun r j => if j % M0 == r then mu ((2 * r) % M0) * piClass Y a' K j (u / 2) else 0)]
    congr 1; apply List.map_inj_left.mpr; intro j hj
    rw [mem_coprime3List_sec3] at hj
    have hj_mem : j % M0 ∈ coprime3List M0 := by
      rw [mem_coprime3List_sec3]
      refine ⟨Nat.mod_lt _ (Nat.pow_pos (by decide)), ?_⟩
      rw [Nat.mod_mod_of_dvd _ (pow3_dvd3_sec3 hK)]; exact hj.2
    exact (list_sum_nodup_eq_single_sec3 (coprime3List M0) (j % M0)
      (fun r => mu ((2 * r) % M0) * piClass Y a' K j (u / 2))
      (coprime3List_nodup_sec3 M0) hj_mem).symm
  -- Nu inequality: `∑ nu(2j) pi_j(u/2) ≤ ∑ nu(j) pi_j(u)`
  have hnu_le : ((coprime3List M1).map (fun j => nu ((2 * j) % M1) * piClass Y a' K j (u / 2))).sum ≤
      ((coprime3List M1).map (fun j => nu j * piClass Y a' K j u)).sum := by
    have h1 : ((coprime3List M1).map (fun j => nu ((2 * j) % M1) * piClass Y a' K j (u / 2))).sum ≤
        ((coprime3List M1).map (fun j => nu ((2 * j) % M1) * piClass Y a' K ((2 * j) % M1) u)).sum := by
      apply list_sum_nat_le_of_pointwise_sec3
      intro j _
      exact Nat.mul_le_mul_left _ (piClass_half_le Y a' K j u)
    have h2 : ((coprime3List M1).map (fun j => nu ((2 * j) % M1) * piClass Y a' K ((2 * j) % M1) u)).sum =
        ((coprime3List M1).map (fun j => nu j * piClass Y a' K j u)).sum :=
      sum_coprime3_mul2_nat_sec3 (K + 1) (by omega) (fun j => nu j * piClass Y a' K j u)
    omega
  -- Mu equality via `PiClass_recurrence`
  have hmu_rec :
      ((coprime3List M0).map (fun r => mu r * PiClass Y a' K r u)).sum +
      ((coprime3List M1).map (fun j => betaW j * piClass Y a' K j ((3 * Y) / 2))).sum ≥
      ((coprime3List M0).map (fun r => mu ((2 * r) % M0) * PiClass Y a' K r (u / 2))).sum +
      ((coprime3List M1).map (fun j => betaW j * piClass Y a' K j ((3 * u + 1) / 2))).sum := by
    have hper_r : ∀ r ∈ coprime3List M0,
        mu r * PiClass Y a' K r u +
        mu r * ((coprime3List M1).map (fun s =>
          if s % 3 == 2 && ((2 * s - 1) / 3) % M0 == r then piClass Y a' K s ((3 * Y) / 2) else 0)).sum =
        mu r * (if a' ≤ u ∧ a' % M0 = r then 1 else 0) +
        mu r * PiClass Y a' K (if r % 2 = 0 then r / 2 else (r + M0) / 2) (u / 2) +
        mu r * ((coprime3List M1).map (fun s =>
          if s % 3 == 2 && ((2 * s - 1) / 3) % M0 == r then piClass Y a' K s ((3 * u + 1) / 2) else 0)).sum := by
      intro r hr
      have hrec := PiClass_recurrence Y a' K r u hK hY haY ha_odd ha3 ha_strict ha_nb hr (by omega)
      dsimp only at hrec
      have hm := congrArg (mu r * ·) hrec
      simp only [Nat.mul_add] at hm
      exact hm
    have hsum_r : ((coprime3List M0).map (fun r => mu r * PiClass Y a' K r u)).sum +
        ((coprime3List M0).map (fun r => mu r * ((coprime3List M1).map (fun s =>
          if s % 3 == 2 && ((2 * s - 1) / 3) % M0 == r then piClass Y a' K s ((3 * Y) / 2) else 0)).sum)).sum =
        ((coprime3List M0).map (fun r => mu r * (if a' ≤ u ∧ a' % M0 = r then 1 else 0))).sum +
        ((coprime3List M0).map (fun r => mu r * PiClass Y a' K (if r % 2 = 0 then r / 2 else (r + M0) / 2) (u / 2))).sum +
        ((coprime3List M0).map (fun r => mu r * ((coprime3List M1).map (fun s =>
          if s % 3 == 2 && ((2 * s - 1) / 3) % M0 == r then piClass Y a' K s ((3 * u + 1) / 2) else 0)).sum)).sum := by
      rw [← list_sum_nat_map_add_sec3, ← list_sum_nat_map_add_sec3, ← list_sum_nat_map_add_sec3]
      congr 1; apply List.map_inj_left.mpr; exact hper_r
    -- Re-index `inv2` in `mu r * PiClass inv2r`
    have hinv_sum :
        ((coprime3List M0).map (fun r => mu r * PiClass Y a' K (if r % 2 = 0 then r / 2 else (r + M0) / 2) (u / 2))).sum =
        ((coprime3List M0).map (fun r => mu ((2 * r) % M0) * PiClass Y a' K r (u / 2))).sum := by
      have hM0_pos : 0 < M0 := Nat.pow_pos (by decide)
      symm
      let g : Nat → Nat := fun r => mu r * PiClass Y a' K (if r % 2 = 0 then r / 2 else (r + M0) / 2) (u / 2)
      have heq_map : (coprime3List M0).map (fun r => mu ((2 * r) % M0) * PiClass Y a' K r (u / 2)) =
          (coprime3List M0).map (fun r => g ((2 * r) % M0)) := by
        apply List.map_inj_left.mpr; intro r hr
        rw [mem_coprime3List_sec3] at hr
        dsimp [g]
        congr 2
        have hinv := (mul2_inv2_mod_pow3_iff K ((2 * r) % M0) r (Nat.mod_lt _ hM0_pos)).mp rfl
        rw [Nat.mod_eq_of_lt hr.1] at hinv
        exact hinv
      rw [heq_map]
      exact sum_coprime3_mul2_nat_sec3 K hK g
    -- Re-index `s` in `betaW` sums
    have hbeta_sum : ∀ X' : Nat,
        ((coprime3List M0).map (fun r => mu r * ((coprime3List M1).map (fun s =>
          if s % 3 == 2 && ((2 * s - 1) / 3) % M0 == r then piClass Y a' K s X' else 0)).sum)).sum =
        ((coprime3List M1).map (fun s => betaW s * piClass Y a' K s X')).sum := by
      intro X'
      have h1 : (coprime3List M0).map (fun r => mu r * ((coprime3List M1).map (fun s =>
          if s % 3 == 2 && ((2 * s - 1) / 3) % M0 == r then piClass Y a' K s X' else 0)).sum) =
          (coprime3List M0).map (fun r => ((coprime3List M1).map (fun s =>
            if s % 3 == 2 && ((2 * s - 1) / 3) % M0 == r then mu r * piClass Y a' K s X' else 0)).sum) := by
        apply List.map_inj_left.mpr; intro r _
        rw [← list_sum_nat_map_mul_left_sec3]
        congr 1; apply List.map_inj_left.mpr; intro s _
        by_cases hc : (s % 3 == 2 && ((2 * s - 1) / 3) % M0 == r) = true
        · simp only [hc, ↓reduceIte]
        · have hcf : (s % 3 == 2 && ((2 * s - 1) / 3) % M0 == r) = false := Bool.eq_false_iff.mpr hc
          simp only [hcf, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero]
      rw [h1]
      rw [list_sum_swap_sec3 (coprime3List M0) (coprime3List M1)
        (fun r s => if s % 3 == 2 && ((2 * s - 1) / 3) % M0 == r then mu r * piClass Y a' K s X' else 0)]
      congr 1; apply List.map_inj_left.mpr; intro s _
      dsimp [betaW]
      by_cases hs3 : s % 3 = 2
      · have hs3b : (s % 3 == 2) = true := beq_iff_eq.mpr hs3
        let p := ((2 * s - 1) / 3) % M0
        have heq_s : (coprime3List M0).map (fun r =>
            if s % 3 == 2 && ((2 * s - 1) / 3) % M0 == r then mu r * piClass Y a' K s X' else 0) =
            (coprime3List M0).map (fun r => if p == r then mu r * piClass Y a' K s X' else 0) := by
          apply List.map_inj_left.mpr; intro r _
          simp only [hs3b, Bool.true_and]
        rw [heq_s]
        simp only [hs3, ↓reduceIte]
        by_cases hp3 : p % 3 = 0
        · rw [hmu3 p hp3, Nat.zero_mul]
          exact list_sum_all_ne_zero_sec3 (coprime3List M0) p (fun r => mu r * piClass Y a' K s X')
            (fun r hr he => ((mem_coprime3List_sec3 M0 r).mp hr).2 (by rw [← he]; exact hp3))
        · have hp_mem : p ∈ coprime3List M0 :=
            (mem_coprime3List_sec3 M0 p).mpr ⟨Nat.mod_lt _ (Nat.pow_pos (by decide)), hp3⟩
          exact list_sum_nodup_eq_single_sec3 (coprime3List M0) p
            (fun r => mu r * piClass Y a' K s X') (coprime3List_nodup_sec3 M0) hp_mem
      · have hs3b : (s % 3 == 2) = false := beq_false_of_ne hs3
        simp only [hs3, ↓reduceIte]
        have h0_map : (coprime3List M0).map (fun r =>
            if s % 3 == 2 && ((2 * s - 1) / 3) % M0 == r then mu r * piClass Y a' K s X' else 0) =
            (coprime3List M0).map (fun _ => 0) := by
          apply List.map_inj_left.mpr; intro r _
          simp only [hs3b, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [h0_map, list_sum_map_zero_sec3, Nat.zero_mul]
    rw [hbeta_sum ((3 * Y) / 2), hbeta_sum ((3 * u + 1) / 2), hinv_sum] at hsum_r
    dsimp only [M0, M1, betaW] at hsum_r ⊢
    omega
  have hbeta_mono : ((coprime3List M1).map (fun j => betaW j * piClass Y a' K j ((3 * u) / 2))).sum ≤
      ((coprime3List M1).map (fun j => betaW j * piClass Y a' K j ((3 * u + 1) / 2))).sum := by
    apply list_sum_nat_le_of_pointwise_sec3
    intro j _
    exact Nat.mul_le_mul_left _ (piClass_mono Y a' K j (floor_three_halves_shift u).1)
  rw [hS_split u, hRHS_eq]
  dsimp only [M0, M1, betaW] at hmu_rec hnu_le hbeta_mono ⊢
  omega

private theorem telescoping_diff_sum (F : Nat → Nat) (hF : ∀ u : Nat, F (u + 1) ≤ F u) (a : Nat) :
    ∀ n : Nat, ((List.range n).map (fun i => F (a + i) - F (a + i + 1))).sum = F a - F (a + n) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, list_sum_nat_append_sec3]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, ih]
    have hdec1 : F (a + n + 1) ≤ F (a + n) := hF (a + n)
    have hdec2 : ∀ m : Nat, F (a + m) ≤ F a := by
      intro m; induction m with
      | zero => simp
      | succ m ihm => exact Nat.le_trans (hF (a + m)) ihm
    have hle := hdec2 n
    rw [show a + (n + 1) = a + n + 1 by omega]
    omega

private theorem list_range_split_sum (g : Nat → Nat) (a m n : Nat) :
    ((List.range (m + n)).map (fun i => g (a + i))).sum =
      ((List.range m).map (fun i => g (a + i))).sum +
      ((List.range n).map (fun i => g (a + m + i))).sum := by
  rw [List.range_add, List.map_append, list_sum_nat_append_sec3, List.map_map]
  dsimp only [Function.comp_def]
  congr 1; congr 1; apply List.map_inj_left.mpr; intro i _
  rw [show a + (m + i) = a + m + i by omega]

private theorem list_range_pair_sum (g : Nat → Nat) (a : Nat) :
    ∀ m : Nat, ((List.range (2 * m)).map (fun i => g (2 * a + i))).sum =
      ((List.range m).map (fun k => g (2 * (a + k)) + g (2 * (a + k) + 1))).sum := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, List.range_add, List.map_append,
      list_sum_nat_append_sec3, ih]
    conv => rhs; rw [List.range_succ, List.map_append, list_sum_nat_append_sec3]
    rw [show List.range 2 = [0, 1] from rfl]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [show 2 * a + 2 * m = 2 * (a + m) by omega,
        show 2 * a + (2 * m + 1) = 2 * (a + m) + 1 by omega]

private theorem list_range_triple_sum (g : Nat → Nat) (a : Nat) :
    ∀ m : Nat, ((List.range (3 * m)).map (fun i => g (3 * a + i))).sum =
      ((List.range m).map (fun k => g (3 * (a + k)) + g (3 * (a + k) + 1) + g (3 * (a + k) + 2))).sum := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 3 * (m + 1) = 3 * m + 3 by omega, List.range_add, List.map_append,
      list_sum_nat_append_sec3, ih]
    conv => rhs; rw [List.range_succ, List.map_append, list_sum_nat_append_sec3]
    rw [show List.range 3 = [0, 1, 2] from rfl]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [show 3 * a + 3 * m = 3 * (a + m) by omega,
        show 3 * a + (3 * m + 1) = 3 * (a + m) + 1 by omega,
        show 3 * a + (3 * m + 2) = 3 * (a + m) + 2 by omega]
    omega

private theorem list_sum_swap_range (n : Nat) (js : List Nat) (f : Nat → Nat → Nat) :
    ((List.range n).map (fun i => (js.map (fun j => f i j)).sum)).sum =
      (js.map (fun j => ((List.range n).map (fun i => f i j)).sum)).sum := by
  induction js with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    clear list_sum_swap_range
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, list_sum_nat_append_sec3]; simp [ih]
  | cons j js ih =>
    simp only [List.map_cons, List.sum_cons, ← ih, ← list_sum_nat_map_add_sec3]

private theorem list_mem_le_sum_sec3 {α : Type} (xs : List α) (f : α → Nat) {x : α} (hx : x ∈ xs) :
    f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · omega
    · have := ih hmem; omega

/-- **`S17-KL-Thm2.2` (Exact Integer-Cleared Discrete Telescoping Inequality over `[9*k0, 3*KEnd - 1]`)**. -/
theorem kl_discrete_telescoping_ineq (Y a' K k0 KEnd prec a2Lo a32Lo D : Nat)
    (hK : 1 ≤ K) (hY : 3 ≤ Y) (haY : Y ≤ a') (ha_odd : a' % 2 = 1) (ha3 : a' % 3 ≠ 0)
    (ha_strict : SigmaInfStrict a') (ha_nb : NeverBelowY Y a')
    (hk0 : a' ≤ 6 * k0) (hKEnd : 3 * k0 ≤ KEnd)
    (mu nu : Nat → Nat) (hmu3 : ∀ r : Nat, r % 3 = 0 → mu r = 0)
    (hdual : ∀ j ∈ coprime3List (3 ^ (K + 1)),
      prec * (mu (j % 3 ^ K) + nu j) + prec * D ≤
        a2Lo * (mu ((2 * j) % 3 ^ K) + nu ((2 * j) % 3 ^ (K + 1))) +
        (if j % 3 = 2 then a32Lo * mu (((2 * j - 1) / 3) % 3 ^ K) else 0))
    (F : Nat → Nat) (hF_dec : ∀ u : Nat, F (u + 1) ≤ F u)
    (h2_scale : ∀ v : Nat, 3 * k0 ≤ v → v < 3 * KEnd →
      a2Lo * (F v - F (v + 1)) ≤ prec * (F (2 * v) - F (2 * v + 2)))
    (h32_scale : ∀ k : Nat, 3 * k0 ≤ k → k < 3 * KEnd →
      a32Lo * (F (3 * k) - F (3 * k + 3)) ≤ prec * (F (2 * k) - F (2 * k + 2))) :
    let M0 := 3 ^ K
    let M1 := 3 ^ (K + 1)
    let cAlpha := ((coprime3List M1).map (fun j => mu (j % M0) + nu j)).sum
    let cBeta := ((coprime3List M1).map (fun j => if j % 3 = 2 then mu (((2 * j - 1) / 3) % M0) else 0)).sum
    let bBot := ((coprime3List M1).map (fun j =>
      (if j % 3 = 2 then mu (((2 * j - 1) / 3) % M0) else 0) * piClass Y a' K j ((3 * Y) / 2))).sum
    prec * D * ((List.range (3 * KEnd - 9 * k0)).map (fun i =>
      (F (9 * k0 + i) - F (9 * k0 + i + 1)) * PiCoprime3 Y a' (9 * k0 + i))).sum ≤
    prec * cAlpha * F (3 * KEnd) * PiCoprime3 Y a' (6 * KEnd) +
    (prec * cAlpha * PiCoprime3 Y a' (9 * k0) + prec * bBot + a32Lo * cBeta) * F (6 * k0) := by
  dsimp only
  let M0 := 3 ^ K
  let M1 := 3 ^ (K + 1)
  let alpha : Nat → Nat := fun j => mu (j % M0) + nu j
  let betaW : Nat → Nat := fun j => if j % 3 = 2 then mu (((2 * j - 1) / 3) % M0) else 0
  let cAlpha := ((coprime3List M1).map alpha).sum
  let cBeta := ((coprime3List M1).map betaW).sum
  let bBot := ((coprime3List M1).map (fun j => betaW j * piClass Y a' K j ((3 * Y) / 2))).sum
  let S_alpha : Nat → Nat := fun u => ((coprime3List M1).map (fun j => alpha j * piClass Y a' K j u)).sum
  let R2 : Nat → Nat := fun u => ((coprime3List M1).map (fun j => alpha ((2 * j) % M1) * piClass Y a' K j u)).sum
  let R32 : Nat → Nat := fun u => ((coprime3List M1).map (fun j => betaW j * piClass Y a' K j u)).sum
  let w : Nat → Nat := fun u => F u - F (u + 1)
  have hF_le : ∀ a b : Nat, a ≤ b → F b ≤ F a := by
    intro a b hab
    have : b = a + (b - a) := by omega
    rw [this]; clear this hab
    induction (b - a) with
    | zero => simp
    | succ d ih => rw [Nat.add_succ]; exact Nat.le_trans (hF_dec _) ih
  have hS_le_cop : ∀ u X : Nat, u ≤ X → S_alpha u ≤ cAlpha * PiCoprime3 Y a' X := by
    intro u X huX
    have h1 : S_alpha u ≤ ((coprime3List M1).map (fun j => alpha j * PiCoprime3 Y a' X)).sum := by
      apply list_sum_nat_le_of_pointwise_sec3; intro j hj
      have hpi : piClass Y a' K j u ≤ PiCoprime3 Y a' X := by
        have hsum := (countUpTo_sum_coprime3_split Y a' K X hK).1
        have hm := list_mem_le_sum_sec3 (coprime3List M1) (fun j => piClass Y a' K j X) hj
        rw [hsum] at hm
        exact Nat.le_trans (piClass_mono Y a' K j huX) hm
      exact Nat.mul_le_mul_left _ hpi
    rw [list_sum_nat_map_mul_right_sec3] at h1
    exact h1
  -- Step 1: Sum pointwise scale inequality over `u ∈ [6*k0, 6*KEnd - 1]`
  have hsum_pt :
      ((List.range (6 * KEnd - 6 * k0)).map (fun i => w (6 * k0 + i) * R2 ((6 * k0 + i) / 2))).sum +
      ((List.range (6 * KEnd - 6 * k0)).map (fun i => w (6 * k0 + i) * R32 ((3 * (6 * k0 + i)) / 2))).sum ≤
      ((List.range (6 * KEnd - 6 * k0)).map (fun i => w (6 * k0 + i) * S_alpha (6 * k0 + i))).sum +
      ((List.range (6 * KEnd - 6 * k0)).map (fun i => w (6 * k0 + i) * bBot)).sum := by
    rw [← list_sum_nat_map_add_sec3, ← list_sum_nat_map_add_sec3]
    apply list_sum_nat_le_of_pointwise_sec3
    intro i _
    rw [← Nat.mul_add, ← Nat.mul_add]
    apply Nat.mul_le_mul_left
    exact kl_pointwise_scale_ineq Y a' K hK hY haY ha_odd ha3 ha_strict ha_nb mu nu hmu3 (6 * k0 + i) (by omega)
  have hsum_pt_prec :
      prec * ((List.range (6 * KEnd - 6 * k0)).map (fun i => w (6 * k0 + i) * R2 ((6 * k0 + i) / 2))).sum +
      prec * ((List.range (6 * KEnd - 6 * k0)).map (fun i => w (6 * k0 + i) * R32 ((3 * (6 * k0 + i)) / 2))).sum ≤
      prec * ((List.range (6 * KEnd - 6 * k0)).map (fun i => w (6 * k0 + i) * S_alpha (6 * k0 + i))).sum +
      prec * bBot * F (6 * k0) := by
    have hb : ((List.range (6 * KEnd - 6 * k0)).map (fun i => w (6 * k0 + i) * bBot)).sum ≤ bBot * F (6 * k0) := by
      rw [list_sum_nat_map_mul_right_sec3, telescoping_diff_sum F hF_dec (6 * k0)]
      have hle : F (6 * k0) - F (6 * k0 + (6 * KEnd - 6 * k0)) ≤ F (6 * k0) := by omega
      rw [Nat.mul_comm bBot]
      exact Nat.mul_le_mul_right bBot hle
    have hmul := Nat.mul_le_mul_left prec hsum_pt
    rw [Nat.mul_add, Nat.mul_add] at hmul
    have hbp : prec * ((List.range (6 * KEnd - 6 * k0)).map (fun i => w (6 * k0 + i) * bBot)).sum ≤
        prec * bBot * F (6 * k0) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left prec hb
    omega
  -- Step 2: Split LHS `S_alpha` sum into `[6*k0, 9*k0), [9*k0, 3*KEnd), [3*KEnd, 6*KEnd)`
  have hS_split_range :
      ((List.range (6 * KEnd - 6 * k0)).map (fun i => w (6 * k0 + i) * S_alpha (6 * k0 + i))).sum ≤
      cAlpha * PiCoprime3 Y a' (9 * k0) * F (6 * k0) +
      ((List.range (3 * KEnd - 9 * k0)).map (fun i => w (9 * k0 + i) * S_alpha (9 * k0 + i))).sum +
      cAlpha * F (3 * KEnd) * PiCoprime3 Y a' (6 * KEnd) := by
    let g := fun u : Nat => w u * S_alpha u
    have heq1 : 6 * KEnd - 6 * k0 = (9 * k0 - 6 * k0) + (6 * KEnd - 9 * k0) := by omega
    have heq2 : 6 * KEnd - 9 * k0 = (3 * KEnd - 9 * k0) + (6 * KEnd - 3 * KEnd) := by omega
    have hs1 := list_range_split_sum g (6 * k0) (9 * k0 - 6 * k0) (6 * KEnd - 9 * k0)
    have hs2 := list_range_split_sum g (9 * k0) (3 * KEnd - 9 * k0) (6 * KEnd - 3 * KEnd)
    rw [← heq1] at hs1
    rw [heq2] at hs1
    have h9eq : 6 * k0 + (9 * k0 - 6 * k0) = 9 * k0 := by omega
    have h3eq : 9 * k0 + (3 * KEnd - 9 * k0) = 3 * KEnd := by omega
    simp only [h9eq] at hs1
    simp only [h3eq] at hs2
    have hbot : ((List.range (9 * k0 - 6 * k0)).map (fun i => g (6 * k0 + i))).sum ≤
        cAlpha * PiCoprime3 Y a' (9 * k0) * F (6 * k0) := by
      have h1 : ((List.range (9 * k0 - 6 * k0)).map (fun i => w (6 * k0 + i) * S_alpha (6 * k0 + i))).sum ≤
          ((List.range (9 * k0 - 6 * k0)).map (fun i => w (6 * k0 + i) * (cAlpha * PiCoprime3 Y a' (9 * k0)))).sum := by
        apply list_sum_nat_le_of_pointwise_sec3; intro i hi
        rw [List.mem_range] at hi
        exact Nat.mul_le_mul_left _ (hS_le_cop _ _ (by omega))
      rw [list_sum_nat_map_mul_right_sec3, telescoping_diff_sum F hF_dec (6 * k0)] at h1
      have hle : F (6 * k0) - F (6 * k0 + (9 * k0 - 6 * k0)) ≤ F (6 * k0) := by omega
      exact Nat.le_trans h1 (by rw [Nat.mul_comm (F (6 * k0) - _) _]; exact Nat.mul_le_mul_left _ hle)
    have htop : ((List.range (6 * KEnd - 3 * KEnd)).map (fun i => g (3 * KEnd + i))).sum ≤
        cAlpha * F (3 * KEnd) * PiCoprime3 Y a' (6 * KEnd) := by
      have h1 : ((List.range (6 * KEnd - 3 * KEnd)).map (fun i => w (3 * KEnd + i) * S_alpha (3 * KEnd + i))).sum ≤
          ((List.range (6 * KEnd - 3 * KEnd)).map (fun i => w (3 * KEnd + i) * (cAlpha * PiCoprime3 Y a' (6 * KEnd)))).sum := by
        apply list_sum_nat_le_of_pointwise_sec3; intro i hi
        rw [List.mem_range] at hi
        exact Nat.mul_le_mul_left _ (hS_le_cop _ _ (by omega))
      rw [list_sum_nat_map_mul_right_sec3, telescoping_diff_sum F hF_dec (3 * KEnd)] at h1
      have hle : F (3 * KEnd) - F (3 * KEnd + (6 * KEnd - 3 * KEnd)) ≤ F (3 * KEnd) := by omega
      have h2 : (F (3 * KEnd) - F (3 * KEnd + (6 * KEnd - 3 * KEnd))) * (cAlpha * PiCoprime3 Y a' (6 * KEnd)) ≤
          F (3 * KEnd) * (cAlpha * PiCoprime3 Y a' (6 * KEnd)) := Nat.mul_le_mul_right _ hle
      have h3 : F (3 * KEnd) * (cAlpha * PiCoprime3 Y a' (6 * KEnd)) =
          cAlpha * F (3 * KEnd) * PiCoprime3 Y a' (6 * KEnd) := by ac_rfl
      exact Nat.le_trans h1 (by rw [← h3]; exact h2)
    change ((List.range (6 * KEnd - 6 * k0)).map (fun i => g (6 * k0 + i))).sum ≤ _
    rw [hs1, hs2]
    dsimp only [g] at hbot htop ⊢
    omega
  -- Step 3: Pair-group `R2` on `[6*k0, 6*KEnd)` -> `[9*k0, 3*KEnd)`
  have hR2_bound :
      a2Lo * ((List.range (3 * KEnd - 9 * k0)).map (fun i => w (9 * k0 + i) * R2 (9 * k0 + i))).sum ≤
      prec * ((List.range (6 * KEnd - 6 * k0)).map (fun i => w (6 * k0 + i) * R2 ((6 * k0 + i) / 2))).sum := by
    let g2 := fun u : Nat => w u * R2 (u / 2)
    have heq_len : 6 * KEnd - 6 * k0 = 2 * (3 * KEnd - 3 * k0) := by omega
    have heq_map : ((List.range (6 * KEnd - 6 * k0)).map (fun i => w (6 * k0 + i) * R2 ((6 * k0 + i) / 2))).sum =
        ((List.range (6 * KEnd - 6 * k0)).map (fun i => g2 (2 * (3 * k0) + i))).sum := by
      congr 1; apply List.map_inj_left.mpr; intro i _
      dsimp [g2]; rw [show 6 * k0 + i = 2 * (3 * k0) + i by omega]
    rw [heq_map, heq_len, list_range_pair_sum g2 (3 * k0)]
    have hpair_ge : a2Lo * ((List.range (3 * KEnd - 3 * k0)).map (fun k =>
        w (3 * k0 + k) * R2 (3 * k0 + k))).sum ≤
        prec * ((List.range (3 * KEnd - 3 * k0)).map (fun k =>
          g2 (2 * (3 * k0 + k)) + g2 (2 * (3 * k0 + k) + 1))).sum := by
      rw [← list_sum_nat_map_mul_left_sec3, ← list_sum_nat_map_mul_left_sec3]
      apply list_sum_nat_le_of_pointwise_sec3; intro k hk
      rw [List.mem_range] at hk
      dsimp [g2]
      have hd1 : (2 * (3 * k0 + k)) / 2 = 3 * k0 + k := by omega
      have hd2 : (2 * (3 * k0 + k) + 1) / 2 = 3 * k0 + k := by omega
      rw [hd1, hd2]
      have hF2 : w (2 * (3 * k0 + k)) + w (2 * (3 * k0 + k) + 1) =
          F (2 * (3 * k0 + k)) - F (2 * (3 * k0 + k) + 2) := by
        dsimp [w]
        have h1 := hF_dec (2 * (3 * k0 + k))
        have h2 := hF_dec (2 * (3 * k0 + k) + 1)
        rw [Nat.add_assoc (2 * (3 * k0 + k)) 1 1] at h2 ⊢
        omega
      rw [← Nat.add_mul, hF2]
      have hsc := h2_scale (3 * k0 + k) (by omega) (by omega)
      have hmul := Nat.mul_le_mul_right (R2 (3 * k0 + k)) hsc
      simpa [Nat.mul_assoc] using hmul
    have hdrop : ((List.range (3 * KEnd - 9 * k0)).map (fun i => w (9 * k0 + i) * R2 (9 * k0 + i))).sum ≤
        ((List.range (3 * KEnd - 3 * k0)).map (fun k => w (3 * k0 + k) * R2 (3 * k0 + k))).sum := by
      have hs := list_range_split_sum (fun v => w v * R2 v) (3 * k0) (6 * k0) (3 * KEnd - 9 * k0)
      rw [show 6 * k0 + (3 * KEnd - 9 * k0) = 3 * KEnd - 3 * k0 by omega,
          show 3 * k0 + 6 * k0 = 9 * k0 by omega] at hs
      omega
    exact Nat.le_trans (Nat.mul_le_mul_left a2Lo hdrop) hpair_ge
  -- Step 4: Pair-group `R32` on `[6*k0, 6*KEnd)` -> `[9*k0, 3*KEnd)` with `+ cBeta * F(6*k0)` shift
  have hR32_bound :
      a32Lo * ((List.range (3 * KEnd - 9 * k0)).map (fun i => w (9 * k0 + i) * R32 (9 * k0 + i))).sum ≤
      prec * ((List.range (6 * KEnd - 6 * k0)).map (fun i => w (6 * k0 + i) * R32 ((3 * (6 * k0 + i)) / 2))).sum +
      a32Lo * cBeta * F (6 * k0) := by
    let g32 := fun u : Nat => w u * R32 ((3 * u) / 2)
    have heq_len : 6 * KEnd - 6 * k0 = 2 * (3 * KEnd - 3 * k0) := by omega
    have hstep1 : a32Lo * ((List.range (3 * KEnd - 3 * k0)).map (fun k =>
        (F (3 * (3 * k0 + k)) - F (3 * (3 * k0 + k) + 3)) * R32 (3 * (3 * k0 + k)))).sum ≤
        prec * ((List.range (6 * KEnd - 6 * k0)).map (fun i => w (6 * k0 + i) * R32 ((3 * (6 * k0 + i)) / 2))).sum := by
      have heq_map : ((List.range (6 * KEnd - 6 * k0)).map (fun i => w (6 * k0 + i) * R32 ((3 * (6 * k0 + i)) / 2))).sum =
          ((List.range (6 * KEnd - 6 * k0)).map (fun i => g32 (2 * (3 * k0) + i))).sum := by
        congr 1; apply List.map_inj_left.mpr; intro i _
        dsimp [g32]; rw [show 6 * k0 + i = 2 * (3 * k0) + i by omega]
      rw [heq_map, heq_len, list_range_pair_sum g32 (3 * k0), ← list_sum_nat_map_mul_left_sec3, ← list_sum_nat_map_mul_left_sec3]
      apply list_sum_nat_le_of_pointwise_sec3; intro k hk
      rw [List.mem_range] at hk
      dsimp [g32]
      have hd1 : (3 * (2 * (3 * k0 + k))) / 2 = 3 * (3 * k0 + k) := by omega
      have hd2 : 3 * (3 * k0 + k) ≤ (3 * (2 * (3 * k0 + k) + 1)) / 2 := by omega
      have hR_mono : R32 (3 * (3 * k0 + k)) ≤ R32 ((3 * (2 * (3 * k0 + k) + 1)) / 2) := by
        apply list_sum_nat_le_of_pointwise_sec3; intro j _
        exact Nat.mul_le_mul_left _ (piClass_mono Y a' K j hd2)
      rw [hd1]
      have hF2 : w (2 * (3 * k0 + k)) + w (2 * (3 * k0 + k) + 1) =
          F (2 * (3 * k0 + k)) - F (2 * (3 * k0 + k) + 2) := by
        dsimp [w]
        have h1 := hF_dec (2 * (3 * k0 + k))
        have h2 := hF_dec (2 * (3 * k0 + k) + 1)
        rw [Nat.add_assoc (2 * (3 * k0 + k)) 1 1] at h2 ⊢
        omega
      have hsum2 : (F (2 * (3 * k0 + k)) - F (2 * (3 * k0 + k) + 2)) * R32 (3 * (3 * k0 + k)) ≤
          w (2 * (3 * k0 + k)) * R32 (3 * (3 * k0 + k)) +
          w (2 * (3 * k0 + k) + 1) * R32 ((3 * (2 * (3 * k0 + k) + 1)) / 2) := by
        rw [← hF2, Nat.add_mul]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hR_mono) _
      have hsc := h32_scale (3 * k0 + k) (by omega) (by omega)
      have hmul := Nat.mul_le_mul_right (R32 (3 * (3 * k0 + k))) hsc
      have hmul2 : prec * ((F (2 * (3 * k0 + k)) - F (2 * (3 * k0 + k) + 2)) * R32 (3 * (3 * k0 + k))) ≤
          prec * (w (2 * (3 * k0 + k)) * R32 (3 * (3 * k0 + k)) +
            w (2 * (3 * k0 + k) + 1) * R32 ((3 * (2 * (3 * k0 + k) + 1)) / 2)) :=
        Nat.mul_le_mul_left prec hsum2
      rw [← Nat.mul_assoc]
      rw [Nat.mul_assoc prec] at hmul
      exact Nat.le_trans hmul hmul2
    have hdrop_k :
        ((List.range (KEnd - 3 * k0)).map (fun k =>
          (F (3 * (3 * k0 + k)) - F (3 * (3 * k0 + k) + 3)) * R32 (3 * (3 * k0 + k)))).sum ≤
        ((List.range (3 * KEnd - 3 * k0)).map (fun k =>
          (F (3 * (3 * k0 + k)) - F (3 * (3 * k0 + k) + 3)) * R32 (3 * (3 * k0 + k)))).sum := by
      have hs := list_range_split_sum
        (fun k => (F (3 * k) - F (3 * k + 3)) * R32 (3 * k))
        (3 * k0) (KEnd - 3 * k0) (2 * KEnd)
      rw [show KEnd - 3 * k0 + 2 * KEnd = 3 * KEnd - 3 * k0 by omega] at hs
      omega
    have htriple_up :
        ((List.range (3 * KEnd - 9 * k0)).map (fun i => w (9 * k0 + i) * R32 (9 * k0 + i))).sum ≤
        ((List.range (KEnd - 3 * k0)).map (fun k =>
          (F (3 * (3 * k0 + k)) - F (3 * (3 * k0 + k) + 3)) * R32 (3 * (3 * k0 + k)))).sum +
        cBeta * F (6 * k0) := by
      have htri : 3 * KEnd - 9 * k0 = 3 * (KEnd - 3 * k0) := by omega
      have heq_tri : ((List.range (3 * KEnd - 9 * k0)).map (fun i => w (9 * k0 + i) * R32 (9 * k0 + i))).sum =
          ((List.range (3 * (KEnd - 3 * k0))).map (fun i => w (3 * (3 * k0) + i) * R32 (3 * (3 * k0) + i))).sum := by
        rw [htri]; congr 1; apply List.map_inj_left.mpr; intro i _
        rw [show 9 * k0 + i = 3 * (3 * k0) + i by omega]
      rw [heq_tri, list_range_triple_sum (fun u => w u * R32 u) (3 * k0)]
      have hblk : ∀ k : Nat,
          w (3 * (3 * k0 + k)) * R32 (3 * (3 * k0 + k)) +
          w (3 * (3 * k0 + k) + 1) * R32 (3 * (3 * k0 + k) + 1) +
          w (3 * (3 * k0 + k) + 2) * R32 (3 * (3 * k0 + k) + 2) ≤
          (F (3 * (3 * k0 + k)) - F (3 * (3 * k0 + k) + 3)) * R32 (3 * (3 * k0 + k)) +
          (F (3 * (3 * k0 + k)) - F (3 * (3 * k0 + k) + 3)) * cBeta := by
        intro k
        let base := 3 * (3 * k0 + k)
        have hR1 : R32 (base + 1) ≤ R32 base + cBeta := by
          dsimp [R32, cBeta]
          rw [← list_sum_nat_map_add_sec3]
          apply list_sum_nat_le_of_pointwise_sec3; intro j _
          rw [← Nat.mul_add_one]
          apply Nat.mul_le_mul_left
          have hdiff := piClass_three_block_diff_le_one Y a' K j (3 * k0 + k) hK
          have hm := piClass_mono Y a' K j (by dsimp [base]; omega : base + 1 ≤ 3 * (3 * k0 + k) + 2)
          dsimp [base] at hm ⊢
          omega
        have hR2' : R32 (base + 2) ≤ R32 base + cBeta := by
          dsimp [R32, cBeta]
          rw [← list_sum_nat_map_add_sec3]
          apply list_sum_nat_le_of_pointwise_sec3; intro j _
          rw [← Nat.mul_add_one]
          apply Nat.mul_le_mul_left
          have hdiff := piClass_three_block_diff_le_one Y a' K j (3 * k0 + k) hK
          dsimp [base]
          omega
        have hF3 : w base + w (base + 1) + w (base + 2) = F base - F (base + 3) := by
          dsimp [w]
          have h0 := hF_dec base
          have h1 := hF_dec (base + 1)
          have h2 := hF_dec (base + 2)
          rw [show base + 1 + 1 = base + 2 by omega] at h1 ⊢
          rw [show base + 2 + 1 = base + 3 by omega] at h2 ⊢
          omega
        have hsum_w :
            w base * R32 base + w (base + 1) * R32 (base + 1) + w (base + 2) * R32 (base + 2) ≤
            w base * (R32 base + cBeta) + w (base + 1) * (R32 base + cBeta) + w (base + 2) * (R32 base + cBeta) := by
          have ha : w base * R32 base ≤ w base * (R32 base + cBeta) := Nat.mul_le_mul_left _ (by omega)
          have hb : w (base + 1) * R32 (base + 1) ≤ w (base + 1) * (R32 base + cBeta) := Nat.mul_le_mul_left _ hR1
          have hc : w (base + 2) * R32 (base + 2) ≤ w (base + 2) * (R32 base + cBeta) := Nat.mul_le_mul_left _ hR2'
          omega
        rw [← Nat.add_mul, ← Nat.add_mul, hF3, Nat.mul_add] at hsum_w
        exact hsum_w
      have hsum_blk :
          ((List.range (KEnd - 3 * k0)).map (fun k =>
            w (3 * (3 * k0 + k)) * R32 (3 * (3 * k0 + k)) +
            w (3 * (3 * k0 + k) + 1) * R32 (3 * (3 * k0 + k) + 1) +
            w (3 * (3 * k0 + k) + 2) * R32 (3 * (3 * k0 + k) + 2))).sum ≤
          ((List.range (KEnd - 3 * k0)).map (fun k =>
            (F (3 * (3 * k0 + k)) - F (3 * (3 * k0 + k) + 3)) * R32 (3 * (3 * k0 + k)))).sum +
          ((List.range (KEnd - 3 * k0)).map (fun k =>
            (F (3 * (3 * k0 + k)) - F (3 * (3 * k0 + k) + 3)) * cBeta)).sum := by
        rw [← list_sum_nat_map_add_sec3]
        exact list_sum_nat_le_of_pointwise_sec3 _ _ _ (fun k _ => hblk k)
      have htele3 : ((List.range (KEnd - 3 * k0)).map (fun k =>
          (F (3 * (3 * k0 + k)) - F (3 * (3 * k0 + k) + 3)) * cBeta)).sum ≤ cBeta * F (6 * k0) := by
        rw [list_sum_nat_map_mul_right_sec3]
        have hstep3 : ∀ m : Nat, ((List.range m).map (fun k =>
            F (3 * (3 * k0 + k)) - F (3 * (3 * k0 + k) + 3))).sum = F (9 * k0) - F (3 * (3 * k0 + m)) := by
          intro m; induction m with
          | zero => simp [show 3 * (3 * k0) = 9 * k0 by omega]
          | succ m ihm =>
            rw [List.range_succ, List.map_append, list_sum_nat_append_sec3, ihm]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
            have h1 := hF_le (9 * k0) (3 * (3 * k0 + m)) (by omega)
            have h2 := hF_le (3 * (3 * k0 + m)) (3 * (3 * k0 + (m + 1))) (by omega)
            rw [show 3 * (3 * k0 + m) + 3 = 3 * (3 * k0 + (m + 1)) by omega]
            omega
        rw [hstep3]
        have hleF : F (9 * k0) - F (3 * (3 * k0 + (KEnd - 3 * k0))) ≤ F (6 * k0) := by
          have := hF_le (6 * k0) (9 * k0) (by omega)
          omega
        rw [Nat.mul_comm _ cBeta]
        exact Nat.mul_le_mul_left cBeta hleF
      omega
    have hmul_a32 := Nat.mul_le_mul_left a32Lo (Nat.le_trans htriple_up (Nat.add_le_add_right hdrop_k _))
    rw [Nat.mul_add] at hmul_a32
    have ha32_assoc : a32Lo * (cBeta * F (6 * k0)) = a32Lo * cBeta * F (6 * k0) := by ac_rfl
    omega
  -- Step 5: Combine `hR2_bound + hR32_bound` with dual inequality on `[9*k0, 3*KEnd)`
  have hdual_interior :
      prec * ((List.range (3 * KEnd - 9 * k0)).map (fun i => w (9 * k0 + i) * S_alpha (9 * k0 + i))).sum +
      prec * D * ((List.range (3 * KEnd - 9 * k0)).map (fun i => w (9 * k0 + i) * PiCoprime3 Y a' (9 * k0 + i))).sum ≤
      a2Lo * ((List.range (3 * KEnd - 9 * k0)).map (fun i => w (9 * k0 + i) * R2 (9 * k0 + i))).sum +
      a32Lo * ((List.range (3 * KEnd - 9 * k0)).map (fun i => w (9 * k0 + i) * R32 (9 * k0 + i))).sum := by
    rw [← list_sum_nat_map_mul_left_sec3, ← list_sum_nat_map_mul_left_sec3,
        ← list_sum_nat_map_mul_left_sec3, ← list_sum_nat_map_mul_left_sec3,
        ← list_sum_nat_map_add_sec3, ← list_sum_nat_map_add_sec3]
    apply list_sum_nat_le_of_pointwise_sec3; intro i _
    let u := 9 * k0 + i
    have hu_pt : prec * S_alpha u + prec * D * PiCoprime3 Y a' u ≤ a2Lo * R2 u + a32Lo * R32 u := by
      dsimp [S_alpha, R2, R32]
      rw [← (countUpTo_sum_coprime3_split Y a' K u hK).1]
      change prec * ((coprime3List M1).map (fun j => alpha j * piClass Y a' K j u)).sum +
          (prec * D) * ((coprime3List M1).map (fun j => piClass Y a' K j u)).sum ≤
        a2Lo * ((coprime3List M1).map (fun j => alpha ((2 * j) % M1) * piClass Y a' K j u)).sum +
        a32Lo * ((coprime3List M1).map (fun j => betaW j * piClass Y a' K j u)).sum
      rw [← list_sum_nat_map_mul_left_sec3, ← list_sum_nat_map_mul_left_sec3,
          ← list_sum_nat_map_mul_left_sec3, ← list_sum_nat_map_mul_left_sec3,
          ← list_sum_nat_map_add_sec3, ← list_sum_nat_map_add_sec3]
      apply list_sum_nat_le_of_pointwise_sec3; intro j hj
      have hd := hdual j hj
      have hmod1 : ((2 * j) % M1) % M0 = (2 * j) % M0 := mod_pow3_of_le_sec3 (by omega : K ≤ K + 1)
      have hl : prec * (alpha j * piClass Y a' K j u) + prec * D * piClass Y a' K j u =
          (prec * (mu (j % M0) + nu j) + prec * D) * piClass Y a' K j u := by
        dsimp [alpha]
        rw [← Nat.mul_assoc prec (mu (j % M0) + nu j) (piClass Y a' K j u), ← Nat.add_mul]
      have hr' : a2Lo * (alpha ((2 * j) % M1) * piClass Y a' K j u) + a32Lo * (betaW j * piClass Y a' K j u) =
          (a2Lo * (mu ((2 * j) % M0) + nu ((2 * j) % M1)) + betaW j * a32Lo) * piClass Y a' K j u := by
        dsimp [alpha]; rw [hmod1]
        rw [← Nat.mul_assoc a2Lo (mu ((2 * j) % M0) + nu ((2 * j) % M1)) (piClass Y a' K j u),
            ← Nat.mul_assoc a32Lo (betaW j) (piClass Y a' K j u),
            Nat.mul_comm a32Lo (betaW j), ← Nat.add_mul]
      rw [hl, hr']
      apply Nat.mul_le_mul_right
      dsimp only [M0, M1, betaW] at hd ⊢
      by_cases hj3 : j % 3 = 2
      · simp only [hj3, ↓reduceIte] at hd ⊢
        simpa [Nat.mul_comm] using hd
      · simp only [hj3, ↓reduceIte, Nat.zero_mul, Nat.add_zero] at hd ⊢
        exact hd
    have hmul := Nat.mul_le_mul_left (w u) hu_pt
    have h1 : prec * (w u * S_alpha u) + prec * D * (w u * PiCoprime3 Y a' u) =
        w u * (prec * S_alpha u + prec * D * PiCoprime3 Y a' u) := by
      rw [Nat.mul_add]; congr 1 <;> ac_rfl
    have h2 : a2Lo * (w u * R2 u) + a32Lo * (w u * R32 u) = w u * (a2Lo * R2 u + a32Lo * R32 u) := by
      rw [Nat.mul_add]; congr 1 <;> ac_rfl
    rw [h1, h2]
    exact hmul
  -- Step 6: Put Steps 1–5 together
  have hS_prec := Nat.mul_le_mul_left prec hS_split_range
  rw [Nat.mul_add, Nat.mul_add] at hS_prec
  have ha1 : prec * (cAlpha * PiCoprime3 Y a' (9 * k0) * F (6 * k0)) =
      prec * cAlpha * PiCoprime3 Y a' (9 * k0) * F (6 * k0) := by ac_rfl
  have ha2 : prec * (cAlpha * F (3 * KEnd) * PiCoprime3 Y a' (6 * KEnd)) =
      prec * cAlpha * F (3 * KEnd) * PiCoprime3 Y a' (6 * KEnd) := by ac_rfl
  rw [ha1, ha2] at hS_prec
  have hrhs_sum :
      prec * ((List.range (3 * KEnd - 9 * k0)).map (fun i => w (9 * k0 + i) * S_alpha (9 * k0 + i))).sum +
      prec * D * ((List.range (3 * KEnd - 9 * k0)).map (fun i => w (9 * k0 + i) * PiCoprime3 Y a' (9 * k0 + i))).sum ≤
      prec * ((List.range (6 * KEnd - 6 * k0)).map (fun i => w (6 * k0 + i) * S_alpha (6 * k0 + i))).sum +
      prec * bBot * F (6 * k0) + a32Lo * cBeta * F (6 * k0) := by
    have hcomb1 := Nat.add_le_add hR2_bound hR32_bound
    omega
  have hfinal :
      prec * D * ((List.range (3 * KEnd - 9 * k0)).map (fun i => w (9 * k0 + i) * PiCoprime3 Y a' (9 * k0 + i))).sum ≤
      prec * cAlpha * F (3 * KEnd) * PiCoprime3 Y a' (6 * KEnd) +
      (prec * cAlpha * PiCoprime3 Y a' (9 * k0) + prec * bBot + a32Lo * cBeta) * F (6 * k0) := by
    rw [Nat.add_mul, Nat.add_mul]
    omega
  exact hfinal

/-- **`S17-KL-Thm2.2` (Taylor base-window obstruction)**:
    For any `B = B_num / B_den > 0`, `β = p / q ≥ 3/5` (`3 * q ≤ 5 * p`), and any `exp_num / exp_den`
    satisfying the degree-2 Taylor lower bound `e^z ≥ 1 + z + z^2 / 2`, we have `B * e^{-β B} < 5/3`
    (`3 * B_num * exp_den < 5 * B_den * exp_num`), which is uniformly `< C_bot` (`190.78`, `388.85`, `498.39`). -/
theorem base_window_taylor_obstruction
    (B_num B_den p q exp_num exp_den : Nat)
    (hBn : 0 < B_num) (hBd : 0 < B_den) (hq : 0 < q) (hed : 0 < exp_den)
    (hbeta : 3 * q ≤ 5 * p)
    (htaylor : (2 * (q * B_den) ^ 2 + 2 * (p * B_num) * (q * B_den) + (p * B_num) ^ 2) * exp_den ≤
      2 * (q * B_den) ^ 2 * exp_num) :
    3 * B_num * exp_den < 5 * B_den * exp_num := by
  let td := 2 * (q * B_den) ^ 2
  let tn := td + 2 * (p * B_num) * (q * B_den) + (p * B_num) ^ 2
  have htd_pos : 0 < td := by
    dsimp [td]
    exact Nat.mul_pos (by decide) (Nat.pow_pos (Nat.mul_pos hq hBd))
  have hmid : 3 * B_num * td ≤ 5 * B_den * (2 * (p * B_num) * (q * B_den)) := by
    dsimp [td]
    have h1 : 3 * B_num * (2 * (q * B_den) ^ 2) = 2 * B_num * B_den ^ 2 * q * (3 * q) := by
      rw [Nat.pow_two, Nat.pow_two]; ac_rfl
    have h2 : 5 * B_den * (2 * (p * B_num) * (q * B_den)) = 2 * B_num * B_den ^ 2 * q * (5 * p) := by
      rw [Nat.pow_two]; ac_rfl
    rw [h1, h2]
    exact Nat.mul_le_mul_left _ hbeta
  have hpos1 : 0 < 5 * B_den * td := Nat.mul_pos (Nat.mul_pos (by decide) hBd) htd_pos
  have hpos2 : 0 < 5 * B_den * (p * B_num) ^ 2 := by
    have hp : 0 < p := by omega
    exact Nat.mul_pos (Nat.mul_pos (by decide) hBd) (Nat.pow_pos (Nat.mul_pos hp hBn))
  have hstrict : 3 * B_num * td < 5 * B_den * tn := by
    dsimp [tn]
    rw [Nat.mul_add, Nat.mul_add]
    omega
  have hmul1 : 3 * B_num * td * exp_den < 5 * B_den * tn * exp_den := by
    have := Nat.mul_lt_mul_of_pos_right hstrict hed
    exact this
  have hmul2 : 5 * B_den * (tn * exp_den) ≤ 5 * B_den * (td * exp_num) :=
    Nat.mul_le_mul_left _ htaylor
  have hchain : td * (3 * B_num * exp_den) < td * (5 * B_den * exp_num) := by
    have ha : td * (3 * B_num * exp_den) = 3 * B_num * td * exp_den := by ac_rfl
    have hb : td * (5 * B_den * exp_num) = 5 * B_den * (td * exp_num) := by ac_rfl
    have hc : 5 * B_den * tn * exp_den = 5 * B_den * (tn * exp_den) := by ac_rfl
    omega
  exact Nat.lt_of_mul_lt_mul_left hchain

/-- Finite geometric series bound: if `2 * r_num ≤ r_den` and `0 < r_den`, then
    `∑_{k=0}^{N-1} r_num^k * r_den^{N-1-k} < 2 * r_den^{N-1}` for all `N`. -/
theorem geom_block_sum_bound (r_num r_den N : Nat) (hrd : 0 < r_den) (hr : 2 * r_num ≤ r_den) :
    ((List.range N).map (fun k => r_num ^ k * r_den ^ (N - 1 - k))).sum < 2 * r_den ^ (N - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    cases N with
    | zero =>
      simp only [Nat.zero_add, Nat.sub_self, List.range_succ, List.range_zero, List.nil_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
      decide
    | succ N' =>
      let M := N' + 1
      have hM_pos : 0 < M := by omega
      have hstep : ((List.range (M + 1)).map (fun k => r_num ^ k * r_den ^ (M + 1 - 1 - k))).sum =
          r_den ^ M + r_num * ((List.range M).map (fun k => r_num ^ k * r_den ^ (M - 1 - k))).sum := by
        have hshift : ∀ m : Nat, List.range (m + 1) = 0 :: (List.range m).map (· + 1) := by
          intro m
          induction m with
          | zero => rfl
          | succ m ihm =>
            conv => lhs; rw [List.range_succ, ihm, List.cons_append]
            congr 1
            rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
        rw [hshift M, List.map_cons, List.sum_cons, Nat.pow_zero, Nat.one_mul,
          show M + 1 - 1 - 0 = M by omega, List.map_map, ← list_sum_nat_map_mul_left_sec3]
        dsimp only [Function.comp_def]
        congr 1; congr 1; apply List.map_inj_left.mpr; intro k hk
        rw [List.mem_range] at hk
        rw [show M + 1 - 1 - (k + 1) = M - 1 - k by omega, Nat.pow_succ]
        ac_rfl
      rw [hstep, show M + 1 - 1 = M by omega]
      change ((List.range M).map (fun k => r_num ^ k * r_den ^ (M - 1 - k))).sum < 2 * r_den ^ (M - 1) at ih
      have h1 : r_num * ((List.range M).map (fun k => r_num ^ k * r_den ^ (M - 1 - k))).sum < r_den ^ M := by
        by_cases hrn : r_num = 0
        · rw [hrn, Nat.zero_mul]
          exact Nat.pow_pos hrd
        · have hm := Nat.mul_lt_mul_of_pos_left ih (by omega : 0 < r_num)
          have h2 : r_num * (2 * r_den ^ (M - 1)) = (2 * r_num) * r_den ^ (M - 1) := by ac_rfl
          have h3 : (2 * r_num) * r_den ^ (M - 1) ≤ r_den * r_den ^ (M - 1) :=
            Nat.mul_le_mul_right _ hr
          have h4 : r_den * r_den ^ (M - 1) = r_den ^ M := by
            conv => rhs; rw [show M = (M - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
          omega
      have h2 : r_den ^ M + r_num * ((List.range M).map (fun k => r_num ^ k * r_den ^ (M - 1 - k))).sum <
          r_den ^ M + r_den ^ M := Nat.add_lt_add_left h1 _
      omega

/-- **`S17-KL-Thm2.2` (0.58 CW Uniform-in-`Y` Base-Window Insufficiency)**:
    Combines `base_window_taylor_obstruction` (`B * e^{-βB} < 5/3` for all `B > 0, β ≥ 3/5`)
    and `geom_block_sum_bound` (`∑_{k<N} 2^{-50kδ} < 2` for `50`-step blocks at `β ≥ 3/5` vs `29/50`)
    to prove that the `0.58` CW growth cannot absorb `C_bot ≥ 190` uniformly in `Y`. -/
theorem cw_058_base_window_insufficiency
    (B_num B_den p q exp_num exp_den r_num r_den N : Nat)
    (hBn : 0 < B_num) (hBd : 0 < B_den) (hq : 0 < q) (hed : 0 < exp_den)
    (hbeta : 3 * q ≤ 5 * p)
    (htaylor : (2 * (q * B_den) ^ 2 + 2 * (p * B_num) * (q * B_den) + (p * B_num) ^ 2) * exp_den ≤
      2 * (q * B_den) ^ 2 * exp_num)
    (hrd : 0 < r_den) (hr : 2 * r_num ≤ r_den) :
    3 * B_num * exp_den < 5 * B_den * exp_num ∧
    ((List.range N).map (fun k => r_num ^ k * r_den ^ (N - 1 - k))).sum < 2 * r_den ^ (N - 1) ∧
    (∀ C_bot : Nat, 190 ≤ C_bot → 3 * B_num * exp_den < C_bot * B_den * exp_num) := by
  have h1 := base_window_taylor_obstruction B_num B_den p q exp_num exp_den hBn hBd hq hed hbeta htaylor
  have h2 := geom_block_sum_bound r_num r_den N hrd hr
  refine ⟨h1, h2, fun C_bot hC => ?_⟩
  have h5 : 5 ≤ C_bot := by omega
  have hmul : 5 * B_den * exp_num ≤ C_bot * B_den * exp_num :=
    Nat.mul_le_mul_right exp_num (Nat.mul_le_mul_right B_den h5)
  omega

end CollatzResearch
