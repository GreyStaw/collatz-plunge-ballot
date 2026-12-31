import CollatzResearch.EpochDualBaseMantissaTransport

/-!
# Draft 3 (Route C2 — Global): `truncation_tower_scale_invariant_odd_step_reverse_cap`

Formalization in Pure `Init` Lean 4 (zero Mathlib, zero `sorryAx`, zero `native_decide`):
1. **Unconditional Cross-Epoch Odd-Step & Length Reverse-Capping Law (Zero Rhin)**:
   For all `2 ≤ n₀` and `1 ≤ j`, setting `D_j := len2 n₀ - min (len2 n₀) E_j`:
   - `2 ^ K_j < 3 ^ S_{j-1} * (n₀ + 2 ^ E_j)`
   - `2 ^ S_j < 2 * 3 ^ S_{j-1} * 2 ^ D_j`
   - `5 * S_j ≤ 8 * S_{j-1} + 5 * D_j + 4`
   - `5 * len2 x_j ≤ 8 * s_{j-1} + 9`
   - And when `len2 n₀ ≤ E_j` (`D_j = 0`):
     `2 ^ S_j < 2 * 3 ^ S_{j-1}`, `5 * S_j ≤ 8 * S_{j-1} + 4`, `5 * s_{j-1} ≤ 3 * S_{j-1} + 4`,
     and `8 * len3 x_j ≤ 3 * S_j + 16` (sharply `8 * len3 x_j ≤ 3 * S_j + 13`).
2. **Global `n₀ < 2 ^ K_j` Unique-Preimage Tower & `InEK` Scale-Invariant Reverse-Caps**:
   Keeping `2 ≤ j`, `IsOrbitMinimum n₀`, and `InEK K_j n₀` as explicit hypotheses
   (per Red-Team Caveat 2):
   - **(2a)** `n₀ < 2 ^ K_j`, `x_j < 3 ^ S_j`, unique mod-`2^K_j` preimage,
     `C_j + n₀ * 3 ^ S_j = 2 ^ K_j * x_j`, denominator-cleared normalized cone defect bounds,
     and `n₀ * 2 ^ ((j - 1) * (len2 n₀ - 1)) < 2 * 2 ^ K_j`;
   - **(2b)** Even-fraction reverse cap `630138897 * E_j < 232565518 * K_j`;
   - **(2c)** Post-even-quota epoch-time reverse cap
     `1987866895 * K_j < 5041111176 * S_{j-1} + 2520555588 ≤ 5041111176 * K_{j-1} + 2520555588`.
-/

namespace CollatzResearch

private theorem oddCount_le_k_r35 : ∀ k n : Nat, oddCount k n ≤ k := by
  intro k
  induction k with
  | zero => intro _; simp [oddCount]
  | succ k ih =>
    intro n
    simp only [oddCount]
    have hp : parity k n ≤ 1 := by unfold parity; omega
    have hrec := ih n
    omega

private theorem pow5_lt_of_lt_r35' {a b : Nat} (h : a < b) : a ^ 5 < b ^ 5 := by
  have hpow : ∀ m u v : Nat, 1 ≤ m → u < v → u ^ m < v ^ m := by
    intro m
    induction m with
    | zero => intro _ _ hm; omega
    | succ m ih =>
      intro u v _ huv
      cases m with
      | zero => simpa using huv
      | succ m' =>
        have hrec := ih u v (by omega) huv
        rw [Nat.pow_succ, Nat.pow_succ]
        exact Nat.mul_lt_mul_of_lt_of_le hrec (Nat.le_of_lt huv) (by omega)
  exact hpow 5 a b (by decide) h

private theorem pow8_lt_of_lt_r35 {a b : Nat} (h : a < b) : a ^ 8 < b ^ 8 := by
  have hpow : ∀ m u v : Nat, 1 ≤ m → u < v → u ^ m < v ^ m := by
    intro m
    induction m with
    | zero => intro _ _ hm; omega
    | succ m ih =>
      intro u v _ huv
      cases m with
      | zero => simpa using huv
      | succ m' =>
        have hrec := ih u v (by omega) huv
        rw [Nat.pow_succ, Nat.pow_succ]
        exact Nat.mul_lt_mul_of_lt_of_le hrec (Nat.le_of_lt huv) (by omega)
  exact hpow 8 a b (by decide) h

/-! ## Part 1: Unconditional Cross-Epoch Odd-Step & Length Reverse-Capping Law -/

/-- **Part 1 (Unconditional Cross-Epoch Reverse Caps — Zero Rhin)**:
    For every `2 ≤ n₀` (in fact `1 ≤ n₀`) and `1 ≤ j`, letting `j' = j - 1`:
    - `2 ^ K_j < 3 ^ S_{j-1} * (n₀ + 2 ^ E_j)`
    - `2 ^ S_j < 2 * 3 ^ S_{j-1} * 2 ^ D_j`
    - `5 * S_j ≤ 8 * S_{j-1} + 5 * D_j + 4`
    - `5 * len2 x_j ≤ 8 * s_{j-1} + 9`
    - And when `len2 n₀ ≤ E_j` (`D_j = 0`):
      `2 ^ S_j < 2 * 3 ^ S_{j-1}`, `5 * S_j ≤ 8 * S_{j-1} + 4`,
      `5 * s_{j-1} ≤ 3 * S_{j-1} + 4`, `8 * len3 x_j ≤ 3 * S_j + 13`, and
      `8 * len3 x_j ≤ 3 * S_j + 16`. -/
theorem truncation_tower_unconditional_reverse_cap {n₀ j : Nat}
    (hn₀ : 2 ≤ n₀) (hj : 1 ≤ j) :
    let Kj := epochTotalTime j n₀
    let Kprev := epochTotalTime (j - 1) n₀
    let Sj := oddCount Kj n₀
    let Sprev := oddCount Kprev n₀
    let Ej := Kj - Sj
    let xj := epochNode j n₀
    let xprev := epochNode (j - 1) n₀
    let sprev := oddCount (epochStep xprev) xprev
    let Dj := len2 n₀ - min (len2 n₀) Ej
    2 ^ Kj < 3 ^ Sprev * (n₀ + 2 ^ Ej) ∧
    2 ^ Sj < 2 * 3 ^ Sprev * 2 ^ Dj ∧
    5 * Sj ≤ 8 * Sprev + 5 * Dj + 4 ∧
    5 * len2 xj ≤ 8 * sprev + 9 ∧
    (len2 n₀ ≤ Ej →
      2 ^ Sj < 2 * 3 ^ Sprev ∧
      5 * Sj ≤ 8 * Sprev + 4 ∧
      5 * sprev ≤ 3 * Sprev + 4 ∧
      8 * len3 xj ≤ 3 * Sj + 13 ∧
      8 * len3 xj ≤ 3 * Sj + 16) := by
  intro Kj Kprev Sj Sprev Ej xj xprev sprev Dj
  have hn1 : 1 ≤ n₀ := by omega
  have hj_eq : j = (j - 1) + 1 := by omega
  have hband := epoch_local_2x_band_and_ovf3_exact hn1 (j - 1)
  have hx_eq : epochNode ((j - 1) + 1) n₀ = xj := by dsimp only [xj]; rw [← hj_eq]
  have hK_eq : Kj = Kprev + epochStep xprev := by
    dsimp only [Kj, Kprev, xprev]
    conv => lhs; rw [hj_eq]
    rfl
  have hS_eq : Sj = Sprev + sprev := by
    dsimp only [Sj, Sprev, sprev, xprev]
    rw [hK_eq, oddCount_add, ← epochNode_eq_iterT (j - 1) n₀]
  have hSj_le_Kj : Sj ≤ Kj := oddCount_le_k_r35 Kj n₀
  have h3sp_pos : 0 < 3 ^ sprev := Nat.pow_pos (by decide)
  have h2E_pos : 0 < 2 ^ Ej := Nat.pow_pos (by decide)
  have hband_lo : 3 ^ sprev ≤ xj := by
    have h1 := hband.1
    rwa [hx_eq] at h1
  have hband_hi : xj < 2 * 3 ^ sprev := by
    have h2 := hband.2.1
    rwa [hx_eq] at h2
  have henv := (iterT_sharp_pow32_envelope Kj hn1).2.1
  rw [← epochNode_eq_iterT j n₀] at henv
  have hK_lt : 2 ^ Kj < 3 ^ Sprev * (n₀ + 2 ^ Ej) := by
    have h1 : 2 ^ Kj * 3 ^ sprev < 2 ^ Kj * (xj + 1) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by decide))
    have h2 : 2 ^ Kj * 3 ^ sprev < 3 ^ Sj * (n₀ + 2 ^ Ej) :=
      Nat.lt_of_lt_of_le h1 henv
    have h3 : 3 ^ Sj * (n₀ + 2 ^ Ej) = (3 ^ Sprev * (n₀ + 2 ^ Ej)) * 3 ^ sprev := by
      rw [hS_eq, Nat.pow_add 3]; ac_rfl
    rw [h3] at h2
    exact Nat.lt_of_mul_lt_mul_right h2
  have hDj_eq : Dj = len2 n₀ - Ej := by
    dsimp only [Dj]
    by_cases h : len2 n₀ ≤ Ej
    · rw [Nat.min_eq_left h]; omega
    · rw [Nat.min_eq_right (by omega)]
  have hS_lt : 2 ^ Sj < 2 * 3 ^ Sprev * 2 ^ Dj := by
    have hn_lt : n₀ < 2 ^ len2 n₀ := (pow2_len2_bounds hn1).2.2
    have hlen_le : len2 n₀ ≤ Ej + Dj := by omega
    have hn_le2 : n₀ < 2 ^ (Ej + Dj) :=
      Nat.lt_of_lt_of_le hn_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hlen_le)
    have hE_le : 2 ^ Ej ≤ 2 ^ (Ej + Dj) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hsum_lt : n₀ + 2 ^ Ej < 2 * 2 ^ (Ej + Dj) := by omega
    have h3pos : 0 < 3 ^ Sprev := Nat.pow_pos (by decide)
    have hR : 3 ^ Sprev * (n₀ + 2 ^ Ej) < 3 ^ Sprev * (2 * 2 ^ (Ej + Dj)) :=
      Nat.mul_lt_mul_of_pos_left hsum_lt h3pos
    have hcomb := Nat.lt_trans hK_lt hR
    have hK_split : 2 ^ Kj = 2 ^ Ej * 2 ^ Sj := by
      rw [← Nat.pow_add 2]; congr 1; omega
    have hR_split : 3 ^ Sprev * (2 * 2 ^ (Ej + Dj)) = 2 ^ Ej * (2 * 3 ^ Sprev * 2 ^ Dj) := by
      rw [Nat.pow_add 2 Ej Dj]; ac_rfl
    rw [hK_split, hR_split] at hcomb
    exact Nat.lt_of_mul_lt_mul_left hcomb
  have h5S : 5 * Sj ≤ 8 * Sprev + 5 * Dj + 4 := by
    have hp5 := pow5_lt_of_lt_r35' hS_lt
    rw [← Nat.pow_mul 2 Sj 5, Nat.mul_pow (2 * 3 ^ Sprev) (2 ^ Dj) 5,
        Nat.mul_pow 2 (3 ^ Sprev) 5, ← Nat.pow_mul 3 Sprev 5, ← Nat.pow_mul 2 Dj 5] at hp5
    have h35 : 3 ^ (Sprev * 5) ≤ 2 ^ (8 * Sprev) := by
      have hb : (3 ^ 5) ^ Sprev ≤ (2 ^ 8) ^ Sprev :=
        Nat.pow_le_pow_left (by decide : 3 ^ 5 ≤ 2 ^ 8) Sprev
      rw [← Nat.pow_mul 3 5 Sprev, ← Nat.pow_mul 2 8 Sprev, Nat.mul_comm 5 Sprev] at hb
      exact hb
    have hlt2 : 2 ^ (Sj * 5) < 2 ^ (8 * Sprev + 5 * Dj + 5) := by
      have hpow_rhs : 2 ^ 5 * 2 ^ (8 * Sprev) * 2 ^ (Dj * 5) =
          2 ^ (8 * Sprev + 5 * Dj + 5) := by
        rw [← Nat.pow_add 2, ← Nat.pow_add 2]; congr 1; omega
      have hle_rhs : 2 ^ 5 * 3 ^ (Sprev * 5) * 2 ^ (Dj * 5) ≤
          2 ^ 5 * 2 ^ (8 * Sprev) * 2 ^ (Dj * 5) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (2 ^ 5) h35)
      rw [← hpow_rhs]
      exact Nat.lt_of_lt_of_le hp5 hle_rhs
    have hexp : Sj * 5 < 8 * Sprev + 5 * Dj + 5 := by
      rcases Nat.lt_or_ge (Sj * 5) (8 * Sprev + 5 * Dj + 5) with hok | hbad
      · exact hok
      · exfalso
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hbad
        omega
    omega
  have hlen2_cap : 5 * len2 xj ≤ 8 * sprev + 9 := by
    have hxj_pos : 1 ≤ xj := by dsimp only [xj]; rw [epochNode_eq_iterT]; exact iterT_pos _ hn1
    have hlen_ge1 : 1 ≤ len2 xj := (pow2_len2_bounds hxj_pos).1
    have hlo2 : 2 ^ (len2 xj - 1) ≤ xj := (pow2_len2_bounds hxj_pos).2.1
    have hlt23 : 2 ^ (len2 xj - 1) < 2 * 3 ^ sprev := Nat.lt_of_le_of_lt hlo2 hband_hi
    have hp5 := pow5_lt_of_lt_r35' hlt23
    rw [← Nat.pow_mul 2 (len2 xj - 1) 5, Nat.mul_pow 2 (3 ^ sprev) 5, ← Nat.pow_mul 3 sprev 5] at hp5
    have h35 : 3 ^ (sprev * 5) ≤ 2 ^ (8 * sprev) := by
      have hb : (3 ^ 5) ^ sprev ≤ (2 ^ 8) ^ sprev :=
        Nat.pow_le_pow_left (by decide : 3 ^ 5 ≤ 2 ^ 8) sprev
      rw [← Nat.pow_mul 3 5 sprev, ← Nat.pow_mul 2 8 sprev, Nat.mul_comm 5 sprev] at hb
      exact hb
    have hlt2 : 2 ^ ((len2 xj - 1) * 5) < 2 ^ (5 + 8 * sprev) := by
      rw [Nat.pow_add 2]
      exact Nat.lt_of_lt_of_le hp5 (Nat.mul_le_mul_left (2 ^ 5) h35)
    have hexp : (len2 xj - 1) * 5 < 5 + 8 * sprev := by
      rcases Nat.lt_or_ge ((len2 xj - 1) * 5) (5 + 8 * sprev) with hok | hbad
      · exact hok
      · exfalso
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hbad
        omega
    omega
  refine ⟨hK_lt, hS_lt, h5S, hlen2_cap, fun hev => ?_⟩
  have hDj0 : Dj = 0 := by omega
  have hS_lt0 : 2 ^ Sj < 2 * 3 ^ Sprev := by simpa [hDj0] using hS_lt
  have h5S0 : 5 * Sj ≤ 8 * Sprev + 4 := by omega
  have h5sp : 5 * sprev ≤ 3 * Sprev + 4 := by omega
  have hlen3_13 : 8 * len3 xj ≤ 3 * Sj + 13 := by
    have hdrop := (iterT_post_even_quota_exponential_drop hn1 hev).1
    rw [← epochNode_eq_iterT j n₀] at hdrop
    have hxj_pos : 1 ≤ xj := by dsimp only [xj]; rw [epochNode_eq_iterT]; exact iterT_pos _ hn1
    have hb3 := pow3_len3_bounds hxj_pos
    have hlen3_1 : 1 ≤ len3 xj := hb3.1
    have hlt_pow : 2 ^ Sj * 3 ^ (len3 xj - 1) < 2 * 3 ^ Sj := by
      have h1 : 2 ^ Sj * 3 ^ (len3 xj - 1) < 2 ^ Sj * (xj + 1) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by decide))
      exact Nat.lt_of_lt_of_le h1 hdrop
    have hp8 := pow8_lt_of_lt_r35 hlt_pow
    rw [Nat.mul_pow (2 ^ Sj) (3 ^ (len3 xj - 1)) 8, ← Nat.pow_mul 2 Sj 8,
        ← Nat.pow_mul 3 (len3 xj - 1) 8, Nat.mul_pow 2 (3 ^ Sj) 8, ← Nat.pow_mul 3 Sj 8] at hp8
    have h35_le_28 : 3 ^ (5 * Sj) ≤ 2 ^ (Sj * 8) := by
      have hb : (3 ^ 5) ^ Sj ≤ (2 ^ 8) ^ Sj :=
        Nat.pow_le_pow_left (by decide : 3 ^ 5 ≤ 2 ^ 8) Sj
      rw [← Nat.pow_mul 3 5 Sj, ← Nat.pow_mul 2 8 Sj, Nat.mul_comm 8 Sj] at hb
      exact hb
    have h28_lt_36 : 2 ^ 8 < 3 ^ 6 := by decide
    have hL : 3 ^ (5 * Sj) * 3 ^ ((len3 xj - 1) * 8) <
        3 ^ (5 * Sj) * 3 ^ (3 * Sj + 6) := by
      have h1 : 3 ^ (5 * Sj) * 3 ^ ((len3 xj - 1) * 8) ≤
          2 ^ (Sj * 8) * 3 ^ ((len3 xj - 1) * 8) :=
        Nat.mul_le_mul_right _ h35_le_28
      have h2 : 2 ^ 8 * 3 ^ (Sj * 8) < 3 ^ 6 * 3 ^ (Sj * 8) :=
        Nat.mul_lt_mul_of_pos_right h28_lt_36 (Nat.pow_pos (by decide))
      have h3 : 3 ^ 6 * 3 ^ (Sj * 8) = 3 ^ (5 * Sj) * 3 ^ (3 * Sj + 6) := by
        rw [← Nat.pow_add 3, ← Nat.pow_add 3]; congr 1; omega
      rw [h3] at h2
      exact Nat.lt_of_le_of_lt h1 (Nat.lt_trans hp8 h2)
    have hcancel := Nat.lt_of_mul_lt_mul_left hL
    have hexp : (len3 xj - 1) * 8 < 3 * Sj + 6 := by
      rcases Nat.lt_or_ge ((len3 xj - 1) * 8) (3 * Sj + 6) with hok | hbad
      · exact hok
      · exfalso
        have := Nat.pow_le_pow_right (by decide : 0 < 3) hbad
        omega
    omega
  exact ⟨hS_lt0, h5S0, h5sp, hlen3_13, by omega⟩

/-! ## Part 2: Global `n₀ < 2 ^ K_j` Unique-Preimage Tower & `InEK` Reverse-Caps -/

/-- **Part 2 (`truncation_tower_scale_invariant_odd_step_reverse_cap`)**:
    For every `2 ≤ j`, `IsOrbitMinimum n₀`, and explicit `InEK (epochTotalTime j n₀) n₀`
    (per Red-Team Caveat 2):
    - **(2a)** Normalized 2D Stérin–Woods preimage-cone law:
      `n₀ < 2 ^ K_j`, `x_j < 3 ^ S_j`, unique mod-`2 ^ K_j` preimage,
      `C_j + n₀ * 3 ^ S_j = 2 ^ K_j * x_j`, denominator-cleared normalized cone defect bounds:
      `3 ^ S_j - 2 ^ S_j ≤ 2 ^ K_j * x_j - n₀ * 3 ^ S_j`,
      `2 ^ S_j * (2 ^ K_j * x_j - n₀ * 3 ^ S_j) ≤ 2 ^ K_j * (3 ^ S_j - 2 ^ S_j) < 2 ^ K_j * 3 ^ S_j`,
      and `n₀ * 2 ^ ((j - 1) * (len2 n₀ - 1)) < 2 * 2 ^ K_j`;
    - **(2b)** Even-fraction reverse cap: `630138897 * E_j < 232565518 * K_j`;
    - **(2c)** Post-even-quota epoch-time reverse cap (`len2 n₀ ≤ E_j`):
      `1987866895 * K_j < 5041111176 * S_{j-1} + 2520555588 ≤ 5041111176 * K_{j-1} + 2520555588`. -/
theorem truncation_tower_scale_invariant_odd_step_reverse_cap {j n₀ : Nat}
    (hj : 2 ≤ j) (horb : IsOrbitMinimum n₀) (hIn : InEK (epochTotalTime j n₀) n₀) :
    let Kj := epochTotalTime j n₀
    let Kprev := epochTotalTime (j - 1) n₀
    let Sj := oddCount Kj n₀
    let Sprev := oddCount Kprev n₀
    let Ej := Kj - Sj
    let Cj := correctionTerm Kj n₀
    let xj := epochNode j n₀
    (n₀ < 2 ^ Kj ∧
      xj < 3 ^ Sj ∧
      (∀ y : Nat, y < 2 ^ Kj → 2 ^ Kj ∣ 3 ^ Sj * y + Cj → y = n₀) ∧
      Cj + n₀ * 3 ^ Sj = 2 ^ Kj * xj ∧
      3 ^ Sj - 2 ^ Sj ≤ 2 ^ Kj * xj - n₀ * 3 ^ Sj ∧
      2 ^ Sj * (2 ^ Kj * xj - n₀ * 3 ^ Sj) ≤ 2 ^ Kj * (3 ^ Sj - 2 ^ Sj) ∧
      2 ^ Sj * (2 ^ Kj * xj - n₀ * 3 ^ Sj) < 2 ^ Kj * 3 ^ Sj ∧
      n₀ * 2 ^ ((j - 1) * (len2 n₀ - 1)) < 2 * 2 ^ Kj) ∧
    (630138897 * Ej < 232565518 * Kj) ∧
    (len2 n₀ ≤ Ej →
      1987866895 * Kj < 5041111176 * Sprev + 2520555588 ∧
      5041111176 * Sprev + 2520555588 ≤ 5041111176 * Kprev + 2520555588) := by
  intro Kj Kprev Sj Sprev Ej Cj xj
  have htower := epoch_cocycle_recursion_and_truncation_tower (m := j) horb hIn
  have htj := htower.2 j (by omega) (Nat.le_refl j)
  dsimp only at htj
  have h2j := htj.2.2.2.2.2 hj
  rcases h2j with ⟨hL_le_Kj, hn0_lt, hx_lt3, huniq, _⟩
  have hn1 : 1 ≤ n₀ := by have := horb.1; omega
  have hKj_pos : 1 ≤ Kj := by
    have hL1 := (pow2_len2_bounds hn1).1
    omega
  have hid := trajectory_identity Kj n₀
  rw [← epochNode_eq_iterT j n₀] at hid
  have hdual_eq : Cj + n₀ * 3 ^ Sj = 2 ^ Kj * xj := by
    dsimp only [Cj, Sj, xj]
    rw [Nat.mul_comm n₀ (3 ^ oddCount Kj n₀)]
    omega
  have hsand := correctionTerm_exact_sandwich Kj n₀
  have hdiff_eq : 2 ^ Kj * xj - n₀ * 3 ^ Sj = Cj := by omega
  have h2S_le_K : 2 ^ Sj * 2 ^ (Kj - Sj) = 2 ^ Kj := by
    have hSK := oddCount_le_k_r35 Kj n₀
    rw [← Nat.pow_add 2]; congr 1; omega
  have hdef_lo : 3 ^ Sj - 2 ^ Sj ≤ 2 ^ Kj * xj - n₀ * 3 ^ Sj := by
    rw [hdiff_eq]; exact hsand.1
  have hdef_hi : 2 ^ Sj * (2 ^ Kj * xj - n₀ * 3 ^ Sj) ≤ 2 ^ Kj * (3 ^ Sj - 2 ^ Sj) := by
    rw [hdiff_eq]
    have hmul := Nat.mul_le_mul_left (2 ^ Sj) hsand.2.1
    have hL : 2 ^ Sj * (2 ^ (Kj - Sj) * (3 ^ Sj - 2 ^ Sj)) =
        2 ^ Kj * (3 ^ Sj - 2 ^ Sj) := by
      rw [← Nat.mul_assoc, h2S_le_K]
    rwa [hL] at hmul
  have hdef_strict : 2 ^ Sj * (2 ^ Kj * xj - n₀ * 3 ^ Sj) < 2 ^ Kj * 3 ^ Sj := by
    have h2S_pos : 0 < 2 ^ Sj := Nat.pow_pos (by decide)
    have h2K_pos : 0 < 2 ^ Kj := Nat.pow_pos (by decide)
    have hsub_lt : 3 ^ Sj - 2 ^ Sj < 3 ^ Sj := by
      have h3pos : 1 ≤ 3 ^ Sj := Nat.pow_pos (by decide)
      omega
    exact Nat.lt_of_le_of_lt hdef_hi (Nat.mul_lt_mul_of_pos_left hsub_lt h2K_pos)
  have hKj_ge_mul : j * (len2 n₀ - 1) ≤ Kj := by
    have hmono : ∀ t : Nat, t * (len2 n₀ - 1) ≤ epochTotalTime t n₀ := by
      intro t
      induction t with
      | zero => simp [epochTotalTime]
      | succ t ih =>
        simp only [epochTotalTime]
        have hxt_ge : n₀ ≤ epochNode t n₀ := by
          rw [epochNode_eq_iterT]; exact horb.2 _
        have hl := len2_mono hxt_ge
        have hstep : len2 n₀ - 1 ≤ epochStep (epochNode t n₀) := by
          unfold epochStep; omega
        have hmul : (t + 1) * (len2 n₀ - 1) = t * (len2 n₀ - 1) + (len2 n₀ - 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
    exact hmono j
  have hpow_n0_cap : n₀ * 2 ^ ((j - 1) * (len2 n₀ - 1)) < 2 * 2 ^ Kj := by
    have hn_lt := (pow2_len2_bounds hn1).2.2
    have hL1 := (pow2_len2_bounds hn1).1
    have hmul : n₀ * 2 ^ ((j - 1) * (len2 n₀ - 1)) <
        2 ^ len2 n₀ * 2 ^ ((j - 1) * (len2 n₀ - 1)) :=
      Nat.mul_lt_mul_of_pos_right hn_lt (Nat.pow_pos (by decide))
    have hexp : len2 n₀ + (j - 1) * (len2 n₀ - 1) = 1 + j * (len2 n₀ - 1) := by
      have hj1 : j = (j - 1) + 1 := by omega
      conv => rhs; rw [hj1, Nat.add_mul, Nat.one_mul]
      omega
    rw [← Nat.pow_add 2, hexp, Nat.pow_add 2, Nat.pow_one] at hmul
    have hle : 2 * 2 ^ (j * (len2 n₀ - 1)) ≤ 2 * 2 ^ Kj :=
      Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0 < 2) hKj_ge_mul)
    exact Nat.lt_of_lt_of_le hmul hle
  have hdens := (inEK_universal_16digit_odd_density hIn hKj_pos (Nat.le_refl Kj)).2.2.2
  have hSj_le_Kj : Sj ≤ Kj := oddCount_le_k_r35 Kj n₀
  have h2b : 630138897 * Ej < 232565518 * Kj := by
    have hsub : Ej = Kj - Sj := rfl
    omega
  refine ⟨⟨hn0_lt, hx_lt3, huniq, hdual_eq, hdef_lo, hdef_hi, hdef_strict, hpow_n0_cap⟩, h2b, ?_⟩
  intro hev
  have hpart1 := (truncation_tower_unconditional_reverse_cap horb.1 (by omega : 1 ≤ j)).2.2.2.2 hev
  have h5S : 5 * Sj ≤ 8 * Sprev + 4 := hpart1.2.1
  have hmul5 : 5 * (397573379 * Kj) < 5 * (630138897 * Sj) :=
    Nat.mul_lt_mul_of_pos_left hdens (by decide)
  have hL : 5 * (397573379 * Kj) = 1987866895 * Kj := by ac_rfl
  have hR : 5 * (630138897 * Sj) = 630138897 * (5 * Sj) := by ac_rfl
  rw [hL, hR] at hmul5
  have hbound : 630138897 * (5 * Sj) ≤ 630138897 * (8 * Sprev + 4) :=
    Nat.mul_le_mul_left 630138897 h5S
  have hR2 : 630138897 * (8 * Sprev + 4) = 5041111176 * Sprev + 2520555588 := by
    rw [Nat.mul_add]
    have c1 : 630138897 * (8 * Sprev) = 5041111176 * Sprev := by ac_rfl
    have c2 : 630138897 * 4 = 2520555588 := by decide
    rw [c1, c2]
  have hSprev_le : Sprev ≤ Kprev := oddCount_le_k_r35 Kprev n₀
  have h2c1 : 1987866895 * Kj < 5041111176 * Sprev + 2520555588 := by omega
  have h2c2 : 5041111176 * Sprev + 2520555588 ≤ 5041111176 * Kprev + 2520555588 := by
    have := Nat.mul_le_mul_left 5041111176 hSprev_le
    omega
  exact ⟨h2c1, h2c2⟩

end CollatzResearch
