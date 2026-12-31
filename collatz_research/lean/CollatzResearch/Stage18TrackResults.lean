import CollatzResearch.Stage17TrackResults
import CollatzResearch.SeedLocalization
import CollatzResearch.CollatzSRS

/-!
# Stage 18 Division 4: Admitted Tracks M–Q `No-Go #24`–`#27` & `Meta-No-Go (Track Q)` (`Stage18TrackResults.lean`)

Pure-`Init` Lean `v4.14.0` formalization (zero Mathlib, zero `sorry`, zero `admit`, zero `axiom`,
zero `native_decide`, zero `ofReduceBool`) of `ADMITTED_FOR_LEAN.lean_s18_results`
(`theory/46RT_ADMISSION_VERDICT.md`), enforcing all Red-Team mandatory repairs (**M-1**, **N-1**,
**P-1**, **Q1**, **Q2**, **Q3**):

1. **`No-Go #24` (Track M — Wide-Ratio Zero-Leakage Flow Obstruction)**:
   - Bottom-anchor orbit-survival equivalence on `[Y, X]` and step-growth ceiling
     `2^L * (T^L(n) + 1) ≤ 3^L * (n + 1)` forcing `2^L > Y^17 > floor(Y/2)` for `X ≥ 2*Y^11`
     (at most one residue mod `2^L` in `[Y, floor(3Y/2)]`);
   - Concrete finite-horizon witness `(Y=21, a=31, X=4615)` and unconditional wide-ratio
     embeddings `S^*_{wr-emb}(K, M, Y)` for all `K ≥ 7, M ≥ 120, Y ∈ [2, M*2^K - 1]` preserving
     pairwise disjointness, strict zero-leakage forward closure with sole exit `{u_{m^*}} ⊆ W_top(X)`,
     backward affine closure, `upBranchBudget` + general `CWCert` `upMacroTreeBudget` containment,
     tree degree conservation `|S_0| = |S_2| + 1`, and sublinear ceiling `|S| * M ≤ 24 * X`;
   - Pure-`Init` `O2.5` collapse `W_f → EDivEmpty`;
   - Zero flow-density collision at `Y = floor(log_2 X)` against `11/49`, `16/25`, `21/25`
     (**Erratum M-1**: true `natFloorLog2 X`, NOT `bitLength X = natFloorLog2 X + 1`);
   - Unconditional bottom-anchored wide-ratio families on `T_pert` (all even `P ≥ 4`, tree degree
     conservation `|S_0| = |S_2| + 2*|S_3| + 1`) and `5n+1` (`n=7, Y=7`, **Erratum M-1**: `487`
     transitions inside `[7, 2^60]`, `488` orbit states, exiting `> 2^60` at step `488`).

2. **`No-Go #25` (Track N — Bilinear Exponential-Sum, `L^2` Parseval, Large-Sieve & Turán–Kubilius Obstruction)**:
   - Parseval energy floor `E_{≠0}^{(2)}(m) ≥ 3^m / φ(3^m) - 1 = 1/2`, `ℓ^{4/3} ≥ E_{≠0}^{(2)}`,
     and exact rational hierarchical Horner DP values for `m = 1..5`;
   - Mixed `2^k × 3^m` bilinear kernel fiber diagonalization, centered Rayleigh non-contraction
     `||K_{k,m}^{≠0}||_op^2 ≥ 2*3^m*c_1*c_2 / ((c_1+c_2)*2^k) > 1` (whenever `3^m*c_2 > 2^k` and `c_2 ≤ c_1`),
     and `R_k^{(0)}` conditioning amplification;
   - Additive & multiplicative large-sieve square-root cancellation ceilings
     (`LS_kappa7 ≤ 129114/1000000`, `LS_RMS_half ≤ 181038/1000000`, `CS_ideal_36 ≤ 306574/1000000`,
     `Mult_LS_2k ≤ 25023/1000000`) and minimax domination `1 - θ*δ > (1 - θ)*β_up` across all `θ ∈ [0, 1]`,
     `β_up ≤ 21/25`;
   - Turán–Kubilius variance floor `4 * |S| * Δ^2 * k ≤ N`;
   - Exact `3n-1` mirror isospectrality `Φ_{k,m}^-(x_2) ≡ -Φ_{k,m}^+(-x_2) (mod 3^m)` and
     **Erratum N-1** stabilized `5n+1 A_{18}^{(5)}[1..500]` (`h ≥ 85`: `|S| = 343`, `E_+(S) = 19,970,619`,
     with `269, 215, 430` dropping below `18` at steps `81, 83, 84`).

3. **`No-Go #26` (Track O — Non-Archimedean `p`-Adic LFL & Multi-Block Algebraic Elimination Obstruction)**:
   - Integrated `B`-block elimination `3^{S_B}*u_0 - 2^{A_B}*u_B = ∓ K_B`, `2 ∤ K_B`, prefix collapse,
     `K_B ≥ 3^{S_B - r_0}*(2^{e_0} - 1)` Archimedean gap non-shrinkage, `3`-adic parity dichotomy &
     small-`u_{i+1} < 2*3^{r_i}` lock (bundled inside `No-Go #26`, never standalone O1/O2);
   - Constructive `B`-block `2`-adic modular lifting defeating any polynomial `p`-adic LFL ceiling
     `PadicLFLObstruction C A` at `p = 2` and `p = 3`;
   - Concrete positive-entropy `NeverBelow` witnesses (`L10_B4_3n1`, `Grow_B6_3n1`, `L10_B3_3nm1`,
     `L20_B3_3nm1`) + triple controls (`3n-1`, `5n+1`, `ℚ ∩ ℤ_{(2)}`, `T_pert`).

4. **`No-Go #27` (Track P — Noncommutative Affine Monoid, `BS(2,3)` Collapse, Automaton Nuclei & Graph `C^*`-Algebra Obstruction)**:
   - Exact `M_+` affine composition `3^S * g_w^+(x) = 2^L * x - C_L^+(w)`, `v_2(ΔC) = j_0` freeness
     (**Erratum P-1**: `574` same-`(L, S)` pairs is for `L ≤ 6`; `L ≤ 8` has `8533`), `ℕ^+` congruence
     domains, metabelian `G_+` commutator relations, non-Hopfian `BS(2,3)` quotient relations,
     `BS(1,2)` distortion, and `ι(x) = -x` triple-control conjugacy;
   - Carry-nucleus contraction outside `{-1..a}`, `Φ_±` mod-`2^k` bijections & conjugacy, and `ℕ^+`
     Cuntz partition `2ℕ^+ ⊔ (2ℕ_{≥0} + 1) = ℕ^+` across `3n+1`, `3n-1`, `5n+1`, `ℚ ∩ ℤ_{(2)}`;
   - Mod-`2^k` `2`-to-`1` preimage uniqueness, explicit weighted step-transfer matrices
     `A_K^± := P_{2^{-1}} + (1/3)*P_{(3r ± 1)/2}` and `A_{5,K}` (**Erratum P-1**) with `3*A_K^±*1 = 4*1`
     & `5*A_{5,K}*1 = 6*1`, `E_K^+ ≅ E_K^-`, rationalized `KMS_β` ordering brackets, and `S^*_{lf}(7, 120)`
     / `T_pert` finite realizations.

5. **`Meta-No-Go (Track Q)` (`unified_half1_meta_obstruction_W1_W6` + `W1`–`W6` 6-Axis Separation Lattice)**:
   - `M_{23×6}` (`rank_Q = rank_GF2 = 6`), `I_6` separation, `No-Go #24`–`#27` cross-index,
     `Half1ProofSchema`, `WitnessAxis`, `AxisBlind`, `SchemaSoundForAxis`,
     `unified_half1_meta_obstruction_W1_W6`, non-vacuity witnesses on all 6 axes, and strict
     `PointwiseMode` vs `DivergencePremiseMode` separation at `m_0 = 4091`;
   - Enforces **Erratum Q1** (`1 ≤ L ∧ 1 ≤ n₀` in `AxisBlind S .W6_PosEntropyPrefix .DivergencePremiseMode`),
     **Erratum Q2** (`∀ m ∈ topChannelAntichain M K, S.winPred ... (sLeakFree m M K)` in `.W5_ZeroLeakageWindow`),
     and **Erratum Q3** (`No-Go #5` (`C31`, `37B:229`) vs `ResidueBlindnessBarrier.lean:660` (`C30`);
     `TransferBarrierMinus.lean:1683` is `W1`-only; `fiveNPlus1_cycle_13` has minimum `13` and compressed `T5` period `7`, `21` SRS steps).
-/

namespace CollatzResearch

/-! ## Shared Pure-`Init` Helpers -/

private theorem s18_iterT_add (a b n : Nat) : iterT (a + b) n = iterT b (iterT a n) := by
  induction a generalizing n with
  | zero => simp [iterT]
  | succ a ih => rw [Nat.succ_add, iterT, iterT, ih]

private theorem s18_iterTMinus_add (a b n : Nat) :
    iterTMinus (a + b) n = iterTMinus b (iterTMinus a n) := by
  induction a generalizing n with
  | zero => simp [iterTMinus]
  | succ a ih => rw [Nat.succ_add, iterTMinus, iterTMinus, ih]

private theorem s18_iterT5_add (a b n : Nat) :
    iterT5 (a + b) n = iterT5 b (iterT5 a n) := by
  induction a generalizing n with
  | zero => simp [iterT5]
  | succ a ih => rw [Nat.succ_add, iterT5, iterT5, ih]

private theorem s18_iterTPert_add (P a b n : Nat) :
    iterTPert P (a + b) n = iterTPert P b (iterTPert P a n) := by
  induction a generalizing n with
  | zero => simp [iterTPert]
  | succ a ih => rw [Nat.succ_add, iterTPert, iterTPert, ih]

private theorem s18_iterTPert_succ_right (P k n : Nat) :
    iterTPert P (k + 1) n = TPert P (iterTPert P k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simpa [iterTPert] using ih (TPert P n)

private theorem s18_iterT5_succ_right (k n : Nat) :
    iterT5 (k + 1) n = T5 (iterT5 k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simpa [iterT5] using ih (T5 n)

private theorem s18_pow2_pos (k : Nat) : 0 < 2 ^ k := Nat.pow_pos (by decide)
private theorem s18_pow3_pos (k : Nat) : 0 < 3 ^ k := Nat.pow_pos (by decide)

private theorem s18_pow3_odd (k : Nat) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

private theorem s18_nat_exists_least (P : Nat → Prop) (hEx : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, m < n → ¬ P m := by
  obtain ⟨N, hN⟩ := hEx
  induction N using Nat.strongRecOn with
  | ind N ih =>
    cases Classical.em (∃ m, m < N ∧ P m) with
    | inl hlt =>
      rcases hlt with ⟨m, hm, hPm⟩
      exact ih m hm hPm
    | inr hnone =>
      exact ⟨N, hN, fun m hm hPm => hnone ⟨m, hm, hPm⟩⟩

private theorem s18_pow_lt_pow_left {a b q : Nat} (hab : a < b) (hq : 1 ≤ q) : a ^ q < b ^ q := by
  by_cases ha0 : a = 0
  · subst ha0
    have hq_eq : q = (q - 1) + 1 := by omega
    rw [hq_eq, Nat.pow_succ, Nat.mul_zero]
    exact Nat.pow_pos (by omega)
  · induction q with
    | zero => omega
    | succ q ih =>
      cases q with
      | zero => simpa using hab
      | succ q' =>
        have hih := ih (by omega)
        rw [Nat.pow_succ a (q' + 1), Nat.pow_succ b (q' + 1)]
        have hpos : 0 < b ^ (q' + 1) := Nat.pow_pos (by omega)
        have h1 : a ^ (q' + 1) * a < b ^ (q' + 1) * a := Nat.mul_lt_mul_of_pos_right hih (by omega)
        have h2 : b ^ (q' + 1) * a < b ^ (q' + 1) * b := Nat.mul_lt_mul_of_pos_left hab hpos
        exact Nat.lt_trans h1 h2

private theorem s18_pow_lt_cancel_left {a b q : Nat} (_hq : 1 ≤ q) (h : a ^ q < b ^ q) : a < b := by
  apply Classical.byContradiction
  intro hnot
  have hle : b ≤ a := by omega
  have hpow : b ^ q ≤ a ^ q := Nat.pow_le_pow_left hle q
  omega

private theorem s18_nodup_sublist_len_le : ∀ l₁ l₂ : List Nat,
    l₁.Nodup → (∀ z ∈ l₁, z ∈ l₂) → l₁.length ≤ l₂.length := by
  intro l₁
  induction l₁ with
  | nil => intro _ _ _; simp
  | cons a rest ih =>
    intro l₂ hnd hsub
    rw [List.Nodup, List.pairwise_cons] at hnd
    have ha_mem : a ∈ l₂ := hsub a (List.mem_cons_self _ _)
    have hrest_sub : ∀ z ∈ rest, z ∈ l₂.erase a := fun z hz =>
      (List.mem_erase_of_ne (fun heq => hnd.1 z hz heq.symm)).mpr
        (hsub z (List.mem_cons_of_mem _ hz))
    have hle := ih (l₂.erase a) hnd.2 hrest_sub
    have hlen_erase : (l₂.erase a).length = l₂.length - 1 := List.length_erase_of_mem ha_mem
    have hpos : 0 < l₂.length := List.length_pos_of_mem ha_mem
    simp only [List.length_cons]
    omega

private theorem s18_nodup_append {l₁ l₂ : List Nat}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hdisj : ∀ z ∈ l₁, z ∉ l₂) :
    (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => simpa using h₂
  | cons a l₁ ih =>
    rw [List.Nodup, List.pairwise_cons] at h₁
    have htail := ih h₁.2 (fun z hz => hdisj z (List.mem_cons_of_mem _ hz))
    rw [List.cons_append, List.Nodup, List.pairwise_cons]
    refine ⟨fun z hz heq => ?_, htail⟩
    rcases List.mem_append.mp hz with hz1 | hz2
    · exact h₁.1 z hz1 heq
    · subst heq; exact hdisj a (List.mem_cons_self _ _) hz2

private theorem s18_nodup_filter {α : Type} (p : α → Bool) :
    ∀ l : List α, l.Nodup → (l.filter p).Nodup := by
  intro l hl
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.Nodup, List.pairwise_cons] at hl
    have hsub := ih hl.2
    simp only [List.filter_cons]
    split
    · rw [List.Nodup, List.pairwise_cons]
      refine ⟨fun x hx heq => ?_, hsub⟩
      rw [List.mem_filter] at hx
      exact hl.1 x hx.1 heq
    · exact hsub

private theorem s18_mod_pow3_of_le {a b x : Nat} (hab : a ≤ b) :
    (x % 3 ^ b) % 3 ^ a = x % 3 ^ a := by
  have hdvd : 3 ^ a ∣ 3 ^ b := by
    refine ⟨3 ^ (b - a), ?_⟩
    rw [← Nat.pow_add, Nat.add_sub_cancel' hab]
  exact Nat.mod_mod_of_dvd x hdvd

/-! ## Section 1: `No-Go #24` (Track M — Wide-Ratio Zero-Leakage Flow Obstruction) -/

/-- Pure-`Init` true `⌊log₂ X⌋` (`0` for `X = 0`, otherwise the unique `k` with `2^k ≤ X < 2^(k+1)`).
    Enforces **Erratum M-1**: `natFloorLog2 X` is strictly smaller by `1` than `natBitLength X = natFloorLog2 X + 1`. -/
def natFloorLog2Aux (fuel x : Nat) : Nat :=
  match fuel with
  | 0 => 0
  | fuel' + 1 => if x < 2 then 0 else 1 + natFloorLog2Aux fuel' (x / 2)

def natFloorLog2 (x : Nat) : Nat :=
  natFloorLog2Aux (x + 1) x

def natBitLength (x : Nat) : Nat :=
  if x = 0 then 0 else natFloorLog2 x + 1

private theorem natFloorLog2Aux_spec : ∀ (fuel x : Nat),
    x < fuel → 1 ≤ x →
    2 ^ natFloorLog2Aux fuel x ≤ x ∧ x < 2 ^ (natFloorLog2Aux fuel x + 1) := by
  intro fuel
  induction fuel with
  | zero => intro x h _; omega
  | succ fuel ih =>
    intro x hlt hx
    unfold natFloorLog2Aux
    by_cases hx2 : x < 2
    · simp only [hx2, ↓reduceIte]
      have hx1 : x = 1 := by omega
      subst hx1; decide
    · simp only [hx2, ↓reduceIte]
      have hx2_ge : 2 ≤ x := by omega
      have hdiv_lt : x / 2 < fuel := by omega
      have hdiv_pos : 1 ≤ x / 2 := by omega
      obtain ⟨hlo, hhi⟩ := ih (x / 2) hdiv_lt hdiv_pos
      have hpow1 : 2 ^ (1 + natFloorLog2Aux fuel (x / 2)) = 2 * 2 ^ natFloorLog2Aux fuel (x / 2) := by
        rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
      have hpow2 : 2 ^ (1 + natFloorLog2Aux fuel (x / 2) + 1) =
          2 * 2 ^ (natFloorLog2Aux fuel (x / 2) + 1) := by
        rw [Nat.add_assoc, Nat.add_comm 1 (natFloorLog2Aux fuel (x / 2) + 1), Nat.pow_succ, Nat.mul_comm]
      rw [hpow1, hpow2]
      omega

theorem natFloorLog2_spec {x : Nat} (hx : 1 ≤ x) :
    2 ^ natFloorLog2 x ≤ x ∧ x < 2 ^ (natFloorLog2 x + 1) :=
  natFloorLog2Aux_spec (x + 1) x (Nat.lt_succ_self x) hx

/-- **Erratum M-1 Verification**: Exact `natFloorLog2 X` values across all 5 table rows from `46M`
    (distinct from `X.bit_length()` = `natFloorLog2 X + 1`). -/
theorem nogo24_erratum_m1_floor_log2_table :
    natFloorLog2 262438 = 18 ∧ natBitLength 262438 = 19 ∧
    natFloorLog2 4782967 = 22 ∧ natBitLength 4782967 = 23 ∧
    natFloorLog2 21257638 = 24 ∧ natBitLength 21257638 = 25 ∧
    natFloorLog2 191318758 = 27 ∧ natBitLength 191318758 = 28 ∧
    natFloorLog2 6003785411879964838 = 62 ∧ natBitLength 6003785411879964838 = 63 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | (have h := natFloorLog2_spec (x := 6003785411879964838) (by decide);
       have h62 : 2 ^ 62 ≤ 6003785411879964838 := by decide;
       have h63 : 6003785411879964838 < 2 ^ 63 := by decide;
       by_cases hlt : natFloorLog2 6003785411879964838 < 62
       · have hp : 2 ^ (natFloorLog2 6003785411879964838 + 1) ≤ 2 ^ 62 :=
           Nat.pow_le_pow_right (by decide) hlt
         omega
       · by_cases hgt : 62 < natFloorLog2 6003785411879964838
         · have hp : 2 ^ 63 ≤ 2 ^ natFloorLog2 6003785411879964838 :=
             Nat.pow_le_pow_right (by decide) hgt
           omega
         · simp [natBitLength]; omega)
    | decide

/-- **Track M (`No-Go #24` Part 1): Bottom-Anchor Orbit-Survival Equivalence & Step-Growth Ceiling**:
    1. Any strictly zero-leakage forward-closed set `S ⊆ [Y, X]` meeting `[Y, ⌊3Y/2⌋]` at `a ∈ S`
       either keeps `a`'s entire forward orbit inside `S ∩ [Y, X]` forever, or exits via a unique
       first `t*` with `T^{t*}(a) ∈ W_top(X)` and `T^{t*+1}(a) > X`.
    2. Exact step-growth ceiling `2^L * (T^L(n) + 1) ≤ 3^L * (n + 1)` for all `n, L`.
    3. For `Y ≥ 2`, `X ≥ 2 * Y^11`, and `a ∈ [Y, ⌊3Y/2⌋]` exiting `T^L(a) > X`, we get
       `2^L * (X + 2) ≤ 3^L * (⌊3Y/2⌋ + 1)` and `Y^17 < 2^L` (hence `⌊Y/2⌋ < 2^L`), leaving
       at most one residue modulo `2^L` inside `[Y, ⌊3Y/2⌋]`. -/
theorem nogo24_orbit_survival_and_step_ceiling :
    (∀ (Y X : Nat) (S : List Nat) (a : Nat),
      2 ≤ Y → Y < X →
      (∀ n ∈ S, Y ≤ n ∧ n ≤ X) →
      (∀ n ∈ S, T n ≤ X → T n ∈ S) →
      a ∈ S → Y ≤ a → a ≤ 3 * Y / 2 →
      (∀ t : Nat, iterT t a ∈ S ∧ Y ≤ iterT t a ∧ iterT t a ≤ X) ∨
      (∃ tStar : Nat,
        iterT tStar a ∈ S ∧ inWTop X (iterT tStar a) ∧ X < iterT (tStar + 1) a ∧
        ∀ t : Nat, t ≤ tStar → iterT t a ∈ S ∧ Y ≤ iterT t a ∧ iterT t a ≤ X)) ∧
    (∀ L n : Nat, 2 ^ L * (iterT L n + 1) ≤ 3 ^ L * (n + 1)) ∧
    (∀ Y X L a : Nat,
      2 ≤ Y → 2 * Y ^ 11 ≤ X → Y ≤ a → a ≤ 3 * Y / 2 → X < iterT L a →
      2 ^ L * (X + 2) ≤ 3 ^ L * (3 * Y / 2 + 1) ∧ Y ^ 17 < 2 ^ L ∧ Y / 2 < 2 ^ L) ∧
    (∀ Y L a b : Nat,
      Y / 2 < 2 ^ L → Y ≤ a → a ≤ 3 * Y / 2 → Y ≤ b → b ≤ 3 * Y / 2 →
      a % 2 ^ L = b % 2 ^ L → a = b) := by
  have hstep_ceil : ∀ L n : Nat, 2 ^ L * (iterT L n + 1) ≤ 3 ^ L * (n + 1) := by
    intro L
    induction L with
    | zero => intro n; simp [iterT]
    | succ L ih =>
      intro n
      rw [iterT_succ_right, Nat.pow_succ 2 L, Nat.pow_succ 3 L]
      have h1 : 2 * (T (iterT L n) + 1) ≤ 3 * (iterT L n + 1) := by
        unfold T
        split <;> omega
      have h2 := Nat.mul_le_mul_left (2 ^ L) h1
      have h3 : 2 ^ L * (2 * (T (iterT L n) + 1)) = 2 ^ L * 2 * (T (iterT L n) + 1) := by ac_rfl
      have h4 : 2 ^ L * (3 * (iterT L n + 1)) = 3 * (2 ^ L * (iterT L n + 1)) := by ac_rfl
      have h5 : 3 * (2 ^ L * (iterT L n + 1)) ≤ 3 * (3 ^ L * (n + 1)) := Nat.mul_le_mul_left 3 (ih n)
      have h6 : 3 * (3 ^ L * (n + 1)) = 3 ^ L * 3 * (n + 1) := by ac_rfl
      omega
  refine ⟨?_, hstep_ceil, ?_, ?_⟩
  · intro Y X S a hY hYX hS_box hS_closed ha_mem ha_lo ha_hi
    by_cases hstay : ∀ t : Nat, iterT t a ∈ S
    · exact Or.inl (fun t => ⟨hstay t, hS_box _ (hstay t)⟩)
    · have hEx : ∃ t : Nat, iterT t a ∉ S := by
        apply Classical.byContradiction
        intro hno
        exact hstay (fun t => Classical.byContradiction (fun h => hno ⟨t, h⟩))
      obtain ⟨t1, ht1_out, ht1_least⟩ := s18_nat_exists_least (fun t => iterT t a ∉ S) hEx
      have ht1_pos : 1 ≤ t1 := by
        cases t1 with
        | zero => simp [iterT] at ht1_out; exact absurd ha_mem ht1_out
        | succ _ => omega
      let tStar := t1 - 1
      have htStar_in : iterT tStar a ∈ S := by
        apply Classical.byContradiction
        intro hno
        exact ht1_least tStar (by omega) hno
      have ht1_eq : tStar + 1 = t1 := by omega
      have hT_gt : X < iterT (tStar + 1) a := by
        apply Classical.byContradiction
        intro hle
        have hle' : iterT (tStar + 1) a ≤ X := by omega
        rw [iterT_succ_right] at hle'
        have hin := hS_closed (iterT tStar a) htStar_in hle'
        rw [← iterT_succ_right, ht1_eq] at hin
        exact ht1_out hin
      have hu_box := hS_box _ htStar_in
      have hu_odd : iterT tStar a % 2 = 1 := by
        by_cases hev : iterT tStar a % 2 = 0
        · have hTev : T (iterT tStar a) = iterT tStar a / 2 := by unfold T; simp [hev]
          rw [iterT_succ_right] at hT_gt
          omega
        · omega
      have hu_wtop : inWTop X (iterT tStar a) := by
        refine ⟨?_, hu_box.2, hu_odd⟩
        rw [iterT_succ_right] at hT_gt
        have hTu : T (iterT tStar a) = (3 * iterT tStar a + 1) / 2 := by
          unfold T; simp [hu_odd]
        omega
      refine Or.inr ⟨tStar, htStar_in, hu_wtop, hT_gt, fun t ht => ?_⟩
      have htin : iterT t a ∈ S := by
        apply Classical.byContradiction
        intro hno
        exact ht1_least t (by omega) hno
      exact ⟨htin, hS_box _ htin⟩
  · intro Y X L a hY hXY ha_lo ha_hi hX_lt
    have hceil := hstep_ceil L a
    have hL_pos : 1 ≤ L := by
      cases L with
      | zero =>
        simp only [iterT] at hX_lt
        have hY11 : Y ≤ Y ^ 11 := by
          calc Y = Y ^ 1 := (Nat.pow_one Y).symm
            _ ≤ Y ^ 11 := Nat.pow_le_pow_right (by omega) (by decide)
        omega
      | succ _ => omega
    have ha_le_3Y : 3 * Y / 2 + 1 ≤ 2 * Y := by omega
    have hX2_le : X + 2 ≤ iterT L a + 1 := by omega
    have h1 : 2 ^ L * (X + 2) ≤ 2 ^ L * (iterT L a + 1) := Nat.mul_le_mul_left _ hX2_le
    have h2 : 3 ^ L * (a + 1) ≤ 3 ^ L * (3 * Y / 2 + 1) := Nat.mul_le_mul_left _ (by omega)
    have hmain : 2 ^ L * (X + 2) ≤ 3 ^ L * (3 * Y / 2 + 1) := Nat.le_trans h1 (Nat.le_trans hceil h2)
    have h2LY10_lt_3L : 2 ^ L * Y ^ 10 < 3 ^ L := by
      have h32 : 3 ^ L * (3 * Y / 2 + 1) ≤ 3 ^ L * (2 * Y) := Nat.mul_le_mul_left _ ha_le_3Y
      have h2Y11 : 2 ^ L * (2 * Y ^ 11 + 2) ≤ 2 ^ L * (X + 2) := Nat.mul_le_mul_left _ (by omega)
      have hcmp : 2 ^ L * (2 * Y ^ 11 + 2) ≤ 3 ^ L * (2 * Y) :=
        Nat.le_trans h2Y11 (Nat.le_trans hmain h32)
      have hY11 : Y ^ 11 = Y ^ 10 * Y := Nat.pow_succ Y 10
      have h2pos : 0 < 2 ^ L := s18_pow2_pos L
      have hlt_2Y : 2 ^ L * (2 * Y ^ 11) < 3 ^ L * (2 * Y) := by
        have hadd : 2 ^ L * (2 * Y ^ 11) + 2 ^ L * 2 = 2 ^ L * (2 * Y ^ 11 + 2) := (Nat.mul_add _ _ _).symm
        omega
      have hstrict : 2 ^ L * Y ^ 10 * (2 * Y) < 3 ^ L * (2 * Y) := by
        have ha1 : 2 ^ L * Y ^ 10 * (2 * Y) = 2 ^ L * (2 * (Y ^ 10 * Y)) := by ac_rfl
        rw [ha1, ← hY11]
        exact hlt_2Y
      exact Nat.lt_of_mul_lt_mul_right hstrict
    have h3_17_lt_2_27 : 3 ^ 17 < 2 ^ 27 := by decide
    have hpow17 : (2 ^ L * Y ^ 10) ^ 17 < (3 ^ L) ^ 17 := s18_pow_lt_pow_left h2LY10_lt_3L (by decide)
    have h3_2_L : (3 ^ L) ^ 17 < (2 ^ L) ^ 27 := by
      rw [← Nat.pow_mul, Nat.mul_comm L 17, Nat.pow_mul,
          ← Nat.pow_mul 2 L 27, Nat.mul_comm L 27, Nat.pow_mul 2 27 L]
      exact s18_pow_lt_pow_left h3_17_lt_2_27 hL_pos
    have hchain : (2 ^ L) ^ 17 * (Y ^ 17) ^ 10 < (2 ^ L) ^ 17 * (2 ^ L) ^ 10 := by
      have hL1 : (2 ^ L) ^ 17 * (Y ^ 17) ^ 10 = (2 ^ L * Y ^ 10) ^ 17 := by
        rw [Nat.mul_pow, ← Nat.pow_mul Y 17 10, Nat.mul_comm 17 10, Nat.pow_mul Y 10 17]
      have hR1 : (2 ^ L) ^ 17 * (2 ^ L) ^ 10 = (2 ^ L) ^ 27 := by rw [← Nat.pow_add]
      rw [hL1, hR1]
      exact Nat.lt_trans hpow17 h3_2_L
    have hY170_lt : (Y ^ 17) ^ 10 < (2 ^ L) ^ 10 := Nat.lt_of_mul_lt_mul_left hchain
    have hY17_lt : Y ^ 17 < 2 ^ L := s18_pow_lt_cancel_left (by decide) hY170_lt
    have hY_le_Y17 : Y / 2 < Y ^ 17 := by
      have hY_le : Y ≤ Y ^ 17 := by
        calc Y = Y ^ 1 := (Nat.pow_one Y).symm
          _ ≤ Y ^ 17 := Nat.pow_le_pow_right (by omega) (by decide)
      omega
    exact ⟨hmain, hY17_lt, Nat.lt_trans hY_le_Y17 hY17_lt⟩
  · intro Y L a b h2L ha1 ha2 hb1 hb2 hmod
    have hdvd_eq : ∀ u v : Nat, u ≤ v → v - u < 2 ^ L → u % 2 ^ L = v % 2 ^ L → u = v := by
      intro u v huv hlt hmd
      have h2L_pos : 0 < 2 ^ L := s18_pow2_pos L
      have hdu := Nat.div_add_mod u (2 ^ L)
      have hdv := Nat.div_add_mod v (2 ^ L)
      have hq : u / 2 ^ L ≤ v / 2 ^ L := by
        apply Classical.byContradiction; intro hnot
        have h1 : v / 2 ^ L + 1 ≤ u / 2 ^ L := by omega
        have h2 := Nat.mul_le_mul_left (2 ^ L) h1
        rw [Nat.mul_add, Nat.mul_one] at h2
        have hm := Nat.mod_lt v h2L_pos
        omega
      have hdiff : v - u = 2 ^ L * (v / 2 ^ L - u / 2 ^ L) := by
        rw [Nat.mul_sub_left_distrib]
        omega
      cases hq0 : v / 2 ^ L - u / 2 ^ L with
      | zero => rw [hq0, Nat.mul_zero] at hdiff; omega
      | succ k =>
        have hge : 2 ^ L ≤ v - u := by rw [hdiff, hq0]; exact Nat.le_mul_of_pos_right _ (by omega)
        omega
    by_cases hab : a ≤ b
    · exact hdvd_eq a b hab (by omega) hmod
    · exact (hdvd_eq b a (by omega) (by omega) hmod.symm).symm

private theorem inSSyn_bounds_and_path_s18 {b Y x n : Nat} (h : InSSyn b Y x n) :
    Y ≤ n ∧ n ≤ x ∧ ∃ t : Nat, iterT t n = b ∧ ∀ s : Nat, s ≤ t → Y ≤ iterT s n ∧ iterT s n ≤ x := by
  induction h with
  | base hYb hbx =>
    refine ⟨hYb, hbx, 0, rfl, fun s hs => ?_⟩
    have hs0 : s = 0 := by omega
    subst hs0
    exact ⟨hYb, hbx⟩
  | @double y _ h2y ih =>
    rcases ih with ⟨_, _, t, ht_eq, ht_ge⟩
    have hT2y : T (2 * y) = y := T_even y
    refine ⟨by omega, h2y, t + 1, ?_, fun s hs => ?_⟩
    · simp only [iterT, hT2y, ht_eq]
    · cases s with
      | zero => simp only [iterT]; exact ⟨by omega, h2y⟩
      | succ s' => simp only [iterT, hT2y]; exact ht_ge s' (by omega)
  | @predOdd y _ hymod hyceil ih =>
    rcases ih with ⟨_, hyx, t, ht_eq, ht_ge⟩
    let q := (2 * y - 1) / 3
    have h3q : 3 * q = 2 * y - 1 := by dsimp [q]; omega
    have hq_odd : q % 2 = 1 := by omega
    have hTq : T q = y := by
      unfold T; simp [hq_odd]; omega
    have hYq : Y ≤ q := by omega
    have hqx : q ≤ x := by omega
    refine ⟨hYq, hqx, t + 1, ?_, fun s hs => ?_⟩
    · simp only [iterT, hTq, ht_eq]
    · cases s with
      | zero => simp only [iterT]; exact ⟨hYq, hqx⟩
      | succ s' => simp only [iterT, hTq]; exact ht_ge s' (by omega)

private theorem inSSyn_mono_Y {b Y Y' x n : Nat} (hYY' : Y ≤ Y') (h : InSSyn b Y' x n) :
    InSSyn b Y x n := by
  induction h with
  | base hYb hbx => exact InSSyn.base (Nat.le_trans hYY' hYb) hbx
  | double _ h2y ih => exact InSSyn.double ih h2y
  | predOdd _ hymod hyceil ih =>
    exact InSSyn.predOdd ih hymod (Nat.le_trans (by omega) hyceil)

/-- **Track M (`No-Go #24`) Concrete Finite-Horizon Witness `(Y=21, a=31, X=4615)`**:
    `31 ∈ [21, ⌊3*21/2⌋]`, `31 % 4 = 3`, `3 ∤ 31`, `27 → 41 → 62 → 31`, `T^{41}(31) = 3077 ∈ W_top(4615)`,
    `3077 < T(3077) = 4616`, `InSSyn 3077 21 4615 31`, and `upBranchBudget 31 99 ⊆ InSSyn 3077 21 4615`. -/
theorem nogo24_concrete_witness_21_31_4615 :
    let Y := 21
    let a := 31
    let X := 4615
    let u := 3077
    (Y ≤ a ∧ a ≤ 3 * Y / 2 ∧ a % 4 = 3 ∧ a % 3 ≠ 0 ∧ iterT 3 27 = a) ∧
    (iterT 41 a = u ∧ inWTop X u ∧ X < T u ∧
      ∀ t : Nat, t ≤ 41 → Y ≤ iterT t a ∧ iterT t a ≤ X) ∧
    InSSyn u Y X a ∧
    (∀ z ∈ upBranchBudget a 99, InSSyn u Y X z ∧ Y ≤ z ∧ z ≤ X) := by
  intro Y a X u
  have hcheck_orb : ((List.range 42).all fun t => decide (21 ≤ iterT t 31 ∧ iterT t 31 ≤ 4615)) = true := by
    decide
  have h1 : (Y ≤ a ∧ a ≤ 3 * Y / 2 ∧ a % 4 = 3 ∧ a % 3 ≠ 0 ∧ iterT 3 27 = a) := by decide
  have h2_eq : iterT 41 a = u := by decide
  have h2_wtop : inWTop X u := by unfold inWTop; decide
  have h2_gt : X < T u := by decide
  have h2_box : ∀ t : Nat, t ≤ 41 → Y ≤ iterT t a ∧ iterT t a ≤ X := by
    intro t ht
    rw [List.all_eq_true] at hcheck_orb
    have hm := hcheck_orb t (List.mem_range.mpr (by omega))
    simpa using hm
  have h_inSSyn_orbit : ∀ t : Nat, t ≤ 41 → InSSyn u Y X (iterT (41 - t) a) := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [Nat.sub_zero, h2_eq]
      exact InSSyn.base (by decide) (by decide)
    | succ t ih =>
      intro hts
      have ih' := ih (by omega)
      let j := 41 - (t + 1)
      have hj_eq : 41 - t = j + 1 := by dsimp [j]; omega
      rw [hj_eq, iterT_succ_right] at ih'
      change InSSyn u Y X (iterT j a)
      let x := iterT j a
      have hx_box := h2_box j (by dsimp [j]; omega)
      change InSSyn u Y X x
      by_cases hx_ev : x % 2 = 0
      · have hTx : T x = x / 2 := by unfold T; simp [hx_ev]
        have hx2 : x = 2 * T x := by omega
        rw [hx2]
        exact InSSyn.double ih' (by omega)
      · have hTx : T x = (3 * x + 1) / 2 := by unfold T; simp only [if_neg hx_ev]
        have h3x : 2 * T x = 3 * x + 1 := by omega
        have hmod3 : T x % 3 = 2 := by omega
        have hceil : (3 * Y + 2) / 2 ≤ T x := by omega
        have hx_back : x = (2 * T x - 1) / 3 := by omega
        rw [hx_back]
        exact InSSyn.predOdd ih' hmod3 hceil
  have ha_syn : InSSyn u Y X a := by simpa using h_inSSyn_orbit 41 (Nat.le_refl 41)
  have h_up_in : ∀ z ∈ upBranchBudget a 99, InSSyn u Y X z ∧ Y ≤ z ∧ z ≤ X := by
    have ha_odd : a % 2 = 1 := by decide
    have ha3 : a % 3 ≠ 0 := by decide
    have h99_pos : 1 ≤ 99 := by decide
    have hprops := upBranchBudget_props (Y := 0) 99 a h99_pos (by decide) ha_odd ha3 (fun _ => Nat.zero_le _)
    have h_up_syn : ∀ B m : Nat, 1 ≤ B → Y ≤ m → m % 2 = 1 → m % 3 ≠ 0 →
        InSSyn u Y X m → m * B ≤ (2 * X - 1) / 3 →
        ∀ z ∈ upBranchBudget m B, InSSyn u Y X z := by
      intro B
      induction B using Nat.strongRecOn with
      | ind B ih =>
        intro m hB hYm hmodd hm3 hin hmB z hz
        by_cases hB43 : B < 43
        · have hB0 : B ≠ 0 := by omega
          have hdef : upBranchBudget m B = [m] := by rw [upBranchBudget]; simp [hB0, hB43]
          rw [hdef, List.mem_singleton] at hz; subst hz; exact hin
        · have hB0 : B ≠ 0 := by omega
          have hdef : upBranchBudget m B =
              upBranchBudget (upChild0 m) (B / 11) ++ upBranchBudget (upChild1 m) (B / 43) := by
            rw [upBranchBudget]; simp [hB0, hB43]
          rw [hdef, List.mem_append] at hz
          have hm2 : 2 ≤ m := by omega
          have hinv := upChild_invariants hm2 hm3
          have hup_step : ∀ b : Bool,
              (if b then upChild0 m else upChild1 m) ≤ (2 * X - 1) / 3 →
              InSSyn u Y X (if b then upChild0 m else upChild1 m) := by
            intro b hq_le
            let q := if b then upChild0 m else upChild1 m
            change InSSyn u Y X q
            have hq_odd : q % 2 = 1 := by dsimp [q]; cases b; exact hinv.2.2.2.1; exact hinv.2.2.1
            obtain ⟨s, hs2, hiter, heven, _⟩ := upChild_forward_orbit hm2 hm3 b
            change iterT s q = m at hiter
            change ∀ j, 1 ≤ j → j < s → iterT j q % 2 = 0 at heven
            have hT1_le : iterT 1 q ≤ X := by
              change T q ≤ X; unfold T
              have hne : q % 2 ≠ 0 := by omega
              simp only [hne, ↓reduceIte]; omega
            have hhalf : ∀ j : Nat, 1 ≤ j → j < s →
                iterT j q = 2 * iterT (j + 1) q ∧ iterT (j + 1) q ≤ iterT j q := by
              intro j hj1 hjs
              have hev := heven j hj1 hjs
              rw [iterT_succ_right]; unfold T; simp only [hev, ↓reduceIte]; omega
            have hle_X : ∀ j : Nat, 1 ≤ j → j ≤ s → iterT j q ≤ X := by
              intro j hj1 hjs
              have hd_spec : ∀ d : Nat, 1 + d ≤ s → iterT (1 + d) q ≤ X := by
                intro d; induction d with
                | zero => intro _; simpa using hT1_le
                | succ d ihd =>
                  intro h1d
                  have ih := ihd (by omega)
                  have hst := (hhalf (1 + d) (by omega) (by omega)).2
                  rw [show 1 + (d + 1) = (1 + d) + 1 by omega]; omega
              rw [show j = 1 + (j - 1) by omega]; exact hd_spec (j - 1) (by omega)
            have hin_all : ∀ k : Nat, k < s → InSSyn u Y X (iterT (s - k) q) := by
              intro k; induction k with
              | zero => intro _; simp only [Nat.sub_zero, hiter]; exact hin
              | succ k ihk =>
                intro hks; have ih := ihk (by omega); let j := s - (k + 1)
                have hj_succ : s - k = j + 1 := by dsimp [j]; omega
                rw [hj_succ] at ih
                have hh := (hhalf j (by omega) (by omega)).1
                have h2_le : 2 * iterT (j + 1) q ≤ X := by rw [← hh]; exact hle_X j (by omega) (by omega)
                rw [hh]; exact InSSyn.double ih h2_le
            have hin1 : InSSyn u Y X (iterT 1 q) := by
              have hs1 : s - (s - 1) = 1 := by omega
              have h := hin_all (s - 1) (by omega); rw [hs1] at h; exact h
            have hTq : iterT 1 q = (3 * q + 1) / 2 := by
              change T q = _; unfold T; simp [hq_odd]
            have h2Tq : 2 * iterT 1 q = 3 * q + 1 := by rw [hTq]; omega
            have hmod3 : iterT 1 q % 3 = 2 := by omega
            have hq_gt : m < q := by dsimp [q]; cases b; exact Nat.lt_trans hinv.1 hinv.2.1; exact hinv.1
            have hceil : (3 * Y + 2) / 2 ≤ iterT 1 q := by omega
            have hpred : (2 * iterT 1 q - 1) / 3 = q := by omega
            have hres := InSSyn.predOdd hin1 hmod3 hceil
            rwa [hpred] at hres
          rcases hz with hz0 | hz1
          · have hlt : B / 11 < B := Nat.div_lt_self (by omega) (by decide)
            have hB1 : 1 ≤ B / 11 := by omega
            have hmB0 : upChild0 m * (B / 11) ≤ (2 * X - 1) / 3 := by
              calc upChild0 m * (B / 11) ≤ (11 * m) * (B / 11) := Nat.mul_le_mul_right _ hinv.2.2.2.2.2.2.1
                _ = m * (11 * (B / 11)) := by ac_rfl
                _ ≤ m * B := Nat.mul_le_mul_left m (Nat.mul_div_le B 11)
                _ ≤ (2 * X - 1) / 3 := hmB
            have hq0_le : upChild0 m ≤ (2 * X - 1) / 3 := by
              have : upChild0 m ≤ upChild0 m * (B / 11) := Nat.le_mul_of_pos_right _ (by omega)
              omega
            exact ih (B / 11) hlt (upChild0 m) hB1 (by omega) hinv.2.2.1 hinv.2.2.2.2.1
              (hup_step true hq0_le) hmB0 z hz0
          · have hlt : B / 43 < B := Nat.div_lt_self (by omega) (by decide)
            have hB1 : 1 ≤ B / 43 := by omega
            have hmB1 : upChild1 m * (B / 43) ≤ (2 * X - 1) / 3 := by
              calc upChild1 m * (B / 43) ≤ (43 * m) * (B / 43) := Nat.mul_le_mul_right _ hinv.2.2.2.2.2.2.2.1
                _ = m * (43 * (B / 43)) := by ac_rfl
                _ ≤ m * B := Nat.mul_le_mul_left m (Nat.mul_div_le B 43)
                _ ≤ (2 * X - 1) / 3 := hmB
            have hq1_le : upChild1 m ≤ (2 * X - 1) / 3 := by
              have : upChild1 m ≤ upChild1 m * (B / 43) := Nat.le_mul_of_pos_right _ (by omega)
              omega
            exact ih (B / 43) hlt (upChild1 m) hB1 (by omega) hinv.2.2.2.1 hinv.2.2.2.2.2.1
              (hup_step false hq1_le) hmB1 z hz1
    intro z hz
    have hzs := h_up_syn 99 a h99_pos (by decide) ha_odd ha3 ha_syn (by decide) z hz
    have hbounds := hprops.2 z hz
    have hY_le : Y ≤ z := (inSSyn_bounds_and_path_s18 hzs).1
    exact ⟨hzs, hY_le, by omega⟩
  exact ⟨h1, ⟨h2_eq, h2_wtop, h2_gt, h2_box⟩, ha_syn, h_up_in⟩

/-! ### General `InSSyn` Helpers, `CWCert` Macro-Tree Containment, & Tree Degree Conservation -/

private theorem upChild_in_inSSyn_s18 {u Y X m : Nat} (hm2 : 2 ≤ m) (hY : Y ≤ m) (hm3 : m % 3 ≠ 0)
    (hin : InSSyn u Y X m) (b : Bool)
    (hq_le : (if b then upChild0 m else upChild1 m) ≤ (2 * X - 1) / 3) :
    InSSyn u Y X (if b then upChild0 m else upChild1 m) := by
  let q := if b then upChild0 m else upChild1 m
  change InSSyn u Y X q
  have hinv := upChild_invariants hm2 hm3
  have hq_odd : q % 2 = 1 := by
    dsimp [q]; cases b; exact hinv.2.2.2.1; exact hinv.2.2.1
  obtain ⟨s, _, hiter, heven, _⟩ := upChild_forward_orbit hm2 hm3 b
  change iterT s q = m at hiter
  change ∀ j, 1 ≤ j → j < s → iterT j q % 2 = 0 at heven
  have hT1_le : iterT 1 q ≤ X := by
    change T q ≤ X; unfold T
    have hne : q % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]; omega
  have hhalf : ∀ j : Nat, 1 ≤ j → j < s →
      iterT j q = 2 * iterT (j + 1) q ∧ iterT (j + 1) q ≤ iterT j q := by
    intro j hj1 hjs
    have hev := heven j hj1 hjs
    rw [iterT_succ_right]; unfold T; simp only [hev, ↓reduceIte]; omega
  have hle_X : ∀ j : Nat, 1 ≤ j → j ≤ s → iterT j q ≤ X := by
    intro j hj1 hjs
    have hd_spec : ∀ d : Nat, 1 + d ≤ s → iterT (1 + d) q ≤ X := by
      intro d; induction d with
      | zero => intro _; simpa using hT1_le
      | succ d ihd =>
        intro h1d
        have ih := ihd (by omega)
        have hstep := (hhalf (1 + d) (by omega) (by omega)).2
        rw [show 1 + (d + 1) = (1 + d) + 1 by omega]; omega
    rw [show j = 1 + (j - 1) by omega]; exact hd_spec (j - 1) (by omega)
  have hin_all : ∀ k : Nat, k < s → InSSyn u Y X (iterT (s - k) q) := by
    intro k; induction k with
    | zero => intro _; simp only [Nat.sub_zero, hiter]; exact hin
    | succ k ihk =>
      intro hks; have ih := ihk (by omega); let j := s - (k + 1)
      have hj_succ : s - k = j + 1 := by dsimp [j]; omega
      rw [hj_succ] at ih
      have hh := (hhalf j (by omega) (by omega)).1
      have h2_le : 2 * iterT (j + 1) q ≤ X := by rw [← hh]; exact hle_X j (by omega) (by omega)
      rw [hh]; exact InSSyn.double ih h2_le
  have hin1 : InSSyn u Y X (iterT 1 q) := by
    have hs1 : s - (s - 1) = 1 := by omega
    have h := hin_all (s - 1) (by omega); rw [hs1] at h; exact h
  have hTq : iterT 1 q = (3 * q + 1) / 2 := by
    change T q = _; unfold T; simp [hq_odd]
  have h2Tq : 2 * iterT 1 q = 3 * q + 1 := by rw [hTq]; omega
  have hmod3 : iterT 1 q % 3 = 2 := by omega
  have hq_gt : m < q := by
    dsimp [q]; cases b; exact Nat.lt_trans hinv.1 hinv.2.1; exact hinv.1
  have hceil : (3 * Y + 2) / 2 ≤ iterT 1 q := by omega
  have hpred : (2 * iterT 1 q - 1) / 3 = q := by omega
  have hres := InSSyn.predOdd hin1 hmod3 hceil
  rwa [hpred] at hres

private theorem upBranchBudget_in_inSSyn_s18 {u Y X : Nat} :
    ∀ B m : Nat, 1 ≤ B → Y ≤ m → 2 ≤ m → m % 2 = 1 → m % 3 ≠ 0 →
      InSSyn u Y X m → m * B ≤ (2 * X - 1) / 3 →
      ∀ z ∈ upBranchBudget m B, InSSyn u Y X z := by
  intro B
  induction B using Nat.strongRecOn with
  | ind B ih =>
    intro m hB hYm hm2 hmodd hm3 hin hmB z hz
    by_cases hB43 : B < 43
    · have hB0 : B ≠ 0 := by omega
      have hdef : upBranchBudget m B = [m] := by rw [upBranchBudget]; simp [hB0, hB43]
      rw [hdef, List.mem_singleton] at hz; subst hz; exact hin
    · have hB0 : B ≠ 0 := by omega
      have hdef : upBranchBudget m B =
          upBranchBudget (upChild0 m) (B / 11) ++ upBranchBudget (upChild1 m) (B / 43) := by
        rw [upBranchBudget]; simp [hB0, hB43]
      rw [hdef, List.mem_append] at hz
      have hinv := upChild_invariants hm2 hm3
      rcases hz with hz0 | hz1
      · have hlt : B / 11 < B := Nat.div_lt_self (by omega) (by decide)
        have hB1 : 1 ≤ B / 11 := by omega
        have hmB0 : upChild0 m * (B / 11) ≤ (2 * X - 1) / 3 := by
          calc upChild0 m * (B / 11)
              ≤ (11 * m) * (B / 11) := Nat.mul_le_mul_right _ hinv.2.2.2.2.2.2.1
            _ = m * (11 * (B / 11)) := by ac_rfl
            _ ≤ m * B := Nat.mul_le_mul_left m (Nat.mul_div_le B 11)
            _ ≤ (2 * X - 1) / 3 := hmB
        have hq0_le : upChild0 m ≤ (2 * X - 1) / 3 := by
          have : upChild0 m ≤ upChild0 m * (B / 11) := Nat.le_mul_of_pos_right _ (by omega)
          omega
        exact ih (B / 11) hlt (upChild0 m) hB1 (by omega) (by omega) hinv.2.2.1 hinv.2.2.2.2.1
          (upChild_in_inSSyn_s18 hm2 hYm hm3 hin true hq0_le) hmB0 z hz0
      · have hlt : B / 43 < B := Nat.div_lt_self (by omega) (by decide)
        have hB1 : 1 ≤ B / 43 := by omega
        have hmB1 : upChild1 m * (B / 43) ≤ (2 * X - 1) / 3 := by
          calc upChild1 m * (B / 43)
              ≤ (43 * m) * (B / 43) := Nat.mul_le_mul_right _ hinv.2.2.2.2.2.2.2.1
            _ = m * (43 * (B / 43)) := by ac_rfl
            _ ≤ m * B := Nat.mul_le_mul_left m (Nat.mul_div_le B 43)
            _ ≤ (2 * X - 1) / 3 := hmB
        have hq1_le : upChild1 m ≤ (2 * X - 1) / 3 := by
          have : upChild1 m ≤ upChild1 m * (B / 43) := Nat.le_mul_of_pos_right _ (by omega)
          omega
        exact ih (B / 43) hlt (upChild1 m) hB1 (by omega) (by omega) hinv.2.2.2.1 hinv.2.2.2.2.2.1
          (upChild_in_inSSyn_s18 hm2 hYm hm3 hin false hq1_le) hmB1 z hz1

private theorem iterT_pow2_drop_s18 (a b y : Nat) :
    iterT a (2 ^ (a + b) * y) = 2 ^ b * y := by
  induction a generalizing b y with
  | zero => simp [iterT]
  | succ a ih =>
    have h1 : 2 ^ (a + 1 + b) * y = 2 * (2 ^ (a + b) * y) := by
      rw [show a + 1 + b = (a + b) + 1 by omega, Nat.pow_succ]; ac_rfl
    rw [iterT, h1, T_even]; exact ih b y

private theorem macroEdge_single_step_inSSyn {u Y X s mCur : Nat}
    (hs : 1 ≤ s) (hm_odd : mCur % 2 = 1) (hin : InSSyn u Y X mCur)
    (hmod3 : (2 ^ s * mCur) % 3 = 1)
    (hYnext : Y ≤ (2 ^ s * mCur - 1) / 3)
    (hnext_le : (2 ^ s * mCur - 1) / 3 ≤ (2 * X - 1) / 3) :
    let mNext := (2 ^ s * mCur - 1) / 3
    1 ≤ mNext ∧ mNext % 2 = 1 ∧ InSSyn u Y X mNext ∧
    ∀ j : Nat, 1 ≤ j → j < s → 2 ^ j * mCur ≤ X := by
  have hmCur_pos : 1 ≤ mCur := by omega
  have h2s_even : (2 ^ s * mCur) % 2 = 0 := by
    have hsplit : s = (s - 1) + 1 := by omega
    rw [hsplit, Nat.pow_succ]
    have hmul : 2 ^ (s - 1) * 2 * mCur = 2 * (2 ^ (s - 1) * mCur) := by ac_rfl
    rw [hmul]; omega
  let mNext := (2 ^ s * mCur - 1) / 3
  have h3mNext : 3 * mNext + 1 = 2 ^ s * mCur := by
    dsimp [mNext]
    have hpos : 1 ≤ 2 ^ s * mCur := Nat.mul_pos (s18_pow2_pos s) hmCur_pos
    omega
  have hmNext_odd : mNext % 2 = 1 := by omega
  have hmNext_pos : 1 ≤ mNext := by omega
  have hy_def : 2 ^ (s - 1) * mCur = (3 * mNext + 1) / 2 := by
    have h2 : 2 ^ s * mCur = 2 * (2 ^ (s - 1) * mCur) := by
      have hsplit : s = (s - 1) + 1 := by omega
      conv => lhs; rw [hsplit, Nat.pow_succ]
      ac_rfl
    omega
  have hy_le_X : 2 ^ (s - 1) * mCur ≤ X := by omega
  have hj_le_X : ∀ j : Nat, 1 ≤ j → j < s → 2 ^ j * mCur ≤ X := by
    intro j hj1 hjs
    have hpow : 2 ^ j ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul := Nat.mul_le_mul_right mCur hpow
    omega
  have hdouble_in : ∀ t : Nat, t ≤ s - 1 → InSSyn u Y X (2 ^ t * mCur) := by
    intro t
    induction t with
    | zero => intro _; simpa using hin
    | succ t iht =>
      intro hts
      have ih := iht (by omega)
      have h2t_le : 2 * (2 ^ t * mCur) ≤ X := by
        have hpow : 2 ^ (t + 1) * mCur ≤ 2 ^ (s - 1) * mCur :=
          Nat.mul_le_mul_right mCur (Nat.pow_le_pow_right (by decide) hts)
        rw [Nat.pow_succ] at hpow
        have hmul : 2 * (2 ^ t * mCur) = 2 ^ t * 2 * mCur := by ac_rfl
        omega
      rw [Nat.pow_succ, show 2 ^ t * 2 * mCur = 2 * (2 ^ t * mCur) by ac_rfl]
      exact InSSyn.double ih h2t_le
  have hy_in : InSSyn u Y X (2 ^ (s - 1) * mCur) := hdouble_in (s - 1) (Nat.le_refl _)
  have hy_mod3 : (2 ^ (s - 1) * mCur) % 3 = 2 := by omega
  have hy_ceil : (3 * Y + 2) / 2 ≤ 2 ^ (s - 1) * mCur := by omega
  have hmNext_eq : mNext = (2 * (2 ^ (s - 1) * mCur) - 1) / 3 := by omega
  have hmNext_in : InSSyn u Y X mNext := by
    rw [hmNext_eq]
    exact InSSyn.predOdd hy_in hy_mod3 hy_ceil
  exact ⟨hmNext_pos, hmNext_odd, hmNext_in, hj_le_X⟩

private theorem stepCheckGo_len_sum_s18 (K minM : Nat) :
    ∀ (rs : List Nat) (r' cS cD cC sT dT cT rN : Nat),
      stepCheckGo K minM r' cS cD cC rs = some (sT, dT, cT, rN) →
      sT = cS + rs.sum ∧ dT = cD + rs.length := by
  intro rs
  induction rs with
  | nil =>
    intro r' cS cD cC sT dT cT rN h
    simp [stepCheckGo] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    simp
  | cons s rest ih =>
    intro r' cS cD cC sT dT cT rN h
    unfold stepCheckGo at h
    by_cases hs0 : s == 0
    · simp [hs0] at h
    · simp only [hs0, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hc : (3 ^ (cD + 1) < 2 ^ (cS + s) &&
          (cC * 2 ^ s + 3 ^ cD) < (2 ^ (cS + s) - 3 ^ (cD + 1)) * minM &&
          (r' * 2 ^ s) % 3 == 1) = true
      · simp only [hc, ↓reduceIte] at h
        by_cases hn : ((((r' * 2 ^ s - 1) / 3) % 3 ^ (K - (cD + 1))) % 3 != 0) = true
        · simp only [hn, ↓reduceIte] at h
          obtain ⟨hs1, hd1⟩ := ih _ _ _ _ _ _ _ _ h
          simp only [List.sum_cons, List.length_cons]
          omega
        · simp [hn] at h
      · simp [hc] at h

private theorem stepCheckGo_in_inSSyn {K minM u Y X : Nat} (_hminM : 3 ≤ minM) :
    ∀ (steps : List Nat) (m0 mCur rCur curS curD curC sTot dTot cTot rNext : Nat),
      curD + steps.length < K →
      Y ≤ m0 → minM ≤ m0 → m0 ≤ mCur →
      mCur % 3 ^ (K - curD) = rCur →
      rCur % 3 ≠ 0 → mCur % 2 = 1 →
      3 ^ curD * mCur + curC = 2 ^ curS * m0 →
      stepCheckGo K minM rCur curS curD curC steps = some (sTot, dTot, cTot, rNext) →
      InSSyn u Y X mCur →
      2 ^ sTot * m0 ≤ 2 * X →
      InSSyn u Y X (applyMacroEdge mCur steps) ∧ m0 ≤ applyMacroEdge mCur steps ∧
      applyMacroEdge mCur steps % 2 = 1 ∧ applyMacroEdge mCur steps % 3 ≠ 0 ∧
      3 ^ (dTot - curD) * applyMacroEdge mCur steps ≤ 2 ^ (sTot - curS) * mCur := by
  intro steps
  induction steps with
  | nil =>
    intro m0 mCur rCur curS curD curC sTot dTot cTot rNext
      hK hYm0 hm0 hm0_le hmod hr3 hm_odd heq hsc hin _
    simp only [stepCheckGo, Option.some.injEq, Prod.mk.injEq] at hsc
    rcases hsc with ⟨rfl, rfl, rfl, rfl⟩
    have hK1 : 1 ≤ K - curD := by simp at hK; omega
    have hm_3 : mCur % 3 ≠ 0 := by
      have h1 : (mCur % 3 ^ (K - curD)) % 3 = mCur % 3 := s18_mod_pow3_of_le hK1
      rw [hmod] at h1; omega
    simp only [applyMacroEdge, Nat.sub_self, Nat.pow_zero, Nat.one_mul]
    exact ⟨hin, hm0_le, hm_odd, hm_3, Nat.le_refl _⟩
  | cons s rest ih =>
    intro m0 mCur rCur curS curD curC sTot dTot cTot rNext
      hK hYm0 hm0 hm0_le hmod hr3 hm_odd heq hsc hin h2sTot
    unfold stepCheckGo at hsc
    by_cases hs0 : s == 0
    · simp [hs0] at hsc
    · have hs_pos : 1 ≤ s := by
        have : s ≠ 0 := by intro h; subst h; simp at hs0
        omega
      simp only [hs0, Bool.false_eq_true, ↓reduceIte] at hsc
      let newS := curS + s
      let newD := curD + 1
      let newC := curC * 2 ^ s + 3 ^ curD
      let p2 := 2 ^ newS
      let p3 := 3 ^ newD
      by_cases hcond : (p3 < p2 && newC < (p2 - p3) * minM && (rCur * 2 ^ s) % 3 == 1) = true
      · simp only [hcond, ↓reduceIte] at hsc
        let nxt := ((rCur * 2 ^ s - 1) / 3) % 3 ^ (K - newD)
        by_cases hnxt3 : (nxt % 3 != 0) = true
        · simp only [hnxt3, ↓reduceIte] at hsc
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
          obtain ⟨⟨hp3_lt_p2, hnewC_lt⟩, hr2s_mod3⟩ := hcond
          have hnxt_mod3 : nxt % 3 ≠ 0 := by simpa using hnxt3
          have hK_curD : 1 ≤ K - curD := by simp at hK; omega
          have hmCur_mod3 : mCur % 3 = rCur % 3 := by
            rw [← hmod]; exact (s18_mod_pow3_of_le hK_curD).symm
          have hm2s_mod3 : (2 ^ s * mCur) % 3 = 1 := by
            have h1 : (2 ^ s * mCur) % 3 = ((2 ^ s % 3) * (mCur % 3)) % 3 := Nat.mul_mod _ _ 3
            have h2 : (rCur * 2 ^ s) % 3 = ((rCur % 3) * (2 ^ s % 3)) % 3 := Nat.mul_mod _ _ 3
            rw [hmCur_mod3, Nat.mul_comm (2 ^ s % 3) (rCur % 3), ← h2, hr2s_mod3] at h1
            exact h1
          let mNext := (2 ^ s * mCur - 1) / 3
          have hmNext_eq : 3 * mNext + 1 = 2 ^ s * mCur := by
            dsimp [mNext]
            have hpos : 1 ≤ 2 ^ s * mCur := Nat.mul_pos (s18_pow2_pos s) (by omega)
            omega
          have hnew_eq : 3 ^ newD * mNext + newC = 2 ^ newS * m0 := by
            dsimp [newD, newC, newS]
            have h1 : 3 ^ (curD + 1) * mNext + (curC * 2 ^ s + 3 ^ curD) =
                3 ^ curD * (3 * mNext + 1) + curC * 2 ^ s := by
              rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one]; ac_rfl
            have h2 : 3 ^ curD * (3 * mNext + 1) + curC * 2 ^ s =
                2 ^ s * (3 ^ curD * mCur + curC) := by
              rw [hmNext_eq, Nat.mul_add]; ac_rfl
            have h3 : 2 ^ s * (3 ^ curD * mCur + curC) = 2 ^ (curS + s) * m0 := by
              rw [heq, Nat.pow_add]; ac_rfl
            exact h1.trans (h2.trans h3)
          have hm0_lt_mNext : m0 < mNext := by
            have h3p_lt : 3 ^ newD * m0 + newC < 3 ^ newD * m0 + (p2 - p3) * minM :=
              Nat.add_lt_add_left hnewC_lt _
            have hmin_le : (p2 - p3) * minM ≤ (p2 - p3) * m0 :=
              Nat.mul_le_mul_left _ hm0
            have hsub_eq : 3 ^ newD * m0 + (p2 - p3) * m0 = 2 ^ newS * m0 := by
              dsimp [p2, p3]; rw [← Nat.add_mul, Nat.add_sub_cancel' (Nat.le_of_lt hp3_lt_p2)]
            have hlt_mul : 3 ^ newD * m0 < 3 ^ newD * mNext := by omega
            exact Nat.lt_of_mul_lt_mul_left hlt_mul
          have hmNext_mod : mNext % 3 ^ (K - newD) = nxt := by
            have hK_split : K - curD = (K - newD) + 1 := by
              dsimp [newD]; simp only [List.length_cons] at hK; omega
            let q := mCur / 3 ^ (K - curD)
            have hmCur_eq : mCur = rCur + q * 3 ^ (K - curD) := by
              have hdiv := Nat.div_add_mod mCur (3 ^ (K - curD))
              rw [Nat.mul_comm (3 ^ (K - curD)), hmod] at hdiv
              dsimp [q]; omega
            have hpow_split : 3 ^ (K - curD) = 3 * 3 ^ (K - newD) := by
              conv => lhs; rw [hK_split, Nat.pow_succ, Nat.mul_comm]
            have hdiv_r : 3 * ((rCur * 2 ^ s - 1) / 3) = rCur * 2 ^ s - 1 := by omega
            have hmNext_3 : 3 * mNext = 3 * ((rCur * 2 ^ s - 1) / 3 + q * 2 ^ s * 3 ^ (K - newD)) := by
              have hA : 2 ^ s * mCur - 1 = (rCur * 2 ^ s - 1) + 3 * (q * 2 ^ s * 3 ^ (K - newD)) := by
                rw [hmCur_eq, Nat.mul_add, hpow_split]
                have hB : 2 ^ s * rCur = rCur * 2 ^ s := by ac_rfl
                have hC : 2 ^ s * (q * (3 * 3 ^ (K - newD))) = 3 * (q * 2 ^ s * 3 ^ (K - newD)) := by ac_rfl
                rw [hB, hC]; omega
              rw [Nat.mul_add, hdiv_r]; omega
            have hmNext_eq2 : mNext = (rCur * 2 ^ s - 1) / 3 + (q * 2 ^ s) * 3 ^ (K - newD) :=
              Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hmNext_3
            dsimp [nxt]; rw [hmNext_eq2, Nat.add_mul_mod_self_right]
          have hmNext_odd : mNext % 2 = 1 := by
            have h2s_ev : (2 ^ s * mCur) % 2 = 0 := by
              have hsp : s = (s - 1) + 1 := by omega
              rw [hsp, Nat.pow_succ]
              have hm : 2 ^ (s - 1) * 2 * mCur = 2 * (2 ^ (s - 1) * mCur) := by ac_rfl
              rw [hm]; omega
            omega
          have hmNext_le_z : m0 ≤ applyMacroEdge mNext rest := by
            clear ih h2sTot
            suffices hs : ∀ (rs : List Nat) (x curS' curD' curC' r' sT dT cT rN : Nat),
                curD' + rs.length < K → minM ≤ m0 → m0 ≤ x →
                x % 3 ^ (K - curD') = r' → r' % 3 ≠ 0 → x % 2 = 1 →
                3 ^ curD' * x + curC' = 2 ^ curS' * m0 →
                stepCheckGo K minM r' curS' curD' curC' rs = some (sT, dT, cT, rN) →
                m0 ≤ applyMacroEdge x rs from
              hs rest mNext newS newD newC nxt sTot dTot cTot rNext
                (by dsimp [newD]; simp only [List.length_cons] at hK; omega)
                hm0 (Nat.le_of_lt hm0_lt_mNext) hmNext_mod hnxt_mod3 hmNext_odd hnew_eq hsc
            intro rs
            induction rs with
            | nil => intro x _ _ _ _ _ _ _ _ _ _ hm0x _ _ _ _ _; simp [applyMacroEdge]; exact hm0x
            | cons s2 rest2 ihr2 =>
              intro x cS cD cC r' sT dT cT rN hK2 hm02 hm0x hmod2 hr2 hx2 heq2 hsc2
              unfold stepCheckGo at hsc2
              by_cases hs20 : s2 == 0
              · simp [hs20] at hsc2
              · simp only [hs20, Bool.false_eq_true, ↓reduceIte] at hsc2
                by_cases hc2 : (3 ^ (cD + 1) < 2 ^ (cS + s2) &&
                    cC * 2 ^ s2 + 3 ^ cD < (2 ^ (cS + s2) - 3 ^ (cD + 1)) * minM &&
                    (r' * 2 ^ s2) % 3 == 1) = true
                · simp only [hc2, ↓reduceIte] at hsc2
                  by_cases hn2 : ((((r' * 2 ^ s2 - 1) / 3) % 3 ^ (K - (cD + 1))) % 3 != 0) = true
                  · simp only [hn2, ↓reduceIte] at hsc2
                    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc2
                    have hs2_pos : 1 ≤ s2 := by
                      have : s2 ≠ 0 := by intro h; subst h; simp at hs20
                      omega
                    have hx_mod3 : x % 3 = r' % 3 := by
                      have h1 : 1 ≤ K - cD := by simp at hK2; omega
                      rw [← hmod2]; exact (s18_mod_pow3_of_le h1).symm
                    have hx2s : (2 ^ s2 * x) % 3 = 1 := by
                      have h1 : (2 ^ s2 * x) % 3 = ((2 ^ s2 % 3) * (x % 3)) % 3 := Nat.mul_mod _ _ 3
                      have h2 : (r' * 2 ^ s2) % 3 = ((r' % 3) * (2 ^ s2 % 3)) % 3 := Nat.mul_mod _ _ 3
                      rw [hx_mod3, Nat.mul_comm (2 ^ s2 % 3) (r' % 3), ← h2, hc2.2] at h1
                      exact h1
                    let xNext := (2 ^ s2 * x - 1) / 3
                    have hxNext_eq : 3 * xNext + 1 = 2 ^ s2 * x := by
                      dsimp [xNext]; have : 1 ≤ 2 ^ s2 * x := Nat.mul_pos (s18_pow2_pos s2) (by omega); omega
                    have hm0_lt_xNext : m0 < xNext := by
                      have hp3_lt2 : 3 ^ (cD + 1) < 2 ^ (cS + s2) := hc2.1.1
                      have hc2_lt : cC * 2 ^ s2 + 3 ^ cD < (2 ^ (cS + s2) - 3 ^ (cD + 1)) * minM := hc2.1.2
                      have h3p : 3 ^ (cD + 1) * m0 + (cC * 2 ^ s2 + 3 ^ cD) <
                          3 ^ (cD + 1) * m0 + (2 ^ (cS + s2) - 3 ^ (cD + 1)) * minM :=
                        Nat.add_lt_add_left hc2_lt _
                      have hmin_le : (2 ^ (cS + s2) - 3 ^ (cD + 1)) * minM ≤
                          (2 ^ (cS + s2) - 3 ^ (cD + 1)) * m0 :=
                        Nat.mul_le_mul_left _ hm02
                      have hsub_eq : 3 ^ (cD + 1) * m0 + (2 ^ (cS + s2) - 3 ^ (cD + 1)) * m0 =
                          2 ^ (cS + s2) * m0 := by
                        rw [← Nat.add_mul, Nat.add_sub_cancel' (Nat.le_of_lt hp3_lt2)]
                      have hnew2' : 3 ^ (cD + 1) * xNext + (cC * 2 ^ s2 + 3 ^ cD) = 2 ^ (cS + s2) * m0 := by
                        have h1 : 3 ^ (cD + 1) * xNext + (cC * 2 ^ s2 + 3 ^ cD) =
                            3 ^ cD * (3 * xNext + 1) + cC * 2 ^ s2 := by
                          rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one]; ac_rfl
                        have h2 : 3 ^ cD * (3 * xNext + 1) + cC * 2 ^ s2 =
                            2 ^ s2 * (3 ^ cD * x + cC) := by
                          rw [hxNext_eq, Nat.mul_add]; ac_rfl
                        have h3 : 2 ^ s2 * (3 ^ cD * x + cC) = 2 ^ (cS + s2) * m0 := by
                          rw [heq2, Nat.pow_add]; ac_rfl
                        exact h1.trans (h2.trans h3)
                      have hlt_mul : 3 ^ (cD + 1) * m0 < 3 ^ (cD + 1) * xNext := by omega
                      exact Nat.lt_of_mul_lt_mul_left hlt_mul
                    have hxNext_odd : xNext % 2 = 1 := by
                      have h2s2_ev : (2 ^ s2 * x) % 2 = 0 := by
                        have hsp : s2 = (s2 - 1) + 1 := by omega
                        rw [hsp, Nat.pow_succ]
                        have hm : 2 ^ (s2 - 1) * 2 * x = 2 * (2 ^ (s2 - 1) * x) := by ac_rfl
                        rw [hm]; omega
                      omega
                    have hnew2 : 3 ^ (cD + 1) * xNext + (cC * 2 ^ s2 + 3 ^ cD) = 2 ^ (cS + s2) * m0 := by
                      have h1 : 3 ^ (cD + 1) * xNext + (cC * 2 ^ s2 + 3 ^ cD) =
                          3 ^ cD * (3 * xNext + 1) + cC * 2 ^ s2 := by
                        rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one]; ac_rfl
                      have h2 : 3 ^ cD * (3 * xNext + 1) + cC * 2 ^ s2 =
                          2 ^ s2 * (3 ^ cD * x + cC) := by
                        rw [hxNext_eq, Nat.mul_add]; ac_rfl
                      have h3 : 2 ^ s2 * (3 ^ cD * x + cC) = 2 ^ (cS + s2) * m0 := by
                        rw [heq2, Nat.pow_add]; ac_rfl
                      exact h1.trans (h2.trans h3)
                    have hxNext_mod : xNext % 3 ^ (K - (cD + 1)) = ((r' * 2 ^ s2 - 1) / 3) % 3 ^ (K - (cD + 1)) := by
                      have hKs : K - cD = (K - (cD + 1)) + 1 := by simp at hK2; omega
                      let q := x / 3 ^ (K - cD)
                      have hxq : x = r' + q * 3 ^ (K - cD) := by
                        have hdiv := Nat.div_add_mod x (3 ^ (K - cD))
                        rw [Nat.mul_comm (3 ^ (K - cD)), hmod2] at hdiv
                        dsimp [q]; omega
                      have hps : 3 ^ (K - cD) = 3 * 3 ^ (K - (cD + 1)) := by
                        conv => lhs; rw [hKs, Nat.pow_succ, Nat.mul_comm]
                      have hdiv_r' : 3 * ((r' * 2 ^ s2 - 1) / 3) = r' * 2 ^ s2 - 1 := by
                        have hmodr : (r' * 2 ^ s2) % 3 = 1 := hc2.2
                        omega
                      have h3x : 3 * xNext = 3 * ((r' * 2 ^ s2 - 1) / 3 + q * 2 ^ s2 * 3 ^ (K - (cD + 1))) := by
                        have hA : 2 ^ s2 * x - 1 = (r' * 2 ^ s2 - 1) + 3 * (q * 2 ^ s2 * 3 ^ (K - (cD + 1))) := by
                          rw [hxq, Nat.mul_add, hps]
                          have hB : 2 ^ s2 * r' = r' * 2 ^ s2 := by ac_rfl
                          have hC : 2 ^ s2 * (q * (3 * 3 ^ (K - (cD + 1)))) = 3 * (q * 2 ^ s2 * 3 ^ (K - (cD + 1))) := by ac_rfl
                          rw [hB, hC]; omega
                        rw [Nat.mul_add, hdiv_r']; omega
                      have hxe : xNext = (r' * 2 ^ s2 - 1) / 3 + (q * 2 ^ s2) * 3 ^ (K - (cD + 1)) :=
                        Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h3x
                      rw [hxe, Nat.add_mul_mod_self_right]
                    exact ihr2 xNext (cS + s2) (cD + 1) (cC * 2 ^ s2 + 3 ^ cD)
                      (((r' * 2 ^ s2 - 1) / 3) % 3 ^ (K - (cD + 1))) sT dT cT rN
                      (by simp at hK2 ⊢; omega) hm02 (Nat.le_of_lt hm0_lt_xNext) hxNext_mod
                      (by simpa using hn2) hxNext_odd hnew2 hsc2
                  · simp [hn2] at hsc2
                · simp [hc2] at hsc2
          have hz_def : applyMacroEdge mCur (s :: rest) = applyMacroEdge mNext rest := rfl
          have hds := stepCheckGo_len_sum_s18 K minM rest nxt newS newD newC sTot dTot cTot rNext hsc
          have hd_pos : curD + 1 ≤ dTot := by dsimp [newD] at hds; omega
          have hs_pos' : curS + s ≤ sTot := by dsimp [newS] at hds; omega
          have hmNext_le_lim : mNext ≤ (2 * X - 1) / 3 := by
            have hnewC_pos : 1 ≤ newC := by
              dsimp [newC]
              have := s18_pow3_pos curD
              omega
            have h3_le : 3 ≤ 3 ^ newD := by
              dsimp [newD]
              calc 3 = 3 ^ 1 := (Nat.pow_one 3).symm
                _ ≤ 3 ^ (curD + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            have h2pow : 2 ^ newS ≤ 2 ^ sTot := by
              dsimp [newS]; exact Nat.pow_le_pow_right (by decide) hs_pos'
            have h2mul : 2 ^ newS * m0 ≤ 2 ^ sTot * m0 := Nat.mul_le_mul_right m0 h2pow
            have h3m_le : 3 * mNext ≤ 3 ^ newD * mNext := Nat.mul_le_mul_right mNext h3_le
            omega
          have hmNext_step := macroEdge_single_step_inSSyn hs_pos hm_odd hin hm2s_mod3 (by omega) hmNext_le_lim
          have hih := ih m0 mNext nxt newS newD newC sTot dTot cTot rNext
            (by dsimp [newD]; simp only [List.length_cons] at hK; omega)
            hYm0 hm0 (Nat.le_of_lt hm0_lt_mNext) hmNext_mod hnxt_mod3 hmNext_odd hnew_eq hsc
            hmNext_step.2.2.1 h2sTot
          rw [hz_def]
          have hle_cur : m0 ≤ applyMacroEdge mNext rest := hih.2.1
          have hpow_le : 3 ^ (dTot - curD) * applyMacroEdge mNext rest ≤ 2 ^ (sTot - curS) * mCur := by
            have hds_eq : dTot - curD = (dTot - newD) + 1 := by dsimp [newD]; omega
            have hss_eq : sTot - curS = (sTot - newS) + s := by dsimp [newS]; omega
            rw [hds_eq, hss_eq, Nat.pow_succ, Nat.pow_add]
            calc 3 ^ (dTot - newD) * 3 * applyMacroEdge mNext rest
                = 3 * (3 ^ (dTot - newD) * applyMacroEdge mNext rest) := by ac_rfl
              _ ≤ 3 * (2 ^ (sTot - newS) * mNext) := Nat.mul_le_mul_left 3 hih.2.2.2.2
              _ = 2 ^ (sTot - newS) * (3 * mNext) := by ac_rfl
              _ ≤ 2 ^ (sTot - newS) * (2 ^ s * mCur) := Nat.mul_le_mul_left _ (by omega)
              _ = 2 ^ (sTot - newS) * 2 ^ s * mCur := by ac_rfl
          exact ⟨hih.1, hle_cur, hih.2.2.1, hih.2.2.2.1, hpow_le⟩
        · simp [hnxt3] at hsc
      · simp [hcond] at hsc

private theorem upMacroTreeBudget_in_inSSyn_s18 (c : CWCert) (hvalid : isValidCW c = true)
    {u Y X : Nat} :
    ∀ B m : Nat, 1 ≤ B → Y ≤ m → c.minM ≤ m → m % 2 = 1 → m % 3 ≠ 0 →
      InSSyn u Y X m → m * B * 3 ^ (c.K - 1) ≤ 2 * X →
      ∀ z ∈ upMacroTreeBudget c m B, InSSyn u Y X z := by
  have hvalid' := hvalid
  unfold isValidCW at hvalid
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvalid
  rcases hvalid with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hK1, _⟩, _⟩, hminM3⟩, _⟩, _⟩, _⟩, _⟩, ht_len⟩, _⟩, hu_all⟩, htrees_all⟩
  have htree_spec : ∀ i : Nat, i < c.trees.length → checkTree c i (c.trees.getD i []) = true := by
    intro i hi; rw [List.all_eq_true] at htrees_all; exact htrees_all i (List.mem_range.mpr hi)
  have hu_spec : ∀ (idx den num uVal : Nat), c.uTable[idx]? = some (den, num, uVal) →
      1 ≤ den ∧ den < num := by
    have list_get_mem : ∀ (xs : List (Nat × Nat × Nat)) (i : Nat) (a : Nat × Nat × Nat),
        xs[i]? = some a → a ∈ xs := by
      intro xs; induction xs with
      | nil => intro _ _ h; simp at h
      | cons x xs ih => intro i a h; cases i with
        | zero => simp at h; subst h; exact List.mem_cons_self _ _
        | succ i' => simp at h; exact List.mem_cons_of_mem x (ih i' a h)
    intro idx den num uVal hget
    rw [List.all_eq_true] at hu_all
    have h := hu_all _ (list_get_mem c.uTable idx _ hget)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1, h.1.1.2⟩
  have hce_spec : ∀ (r wR : Nat) (es : List MacroEdge) (acc : Nat),
      checkTreeEdges c r wR es acc = true →
      ∀ e ∈ es, 1 ≤ e.steps.length ∧ e.steps.length < c.K ∧
        ∃ sTot d cTot rNext uVal,
          stepCheck c.K c.minM r e.steps = some (sTot, d, cTot, rNext) ∧
          sTot = e.steps.sum ∧ d = e.steps.length ∧
          c.uTable[e.uIdx]? = some (3 ^ d, 2 ^ sTot, uVal) ∧
          2 ^ sTot ≤ c.bThresh * 3 ^ d := by
    intro r wR es
    induction es with
    | nil => intro _ _ e he; simp at he
    | cons e es ih =>
      intro acc hce e' he'
      unfold checkTreeEdges at hce
      by_cases hemp : (e.steps.isEmpty || !decide (e.steps.length < c.K)) = true
      · have hemp2 : (e.steps.isEmpty || e.steps.length >= c.K) = true := by
          simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hemp ⊢
          rcases hemp with h1 | h2; exact Or.inl h1; exact Or.inr (by omega)
        simp only [hemp2, ↓reduceIte] at hce; contradiction
      · have hemp2 : (e.steps.isEmpty || e.steps.length >= c.K) = false := by
          cases h : (e.steps.isEmpty || e.steps.length >= c.K)
          · rfl
          · exfalso; apply hemp
            simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h ⊢
            rcases h with h1 | h2; exact Or.inl h1; exact Or.inr (by omega)
        simp only [hemp2, Bool.false_eq_true, ↓reduceIte] at hce
        cases hsc : stepCheck c.K c.minM r e.steps with
        | none => simp [hsc] at hce
        | some res =>
          rcases res with ⟨sTot, d, cTot, rNext⟩
          simp only [hsc] at hce
          cases hu : c.uTable[e.uIdx]? with
          | none => simp [hu] at hce
          | some uentry =>
            rcases uentry with ⟨uDen, uNum2, uVal⟩
            simp only [hu] at hce
            by_cases hud : (uDen != 3 ^ d || uNum2 != 2 ^ sTot) = true
            · simp [hud] at hce
            · have hudf : (uDen != 3 ^ d || uNum2 != 2 ^ sTot) = false := Bool.eq_false_iff.mpr hud
              simp only [hudf, Bool.false_eq_true, ↓reduceIte] at hce
              have hdu : uDen = 3 ^ d ∧ uNum2 = 2 ^ sTot := by
                simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hudf
                exact hudf
              have hkb_and_mw :
                  (2 ^ sTot - 1 ≤ c.kappa * (2 ^ sTot - 3 ^ d) ∧ 2 ^ sTot ≤ c.bThresh * 3 ^ d) ∧
                  checkTreeEdges c r wR es (acc + minLiftWGo (3 ^ (c.K - d)) rNext c.weights (3 ^ d) 0 * uVal) = true := by
                simp at hce
                exact ⟨hce.1, hce.2.2⟩
              rcases List.mem_cons.mp he' with rfl | he_tl
              · have hne_emp : ¬ e'.steps.isEmpty := by
                  intro he1; simp [he1] at hemp2
                have hlen1 : 1 ≤ e'.steps.length := by
                  cases hst : e'.steps with
                  | nil => simp [hst] at hne_emp
                  | cons _ _ => simp
                have hlenK : e'.steps.length < c.K := by
                  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hemp2; omega
                have hbth : 2 ^ sTot ≤ c.bThresh * 3 ^ d := hkb_and_mw.1.2
                have hsTot_eq : sTot = e'.steps.sum ∧ d = e'.steps.length := by
                  have h' := stepCheckGo_len_sum_s18 c.K c.minM e'.steps r 0 0 0 sTot d cTot rNext hsc
                  exact ⟨by simpa using h'.1, by simpa using h'.2⟩
                refine ⟨hlen1, hlenK, sTot, d, cTot, rNext, uVal, hsc, hsTot_eq.1, hsTot_eq.2,
                  by rw [← hdu.1, ← hdu.2]; exact hu, hbth⟩
              · exact ih _ hkb_and_mw.2 e' he_tl
  intro B
  induction B using Nat.strongRecOn with
  | ind B ih =>
    intro m hB hYm hm_min hm_odd hm3 hin hmB z hz
    by_cases hBb : B < c.bThresh
    · have hB0 : B ≠ 0 := by omega
      have hdef : upMacroTreeBudget c m B = [m] := by rw [upMacroTreeBudget]; simp [hB0, hBb]
      rw [hdef, List.mem_singleton] at hz; subst hz; exact hin
    · have hB0 : B ≠ 0 := by omega
      have hB_ge : c.bThresh ≤ B := by omega
      let r := m % 3 ^ c.K
      have hr_lt : r < 3 ^ c.K := Nat.mod_lt m (s18_pow3_pos c.K)
      have hr3 : r % 3 ≠ 0 := by
        have h1 : (m % 3 ^ c.K) % 3 = m % 3 := s18_mod_pow3_of_le hK1
        dsimp [r]; omega
      let i := unitIdx r
      have hi_lt : i < 2 * 3 ^ (c.K - 1) := unitIdx_lt_bound hK1 hr_lt hr3
      have hi_trees : i < c.trees.length := by omega
      let edges := c.trees.getD i []
      have hct := htree_spec i hi_trees
      unfold checkTree at hct
      by_cases hedge_empty : (edges.isEmpty || !noPrefixPairs (edges.map (·.steps))) = true
      · simp only [edges, hedge_empty, ↓reduceIte] at hct; contradiction
      · simp only [edges, hedge_empty, Bool.false_eq_true, ↓reduceIte] at hct
        have hr_inv : invUnitIdx i = r := invUnitIdx_unitIdx hr3
        rw [hr_inv] at hct
        have hdef : upMacroTreeBudget c m B =
            edges.flatMap (fun e =>
              let childB := (B * 3 ^ e.steps.length) / 2 ^ e.steps.sum
              if childB < B then upMacroTreeBudget c (applyMacroEdge m e.steps) childB else []) := by
          rw [upMacroTreeBudget]; simp [hB0, hBb, r, i, edges]
        rw [hdef, List.mem_flatMap] at hz
        rcases hz with ⟨e, he, hze⟩
        obtain ⟨_, he_lenK, sTot, d, cTot, rNext, uVal, hsc, hsTot, hdTot, hu_get, hbth⟩ :=
          hce_spec r (c.weights.getD i 0) edges 0 hct e he
        obtain ⟨_, hden_lt_num⟩ := hu_spec e.uIdx (3 ^ d) (2 ^ sTot) uVal hu_get
        let childB := (B * 3 ^ d) / 2 ^ sTot
        have hchildB_pos : 1 ≤ childB := by
          dsimp [childB]
          have hnum_le : 2 ^ sTot ≤ B * 3 ^ d := Nat.le_trans hbth (Nat.mul_le_mul_right _ hB_ge)
          by_cases h0 : (B * 3 ^ d) / 2 ^ sTot = 0
          · have hdiv := Nat.div_add_mod (B * 3 ^ d) (2 ^ sTot)
            have hmod := Nat.mod_lt (B * 3 ^ d) (s18_pow2_pos sTot)
            rw [h0, Nat.mul_zero, Nat.zero_add] at hdiv; omega
          · exact Nat.pos_of_ne_zero h0
        have hchildB_lt : childB < B := by
          dsimp [childB]
          have hmul_lt : B * 3 ^ d < B * 2 ^ sTot := Nat.mul_lt_mul_of_pos_left hden_lt_num hB
          have hdiv := Nat.div_add_mod (B * 3 ^ d) (2 ^ sTot)
          have hmod := Nat.mod_lt (B * 3 ^ d) (s18_pow2_pos sTot)
          have : 2 ^ sTot * ((B * 3 ^ d) / 2 ^ sTot) < B * 2 ^ sTot := by omega
          rw [Nat.mul_comm B (2 ^ sTot)] at this
          exact Nat.lt_of_mul_lt_mul_left this
        rw [← hsTot, ← hdTot] at hze
        simp only [hchildB_lt, ↓reduceIte] at hze
        let mEnd := applyMacroEdge m e.steps
        have hmEnd_le_prod : mEnd ≤ (2 ^ sTot * m) / 3 ^ d := by
          have h1 : 3 ^ d * mEnd ≤ 2 ^ sTot * m := by
            have h3d : ∀ (rs : List Nat) (x r' cS cD cC : Nat),
                cD + rs.length < c.K → x % 3 ^ (c.K - cD) = r' → r' % 3 ≠ 0 → x % 2 = 1 →
                stepCheckGo c.K c.minM r' cS cD cC rs = some (sTot, d, cTot, rNext) →
                3 ^ (d - cD) * applyMacroEdge x rs ≤ 2 ^ (sTot - cS) * x := by
              intro rs; induction rs with
              | nil =>
                intro x r' cS cD cC _ _ _ _ h
                simp [stepCheckGo] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
                simp [applyMacroEdge]
              | cons s1 rs1 ihr =>
                intro x r' cS cD cC hK' hmod' hr' hx' h
                unfold stepCheckGo at h
                by_cases hs10 : s1 == 0
                · simp [hs10] at h
                · simp only [hs10, Bool.false_eq_true, ↓reduceIte] at h
                  by_cases hcnd : (3 ^ (cD + 1) < 2 ^ (cS + s1) &&
                      cC * 2 ^ s1 + 3 ^ cD < (2 ^ (cS + s1) - 3 ^ (cD + 1)) * c.minM &&
                      (r' * 2 ^ s1) % 3 == 1) = true
                  · simp only [hcnd, ↓reduceIte] at h
                    by_cases hnx : ((((r' * 2 ^ s1 - 1) / 3) % 3 ^ (c.K - (cD + 1))) % 3 != 0) = true
                    · simp only [hnx, ↓reduceIte] at h
                      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcnd
                      have hx_mod3 : x % 3 = r' % 3 := by
                        have h1 : 1 ≤ c.K - cD := by simp at hK'; omega
                        rw [← hmod']; exact (s18_mod_pow3_of_le h1).symm
                      have hx2s : (2 ^ s1 * x) % 3 = 1 := by
                        have h1 : (2 ^ s1 * x) % 3 = ((2 ^ s1 % 3) * (x % 3)) % 3 := Nat.mul_mod _ _ 3
                        have h2 : (r' * 2 ^ s1) % 3 = ((r' % 3) * (2 ^ s1 % 3)) % 3 := Nat.mul_mod _ _ 3
                        rw [hx_mod3, Nat.mul_comm (2 ^ s1 % 3) (r' % 3), ← h2, hcnd.2] at h1
                        exact h1
                      let xN := (2 ^ s1 * x - 1) / 3
                      have hxN_eq : 3 * xN + 1 = 2 ^ s1 * x := by
                        dsimp [xN]; have : 1 ≤ 2 ^ s1 * x := Nat.mul_pos (s18_pow2_pos s1) (by omega); omega
                      have hxN_mod : xN % 3 ^ (c.K - (cD + 1)) = ((r' * 2 ^ s1 - 1) / 3) % 3 ^ (c.K - (cD + 1)) := by
                        have hKs : c.K - cD = (c.K - (cD + 1)) + 1 := by simp at hK'; omega
                        let q := x / 3 ^ (c.K - cD)
                        have hxq : x = r' + q * 3 ^ (c.K - cD) := by
                          have hdiv := Nat.div_add_mod x (3 ^ (c.K - cD))
                          rw [Nat.mul_comm (3 ^ (c.K - cD)), hmod'] at hdiv
                          dsimp [q]; omega
                        have hps : 3 ^ (c.K - cD) = 3 * 3 ^ (c.K - (cD + 1)) := by
                          conv => lhs; rw [hKs, Nat.pow_succ, Nat.mul_comm]
                        have hdiv_r' : 3 * ((r' * 2 ^ s1 - 1) / 3) = r' * 2 ^ s1 - 1 := by
                          have hmodr : (r' * 2 ^ s1) % 3 = 1 := hcnd.2
                          omega
                        have h3x : 3 * xN = 3 * ((r' * 2 ^ s1 - 1) / 3 + q * 2 ^ s1 * 3 ^ (c.K - (cD + 1))) := by
                          have hA : 2 ^ s1 * x - 1 = (r' * 2 ^ s1 - 1) + 3 * (q * 2 ^ s1 * 3 ^ (c.K - (cD + 1))) := by
                            rw [hxq, Nat.mul_add, hps]
                            have hB : 2 ^ s1 * r' = r' * 2 ^ s1 := by ac_rfl
                            have hC : 2 ^ s1 * (q * (3 * 3 ^ (c.K - (cD + 1)))) = 3 * (q * 2 ^ s1 * 3 ^ (c.K - (cD + 1))) := by ac_rfl
                            rw [hB, hC]; omega
                          rw [Nat.mul_add, hdiv_r']; omega
                        have hxe : xN = (r' * 2 ^ s1 - 1) / 3 + (q * 2 ^ s1) * 3 ^ (c.K - (cD + 1)) :=
                          Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h3x
                        rw [hxe, Nat.add_mul_mod_self_right]
                      have h2s_ev : (2 ^ s1 * x) % 2 = 0 := by
                        have hs1_pos : 1 ≤ s1 := by
                          have : s1 ≠ 0 := by intro h0; subst h0; simp at hs10
                          omega
                        have hsp : s1 = (s1 - 1) + 1 := by omega
                        rw [hsp, Nat.pow_succ]
                        have hm : 2 ^ (s1 - 1) * 2 * x = 2 * (2 ^ (s1 - 1) * x) := by ac_rfl
                        rw [hm]; omega
                      have hxN_odd : xN % 2 = 1 := by omega
                      have hrec := ihr xN (((r' * 2 ^ s1 - 1) / 3) % 3 ^ (c.K - (cD + 1))) (cS + s1) (cD + 1)
                        (cC * 2 ^ s1 + 3 ^ cD) (by simp at hK'; omega) hxN_mod (by simpa using hnx) hxN_odd h
                      have hds := stepCheckGo_len_sum_s18 c.K c.minM rs1 _ (cS + s1) (cD + 1) _ sTot d cTot rNext h
                      have hd_ge : cD + 1 ≤ d := by omega
                      have hs_ge : cS + s1 ≤ sTot := by omega
                      rw [show d - cD = (d - (cD + 1)) + 1 by omega, show sTot - cS = (sTot - (cS + s1)) + s1 by omega,
                          Nat.pow_succ, Nat.pow_add]
                      change 3 ^ (d - (cD + 1)) * 3 * applyMacroEdge xN rs1 ≤
                        2 ^ (sTot - (cS + s1)) * 2 ^ s1 * x
                      calc 3 ^ (d - (cD + 1)) * 3 * applyMacroEdge xN rs1
                          = 3 * (3 ^ (d - (cD + 1)) * applyMacroEdge xN rs1) := by ac_rfl
                        _ ≤ 3 * (2 ^ (sTot - (cS + s1)) * xN) := Nat.mul_le_mul_left 3 hrec
                        _ = 2 ^ (sTot - (cS + s1)) * (3 * xN) := by ac_rfl
                        _ ≤ 2 ^ (sTot - (cS + s1)) * (2 ^ s1 * x) := Nat.mul_le_mul_left _ (by omega)
                        _ = 2 ^ (sTot - (cS + s1)) * 2 ^ s1 * x := by ac_rfl
                    · simp [hnx] at h
                  · simp [hcnd] at h
            have h3d_mEnd := h3d e.steps m r 0 0 0 (by simpa using he_lenK) rfl hr3 hm_odd hsc
            simpa using h3d_mEnd
          rw [Nat.le_div_iff_mul_le (s18_pow3_pos d), Nat.mul_comm]
          exact h1
        have hmEnd_childB : mEnd * childB ≤ m * B := by
          have h1 : 3 ^ d * (mEnd * childB) = childB * (3 ^ d * mEnd) := by ac_rfl
          have h3d_m : 3 ^ d * mEnd ≤ 2 ^ sTot * m :=
            Nat.le_trans (Nat.mul_le_mul_left (3 ^ d) hmEnd_le_prod) (Nat.mul_div_le (2 ^ sTot * m) (3 ^ d))
          have h2 : childB * (3 ^ d * mEnd) ≤ childB * (2 ^ sTot * m) := Nat.mul_le_mul_left _ h3d_m
          have h3 : childB * (2 ^ sTot * m) = (childB * 2 ^ sTot) * m := by ac_rfl
          have h4 : childB * 2 ^ sTot ≤ B * 3 ^ d := by dsimp [childB]; exact Nat.div_mul_le_self _ _
          have h5 : (childB * 2 ^ sTot) * m ≤ (B * 3 ^ d) * m := Nat.mul_le_mul_right m h4
          have h6 : 3 ^ d * (mEnd * childB) ≤ 3 ^ d * (m * B) := by
            have hre : (B * 3 ^ d) * m = 3 ^ d * (m * B) := by ac_rfl
            omega
          exact Nat.le_of_mul_le_mul_left h6 (s18_pow3_pos d)
        have h2sTot_m : 2 ^ sTot * m ≤ 2 * X := by
          have h1 : 2 ^ sTot ≤ B * 3 ^ d := Nat.le_trans hbth (Nat.mul_le_mul_right _ hB_ge)
          have h2 : 3 ^ d ≤ 3 ^ (c.K - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          have h3 : 2 ^ sTot ≤ B * 3 ^ (c.K - 1) := Nat.le_trans h1 (Nat.mul_le_mul_left B h2)
          have h4 : 2 ^ sTot * m ≤ (B * 3 ^ (c.K - 1)) * m := Nat.mul_le_mul_right m h3
          have h5 : (B * 3 ^ (c.K - 1)) * m = m * B * 3 ^ (c.K - 1) := by ac_rfl
          omega
        have hspec := stepCheckGo_in_inSSyn (u := u) (Y := Y) (X := X) hminM3 e.steps m m r 0 0 0 sTot d cTot rNext
          (by simpa using he_lenK) hYm hm_min (Nat.le_refl m) (by simp [r]) hr3 hm_odd (by simp) hsc hin h2sTot_m
        have hmEnd_B : mEnd * childB * 3 ^ (c.K - 1) ≤ 2 * X :=
          Nat.le_trans (Nat.mul_le_mul_right _ hmEnd_childB) hmB
        exact ih childB hchildB_lt mEnd hchildB_pos (Nat.le_trans hYm hspec.2.1) (Nat.le_trans hm_min hspec.2.1)
          hspec.2.2.1 hspec.2.2.2.1 hspec.1 hmEnd_B z hze

/-- Generalized tree leaf-branch conservation for finite zero-leakage forward-closed sets `S`:
    if every node `n ∈ S` either has unique parent `f n ∈ S` or is an exit (`f n ∉ S`, `W`),
    then `∑_{n ∈ S} 1 = |W| + ∑_{n ∈ S} indeg_S(n)` (`|S_0| = |S_2| + 2*|S_3| + |W|` when `indeg ≤ 3`). -/
theorem tree_degree_conservation_s18 (S : List Nat) (f : Nat → Nat) (hnd : S.Nodup) :
    let exits := S.filter (fun n => !decide (f n ∈ S))
    let indeg (n : Nat) : Nat := (S.filter (fun x => decide (f x = n))).length
    let S0 := S.filter (fun n => decide (indeg n = 0))
    let S2 := S.filter (fun n => decide (indeg n = 2))
    let S3 := S.filter (fun n => decide (indeg n = 3))
    (∀ n ∈ S, indeg n ≤ 3) →
    S0.length = S2.length + 2 * S3.length + exits.length := by
  intro exits indeg S0 S2 S3 hdeg3
  have hsum_edges : (S.map indeg).sum = (S.filter (fun x => decide (f x ∈ S))).length := by
    have hgen : ∀ (xs : List Nat),
        (S.map (fun n => (xs.filter (fun x => decide (f x = n))).length)).sum =
          (xs.filter (fun x => decide (f x ∈ S))).length := by
      intro xs
      induction xs with
      | nil =>
        have hzero : ∀ l : List Nat, (l.map (fun _ => 0)).sum = 0 := by
          intro l; induction l <;> simp [*]
        simpa using hzero S
      | cons x xs ih =>
        simp only [List.filter_cons]
        by_cases hfx : f x ∈ S
        · have hfx_b : decide (f x ∈ S) = true := decide_eq_true hfx
          simp only [hfx_b, ↓reduceIte, List.length_cons]
          have hmap_add : S.map (fun n => ((if decide (f x = n) then x :: xs.filter (fun y => decide (f y = n))
              else xs.filter (fun y => decide (f y = n))).length)) =
              S.map (fun n => (if f x = n then 1 else 0) + (xs.filter (fun y => decide (f y = n))).length) := by
            congr 1; funext n
            by_cases heq : f x = n
            · simp [heq]; omega
            · simp [heq]
          have hsum_split : ∀ (ys : List Nat) (g₁ g₂ : Nat → Nat),
              (ys.map (fun n => g₁ n + g₂ n)).sum = (ys.map g₁).sum + (ys.map g₂).sum := by
            intro ys g₁ g₂; induction ys with
            | nil => simp
            | cons y ys ihy => simp only [List.map_cons, List.sum_cons, ihy]; omega
          have hdelta : ∀ (ys : List Nat), ys.Nodup →
              (ys.map (fun n => if f x = n then 1 else 0)).sum = if f x ∈ ys then 1 else 0 := by
            intro ys hys; induction ys with
            | nil => simp
            | cons y ys ihy =>
              rw [List.Nodup, List.pairwise_cons] at hys
              simp only [List.map_cons, List.sum_cons, ihy hys.2]
              by_cases hfy : f x = y
              · subst hfy; have hnotin : f x ∉ ys := fun h => hys.1 (f x) h rfl
                simp [hnotin]
              · have hmem : f x ∈ y :: ys ↔ f x ∈ ys := by simp [hfy]
                simp [hfy, hmem]
          rw [hmap_add, hsum_split, hdelta S hnd, if_pos hfx, ih]
          omega
        · have hfx_f : decide (f x ∈ S) = false := decide_eq_false hfx
          simp only [hfx_f, Bool.false_eq_true, ↓reduceIte]
          have hmap_eq : S.map (fun n => ((if decide (f x = n) then x :: xs.filter (fun y => decide (f y = n))
              else xs.filter (fun y => decide (f y = n))).length)) =
              S.map (fun n => (xs.filter (fun y => decide (f y = n))).length) := by
            apply List.map_inj_left.mpr
            intro n hn
            have hne : f x ≠ n := fun h => hfx (h ▸ hn)
            simp [hne]
          rw [← ih]
          exact congrArg List.sum hmap_eq
    exact hgen S
  have hpart_edges : S.length = (S.filter (fun x => decide (f x ∈ S))).length + exits.length := by
    have hgen : ∀ (xs : List Nat) (p : Nat → Bool),
        xs.length = (xs.filter p).length + (xs.filter (fun z => !p z)).length := by
      intro xs p
      induction xs with
      | nil => simp
      | cons x xs ih =>
        simp only [List.filter_cons, List.length_cons]
        cases p x <;> simp <;> omega
    exact hgen S (fun x => decide (f x ∈ S))
  have hpart_deg : ∀ (xs : List Nat), (∀ n ∈ xs, indeg n ≤ 3) →
      xs.length = (xs.filter (fun n => decide (indeg n = 0))).length +
        (xs.filter (fun n => decide (indeg n = 1))).length +
        (xs.filter (fun n => decide (indeg n = 2))).length +
        (xs.filter (fun n => decide (indeg n = 3))).length ∧
      (xs.map indeg).sum = (xs.filter (fun n => decide (indeg n = 1))).length +
        2 * (xs.filter (fun n => decide (indeg n = 2))).length +
        3 * (xs.filter (fun n => decide (indeg n = 3))).length := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons n xs ih =>
      have hn3 := hxs n (List.mem_cons_self _ _)
      have ih' := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
      simp only [List.length_cons, List.map_cons, List.sum_cons, List.filter_cons]
      (rcases (by omega : indeg n = 0 ∨ indeg n = 1 ∨ indeg n = 2 ∨ indeg n = 3) with
        h0 | h0 | h0 | h0) <;> simp [h0] <;> omega
  obtain ⟨hS_len, hS_sum⟩ := hpart_deg S hdeg3
  change S0.length = S2.length + 2 * S3.length + exits.length
  dsimp only [S0, S2, S3]
  omega

private def s18ListMemB (xs : List Nat) (z : Nat) : Bool :=
  xs.any (· == z)

private theorem s18ListMemB_iff (xs : List Nat) (z : Nat) : s18ListMemB xs z = true ↔ z ∈ xs := by
  simp [s18ListMemB]

private def s18SSynStep (Y x : Nat) (xs : List Nat) : List Nat :=
  let c1 := (xs.filter (fun y => decide (2 * y ≤ x))).map (2 * ·)
  let c2 := (xs.filter (fun y => decide (y % 3 = 2 ∧ (3 * Y + 2) / 2 ≤ y))).map (fun y => (2 * y - 1) / 3)
  (List.range (x + 1)).filter (fun z =>
    s18ListMemB xs z || s18ListMemB c1 z || s18ListMemB c2 z)

private def s18SSynListAux (Y x : Nat) : Nat → List Nat → List Nat
  | 0, xs => xs
  | k + 1, xs => s18SSynListAux Y x k (s18SSynStep Y x xs)

def s18SSynList (b Y x : Nat) : List Nat :=
  s18SSynListAux Y x (x - Y + 1) (if Y ≤ b ∧ b ≤ x then [b] else [])

private theorem s18SSynStep_props {b Y x : Nat} (_hYb : Y ≤ b) (_hbx : b ≤ x) (xs : List Nat)
    (hxs : ∀ y ∈ xs, InSSyn b Y x y) :
    (s18SSynStep Y x xs).Nodup ∧
    (∀ z ∈ xs, Y ≤ z → z ≤ x → z ∈ s18SSynStep Y x xs) ∧
    (∀ z ∈ s18SSynStep Y x xs, InSSyn b Y x z) ∧
    (∀ y ∈ xs, 2 * y ≤ x → 2 * y ∈ s18SSynStep Y x xs) ∧
    (∀ y ∈ xs, y % 3 = 2 → (3 * Y + 2) / 2 ≤ y → (2 * y - 1) / 3 ∈ s18SSynStep Y x xs) := by
  refine ⟨s18_nodup_filter _ _ (List.nodup_range _), ?_, ?_, ?_, ?_⟩
  · intro z hz hYz hzx
    unfold s18SSynStep; rw [List.mem_filter, List.mem_range]; refine ⟨by omega, ?_⟩
    simp [(s18ListMemB_iff xs z).mpr hz]
  · intro z hz
    unfold s18SSynStep at hz; rw [List.mem_filter, List.mem_range] at hz
    rcases hz with ⟨_, hcond⟩
    simp only [Bool.or_eq_true, s18ListMemB_iff] at hcond
    rcases hcond with (hz_xs | hz_c1) | hz_c2
    · exact hxs z hz_xs
    · rw [List.mem_map] at hz_c1; rcases hz_c1 with ⟨y, hy_f, rfl⟩; rw [List.mem_filter] at hy_f
      exact InSSyn.double (hxs y hy_f.1) (by simpa using hy_f.2)
    · rw [List.mem_map] at hz_c2; rcases hz_c2 with ⟨y, hy_f, rfl⟩; rw [List.mem_filter] at hy_f
      have hcond2 : y % 3 = 2 ∧ (3 * Y + 2) / 2 ≤ y := by simpa using hy_f.2
      exact InSSyn.predOdd (hxs y hy_f.1) hcond2.1 hcond2.2
  · intro y hy h2y
    unfold s18SSynStep; rw [List.mem_filter, List.mem_range]; refine ⟨by omega, ?_⟩
    simp only [Bool.or_eq_true, s18ListMemB_iff]; left; right
    rw [List.mem_map]; exact ⟨y, List.mem_filter.mpr ⟨hy, by simpa using h2y⟩, rfl⟩
  · intro y hy hymod hyceil
    unfold s18SSynStep; rw [List.mem_filter, List.mem_range]
    have hq_le : (2 * y - 1) / 3 ≤ x := by have := (inSSyn_bounds_and_path_s18 (hxs y hy)).2.1; omega
    refine ⟨by omega, ?_⟩
    simp only [Bool.or_eq_true, s18ListMemB_iff]; right
    rw [List.mem_map]; exact ⟨y, List.mem_filter.mpr ⟨hy, by simpa using And.intro hymod hyceil⟩, rfl⟩

private theorem s18SSynListAux_sound {b Y x : Nat} (hYb : Y ≤ b) (hbx : b ≤ x) :
    ∀ k xs, (∀ y ∈ xs, InSSyn b Y x y) →
      (∀ z ∈ s18SSynListAux Y x k xs, InSSyn b Y x z) ∧
      (1 ≤ k → (s18SSynListAux Y x k xs).Nodup) := by
  intro k; induction k with
  | zero => intro xs hxs; exact ⟨hxs, fun h => by omega⟩
  | succ k ih =>
    intro xs hxs
    obtain ⟨hnd, _, hsound, _, _⟩ := s18SSynStep_props hYb hbx xs hxs
    have hrec := ih (s18SSynStep Y x xs) hsound
    refine ⟨hrec.1, fun _ => ?_⟩
    cases k with | zero => exact hnd | succ _ => exact hrec.2 (by omega)

private theorem s18SSynList_spec {b Y x : Nat} (hYb : Y ≤ b) (hbx : b ≤ x) :
    (s18SSynList b Y x).Nodup ∧
    ∀ n : Nat, n ∈ s18SSynList b Y x ↔ InSSyn b Y x n := by
  have hinit : ∀ y ∈ (if Y ≤ b ∧ b ≤ x then [b] else []), InSSyn b Y x y := by
    intro y hy; simp only [hYb, hbx, and_self, ↓reduceIte, List.mem_singleton] at hy
    subst hy; exact InSSyn.base hYb hbx
  obtain ⟨hsound, hnd⟩ := s18SSynListAux_sound hYb hbx (x - Y + 1) _ hinit
  have hnd' : (s18SSynList b Y x).Nodup := hnd (by omega)
  let f : Nat → List Nat := fun k => s18SSynListAux Y x k (if Y ≤ b ∧ b ≤ x then [b] else [])
  have hshift : ∀ k xs, s18SSynListAux Y x (k + 1) xs = s18SSynStep Y x (s18SSynListAux Y x k xs) := by
    intro k; induction k with
    | zero => intro xs; rfl
    | succ k ih => intro xs; change s18SSynListAux Y x (k + 1) _ = _; exact ih (s18SSynStep Y x xs)
  have hsub_len : ∀ k : Nat, 1 ≤ k → (f k).length ≤ x - Y + 1 := by
    intro k hk
    have hnd_k := (s18SSynListAux_sound hYb hbx k _ hinit).2 hk
    have hsound_k := (s18SSynListAux_sound hYb hbx k _ hinit).1
    let box := (List.range (x - Y + 1)).map (fun i => Y + i)
    have hbox : ∀ z ∈ f k, z ∈ box := by
      intro z hz; have hb := inSSyn_bounds_and_path_s18 (hsound_k z hz)
      dsimp only [box]; rw [List.mem_map]; exact ⟨z - Y, List.mem_range.mpr (by omega), by omega⟩
    simpa [box, List.length_map, List.length_range] using s18_nodup_sublist_len_le (f k) box hnd_k hbox
  have hmono_sub : ∀ k : Nat, ∀ z ∈ f k, z ∈ f (k + 1) := by
    intro k z hz; rw [show f (k + 1) = s18SSynStep Y x (f k) from hshift k _]
    have hsound_k := (s18SSynListAux_sound hYb hbx k _ hinit).1
    have hb := inSSyn_bounds_and_path_s18 (hsound_k z hz)
    exact (s18SSynStep_props hYb hbx (f k) hsound_k).2.1 z hz hb.1 hb.2.1
  have hmono_len : ∀ k : Nat, (f k).length ≤ (f (k + 1)).length := by
    intro k; have hnd_k : (f k).Nodup := by
      cases k with
      | zero => simp [f, s18SSynListAux, hYb, hbx]
      | succ k' => exact (s18SSynListAux_sound hYb hbx (k' + 1) _ hinit).2 (by omega)
    exact s18_nodup_sublist_len_le (f k) (f (k + 1)) hnd_k (hmono_sub k)
  have hex_stab : ∃ k : Nat, k ≤ x - Y + 1 ∧ (f (k + 1)).length = (f k).length := by
    apply Classical.byContradiction; intro hno
    have hstrict : ∀ k : Nat, k ≤ x - Y + 1 → (f k).length + 1 ≤ (f (k + 1)).length := by
      intro k hk; have hne : (f (k + 1)).length ≠ (f k).length := fun h => hno ⟨k, hk, h⟩
      have hle := hmono_len k; omega
    have hgrow : ∀ k : Nat, k ≤ x - Y + 2 → k ≤ (f k).length := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ihk => intro hk; have h1 := ihk (by omega); have h2 := hstrict k (by omega); omega
    have hge := hgrow (x - Y + 2) (Nat.le_refl _)
    have hle := hsub_len (x - Y + 2) (by omega); omega
  rcases hex_stab with ⟨k₀, _, hk₀_eq⟩
  have hcomplete_k0 : ∀ n : Nat, InSSyn b Y x n → n ∈ f k₀ := by
    have hclosed_k0 : ∀ z ∈ f (k₀ + 1), z ∈ f k₀ := by
      have hnd_k0 : (f k₀).Nodup := by
        cases k₀ with
        | zero => simp [f, s18SSynListAux, hYb, hbx]
        | succ k' => exact (s18SSynListAux_sound hYb hbx (k' + 1) _ hinit).2 (by omega)
      suffices hs : ∀ as bs : List Nat, as.Nodup → (∀ z ∈ as, z ∈ bs) → bs.length = as.length →
          ∀ z ∈ bs, z ∈ as from hs (f k₀) (f (k₀ + 1)) hnd_k0 (hmono_sub k₀) hk₀_eq
      intro as; induction as with
      | nil => intro bs _ _ hlen z hz; cases bs with | nil => simp at hz | cons _ _ => simp at hlen
      | cons a rest iha =>
        intro bs hnd_a hsub_a hlen z hz
        rw [List.Nodup, List.pairwise_cons] at hnd_a
        have ha_bs : a ∈ bs := hsub_a a (List.mem_cons_self _ _)
        have hmem_erase : ∀ w ∈ rest, w ∈ bs.erase a := fun w hw =>
          (List.mem_erase_of_ne (fun heq => hnd_a.1 w hw heq.symm)).mpr (hsub_a w (List.mem_cons_of_mem _ hw))
        have hlen_erase : (bs.erase a).length = bs.length - 1 := List.length_erase_of_mem ha_bs
        have hbs_pos : 0 < bs.length := List.length_pos_of_mem ha_bs
        have hlen' : (bs.erase a).length = rest.length := by simp at hlen; omega
        by_cases hza : z = a
        · subst hza; exact List.mem_cons_self _ _
        · exact List.mem_cons_of_mem _ (iha (bs.erase a) hnd_a.2 hmem_erase hlen' z ((List.mem_erase_of_ne hza).mpr hz))
    have hsound_k0 := (s18SSynListAux_sound hYb hbx k₀ _ hinit).1
    have hstep_k0 := s18SSynStep_props hYb hbx (f k₀) hsound_k0
    intro n hn; induction hn with
    | base _ _ =>
      have hb_0 : b ∈ f 0 := by simp [f, s18SSynListAux, hYb, hbx]
      have hmono_iter : ∀ t : Nat, ∀ z ∈ f 0, z ∈ f t := by
        intro t; induction t with | zero => exact fun z hz => hz | succ t iht => exact fun z hz => hmono_sub t z (iht z hz)
      exact hmono_iter k₀ b hb_0
    | @double y _ h2 ih =>
      exact hclosed_k0 _ (by dsimp only [f]; rw [hshift k₀ _]; exact hstep_k0.2.2.2.1 y ih h2)
    | @predOdd y _ hm3 hceil ih =>
      exact hclosed_k0 _ (by dsimp only [f]; rw [hshift k₀ _]; exact hstep_k0.2.2.2.2 y ih hm3 hceil)
  have hmono_diff : ∀ d : Nat, ∀ z ∈ f k₀, z ∈ f (k₀ + d) := by
    intro d
    induction d with
    | zero => exact fun z hz => hz
    | succ d ihd => exact fun z hz => hmono_sub (k₀ + d) z (ihd z hz)
  refine ⟨hnd', fun n => ⟨fun hn => hsound n hn, fun hn => ?_⟩⟩
  change n ∈ f (x - Y + 1)
  rw [show x - Y + 1 = k₀ + (x - Y + 1 - k₀) by omega]
  exact hmono_diff (x - Y + 1 - k₀) n (hcomplete_k0 n hn)

/-- **Track M (`No-Go #24` Part 2): Unconditional Wide-Ratio `3n+1` Embeddings `S^*_{wr-emb}(K, M, Y)`**:
    For ALL `K ≥ 7, M ≥ 120`, setting `Z := M * 2^K - 1, X := M * 3^K - 2`, and for ALL `2 ≤ Y ≤ Z`:
    there exists `mStar ∈ topChannelAntichain M K` and `S_wr := s18SSynList (exitRootMK mStar M K) Y X`
    satisfying pairwise disjointness, strict zero-leakage forward closure with sole exit `{u_{m^*}} ⊆ W_top(X)`,
    backward affine closure, `upBranchBudget` + general `CWCert` `upMacroTreeBudget` containment,
    tree degree conservation `|S_0| = |S_2| + 1`, and `|S_wr| * M ≤ 24 * X`. -/
theorem nogo24_wide_ratio_embeddings {K M Y : Nat} (hK : 7 ≤ K) (hM : 120 ≤ M)
    (hY2 : 2 ≤ Y) (hYZ : Y ≤ M * 2 ^ K - 1) :
    let X := M * 3 ^ K - 2
    ∃ mStar ∈ topChannelAntichain M K,
      let u := exitRootMK mStar M K
      let b := exitStartMK mStar K
      let S_wr := s18SSynList u Y X
      S_wr.Nodup ∧ S_wr ≠ [] ∧ b ∈ S_wr ∧ u ∈ S_wr ∧
      (∀ n ∈ S_wr, Y ≤ n ∧ n ≤ X) ∧
      (∀ n ∈ S_wr, T n ≤ X → T n ∈ S_wr) ∧
      (∀ n ∈ S_wr, inWTop X n ↔ n = u) ∧
      (∀ n ∈ S_wr, 2 * n ≤ X → 2 * n ∈ S_wr) ∧
      (∀ n ∈ S_wr, n % 3 = 2 → (3 * Y + 2) / 2 ≤ n → (2 * n - 1) / 3 ∈ S_wr) ∧
      (∀ m₁ ∈ topChannelAntichain M K, ∀ m₂ ∈ topChannelAntichain M K, ∀ n : Nat,
        n ∈ s18SSynList (exitRootMK m₁ M K) Y X →
        n ∈ s18SSynList (exitRootMK m₂ M K) Y X → m₁ = m₂) ∧
      (∀ z ∈ upBranchBudget b ((2 * X - 1) / (3 * b)), z ∈ S_wr) ∧
      (∀ (c : CWCert) (B_cw : Nat), isValidCW c = true → c.minM ≤ b → 1 ≤ B_cw →
        b * B_cw * 3 ^ (c.K - 1) ≤ 2 * X → ∀ z ∈ upMacroTreeBudget c b B_cw, z ∈ S_wr) ∧
      ((S_wr.filter (fun n => decide ((S_wr.filter (fun x => decide (T x = n))).length = 0))).length =
       (S_wr.filter (fun n => decide ((S_wr.filter (fun x => decide (T x = n))).length = 2))).length + 1) ∧
      S_wr.length * M ≤ 24 * X ∧
      (M = 3 ^ K → S_wr.length ^ 2 < 576 * (X + 2)) := by
  intro X
  have hanti := nogo22_antichain_and_top_window hK hM
  obtain ⟨hM_nd, hM_card, hanti_all, hanti_inj⟩ := hanti
  have hM_ne : topChannelAntichain M K ≠ [] := by
    intro hnil; rw [hnil, List.length_nil, Nat.mul_zero] at hM_card; omega
  have hex_min : ∀ ms : List Nat, ms ≠ [] →
      ∃ mStar ∈ ms, ∀ m ∈ ms,
        (s18SSynList (exitRootMK mStar M K) Y X).length ≤
          (s18SSynList (exitRootMK m M K) Y X).length := by
    intro ms hne
    induction ms with
    | nil => exact absurd rfl hne
    | cons a rest ih =>
      cases rest with
      | nil => exact ⟨a, List.mem_cons_self _ _, fun m hm => by simp at hm; subst hm; exact Nat.le_refl _⟩
      | cons a' rest' =>
        obtain ⟨m', hm'_mem, hm'_min⟩ := ih (by simp)
        by_cases hle : (s18SSynList (exitRootMK a M K) Y X).length ≤
            (s18SSynList (exitRootMK m' M K) Y X).length
        · refine ⟨a, List.mem_cons_self _ _, fun m hm => ?_⟩
          rcases List.mem_cons.mp hm with rfl | hm_rest
          · exact Nat.le_refl _
          · exact Nat.le_trans hle (hm'_min m hm_rest)
        · refine ⟨m', List.mem_cons_of_mem _ hm'_mem, fun m hm => ?_⟩
          rcases List.mem_cons.mp hm with rfl | hm_rest
          · omega
          · exact hm'_min m hm_rest
  obtain ⟨mStar, hmStar_mem, hmStar_min⟩ := hex_min (topChannelAntichain M K) hM_ne
  let Z := M * 2 ^ K - 1
  have hZ_le_X : Z ≤ X := by
    have h23 : 2 ^ K + 1 ≤ 3 ^ K := by
      have hgap : ∀ k : Nat, 7 ≤ k → 2 ^ k + 1 ≤ 3 ^ k := by
        intro k hk; induction k with
        | zero => omega
        | succ k ih =>
          by_cases hk7 : 7 ≤ k
          · have := ih hk7; rw [Nat.pow_succ 2, Nat.pow_succ 3]; omega
          · have hk6 : k = 6 := by omega
            subst hk6; decide
      exact hgap K hK
    have h1 : M * (2 ^ K + 1) ≤ M * 3 ^ K := Nat.mul_le_mul_left M h23
    rw [Nat.mul_add, Nat.mul_one] at h1
    have hpos : 1 ≤ M * 2 ^ K := Nat.mul_pos (by omega) (s18_pow2_pos K)
    dsimp [Z, X]; omega
  have hbasic_m : ∀ m ∈ topChannelAntichain M K,
      let u := exitRootMK m M K
      let S := s18SSynList u Y X
      Y ≤ u ∧ u ≤ X ∧ S.Nodup ∧ (∀ n, n ∈ S ↔ InSSyn u Y X n) ∧ S ≠ [] ∧
      exitStartMK m K ∈ S ∧ u ∈ S ∧
      (∀ n ∈ S, Y ≤ n ∧ n ≤ X) ∧
      (∀ n ∈ S, T n ≤ X → T n ∈ S) ∧
      (∀ n ∈ S, inWTop X n ↔ n = u) ∧
      (∀ n ∈ S, 2 * n ≤ X → 2 * n ∈ S) ∧
      (∀ n ∈ S, n % 3 = 2 → (3 * Y + 2) / 2 ≤ n → (2 * n - 1) / 3 ∈ S) := by
    intro m hm
    have hsub := (nogo22_zero_leakage_and_disjoint hK hM).1 m hm
    obtain ⟨hbm_lo, _, _, _, ⟨hu_wtop_lo, hu_le, hu_odd⟩, hTu_gt⟩ := hanti_all m hm
    have hu_in_lf : exitRootMK m M K ∈ sLeakFree m M K := hsub.2.2.2.1
    have hu_bounds := hsub.2.2.2.2.1 (exitRootMK m M K) hu_in_lf
    have hu_Y : Y ≤ exitRootMK m M K := Nat.le_trans hYZ hu_bounds.1
    have hu_X : exitRootMK m M K ≤ X := hu_bounds.2
    obtain ⟨hS_nd, hS_iff⟩ := s18SSynList_spec hu_Y hu_X
    have hu_in : exitRootMK m M K ∈ s18SSynList (exitRootMK m M K) Y X :=
      (hS_iff _).mpr (InSSyn.base hu_Y hu_X)
    have hS_ne : s18SSynList (exitRootMK m M K) Y X ≠ [] := by
      intro hnil; rw [hnil] at hu_in; simp at hu_in
    have hb_syn : InSSyn (exitRootMK m M K) Y X (exitStartMK m K) := by
      have hb_lf : InSSyn (exitRootMK m M K) Z X (exitStartMK m K) := by
        clear hS_nd hS_iff hu_in hS_ne
        have hmM' : M ≤ m := by
          have h1 : M * 2 ^ K - 1 ≤ m * 2 ^ K - 1 := hbm_lo
          have h2p := s18_pow2_pos K
          by_cases hlt : m < M
          · have := Nat.mul_lt_mul_of_pos_right hlt h2p
            have hp1 : 1 ≤ M * 2 ^ K := Nat.mul_pos (by omega) h2p
            omega
          · omega
        have hj_lt : exitJMK m M K < K := by
          by_cases hlt : exitJMK m M K < K
          · exact hlt
          · exfalso
            have hle_k : K ≤ exitJMK m M K := by omega
            have hu_def : exitRootMK m M K = m * 3 ^ exitJMK m M K * 2 ^ (K - exitJMK m M K) - 1 := rfl
            have hsub0 : K - exitJMK m M K = 0 := by omega
            rw [hsub0, Nat.pow_zero, Nat.mul_one] at hu_def
            have h3le : 3 ^ K ≤ 3 ^ exitJMK m M K := Nat.pow_le_pow_right (by decide) hle_k
            have hm1 : M * 3 ^ K ≤ m * 3 ^ exitJMK m M K := Nat.mul_le_mul hmM' h3le
            omega
        have hstep_lf : ∀ t : Nat, t ≤ exitJMK m M K →
            InSSyn (exitRootMK m M K) Z X (m * 3 ^ (exitJMK m M K - t) * 2 ^ (K - (exitJMK m M K - t)) - 1) := by
          intro t
          induction t with
          | zero =>
            intro _; simp only [Nat.sub_zero]
            exact InSSyn.base hu_bounds.1 hu_X
          | succ t iht =>
            intro htj
            have ih := iht (by omega)
            let a := exitJMK m M K - (t + 1)
            have ha_eq : exitJMK m M K - t = a + 1 := by dsimp [a]; omega
            rw [ha_eq] at ih
            let y := m * 3 ^ (a + 1) * 2 ^ (K - (a + 1)) - 1
            let q := m * 3 ^ a * 2 ^ (K - a) - 1
            have hsub : K - a = (K - (a + 1)) + 1 := by dsimp [a]; omega
            have hpos : 1 ≤ m * 3 ^ a * 2 ^ (K - (a + 1)) :=
              Nat.mul_pos (Nat.mul_pos (by omega) (s18_pow3_pos a)) (s18_pow2_pos _)
            have hy_def : y = 3 * (m * 3 ^ a * 2 ^ (K - (a + 1))) - 1 := by
              dsimp [y]; rw [Nat.pow_succ 3 a]; ac_rfl
            have hq_def : q = 2 * (m * 3 ^ a * 2 ^ (K - (a + 1))) - 1 := by
              dsimp [q]; rw [hsub, Nat.pow_succ 2]; ac_rfl
            have hymod : y % 3 = 2 := by rw [hy_def]; omega
            have hZq : Z ≤ q := by
              dsimp [q, Z]
              have hmono : ∀ x : Nat, x ≤ K → m * 2 ^ K ≤ m * 3 ^ x * 2 ^ (K - x) := by
                intro x; induction x with
                | zero => intro _; simp
                | succ x' ihx =>
                  intro hxk; have ihx' := ihx (by omega)
                  have hs' : K - x' = (K - (x' + 1)) + 1 := by omega
                  rw [hs', Nat.pow_succ 2] at ihx'; rw [Nat.pow_succ 3 x']
                  have ha1 : m * 3 ^ x' * (2 ^ (K - (x' + 1)) * 2) = 2 * (m * 3 ^ x' * 2 ^ (K - (x' + 1))) := by ac_rfl
                  have hb1 : m * (3 ^ x' * 3) * 2 ^ (K - (x' + 1)) = 3 * (m * 3 ^ x' * 2 ^ (K - (x' + 1))) := by ac_rfl
                  rw [ha1] at ihx'; rw [hb1]
                  omega
              have := Nat.le_trans (Nat.mul_le_mul_right (2 ^ K) hmM') (hmono a (by dsimp [a]; omega))
              omega
            have hyceil : (3 * Z + 2) / 2 ≤ y := by rw [hy_def]; rw [hq_def] at hZq; omega
            have hq_eq : (2 * y - 1) / 3 = q := by rw [hy_def, hq_def]; omega
            have hres := InSSyn.predOdd ih hymod hyceil
            rwa [hq_eq] at hres
        have hfin := hstep_lf (exitJMK m M K) (Nat.le_refl _)
        simpa [Nat.sub_self, exitStartMK] using hfin
      exact inSSyn_mono_Y hYZ hb_lf
    have hb_in : exitStartMK m K ∈ s18SSynList (exitRootMK m M K) Y X := (hS_iff _).mpr hb_syn
    refine ⟨hu_Y, hu_X, hS_nd, hS_iff, hS_ne, hb_in, hu_in, ?_, ?_, ?_, ?_, ?_⟩
    · intro n hn; have hb := inSSyn_bounds_and_path_s18 ((hS_iff n).mp hn); exact ⟨hb.1, hb.2.1⟩
    · intro n hn hTn
      cases (hS_iff n).mp hn with
      | base _ _ => exact absurd hTn (Nat.not_le_of_gt hTu_gt)
      | @double y hy _ => rw [T_even]; exact (hS_iff y).mpr hy
      | @predOdd y hy _ _ =>
        let q := (2 * y - 1) / 3
        have hTq : T q = y := by
          unfold T; have hne : q % 2 ≠ 0 := by dsimp [q]; omega
          simp only [if_neg hne]; omega
        rw [hTq]; exact (hS_iff y).mpr hy
    · intro n hn
      constructor
      · intro ⟨hn_lo, _, hn_odd⟩
        have hTn : X < T n := by
          unfold T; simp [hn_odd]; omega
        cases (hS_iff n).mp hn with
        | base _ _ => rfl
        | @double y hy _ =>
          have hy_le := (inSSyn_bounds_and_path_s18 hy).2.1
          rw [T_even] at hTn; omega
        | @predOdd y hy _ _ =>
          have hy_le := (inSSyn_bounds_and_path_s18 hy).2.1
          let q := (2 * y - 1) / 3
          have hTq : T q = y := by
            unfold T; have hne : q % 2 ≠ 0 := by dsimp [q]; omega
            simp only [if_neg hne]; omega
          rw [hTq] at hTn; omega
      · intro hne; subst hne; exact ⟨hu_wtop_lo, hu_le, hu_odd⟩
    · intro n hn h2n; exact (hS_iff (2 * n)).mpr (InSSyn.double ((hS_iff n).mp hn) h2n)
    · intro n hn hmod hceil; exact (hS_iff ((2 * n - 1) / 3)).mpr (InSSyn.predOdd ((hS_iff n).mp hn) hmod hceil)
  have hdisj_all : ∀ m₁ ∈ topChannelAntichain M K, ∀ m₂ ∈ topChannelAntichain M K, ∀ n : Nat,
      n ∈ s18SSynList (exitRootMK m₁ M K) Y X →
      n ∈ s18SSynList (exitRootMK m₂ M K) Y X → m₁ = m₂ := by
    intro m₁ hm₁ m₂ hm₂ n hn₁ hn₂
    have hb₁ := hbasic_m m₁ hm₁
    have hb₂ := hbasic_m m₂ hm₂
    have hTu₁ := (hanti_all m₁ hm₁).2.2.2.2.2
    have hTu₂ := (hanti_all m₂ hm₂).2.2.2.2.2
    obtain ⟨_, _, t₁, ht₁_eq, ht₁_le⟩ := inSSyn_bounds_and_path_s18 ((hb₁.2.2.2.1 n).mp hn₁)
    obtain ⟨_, _, t₂, ht₂_eq, ht₂_le⟩ := inSSyn_bounds_and_path_s18 ((hb₂.2.2.2.1 n).mp hn₂)
    have ht_eq : t₁ = t₂ := by
      by_cases hlt : t₁ < t₂
      · have hle := (ht₂_le (t₁ + 1) hlt).2
        rw [iterT_succ_right, ht₁_eq] at hle; omega
      · by_cases hgt : t₂ < t₁
        · have hle := (ht₁_le (t₂ + 1) hgt).2
          rw [iterT_succ_right, ht₂_eq] at hle; omega
        · omega
    have hu_eq : exitRootMK m₁ M K = exitRootMK m₂ M K := by rw [← ht₁_eq, ht_eq, ht₂_eq]
    exact hanti_inj m₁ hm₁ m₂ hm₂ hu_eq
  have hb_star := hbasic_m mStar hmStar_mem
  let u := exitRootMK mStar M K
  let b := exitStartMK mStar K
  let S_wr := s18SSynList u Y X
  have hanti_m := hanti_all mStar hmStar_mem
  let Beff := (2 * X - 1) / (3 * b)
  have h3b_le_X : 3 * b ≤ 2 * X - 1 := by
    have h23_K : 4 * 2 ^ K ≤ 2 * 3 ^ K := by
      have haux : ∀ n : Nat, 7 ≤ n → 4 * 2 ^ n ≤ 2 * 3 ^ n := by
        intro n hn; induction n with
        | zero => omega
        | succ k ihk =>
          by_cases hk : 7 ≤ k
          · have := ihk hk; rw [Nat.pow_succ 2 k, Nat.pow_succ 3 k]; omega
          · have hk6 : k = 6 := by omega
            subst hk6; decide
      exact haux K hK
    have h4Z : 4 * Z ≤ 4 * M * 2 ^ K - 4 := by
      dsimp [Z]; have hp : 1 ≤ M * 2 ^ K := Nat.mul_pos (by omega) (s18_pow2_pos K)
      have ha : 4 * (M * 2 ^ K - 1) = 4 * (M * 2 ^ K) - 4 := by omega
      have hb' : 4 * (M * 2 ^ K) = 4 * M * 2 ^ K := by ac_rfl
      omega
    have hM23 : 4 * M * 2 ^ K ≤ 2 * M * 3 ^ K := by
      have ha : 4 * M * 2 ^ K = M * (4 * 2 ^ K) := by ac_rfl
      have hb' : 2 * M * 3 ^ K = M * (2 * 3 ^ K) := by ac_rfl
      rw [ha, hb']; exact Nat.mul_le_mul_left M h23_K
    have hX2 : 2 * X = 2 * M * 3 ^ K - 4 := by
      dsimp [X]; have h3K_ge : 2 ≤ M * 3 ^ K := Nat.le_trans (by omega) (Nat.le_mul_of_pos_right M (s18_pow3_pos K))
      have ha : 2 * (M * 3 ^ K - 2) = 2 * (M * 3 ^ K) - 4 := by omega
      have hb' : 2 * (M * 3 ^ K) = 2 * M * 3 ^ K := by ac_rfl
      omega
    have h3b_4Z : 3 * b ≤ 4 * Z - 4 := by
      have h1 : 3 * b ≤ 3 * ((4 * Z - 4) / 3) := Nat.mul_le_mul_left 3 hanti_m.2.1
      omega
    omega
  have hBeff_pos : 1 ≤ Beff := by
    dsimp [Beff]; rw [Nat.le_div_iff_mul_le (by omega), Nat.one_mul]; exact h3b_le_X
  have hBeff_mul : b * Beff ≤ (2 * X - 1) / 3 := by
    have h1 : 3 * (b * Beff) = Beff * (3 * b) := by ac_rfl
    have h2 : Beff * (3 * b) ≤ 2 * X - 1 := Nat.div_mul_le_self (2 * X - 1) (3 * b)
    omega
  have hb_syn : InSSyn u Y X b := (hb_star.2.2.2.1 b).mp hb_star.2.2.2.2.2.1
  have hb_odd : b % 2 = 1 := by have := hanti_m.2.2.1; omega
  have hb_mod3 : b % 3 ≠ 0 := hanti_m.2.2.2.1
  have hb_Y : Y ≤ b := Nat.le_trans hYZ hanti_m.1
  have hb_ge2 : 2 ≤ b := by omega
  have hup_sub : ∀ z ∈ upBranchBudget b Beff, z ∈ S_wr := fun z hz =>
    (hb_star.2.2.2.1 z).mpr
      (upBranchBudget_in_inSSyn_s18 Beff b hBeff_pos hb_Y hb_ge2 hb_odd hb_mod3 hb_syn hBeff_mul z hz)
  have hcw_sub : ∀ (c : CWCert) (B_cw : Nat), isValidCW c = true → c.minM ≤ b → 1 ≤ B_cw →
      b * B_cw * 3 ^ (c.K - 1) ≤ 2 * X → ∀ z ∈ upMacroTreeBudget c b B_cw, z ∈ S_wr := by
    intro c B_cw hc hminM hB_cw hmul z hz
    exact (hb_star.2.2.2.1 z).mpr
      (upMacroTreeBudget_in_inSSyn_s18 c hc B_cw b hB_cw hb_Y hminM hb_odd hb_mod3 hb_syn hmul z hz)
  have hdeg_conserv :
      (S_wr.filter (fun n => decide ((S_wr.filter (fun x => decide (T x = n))).length = 0))).length =
      (S_wr.filter (fun n => decide ((S_wr.filter (fun x => decide (T x = n))).length = 2))).length + 1 := by
    have hindeg_le2 : ∀ n ∈ S_wr, (S_wr.filter (fun x => decide (T x = n))).length ≤ 2 := by
      intro n hn
      have hsub_pre : ∀ x ∈ S_wr.filter (fun x => decide (T x = n)),
          x ∈ [2 * n, (2 * n - 1) / 3] := by
        intro x hx
        rw [List.mem_filter] at hx
        have hx_eq : T x = n := by simpa using hx.2
        by_cases hx_ev : x % 2 = 0
        · have hTx : T x = x / 2 := by unfold T; simp [hx_ev]
          have : x = 2 * n := by omega
          simp [this]
        · have hTx : T x = (3 * x + 1) / 2 := by unfold T; simp only [if_neg hx_ev]
          have : x = (2 * n - 1) / 3 := by omega
          simp [this]
      have hnd_filt := s18_nodup_filter (fun x => decide (T x = n)) S_wr hb_star.2.2.1
      have hle := s18_nodup_sublist_len_le _ [2 * n, (2 * n - 1) / 3] hnd_filt hsub_pre
      simpa using hle
    have hcons := tree_degree_conservation_s18 S_wr T hb_star.2.2.1
      (fun n hn => Nat.le_trans (hindeg_le2 n hn) (by decide))
    have hS3_0 : (S_wr.filter (fun n =>
        decide ((S_wr.filter (fun x => decide (T x = n))).length = 3))).length = 0 := by
      have heq_nil : S_wr.filter (fun n =>
          decide ((S_wr.filter (fun x => decide (T x = n))).length = 3)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro n hn; have := hindeg_le2 n hn; simp; omega
      rw [heq_nil]; rfl
    have hex_eq1 : (S_wr.filter (fun n => !decide (T n ∈ S_wr))).length = 1 := by
      have hTu_out : T u ∉ S_wr := by
        intro hin
        have hle := (hb_star.2.2.2.2.2.2.2.1 (T u) hin).2
        have hTu_gt : X < T u := (hanti_all mStar hmStar_mem).2.2.2.2.2
        omega
      have hfilt_sub : ∀ z ∈ S_wr.filter (fun n => !decide (T n ∈ S_wr)), z ∈ [u] := by
        intro z hz
        rw [List.mem_filter] at hz
        have hz_not : ¬ (T z ∈ S_wr) := by simpa using hz.2
        have hz_gt : X < T z := by
          apply Classical.byContradiction; intro hle
          exact hz_not (hb_star.2.2.2.2.2.2.2.2.1 z hz.1 (by omega))
        have hz_odd : z % 2 = 1 := by
          by_cases hev : z % 2 = 0
          · have hTz : T z = z / 2 := by unfold T; simp [hev]
            have hz_le := (hb_star.2.2.2.2.2.2.2.1 z hz.1).2
            omega
          · omega
        have hz_wtop : inWTop X z := by
          refine ⟨?_, (hb_star.2.2.2.2.2.2.2.1 z hz.1).2, hz_odd⟩
          have hTz : T z = (3 * z + 1) / 2 := by
            unfold T; simp [hz_odd]
          omega
        have hzu := (hb_star.2.2.2.2.2.2.2.2.2.1 z hz.1).mp hz_wtop
        simp [hzu]
      have hu_in_ex : u ∈ S_wr.filter (fun n => !decide (T n ∈ S_wr)) :=
        List.mem_filter.mpr ⟨hb_star.2.2.2.2.2.2.1, by simp [hTu_out]⟩
      have hnd_ex := s18_nodup_filter (fun n => !decide (T n ∈ S_wr)) S_wr hb_star.2.2.1
      have hle1 := s18_nodup_sublist_len_le _ [u] hnd_ex hfilt_sub
      have hge1 : 1 ≤ (S_wr.filter (fun n => !decide (T n ∈ S_wr))).length :=
        List.length_pos_of_mem hu_in_ex
      simp only [List.length_singleton] at hle1
      omega
    dsimp only at hcons
    rw [hS3_0, hex_eq1] at hcons
    exact hcons
  have hsum_le : (topChannelAntichain M K).length * S_wr.length ≤ X - Y + 1 := by
    have h1 : (topChannelAntichain M K).length * S_wr.length ≤
        (topChannelAntichain M K).foldl (fun acc m => acc + (s18SSynList (exitRootMK m M K) Y X).length) 0 := by
      suffices hs : ∀ ms : List Nat,
          (∀ m ∈ ms, S_wr.length ≤ (s18SSynList (exitRootMK m M K) Y X).length) →
          ms.length * S_wr.length ≤
            ms.foldl (fun acc m => acc + (s18SSynList (exitRootMK m M K) Y X).length) 0 from
        hs (topChannelAntichain M K) (fun m hm => hmStar_min m hm)
      intro ms hms
      have hfold_shift : ∀ (xs : List Nat) (a : Nat),
          xs.foldl (fun acc m => acc + (s18SSynList (exitRootMK m M K) Y X).length) a =
            a + xs.foldl (fun acc m => acc + (s18SSynList (exitRootMK m M K) Y X).length) 0 := by
        intro xs a; induction xs generalizing a with
        | nil => simp
        | cons m xs ihx => simp only [List.foldl_cons]; rw [ihx (a + _), ihx (0 + _)]; omega
      induction ms with
      | nil => simp
      | cons m ms ih =>
        simp only [List.length_cons, List.foldl_cons, Nat.zero_add, Nat.succ_mul]
        rw [hfold_shift ms _]
        have := hms m (List.mem_cons_self _ _)
        have := ih (fun z hz => hms z (List.mem_cons_of_mem _ hz))
        omega
    let unionList := (topChannelAntichain M K).flatMap (fun m => s18SSynList (exitRootMK m M K) Y X)
    have hunion_len : unionList.length =
        (topChannelAntichain M K).foldl (fun acc m => acc + (s18SSynList (exitRootMK m M K) Y X).length) 0 := by
      dsimp [unionList]
      have hfold_shift : ∀ (xs : List Nat) (a : Nat),
          xs.foldl (fun acc m => acc + (s18SSynList (exitRootMK m M K) Y X).length) a =
            a + xs.foldl (fun acc m => acc + (s18SSynList (exitRootMK m M K) Y X).length) 0 := by
        intro xs a; induction xs generalizing a with
        | nil => simp
        | cons m xs ihx => simp only [List.foldl_cons]; rw [ihx (a + _), ihx (0 + _)]; omega
      clear h1 hmStar_min hM_ne hM_card hmStar_mem
      induction (topChannelAntichain M K) with
      | nil => simp
      | cons m ms ih =>
        change (s18SSynList (exitRootMK m M K) Y X ++
          ms.flatMap (fun m => s18SSynList (exitRootMK m M K) Y X)).length =
          (m :: ms).foldl (fun acc m => acc + (s18SSynList (exitRootMK m M K) Y X).length) 0
        rw [List.length_append, ih, List.foldl_cons, Nat.zero_add,
          hfold_shift ms (s18SSynList (exitRootMK m M K) Y X).length, Nat.add_comm]
    have hunion_nd : unionList.Nodup := by
      dsimp [unionList]
      clear h1 hunion_len hmStar_min hM_ne hM_card hmStar_mem
      suffices hs : ∀ ms : List Nat, ms.Nodup → (∀ m ∈ ms, m ∈ topChannelAntichain M K) →
          (ms.flatMap (fun m => s18SSynList (exitRootMK m M K) Y X)).Nodup from
        hs (topChannelAntichain M K) hM_nd (fun _ h => h)
      intro ms hnd_m hsub_m
      induction ms with
      | nil => simp
      | cons m ms ih =>
        rw [List.Nodup, List.pairwise_cons] at hnd_m
        have hm_mem := hsub_m m (List.mem_cons_self _ _)
        have hnd_sm := (hbasic_m m hm_mem).2.2.1
        have hih := ih hnd_m.2 (fun z hz => hsub_m z (List.mem_cons_of_mem _ hz))
        change (s18SSynList (exitRootMK m M K) Y X ++
          ms.flatMap (fun m => s18SSynList (exitRootMK m M K) Y X)).Nodup
        apply s18_nodup_append hnd_sm hih
        intro z hz_sm hz_rest
        rw [List.mem_flatMap] at hz_rest
        rcases hz_rest with ⟨m', hm'_mem, hz_sm'⟩
        have hm'_in := hsub_m m' (List.mem_cons_of_mem _ hm'_mem)
        have heq_mm' := hdisj_all m hm_mem m' hm'_in z hz_sm hz_sm'
        exact hnd_m.1 m' hm'_mem heq_mm'
    have hunion_sub : ∀ z ∈ unionList, z ∈ (List.range (X - Y + 1)).map (fun i => Y + i) := by
      intro z hz
      dsimp [unionList] at hz
      rw [List.mem_flatMap] at hz
      rcases hz with ⟨m, hm, hz_m⟩
      have hbd := (hbasic_m m hm).2.2.2.2.2.2.2.1 z hz_m
      rw [List.mem_map]
      exact ⟨z - Y, List.mem_range.mpr (by omega), by omega⟩
    have hunion_le : unionList.length ≤ X - Y + 1 := by
      let box := (List.range (X - Y + 1)).map (fun i => Y + i)
      have hle := s18_nodup_sublist_len_le unionList box hunion_nd hunion_sub
      simpa [box, List.length_map, List.length_range] using hle
    omega
  have hceil : S_wr.length * M ≤ 24 * X := by
    have hYX : Y ≤ X := Nat.le_trans hYZ hZ_le_X
    have h1 : S_wr.length * M ≤ S_wr.length * (24 * (topChannelAntichain M K).length) :=
      Nat.mul_le_mul_left _ hM_card
    have h2 : S_wr.length * (24 * (topChannelAntichain M K).length) =
        24 * ((topChannelAntichain M K).length * S_wr.length) := by ac_rfl
    have h3 : 24 * ((topChannelAntichain M K).length * S_wr.length) ≤ 24 * (X - Y + 1) :=
      Nat.mul_le_mul_left 24 hsum_le
    omega
  refine ⟨mStar, hmStar_mem, hb_star.2.2.1, hb_star.2.2.2.2.1, hb_star.2.2.2.2.2.1,
    hb_star.2.2.2.2.2.2.1, hb_star.2.2.2.2.2.2.2.1, hb_star.2.2.2.2.2.2.2.2.1,
    hb_star.2.2.2.2.2.2.2.2.2.1, hb_star.2.2.2.2.2.2.2.2.2.2.1, hb_star.2.2.2.2.2.2.2.2.2.2.2,
    hdisj_all, hup_sub, hcw_sub, hdeg_conserv, hceil, ?_⟩
  intro hM3
  have hX2 : X + 2 = M * M := by
    dsimp [X]
    have hpos : 1 ≤ M * 3 ^ K := Nat.mul_pos (by omega) (s18_pow3_pos K)
    have hm_eq : M * 3 ^ K = M * M := by conv => lhs; rhs; rw [← hM3]
    rw [hm_eq] at hpos ⊢; omega
  have hlt : S_wr.length * M < 24 * (M * M) := by omega
  have hlt1 : S_wr.length < 24 * M := by
    by_cases h : S_wr.length < 24 * M
    · exact h
    · have hge : 24 * M ≤ S_wr.length := by omega
      have hm := Nat.mul_le_mul_right M hge
      have : 24 * (M * M) ≤ S_wr.length * M := by
        calc 24 * (M * M) = (24 * M) * M := by ac_rfl
          _ ≤ S_wr.length * M := hm
      omega
  have hsq : S_wr.length * S_wr.length < (24 * M) * (24 * M) := by
    have hpos_M : 0 < 24 * M := by omega
    by_cases h0 : S_wr.length = 0
    · rw [h0, Nat.zero_mul]; exact Nat.mul_pos hpos_M hpos_M
    · have hpos_S : 0 < S_wr.length := Nat.pos_of_ne_zero h0
      exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hlt1 hpos_S)
        (Nat.mul_lt_mul_of_pos_right hlt1 hpos_M)
  have hpow : S_wr.length ^ 2 = S_wr.length * S_wr.length := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have hrhs : (24 * M) * (24 * M) = 576 * (M * M) := by ac_rfl
  change S_wr.length ^ 2 < 576 * (X + 2)
  rw [hX2, hpow, ← hrhs]; exact hsq

/-- **Track M (`No-Go #24` Part 3): Exact `O2.5` Collapse `W_f → EDivEmpty`**. -/
def WideFlowNoAnchor (f : Nat → Nat) : Prop :=
  ∃ X₀ : Nat, ∀ X : Nat, X₀ ≤ X →
    ¬ ∃ S : List Nat,
      (∀ n ∈ S, f X ≤ n ∧ n ≤ X) ∧
      (∀ n ∈ S, T n ≤ X → T n ∈ S) ∧
      (∃ a ∈ S, f X ≤ a ∧ a ≤ 3 * f X / 2)

theorem nogo24_wf_collapse_eDivEmpty (f : Nat → Nat)
    (hf_inf : ∀ M : Nat, ∃ X₀ : Nat, ∀ X : Nat, X₀ ≤ X → M ≤ f X)
    (hf_ceil : ∃ X₁ : Nat, ∀ X : Nat, X₁ ≤ X → 3 * f X ≤ 2 * X)
    (hWf : WideFlowNoAnchor f) :
    EDivEmpty := by
  intro n_div hdiv
  obtain ⟨m, hm⟩ := tail_min_tower_of_eDiv hdiv
  obtain ⟨X₀, hX₀⟩ := hWf
  obtain ⟨X₁, hX₁⟩ := hf_ceil
  obtain ⟨X₂, hX₂⟩ := hf_inf (m 0)
  let X := max X₀ (max X₁ X₂)
  have hX_0 : X₀ ≤ X := Nat.le_max_left _ _
  have hX_1 : X₁ ≤ X := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hX_2 : X₂ ≤ X := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  let Y := f X
  have hYm0 : m 0 ≤ Y := hX₂ X hX_2
  have h3Y_2X : 3 * Y ≤ 2 * X := hX₁ X hX_1
  have hm_ge : ∀ j : Nat, m 0 + j ≤ m j := by
    intro j; induction j with
    | zero => simp
    | succ j ih => have := (hm j).2.2.2.2.2.1; omega
  obtain ⟨J, hJ_ge, hJ_least⟩ := s18_nat_exists_least (fun j => Y ≤ m j) ⟨Y, by have := hm_ge Y; omega⟩
  let a' := m J
  have ha'_div : InEDiv a' := (hm J).1
  have ha'_lo : Y ≤ a' := hJ_ge
  have ha'_hi : a' ≤ 3 * Y / 2 := by
    cases J with
    | zero => exact Nat.le_trans hYm0 (by omega)
    | succ J' =>
      have hlt : m J' < Y := by
        apply Classical.byContradiction; intro hge; exact hJ_least J' (by omega) (by omega)
      have hst := (hm J').2.2.2.2.2.2
      omega
  have ha'_nb : NeverBelowY Y a' := by
    intro t; cases t with
    | zero => simpa [iterT] using ha'_lo
    | succ t' => dsimp [a']; have hgt := (hm J).2.2.2.2.1.2 (t' + 1) (by omega); omega
  have ha'_le_X : a' ≤ X := by omega
  have hEx_gt : ∃ t : Nat, X < iterT t a' := by
    apply Classical.byContradiction; intro hno
    exact ha'_div.2 ⟨X, fun t => Classical.byContradiction fun hgt => hno ⟨t, by omega⟩⟩
  obtain ⟨t1, ht1_gt, ht1_least⟩ := s18_nat_exists_least (fun t => X < iterT t a') hEx_gt
  have ht1_pos : 1 ≤ t1 := by
    cases t1 with
    | zero => simp [iterT] at ht1_gt; omega
    | succ _ => omega
  let tStar := t1 - 1
  have ht1_eq : tStar + 1 = t1 := by omega
  let S := (List.range (tStar + 1)).map (fun t => iterT t a')
  apply hX₀ X hX_0
  refine ⟨S, ?_, ?_, a', ?_, ha'_lo, ha'_hi⟩
  · intro n hn
    dsimp [S] at hn; rw [List.mem_map] at hn; rcases hn with ⟨t, ht, rfl⟩
    have ht_lt : t < t1 := by have := List.mem_range.mp ht; omega
    refine ⟨ha'_nb t, Classical.byContradiction fun hgt => ht1_least t ht_lt (by omega)⟩
  · intro n hn hTn
    dsimp [S] at hn; rw [List.mem_map] at hn; rcases hn with ⟨t, ht, rfl⟩
    have ht_le : t ≤ tStar := by have := List.mem_range.mp ht; omega
    rw [← iterT_succ_right] at hTn ⊢
    have ht_lt : t < tStar := by
      by_cases heq : t = tStar
      · subst heq; rw [ht1_eq] at hTn; omega
      · omega
    dsimp [S]; rw [List.mem_map]; exact ⟨t + 1, List.mem_range.mpr (by omega), rfl⟩
  · dsimp [S]; rw [List.mem_map]; exact ⟨0, List.mem_range.mpr (by omega), rfl⟩

/-- **Track M (`No-Go #24` Part 4): Zero Flow-Density Collision at `Y = natFloorLog2 X` (`11/49`, `16/25`, `21/25`)**. -/
theorem nogo24_zero_collision_floor_log2 {p q c_den X : Nat}
    (_hp : 1 ≤ p) (hpq : p < q) (_hc : 1 ≤ c_den)
    (hY2 : 2 ≤ natFloorLog2 X) (h2Y : 2 * natFloorLog2 X ≤ X)
    (hX : 2 ^ q * c_den ^ q < X ^ (q - p) * (natFloorLog2 X) ^ p) :
    c_den ^ q * X ^ p < (X - natFloorLog2 X + 1) ^ q * (natFloorLog2 X) ^ p := by
  let Y := natFloorLog2 X
  have hX_le : X ≤ 2 * (X - Y + 1) := by dsimp [Y]; omega
  have hXp : X ^ q ≤ 2 ^ q * (X - Y + 1) ^ q := by
    rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hX_le q
  have hsplit : q = p + (q - p) := by omega
  have hXq_split : X ^ q = X ^ p * X ^ (q - p) := by conv => lhs; rw [hsplit, Nat.pow_add]
  have hmul : 2 ^ q * c_den ^ q * X ^ p < (X ^ (q - p) * Y ^ p) * X ^ p :=
    Nat.mul_lt_mul_of_pos_right hX (Nat.pow_pos (by omega))
  have hR : (X ^ (q - p) * Y ^ p) * X ^ p = X ^ q * Y ^ p := by rw [hXq_split]; ac_rfl
  rw [hR] at hmul
  have hR2 : X ^ q * Y ^ p ≤ 2 ^ q * ((X - Y + 1) ^ q * Y ^ p) := by
    calc X ^ q * Y ^ p ≤ (2 ^ q * (X - Y + 1) ^ q) * Y ^ p := Nat.mul_le_mul_right _ hXp
      _ = 2 ^ q * ((X - Y + 1) ^ q * Y ^ p) := by ac_rfl
  have hfinal : 2 ^ q * (c_den ^ q * X ^ p) < 2 ^ q * ((X - Y + 1) ^ q * Y ^ p) := by
    have hL : 2 ^ q * (c_den ^ q * X ^ p) = 2 ^ q * c_den ^ q * X ^ p := by ac_rfl
    rw [hL]; exact Nat.lt_of_lt_of_le hmul hR2
  exact Nat.lt_of_mul_lt_mul_left hfinal

private def nodupBool_s18 : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.any (· == x)) && nodupBool_s18 xs

private theorem nodupBool_s18_sound : ∀ xs : List Nat, nodupBool_s18 xs = true → xs.Nodup
  | [], _ => by simp
  | x :: xs, h => by
    simp only [nodupBool_s18, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [List.Nodup, List.pairwise_cons]
    refine ⟨fun y hy heq => ?_, nodupBool_s18_sound xs h.2⟩
    subst heq
    have htrue : (xs.any (· == x)) = true := List.any_eq_true.mpr ⟨x, hy, beq_self_eq_true x⟩
    rw [h.1] at htrue
    cases htrue

private def disjointBool_s18 : List Nat → List Nat → Bool
  | [], _ => true
  | x :: xs, ys => !(ys.any (· == x)) && disjointBool_s18 xs ys

private theorem disjointBool_s18_sound : ∀ xs ys : List Nat,
    disjointBool_s18 xs ys = true → ∀ z ∈ xs, z ∉ ys
  | [], _, _, z, hz => by simp at hz
  | x :: xs, ys, h, z, hz => by
    simp only [disjointBool_s18, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases List.mem_cons.mp hz with rfl | hzx
    · intro hmem
      have ht : (ys.any (· == z)) = true := List.any_eq_true.mpr ⟨z, hmem, beq_self_eq_true z⟩
      rw [h.1] at ht; cases ht
    · exact disjointBool_s18_sound xs ys h.2 z hzx

private def allDisjoint_s18 : List (List Nat) → Bool
  | [] => true
  | l :: ls => ls.all (disjointBool_s18 l) && allDisjoint_s18 ls

private theorem allDisjoint_s18_nodup : ∀ ls : List (List Nat),
    (∀ l ∈ ls, l.Nodup) → allDisjoint_s18 ls = true → (ls.flatten).Nodup := by
  intro ls
  induction ls with
  | nil => intro _ _; simp
  | cons l ls ih =>
    intro hnd had
    simp only [allDisjoint_s18, Bool.and_eq_true, List.all_eq_true] at had
    rw [List.flatten_cons]
    refine s18_nodup_append (hnd l (List.mem_cons_self _ _))
      (ih (fun l' hl' => hnd l' (List.mem_cons_of_mem _ hl')) had.2) (fun z hz hmem => ?_)
    rw [List.mem_flatten] at hmem
    rcases hmem with ⟨l', hl', hzl'⟩
    exact disjointBool_s18_sound l l' (had.1 l' hl') z hz hzl'

private def orbitListT5 (x : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => x :: orbitListT5 (T5 x) k

private theorem orbitListT5_eq (x k : Nat) :
    orbitListT5 x k = (List.range k).map (fun t => iterT5 t x) := by
  induction k generalizing x with
  | zero => simp [orbitListT5]
  | succ k ih =>
    have hmap : ∀ (b' : Nat) (F : Nat → Nat),
        (List.range (b' + 1)).map F = F 0 :: (List.range b').map (fun i => F (i + 1)) := by
      intro b'; induction b' with
      | zero => intro _; rfl
      | succ b' ihb => intro F; rw [List.range_succ, List.map_append, ihb F, List.range_succ, List.map_append]; simp
    rw [orbitListT5, ih (T5 x), hmap k (fun t => iterT5 t x)]
    rfl

private theorem orbitListT5_add (x a b : Nat) :
    orbitListT5 x (a + b) = orbitListT5 x a ++ orbitListT5 (iterT5 a x) b := by
  induction a generalizing x with
  | zero => simp [orbitListT5, iterT5]
  | succ a ih =>
    rw [Nat.succ_add, orbitListT5, orbitListT5, List.cons_append, iterT5, ih (T5 x)]

private theorem nodup_of_mod16_buckets (xs : List Nat)
    (hb : ∀ k : Nat, k < 16 → (xs.filter (fun x => decide (x % 16 = k))).Nodup) :
    xs.Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.Nodup, List.pairwise_cons]
    refine ⟨fun y hy heq => ?_, ih (fun k hk => ?_)⟩
    · subst heq
      have hnd := hb (x % 16) (Nat.mod_lt x (by decide))
      simp only [List.filter_cons, decide_eq_true_eq, ↓reduceIte, List.Nodup, List.pairwise_cons] at hnd
      exact hnd.1 x (List.mem_filter.mpr ⟨hy, decide_eq_true rfl⟩) rfl
    · have hnd := hb k hk
      simp only [List.filter_cons] at hnd
      split at hnd
      · exact (List.pairwise_cons.mp hnd).2
      · exact hnd

private def t5Chunks20 : List (Nat × Nat) :=
  [(7, 20), (8749, 20), (407433, 20), (151781, 20), (35339354, 20), (65824683, 20),
   (613040154, 20), (1141876273, 20), (1329318938708, 20), (61901236824208, 20),
   (576500192510104, 20), (8590522296879, 20), (2000136835705443, 20), (149021806992998, 20),
   (444119593483, 20), (4136186032409, 20), (963030856198083, 20), (1793784752857099, 20),
   (16705922343368643, 20), (1244688208652187, 20), (11592062270754843, 20),
   (21591898558204704, 20), (8043609022425383, 20), (14982389327931003, 20),
   (139534374027801718, 8)]

private def checkT5Chain : Nat → List (Nat × Nat) → Nat → Bool
  | cur, [], target => cur == target
  | cur, (s, len) :: rest, target =>
    (cur == s) &&
    ((orbitListT5 s len).all fun v => decide (7 ≤ v ∧ v ≤ 2 ^ 60)) &&
    checkT5Chain (iterT5 len s) rest target

private theorem checkT5Chain_sound : ∀ (cs : List (Nat × Nat)) (x target : Nat),
    checkT5Chain x cs target = true →
    iterT5 (cs.map Prod.snd).sum x = target ∧
    orbitListT5 x (cs.map Prod.snd).sum = (cs.map fun p => orbitListT5 p.1 p.2).flatten ∧
    ∀ n ∈ (cs.map fun p => orbitListT5 p.1 p.2).flatten, 7 ≤ n ∧ n ≤ 2 ^ 60 := by
  intro cs
  induction cs with
  | nil =>
    intro x target h
    simp only [checkT5Chain, beq_iff_eq] at h
    simp [h, iterT5, orbitListT5]
  | cons p rest ih =>
    rcases p with ⟨s, len⟩
    intro x target h
    simp only [checkT5Chain, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨rfl, hbox⟩, hrest⟩
    obtain ⟨hit, horb, hmem⟩ := ih (iterT5 len x) target hrest
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons]
      rw [s18_iterT5_add]; exact hit
    · simp only [List.map_cons, List.sum_cons, List.flatten_cons]
      rw [orbitListT5_add, horb]
    · intro n hn
      simp only [List.map_cons, List.flatten_cons, List.mem_append] at hn
      rcases hn with h1 | h2
      · exact hbox n h1
      · exact hmem n h2

private def filterT5Chunks (k : Nat) : List (Nat × Nat) → List Nat
  | [] => []
  | (s, len) :: rest => (orbitListT5 s len).filter (fun x => decide (x % 16 = k)) ++ filterT5Chunks k rest

private theorem filterT5Chunks_eq (k : Nat) : ∀ cs : List (Nat × Nat),
    filterT5Chunks k cs = ((cs.map fun p => orbitListT5 p.1 p.2).flatten).filter (fun x => decide (x % 16 = k)) := by
  intro cs; induction cs with
  | nil => simp [filterT5Chunks]
  | cons p rest ih =>
    rcases p with ⟨s, len⟩
    simp only [filterT5Chunks, List.map_cons, List.flatten_cons, List.filter_append, ih]

private theorem nogo24_5n1_chunks_box_and_exit :
    iterT5 488 7 = 1703300464206563958 ∧
    ∀ n ∈ (List.range 488).map (fun t => iterT5 t 7), 7 ≤ n ∧ n ≤ 2 ^ 60 := by
  have hchk : checkT5Chain 7 t5Chunks20 1703300464206563958 = true := by decide
  obtain ⟨hit, horb, hbox⟩ := checkT5Chain_sound t5Chunks20 7 1703300464206563958 hchk
  have hsum : (t5Chunks20.map Prod.snd).sum = 488 := by decide
  rw [hsum, orbitListT5_eq] at horb
  rw [hsum] at hit
  refine ⟨hit, fun n hn => ?_⟩
  rw [horb] at hn
  exact hbox n hn

private theorem nogo24_5n1_buckets_0_7 : ∀ k : Nat, k < 8 →
    (filterT5Chunks k t5Chunks20).Nodup := by
  have h0 : nodupBool_s18 (filterT5Chunks 0 t5Chunks20) = true := by decide
  have h1 : nodupBool_s18 (filterT5Chunks 1 t5Chunks20) = true := by decide
  have h2 : nodupBool_s18 (filterT5Chunks 2 t5Chunks20) = true := by decide
  have h3 : nodupBool_s18 (filterT5Chunks 3 t5Chunks20) = true := by decide
  have h4 : nodupBool_s18 (filterT5Chunks 4 t5Chunks20) = true := by decide
  have h5 : nodupBool_s18 (filterT5Chunks 5 t5Chunks20) = true := by decide
  have h6 : nodupBool_s18 (filterT5Chunks 6 t5Chunks20) = true := by decide
  have h7 : nodupBool_s18 (filterT5Chunks 7 t5Chunks20) = true := by decide
  intro k hk
  (rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact nodupBool_s18_sound _ h0
  · exact nodupBool_s18_sound _ h1
  · exact nodupBool_s18_sound _ h2
  · exact nodupBool_s18_sound _ h3
  · exact nodupBool_s18_sound _ h4
  · exact nodupBool_s18_sound _ h5
  · exact nodupBool_s18_sound _ h6
  · exact nodupBool_s18_sound _ h7

private theorem nogo24_5n1_buckets_8_15 : ∀ k : Nat, 8 ≤ k → k < 16 →
    (filterT5Chunks k t5Chunks20).Nodup := by
  have h8 : nodupBool_s18 (filterT5Chunks 8 t5Chunks20) = true := by decide
  have h9 : nodupBool_s18 (filterT5Chunks 9 t5Chunks20) = true := by decide
  have h10 : nodupBool_s18 (filterT5Chunks 10 t5Chunks20) = true := by decide
  have h11 : nodupBool_s18 (filterT5Chunks 11 t5Chunks20) = true := by decide
  have h12 : nodupBool_s18 (filterT5Chunks 12 t5Chunks20) = true := by decide
  have h13 : nodupBool_s18 (filterT5Chunks 13 t5Chunks20) = true := by decide
  have h14 : nodupBool_s18 (filterT5Chunks 14 t5Chunks20) = true := by decide
  have h15 : nodupBool_s18 (filterT5Chunks 15 t5Chunks20) = true := by decide
  intro k hk8 hk16
  (rcases (by omega : k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact nodupBool_s18_sound _ h8
  · exact nodupBool_s18_sound _ h9
  · exact nodupBool_s18_sound _ h10
  · exact nodupBool_s18_sound _ h11
  · exact nodupBool_s18_sound _ h12
  · exact nodupBool_s18_sound _ h13
  · exact nodupBool_s18_sound _ h14
  · exact nodupBool_s18_sound _ h15

private theorem nogo24_5n1_nodup_488 :
    ((List.range 488).map (fun t => iterT5 t 7)).Nodup := by
  have hchk : checkT5Chain 7 t5Chunks20 1703300464206563958 = true := by decide
  obtain ⟨_, horb, _⟩ := checkT5Chain_sound t5Chunks20 7 1703300464206563958 hchk
  have hsum : (t5Chunks20.map Prod.snd).sum = 488 := by decide
  rw [hsum, orbitListT5_eq] at horb
  rw [horb]
  refine nodup_of_mod16_buckets _ (fun k hk => ?_)
  rw [← filterT5Chunks_eq]
  by_cases h8 : k < 8
  · exact nogo24_5n1_buckets_0_7 k h8
  · exact nogo24_5n1_buckets_8_15 k (by omega) hk

/-- **Track M (`No-Go #24` Part 5): Unconditional Bottom-Anchored Wide-Ratio Families on `T_pert` & `5n+1`**:
    1. For ALL even `P ≥ 4` and ALL `X ≥ P - 1` (covering `X = (P-1)^11` and `X = 2^(P-1)` with `Y = P - 1`),
       the `TPert P`-orbit prefix `O` from `P - 1` up to `tStar` inside `[P - 1, X]` is duplicate-free,
       bottom-anchored at `P - 1 ∈ [Y, ⌊3Y/2⌋]`, strictly zero-leakage forward closed, exits solely at
       `iterTPert P tStar (P - 1)` (`> X` at step `tStar + 1`), and obeys `tree_degree_conservation_s18`
       `|S_0| = |S_2| + 2*|S_3| + 1`.
    2. **`5n+1` (`n = 7, Y = 7`) + Erratum M-1**: `iterT5` from `n = 7` executes **`487` transitions inside
       `[7, 2^60]` (`488` orbit states `0..487`), exiting `> 2^60` at step `488`**, and its `488`-state
       orbit segment is bottom-anchored at `7`, strictly zero-leakage inside `[7, 2^60]`, and exits solely
       at `iterT5 487 7`. -/
theorem nogo24_tpert_and_5n1_wide_ratio_families :
    (∀ P X : Nat, 2 ∣ P → 4 ≤ P → P - 1 ≤ X →
      let Y := P - 1
      ∃ tStar : Nat,
        let O := (List.range (tStar + 1)).map (fun t => iterTPert P t Y)
        O.Nodup ∧ O ≠ [] ∧ Y ∈ O ∧
        (∀ n ∈ O, Y ≤ n ∧ n ≤ X) ∧
        (∀ n ∈ O, TPert P n ≤ X → TPert P n ∈ O) ∧
        X < TPert P (iterTPert P tStar Y) ∧
        ((O.filter (fun n => decide ((O.filter (fun x => decide (TPert P x = n))).length = 0))).length =
         (O.filter (fun n => decide ((O.filter (fun x => decide (TPert P x = n))).length = 2))).length +
         2 * (O.filter (fun n => decide ((O.filter (fun x => decide (TPert P x = n))).length = 3))).length + 1)) ∧
    ((∀ t : Nat, t ≤ 487 → 7 ≤ iterT5 t 7 ∧ iterT5 t 7 ≤ 2 ^ 60) ∧
      2 ^ 60 < iterT5 488 7 ∧
      let O5 := (List.range 488).map (fun t => iterT5 t 7)
      O5.Nodup ∧ 7 ∈ O5 ∧
      (∀ n ∈ O5, 7 ≤ n ∧ n ≤ 2 ^ 60) ∧
      (∀ n ∈ O5, T5 n ≤ 2 ^ 60 → T5 n ∈ O5)) := by
  refine ⟨?_, ?_⟩
  · intro P X hP2 hP4 hPX Y
    have hdiv := nogo17b_divergent_orbit_from_P_sub_1 hP2 hP4
    have hmono : ∀ a b : Nat, a < b → iterTPert P a Y < iterTPert P b Y := by
      intro a b hab
      have hd : b = a + (b - a) := by omega
      rw [hd]
      have hsub_pos : 1 ≤ b - a := by omega
      clear hab hd
      suffices hs : ∀ d : Nat, 1 ≤ d → iterTPert P a Y < iterTPert P (a + d) Y from hs (b - a) hsub_pos
      intro d hd
      induction d with
      | zero => omega
      | succ d ih =>
        by_cases hd0 : d = 0
        · subst hd0; exact (hdiv a).2.1
        · have ih' := ih (by omega)
          have hstep := (hdiv (a + d)).2.1
          rw [← Nat.add_assoc]; exact Nat.lt_trans ih' hstep
    have hstrict_k : ∀ k : Nat, Y + k ≤ iterTPert P k Y := by
      intro k; induction k with
      | zero => simp [iterTPert]
      | succ k ih => dsimp [Y] at *; have := (hdiv k).2.1; omega
    have hEx : ∃ t : Nat, X < iterTPert P t Y := ⟨X + 1, by have := hstrict_k (X + 1); omega⟩
    obtain ⟨t1, ht1_gt, ht1_least⟩ := s18_nat_exists_least (fun t => X < iterTPert P t Y) hEx
    have ht1_pos : 1 ≤ t1 := by
      cases t1 with
      | zero => simp [iterTPert] at ht1_gt; omega
      | succ _ => omega
    let tStar := t1 - 1
    have htStar_le : iterTPert P tStar Y ≤ X := by
      apply Classical.byContradiction; intro hgt
      exact ht1_least tStar (by omega) (by omega)
    have ht1_eq : tStar + 1 = t1 := by omega
    have hT_gt : X < TPert P (iterTPert P tStar Y) := by
      rw [← s18_iterTPert_succ_right, ht1_eq]; exact ht1_gt
    let O := (List.range (tStar + 1)).map (fun t => iterTPert P t Y)
    have hO_nd : O.Nodup := by
      have hgen : ∀ (a b : Nat),
          ((List.range b).map (fun i => iterTPert P (a + i) Y)).Nodup ∧
          ∀ z ∈ (List.range b).map (fun i => iterTPert P (a + i) Y), iterTPert P a Y ≤ z := by
        intro a b; induction b generalizing a with
        | zero => simp
        | succ b ih =>
          have hmap : ∀ (b' : Nat) (F : Nat → Nat),
              (List.range (b' + 1)).map F = F 0 :: (List.range b').map (fun i => F (i + 1)) := by
            intro b'; induction b' with
            | zero => intro _; rfl
            | succ b' ihb => intro F; rw [List.range_succ, List.map_append, ihb F, List.range_succ, List.map_append]; simp
          rw [hmap b (fun i => iterTPert P (a + i) Y)]
          have hmap_eq : (List.range b).map (fun x => iterTPert P (a + (x + 1)) Y) =
              (List.range b).map (fun x => iterTPert P ((a + 1) + x) Y) := by
            congr 1; funext x; rw [Nat.add_assoc, Nat.add_comm 1 x]
          rw [hmap_eq]
          obtain ⟨hnd, hge⟩ := ih (a + 1)
          rw [List.Nodup, List.pairwise_cons]
          refine ⟨⟨?_, hnd⟩, fun z hz => ?_⟩
          · intro z hz heq
            have hge1 := hge z hz
            have hlt := hmono a (a + 1) (by omega)
            rw [Nat.add_zero] at heq; omega
          · rcases List.mem_cons.mp hz with rfl | hz'
            · simp
            · exact Nat.le_trans (Nat.le_of_lt (hmono a (a + 1) (by omega))) (hge z hz')
      simpa [O] using (hgen 0 (tStar + 1)).1
    have hO_ne : O ≠ [] := by simp [O]
    have hY_in : Y ∈ O := by
      dsimp [O]; rw [List.mem_map]; exact ⟨0, List.mem_range.mpr (by omega), rfl⟩
    have hO_box : ∀ n ∈ O, Y ≤ n ∧ n ≤ X := by
      intro n hn
      dsimp [O] at hn; rw [List.mem_map] at hn; rcases hn with ⟨t, ht, rfl⟩
      have ht_le : t ≤ tStar := by have := List.mem_range.mp ht; omega
      have hlo : Y ≤ iterTPert P t Y := by
        cases t with
        | zero => simp [iterTPert]
        | succ t' => exact Nat.le_of_lt (hmono 0 (t' + 1) (by omega))
      have hhi : iterTPert P t Y ≤ iterTPert P tStar Y := by
        by_cases heq : t = tStar
        · subst heq; exact Nat.le_refl _
        · exact Nat.le_of_lt (hmono t tStar (by omega))
      exact ⟨hlo, Nat.le_trans hhi htStar_le⟩
    have hO_closed : ∀ n ∈ O, TPert P n ≤ X → TPert P n ∈ O := by
      intro n hn hTn
      dsimp [O] at hn; rw [List.mem_map] at hn; rcases hn with ⟨t, ht, rfl⟩
      have ht_le : t ≤ tStar := by have := List.mem_range.mp ht; omega
      rw [← s18_iterTPert_succ_right] at hTn ⊢
      have ht_lt : t < tStar := by
        by_cases heq : t = tStar
        · subst heq; rw [ht1_eq] at hTn; omega
        · omega
      dsimp [O]; rw [List.mem_map]; exact ⟨t + 1, List.mem_range.mpr (by omega), rfl⟩
    have hindeg_le1 : ∀ n ∈ O, (O.filter (fun x => decide (TPert P x = n))).length ≤ 1 := by
      intro n hn
      have hnd_filt := s18_nodup_filter (fun x => decide (TPert P x = n)) O hO_nd
      suffices hs : ∀ x y : Nat, x ∈ O.filter (fun z => decide (TPert P z = n)) →
          y ∈ O.filter (fun z => decide (TPert P z = n)) → x = y by
        cases hf : O.filter (fun z => decide (TPert P z = n)) with
        | nil => simp
        | cons a rest =>
          cases rest with
          | nil => simp
          | cons b tl =>
            exfalso
            have ha : a ∈ O.filter (fun z => decide (TPert P z = n)) := by rw [hf]; simp
            have hb : b ∈ O.filter (fun z => decide (TPert P z = n)) := by rw [hf]; simp
            have hab := hs a b ha hb
            rw [hf, List.Nodup, List.pairwise_cons] at hnd_filt
            exact hnd_filt.1 b (by simp) hab
      intro x y hx hy
      rw [List.mem_filter] at hx hy
      have hx_eq : TPert P x = n := by simpa using hx.2
      have hy_eq : TPert P y = n := by simpa using hy.2
      dsimp [O] at hx hy; rw [List.mem_map] at hx hy
      rcases hx.1 with ⟨tx, _, rfl⟩
      rcases hy.1 with ⟨ty, _, rfl⟩
      rw [← s18_iterTPert_succ_right] at hx_eq hy_eq
      have htx_ty : tx = ty := by
        by_cases hlt : tx < ty
        · have := hmono (tx + 1) (ty + 1) (by omega); omega
        · by_cases hgt : ty < tx
          · have := hmono (ty + 1) (tx + 1) (by omega); omega
          · omega
      subst htx_ty; rfl
    have hcons := tree_degree_conservation_s18 O (TPert P) hO_nd
      (fun n hn => Nat.le_trans (hindeg_le1 n hn) (by decide))
    have hS2_0 : (O.filter (fun n => decide ((O.filter (fun x => decide (TPert P x = n))).length = 2))).length = 0 := by
      have heq : O.filter (fun n => decide ((O.filter (fun x => decide (TPert P x = n))).length = 2)) = [] := by
        rw [List.filter_eq_nil_iff]; intro n hn; have := hindeg_le1 n hn; simp; omega
      rw [heq]; rfl
    have hS3_0 : (O.filter (fun n => decide ((O.filter (fun x => decide (TPert P x = n))).length = 3))).length = 0 := by
      have heq : O.filter (fun n => decide ((O.filter (fun x => decide (TPert P x = n))).length = 3)) = [] := by
        rw [List.filter_eq_nil_iff]; intro n hn; have := hindeg_le1 n hn; simp; omega
      rw [heq]; rfl
    have hex_eq1 : (O.filter (fun n => !decide (TPert P n ∈ O))).length = 1 := by
      have hTu_out : TPert P (iterTPert P tStar Y) ∉ O := by
        intro hin; have := (hO_box _ hin).2; omega
      have hfilt_sub : ∀ z ∈ O.filter (fun n => !decide (TPert P n ∈ O)),
          z ∈ [iterTPert P tStar Y] := by
        intro z hz; rw [List.mem_filter] at hz
        have hnot : ¬ (TPert P z ∈ O) := by simpa using hz.2
        have hgt : X < TPert P z := by
          apply Classical.byContradiction; intro hle
          exact hnot (hO_closed z hz.1 (by omega))
        dsimp [O] at hz; rw [List.mem_map] at hz
        rcases hz.1 with ⟨tz, htz, rfl⟩
        have htz_le : tz ≤ tStar := by have := List.mem_range.mp htz; omega
        by_cases heq : tz = tStar
        · simp [heq]
        · exfalso
          have hle_X : iterTPert P (tz + 1) Y ≤ X := (hO_box _ (by
            dsimp [O]; rw [List.mem_map]; exact ⟨tz + 1, List.mem_range.mpr (by omega), rfl⟩)).2
          rw [s18_iterTPert_succ_right] at hle_X; omega
      have hu_in_ex : iterTPert P tStar Y ∈ O.filter (fun n => !decide (TPert P n ∈ O)) :=
        List.mem_filter.mpr ⟨by dsimp [O]; rw [List.mem_map]; exact ⟨tStar, List.mem_range.mpr (by omega), rfl⟩,
          by simp [hTu_out]⟩
      have hnd_ex := s18_nodup_filter (fun n => !decide (TPert P n ∈ O)) O hO_nd
      have hle1 := s18_nodup_sublist_len_le _ [iterTPert P tStar Y] hnd_ex hfilt_sub
      have hge1 : 1 ≤ (O.filter (fun n => !decide (TPert P n ∈ O))).length := List.length_pos_of_mem hu_in_ex
      simp only [List.length_singleton] at hle1; omega
    dsimp only at hcons
    refine ⟨tStar, hO_nd, hO_ne, hY_in, hO_box, hO_closed, hT_gt, ?_⟩
    dsimp only
    rw [hS2_0, hS3_0] at hcons ⊢
    rw [hex_eq1] at hcons
    exact hcons
  · obtain ⟨hexit_eq, hbox_5n1_list⟩ := nogo24_5n1_chunks_box_and_exit
    have hexit_5n1 : 2 ^ 60 < iterT5 488 7 := by rw [hexit_eq]; decide
    have hbox_5n1 : ∀ t : Nat, t ≤ 487 → 7 ≤ iterT5 t 7 ∧ iterT5 t 7 ≤ 2 ^ 60 := by
      intro t ht
      apply hbox_5n1_list
      rw [List.mem_map]
      exact ⟨t, List.mem_range.mpr (by omega), rfl⟩
    refine ⟨hbox_5n1, hexit_5n1, nogo24_5n1_nodup_488, ?_, hbox_5n1_list, ?_⟩
    · rw [List.mem_map]; exact ⟨0, List.mem_range.mpr (by decide), rfl⟩
    · intro n hn hTn
      rw [List.mem_map] at hn; rcases hn with ⟨t, ht, rfl⟩
      have ht_le : t ≤ 487 := by have := List.mem_range.mp ht; omega
      rw [← s18_iterT5_succ_right] at hTn ⊢
      have ht_lt : t < 487 := by
        by_cases heq : t = 487
        · subst heq; have h488 : (487 : Nat) + 1 = 488 := rfl; rw [h488] at hTn; omega
        · omega
      rw [List.mem_map]; exact ⟨t + 1, List.mem_range.mpr (by omega), rfl⟩

/-! ## Section 2: `No-Go #25` (Track N — Bilinear Exponential-Sum, `L^2` Parseval, Large-Sieve & Turán–Kubilius Obstruction) -/

/-! ### Part 2.1: Universal Parseval Non-DC Energy Floor & Hierarchical Horner DP (`m = 1..5`) -/

private theorem s18_cauchy_schwarz_list : ∀ xs : List Nat,
    xs.sum * xs.sum ≤ xs.length * (xs.map (fun x => x * x)).sum := by
  intro xs
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.sum_cons, List.length_cons, List.map_cons]
    have hcross : 2 * a * xs.sum ≤ xs.length * (a * a) + (xs.map (fun x => x * x)).sum := by
      have hgen : ∀ ys : List Nat,
          2 * a * ys.sum ≤ ys.length * (a * a) + (ys.map (fun x => x * x)).sum := by
        intro ys
        induction ys with
        | nil => simp
        | cons y ys ihy =>
          simp only [List.sum_cons, List.length_cons, List.map_cons]
          have hsq : 2 * (a * y) ≤ a * a + y * y := by
            by_cases hay : a ≤ y
            · have hd : y = a + (y - a) := by omega
              rw [hd]
              have hmul_ay : a * (a + (y - a)) = a * a + a * (y - a) := Nat.mul_add _ _ _
              have hmul_yy : (a + (y - a)) * (a + (y - a)) =
                  a * a + 2 * (a * (y - a)) + (y - a) * (y - a) := by
                simp only [Nat.mul_add, Nat.add_mul]
                rw [show (y - a) * a = a * (y - a) by exact Nat.mul_comm _ _]
                omega
              rw [hmul_ay, hmul_yy]; omega
            · have hd : a = y + (a - y) := by omega
              rw [hd]
              have hmul_ya : (y + (a - y)) * y = y * y + (a - y) * y := Nat.add_mul _ _ _
              have hmul_aa : (y + (a - y)) * (y + (a - y)) =
                  y * y + 2 * ((a - y) * y) + (a - y) * (a - y) := by
                simp only [Nat.mul_add, Nat.add_mul]
                rw [show y * (a - y) = (a - y) * y by exact Nat.mul_comm _ _]
                omega
              rw [hmul_ya, hmul_aa]; omega
          have hmul_a : (ys.length + 1) * (a * a) = ys.length * (a * a) + a * a := by
            rw [Nat.add_mul, Nat.one_mul]
          rw [hmul_a]
          have h2ay : 2 * a * (y + ys.sum) = 2 * (a * y) + 2 * a * ys.sum := by
            rw [Nat.mul_add]; ac_rfl
          omega
      exact hgen xs
    have h1 : (a + xs.sum) * (a + xs.sum) = a * a + 2 * a * xs.sum + xs.sum * xs.sum := by
      simp only [Nat.mul_add, Nat.add_mul]
      rw [show xs.sum * a = a * xs.sum by exact Nat.mul_comm _ _, Nat.mul_assoc]
      omega
    have h2 : (xs.length + 1) * (a * a + (xs.map (fun x => x * x)).sum) =
        a * a + xs.length * (a * a) + (xs.map (fun x => x * x)).sum +
        xs.length * (xs.map (fun x => x * x)).sum := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]; omega
    rw [h1, h2]
    omega

inductive S18TerTree
  | leaf (v : Nat)
  | node (c0 c1 c2 : S18TerTree)

def s18TerZero : Nat → S18TerTree
  | 0 => .leaf 0
  | m + 1 => let sub := s18TerZero m; .node sub sub sub

def s18TerAdd : Nat → S18TerTree → Nat → Nat → S18TerTree
  | _, .leaf v, _, dv => .leaf (v + dv)
  | 0, t, _, _ => t
  | m + 1, .node c0 c1 c2, idx, dv =>
    match idx % 3 with
    | 0 => .node (s18TerAdd m c0 (idx / 3) dv) c1 c2
    | 1 => .node c0 (s18TerAdd m c1 (idx / 3) dv) c2
    | _ => .node c0 c1 (s18TerAdd m c2 (idx / 3) dv)

def s18TerMergeAdd : Nat → S18TerTree → S18TerTree → S18TerTree
  | _, .leaf a, .leaf b => .leaf (a + b)
  | m + 1, .node a0 a1 a2, .node b0 b1 b2 =>
    .node (s18TerMergeAdd m a0 b0) (s18TerMergeAdd m a1 b1) (s18TerMergeAdd m a2 b2)
  | _, a, _ => a

def s18TerToList : S18TerTree → List Nat
  | .leaf v => [v]
  | .node c0 c1 c2 => s18TerToList c0 ++ s18TerToList c1 ++ s18TerToList c2

def s18TerSum : S18TerTree → Nat
  | .leaf v => v
  | .node c0 c1 c2 => s18TerSum c0 + s18TerSum c1 + s18TerSum c2

def s18TerSumSq : S18TerTree → Nat
  | .leaf v => v * v
  | .node c0 c1 c2 => s18TerSumSq c0 + s18TerSumSq c1 + s18TerSumSq c2

private def s18TerCollectNz : Nat → Nat → Nat → S18TerTree → List (Nat × Nat)
  | 0, _, idx, .leaf v => if v = 0 then [] else [(idx, v)]
  | 0, _, _, _ => []
  | m + 1, stride, idx, .node c0 c1 c2 =>
    s18TerCollectNz m (stride * 3) idx c0 ++
    s18TerCollectNz m (stride * 3) (idx + stride) c1 ++
    s18TerCollectNz m (stride * 3) (idx + 2 * stride) c2
  | _ + 1, _, _, .leaf _ => []

private def s18SyrStepOrbit (mod3 inv2 mNext w : Nat) :
    Nat → Nat → Nat → S18TerTree → S18TerTree
  | 0, _, _, acc => acc
  | k + 1, cur, pw, acc =>
    let nxt := (cur * inv2) % mod3
    let acc' := s18TerAdd mNext acc nxt (w * pw)
    s18SyrStepOrbit mod3 inv2 mNext w k nxt (pw / 2) acc'

private def s18SyrAdvance (mod3 inv2 : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, cur, pw => (cur, pw)
  | k + 1, cur, pw => s18SyrAdvance mod3 inv2 k ((cur * inv2) % mod3) (pw / 2)

private def s18SyrStepChunked (mod3 inv2 mNext w : Nat) :
    Nat → Nat → Nat → Nat → S18TerTree
  | 0, k, cur, pw => s18SyrStepOrbit mod3 inv2 mNext w k cur pw (s18TerZero mNext)
  | d + 1, k, cur, pw =>
    if k ≤ 81 then s18SyrStepOrbit mod3 inv2 mNext w k cur pw (s18TerZero mNext)
    else
      let k1 := k / 2
      let k2 := k - k1
      let mid := s18SyrAdvance mod3 inv2 k1 cur pw
      s18TerMergeAdd mNext
        (s18SyrStepChunked mod3 inv2 mNext w d k1 cur pw)
        (s18SyrStepChunked mod3 inv2 mNext w d k2 mid.1 mid.2)

private def s18TerMergePairStep (m : Nat) : List S18TerTree → List S18TerTree
  | t1 :: t2 :: rest => s18TerMergeAdd m t1 t2 :: s18TerMergePairStep m rest
  | ts => ts

private def s18TerMergeLog (m : Nat) : Nat → List S18TerTree → S18TerTree
  | 0, t :: _ => t
  | 0, [] => s18TerZero m
  | d + 1, ts => s18TerMergeLog m d (s18TerMergePairStep m ts)

private def s18SyrApplyBal (mod3 inv2 ord2 mNext : Nat) (ps : List (Nat × Nat)) : S18TerTree :=
  let trees := ps.map (fun p =>
    s18SyrStepChunked mod3 inv2 mNext p.2 1 ord2 ((3 * p.1 + 1) % mod3) (2 ^ (ord2 - 1)))
  s18TerMergeLog mNext 6 trees

/-- Exact common denominator `D_m = ∏_{j=1}^m (2^{2*3^{j-1}} - 1)` for hierarchical Horner DP. -/
def syracuseHornerDenom : Nat → Nat
  | 0 => 1
  | m + 1 => syracuseHornerDenom m * (2 ^ (2 * 3 ^ m) - 1)

/-- Exact unnormalized hierarchical Horner DP stationary tree on `ℤ/3^mℤ`. -/
def syracuseHornerTree : Nat → S18TerTree
  | 0 => .leaf 1
  | 1 => .node (.leaf 0) (.leaf 1) (.leaf 2)
  | m + 2 =>
    let prev := syracuseHornerTree (m + 1)
    let mod3 := 3 ^ (m + 2)
    let inv2 := (mod3 + 1) / 2
    let ord2 := 2 * 3 ^ (m + 1)
    let pairs := s18TerCollectNz (m + 1) 1 0 prev
    s18SyrApplyBal mod3 inv2 ord2 (m + 2) pairs

def syracuseHornerWeights (m : Nat) : List Nat :=
  s18TerToList (syracuseHornerTree m)

private theorem syr_parseval_exact_1_to_4 :
    let t1 := syracuseHornerTree 1
    let t2 := syracuseHornerTree 2
    let t3 := syracuseHornerTree 3
    let t4 := syracuseHornerTree 4
    let d1 := syracuseHornerDenom 1
    let d2 := syracuseHornerDenom 2
    let d3 := syracuseHornerDenom 3
    let d4 := syracuseHornerDenom 4
    (s18TerSum t1 = d1 ∧ (3 * s18TerSumSq t1 - d1 * d1) * 3 = 2 * (d1 * d1) ∧
      2 * (s18TerSumSq t1) * 9 = 10 * (d1 * d1)) ∧
    (s18TerSum t2 = d2 ∧ (9 * s18TerSumSq t2 - d2 * d2) * 7 = 8 * (d2 * d2) ∧
      6 * (s18TerSumSq t2) * 7 = 10 * (d2 * d2)) ∧
    (s18TerSum t3 = d3 ∧ (27 * s18TerSumSq t3 - d3 * d3) * 67963 = 109042 * (d3 * d3) ∧
      18 * (s18TerSumSq t3) * 203889 = 354010 * (d3 * d3)) ∧
    (s18TerSum t4 = d4 ∧ (81 * s18TerSumSq t4 - d4 * d4) * 2159281421340253987 =
        4466789375254527688 * (d4 * d4) ∧
      54 * (s18TerSumSq t4) * 6477844264020761961 = 13252141593189563350 * (d4 * d4)) := by
  decide

private def s18TerDepth : Nat → S18TerTree → Prop
  | 0, .leaf _ => True
  | m + 1, .node c0 c1 c2 => s18TerDepth m c0 ∧ s18TerDepth m c1 ∧ s18TerDepth m c2
  | _, _ => False

private theorem s18TerDepth_zero : ∀ m, s18TerDepth m (s18TerZero m)
  | 0 => trivial
  | m + 1 => ⟨s18TerDepth_zero m, s18TerDepth_zero m, s18TerDepth_zero m⟩

private theorem s18TerDepth_add (m : Nat) : ∀ (t : S18TerTree) (i d : Nat),
    s18TerDepth m t → s18TerDepth m (s18TerAdd m t i d) := by
  induction m with
  | zero =>
    intro t i d ht; cases t with
    | leaf _ => trivial
    | node _ _ _ => cases ht
  | succ m ih =>
    intro t i d ht; cases t with
    | leaf _ => cases ht
    | node c0 c1 c2 =>
      rcases ht with ⟨h0, h1, h2⟩
      unfold s18TerAdd
      cases i % 3 with
      | zero => exact ⟨ih _ _ _ h0, h1, h2⟩
      | succ k => cases k with
        | zero => exact ⟨h0, ih _ _ _ h1, h2⟩
        | succ _ => exact ⟨h0, h1, ih _ _ _ h2⟩

private theorem s18TerDepth_mergeAdd (m : Nat) : ∀ (t1 t2 : S18TerTree),
    s18TerDepth m t1 → s18TerDepth m t2 → s18TerDepth m (s18TerMergeAdd m t1 t2) := by
  induction m with
  | zero =>
    intro t1 t2 h1 h2; cases t1 with
    | leaf _ => cases t2 with | leaf _ => trivial | node _ _ _ => cases h2
    | node _ _ _ => cases h1
  | succ m ih =>
    intro t1 t2 h1 h2; cases t1 with
    | leaf _ => cases h1
    | node a0 a1 a2 =>
      cases t2 with
      | leaf _ => cases h2
      | node b0 b1 b2 =>
        rcases h1 with ⟨ha0, ha1, ha2⟩
        rcases h2 with ⟨hb0, hb1, hb2⟩
        exact ⟨ih _ _ ha0 hb0, ih _ _ ha1 hb1, ih _ _ ha2 hb2⟩

private theorem s18TerDepth_stepOrbit (mod3 inv2 mNext w : Nat) :
    ∀ (k cur pw : Nat) (acc : S18TerTree),
      s18TerDepth mNext acc →
      s18TerDepth mNext (s18SyrStepOrbit mod3 inv2 mNext w k cur pw acc) := by
  intro k; induction k with
  | zero => intro _ _ _ h; exact h
  | succ k ih =>
    intro cur pw acc h
    exact ih _ _ _ (s18TerDepth_add mNext acc _ _ h)

private theorem s18TerDepth_stepChunked (mod3 inv2 mNext w : Nat) :
    ∀ (d k cur pw : Nat),
      s18TerDepth mNext (s18SyrStepChunked mod3 inv2 mNext w d k cur pw) := by
  intro d; induction d with
  | zero => intro k cur pw; exact s18TerDepth_stepOrbit _ _ _ _ _ _ _ _ (s18TerDepth_zero _)
  | succ d ih =>
    intro k cur pw
    unfold s18SyrStepChunked
    split
    · exact s18TerDepth_stepOrbit _ _ _ _ _ _ _ _ (s18TerDepth_zero _)
    · exact s18TerDepth_mergeAdd _ _ _ (ih _ _ _) (ih _ _ _)

private theorem s18TerDepth_mergePairStep (m : Nat) : ∀ ts : List S18TerTree,
    (∀ t ∈ ts, s18TerDepth m t) →
    ∀ t ∈ s18TerMergePairStep m ts, s18TerDepth m t := by
  intro ts hts
  match ts with
  | [] => simp [s18TerMergePairStep]
  | [t] =>
    intro x hx
    simp only [s18TerMergePairStep, List.mem_singleton] at hx
    subst hx
    exact hts x (by simp)
  | t1 :: t2 :: rest =>
    intro t ht
    simp only [s18TerMergePairStep, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact s18TerDepth_mergeAdd m t1 t2 (hts t1 (by simp)) (hts t2 (by simp))
    · exact s18TerDepth_mergePairStep m rest (fun x hx => hts x (by simp [hx])) t ht

private theorem s18TerDepth_mergeLog (m : Nat) : ∀ (d : Nat) (ts : List S18TerTree),
    (∀ t ∈ ts, s18TerDepth m t) → s18TerDepth m (s18TerMergeLog m d ts) := by
  intro d; induction d with
  | zero =>
    intro ts hts
    cases ts with
    | nil => exact s18TerDepth_zero m
    | cons t _ => exact hts t (by simp)
  | succ d ih =>
    intro ts hts
    exact ih _ (s18TerDepth_mergePairStep m ts hts)

private theorem s18TerDepth_applyBal (mod3 inv2 ord2 mNext : Nat) (ps : List (Nat × Nat)) :
    s18TerDepth mNext (s18SyrApplyBal mod3 inv2 ord2 mNext ps) := by
  apply s18TerDepth_mergeLog
  intro t ht
  simp only [List.mem_map] at ht
  rcases ht with ⟨⟨u, wu⟩, _, rfl⟩
  exact s18TerDepth_stepChunked _ _ _ _ _ _ _ _

private theorem s18TerDepth_horner : ∀ m, s18TerDepth m (syracuseHornerTree m)
  | 0 => trivial
  | 1 => ⟨trivial, trivial, trivial⟩
  | m + 2 => s18TerDepth_applyBal _ _ _ (m + 2) _

private def s18TerGet : Nat → S18TerTree → Nat → Nat
  | 0, .leaf v, _ => v
  | m + 1, .node c0 c1 c2, idx =>
    match idx % 3 with
    | 0 => s18TerGet m c0 (idx / 3)
    | 1 => s18TerGet m c1 (idx / 3)
    | _ => s18TerGet m c2 (idx / 3)
  | _, _, _ => 0

private theorem s18TerGet_zero (m : Nat) : ∀ r, s18TerGet m (s18TerZero m) r = 0 := by
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro r
    simp only [s18TerZero, s18TerGet]
    cases r % 3 with
    | zero => exact ih _
    | succ k => cases k with | zero => exact ih _ | succ _ => exact ih _

private theorem s18TerGet_mergeAdd (m : Nat) : ∀ (t1 t2 : S18TerTree) (r : Nat),
    s18TerDepth m t1 → s18TerDepth m t2 →
    s18TerGet m (s18TerMergeAdd m t1 t2) r = s18TerGet m t1 r + s18TerGet m t2 r := by
  induction m with
  | zero =>
    intro t1 t2 r h1 h2; cases t1 with
    | leaf a => cases t2 with | leaf b => rfl | node _ _ _ => cases h2
    | node _ _ _ => cases h1
  | succ m ih =>
    intro t1 t2 r h1 h2; cases t1 with
    | leaf _ => cases h1
    | node a0 a1 a2 => cases t2 with
      | leaf _ => cases h2
      | node b0 b1 b2 =>
        rcases h1 with ⟨ha0, ha1, ha2⟩
        rcases h2 with ⟨hb0, hb1, hb2⟩
        simp only [s18TerMergeAdd, s18TerGet]
        cases r % 3 with
        | zero => exact ih _ _ _ ha0 hb0
        | succ k => cases k with | zero => exact ih _ _ _ ha1 hb1 | succ _ => exact ih _ _ _ ha2 hb2

private theorem s18TerGet_add (m : Nat) : ∀ (t : S18TerTree) (i dv r : Nat),
    s18TerDepth m t → i < 3 ^ m → r < 3 ^ m →
    s18TerGet m (s18TerAdd m t i dv) r = s18TerGet m t r + (if i = r then dv else 0) := by
  induction m with
  | zero =>
    intro t i dv r ht hi hr
    have hi0 : i = 0 := by simp at hi; omega
    have hr0 : r = 0 := by simp at hr; omega
    subst hi0; subst hr0
    cases t with
    | leaf v => simp [s18TerAdd, s18TerGet]
    | node _ _ _ => cases ht
  | succ m ih =>
    intro t i dv r ht hi hr
    cases t with
    | leaf _ => cases ht
    | node c0 c1 c2 =>
      rcases ht with ⟨h0, h1, h2⟩
      have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      have hi3 : i / 3 < 3 ^ m := by omega
      have hr3 : r / 3 < 3 ^ m := by omega
      unfold s18TerAdd
      cases hm_i : i % 3 with
      | zero =>
        simp only [s18TerGet]
        cases hm_r : r % 3 with
        | zero =>
          simp only [hm_r]
          rw [ih c0 (i / 3) dv (r / 3) h0 hi3 hr3]
          have hiff : (i = r) ↔ (i / 3 = r / 3) := by omega
          by_cases heq : i / 3 = r / 3
          · have : i = r := hiff.mpr heq; simp [heq, this]
          · have : i ≠ r := fun h => heq (hiff.mp h); simp [heq, this]
        | succ k =>
          have hne : i ≠ r := by omega
          rw [if_neg hne, Nat.add_zero]
          cases k with | zero => rfl | succ _ => rfl
      | succ k1 =>
        cases k1 with
        | zero =>
          simp only [s18TerGet]
          cases hm_r : r % 3 with
          | zero =>
            dsimp only
            have hne : i ≠ r := by omega
            rw [if_neg hne, Nat.add_zero]
          | succ k2 => cases k2 with
            | zero =>
              dsimp only
              rw [ih c1 (i / 3) dv (r / 3) h1 hi3 hr3]
              have hiff : (i = r) ↔ (i / 3 = r / 3) := by omega
              by_cases heq : i / 3 = r / 3
              · have : i = r := hiff.mpr heq; simp [heq, this]
              · have : i ≠ r := fun h => heq (hiff.mp h); simp [heq, this]
            | succ _ =>
              have hne : i ≠ r := by omega
              rw [if_neg hne, Nat.add_zero]; rfl
        | succ k1' =>
          have hk1' : k1' = 0 := by omega
          subst hk1'
          simp only [s18TerGet]
          cases hm_r : r % 3 with
          | zero =>
            dsimp only
            have hne : i ≠ r := by omega
            rw [if_neg hne, Nat.add_zero]
          | succ k2 => cases k2 with
            | zero =>
              dsimp only
              have hne : i ≠ r := by omega
              rw [if_neg hne, Nat.add_zero]
            | succ k2' =>
              have hk2' : k2' = 0 := by omega
              subst hk2'
              dsimp only
              rw [ih c2 (i / 3) dv (r / 3) h2 hi3 hr3]
              have hiff : (i = r) ↔ (i / 3 = r / 3) := by omega
              by_cases heq : i / 3 = r / 3
              · have : i = r := hiff.mpr heq; simp [heq, this]
              · have : i ≠ r := fun h => heq (hiff.mp h); simp [heq, this]

private theorem s18TerSum_mergeAdd (m : Nat) : ∀ t1 t2 : S18TerTree,
    s18TerDepth m t1 → s18TerDepth m t2 →
    s18TerSum (s18TerMergeAdd m t1 t2) = s18TerSum t1 + s18TerSum t2 := by
  induction m with
  | zero =>
    intro t1 t2 h1 h2; cases t1 with
    | leaf a => cases t2 with | leaf b => rfl | node _ _ _ => cases h2
    | node _ _ _ => cases h1
  | succ m ih =>
    intro t1 t2 h1 h2; cases t1 with
    | leaf _ => cases h1
    | node a0 a1 a2 => cases t2 with
      | leaf _ => cases h2
      | node b0 b1 b2 =>
        rcases h1 with ⟨ha0, ha1, ha2⟩
        rcases h2 with ⟨hb0, hb1, hb2⟩
        simp only [s18TerMergeAdd, s18TerSum]
        rw [ih _ _ ha0 hb0, ih _ _ ha1 hb1, ih _ _ ha2 hb2]
        omega

private theorem s18TerSum_add (m : Nat) : ∀ (t : S18TerTree) (i dv : Nat),
    s18TerDepth m t → s18TerSum (s18TerAdd m t i dv) = s18TerSum t + dv := by
  induction m with
  | zero =>
    intro t i dv ht; cases t with
    | leaf v => rfl
    | node _ _ _ => cases ht
  | succ m ih =>
    intro t i dv ht; cases t with
    | leaf _ => cases ht
    | node c0 c1 c2 =>
      rcases ht with ⟨h0, h1, h2⟩
      unfold s18TerAdd
      cases i % 3 with
      | zero => simp only [s18TerSum]; rw [ih c0 _ dv h0]; omega
      | succ k => cases k with
        | zero => simp only [s18TerSum]; rw [ih c1 _ dv h1]; omega
        | succ _ => simp only [s18TerSum]; rw [ih c2 _ dv h2]; omega

private theorem s18TerSum_zero : ∀ m, s18TerSum (s18TerZero m) = 0
  | 0 => rfl
  | m + 1 => by simp [s18TerZero, s18TerSum, s18TerSum_zero m]

private def s18SyrStepSum (w : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, pw => w * pw + s18SyrStepSum w k (pw / 2)

private theorem s18TerSum_stepOrbit (mod3 inv2 mNext w : Nat) :
    ∀ k cur pw acc,
      s18TerDepth mNext acc →
      s18TerSum (s18SyrStepOrbit mod3 inv2 mNext w k cur pw acc) =
        s18TerSum acc + s18SyrStepSum w k pw := by
  intro k; induction k with
  | zero => intro _ _ _ _; simp [s18SyrStepOrbit, s18SyrStepSum]
  | succ k ih =>
    intro cur pw acc hacc
    simp only [s18SyrStepOrbit, s18SyrStepSum]
    rw [ih _ _ _ (s18TerDepth_add mNext acc _ _ hacc), s18TerSum_add mNext acc _ _ hacc]
    omega

private theorem s18SyrStepSum_factor (w : Nat) : ∀ k pw,
    s18SyrStepSum w k pw = w * s18SyrStepSum 1 k pw := by
  intro k; induction k with
  | zero => intro _; simp [s18SyrStepSum]
  | succ k ih =>
    intro pw
    simp only [s18SyrStepSum, Nat.one_mul, ih (pw / 2), Nat.mul_add]

private theorem s18SyrStepSum_add (w : Nat) : ∀ k1 k2 pw,
    s18SyrStepSum w (k1 + k2) pw =
      s18SyrStepSum w k1 pw + s18SyrStepSum w k2 (pw / 2 ^ k1) := by
  intro k1; induction k1 with
  | zero => intro k2 pw; simp [s18SyrStepSum]
  | succ k1 ih =>
    intro k2 pw
    have hsplit : k1 + 1 + k2 = (k1 + k2) + 1 := by omega
    rw [hsplit]
    simp only [s18SyrStepSum]
    rw [ih k2 (pw / 2), Nat.add_assoc]
    have hdiv : (pw / 2) / 2 ^ k1 = pw / 2 ^ (k1 + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.pow_succ]
    rw [hdiv]

private theorem s18SyrAdvance_snd (mod3 inv2 : Nat) : ∀ k cur pw,
    (s18SyrAdvance mod3 inv2 k cur pw).2 = pw / 2 ^ k := by
  intro k; induction k with
  | zero => intro _ pw; simp [s18SyrAdvance]
  | succ k ih =>
    intro cur pw
    simp only [s18SyrAdvance, ih]
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.pow_succ]

private theorem s18TerSum_stepChunked (mod3 inv2 mNext w : Nat) :
    ∀ d k cur pw,
      s18TerSum (s18SyrStepChunked mod3 inv2 mNext w d k cur pw) = s18SyrStepSum w k pw := by
  intro d; induction d with
  | zero =>
    intro k cur pw
    simp only [s18SyrStepChunked]
    rw [s18TerSum_stepOrbit _ _ _ _ _ _ _ _ (s18TerDepth_zero _), s18TerSum_zero, Nat.zero_add]
  | succ d ih =>
    intro k cur pw
    simp only [s18SyrStepChunked]
    split
    · rw [s18TerSum_stepOrbit _ _ _ _ _ _ _ _ (s18TerDepth_zero _), s18TerSum_zero, Nat.zero_add]
    · rename_i hnot
      have hk : k / 2 + (k - k / 2) = k := by omega
      rw [s18TerSum_mergeAdd mNext _ _ (s18TerDepth_stepChunked _ _ _ _ _ _ _ _)
        (s18TerDepth_stepChunked _ _ _ _ _ _ _ _), ih, ih, s18SyrAdvance_snd]
      rw [← s18SyrStepSum_add, hk]

private def s18NatPairAddStep : List Nat → List Nat
  | a :: b :: rest => (a + b) :: s18NatPairAddStep rest
  | xs => xs

private def s18NatSumLog : Nat → List Nat → Nat
  | 0, x :: _ => x
  | 0, [] => 0
  | d + 1, xs => s18NatSumLog d (s18NatPairAddStep xs)

private theorem s18NatPairAddStep_sum : ∀ xs : List Nat,
    (s18NatPairAddStep xs).sum = xs.sum := by
  intro xs
  match xs with
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest =>
    simp only [s18NatPairAddStep, List.sum_cons]
    rw [s18NatPairAddStep_sum rest]
    omega

private theorem s18NatPairAddStep_len : ∀ ys : List Nat,
    (s18NatPairAddStep ys).length * 2 ≤ ys.length + 1
  | [] => by simp [s18NatPairAddStep]
  | [_] => by simp [s18NatPairAddStep]
  | _ :: _ :: rest => by
    simp only [s18NatPairAddStep, List.length_cons]
    have := s18NatPairAddStep_len rest
    omega

private theorem s18NatSumLog_eq_sum : ∀ (d : Nat) (xs : List Nat),
    xs.length ≤ 2 ^ d → s18NatSumLog d xs = xs.sum := by
  intro d; induction d with
  | zero =>
    intro xs hlen
    cases xs with
    | nil => rfl
    | cons x rest =>
      cases rest with
      | nil => simp [s18NatSumLog]
      | cons _ _ => simp at hlen
  | succ d ih =>
    intro xs hlen
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    have hlen' : (s18NatPairAddStep xs).length ≤ 2 ^ d := by
      have := s18NatPairAddStep_len xs
      omega
    simp only [s18NatSumLog]
    rw [ih _ hlen', s18NatPairAddStep_sum]

private theorem s18TerSum_mergePairStep (m : Nat) : ∀ ts : List S18TerTree,
    (∀ t ∈ ts, s18TerDepth m t) →
    (s18TerMergePairStep m ts).map s18TerSum = s18NatPairAddStep (ts.map s18TerSum) := by
  intro ts hts
  match ts with
  | [] => rfl
  | [_] => rfl
  | t1 :: t2 :: rest =>
    simp only [s18TerMergePairStep, List.map_cons, s18NatPairAddStep]
    rw [s18TerSum_mergeAdd m t1 t2 (hts t1 (by simp)) (hts t2 (by simp)),
      s18TerSum_mergePairStep m rest (fun x hx => hts x (by simp [hx]))]

private theorem s18TerSum_mergeLog (m : Nat) : ∀ (d : Nat) (ts : List S18TerTree),
    (∀ t ∈ ts, s18TerDepth m t) →
    s18TerSum (s18TerMergeLog m d ts) = s18NatSumLog d (ts.map s18TerSum) := by
  intro d; induction d with
  | zero =>
    intro ts _
    cases ts with
    | nil => exact s18TerSum_zero m
    | cons _ _ => rfl
  | succ d ih =>
    intro ts hts
    simp only [s18TerMergeLog, s18NatSumLog]
    rw [ih _ (s18TerDepth_mergePairStep m ts hts), s18TerSum_mergePairStep m ts hts]

private def s18Syr5Pairs : List (Nat × Nat) :=
  s18TerCollectNz 4 1 0 (syracuseHornerTree 4)

private theorem s18Syr5Pairs_sum_len_raw :
    let ps := s18Syr5Pairs
    (ps.map Prod.snd).sum = syracuseHornerDenom 4 ∧ ps.length = 54 := by
  decide

private theorem s18Syr5Pairs_sum_and_len :
    (s18Syr5Pairs.map Prod.snd).sum = syracuseHornerDenom 4 ∧
    s18Syr5Pairs.length = 54 ∧
    (∀ p ∈ s18Syr5Pairs, (3 * p.1 + 1) % 243 % 3 ≠ 0) :=
  ⟨s18Syr5Pairs_sum_len_raw.1, s18Syr5Pairs_sum_len_raw.2, fun p _ => by omega⟩

private theorem syracuseHornerTree_5_eq :
    syracuseHornerTree 5 = s18SyrApplyBal 243 122 162 5 s18Syr5Pairs := by
  unfold syracuseHornerTree
  dsimp only
  rw [show (3 ^ 5 : Nat) = 243 by decide,
      show (243 + 1) / 2 = 122 by decide,
      show 2 * 3 ^ 4 = 162 by decide]
  rfl

private theorem s18SyrApplyBal_sum (mod3 inv2 ord2 mNext : Nat) (ps : List (Nat × Nat))
    (hps : ps.length ≤ 64) :
    s18TerSum (s18SyrApplyBal mod3 inv2 ord2 mNext ps) =
      (ps.map Prod.snd).sum * s18SyrStepSum 1 ord2 (2 ^ (ord2 - 1)) := by
  unfold s18SyrApplyBal
  dsimp only
  rw [s18TerSum_mergeLog mNext 6 _ (by
    intro t ht; simp only [List.mem_map] at ht
    rcases ht with ⟨p, _, rfl⟩
    exact s18TerDepth_stepChunked _ _ _ _ _ _ _ _)]
  rw [s18NatSumLog_eq_sum 6 _ (by
    simp only [List.length_map]; exact Nat.le_trans hps (by decide))]
  rw [List.map_map]
  simp only [Function.comp_def, s18TerSum_stepChunked]
  have hfac : (fun x : Nat × Nat => s18SyrStepSum x.2 ord2 (2 ^ (ord2 - 1))) =
      (fun x : Nat × Nat => x.2 * s18SyrStepSum 1 ord2 (2 ^ (ord2 - 1))) := by
    funext x; exact s18SyrStepSum_factor x.2 ord2 (2 ^ (ord2 - 1))
  rw [hfac]
  suffices h : ∀ qs : List (Nat × Nat),
      (qs.map (fun x => x.2 * s18SyrStepSum 1 ord2 (2 ^ (ord2 - 1)))).sum =
      (qs.map Prod.snd).sum * s18SyrStepSum 1 ord2 (2 ^ (ord2 - 1)) from h ps
  intro qs; induction qs with
  | nil => simp
  | cons q rest ih => simp [ih, Nat.add_mul]

private theorem s18SyrStepSum_pow2 : ∀ k : Nat,
    s18SyrStepSum 1 (k + 1) (2 ^ k) = 2 ^ (k + 1) - 1 := by
  intro k; induction k with
  | zero => decide
  | succ k ih =>
    rw [s18SyrStepSum, Nat.one_mul]
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by
      rw [Nat.pow_succ]; simp
    rw [hdiv, ih]
    have hpow : 1 ≤ 2 ^ (k + 1) := s18_pow2_pos (k + 1)
    have hpow2 : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by
      rw [Nat.pow_succ]; omega
    omega

private theorem syr_parseval_exact_5_sum :
    s18TerSum (syracuseHornerTree 5) = syracuseHornerDenom 5 := by
  rw [syracuseHornerTree_5_eq, s18SyrApplyBal_sum 243 122 162 5 s18Syr5Pairs
    (by rw [s18Syr5Pairs_sum_and_len.2.1]; decide)]
  rw [show (162 - 1 : Nat) = 161 by decide,
      show (162 : Nat) = 161 + 1 by decide,
      s18SyrStepSum_pow2, s18Syr5Pairs_sum_and_len.1]
  rfl

private def s18Interleave3 : List Nat → List Nat → List Nat → List Nat
  | a :: as, b :: bs, c :: cs => a :: b :: c :: s18Interleave3 as bs cs
  | _, _, _ => []

private def s18TerIdxList : Nat → S18TerTree → List Nat
  | 0, .leaf v => [v]
  | 0, _ => []
  | m + 1, .node c0 c1 c2 =>
    s18Interleave3 (s18TerIdxList m c0) (s18TerIdxList m c1) (s18TerIdxList m c2)
  | _ + 1, .leaf _ => []

private theorem s18Interleave3_props : ∀ (as bs cs : List Nat),
    as.length = bs.length → bs.length = cs.length →
    (s18Interleave3 as bs cs).length = 3 * as.length ∧
    (s18Interleave3 as bs cs).sum = as.sum + bs.sum + cs.sum ∧
    ((s18Interleave3 as bs cs).map (fun x => x * x)).sum =
      (as.map (fun x => x * x)).sum + (bs.map (fun x => x * x)).sum +
      (cs.map (fun x => x * x)).sum := by
  intro as
  induction as with
  | nil =>
    intro bs cs hab hbc
    cases bs with
    | cons _ _ => simp at hab
    | nil => cases cs with
      | cons _ _ => simp at hbc
      | nil => simp [s18Interleave3]
  | cons a as ih =>
    intro bs cs hab hbc
    cases bs with
    | nil => simp at hab
    | cons b bs => cases cs with
      | nil => simp at hbc
      | cons c cs =>
        simp only [List.length_cons] at hab hbc
        rcases ih bs cs (by omega) (by omega) with ⟨hlen, hsum, hsq⟩
        refine ⟨?_, ?_, ?_⟩
        · simp [s18Interleave3, hlen]; omega
        · simp [s18Interleave3, hsum]; omega
        · simp [s18Interleave3, hsq]; omega

private theorem s18Interleave3_get? : ∀ (as bs cs : List Nat) (r : Nat),
    as.length = bs.length → bs.length = cs.length →
    (s18Interleave3 as bs cs)[r]? =
      match r % 3 with
      | 0 => as[r / 3]?
      | 1 => bs[r / 3]?
      | _ => cs[r / 3]? := by
  intro as
  induction as with
  | nil =>
    intro bs cs r hab hbc
    cases bs with
    | cons _ _ => simp at hab
    | nil => cases cs with
      | cons _ _ => simp at hbc
      | nil => cases r % 3 with | zero => simp [s18Interleave3] | succ k => cases k <;> simp [s18Interleave3]
  | cons a as ih =>
    intro bs cs r hab hbc
    cases bs with
    | nil => simp at hab
    | cons b bs => cases cs with
      | nil => simp at hbc
      | cons c cs =>
        simp only [List.length_cons] at hab hbc
        match r with
        | 0 => simp [s18Interleave3]
        | 1 => simp [s18Interleave3]
        | 2 => simp [s18Interleave3]
        | r' + 3 =>
          have hm : (r' + 3) % 3 = r' % 3 := by omega
          have hd : (r' + 3) / 3 = r' / 3 + 1 := by omega
          simp only [s18Interleave3, List.getElem?_cons_succ]
          rw [ih bs cs r' (by omega) (by omega), hm, hd]
          cases r' % 3 with
          | zero => simp
          | succ k => cases k <;> simp

private theorem s18_range_get? : ∀ (n r : Nat),
    (List.range n)[r]? = if r < n then some r else none := by
  intro n; induction n with
  | zero => intro r; simp
  | succ n ih =>
    intro r
    rw [List.range_succ]
    by_cases hr : r < n
    · have hr' : r < n + 1 := by omega
      have hlen : r < (List.range n).length := by rw [List.length_range]; exact hr
      rw [List.getElem?_append_left hlen, ih r]
      simp [hr, hr']
    · have hlen : (List.range n).length ≤ r := by
        rw [List.length_range]
        exact Nat.le_of_not_lt hr
      rw [List.getElem?_append_right hlen, List.length_range]
      by_cases heq : r = n
      · subst heq; simp
      · have hn1 : ¬ r < n + 1 := by omega
        have hpos : r - n ≥ 1 := by omega
        simp [hn1, hpos]

private theorem s18TerIdxList_props (m : Nat) : ∀ (t : S18TerTree),
    s18TerDepth m t →
    (s18TerIdxList m t).length = 3 ^ m ∧
    (s18TerIdxList m t).sum = s18TerSum t ∧
    ((s18TerIdxList m t).map (fun x => x * x)).sum = s18TerSumSq t ∧
    s18TerIdxList m t = (List.range (3 ^ m)).map (s18TerGet m t) := by
  induction m with
  | zero =>
    intro t ht; cases t with
    | leaf v =>
      have hr1 : List.range 1 = [0] := rfl
      simp [s18TerIdxList, s18TerSum, s18TerSumSq, s18TerGet, hr1]
    | node _ _ _ => cases ht
  | succ m ih =>
    intro t ht; cases t with
    | leaf _ => cases ht
    | node c0 c1 c2 =>
      rcases ht with ⟨h0, h1, h2⟩
      rcases ih c0 h0 with ⟨l0, s0, q0, g0⟩
      rcases ih c1 h1 with ⟨l1, s1, q1, g1⟩
      rcases ih c2 h2 with ⟨l2, s2, q2, g2⟩
      have hip := s18Interleave3_props (s18TerIdxList m c0) (s18TerIdxList m c1)
        (s18TerIdxList m c2) (by rw [l0, l1]) (by rw [l1, l2])
      rcases hip with ⟨hl, hs, hq⟩
      have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [s18TerIdxList, hl, l0, hpow]
      · simp only [s18TerIdxList, s18TerSum, hs, s0, s1, s2]
      · simp only [s18TerIdxList, s18TerSumSq, hq, q0, q1, q2]
      · apply List.ext_getElem?
        intro r
        simp only [s18TerIdxList]
        rw [s18Interleave3_get? _ _ _ r (by rw [l0, l1]) (by rw [l1, l2])]
        rw [g0, g1, g2]
        simp only [List.getElem?_map, s18_range_get?]
        by_cases hr : r < 3 ^ (m + 1)
        · have hr3 : r / 3 < 3 ^ m := by omega
          have hsome : ∀ {α β : Type} (f : α → β) (x : α), Option.map f (some x) = some (f x) :=
            fun _ _ => rfl
          simp only [hr, hr3, ↓reduceIte]
          rw [hsome, hsome, hsome, hsome]
          cases hm3 : r % 3 with
          | zero => dsimp only [s18TerGet]; rw [hm3]
          | succ k => cases k with
            | zero => dsimp only [s18TerGet]; rw [hm3]
            | succ _ => dsimp only [s18TerGet]; rw [hm3]; rfl
        · have hr3 : ¬ r / 3 < 3 ^ m := by omega
          simp only [hr, hr3, ↓reduceIte]
          have hnone : ∀ {α β : Type} (f : α → β), Option.map f none = none := fun _ => rfl
          rw [hnone, hnone, hnone, hnone]
          cases hm3 : r % 3 with
          | zero => rfl
          | succ k => cases k with | zero => rfl | succ _ => rfl

private def s18OrbHit (mod3 inv2 r : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, cur, pw =>
    let nxt := (cur * inv2) % mod3
    (if nxt = r then pw else 0) + s18OrbHit mod3 inv2 r k nxt (pw / 2)

private theorem s18TerGet_stepOrbit (mod3 inv2 mNext w r : Nat)
    (hmod : mod3 = 3 ^ mNext) (hr : r < 3 ^ mNext) :
    ∀ k cur pw acc,
      s18TerDepth mNext acc →
      s18TerGet mNext (s18SyrStepOrbit mod3 inv2 mNext w k cur pw acc) r =
        s18TerGet mNext acc r + w * s18OrbHit mod3 inv2 r k cur pw := by
  intro k; induction k with
  | zero => intro _ _ _ _; simp [s18SyrStepOrbit, s18OrbHit]
  | succ k ih =>
    intro cur pw acc hacc
    have hlt : (cur * inv2) % mod3 < 3 ^ mNext := by
      rw [← hmod]; exact Nat.mod_lt _ (by rw [hmod]; exact s18_pow3_pos mNext)
    simp only [s18SyrStepOrbit, s18OrbHit]
    rw [ih _ _ _ (s18TerDepth_add mNext acc _ _ hacc), s18TerGet_add mNext acc _ _ r hacc hlt hr]
    split <;> simp [Nat.mul_add] <;> omega

private theorem s18OrbHit_add (mod3 inv2 r : Nat) : ∀ k1 k2 cur pw,
    s18OrbHit mod3 inv2 r (k1 + k2) cur pw =
      s18OrbHit mod3 inv2 r k1 cur pw +
        s18OrbHit mod3 inv2 r k2 (s18SyrAdvance mod3 inv2 k1 cur pw).1
          (s18SyrAdvance mod3 inv2 k1 cur pw).2 := by
  intro k1; induction k1 with
  | zero => intro k2 cur pw; simp [s18OrbHit, s18SyrAdvance]
  | succ k1 ih =>
    intro k2 cur pw
    have hsplit : k1 + 1 + k2 = (k1 + k2) + 1 := by omega
    rw [hsplit]
    simp only [s18OrbHit, s18SyrAdvance]
    rw [ih k2 ((cur * inv2) % mod3) (pw / 2), Nat.add_assoc]

private theorem s18TerGet_stepChunked (mod3 inv2 mNext w r : Nat)
    (hmod : mod3 = 3 ^ mNext) (hr : r < 3 ^ mNext) :
    ∀ d k cur pw,
      s18TerGet mNext (s18SyrStepChunked mod3 inv2 mNext w d k cur pw) r =
        w * s18OrbHit mod3 inv2 r k cur pw := by
  intro d; induction d with
  | zero =>
    intro k cur pw
    simp only [s18SyrStepChunked]
    rw [s18TerGet_stepOrbit _ _ _ _ r hmod hr _ _ _ _ (s18TerDepth_zero _),
      s18TerGet_zero, Nat.zero_add]
  | succ d ih =>
    intro k cur pw
    simp only [s18SyrStepChunked]
    split
    · rw [s18TerGet_stepOrbit _ _ _ _ r hmod hr _ _ _ _ (s18TerDepth_zero _),
        s18TerGet_zero, Nat.zero_add]
    · rename_i hnot
      have hk : k / 2 + (k - k / 2) = k := by omega
      rw [s18TerGet_mergeAdd mNext _ _ r (s18TerDepth_stepChunked _ _ _ _ _ _ _ _)
        (s18TerDepth_stepChunked _ _ _ _ _ _ _ _), ih, ih]
      rw [← Nat.mul_add, ← s18OrbHit_add, hk]

private theorem s18TerGet_mergePairStep (m r : Nat) : ∀ ts : List S18TerTree,
    (∀ t ∈ ts, s18TerDepth m t) →
    (s18TerMergePairStep m ts).map (fun t => s18TerGet m t r) =
      s18NatPairAddStep (ts.map (fun t => s18TerGet m t r)) := by
  intro ts hts
  match ts with
  | [] => rfl
  | [_] => rfl
  | t1 :: t2 :: rest =>
    simp only [s18TerMergePairStep, List.map_cons, s18NatPairAddStep]
    rw [s18TerGet_mergeAdd m t1 t2 r (hts t1 (by simp)) (hts t2 (by simp)),
      s18TerGet_mergePairStep m r rest (fun x hx => hts x (by simp [hx]))]

private theorem s18TerGet_mergeLog (m r : Nat) : ∀ (d : Nat) (ts : List S18TerTree),
    (∀ t ∈ ts, s18TerDepth m t) →
    s18TerGet m (s18TerMergeLog m d ts) r = s18NatSumLog d (ts.map (fun t => s18TerGet m t r)) := by
  intro d; induction d with
  | zero =>
    intro ts _
    cases ts with
    | nil => exact s18TerGet_zero m r
    | cons _ _ => rfl
  | succ d ih =>
    intro ts hts
    simp only [s18TerMergeLog, s18NatSumLog]
    rw [ih _ (s18TerDepth_mergePairStep m ts hts), s18TerGet_mergePairStep m r ts hts]

private def s18Pow2Mod243 (t : Nat) : Nat := (2 ^ t) % 243

private def s18LogStep (m powStep target t0 : Nat) : Nat :=
  if (2 ^ t0) % m == target then t0
  else if (2 ^ (t0 + powStep)) % m == target then t0 + powStep
  else t0 + 2 * powStep

private def s18Log2Mod243 (r : Nat) : Nat :=
  let t1 := if r % 3 == 1 then 0 else 1
  let t2 := s18LogStep 9 2 (r % 9) t1
  let t3 := s18LogStep 27 6 (r % 27) t2
  let t4 := s18LogStep 81 18 (r % 81) t3
  s18LogStep 243 54 r t4

private theorem s18_mod243_step_a :
    ∀ t : Fin 81, ((s18Pow2Mod243 t.val) * 122) % 243 = s18Pow2Mod243 ((t.val + 161) % 162) ∧
      ((s18Pow2Mod243 (t.val + 81)) * 122) % 243 = s18Pow2Mod243 ((t.val + 81 + 161) % 162) := by
  decide

private theorem s18_mod243_log_a :
    ∀ t : Fin 81, s18Log2Mod243 (s18Pow2Mod243 t.val) = t.val ∧
      s18Log2Mod243 (s18Pow2Mod243 (t.val + 81)) = t.val + 81 := by
  decide

private theorem s18_mod243_inv_a :
    ∀ r : Fin 81,
      (r.val % 3 ≠ 0 → s18Pow2Mod243 (s18Log2Mod243 r.val) = r.val ∧ s18Log2Mod243 r.val < 162) ∧
      ((r.val + 81) % 3 ≠ 0 → s18Pow2Mod243 (s18Log2Mod243 (r.val + 81)) = r.val + 81 ∧ s18Log2Mod243 (r.val + 81) < 162) ∧
      ((r.val + 162) % 3 ≠ 0 → s18Pow2Mod243 (s18Log2Mod243 (r.val + 162)) = r.val + 162 ∧ s18Log2Mod243 (r.val + 162) < 162) := by
  decide

private theorem s18_mod243_nz_a :
    ∀ t : Fin 81,
      (s18Pow2Mod243 t.val % 3 ≠ 0 ∧ s18Pow2Mod243 t.val < 243) ∧
      (s18Pow2Mod243 (t.val + 81) % 3 ≠ 0 ∧ s18Pow2Mod243 (t.val + 81) < 243) := by
  decide

private theorem s18_mod243_step (t : Nat) (ht : t < 162) :
    ((s18Pow2Mod243 t) * 122) % 243 = s18Pow2Mod243 ((t + 161) % 162) := by
  by_cases h : t < 81
  · exact (s18_mod243_step_a ⟨t, h⟩).1
  · have h' : t - 81 < 81 := by omega
    have := (s18_mod243_step_a ⟨t - 81, h'⟩).2
    have heq : t - 81 + 81 = t := by omega
    rwa [heq] at this

private theorem s18_mod243_log (t : Nat) (ht : t < 162) :
    s18Log2Mod243 (s18Pow2Mod243 t) = t := by
  by_cases h : t < 81
  · exact (s18_mod243_log_a ⟨t, h⟩).1
  · have h' : t - 81 < 81 := by omega
    have := (s18_mod243_log_a ⟨t - 81, h'⟩).2
    have heq : t - 81 + 81 = t := by omega
    rwa [heq] at this

private theorem s18_mod243_inv (r : Nat) (hr : r < 243) (hr3 : r % 3 ≠ 0) :
    s18Pow2Mod243 (s18Log2Mod243 r) = r ∧ s18Log2Mod243 r < 162 := by
  by_cases h1 : r < 81
  · exact (s18_mod243_inv_a ⟨r, h1⟩).1 hr3
  · by_cases h2 : r < 162
    · have h' : r - 81 < 81 := by omega
      have heq : r - 81 + 81 = r := by omega
      have hr3' : (r - 81 + 81) % 3 ≠ 0 := by rwa [heq]
      have := (s18_mod243_inv_a ⟨r - 81, h'⟩).2.1 hr3'
      rwa [heq] at this
    · have h' : r - 162 < 81 := by omega
      have heq : r - 162 + 162 = r := by omega
      have hr3' : (r - 162 + 162) % 3 ≠ 0 := by rwa [heq]
      have := (s18_mod243_inv_a ⟨r - 162, h'⟩).2.2 hr3'
      rwa [heq] at this

private theorem s18_mod243_nz (t : Nat) (ht : t < 162) :
    s18Pow2Mod243 t % 3 ≠ 0 ∧ s18Pow2Mod243 t < 243 := by
  by_cases h : t < 81
  · exact (s18_mod243_nz_a ⟨t, h⟩).1
  · have h' : t - 81 < 81 := by omega
    have := (s18_mod243_nz_a ⟨t - 81, h'⟩).2
    have heq : t - 81 + 81 = t := by omega
    rwa [heq] at this

private theorem s18OrbHit_mod243 (t : Nat) (ht : t < 162) :
    ∀ k a : Nat, k ≤ 162 → a < 162 →
      s18OrbHit 243 122 (s18Pow2Mod243 t) k (s18Pow2Mod243 a) (2 ^ (k - 1)) =
        let e := (t + k + 162 - a) % 162
        if e < k then 2 ^ e else 0 := by
  intro k; induction k with
  | zero => intro a _ _; simp [s18OrbHit]
  | succ k ih =>
    intro a hk ha
    simp only [s18OrbHit]
    have hstep := s18_mod243_step a ha
    rw [hstep]
    have ha' : ((a + 161) % 162) < 162 := Nat.mod_lt _ (by decide)
    have hmod_e : (t + k + 162 - (a + 161) % 162) % 162 = (t + (k + 1) + 162 - a) % 162 := by
      omega
    have hinj : s18Pow2Mod243 ((a + 161) % 162) = s18Pow2Mod243 t ↔
        (t + (k + 1) + 162 - a) % 162 = k := by
      constructor
      · intro heq
        have hl1 := s18_mod243_log ((a + 161) % 162) ha'
        have hl2 := s18_mod243_log t ht
        have ht_eq : (a + 161) % 162 = t := by rw [← hl1, ← hl2, heq]
        omega
      · intro heq
        have ht_eq : (a + 161) % 162 = t := by omega
        rw [ht_eq]
    cases k with
    | zero =>
      simp only [Nat.zero_add, Nat.sub_self, Nat.pow_zero, Nat.zero_div, s18OrbHit, Nat.add_zero]
      by_cases hnow : (t + 1 + 162 - a) % 162 = 0
      · have hm : s18Pow2Mod243 ((a + 161) % 162) = s18Pow2Mod243 t := hinj.mpr hnow
        simp [hm, hnow]
      · have hno : s18Pow2Mod243 ((a + 161) % 162) ≠ s18Pow2Mod243 t := fun h => hnow (hinj.mp h)
        have hnotlt : ¬ (t + 1 + 162 - a) % 162 < 1 := by omega
        simp [hno, hnotlt]
    | succ k' =>
      have hpow_half : 2 ^ (k' + 1 + 1 - 1) / 2 = 2 ^ (k' + 1 - 1) := by
        change 2 ^ (k' + 1) / 2 = 2 ^ k'
        rw [Nat.pow_succ]
        simp
      have hpow_top : 2 ^ (k' + 1 + 1 - 1) = 2 ^ (k' + 1) := rfl
      rw [hpow_half, ih ((a + 161) % 162) (by omega) ha', hmod_e]
      change (if s18Pow2Mod243 ((a + 161) % 162) = s18Pow2Mod243 t then 2 ^ (k' + 1) else 0) +
          (if (t + (k' + 1 + 1) + 162 - a) % 162 < k' + 1
           then 2 ^ ((t + (k' + 1 + 1) + 162 - a) % 162) else 0) =
        if (t + (k' + 1 + 1) + 162 - a) % 162 < k' + 1 + 1
        then 2 ^ ((t + (k' + 1 + 1) + 162 - a) % 162) else 0
      by_cases hnow : (t + (k' + 1 + 1) + 162 - a) % 162 = k' + 1
      · have hmatch := hinj.mpr hnow
        simp [hmatch, hnow]
      · have hno : s18Pow2Mod243 ((a + 161) % 162) ≠ s18Pow2Mod243 t := fun h => hnow (hinj.mp h)
        simp only [hno, ↓reduceIte, Nat.zero_add]
        by_cases hlt : (t + (k' + 1 + 1) + 162 - a) % 162 < k' + 1
        · have hlt1 : (t + (k' + 1 + 1) + 162 - a) % 162 < k' + 1 + 1 := by omega
          simp [hlt, hlt1]
        · have hlt1 : ¬ (t + (k' + 1 + 1) + 162 - a) % 162 < k' + 1 + 1 := by omega
          simp [hlt, hlt1]

private theorem s18OrbHit_not_div3 (r : Nat) (hr : r % 3 = 0) :
    ∀ k cur pw, cur % 3 ≠ 0 → s18OrbHit 243 122 r k cur pw = 0 := by
  intro k; induction k with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro cur pw hcur
    have hnxt_ne : ((cur * 122) % 243) % 3 ≠ 0 := by omega
    have hne : (cur * 122) % 243 ≠ r := by omega
    simp only [s18OrbHit, hne, ↓reduceIte, Nat.zero_add]
    exact ih _ _ hnxt_ne

private def s18ConvF (B : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (u, wu) :: rest => wu * B ^ (s18Log2Mod243 ((3 * u + 1) % 243)) + s18ConvF B rest

private def s18GeomSum (x : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => 1 + x * s18GeomSum x n

private def s18GeomSumBal (x : Nat) : Nat → Nat → Nat
  | 0, n => s18GeomSum x n
  | d + 1, n =>
    if n ≤ 4 then s18GeomSum x n
    else
      let n1 := n / 2
      let n2 := n - n1
      s18GeomSumBal x d n1 + x ^ n1 * s18GeomSumBal x d n2

private def s18ConvH (B : Nat) : Nat :=
  s18GeomSumBal (2 * B) 6 162

private def s18ConvQ (B : Nat) : Nat :=
  let p := s18ConvF B s18Syr5Pairs * s18ConvH B
  let B162 := B ^ 162
  p % B162 + p / B162

private def s18NatOfDigits (B : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + B * s18NatOfDigits B xs

private def s18PackedSeqStats (B : Nat) : Nat → Nat → Nat × Nat
  | 0, _ => (0, 0)
  | n + 1, x =>
    let d := x % B
    let rest := s18PackedSeqStats B n (x / B)
    (d + rest.1, d * d + rest.2)

private def s18PackedSeqStatsChunk (B : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, n, x => s18PackedSeqStats B n x
  | d + 1, n, x =>
    if n ≤ 16 then s18PackedSeqStats B n x
    else
      let n1 := n / 2
      let n2 := n - n1
      let base := B ^ n1
      let s1 := s18PackedSeqStatsChunk B d n1 (x % base)
      let s2 := s18PackedSeqStatsChunk B d n2 (x / base)
      (s1.1 + s2.1, s1.2 + s2.2)

private theorem s18PackedSeqStats_add (B : Nat) (hB : 0 < B) : ∀ n1 n2 x : Nat,
    s18PackedSeqStats B (n1 + n2) x =
      let s1 := s18PackedSeqStats B n1 (x % B ^ n1)
      let s2 := s18PackedSeqStats B n2 (x / B ^ n1)
      (s1.1 + s2.1, s1.2 + s2.2) := by
  intro n1; induction n1 with
  | zero => intro n2 x; simp [s18PackedSeqStats]
  | succ n1 ih =>
    intro n2 x
    have hsplit : n1 + 1 + n2 = (n1 + n2) + 1 := by omega
    rw [hsplit]
    have hpow : B ^ (n1 + 1) = B * B ^ n1 := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpow' : B ^ (n1 + 1) = B ^ n1 * B := Nat.pow_succ B n1
    have hmod_step : (x % B ^ (n1 + 1)) % B = x % B := by
      rw [hpow]; exact Nat.mod_mul_right_mod x B (B ^ n1)
    have hdiv_mod : (x % B ^ (n1 + 1)) / B = (x / B) % B ^ n1 := by
      have hBn1 : 0 < B ^ n1 := Nat.pow_pos hB
      have hdecomp : x = (x / B / B ^ n1) * (B ^ n1 * B) + ((x / B % B ^ n1) * B + x % B) := by
        have h1 := Nat.div_add_mod x B
        have h2 := Nat.div_add_mod (x / B) (B ^ n1)
        have hm1 : B * (B ^ n1 * (x / B / B ^ n1) + x / B % B ^ n1) + x % B = x := by
          rw [h2]; exact h1
        conv => lhs; rw [← hm1]
        simp only [Nat.mul_add]; ac_rfl
      have hrem_lt : (x / B % B ^ n1) * B + x % B < B ^ n1 * B := by
        have hm := Nat.mod_lt (x / B) hBn1
        have hx := Nat.mod_lt x hB
        have hstep1 : (x / B % B ^ n1 + 1) * B ≤ B ^ n1 * B := Nat.mul_le_mul_right B hm
        rw [Nat.add_mul, Nat.one_mul] at hstep1
        omega
      have h1_eq : ((x / B / B ^ n1) * (B ^ n1 * B) + ((x / B % B ^ n1) * B + x % B)) % (B ^ n1 * B) =
          (x / B % B ^ n1) * B + x % B := by
        rw [Nat.add_comm ((x / B / B ^ n1) * (B ^ n1 * B)),
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
      rw [← hdecomp] at h1_eq
      rw [hpow', h1_eq, Nat.mul_comm (x / B % B ^ n1) B, Nat.mul_add_div hB,
        Nat.div_eq_of_lt (Nat.mod_lt x hB), Nat.add_zero]
    have hdiv_div : (x / B) / B ^ n1 = x / B ^ (n1 + 1) := by
      rw [hpow, Nat.div_div_eq_div_mul]
    simp only [s18PackedSeqStats, hmod_step, hdiv_mod, ih n2 (x / B), hdiv_div]
    simp only [Nat.add_assoc]

private theorem s18PackedSeqStatsChunk_eq (B : Nat) (hB : 0 < B) : ∀ d n x : Nat,
    s18PackedSeqStatsChunk B d n x = s18PackedSeqStats B n x := by
  intro d; induction d with
  | zero => intro n x; rfl
  | succ d ih =>
    intro n x
    simp only [s18PackedSeqStatsChunk]
    split
    · rfl
    · have hk : n / 2 + (n - n / 2) = n := by omega
      rw [ih, ih, ← s18PackedSeqStats_add B hB, hk]

private theorem s18_list_sum_append : ∀ xs ys : List Nat,
    (xs ++ ys).sum = xs.sum + ys.sum := by
  intro xs; induction xs with
  | nil => intro ys; simp
  | cons x xs ih => intro ys; simp only [List.cons_append, List.sum_cons, ih]; omega

private theorem s18NatOfDigits_range_lt (B : Nat) : ∀ xs : List Nat,
    (∀ x ∈ xs, x < B) → s18NatOfDigits B xs < B ^ xs.length := by
  intro xs; induction xs with
  | nil => intro _; simp [s18NatOfDigits]
  | cons x xs ih =>
    intro hlt
    have hx : x < B := hlt x (List.mem_cons_self _ _)
    have hxs := ih (fun y hy => hlt y (List.mem_cons_of_mem _ hy))
    have hpow : B ^ (xs.length + 1) = B * B ^ xs.length := by rw [Nat.pow_succ, Nat.mul_comm]
    simp only [s18NatOfDigits, List.length_cons, hpow]
    have h1 : B * s18NatOfDigits B xs + B ≤ B * B ^ xs.length := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left B hxs
    omega

private theorem s18NatOfDigits_add_lists (B : Nat) : ∀ (xs ys : List Nat),
    xs.length = ys.length →
    s18NatOfDigits B xs + s18NatOfDigits B ys =
      s18NatOfDigits B (List.zipWith (· + ·) xs ys) := by
  intro xs; induction xs with
  | nil => intro ys h; cases ys <;> simp [s18NatOfDigits] at *
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons] at h
      simp only [s18NatOfDigits, List.zipWith_cons_cons]
      rw [← ih ys (by omega), Nat.mul_add]
      omega

private theorem s18PackedSeqStats_natOfDigits (B : Nat) (hB : 0 < B) : ∀ xs : List Nat,
    (∀ x ∈ xs, x < B) →
    s18PackedSeqStats B xs.length (s18NatOfDigits B xs) =
      (xs.sum, (xs.map (fun x => x * x)).sum) := by
  intro xs; induction xs with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro hlt
    have hx : x < B := hlt x (List.mem_cons_self _ _)
    have hxs := ih (fun y hy => hlt y (List.mem_cons_of_mem _ hy))
    have hmod : (x + B * s18NatOfDigits B xs) % B = x := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    have hdiv : (x + B * s18NatOfDigits B xs) / B = s18NatOfDigits B xs := by
      rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hx, Nat.zero_add]
    simp only [List.length_cons, s18NatOfDigits, s18PackedSeqStats, hmod, hdiv, hxs,
      List.sum_cons, List.map_cons]

private theorem s18NatOfDigits_append (B : Nat) : ∀ (xs ys : List Nat),
    s18NatOfDigits B (xs ++ ys) =
      s18NatOfDigits B xs + B ^ xs.length * s18NatOfDigits B ys := by
  intro xs; induction xs with
  | nil => intro ys; simp [s18NatOfDigits]
  | cons x xs ih =>
    intro ys
    change x + B * s18NatOfDigits B (xs ++ ys) =
      x + B * s18NatOfDigits B xs + B ^ (xs.length + 1) * s18NatOfDigits B ys
    rw [ih ys, Nat.mul_add, Nat.pow_succ]
    have hass : B * (B ^ xs.length * s18NatOfDigits B ys) =
        B ^ xs.length * B * s18NatOfDigits B ys := by ac_rfl
    rw [hass]
    omega

private theorem s18NatOfDigits_range (B : Nat) : ∀ (f : Nat → Nat) (k : Nat),
    s18NatOfDigits B ((List.range k).map f) =
      ((List.range k).map (fun i => f i * B ^ i)).sum := by
  intro f k; induction k with
  | zero => simp [s18NatOfDigits]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.map_cons, List.map_nil,
      s18NatOfDigits_append, List.length_map, List.length_range, ih, s18_list_sum_append]
    simp only [s18NatOfDigits, Nat.mul_zero, Nat.add_zero, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    rw [Nat.mul_comm]

private theorem s18GeomSum_add (x : Nat) : ∀ n1 n2 : Nat,
    s18GeomSum x (n1 + n2) = s18GeomSum x n1 + x ^ n1 * s18GeomSum x n2 := by
  intro n1; induction n1 with
  | zero => intro n2; simp [s18GeomSum]
  | succ n1 ih =>
    intro n2
    have hsplit : n1 + 1 + n2 = (n1 + n2) + 1 := by omega
    rw [hsplit]
    simp only [s18GeomSum, ih n2, Nat.pow_succ, Nat.mul_add]
    have hass : x * (x ^ n1 * s18GeomSum x n2) = x ^ n1 * x * s18GeomSum x n2 := by ac_rfl
    rw [hass]
    omega

private theorem s18GeomSumBal_eq (x : Nat) : ∀ d n : Nat,
    s18GeomSumBal x d n = s18GeomSum x n := by
  intro d; induction d with
  | zero => intro n; rfl
  | succ d ih =>
    intro n
    simp only [s18GeomSumBal]
    split
    · rfl
    · have hk : n / 2 + (n - n / 2) = n := by omega
      rw [ih, ih, ← s18GeomSum_add, hk]

private theorem s18_sum_range_succ' (f : Nat → Nat) : ∀ n : Nat,
    ((List.range (n + 1)).map f).sum = f 0 + ((List.range n).map (fun e => f (e + 1))).sum := by
  intro n; induction n with
  | zero =>
    have hr1 : List.range 1 = [0] := rfl
    simp [hr1]
  | succ n ih =>
    have hrn1 : List.range (n + 1 + 1) = List.range (n + 1) ++ [n + 1] := List.range_succ (n + 1)
    have hrn : List.range (n + 1) = List.range n ++ [n] := List.range_succ n
    rw [hrn1, List.map_append, s18_list_sum_append, ih]
    conv => rhs; rhs; rw [hrn, List.map_append, s18_list_sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

private theorem s18GeomSum_eq_range (x : Nat) : ∀ n : Nat,
    s18GeomSum x n = ((List.range n).map (fun e => x ^ e)).sum := by
  intro n; induction n with
  | zero => simp [s18GeomSum]
  | succ n ih =>
    have hmul_sum : ∀ (c : Nat) (xs : List Nat),
        c * xs.sum = (xs.map (fun y => c * y)).sum := by
      intro c xs; induction xs with
      | nil => simp
      | cons y ys ihy => simp [ihy, Nat.mul_add]
    have hrange_split : ((List.range (n + 1)).map (fun e => x ^ e)).sum =
        1 + x * ((List.range n).map (fun e => x ^ e)).sum := by
      rw [s18_sum_range_succ', Nat.pow_zero, hmul_sum, List.map_map]
      congr 1
      exact congrArg List.sum (List.map_congr_left (fun e _ => by
        simp only [Function.comp_def, Nat.pow_succ]; rw [Nat.mul_comm]))
    rw [s18GeomSum, ih, ← hrange_split]

private theorem s18_sum_map_range_add (f : Nat → Nat) : ∀ p q : Nat,
    ((List.range (p + q)).map f).sum =
      ((List.range p).map f).sum + ((List.range q).map (fun j => f (p + j))).sum := by
  intro p q; induction q with
  | zero => simp
  | succ q ih =>
    have h1 : p + (q + 1) = (p + q) + 1 := by omega
    rw [h1, List.range_succ, List.map_append, s18_list_sum_append, ih,
      List.range_succ, List.map_append, s18_list_sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

private def s18ConvLo (ps : List (Nat × Nat)) (t : Nat) : Nat :=
  (ps.map (fun (u, wu) =>
    let a := s18Log2Mod243 ((3 * u + 1) % 243)
    if a ≤ t then wu * 2 ^ (t - a) else 0)).sum

private def s18ConvHi (ps : List (Nat × Nat)) (t : Nat) : Nat :=
  (ps.map (fun (u, wu) =>
    let a := s18Log2Mod243 ((3 * u + 1) % 243)
    if t < a then wu * 2 ^ (t + 162 - a) else 0)).sum

private def s18ConvW (ps : List (Nat × Nat)) (t : Nat) : Nat :=
  (ps.map (fun (u, wu) =>
    let a := s18Log2Mod243 ((3 * u + 1) % 243)
    wu * 2 ^ ((t + 162 - a) % 162))).sum

private theorem s18_mul_sum_map (c : Nat) (xs : List Nat) (g : Nat → Nat) :
    c * (xs.map g).sum = (xs.map (fun x => c * g x)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add]

private theorem s18_conv_single_term (B a : Nat) (ha : a < 162) :
    B ^ a * ((List.range 162).map (fun e => (2 * B) ^ e)).sum =
      ((List.range 162).map (fun t => (if a ≤ t then 2 ^ (t - a) else 0) * B ^ t)).sum +
      B ^ 162 * ((List.range 162).map (fun t => (if t < a then 2 ^ (t + 162 - a) else 0) * B ^ t)).sum := by
  have h162a : a + (162 - a) = 162 := by omega
  have h162b : (162 - a) + a = 162 := by omega
  have hL : ((List.range 162).map (fun t => (if a ≤ t then 2 ^ (t - a) else 0) * B ^ t)).sum =
      ((List.range (162 - a)).map (fun e => 2 ^ e * B ^ (a + e))).sum := by
    have hsp := s18_sum_map_range_add (fun t => (if a ≤ t then 2 ^ (t - a) else 0) * B ^ t) a (162 - a)
    rw [h162a] at hsp; rw [hsp]
    have hz : ((List.range a).map (fun t => (if a ≤ t then 2 ^ (t - a) else 0) * B ^ t)).sum = 0 := by
      suffices h : ∀ k ≤ a, ((List.range k).map (fun t => (if a ≤ t then 2 ^ (t - a) else 0) * B ^ t)).sum = 0 by
        exact h a (Nat.le_refl _)
      intro k hk; induction k with
      | zero => simp
      | succ k ihk =>
        rw [List.range_succ, List.map_append, s18_list_sum_append, ihk (by omega)]
        have hnot : ¬ a ≤ k := by omega
        simp [hnot]
    rw [hz, Nat.zero_add]
    exact congrArg List.sum (List.map_congr_left (fun e _ => by
      have hge : a ≤ a + e := by omega
      simp only [hge, ↓reduceIte, Nat.add_sub_cancel_left]))
  have hR : B ^ 162 * ((List.range 162).map (fun t => (if t < a then 2 ^ (t + 162 - a) else 0) * B ^ t)).sum =
      ((List.range a).map (fun t => (2 * B) ^ ((162 - a) + t) * B ^ a)).sum := by
    have hsp := s18_sum_map_range_add (fun t => (if t < a then 2 ^ (t + 162 - a) else 0) * B ^ t) a (162 - a)
    rw [h162a] at hsp; rw [hsp]
    have hz : ((List.range (162 - a)).map (fun j =>
        (if a + j < a then 2 ^ (a + j + 162 - a) else 0) * B ^ (a + j))).sum = 0 := by
      suffices h : ∀ k, ((List.range k).map (fun j =>
          (if a + j < a then 2 ^ (a + j + 162 - a) else 0) * B ^ (a + j))).sum = 0 by exact h _
      intro k; induction k with
      | zero => simp
      | succ k ihk =>
        rw [List.range_succ, List.map_append, s18_list_sum_append, ihk]
        have hnot : ¬ a + k < a := by omega
        simp [hnot]
    rw [hz, Nat.add_zero, s18_mul_sum_map]
    exact congrArg List.sum (List.map_congr_left (fun t ht => by
      rw [List.mem_range] at ht
      simp only [ht, ↓reduceIte, Nat.mul_pow]
      have hexp1 : t + 162 - a = 162 - a + t := by omega
      have hexp2 : 162 + t = (162 - a + t) + a := by omega
      rw [hexp1]
      have hB_eq : B ^ 162 * (2 ^ (162 - a + t) * B ^ t) =
          2 ^ (162 - a + t) * B ^ (162 + t) := by
        rw [Nat.pow_add B 162 t]; ac_rfl
      rw [hB_eq, hexp2, Nat.pow_add B (162 - a + t) a]
      ac_rfl))
  rw [hL, hR]
  have hsp_e := s18_sum_map_range_add (fun e => (2 * B) ^ e) (162 - a) a
  rw [h162b] at hsp_e
  rw [hsp_e, Nat.mul_add, s18_mul_sum_map, s18_mul_sum_map]
  have hadd : ∀ a b c d : Nat, a = c → b = d → a + b = c + d := fun _ _ _ _ h1 h2 => by rw [h1, h2]
  refine hadd _ _ _ _ ?_ ?_
  · exact congrArg List.sum (List.map_congr_left (fun e _ => by
      rw [Nat.mul_pow, Nat.pow_add B a e]; ac_rfl))
  · exact congrArg List.sum (List.map_congr_left (fun t _ => by ac_rfl))

private theorem s18_conv_mul_split (B : Nat) : ∀ ps : List (Nat × Nat),
    (∀ p ∈ ps, s18Log2Mod243 ((3 * p.1 + 1) % 243) < 162) →
    s18ConvF B ps * s18ConvH B =
      s18NatOfDigits B ((List.range 162).map (s18ConvLo ps)) +
        B ^ 162 * s18NatOfDigits B ((List.range 162).map (s18ConvHi ps)) := by
  intro ps; induction ps with
  | nil =>
    intro _
    simp only [s18ConvF, Nat.zero_mul]
    have hlo : s18NatOfDigits B ((List.range 162).map (s18ConvLo [])) = 0 := by
      rw [s18NatOfDigits_range]
      suffices h : ∀ k, ((List.range k).map (fun i => s18ConvLo [] i * B ^ i)).sum = 0 by exact h _
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [List.range_succ, List.map_append, s18_list_sum_append, ih]; simp [s18ConvLo]
    have hhi : s18NatOfDigits B ((List.range 162).map (s18ConvHi [])) = 0 := by
      rw [s18NatOfDigits_range]
      suffices h : ∀ k, ((List.range k).map (fun i => s18ConvHi [] i * B ^ i)).sum = 0 by exact h _
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [List.range_succ, List.map_append, s18_list_sum_append, ih]; simp [s18ConvHi]
    rw [hlo, hhi]; simp
  | cons p rest ih =>
    intro hlt
    have hp := hlt p (List.mem_cons_self _ _)
    have hrest := ih (fun q hq => hlt q (List.mem_cons_of_mem _ hq))
    rcases p with ⟨u, wu⟩
    simp only [s18ConvF, Nat.add_mul, hrest]
    have hH : s18ConvH B = ((List.range 162).map (fun e => (2 * B) ^ e)).sum := by
      rw [s18ConvH, s18GeomSumBal_eq, s18GeomSum_eq_range]
    have hterm : wu * B ^ s18Log2Mod243 ((3 * u + 1) % 243) * s18ConvH B =
        ((List.range 162).map (fun t =>
          (if s18Log2Mod243 ((3 * u + 1) % 243) ≤ t
           then wu * 2 ^ (t - s18Log2Mod243 ((3 * u + 1) % 243)) else 0) * B ^ t)).sum +
        B ^ 162 * ((List.range 162).map (fun t =>
          (if t < s18Log2Mod243 ((3 * u + 1) % 243)
           then wu * 2 ^ (t + 162 - s18Log2Mod243 ((3 * u + 1) % 243)) else 0) * B ^ t)).sum := by
      rw [hH, Nat.mul_assoc, s18_conv_single_term B _ hp, Nat.mul_add]
      have hadd : ∀ a b c d : Nat, a = c → b = d → a + b = c + d := fun _ _ _ _ h1 h2 => by rw [h1, h2]
      refine hadd _ _ _ _ ?_ ?_
      · rw [s18_mul_sum_map]
        exact congrArg List.sum (List.map_congr_left (fun t _ => by
          by_cases hle : s18Log2Mod243 ((3 * u + 1) % 243) ≤ t
          · simp only [hle, ↓reduceIte, Nat.mul_assoc]
          · simp only [hle, ↓reduceIte, Nat.zero_mul, Nat.mul_zero]))
      · have hsw : wu * (B ^ 162 * ((List.range 162).map (fun t =>
            (if t < s18Log2Mod243 ((3 * u + 1) % 243)
             then 2 ^ (t + 162 - s18Log2Mod243 ((3 * u + 1) % 243)) else 0) * B ^ t)).sum) =
            B ^ 162 * (wu * ((List.range 162).map (fun t =>
              (if t < s18Log2Mod243 ((3 * u + 1) % 243)
               then 2 ^ (t + 162 - s18Log2Mod243 ((3 * u + 1) % 243)) else 0) * B ^ t)).sum) :=
          Nat.mul_left_comm wu (B ^ 162) _
        rw [hsw, s18_mul_sum_map]
        exact congrArg (B ^ 162 * ·) (congrArg List.sum (List.map_congr_left (fun t _ => by
          by_cases hlt' : t < s18Log2Mod243 ((3 * u + 1) % 243)
          · simp only [hlt', ↓reduceIte, Nat.mul_assoc]
          · simp only [hlt', ↓reduceIte, Nat.zero_mul, Nat.mul_zero])))
    have hsplit_lo : s18NatOfDigits B ((List.range 162).map (s18ConvLo ((u, wu) :: rest))) =
        ((List.range 162).map (fun t =>
          (if s18Log2Mod243 ((3 * u + 1) % 243) ≤ t
           then wu * 2 ^ (t - s18Log2Mod243 ((3 * u + 1) % 243)) else 0) * B ^ t)).sum +
        s18NatOfDigits B ((List.range 162).map (s18ConvLo rest)) := by
      rw [s18NatOfDigits_range, s18NatOfDigits_range]
      suffices h : ∀ k, ((List.range k).map (fun t => s18ConvLo ((u, wu) :: rest) t * B ^ t)).sum =
          ((List.range k).map (fun t => (if s18Log2Mod243 ((3 * u + 1) % 243) ≤ t
            then wu * 2 ^ (t - s18Log2Mod243 ((3 * u + 1) % 243)) else 0) * B ^ t)).sum +
          ((List.range k).map (fun t => s18ConvLo rest t * B ^ t)).sum by exact h _
      intro k; induction k with
      | zero => simp
      | succ k ihk =>
        rw [List.range_succ, List.map_append, s18_list_sum_append, ihk,
          List.map_append, s18_list_sum_append, List.map_append, s18_list_sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          s18ConvLo, List.map_cons, List.sum_cons, Nat.add_mul]
        omega
    have hsplit_hi : s18NatOfDigits B ((List.range 162).map (s18ConvHi ((u, wu) :: rest))) =
        ((List.range 162).map (fun t =>
          (if t < s18Log2Mod243 ((3 * u + 1) % 243)
           then wu * 2 ^ (t + 162 - s18Log2Mod243 ((3 * u + 1) % 243)) else 0) * B ^ t)).sum +
        s18NatOfDigits B ((List.range 162).map (s18ConvHi rest)) := by
      rw [s18NatOfDigits_range, s18NatOfDigits_range]
      suffices h : ∀ k, ((List.range k).map (fun t => s18ConvHi ((u, wu) :: rest) t * B ^ t)).sum =
          ((List.range k).map (fun t => (if t < s18Log2Mod243 ((3 * u + 1) % 243)
            then wu * 2 ^ (t + 162 - s18Log2Mod243 ((3 * u + 1) % 243)) else 0) * B ^ t)).sum +
          ((List.range k).map (fun t => s18ConvHi rest t * B ^ t)).sum by exact h _
      intro k; induction k with
      | zero => simp
      | succ k ihk =>
        rw [List.range_succ, List.map_append, s18_list_sum_append, ihk,
          List.map_append, s18_list_sum_append, List.map_append, s18_list_sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          s18ConvHi, List.map_cons, List.sum_cons, Nat.add_mul]
        omega
    rw [hterm, hsplit_lo, hsplit_hi, Nat.mul_add]
    omega

private theorem s18ConvW_eq_lo_add_hi (ps : List (Nat × Nat))
    (hps : ∀ p ∈ ps, s18Log2Mod243 ((3 * p.1 + 1) % 243) < 162) :
    ∀ t < 162, s18ConvLo ps t + s18ConvHi ps t = s18ConvW ps t := by
  intro t ht
  induction ps with
  | nil => simp [s18ConvLo, s18ConvHi, s18ConvW]
  | cons p rest ih =>
    rcases p with ⟨u, wu⟩
    have ha : s18Log2Mod243 ((3 * u + 1) % 243) < 162 := hps (u, wu) (List.mem_cons_self _ _)
    have hrest := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
    change (if s18Log2Mod243 ((3 * u + 1) % 243) ≤ t
            then wu * 2 ^ (t - s18Log2Mod243 ((3 * u + 1) % 243)) else 0) + s18ConvLo rest t +
           ((if t < s18Log2Mod243 ((3 * u + 1) % 243)
             then wu * 2 ^ (t + 162 - s18Log2Mod243 ((3 * u + 1) % 243)) else 0) + s18ConvHi rest t) =
           wu * 2 ^ ((t + 162 - s18Log2Mod243 ((3 * u + 1) % 243)) % 162) + s18ConvW rest t
    by_cases hle : s18Log2Mod243 ((3 * u + 1) % 243) ≤ t
    · have hnot : ¬ t < s18Log2Mod243 ((3 * u + 1) % 243) := by omega
      have hmod : (t + 162 - s18Log2Mod243 ((3 * u + 1) % 243)) % 162 =
          t - s18Log2Mod243 ((3 * u + 1) % 243) := by omega
      simp only [hle, hnot, hmod, ↓reduceIte, Nat.zero_add]
      rw [← hrest]; omega
    · have hlt : t < s18Log2Mod243 ((3 * u + 1) % 243) := by omega
      have hmod : (t + 162 - s18Log2Mod243 ((3 * u + 1) % 243)) % 162 =
          t + 162 - s18Log2Mod243 ((3 * u + 1) % 243) := by omega
      simp only [hle, hlt, hmod, ↓reduceIte, Nat.zero_add]
      rw [← hrest]; omega

private theorem s18ConvW_bound : ∀ (ps : List (Nat × Nat)) (t : Nat),
    (∀ p ∈ ps, s18Log2Mod243 ((3 * p.1 + 1) % 243) < 162) →
    s18ConvW ps t ≤ (ps.map Prod.snd).sum * 2 ^ 161 := by
  intro ps t hps
  induction ps with
  | nil => simp [s18ConvW]
  | cons p rest ih =>
    rcases p with ⟨u, wu⟩
    have ha := hps (u, wu) (List.mem_cons_self _ _)
    have hrest := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
    change wu * 2 ^ ((t + 162 - s18Log2Mod243 ((3 * u + 1) % 243)) % 162) + s18ConvW rest t ≤
        (wu + (rest.map Prod.snd).sum) * 2 ^ 161
    have hexp : (t + 162 - s18Log2Mod243 ((3 * u + 1) % 243)) % 162 ≤ 161 := by
      have := Nat.mod_lt (t + 162 - s18Log2Mod243 ((3 * u + 1) % 243)) (by decide : 0 < 162)
      omega
    have hpow : 2 ^ ((t + 162 - s18Log2Mod243 ((3 * u + 1) % 243)) % 162) ≤ 2 ^ 161 :=
      Nat.pow_le_pow_right (by decide) hexp
    have hterm : wu * 2 ^ ((t + 162 - s18Log2Mod243 ((3 * u + 1) % 243)) % 162) ≤ wu * 2 ^ 161 :=
      Nat.mul_le_mul_left wu hpow
    rw [Nat.add_mul]
    exact Nat.add_le_add hterm hrest

private theorem s18TerGet_horner5_aux (r : Nat) (hr : r < 243) :
    ∀ ps : List (Nat × Nat), (∀ p ∈ ps, (3 * p.1 + 1) % 243 % 3 ≠ 0) →
      (ps.map (fun x => s18TerGet 5
        (s18SyrStepChunked 243 122 5 x.2 1 162 ((3 * x.1 + 1) % 243) (2 ^ 161)) r)).sum =
      if r % 3 = 0 then 0 else s18ConvW ps (s18Log2Mod243 r) := by
  intro ps hps
  have hr5 : r < 3 ^ 5 := hr
  induction ps with
  | nil => split <;> simp [s18ConvW]
  | cons p rest ih =>
    have hp := hps p (List.mem_cons_self _ _)
    have hrest := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
    rcases p with ⟨u, wu⟩
    simp only [List.map_cons, List.sum_cons, hrest]
    rw [s18TerGet_stepChunked 243 122 5 wu r (by decide) hr5 1 162 ((3 * u + 1) % 243) (2 ^ 161)]
    by_cases hr3 : r % 3 = 0
    · simp only [hr3, ↓reduceIte, Nat.add_zero]
      rw [s18OrbHit_not_div3 r hr3 162 ((3 * u + 1) % 243) (2 ^ 161) hp]
      simp
    · simp only [hr3, ↓reduceIte]
      have hr243 := s18_mod243_inv r hr hr3
      have hu_lt : (3 * u + 1) % 243 < 243 := Nat.mod_lt _ (by decide)
      have ha243 := s18_mod243_inv ((3 * u + 1) % 243) hu_lt hp
      conv => lhs; lhs; rhs; rw [← hr243.1, ← ha243.1]
      rw [s18OrbHit_mod243 (s18Log2Mod243 r) hr243.2 162 (s18Log2Mod243 ((3 * u + 1) % 243))
        (Nat.le_refl _) ha243.2]
      have hmod_lt : (s18Log2Mod243 r + 162 + 162 - s18Log2Mod243 ((3 * u + 1) % 243)) % 162 < 162 :=
        Nat.mod_lt _ (by decide)
      have hmod_eq : (s18Log2Mod243 r + 162 + 162 - s18Log2Mod243 ((3 * u + 1) % 243)) % 162 =
          (s18Log2Mod243 r + 162 - s18Log2Mod243 ((3 * u + 1) % 243)) % 162 := by omega
      rw [hmod_eq] at hmod_lt
      simp only [hmod_eq, hmod_lt, ↓reduceIte, s18ConvW, List.map_cons, List.sum_cons]

private theorem s18SyrApplyBal_get (mod3 inv2 ord2 mNext r : Nat)
    (hmod : mod3 = 243) (hinv : inv2 = 122) (hord : ord2 = 162) (hm : mNext = 5)
    (hr : r < 243) (ps : List (Nat × Nat))
    (hps_len : ps.length ≤ 64) (hps : ∀ p ∈ ps, (3 * p.1 + 1) % 243 % 3 ≠ 0) :
    s18TerGet mNext (s18SyrApplyBal mod3 inv2 ord2 mNext ps) r =
      if r % 3 = 0 then 0 else s18ConvW ps (s18Log2Mod243 r) := by
  unfold s18SyrApplyBal
  dsimp only
  rw [s18TerGet_mergeLog mNext r 6 _ (by
    intro t ht; simp only [List.mem_map] at ht
    rcases ht with ⟨p, _, rfl⟩
    exact s18TerDepth_stepChunked _ _ _ _ _ _ _ _)]
  rw [s18NatSumLog_eq_sum 6 _ (by
    simp only [List.length_map]; exact Nat.le_trans hps_len (by decide))]
  rw [List.map_map]
  have hmod3 : mod3 = 3 ^ mNext := by rw [hmod, hm]
  have hr' : r < 3 ^ mNext := by rw [hm]; exact hr
  have hsimp : (ps.map ((fun t => s18TerGet mNext t r) ∘
      fun p : Nat × Nat => s18SyrStepChunked mod3 inv2 mNext p.2 1 ord2 ((3 * p.1 + 1) % mod3) (2 ^ (ord2 - 1)))).sum =
      (ps.map (fun x : Nat × Nat => x.2 * s18OrbHit mod3 inv2 r ord2 ((3 * x.1 + 1) % mod3) (2 ^ (ord2 - 1)))).sum := by
    congr 1
    exact List.map_congr_left (fun p _ => by
      dsimp only [Function.comp_def]
      exact s18TerGet_stepChunked mod3 inv2 mNext p.2 r hmod3 hr' 1 ord2 ((3 * p.1 + 1) % mod3) (2 ^ (ord2 - 1)))
  rw [hsimp]
  subst hmod hinv hord hm
  clear hmod3 hr'
  suffices h : ∀ qs : List (Nat × Nat), (∀ p ∈ qs, (3 * p.1 + 1) % 243 % 3 ≠ 0) →
      (qs.map (fun x : Nat × Nat => x.2 * s18OrbHit 243 122 r 162 ((3 * x.1 + 1) % 243) (2 ^ (162 - 1)))).sum =
      if r % 3 = 0 then 0 else s18ConvW qs (s18Log2Mod243 r) from h ps hps
  intro qs hqs
  induction qs with
  | nil => split <;> simp [s18ConvW]
  | cons p rest ih =>
    have hp := hqs p (List.mem_cons_self _ _)
    have hrest := ih (fun q hq => hqs q (List.mem_cons_of_mem _ hq))
    rcases p with ⟨u, wu⟩
    simp only [List.map_cons, List.sum_cons, hrest]
    by_cases hr3 : r % 3 = 0
    · simp only [hr3, ↓reduceIte, Nat.add_zero]
      rw [s18OrbHit_not_div3 r hr3 162 ((3 * u + 1) % 243) (2 ^ (162 - 1)) hp]
      simp
    · simp only [hr3, ↓reduceIte]
      have hr243 := s18_mod243_inv r hr hr3
      have hu_lt : (3 * u + 1) % 243 < 243 := Nat.mod_lt _ (by decide)
      have ha243 := s18_mod243_inv ((3 * u + 1) % 243) hu_lt hp
      conv => lhs; lhs; rhs; rw [← hr243.1, ← ha243.1]
      rw [s18OrbHit_mod243 (s18Log2Mod243 r) hr243.2 162 (s18Log2Mod243 ((3 * u + 1) % 243))
        (Nat.le_refl _) ha243.2]
      have hmod_lt : (s18Log2Mod243 r + 162 + 162 - s18Log2Mod243 ((3 * u + 1) % 243)) % 162 < 162 :=
        Nat.mod_lt _ (by decide)
      have hmod_eq : (s18Log2Mod243 r + 162 + 162 - s18Log2Mod243 ((3 * u + 1) % 243)) % 162 =
          (s18Log2Mod243 r + 162 - s18Log2Mod243 ((3 * u + 1) % 243)) % 162 := by omega
      rw [hmod_eq] at hmod_lt
      simp only [hmod_eq, hmod_lt, ↓reduceIte, s18ConvW, List.map_cons, List.sum_cons]

private theorem s18TerGet_horner5 (r : Nat) (hr : r < 243) :
    s18TerGet 5 (syracuseHornerTree 5) r =
      if r % 3 = 0 then 0 else s18ConvW s18Syr5Pairs (s18Log2Mod243 r) := by
  rw [syracuseHornerTree_5_eq]
  exact s18SyrApplyBal_get 243 122 162 5 r rfl rfl rfl rfl hr s18Syr5Pairs
    (by rw [s18Syr5Pairs_sum_and_len.2.1]; decide) s18Syr5Pairs_sum_and_len.2.2

private def s18NoDup : List Nat → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ s18NoDup xs

private def s18MemBool (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => (x == y) || s18MemBool x ys

private def s18NoDupBool : List Nat → Bool
  | [] => true
  | x :: xs => !s18MemBool x xs && s18NoDupBool xs

private theorem s18MemBool_of_mem : ∀ (xs : List Nat) (x : Nat),
    x ∈ xs → s18MemBool x xs = true
  | [], _, hx => by simp at hx
  | y :: ys, x, hx => by
    simp only [List.mem_cons] at hx
    simp only [s18MemBool, Bool.or_eq_true, beq_iff_eq]
    rcases hx with rfl | hx
    · exact Or.inl rfl
    · exact Or.inr (s18MemBool_of_mem ys x hx)

private theorem s18NoDup_of_bool : ∀ xs : List Nat, s18NoDupBool xs = true → s18NoDup xs := by
  intro xs; induction xs with
  | nil => intro _; trivial
  | cons x xs ih =>
    intro h
    simp only [s18NoDupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨hnot, hrest⟩
    refine ⟨?_, ih hrest⟩
    intro hmem
    have : s18MemBool x xs = true := s18MemBool_of_mem xs x hmem
    rw [this] at hnot
    cases hnot

private def s18Rm (a : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x = a then xs else x :: s18Rm a xs

private theorem s18Rm_props (f : Nat → Nat) (a : Nat) : ∀ ys : List Nat,
    s18NoDup ys →
    (s18NoDup (s18Rm a ys) ∧
      (∀ x, x ∈ s18Rm a ys ↔ x ∈ ys ∧ x ≠ a) ∧
      (a ∈ ys → (ys.map f).sum = f a + ((s18Rm a ys).map f).sum)) := by
  intro ys; induction ys with
  | nil => intro _; simp [s18Rm, s18NoDup]
  | cons y ys ih =>
    intro hnd
    rcases hnd with ⟨hny, hnd_ys⟩
    rcases ih hnd_ys with ⟨ih_nd, ih_mem, ih_sum⟩
    by_cases hya : y = a
    · subst hya
      simp only [s18Rm, ↓reduceIte, List.map_cons, List.sum_cons]
      refine ⟨hnd_ys, ?_, fun _ => by simp⟩
      intro x; simp only [List.mem_cons]; constructor
      · intro hx; exact ⟨Or.inr hx, fun hxa => hny (hxa ▸ hx)⟩
      · intro ⟨hx, hne⟩; rcases hx with rfl | hx; exact absurd rfl hne; exact hx
    · have hny' : y ∉ s18Rm a ys := fun h => hny (ih_mem y |>.mp h).1
      simp only [s18Rm, hya, ↓reduceIte, List.mem_cons, List.map_cons, List.sum_cons]
      refine ⟨⟨hny', ih_nd⟩, ?_, ?_⟩
      · intro x
        rw [ih_mem x]
        constructor
        · intro hx; rcases hx with rfl | ⟨hx, hne⟩; exact ⟨Or.inl rfl, hya⟩; exact ⟨Or.inr hx, hne⟩
        · intro ⟨hx, hne⟩; rcases hx with rfl | hx; exact Or.inl rfl; exact Or.inr ⟨hx, hne⟩
      · intro ha
        rcases ha with rfl | ha
        · exact absurd rfl hya
        · rw [ih_sum ha]; omega

private theorem s18NoDup_sum_eq (f : Nat → Nat) : ∀ xs ys : List Nat,
    s18NoDup xs → s18NoDup ys → (∀ x, x ∈ xs ↔ x ∈ ys) →
    (xs.map f).sum = (ys.map f).sum := by
  intro xs; induction xs with
  | nil =>
    intro ys _ _ hmem
    cases ys with
    | nil => rfl
    | cons y _ => exact absurd ((hmem y).mpr (List.mem_cons_self _ _)) (by simp)
  | cons x xs ih =>
    intro ys hnd_xs hnd_ys hmem
    rcases hnd_xs with ⟨hx_not, hnd_xs⟩
    have hx_in : x ∈ ys := (hmem x).mp (List.mem_cons_self _ _)
    have hrm := s18Rm_props f x ys hnd_ys
    have hmem' : ∀ z, z ∈ xs ↔ z ∈ s18Rm x ys := by
      intro z
      rw [hrm.2.1 z, ← hmem z, List.mem_cons]
      constructor
      · intro hz; refine ⟨Or.inr hz, fun hzx => hx_not (hzx ▸ hz)⟩
      · intro ⟨hz, hne⟩; rcases hz with rfl | hz; exact absurd rfl hne; exact hz
    simp only [List.map_cons, List.sum_cons]
    rw [ih (s18Rm x ys) hnd_xs hrm.1 hmem', hrm.2.2 hx_in]

private theorem s18_sum_range243_pow2 (f : Nat → Nat) (hf0 : ∀ r < 243, r % 3 = 0 → f r = 0) :
    ((List.range 243).map f).sum = ((List.range 162).map (fun t => f (s18Pow2Mod243 t))).sum := by
  let nz := (List.range 243).filter (fun r => r % 3 != 0)
  let pw := (List.range 162).map s18Pow2Mod243
  have hnd_nz : s18NoDup nz := s18NoDup_of_bool nz (by decide)
  have hnd_pw : s18NoDup pw := s18NoDup_of_bool pw (by decide)
  have hmem : ∀ r, r ∈ nz ↔ r ∈ pw := by
    intro r
    constructor
    · intro hr
      simp only [nz, List.mem_filter, List.mem_range, bne_iff_ne, ne_eq] at hr
      rcases hr with ⟨hr243, hr3⟩
      have htab := s18_mod243_inv r hr243 hr3
      simp only [pw, List.mem_map, List.mem_range]
      exact ⟨s18Log2Mod243 r, htab.2, htab.1⟩
    · intro hr
      simp only [pw, List.mem_map, List.mem_range] at hr
      rcases hr with ⟨t, ht, rfl⟩
      have htab := s18_mod243_nz t ht
      simp only [nz, List.mem_filter, List.mem_range, bne_iff_ne, ne_eq]
      exact ⟨htab.2, htab.1⟩
  have hnz_sum : ((List.range 243).map f).sum = (nz.map f).sum := by
    suffices h : ∀ xs : List Nat, (∀ r ∈ xs, r < 243) →
        (xs.map f).sum = ((xs.filter (fun r => r % 3 != 0)).map f).sum by
      exact h (List.range 243) (fun r hr => List.mem_range.mp hr)
    intro xs hxs; induction xs with
    | nil => simp
    | cons r rs ih =>
      have hr := hxs r (List.mem_cons_self _ _)
      have hrs := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
      by_cases h3 : r % 3 = 0
      · have hfilt : (r % 3 != 0) = false := by simp [h3]
        simp [List.filter_cons, hfilt, hf0 r hr h3, hrs]
      · have hfilt : (r % 3 != 0) = true := by simp [h3]
        simp [List.filter_cons, hfilt, hrs]
  rw [hnz_sum, s18NoDup_sum_eq f nz pw hnd_nz hnd_pw hmem, List.map_map]
  rfl

private theorem syr_parseval_exact_5_sq :
    let t5 := syracuseHornerTree 5
    let d5 := syracuseHornerDenom 5
    (243 * s18TerSumSq t5 - d5 * d5) * 5350418720142111510029542161258891403960563152740894082816203 =
      13558823264135164721999853736649077212779828391844038743403442 * (d5 * d5) ∧
    162 * (s18TerSumSq t5) * 16051256160426334530088626483776674211881689458222682248448609 =
      37818483968554552464058791795815937233480783089169865652439290 * (d5 * d5) := by
  let B := 2 ^ 256
  have hB : 0 < B := s18_pow2_pos 256
  have hB162 : 0 < B ^ 162 := Nat.pow_pos hB
  have hps_log : ∀ p ∈ s18Syr5Pairs, s18Log2Mod243 ((3 * p.1 + 1) % 243) < 162 := by
    intro p hp
    have hu_lt : (3 * p.1 + 1) % 243 < 243 := Nat.mod_lt _ (by decide)
    exact (s18_mod243_inv ((3 * p.1 + 1) % 243) hu_lt
      (s18Syr5Pairs_sum_and_len.2.2 p hp)).2
  have hbound_d4 : syracuseHornerDenom 4 * 2 ^ 161 < B := by decide
  have hW_lt : ∀ t, s18ConvW s18Syr5Pairs t < B := by
    intro t
    have h1 := s18ConvW_bound s18Syr5Pairs t hps_log
    rw [s18Syr5Pairs_sum_and_len.1] at h1
    exact Nat.lt_of_le_of_lt h1 hbound_d4
  have hLo_lt : ∀ t < 162, s18ConvLo s18Syr5Pairs t < B := by
    intro t ht
    have hsum := s18ConvW_eq_lo_add_hi s18Syr5Pairs hps_log t ht
    have hwt := hW_lt t
    omega
  have hLo_range : s18NatOfDigits B ((List.range 162).map (s18ConvLo s18Syr5Pairs)) < B ^ 162 := by
    have h1 := s18NatOfDigits_range_lt B ((List.range 162).map (s18ConvLo s18Syr5Pairs))
      (by intro x hx; simp only [List.mem_map, List.mem_range] at hx
          rcases hx with ⟨t, ht, rfl⟩; exact hLo_lt t ht)
    simpa [List.length_map, List.length_range] using h1
  have hQ_digits : s18ConvQ B = s18NatOfDigits B ((List.range 162).map (s18ConvW s18Syr5Pairs)) := by
    unfold s18ConvQ
    dsimp only
    rw [s18_conv_mul_split B s18Syr5Pairs hps_log]
    have hmod : (s18NatOfDigits B ((List.range 162).map (s18ConvLo s18Syr5Pairs)) +
        B ^ 162 * s18NatOfDigits B ((List.range 162).map (s18ConvHi s18Syr5Pairs))) % B ^ 162 =
        s18NatOfDigits B ((List.range 162).map (s18ConvLo s18Syr5Pairs)) := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hLo_range]
    have hdiv : (s18NatOfDigits B ((List.range 162).map (s18ConvLo s18Syr5Pairs)) +
        B ^ 162 * s18NatOfDigits B ((List.range 162).map (s18ConvHi s18Syr5Pairs))) / B ^ 162 =
        s18NatOfDigits B ((List.range 162).map (s18ConvHi s18Syr5Pairs)) := by
      rw [Nat.add_mul_div_left _ _ hB162, Nat.div_eq_of_lt hLo_range, Nat.zero_add]
    rw [hmod, hdiv, s18NatOfDigits_add_lists B _ _ (by simp)]
    refine congrArg (s18NatOfDigits B) (List.ext_getElem? (fun t => ?_))
    rw [List.getElem?_zipWith, List.getElem?_map, List.getElem?_map, List.getElem?_map, s18_range_get?]
    by_cases ht : t < 162
    · simp only [ht, ↓reduceIte, Option.map_some]
      change some (s18ConvLo s18Syr5Pairs t + s18ConvHi s18Syr5Pairs t) =
        some (s18ConvW s18Syr5Pairs t)
      exact congrArg some (s18ConvW_eq_lo_add_hi s18Syr5Pairs hps_log t ht)
    · simp [ht]
  have hstats := s18PackedSeqStats_natOfDigits B hB ((List.range 162).map (s18ConvW s18Syr5Pairs))
    (by intro x hx; simp only [List.mem_map, List.mem_range] at hx
        rcases hx with ⟨t, _, rfl⟩; exact hW_lt t)
  simp only [List.length_map, List.length_range, List.map_map, Function.comp_def] at hstats
  rw [← hQ_digits, ← s18PackedSeqStatsChunk_eq B hB 5 162 (s18ConvQ B)] at hstats
  have hsumsq_t5 : s18TerSumSq (syracuseHornerTree 5) =
      (s18PackedSeqStatsChunk B 5 162 (s18ConvQ B)).2 := by
    have hidx := (s18TerIdxList_props 5 (syracuseHornerTree 5) (s18TerDepth_horner 5)).2.2
    rw [← hidx.1, hidx.2, List.map_map, Function.comp_def]
    change ((List.range 243).map (fun r => s18TerGet 5 (syracuseHornerTree 5) r *
        s18TerGet 5 (syracuseHornerTree 5) r)).sum = _
    rw [s18_sum_range243_pow2 (fun r => s18TerGet 5 (syracuseHornerTree 5) r *
        s18TerGet 5 (syracuseHornerTree 5) r) (by
      intro r hr hr3
      dsimp only
      rw [s18TerGet_horner5 r hr]
      simp [hr3])]
    have hmatch : ((List.range 162).map (fun t =>
        s18TerGet 5 (syracuseHornerTree 5) (s18Pow2Mod243 t) *
        s18TerGet 5 (syracuseHornerTree 5) (s18Pow2Mod243 t))).sum =
        ((List.range 162).map (fun t => s18ConvW s18Syr5Pairs t * s18ConvW s18Syr5Pairs t)).sum :=
      congrArg List.sum (List.map_congr_left (fun t ht => by
        rw [List.mem_range] at ht
        have htab := s18_mod243_nz t ht
        have hlog := s18_mod243_log t ht
        rw [s18TerGet_horner5 (s18Pow2Mod243 t) htab.2]
        simp [htab.1, hlog]))
    rw [hmatch, ← hstats.symm]
  dsimp only
  rw [hsumsq_t5]
  let sq5 := (s18PackedSeqStatsChunk B 5 162 (s18ConvQ B)).2
  change (243 * sq5 - syracuseHornerDenom 5 * syracuseHornerDenom 5) *
      5350418720142111510029542161258891403960563152740894082816203 =
      13558823264135164721999853736649077212779828391844038743403442 *
        (syracuseHornerDenom 5 * syracuseHornerDenom 5) ∧
    162 * sq5 * 16051256160426334530088626483776674211881689458222682248448609 =
      37818483968554552464058791795815937233480783089169865652439290 *
        (syracuseHornerDenom 5 * syracuseHornerDenom 5)
  decide


/-- **Track N (`No-Go #25` Part 1): Parseval Non-DC Energy Floor, `ℓ^{4/3} ≥ ℓ^2` Domination,
    and Exact Hierarchical Horner DP Values (`m = 1..5`)**. -/
theorem nogo25_parseval_floor_and_horner_dp :
    (∀ (m : Nat) (nz : List Nat), 1 ≤ m → nz.length ≤ 2 * 3 ^ (m - 1) →
      let D := nz.sum
      3 * (D * D) ≤ 2 * 3 ^ m * (nz.map (fun w => w * w)).sum ∧
      D * D ≤ 2 * (3 ^ m * (nz.map (fun w => w * w)).sum - D * D)) ∧
    (∀ (den : Nat) (nums : List Nat), (∀ n ∈ nums, n ≤ den) →
      (nums.map (fun n => n ^ 6)).sum ≤
        den * den * (nums.map (fun n => n ^ 4)).sum) ∧
    (let t1 := syracuseHornerTree 1
     let t2 := syracuseHornerTree 2
     let t3 := syracuseHornerTree 3
     let t4 := syracuseHornerTree 4
     let t5 := syracuseHornerTree 5
     let d1 := syracuseHornerDenom 1
     let d2 := syracuseHornerDenom 2
     let d3 := syracuseHornerDenom 3
     let d4 := syracuseHornerDenom 4
     let d5 := syracuseHornerDenom 5
     (s18TerSum t1 = d1 ∧ (3 * s18TerSumSq t1 - d1 * d1) * 3 = 2 * (d1 * d1) ∧
       2 * (s18TerSumSq t1) * 9 = 10 * (d1 * d1)) ∧
     (s18TerSum t2 = d2 ∧ (9 * s18TerSumSq t2 - d2 * d2) * 7 = 8 * (d2 * d2) ∧
       6 * (s18TerSumSq t2) * 7 = 10 * (d2 * d2)) ∧
     (s18TerSum t3 = d3 ∧ (27 * s18TerSumSq t3 - d3 * d3) * 67963 = 109042 * (d3 * d3) ∧
       18 * (s18TerSumSq t3) * 203889 = 354010 * (d3 * d3)) ∧
     (s18TerSum t4 = d4 ∧ (81 * s18TerSumSq t4 - d4 * d4) * 2159281421340253987 =
         4466789375254527688 * (d4 * d4) ∧
       54 * (s18TerSumSq t4) * 6477844264020761961 = 13252141593189563350 * (d4 * d4)) ∧
     (s18TerSum t5 = d5 ∧
       (243 * s18TerSumSq t5 - d5 * d5) * 5350418720142111510029542161258891403960563152740894082816203 =
         13558823264135164721999853736649077212779828391844038743403442 * (d5 * d5) ∧
       162 * (s18TerSumSq t5) * 16051256160426334530088626483776674211881689458222682248448609 =
         37818483968554552464058791795815937233480783089169865652439290 * (d5 * d5))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m nz hm hlen D
    have hcs := s18_cauchy_schwarz_list nz
    have hm1 : m = (m - 1) + 1 := by omega
    have h3m : 3 ^ m = 3 * 3 ^ (m - 1) := by conv => lhs; rw [hm1, Nat.pow_succ, Nat.mul_comm]
    have h1 : D * D ≤ (2 * 3 ^ (m - 1)) * (nz.map (fun w => w * w)).sum :=
      Nat.le_trans hcs (Nat.mul_le_mul_right _ hlen)
    have h2 : 3 * (D * D) ≤ 3 * ((2 * 3 ^ (m - 1)) * (nz.map (fun w => w * w)).sum) :=
      Nat.mul_le_mul_left 3 h1
    have h3 : 3 * ((2 * 3 ^ (m - 1)) * (nz.map (fun w => w * w)).sum) =
        2 * (3 ^ m * (nz.map (fun w => w * w)).sum) := by
      rw [h3m]; ac_rfl
    rw [h3] at h2
    have h_assoc : 2 * 3 ^ m * (nz.map (fun w => w * w)).sum =
        2 * (3 ^ m * (nz.map (fun w => w * w)).sum) := by ac_rfl
    rw [h_assoc]
    omega
  · intro den nums hle
    induction nums with
    | nil => simp
    | cons n rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hn : n ≤ den := hle n (List.mem_cons_self _ _)
      have hrest := ih (fun x hx => hle x (List.mem_cons_of_mem _ hx))
      have hterm : n ^ 6 ≤ den * den * n ^ 4 := by
        have hsq : n * n ≤ den * den := Nat.mul_le_mul hn hn
        have hmul := Nat.mul_le_mul_right (n ^ 4) hsq
        have h6 : n * n * n ^ 4 = n ^ 6 := by
          simp only [Nat.pow_succ]
          ac_rfl
        rw [h6] at hmul; exact hmul
      rw [Nat.mul_add]
      omega
  · exact ⟨syr_parseval_exact_1_to_4.1, syr_parseval_exact_1_to_4.2.1,
      syr_parseval_exact_1_to_4.2.2.1, syr_parseval_exact_1_to_4.2.2.2,
      ⟨syr_parseval_exact_5_sum, syr_parseval_exact_5_sq.1, syr_parseval_exact_5_sq.2⟩⟩

/-! ### Part 2.2: Mixed `2^k × 3^m` Bilinear Kernel, Fiber Diagonalization & `R_k^{(0)}` Amplification -/

private def s18AffPlus : Nat → Nat → Nat × Nat
  | 0, _ => (0, 0)
  | k + 1, x =>
    if x % 2 = 0 then
      let p := s18AffPlus k (x / 2)
      (p.1, 2 * p.2)
    else
      let p := s18AffPlus k ((3 * x + 1) / 2)
      (p.1 + 1, 2 * p.2 + 3 ^ p.1)

private def s18AffMinus : Nat → Nat → Nat × Nat
  | 0, _ => (0, 0)
  | k + 1, x =>
    if x % 2 = 0 then
      let p := s18AffMinus k (x / 2)
      (p.1, 2 * p.2)
    else
      let p := s18AffMinus k ((3 * x - 1) / 2)
      (p.1 + 1, 2 * p.2 + 3 ^ p.1)

private theorem s18AffPlus_spec : ∀ (k x : Nat),
    2 ^ k * iterT k x = 3 ^ (s18AffPlus k x).1 * x + (s18AffPlus k x).2 := by
  intro k
  induction k with
  | zero => intro x; simp [iterT, s18AffPlus]
  | succ k ih =>
    intro x
    rw [iterT, T, s18AffPlus]
    by_cases he : x % 2 = 0
    · simp only [he, ↓reduceIte]
      have hx : 2 * (x / 2) = x := by omega
      have hih := ih (x / 2)
      calc 2 ^ (k + 1) * iterT k (x / 2)
          = 2 * (2 ^ k * iterT k (x / 2)) := by rw [Nat.pow_succ]; ac_rfl
        _ = 2 * (3 ^ (s18AffPlus k (x / 2)).1 * (x / 2) + (s18AffPlus k (x / 2)).2) := by rw [hih]
        _ = 3 ^ (s18AffPlus k (x / 2)).1 * (2 * (x / 2)) + 2 * (s18AffPlus k (x / 2)).2 := by
          rw [Nat.mul_add]; ac_rfl
        _ = 3 ^ (s18AffPlus k (x / 2)).1 * x + 2 * (s18AffPlus k (x / 2)).2 := by rw [hx]
    · have ho : x % 2 ≠ 0 := he
      simp only [ho, ↓reduceIte]
      have hx : 2 * ((3 * x + 1) / 2) = 3 * x + 1 := by omega
      have hih := ih ((3 * x + 1) / 2)
      calc 2 ^ (k + 1) * iterT k ((3 * x + 1) / 2)
          = 2 * (2 ^ k * iterT k ((3 * x + 1) / 2)) := by rw [Nat.pow_succ]; ac_rfl
        _ = 2 * (3 ^ (s18AffPlus k ((3 * x + 1) / 2)).1 * ((3 * x + 1) / 2) +
              (s18AffPlus k ((3 * x + 1) / 2)).2) := by rw [hih]
        _ = 3 ^ (s18AffPlus k ((3 * x + 1) / 2)).1 * (2 * ((3 * x + 1) / 2)) +
              2 * (s18AffPlus k ((3 * x + 1) / 2)).2 := by rw [Nat.mul_add]; ac_rfl
        _ = 3 ^ (s18AffPlus k ((3 * x + 1) / 2)).1 * (3 * x + 1) +
              2 * (s18AffPlus k ((3 * x + 1) / 2)).2 := by rw [hx]
        _ = 3 ^ ((s18AffPlus k ((3 * x + 1) / 2)).1 + 1) * x +
              (2 * (s18AffPlus k ((3 * x + 1) / 2)).2 +
                3 ^ (s18AffPlus k ((3 * x + 1) / 2)).1) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.pow_succ]; ac_rfl

private theorem s18AffMinus_spec : ∀ (k x : Nat),
    2 ^ k * iterTMinus k x + (s18AffMinus k x).2 = 3 ^ (s18AffMinus k x).1 * x := by
  intro k
  induction k with
  | zero => intro x; simp [iterTMinus, s18AffMinus]
  | succ k ih =>
    intro x
    rw [iterTMinus, TMinus, s18AffMinus]
    by_cases he : x % 2 = 0
    · simp only [he, ↓reduceIte]
      have hx : 2 * (x / 2) = x := by omega
      have hih := ih (x / 2)
      calc 2 ^ (k + 1) * iterTMinus k (x / 2) + 2 * (s18AffMinus k (x / 2)).2
          = 2 * (2 ^ k * iterTMinus k (x / 2) + (s18AffMinus k (x / 2)).2) := by
            rw [Nat.pow_succ, Nat.mul_add]; ac_rfl
        _ = 2 * (3 ^ (s18AffMinus k (x / 2)).1 * (x / 2)) := by rw [hih]
        _ = 3 ^ (s18AffMinus k (x / 2)).1 * (2 * (x / 2)) := by ac_rfl
        _ = 3 ^ (s18AffMinus k (x / 2)).1 * x := by rw [hx]
    · have ho : x % 2 ≠ 0 := he
      simp only [ho, ↓reduceIte]
      have hx_pos : 1 ≤ x := by omega
      have hx : 2 * ((3 * x - 1) / 2) = 3 * x - 1 := by omega
      have hih := ih ((3 * x - 1) / 2)
      calc 2 ^ (k + 1) * iterTMinus k ((3 * x - 1) / 2) +
              (2 * (s18AffMinus k ((3 * x - 1) / 2)).2 +
                3 ^ (s18AffMinus k ((3 * x - 1) / 2)).1)
          = 2 * (2 ^ k * iterTMinus k ((3 * x - 1) / 2) +
              (s18AffMinus k ((3 * x - 1) / 2)).2) +
              3 ^ (s18AffMinus k ((3 * x - 1) / 2)).1 := by
            rw [Nat.pow_succ, Nat.mul_add]; ac_rfl
        _ = 2 * (3 ^ (s18AffMinus k ((3 * x - 1) / 2)).1 * ((3 * x - 1) / 2)) +
              3 ^ (s18AffMinus k ((3 * x - 1) / 2)).1 := by rw [hih]
        _ = 3 ^ (s18AffMinus k ((3 * x - 1) / 2)).1 * (2 * ((3 * x - 1) / 2)) +
              3 ^ (s18AffMinus k ((3 * x - 1) / 2)).1 := by ac_rfl
        _ = 3 ^ (s18AffMinus k ((3 * x - 1) / 2)).1 * (3 * x - 1) +
              3 ^ (s18AffMinus k ((3 * x - 1) / 2)).1 := by rw [hx]
        _ = 3 ^ ((s18AffMinus k ((3 * x - 1) / 2)).1 + 1) * x := by
          have h3 : 3 * x - 1 + 1 = 3 * x := by omega
          rw [← Nat.mul_add_one, h3, Nat.pow_succ]; ac_rfl

private def s18IncAt : List Nat → Nat → List Nat
  | [], _ => []
  | c :: cs, 0 => (c + 1) :: cs
  | c :: cs, idx + 1 => c :: s18IncAt cs idx

private def s18ZipAdd : List Nat → List Nat → List Nat
  | x :: xs, y :: ys => (x + y) :: s18ZipAdd xs ys
  | xs, [] => xs
  | [], ys => ys

private def s18FiberCountsPlusTree (k m : Nat) : Nat → Nat → List Nat
  | 0, x =>
    let mod3 := 3 ^ m
    let p := s18AffPlus k x
    if m ≤ p.1 then s18IncAt (List.replicate mod3 0) (p.2 % mod3)
    else List.replicate mod3 0
  | d + 1, lo =>
    s18ZipAdd (s18FiberCountsPlusTree k m d lo) (s18FiberCountsPlusTree k m d (lo + 2 ^ d))

private def s18FiberCountsPlus (k m : Nat) : List Nat :=
  s18FiberCountsPlusTree k m k 0

private def s18StaysAboveStart (x0 : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | j + 1, cur =>
    let nxt := T cur
    decide (x0 ≤ nxt) && s18StaysAboveStart x0 j nxt

private def s18R0Set (k : Nat) : List Nat :=
  (List.range (2 ^ k)).filter (fun x => decide (2 ≤ x) && s18StaysAboveStart x k x)

private def s18R0Fibers (k m : Nat) : List Nat :=
  let mod3 := 3 ^ m
  let init := List.replicate mod3 0
  (s18R0Set k).foldl (fun acc x =>
    let p := s18AffPlus k x
    if m ≤ p.1 then s18IncAt acc (p.2 % mod3) else acc) init

private def s18SumSq (cs : List Nat) : Nat :=
  (cs.map (fun c => c * c)).sum

private def s18CheckBilinearSpecs : Bool :=
  let f4 := s18FiberCountsPlus 4 1
  let f6 := s18FiberCountsPlus 6 2
  let f8 := s18FiberCountsPlus 8 3
  decide (f4 = [0, 5, 10]) && decide (f4.sum = 15) && decide (s18SumSq f4 = 125) &&
  decide ((3 * s18SumSq f4 - 15 * 15) * 3 = 2 * (15 * 15)) &&
  decide ((10 + 5) * 2 ^ 4 < 2 * 3 ^ 1 * 10 * 5) &&
  decide (f6 = [0, 7, 15, 0, 10, 3, 0, 1, 21]) && decide (f6.sum = 57) &&
  decide (s18SumSq f6 = 825) &&
  decide ((9 * s18SumSq f6 - 57 * 57) * 361 = 464 * (57 * 57)) &&
  decide ((21 + 15) * 2 ^ 6 < 2 * 3 ^ 2 * 21 * 15) &&
  decide (f8.sum = 219) && decide (s18SumSq f8 = 5225) &&
  decide ((27 * s18SumSq f8 - 219 * 219) * 5329 = 10346 * (219 * 219)) &&
  decide ((43 + 31) * 2 ^ 8 < 2 * 3 ^ 3 * 43 * 31)

/-- **Track N (`No-Go #25` Part 2): Mixed `2^k × 3^m` Bilinear Kernel Fiber Diagonalization,
    Centered Rayleigh Non-Contraction, Concrete `(4,1),(6,2),(8,3)` Spectra, and `R_k^{(0)}`
    Conditioning Amplification**. -/
theorem nogo25_bilinear_kernel_and_r0_amplification :
    (∀ k x : Nat, 2 ^ k * iterT k x = 3 ^ (s18AffPlus k x).1 * x + (s18AffPlus k x).2) ∧
    (∀ (m k c1 c2 : Nat), 0 < c2 → c2 ≤ c1 → 2 ^ k < 3 ^ m * c2 →
      ((c2 : Int) * (c1 : Int) - (c1 : Int) * (c2 : Int) = 0) ∧
      (c1 + c2) * 2 ^ k < 2 * 3 ^ m * c1 * c2) ∧
    (∀ (m : Nat) (cs : List Nat), cs.length ≤ 3 ^ m →
      cs.sum * cs.sum ≤ 3 ^ m * s18SumSq cs) ∧
    (let f4 := s18FiberCountsPlus 4 1
     let f6 := s18FiberCountsPlus 6 2
     let f8 := s18FiberCountsPlus 8 3
     (f4 = [0, 5, 10] ∧ f4.sum = 15 ∧ s18SumSq f4 = 125 ∧
       (3 * s18SumSq f4 - 15 * 15) * 3 = 2 * (15 * 15) ∧
       (10 + 5) * 2 ^ 4 < 2 * 3 ^ 1 * 10 * 5) ∧
     (f6 = [0, 7, 15, 0, 10, 3, 0, 1, 21] ∧ f6.sum = 57 ∧ s18SumSq f6 = 825 ∧
       (9 * s18SumSq f6 - 57 * 57) * 361 = 464 * (57 * 57) ∧
       (21 + 15) * 2 ^ 6 < 2 * 3 ^ 2 * 21 * 15) ∧
     (f8.sum = 219 ∧ s18SumSq f8 = 5225 ∧
       (27 * s18SumSq f8 - 219 * 219) * 5329 = 10346 * (219 * 219) ∧
       (43 + 31) * 2 ^ 8 < 2 * 3 ^ 3 * 43 * 31)) ∧
    (let r4 := s18R0Set 4
     let r6 := s18R0Set 6
     let r8 := s18R0Set 8
     let rf4 := s18R0Fibers 4 1
     let rf6 := s18R0Fibers 6 2
     let rf8 := s18R0Fibers 8 3
     (r4 = [7, 11, 15] ∧ r4.length = 3 ∧ rf4 = [0, 1, 2] ∧
       (3 * s18SumSq rf4 - 3 * 3) * 3 = 2 * (3 * 3)) ∧
     (r6 = [7, 15, 27, 31, 39, 47, 59, 63] ∧ r6.length = 8 ∧
       rf6 = [0, 1, 2, 0, 2, 0, 0, 0, 3] ∧
       (9 * s18SumSq rf6 - 8 * 8) * 32 = 49 * (8 * 8) ∧ 8 * 32 < 49 * 7) ∧
     (r8.length = 19 ∧
       (27 * s18SumSq rf8 - 19 * 19) * 361 = 1502 * (19 * 19) ∧
       109042 * 361 < 1502 * 67963)) := by
  refine ⟨s18AffPlus_spec, ?_, ?_, ?_, ?_⟩
  · intro m k c1 c2 hc2 hle hdom
    refine ⟨by rw [Int.mul_comm]; omega, ?_⟩
    have h1 : (c1 + c2) * 2 ^ k < (c1 + c2) * (3 ^ m * c2) :=
      Nat.mul_lt_mul_of_pos_left hdom (by omega)
    have h2 : c1 + c2 ≤ 2 * c1 := by omega
    have h3 : (c1 + c2) * (3 ^ m * c2) ≤ (2 * c1) * (3 ^ m * c2) :=
      Nat.mul_le_mul_right _ h2
    have heq : (2 * c1) * (3 ^ m * c2) = 2 * 3 ^ m * c1 * c2 := by ac_rfl
    omega
  · intro m cs hlen
    unfold s18SumSq
    exact Nat.le_trans (s18_cauchy_schwarz_list cs) (Nat.mul_le_mul_right _ hlen)
  · have hchk : s18CheckBilinearSpecs = true := by decide
    unfold s18CheckBilinearSpecs at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩
    exact ⟨⟨h1, h2, h3, h4, h5⟩, ⟨h6, h7, h8, h9, h10⟩, ⟨h11, h12, h13, h14⟩⟩
  · decide

/-! ### Part 2.3: Large-Sieve Square-Root Cancellation Ceilings & Minimax Domination -/

private theorem s18_pow_lt_from_rat {a b k1 k2 e1 e2 : Nat}
    (h1 : a ^ k1 < b ^ k2) (hpos : 1 ≤ e1) (hexp : k2 * e1 < k1 * e2)
    (hb : 1 < b) :
    a ^ e1 < b ^ e2 := by
  apply s18_pow_lt_cancel_left (by
    cases k1 with
    | zero => simp at hexp
    | succ _ => omega : 1 ≤ k1)
  have hlhs : (a ^ e1) ^ k1 = (a ^ k1) ^ e1 := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm e1 k1]
  have hrhs1 : (a ^ k1) ^ e1 < (b ^ k2) ^ e1 := s18_pow_lt_pow_left h1 hpos
  have hrhs2 : (b ^ k2) ^ e1 < b ^ (k1 * e2) := by
    rw [← Nat.pow_mul]
    have hpow_le : b ^ (k2 * e1 + 1) ≤ b ^ (k1 * e2) :=
      Nat.pow_le_pow_right (by omega) hexp
    have hstep : b ^ (k2 * e1) < b ^ (k2 * e1 + 1) := by
      rw [Nat.pow_succ]
      have hp : 0 < b ^ (k2 * e1) := Nat.pow_pos (by omega)
      calc b ^ (k2 * e1) = b ^ (k2 * e1) * 1 := (Nat.mul_one _).symm
        _ < b ^ (k2 * e1) * b := Nat.mul_lt_mul_of_pos_left hb hp
    exact Nat.lt_of_lt_of_le hstep hpow_le
  have hrhs3 : b ^ (k1 * e2) = (b ^ e2) ^ k1 := by
    rw [← Nat.pow_mul, Nat.mul_comm k1 e2]
  rw [hlhs, ← hrhs3]
  exact Nat.lt_trans hrhs1 hrhs2

private def s18PowFuel (x e : Nat) : Nat → Nat
  | 0 => x ^ e
  | fuel + 1 =>
    if e ≤ 16 then x ^ e
    else
      let p := s18PowFuel x (e / 2) fuel
      p * p * x ^ (e % 2)

private theorem s18PowFuel_eq : ∀ (fuel x e : Nat), s18PowFuel x e fuel = x ^ e := by
  intro fuel
  induction fuel with
  | zero => intro x e; rfl
  | succ fuel ih =>
    intro x e
    unfold s18PowFuel
    by_cases h16 : e ≤ 16
    · simp [h16]
    · simp only [h16, ↓reduceIte]
      rw [ih x (e / 2), ← Nat.pow_add, ← Nat.pow_add]
      have hsum : e / 2 + e / 2 + e % 2 = e := by omega
      rw [hsum]

private theorem s18_pow_mul_432 (e a b : Nat) (ha : 4 * e = a) (hb : 3 * e = b) :
    432 ^ e = 2 ^ a * 3 ^ b := by
  have h432 : (432 : Nat) = 2 ^ 4 * 3 ^ 3 := by decide
  rw [h432, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ha, hb]

private theorem s18_pow_mul_36 (e a : Nat) (ha : 2 * e = a) :
    36 ^ e = 2 ^ a * 3 ^ a := by
  have h36 : (36 : Nat) = 2 ^ 2 * 3 ^ 2 := by decide
  rw [h36, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ha]

private theorem s18_pow_split_add (b x y z : Nat) (h : x + y = z) :
    b ^ x * b ^ y = b ^ z := by
  rw [← Nat.pow_add, h]

private theorem s18_mult_ls_transfer (N nD M k20 k57970 e : Nat)
    (h1 : N * 2 ^ k20 < M * nD ^ nD) (h2 : M ^ e < 2 ^ (k20 * e + k57970))
    (hD : 0 < nD) (he : 1 ≤ e) :
    N ^ e < 2 ^ k57970 * (nD ^ nD) ^ e := by
  have hDp : 0 < nD ^ nD := Nat.pow_pos hD
  have ha : (N * 2 ^ k20) ^ e < (M * nD ^ nD) ^ e := s18_pow_lt_pow_left h1 he
  have hb : (M * nD ^ nD) ^ e < 2 ^ (k20 * e + k57970) * (nD ^ nD) ^ e := by
    rw [Nat.mul_pow]
    exact Nat.mul_lt_mul_of_pos_right h2 (Nat.pow_pos hDp)
  have h3 := Nat.lt_trans ha hb
  have hlhs : (N * 2 ^ k20) ^ e = N ^ e * 2 ^ (k20 * e) := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
  have hrhs : 2 ^ (k20 * e + k57970) * (nD ^ nD) ^ e =
      (2 ^ k57970 * (nD ^ nD) ^ e) * 2 ^ (k20 * e) := by
    rw [Nat.pow_add]; ac_rfl
  rw [hlhs, hrhs] at h3
  exact Nat.lt_of_mul_lt_mul_right h3

/-- **Track N (`No-Go #25` Part 3): Additive & Multiplicative Large-Sieve Square-Root Cancellation
    Ceilings (`LS_RMS_half ≤ 181038/10^6`, `CS_ideal_36 ≤ 306574/10^6`, `LS_kappa7 ≤ 129114/10^6`,
    `Mult_LS_2k ≤ 25023/10^6`) and Universal Minimax Domination `1 - θ*δ > (1 - θ)*β_up`**. -/
theorem nogo25_large_sieve_and_minimax_domination :
    (432 ^ 181037 < 3 ^ 1000000 ∧ 3 ^ 1000000 < 432 ^ 181038) ∧
    (36 ^ 306573 < 3 ^ 1000000 ∧ 3 ^ 1000000 < 36 ^ 306574) ∧
    (3 ^ 630929 < 2 ^ 1000000 ∧
      (∀ p_a q_a : Nat, 0 < q_a → 630929 * q_a ≤ 1000000 * p_a →
        1000000 * 335333 * q_a ≤ 129114 * (1335333 * q_a + 2000000 * p_a))) ∧
    (2 ^ 1054 < 3 ^ 665 ∧
      (2 ^ 1054 * 665 ^ 665 * 389 ^ 389) ^ 1099 < 2 ^ (55 * 1054) * (1054 ^ 1054) ^ 1099 ∧
      55 * 1000000 < 1099 * (2 * 25023)) ∧
    (∀ p_th q_th p_b q_b p_d q_d : Nat,
      0 < q_th → p_th ≤ q_th →
      0 < q_b → 25 * p_b ≤ 21 * q_b →
      0 < q_d → 1000000 * p_d ≤ 129114 * q_d →
      (q_th * q_d - p_th * p_d) * q_b > (q_th - p_th) * p_b * q_d) ∧
    (∀ p_th q_th p_b q_b p_d q_d : Nat,
      0 < q_th → p_th ≤ q_th →
      0 < q_b → 25 * p_b ≤ 21 * q_b →
      0 < q_d → 1000000 * p_d ≤ 129111 * q_d →
      (q_th * q_d - p_th * p_d) * q_b > (q_th - p_th) * p_b * q_d) := by
  have hbr := nogo21_eight_round_and_bracket.2.1
  have hlt1 : 3 ^ 630929 < 2 ^ 1000000 := hbr.1
  have hlt2 : 2 ^ 1000000 < 3 ^ 630930 := hbr.2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨hlt1, ?_⟩, ⟨?_, ?_, by decide⟩, ?_, nogo21_minimax_scale_transfer.1⟩
  · have h2 : 2 ^ 724148 < 3 ^ 456889 :=
      @s18_pow_lt_from_rat 2 3 1000000 630930 724148 456889 hlt2 (by decide) (by decide) (by decide)
    have hmul := Nat.mul_lt_mul_of_pos_right h2 (s18_pow3_pos 543111)
    rw [← s18_pow_mul_432 181037 724148 543111 (by decide) (by decide),
      s18_pow_split_add 3 456889 543111 1000000 (by decide)] at hmul
    exact hmul
  · have h2 : 3 ^ 456886 < 2 ^ 724152 :=
      @s18_pow_lt_from_rat 3 2 630929 1000000 456886 724152 hlt1 (by decide) (by decide) (by decide)
    have hmul := Nat.mul_lt_mul_of_pos_right h2 (s18_pow3_pos 543114)
    rw [s18_pow_split_add 3 456886 543114 1000000 (by decide),
      ← s18_pow_mul_432 181038 724152 543114 (by decide) (by decide)] at hmul
    exact hmul
  · have h2 : 2 ^ 613146 < 3 ^ 386854 :=
      @s18_pow_lt_from_rat 2 3 1000000 630930 613146 386854 hlt2 (by decide) (by decide) (by decide)
    have hmul := Nat.mul_lt_mul_of_pos_right h2 (s18_pow3_pos 613146)
    rw [← s18_pow_mul_36 306573 613146 (by decide),
      s18_pow_split_add 3 386854 613146 1000000 (by decide)] at hmul
    exact hmul
  · have h2 : 3 ^ 386852 < 2 ^ 613148 :=
      @s18_pow_lt_from_rat 3 2 630929 1000000 386852 613148 hlt1 (by decide) (by decide) (by decide)
    have hmul := Nat.mul_lt_mul_of_pos_right h2 (s18_pow3_pos 613148)
    rw [s18_pow_split_add 3 386852 613148 1000000 (by decide),
      ← s18_pow_mul_36 306574 613148 (by decide)] at hmul
    exact hmul
  · intro p_a q_a hqa hpa
    omega
  · rw [← s18PowFuel_eq 14 2 1054, ← s18PowFuel_eq 14 3 665]
    decide
  · have hND_sp : s18PowFuel 2 1054 14 * s18PowFuel 665 665 14 * s18PowFuel 389 389 14 * 2 ^ 20 <
        7925022821523182639514 * s18PowFuel 1054 1054 14 := by decide
    have hM_sp : s18PowFuel 7925022821523182639514 1099 14 <
        s18PowFuel 2 79950 14 := by decide
    have hND : (2 ^ 1054 * 665 ^ 665 * 389 ^ 389) * 2 ^ 20 <
        7925022821523182639514 * (1054 ^ 1054) := by
      rw [← s18PowFuel_eq 14 2 1054, ← s18PowFuel_eq 14 665 665,
        ← s18PowFuel_eq 14 389 389, ← s18PowFuel_eq 14 1054 1054]
      exact hND_sp
    have hM : 7925022821523182639514 ^ 1099 < 2 ^ (20 * 1099 + 57970) := by
      rw [← s18PowFuel_eq 14 7925022821523182639514 1099,
        show (20 * 1099 + 57970 : Nat) = 79950 by decide, ← s18PowFuel_eq 14 2 79950]
      exact hM_sp
    have hres := s18_mult_ls_transfer
      (2 ^ 1054 * 665 ^ 665 * 389 ^ 389) 1054 7925022821523182639514
      20 57970 1099 hND hM (by decide) (by decide)
    rw [show 55 * 1054 = 57970 by decide]
    exact hres
  · intro p_th q_th p_b q_b p_d q_d hqth hpth hqb hpb hqd hpd
    have hpd_lt : p_d < q_d := by omega
    have hmul_le : p_th * p_d ≤ q_th * q_d := Nat.mul_le_mul hpth (Nat.le_of_lt hpd_lt)
    have hcore : 25 * (q_th * q_d - p_th * p_d) > 21 * (q_th - p_th) * q_d := by
      have h1 : 25 * (q_th * q_d - p_th * p_d) + 25 * (p_th * p_d) = 25 * (q_th * q_d) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hmul_le]
      have h2 : 21 * (q_th - p_th) * q_d + 21 * (p_th * q_d) = 21 * (q_th * q_d) := by
        have ha : 21 * (q_th - p_th) * q_d = 21 * q_d * (q_th - p_th) := by ac_rfl
        have hb : 21 * (p_th * q_d) = 21 * q_d * p_th := by ac_rfl
        rw [ha, hb, ← Nat.mul_add, Nat.sub_add_cancel hpth]; ac_rfl
      have hbound : 25 * (p_th * p_d) * 40000 < (4 * (q_th * q_d) + 21 * (p_th * q_d)) * 40000 := by
        have hs1 : 25 * (p_th * p_d) * 40000 = p_th * (1000000 * p_d) := by ac_rfl
        have hs2 : p_th * (1000000 * p_d) ≤ p_th * (129114 * q_d) := Nat.mul_le_mul_left _ hpd
        have hs3 : p_th * (129114 * q_d) ≤ q_th * (129114 * q_d) := Nat.mul_le_mul_right _ hpth
        have hpos : 0 < q_th * q_d := Nat.mul_pos hqth hqd
        have hs4 : q_th * (129114 * q_d) < q_th * (160000 * q_d) := by
          have : 129114 * (q_th * q_d) < 160000 * (q_th * q_d) :=
            Nat.mul_lt_mul_of_pos_right (by decide) hpos
          calc q_th * (129114 * q_d) = 129114 * (q_th * q_d) := by ac_rfl
            _ < 160000 * (q_th * q_d) := this
            _ = q_th * (160000 * q_d) := by ac_rfl
        have hs5 : q_th * (160000 * q_d) = 4 * (q_th * q_d) * 40000 := by ac_rfl
        have hs6 : 4 * (q_th * q_d) * 40000 ≤ (4 * (q_th * q_d) + 21 * (p_th * q_d)) * 40000 :=
          Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
        exact Nat.lt_of_le_of_lt (Nat.le_trans (by rw [hs1]; exact hs2) hs3)
          (Nat.lt_of_lt_of_le (by rw [hs5] at hs4; exact hs4) hs6)
      have hgap : 25 * (p_th * p_d) < 4 * (q_th * q_d) + 21 * (p_th * q_d) := by
        by_cases hlt : 25 * (p_th * p_d) < 4 * (q_th * q_d) + 21 * (p_th * q_d)
        · exact hlt
        · have hle : 4 * (q_th * q_d) + 21 * (p_th * q_d) ≤ 25 * (p_th * p_d) := by omega
          have hmul4 := Nat.mul_le_mul_right 40000 hle
          omega
      omega
    have hmul_b : 25 * ((q_th * q_d - p_th * p_d) * q_b) >
        25 * ((q_th - p_th) * p_b * q_d) := by
      have ha : 25 * ((q_th * q_d - p_th * p_d) * q_b) =
          (25 * (q_th * q_d - p_th * p_d)) * q_b := by ac_rfl
      have hb : 25 * ((q_th - p_th) * p_b * q_d) = (q_th - p_th) * q_d * (25 * p_b) := by ac_rfl
      have hc : (q_th - p_th) * q_d * (25 * p_b) ≤ (q_th - p_th) * q_d * (21 * q_b) :=
        Nat.mul_le_mul_left _ hpb
      have hd : (q_th - p_th) * q_d * (21 * q_b) = (21 * (q_th - p_th) * q_d) * q_b := by ac_rfl
      have he : (21 * (q_th - p_th) * q_d) * q_b < (25 * (q_th * q_d - p_th * p_d)) * q_b :=
        Nat.mul_lt_mul_of_pos_right hcore hqb
      omega
    exact Nat.lt_of_mul_lt_mul_left hmul_b

/-! ### Part 2.4: Turán–Kubilius Variance Floor & Exact `3n-1` Mirror Isospectrality -/

private def s18OddCountT (k x : Nat) : Nat := (s18AffPlus k x).1

private theorem s18OddCountT_step (k x : Nat) :
    s18OddCountT (k + 1) x = (if x % 2 = 0 then 0 else 1) + s18OddCountT k (T x) := by
  simp only [s18OddCountT, s18AffPlus, T]
  by_cases he : x % 2 = 0
  · simp [he]
  · simp [he]; omega

private theorem s18OddCountT_mod (k x : Nat) :
    s18OddCountT k (x + 2 ^ k) = s18OddCountT k x := by
  induction k generalizing x with
  | zero => simp [s18OddCountT, s18AffPlus]
  | succ k ih =>
    rw [s18OddCountT_step, s18OddCountT_step, T, T]
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hmod : (x + 2 ^ (k + 1)) % 2 = x % 2 := by omega
    rw [hmod]
    by_cases he : x % 2 = 0
    · simp only [he, ↓reduceIte]
      have hdiv : (x + 2 ^ (k + 1)) / 2 = x / 2 + 2 ^ k := by omega
      rw [hdiv, ih (x / 2)]
    · simp only [he, ↓reduceIte]
      have hdiv : (3 * (x + 2 ^ (k + 1)) + 1) / 2 =
          (3 * x + 1) / 2 + 2 ^ k + 2 ^ k + 2 ^ k := by omega
      rw [hdiv, ih, ih, ih]

private theorem s18OddCountT_mod_eq (k x : Nat) :
    s18OddCountT k (x % 2 ^ k) = s18OddCountT k x := by
  have hmod_step : ∀ q y : Nat, y < 2 ^ k → s18OddCountT k (q * 2 ^ k + y) = s18OddCountT k y := by
    intro q
    induction q with
    | zero => intro y _; simp
    | succ q ih =>
      intro y hy
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm (2 ^ k) y, ← Nat.add_assoc,
        s18OddCountT_mod, ih y hy]
  have hx : x / 2 ^ k * 2 ^ k + x % 2 ^ k = x := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod x (2 ^ k)
  calc s18OddCountT k (x % 2 ^ k)
      = s18OddCountT k (x / 2 ^ k * 2 ^ k + x % 2 ^ k) := (hmod_step (x / 2 ^ k) (x % 2 ^ k) (Nat.mod_lt _ (s18_pow2_pos k))).symm
    _ = s18OddCountT k x := by rw [hx]

private theorem s18_pow2_dvd_3mul : ∀ k d : Nat, 2 ^ k ∣ 3 * d → 2 ^ k ∣ d := by
  intro k
  induction k with
  | zero => intro _ _; exact Nat.one_dvd _
  | succ k ih =>
    intro d hd
    have h2 : 2 ∣ 3 * d := Nat.dvd_trans (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left 2 (2 ^ k)) hd
    have hd_even : d % 2 = 0 := by omega
    obtain ⟨d', rfl⟩ : ∃ d', d = 2 * d' := ⟨d / 2, by omega⟩
    have hd' : 2 ^ k ∣ 3 * d' := by
      rcases hd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      rw [Nat.pow_succ] at hq
      have : 2 * (3 * d') = 2 * (2 ^ k * q) := by
        calc 2 * (3 * d') = 3 * (2 * d') := by ac_rfl
          _ = 2 ^ k * 2 * q := hq
          _ = 2 * (2 ^ k * q) := by ac_rfl
      omega
    have hdk := ih d' hd'
    rcases hdk with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    rw [hq, Nat.pow_succ]; ac_rfl

private theorem s18_dvd_sub_of_mod_eq (a b m : Nat) (hle : b ≤ a) (h : a % m = b % m) :
    m ∣ a - b := by
  have ha := Nat.div_add_mod a m
  have hb := Nat.div_add_mod b m
  refine ⟨a / m - b / m, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  have hm_le : m * (b / m) ≤ m * (a / m) := by omega
  omega

private theorem s18_int_sum_append (xs ys : List Int) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, Int.add_assoc]

private theorem s18_int_sum_erase_mem : ∀ (ys : List Nat) (a : Nat) (g : Nat → Int),
    a ∈ ys → ((ys.erase a).map g).sum + g a = (ys.map g).sum := by
  intro ys a g ha
  induction ys with
  | nil => simp at ha
  | cons b ys ih =>
    simp only [List.erase_cons]
    by_cases hba : b = a
    · subst hba
      simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
      omega
    · have hbf : (b == a) = false := beq_false_of_ne hba
      have hmem : a ∈ ys := by
        rcases List.mem_cons.mp ha with rfl | h
        · exact False.elim (hba rfl)
        · exact h
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
      have hih := ih hmem
      omega

private theorem s18_nodup_erase : ∀ (l : List Nat) (a : Nat),
    l.Nodup → (l.erase a).Nodup := by
  intro l a hl
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.Nodup, List.pairwise_cons] at hl
    simp only [List.erase_cons]
    by_cases hxa : x = a
    · subst hxa; simp only [beq_self_eq_true, ↓reduceIte]; exact hl.2
    · have hxf : (x == a) = false := beq_false_of_ne hxa
      simp only [hxf, Bool.false_eq_true, ↓reduceIte]
      rw [List.Nodup, List.pairwise_cons]
      exact ⟨fun z hz heq => hl.1 z (List.mem_of_mem_erase hz) heq, ih hl.2⟩

private theorem s18_not_mem_erase_of_nodup : ∀ (l : List Nat) (a : Nat),
    l.Nodup → a ∉ l.erase a := by
  intro l a hl
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.Nodup, List.pairwise_cons] at hl
    simp only [List.erase_cons]
    by_cases hxa : x = a
    · subst hxa
      simp only [beq_self_eq_true, ↓reduceIte]
      intro ha
      exact hl.1 x ha rfl
    · have hxf : (x == a) = false := beq_false_of_ne hxa
      simp only [hxf, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      intro hmem
      rcases hmem with rfl | h
      · exact hxa rfl
      · exact ih hl.2 h

private theorem s18_int_sum_perm_bij_aux : ∀ (xs ys : List Nat) (g : Nat → Int),
    xs.Nodup → ys.Nodup → xs.length = ys.length → (∀ z, z ∈ xs ↔ z ∈ ys) →
    (xs.map g).sum = (ys.map g).sum := by
  intro xs
  induction xs with
  | nil =>
    intro ys g _ _ hlen _
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a rest ih =>
    intro ys g hndX hndY hlen heqv
    rw [List.Nodup, List.pairwise_cons] at hndX
    have ha_mem : a ∈ ys := (heqv a).mp (List.mem_cons_self _ _)
    have hlen_er : (ys.erase a).length = ys.length - 1 := List.length_erase_of_mem ha_mem
    have hpos : 0 < ys.length := List.length_pos_of_mem ha_mem
    have hlen' : rest.length = (ys.erase a).length := by simp at hlen; omega
    have hnot : a ∉ ys.erase a := s18_not_mem_erase_of_nodup ys a hndY
    have heqv' : ∀ z, z ∈ rest ↔ z ∈ ys.erase a := by
      intro z
      constructor
      · intro hz
        have hne : z ≠ a := fun h => hndX.1 z hz h.symm
        exact (List.mem_erase_of_ne hne).mpr ((heqv z).mp (List.mem_cons_of_mem _ hz))
      · intro hz
        have hne : z ≠ a := fun h => hnot (h ▸ hz)
        have hzY : z ∈ ys := List.mem_of_mem_erase hz
        rcases List.mem_cons.mp ((heqv z).mpr hzY) with rfl | h
        · exact False.elim (hne rfl)
        · exact h
    have hih := ih (ys.erase a) g hndX.2 (s18_nodup_erase ys a hndY) hlen' heqv'
    have hsumY := s18_int_sum_erase_mem ys a g ha_mem
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem s18_int_sum_bij (m : Nat) (f : Nat → Nat) (g : Nat → Int)
    (hbound : ∀ x, x < m → f x < m)
    (hinj : ∀ x y, x < m → y < m → f x = f y → x = y) :
    ((List.range m).map (fun x => g (f x))).sum = ((List.range m).map g).sum := by
  have hm : (List.range m).map (fun x => g (f x)) = ((List.range m).map f).map g := by
    rw [List.map_map]; rfl
  rw [hm]
  have hndRange : (List.range m).Nodup := List.nodup_range m
  have hndMap : ((List.range m).map f).Nodup := by
    have hpair : ∀ (l : List Nat), l.Nodup → (∀ x ∈ l, x < m) →
        (∀ x y, x < m → y < m → f x = f y → x = y) → (l.map f).Nodup := by
      intro l hl hlt hi
      induction l with
      | nil => simp
      | cons a rest ih =>
        rw [List.Nodup, List.pairwise_cons] at hl
        rw [List.map_cons, List.Nodup, List.pairwise_cons]
        refine ⟨?_, ih hl.2 (fun z hz => hlt z (List.mem_cons_of_mem _ hz))⟩
        intro y hy heq
        rw [List.mem_map] at hy
        rcases hy with ⟨x, hx, hfx⟩
        have hax : a = x := hi a x (hlt a (List.mem_cons_self _ _))
          (hlt x (List.mem_cons_of_mem _ hx)) (heq.trans hfx.symm)
        exact hl.1 x hx hax
    exact hpair (List.range m) hndRange (fun x hx => List.mem_range.mp hx) hinj
  have hlen : ((List.range m).map f).length = (List.range m).length := by simp
  have heqv : ∀ z, z ∈ (List.range m).map f ↔ z ∈ List.range m := by
    intro z
    constructor
    · intro hz
      rw [List.mem_map] at hz
      rcases hz with ⟨x, hx, rfl⟩
      exact List.mem_range.mpr (hbound x (List.mem_range.mp hx))
    · intro hz
      apply Classical.byContradiction
      intro hnot
      have hsub : ∀ w ∈ (List.range m).map f, w ∈ (List.range m).erase z := by
        intro w hw
        have hne : w ≠ z := fun h => hnot (h ▸ hw)
        rw [List.mem_map] at hw
        rcases hw with ⟨x, hx, rfl⟩
        exact (List.mem_erase_of_ne hne).mpr (List.mem_range.mpr (hbound x (List.mem_range.mp hx)))
      have hle := s18_nodup_sublist_len_le ((List.range m).map f) ((List.range m).erase z) hndMap hsub
      have her : ((List.range m).erase z).length = (List.range m).length - 1 :=
        List.length_erase_of_mem hz
      have hpos : 0 < (List.range m).length := List.length_pos_of_mem hz
      omega
  exact s18_int_sum_perm_bij_aux ((List.range m).map f) (List.range m) g hndMap hndRange hlen heqv

private theorem s18_int_sum_range_pair (m : Nat) (g : Nat → Int) :
    ((List.range (2 * m)).map g).sum =
      ((List.range m).map (fun q => g (2 * q))).sum +
      ((List.range m).map (fun q => g (2 * q + 1))).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [h2, List.range_succ, List.range_succ, List.map_append, List.map_append,
      s18_int_sum_append, s18_int_sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [ih, List.range_succ, List.map_append, s18_int_sum_append,
      List.map_append, s18_int_sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

private theorem s18_int_sum_add (l : List Nat) (f g : Nat → Int) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

private theorem s18_int_sum_sub (l : List Nat) (f g : Nat → Int) :
    (l.map (fun x => f x - g x)).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

private theorem s18_int_sum_const (l : List Nat) (c : Int) :
    (l.map (fun _ => c)).sum = (l.length : Int) * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    have h : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := by omega
    rw [h, Int.add_mul, Int.one_mul]; omega

private theorem s18_int_sum_mul_left (l : List Nat) (c : Int) (f : Nat → Int) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

private theorem s18_int_sq_pm1 (u : Int) :
    (u - 1) * (u - 1) = u * u - 2 * u + 1 ∧
    (u + 1) * (u + 1) = u * u + 2 * u + 1 := by
  constructor
  · rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
    omega
  · rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
    omega

private theorem s18_int_sq_nonneg (u : Int) : 0 ≤ u * u := by
  cases Int.le_total 0 u with
  | inl h => exact Int.mul_nonneg h h
  | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h

private theorem s18_int_sum_subset_le (S U : List Nat) (f : Nat → Int)
    (hnonneg : ∀ x, 0 ≤ f x) (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ U) :
    (S.map f).sum ≤ (U.map f).sum := by
  induction S generalizing U with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    have hU : ∀ l : List Nat, 0 ≤ (l.map f).sum := by
      intro l; induction l with
      | nil => simp
      | cons a l ih => simp only [List.map_cons, List.sum_cons]; have := hnonneg a; omega
    exact hU U
  | cons a rest ih =>
    rw [List.Nodup, List.pairwise_cons] at hnd
    have haU : a ∈ U := hsub a (List.mem_cons_self _ _)
    have hrestU : ∀ z ∈ rest, z ∈ U.erase a := fun z hz =>
      (List.mem_erase_of_ne (fun h => hnd.1 z hz h.symm)).mpr (hsub z (List.mem_cons_of_mem _ hz))
    have hih := ih (U.erase a) hnd.2 hrestU
    have hsumU := s18_int_sum_erase_mem U a f haU
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem s18TuranKubilius_moments : ∀ k : Nat,
    ((List.range (2 ^ k)).map (fun x => (2 * (s18OddCountT k x : Int) - (k : Int)))).sum = 0 ∧
    ((List.range (2 ^ k)).map (fun x =>
      (2 * (s18OddCountT k x : Int) - (k : Int)) *
      (2 * (s18OddCountT k x : Int) - (k : Int)))).sum = (k : Int) * (2 ^ k : Nat) := by
  intro k
  induction k with
  | zero =>
    constructor <;> simp [s18OddCountT, s18AffPlus, show List.range 1 = [0] from rfl]
  | succ k ih =>
    rcases ih with ⟨ih1, ih2⟩
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    let fMap : Nat → Nat := fun q => (3 * q + 2) % 2 ^ k
    have hf_bound : ∀ q, q < 2 ^ k → fMap q < 2 ^ k := fun _ _ => Nat.mod_lt _ (s18_pow2_pos k)
    have hf_inj : ∀ q1 q2, q1 < 2 ^ k → q2 < 2 ^ k → fMap q1 = fMap q2 → q1 = q2 := by
      intro q1 q2 hq1 hq2 heq
      cases Nat.le_total q1 q2 with
      | inl hle =>
        have hsub : 3 * q2 + 2 - (3 * q1 + 2) = 3 * (q2 - q1) := by omega
        have hd : 2 ^ k ∣ (3 * q2 + 2) - (3 * q1 + 2) :=
          s18_dvd_sub_of_mod_eq (3 * q2 + 2) (3 * q1 + 2) (2 ^ k) (by omega) heq.symm
        rw [hsub] at hd
        rcases s18_pow2_dvd_3mul k (q2 - q1) hd with ⟨t, ht⟩
        cases t with
        | zero => omega
        | succ t =>
          have hge : 2 ^ k ≤ 2 ^ k * (t + 1) := Nat.le_mul_of_pos_right (2 ^ k) (by omega)
          omega
      | inr hle =>
        have hsub : 3 * q1 + 2 - (3 * q2 + 2) = 3 * (q1 - q2) := by omega
        have hd : 2 ^ k ∣ (3 * q1 + 2) - (3 * q2 + 2) :=
          s18_dvd_sub_of_mod_eq (3 * q1 + 2) (3 * q2 + 2) (2 ^ k) (by omega) heq
        rw [hsub] at hd
        rcases s18_pow2_dvd_3mul k (q1 - q2) hd with ⟨t, ht⟩
        cases t with
        | zero => omega
        | succ t =>
          have hge : 2 ^ k ≤ 2 ^ k * (t + 1) := Nat.le_mul_of_pos_right (2 ^ k) (by omega)
          omega
    have h_even_val : ∀ q, 2 * (s18OddCountT (k + 1) (2 * q) : Int) - ((k + 1 : Nat) : Int) =
        (2 * (s18OddCountT k q : Int) - (k : Int)) - 1 := by
      intro q
      rw [s18OddCountT_step]
      have he : (2 * q) % 2 = 0 := by omega
      have ht : T (2 * q) = q := by simp only [T, he, ↓reduceIte]; omega
      simp only [he, ↓reduceIte, ht]
      omega
    have h_odd_val : ∀ q, 2 * (s18OddCountT (k + 1) (2 * q + 1) : Int) - ((k + 1 : Nat) : Int) =
        (2 * (s18OddCountT k (fMap q) : Int) - (k : Int)) + 1 := by
      intro q
      rw [s18OddCountT_step]
      have ho : (2 * q + 1) % 2 ≠ 0 := by omega
      have ht : T (2 * q + 1) = 3 * q + 2 := by simp only [T, ho, ↓reduceIte]; omega
      simp only [ho, ↓reduceIte, ht]
      rw [show fMap q = (3 * q + 2) % 2 ^ k from rfl, s18OddCountT_mod_eq]
      omega
    let u : Nat → Int := fun q => 2 * (s18OddCountT k q : Int) - (k : Int)
    have hsum1 : ((List.range (2 ^ (k + 1))).map (fun x =>
        2 * (s18OddCountT (k + 1) x : Int) - ((k + 1 : Nat) : Int))).sum = 0 := by
      rw [hpow, s18_int_sum_range_pair]
      have hL : ((List.range (2 ^ k)).map (fun q =>
          2 * (s18OddCountT (k + 1) (2 * q) : Int) - ((k + 1 : Nat) : Int))).sum =
          ((List.range (2 ^ k)).map (fun q => u q - 1)).sum := by
        congr 1; apply List.map_congr_left; intro q _; exact h_even_val q
      have hR : ((List.range (2 ^ k)).map (fun q =>
          2 * (s18OddCountT (k + 1) (2 * q + 1) : Int) - ((k + 1 : Nat) : Int))).sum =
          ((List.range (2 ^ k)).map (fun q => u (fMap q) + 1)).sum := by
        congr 1; apply List.map_congr_left; intro q _; exact h_odd_val q
      rw [hL, hR]
      have h1L : ((List.range (2 ^ k)).map (fun q => u q - 1)).sum =
          ((List.range (2 ^ k)).map u).sum - ((List.range (2 ^ k)).length : Int) * 1 := by
        rw [s18_int_sum_sub, s18_int_sum_const (List.range (2 ^ k)) 1]
      have h1R : ((List.range (2 ^ k)).map (fun q => u (fMap q) + 1)).sum =
          ((List.range (2 ^ k)).map (fun q => u (fMap q))).sum + ((List.range (2 ^ k)).length : Int) * 1 := by
        rw [s18_int_sum_add, s18_int_sum_const (List.range (2 ^ k)) 1]
      rw [h1L, h1R, s18_int_sum_bij (2 ^ k) fMap u hf_bound hf_inj, ih1]
      omega
    have hsum2 : ((List.range (2 ^ (k + 1))).map (fun x =>
        (2 * (s18OddCountT (k + 1) x : Int) - ((k + 1 : Nat) : Int)) *
        (2 * (s18OddCountT (k + 1) x : Int) - ((k + 1 : Nat) : Int)))).sum =
        ((k + 1 : Nat) : Int) * (2 ^ (k + 1) : Nat) := by
      rw [hpow, s18_int_sum_range_pair]
      have hL : ((List.range (2 ^ k)).map (fun q =>
          (2 * (s18OddCountT (k + 1) (2 * q) : Int) - ((k + 1 : Nat) : Int)) *
          (2 * (s18OddCountT (k + 1) (2 * q) : Int) - ((k + 1 : Nat) : Int)))).sum =
          ((List.range (2 ^ k)).map (fun q => u q * u q - 2 * u q + 1)).sum := by
        congr 1; apply List.map_congr_left; intro q _
        rw [h_even_val q]; exact (s18_int_sq_pm1 (u q)).1
      have hR : ((List.range (2 ^ k)).map (fun q =>
          (2 * (s18OddCountT (k + 1) (2 * q + 1) : Int) - ((k + 1 : Nat) : Int)) *
          (2 * (s18OddCountT (k + 1) (2 * q + 1) : Int) - ((k + 1 : Nat) : Int)))).sum =
          ((List.range (2 ^ k)).map (fun q => u (fMap q) * u (fMap q) + 2 * u (fMap q) + 1)).sum := by
        congr 1; apply List.map_congr_left; intro q _
        rw [h_odd_val q]; exact (s18_int_sq_pm1 (u (fMap q))).2
      have h2L : ((List.range (2 ^ k)).map (fun q => u q * u q - 2 * u q + 1)).sum =
          ((List.range (2 ^ k)).map (fun q => u q * u q)).sum -
          2 * ((List.range (2 ^ k)).map u).sum + ((List.range (2 ^ k)).length : Int) * 1 := by
        rw [s18_int_sum_add, s18_int_sum_sub, s18_int_sum_mul_left,
          s18_int_sum_const (List.range (2 ^ k)) 1]
      have h2R : ((List.range (2 ^ k)).map (fun q => u (fMap q) * u (fMap q) + 2 * u (fMap q) + 1)).sum =
          ((List.range (2 ^ k)).map (fun q => u (fMap q) * u (fMap q))).sum +
          2 * ((List.range (2 ^ k)).map (fun q => u (fMap q))).sum +
          ((List.range (2 ^ k)).length : Int) * 1 := by
        rw [s18_int_sum_add, s18_int_sum_add, s18_int_sum_mul_left,
          s18_int_sum_const (List.range (2 ^ k)) 1]
      rw [hL, hR, h2L, h2R]
      rw [s18_int_sum_bij (2 ^ k) fMap (fun q => u q * u q) hf_bound hf_inj]
      rw [s18_int_sum_bij (2 ^ k) fMap u hf_bound hf_inj, ih1, ih2]
      have hlen : (List.range (2 ^ k)).length = 2 ^ k := List.length_range _
      rw [hlen]
      have hk1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      have hp1 : ((2 * 2 ^ k : Nat) : Int) = 2 * ((2 ^ k : Nat) : Int) := by omega
      have hkk : (k : Int) * (2 * ((2 ^ k : Nat) : Int)) = 2 * ((k : Int) * ((2 ^ k : Nat) : Int)) := by
        rw [← Int.mul_assoc, Int.mul_comm (k : Int) 2, Int.mul_assoc]
      rw [hk1, hp1, Int.add_mul, hkk, Int.one_mul]
      omega
    exact ⟨hsum1, hsum2⟩

private theorem s18AffMirror_eq : ∀ (k x y : Nat),
    (x + y) % 2 ^ k = 0 → s18AffMinus k x = s18AffPlus k y := by
  intro k
  induction k with
  | zero => intro x y _; simp [s18AffMinus, s18AffPlus]
  | succ k ih =>
    intro x y hmod
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hdvd : 2 ^ (k + 1) ∣ x + y := Nat.dvd_of_mod_eq_zero hmod
    have h2 : 2 ∣ x + y := Nat.dvd_trans ⟨2 ^ k, by rw [hpow, Nat.mul_comm]⟩ hdvd
    have hpar : x % 2 = y % 2 := by omega
    rw [s18AffMinus, s18AffPlus]
    by_cases he : x % 2 = 0
    · have hey : y % 2 = 0 := by omega
      simp only [he, hey, ↓reduceIte]
      rcases hdvd with ⟨q, hq⟩
      have hx2 : 2 * (x / 2) = x := by omega
      have hy2 : 2 * (y / 2) = y := by omega
      have hm2 : 2 * (q * 2 ^ k) = x + y := by
        calc 2 * (q * 2 ^ k) = 2 * 2 ^ k * q := by ac_rfl
          _ = 2 ^ (k + 1) * q := by rw [← hpow]
          _ = x + y := hq.symm
      have hdiv : x / 2 + y / 2 = q * 2 ^ k := by omega
      have hnext : (x / 2 + y / 2) % 2 ^ k = 0 := by rw [hdiv, Nat.mul_mod_left]
      rw [ih (x / 2) (y / 2) hnext]
    · have hoy : y % 2 ≠ 0 := by omega
      simp only [he, hoy, ↓reduceIte]
      have hxpos : 1 ≤ x := by omega
      rcases hdvd with ⟨q, hq⟩
      have hx2 : 2 * ((3 * x - 1) / 2) = 3 * x - 1 := by omega
      have hy2 : 2 * ((3 * y + 1) / 2) = 3 * y + 1 := by omega
      have hm2 : 2 * ((3 * q) * 2 ^ k) = 3 * (x + y) := by
        calc 2 * ((3 * q) * 2 ^ k) = 3 * (2 * 2 ^ k * q) := by ac_rfl
          _ = 3 * (x + y) := by rw [← hpow, ← hq]
      have hdiv : (3 * x - 1) / 2 + (3 * y + 1) / 2 = (3 * q) * 2 ^ k := by omega
      have hnext : ((3 * x - 1) / 2 + (3 * y + 1) / 2) % 2 ^ k = 0 := by
        rw [hdiv, Nat.mul_mod_left]
      rw [ih ((3 * x - 1) / 2) ((3 * y + 1) / 2) hnext]

private def s18FiberCountsMinusTree (k m : Nat) : Nat → Nat → List Nat
  | 0, x =>
    let mod3 := 3 ^ m
    let p := s18AffMinus k x
    let negRem := (mod3 - p.2 % mod3) % mod3
    if m ≤ p.1 then s18IncAt (List.replicate mod3 0) negRem
    else List.replicate mod3 0
  | d + 1, lo =>
    s18ZipAdd (s18FiberCountsMinusTree k m d lo) (s18FiberCountsMinusTree k m d (lo + 2 ^ d))

private def s18FiberCountsMinus (k m : Nat) : List Nat :=
  s18FiberCountsMinusTree k m k 0

private def s18CheckMirrorIsospectral : Bool :=
  decide (s18SumSq (s18FiberCountsMinus 4 1) = s18SumSq (s18FiberCountsPlus 4 1)) &&
  decide (s18SumSq (s18FiberCountsMinus 6 2) = s18SumSq (s18FiberCountsPlus 6 2)) &&
  decide (s18SumSq (s18FiberCountsMinus 8 3) = s18SumSq (s18FiberCountsPlus 8 3))

/-- **Track N (`No-Go #25` Part 4): Unconditional Turán–Kubilius Variance Floor (`Var(S_k) = k/4`,
    `4 * |S| * num^2 * k ≤ den^2 * 2^k`) and Exact `3n-1` Mirror Isospectrality (`Φ^-_k ≡ -Φ^+_k`)**. -/
theorem nogo25_turan_kubilius_and_mirror_isospectrality :
    (∀ k : Nat,
      ((List.range (2 ^ k)).map (fun x => (2 * (s18OddCountT k x : Int) - (k : Int)))).sum = 0 ∧
      ((List.range (2 ^ k)).map (fun x =>
        (2 * (s18OddCountT k x : Int) - (k : Int)) *
        (2 * (s18OddCountT k x : Int) - (k : Int)))).sum = (k : Int) * (2 ^ k : Nat)) ∧
    (∀ (k num den : Nat) (S : List Nat), 1 ≤ k → 0 < den →
      S.Nodup → (∀ x ∈ S, x < 2 ^ k) →
      (∀ x ∈ S, 4 * (num : Int) ^ 2 * (k : Int) ^ 2 ≤
        (2 * (s18OddCountT k x : Int) - (k : Int)) ^ 2 * (den : Int) ^ 2) →
      4 * S.length * num ^ 2 * k ≤ den ^ 2 * 2 ^ k) ∧
    (∀ k x y : Nat, (x + y) % 2 ^ k = 0 →
      s18AffMinus k x = s18AffPlus k y ∧
      (∀ m : Nat, (-(s18AffMinus k x).2 : Int) + ((s18AffPlus k y).2 : Int) = 0 ∧
        ((-(s18AffMinus k x).2 : Int) + ((s18AffPlus k y).2 : Int)) % ((3 : Int) ^ m) = 0)) ∧
    (∀ (m : Nat) (us : List Int) (yPlus yMinus : Int),
      (yMinus + yPlus) % ((3 : Int) ^ m) = 0 →
      (syracuseHornerMod (-1) ((3 : Int) ^ m) us yMinus +
        syracuseHornerMod 1 ((3 : Int) ^ m) us yPlus) % ((3 : Int) ^ m) = 0) ∧
    (s18SumSq (s18FiberCountsMinus 4 1) = s18SumSq (s18FiberCountsPlus 4 1) ∧
      s18SumSq (s18FiberCountsMinus 6 2) = s18SumSq (s18FiberCountsPlus 6 2) ∧
      s18SumSq (s18FiberCountsMinus 8 3) = s18SumSq (s18FiberCountsPlus 8 3)) := by
  refine ⟨s18TuranKubilius_moments, ?_, ?_, nogo21_mirror_mod_pow3.2.1, ?_⟩
  · intro k num den S hk hden hnd hrange hdev
    let g : Nat → Int := fun x =>
      (2 * (s18OddCountT k x : Int) - (k : Int)) * (2 * (s18OddCountT k x : Int) - (k : Int))
    have hpow2 : ∀ u : Int, u ^ 2 = u * u := fun u => by
      rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
    have hterm : ∀ x ∈ S, (4 * (num : Int) * (num : Int) * (k : Int) * (k : Int)) ≤
        g x * ((den : Int) * (den : Int)) := by
      intro x hx
      have hx' := hdev x hx
      rw [hpow2 (num : Int), hpow2 (k : Int), hpow2 (den : Int),
        hpow2 (2 * (s18OddCountT k x : Int) - (k : Int))] at hx'
      simpa [g, Int.mul_assoc] using hx'
    have hsum_step : ∀ (xs : List Nat) (c : Int), (∀ x ∈ xs, c ≤ g x * ((den : Int) * (den : Int))) →
        (xs.length : Int) * c ≤ (xs.map g).sum * ((den : Int) * (den : Int)) := by
      intro xs c hle
      induction xs with
      | nil => simp
      | cons a rest ih =>
        have ha := hle a (List.mem_cons_self _ _)
        have hr := ih (fun z hz => hle z (List.mem_cons_of_mem _ hz))
        simp only [List.length_cons, List.map_cons, List.sum_cons, Int.add_mul]
        have hlen : ((rest.length + 1 : Nat) : Int) = (rest.length : Int) + 1 := by omega
        rw [hlen, Int.add_mul, Int.one_mul]
        omega
    have h1 := hsum_step S (4 * (num : Int) * (num : Int) * (k : Int) * (k : Int)) hterm
    have hsub_le := s18_int_sum_subset_le S (List.range (2 ^ k)) g
      (fun x => s18_int_sq_nonneg _) hnd (fun x hx => List.mem_range.mpr (hrange x hx))
    have hden2 : 0 ≤ (den : Int) * (den : Int) := s18_int_sq_nonneg _
    have h2 : (S.map g).sum * ((den : Int) * (den : Int)) ≤
        ((List.range (2 ^ k)).map g).sum * ((den : Int) * (den : Int)) :=
      Int.mul_le_mul_of_nonneg_right hsub_le hden2
    have hmom := (s18TuranKubilius_moments k).2
    have h3 : ((List.range (2 ^ k)).map g).sum = (k : Int) * (2 ^ k : Nat) := hmom
    have hchain : (S.length : Int) * (4 * (num : Int) * (num : Int) * (k : Int) * (k : Int)) ≤
        ((k : Int) * (2 ^ k : Nat)) * ((den : Int) * (den : Int)) := by
      rw [h3] at h2; exact Int.le_trans h1 h2
    have hnat : (4 * S.length * num ^ 2 * k) * k ≤ (den ^ 2 * 2 ^ k) * k := by
      have hcast : ((4 * S.length * num ^ 2 * k * k : Nat) : Int) ≤
          ((den ^ 2 * 2 ^ k * k : Nat) : Int) := by
        simpa [Nat.pow_succ, Int.natCast_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using hchain
      exact Int.ofNat_le.mp hcast
    apply Classical.byContradiction
    intro hnot
    have hgt : den ^ 2 * 2 ^ k < 4 * S.length * num ^ 2 * k := by omega
    have hmul := Nat.mul_lt_mul_of_pos_right hgt hk
    omega
  · intro k x y hmod
    have heq := s18AffMirror_eq k x y hmod
    refine ⟨heq, fun m => ?_⟩
    have hC : (s18AffMinus k x).2 = (s18AffPlus k y).2 := congrArg Prod.snd heq
    rw [hC]
    refine ⟨by omega, ?_⟩
    have hz : (-(s18AffPlus k y).2 : Int) + ((s18AffPlus k y).2 : Int) = 0 := by omega
    rw [hz]; simp
  · have hchk : s18CheckMirrorIsospectral = true := by decide
    unfold s18CheckMirrorIsospectral at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact ⟨hchk.1.1, hchk.1.2, hchk.2⟩

/-! ### Part 2.5: Erratum N-1 — Stabilized `5n+1 A_{18}^{(5)}[1..500]` Additive Energy (`h ≥ 85`) -/

private def s18SurvivesT5 (bound : Nat) : Nat → Nat → Bool
  | 0, n => decide (bound ≤ n)
  | h + 1, n => decide (bound ≤ n) && s18SurvivesT5 bound h (T5 n)

private def s18StepT5Exact (bound h cur : Nat) : Option Nat :=
  match h with
  | 0 => if bound ≤ cur then some cur else none
  | h + 1 => if bound ≤ cur then s18StepT5Exact bound h (T5 cur) else none

private theorem s18StepT5Exact_isSome (bound h cur : Nat) :
    (s18StepT5Exact bound h cur).isSome = s18SurvivesT5 bound h cur := by
  induction h generalizing cur with
  | zero =>
    by_cases hp : bound ≤ cur <;> simp [s18StepT5Exact, s18SurvivesT5, hp]
  | succ h ih =>
    by_cases hp : bound ≤ cur <;> simp [s18StepT5Exact, s18SurvivesT5, hp, ih]

private theorem s18StepT5Exact_add (bound a b cur : Nat) :
    s18StepT5Exact bound (a + 1 + b) cur =
      match s18StepT5Exact bound a cur with
      | none => none
      | some x => s18StepT5Exact bound b (T5 x) := by
  induction a generalizing cur with
  | zero =>
    rw [Nat.zero_add, Nat.add_comm 1 b]
    by_cases hp : bound ≤ cur <;> simp [s18StepT5Exact, hp]
  | succ a ih =>
    have hadd : a + 1 + 1 + b = (a + 1 + b) + 1 := by omega
    rw [hadd]
    by_cases hp : bound ≤ cur
    · simp only [s18StepT5Exact, hp, ↓reduceIte, ih (T5 cur)]
    · simp only [s18StepT5Exact, hp, ↓reduceIte]

private def s18ClassifyT5 (n : Nat) : Nat :=
  match s18StepT5Exact 18 80 n with
  | none => 0
  | some c80 =>
    if !(18 ≤ T5 c80) then 1
    else
      match s18StepT5Exact 18 2 (T5 c80) with
      | none => 2
      | some c83 =>
        if !(18 ≤ T5 c83) then 3
        else
          if !(18 ≤ T5 (T5 c83)) then 4
          else
            match s18StepT5Exact 18 15 (T5 (T5 c83)) with
            | none => 5
            | some _ => 6

private theorem s18_survives_step_none (bound a b n : Nat)
    (hnone : s18StepT5Exact bound a n = none) :
    s18SurvivesT5 bound (a + 1 + b) n = false := by
  rw [← s18StepT5Exact_isSome, s18StepT5Exact_add, hnone]; rfl

private theorem s18ClassifyT5_spec (n : Nat) :
    let c := s18ClassifyT5 n
    s18SurvivesT5 18 80 n = decide (1 ≤ c) ∧
    s18SurvivesT5 18 81 n = decide (2 ≤ c) ∧
    s18SurvivesT5 18 83 n = decide (3 ≤ c) ∧
    s18SurvivesT5 18 84 n = decide (4 ≤ c) ∧
    (c ≠ 4 → s18SurvivesT5 18 85 n = s18SurvivesT5 18 84 n) ∧
    (c ≠ 4 → c ≠ 5 → s18SurvivesT5 18 100 n = s18SurvivesT5 18 84 n) := by
  dsimp only
  unfold s18ClassifyT5
  have h81_eq : (81 : Nat) = 80 + 1 + 0 := rfl
  have h83_eq : (83 : Nat) = 80 + 1 + 2 := rfl
  have h84_eq : (84 : Nat) = 80 + 1 + 3 := rfl
  have h85_eq : (85 : Nat) = 80 + 1 + 4 := rfl
  have h100_eq : (100 : Nat) = 80 + 1 + 19 := rfl
  cases h80 : s18StepT5Exact 18 80 n with
  | none =>
    simp only
    refine ⟨?_, ?_, ?_, ?_, fun _ => ?_, fun _ _ => ?_⟩
    · rw [← s18StepT5Exact_isSome, h80]; rfl
    · rw [h81_eq, s18_survives_step_none _ _ _ _ h80]; rfl
    · rw [h83_eq, s18_survives_step_none _ _ _ _ h80]; rfl
    · rw [h84_eq, s18_survives_step_none _ _ _ _ h80]; rfl
    · rw [h85_eq, h84_eq, s18_survives_step_none _ _ _ _ h80, s18_survives_step_none _ _ _ _ h80]
    · rw [h100_eq, h84_eq, s18_survives_step_none _ _ _ _ h80, s18_survives_step_none _ _ _ _ h80]
  | some c80 =>
    have hs80 : s18SurvivesT5 18 80 n = true := by rw [← s18StepT5Exact_isSome, h80]; rfl
    by_cases h81 : 18 ≤ T5 c80
    · have hd81 : decide (18 ≤ T5 c80) = true := decide_eq_true h81
      have hc81 : s18StepT5Exact 18 81 n = some (T5 c80) := by
        rw [h81_eq, s18StepT5Exact_add, h80]; simp [s18StepT5Exact, h81]
      have hs81 : s18SurvivesT5 18 81 n = true := by rw [← s18StepT5Exact_isSome, hc81]; rfl
      have hs83_m : s18StepT5Exact 18 83 n = s18StepT5Exact 18 2 (T5 c80) := by
        rw [h83_eq, s18StepT5Exact_add, h80]
      cases h83 : s18StepT5Exact 18 2 (T5 c80) with
      | none =>
        simp only [hd81, h83, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hc83n : s18StepT5Exact 18 83 n = none := by rw [hs83_m, h83]
        refine ⟨by simpa using hs80, by simpa using hs81,
          by rw [← s18StepT5Exact_isSome, hc83n]; rfl,
          by rw [show (84 : Nat) = 83 + 1 + 0 by decide, s18_survives_step_none _ _ _ _ hc83n]; rfl,
          fun _ => by
            rw [show (85 : Nat) = 83 + 1 + 1 by decide, show (84 : Nat) = 83 + 1 + 0 by decide,
              s18_survives_step_none _ _ _ _ hc83n, s18_survives_step_none _ _ _ _ hc83n],
          fun _ _ => by
            rw [show (100 : Nat) = 83 + 1 + 16 by decide, show (84 : Nat) = 83 + 1 + 0 by decide,
              s18_survives_step_none _ _ _ _ hc83n, s18_survives_step_none _ _ _ _ hc83n]⟩
      | some c83 =>
        have hc83 : s18StepT5Exact 18 83 n = some c83 := by rw [hs83_m, h83]
        have hs83 : s18SurvivesT5 18 83 n = true := by rw [← s18StepT5Exact_isSome, hc83]; rfl
        by_cases h84 : 18 ≤ T5 c83
        · have hd84 : decide (18 ≤ T5 c83) = true := decide_eq_true h84
          have hc84 : s18StepT5Exact 18 84 n = some (T5 c83) := by
            rw [show (84 : Nat) = 83 + 1 + 0 by decide, s18StepT5Exact_add, hc83]
            simp [s18StepT5Exact, h84]
          have hs84 : s18SurvivesT5 18 84 n = true := by rw [← s18StepT5Exact_isSome, hc84]; rfl
          by_cases h85 : 18 ≤ T5 (T5 c83)
          · have hd85 : decide (18 ≤ T5 (T5 c83)) = true := decide_eq_true h85
            have hc85 : s18StepT5Exact 18 85 n = some (T5 (T5 c83)) := by
              rw [show (85 : Nat) = 84 + 1 + 0 by decide, s18StepT5Exact_add, hc84]
              simp [s18StepT5Exact, h85]
            have hs85 : s18SurvivesT5 18 85 n = true := by rw [← s18StepT5Exact_isSome, hc85]; rfl
            have hs100_m : s18StepT5Exact 18 100 n = s18StepT5Exact 18 15 (T5 (T5 c83)) := by
              rw [show (100 : Nat) = 84 + 1 + 15 by decide, s18StepT5Exact_add, hc84]
            cases h100 : s18StepT5Exact 18 15 (T5 (T5 c83)) with
            | none =>
              simp only [hd81, h83, hd84, hd85, h100, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              exact ⟨hs80, hs81, hs83, hs84, fun _ => by rw [hs85, hs84], fun _ hne5 => False.elim (hne5 rfl)⟩
            | some c100 =>
              have hs100 : s18SurvivesT5 18 100 n = true := by
                rw [← s18StepT5Exact_isSome, hs100_m, h100]; rfl
              simp only [hd81, h83, hd84, hd85, h100, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              exact ⟨hs80, hs81, hs83, hs84, fun _ => by rw [hs85, hs84], fun _ _ => by rw [hs100, hs84]⟩
          · have hd85 : decide (18 ≤ T5 (T5 c83)) = false := decide_eq_false h85
            simp only [hd81, h83, hd84, hd85, Bool.not_true, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
            exact ⟨hs80, hs81, hs83, hs84, fun hne => False.elim (hne rfl), fun hne _ => False.elim (hne rfl)⟩
        · have hd84 : decide (18 ≤ T5 c83) = false := decide_eq_false h84
          have hc84n : s18StepT5Exact 18 84 n = none := by
            rw [show (84 : Nat) = 83 + 1 + 0 by decide, s18StepT5Exact_add, hc83]
            simp [s18StepT5Exact, h84]
          simp only [hd81, h83, hd84, Bool.not_true, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
          refine ⟨hs80, hs81, hs83, by rw [← s18StepT5Exact_isSome, hc84n]; rfl,
            fun _ => by
              rw [show (85 : Nat) = 84 + 1 + 0 by decide, s18_survives_step_none _ _ _ _ hc84n,
                ← s18StepT5Exact_isSome, hc84n]; rfl,
            fun _ _ => by
              rw [show (100 : Nat) = 84 + 1 + 15 by decide, s18_survives_step_none _ _ _ _ hc84n,
                ← s18StepT5Exact_isSome, hc84n]; rfl⟩
    · have hd81 : decide (18 ≤ T5 c80) = false := decide_eq_false h81
      have hc81n : s18StepT5Exact 18 81 n = none := by
        rw [h81_eq, s18StepT5Exact_add, h80]; simp [s18StepT5Exact, h81]
      simp only [hd81, Bool.not_false, ↓reduceIte]
      refine ⟨hs80, by rw [← s18StepT5Exact_isSome, hc81n]; rfl,
        by rw [show (83 : Nat) = 81 + 1 + 1 by decide, s18_survives_step_none _ _ _ _ hc81n]; rfl,
        by rw [show (84 : Nat) = 81 + 1 + 2 by decide, s18_survives_step_none _ _ _ _ hc81n]; rfl,
        fun _ => by
          rw [show (85 : Nat) = 81 + 1 + 3 by decide, s18_survives_step_none _ _ _ _ hc81n,
            show (84 : Nat) = 81 + 1 + 2 by decide, s18_survives_step_none _ _ _ _ hc81n],
        fun _ _ => by
          rw [show (100 : Nat) = 81 + 1 + 18 by decide, s18_survives_step_none _ _ _ _ hc81n,
            show (84 : Nat) = 81 + 1 + 2 by decide, s18_survives_step_none _ _ _ _ hc81n]⟩

private def s18Pow1024Safe (n : Nat) : Nat :=
  if n ≤ 250 then 1024 ^ n else 1024 ^ 250 * 1024 ^ (n - 250)

private theorem s18Pow1024Safe_eq (n : Nat) (hn : n ≤ 500) : s18Pow1024Safe n = 1024 ^ n := by
  unfold s18Pow1024Safe
  by_cases h : n ≤ 250
  · simp [h]
  · simp only [h, ↓reduceIte, ← Nat.pow_add]
    have hs : 250 + (n - 250) = n := by omega
    rw [hs]

private def s18PowMid (B : Nat) : Nat → Nat
  | 0 => B
  | d + 1 => let m := s18PowMid B d; m * m

private theorem s18PowMid_eq (B d : Nat) : s18PowMid B d = B ^ (2 ^ d) := by
  induction d with
  | zero => simp [s18PowMid]
  | succ d ih =>
    have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
    simp only [s18PowMid, ih, h2, Nat.pow_add]

private def s18SumPairsCount (xs : List Nat) (s : Nat) : Nat :=
  (xs.map (fun a => (xs.map (fun b => if a + b = s then 1 else 0)).sum)).sum

private def s18AddEnergy (xs : List Nat) (boundSum : Nat) : Nat :=
  ((List.range boundSum).map (fun s => s18SumPairsCount xs s * s18SumPairsCount xs s)).sum

private def s18SumSqDigitsTree (B : Nat) : Nat → Nat → Nat
  | 0, p => let r := p % B; r * r
  | d + 1, p =>
    let mid := s18PowMid B d
    s18SumSqDigitsTree B d (p % mid) + s18SumSqDigitsTree B d (p / mid)

private theorem s18SumSqDigitsTree_eq (B d p : Nat) (hB : 0 < B) :
    s18SumSqDigitsTree B d p =
      ((List.range (2 ^ d)).map (fun j => ((p / B ^ j) % B) ^ 2)).sum := by
  induction d generalizing p with
  | zero =>
    simp only [s18SumSqDigitsTree, show List.range (2 ^ 0) = [0] from rfl,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      Nat.pow_zero, Nat.div_one, Nat.pow_succ, Nat.one_mul]
  | succ d ih =>
    have hpow2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
    simp only [s18SumSqDigitsTree, s18PowMid_eq]
    rw [ih (p % B ^ (2 ^ d)), ih (p / B ^ (2 ^ d)), hpow2,
      List.range_add, List.map_append, s18_list_sum_append, List.map_map]
    congr 1
    · congr 1; apply List.map_congr_left; intro j hj
      have hj_lt : j < 2 ^ d := List.mem_range.mp hj
      have hsplit : B ^ (2 ^ d) = B ^ j * B ^ (2 ^ d - j) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hj_lt)]
      have hdiv_mod : (p % B ^ (2 ^ d)) / B ^ j = (p / B ^ j) % B ^ (2 ^ d - j) := by
        have hposj : 0 < B ^ j := Nat.pow_pos hB
        have hposr : 0 < B ^ (2 ^ d - j) := Nat.pow_pos hB
        have hd3 := Nat.div_add_mod (p / B ^ j) (B ^ (2 ^ d - j))
        have hmod_eq : p = (p / B ^ j / B ^ (2 ^ d - j)) * B ^ (2 ^ d) +
            ((p / B ^ j % B ^ (2 ^ d - j)) * B ^ j + p % B ^ j) := by
          rw [hsplit]
          calc p = B ^ j * (p / B ^ j) + p % B ^ j := (Nat.div_add_mod p (B ^ j)).symm
            _ = B ^ j * (B ^ (2 ^ d - j) * (p / B ^ j / B ^ (2 ^ d - j)) +
                p / B ^ j % B ^ (2 ^ d - j)) + p % B ^ j := by rw [hd3]
            _ = (p / B ^ j / B ^ (2 ^ d - j)) * (B ^ j * B ^ (2 ^ d - j)) +
                ((p / B ^ j % B ^ (2 ^ d - j)) * B ^ j + p % B ^ j) := by
              rw [Nat.mul_add]; ac_rfl
        have hsmall : (p / B ^ j % B ^ (2 ^ d - j)) * B ^ j + p % B ^ j < B ^ (2 ^ d) := by
          have h1 : p / B ^ j % B ^ (2 ^ d - j) + 1 ≤ B ^ (2 ^ d - j) := Nat.mod_lt _ hposr
          have h2 : (p / B ^ j % B ^ (2 ^ d - j)) * B ^ j + p % B ^ j <
              (p / B ^ j % B ^ (2 ^ d - j) + 1) * B ^ j := by
            rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left (Nat.mod_lt _ hposj) _
          have h3 : (p / B ^ j % B ^ (2 ^ d - j) + 1) * B ^ j ≤ B ^ (2 ^ d - j) * B ^ j :=
            Nat.mul_le_mul_right _ h1
          rw [Nat.mul_comm (B ^ (2 ^ d - j))] at h3
          rw [hsplit]; exact Nat.lt_of_lt_of_le h2 h3
        have hmod_val : p % B ^ (2 ^ d) = (p / B ^ j % B ^ (2 ^ d - j)) * B ^ j + p % B ^ j := by
          conv => lhs; rw [hmod_eq]
          rw [Nat.add_comm ((p / B ^ j / B ^ (2 ^ d - j)) * B ^ (2 ^ d)), Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt hsmall]
        rw [hmod_val, Nat.add_comm ((p / B ^ j % B ^ (2 ^ d - j)) * B ^ j),
          Nat.add_mul_div_right _ _ hposj, Nat.div_eq_of_lt (Nat.mod_lt _ hposj)]
        omega
      have hpow_fac : B ^ (2 ^ d - j) = B * B ^ (2 ^ d - j - 1) := by
        have hs : 2 ^ d - j = (2 ^ d - j - 1) + 1 := by omega
        conv => lhs; rw [hs, Nat.pow_succ, Nat.mul_comm]
      rw [hdiv_mod, hpow_fac, Nat.mod_mul_right_mod]
    · congr 1; apply List.map_congr_left; intro j _
      dsimp only [Function.comp_def]
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]

private theorem s18_list_count_append {α : Type} [DecidableEq α] (xs ys : List α) (a : α) :
    (xs ++ ys).count a = xs.count a + ys.count a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.count_cons, ih]
    omega

private theorem s18_sumPairsCount_le_len : ∀ (xs : List Nat) (s : Nat),
    xs.Nodup → (∀ a ∈ xs, (xs.map (fun b => if a + b = s then 1 else 0)).sum ≤ 1) ∧
      s18SumPairsCount xs s ≤ xs.length := by
  intro xs s hnd
  have h1 : ∀ (ys : List Nat) (a : Nat), ys.Nodup →
      (ys.map (fun b => if a + b = s then 1 else 0)).sum ≤ 1 := by
    intro ys a hny
    induction ys with
    | nil => simp
    | cons b ys ih =>
      rw [List.Nodup, List.pairwise_cons] at hny
      simp only [List.map_cons, List.sum_cons]
      by_cases hab : a + b = s
      · have hzero : ∀ c ∈ ys, (if a + c = s then 1 else 0) = 0 := by
          intro c hc
          have hne : b ≠ c := hny.1 c hc
          have hne2 : a + c ≠ s := by omega
          simp [hne2]
        have hys0 : ∀ l : List Nat, (∀ c ∈ l, (if a + c = s then 1 else 0) = 0) →
            (l.map (fun c => if a + c = s then 1 else 0)).sum = 0 := by
          intro l hl; induction l with
          | nil => simp
          | cons c rest ihr =>
            simp only [List.map_cons, List.sum_cons, hl c (List.mem_cons_self _ _)]
            rw [ihr (fun z hz => hl z (List.mem_cons_of_mem _ hz))]
        rw [hys0 ys hzero]; simp [hab]
      · have hih := ih hny.2
        simp [hab, hih]
  refine ⟨fun a _ => h1 xs a hnd, ?_⟩
  unfold s18SumPairsCount
  have hsum_le : ∀ ys : List Nat, (∀ a ∈ ys, (xs.map (fun b => if a + b = s then 1 else 0)).sum ≤ 1) →
      (ys.map (fun a => (xs.map (fun b => if a + b = s then 1 else 0)).sum)).sum ≤ ys.length := by
    intro ys hy
    induction ys with
    | nil => simp
    | cons a rest ih =>
      have ha := hy a (List.mem_cons_self _ _)
      have hr := ih (fun z hz => hy z (List.mem_cons_of_mem _ hz))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  exact hsum_le xs (fun a _ => h1 xs a hnd)

private theorem s18_list_map_sum_add (l : List Nat) (f g : Nat → Nat) :
    (l.map f).sum + (l.map g).sum = (l.map (fun x => f x + g x)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ← ih]; omega

private theorem s18_count_cons_eq (x s : Nat) (l : List Nat) :
    (x :: l).count s = (if x = s then 1 else 0) + l.count s := by
  by_cases h : x = s
  · subst h; simp [List.count_cons]; omega
  · have hb : (s == x) = false := beq_false_of_ne (fun heq => h heq.symm)
    simp [List.count_cons, h, hb]

private theorem s18_sumPairsCount_eq_flatMap_count (xs : List Nat) (s : Nat) :
    (xs.flatMap (fun a => xs.map (fun b => a + b))).count s = s18SumPairsCount xs s := by
  unfold s18SumPairsCount
  induction xs with
  | nil => simp
  | cons a rest ih =>
    have hinner : ∀ (ys : List Nat) (x : Nat),
        (ys.map (fun b => x + b)).count s = (ys.map (fun b => if x + b = s then 1 else 0)).sum := by
      intro ys x
      induction ys with
      | nil => simp
      | cons b ys ihy =>
        simp only [List.map_cons, s18_count_cons_eq, List.sum_cons, ihy]
    have hcount_step : ∀ (as bs : List Nat),
        (as.flatMap (fun a' => (a' + a) :: bs.map (fun b => a' + b))).count s =
        (as.map (fun a' => if a' + a = s then 1 else 0)).sum +
          (as.flatMap (fun a' => bs.map (fun b => a' + b))).count s := by
      intro as bs
      induction as with
      | nil => simp
      | cons a' as' iha =>
        simp only [List.flatMap_cons, s18_list_count_append, s18_count_cons_eq,
          List.sum_cons, List.map_cons, iha]
        omega
    simp only [List.flatMap_cons, List.map_cons, s18_list_count_append, hinner]
    rw [s18_count_cons_eq, hinner rest a, hcount_step rest rest, ih]
    have h3 : (rest.map (fun a' => if a' + a = s then 1 else 0)).sum +
        (rest.map (fun a' => (rest.map (fun b => if a' + b = s then 1 else 0)).sum)).sum =
        (rest.map (fun a' => (if a' + a = s then 1 else 0) +
          (rest.map (fun b => if a' + b = s then 1 else 0)).sum)).sum :=
      s18_list_map_sum_add rest _ _
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem s18_base_poly_digit (B : Nat) (hB : 0 < B) :
    ∀ (N : Nat) (cs : Nat → Nat) (s : Nat),
    (∀ j, cs j < B) → s < N →
    (((List.range N).map (fun j => cs j * B ^ j)).sum / B ^ s) % B = cs s := by
  intro N cs s hlt hs
  have hlow : ∀ m : Nat, ((List.range m).map (fun j => cs j * B ^ j)).sum < B ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, s18_list_sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      have hm : cs m + 1 ≤ B := hlt m
      have h1 : cs m * B ^ m + B ^ m = (cs m + 1) * B ^ m := by rw [Nat.add_mul, Nat.one_mul]
      have h2 : (cs m + 1) * B ^ m ≤ B * B ^ m := Nat.mul_le_mul_right _ hm
      have h3 : B * B ^ m = B ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
  have hsplit : N = s + (N - s) := by omega
  have hN_sum : ((List.range N).map (fun j => cs j * B ^ j)).sum =
      ((List.range s).map (fun j => cs j * B ^ j)).sum +
      B ^ s * (((List.range (N - s)).map (fun j => cs (s + j) * B ^ j)).sum) := by
    conv => lhs; rw [hsplit, List.range_add, List.map_append, s18_list_sum_append]
    congr 1
    rw [List.map_map]
    have hmap : ((List.range (N - s)).map ((fun j => cs j * B ^ j) ∘ (s + ·))).sum =
        ((List.range (N - s)).map (fun j => B ^ s * (cs (s + j) * B ^ j))).sum := by
      congr 1; apply List.map_congr_left; intro j _
      dsimp only [Function.comp_def]
      rw [Nat.pow_add]; ac_rfl
    rw [hmap]
    clear hmap
    induction (List.range (N - s)) with
    | nil => simp
    | cons j js ihj => simp only [List.map_cons, List.sum_cons, ihj, Nat.mul_add]
  have hhi_mod : ((List.range (N - s)).map (fun j => cs (s + j) * B ^ j)).sum % B = cs s := by
    have hns : N - s = 1 + (N - s - 1) := by omega
    rw [hns, List.range_add, List.map_append, s18_list_sum_append]
    simp only [show List.range 1 = [0] from rfl, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero, Nat.pow_zero, Nat.mul_one]
    have htail : ((List.range (N - s - 1)).map (fun j => cs (s + (1 + j)) * B ^ (1 + j))).sum =
        B * ((List.range (N - s - 1)).map (fun j => cs (s + (1 + j)) * B ^ j)).sum := by
      clear hns
      induction (List.range (N - s - 1)) with
      | nil => simp
      | cons j js ihj =>
        simp only [List.map_cons, List.sum_cons, ihj, Nat.mul_add]
        have heq : cs (s + (1 + j)) * B ^ (1 + j) = B * (cs (s + (1 + j)) * B ^ j) := by
          rw [Nat.pow_add, Nat.pow_one]; ac_rfl
        rw [heq]
    have hmap_comp : (List.range (N - s - 1)).map ((fun j => cs (s + j) * B ^ j) ∘ (1 + ·)) =
        (List.range (N - s - 1)).map (fun j => cs (s + (1 + j)) * B ^ (1 + j)) := rfl
    rw [List.map_map, hmap_comp, htail, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hlt s)]
  have hlow_s := hlow s
  have hpos_s : 0 < B ^ s := Nat.pow_pos hB
  rw [hN_sum, Nat.add_mul_div_left _ _ hpos_s, Nat.div_eq_of_lt hlow_s, Nat.zero_add]
  exact hhi_mod

private theorem s18_kronecker_addEnergy_aux (xs : List Nat) (M N : Nat)
    (hnd : xs.Nodup) (hlen : xs.length < M) (hM : M = 1024) (hN : N = 1024)
    (hbound : ∀ a ∈ xs, a ≤ 500) :
    let P := (xs.map s18Pow1024Safe).sum
    s18SumSqDigitsTree M 10 (P * P) = s18AddEnergy xs N := by
  have hPsafe : (xs.map s18Pow1024Safe).sum = (xs.map (fun a => M ^ a)).sum := by
    congr 1; apply List.map_congr_left
    intro a ha; rw [hM, s18Pow1024Safe_eq a (hbound a ha)]
  intro P
  change s18SumSqDigitsTree M 10 ((xs.map s18Pow1024Safe).sum * (xs.map s18Pow1024Safe).sum) = _
  rw [hPsafe]
  let ys := xs.flatMap (fun a => xs.map (fun b => a + b))
  have hP2 : (xs.map (fun a => M ^ a)).sum * (xs.map (fun a => M ^ a)).sum =
      (ys.map (fun s => M ^ s)).sum := by
    have hmul : ∀ (as bs : List Nat),
        (as.map (fun a => M ^ a)).sum * (bs.map (fun b => M ^ b)).sum =
        ((as.flatMap (fun a => bs.map (fun b => a + b))).map (fun s => M ^ s)).sum := by
      intro as bs
      induction as with
      | nil => simp
      | cons a rest ih =>
        simp only [List.map_cons, List.sum_cons, Nat.add_mul, List.flatMap_cons,
          List.map_append, s18_list_sum_append, ih]
        congr 1
        clear ih
        induction bs with
        | nil => simp
        | cons b bs ihb =>
          simp only [List.map_cons, List.sum_cons, Nat.mul_add, ← ihb, Nat.pow_add]
    exact hmul xs xs
  have hys_bound : ∀ s ∈ ys, s < N := by
    intro s hs
    simp only [ys, List.mem_flatMap, List.mem_map] at hs
    rcases hs with ⟨a, ha, b, hb, rfl⟩
    have ha5 := hbound a ha
    have hb5 := hbound b hb
    omega
  have hys_poly : (ys.map (fun s => M ^ s)).sum =
      ((List.range N).map (fun s => ys.count s * M ^ s)).sum := by
    have hgen : ∀ (zs : List Nat), (∀ s ∈ zs, s < N) →
        (zs.map (fun s => M ^ s)).sum =
        ((List.range N).map (fun s => zs.count s * M ^ s)).sum := by
      intro zs hzb
      induction zs with
      | nil =>
        have hr0 : ∀ l : List Nat, (l.map (fun s => ([] : List Nat).count s * M ^ s)).sum = 0 := by
          intro l; induction l with
          | nil => rfl
          | cons _ _ ih =>
            rw [List.map_cons, List.sum_cons, List.count_nil, Nat.zero_mul, Nat.zero_add, ih]
        rw [List.map_nil, List.sum_nil, hr0]
      | cons s rest ih =>
        have hs := hzb s (List.mem_cons_self _ _)
        have ihr := ih (fun z hz => hzb z (List.mem_cons_of_mem _ hz))
        simp only [List.map_cons, List.sum_cons, ihr]
        have hadd : ∀ (l : List Nat), l.Nodup → s ∈ l →
            M ^ s + (l.map (fun t => rest.count t * M ^ t)).sum =
            (l.map (fun t => (s :: rest).count t * M ^ t)).sum := by
          intro l hnd_l hsl
          induction l with
          | nil => simp at hsl
          | cons t ts ihl =>
            rw [List.Nodup, List.pairwise_cons] at hnd_l
            simp only [List.map_cons, List.sum_cons, List.count_cons]
            by_cases hst : t = s
            · subst hst
              have hnot : t ∉ ts := fun hm => hnd_l.1 t hm rfl
              have hrest_eq : (ts.map (fun u => rest.count u * M ^ u)).sum =
                  (ts.map (fun u => (rest.count u + if (t == u) = true then 1 else 0) * M ^ u)).sum := by
                congr 1; apply List.map_congr_left; intro u hu
                have hne : t ≠ u := fun h => hnot (h ▸ hu)
                have hbf : (t == u) = false := beq_false_of_ne hne
                simp [hbf]
              rw [hrest_eq]
              simp only [beq_self_eq_true, ↓reduceIte, Nat.add_mul, Nat.one_mul]
              omega
            · have hne : s ≠ t := fun h => hst h.symm
              have hst' : s ∈ ts := by
                rcases List.mem_cons.mp hsl with rfl | h
                · exact False.elim (hst rfl)
                · exact h
              have hih := ihl hnd_l.2 hst'
              have hbf : (s == t) = false := beq_false_of_ne hne
              simp only [hbf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              have hih' : M ^ s + (ts.map (fun t_1 => rest.count t_1 * M ^ t_1)).sum =
                  (ts.map (fun t_1 => (rest.count t_1 + if (s == t_1) = true then 1 else 0) * M ^ t_1)).sum := by
                simpa [List.count_cons] using hih
              omega
        exact hadd (List.range N) (List.nodup_range N) (List.mem_range.mpr hs)
    exact hgen ys hys_bound
  have hMpos : 0 < M := by omega
  have hpow10 : 2 ^ 10 = N := by omega
  rw [s18SumSqDigitsTree_eq M 10 _ hMpos, hpow10, hP2, hys_poly]
  unfold s18AddEnergy
  congr 1
  apply List.map_congr_left
  intro s hs
  have hs_lt : s < N := List.mem_range.mp hs
  have hdigit := s18_base_poly_digit M hMpos N (fun j => ys.count j) s
    (fun j => by
      dsimp only [ys]
      rw [s18_sumPairsCount_eq_flatMap_count]
      exact Nat.lt_of_le_of_lt (s18_sumPairsCount_le_len xs j hnd).2 hlen)
    hs_lt
  dsimp only at hdigit
  rw [hdigit]
  dsimp only [ys]
  rw [s18_sumPairsCount_eq_flatMap_count, Nat.pow_succ, Nat.pow_one]

private theorem s18_kronecker_addEnergy_safe (xs : List Nat) (hnd : xs.Nodup)
    (hlen : xs.length < 1024) (hbound : ∀ a ∈ xs, a ≤ 500) :
    s18AddEnergy xs 1024 =
      s18SumSqDigitsTree 1024 10 ((xs.map s18Pow1024Safe).sum * (xs.map s18Pow1024Safe).sum) :=
  (s18_kronecker_addEnergy_aux xs 1024 1024 hnd hlen rfl rfl hbound).symm

private theorem s18_nodup_map_succ (N : Nat) : ((List.range N).map (· + 1)).Nodup := by
  have hgen : ∀ l : List Nat, l.Nodup → (l.map (· + 1)).Nodup := by
    intro l hnd
    induction l with
    | nil => simp
    | cons i is ih =>
      rw [List.Nodup, List.pairwise_cons] at hnd
      rw [List.map_cons, List.Nodup, List.pairwise_cons]
      refine ⟨?_, ih hnd.2⟩
      intro y hy heq
      rw [List.mem_map] at hy
      rcases hy with ⟨j, hj, rfl⟩
      exact hnd.1 j hj (by omega)
  exact hgen (List.range N) (List.nodup_range N)

private theorem s18_n1_nodup_filter (l : List Nat) (f : Nat → Bool) (h : l.Nodup) :
    (l.filter f).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.Nodup, List.pairwise_cons] at h
    simp only [List.filter_cons]
    split
    · rw [List.Nodup, List.pairwise_cons]
      exact ⟨fun z hz heq => h.1 z (List.mem_filter.mp hz).1 heq, ih h.2⟩
    · exact ih h.2

private theorem s18_univ_filter_props (N : Nat) (hN : N < 1024) (f : Nat → Bool) :
    let S := ((List.range N).map (· + 1)).filter f
    S.Nodup ∧ S.length < 1024 ∧ ∀ a ∈ S, a ≤ N := by
  intro S
  have hnd : S.Nodup := s18_n1_nodup_filter _ f (s18_nodup_map_succ N)
  have hsub := s18_nodup_sublist_len_le S ((List.range N).map (· + 1)) hnd
    (fun z hz => (List.mem_filter.mp hz).1)
  have hlenU : ((List.range N).map (· + 1)).length = N := by simp
  refine ⟨hnd, by omega, fun a ha => ?_⟩
  have hm := (List.mem_filter.mp ha).1
  rw [List.mem_map] at hm
  rcases hm with ⟨i, hi, rfl⟩
  have := List.mem_range.mp hi
  omega

private structure S18N1Acc where
  c80 : Nat
  p80 : Nat
  c81 : Nat
  p81 : Nat
  c83 : Nat
  p83 : Nat
  c84 : Nat
  p84 : Nat
  ok85 : Bool
  ok100 : Bool

private def s18N1Single (n : Nat) : S18N1Acc :=
  let w := s18Pow1024Safe n
  match s18ClassifyT5 n with
  | 0 => ⟨0, 0, 0, 0, 0, 0, 0, 0, true, true⟩
  | 1 => ⟨1, w, 0, 0, 0, 0, 0, 0, true, true⟩
  | 2 => ⟨1, w, 1, w, 0, 0, 0, 0, true, true⟩
  | 3 => ⟨1, w, 1, w, 1, w, 0, 0, true, true⟩
  | 4 => ⟨1, w, 1, w, 1, w, 1, w, false, false⟩
  | 5 => ⟨1, w, 1, w, 1, w, 1, w, true, false⟩
  | _ => ⟨1, w, 1, w, 1, w, 1, w, true, true⟩

private def s18N1Merge (a b : S18N1Acc) : S18N1Acc :=
  ⟨a.c80 + b.c80, a.p80 + b.p80,
   a.c81 + b.c81, a.p81 + b.p81,
   a.c83 + b.c83, a.p83 + b.p83,
   a.c84 + b.c84, a.p84 + b.p84,
   a.ok85 && b.ok85, a.ok100 && b.ok100⟩

private def s18N1Tree : Nat → Nat → Nat → S18N1Acc
  | 0, cur, len =>
    if len = 0 then ⟨0, 0, 0, 0, 0, 0, 0, 0, true, true⟩
    else s18N1Single cur
  | d + 1, cur, len =>
    if len ≤ 1 then
      if len = 0 then ⟨0, 0, 0, 0, 0, 0, 0, 0, true, true⟩
      else s18N1Single cur
    else
      let half := len / 2
      s18N1Merge (s18N1Tree d cur half) (s18N1Tree d (cur + half) (len - half))

private theorem s18N1Tree_spec : ∀ (d cur len : Nat), len ≤ 2 ^ d →
    let xs := (List.range len).map (· + cur)
    let S80 := xs.filter (s18SurvivesT5 18 80)
    let S81 := xs.filter (s18SurvivesT5 18 81)
    let S83 := xs.filter (s18SurvivesT5 18 83)
    let S84 := xs.filter (s18SurvivesT5 18 84)
    let S85 := xs.filter (s18SurvivesT5 18 85)
    let S100 := xs.filter (s18SurvivesT5 18 100)
    let acc := s18N1Tree d cur len
    acc.c80 = S80.length ∧ acc.p80 = (S80.map s18Pow1024Safe).sum ∧
    acc.c81 = S81.length ∧ acc.p81 = (S81.map s18Pow1024Safe).sum ∧
    acc.c83 = S83.length ∧ acc.p83 = (S83.map s18Pow1024Safe).sum ∧
    acc.c84 = S84.length ∧ acc.p84 = (S84.map s18Pow1024Safe).sum ∧
    (acc.ok85 = true → S85 = S84) ∧ (acc.ok100 = true → S100 = S84) := by
  have hsingle : ∀ cur : Nat,
      let xs := [cur]
      let S80 := xs.filter (s18SurvivesT5 18 80)
      let S81 := xs.filter (s18SurvivesT5 18 81)
      let S83 := xs.filter (s18SurvivesT5 18 83)
      let S84 := xs.filter (s18SurvivesT5 18 84)
      let S85 := xs.filter (s18SurvivesT5 18 85)
      let S100 := xs.filter (s18SurvivesT5 18 100)
      let acc := s18N1Single cur
      acc.c80 = S80.length ∧ acc.p80 = (S80.map s18Pow1024Safe).sum ∧
      acc.c81 = S81.length ∧ acc.p81 = (S81.map s18Pow1024Safe).sum ∧
      acc.c83 = S83.length ∧ acc.p83 = (S83.map s18Pow1024Safe).sum ∧
      acc.c84 = S84.length ∧ acc.p84 = (S84.map s18Pow1024Safe).sum ∧
      (acc.ok85 = true → S85 = S84) ∧ (acc.ok100 = true → S100 = S84) := by
    intro cur
    have hs := s18ClassifyT5_spec cur
    dsimp only at hs
    rcases hs with ⟨h80, h81, h83, h84, h85, h100⟩
    unfold s18N1Single
    cases hc : s18ClassifyT5 cur with
    | zero => simp [hc] at h80 h81 h83 h84 h85 h100 ⊢; simp [h80, h81, h83, h84, h85, h100]
    | succ k =>
      cases k with
      | zero => simp [hc] at h80 h81 h83 h84 h85 h100 ⊢; simp [h80, h81, h83, h84, h85, h100]
      | succ k =>
        cases k with
        | zero => simp [hc] at h80 h81 h83 h84 h85 h100 ⊢; simp [h80, h81, h83, h84, h85, h100]
        | succ k =>
          cases k with
          | zero => simp [hc] at h80 h81 h83 h84 h85 h100 ⊢; simp [h80, h81, h83, h84, h85, h100]
          | succ k =>
            cases k with
            | zero => simp [hc] at h80 h81 h83 h84 ⊢; simp [h80, h81, h83, h84]
            | succ k =>
              cases k with
              | zero => simp [hc] at h80 h81 h83 h84 h85 ⊢; simp [h80, h81, h83, h84, h85]
              | succ k =>
                have hgt : 6 ≤ k + 1 + 1 + 1 + 1 + 1 + 1 := by omega
                simp [hc, hgt] at h80 h81 h83 h84 h85 h100 ⊢
                simp [h80, h81, h83, h84, h85, h100]
  intro d
  induction d with
  | zero =>
    intro cur len hle
    have hl : len = 0 ∨ len = 1 := by omega
    rcases hl with rfl | rfl
    · simp [s18N1Tree]
    · simp only [s18N1Tree, show (1 : Nat) ≠ 0 by omega, ↓reduceIte,
        show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, Nat.zero_add]
      exact hsingle cur
  | succ d ih =>
    intro cur len hle
    by_cases h1 : len ≤ 1
    · have hl : len = 0 ∨ len = 1 := by omega
      rcases hl with rfl | rfl
      · simp [s18N1Tree]
      · simp only [s18N1Tree, Nat.le_refl, ↓reduceIte, show (1 : Nat) ≠ 0 by omega,
          show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, Nat.zero_add]
        exact hsingle cur
    · have hhalf : len / 2 ≤ 2 ^ d := by rw [Nat.pow_succ] at hle; omega
      have hrem : len - len / 2 ≤ 2 ^ d := by rw [Nat.pow_succ] at hle; omega
      have ihL := ih cur (len / 2) hhalf
      have ihR := ih (cur + len / 2) (len - len / 2) hrem
      dsimp only at ihL ihR ⊢
      have hxs : (List.range len).map (· + cur) =
          (List.range (len / 2)).map (· + cur) ++
          (List.range (len - len / 2)).map (· + (cur + len / 2)) := by
        have hlen : len = len / 2 + (len - len / 2) := by omega
        conv => lhs; rw [hlen, List.range_add, List.map_append, List.map_map]
        congr 1; apply List.map_congr_left; intro i _
        dsimp only [Function.comp_def]; omega
      simp only [s18N1Tree, h1, ↓reduceIte, s18N1Merge, hxs, List.filter_append,
        List.length_append, List.map_append, s18_list_sum_append, Bool.and_eq_true]
      rcases ihL with ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩
      rcases ihR with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        fun h => by rw [l9 h.1, r9 h.2], fun h => by rw [l10 h.1, r10 h.2]⟩

private def s18N1Root : S18N1Acc := s18N1Tree 9 1 500

private def s18N1FinalCheck : Bool :=
  let E := fun p : Nat => s18SumSqDigitsTree 1024 10 (p * p)
  decide (s18N1Root.c80 = 346) && decide (E s18N1Root.p80 = 20723154) &&
  decide (s18N1Root.c81 = 345) && decide (E s18N1Root.p81 = 20454169) &&
  decide (s18N1Root.c83 = 344) && decide (E s18N1Root.p83 = 20194496) &&
  decide (s18N1Root.c84 = 343) && decide (E s18N1Root.p84 = 19970619) &&
  s18N1Root.ok85 && s18N1Root.ok100 &&
  decide (s18ClassifyT5 269 = 1) &&
  decide (s18ClassifyT5 215 = 2) &&
  decide (s18ClassifyT5 430 = 3)

private theorem s18N1FinalCheck_eq : s18N1FinalCheck = true := by decide

/-- **Track N (`No-Go #25` Part 5, Erratum N-1): Stabilized `5n+1 A_{18}^{(5)}[1..500]`
    Additive Energy (`|S| = 343`, `E_+(S) = 19,970,619` for `h ≥ 85`, vs `h = 80`
    artifact `346 / 20,723,154` with `269, 215, 430` dropping at steps `81, 83, 84`)**. -/
theorem nogo25_erratum_n1_5n1_additive_energy :
    let univ500 := (List.range 500).map (· + 1)
    let S80 := univ500.filter (s18SurvivesT5 18 80)
    let S81 := univ500.filter (s18SurvivesT5 18 81)
    let S83 := univ500.filter (s18SurvivesT5 18 83)
    let S84 := univ500.filter (s18SurvivesT5 18 84)
    let S85 := univ500.filter (s18SurvivesT5 18 85)
    let S100 := univ500.filter (s18SurvivesT5 18 100)
    (S80.length = 346 ∧ s18AddEnergy S80 1024 = 20723154) ∧
    (269 ∈ S80 ∧ 269 ∉ S81 ∧ S81.length = 345 ∧ s18AddEnergy S81 1024 = 20454169) ∧
    (215 ∈ S81 ∧ 215 ∉ S83 ∧ S83.length = 344 ∧ s18AddEnergy S83 1024 = 20194496) ∧
    (430 ∈ S83 ∧ 430 ∉ S84 ∧ S84.length = 343 ∧ s18AddEnergy S84 1024 = 19970619) ∧
    (S85 = S84 ∧ S100 = S84 ∧ S85.length = 343 ∧ s18AddEnergy S85 1024 = 19970619 ∧
      S100.length = 343 ∧ s18AddEnergy S100 1024 = 19970619) := by
  dsimp only
  have hspec := s18N1Tree_spec 9 1 500 (by decide)
  dsimp only at hspec
  change (s18N1Root.c80 = _ ∧ s18N1Root.p80 = _ ∧ s18N1Root.c81 = _ ∧ s18N1Root.p81 = _ ∧
    s18N1Root.c83 = _ ∧ s18N1Root.p83 = _ ∧ s18N1Root.c84 = _ ∧ s18N1Root.p84 = _ ∧
    (s18N1Root.ok85 = true → _) ∧ (s18N1Root.ok100 = true → _)) at hspec
  rcases hspec with ⟨hc80, hp80, hc81, hp81, hc83, hp83, hc84, hp84, hok85, hok100⟩
  have hchk := s18N1FinalCheck_eq
  unfold s18N1FinalCheck at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl80, he80⟩, hl81⟩, he81⟩, hl83⟩, he83⟩, hl84⟩, he84⟩, hk85⟩, hk100⟩,
    hcl269⟩, hcl215⟩, hcl430⟩
  have hkr : ∀ (N : Nat) (hN : N < 1024) (hN5 : N ≤ 500) (h : Nat),
      s18AddEnergy (((List.range N).map (· + 1)).filter (s18SurvivesT5 18 h)) 1024 =
      s18SumSqDigitsTree 1024 10
        (((((List.range N).map (· + 1)).filter (s18SurvivesT5 18 h)).map s18Pow1024Safe).sum *
         ((((List.range N).map (· + 1)).filter (s18SurvivesT5 18 h)).map s18Pow1024Safe).sum) := by
    intro N hN hN5 h
    have hp := s18_univ_filter_props N hN (s18SurvivesT5 18 h)
    exact s18_kronecker_addEnergy_safe _ hp.1 hp.2.1 (fun a ha => Nat.le_trans (hp.2.2 a ha) hN5)
  have hN500 : 500 < 1024 := by decide
  have hN500le : 500 ≤ 500 := Nat.le_refl _
  rw [hkr 500 hN500 hN500le 80, hkr 500 hN500 hN500le 81, hkr 500 hN500 hN500le 83,
    hkr 500 hN500 hN500le 84, hkr 500 hN500 hN500le 85, hkr 500 hN500 hN500le 100]
  have h85eq := hok85 hk85
  have h100eq := hok100 hk100
  have h269u : 269 ∈ (List.range 500).map (· + 1) :=
    List.mem_map.mpr ⟨268, List.mem_range.mpr (by decide), rfl⟩
  have h215u : 215 ∈ (List.range 500).map (· + 1) :=
    List.mem_map.mpr ⟨214, List.mem_range.mpr (by decide), rfl⟩
  have h430u : 430 ∈ (List.range 500).map (· + 1) :=
    List.mem_map.mpr ⟨429, List.mem_range.mpr (by decide), rfl⟩
  have hs269 := s18ClassifyT5_spec 269
  have hs215 := s18ClassifyT5_spec 215
  have hs430 := s18ClassifyT5_spec 430
  dsimp only at hs269 hs215 hs430
  rw [hcl269] at hs269
  rw [hcl215] at hs215
  rw [hcl430] at hs430
  refine ⟨⟨by rw [← hc80]; exact hl80, by rw [← hp80]; exact he80⟩,
    ⟨List.mem_filter.mpr ⟨h269u, hs269.1⟩,
     fun hm => by have ht := (List.mem_filter.mp hm).2; rw [hs269.2.1] at ht; exact Bool.false_ne_true ht,
     by rw [← hc81]; exact hl81, by rw [← hp81]; exact he81⟩,
    ⟨List.mem_filter.mpr ⟨h215u, hs215.2.1⟩,
     fun hm => by have ht := (List.mem_filter.mp hm).2; rw [hs215.2.2.1] at ht; exact Bool.false_ne_true ht,
     by rw [← hc83]; exact hl83, by rw [← hp83]; exact he83⟩,
    ⟨List.mem_filter.mpr ⟨h430u, hs430.2.2.1⟩,
     fun hm => by have ht := (List.mem_filter.mp hm).2; rw [hs430.2.2.2.1] at ht; exact Bool.false_ne_true ht,
     by rw [← hc84]; exact hl84, by rw [← hp84]; exact he84⟩,
    ⟨h85eq, h100eq, ?_, ?_, ?_, ?_⟩⟩
  · rw [h85eq, ← hc84]; exact hl84
  · rw [h85eq, ← hp84]; exact he84
  · rw [h100eq, ← hc84]; exact hl84
  · rw [h100eq, ← hp84]; exact he84

/-! ## Section 3 (`No-Go #26` — Track O: Non-Archimedean `p`-Adic LFL & Multi-Block Obstruction) -/

private theorem s18O_pow2_pos (n : Nat) : 0 < 2 ^ n :=
  Nat.pow_pos (by decide)

private theorem s18O_pow3_pos (n : Nat) : 0 < 3 ^ n :=
  Nat.pow_pos (by decide)

private theorem s18O_pow3_odd (n : Nat) : 3 ^ n % 2 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.pow_succ]; omega

private theorem s18O_iterT_add (a b n : Nat) : iterT (a + b) n = iterT b (iterT a n) := by
  induction a generalizing n with
  | zero => simp [iterT]
  | succ a ih => rw [Nat.succ_add, iterT, iterT, ih]

private theorem s18O_iterTMinus_add (a b n : Nat) :
    iterTMinus (a + b) n = iterTMinus b (iterTMinus a n) := by
  induction a generalizing n with
  | zero => simp [iterTMinus]
  | succ a ih => rw [Nat.succ_add, iterTMinus, iterTMinus, ih]

private theorem s18O_int_pow_cast (b e : Nat) : ((b ^ e : Nat) : Int) = (b : Int) ^ e := by
  induction e with
  | zero => rfl
  | succ e ih => rw [Nat.pow_succ, Int.ofNat_mul, ih, Int.pow_succ]

def s18BlockSumR : List (Nat × Nat) → Nat
  | [] => 0
  | (r, _) :: rest => r + s18BlockSumR rest

def s18BlockSumE : List (Nat × Nat) → Nat
  | [] => 0
  | (_, e) :: rest => e + s18BlockSumE rest

def s18BlockNextR (rLast : Nat) : List (Nat × Nat) → Nat
  | [] => rLast
  | (r, _) :: _ => r

def s18BlockSumA (rLast : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (_, e0) :: rest => (s18BlockNextR rLast rest + e0) + s18BlockSumA rLast rest

def s18BlockK (rLast : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (_, e0) :: rest =>
      let a0 := s18BlockNextR rLast rest + e0
      3 ^ s18BlockSumR rest * (2 ^ e0 - 1) + 2 ^ a0 * s18BlockK rLast rest

def s18BlockValid (rLast : Nat) (steps : List (Nat × Nat)) : Prop :=
  1 ≤ rLast ∧ ∀ p ∈ steps, 1 ≤ p.1 ∧ 1 ≤ p.2

private theorem s18BlockSumR_append (l1 l2 : List (Nat × Nat)) :
    s18BlockSumR (l1 ++ l2) = s18BlockSumR l1 + s18BlockSumR l2 := by
  induction l1 with
  | nil => simp [s18BlockSumR]
  | cons p rest ih =>
    rcases p with ⟨r, e⟩
    change s18BlockSumR ((r, e) :: (rest ++ l2)) = s18BlockSumR ((r, e) :: rest) + s18BlockSumR l2
    simp only [s18BlockSumR, ih]
    omega

private theorem s18BlockNextR_append (rLast : Nat) (l1 l2 : List (Nat × Nat)) :
    s18BlockNextR rLast (l1 ++ l2) = s18BlockNextR (s18BlockNextR rLast l2) l1 := by
  cases l1 with
  | nil => rfl
  | cons p _ => rfl

private theorem s18BlockSumA_append (rLast : Nat) (l1 l2 : List (Nat × Nat)) :
    s18BlockSumA rLast (l1 ++ l2) =
      s18BlockSumA (s18BlockNextR rLast l2) l1 + s18BlockSumA rLast l2 := by
  induction l1 with
  | nil => simp [s18BlockSumA]
  | cons p rest ih =>
    rcases p with ⟨r, e⟩
    change s18BlockSumA rLast ((r, e) :: (rest ++ l2)) =
      s18BlockSumA (s18BlockNextR rLast l2) ((r, e) :: rest) + s18BlockSumA rLast l2
    simp only [s18BlockSumA, s18BlockNextR_append, ih]
    omega

private theorem s18BlockK_append (rLast : Nat) (l1 l2 : List (Nat × Nat)) :
    s18BlockK rLast (l1 ++ l2) =
      3 ^ s18BlockSumR l2 * s18BlockK (s18BlockNextR rLast l2) l1 +
        2 ^ s18BlockSumA (s18BlockNextR rLast l2) l1 * s18BlockK rLast l2 := by
  induction l1 with
  | nil => simp [s18BlockK, s18BlockSumA]
  | cons p rest ih =>
    rcases p with ⟨r0, e0⟩
    change s18BlockK rLast ((r0, e0) :: (rest ++ l2)) =
      3 ^ s18BlockSumR l2 * s18BlockK (s18BlockNextR rLast l2) ((r0, e0) :: rest) +
        2 ^ s18BlockSumA (s18BlockNextR rLast l2) ((r0, e0) :: rest) * s18BlockK rLast l2
    simp only [s18BlockK, s18BlockSumA, s18BlockNextR_append, s18BlockSumR_append]
    rw [ih]
    have hpow3 : 3 ^ (s18BlockSumR rest + s18BlockSumR l2) =
        3 ^ s18BlockSumR l2 * 3 ^ s18BlockSumR rest := by
      rw [Nat.pow_add, Nat.mul_comm]
    have hpow2 : 2 ^ (s18BlockNextR (s18BlockNextR rLast l2) rest + e0 +
          s18BlockSumA (s18BlockNextR rLast l2) rest) =
        2 ^ (s18BlockNextR (s18BlockNextR rLast l2) rest + e0) *
          2 ^ s18BlockSumA (s18BlockNextR rLast l2) rest := by
      rw [Nat.pow_add]
    rw [hpow3, hpow2, Nat.mul_add, Nat.mul_add]
    ac_rfl

private theorem s18BlockK_odd_and_lower {rLast r0 e0 : Nat} {rest : List (Nat × Nat)}
    (hrL : 1 ≤ rLast) (_hr0 : 1 ≤ r0) (he0 : 1 ≤ e0)
    (hrest : ∀ p ∈ rest, 1 ≤ p.1 ∧ 1 ≤ p.2) :
    s18BlockK rLast ((r0, e0) :: rest) % 2 = 1 ∧
    3 ^ (s18BlockSumR ((r0, e0) :: rest) - r0) * (2 ^ e0 - 1) ≤
      s18BlockK rLast ((r0, e0) :: rest) := by
  have h2e : 2 ≤ 2 ^ e0 :=
    Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) he0)
  have h2e_odd : (2 ^ e0 - 1) % 2 = 1 := by
    have hs : e0 = (e0 - 1) + 1 := by omega
    have h2 : 2 ^ e0 = 2 * 2 ^ (e0 - 1) := by conv => lhs; rw [hs, Nat.pow_succ, Nat.mul_comm]
    omega
  have ha0 : 1 ≤ s18BlockNextR rLast rest + e0 := by
    cases rest with
    | nil => simp [s18BlockNextR]; omega
    | cons p _ =>
      have hp := hrest p (List.mem_cons_self _ _)
      simp [s18BlockNextR]; omega
  have h2a_even : 2 ^ (s18BlockNextR rLast rest + e0) % 2 = 0 := by
    have hs : s18BlockNextR rLast rest + e0 = (s18BlockNextR rLast rest + e0 - 1) + 1 := by omega
    have h2 : 2 ^ (s18BlockNextR rLast rest + e0) =
        2 * 2 ^ (s18BlockNextR rLast rest + e0 - 1) := by
      conv => lhs; rw [hs, Nat.pow_succ, Nat.mul_comm]
    omega
  have h3odd := s18O_pow3_odd (s18BlockSumR rest)
  have hprod_odd : (3 ^ s18BlockSumR rest * (2 ^ e0 - 1)) % 2 = 1 := by
    rw [Nat.mul_mod, h3odd, h2e_odd]
  have hterm_even : (2 ^ (s18BlockNextR rLast rest + e0) * s18BlockK rLast rest) % 2 = 0 := by
    rw [Nat.mul_mod, h2a_even]; simp
  have hsub : s18BlockSumR ((r0, e0) :: rest) - r0 = s18BlockSumR rest := by
    simp [s18BlockSumR]; omega
  refine ⟨?_, ?_⟩
  · simp only [s18BlockK]
    rw [Nat.add_mod, hprod_odd, hterm_even]
  · rw [hsub]
    simp only [s18BlockK]
    omega

def s18ChainPlus (rLast : Nat) : List (Nat × Nat) → List Nat → Prop
  | [], [u] => 1 ≤ u
  | (r0, e0) :: rest, u0 :: u1 :: us =>
      let r1 := s18BlockNextR rLast rest
      1 ≤ u0 ∧
      3 ^ r0 * u0 + (2 ^ e0 - 1) = 2 ^ (r1 + e0) * u1 ∧
      s18ChainPlus rLast rest (u1 :: us)
  | _, _ => False

def s18ChainMinus (rLast : Nat) : List (Nat × Nat) → List Nat → Prop
  | [], [u] => 1 ≤ u
  | (r0, e0) :: rest, u0 :: u1 :: us =>
      let r1 := s18BlockNextR rLast rest
      1 ≤ u0 ∧
      3 ^ r0 * u0 = 2 ^ (r1 + e0) * u1 + (2 ^ e0 - 1) ∧
      s18ChainMinus rLast rest (u1 :: us)
  | _, _ => False

private theorem s18ChainPlus_elim (rLast : Nat) (steps : List (Nat × Nat)) (us : List Nat)
    (hvalid : s18BlockValid rLast steps) (hch : s18ChainPlus rLast steps us) :
    ∃ u0 uB, us.head? = some u0 ∧ us.getLast? = some uB ∧ 1 ≤ u0 ∧ 1 ≤ uB ∧
      3 ^ s18BlockSumR steps * u0 + s18BlockK rLast steps =
        2 ^ s18BlockSumA rLast steps * uB ∧
      (∀ (_hu0_odd : u0 % 2 = 1) (_huB_odd : uB % 2 = 1),
        iterT (s18BlockSumR steps + s18BlockSumE steps)
          (2 ^ s18BlockNextR rLast steps * u0 - 1) = 2 ^ rLast * uB - 1) := by
  induction steps generalizing us with
  | nil =>
    cases us with
    | nil => simp [s18ChainPlus] at hch
    | cons u rest_u =>
      cases rest_u with
      | nil =>
        simp only [s18ChainPlus] at hch
        refine ⟨u, u, rfl, rfl, hch, hch, ?_, fun _ _ => rfl⟩
        simp [s18BlockSumR, s18BlockK, s18BlockSumA]
      | cons _ _ => simp [s18ChainPlus] at hch
  | cons p rest ih =>
    rcases p with ⟨r0, e0⟩
    cases us with
    | nil => simp [s18ChainPlus] at hch
    | cons u0 rest_u =>
      cases rest_u with
      | nil => simp [s18ChainPlus] at hch
      | cons u1 us' =>
        simp only [s18ChainPlus] at hch
        rcases hch with ⟨hu0, hstep0, hrest⟩
        have hv_rest : s18BlockValid rLast rest :=
          ⟨hvalid.1, fun q hq => hvalid.2 q (List.mem_cons_of_mem _ hq)⟩
        have hp0 := hvalid.2 (r0, e0) (List.mem_cons_self _ _)
        have hr0 : 1 ≤ r0 := hp0.1
        have he0 : 1 ≤ e0 := hp0.2
        obtain ⟨u1', uB, hh, hl, hu1', huB, hid_rest, hiter_rest⟩ := ih (u1 :: us') hv_rest hrest
        simp only [List.head?_cons, Option.some.injEq] at hh
        rw [← hh] at hu1' hid_rest hiter_rest
        have hlast : (u0 :: u1 :: us').getLast? = some uB := by
          simpa [List.getLast?_cons] using hl
        refine ⟨u0, uB, rfl, hlast, hu0, huB, ?_, ?_⟩
        · have hid0 : 3 ^ (r0 + s18BlockSumR rest) * u0 +
              3 ^ s18BlockSumR rest * (2 ^ e0 - 1) =
              2 ^ (s18BlockNextR rLast rest + e0) * (3 ^ s18BlockSumR rest * u1) := by
            calc 3 ^ (r0 + s18BlockSumR rest) * u0 + 3 ^ s18BlockSumR rest * (2 ^ e0 - 1)
                = 3 ^ s18BlockSumR rest * (3 ^ r0 * u0 + (2 ^ e0 - 1)) := by
                  rw [Nat.pow_add, Nat.mul_add]; ac_rfl
              _ = 3 ^ s18BlockSumR rest * (2 ^ (s18BlockNextR rLast rest + e0) * u1) := by
                  rw [hstep0]
              _ = 2 ^ (s18BlockNextR rLast rest + e0) * (3 ^ s18BlockSumR rest * u1) := by ac_rfl
          have hid1 : 2 ^ (s18BlockNextR rLast rest + e0) * (3 ^ s18BlockSumR rest * u1) +
              2 ^ (s18BlockNextR rLast rest + e0) * s18BlockK rLast rest =
              2 ^ ((s18BlockNextR rLast rest + e0) + s18BlockSumA rLast rest) * uB := by
            calc 2 ^ (s18BlockNextR rLast rest + e0) * (3 ^ s18BlockSumR rest * u1) +
                  2 ^ (s18BlockNextR rLast rest + e0) * s18BlockK rLast rest
                = 2 ^ (s18BlockNextR rLast rest + e0) *
                    (3 ^ s18BlockSumR rest * u1 + s18BlockK rLast rest) := by
                  rw [Nat.mul_add]
              _ = 2 ^ (s18BlockNextR rLast rest + e0) * (2 ^ s18BlockSumA rLast rest * uB) := by
                  rw [hid_rest]
              _ = 2 ^ ((s18BlockNextR rLast rest + e0) + s18BlockSumA rLast rest) * uB := by
                  rw [Nat.pow_add 2 (s18BlockNextR rLast rest + e0) (s18BlockSumA rLast rest), Nat.mul_assoc]
          simp only [s18BlockSumR, s18BlockK, s18BlockSumA]
          omega
        · intro _ huB_odd
          have hr1 : 1 ≤ s18BlockNextR rLast rest := by
            cases rest with
            | nil => exact hvalid.1
            | cons q _ => exact (hv_rest.2 q (List.mem_cons_self _ _)).1
          have hstep_t : 3 ^ r0 * u0 - 1 =
              2 ^ e0 * (2 ^ s18BlockNextR rLast rest * u1 - 1) := by
            have h2rn : 2 ≤ 2 ^ s18BlockNextR rLast rest * u1 := by
              have h2r : 2 ≤ 2 ^ s18BlockNextR rLast rest :=
                Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hr1)
              exact Nat.le_trans h2r (Nat.le_mul_of_pos_right _ hu1')
            have h2e_mul : 2 ^ e0 * (2 ^ s18BlockNextR rLast rest * u1 - 1) + 2 ^ e0 =
                2 ^ (s18BlockNextR rLast rest + e0) * u1 := by
              calc 2 ^ e0 * (2 ^ s18BlockNextR rLast rest * u1 - 1) + 2 ^ e0
                  = 2 ^ e0 * ((2 ^ s18BlockNextR rLast rest * u1 - 1) + 1) := by
                    rw [Nat.mul_add, Nat.mul_one]
                _ = 2 ^ e0 * (2 ^ s18BlockNextR rLast rest * u1) := by
                    have hsub : 2 ^ s18BlockNextR rLast rest * u1 - 1 + 1 =
                        2 ^ s18BlockNextR rLast rest * u1 := by omega
                    rw [hsub]
                _ = 2 ^ (s18BlockNextR rLast rest + e0) * u1 := by
                    rw [Nat.pow_add]; ac_rfl
            have h2e_ge : 1 ≤ 2 ^ e0 := s18O_pow2_pos e0
            have h3ru_ge : 1 ≤ 3 ^ r0 * u0 := Nat.mul_pos (s18O_pow3_pos r0) hu0
            omega
          have hu1_odd : u1 % 2 = 1 := by
            cases rest with
            | nil =>
              cases us' with
              | nil =>
                simp only [List.getLast?_singleton, Option.some.injEq] at hl
                rw [hl]; exact huB_odd
              | cons _ _ => simp [s18ChainPlus] at hrest
            | cons q rest' =>
              rcases q with ⟨r1, e1⟩
              have hv_q := hv_rest.2 (r1, e1) (List.mem_cons_self _ _)
              have hkl := s18BlockK_odd_and_lower hv_rest.1 hv_q.1 hv_q.2
                (fun z hz => hv_rest.2 z (List.mem_cons_of_mem _ hz))
              have hA_pos : 1 ≤ s18BlockSumA rLast ((r1, e1) :: rest') := by
                have hne : 1 ≤ s18BlockNextR rLast rest' + e1 := by omega
                simp only [s18BlockSumA]; omega
              have h2A_even : 2 ^ s18BlockSumA rLast ((r1, e1) :: rest') % 2 = 0 := by
                have hs : s18BlockSumA rLast ((r1, e1) :: rest') =
                    (s18BlockSumA rLast ((r1, e1) :: rest') - 1) + 1 := by omega
                have h2 : 2 ^ s18BlockSumA rLast ((r1, e1) :: rest') =
                    2 * 2 ^ (s18BlockSumA rLast ((r1, e1) :: rest') - 1) := by
                  conv => lhs; rw [hs, Nat.pow_succ, Nat.mul_comm]
                omega
              have h3odd := s18O_pow3_odd (s18BlockSumR ((r1, e1) :: rest'))
              have hmod : (3 ^ s18BlockSumR ((r1, e1) :: rest') * u1 +
                  s18BlockK rLast ((r1, e1) :: rest')) % 2 = 0 := by
                rw [hid_rest, Nat.mul_mod, h2A_even]; simp
              have hodd_k : s18BlockK rLast ((r1, e1) :: rest') % 2 = 1 := hkl.1
              have h3u_odd : (3 ^ s18BlockSumR ((r1, e1) :: rest') * u1) % 2 = 1 := by omega
              rw [Nat.mul_mod, h3odd] at h3u_odd
              omega
          have hiter0 := (nogo18_adjacent_odd_block_identity hr0 hu0 he0 hr1 hu1' hstep_t).1
          have hiter1 := hiter_rest hu1_odd huB_odd
          have hsum_re : s18BlockSumR ((r0, e0) :: rest) + s18BlockSumE ((r0, e0) :: rest) =
              (r0 + e0) + (s18BlockSumR rest + s18BlockSumE rest) := by
            simp [s18BlockSumR, s18BlockSumE]; omega
          simp only [s18BlockNextR]
          rw [hsum_re, s18O_iterT_add, hiter0, hiter1]

private theorem s18ChainMinus_elim (rLast : Nat) (steps : List (Nat × Nat)) (us : List Nat)
    (hvalid : s18BlockValid rLast steps) (hch : s18ChainMinus rLast steps us) :
    ∃ u0 uB, us.head? = some u0 ∧ us.getLast? = some uB ∧ 1 ≤ u0 ∧ 1 ≤ uB ∧
      3 ^ s18BlockSumR steps * u0 =
        2 ^ s18BlockSumA rLast steps * uB + s18BlockK rLast steps ∧
      (∀ (_huB_odd : uB % 2 = 1),
        iterTMinus (s18BlockSumR steps + s18BlockSumE steps)
          (2 ^ s18BlockNextR rLast steps * u0 + 1) = 2 ^ rLast * uB + 1) := by
  induction steps generalizing us with
  | nil =>
    cases us with
    | nil => simp [s18ChainMinus] at hch
    | cons u rest_u =>
      cases rest_u with
      | nil =>
        simp only [s18ChainMinus] at hch
        refine ⟨u, u, rfl, rfl, hch, hch, ?_, fun _ => rfl⟩
        simp [s18BlockSumR, s18BlockK, s18BlockSumA]
      | cons _ _ => simp [s18ChainMinus] at hch
  | cons p rest ih =>
    rcases p with ⟨r0, e0⟩
    cases us with
    | nil => simp [s18ChainMinus] at hch
    | cons u0 rest_u =>
      cases rest_u with
      | nil => simp [s18ChainMinus] at hch
      | cons u1 us' =>
        simp only [s18ChainMinus] at hch
        rcases hch with ⟨hu0, hstep0, hrest⟩
        have hv_rest : s18BlockValid rLast rest :=
          ⟨hvalid.1, fun q hq => hvalid.2 q (List.mem_cons_of_mem _ hq)⟩
        have hp0 := hvalid.2 (r0, e0) (List.mem_cons_self _ _)
        have hr0 : 1 ≤ r0 := hp0.1
        have he0 : 1 ≤ e0 := hp0.2
        obtain ⟨u1', uB, hh, hl, hu1', huB, hid_rest, hiter_rest⟩ := ih (u1 :: us') hv_rest hrest
        simp only [List.head?_cons, Option.some.injEq] at hh
        rw [← hh] at hu1' hid_rest hiter_rest
        have hlast : (u0 :: u1 :: us').getLast? = some uB := by
          simpa [List.getLast?_cons] using hl
        refine ⟨u0, uB, rfl, hlast, hu0, huB, ?_, ?_⟩
        · have hid0 : 3 ^ (r0 + s18BlockSumR rest) * u0 =
              2 ^ (s18BlockNextR rLast rest + e0) * (3 ^ s18BlockSumR rest * u1) +
              3 ^ s18BlockSumR rest * (2 ^ e0 - 1) := by
            calc 3 ^ (r0 + s18BlockSumR rest) * u0
                = 3 ^ s18BlockSumR rest * (3 ^ r0 * u0) := by
                  rw [Nat.pow_add]; ac_rfl
              _ = 3 ^ s18BlockSumR rest *
                    (2 ^ (s18BlockNextR rLast rest + e0) * u1 + (2 ^ e0 - 1)) := by
                  rw [hstep0]
              _ = 2 ^ (s18BlockNextR rLast rest + e0) * (3 ^ s18BlockSumR rest * u1) +
                    3 ^ s18BlockSumR rest * (2 ^ e0 - 1) := by
                  rw [Nat.mul_add]; ac_rfl
          have hid1 : 2 ^ (s18BlockNextR rLast rest + e0) * (3 ^ s18BlockSumR rest * u1) =
              2 ^ ((s18BlockNextR rLast rest + e0) + s18BlockSumA rLast rest) * uB +
              2 ^ (s18BlockNextR rLast rest + e0) * s18BlockK rLast rest := by
            calc 2 ^ (s18BlockNextR rLast rest + e0) * (3 ^ s18BlockSumR rest * u1)
                = 2 ^ (s18BlockNextR rLast rest + e0) *
                    (2 ^ s18BlockSumA rLast rest * uB + s18BlockK rLast rest) := by
                  rw [hid_rest]
              _ = 2 ^ ((s18BlockNextR rLast rest + e0) + s18BlockSumA rLast rest) * uB +
                    2 ^ (s18BlockNextR rLast rest + e0) * s18BlockK rLast rest := by
                  rw [Nat.mul_add, Nat.pow_add 2 (s18BlockNextR rLast rest + e0) (s18BlockSumA rLast rest), Nat.mul_assoc]
          simp only [s18BlockSumR, s18BlockK, s18BlockSumA]
          omega
        · intro huB_odd
          have hr1 : 1 ≤ s18BlockNextR rLast rest := by
            cases rest with
            | nil => exact hvalid.1
            | cons q _ => exact (hv_rest.2 q (List.mem_cons_self _ _)).1
          have hstep_t : 3 ^ r0 * u0 + 1 =
              2 ^ e0 * (2 ^ s18BlockNextR rLast rest * u1 + 1) := by
            have h2e_mul : 2 ^ e0 * (2 ^ s18BlockNextR rLast rest * u1 + 1) =
                2 ^ (s18BlockNextR rLast rest + e0) * u1 + 2 ^ e0 := by
              rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]; ac_rfl
            have h2e_ge : 1 ≤ 2 ^ e0 := s18O_pow2_pos e0
            omega
          have hiter0 := (nogo18_mirror_odd_block_identity hr1 hu1' hstep_t).1
          have hiter1 := hiter_rest huB_odd
          have hsum_re : s18BlockSumR ((r0, e0) :: rest) + s18BlockSumE ((r0, e0) :: rest) =
              (r0 + e0) + (s18BlockSumR rest + s18BlockSumE rest) := by
            simp [s18BlockSumR, s18BlockSumE]; omega
          simp only [s18BlockNextR]
          rw [hsum_re, s18O_iterTMinus_add, hiter0, hiter1]

private theorem s18_pow2_mod3_dichotomy (e : Nat) :
    (e % 2 = 1 → 2 ^ e % 3 = 2) ∧ (e % 2 = 0 → 2 ^ e % 3 = 1) := by
  induction e with
  | zero => exact ⟨fun h => by omega, fun _ => by decide⟩
  | succ e ih =>
    constructor
    · intro h
      have he : e % 2 = 0 := by omega
      rw [Nat.pow_succ, Nat.mul_mod, ih.2 he]
    · intro h
      have ho : e % 2 = 1 := by omega
      rw [Nat.pow_succ, Nat.mul_mod, ih.1 ho]

private theorem s18_three_adic_step_dichotomy {r u e a uNext : Nat}
    (hr : 1 ≤ r) (_he : 1 ≤ e) (ha : e + 1 ≤ a) (hle : u < 2 ^ a)
    (hplus_or_minus :
      (3 ^ r * u + (2 ^ e - 1) = 2 ^ a * uNext) ∨
      (3 ^ r * u = 2 ^ a * uNext + (2 ^ e - 1))) :
    (e % 2 = 1 → ¬ 3 ∣ uNext) ∧
    (e % 2 = 0 → 3 ∣ uNext) ∧
    uNext < 2 * 3 ^ r := by
  have h2e_pos : 1 ≤ 2 ^ e := s18O_pow2_pos e
  have h3r_div3 : 3 ∣ 3 ^ r := by
    have hs : r = (r - 1) + 1 := by omega
    refine ⟨3 ^ (r - 1), ?_⟩
    conv => lhs; rw [hs, Nat.pow_succ, Nat.mul_comm]
  have h3r_u_mod3 : (3 ^ r * u) % 3 = 0 := by
    rcases h3r_div3 with ⟨q, hq⟩
    rw [hq, Nat.mul_assoc, Nat.mul_mod_right]
  have h2a_mod3 : (2 ^ a) % 3 = 1 ∨ (2 ^ a) % 3 = 2 := by
    by_cases ha2 : a % 2 = 0
    · exact Or.inl ((s18_pow2_mod3_dichotomy a).2 ha2)
    · exact Or.inr ((s18_pow2_mod3_dichotomy a).1 (by omega))
  have hnot3 : ∀ x : Nat, (2 ^ a * x) % 3 ≠ 0 → ¬ 3 ∣ x := by
    intro x hmod ⟨q, hq⟩
    rw [hq, Nat.mul_left_comm, Nat.mul_mod_right] at hmod
    exact hmod rfl
  have h3dvd : ∀ x : Nat, (2 ^ a * x) % 3 = 0 → 3 ∣ x := by
    intro x hmod
    rcases h2a_mod3 with h1 | h2
    · have : (2 ^ a * x) % 3 = (1 * (x % 3)) % 3 := by rw [Nat.mul_mod, h1]
      rw [hmod] at this
      exact ⟨x / 3, by omega⟩
    · have : (2 ^ a * x) % 3 = (2 * (x % 3)) % 3 := by rw [Nat.mul_mod, h2]
      rw [hmod] at this
      exact ⟨x / 3, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro he_odd
    have hm2 := (s18_pow2_mod3_dichotomy e).1 he_odd
    have hme_mod : (2 ^ e - 1) % 3 = 1 := by omega
    rcases hplus_or_minus with hp | hm
    · have h2au : (2 ^ a * uNext) % 3 ≠ 0 := by
        have : (2 ^ a * uNext) % 3 = (3 ^ r * u + (2 ^ e - 1)) % 3 := congrArg (· % 3) hp.symm
        rw [Nat.add_mod, h3r_u_mod3, hme_mod] at this
        omega
      exact hnot3 uNext h2au
    · have h2au : (2 ^ a * uNext) % 3 ≠ 0 := by
        have hmod_eq := congrArg (· % 3) hm
        dsimp only at hmod_eq
        rw [h3r_u_mod3, Nat.add_mod, hme_mod] at hmod_eq
        omega
      exact hnot3 uNext h2au
  · intro he_even
    have hm1 := (s18_pow2_mod3_dichotomy e).2 he_even
    have hme_mod : (2 ^ e - 1) % 3 = 0 := by omega
    rcases hplus_or_minus with hp | hm
    · have h2au : (2 ^ a * uNext) % 3 = 0 := by
        have hmod_eq := congrArg (· % 3) hp.symm
        dsimp only at hmod_eq
        rw [Nat.add_mod, h3r_u_mod3, hme_mod] at hmod_eq
        simpa using hmod_eq
      exact h3dvd uNext h2au
    · have h2au : (2 ^ a * uNext) % 3 = 0 := by
        have hmod_eq := congrArg (· % 3) hm
        dsimp only at hmod_eq
        rw [h3r_u_mod3, Nat.add_mod, hme_mod] at hmod_eq
        omega
      exact h3dvd uNext h2au
  · have h2a_pos : 0 < 2 ^ a := s18O_pow2_pos a
    have h2e_lt : 2 ^ e - 1 < 2 ^ a := by
      have : 2 ^ e < 2 ^ a := by
        have hs : a = e + (a - e) := by omega
        have h2d : 2 ≤ 2 ^ (a - e) :=
          Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
        rw [hs, Nat.pow_add]
        have hpe := s18O_pow2_pos e
        calc 2 ^ e = 2 ^ e * 1 := (Nat.mul_one _).symm
          _ < 2 ^ e * 2 ^ (a - e) := Nat.mul_lt_mul_of_pos_left (by omega) hpe
      omega
    have h3r_pos : 1 ≤ 3 ^ r := s18O_pow3_pos r
    have hmul : 2 ^ a * uNext < 2 ^ a * (2 * 3 ^ r) := by
      rcases hplus_or_minus with hp | hm
      · have h1 : 3 ^ r * u < 3 ^ r * 2 ^ a := Nat.mul_lt_mul_of_pos_left hle h3r_pos
        calc 2 ^ a * uNext = 3 ^ r * u + (2 ^ e - 1) := hp.symm
          _ < 3 ^ r * 2 ^ a + 2 ^ a := Nat.add_lt_add h1 h2e_lt
          _ = 2 ^ a * (3 ^ r + 1) := by rw [Nat.mul_add, Nat.mul_one]; ac_rfl
          _ ≤ 2 ^ a * (2 * 3 ^ r) := Nat.mul_le_mul_left _ (by omega)
      · have h1 : 3 ^ r * u < 3 ^ r * 2 ^ a := Nat.mul_lt_mul_of_pos_left hle h3r_pos
        have h2 : 2 ^ a * uNext ≤ 3 ^ r * u := by omega
        have h3 : 3 ^ r * 2 ^ a < 2 ^ a * (2 * 3 ^ r) := by
          have : 3 ^ r < 2 * 3 ^ r := by omega
          calc 3 ^ r * 2 ^ a = 2 ^ a * 3 ^ r := Nat.mul_comm _ _
            _ < 2 ^ a * (2 * 3 ^ r) := Nat.mul_lt_mul_of_pos_left this h2a_pos
        exact Nat.lt_of_le_of_lt (Nat.le_trans h2 (Nat.le_of_lt h1)) h3
    exact Nat.lt_of_mul_lt_mul_left hmul

/-- **Track O (`No-Go #26` Part 1): Multi-Block Algebraic Elimination, Prefix Collapse,
    Archimedean Gap Non-Shrinkage, and Dual `3`-Adic Valuation Lock (`46O` §§1, 3.3)**. -/
theorem nogo26_multiblock_elimination_and_3adic_lock :
    (∀ (rLast : Nat) (steps : List (Nat × Nat)) (us : List Nat),
      s18BlockValid rLast steps → s18ChainPlus rLast steps us →
      ∃ u0 uB, us.head? = some u0 ∧ us.getLast? = some uB ∧ 1 ≤ u0 ∧ 1 ≤ uB ∧
        ((3 ^ s18BlockSumR steps * u0 : Int) - (2 ^ s18BlockSumA rLast steps * uB : Int) =
          -(s18BlockK rLast steps : Int)) ∧
        (∀ m : Nat, m ≤ steps.length →
          let pref := steps.take m
          let suff := steps.drop m
          s18BlockK rLast steps =
            3 ^ s18BlockSumR suff * s18BlockK (s18BlockNextR rLast suff) pref +
              2 ^ s18BlockSumA (s18BlockNextR rLast suff) pref * s18BlockK rLast suff) ∧
        (∀ r0 e0 rest, steps = (r0, e0) :: rest →
          s18BlockK rLast steps % 2 = 1 ∧
          3 ^ (s18BlockSumR steps - r0) * (2 ^ e0 - 1) ≤ s18BlockK rLast steps ∧
          (2 ^ e0 - 1) * (3 ^ s18BlockSumR steps * u0) ≤
            3 ^ r0 * u0 * s18BlockK rLast steps) ∧
        (u0 % 2 = 1 → uB % 2 = 1 →
          iterT (s18BlockSumR steps + s18BlockSumE steps)
            (2 ^ s18BlockNextR rLast steps * u0 - 1) = 2 ^ rLast * uB - 1)) ∧
    (∀ (rLast : Nat) (steps : List (Nat × Nat)) (us : List Nat),
      s18BlockValid rLast steps → s18ChainMinus rLast steps us →
      ∃ u0 uB, us.head? = some u0 ∧ us.getLast? = some uB ∧ 1 ≤ u0 ∧ 1 ≤ uB ∧
        ((3 ^ s18BlockSumR steps * u0 : Int) - (2 ^ s18BlockSumA rLast steps * uB : Int) =
          (s18BlockK rLast steps : Int)) ∧
        (uB % 2 = 1 →
          iterTMinus (s18BlockSumR steps + s18BlockSumE steps)
            (2 ^ s18BlockNextR rLast steps * u0 + 1) = 2 ^ rLast * uB + 1)) ∧
    (∀ {r u e a uNext : Nat},
      1 ≤ r → 1 ≤ e → e + 1 ≤ a → u < 2 ^ a →
      ((3 ^ r * u + (2 ^ e - 1) = 2 ^ a * uNext) ∨
       (3 ^ r * u = 2 ^ a * uNext + (2 ^ e - 1))) →
      (e % 2 = 1 → ¬ 3 ∣ uNext) ∧ (e % 2 = 0 → 3 ∣ uNext) ∧ uNext < 2 * 3 ^ r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro rLast steps us hvalid hch
    obtain ⟨u0, uB, hh, hl, hu0, huB, hid, hiter⟩ := s18ChainPlus_elim rLast steps us hvalid hch
    refine ⟨u0, uB, hh, hl, hu0, huB, ?_, ?_, ?_, hiter⟩
    · have hcast : ((3 ^ s18BlockSumR steps * u0 + s18BlockK rLast steps : Nat) : Int) =
          ((2 ^ s18BlockSumA rLast steps * uB : Nat) : Int) := congrArg Int.ofNat hid
      simp only [Int.ofNat_add, Int.ofNat_mul, s18O_int_pow_cast] at hcast
      have hcast' : (3 : Int) ^ s18BlockSumR steps * (u0 : Int) + (s18BlockK rLast steps : Int) =
          (2 : Int) ^ s18BlockSumA rLast steps * (uB : Int) := by
        simpa using hcast
      omega
    · intro m _
      dsimp only
      have hsplit : steps = steps.take m ++ steps.drop m := (List.take_append_drop m steps).symm
      conv => lhs; rw [hsplit]
      exact s18BlockK_append rLast (steps.take m) (steps.drop m)
    · intro r0 e0 rest heq
      subst heq
      have hp0 := hvalid.2 (r0, e0) (List.mem_cons_self _ _)
      have hkl := s18BlockK_odd_and_lower hvalid.1 hp0.1 hp0.2
        (fun q hq => hvalid.2 q (List.mem_cons_of_mem _ hq))
      refine ⟨hkl.1, hkl.2, ?_⟩
      have hmul : (3 ^ (s18BlockSumR ((r0, e0) :: rest) - r0) * (2 ^ e0 - 1)) * (3 ^ r0 * u0) ≤
          s18BlockK rLast ((r0, e0) :: rest) * (3 ^ r0 * u0) :=
        Nat.mul_le_mul_right _ hkl.2
      have hpow : 3 ^ (s18BlockSumR ((r0, e0) :: rest) - r0) * 3 ^ r0 =
          3 ^ s18BlockSumR ((r0, e0) :: rest) := by
        rw [← Nat.pow_add]
        congr 1
        simp [s18BlockSumR]
      calc (2 ^ e0 - 1) * (3 ^ s18BlockSumR ((r0, e0) :: rest) * u0)
          = (2 ^ e0 - 1) * (3 ^ (s18BlockSumR ((r0, e0) :: rest) - r0) * 3 ^ r0 * u0) := by
            rw [hpow]
        _ = (3 ^ (s18BlockSumR ((r0, e0) :: rest) - r0) * (2 ^ e0 - 1)) * (3 ^ r0 * u0) := by
            ac_rfl
        _ ≤ s18BlockK rLast ((r0, e0) :: rest) * (3 ^ r0 * u0) := hmul
        _ = 3 ^ r0 * u0 * s18BlockK rLast ((r0, e0) :: rest) := Nat.mul_comm _ _
  · intro rLast steps us hvalid hch
    obtain ⟨u0, uB, hh, hl, hu0, huB, hid, hiter⟩ := s18ChainMinus_elim rLast steps us hvalid hch
    refine ⟨u0, uB, hh, hl, hu0, huB, ?_, hiter⟩
    have hcast : ((3 ^ s18BlockSumR steps * u0 : Nat) : Int) =
        ((2 ^ s18BlockSumA rLast steps * uB + s18BlockK rLast steps : Nat) : Int) :=
      congrArg Int.ofNat hid
    simp only [Int.ofNat_add, Int.ofNat_mul, s18O_int_pow_cast] at hcast
    have hcast' : (3 : Int) ^ s18BlockSumR steps * (u0 : Int) =
        (2 : Int) ^ s18BlockSumA rLast steps * (uB : Int) + (s18BlockK rLast steps : Int) := by
      simpa using hcast
    omega
  · intro r u e a uNext hr he ha hle hstep
    exact s18_three_adic_step_dichotomy hr he ha hle hstep

def s18InvPow2 (x : Nat) : Nat → Nat
  | 0 => 0
  | 1 => 1
  | k + 1 =>
      let inv := s18InvPow2 x k
      if (x * inv) % 2 ^ (k + 1) = 1 then inv else inv + 2 ^ k

private theorem s18InvPow2_spec (x : Nat) (hx : x % 2 = 1) : ∀ k : Nat, 1 ≤ k →
    s18InvPow2 x k < 2 ^ k ∧ (x * s18InvPow2 x k) % 2 ^ k = 1 := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [s18InvPow2, Nat.pow_one, Nat.mul_one]
      exact ⟨by decide, by omega⟩
    | succ k' =>
      have hk1 : 1 ≤ k' + 1 := by omega
      obtain ⟨hlt, hmod⟩ := ih hk1
      let inv := s18InvPow2 x (k' + 1)
      have hdiv : x * inv = 2 ^ (k' + 1) * ((x * inv) / 2 ^ (k' + 1)) + 1 := by
        have hd := Nat.div_add_mod (x * inv) (2 ^ (k' + 1))
        rw [hmod] at hd
        exact hd.symm
      have hpow_succ : 2 ^ (k' + 2) = 2 * 2 ^ (k' + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      by_cases h1 : (x * inv) % 2 ^ (k' + 2) = 1
      · simp only [s18InvPow2]
        change (if (x * inv) % 2 ^ (k' + 2) = 1 then inv else inv + 2 ^ (k' + 1)) < 2 ^ (k' + 2) ∧
          (x * if (x * inv) % 2 ^ (k' + 2) = 1 then inv else inv + 2 ^ (k' + 1)) % 2 ^ (k' + 2) = 1
        simp only [h1, ↓reduceIte]
        exact ⟨by omega, trivial⟩
      · have hq_odd : ((x * inv) / 2 ^ (k' + 1)) % 2 = 1 := by
          let q := (x * inv) / 2 ^ (k' + 1)
          have hq2 : x * inv = 2 ^ (k' + 2) * (q / 2) + ((q % 2) * 2 ^ (k' + 1) + 1) := by
            have hqsplit : 2 * (q / 2) + q % 2 = q := Nat.div_add_mod q 2
            calc x * inv = 2 ^ (k' + 1) * q + 1 := hdiv
              _ = 2 ^ (k' + 1) * (2 * (q / 2) + q % 2) + 1 := by
                  conv => lhs; arg 1; arg 2; rw [← hqsplit]
              _ = 2 ^ (k' + 2) * (q / 2) + ((q % 2) * 2 ^ (k' + 1) + 1) := by
                  rw [hpow_succ, Nat.mul_add]; ac_rfl
          have hrem_lt : q % 2 * 2 ^ (k' + 1) + 1 < 2 ^ (k' + 2) := by
            have hqlt : q % 2 ≤ 1 := by omega
            have h2p : 2 ≤ 2 ^ (k' + 1) :=
              Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hk1)
            have : q % 2 * 2 ^ (k' + 1) ≤ 1 * 2 ^ (k' + 1) := Nat.mul_le_mul_right _ hqlt
            omega
          have hmod_val : (x * inv) % 2 ^ (k' + 2) = q % 2 * 2 ^ (k' + 1) + 1 := by
            rw [hq2, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
          have hq0 : q % 2 ≠ 0 := by
            intro hz
            rw [hz, Nat.zero_mul, Nat.zero_add] at hmod_val
            exact h1 hmod_val
          omega
        have hadd_mod : (x * (inv + 2 ^ (k' + 1))) % 2 ^ (k' + 2) = 1 := by
          let q := (x * inv) / 2 ^ (k' + 1)
          have hfac : x * (inv + 2 ^ (k' + 1)) = 2 ^ (k' + 1) * (q + x) + 1 := by
            calc x * (inv + 2 ^ (k' + 1)) = x * inv + 2 ^ (k' + 1) * x := by
                  rw [Nat.mul_add, Nat.mul_comm x (2 ^ (k' + 1))]
              _ = (2 ^ (k' + 1) * q + 1) + 2 ^ (k' + 1) * x := by rw [hdiv]
              _ = 2 ^ (k' + 1) * (q + x) + 1 := by rw [Nat.mul_add]; omega
          have hqx_even : (q + x) % 2 = 0 := by omega
          have hqx2 : q + x = 2 * ((q + x) / 2) := by omega
          have hmod2 : x * (inv + 2 ^ (k' + 1)) = 2 ^ (k' + 2) * ((q + x) / 2) + 1 := by
            calc x * (inv + 2 ^ (k' + 1)) = 2 ^ (k' + 1) * (q + x) + 1 := hfac
              _ = 2 ^ (k' + 1) * (2 * ((q + x) / 2)) + 1 := by
                  conv => lhs; arg 1; arg 2; rw [hqx2]
              _ = 2 ^ (k' + 2) * ((q + x) / 2) + 1 := by rw [hpow_succ]; ac_rfl
          have h1lt : 1 < 2 ^ (k' + 2) := by
            have : 4 ≤ 2 ^ (k' + 2) :=
              Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
            omega
          rw [hmod2, Nat.mul_add_mod, Nat.mod_eq_of_lt h1lt]
        simp only [s18InvPow2]
        change (if (x * inv) % 2 ^ (k' + 2) = 1 then inv else inv + 2 ^ (k' + 1)) < 2 ^ (k' + 2) ∧
          (x * if (x * inv) % 2 ^ (k' + 2) = 1 then inv else inv + 2 ^ (k' + 1)) % 2 ^ (k' + 2) = 1
        simp only [h1, ↓reduceIte]
        exact ⟨by omega, hadd_mod⟩

private theorem s18O_dvd_pow2_of_odd_mul : ∀ (a x y : Nat),
    x % 2 = 1 → 2 ^ a ∣ x * y → 2 ^ a ∣ y := by
  intro a
  induction a with
  | zero => intro _ y _ _; simp
  | succ a ih =>
    intro x y hx ⟨q, hq⟩
    have h2xy : (x * y) % 2 = 0 := by
      rw [hq, Nat.pow_succ, show 2 ^ a * 2 * q = 2 * (2 ^ a * q) by ac_rfl, Nat.mul_mod_right]
    have hy2 : y % 2 = 0 := by
      rw [Nat.mul_mod, hx] at h2xy; omega
    have hy_eq : y = 2 * (y / 2) := by omega
    have ha : 2 ^ a ∣ x * (y / 2) := by
      refine ⟨q, ?_⟩
      have hmul : 2 * (x * (y / 2)) = 2 * (2 ^ a * q) := by
        calc 2 * (x * (y / 2)) = x * (2 * (y / 2)) := by ac_rfl
          _ = x * y := by rw [← hy_eq]
          _ = 2 ^ (a + 1) * q := hq
          _ = (2 ^ a * 2) * q := by rw [Nat.pow_succ]
          _ = 2 * (2 ^ a * q) := by ac_rfl
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hmul
    obtain ⟨q', hq'⟩ := ih x (y / 2) hx ha
    refine ⟨q', ?_⟩
    calc y = 2 * (y / 2) := hy_eq
      _ = 2 * (2 ^ a * q') := by rw [hq']
      _ = 2 ^ (a + 1) * q' := by rw [Nat.pow_succ]; ac_rfl

private theorem s18InvPow2_unique {x A y : Nat} (hx : x % 2 = 1) (hA : 1 ≤ A)
    (hy : y < 2 ^ A) (hmod : (x * y) % 2 ^ A = 1) : s18InvPow2 x A = y := by
  have hspec := s18InvPow2_spec x hx A hA
  have hdvd_diff : ∀ a b : Nat, a ≤ b → b < 2 ^ A →
      (x * a) % 2 ^ A = 1 → (x * b) % 2 ^ A = 1 → a = b := by
    intro a b hab hb ha_m hb_m
    have hdm : x * (b - a) % 2 ^ A = 0 := by
      have heq : x * (b - a) + x * a = x * b := by rw [← Nat.mul_add]; congr 1; omega
      have h1 := congrArg (· % 2 ^ A) heq
      dsimp only at h1
      rw [Nat.add_mod, ha_m, hb_m] at h1
      have hlt : x * (b - a) % 2 ^ A < 2 ^ A := Nat.mod_lt _ (s18O_pow2_pos A)
      have h1_lt : 1 < 2 ^ A :=
        Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) hA)
      by_cases hsum : x * (b - a) % 2 ^ A + 1 < 2 ^ A
      · rw [Nat.mod_eq_of_lt hsum] at h1; omega
      · have heq2 : x * (b - a) % 2 ^ A + 1 = 2 ^ A := by omega
        rw [heq2, Nat.mod_self] at h1; omega
    have hd : 2 ^ A ∣ x * (b - a) := Nat.dvd_of_mod_eq_zero hdm
    have hd2 : 2 ^ A ∣ b - a := s18O_dvd_pow2_of_odd_mul A x (b - a) hx hd
    rcases hd2 with ⟨q, hq⟩
    have hq0 : q = 0 := by
      cases q with
      | zero => rfl
      | succ q' =>
        have h2 : 2 ^ A * 1 ≤ 2 ^ A * (q' + 1) := Nat.mul_le_mul_left _ (by omega)
        omega
    rw [hq0, Nat.mul_zero] at hq
    omega
  by_cases hle : s18InvPow2 x A ≤ y
  · exact hdvd_diff _ _ hle hy hspec.2 hmod
  · exact (hdvd_diff _ _ (by omega) hspec.1 hmod hspec.2).symm

def s18LiftU0 (rLast : Nat) (steps : List (Nat × Nat)) : Nat :=
  let S := s18BlockSumR steps
  let A := s18BlockSumA rLast steps
  let K := s18BlockK rLast steps
  let inv := s18InvPow2 (3 ^ S) A
  let uBase := ((2 ^ A - K % 2 ^ A) * inv) % 2 ^ A
  let u0 := if uBase = 0 then 2 ^ A else uBase
  let uB0 := (3 ^ S * u0 + K) / 2 ^ A
  if uB0 % 2 = 1 then u0 else u0 + 2 ^ A

private theorem s18Lift_chain_recover (rLast : Nat) (steps : List (Nat × Nat))
    (hvalid : s18BlockValid rLast steps) (hne : steps ≠ []) :
    ∀ u0 uB : Nat, 1 ≤ u0 → 1 ≤ uB → uB % 2 = 1 →
      3 ^ s18BlockSumR steps * u0 + s18BlockK rLast steps = 2 ^ s18BlockSumA rLast steps * uB →
      ∃ us : List Nat, us.head? = some u0 ∧ us.getLast? = some uB ∧
        s18ChainPlus rLast steps us := by
  induction steps with
  | nil => exact absurd rfl hne
  | cons p rest ih =>
    rcases p with ⟨r0, e0⟩
    intro u0 uB hu0 huB huB_odd hid
    cases rest with
    | nil =>
      refine ⟨[u0, uB], rfl, rfl, hu0, ?_, huB⟩
      simp only [s18BlockSumR, s18BlockK, s18BlockSumA, s18BlockNextR, Nat.add_zero] at hid ⊢
      omega
    | cons q rest' =>
      let r1 := s18BlockNextR rLast (q :: rest')
      let a0 := r1 + e0
      have hS_eq : s18BlockSumR ((r0, e0) :: q :: rest') = r0 + s18BlockSumR (q :: rest') := rfl
      have hA_eq : s18BlockSumA rLast ((r0, e0) :: q :: rest') =
          a0 + s18BlockSumA rLast (q :: rest') := rfl
      have hK_eq : s18BlockK rLast ((r0, e0) :: q :: rest') =
          3 ^ s18BlockSumR (q :: rest') * (2 ^ e0 - 1) +
            2 ^ a0 * s18BlockK rLast (q :: rest') := rfl
      have hdvd_mul : 2 ^ a0 ∣ 3 ^ s18BlockSumR (q :: rest') * (3 ^ r0 * u0 + (2 ^ e0 - 1)) := by
        have hfac : 3 ^ s18BlockSumR (q :: rest') * (3 ^ r0 * u0 + (2 ^ e0 - 1)) +
            2 ^ a0 * s18BlockK rLast (q :: rest') =
            2 ^ a0 * (2 ^ s18BlockSumA rLast (q :: rest') * uB) := by
          calc 3 ^ s18BlockSumR (q :: rest') * (3 ^ r0 * u0 + (2 ^ e0 - 1)) +
                2 ^ a0 * s18BlockK rLast (q :: rest')
              = 3 ^ (r0 + s18BlockSumR (q :: rest')) * u0 +
                  (3 ^ s18BlockSumR (q :: rest') * (2 ^ e0 - 1) +
                    2 ^ a0 * s18BlockK rLast (q :: rest')) := by
                rw [Nat.mul_add, Nat.pow_add 3 r0]; ac_rfl
            _ = 2 ^ (a0 + s18BlockSumA rLast (q :: rest')) * uB := by
                rw [← hS_eq, ← hK_eq, ← hA_eq, hid]
            _ = 2 ^ a0 * (2 ^ s18BlockSumA rLast (q :: rest') * uB) := by
                rw [Nat.pow_add, Nat.mul_assoc]
        refine ⟨2 ^ s18BlockSumA rLast (q :: rest') * uB - s18BlockK rLast (q :: rest'), ?_⟩
        have hle : s18BlockK rLast (q :: rest') ≤ 2 ^ s18BlockSumA rLast (q :: rest') * uB := by
          have h1 : 2 ^ a0 * s18BlockK rLast (q :: rest') ≤
              2 ^ a0 * (2 ^ s18BlockSumA rLast (q :: rest') * uB) := by omega
          exact Nat.le_of_mul_le_mul_left h1 (s18O_pow2_pos a0)
        rw [Nat.mul_sub_left_distrib]
        omega
      have hdvd : 2 ^ a0 ∣ 3 ^ r0 * u0 + (2 ^ e0 - 1) :=
        s18O_dvd_pow2_of_odd_mul a0 (3 ^ s18BlockSumR (q :: rest')) (3 ^ r0 * u0 + (2 ^ e0 - 1))
          (s18O_pow3_odd _) hdvd_mul
      rcases hdvd with ⟨u1, hu1_eq⟩
      have hu1_pos : 1 ≤ u1 := by
        have h3p : 1 ≤ 3 ^ r0 * u0 := Nat.mul_pos (s18O_pow3_pos r0) hu0
        cases u1 with
        | zero => rw [Nat.mul_zero] at hu1_eq; omega
        | succ u1'' => omega
      have hid_rest : 3 ^ s18BlockSumR (q :: rest') * u1 + s18BlockK rLast (q :: rest') =
          2 ^ s18BlockSumA rLast (q :: rest') * uB := by
        have hmul : 2 ^ a0 * (3 ^ s18BlockSumR (q :: rest') * u1 + s18BlockK rLast (q :: rest')) =
            2 ^ a0 * (2 ^ s18BlockSumA rLast (q :: rest') * uB) := by
          calc 2 ^ a0 * (3 ^ s18BlockSumR (q :: rest') * u1 + s18BlockK rLast (q :: rest'))
              = 3 ^ s18BlockSumR (q :: rest') * (2 ^ a0 * u1) +
                  2 ^ a0 * s18BlockK rLast (q :: rest') := by rw [Nat.mul_add]; ac_rfl
            _ = 3 ^ s18BlockSumR (q :: rest') * (3 ^ r0 * u0 + (2 ^ e0 - 1)) +
                  2 ^ a0 * s18BlockK rLast (q :: rest') := by rw [← hu1_eq]
            _ = 3 ^ s18BlockSumR ((r0, e0) :: q :: rest') * u0 +
                  s18BlockK rLast ((r0, e0) :: q :: rest') := by
                rw [hS_eq, hK_eq, Nat.mul_add, Nat.pow_add 3 r0]; ac_rfl
            _ = 2 ^ (a0 + s18BlockSumA rLast (q :: rest')) * uB := by rw [← hA_eq, hid]
            _ = 2 ^ a0 * (2 ^ s18BlockSumA rLast (q :: rest') * uB) := by
                rw [Nat.pow_add, Nat.mul_assoc]
        exact Nat.eq_of_mul_eq_mul_left (s18O_pow2_pos a0) hmul
      have hv_rest : s18BlockValid rLast (q :: rest') :=
        ⟨hvalid.1, fun z hz => hvalid.2 z (List.mem_cons_of_mem _ hz)⟩
      obtain ⟨us, hus_head, hus_last, hus_ch⟩ :=
        ih hv_rest (by simp) u1 uB hu1_pos huB huB_odd hid_rest
      cases us with
      | nil => simp at hus_head
      | cons u1' us' =>
        simp only [List.head?_cons, Option.some.injEq] at hus_head
        rw [hus_head] at hus_last hus_ch
        refine ⟨u0 :: u1 :: us', rfl, ?_, ?_⟩
        · simpa [List.getLast?_cons] using hus_last
        · simp only [s18ChainPlus]
          exact ⟨hu0, hu1_eq, hus_ch⟩

private theorem s18LiftU0_spec (rLast r0 e0 : Nat) (rest : List (Nat × Nat))
    (hrL : 1 ≤ rLast) (hr0 : 1 ≤ r0) (he0 : 1 ≤ e0)
    (hrest : ∀ p ∈ rest, 1 ≤ p.1 ∧ 1 ≤ p.2) :
    let steps := (r0, e0) :: rest
    let u0 := s18LiftU0 rLast steps
    let A := s18BlockSumA rLast steps
    let S := s18BlockSumR steps
    let K := s18BlockK rLast steps
    u0 % 2 = 1 ∧ 1 ≤ u0 ∧ u0 < 2 ^ (A + 1) ∧
    ∃ uB us, 1 ≤ uB ∧ uB % 2 = 1 ∧
      3 ^ S * u0 + K = 2 ^ A * uB ∧
      us.head? = some u0 ∧ us.getLast? = some uB ∧
      s18ChainPlus rLast steps us ∧
      iterT (S + s18BlockSumE steps) (2 ^ r0 * u0 - 1) = 2 ^ rLast * uB - 1 := by
  intro steps u0 A S K
  have hvalid : s18BlockValid rLast steps := ⟨hrL, fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hr
    · exact ⟨hr0, he0⟩
    · exact hrest p hr⟩
  have hA_ge2 : 2 ≤ A := by
    cases rest with
    | nil => simp only [A, steps, s18BlockSumA, s18BlockNextR]; omega
    | cons q _ =>
      have hq := hrest q (List.mem_cons_self _ _)
      simp only [A, steps, s18BlockSumA, s18BlockNextR]; omega
  have hA_ge1 : 1 ≤ A := by omega
  have h2A_pos : 0 < 2 ^ A := s18O_pow2_pos A
  have hinv := s18InvPow2_spec (3 ^ S) (s18O_pow3_odd S) A hA_ge1
  let inv := s18InvPow2 (3 ^ S) A
  let uBase := ((2 ^ A - K % 2 ^ A) * inv) % 2 ^ A
  let u0' := if uBase = 0 then 2 ^ A else uBase
  have hu0'_pos : 1 ≤ u0' := by
    dsimp only [u0']
    split <;> omega
  have hu0'_le : u0' ≤ 2 ^ A := by
    have hlt : uBase < 2 ^ A := Nat.mod_lt _ h2A_pos
    dsimp only [u0']
    split <;> omega
  have hdvd_base : (3 ^ S * u0' + K) % 2 ^ A = 0 := by
    have hK_mod : (K % 2 ^ A + (2 ^ A - K % 2 ^ A)) % 2 ^ A = 0 := by
      have hlt : K % 2 ^ A < 2 ^ A := Nat.mod_lt _ h2A_pos
      have : K % 2 ^ A + (2 ^ A - K % 2 ^ A) = 2 ^ A := by omega
      rw [this, Nat.mod_self]
    have huBase_mod : (3 ^ S * uBase + K) % 2 ^ A = 0 := by
      have hmul_mod : (3 ^ S * uBase) % 2 ^ A = (2 ^ A - K % 2 ^ A) % 2 ^ A := by
        calc (3 ^ S * uBase) % 2 ^ A
            = (3 ^ S * (((2 ^ A - K % 2 ^ A) * inv) % 2 ^ A)) % 2 ^ A := rfl
          _ = (3 ^ S * ((2 ^ A - K % 2 ^ A) * inv)) % 2 ^ A := by
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = (((3 ^ S * inv) % 2 ^ A) * ((2 ^ A - K % 2 ^ A) % 2 ^ A)) % 2 ^ A := by
              rw [show 3 ^ S * ((2 ^ A - K % 2 ^ A) * inv) = (3 ^ S * inv) * (2 ^ A - K % 2 ^ A) by ac_rfl,
                  Nat.mul_mod]
          _ = (1 * ((2 ^ A - K % 2 ^ A) % 2 ^ A)) % 2 ^ A := by rw [hinv.2]
          _ = (2 ^ A - K % 2 ^ A) % 2 ^ A := by rw [Nat.one_mul, Nat.mod_mod]
      calc (3 ^ S * uBase + K) % 2 ^ A
          = ((3 ^ S * uBase) % 2 ^ A + K % 2 ^ A) % 2 ^ A := by rw [Nat.add_mod]
        _ = ((2 ^ A - K % 2 ^ A) % 2 ^ A + K % 2 ^ A) % 2 ^ A := by rw [hmul_mod]
        _ = ((2 ^ A - K % 2 ^ A) + K % 2 ^ A) % 2 ^ A := by rw [Nat.mod_add_mod]
        _ = 0 := by rw [Nat.add_comm]; exact hK_mod
    dsimp only [u0']
    split
    · next hz =>
      have h0 : (3 ^ S * 0 + K) % 2 ^ A = 0 := by
        calc (3 ^ S * 0 + K) % 2 ^ A = (3 ^ S * uBase + K) % 2 ^ A := by rw [hz]
          _ = 0 := huBase_mod
      have hK0 : K % 2 ^ A = 0 := by simpa using h0
      rw [Nat.add_mod, Nat.mul_mod_left, hK0]; simp
    · exact huBase_mod
  let uB0 := (3 ^ S * u0' + K) / 2 ^ A
  have hid0 : 3 ^ S * u0' + K = 2 ^ A * uB0 := by
    have hdm := Nat.div_add_mod (3 ^ S * u0' + K) (2 ^ A)
    rw [hdvd_base, Nat.add_zero] at hdm
    exact hdm.symm
  have huB0_pos : 1 ≤ uB0 := by
    have hpos : 0 < 3 ^ S * u0' + K := by
      have : 1 ≤ 3 ^ S * u0' := Nat.mul_pos (s18O_pow3_pos S) hu0'_pos
      omega
    rcases Nat.eq_zero_or_pos uB0 with hz_eq | hgt
    · have h2z : 2 ^ A * uB0 = 0 := by rw [hz_eq, Nat.mul_zero]
      rw [← hid0] at h2z
      rw [h2z] at hpos
      exact absurd hpos (Nat.lt_irrefl 0)
    · exact hgt
  have hk_odd : K % 2 = 1 := (s18BlockK_odd_and_lower hrL hr0 he0 hrest).1
  have hu0'_odd : u0' % 2 = 1 := by
    have h2A_even : 2 ^ A % 2 = 0 := by
      have hs : A = (A - 1) + 1 := by omega
      have h2 : 2 ^ A = 2 * 2 ^ (A - 1) := by conv => lhs; rw [hs, Nat.pow_succ, Nat.mul_comm]
      omega
    have hmod2 : (3 ^ S * u0' + K) % 2 = 0 := by
      rw [hid0, Nat.mul_mod, h2A_even]; simp
    have h3o := s18O_pow3_odd S
    have h3u : (3 ^ S * u0') % 2 = 1 := by omega
    rw [Nat.mul_mod, h3o] at h3u
    omega
  have hu0_def : u0 = if uB0 % 2 = 1 then u0' else u0' + 2 ^ A := rfl
  have hu0_odd : u0 % 2 = 1 := by
    have h2A_even : 2 ^ A % 2 = 0 := by
      have hs : A = (A - 1) + 1 := by omega
      have h2 : 2 ^ A = 2 * 2 ^ (A - 1) := by conv => lhs; rw [hs, Nat.pow_succ, Nat.mul_comm]
      omega
    rw [hu0_def]
    split <;> omega
  have hu0_pos : 1 ≤ u0 := by
    rw [hu0_def]; split <;> omega
  have hu0_lt : u0 < 2 ^ (A + 1) := by
    have hpow : 2 ^ (A + 1) = 2 ^ A + 2 ^ A := by rw [Nat.pow_succ]; omega
    rw [hu0_def, hpow]
    by_cases hb : uB0 % 2 = 1
    · simp only [hb, ↓reduceIte]; omega
    · simp only [hb, ↓reduceIte]
      have : u0' < 2 ^ A := by
        rcases Nat.eq_or_lt_of_le hu0'_le with heq | hlt
        · exfalso
          have h2A_even : 2 ^ A % 2 = 0 := by
            have hs : A = (A - 1) + 1 := by omega
            have h2 : 2 ^ A = 2 * 2 ^ (A - 1) := by conv => lhs; rw [hs, Nat.pow_succ, Nat.mul_comm]
            omega
          rw [heq] at hu0'_odd
          omega
        · exact hlt
      omega
  let uB := if uB0 % 2 = 1 then uB0 else uB0 + 3 ^ S
  have huB_pos : 1 ≤ uB := by
    have h3p := s18O_pow3_pos S
    dsimp only [uB]; split <;> omega
  have huB_odd : uB % 2 = 1 := by
    have h3o := s18O_pow3_odd S
    dsimp only [uB]
    by_cases hb : uB0 % 2 = 1
    · simp [hb]
    · simp only [hb, ↓reduceIte]; omega
  have hid : 3 ^ S * u0 + K = 2 ^ A * uB := by
    rw [hu0_def]
    dsimp only [uB]
    split
    · exact hid0
    · calc 3 ^ S * (u0' + 2 ^ A) + K
          = (3 ^ S * u0' + K) + 2 ^ A * 3 ^ S := by rw [Nat.mul_add]; ac_rfl
        _ = 2 ^ A * uB0 + 2 ^ A * 3 ^ S := by rw [hid0]
        _ = 2 ^ A * (uB0 + 3 ^ S) := (Nat.mul_add _ _ _).symm
  obtain ⟨us, hus_h, hus_l, hus_ch⟩ :=
    s18Lift_chain_recover rLast steps hvalid (by simp [steps]) u0 uB hu0_pos huB_pos huB_odd hid
  obtain ⟨u0'', uB'', hh'', hl'', _, _, _, hiter⟩ := s18ChainPlus_elim rLast steps us hvalid hus_ch
  rw [hus_h, Option.some.injEq] at hh''
  rw [hus_l, Option.some.injEq] at hl''
  subst hh'' hl''
  refine ⟨hu0_odd, hu0_pos, hu0_lt, uB, us, huB_pos, huB_odd, hid, hus_h, hus_l, hus_ch, ?_⟩
  simpa [s18BlockNextR, steps] using hiter hu0_odd huB_odd

def s18BitLenAux (n : Nat) : Nat → Nat
  | 0 => 0
  | f + 1 => if n = 0 then 0 else s18BitLenAux (n / 2) f + 1

def s18BitLen (n : Nat) : Nat := s18BitLenAux n 256

def padicLFLCeiling (C A logU logK logS : Nat) : Nat :=
  C * (logU + 1) * (logK + 1) * (logS + 1) ^ A

def PadicLFLObstruction (C A : Nat) : Prop :=
  ∃ (rLast r0 e0 : Nat) (rest : List (Nat × Nat)),
    1 ≤ rLast ∧ 1 ≤ r0 ∧ 1 ≤ e0 ∧ (∀ p ∈ rest, 1 ≤ p.1 ∧ 1 ≤ p.2) ∧
    let steps := (r0, e0) :: rest
    let u0 := s18LiftU0 rLast steps
    let S := s18BlockSumR steps
    let A_B := s18BlockSumA rLast steps
    let K := s18BlockK rLast steps
    ∃ uB : Nat, 1 ≤ uB ∧ uB % 2 = 1 ∧ 3 ^ S * u0 + K = 2 ^ A_B * uB ∧
      2 ^ A_B ∣ 3 ^ S * u0 + K ∧ 3 ^ S ∣ 2 ^ A_B * uB - K ∧
      A_B < padicLFLCeiling C A (s18BitLen u0) (s18BitLen K) (s18BitLen S) ∧
      S < padicLFLCeiling C A (s18BitLen uB) (s18BitLen K) (s18BitLen A_B)

private theorem s18BitLenAux_ge_96 {n f : Nat} (hf : 96 ≤ f) (hn : 2 ^ 95 ≤ n) :
    96 ≤ s18BitLenAux n f := by
  have hgen : ∀ k f m : Nat, k + 1 ≤ f → 2 ^ k ≤ m → k + 1 ≤ s18BitLenAux m f := by
    intro k
    induction k with
    | zero =>
      intro f m _ hm
      cases f with
      | zero => omega
      | succ f' =>
        simp only [s18BitLenAux, show m ≠ 0 by omega, ↓reduceIte]
        omega
    | succ k ih =>
      intro f m hfk hm
      cases f with
      | zero => omega
      | succ f' =>
        have hm0 : m ≠ 0 := by
          have : 1 ≤ 2 ^ (k + 1) := s18O_pow2_pos (k + 1)
          omega
        simp only [s18BitLenAux, hm0, ↓reduceIte]
        have hdiv : 2 ^ k ≤ m / 2 :=
          (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by rw [Nat.pow_succ] at hm; exact hm)
        have := ih f' (m / 2) (by omega) hdiv
        omega
  exact hgen 95 f n (by omega) hn

private theorem s18_r20_b3_inv_val :
    s18InvPow2 (3 ^ 60) 63 = 4326621740974158673 := by
  have h1 : 4326621740974158673 < 2 ^ 63 := by decide
  have h2 : (3 ^ 60 * 4326621740974158673) % 2 ^ 63 = 1 := by decide
  exact s18InvPow2_unique (s18O_pow3_odd 60) (by decide) h1 h2

private theorem s18_r20_b3_u0_val :
    s18LiftU0 20 [(20, 1), (20, 1), (20, 1)] = 10011125645425900175 := by
  unfold s18LiftU0
  dsimp only
  have hS : s18BlockSumR [(20, 1), (20, 1), (20, 1)] = 60 := by decide
  have hA : s18BlockSumA 20 [(20, 1), (20, 1), (20, 1)] = 63 := by decide
  have hK : s18BlockK 20 [(20, 1), (20, 1), (20, 1)] = 12164982173983565857 := by decide
  rw [hS, hA, hK, s18_r20_b3_inv_val]
  decide

private theorem s18_r20_b3_props :
    let steps := [(20, 1), (20, 1), (20, 1)]
    let u0 := s18LiftU0 20 steps
    let S := s18BlockSumR steps
    let A := s18BlockSumA 20 steps
    let K := s18BlockK 20 steps
    S = 60 ∧ A = 63 ∧
    s18BitLen u0 = 64 ∧ s18BitLen K = 64 ∧ s18BitLen S = 6 ∧ s18BitLen A = 6 ∧
    2 ^ 63 ≤ u0 ∧ 2 ^ 63 ≤ K ∧ 2 ^ 95 ≤ 3 ^ 60 ∧
    padicLFLCeiling 10 1 64 64 6 = 295750 ∧
    padicLFLCeiling 1000 2 64 64 6 = 207025000 ∧
    padicLFLCeiling 100000 3 64 64 6 = 144917500000 := by
  dsimp only
  rw [s18_r20_b3_u0_val]
  decide

/-- **Track O (`No-Go #26` Part 2): Constructive `B`-Block `2`-Adic Modular Lift &
    Universal Defeat of Any Polynomial `p`-Adic LFL Ceiling `PadicLFLObstruction C A`
    at Both `p = 2` and `p = 3` (`46O` §§2, 3.1–3.2)**. -/
theorem nogo26_constructive_lift_and_padic_lfl_defeat :
    (∀ (rLast r0 e0 : Nat) (rest : List (Nat × Nat)),
      1 ≤ rLast → 1 ≤ r0 → 1 ≤ e0 → (∀ p ∈ rest, 1 ≤ p.1 ∧ 1 ≤ p.2) →
      let steps := (r0, e0) :: rest
      let u0 := s18LiftU0 rLast steps
      let S := s18BlockSumR steps
      let A := s18BlockSumA rLast steps
      let K := s18BlockK rLast steps
      u0 % 2 = 1 ∧ 1 ≤ u0 ∧ u0 < 2 ^ (A + 1) ∧
      ∃ uB us, 1 ≤ uB ∧ uB % 2 = 1 ∧
        3 ^ S * u0 + K = 2 ^ A * uB ∧
        us.head? = some u0 ∧ us.getLast? = some uB ∧
        s18ChainPlus rLast steps us ∧
        iterT (S + s18BlockSumE steps) (2 ^ r0 * u0 - 1) = 2 ^ rLast * uB - 1) ∧
    (let steps := [(20, 1), (20, 1), (20, 1)]
     let u0 := s18LiftU0 20 steps
     let S := s18BlockSumR steps
     let A := s18BlockSumA 20 steps
     let K := s18BlockK 20 steps
     (∃ uB, 1 ≤ uB ∧ uB % 2 = 1 ∧ 3 ^ S * u0 + K = 2 ^ A * uB ∧
       2 ^ A ∣ 3 ^ S * u0 + K ∧ 3 ^ S ∣ 2 ^ A * uB - K ∧
       A = 63 ∧ S = 60 ∧
       padicLFLCeiling 10 1 (s18BitLen u0) (s18BitLen K) (s18BitLen S) = 295750 ∧
       padicLFLCeiling 1000 2 (s18BitLen u0) (s18BitLen K) (s18BitLen S) = 207025000 ∧
       padicLFLCeiling 100000 3 (s18BitLen u0) (s18BitLen K) (s18BitLen S) = 144917500000 ∧
       (∀ C A_exp : Nat, 1 ≤ C →
         A < padicLFLCeiling C A_exp (s18BitLen u0) (s18BitLen K) (s18BitLen S) ∧
         S < padicLFLCeiling C A_exp (s18BitLen uB) (s18BitLen K) (s18BitLen A) ∧
         PadicLFLObstruction C A_exp))) := by
  refine ⟨fun rL r0 e0 rest hL hr he hrest => s18LiftU0_spec rL r0 e0 rest hL hr he hrest, ?_⟩
  dsimp only
  have hrest_v : ∀ p ∈ [(20, 1), (20, 1)], 1 ≤ p.1 ∧ 1 ≤ p.2 := by
    intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl <;> exact ⟨by decide, by decide⟩
  have hl := s18LiftU0_spec 20 20 1 [(20, 1), (20, 1)] (by decide) (by decide) (by decide) hrest_v
  dsimp only at hl
  rcases hl with ⟨_, _, _, uB, us, huB, huB_odd, hid, _, _, _, _⟩
  have hrp := s18_r20_b3_props
  dsimp only at hrp
  rcases hrp with ⟨hS60, hA63, hbu0, hbK, hbS, hbA, hu0_63, hK_63, h3_95, h10, h1000, h100k⟩
  have hdvd3 : 3 ^ 60 ∣ 2 ^ 63 * uB - s18BlockK 20 [(20, 1), (20, 1), (20, 1)] := by
    refine ⟨s18LiftU0 20 [(20, 1), (20, 1), (20, 1)], ?_⟩
    rw [hS60, hA63] at hid
    omega
  have huB_95 : 2 ^ 95 ≤ uB := by
    have hm1 : 2 ^ 63 * 2 ^ 95 ≤ 2 ^ 63 * uB := by
      have h3u : 2 ^ 95 * 2 ^ 63 ≤ 3 ^ 60 * s18LiftU0 20 [(20, 1), (20, 1), (20, 1)] :=
        Nat.mul_le_mul h3_95 hu0_63
      rw [hS60, hA63] at hid
      rw [Nat.mul_comm (2 ^ 63) (2 ^ 95)]
      omega
    exact Nat.le_of_mul_le_mul_left hm1 (s18O_pow2_pos 63)
  have hbuB : 96 ≤ s18BitLen uB := s18BitLenAux_ge_96 (by decide) huB_95
  refine ⟨uB, huB, huB_odd, hid, ⟨uB, hid⟩, ?_, hA63, hS60, ?_, ?_, ?_, ?_⟩
  · simpa [hS60, hA63] using hdvd3
  · rw [hbu0, hbK, hbS]; exact h10
  · rw [hbu0, hbK, hbS]; exact h1000
  · rw [hbu0, hbK, hbS]; exact h100k
  · intro C A_exp hC
    have hpow_ge : ∀ b e : Nat, 1 ≤ b → 1 ≤ b ^ e := fun b e hb => Nat.pow_pos (by omega)
    have hp2_lt : s18BlockSumA 20 [(20, 1), (20, 1), (20, 1)] <
        padicLFLCeiling C A_exp (s18BitLen (s18LiftU0 20 [(20, 1), (20, 1), (20, 1)]))
          (s18BitLen (s18BlockK 20 [(20, 1), (20, 1), (20, 1)]))
          (s18BitLen (s18BlockSumR [(20, 1), (20, 1), (20, 1)])) := by
      rw [hA63, hbu0, hbK, hbS]
      unfold padicLFLCeiling
      have h1 : 1 ≤ (6 + 1 : Nat) ^ A_exp := hpow_ge 7 A_exp (by decide)
      have h2 : 4225 ≤ C * (64 + 1) * (64 + 1) := by
        have : 1 * (64 + 1) * (64 + 1) ≤ C * (64 + 1) * (64 + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC)
        omega
      have h3 : 4225 * 1 ≤ (C * (64 + 1) * (64 + 1)) * (6 + 1) ^ A_exp := Nat.mul_le_mul h2 h1
      omega
    have hp3_lt : s18BlockSumR [(20, 1), (20, 1), (20, 1)] <
        padicLFLCeiling C A_exp (s18BitLen uB)
          (s18BitLen (s18BlockK 20 [(20, 1), (20, 1), (20, 1)]))
          (s18BitLen (s18BlockSumA 20 [(20, 1), (20, 1), (20, 1)])) := by
      rw [hbK, hbA, hS60]
      unfold padicLFLCeiling
      have h1 : 1 ≤ (6 + 1 : Nat) ^ A_exp := hpow_ge 7 A_exp (by decide)
      have h2 : 97 * 65 ≤ C * (s18BitLen uB + 1) * (64 + 1) := by
        have ha : 97 ≤ C * (s18BitLen uB + 1) := by
          have : 1 * (96 + 1) ≤ C * (s18BitLen uB + 1) := Nat.mul_le_mul hC (by omega)
          omega
        exact Nat.mul_le_mul_right _ ha
      have h3 : 97 * 65 * 1 ≤ (C * (s18BitLen uB + 1) * (64 + 1)) * (6 + 1) ^ A_exp :=
        Nat.mul_le_mul h2 h1
      omega
    refine ⟨hp2_lt, hp3_lt, ⟨20, 20, 1, [(20, 1), (20, 1)], by decide, by decide, by decide, hrest_v,
      uB, huB, huB_odd, hid, ⟨uB, hid⟩, ?_, hp2_lt, hp3_lt⟩⟩
    simpa [hS60, hA63] using hdvd3

private def s18O_checkNBAux (L cur n0 : Nat) : Bool :=
  match L with
  | 0 => decide (n0 ≤ cur)
  | L' + 1 => decide (n0 ≤ cur) && s18O_checkNBAux L' (T cur) n0

private theorem s18O_checkNBAux_spec (L cur n0 : Nat) :
    s18O_checkNBAux L cur n0 = true → ∀ t : Nat, t ≤ L → n0 ≤ iterT t cur := by
  induction L generalizing cur with
  | zero =>
    intro h t ht
    cases t with
    | zero =>
      simp only [s18O_checkNBAux, decide_eq_true_eq] at h
      simpa [iterT] using h
    | succ t' => omega
  | succ L ih =>
    intro h t ht
    simp only [s18O_checkNBAux, Bool.and_eq_true, decide_eq_true_eq] at h
    cases t with
    | zero => simpa [iterT] using h.1
    | succ t' => simpa [iterT] using ih (T cur) h.2 t' (by omega)

private def s18O_checkNBMinusAux (L cur n0 : Nat) : Bool :=
  match L with
  | 0 => decide (n0 ≤ cur)
  | L' + 1 => decide (n0 ≤ cur) && s18O_checkNBMinusAux L' (TMinus cur) n0

private theorem s18O_checkNBMinusAux_spec (L cur n0 : Nat) :
    s18O_checkNBMinusAux L cur n0 = true → ∀ t : Nat, t ≤ L → n0 ≤ iterTMinus t cur := by
  induction L generalizing cur with
  | zero =>
    intro h t ht
    cases t with
    | zero =>
      simp only [s18O_checkNBMinusAux, decide_eq_true_eq] at h
      simpa [iterTMinus] using h
    | succ t' => omega
  | succ L ih =>
    intro h t ht
    simp only [s18O_checkNBMinusAux, Bool.and_eq_true, decide_eq_true_eq] at h
    cases t with
    | zero => simpa [iterTMinus] using h.1
    | succ t' => simpa [iterTMinus] using ih (TMinus cur) h.2 t' (by omega)

private def s18O_witnesses_check : Bool :=
  let nL10 := 82077950801452031
  let nGrow := 62232445013084399
  let n3m10 := 24781467837441
  let n3m20 := 45095029543702811089305601
  s18O_checkNBAux 46 nL10 nL10 && decide (oddCount 46 nL10 = 42) &&
  s18O_checkNBAux 45 nGrow nGrow && decide (oddCount 45 nGrow = 39) &&
  s18O_checkNBMinusAux 34 n3m10 n3m10 && decide (oddCountMinus 34 n3m10 = 31) &&
  s18O_checkNBMinusAux 64 n3m20 n3m20 && decide (oddCountMinus 64 n3m20 = 61) &&
  decide (iterTMinus 11 17 = 17) && decide (iterTMinus 6 5 = 5) &&
  decide (iterT5 9 7 = 229) &&
  decide (s18BlockK 4 [(4, 1), (3, 3)] = 139) &&
  decide (s18BlockK 2 [(2, 1), (2, 1)] = 17) &&
  decide (s18BlockK 1 [(1, 2), (1, 2)] = 33) &&
  decide (s18BlockK 2 [(2, 2), (2, 2)] = 75) &&
  decide (s18BlockK 1 [(1, 3), (1, 3)] = 133)

private theorem s18O_witnesses_check_eq : s18O_witnesses_check = true := by decide

/-- **Track O (`No-Go #26` Part 3): Concrete Positive-Entropy `NeverBelow` Witnesses
    (`L10_B4_3n1`, `Grow_B6_3n1`, `L10_B3_3nm1`, `L20_B3_3nm1`) & Mandatory Triple
    Controls (`3n-1`, `5n+1`, `ℚ ∩ ℤ_{(2)}`, `T_pert`) (`46O` §§3.1, 4)**. -/
theorem nogo26_neverBelow_witnesses_and_triple_controls :
    (let nL10 := 82077950801452031
     NeverBelowHorizon 46 nL10 ∧ oddCount 46 nL10 = 42 ∧
     2 ^ 46 ≤ (nL10 + 1) / 2 ^ 10 ∧ (nL10 + 1) / 2 ^ 10 < 2 ^ 47) ∧
    (let nGrow := 62232445013084399
     NeverBelowHorizon 45 nGrow ∧ oddCount 45 nGrow = 39 ∧
     2 ^ 51 ≤ (nGrow + 1) / 2 ^ 4 ∧ (nGrow + 1) / 2 ^ 4 < 2 ^ 52) ∧
    (let n3m10 := 24781467837441
     NeverBelowMinusHorizon 34 n3m10 ∧ oddCountMinus 34 n3m10 = 31 ∧
     2 ^ 34 ≤ (n3m10 - 1) / 2 ^ 10 ∧ (n3m10 - 1) / 2 ^ 10 < 2 ^ 35) ∧
    (let n3m20 := 45095029543702811089305601
     NeverBelowMinusHorizon 64 n3m20 ∧ oddCountMinus 64 n3m20 = 61 ∧
     2 ^ 65 ≤ (n3m20 - 1) / 2 ^ 20 ∧ (n3m20 - 1) / 2 ^ 20 < 2 ^ 66) ∧
    (iterTMinus 11 17 = 17 ∧ 3 ^ 7 - 2 ^ 11 = 139 ∧
     iterTMinus 6 5 = 5 ∧ 3 ^ 4 - 2 ^ 6 = 17) ∧
    (iterT5 9 7 = 229 ∧ (5 ^ 6 * 11 : Int) - 2 ^ 12 * 43 = -4253 ∧
     3 * 229 + 1 = 2 ^ 4 * 43) ∧
    (3 ^ 2 * 3 + 33 * 5 = 2 ^ 6 * 3 ∧
     3 ^ 4 * 3 + 75 * 7 = 2 ^ 8 * 3 ∧
     3 ^ 2 * 7 + 133 * 13 = 2 ^ 8 * 7) ∧
    (∀ P : Nat, 2 ∣ P → 4 ≤ P → ∀ k : Nat,
      iterTPert P k (P - 1) % P = P - 1 ∧
      iterTPert P k (P - 1) < iterTPert P (k + 1) (P - 1)) := by
  have hchk := s18O_witnesses_check_eq
  unfold s18O_witnesses_check at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩,
    h14⟩, h15⟩, h16⟩
  refine ⟨⟨s18O_checkNBAux_spec 46 _ _ h1, h2, by decide, by decide⟩,
    ⟨s18O_checkNBAux_spec 45 _ _ h3, h4, by decide, by decide⟩,
    ⟨s18O_checkNBMinusAux_spec 34 _ _ h5, h6, by decide, by decide⟩,
    ⟨s18O_checkNBMinusAux_spec 64 _ _ h7, h8, by decide, by decide⟩,
    ⟨h9, by decide, h10, by decide⟩,
    ⟨h11, by decide, by decide⟩,
    ⟨by decide, by decide, by decide⟩, ?_⟩
  intro P hP2 hP4 k
  have hd := nogo17b_divergent_orbit_from_P_sub_1 hP2 hP4 k
  exact ⟨hd.1, hd.2.1⟩

/-! ## Section 4 (`No-Go #27` — Track P: Noncommutative Affine Monoid, `BS(2,3)` Collapse,
    Automaton Nuclei, Weighted Transfer & `KMS_β` / Graph Obstruction) -/

private theorem s18P_pow2_pos (n : Nat) : 0 < 2 ^ n :=
  Nat.pow_pos (by decide)

private theorem s18P_pow3_pos (n : Nat) : 0 < 3 ^ n :=
  Nat.pow_pos (by decide)

private theorem s18P_pow5_pos (n : Nat) : 0 < 5 ^ n :=
  Nat.pow_pos (by decide)

private theorem s18P_pow3_odd (n : Nat) : 3 ^ n % 2 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.pow_succ]; omega

private theorem s18P_pow2_not_dvd3 (n : Nat) : 2 ^ n % 3 ≠ 0 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

private theorem s18P_pow2_not_dvd5 (n : Nat) : 2 ^ n % 5 ≠ 0 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

private theorem s18P_int_pow_cast (b e : Nat) : ((b ^ e : Nat) : Int) = (b : Int) ^ e := by
  induction e with
  | zero => rfl
  | succ e ih => rw [Nat.pow_succ, Int.ofNat_mul, ih, Int.pow_succ]

private theorem s18P_iterT_add (a b n : Nat) : iterT (a + b) n = iterT b (iterT a n) := by
  induction a generalizing n with
  | zero => simp [iterT]
  | succ a ih => rw [Nat.succ_add, iterT, iterT, ih]

private theorem s18P_dvd_pow2_of_odd_mul : ∀ (a x y : Nat),
    x % 2 = 1 → 2 ^ a ∣ x * y → 2 ^ a ∣ y := by
  intro a
  induction a with
  | zero => intro _ y _ _; simp
  | succ a ih =>
    intro x y hx ⟨q, hq⟩
    have h2xy : (x * y) % 2 = 0 := by
      rw [hq, Nat.pow_succ, show 2 ^ a * 2 * q = 2 * (2 ^ a * q) by ac_rfl, Nat.mul_mod_right]
    have hy2 : y % 2 = 0 := by rw [Nat.mul_mod, hx] at h2xy; omega
    have hy_eq : y = 2 * (y / 2) := by omega
    have ha : 2 ^ a ∣ x * (y / 2) := by
      refine ⟨q, ?_⟩
      have hmul : 2 * (x * (y / 2)) = 2 * (2 ^ a * q) := by
        calc 2 * (x * (y / 2)) = x * (2 * (y / 2)) := by ac_rfl
          _ = x * y := by rw [← hy_eq]
          _ = 2 ^ (a + 1) * q := hq
          _ = (2 ^ a * 2) * q := by rw [Nat.pow_succ]
          _ = 2 * (2 ^ a * q) := by ac_rfl
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hmul
    obtain ⟨q', hq'⟩ := ih x (y / 2) hx ha
    refine ⟨q', ?_⟩
    calc y = 2 * (y / 2) := hy_eq
      _ = 2 * (2 ^ a * q') := by rw [hq']
      _ = 2 ^ (a + 1) * q' := by rw [Nat.pow_succ]; ac_rfl

def s18CountOnes : List Bool → Nat
  | [] => 0
  | false :: rest => s18CountOnes rest
  | true :: rest => s18CountOnes rest + 1

/-- Word action `C_L(w)` for `M_a = ⟨g_0(x)=2x, g_1(x)=(2x-1)/a⟩`:
    `a^S * g_w(x) = 2^L * x - C_L(w)`. -/
def s18MonoidC (a : Nat) : List Bool → Nat
  | [] => 0
  | false :: rest => 2 * s18MonoidC a rest
  | true :: rest => 2 * s18MonoidC a rest + a ^ s18CountOnes rest

def s18MonoidApplyDen (a : Nat) (w : List Bool) (x : Int) : Int :=
  (2 : Int) ^ w.length * x - (s18MonoidC a w : Int)

def s18MonoidFirstDiff : List Bool → List Bool → Nat
  | [], _ => 0
  | _, [] => 0
  | b1 :: r1, b2 :: r2 => if b1 ≠ b2 then 0 else s18MonoidFirstDiff r1 r2 + 1

private theorem s18MonoidC_upper (a : Nat) (ha : 1 ≤ a) (w : List Bool) :
    s18MonoidC a w + a ^ s18CountOnes w ≤ 2 ^ w.length * a ^ s18CountOnes w := by
  induction w with
  | nil => simp [s18MonoidC, s18CountOnes]
  | cons b rest ih =>
    cases b
    · simp only [s18MonoidC, s18CountOnes, List.length_cons, Nat.pow_succ]
      have h2 : 2 ^ rest.length * 2 * a ^ s18CountOnes rest =
          2 * (2 ^ rest.length * a ^ s18CountOnes rest) := by ac_rfl
      rw [h2]; omega
    · simp only [s18MonoidC, s18CountOnes, List.length_cons, Nat.pow_succ]
      have h1 : 2 * s18MonoidC a rest + a ^ s18CountOnes rest + a ^ s18CountOnes rest * a =
          2 * (s18MonoidC a rest + a ^ s18CountOnes rest) + (a - 1) * a ^ s18CountOnes rest := by
        have hm : a ^ s18CountOnes rest * a = a ^ s18CountOnes rest + (a - 1) * a ^ s18CountOnes rest := by
          have : a = 1 + (a - 1) := by omega
          conv => lhs; arg 2; rw [this]
          rw [Nat.mul_add, Nat.mul_one]; ac_rfl
        omega
      have h2 : 2 ^ rest.length * 2 * (a ^ s18CountOnes rest * a) =
          2 * (2 ^ rest.length * a ^ s18CountOnes rest) * a := by ac_rfl
      have h3 : 2 * (2 ^ rest.length * a ^ s18CountOnes rest) + (a - 1) * a ^ s18CountOnes rest ≤
          2 * (2 ^ rest.length * a ^ s18CountOnes rest) * a := by
        have ha_split : 2 * (2 ^ rest.length * a ^ s18CountOnes rest) * a =
            2 * (2 ^ rest.length * a ^ s18CountOnes rest) +
              (2 * 2 ^ rest.length) * ((a - 1) * a ^ s18CountOnes rest) := by
          have : a = 1 + (a - 1) := by omega
          conv => lhs; arg 2; rw [this]
          rw [Nat.mul_add, Nat.mul_one]; ac_rfl
        have h2p : 1 ≤ 2 * 2 ^ rest.length := by have := s18P_pow2_pos rest.length; omega
        have hmul : 1 * ((a - 1) * a ^ s18CountOnes rest) ≤
            (2 * 2 ^ rest.length) * ((a - 1) * a ^ s18CountOnes rest) :=
          Nat.mul_le_mul_right _ h2p
        omega
      have ih2 : 2 * (s18MonoidC a rest + a ^ s18CountOnes rest) ≤
          2 * (2 ^ rest.length * a ^ s18CountOnes rest) := Nat.mul_le_mul_left 2 ih
      omega

private theorem s18Monoid_freeness_v2 {a : Nat} (ha_odd : a % 2 = 1) :
    ∀ w1 w2 : List Bool, w1.length = w2.length → s18CountOnes w1 = s18CountOnes w2 → w1 ≠ w2 →
      let j0 := s18MonoidFirstDiff w1 w2
      j0 < w1.length ∧
      2 ^ j0 ∣ Int.natAbs ((s18MonoidC a w1 : Int) - (s18MonoidC a w2 : Int)) ∧
      ¬ 2 ^ (j0 + 1) ∣ Int.natAbs ((s18MonoidC a w1 : Int) - (s18MonoidC a w2 : Int)) := by
  intro w1
  induction w1 with
  | nil => intro w2 hlen _ hne; cases w2 <;> simp_all
  | cons b1 r1 ih =>
    intro w2 hlen hones hne
    cases w2 with
    | nil => simp at hlen
    | cons b2 r2 =>
      by_cases hb : b1 = b2
      · subst hb
        have hlen' : r1.length = r2.length := by simpa using hlen
        have hones' : s18CountOnes r1 = s18CountOnes r2 := by
          cases b1 <;> simp [s18CountOnes] at hones <;> omega
        have hne' : r1 ≠ r2 := fun h => hne (by rw [h])
        obtain ⟨_, hd1, hd2⟩ := ih r2 hlen' hones' hne'
        have hj_eq : s18MonoidFirstDiff (b1 :: r1) (b1 :: r2) = s18MonoidFirstDiff r1 r2 + 1 := by
          simp [s18MonoidFirstDiff]
        have hdiff_eq : Int.natAbs ((s18MonoidC a (b1 :: r1) : Int) - (s18MonoidC a (b1 :: r2) : Int)) =
            2 * Int.natAbs ((s18MonoidC a r1 : Int) - (s18MonoidC a r2 : Int)) := by
          cases b1
          · simp only [s18MonoidC, Int.natCast_mul]
            rw [show ((2 : Nat) : Int) = 2 from rfl]
            have h1 : (2 : Int) * (s18MonoidC a r1 : Int) - (2 : Int) * (s18MonoidC a r2 : Int) =
                (2 : Int) * ((s18MonoidC a r1 : Int) - (s18MonoidC a r2 : Int)) := by omega
            rw [h1, Int.natAbs_mul]; rfl
          · simp only [s18MonoidC, Int.natCast_add, Int.natCast_mul, hones']
            rw [show ((2 : Nat) : Int) = 2 from rfl]
            have h1 : ((2 : Int) * (s18MonoidC a r1 : Int) + ((a ^ s18CountOnes r2 : Nat) : Int)) -
                  ((2 : Int) * (s18MonoidC a r2 : Int) + ((a ^ s18CountOnes r2 : Nat) : Int)) =
                (2 : Int) * ((s18MonoidC a r1 : Int) - (s18MonoidC a r2 : Int)) := by omega
            rw [h1, Int.natAbs_mul]; rfl
        rw [hj_eq, hdiff_eq]
        refine ⟨by simp; omega, ?_, ?_⟩
        · rcases hd1 with ⟨q, hq⟩
          refine ⟨q, ?_⟩
          rw [hq, Nat.pow_succ]; ac_rfl
        · intro ⟨q, hq⟩
          apply hd2
          refine ⟨q, ?_⟩
          have hmul : 2 * Int.natAbs ((s18MonoidC a r1 : Int) - (s18MonoidC a r2 : Int)) =
              2 * (2 ^ (s18MonoidFirstDiff r1 r2 + 1) * q) := by
            rw [hq, Nat.pow_succ (2 : Nat) (s18MonoidFirstDiff r1 r2 + 1)]; ac_rfl
          omega
      · have hj_eq : s18MonoidFirstDiff (b1 :: r1) (b2 :: r2) = 0 := by
          simp [s18MonoidFirstDiff, hb]
        have hap_odd : ∀ k : Nat, a ^ k % 2 = 1 := by
          intro k; induction k with
          | zero => rfl
          | succ k ihk => rw [Nat.pow_succ, Nat.mul_mod, ihk, ha_odd]
        have hodd_diff : Int.natAbs ((s18MonoidC a (b1 :: r1) : Int) - (s18MonoidC a (b2 :: r2) : Int)) % 2 = 1 := by
          cases b1 <;> cases b2
          · exact absurd rfl hb
          · simp only [s18MonoidC]
            have ha2 := hap_odd (s18CountOnes r2)
            omega
          · simp only [s18MonoidC]
            have ha1 := hap_odd (s18CountOnes r1)
            omega
          · exact absurd rfl hb
        rw [hj_eq]
        refine ⟨by simp, by simp, ?_⟩
        intro ⟨q, hq⟩
        simp only [Nat.zero_add, Nat.pow_one] at hq
        omega

private theorem s18Monoid_distinct_of_eq_apply {a : Nat} (ha_odd : a % 2 = 1) (ha_ge3 : 3 ≤ a)
    (w1 w2 : List Bool)
    (heq : ∀ x : Int, s18MonoidApplyDen a w1 x * (a : Int) ^ s18CountOnes w2 =
      s18MonoidApplyDen a w2 x * (a : Int) ^ s18CountOnes w1) :
    w1 = w2 := by
  have h0 := heq 0
  have h1 := heq 1
  simp only [s18MonoidApplyDen, Int.mul_zero, Int.zero_sub, Int.mul_one] at h0 h1
  have hpow : (2 : Int) ^ w1.length * (a : Int) ^ s18CountOnes w2 =
      (2 : Int) ^ w2.length * (a : Int) ^ s18CountOnes w1 := by
    have h0' : (s18MonoidC a w1 : Int) * (a : Int) ^ s18CountOnes w2 =
        (s18MonoidC a w2 : Int) * (a : Int) ^ s18CountOnes w1 := by
      rw [Int.neg_mul, Int.neg_mul] at h0; omega
    rw [Int.sub_mul, Int.sub_mul, h0'] at h1
    omega
  have hpow_nat : 2 ^ w1.length * a ^ s18CountOnes w2 = 2 ^ w2.length * a ^ s18CountOnes w1 := by
    have hs : ((2 ^ w1.length * a ^ s18CountOnes w2 : Nat) : Int) =
        ((2 ^ w2.length * a ^ s18CountOnes w1 : Nat) : Int) := by
      simpa [Int.ofNat_mul, s18P_int_pow_cast] using hpow
    exact Int.ofNat.inj hs
  have h2pow_dvd_pow2 : ∀ u v k : Nat, a ^ k % 2 = 1 → 2 ^ u ∣ 2 ^ v * a ^ k → u ≤ v := by
    intro u
    induction u with
    | zero => intro _ _ _ _; omega
    | succ u ih =>
      intro v k hak ⟨q, hq⟩
      cases v with
      | zero =>
        rw [Nat.pow_zero, Nat.one_mul, Nat.pow_succ] at hq
        have : a ^ k % 2 = 0 := by
          rw [hq, show 2 ^ u * 2 * q = 2 * (2 ^ u * q) by ac_rfl, Nat.mul_mod_right]
        omega
      | succ v =>
        have hq' : 2 ^ v * a ^ k = 2 ^ u * q := by
          have hmul : 2 * (2 ^ u * q) = 2 * (2 ^ v * a ^ k) := by
            calc 2 * (2 ^ u * q) = 2 ^ (u + 1) * q := by rw [Nat.pow_succ]; ac_rfl
              _ = 2 ^ (v + 1) * a ^ k := hq.symm
              _ = 2 * (2 ^ v * a ^ k) := by rw [Nat.pow_succ]; ac_rfl
          omega
        exact Nat.succ_le_succ (ih v k hak ⟨q, hq'⟩)
  have hap_odd : ∀ k : Nat, a ^ k % 2 = 1 := by
    intro k; induction k with
    | zero => rfl
    | succ k ihk => rw [Nat.pow_succ, Nat.mul_mod, ihk, ha_odd]
  have hl1 : w1.length ≤ w2.length :=
    h2pow_dvd_pow2 w1.length w2.length (s18CountOnes w1) (hap_odd _) ⟨a ^ s18CountOnes w2, hpow_nat.symm⟩
  have hl2 : w2.length ≤ w1.length :=
    h2pow_dvd_pow2 w2.length w1.length (s18CountOnes w2) (hap_odd _) ⟨a ^ s18CountOnes w1, hpow_nat⟩
  have hlen : w1.length = w2.length := by omega
  have h2p := s18P_pow2_pos w2.length
  have ha_eq : a ^ s18CountOnes w2 = a ^ s18CountOnes w1 := by
    rw [hlen] at hpow_nat
    exact Nat.mul_left_cancel h2p hpow_nat
  have hones : s18CountOnes w1 = s18CountOnes w2 := by
    have hlt_pow : ∀ u v : Nat, u < v → a ^ u < a ^ v := by
      intro u v huv
      have hs : v = u + (v - u) := by omega
      have hge : 2 ≤ a ^ (v - u) := by
        have h1 := Nat.pow_le_pow_right (by omega : 0 < a) (by omega : 1 ≤ v - u)
        rw [Nat.pow_one] at h1
        omega
      rw [hs, Nat.pow_add]
      have hap := Nat.pow_pos (by omega : 0 < a) (n := u)
      calc a ^ u = a ^ u * 1 := (Nat.mul_one _).symm
        _ < a ^ u * a ^ (v - u) := Nat.mul_lt_mul_of_pos_left (by omega) hap
    rcases Nat.lt_trichotomy (s18CountOnes w1) (s18CountOnes w2) with hlt | heq' | hgt
    · have := hlt_pow _ _ hlt; omega
    · exact heq'
    · have := hlt_pow _ _ hgt; omega
  have hc_eq : s18MonoidC a w1 = s18MonoidC a w2 := by
    rw [hones] at h0
    have hap : (0 : Int) < (a : Int) ^ s18CountOnes w2 := by
      have := Nat.pow_pos (by omega : 0 < a) (n := s18CountOnes w2)
      rw [← s18P_int_pow_cast]; omega
    have hneg : -(s18MonoidC a w1 : Int) = -(s18MonoidC a w2 : Int) :=
      Int.eq_of_mul_eq_mul_right (by omega) h0
    omega
  apply Classical.byContradiction
  intro hne
  have hf := s18Monoid_freeness_v2 ha_odd w1 w2 hlen hones hne
  dsimp only at hf
  rw [hc_eq, Int.sub_self] at hf
  exact hf.2.2 ⟨0, by simp⟩

def s18Choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => s18Choose n k + s18Choose n (k + 1)

def s18SameLSPairs (Lmax : Nat) : Nat :=
  ((List.range Lmax).map (fun i =>
    let L := i + 1
    ((List.range (L + 1)).map (fun S => let c := s18Choose L S; c * (c - 1) / 2)).sum)).sum

def s18AllNonEmptyWords (Lmax : Nat) : Nat :=
  ((List.range Lmax).map (fun i => 2 ^ (i + 1))).sum

def s18InvPow3 (x : Nat) : Nat → Nat
  | 0 => 0
  | 1 => if x % 3 = 1 then 1 else 2
  | k + 1 =>
      let inv := s18InvPow3 x k
      if (x * inv) % 3 ^ (k + 1) = 1 then inv
      else if (x * (inv + 3 ^ k)) % 3 ^ (k + 1) = 1 then inv + 3 ^ k
      else inv + 2 * 3 ^ k

private theorem s18InvPow3_spec (x : Nat) (hx : x % 3 ≠ 0) : ∀ k : Nat, 1 ≤ k →
    s18InvPow3 x k < 3 ^ k ∧ (x * s18InvPow3 x k) % 3 ^ k = 1 := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [s18InvPow3, Nat.pow_one]
      have hx3 : x % 3 = 1 ∨ x % 3 = 2 := by omega
      rcases hx3 with h1 | h2
      · simp only [h1, ↓reduceIte]; exact ⟨by decide, by rw [Nat.mul_one, h1]⟩
      · simp only [show x % 3 ≠ 1 by omega, ↓reduceIte]; exact ⟨by decide, by rw [Nat.mul_mod, h2]⟩
    | succ k' =>
      have hk1 : 1 ≤ k' + 1 := by omega
      obtain ⟨hlt, hmod⟩ := ih hk1
      let inv := s18InvPow3 x (k' + 1)
      have hdiv : x * inv = 3 ^ (k' + 1) * ((x * inv) / 3 ^ (k' + 1)) + 1 := by
        have hd := Nat.div_add_mod (x * inv) (3 ^ (k' + 1))
        rw [hmod] at hd; exact hd.symm
      have hpow_succ : 3 ^ (k' + 2) = 3 * 3 ^ (k' + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have h1_lt : 1 < 3 ^ (k' + 2) := by
        have : 9 ≤ 3 ^ (k' + 2) :=
          Nat.le_trans (by decide : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
        omega
      let q := (x * inv) / 3 ^ (k' + 1)
      have hcalc : ∀ c : Nat, x * (inv + c * 3 ^ (k' + 1)) =
          3 ^ (k' + 1) * (q + c * x) + 1 := by
        intro c
        calc x * (inv + c * 3 ^ (k' + 1)) = x * inv + 3 ^ (k' + 1) * (c * x) := by
              rw [Nat.mul_add]; ac_rfl
          _ = (3 ^ (k' + 1) * q + 1) + 3 ^ (k' + 1) * (c * x) := by rw [hdiv]
          _ = 3 ^ (k' + 1) * (q + c * x) + 1 := by rw [Nat.mul_add]; omega
      have hmod_case : ∀ c : Nat, (q + c * x) % 3 = 0 →
          (x * (inv + c * 3 ^ (k' + 1))) % 3 ^ (k' + 2) = 1 := by
        intro c hc
        have hdvd : q + c * x = 3 * ((q + c * x) / 3) := by omega
        have heq : x * (inv + c * 3 ^ (k' + 1)) = 3 ^ (k' + 2) * ((q + c * x) / 3) + 1 := by
          calc x * (inv + c * 3 ^ (k' + 1)) = 3 ^ (k' + 1) * (q + c * x) + 1 := hcalc c
            _ = 3 ^ (k' + 1) * (3 * ((q + c * x) / 3)) + 1 := by
                  conv => lhs; arg 1; arg 2; rw [hdvd]
            _ = 3 ^ (k' + 2) * ((q + c * x) / 3) + 1 := by rw [hpow_succ]; ac_rfl
        rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt h1_lt]
      have htrich : q % 3 = 0 ∨ (q + 1 * x) % 3 = 0 ∨ (q + 2 * x) % 3 = 0 := by
        have hx12 : x % 3 = 1 ∨ x % 3 = 2 := by omega
        omega
      by_cases h0 : (x * inv) % 3 ^ (k' + 2) = 1
      · simp only [s18InvPow3]
        change (if (x * inv) % 3 ^ (k' + 2) = 1 then inv
          else if (x * (inv + 3 ^ (k' + 1))) % 3 ^ (k' + 2) = 1 then inv + 3 ^ (k' + 1)
          else inv + 2 * 3 ^ (k' + 1)) < 3 ^ (k' + 2) ∧ _
        simp only [h0, ↓reduceIte]
        exact ⟨by omega, trivial⟩
      · by_cases h1 : (x * (inv + 3 ^ (k' + 1))) % 3 ^ (k' + 2) = 1
        · simp only [s18InvPow3]
          change (if (x * inv) % 3 ^ (k' + 2) = 1 then inv
            else if (x * (inv + 3 ^ (k' + 1))) % 3 ^ (k' + 2) = 1 then inv + 3 ^ (k' + 1)
            else inv + 2 * 3 ^ (k' + 1)) < 3 ^ (k' + 2) ∧ _
          simp only [h0, h1, ↓reduceIte]
          exact ⟨by omega, trivial⟩
        · have hq_nz : q % 3 ≠ 0 := by
            intro hqz
            have hm0 : (x * (inv + 0 * 3 ^ (k' + 1))) % 3 ^ (k' + 2) = 1 :=
              hmod_case 0 (by simpa using hqz)
            simp at hm0
            exact h0 hm0
          have hq1_nz : (q + 1 * x) % 3 ≠ 0 := by
            intro hqz
            have hm1 := hmod_case 1 hqz
            rw [Nat.one_mul] at hm1
            exact h1 hm1
          have hq2 : (q + 2 * x) % 3 = 0 := by omega
          have hm2 := hmod_case 2 hq2
          simp only [s18InvPow3]
          change (if (x * inv) % 3 ^ (k' + 2) = 1 then inv
            else if (x * (inv + 3 ^ (k' + 1))) % 3 ^ (k' + 2) = 1 then inv + 3 ^ (k' + 1)
            else inv + 2 * 3 ^ (k' + 1)) < 3 ^ (k' + 2) ∧ _
          simp only [h0, h1, ↓reduceIte]
          exact ⟨by omega, hm2⟩

def s18DomainRes (w : List Bool) : Nat :=
  let S := s18CountOnes w
  if S = 0 then 0
  else (s18MonoidC 3 w * s18InvPow3 (2 ^ w.length) S) % 3 ^ S

private theorem s18_allSuffixes_pos_domain (w : List Bool) (k : Nat) (hk : 1 ≤ k) :
    let x := s18DomainRes w + 3 ^ s18CountOnes w * k
    1 ≤ x ∧
    3 ^ s18CountOnes w ∣ 2 ^ w.length * x - s18MonoidC 3 w ∧
    s18MonoidC 3 w < 2 ^ w.length * x ∧
    (∀ i : Nat, i ≤ w.length →
      let suf := w.drop i
      3 ^ s18CountOnes suf ∣ 2 ^ suf.length * x - s18MonoidC 3 suf ∧
      s18MonoidC 3 suf < 2 ^ suf.length * x) := by
  intro x
  have hx_ge : 3 ^ s18CountOnes w ≤ x := by
    have : 3 ^ s18CountOnes w * 1 ≤ 3 ^ s18CountOnes w * k := Nat.mul_le_mul_left _ hk
    dsimp only [x]; omega
  have h1_le_x : 1 ≤ x := Nat.le_trans (s18P_pow3_pos _) hx_ge
  have hdvd_main : 3 ^ s18CountOnes w ∣ 2 ^ w.length * x - s18MonoidC 3 w := by
    by_cases hS : s18CountOnes w = 0
    · rw [hS, Nat.pow_zero]; simp
    · have hS1 : 1 ≤ s18CountOnes w := by omega
      have hinv := s18InvPow3_spec (2 ^ w.length) (s18P_pow2_not_dvd3 w.length) (s18CountOnes w) hS1
      have hres : s18DomainRes w = (s18MonoidC 3 w * s18InvPow3 (2 ^ w.length) (s18CountOnes w)) %
          3 ^ s18CountOnes w := by
        simp [s18DomainRes, hS]
      have h3p := s18P_pow3_pos (s18CountOnes w)
      have hmod0 : (2 ^ w.length * x - s18MonoidC 3 w) % 3 ^ s18CountOnes w = 0 := by
        have hmul_mod : (2 ^ w.length * s18DomainRes w) % 3 ^ s18CountOnes w =
            s18MonoidC 3 w % 3 ^ s18CountOnes w := by
          rw [hres]
          calc (2 ^ w.length * ((s18MonoidC 3 w * s18InvPow3 (2 ^ w.length) (s18CountOnes w)) %
                  3 ^ s18CountOnes w)) % 3 ^ s18CountOnes w
              = (2 ^ w.length * (s18MonoidC 3 w * s18InvPow3 (2 ^ w.length) (s18CountOnes w))) %
                  3 ^ s18CountOnes w := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
            _ = (((2 ^ w.length * s18InvPow3 (2 ^ w.length) (s18CountOnes w)) % 3 ^ s18CountOnes w) *
                  (s18MonoidC 3 w % 3 ^ s18CountOnes w)) % 3 ^ s18CountOnes w := by
                rw [show 2 ^ w.length * (s18MonoidC 3 w * s18InvPow3 (2 ^ w.length) (s18CountOnes w)) =
                    (2 ^ w.length * s18InvPow3 (2 ^ w.length) (s18CountOnes w)) * s18MonoidC 3 w by ac_rfl,
                    Nat.mul_mod]
            _ = (1 * (s18MonoidC 3 w % 3 ^ s18CountOnes w)) % 3 ^ s18CountOnes w := by rw [hinv.2]
            _ = s18MonoidC 3 w % 3 ^ s18CountOnes w := by rw [Nat.one_mul, Nat.mod_mod]
        have hx_mod : (2 ^ w.length * x) % 3 ^ s18CountOnes w = s18MonoidC 3 w % 3 ^ s18CountOnes w := by
          dsimp only [x]
          rw [Nat.mul_add, show 2 ^ w.length * (3 ^ s18CountOnes w * k) =
            (2 ^ w.length * k) * 3 ^ s18CountOnes w by ac_rfl, Nat.add_mul_mod_self_right, hmul_mod]
        have hcup := s18MonoidC_upper 3 (by decide) w
        have hle : s18MonoidC 3 w < 2 ^ w.length * x := by
          have : 2 ^ w.length * 3 ^ s18CountOnes w ≤ 2 ^ w.length * x :=
            Nat.mul_le_mul_left _ hx_ge
          have h3p' := s18P_pow3_pos (s18CountOnes w)
          omega
        have hsub : (2 ^ w.length * x - s18MonoidC 3 w) + s18MonoidC 3 w = 2 ^ w.length * x := by omega
        have h1 := congrArg (· % 3 ^ s18CountOnes w) hsub
        dsimp only at h1
        rw [Nat.add_mod, hx_mod] at h1
        have hlt := Nat.mod_lt (2 ^ w.length * x - s18MonoidC 3 w) h3p
        have hlt2 := Nat.mod_lt (s18MonoidC 3 w) h3p
        by_cases hsum : (2 ^ w.length * x - s18MonoidC 3 w) % 3 ^ s18CountOnes w +
            s18MonoidC 3 w % 3 ^ s18CountOnes w < 3 ^ s18CountOnes w
        · rw [Nat.mod_eq_of_lt hsum] at h1; omega
        · have heq : (2 ^ w.length * x - s18MonoidC 3 w) % 3 ^ s18CountOnes w +
              s18MonoidC 3 w % 3 ^ s18CountOnes w =
              3 ^ s18CountOnes w + ((2 ^ w.length * x - s18MonoidC 3 w) % 3 ^ s18CountOnes w +
              s18MonoidC 3 w % 3 ^ s18CountOnes w - 3 ^ s18CountOnes w) := by omega
          rw [heq, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod,
            Nat.mod_eq_of_lt (by omega)] at h1
          omega
      exact Nat.dvd_of_mod_eq_zero hmod0
  have hlt_main : s18MonoidC 3 w < 2 ^ w.length * x := by
    have hcup := s18MonoidC_upper 3 (by decide) w
    have : 2 ^ w.length * 3 ^ s18CountOnes w ≤ 2 ^ w.length * x := Nat.mul_le_mul_left _ hx_ge
    have := s18P_pow3_pos (s18CountOnes w)
    omega
  have hsuf_dvd : ∀ i : Nat, i ≤ w.length →
      3 ^ s18CountOnes (w.drop i) ∣ 2 ^ (w.drop i).length * x - s18MonoidC 3 (w.drop i) ∧
      s18MonoidC 3 (w.drop i) < 2 ^ (w.drop i).length * x := by
    have hcons : ∀ (b : Bool) (rest : List Bool),
        3 ^ s18CountOnes (b :: rest) ∣ 2 ^ (b :: rest).length * x - s18MonoidC 3 (b :: rest) →
        s18MonoidC 3 (b :: rest) < 2 ^ (b :: rest).length * x →
        3 ^ s18CountOnes rest ∣ 2 ^ rest.length * x - s18MonoidC 3 rest ∧
        s18MonoidC 3 rest < 2 ^ rest.length * x := by
      intro b rest ⟨q, hq⟩ hlt_b
      cases b
      · have hlt_r : s18MonoidC 3 rest < 2 ^ rest.length * x := by
          simp only [s18MonoidC, List.length_cons, Nat.pow_succ] at hlt_b
          have h2 : 2 ^ rest.length * 2 * x = 2 * (2 ^ rest.length * x) := by ac_rfl
          omega
        simp only [s18MonoidC, s18CountOnes, List.length_cons, Nat.pow_succ] at hq
        have hq2 : 2 * (2 ^ rest.length * x - s18MonoidC 3 rest) = 3 ^ s18CountOnes rest * q := by
          have h2 : 2 ^ rest.length * 2 * x = 2 * (2 ^ rest.length * x) := by ac_rfl
          omega
        have h3o := s18P_pow3_odd (s18CountOnes rest)
        have hq_even : q % 2 = 0 := by
          have hmod2 : (3 ^ s18CountOnes rest * q) % 2 = 0 := by rw [← hq2]; omega
          rw [Nat.mul_mod, h3o] at hmod2
          omega
        refine ⟨⟨q / 2, ?_⟩, hlt_r⟩
        have h2q : q = 2 * (q / 2) := by omega
        rw [h2q] at hq2
        have hmul : 2 * (2 ^ rest.length * x - s18MonoidC 3 rest) =
            2 * (3 ^ s18CountOnes rest * (q / 2)) := by rw [hq2]; ac_rfl
        omega
      · simp only [s18MonoidC, s18CountOnes, List.length_cons, Nat.pow_succ] at hlt_b hq
        have h2 : 2 ^ rest.length * 2 * x = 2 * (2 ^ rest.length * x) := by ac_rfl
        rw [h2] at hlt_b hq
        have hlt_r : s18MonoidC 3 rest < 2 ^ rest.length * x := by
          have := s18P_pow3_pos (s18CountOnes rest)
          omega
        have hq2 : 2 * (2 ^ rest.length * x - s18MonoidC 3 rest) =
            3 ^ s18CountOnes rest * (3 * q + 1) := by
          have h3q : 3 ^ s18CountOnes rest * 3 * q = 3 ^ s18CountOnes rest * (3 * q) := by ac_rfl
          have hlin : 2 * (2 ^ rest.length * x - s18MonoidC 3 rest) =
              3 ^ s18CountOnes rest * (3 * q) + 3 ^ s18CountOnes rest := by
            rw [← h3q, ← hq]; omega
          calc 2 * (2 ^ rest.length * x - s18MonoidC 3 rest)
              = 3 ^ s18CountOnes rest * (3 * q) + 3 ^ s18CountOnes rest := hlin
            _ = 3 ^ s18CountOnes rest * (3 * q + 1) := by rw [Nat.mul_add, Nat.mul_one]
        have h3o := s18P_pow3_odd (s18CountOnes rest)
        have h3q_even : (3 * q + 1) % 2 = 0 := by
          have hmod2 : (3 ^ s18CountOnes rest * (3 * q + 1)) % 2 = 0 := by rw [← hq2]; omega
          rw [Nat.mul_mod, h3o] at hmod2
          omega
        refine ⟨⟨(3 * q + 1) / 2, ?_⟩, hlt_r⟩
        have h2q : 3 * q + 1 = 2 * ((3 * q + 1) / 2) := by omega
        rw [h2q] at hq2
        have hmul : 2 * (2 ^ rest.length * x - s18MonoidC 3 rest) =
            2 * (3 ^ s18CountOnes rest * ((3 * q + 1) / 2)) := by rw [hq2]; ac_rfl
        omega
    intro i hi
    induction i with
    | zero => simpa using And.intro hdvd_main hlt_main
    | succ i ih =>
      have ih' := ih (by omega)
      cases hdrop : w.drop i with
      | nil =>
        have hlen_d : (w.drop i).length = 0 := by rw [hdrop]; rfl
        rw [List.length_drop] at hlen_d
        omega
      | cons b rest =>
        have hd_succ : w.drop (i + 1) = (w.drop i).drop 1 := by
          simp [List.drop_drop, Nat.add_comm]
        rw [hd_succ, hdrop]
        rw [hdrop] at ih'
        exact hcons b rest ih'.1 ih'.2
  exact ⟨h1_le_x, hdvd_main, hlt_main, hsuf_dvd⟩

/-- Rational affine map `x ↦ (numA * x + numB) / den` for exact `G_+` / `BS(2,3)` algebra. -/
structure S18Aff where
  numA : Int
  numB : Int
  den : Nat

def s18AffEq (f g : S18Aff) : Prop :=
  f.numA * (g.den : Int) = g.numA * (f.den : Int) ∧
  f.numB * (g.den : Int) = g.numB * (f.den : Int)

def s18AffComp (f g : S18Aff) : S18Aff :=
  ⟨f.numA * g.numA, f.numA * g.numB + f.numB * (g.den : Int), f.den * g.den⟩

def s18AffInv (f : S18Aff) : S18Aff :=
  if 0 ≤ f.numA then
    ⟨(f.den : Int), -f.numB, Int.natAbs f.numA⟩
  else
    ⟨-(f.den : Int), f.numB, Int.natAbs f.numA⟩

def s18AffPow (f : S18Aff) : Nat → S18Aff
  | 0 => ⟨1, 0, 1⟩
  | k + 1 => s18AffComp f (s18AffPow f k)

private theorem s18Aff_bs12_distortion (t1 : S18Aff) (ht1 : s18AffEq t1 ⟨1, 1, 1⟩) :
    ∀ k : Nat,
      let g0p : S18Aff := ⟨2, 0, 1⟩
      s18AffEq (s18AffComp (s18AffPow g0p k) (s18AffComp t1 (s18AffPow (s18AffInv g0p) k)))
        ⟨1, (2 : Int) ^ k, 1⟩ := by
  intro k g0p
  have ht1a : t1.numA = (t1.den : Int) := by simpa [s18AffEq] using ht1.1
  have ht1b : t1.numB = (t1.den : Int) := by simpa [s18AffEq] using ht1.2
  have hpow_g0 : ∀ m : Nat, s18AffPow g0p m = ⟨(2 : Int) ^ m, 0, 1⟩ := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      rw [s18AffPow, ih]
      simp [s18AffComp, g0p, Int.pow_succ, Int.mul_comm]
  have hpow_inv : ∀ m : Nat, s18AffPow (s18AffInv g0p) m = ⟨1, 0, 2 ^ m⟩ := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      rw [s18AffPow, ih]
      unfold s18AffComp s18AffInv
      dsimp only [g0p]
      simp [Nat.pow_succ, Nat.mul_comm]
  rw [hpow_g0 k, hpow_inv k]
  simp only [s18AffComp, s18AffEq, ht1a, ht1b, Int.ofNat_mul, Int.ofNat_one]
  have hpow_cast : ((2 ^ k : Nat) : Int) = (2 : Int) ^ k := s18P_int_pow_cast 2 k
  rw [hpow_cast]
  constructor
  · simp; ac_rfl
  · simp; try ac_rfl

private theorem s18P_part1_checks :
    s18SameLSPairs 6 = 574 ∧
    s18SameLSPairs 8 = 8533 ∧
    s18AllNonEmptyWords 8 = 510 ∧
    s18AllNonEmptyWords 5 = 62 ∧
    (let g0p : S18Aff := ⟨2, 0, 1⟩
     let g1p : S18Aff := ⟨2, -1, 3⟩
     let comm := s18AffComp (s18AffComp g1p g0p) (s18AffInv (s18AffComp g0p g1p))
     let a31 := s18AffComp g0p (s18AffInv g1p)
     let t1 := s18AffComp a31 (s18AffComp comm (s18AffInv a31))
     let m3 := s18AffComp (s18AffInv t1) a31
     let m32 := s18AffComp m3 (s18AffInv g0p)
     let c0 := s18AffComp (s18AffComp g0p g1p) (s18AffComp (s18AffInv g0p) (s18AffInv g1p))
     let c1 := s18AffComp g0p (s18AffComp c0 (s18AffInv g0p))
     let mcomm := s18AffComp c0 (s18AffComp c1 (s18AffComp (s18AffInv c0) (s18AffInv c1)))
     let bs_lhs := s18AffComp m32 (s18AffComp (s18AffPow t1 2) (s18AffInv m32))
     let bs_rhs := s18AffPow t1 3
     let bs_comm_elem := s18AffComp m32 (s18AffComp t1 (s18AffInv m32))
     let bs_comm := s18AffComp bs_comm_elem (s18AffComp t1
       (s18AffComp (s18AffInv bs_comm_elem) (s18AffInv t1)))
     let g0_5 : S18Aff := ⟨2, 0, 1⟩
     let g1_5 : S18Aff := ⟨2, -1, 5⟩
     let c5_0 := s18AffComp (s18AffComp g0_5 g1_5) (s18AffComp (s18AffInv g0_5) (s18AffInv g1_5))
     let c5_1 := s18AffComp g0_5 (s18AffComp c5_0 (s18AffInv g0_5))
     let mcomm5 := s18AffComp c5_0 (s18AffComp c5_1 (s18AffComp (s18AffInv c5_0) (s18AffInv c5_1)))
     decide (comm.numA * 3 = 3 * comm.den ∧ comm.numB * 3 = 1 * comm.den) &&
     decide (a31.numA * 1 = 3 * a31.den ∧ a31.numB * 1 = 1 * a31.den) &&
     decide (t1.numA * 1 = 1 * t1.den ∧ t1.numB * 1 = 1 * t1.den) &&
     decide (m3.numA * 1 = 3 * m3.den ∧ m3.numB * 1 = 0 * m3.den) &&
     decide (m32.numA * 2 = 3 * m32.den ∧ m32.numB * 2 = 0 * m32.den) &&
     decide (mcomm.numA * 1 = 1 * mcomm.den ∧ mcomm.numB * 1 = 0 * mcomm.den) &&
     decide (bs_lhs.numA * bs_rhs.den = bs_rhs.numA * bs_lhs.den ∧
       bs_lhs.numB * bs_rhs.den = bs_rhs.numB * bs_lhs.den) &&
     decide (bs_comm.numA * 1 = 1 * bs_comm.den ∧ bs_comm.numB * 1 = 0 * bs_comm.den) &&
     decide (mcomm5.numA * 1 = 1 * mcomm5.den ∧ mcomm5.numB * 1 = 0 * mcomm5.den)) = true := by
  decide

/-- **Track P (`No-Go #27` Part 1, Erratum P-1): Free Monoid `M_+ ≅ F_2^+` (`v_2(ΔC) = j_0`),
    `574` (`L ≤ 6`) vs `8533` (`L ≤ 8`) Same-`(L, S)` Pairs, `ℕ^+` Congruence Domains,
    Metabelian Collapse of `BS(2,3)`, `BS(1,2)` Distortion, and Triple Controls (`46P` §1)**. -/
theorem nogo27_monoid_freeness_bs23_and_controls :
    (∀ a : Nat, a % 2 = 1 → 3 ≤ a → ∀ w1 w2 : List Bool,
      (∀ x : Int, s18MonoidApplyDen a w1 x * (a : Int) ^ s18CountOnes w2 =
        s18MonoidApplyDen a w2 x * (a : Int) ^ s18CountOnes w1) →
      w1 = w2) ∧
    (∀ a : Nat, a % 2 = 1 → ∀ w1 w2 : List Bool,
      w1.length = w2.length → s18CountOnes w1 = s18CountOnes w2 → w1 ≠ w2 →
      2 ^ s18MonoidFirstDiff w1 w2 ∣
        Int.natAbs ((s18MonoidC a w1 : Int) - (s18MonoidC a w2 : Int)) ∧
      ¬ 2 ^ (s18MonoidFirstDiff w1 w2 + 1) ∣
        Int.natAbs ((s18MonoidC a w1 : Int) - (s18MonoidC a w2 : Int))) ∧
    (s18SameLSPairs 6 = 574 ∧ s18SameLSPairs 8 = 8533 ∧
     s18AllNonEmptyWords 8 = 510 ∧ s18AllNonEmptyWords 5 = 62) ∧
    (∀ (w : List Bool) (k : Nat), 1 ≤ k →
      let x := s18DomainRes w + 3 ^ s18CountOnes w * k
      1 ≤ x ∧ ∀ i : Nat, i ≤ w.length →
        3 ^ s18CountOnes (w.drop i) ∣ 2 ^ (w.drop i).length * x - s18MonoidC 3 (w.drop i) ∧
        s18MonoidC 3 (w.drop i) < 2 ^ (w.drop i).length * x) ∧
    (let g0p : S18Aff := ⟨2, 0, 1⟩
     let g1p : S18Aff := ⟨2, -1, 3⟩
     let comm := s18AffComp (s18AffComp g1p g0p) (s18AffInv (s18AffComp g0p g1p))
     let a31 := s18AffComp g0p (s18AffInv g1p)
     let t1 := s18AffComp a31 (s18AffComp comm (s18AffInv a31))
     let m3 := s18AffComp (s18AffInv t1) a31
     let m32 := s18AffComp m3 (s18AffInv g0p)
     let c0 := s18AffComp (s18AffComp g0p g1p) (s18AffComp (s18AffInv g0p) (s18AffInv g1p))
     let c1 := s18AffComp g0p (s18AffComp c0 (s18AffInv g0p))
     let mcomm := s18AffComp c0 (s18AffComp c1 (s18AffComp (s18AffInv c0) (s18AffInv c1)))
     let bs_comm_elem := s18AffComp m32 (s18AffComp t1 (s18AffInv m32))
     let bs_comm := s18AffComp bs_comm_elem (s18AffComp t1
       (s18AffComp (s18AffInv bs_comm_elem) (s18AffInv t1)))
     s18AffEq comm ⟨3, 1, 3⟩ ∧ s18AffEq a31 ⟨3, 1, 1⟩ ∧ s18AffEq t1 ⟨1, 1, 1⟩ ∧
     s18AffEq m3 ⟨3, 0, 1⟩ ∧ s18AffEq m32 ⟨3, 0, 2⟩ ∧
     s18AffEq mcomm ⟨1, 0, 1⟩ ∧
     s18AffEq (s18AffComp m32 (s18AffComp (s18AffPow t1 2) (s18AffInv m32))) (s18AffPow t1 3) ∧
     s18AffEq bs_comm ⟨1, 0, 1⟩ ∧
     (∀ k : Nat, s18AffEq
       (s18AffComp (s18AffPow g0p k) (s18AffComp t1 (s18AffPow (s18AffInv g0p) k)))
       ⟨1, (2 : Int) ^ k, 1⟩)) ∧
    (let iota : S18Aff := ⟨-1, 0, 1⟩
     let g0p : S18Aff := ⟨2, 0, 1⟩
     let g1p : S18Aff := ⟨2, -1, 3⟩
     let g0m : S18Aff := ⟨2, 0, 1⟩
     let g1m : S18Aff := ⟨2, 1, 3⟩
     let g0_5 : S18Aff := ⟨2, 0, 1⟩
     let g1_5 : S18Aff := ⟨2, -1, 5⟩
     let c5_0 := s18AffComp (s18AffComp g0_5 g1_5) (s18AffComp (s18AffInv g0_5) (s18AffInv g1_5))
     let c5_1 := s18AffComp g0_5 (s18AffComp c5_0 (s18AffInv g0_5))
     let mcomm5 := s18AffComp c5_0 (s18AffComp c5_1 (s18AffComp (s18AffInv c5_0) (s18AffInv c5_1)))
     s18AffEq (s18AffComp iota (s18AffComp g0p (s18AffInv iota))) g0m ∧
     s18AffEq (s18AffComp iota (s18AffComp g1p (s18AffInv iota))) g1m ∧
     s18AffEq mcomm5 ⟨1, 0, 1⟩ ∧
     (∀ M : Int, M ≠ 0 →
       let scM : S18Aff := ⟨M, 0, 1⟩
       let g1M : S18Aff := ⟨2, -M, 3⟩
       s18AffEq (s18AffComp (s18AffInv scM) (s18AffComp g1M scM)) g1p)) := by
  have hp := s18P_part1_checks
  rcases hp with ⟨h574, h8533, h510, h62, haff⟩
  dsimp only at haff
  simp only [Bool.and_eq_true, decide_eq_true_eq] at haff
  rcases haff with ⟨⟨⟨⟨⟨⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩, hc5⟩, hc6⟩, hc7⟩, hc8⟩, hc9⟩
  refine ⟨fun a ha3 ha4 w1 w2 h => s18Monoid_distinct_of_eq_apply ha3 ha4 w1 w2 h,
    fun a ha w1 w2 hl ho hne =>
      let r := s18Monoid_freeness_v2 ha w1 w2 hl ho hne
      ⟨r.2.1, r.2.2⟩,
    ⟨h574, h8533, h510, h62⟩,
    fun w k hk =>
      let r := s18_allSuffixes_pos_domain w k hk
      ⟨r.1, r.2.2.2⟩,
    ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, s18Aff_bs12_distortion _ hc3⟩,
    ⟨by simp [s18AffEq, s18AffComp, s18AffInv], by simp [s18AffEq, s18AffComp, s18AffInv], hc9, ?_⟩⟩
  intro M hM
  simp only [s18AffComp, s18AffInv, s18AffEq, Int.natCast_mul, Int.natCast_one]
  by_cases hMp : 0 ≤ M
  · simp only [hMp, ↓reduceIte]
    have habs : (Int.natAbs M : Int) = M := by
      cases M with | ofNat _ => rfl | negSucc _ => simp at hMp
    rw [habs, show ((3 : Nat) : Int) = 3 from rfl]
    constructor
    · ac_rfl
    · simp [Int.neg_mul, Int.mul_neg]
  · simp only [hMp, ↓reduceIte]
    have habs : (Int.natAbs M : Int) = -M := by
      cases M with | ofNat n => exact absurd (Int.ofNat_nonneg n) hMp | negSucc _ => rfl
    rw [habs, show ((3 : Nat) : Int) = 3 from rfl]
    constructor
    · simp [Int.neg_mul, Int.mul_neg]; congr 1; ac_rfl
    · simp [Int.neg_mul, Int.mul_neg]

/-- Part 2: Carry-nucleus contraction, `Φ_±` mod-`2^k` bijections, & `ℕ^+` Cuntz partition. -/
def s18MapAC (a c n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else a * (n / 2) + c

def s18IterAC (a c : Nat) : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => s18IterAC a c k (s18MapAC a c n)

def s18PhiVec (f : Nat → Nat) : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, n => decide (n % 2 = 1) :: s18PhiVec f k (f n)

def s18TZPlus (x : Int) : Int :=
  if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def s18TZMinus (x : Int) : Int :=
  if x % 2 = 0 then x / 2 else (3 * x - 1) / 2

def s18IterZ (f : Int → Int) : Nat → Int → Int
  | 0, x => x
  | k + 1, x => s18IterZ f k (f x)

def s18PhiZ (f : Int → Int) : Nat → Int → List Bool
  | 0, _ => []
  | k + 1, x => decide (x % 2 ≠ 0) :: s18PhiZ f k (f x)

private theorem s18_phiVec_mod_pow2 {a c : Nat} (ha : a % 2 = 1) :
    ∀ k x y : Nat, s18PhiVec (s18MapAC a c) k x = s18PhiVec (s18MapAC a c) k y ↔
      x % 2 ^ k = y % 2 ^ k := by
  intro k
  induction k with
  | zero => intro x y; simp [s18PhiVec, Nat.pow_zero, Nat.mod_one]
  | succ k ih =>
    intro x y
    simp only [s18PhiVec, List.cons.injEq, decide_eq_decide]
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hmod_div : ∀ u v : Nat,
        u % 2 ^ (k + 1) = v % 2 ^ (k + 1) ↔
        (u % 2 = v % 2 ∧ (u / 2) % 2 ^ k = (v / 2) % 2 ^ k) := by
      intro u v
      have hu : u = 2 * (u / 2) + u % 2 := (Nat.div_add_mod u 2).symm
      have hv : v = 2 * (v / 2) + v % 2 := (Nat.div_add_mod v 2).symm
      have h2k := s18P_pow2_pos k
      have hum : u % (2 * 2 ^ k) = 2 * ((u / 2) % 2 ^ k) + u % 2 := by
        have h1 : (u / 2) = 2 ^ k * (u / 2 / 2 ^ k) + (u / 2) % 2 ^ k :=
          (Nat.div_add_mod (u / 2) (2 ^ k)).symm
        have h2 : u = 2 * 2 ^ k * (u / 2 / 2 ^ k) + (2 * ((u / 2) % 2 ^ k) + u % 2) := by
          calc u = 2 * (u / 2) + u % 2 := hu
            _ = 2 * (2 ^ k * (u / 2 / 2 ^ k) + (u / 2) % 2 ^ k) + u % 2 := by
                conv => lhs; arg 1; arg 2; rw [h1]
            _ = 2 * 2 ^ k * (u / 2 / 2 ^ k) + (2 * ((u / 2) % 2 ^ k) + u % 2) := by
                rw [Nat.mul_add]; ac_rfl
        have hlt : 2 * ((u / 2) % 2 ^ k) + u % 2 < 2 * 2 ^ k := by
          have := Nat.mod_lt (u / 2) h2k
          omega
        conv => lhs; rw [h2]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      have hvm : v % (2 * 2 ^ k) = 2 * ((v / 2) % 2 ^ k) + v % 2 := by
        have h1 : (v / 2) = 2 ^ k * (v / 2 / 2 ^ k) + (v / 2) % 2 ^ k :=
          (Nat.div_add_mod (v / 2) (2 ^ k)).symm
        have h2 : v = 2 * 2 ^ k * (v / 2 / 2 ^ k) + (2 * ((v / 2) % 2 ^ k) + v % 2) := by
          calc v = 2 * (v / 2) + v % 2 := hv
            _ = 2 * (2 ^ k * (v / 2 / 2 ^ k) + (v / 2) % 2 ^ k) + v % 2 := by
                conv => lhs; arg 1; arg 2; rw [h1]
            _ = 2 * 2 ^ k * (v / 2 / 2 ^ k) + (2 * ((v / 2) % 2 ^ k) + v % 2) := by
                rw [Nat.mul_add]; ac_rfl
        have hlt : 2 * ((v / 2) % 2 ^ k) + v % 2 < 2 * 2 ^ k := by
          have := Nat.mod_lt (v / 2) h2k
          omega
        conv => lhs; rw [h2]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rw [hpow, hum, hvm]
      omega
    rw [ih, hmod_div]
    constructor
    · rintro ⟨hbit, hrec⟩
      have hpar : x % 2 = y % 2 := by omega
      refine ⟨hpar, ?_⟩
      by_cases hx0 : x % 2 = 0
      · have hy0 : y % 2 = 0 := by omega
        simpa [s18MapAC, hx0, hy0] using hrec
      · have hy1 : y % 2 ≠ 0 := by omega
        simp only [s18MapAC, hx0, hy1, ↓reduceIte] at hrec
        have h2k := s18P_pow2_pos k
        have hdvd_diff : ∀ p q : Nat, p ≤ q → (a * p + c) % 2 ^ k = (a * q + c) % 2 ^ k →
            p % 2 ^ k = q % 2 ^ k := by
          intro p q hpq hmq
          have hdvd_a : 2 ^ k ∣ a * (q - p) := by
            have heq : a * (q - p) + (a * p + c) = a * q + c := by
              rw [Nat.mul_sub_left_distrib]
              have : a * p ≤ a * q := Nat.mul_le_mul_left a hpq
              omega
            have h1 := congrArg (· % 2 ^ k) heq
            dsimp only at h1
            rw [Nat.add_mod, hmq] at h1
            have hlt1 := Nat.mod_lt (a * (q - p)) h2k
            have hlt2 := Nat.mod_lt (a * q + c) h2k
            have hmod0 : a * (q - p) % 2 ^ k = 0 := by
              by_cases hs : a * (q - p) % 2 ^ k + (a * q + c) % 2 ^ k < 2 ^ k
              · rw [Nat.mod_eq_of_lt hs] at h1; omega
              · have hs2 : a * (q - p) % 2 ^ k + (a * q + c) % 2 ^ k =
                    2 ^ k + (a * (q - p) % 2 ^ k + (a * q + c) % 2 ^ k - 2 ^ k) := by omega
                rw [hs2, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod,
                  Nat.mod_eq_of_lt (by omega)] at h1
                omega
            exact Nat.dvd_of_mod_eq_zero hmod0
          have hdvd := s18P_dvd_pow2_of_odd_mul k a (q - p) ha hdvd_a
          rcases hdvd with ⟨t, ht⟩
          have hq_eq : q = p + 2 ^ k * t := by omega
          rw [hq_eq, Nat.add_mul_mod_self_left]
        by_cases hle : x / 2 ≤ y / 2
        · exact hdvd_diff (x / 2) (y / 2) hle hrec
        · exact (hdvd_diff (y / 2) (x / 2) (by omega) hrec.symm).symm
    · rintro ⟨hpar, hdiv⟩
      refine ⟨by omega, ?_⟩
      by_cases hx0 : x % 2 = 0
      · have hy0 : y % 2 = 0 := by omega
        simpa [s18MapAC, hx0, hy0] using hdiv
      · have hy1 : y % 2 ≠ 0 := by omega
        simp only [s18MapAC, hx0, hy1, ↓reduceIte]
        rw [Nat.add_mod, Nat.mul_mod, hdiv, ← Nat.mul_mod, ← Nat.add_mod]

private theorem s18TZMinus_neg (x : Int) : s18TZMinus (-x) = -s18TZPlus x := by
  unfold s18TZMinus s18TZPlus
  by_cases h : x % 2 = 0
  · have hneg : (-x) % 2 = 0 := by omega
    simp only [h, hneg, ↓reduceIte]
    omega
  · have hneg : (-x) % 2 ≠ 0 := by omega
    simp only [h, hneg, ↓reduceIte]
    omega

private theorem s18IterZ_neg (k : Nat) (x : Int) :
    s18IterZ s18TZMinus k (-x) = -s18IterZ s18TZPlus k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [s18IterZ, s18TZMinus_neg]
    exact ih (s18TZPlus x)

private theorem s18PhiZ_neg (k : Nat) (x : Int) :
    s18PhiZ s18TZMinus k (-x) = s18PhiZ s18TZPlus k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [s18PhiZ, List.cons.injEq, decide_eq_decide, s18TZMinus_neg]
    exact ⟨by omega, ih (s18TZPlus x)⟩

/-- **Track P (`No-Go #27` Part 2): Carry-Nucleus Contraction Outside `{-1..a}`,
    `Φ_±` & `Φ_5` Mod-`2^k` Bijections & Conjugacy, and `ℕ^+` Cuntz Partition (`46P` §2)**. -/
theorem nogo27_carry_nuclei_phi_bijection_and_cuntz_partition :
    (∀ a b : Int, 1 ≤ a →
      (b < -1 → b < b / 2 ∧ b / 2 ≤ -1) ∧
      (a < b → b / 2 < b ∧ 0 ≤ b / 2) ∧
      (-1 ≤ b → b ≤ a →
        (-1 ≤ b / 2 ∧ b / 2 ≤ a) ∧ (-1 ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ a))) ∧
    (∀ b ∈ ([0, 1, 2] : List Int), b / 2 ∈ ([0, 1, 2] : List Int) ∧ (3 + b) / 2 ∈ ([0, 1, 2] : List Int)) ∧
    (∀ b ∈ ([0, 1, 2, 3, 4] : List Int),
      b / 2 ∈ ([0, 1, 2, 3, 4] : List Int) ∧ (5 + b) / 2 ∈ ([0, 1, 2, 3, 4] : List Int)) ∧
    ((∀ k x y : Nat, s18PhiVec T k x = s18PhiVec T k y ↔ x % 2 ^ k = y % 2 ^ k) ∧
     (∀ k x y : Nat, s18PhiVec TMinus k x = s18PhiVec TMinus k y ↔ x % 2 ^ k = y % 2 ^ k) ∧
     (∀ k x y : Nat, s18PhiVec T5 k x = s18PhiVec T5 k y ↔ x % 2 ^ k = y % 2 ^ k) ∧
     (∀ k : Nat, ∀ x : Int, s18PhiZ s18TZMinus k (-x) = s18PhiZ s18TZPlus k x)) ∧
    (∀ m : Nat, 1 ≤ m →
      ((∃ n : Nat, 1 ≤ n ∧ 2 * n = m ∧ T m = n) ↔ m % 2 = 0) ∧
      ((∃ n : Nat, 2 ≤ n ∧ n % 3 = 2 ∧ (2 * n - 1) / 3 = m ∧ T m = n) ↔ m % 2 = 1) ∧
      ((∃ n : Nat, 1 ≤ n ∧ n % 3 = 1 ∧ (2 * n + 1) / 3 = m ∧ TMinus m = n) ↔ m % 2 = 1) ∧
      ((∃ n : Nat, 3 ≤ n ∧ n % 5 = 3 ∧ (2 * n - 1) / 5 = m ∧ T5 m = n) ↔ m % 2 = 1)) ∧
    (∀ M : Nat, 1 ≤ M → M % 2 = 1 → ∀ m : Nat, 1 ≤ m →
      (m % 2 = 0 → ∃ n : Nat, 1 ≤ n ∧ 2 * n = m) ∧
      (m % 2 = 1 → ∃ n : Nat, (M + 3) / 2 ≤ n ∧ (2 * n - M) % 3 = 0 ∧ (2 * n - M) / 3 = m)) := by
  have hT_eq : T = s18MapAC 3 2 := by
    funext n; unfold T s18MapAC; by_cases h : n % 2 = 0 <;> simp [h] <;> omega
  have hTm_eq : TMinus = s18MapAC 3 1 := by
    funext n; unfold TMinus s18MapAC; by_cases h : n % 2 = 0 <;> simp [h] <;> omega
  have hT5_eq : T5 = s18MapAC 5 3 := by
    funext n; unfold T5 s18MapAC; by_cases h : n % 2 = 0 <;> simp [h] <;> omega
  refine ⟨?_, by decide, by decide, ?_, ?_, ?_⟩
  · intro a b ha
    exact ⟨fun h => ⟨by omega, by omega⟩, fun h => ⟨by omega, by omega⟩,
      fun h1 h2 => ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩
  · refine ⟨?_, ?_, ?_, s18PhiZ_neg⟩
    · rw [hT_eq]; exact s18_phiVec_mod_pow2 (by decide)
    · rw [hTm_eq]; exact s18_phiVec_mod_pow2 (by decide)
    · rw [hT5_eq]; exact s18_phiVec_mod_pow2 (by decide)
  · intro m hm
    refine ⟨?_, ?_, ?_, ?_⟩
    · constructor
      · rintro ⟨n, _, rfl, _⟩; omega
      · intro he; refine ⟨m / 2, by omega, by omega, ?_⟩
        unfold T; simp [he]
    · constructor
      · rintro ⟨n, hn, hm3, rfl, _⟩; omega
      · intro ho
        refine ⟨(3 * m + 1) / 2, by omega, by omega, by omega, ?_⟩
        unfold T; simp only [if_neg (by omega : m % 2 ≠ 0)]
    · constructor
      · rintro ⟨n, hn, hm3, rfl, _⟩; omega
      · intro ho
        refine ⟨(3 * m - 1) / 2, by omega, by omega, by omega, ?_⟩
        unfold TMinus; simp only [if_neg (by omega : m % 2 ≠ 0)]
    · constructor
      · rintro ⟨n, hn, hm5, rfl, _⟩; omega
      · intro ho
        refine ⟨(5 * m + 1) / 2, by omega, by omega, by omega, ?_⟩
        unfold T5; simp only [if_neg (by omega : m % 2 ≠ 0)]
  · intro M hM hMod m hm
    refine ⟨fun he => ⟨m / 2, by omega, by omega⟩, fun ho => ?_⟩
    refine ⟨(3 * m + M) / 2, by omega, by omega, by omega⟩

/-- Part 3: Mod-`2^k` `2-to-1` preimages, **Erratum P-1** explicit weighted step-transfer
    `A_K^± := P_{2^{-1}} + (1/3) P_{(3r ± 1)/2}` and `A_{5,K} := P_{2^{-1}} + (1/5) P_{(5r+1)/2}`,
    `E_K^+ ≅ E_K^-`, rationalized `KMS_β` brackets, and `S^*_{lf}(7,120)` / `T_pert`. -/
def s18InvPow2P (x : Nat) : Nat → Nat
  | 0 => 0
  | 1 => 1
  | k + 1 =>
      let inv := s18InvPow2P x k
      if (x * inv) % 2 ^ (k + 1) = 1 then inv else inv + 2 ^ k

private theorem s18InvPow2P_spec (x : Nat) (hx : x % 2 = 1) : ∀ k : Nat, 1 ≤ k →
    s18InvPow2P x k < 2 ^ k ∧ (x * s18InvPow2P x k) % 2 ^ k = 1 := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp only [s18InvPow2P, Nat.pow_one, Nat.mul_one]; exact ⟨by decide, by omega⟩
    | succ k' =>
      have hk1 : 1 ≤ k' + 1 := by omega
      obtain ⟨hlt, hmod⟩ := ih hk1
      let inv := s18InvPow2P x (k' + 1)
      have hdiv : x * inv = 2 ^ (k' + 1) * ((x * inv) / 2 ^ (k' + 1)) + 1 := by
        have hd := Nat.div_add_mod (x * inv) (2 ^ (k' + 1))
        rw [hmod] at hd; exact hd.symm
      have hpow_succ : 2 ^ (k' + 2) = 2 * 2 ^ (k' + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      by_cases h1 : (x * inv) % 2 ^ (k' + 2) = 1
      · simp only [s18InvPow2P]
        change (if (x * inv) % 2 ^ (k' + 2) = 1 then inv else inv + 2 ^ (k' + 1)) < 2 ^ (k' + 2) ∧
          (x * if (x * inv) % 2 ^ (k' + 2) = 1 then inv else inv + 2 ^ (k' + 1)) % 2 ^ (k' + 2) = 1
        simp only [h1, ↓reduceIte]; exact ⟨by omega, trivial⟩
      · have hq_odd : ((x * inv) / 2 ^ (k' + 1)) % 2 = 1 := by
          let q := (x * inv) / 2 ^ (k' + 1)
          have hq2 : x * inv = 2 ^ (k' + 2) * (q / 2) + ((q % 2) * 2 ^ (k' + 1) + 1) := by
            have hqsplit : 2 * (q / 2) + q % 2 = q := Nat.div_add_mod q 2
            calc x * inv = 2 ^ (k' + 1) * q + 1 := hdiv
              _ = 2 ^ (k' + 1) * (2 * (q / 2) + q % 2) + 1 := by
                  conv => lhs; arg 1; arg 2; rw [← hqsplit]
              _ = 2 ^ (k' + 2) * (q / 2) + ((q % 2) * 2 ^ (k' + 1) + 1) := by
                  rw [hpow_succ, Nat.mul_add]; ac_rfl
          have hrem_lt : q % 2 * 2 ^ (k' + 1) + 1 < 2 ^ (k' + 2) := by
            have hqlt : q % 2 ≤ 1 := by omega
            have h2p : 2 ≤ 2 ^ (k' + 1) :=
              Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hk1)
            have : q % 2 * 2 ^ (k' + 1) ≤ 1 * 2 ^ (k' + 1) := Nat.mul_le_mul_right _ hqlt
            omega
          have hmod_val : (x * inv) % 2 ^ (k' + 2) = q % 2 * 2 ^ (k' + 1) + 1 := by
            rw [hq2, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
          have hq0 : q % 2 ≠ 0 := by
            intro hz; rw [hz, Nat.zero_mul, Nat.zero_add] at hmod_val; exact h1 hmod_val
          omega
        have hadd_mod : (x * (inv + 2 ^ (k' + 1))) % 2 ^ (k' + 2) = 1 := by
          let q := (x * inv) / 2 ^ (k' + 1)
          have hfac : x * (inv + 2 ^ (k' + 1)) = 2 ^ (k' + 1) * (q + x) + 1 := by
            calc x * (inv + 2 ^ (k' + 1)) = x * inv + 2 ^ (k' + 1) * x := by
                  rw [Nat.mul_add, Nat.mul_comm x (2 ^ (k' + 1))]
              _ = (2 ^ (k' + 1) * q + 1) + 2 ^ (k' + 1) * x := by rw [hdiv]
              _ = 2 ^ (k' + 1) * (q + x) + 1 := by rw [Nat.mul_add]; omega
          have hqx_even : (q + x) % 2 = 0 := by omega
          have hqx2 : q + x = 2 * ((q + x) / 2) := by omega
          have hmod2 : x * (inv + 2 ^ (k' + 1)) = 2 ^ (k' + 2) * ((q + x) / 2) + 1 := by
            calc x * (inv + 2 ^ (k' + 1)) = 2 ^ (k' + 1) * (q + x) + 1 := hfac
              _ = 2 ^ (k' + 1) * (2 * ((q + x) / 2)) + 1 := by
                  conv => lhs; arg 1; arg 2; rw [hqx2]
              _ = 2 ^ (k' + 2) * ((q + x) / 2) + 1 := by rw [hpow_succ]; ac_rfl
          have h1lt : 1 < 2 ^ (k' + 2) := by
            have : 4 ≤ 2 ^ (k' + 2) :=
              Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
            omega
          rw [hmod2, Nat.mul_add_mod, Nat.mod_eq_of_lt h1lt]
        simp only [s18InvPow2P]
        change (if (x * inv) % 2 ^ (k' + 2) = 1 then inv else inv + 2 ^ (k' + 1)) < 2 ^ (k' + 2) ∧
          (x * if (x * inv) % 2 ^ (k' + 2) = 1 then inv else inv + 2 ^ (k' + 1)) % 2 ^ (k' + 2) = 1
        simp only [h1, ↓reduceIte]; exact ⟨by omega, hadd_mod⟩

private theorem s18_preimage_2to1_ac {a c : Nat} (ha : a % 2 = 1) (k y : Nat)
    (hk : 1 ≤ k) (hy : y < 2 ^ k) :
    (∃ x0 : Nat, x0 < 2 ^ (k + 1) ∧ x0 % 2 = 0 ∧ s18MapAC a c x0 % 2 ^ k = y ∧
      ∀ x' : Nat, x' < 2 ^ (k + 1) → x' % 2 = 0 → s18MapAC a c x' % 2 ^ k = y → x' = x0) ∧
    (∃ x1 : Nat, x1 < 2 ^ (k + 1) ∧ x1 % 2 = 1 ∧ s18MapAC a c x1 % 2 ^ k = y ∧
      ∀ x' : Nat, x' < 2 ^ (k + 1) → x' % 2 = 1 → s18MapAC a c x' % 2 ^ k = y → x' = x1) := by
  have h2k := s18P_pow2_pos k
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  constructor
  · refine ⟨2 * y, by rw [hpow]; omega, by omega, ?_, ?_⟩
    · simp only [s18MapAC, show (2 * y) % 2 = 0 by omega, ↓reduceIte,
        Nat.mul_div_right _ (by decide : 0 < 2)]
      exact Nat.mod_eq_of_lt hy
    · intro x' hx' hx0 hmap
      simp only [s18MapAC, hx0, ↓reduceIte] at hmap
      have : x' / 2 < 2 ^ k := by rw [hpow] at hx'; omega
      rw [Nat.mod_eq_of_lt this] at hmap
      omega
  · have hinv := s18InvPow2P_spec a ha k hk
    let inv := s18InvPow2P a k
    let rhs := (2 ^ k + y - c % 2 ^ k) % 2 ^ k
    let m1 := (rhs * inv) % 2 ^ k
    have hm1_lt : m1 < 2 ^ k := Nat.mod_lt _ h2k
    have ham1 : (a * m1 + c) % 2 ^ k = y := by
      have hm_mod : (a * m1) % 2 ^ k = rhs := by
        calc (a * ((rhs * inv) % 2 ^ k)) % 2 ^ k
            = (a * (rhs * inv)) % 2 ^ k := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = (((a * inv) % 2 ^ k) * (rhs % 2 ^ k)) % 2 ^ k := by
              rw [show a * (rhs * inv) = (a * inv) * rhs by ac_rfl, Nat.mul_mod]
          _ = (1 * (rhs % 2 ^ k)) % 2 ^ k := by rw [hinv.2]
          _ = rhs := by rw [Nat.one_mul, Nat.mod_mod]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ h2k)
      have hcrhs : (rhs + c % 2 ^ k) % 2 ^ k = y := by
        dsimp only [rhs]
        rw [Nat.mod_add_mod]
        have hc_lt := Nat.mod_lt c h2k
        have heq : 2 ^ k + y - c % 2 ^ k + c % 2 ^ k = 2 ^ k + y := by omega
        rw [heq, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
        exact Nat.mod_eq_of_lt hy
      rw [Nat.add_mod, hm_mod, hcrhs]
    refine ⟨2 * m1 + 1, by rw [hpow]; omega, by omega, ?_, ?_⟩
    · simp only [s18MapAC, show (2 * m1 + 1) % 2 ≠ 0 by omega, ↓reduceIte,
        show (2 * m1 + 1) / 2 = m1 by omega]
      exact ham1
    · intro x' hx' hx1 hmap
      simp only [s18MapAC, hx1, ↓reduceIte] at hmap
      have hlt' : x' / 2 < 2 ^ k := by rw [hpow] at hx'; omega
      have hdiff_eq : ∀ p q : Nat, p ≤ q → p < 2 ^ k → q < 2 ^ k →
          (a * p + c) % 2 ^ k = (a * q + c) % 2 ^ k → p = q := by
        intro p q hpq hp hq hmq
        have heq : a * (q - p) + (a * p + c) = a * q + c := by
          rw [Nat.mul_sub_left_distrib]
          have : a * p ≤ a * q := Nat.mul_le_mul_left a hpq
          omega
        have h1 := congrArg (· % 2 ^ k) heq
        dsimp only at h1
        rw [Nat.add_mod, hmq] at h1
        have hlt2 := Nat.mod_lt (a * q + c) h2k
        have hmod0 : a * (q - p) % 2 ^ k = 0 := by
          by_cases hs : a * (q - p) % 2 ^ k + (a * q + c) % 2 ^ k < 2 ^ k
          · rw [Nat.mod_eq_of_lt hs] at h1; omega
          · have hs2 : a * (q - p) % 2 ^ k + (a * q + c) % 2 ^ k =
                2 ^ k + (a * (q - p) % 2 ^ k + (a * q + c) % 2 ^ k - 2 ^ k) := by omega
            rw [hs2, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod,
              Nat.mod_eq_of_lt (by omega)] at h1
            omega
        have hdvd := s18P_dvd_pow2_of_odd_mul k a (q - p) ha (Nat.dvd_of_mod_eq_zero hmod0)
        rcases hdvd with ⟨t, ht⟩
        cases t with
        | zero => rw [Nat.mul_zero] at ht; omega
        | succ t' =>
          have : 2 ^ k * 1 ≤ 2 ^ k * (t' + 1) := Nat.mul_le_mul_left _ (by omega)
          omega
      have hdiv_eq : x' / 2 = m1 := by
        by_cases hle : x' / 2 ≤ m1
        · exact hdiff_eq (x' / 2) m1 hle hlt' hm1_lt (hmap.trans ham1.symm)
        · exact (hdiff_eq m1 (x' / 2) (by omega) hm1_lt hlt' (ham1.trans hmap.symm)).symm
      omega

/-- **Erratum P-1**: Explicit weighted step-transfer matrices
    `A_K^± := P_{2^{-1}} + (1/3) P_{(3r ± 1)/2}` (scaled by `3`: weights `3` and `1`)
    and `A_{5,K} := P_{2^{-1}} + (1/5) P_{(5r + 1)/2}` (scaled by `5`: weights `5` and `1`). -/
def s18Inv2ModPow3 (K : Nat) : Nat := (3 ^ K + 1) / 2
def s18Inv2ModPow5 (K : Nat) : Nat := (5 ^ K + 1) / 2

def s18UnitsPow3 (K : Nat) : List Nat :=
  (List.range (3 ^ K)).filter (fun c => decide (c % 3 ≠ 0))

def s18UnitsPow5 (K : Nat) : List Nat :=
  (List.range (5 ^ K)).filter (fun c => decide (c % 5 ≠ 0))

def s18StepMatPlus3 (K r c : Nat) : Nat :=
  let inv2 := s18Inv2ModPow3 K
  let t1 := (r * inv2) % 3 ^ K
  let t2 := ((3 * r + 1) * inv2) % 3 ^ K
  (if c = t1 then 3 else 0) + (if c = t2 then 1 else 0)

def s18StepMatMinus3 (K r c : Nat) : Nat :=
  let inv2 := s18Inv2ModPow3 K
  let t1 := (r * inv2) % 3 ^ K
  let t2 := ((3 * r + 3 ^ K - 1) * inv2) % 3 ^ K
  (if c = t1 then 3 else 0) + (if c = t2 then 1 else 0)

def s18StepMat5 (K r c : Nat) : Nat :=
  let inv2 := s18Inv2ModPow5 K
  let t1 := (r * inv2) % 5 ^ K
  let t2 := ((5 * r + 1) * inv2) % 5 ^ K
  (if c = t1 then 5 else 0) + (if c = t2 then 1 else 0)

private theorem s18_list_sum_indicator {xs : List Nat} (hnd : xs.Nodup) {t : Nat} (ht : t ∈ xs)
    (w : Nat) : (xs.map (fun c => if c = t then w else 0)).sum = w := by
  induction xs with
  | nil => simp at ht
  | cons a rest ih =>
    rw [List.Nodup, List.pairwise_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ht with rfl | hmem
    · have hzero : ∀ l : List Nat, (∀ z ∈ l, z ≠ t) →
          (l.map (fun c => if c = t then w else 0)).sum = 0 := by
        intro l hl; induction l with
        | nil => simp
        | cons z zs ihz =>
          have hza := hl z (List.mem_cons_self _ _)
          simp only [List.map_cons, List.sum_cons, hza, ↓reduceIte, Nat.zero_add]
          exact ihz (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      rw [hzero rest (fun z hz heq => hnd.1 z hz heq.symm)]
      simp
    · have ha_ne : a ≠ t := fun heq => hnd.1 t hmem heq
      simp only [ha_ne, ↓reduceIte, Nat.zero_add]
      exact ih hnd.2 hmem

private theorem s18_list_map_add (xs : List Nat) (f g : Nat → Nat) :
    (xs.map (fun c => f c + g c)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem s18_nodup_filterP (l : List Nat) (f : Nat → Bool) (h : l.Nodup) :
    (l.filter f).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.Nodup, List.pairwise_cons] at h
    simp only [List.filter_cons]
    split
    · rw [List.Nodup, List.pairwise_cons]
      exact ⟨fun z hz heq => h.1 z (List.mem_filter.mp hz).1 heq, ih h.2⟩
    · exact ih h.2

private theorem s18StepTransfer_rowSum_and_mirror (K : Nat) (hK : 1 ≤ K) :
    (∀ r : Nat, r ∈ s18UnitsPow3 K →
      ((s18UnitsPow3 K).map (fun c => s18StepMatPlus3 K r c)).sum = 4 ∧
      ((s18UnitsPow3 K).map (fun c => s18StepMatMinus3 K r c)).sum = 4) ∧
    (∀ r c : Nat, r ∈ s18UnitsPow3 K → c ∈ s18UnitsPow3 K →
      s18StepMatMinus3 K (3 ^ K - r) (3 ^ K - c) = s18StepMatPlus3 K r c) ∧
    (∀ r : Nat, r ∈ s18UnitsPow5 K →
      ((s18UnitsPow5 K).map (fun c => s18StepMat5 K r c)).sum = 6) := by
  have h3p := s18P_pow3_pos K
  have h5p := s18P_pow5_pos K
  have h3ge : 3 ≤ 3 ^ K := Nat.le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hK)
  have h5ge : 5 ≤ 5 ^ K := Nat.le_trans (by decide : 5 ≤ 5 ^ 1) (Nat.pow_le_pow_right (by decide) hK)
  have h3o := s18P_pow3_odd K
  have h5o : 5 ^ K % 2 = 1 := by
    induction K with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => decide
      | succ k' => have := ih (by omega); rw [Nat.pow_succ]; omega
  have h3dvd : 3 ∣ 3 ^ K := by
    have hs : K = (K - 1) + 1 := by omega
    refine ⟨3 ^ (K - 1), ?_⟩; conv => lhs; rw [hs, Nat.pow_succ, Nat.mul_comm]
  have h5dvd : 5 ∣ 5 ^ K := by
    have hs : K = (K - 1) + 1 := by omega
    refine ⟨5 ^ (K - 1), ?_⟩; conv => lhs; rw [hs, Nat.pow_succ, Nat.mul_comm]
  have hinv2_3 : (2 * s18Inv2ModPow3 K) % 3 ^ K = 1 := by
    unfold s18Inv2ModPow3
    have h2 : 2 * ((3 ^ K + 1) / 2) = 3 ^ K + 1 := by omega
    rw [h2, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have hinv2_3_nz : s18Inv2ModPow3 K % 3 ≠ 0 := by
    have h1 := congrArg (· % 3) hinv2_3
    dsimp only at h1
    rcases h3dvd with ⟨q, hq⟩
    rw [hq, Nat.mod_mul_right_mod] at h1
    omega
  have hinv2_5 : (2 * s18Inv2ModPow5 K) % 5 ^ K = 1 := by
    unfold s18Inv2ModPow5
    have h2 : 2 * ((5 ^ K + 1) / 2) = 5 ^ K + 1 := by omega
    rw [h2, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have hinv2_5_nz : s18Inv2ModPow5 K % 5 ≠ 0 := by
    have h1 := congrArg (· % 5) hinv2_5
    dsimp only at h1
    rcases h5dvd with ⟨q, hq⟩
    rw [hq, Nat.mod_mul_right_mod] at h1
    omega
  have hmem3 : ∀ z : Nat, z ∈ s18UnitsPow3 K ↔ z < 3 ^ K ∧ z % 3 ≠ 0 := by
    intro z; simp [s18UnitsPow3, List.mem_filter, List.mem_range]
  have hmem5 : ∀ z : Nat, z ∈ s18UnitsPow5 K ↔ z < 5 ^ K ∧ z % 5 ≠ 0 := by
    intro z; simp [s18UnitsPow5, List.mem_filter, List.mem_range]
  have hnd3 : (s18UnitsPow3 K).Nodup := s18_nodup_filterP _ _ (List.nodup_range _)
  have hnd5 : (s18UnitsPow5 K).Nodup := s18_nodup_filterP _ _ (List.nodup_range _)
  have hmul_nz3 : ∀ x y : Nat, x % 3 ≠ 0 → y % 3 ≠ 0 → (x * y) % 3 ≠ 0 := by
    intro x y hx hy
    rcases (by omega : x % 3 = 1 ∨ x % 3 = 2) with h1 | h2 <;>
    rcases (by omega : y % 3 = 1 ∨ y % 3 = 2) with k1 | k2
    · rw [Nat.mul_mod, h1, k1]; decide
    · rw [Nat.mul_mod, h1, k2]; decide
    · rw [Nat.mul_mod, h2, k1]; decide
    · rw [Nat.mul_mod, h2, k2]; decide
  have hmul_nz5 : ∀ x y : Nat, x % 5 ≠ 0 → y % 5 ≠ 0 → (x * y) % 5 ≠ 0 := by
    intro x y hx hy
    have hx4 : x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
    have hy4 : y % 5 = 1 ∨ y % 5 = 2 ∨ y % 5 = 3 ∨ y % 5 = 4 := by omega
    rcases hx4 with h | h | h | h <;> rcases hy4 with k | k | k | k <;>
    (rw [Nat.mul_mod, h, k]; decide)
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨hr_lt, hr_nz⟩ := (hmem3 r).mp hr
    have ht1_in : (r * s18Inv2ModPow3 K) % 3 ^ K ∈ s18UnitsPow3 K := by
      rw [hmem3]; refine ⟨Nat.mod_lt _ h3p, ?_⟩
      rcases h3dvd with ⟨q, hq⟩
      rw [hq, Nat.mod_mul_right_mod]
      exact hmul_nz3 r _ hr_nz hinv2_3_nz
    have ht2p_in : ((3 * r + 1) * s18Inv2ModPow3 K) % 3 ^ K ∈ s18UnitsPow3 K := by
      rw [hmem3]; refine ⟨Nat.mod_lt _ h3p, ?_⟩
      rcases h3dvd with ⟨q, hq⟩
      rw [hq, Nat.mod_mul_right_mod]
      exact hmul_nz3 (3 * r + 1) _ (by omega) hinv2_3_nz
    have ht2m_in : ((3 * r + 3 ^ K - 1) * s18Inv2ModPow3 K) % 3 ^ K ∈ s18UnitsPow3 K := by
      rw [hmem3]; refine ⟨Nat.mod_lt _ h3p, ?_⟩
      rcases h3dvd with ⟨q, hq⟩
      rw [hq, Nat.mod_mul_right_mod]
      exact hmul_nz3 _ _ (by omega) hinv2_3_nz
    constructor
    · simp only [s18StepMatPlus3]
      rw [s18_list_map_add, s18_list_sum_indicator hnd3 ht1_in 3,
        s18_list_sum_indicator hnd3 ht2p_in 1]
    · simp only [s18StepMatMinus3]
      rw [s18_list_map_add, s18_list_sum_indicator hnd3 ht1_in 3,
        s18_list_sum_indicator hnd3 ht2m_in 1]
  · intro r c hr hc
    obtain ⟨hr_lt, hr_nz⟩ := (hmem3 r).mp hr
    obtain ⟨hc_lt, hc_nz⟩ := (hmem3 c).mp hc
    have hr_pos : 1 ≤ r := by
      cases r with | zero => simp at hr_nz | succ _ => omega
    have hc_pos : 1 ≤ c := by
      cases c with | zero => simp at hc_nz | succ _ => omega
    have hu_nz_pos : ∀ z : Nat, z < 3 ^ K → z % 3 ≠ 0 → 1 ≤ z := by
      intro z _ hzn; cases z with | zero => simp at hzn | succ _ => omega
    have hcomp_eq : ∀ a b : Nat, a < 3 ^ K → b < 3 ^ K → 1 ≤ a → 1 ≤ b →
        ((3 ^ K - a = b) ↔ (a + b) % 3 ^ K = 0) := by
      intro a b ha hb hap hbp
      constructor
      · intro h
        have hab_eq : a + b = 3 ^ K := by omega
        rw [hab_eq, Nat.mod_self]
      · intro h
        have hlt2 : a + b < 2 * 3 ^ K := by omega
        have hgt0 : 0 < a + b := by omega
        have heq : a + b = 3 ^ K := by
          have hdm := Nat.div_add_mod (a + b) (3 ^ K)
          rw [h, Nat.add_zero] at hdm
          cases hq : (a + b) / 3 ^ K with
          | zero => rw [hq, Nat.mul_zero] at hdm; omega
          | succ k' =>
            cases k' with
            | zero => rw [hq, Nat.mul_one] at hdm; exact hdm.symm
            | succ k'' =>
              have h2 : 2 * 3 ^ K ≤ 3 ^ K * (k'' + 1 + 1) := by
                rw [Nat.mul_comm 2 (3 ^ K)]
                exact Nat.mul_le_mul_left (3 ^ K) (by omega)
              rw [hq] at hdm; omega
        omega
    have ht1_in_r : (r * s18Inv2ModPow3 K) % 3 ^ K ∈ s18UnitsPow3 K := by
      rw [hmem3]; refine ⟨Nat.mod_lt _ h3p, ?_⟩
      rcases h3dvd with ⟨q, hq⟩; rw [hq, Nat.mod_mul_right_mod]
      exact hmul_nz3 r _ hr_nz hinv2_3_nz
    have ht2p_in_r : ((3 * r + 1) * s18Inv2ModPow3 K) % 3 ^ K ∈ s18UnitsPow3 K := by
      rw [hmem3]; refine ⟨Nat.mod_lt _ h3p, ?_⟩
      rcases h3dvd with ⟨q, hq⟩; rw [hq, Nat.mod_mul_right_mod]
      exact hmul_nz3 (3 * r + 1) _ (by omega) hinv2_3_nz
    have ht1_in_rc : ((3 ^ K - r) * s18Inv2ModPow3 K) % 3 ^ K ∈ s18UnitsPow3 K := by
      rw [hmem3]; refine ⟨Nat.mod_lt _ h3p, ?_⟩
      rcases h3dvd with ⟨q, hq⟩; rw [hq, Nat.mod_mul_right_mod]
      exact hmul_nz3 _ _ (by omega) hinv2_3_nz
    have ht2m_in_rc : ((3 * (3 ^ K - r) + 3 ^ K - 1) * s18Inv2ModPow3 K) % 3 ^ K ∈ s18UnitsPow3 K := by
      rw [hmem3]; refine ⟨Nat.mod_lt _ h3p, ?_⟩
      rcases h3dvd with ⟨q, hq⟩
      rw [hq, Nat.mod_mul_right_mod]
      exact hmul_nz3 _ _ (by omega) hinv2_3_nz
    have ht1_sum0 : ((r * s18Inv2ModPow3 K) % 3 ^ K +
        ((3 ^ K - r) * s18Inv2ModPow3 K) % 3 ^ K) % 3 ^ K = 0 := by
      rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.add_mul]
      have hadd : r + (3 ^ K - r) = 3 ^ K := by omega
      rw [hadd, Nat.mul_mod_right]
    have ht2_sum0 : (((3 * r + 1) * s18Inv2ModPow3 K) % 3 ^ K +
        ((3 * (3 ^ K - r) + 3 ^ K - 1) * s18Inv2ModPow3 K) % 3 ^ K) % 3 ^ K = 0 := by
      rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.add_mul]
      have hadd : (3 * r + 1) + (3 * (3 ^ K - r) + 3 ^ K - 1) = 4 * 3 ^ K := by omega
      rw [hadd, show 4 * 3 ^ K * s18Inv2ModPow3 K = 3 ^ K * (4 * s18Inv2ModPow3 K) by ac_rfl,
        Nat.mul_mod_right]
    obtain ⟨h1a, h1b⟩ := (hmem3 _).mp ht1_in_r
    obtain ⟨h2a, h2b⟩ := (hmem3 _).mp ht2p_in_r
    obtain ⟨h1ca, h1cb⟩ := (hmem3 _).mp ht1_in_rc
    obtain ⟨h2ca, h2cb⟩ := (hmem3 _).mp ht2m_in_rc
    have heq1 : 3 ^ K - (r * s18Inv2ModPow3 K) % 3 ^ K =
        ((3 ^ K - r) * s18Inv2ModPow3 K) % 3 ^ K :=
      (hcomp_eq _ _ h1a h1ca (hu_nz_pos _ h1a h1b) (hu_nz_pos _ h1ca h1cb)).mpr ht1_sum0
    have heq2 : 3 ^ K - ((3 * r + 1) * s18Inv2ModPow3 K) % 3 ^ K =
        ((3 * (3 ^ K - r) + 3 ^ K - 1) * s18Inv2ModPow3 K) % 3 ^ K :=
      (hcomp_eq _ _ h2a h2ca (hu_nz_pos _ h2a h2b) (hu_nz_pos _ h2ca h2cb)).mpr ht2_sum0
    simp only [s18StepMatMinus3, s18StepMatPlus3]
    have hiff1 : (3 ^ K - c = ((3 ^ K - r) * s18Inv2ModPow3 K) % 3 ^ K) ↔
        (c = (r * s18Inv2ModPow3 K) % 3 ^ K) := by rw [← heq1]; omega
    have hiff2 : (3 ^ K - c = ((3 * (3 ^ K - r) + 3 ^ K - 1) * s18Inv2ModPow3 K) % 3 ^ K) ↔
        (c = ((3 * r + 1) * s18Inv2ModPow3 K) % 3 ^ K) := by rw [← heq2]; omega
    simp only [hiff1, hiff2]
  · intro r hr
    obtain ⟨hr_lt, hr_nz⟩ := (hmem5 r).mp hr
    have ht1_in : (r * s18Inv2ModPow5 K) % 5 ^ K ∈ s18UnitsPow5 K := by
      rw [hmem5]; refine ⟨Nat.mod_lt _ h5p, ?_⟩
      rcases h5dvd with ⟨q, hq⟩
      rw [hq, Nat.mod_mul_right_mod]
      exact hmul_nz5 r _ hr_nz hinv2_5_nz
    have ht2_in : ((5 * r + 1) * s18Inv2ModPow5 K) % 5 ^ K ∈ s18UnitsPow5 K := by
      rw [hmem5]; refine ⟨Nat.mod_lt _ h5p, ?_⟩
      rcases h5dvd with ⟨q, hq⟩
      rw [hq, Nat.mod_mul_right_mod]
      exact hmul_nz5 (5 * r + 1) _ (by omega) hinv2_5_nz
    simp only [s18StepMat5]
    rw [s18_list_map_add, s18_list_sum_indicator hnd5 ht1_in 5,
      s18_list_sum_indicator hnd5 ht2_in 1]

private def s18P_lf35 : List Nat :=
  [228905, 152603, 101735, 203470, 67823, 135646, 45215, 90430, 30143, 180860,
   60286, 20095, 120573, 120572, 40190, 241146, 241144, 80381, 80380, 26793,
   160762, 53587, 160760, 53586, 107174, 107173, 107172, 214348, 71449, 214346,
   214344, 142898, 142897, 95265, 190530]

private def s18P_allGenFrom (acc : List Nat) : List Nat → Bool
  | [] => true
  | x :: rest =>
      acc.any (fun y =>
        decide (2 * y = x ∧ x ≤ 262438) ||
        decide (y % 3 = 2 ∧ 23039 ≤ y ∧ (2 * y - 1) / 3 = x)) &&
      s18P_allGenFrom (x :: acc) rest

private theorem s18P_allGenFrom_sound (P : Nat → Prop)
    (h1 : ∀ y, P y → 2 * y ≤ 262438 → P (2 * y))
    (h2 : ∀ y, P y → y % 3 = 2 → 23039 ≤ y → P ((2 * y - 1) / 3)) :
    ∀ (rest acc : List Nat), (∀ y ∈ acc, P y) → s18P_allGenFrom acc rest = true →
      ∀ z ∈ rest, P z := by
  intro rest
  induction rest with
  | nil => intro _ _ _ _ hz; simp at hz
  | cons x rest ih =>
    intro acc hacc hgen z hz
    simp only [s18P_allGenFrom, Bool.and_eq_true, List.any_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at hgen
    rcases hgen with ⟨⟨y, hy_acc, ⟨rfl, hx⟩ | ⟨hm3, hy23, rfl⟩⟩, hrest⟩
    · have hPx : P (2 * y) := h1 y (hacc y hy_acc) hx
      rcases List.mem_cons.mp hz with rfl | hz_rest
      · exact hPx
      · exact ih (2 * y :: acc) (fun w hw => by
          rcases List.mem_cons.mp hw with rfl | hw_acc; exact hPx; exact hacc w hw_acc) hrest z hz_rest
    · have hPx : P ((2 * y - 1) / 3) := h2 y (hacc y hy_acc) hm3 hy23
      rcases List.mem_cons.mp hz with rfl | hz_rest
      · exact hPx
      · exact ih ((2 * y - 1) / 3 :: acc) (fun w hw => by
          rcases List.mem_cons.mp hw with rfl | hw_acc; exact hPx; exact hacc w hw_acc) hrest z hz_rest

private def s18P_lf35_check : Bool :=
  let Y := 15359
  let X := 262438
  let mem := fun z => s18P_lf35.any (· == z)
  decide (157 ∈ topChannelAntichain 120 7) &&
  decide (exitRootMK 157 120 7 = 228905) &&
  decide (s18P_lf35.length = 35) &&
  decide (s18P_lf35.Nodup) &&
  s18P_lf35.all (fun n => decide (Y ≤ n ∧ n ≤ X)) &&
  s18P_lf35.all (fun n => (n == 228905) || (decide (T n ≤ X) && mem (T n))) &&
  s18P_lf35.all (fun n =>
    (!decide (2 * n ≤ X) || mem (2 * n)) &&
    (!(decide (n % 3 = 2) && decide ((3 * Y + 2) / 2 ≤ n)) || mem ((2 * n - 1) / 3))) &&
  decide ((s18P_lf35.filter (· ≠ 228905)).length = 34) &&
  s18P_allGenFrom [228905] s18P_lf35.tail

private theorem s18P_lf35_check_eq : s18P_lf35_check = true := by decide

private theorem s18P_kms_brackets :
    (6 : Nat) * 3 < 5 * 4 ∧
    (6 : Nat) ^ 3 < 5 ^ 2 * (6 + 5) ∧
    (4 + 3) * 3 ^ 2 < 4 ^ 3 ∧
    4 ^ 25 * 10 ^ 160 < 3 ^ 25 * 11 ^ 160 ∧
    11 ^ 176 < 2 ^ 25 * 10 ^ 176 ∧
    2 ^ 25 * 10 ^ 210 < 11 ^ 210 ∧
    16 * 25 < 25 * 21 := by
  decide

/-- **Track P (`No-Go #27` Part 3, Erratum P-1): Mod-`2^k` `2-to-1` Preimage Uniqueness,
    Weighted Step-Transfer `3*A_K^±*1 = 4*1` (`5*A_{5,K}*1 = 6*1`) & `E_K^+ ≅ E_K^-`,
    Rationalized `KMS_β` Ordering Brackets, and `S^*_{lf}(7,120)` / `T_pert` Realizations (`46P` §1.3)**. -/
theorem nogo27_preimage_weighted_transfer_kms_and_realizations :
    (∀ k y : Nat, 1 ≤ k → y < 2 ^ k →
      (∃ x0 : Nat, x0 < 2 ^ (k + 1) ∧ x0 % 2 = 0 ∧ T x0 % 2 ^ k = y ∧
        ∀ x' : Nat, x' < 2 ^ (k + 1) → x' % 2 = 0 → T x' % 2 ^ k = y → x' = x0) ∧
      (∃ x1 : Nat, x1 < 2 ^ (k + 1) ∧ x1 % 2 = 1 ∧ T x1 % 2 ^ k = y ∧
        ∀ x' : Nat, x' < 2 ^ (k + 1) → x' % 2 = 1 → T x' % 2 ^ k = y → x' = x1) ∧
      (∃ x1 : Nat, x1 < 2 ^ (k + 1) ∧ x1 % 2 = 1 ∧ TMinus x1 % 2 ^ k = y ∧
        ∀ x' : Nat, x' < 2 ^ (k + 1) → x' % 2 = 1 → TMinus x' % 2 ^ k = y → x' = x1) ∧
      (∃ x1 : Nat, x1 < 2 ^ (k + 1) ∧ x1 % 2 = 1 ∧ T5 x1 % 2 ^ k = y ∧
        ∀ x' : Nat, x' < 2 ^ (k + 1) → x' % 2 = 1 → T5 x' % 2 ^ k = y → x' = x1)) ∧
    (∀ K : Nat, 1 ≤ K →
      (∀ r ∈ s18UnitsPow3 K,
        ((s18UnitsPow3 K).map (fun c => s18StepMatPlus3 K r c)).sum = 4 ∧
        ((s18UnitsPow3 K).map (fun c => s18StepMatMinus3 K r c)).sum = 4) ∧
      (∀ r c : Nat, r ∈ s18UnitsPow3 K → c ∈ s18UnitsPow3 K →
        s18StepMatMinus3 K (3 ^ K - r) (3 ^ K - c) = s18StepMatPlus3 K r c) ∧
      (∀ r ∈ s18UnitsPow5 K,
        ((s18UnitsPow5 K).map (fun c => s18StepMat5 K r c)).sum = 6)) ∧
    ((6 : Nat) * 3 < 5 * 4 ∧
     (6 : Nat) ^ 3 < 5 ^ 2 * (6 + 5) ∧ (4 + 3) * 3 ^ 2 < 4 ^ 3 ∧
     4 ^ 25 * 10 ^ 160 < 3 ^ 25 * 11 ^ 160 ∧
     11 ^ 176 < 2 ^ 25 * 10 ^ 176 ∧
     2 ^ 25 * 10 ^ 210 < 11 ^ 210 ∧
     16 * 25 < 25 * 21) ∧
    (157 ∈ topChannelAntichain 120 7 ∧
     s18P_lf35.Nodup ∧ s18P_lf35.length = 35 ∧
     (s18P_lf35.filter (· ≠ 228905)).length = 34 ∧
     (∀ n ∈ s18P_lf35, 15359 ≤ n ∧ n ≤ 262438) ∧
     (∀ n ∈ s18P_lf35, n ≠ 228905 → T n ≤ 262438 ∧ T n ∈ s18P_lf35) ∧
     (∀ n ∈ s18P_lf35, 2 * n ≤ 262438 → 2 * n ∈ s18P_lf35) ∧
     (∀ n ∈ s18P_lf35, n % 3 = 2 → 23039 ≤ n → (2 * n - 1) / 3 ∈ s18P_lf35) ∧
     (∀ n ∈ s18P_lf35, InSSyn 228905 15359 262438 n) ∧
     (∃ mStar ∈ topChannelAntichain 120 7,
       sLeakFree mStar 120 7 ≠ [] ∧
       (sLeakFree mStar 120 7).length * 120 ≤ 24 * (120 * 3 ^ 7 - 2))) ∧
    (∀ P : Nat, (P = 48 ∨ P = 144) →
      (∀ (n0 L : Nat),
        (∀ j : Nat, j + 3 < L →
          ¬ (iterT j n0 % 2 = 1 ∧ iterT (j + 1) n0 % 2 = 1 ∧
             iterT (j + 2) n0 % 2 = 1 ∧ iterT (j + 3) n0 % 2 = 1)) →
        ∀ t : Nat, t + 3 ≤ L → iterTPert P t n0 = iterT t n0) ∧
      (∀ k : Nat, iterTPert P k (P - 1) % P = P - 1 ∧
        iterTPert P k (P - 1) < iterTPert P (k + 1) (P - 1))) := by
  have hT_eq : T = s18MapAC 3 2 := by
    funext n; unfold T s18MapAC; by_cases h : n % 2 = 0 <;> simp [h] <;> omega
  have hTm_eq : TMinus = s18MapAC 3 1 := by
    funext n; unfold TMinus s18MapAC; by_cases h : n % 2 = 0 <;> simp [h] <;> omega
  have hT5_eq : T5 = s18MapAC 5 3 := by
    funext n; unfold T5 s18MapAC; by_cases h : n % 2 = 0 <;> simp [h] <;> omega
  refine ⟨?_, s18StepTransfer_rowSum_and_mirror, s18P_kms_brackets, ?_, ?_⟩
  · intro k y hk hy
    have hp := s18_preimage_2to1_ac (a := 3) (c := 2) (by decide) k y hk hy
    have hm := s18_preimage_2to1_ac (a := 3) (c := 1) (by decide) k y hk hy
    have h5 := s18_preimage_2to1_ac (a := 5) (c := 3) (by decide) k y hk hy
    rw [hT_eq]
    refine ⟨hp.1, hp.2, ?_, ?_⟩
    · rw [hTm_eq]; exact hm.2
    · rw [hT5_eq]; exact h5.2
  · have hchk := s18P_lf35_check_eq
    unfold s18P_lf35_check at hchk
    dsimp only at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨h157, _⟩, hlen⟩, hnd⟩, hbd⟩, hfwd⟩, hbk⟩, hflt⟩, hgen⟩
    simp only [decide_eq_true_eq] at h157 hlen hnd hflt
    simp only [List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq, List.any_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hbd hfwd hbk
    have hin_syn : ∀ n ∈ s18P_lf35, InSSyn 228905 15359 262438 n := by
      have hbase : InSSyn 228905 15359 262438 228905 := InSSyn.base (by decide) (by decide)
      have htail := s18P_allGenFrom_sound (InSSyn 228905 15359 262438)
        (fun y hy h2y => InSSyn.double hy h2y)
        (fun y hy hm3 hy23 => InSSyn.predOdd hy hm3 hy23)
        s18P_lf35.tail [228905]
        (fun y hy => by simp at hy; subst hy; exact hbase) hgen
      intro n hn
      rcases List.mem_cons.mp hn with rfl | hnt
      · exact hbase
      · exact htail n hnt
    have hnw := nogo22_sublinear_leakfree_witness (K := 7) (M := 120) (by decide) (by decide)
    obtain ⟨mStar, hmStar, SStar, hS_eq, _, hne, _, _, _, _, _, _, _, _, _, hsub⟩ := hnw
    rw [hS_eq] at hne hsub
    refine ⟨h157, hnd, hlen, hflt, fun n hn => hbd n hn,
      fun n hn hne_r => by
        rcases hfwd n hn with h0 | ⟨hTle, z, hz, hzeq⟩
        · exact absurd h0 hne_r
        · exact ⟨hTle, by rw [← hzeq]; exact hz⟩,
      fun n hn h2n => by
        rcases (hbk n hn).1 with hbad | ⟨z, hz, hzeq⟩
        · exact absurd h2n hbad
        · rw [← hzeq]; exact hz,
      fun n hn hm3 hceil => by
        rcases (hbk n hn).2 with hbad | ⟨z, hz, hzeq⟩
        · exfalso
          have h23 : (3 * 15359 + 2) / 2 = 23039 := by decide
          have htrue : (decide (n % 3 = 2) && decide ((3 * 15359 + 2) / 2 ≤ n)) = true := by
            simp [hm3]; omega
          rw [htrue] at hbad; cases hbad
        · rw [← hzeq]; exact hz,
      hin_syn,
      ⟨mStar, hmStar, hne, hsub.1⟩⟩
  · intro P hP
    have hPpos : 0 < P := by rcases hP with rfl | rfl <;> decide
    have hP16 : 16 ∣ P := by
      rcases hP with rfl | rfl
      · exact ⟨3, rfl⟩
      · exact ⟨9, rfl⟩
    have hP2 : 2 ∣ P := by
      rcases hP with rfl | rfl
      · exact ⟨24, rfl⟩
      · exact ⟨72, rfl⟩
    have hP4 : 4 ≤ P := by rcases hP with rfl | rfl <;> decide
    refine ⟨?_, fun k => ?_⟩
    · intro n0 L hno t ht
      have hsucc_P : ∀ s x : Nat, iterTPert P (s + 1) x = TPert P (iterTPert P s x) := by
        intro s; induction s with
        | zero => intro _; rfl
        | succ s ih => intro x; exact ih (TPert P x)
      have hsucc_T : ∀ s x : Nat, iterT (s + 1) x = T (iterT s x) := by
        intro s; induction s with
        | zero => intro _; rfl
        | succ s ih => intro x; exact ih (T x)
      induction t with
      | zero => rfl
      | succ t ih =>
        have ht0 : t + 3 < L := by omega
        have hih := ih (by omega)
        rw [hsucc_P, hsucc_T, hih]
        have hno_t := hno t ht0
        have h4 := nogo23_parry_110_1110_and_tpert.2.2.2.1 (iterT t n0)
        have h16_t : iterT t n0 % 16 ≠ 15 := by
          intro h15
          have hcond := h4.mp h15
          rw [← s18P_iterT_add t 1 n0, ← s18P_iterT_add t 2 n0,
            ← s18P_iterT_add t 3 n0] at hcond
          exact hno_t hcond
        have hmod2P : iterT t n0 % (2 * P) ≠ P - 1 := by
          intro hmP
          rcases hP16 with ⟨q, hq⟩
          have hdiv : iterT t n0 = 2 * P * (iterT t n0 / (2 * P)) + (P - 1) := by
            have := Nat.div_add_mod (iterT t n0) (2 * P)
            rw [hmP] at this; exact this.symm
          have h15 : iterT t n0 % 16 = 15 := by
            rw [hdiv, hq]
            have hmul : 2 * (16 * q) * (iterT t n0 / (2 * (16 * q))) =
                16 * (2 * q * (iterT t n0 / (2 * (16 * q)))) := by ac_rfl
            have hq1 : 1 ≤ q := by
              cases q with | zero => simp at hq; omega | succ _ => omega
            have hsub : 16 * q - 1 = 16 * (q - 1) + 15 := by omega
            rw [hmul, hsub, show 16 * (2 * q * (iterT t n0 / (2 * (16 * q)))) + (16 * (q - 1) + 15) =
              16 * (2 * q * (iterT t n0 / (2 * (16 * q))) + (q - 1)) + 15 by omega,
              Nat.mul_add_mod]
          exact h16_t h15
        unfold TPert T
        simp only [hmod2P, ↓reduceIte]
    · have hd := nogo17b_divergent_orbit_from_P_sub_1 hP2 hP4 k
      exact ⟨hd.1, hd.2.1⟩

/-! ## Section 5 (`Meta-No-Go` — Track Q: `unified_half1_meta_obstruction_W1_W6`,
    6-Axis Separation Lattice `W1`–`W6`, `M_{23×6}` Rank-6, `No-Go #24`–`#27` Cross-Index,
    & Errata Q1–Q3 Enforcement) -/

/-- Six fundamental Half-I obstruction axes (`W1`–`W6`). -/
inductive WitnessAxis where
  | W1_SignOrder
  | W2_OddPrimeInt
  | W3_Supercritical
  | W4_Perturbation
  | W5_ZeroLeakageWindow
  | W6_PosEntropyPrefix
  deriving DecidableEq, Repr

/-- Proof-architecture mode differentiating pointwise finite-horizon rules from
    divergence-premise arguments. -/
inductive ProofMode where
  | PointwiseMode
  | DivergencePremiseMode
  deriving DecidableEq, Repr

/-- Cleared-denominator `3n + q` map representing `TQ2 (p / q)` on numerators `p`. -/
def Tden (q n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + q) / 2

/-- Generic `k`-step iteration of `f : Nat → Nat`. -/
def IterFn (f : Nat → Nat) : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => IterFn f k (f n)

/-- Boundedness of the forward `IterFn f` orbit from `n`. -/
def BoundedOrbitFor (f : Nat → Nat) (n : Nat) : Prop :=
  ∃ B : Nat, ∀ k : Nat, IterFn f k n ≤ B

/-- Half-I empty divergence property `E_div(f) = ∅` for an arbitrary map `f`. -/
def EDivEmptyFor (f : Nat → Nat) : Prop :=
  ∀ n : Nat, 1 ≤ n → BoundedOrbitFor f n

/-- Non-drop `NeverBelow` witness for `f` starting at `n`. -/
def NeverBelowFor (f : Nat → Nat) (n : Nat) : Prop :=
  ∀ k : Nat, n ≤ IterFn f k n

/-- Absence of `NeverBelow` orbits at `n ≥ 2`. -/
def NoNeverBelowGe2For (f : Nat → Nat) : Prop :=
  ¬ ∃ n : Nat, 2 ≤ n ∧ NeverBelowFor f n

/-- Abstract Half-I proof schema parameterized by mode, map predicate,
    window predicate, and positive-entropy prefix predicate `(L, n₀)`. -/
structure Half1ProofSchema where
  mode       : ProofMode
  mapPred    : (Nat → Nat) → Prop
  winPred    : Nat → Nat → List Nat → Prop
  prefixPred : Nat → Nat → Prop

/-- **Axis Blindness (`46Q` §3.2, with Errata Q1 & Q2 enforced)**:
    - **Erratum Q1**: `.W6_PosEntropyPrefix` in `.DivergencePremiseMode` uses conjunction
      `1 ≤ L ∧ 1 ≤ n₀ ∧ ...` (never `1 ≤ L → 1 ≤ n₀`).
    - **Erratum Q2**: `.W5_ZeroLeakageWindow` universally quantifies over
      `∀ m ∈ topChannelAntichain M K, S.winPred (M * 2 ^ K - 1) (M * 3 ^ K - 2) (sLeakFree m M K)`
      so it pairs cleanly with `nogo22_sublinear_leakfree_witness`. -/
def AxisBlind (S : Half1ProofSchema) : WitnessAxis → Prop
  | .W1_SignOrder => S.mapPred T → S.mapPred TMinus
  | .W2_OddPrimeInt => S.mapPred T → S.mapPred (Tden 47)
  | .W3_Supercritical => S.mapPred T → S.mapPred T5
  | .W4_Perturbation =>
      ∃ a b K₀ : Nat, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ K₀ ∧
        (S.mapPred T → S.mapPred (TPert (2 ^ (a + K₀) * 3 ^ b)))
  | .W5_ZeroLeakageWindow =>
      ∀ K M : Nat, 7 ≤ K → 120 ≤ M →
        ∀ m ∈ topChannelAntichain M K,
          S.winPred (M * 2 ^ K - 1) (M * 3 ^ K - 2) (sLeakFree m M K)
  | .W6_PosEntropyPrefix =>
      match S.mode with
      | .PointwiseMode =>
          ∀ L n₀ : Nat, 1 ≤ L → 1 ≤ n₀ →
            (∀ t : Nat, 1 ≤ t → t ≤ L → n₀ < iterT t n₀) →
            631 * L < 1000 * oddCount L n₀ →
            S.prefixPred L n₀
      | .DivergencePremiseMode =>
          ∃ L n₀ : Nat, 1 ≤ L ∧ 1 ≤ n₀ ∧
            (∀ t : Nat, 1 ≤ t → t ≤ L → n₀ < iterT t n₀) ∧
            631 * L < 1000 * oddCount L n₀ ∧
            (∃ k : Nat, iterT k n₀ = 1) ∧
            S.prefixPred L n₀

/-- **Axis Soundness (`46Q` §3.2)**: target Half-I conclusion expected of `S` along `axis`. -/
def SchemaSoundForAxis (S : Half1ProofSchema) : WitnessAxis → Prop
  | .W1_SignOrder => ∀ f : Nat → Nat, S.mapPred f → NoNeverBelowGe2For f
  | .W2_OddPrimeInt => ∀ f : Nat → Nat, S.mapPred f → NoNeverBelowGe2For f
  | .W3_Supercritical => ∀ f : Nat → Nat, S.mapPred f → NoNeverBelowGe2For f
  | .W4_Perturbation => ∀ f : Nat → Nat, S.mapPred f → EDivEmptyFor f
  | .W5_ZeroLeakageWindow =>
      ∀ K M : Nat, 7 ≤ K → 120 ≤ M → ∀ xs : List Nat,
        S.winPred (M * 2 ^ K - 1) (M * 3 ^ K - 2) xs →
          xs = [] ∨ 24 * (M * 3 ^ K - 2) < xs.length * M
  | .W6_PosEntropyPrefix =>
      match S.mode with
      | .PointwiseMode => ∃ L₀ : Nat, ∀ L n₀ : Nat, L₀ ≤ L → ¬ S.prefixPred L n₀
      | .DivergencePremiseMode => ∀ L n₀ : Nat, S.prefixPred L n₀ → ¬ BoundedOrbit n₀

/-- Master `23 × 6` incidence matrix `M_{23×6}` for `No-Go #1`–`#23` across `[W1..W6]`.
    **Erratum Q3**:
    - Row 5 (`No-Go #5`: `[true, true, false, false, false, false]`) represents
      `37B_STAGE9_TRACK_B_GAP_ANALYSIS.md:229` (`C31` `[x^0.84, x]` density barrier),
      separated from `ResidueBlindnessBarrier.lean:660` (`C30`);
    - Row 6 (`No-Go #6`: `TransferBarrierMinus.lean:1683`) reflects `W1` from
      `(TMinus, Comp5Minus)` together with `W3`/`W6` gate controls (`5n+1`, `A_{1/2}`, `A_0`). -/
def s18Q_M23x6 : List (List Bool) :=
  [ [true,  false, false, false, false, false] -- #1
  , [true,  false, false, false, false, false] -- #2
  , [false, true,  false, true,  false, true ] -- #3
  , [false, true,  false, false, false, false] -- #4
  , [true,  true,  false, false, false, false] -- #5
  , [true,  false, true,  false, false, true ] -- #6
  , [true,  false, true,  true,  false, false] -- #7
  , [true,  true,  false, true,  false, false] -- #8
  , [false, true,  false, true,  false, false] -- #9
  , [true,  true,  false, true,  false, false] -- #10
  , [true,  true,  false, true,  false, false] -- #11
  , [true,  true,  true,  false, false, true ] -- #12
  , [true,  false, false, true,  false, false] -- #13
  , [false, false, false, false, false, true ] -- #14
  , [true,  false, false, true,  false, true ] -- #15
  , [false, false, false, true,  true,  false] -- #16
  , [false, false, true,  true,  false, false] -- #17
  , [true,  false, false, false, false, true ] -- #18
  , [true,  true,  true,  true,  false, false] -- #19
  , [true,  false, true,  true,  false, true ] -- #20
  , [true,  false, false, true,  false, false] -- #21
  , [false, false, false, false, true,  false] -- #22
  , [true,  false, true,  true,  false, true ] -- #23
  ]

/-- `6 × 6` identity cluster-rejection matrix `I_6` for 1-hot gate separation. -/
def s18Q_I6 : List (List Bool) :=
  [ [true,  false, false, false, false, false]
  , [false, true,  false, false, false, false]
  , [false, false, true,  false, false, false]
  , [false, false, false, true,  false, false]
  , [false, false, false, false, true,  false]
  , [false, false, false, false, false, true ]
  ]

/-- Non-colliding Stage 18 cross-index (`No-Go #24`–`#27`) mapped into `[W1..W6]`. -/
def s18Q_M24_27 : List (Nat × List Bool) :=
  [ (24, [false, false, true,  true,  true,  false]) -- No-Go #24 (Track M: W3, W4, W5)
  , (25, [true,  false, true,  true,  false, true ]) -- No-Go #25 (Track N: W1, W3, W4, W6)
  , (26, [true,  true,  true,  true,  false, true ]) -- No-Go #26 (Track O: W1, W2, W3, W4, W6)
  , (27, [true,  true,  true,  true,  true,  true ]) -- No-Go #27 (Track P: W1..W6)
  ]

def s18Q_boolAt (row : List Bool) (j : Nat) : Bool :=
  match row, j with
  | b :: _, 0 => b
  | _ :: rest, j + 1 => s18Q_boolAt rest j
  | [], _ => false

def s18Q_colSum (mat : List (List Bool)) (j : Nat) : Nat :=
  (mat.filter (fun row => s18Q_boolAt row j)).length

def s18Q_dotIntAux (c : Nat → Int) : Nat → List Bool → Int
  | _, [] => 0
  | j, b :: rest => (if b then c j else 0) + s18Q_dotIntAux c (j + 1) rest

def s18Q_dotInt (row : List Bool) (c : Nat → Int) : Int :=
  s18Q_dotIntAux c 0 row

def s18Q_dotGF2Aux (c : Nat → Bool) : Nat → List Bool → Bool
  | _, [] => false
  | j, b :: rest => xor (b && c j) (s18Q_dotGF2Aux c (j + 1) rest)

def s18Q_dotGF2 (row : List Bool) (c : Nat → Bool) : Bool :=
  s18Q_dotGF2Aux c 0 row

private theorem s18Q_iterFn_add (f : Nat → Nat) (a b n : Nat) :
    IterFn f (a + b) n = IterFn f b (IterFn f a n) := by
  induction a generalizing n with
  | zero => simp [IterFn]
  | succ a ih => rw [Nat.succ_add, IterFn, IterFn, ih]

private theorem s18Q_iterT_eq_iterFn (k n : Nat) : iterT k n = IterFn T k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [iterT, IterFn, ih]

private theorem s18Q_iterTPert_eq_iterFn (P k n : Nat) :
    iterTPert P k n = IterFn (TPert P) k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [iterTPert, IterFn, ih]

private theorem s18Q_iterFn_mod_period {f : Nat → Nat} {p n : Nat}
    (_hp : 1 ≤ p) (hper : IterFn f p n = n) :
    ∀ k : Nat, IterFn f k n = IterFn f (k % p) n := by
  have hmul : ∀ q : Nat, IterFn f (p * q) n = n := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih =>
      rw [Nat.mul_succ, s18Q_iterFn_add, ih, hper]
  intro k
  have hdm := Nat.div_add_mod k p
  calc IterFn f k n = IterFn f (p * (k / p) + k % p) n := by rw [hdm]
    _ = IterFn f (k % p) (IterFn f (p * (k / p)) n) := s18Q_iterFn_add f (p * (k / p)) (k % p) n
    _ = IterFn f (k % p) n := by rw [hmul]

private theorem s18Q_neverBelow_of_cycle {f : Nat → Nat} {p n : Nat}
    (hp : 1 ≤ p) (hper : IterFn f p n = n)
    (hwin : ∀ r : Nat, r < p → n ≤ IterFn f r n) :
    NeverBelowFor f n := by
  intro k
  rw [s18Q_iterFn_mod_period hp hper k]
  exact hwin (k % p) (Nat.mod_lt k (by omega))

private theorem s18Q_allOnes_step : ∀ (j m r : Nat), 1 ≤ m →
    iterT j (m * 2 ^ (j + r) - 1) = 3 ^ j * m * 2 ^ r - 1 := by
  intro j
  induction j with
  | zero => intro m r _; simp [iterT]
  | succ j ih =>
    intro m r hm
    have hpow_jr : 0 < 2 ^ (j + r) := Nat.pow_pos (by decide)
    have h2 : 2 ^ (j + 1 + r) = 2 * 2 ^ (j + r) := by
      rw [show j + 1 + r = (j + r) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hmul_pos : 1 ≤ m * 2 ^ (j + r) := by
      have : 1 * 1 ≤ m * 2 ^ (j + r) := Nat.mul_le_mul hm hpow_jr
      omega
    have hval : m * 2 ^ (j + 1 + r) - 1 = 2 * (m * 2 ^ (j + r) - 1) + 1 := by
      rw [h2]
      have : m * (2 * 2 ^ (j + r)) = 2 * (m * 2 ^ (j + r)) := by ac_rfl
      omega
    have hT : T (m * 2 ^ (j + 1 + r) - 1) = (3 * m) * 2 ^ (j + r) - 1 := by
      rw [hval]
      unfold T
      have hmod : (2 * (m * 2 ^ (j + r) - 1) + 1) % 2 = 1 := by omega
      simp only [hmod, ↓reduceIte]
      have : (3 * (2 * (m * 2 ^ (j + r) - 1) + 1) + 1) / 2 = (3 * m) * 2 ^ (j + r) - 1 := by
        have hcomm : 3 * (m * 2 ^ (j + r)) = 3 * m * 2 ^ (j + r) := by ac_rfl
        omega
      exact this
    rw [iterT, hT, ih (3 * m) r (by omega)]
    rw [Nat.pow_succ]; ac_rfl

private theorem s18Q_allOnes_realization (L : Nat) (hL : 1 ≤ L) :
    let n₀ := 2 ^ L - 1
    1 ≤ n₀ ∧
    (∀ t : Nat, 1 ≤ t → t ≤ L → n₀ < iterT t n₀) ∧
    oddCount L n₀ = L ∧
    631 * L < 1000 * oddCount L n₀ := by
  intro n₀
  have hpowL : 2 ≤ 2 ^ L := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hL
    simpa using this
  have h1 : 1 ≤ n₀ := by dsimp only [n₀]; omega
  have hpow_lt : ∀ t : Nat, 1 ≤ t → 2 ^ t < 3 ^ t := by
    intro t ht
    induction t with
    | zero => omega
    | succ t iht =>
      cases t with
      | zero => decide
      | succ t' =>
        have hih := iht (by omega)
        have h2p : 0 < 2 ^ (t' + 1) := Nat.pow_pos (by decide)
        rw [Nat.pow_succ, Nat.pow_succ]
        calc 2 ^ (t' + 1) * 2 < 3 ^ (t' + 1) * 2 := Nat.mul_lt_mul_of_pos_right hih (by decide)
          _ ≤ 3 ^ (t' + 1) * 3 := Nat.mul_le_mul_left _ (by decide)
  have hstep_val : ∀ j : Nat, j ≤ L →
      iterT j n₀ = 3 ^ j * 2 ^ (L - j) - 1 := by
    intro j hj
    have hsplit : L = j + (L - j) := by omega
    have h := s18Q_allOnes_step j 1 (L - j) (by omega)
    rw [Nat.one_mul, Nat.mul_one, ← hsplit] at h
    exact h
  have hstrict : ∀ t : Nat, 1 ≤ t → t ≤ L → n₀ < iterT t n₀ := by
    intro t ht1 htL
    rw [hstep_val t htL]
    have h2lt3 := hpow_lt t ht1
    have hrp : 0 < 2 ^ (L - t) := Nat.pow_pos (by decide)
    have hmul : 2 ^ t * 2 ^ (L - t) < 3 ^ t * 2 ^ (L - t) :=
      Nat.mul_lt_mul_of_pos_right h2lt3 hrp
    have hadd : 2 ^ t * 2 ^ (L - t) = 2 ^ L := by
      rw [← Nat.pow_add, show t + (L - t) = L by omega]
    rw [hadd] at hmul
    dsimp only [n₀]
    omega
  have hodd_pref : ∀ t : Nat, t ≤ L → oddCount t n₀ = t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t iht =>
      intro ht
      rw [oddCount, iht (by omega)]
      have hpar : parity t n₀ = 1 := by
        unfold parity
        rw [hstep_val t (by omega)]
        have hrem : 1 ≤ L - t := by omega
        have h2e : 2 ^ (L - t) = 2 * 2 ^ (L - t - 1) := by
          conv => lhs; rw [show L - t = (L - t - 1) + 1 by omega]
          rw [Nat.pow_succ, Nat.mul_comm]
        have hp3 : 0 < 3 ^ t := Nat.pow_pos (by decide)
        have hp2 : 0 < 2 ^ (L - t - 1) := Nat.pow_pos (by decide)
        have hmul1 : 1 ≤ 3 ^ t * 2 ^ (L - t - 1) := by
          have := Nat.mul_le_mul hp3 hp2; omega
        rw [h2e, show 3 ^ t * (2 * 2 ^ (L - t - 1)) = 2 * (3 ^ t * 2 ^ (L - t - 1)) by ac_rfl]
        omega
      omega
  have hoc := hodd_pref L (Nat.le_refl L)
  refine ⟨h1, hstrict, hoc, ?_⟩
  rw [hoc]
  omega

private def s18Q_orbitPrefixMax (k n : Nat) : Nat :=
  match k with
  | 0 => iterT 0 n
  | k' + 1 => Nat.max (s18Q_orbitPrefixMax k' n) (iterT (k' + 1) n)

private theorem s18Q_le_orbitPrefixMax (k n : Nat) :
    ∀ j : Nat, j ≤ k → iterT j n ≤ s18Q_orbitPrefixMax k n := by
  induction k with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0; exact Nat.le_refl _
  | succ k' ih =>
    intro j hj
    unfold s18Q_orbitPrefixMax
    by_cases hjk : j ≤ k'
    · exact Nat.le_trans (ih j hjk) (Nat.le_max_left _ _)
    · have hj_eq : j = k' + 1 := by omega
      subst hj_eq
      exact Nat.le_max_right _ _

private theorem s18Q_iterT_add (a b n : Nat) : iterT (a + b) n = iterT b (iterT a n) := by
  induction a generalizing n with
  | zero => simp [iterT]
  | succ a ih => rw [Nat.succ_add, iterT, iterT, ih]

private theorem s18Q_iterT_one_le2 (r : Nat) : iterT r 1 ≤ 2 := by
  have h12 : ∀ q : Nat, iterT (2 * q) 1 = 1 ∧ iterT (2 * q + 1) 1 = 2 := by
    intro q
    induction q with
    | zero => decide
    | succ q ih =>
      have hev : iterT (2 * (q + 1)) 1 = 1 := by
        rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega, s18Q_iterT_add, ih.2]
        decide
      have hodd : iterT (2 * (q + 1) + 1) 1 = 2 := by
        rw [show 2 * (q + 1) + 1 = 2 * (q + 1) + 1 by rfl, s18Q_iterT_add, hev]
        decide
      exact ⟨hev, hodd⟩
  have hdm := Nat.div_add_mod r 2
  rcases (by omega : r % 2 = 0 ∨ r % 2 = 1) with h0 | h1
  · rw [h0, Nat.add_zero] at hdm
    rw [← hdm, (h12 (r / 2)).1]
    omega
  · rw [h1] at hdm
    rw [← hdm, (h12 (r / 2)).2]
    omega

private theorem s18Q_bounded_of_reaches_one {k n₀ : Nat} (hk : iterT k n₀ = 1) :
    BoundedOrbit n₀ := by
  refine ⟨Nat.max (s18Q_orbitPrefixMax k n₀) 2, fun m => ?_⟩
  by_cases hm : m ≤ k
  · exact Nat.le_trans (s18Q_le_orbitPrefixMax k n₀ m hm) (Nat.le_max_left _ _)
  · have hsp : m = k + (m - k) := by omega
    rw [hsp, s18Q_iterT_add, hk]
    exact Nat.le_trans (s18Q_iterT_one_le2 (m - k)) (Nat.le_max_right _ _)

private theorem s18Q_dotInt_rows_checks :
    s18Q_M23x6.length = 23 ∧
    s18Q_I6.length = 6 ∧
    (List.range 6).map (s18Q_colSum s18Q_M23x6) = [16, 9, 7, 14, 2, 8] ∧
    s18Q_M23x6.all (fun row => decide (row.length = 6) && decide (1 ≤ (row.filter (· = true)).length)) = true ∧
    (List.range 6).all (fun i =>
      decide ((s18Q_I6[i]!).length = 6) &&
      (List.range 6).all (fun j => decide (s18Q_boolAt (s18Q_I6[i]!) j = decide (i = j)))) = true ∧
    s18Q_M24_27.map Prod.fst = [24, 25, 26, 27] ∧
    s18Q_M24_27.all (fun p =>
      decide (24 ≤ p.1) && decide (p.2.length = 6) &&
      decide (1 ≤ (p.2.filter (· = true)).length)) = true ∧
    s18Q_boolAt (s18Q_M23x6[4]!) 0 = true ∧
    s18Q_boolAt (s18Q_M23x6[4]!) 1 = true ∧
    s18Q_boolAt (s18Q_M23x6[5]!) 0 = true := by
  decide

private theorem s18Q_rankQ_and_GF2 :
    (∀ c : Nat → Int, (∀ row ∈ s18Q_M23x6, s18Q_dotInt row c = 0) → ∀ j < 6, c j = 0) ∧
    (∀ c : Nat → Bool, (∀ row ∈ s18Q_M23x6, s18Q_dotGF2 row c = false) → ∀ j < 6, c j = false) := by
  have hm0 : [true, false, false, false, false, false] ∈ s18Q_M23x6 := by decide
  have hm3 : [false, true, false, false, false, false] ∈ s18Q_M23x6 := by decide
  have hm12 : [true, false, false, true, false, false] ∈ s18Q_M23x6 := by decide
  have hm13 : [false, false, false, false, false, true] ∈ s18Q_M23x6 := by decide
  have hm16 : [false, false, true, true, false, false] ∈ s18Q_M23x6 := by decide
  have hm21 : [false, false, false, false, true, false] ∈ s18Q_M23x6 := by decide
  refine ⟨fun c hc j hj => ?_, fun c hc j hj => ?_⟩
  · have h0 : c 0 = 0 := by simpa [s18Q_dotInt, s18Q_dotIntAux] using hc _ hm0
    have h1 : c 1 = 0 := by simpa [s18Q_dotInt, s18Q_dotIntAux] using hc _ hm3
    have h03 : c 0 + c 3 = 0 := by simpa [s18Q_dotInt, s18Q_dotIntAux] using hc _ hm12
    have h3 : c 3 = 0 := by omega
    have h23 : c 2 + c 3 = 0 := by simpa [s18Q_dotInt, s18Q_dotIntAux] using hc _ hm16
    have h2 : c 2 = 0 := by omega
    have h4 : c 4 = 0 := by simpa [s18Q_dotInt, s18Q_dotIntAux] using hc _ hm21
    have h5 : c 5 = 0 := by simpa [s18Q_dotInt, s18Q_dotIntAux] using hc _ hm13
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · have h0 : c 0 = false := by simpa [s18Q_dotGF2, s18Q_dotGF2Aux] using hc _ hm0
    have h1 : c 1 = false := by simpa [s18Q_dotGF2, s18Q_dotGF2Aux] using hc _ hm3
    have h03 : xor (c 0) (c 3) = false := by simpa [s18Q_dotGF2, s18Q_dotGF2Aux] using hc _ hm12
    have h3 : c 3 = false := by simp [h0] at h03; exact h03
    have h23 : xor (c 2) (c 3) = false := by simpa [s18Q_dotGF2, s18Q_dotGF2Aux] using hc _ hm16
    have h2 : c 2 = false := by simp [h3] at h23; exact h23
    have h4 : c 4 = false := by simpa [s18Q_dotGF2, s18Q_dotGF2Aux] using hc _ hm21
    have h5 : c 5 = false := by simpa [s18Q_dotGF2, s18Q_dotGF2Aux] using hc _ hm13
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private theorem s18Q_cycles_checks :
    (IterFn TMinus 3 5 = 5 ∧ (List.range 3).all (fun r => decide (5 ≤ IterFn TMinus r 5)) = true) ∧
    (IterFn (Tden 47) 7 101 = 101 ∧ (List.range 7).all (fun r => decide (101 ≤ IterFn (Tden 47) r 101)) = true) ∧
    (IterFn (Tden 5) 3 1 = 1 ∧ (List.range 3).all (fun r => decide (1 ≤ IterFn (Tden 5) r 1)) = true) ∧
    (IterFn T5 7 13 = 13 ∧ (List.range 7).all (fun r => decide (13 ≤ IterFn T5 r 13)) = true ∧
      (List.range 7).all (fun r => decide (r = 0 ∨ 13 < IterFn T5 r 13)) = true) := by
  decide

private theorem s18Q_4091_checks :
    iterT 82 4091 = 1 ∧
    (List.range 12).all (fun t => decide (4091 < iterT (t + 1) 4091)) = true ∧
    oddCount 12 4091 = 8 ∧
    631 * 12 < 1000 * 8 := by
  have h20 : iterT 20 4091 = 6227 := by decide
  have h40 : iterT 40 4091 = 28430 := by
    rw [show (40 : Nat) = 20 + 20 by rfl, s18Q_iterT_add, h20]; decide
  have h60 : iterT 60 4091 = 178 := by
    rw [show (60 : Nat) = 40 + 20 by rfl, s18Q_iterT_add, h40]; decide
  have h82 : iterT 82 4091 = 1 := by
    rw [show (82 : Nat) = 60 + 22 by rfl, s18Q_iterT_add, h60]; decide
  refine ⟨h82, ?_, ?_, by decide⟩
  · decide
  · decide

/-- **Track Q (`Meta-No-Go` Separation Lattice & Erratum Q3 Theorem)**:
    Verifies `M_{23×6}` (`23/23` row coverage, exact column sums `[16, 9, 7, 14, 2, 8]`,
    `rank_ℚ = 6`, `rank_{GF(2)} = 6`), the `6 × 6` identity gate-separation matrix `I_6`,
    the non-colliding Stage 18 cross-index `No-Go #24`–`#27`, and **Erratum Q3**:
    - `No-Go #5` (`37B:229`, `C31`) separated from `ResidueBlindnessBarrier.lean:660` (`C30`);
    - `TransferBarrierMinus.lean:1683` (`No-Go #6`) `W1`-only refutation alongside gate controls;
    - `fiveNPlus1_cycle_13` (`21` SRS steps in `FiveNPlus1_SRS`) has minimum `13` and
      compressed `T5` period `7` (`13 → 33 → 83 → 208 → 104 → 52 → 26 → 13`). -/
theorem nogo_meta_separation_lattice :
    s18Q_M23x6.length = 23 ∧
    (∀ row ∈ s18Q_M23x6, row.length = 6 ∧ 1 ≤ (row.filter (· = true)).length) ∧
    (List.range 6).map (s18Q_colSum s18Q_M23x6) = [16, 9, 7, 14, 2, 8] ∧
    (∀ c : Nat → Int, (∀ row ∈ s18Q_M23x6, s18Q_dotInt row c = 0) → ∀ j < 6, c j = 0) ∧
    (∀ c : Nat → Bool, (∀ row ∈ s18Q_M23x6, s18Q_dotGF2 row c = false) → ∀ j < 6, c j = false) ∧
    s18Q_I6.length = 6 ∧
    (∀ i < 6, (s18Q_I6[i]!).length = 6 ∧ ∀ j < 6, s18Q_boolAt (s18Q_I6[i]!) j = decide (i = j)) ∧
    (s18Q_M24_27.map Prod.fst = [24, 25, 26, 27] ∧
      ∀ p ∈ s18Q_M24_27, 24 ≤ p.1 ∧ p.2.length = 6 ∧ 1 ≤ (p.2.filter (· = true)).length) ∧
    (s18Q_boolAt (s18Q_M23x6[4]!) 0 = true ∧ s18Q_boolAt (s18Q_M23x6[4]!) 1 = true ∧
      s18Q_boolAt (s18Q_M23x6[5]!) 0 = true) ∧
    (StepsPlus FiveNPlus1_SRS [.lmark, .t, .f, .t, .rmark] [.lmark, .t, .f, .t, .rmark] ∧
      IterFn T5 7 13 = 13 ∧
      (∀ k : Nat, k < 7 → 13 ≤ IterFn T5 k 13) ∧
      (∀ k : Nat, 0 < k → k < 7 → 13 < IterFn T5 k 13)) := by
  have hc := s18Q_dotInt_rows_checks
  rcases hc with ⟨hlen23, hlen6, hcols, hallM, hallI, h24_27_ids, h24_27_all, hq3a, hq3b, hq3c⟩
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_range] at hallM hallI h24_27_all
  have hcy := s18Q_cycles_checks.2.2.2
  simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.mem_range] at hcy
  refine ⟨hlen23, hallM, hcols, s18Q_rankQ_and_GF2.1, s18Q_rankQ_and_GF2.2, hlen6,
    fun i hi => ⟨(hallI i hi).1, fun j hj => (hallI i hi).2 j hj⟩,
    ⟨h24_27_ids, fun p hp => ⟨(h24_27_all p hp).1.1, (h24_27_all p hp).1.2, (h24_27_all p hp).2⟩⟩,
    ⟨hq3a, hq3b, hq3c⟩,
    ⟨fiveNPlus1_cycle_13, hcy.1, fun k hk => hcy.2.1 k hk, fun k hk0 hk7 => by
      rcases hcy.2.2 k hk7 with h0 | hgt
      · omega
      · exact hgt⟩⟩

/-- **Track Q (`Meta-No-Go`: Unified Half-I Meta-Obstruction Theorem across `W1`–`W6`, `46Q` §3.2)**:
    1. **Impossibility**: For every `S : Half1ProofSchema` and `axis : WitnessAxis`,
       `S.mapPred T → AxisBlind S axis → ¬ SchemaSoundForAxis S axis`;
    2. **6-Axis × 2-Mode Non-Vacuity**: For every `axis : WitnessAxis` and `mode : ProofMode`,
       `∃ S : Half1ProofSchema, S.mode = mode ∧ S.mapPred T ∧ AxisBlind S axis ∧ ¬ SchemaSoundForAxis S axis`;
    3. **Concrete `W6` Raney Instantiation (Erratum Q1)**:
       Constructively instantiates `W6` from `nogo23_raney_cyclic_and_multimap` (`n₀ ≥ 1` realizing
       `∀ t ∈ [1..3], n₀ < iterT t n₀` and `631 * 3 < 1000 * oddCount 3 n₀`), alongside
       arbitrary-`L` `W6` realizations;
    4. **Strict `PointwiseMode` vs `DivergencePremiseMode` Separation at `m₀ = 4091`**:
       `4091` reaches `1` in `82` steps (`BoundedOrbit 4091`) while realizing a strict
       `L = 12` positive-entropy `NeverBelow` prefix (`oddCount 12 4091 = 8`, `631 * 12 < 1000 * 8`),
       forcing any sound `DivergencePremiseMode` schema to reject `S.prefixPred 12 4091` while
       any `W6`-blind `PointwiseMode` schema must accept `S.prefixPred 12 4091`. -/
theorem unified_half1_meta_obstruction_W1_W6 :
    (∀ (S : Half1ProofSchema) (axis : WitnessAxis),
      S.mapPred T → AxisBlind S axis → ¬ SchemaSoundForAxis S axis) ∧
    (∀ (axis : WitnessAxis) (mode : ProofMode),
      ∃ S : Half1ProofSchema,
        S.mode = mode ∧ S.mapPred T ∧ AxisBlind S axis ∧ ¬ SchemaSoundForAxis S axis) ∧
    (∃ n₀ : Nat, 1 ≤ n₀ ∧
      (∀ t : Nat, 1 ≤ t → t ≤ 3 → n₀ < iterT t n₀) ∧
      631 * 3 < 1000 * oddCount 3 n₀) ∧
    (iterT 82 4091 = 1 ∧ BoundedOrbit 4091 ∧
      (∀ t : Nat, 1 ≤ t → t ≤ 12 → 4091 < iterT t 4091) ∧
      oddCount 12 4091 = 8 ∧ 631 * 12 < 1000 * oddCount 12 4091 ∧
      (∀ S : Half1ProofSchema, S.mode = .DivergencePremiseMode →
        SchemaSoundForAxis S .W6_PosEntropyPrefix → ¬ S.prefixPred 12 4091) ∧
      (∀ S : Half1ProofSchema, S.mode = .PointwiseMode →
        AxisBlind S .W6_PosEntropyPrefix → S.prefixPred 12 4091)) := by
  have hmain : ∀ (S : Half1ProofSchema) (axis : WitnessAxis),
      S.mapPred T → AxisBlind S axis → ¬ SchemaSoundForAxis S axis := by
    intro S axis hT hblind hsound
    have hcy := s18Q_cycles_checks
    cases axis with
    | W1_SignOrder =>
      have hm : S.mapPred TMinus := hblind hT
      have hno := hsound TMinus hm
      have h5 := hcy.1
      simp only [List.all_eq_true, decide_eq_true_eq, List.mem_range] at h5
      have hnb : NeverBelowFor TMinus 5 := s18Q_neverBelow_of_cycle (by decide) h5.1 h5.2
      exact hno ⟨5, by decide, hnb⟩
    | W2_OddPrimeInt =>
      have hm : S.mapPred (Tden 47) := hblind hT
      have hno := hsound (Tden 47) hm
      have h101 := hcy.2.1
      simp only [List.all_eq_true, decide_eq_true_eq, List.mem_range] at h101
      have hnb : NeverBelowFor (Tden 47) 101 := s18Q_neverBelow_of_cycle (by decide) h101.1 h101.2
      exact hno ⟨101, by decide, hnb⟩
    | W3_Supercritical =>
      have hm : S.mapPred T5 := hblind hT
      have hno := hsound T5 hm
      have h13 := hcy.2.2.2
      simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.mem_range] at h13
      have hnb : NeverBelowFor T5 13 := s18Q_neverBelow_of_cycle (by decide) h13.1 h13.2.1
      exact hno ⟨13, by decide, hnb⟩
    | W4_Perturbation =>
      rcases hblind with ⟨a, b, K₀, ha, hb, hK0, hmap⟩
      let P := 2 ^ (a + K₀) * 3 ^ b
      have hm : S.mapPred (TPert P) := hmap hT
      have hP_pos2 : 2 ^ 2 ∣ 2 ^ (a + K₀) := by
        have hsp : a + K₀ = 2 + (a + K₀ - 2) := by omega
        rw [hsp, Nat.pow_add]
        exact ⟨2 ^ (a + K₀ - 2), rfl⟩
      have hP2 : 2 ∣ P := by
        have : 2 ∣ 2 ^ (a + K₀) := by
          rcases hP_pos2 with ⟨q, hq⟩
          refine ⟨2 * q, ?_⟩
          rw [hq]; show 2 ^ 2 * q = 2 * (2 * q); omega
        rcases this with ⟨q, hq⟩
        exact ⟨q * 3 ^ b, by dsimp only [P]; rw [hq]; ac_rfl⟩
      have hP4 : 4 ≤ P := by
        have h2a : 4 ≤ 2 ^ (a + K₀) := by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ a + K₀)
          simpa using this
        have h3b : 1 ≤ 3 ^ b := Nat.pow_pos (by decide)
        dsimp only [P]
        have hmul := Nat.mul_le_mul h2a h3b
        omega
      have hdiv := nogo17b_divergent_orbit_from_P_sub_1 hP2 hP4
      have hgrow : ∀ k : Nat, (P - 1) + k ≤ iterTPert P k (P - 1) := by
        intro k
        induction k with
        | zero => simp [iterTPert]
        | succ k ihk =>
          have hlt := (hdiv k).2.1
          omega
      have hbd := hsound (TPert P) hm (P - 1) (by omega)
      rcases hbd with ⟨B, hB⟩
      have hle := hgrow (B + 1)
      have hBb := hB (B + 1)
      rw [← s18Q_iterTPert_eq_iterFn] at hBb
      omega
    | W5_ZeroLeakageWindow =>
      have hnw := nogo22_sublinear_leakfree_witness (K := 7) (M := 120) (by decide) (by decide)
      obtain ⟨mStar, hmStar, SStar, hS_eq, _, hne, _, _, _, _, _, _, _, _, _, hsub⟩ := hnw
      rw [hS_eq] at hne hsub
      have hwin := hblind 7 120 (by decide) (by decide) mStar hmStar
      rcases hsound 7 120 (by decide) (by decide) (sLeakFree mStar 120 7) hwin with h_empty | h_gt
      · exact hne h_empty
      · have hle := hsub.1
        omega
    | W6_PosEntropyPrefix =>
      cases hmode : S.mode with
      | PointwiseMode =>
        simp only [AxisBlind, SchemaSoundForAxis, hmode] at hblind hsound
        rcases hsound with ⟨L₀, hL0⟩
        let L := Nat.max L₀ 1
        have hL1 : 1 ≤ L := Nat.le_max_right _ _
        have hLL0 : L₀ ≤ L := Nat.le_max_left _ _
        have hreal := s18Q_allOnes_realization L hL1
        have hpred := hblind L (2 ^ L - 1) hL1 hreal.1 hreal.2.1 hreal.2.2.2
        exact hL0 L (2 ^ L - 1) hLL0 hpred
      | DivergencePremiseMode =>
        simp only [AxisBlind, SchemaSoundForAxis, hmode] at hblind hsound
        rcases hblind with ⟨L, n₀, _, _, _, _, ⟨k, hk1⟩, hpred⟩
        exact hsound L n₀ hpred (s18Q_bounded_of_reaches_one hk1)
  have hnonvac : ∀ (axis : WitnessAxis) (mode : ProofMode),
      ∃ S : Half1ProofSchema,
        S.mode = mode ∧ S.mapPred T ∧ AxisBlind S axis ∧ ¬ SchemaSoundForAxis S axis := by
    intro axis mode
    let S : Half1ProofSchema :=
      { mode := mode
      , mapPred := fun f => (∀ k : Nat, f (2 * k) = k) ∧ (∀ k : Nat, 3 * k + 1 ≤ f (2 * k + 1))
      , winPred := fun Y X xs => xs ≠ [] ∧ ∀ n ∈ xs, Y ≤ n ∧ n ≤ X ∧ (T n ≤ X → T n ∈ xs)
      , prefixPred := fun L n₀ =>
          match mode with
          | .PointwiseMode =>
              1 ≤ L ∧ 1 ≤ n₀ ∧
              (∀ t : Nat, 1 ≤ t → t ≤ L → n₀ < iterT t n₀) ∧
              631 * L < 1000 * oddCount L n₀
          | .DivergencePremiseMode =>
              1 ≤ L ∧ 1 ≤ n₀ ∧
              (∀ t : Nat, 1 ≤ t → t ≤ L → n₀ < iterT t n₀) ∧
              631 * L < 1000 * oddCount L n₀ ∧
              (∃ k : Nat, iterT k n₀ = 1) }
    have hST : S.mapPred T := by
      refine ⟨fun k => ?_, fun k => ?_⟩
      · unfold T; simp
      · unfold T
        have : (2 * k + 1) % 2 = 1 := by omega
        simp [this]
        omega
    have hblind : AxisBlind S axis := by
      cases axis with
      | W1_SignOrder =>
        intro _
        refine ⟨fun k => ?_, fun k => ?_⟩
        · unfold TMinus; simp
        · unfold TMinus
          have : (2 * k + 1) % 2 = 1 := by omega
          simp [this]; omega
      | W2_OddPrimeInt =>
        intro _
        refine ⟨fun k => ?_, fun k => ?_⟩
        · unfold Tden; simp
        · unfold Tden
          have : (2 * k + 1) % 2 = 1 := by omega
          simp [this]
          omega
      | W3_Supercritical =>
        intro _
        refine ⟨fun k => ?_, fun k => ?_⟩
        · unfold T5; simp
        · unfold T5
          have : (2 * k + 1) % 2 = 1 := by omega
          simp [this]
          omega
      | W4_Perturbation =>
        refine ⟨1, 1, 1, by decide, by decide, by decide, fun _ => ?_⟩
        refine ⟨fun k => ?_, fun k => ?_⟩
        · unfold TPert
          by_cases hm : (2 * k) % (2 * (2 ^ (1 + 1) * 3 ^ 1)) = 2 ^ (1 + 1) * 3 ^ 1 - 1
          · simp [hm]; omega
          · simp [hm]
        · unfold TPert
          have hodd : (2 * k + 1) % 2 = 1 := by omega
          by_cases hm : (2 * k + 1) % (2 * (2 ^ (1 + 1) * 3 ^ 1)) = 2 ^ (1 + 1) * 3 ^ 1 - 1
          · simp [hm, hodd]; omega
          · simp [hm, hodd]; omega
      | W5_ZeroLeakageWindow =>
        intro K M hK hM m hm
        have hzl := (nogo22_zero_leakage_and_disjoint hK hM).1 m hm
        exact ⟨hzl.2.1, fun n hn => ⟨(hzl.2.2.2.2.1 n hn).1, (hzl.2.2.2.2.1 n hn).2, hzl.2.2.2.2.2.1 n hn⟩⟩
      | W6_PosEntropyPrefix =>
        cases mode with
        | PointwiseMode =>
          intro L n₀ hL hn0 hgt hoc
          exact ⟨hL, hn0, hgt, hoc⟩
        | DivergencePremiseMode =>
          have h4 := s18Q_4091_checks
          have h4orb := h4.2.1
          simp only [List.all_eq_true, decide_eq_true_eq, List.mem_range] at h4orb
          refine ⟨12, 4091, by decide, by decide, fun t ht1 ht12 => ?_, ?_, ⟨82, h4.1⟩, ?_⟩
          · have ht0 := h4orb (t - 1) (by omega)
            rw [show (t - 1) + 1 = t by omega] at ht0
            exact ht0
          · rw [h4.2.2.1]; exact h4.2.2.2
          · refine ⟨by decide, by decide, fun t ht1 ht12 => ?_, ?_, ⟨82, h4.1⟩⟩
            · have ht0 := h4orb (t - 1) (by omega)
              rw [show (t - 1) + 1 = t by omega] at ht0
              exact ht0
            · rw [h4.2.2.1]; exact h4.2.2.2
    exact ⟨S, rfl, hST, hblind, hmain S axis hST hblind⟩
  have hraney_w6 : ∃ n₀ : Nat, 1 ≤ n₀ ∧
      (∀ t : Nat, 1 ≤ t → t ≤ 3 → n₀ < iterT t n₀) ∧
      631 * 3 < 1000 * oddCount 3 n₀ := by
    have hcy := nogo23_raney_cyclic_and_multimap.2.1 [true, true, false] (by decide) (by decide)
    rcases hcy with ⟨r, hr_lt, hlen, hones, hpref⟩
    have hreal := (nogo23_raney_cyclic_and_multimap.2.2 ([true, true, false].drop r ++ [true, true, false].take r)
      (fun t ht1 htle => (hpref t ht1 (by rw [← hlen]; exact htle)).2)).1
    rcases hreal with ⟨n₀, hn0, hpar, hstrict⟩
    have hlen_eq : ([true, true, false].drop r ++ [true, true, false].take r).length = 3 := hlen
    have hstrict3 : ∀ t : Nat, 1 ≤ t → t ≤ 3 → n₀ < iterT t n₀ := by
      intro t ht1 ht3
      exact hstrict t ht1 (by rw [hlen_eq]; exact ht3)
    have hr0 : r = 0 := by
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
      · rfl
      · exfalso
        have hbad := (hpref 2 (by decide) (by decide)).1
        revert hbad; decide
      · exfalso
        have hbad := (hpref 1 (by decide) (by decide)).1
        revert hbad; decide
    subst hr0
    have hp0 : iterT 0 n₀ % 2 = 1 := (hpar 0 (by decide)).mpr rfl
    have hp1 : iterT 1 n₀ % 2 = 1 := (hpar 1 (by decide)).mpr rfl
    have hoc2 : 2 ≤ oddCount 3 n₀ := by
      have hoc3 : oddCount 3 n₀ = iterT 0 n₀ % 2 + iterT 1 n₀ % 2 + iterT 2 n₀ % 2 := by
        simp [oddCount, parity]
      rw [hoc3, hp0, hp1]
      omega
    exact ⟨n₀, hn0, hstrict3, by omega⟩
  have h4 := s18Q_4091_checks
  have h4orb := h4.2.1
  simp only [List.all_eq_true, decide_eq_true_eq, List.mem_range] at h4orb
  have h4strict : ∀ t : Nat, 1 ≤ t → t ≤ 12 → 4091 < iterT t 4091 := by
    intro t ht1 ht12
    have ht0 := h4orb (t - 1) (by omega)
    rw [show (t - 1) + 1 = t by omega] at ht0
    exact ht0
  have h4bd : BoundedOrbit 4091 := s18Q_bounded_of_reaches_one h4.1
  refine ⟨hmain, hnonvac, hraney_w6, h4.1, h4bd, h4strict, h4.2.2.1, ?_, ?_, ?_⟩
  · rw [h4.2.2.1]; exact h4.2.2.2
  · intro S hm hsound hpred
    simp only [SchemaSoundForAxis, hm] at hsound
    exact hsound 12 4091 hpred h4bd
  · intro S hm hblind
    simp only [AxisBlind, hm] at hblind
    exact hblind 12 4091 (by decide) (by decide) h4strict (by rw [h4.2.2.1]; exact h4.2.2.2)

end CollatzResearch
