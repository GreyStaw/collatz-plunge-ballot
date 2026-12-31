import CollatzResearch.Stage19ChristoffelExtremal
import CollatzResearch.FewPeaksNonexistence
import CollatzResearch.ResidueBlindnessBarrier

/-!
# Stage 19 Route 2: Track T (`Theorem T3`, `No-Go #28`, `No-Go #29`) & Track U (`Benchmarks` Bridges & Tier 4 Wrapper)

Pure-`Init` Lean `v4.14.0` formalization (zero Mathlib, zero `sorry`, zero `admit`, zero `axiom`,
zero `native_decide`, zero `ofReduceBool`) of `ADMITTED_FOR_LEAN.route_2_lean_half2_s19`
(`theory/47RT_ADMISSION_VERDICT.md §§3, 5.2`):

1. **`S19-T1-Engine`** (Tier 1, `(d)`):
   - Cyclic adjacent-swap relation `CyclicAdjSwap` / `CyclicSwapSteps`, computable `deltaCyc`
     (plus `O(r)` `deltaCycFast`), and `InSwapNeighborhood k N r d` (`deltaCyc ≤ k → InSwapNeighborhood`).
   - `prop1_2_swap_identities` (`k = 1, 2` interior & wraparound swap identities).
   - `prop2_1_universal_ge_2r_exclusion` (universal 3-line `N ≥ 2r` exclusion for ALL `d ∈ D_{N,r}`).
   - `lemma3_1_generalized_complexity` (cyclic factor complexity `≤ (k + 1) * (L + 1)` and
     `cycleMax N x0 ≥ 2 ^ (⌈N / (k + 1)⌉ - 2)` for `N ≥ 2 * k + 3`).
   - `lemma3_2_swap_distortion` (`wordCMax u' ≤ 2 * wordCMax u`, `wordCMin u ≤ 2 * wordCMin u'`,
     `3 * wordCMax d < 2 ^ (k + 2) * r * 2 ^ N`, `wordCMax d ≤ 2 ^ (2 * k + 2) * wordCMin d`).
2. **`S19-T3-NeighborhoodExclusion`** (Tier 2 under `Log23IrrationalityMeasure 14 458`, Tier 1 for
   `N ≥ 2r` or `r < 623,217,985`, provisional `(b)`):
   - General-`k` non-primitive reduction, Subcase 2a/2b Rhin `(14, 458)` reduction parameterized by
     `(k, r0, X_max)`, Tier-1 Farey ceiling `N ≤ (k + 1) * (2 * k + 64)`, `O(r0)` incremental
     `(r, 3^r, N, 2^N)` scanner, analytical Subcase 2a bound `3 * xmin < 2 * r`, and chunked
     `reach1` fuel verification for `2 ≤ x0 ≤ 6,749`, yielding `theorem_T3_neighborhood_exclusion`
     and `theorem_T3_unconditional_below` for all `0 ≤ k ≤ 10` and all `1 ≤ r < N`
     (incl. `gcd(N, r) > 1` and arbitrary `m, P_exp`, zero Barina `< 2^68`).
3. **`S19-T4-NoGo28`** (`No-Go #28`, Tier 1, `(c)`):
   - Scoped per `TU-6`: universal `Δ = 2^N - 3^r ≡ 5, 7 (mod 8)` (`(-2 / Δ) = -1`),
     coprime `k = 1` GCD hits at `(13,7), (13,8), (17,9), (17,10), (18,11)`, `k ≤ 1`
     realizability witnesses (`101/47`, `283/13`, `5n+1` `17`, `3n-1` `5` & `17`), and
     cross-reference to `ResidueBlindnessBarrier.residue_blindness_meta_barrier`.
4. **`S19-T5-NoGo29`** (`No-Go #29`, Tier 1, `(c)`):
   - `TU-4` fixed: `k = 1` breakdown of local `no-11` descent & `L + 1` complexity (`(23, 13)`),
     exact window-existence iff `windowL N k = 0 ↔ N ≤ 2 * k + 2` (`(N - 1) / 2 ≤ k`),
     Size-Squeeze + Rhin `(14, 458)` breakdown at `k_fail(500)=4`, `k_fail(1000)=8`,
     `k_fail(5000)=32`, general asymptotic failure for `3^r ≤ 2^((k+1)^2)`, and `s5_b2b_65_41`
     (`N = 65, r = 41, m = 24, δ_cyc = 28`).
5. **`S19-U1-Bridges-And-Tier4`** (`(d)`):
   - Pure-`Init` unified coordinates `Half2Coord` / `phiCoord`, Steiner (`word_of_one_block_eq_steiner`),
     Simons (`word_of_two_blocks_eq_simons`), and general `ValidChain` (`christoffel_extremizes_block_waveSum`)
     bridges, plus Tier 4-isolated `BarinaVerifiedUpTo` and `conditional_few_peaks_no_cycle_of_barina`
     wrapping `FewPeaksNonexistence.iterT_cycle_ge_216P_expansiveBlockCount_ge_6`.
-/

namespace CollatzResearch

/-! ## Local Pure-`Nat` Helpers -/

private theorem pow2_le_pow3_t2 (r : Nat) : 2 ^ r ≤ 3 ^ r := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih (by decide)

private theorem pow3_odd_t2 (s : Nat) : 3 ^ s % 2 = 1 := by
  induction s with
  | zero => decide
  | succ s ih => rw [Nat.pow_succ]; omega

private theorem iterT_add_t2 (a b n : Nat) : iterT (a + b) n = iterT b (iterT a n) := by
  induction a generalizing n with
  | zero => simp [iterT]
  | succ a ih => rw [Nat.succ_add, iterT, iterT, ih]

private theorem oddCount_add_t2 (a b n : Nat) :
    oddCount (a + b) n = oddCount a n + oddCount b (iterT a n) := by
  induction b with
  | zero => simp [oddCount]
  | succ b ih =>
    rw [← Nat.add_assoc, oddCount, oddCount, ih, Nat.add_assoc]
    congr 1
    unfold parity
    rw [← iterT_add_t2]

private theorem iterT_mod_cyc_t2 {k n : Nat} (_hk : 1 ≤ k) (hcyc : iterT k n = n) :
    ∀ t : Nat, iterT t n = iterT (t % k) n := by
  intro t
  have hq : ∀ q : Nat, iterT (q * k) n = n := by
    intro q
    induction q with
    | zero => simp [iterT]
    | succ q ih => rw [Nat.succ_mul, iterT_add_t2, ih, hcyc]
  have ht : t = (t / k) * k + t % k := by
    have := Nat.div_add_mod t k; rw [Nat.mul_comm] at this; exact this.symm
  conv => lhs; rw [ht, iterT_add_t2, hq]

private theorem pow2_dvd_of_pow2_dvd_mul_pow3_t2 :
    ∀ (L S z : Nat), 2 ^ L ∣ 3 ^ S * z → 2 ^ L ∣ z := by
  intro L
  induction L with
  | zero => intro _ z _; exact Nat.one_dvd z
  | succ L ih =>
    intro S z hdvd
    rcases hdvd with ⟨q, hq⟩
    have h3odd := pow3_odd_t2 S
    have hz_even : z % 2 = 0 := by
      have hmod : (3 ^ S * z) % 2 = 0 := by
        rw [hq, Nat.pow_succ, Nat.mul_comm (2 ^ L) 2, Nat.mul_assoc]; omega
      have hm := Nat.mul_mod (3 ^ S) z 2
      rw [hmod, h3odd, Nat.one_mul] at hm
      omega
    have hz2 : z = 2 * (z / 2) := by omega
    rw [hz2, Nat.mul_left_comm (3 ^ S) 2 (z / 2), Nat.pow_succ,
        Nat.mul_comm (2 ^ L) 2, Nat.mul_assoc] at hq
    have hL_eq : 3 ^ S * (z / 2) = 2 ^ L * q := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hq
    obtain ⟨t, ht⟩ := ih S (z / 2) ⟨q, hL_eq⟩
    exact ⟨t, by rw [hz2, ht, Nat.pow_succ, Nat.mul_comm (2 ^ L) 2, Nat.mul_assoc]⟩

private theorem iterT_eq_of_parity_window_eq_t2 {n t1 t2 L : Nat}
    (hlt1 : iterT t1 n < 2 ^ L) (hlt2 : iterT t2 n < 2 ^ L)
    (hpar : ∀ j : Nat, j < L → parity (t1 + j) n = parity (t2 + j) n) :
    iterT t2 n = iterT t1 n := by
  let x := iterT t1 n
  let y := iterT t2 n
  have hpar_xy : ∀ j : Nat, j < L → parity j x = parity j y := by
    intro j hj
    unfold parity
    rw [← iterT_add_t2 t1 j n, ← iterT_add_t2 t2 j n]
    exact hpar j hj
  obtain ⟨hS, hC⟩ := oddCount_and_correction_eq_of_parity_eq L x y hpar_xy
  have hid1 := trajectory_identity L x
  have hid2 := trajectory_identity L y
  rw [hS, hC] at hid1
  have h2L_pos : 0 < 2 ^ L := Nat.pow_pos (by decide)
  rcases Nat.lt_or_ge x y with hxy | hyx
  · have h2le : 2 ^ L * iterT L x ≤ 2 ^ L * iterT L y := by
      have hmul : 3 ^ oddCount L y * x ≤ 3 ^ oddCount L y * y :=
        Nat.mul_le_mul_left _ (Nat.le_of_lt hxy)
      omega
    have hL_le : iterT L x ≤ iterT L y := Nat.le_of_mul_le_mul_left h2le h2L_pos
    have hdiff : 2 ^ L * (iterT L y - iterT L x) = 3 ^ oddCount L y * (y - x) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]; omega
    have hdvd : 2 ^ L ∣ y - x := pow2_dvd_of_pow2_dvd_mul_pow3_t2 L (oddCount L y) (y - x) ⟨_, hdiff.symm⟩
    rcases hdvd with ⟨q, hq⟩
    cases q with
    | zero => omega
    | succ q' =>
      have : 2 ^ L ≤ 2 ^ L * (q' + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
  · rcases Nat.lt_or_eq_of_le hyx with hyx_lt | hyx_eq
    · have h2le : 2 ^ L * iterT L y ≤ 2 ^ L * iterT L x := by
        have hmul : 3 ^ oddCount L y * y ≤ 3 ^ oddCount L y * x :=
          Nat.mul_le_mul_left _ (Nat.le_of_lt hyx_lt)
        omega
      have hL_le : iterT L y ≤ iterT L x := Nat.le_of_mul_le_mul_left h2le h2L_pos
      have hdiff : 2 ^ L * (iterT L x - iterT L y) = 3 ^ oddCount L y * (x - y) := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]; omega
      have hdvd : 2 ^ L ∣ x - y := pow2_dvd_of_pow2_dvd_mul_pow3_t2 L (oddCount L y) (x - y) ⟨_, hdiff.symm⟩
      rcases hdvd with ⟨q, hq⟩
      cases q with
      | zero => omega
      | succ q' =>
        have : 2 ^ L ≤ 2 ^ L * (q' + 1) := Nat.le_mul_of_pos_right _ (by omega)
        omega
    · exact hyx_eq

private theorem parityWord_getElem_t2 (m a t : Nat) (ht : t < m) :
    (parityWord m a)[t]'(by rw [parityWord_length]; exact ht) = decide (parity t a = 1) := by
  induction m generalizing t with
  | zero => omega
  | succ m ih =>
    simp only [parityWord]
    by_cases htm : t < m
    · rw [List.getElem_append_left (by rw [parityWord_length]; exact htm)]
      exact ih t htm
    · have hteq : t = m := by omega
      subst hteq
      rw [List.getElem_append_right (by rw [parityWord_length]; exact Nat.le_refl _)]
      simp [parityWord_length]

private theorem rotOne_eq_rotL_one (d : List Bool) (hd : 0 < d.length) :
    rotOne d = rotL 1 d := by
  cases d with
  | nil => simp at hd
  | cons b rest =>
    unfold rotOne rotL
    have hne : (b :: rest).length ≠ 0 := by simp
    simp only [hne, ↓reduceIte]
    cases rest with
    | nil => simp
    | cons c cs =>
      have hm : 1 % (b :: c :: cs).length = 1 := Nat.mod_eq_of_lt (by simp)
      rw [hm]; rfl

private theorem rotL_inv_t2 (d : List Bool) (s : Nat) (hd : 0 < d.length) :
    ∃ s' : Nat, s' < d.length ∧ rotL s' (rotL s d) = d := by
  let N := d.length
  let s' := (N - s % N) % N
  refine ⟨s', Nat.mod_lt _ hd, ?_⟩
  rw [rotL_add, ← rotL_mod (s + s') d]
  have hmod : (s + s') % N = 0 := by
    have hlt : s % N < N := Nat.mod_lt s hd
    have hs : s = (s / N) * N + s % N := by
      have := Nat.div_add_mod s N; rw [Nat.mul_comm] at this; exact this.symm
    by_cases h0 : s % N = 0
    · have hs' : s' = 0 := by dsimp [s']; rw [h0]; simp
      rw [hs', Nat.add_zero]
      exact h0
    · have hs' : s' = N - s % N := by dsimp [s']; exact Nat.mod_eq_of_lt (by omega)
      rw [hs']
      have heq : s + (N - s % N) = (s / N + 1) * N := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [heq, Nat.mul_mod_left]
  rw [hmod, rotL_zero]

private theorem foldl_min_le_init_t2 (xs : List Nat) (init : Nat) :
    xs.foldl Nat.min init ≤ init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (ih (Nat.min init b)) (Nat.min_le_left _ _)

private theorem foldl_min_le_mem_t2 (xs : List Nat) (init x : Nat) (hx : x ∈ xs) :
    xs.foldl Nat.min init ≤ x := by
  induction xs generalizing init with
  | nil => simp at hx
  | cons b bs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Nat.le_trans (foldl_min_le_init_t2 bs (Nat.min init x)) (Nat.min_le_right _ _)
    · exact ih (Nat.min init b) hmem

private theorem foldl_min_mem_or_init_t2 (xs : List Nat) (init : Nat) :
    xs.foldl Nat.min init = init ∨ ∃ x ∈ xs, xs.foldl Nat.min init = x := by
  induction xs generalizing init with
  | nil => left; rfl
  | cons b bs ih =>
    simp only [List.foldl_cons]
    rcases ih (Nat.min init b) with h0 | ⟨x, hx, heq⟩
    · by_cases hle : init ≤ b
      · left; rw [h0]; exact if_pos hle
      · right; exact ⟨b, List.mem_cons_self _ _, h0.trans (if_neg hle)⟩
    · right; exact ⟨x, List.mem_cons_of_mem _ hx, heq⟩

private theorem init_le_foldl_max_t2 (xs : List Nat) (init : Nat) :
    init ≤ xs.foldl Nat.max init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left _ _) (ih (Nat.max init b))

private theorem mem_le_foldl_max_t2 (xs : List Nat) (init x : Nat) (hx : x ∈ xs) :
    x ≤ xs.foldl Nat.max init := by
  induction xs generalizing init with
  | nil => simp at hx
  | cons b bs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Nat.le_trans (Nat.le_max_right init x) (init_le_foldl_max_t2 bs (Nat.max init x))
    · exact ih (Nat.max init b) hmem

private theorem foldl_max_mem_or_init_t2 (xs : List Nat) (init : Nat) :
    xs.foldl Nat.max init = init ∨ ∃ x ∈ xs, xs.foldl Nat.max init = x := by
  induction xs generalizing init with
  | nil => left; rfl
  | cons b bs ih =>
    simp only [List.foldl_cons]
    rcases ih (Nat.max init b) with h0 | ⟨x, hx, heq⟩
    · by_cases hle : b ≤ init
      · left; rw [h0]; change Nat.max init b = init; unfold Nat.max; exact Nat.max_eq_left hle
      · right; refine ⟨b, List.mem_cons_self _ _, h0.trans ?_⟩
        change Nat.max init b = b; unfold Nat.max; exact Nat.max_eq_right (Nat.le_of_not_ge hle)
    · right; exact ⟨x, List.mem_cons_of_mem _ hx, heq⟩

private theorem iterT_le_cycleMax_t2 (N x0 t : Nat) (ht : t < N) :
    iterT t x0 ≤ cycleMax N x0 := by
  unfold cycleMax
  apply mem_le_foldl_max_t2
  exact List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩

private theorem exists_iterT_eq_cycleMax_t2 (N x0 : Nat) (hN : 1 ≤ N) :
    ∃ t : Nat, t < N ∧ iterT t x0 = cycleMax N x0 := by
  unfold cycleMax
  let vals := (List.range N).map fun t => iterT t x0
  rcases foldl_max_mem_or_init_t2 vals 0 with h0 | ⟨x, hmem, hx⟩
  · have hmem0 : iterT 0 x0 ∈ vals := List.mem_map.mpr ⟨0, List.mem_range.mpr hN, rfl⟩
    have hle := mem_le_foldl_max_t2 vals 0 (iterT 0 x0) hmem0
    have h0_eq : vals.foldl Nat.max 0 = 0 := h0
    have hiter0 : iterT 0 x0 = 0 := by omega
    exact ⟨0, hN, hiter0.trans h0_eq.symm⟩
  · rcases List.mem_map.mp hmem with ⟨t, ht, htx⟩
    exact ⟨t, List.mem_range.mp ht, htx.trans hx.symm⟩

private theorem exists_iterT_min_t2 (N x0 : Nat) (hN : 1 ≤ N) :
    ∃ j_min : Nat, j_min < N ∧ ∀ j : Nat, j < N → iterT j_min x0 ≤ iterT j x0 := by
  let vals := (List.range N).map fun j => iterT j x0
  have hle_all : ∀ j : Nat, j < N → vals.foldl Nat.min (iterT 0 x0) ≤ iterT j x0 := fun j hj => by
    apply foldl_min_le_mem_t2
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  rcases foldl_min_mem_or_init_t2 vals (iterT 0 x0) with h0 | ⟨x, hmem, hx⟩
  · exact ⟨0, hN, fun j hj => by rw [← h0]; exact hle_all j hj⟩
  · rcases List.mem_map.mp hmem with ⟨j_min, hj_min, hxj⟩
    exact ⟨j_min, List.mem_range.mp hj_min, fun j hj => by
      have hmin_eq : vals.foldl Nat.min (iterT 0 x0) = iterT j_min x0 := hx.trans hxj.symm
      rw [← hmin_eq]; exact hle_all j hj⟩

private theorem nodup_bound_t2 (l₁ l₂ : List (List Bool)) (hnd : l₁.Nodup)
    (hsub : ∀ z ∈ l₁, z ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons x rest ih =>
    rw [List.Nodup, List.pairwise_cons] at hnd
    have hx : x ∈ l₂ := hsub x (List.mem_cons_self _ _)
    have hrest : ∀ z ∈ rest, z ∈ l₂.erase x := fun z hz =>
      (List.mem_erase_of_ne (fun heq => hnd.1 z hz heq.symm)).mpr
        (hsub z (List.mem_cons_of_mem _ hz))
    have hle := ih (l₂.erase x) hnd.2 hrest
    have hlen_er : (l₂.erase x).length = l₂.length - 1 := List.length_erase_of_mem hx
    have hpos : 0 < l₂.length := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

private theorem dup_exists_of_not_nodup_t2 (g : Nat → List Bool) (n : Nat)
    (hnot : ¬ ((List.range n).map g).Nodup) :
    ∃ t1 t2 : Nat, t1 < t2 ∧ t2 < n ∧ g t1 = g t2 := by
  induction n with
  | zero => simp at hnot
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton] at hnot
    by_cases hprev : ((List.range n).map g).Nodup
    · have hmem : g n ∈ (List.range n).map g := by
        apply Classical.byContradiction
        intro hnotin
        apply hnot
        have hnd_app : ∀ {α : Type} (xs ys : List α),
            xs.Nodup → ys.Nodup → (∀ x ∈ xs, ∀ y ∈ ys, x ≠ y) → (xs ++ ys).Nodup := by
          intro α xs ys hxs hys hdisj
          induction xs with
          | nil => simpa using hys
          | cons a as ih =>
            simp only [List.cons_append, List.nodup_cons] at hxs ⊢
            refine ⟨fun hm => ?_, ih hxs.2 (fun x hx y hy => hdisj x (List.mem_cons_of_mem _ hx) y hy)⟩
            rcases List.mem_append.mp hm with h1 | h2
            · exact hxs.1 h1
            · exact hdisj a (List.mem_cons_self _ _) a h2 rfl
        refine hnd_app _ [g n] hprev (by simp [List.Nodup] : [g n].Nodup) fun x hx y hy heq => ?_
        simp only [List.mem_singleton] at hy
        subst hy; subst heq
        exact hnotin hx
      rcases List.mem_map.mp hmem with ⟨t1, ht1_mem, ht1_eq⟩
      exact ⟨t1, n, List.mem_range.mp ht1_mem, Nat.lt_succ_self n, ht1_eq⟩
    · obtain ⟨t1, t2, h12, h2n, heq⟩ := ih hprev
      exact ⟨t1, t2, h12, Nat.lt_succ_of_lt h2n, heq⟩

private theorem pow_succ_mul_sub_le_t2 (a : Nat) :
    ∀ j : Nat, j ≤ a → (a + 1) ^ j * (a - j) ≤ a ^ (j + 1)
  | 0, _ => by simp
  | j + 1, h => by
    have ih := pow_succ_mul_sub_le_t2 a j (by omega)
    obtain ⟨d, _⟩ : ∃ d, a = j + 1 + d := ⟨a - (j + 1), by omega⟩
    have hs1 : a - (j + 1) = d := by omega
    have hs2 : a - j = d + 1 := by omega
    rw [hs2] at ih
    rw [hs1]
    have key : (a + 1) * d ≤ a * (d + 1) := by rw [Nat.add_mul, Nat.mul_add]; omega
    calc (a + 1) ^ (j + 1) * d = (a + 1) ^ j * ((a + 1) * d) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ (a + 1) ^ j * (a * (d + 1)) := Nat.mul_le_mul_left _ key
      _ = a * ((a + 1) ^ j * (d + 1)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm ((a + 1) ^ j) a, Nat.mul_assoc]
      _ ≤ a * a ^ (j + 1) := Nat.mul_le_mul_left _ ih
      _ = a ^ (j + 1 + 1) := by rw [Nat.pow_succ a (j + 1), Nat.mul_comm]

private def maxWhere (P : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | n + 1 => if P n then some n else maxWhere P n

private theorem maxWhere_spec (P : Nat → Bool) :
    ∀ n : Nat,
      (∀ m : Nat, maxWhere P n = some m →
        m < n ∧ P m = true ∧ ∀ m', m < m' → m' < n → P m' = false) ∧
      (maxWhere P n = none → ∀ m < n, P m = false) := by
  intro n
  induction n with
  | zero =>
    simp [maxWhere]
  | succ n ih =>
    unfold maxWhere
    by_cases hp : P n = true
    · simp only [hp, ↓reduceIte]
      constructor
      · intro m hm
        injection hm with hmn
        subst hmn
        exact ⟨Nat.lt_succ_self n, hp, fun m' hmm' hm'n => by omega⟩
      · intro hnone; simp at hnone
    · have hp_f : P n = false := by cases h : P n <;> simp_all
      simp only [hp_f, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro m hm
        obtain ⟨h1, h2, h3⟩ := ih.1 m hm
        refine ⟨Nat.lt_succ_of_lt h1, h2, fun m' hmm' hm'n => ?_⟩
        by_cases hm'n_eq : m' = n
        · subst hm'n_eq; exact hp_f
        · exact h3 m' hmm' (by omega)
      · intro hnone m hm
        by_cases hmn : m = n
        · subst hmn; exact hp_f
        · exact ih.2 hnone m (by omega)

private def minWhereAux (P : Nat → Bool) (lo : Nat) : Nat → Option Nat
  | 0 => none
  | len + 1 => if P lo then some lo else minWhereAux P (lo + 1) len

private theorem minWhereAux_spec (P : Nat → Bool) :
    ∀ (len lo : Nat),
      (∀ m : Nat, minWhereAux P lo len = some m →
        lo ≤ m ∧ m < lo + len ∧ P m = true ∧ ∀ m', lo ≤ m' → m' < m → P m' = false) ∧
      (minWhereAux P lo len = none → ∀ m, lo ≤ m → m < lo + len → P m = false) := by
  intro len
  induction len with
  | zero =>
    intro lo
    simp [minWhereAux]; omega
  | succ len ih =>
    intro lo
    unfold minWhereAux
    by_cases hp : P lo = true
    · simp only [hp, ↓reduceIte]
      constructor
      · intro m hm
        injection hm with hmlo
        subst hmlo
        exact ⟨Nat.le_refl _, by omega, hp, fun m' h1 h2 => by omega⟩
      · intro hnone; simp at hnone
    · have hp_f : P lo = false := by cases h : P lo <;> simp_all
      simp only [hp_f, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨ih1, ih2⟩ := ih (lo + 1)
      constructor
      · intro m hm
        obtain ⟨h1, h2, h3, h4⟩ := ih1 m hm
        refine ⟨by omega, by omega, h3, fun m' hm'1 hm'2 => ?_⟩
        by_cases heq : m' = lo
        · subst heq; exact hp_f
        · exact h4 m' (by omega) hm'2
      · intro hnone m hm1 hm2
        by_cases heq : m = lo
        · subst heq; exact hp_f
        · exact ih2 hnone m (by omega) (by omega)

/-- Structural binary exponentiation matching `b ^ e` for `e < 2 ^ fuel`. -/
private def fastPowAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | fuel + 1, b, e =>
    if e = 0 then 1
    else
      let h := fastPowAux fuel b (e / 2)
      if e % 2 = 0 then h * h else b * (h * h)

private theorem fastPowAux_eq :
    ∀ (fuel b e : Nat), e < 2 ^ fuel → fastPowAux fuel b e = b ^ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e he
    have : e = 0 := by simp at he; omega
    subst this; rfl
  | succ fuel ih =>
    intro b e he
    unfold fastPowAux
    by_cases he0 : e = 0
    · subst he0; simp
    · simp only [he0, ↓reduceIte]
      have hdiv : e / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ, Nat.mul_comm] at he
        omega
      rw [ih b (e / 2) hdiv]
      have hmul : b ^ (e / 2) * b ^ (e / 2) = b ^ (2 * (e / 2)) := by
        rw [← Nat.pow_add, Nat.two_mul]
      rw [hmul]
      by_cases hev : e % 2 = 0
      · simp only [hev, ↓reduceIte]
        have : 2 * (e / 2) = e := by omega
        rw [this]
      · simp only [hev, ↓reduceIte]
        have he_eq : 2 * (e / 2) + 1 = e := by omega
        rw [Nat.mul_comm b _, ← Nat.pow_succ, Nat.succ_eq_add_one, he_eq]

/-! ## Section 1: Cyclic Swap Neighborhood Engine (`S19-T1-Engine`, Tier 1, `(d)`) -/

/-- Single cyclic adjacent swap (`[1,0] ↔ [0,1]` on `ℤ/Nℤ`, interior or wraparound). -/
inductive CyclicAdjSwap : List Bool → List Bool → Prop where
  | interior_10 (d1 d2 : List Bool) :
      CyclicAdjSwap (d1 ++ [true, false] ++ d2) (d1 ++ [false, true] ++ d2)
  | interior_01 (d1 d2 : List Bool) :
      CyclicAdjSwap (d1 ++ [false, true] ++ d2) (d1 ++ [true, false] ++ d2)
  | wrap_10 (w : List Bool) :
      CyclicAdjSwap ([true] ++ w ++ [false]) ([false] ++ w ++ [true])
  | wrap_01 (w : List Bool) :
      CyclicAdjSwap ([false] ++ w ++ [true]) ([true] ++ w ++ [false])

theorem CyclicAdjSwap.symm {u v : List Bool} (h : CyclicAdjSwap u v) : CyclicAdjSwap v u := by
  cases h with
  | interior_10 d1 d2 => exact CyclicAdjSwap.interior_01 d1 d2
  | interior_01 d1 d2 => exact CyclicAdjSwap.interior_10 d1 d2
  | wrap_10 w => exact CyclicAdjSwap.wrap_01 w
  | wrap_01 w => exact CyclicAdjSwap.wrap_10 w

theorem CyclicAdjSwap.length_eq {u v : List Bool} (h : CyclicAdjSwap u v) : u.length = v.length := by
  cases h <;> simp [List.length_append]

theorem CyclicAdjSwap.ones_eq {u v : List Bool} (h : CyclicAdjSwap u v) : ones u = ones v := by
  cases h <;> simp [ones_append, ones] <;> omega

theorem CyclicAdjSwap.rotOne {u v : List Bool} (h : CyclicAdjSwap u v) :
    CyclicAdjSwap (_root_.CollatzResearch.rotOne u) (_root_.CollatzResearch.rotOne v) := by
  cases h with
  | interior_10 d1 d2 =>
    cases d1 with
    | nil =>
      have h1 : _root_.CollatzResearch.rotOne ([] ++ [true, false] ++ d2) = [false] ++ d2 ++ [true] := by
        simp [_root_.CollatzResearch.rotOne]
      have h2 : _root_.CollatzResearch.rotOne ([] ++ [false, true] ++ d2) = [true] ++ d2 ++ [false] := by
        simp [_root_.CollatzResearch.rotOne]
      rw [h1, h2]
      exact CyclicAdjSwap.wrap_01 d2
    | cons b rest =>
      have h1 : _root_.CollatzResearch.rotOne ((b :: rest) ++ [true, false] ++ d2) =
          rest ++ [true, false] ++ (d2 ++ [b]) := by
        simp [_root_.CollatzResearch.rotOne, List.cons_append, List.append_assoc]
      have h2 : _root_.CollatzResearch.rotOne ((b :: rest) ++ [false, true] ++ d2) =
          rest ++ [false, true] ++ (d2 ++ [b]) := by
        simp [_root_.CollatzResearch.rotOne, List.cons_append, List.append_assoc]
      rw [h1, h2]
      exact CyclicAdjSwap.interior_10 rest (d2 ++ [b])
  | interior_01 d1 d2 =>
    cases d1 with
    | nil =>
      have h1 : _root_.CollatzResearch.rotOne ([] ++ [false, true] ++ d2) = [true] ++ d2 ++ [false] := by
        simp [_root_.CollatzResearch.rotOne]
      have h2 : _root_.CollatzResearch.rotOne ([] ++ [true, false] ++ d2) = [false] ++ d2 ++ [true] := by
        simp [_root_.CollatzResearch.rotOne]
      rw [h1, h2]
      exact CyclicAdjSwap.wrap_10 d2
    | cons b rest =>
      have h1 : _root_.CollatzResearch.rotOne ((b :: rest) ++ [false, true] ++ d2) =
          rest ++ [false, true] ++ (d2 ++ [b]) := by
        simp [_root_.CollatzResearch.rotOne, List.cons_append, List.append_assoc]
      have h2 : _root_.CollatzResearch.rotOne ((b :: rest) ++ [true, false] ++ d2) =
          rest ++ [true, false] ++ (d2 ++ [b]) := by
        simp [_root_.CollatzResearch.rotOne, List.cons_append, List.append_assoc]
      rw [h1, h2]
      exact CyclicAdjSwap.interior_01 rest (d2 ++ [b])
  | wrap_10 w =>
    have h1 : _root_.CollatzResearch.rotOne ([true] ++ w ++ [false]) = w ++ [false, true] ++ [] := by
      simp [_root_.CollatzResearch.rotOne, List.cons_append, List.append_assoc]
    have h2 : _root_.CollatzResearch.rotOne ([false] ++ w ++ [true]) = w ++ [true, false] ++ [] := by
      simp [_root_.CollatzResearch.rotOne, List.cons_append, List.append_assoc]
    rw [h1, h2]
    exact CyclicAdjSwap.interior_01 w []
  | wrap_01 w =>
    have h1 : _root_.CollatzResearch.rotOne ([false] ++ w ++ [true]) = w ++ [true, false] ++ [] := by
      simp [_root_.CollatzResearch.rotOne, List.cons_append, List.append_assoc]
    have h2 : _root_.CollatzResearch.rotOne ([true] ++ w ++ [false]) = w ++ [false, true] ++ [] := by
      simp [_root_.CollatzResearch.rotOne, List.cons_append, List.append_assoc]
    rw [h1, h2]
    exact CyclicAdjSwap.interior_10 w []

theorem CyclicAdjSwap.rotL (s : Nat) {u v : List Bool} (h : CyclicAdjSwap u v) :
    CyclicAdjSwap (_root_.CollatzResearch.rotL s u) (_root_.CollatzResearch.rotL s v) := by
  induction s with
  | zero => rw [rotL_zero, rotL_zero]; exact h
  | succ s ih =>
    have hlen : u.length = v.length := h.length_eq
    by_cases h0 : u.length = 0
    · have h0v : v.length = 0 := by omega
      have hu : u = [] := List.length_eq_zero.mp h0
      have hv : v = [] := List.length_eq_zero.mp h0v
      subst hu; subst hv; simpa [_root_.CollatzResearch.rotL] using h
    · have hu_pos : 0 < (_root_.CollatzResearch.rotL s u).length := by rw [rotL_length]; omega
      have hv_pos : 0 < (_root_.CollatzResearch.rotL s v).length := by rw [rotL_length]; omega
      rw [← rotL_add 1 s u, ← rotL_add 1 s v,
          ← rotOne_eq_rotL_one (_root_.CollatzResearch.rotL s u) hu_pos,
          ← rotOne_eq_rotL_one (_root_.CollatzResearch.rotL s v) hv_pos]
      exact ih.rotOne

/-- Exact `k`-step cyclic adjacent-swap path relation. -/
inductive CyclicSwapSteps : Nat → List Bool → List Bool → Prop where
  | refl (d : List Bool) : CyclicSwapSteps 0 d d
  | step {k : Nat} {u v w : List Bool} :
      CyclicAdjSwap u v → CyclicSwapSteps k v w → CyclicSwapSteps (k + 1) u w

theorem CyclicSwapSteps.length_eq {k : Nat} {u v : List Bool} (h : CyclicSwapSteps k u v) :
    u.length = v.length := by
  induction h with
  | refl => rfl
  | step h1 _ ih => exact h1.length_eq.trans ih

theorem CyclicSwapSteps.ones_eq {k : Nat} {u v : List Bool} (h : CyclicSwapSteps k u v) :
    ones u = ones v := by
  induction h with
  | refl => rfl
  | step h1 _ ih => exact h1.ones_eq.trans ih

theorem CyclicSwapSteps.rotL (s : Nat) {k : Nat} {u v : List Bool} (h : CyclicSwapSteps k u v) :
    CyclicSwapSteps k (_root_.CollatzResearch.rotL s u) (_root_.CollatzResearch.rotL s v) := by
  induction h with
  | refl d => exact CyclicSwapSteps.refl (_root_.CollatzResearch.rotL s d)
  | step h1 _ ih => exact CyclicSwapSteps.step (h1.rotL s) ih

theorem CyclicSwapSteps.trans {k1 k2 : Nat} {u v w : List Bool}
    (h1 : CyclicSwapSteps k1 u v) (h2 : CyclicSwapSteps k2 v w) :
    CyclicSwapSteps (k1 + k2) u w := by
  induction h1 with
  | refl => simpa using h2
  | step ha _ ih =>
    rw [Nat.succ_add]
    exact CyclicSwapSteps.step ha (ih h2)

theorem CyclicSwapSteps.symm {k : Nat} {u v : List Bool} (h : CyclicSwapSteps k u v) :
    CyclicSwapSteps k v u := by
  induction h with
  | refl d => exact CyclicSwapSteps.refl d
  | step ha _ ih =>
    exact ih.trans (CyclicSwapSteps.step ha.symm (CyclicSwapSteps.refl _))

/-- L1 distance between two sorted `oneIndices` lists. -/
def l1DistNat : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => (if a ≤ b then b - a else a - b) + l1DistNat as bs

/-- Fast `O(r)` cyclic left rotation of `oneIndices` by 1 step on length `N`. -/
def rotOneIndices (N : Nat) : List Nat → List Nat
  | [] => []
  | 0 :: rest => rest.map (· - 1) ++ [N - 1]
  | (i + 1) :: rest => ((i + 1) :: rest).map (· - 1)

private def rotOneIndicesIter (N : Nat) (is : List Nat) : Nat → List (List Nat)
  | 0 => []
  | k + 1 => is :: rotOneIndicesIter N (rotOneIndices N is) k

/-- Exact computable cyclic adjacent-swap L1 distance `δ_cyc([d], [d*_{N,r}])`
    minimizing over all rotations of both `d` and `d*_{N,r}`. -/
def deltaCyc (N r : Nat) (d : List Bool) : Nat :=
  let ds := dStar N r
  let rotsD := (List.range N).map fun s1 => oneIndices (rotL s1 d)
  let rotsS := (List.range N).map fun s2 => oneIndices (rotL s2 ds)
  rotsD.foldl (fun acc is1 =>
    rotsS.foldl (fun acc2 is2 => Nat.min acc2 (l1DistNat is1 is2)) acc) (N * r)

/-- Fast computable version of `deltaCyc` using `O(r)` index rotation (proved equal to `deltaCyc`). -/
def deltaCycFast (N r : Nat) (d : List Bool) : Nat :=
  let ds := dStar N r
  let rotsD := rotOneIndicesIter N (oneIndices d) N
  let rotsS := rotOneIndicesIter N (oneIndices ds) N
  rotsD.foldl (fun acc is1 =>
    rotsS.foldl (fun acc2 is2 => Nat.min acc2 (l1DistNat is1 is2)) acc) (N * r)

/-- `k`-swap neighborhood `N_k(N, r)` via explicit `k'`-step cyclic adjacent-swap relation. -/
def InSwapNeighborhood (k N r : Nat) (d : List Bool) : Prop :=
  ∃ s : Nat, s < N ∧ ∃ k' : Nat, k' ≤ k ∧ CyclicSwapSteps k' (rotL s (dStar N r)) d

theorem InSwapNeighborhood.length_eq {k N r : Nat} {d : List Bool}
    (h : InSwapNeighborhood k N r d) : d.length = N := by
  rcases h with ⟨s, _, k', _, hsteps⟩
  rw [← hsteps.length_eq, rotL_length, dStar_length]

theorem InSwapNeighborhood.ones_eq {k N r : Nat} {d : List Bool}
    (hN : 1 ≤ N) (hr : r ≤ N) (h : InSwapNeighborhood k N r d) : ones d = r := by
  rcases h with ⟨s, _, k', _, hsteps⟩
  rw [← hsteps.ones_eq, ones_rotL, dStar_ones N r hN hr]

theorem InSwapNeighborhood.mono {k1 k2 N r : Nat} {d : List Bool}
    (hle : k1 ≤ k2) (h : InSwapNeighborhood k1 N r d) : InSwapNeighborhood k2 N r d := by
  rcases h with ⟨s, hs, k', hk', hsteps⟩
  exact ⟨s, hs, k', Nat.le_trans hk' hle, hsteps⟩

theorem christoffel_inSwapNeighborhood_zero {N r : Nat} {d : List Bool}
    (hchr : IsInChristoffelOrbit N r d) : InSwapNeighborhood 0 N r d := by
  rcases hchr with ⟨s, hs, rfl⟩
  exact ⟨s, hs, 0, Nat.le_refl 0, CyclicSwapSteps.refl _⟩

private theorem oneIndicesAux_eq_rotOne_aux (off : Nat) (d : List Bool) :
    oneIndicesAux (off + 1) d = (oneIndicesAux off d).map (· + 1) := by
  induction d generalizing off with
  | nil => simp [oneIndicesAux]
  | cons b rest ih =>
    cases b with
    | false => exact ih (off + 1)
    | true =>
      simp only [oneIndicesAux, List.map_cons]
      congr 1
      exact ih (off + 1)

private theorem oneIndices_cons_false (w : List Bool) :
    oneIndices (false :: w) = (oneIndices w).map (· + 1) := by
  change oneIndicesAux (0 + 1) w = (oneIndicesAux 0 w).map (· + 1)
  exact oneIndicesAux_eq_rotOne_aux 0 w

private theorem oneIndices_cons_true (w : List Bool) :
    oneIndices (true :: w) = 0 :: (oneIndices w).map (· + 1) := by
  change 0 :: oneIndicesAux (0 + 1) w = 0 :: (oneIndicesAux 0 w).map (· + 1)
  congr 1
  exact oneIndicesAux_eq_rotOne_aux 0 w

private theorem oneIndices_append_singleton_false (w : List Bool) :
    oneIndices (w ++ [false]) = oneIndices w := by
  have hgen : ∀ off, oneIndicesAux off (w ++ [false]) = oneIndicesAux off w := by
    intro off
    induction w generalizing off with
    | nil => simp [oneIndicesAux]
    | cons b rest ih => cases b <;> simp [oneIndicesAux, ih]
  exact hgen 0

private theorem oneIndices_append_singleton_true (w : List Bool) :
    oneIndices (w ++ [true]) = oneIndices w ++ [w.length] := by
  have hgen : ∀ off, oneIndicesAux off (w ++ [true]) = oneIndicesAux off w ++ [off + w.length] := by
    intro off
    induction w generalizing off with
    | nil => simp [oneIndicesAux]
    | cons b rest ih =>
      cases b with
      | false => simp [oneIndicesAux, ih (off + 1), Nat.add_assoc, Nat.add_comm 1 rest.length]
      | true => simp [oneIndicesAux, ih (off + 1), Nat.add_assoc, Nat.add_comm 1 rest.length]
  simpa [oneIndices] using hgen 0

private theorem map_sub_add_one (xs : List Nat) : (xs.map (· + 1)).map (· - 1) = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [ih]

private theorem oneIndices_rotOne (d : List Bool) :
    oneIndices (rotOne d) = rotOneIndices d.length (oneIndices d) := by
  cases d with
  | nil => simp [rotOne, oneIndices, oneIndicesAux, rotOneIndices]
  | cons b w =>
    cases b with
    | false =>
      simp only [rotOne, oneIndices_append_singleton_false, oneIndices_cons_false]
      cases h : oneIndices w with
      | nil => simp [rotOneIndices]
      | cons i rest =>
        simp only [List.map_cons, rotOneIndices]
        congr 1
        rw [List.map_map]
        have hcomp : ((fun x => x - 1) ∘ fun x => x + 1) = id := by funext x; simp
        rw [hcomp, List.map_id]
    | true =>
      simp only [rotOne, oneIndices_append_singleton_true, oneIndices_cons_true, List.length_cons]
      simp only [rotOneIndices, List.map_map]
      have hcomp : ((fun x => x - 1) ∘ fun x => x + 1) = id := by
        funext x; simp
      rw [hcomp, List.map_id]
      simp

private theorem list_range_succ_eq_cons (k : Nat) :
    List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    conv => lhs; rw [List.range_succ, ih]
    rw [List.range_succ, List.map_append, List.map_singleton, List.cons_append]

private theorem rotOneIndicesIter_eq_map (d : List Bool) (k : Nat) (hd : 0 < d.length) :
    rotOneIndicesIter d.length (oneIndices d) k =
      (List.range k).map (fun s => oneIndices (rotL s d)) := by
  have hgen : ∀ s0 k,
      rotOneIndicesIter d.length (oneIndices (rotL s0 d)) k =
        (List.range k).map (fun t => oneIndices (rotL (s0 + t) d)) := by
    intro s0 k
    induction k generalizing s0 with
    | zero => simp [rotOneIndicesIter]
    | succ k ih =>
      have hlen : 0 < (rotL s0 d).length := by rw [rotL_length]; exact hd
      have hrot1 : rotL (s0 + 1) d = rotOne (rotL s0 d) := by
        rw [← rotL_add 1 s0 d, ← rotOne_eq_rotL_one _ hlen]
      have hind := ih (s0 + 1)
      rw [hrot1, oneIndices_rotOne, rotL_length] at hind
      rw [list_range_succ_eq_cons k, List.map_cons, List.map_map, rotOneIndicesIter]
      simp only [Nat.add_zero]
      congr 1
      rw [hind]
      apply List.map_congr_left
      intro t _
      simp [Function.comp, Nat.add_assoc, Nat.add_comm 1 t]
  simpa [rotL_zero] using hgen 0 k

theorem deltaCycFast_eq_deltaCyc (N r : Nat) (d : List Bool) (hN : 1 ≤ N) (hd : d.length = N) :
    deltaCycFast N r d = deltaCyc N r d := by
  dsimp only [deltaCycFast, deltaCyc]
  have hds : (dStar N r).length = N := dStar_length N r
  have h1 : rotOneIndicesIter N (oneIndices d) N = (List.range N).map (fun s1 => oneIndices (rotL s1 d)) := by
    conv => lhs; rw [← hd]
    rw [rotOneIndicesIter_eq_map d d.length (by omega), hd]
  have h2 : rotOneIndicesIter N (oneIndices (dStar N r)) N =
      (List.range N).map (fun s2 => oneIndices (rotL s2 (dStar N r))) := by
    conv => lhs; arg 1; rw [← hds]
    conv => lhs; arg 3; rw [← hds]
    rw [rotOneIndicesIter_eq_map (dStar N r) (dStar N r).length (by omega), hds]
  rw [h1, h2]

private theorem l1DistNat_symm (xs ys : List Nat) : l1DistNat xs ys = l1DistNat ys xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [l1DistNat]
  | cons a as ih =>
    cases ys with
    | nil => simp [l1DistNat]
    | cons b bs =>
      simp only [l1DistNat, ih]
      have h1 : (if a ≤ b then b - a else a - b) = (if b ≤ a then a - b else b - a) := by
        by_cases h : a ≤ b <;> by_cases h' : b ≤ a <;> simp [h, h'] <;> omega
      rw [h1]

private theorem oneIndices_strictMono_aux (off : Nat) (d : List Bool) :
    (oneIndicesAux off d).Pairwise (· < ·) ∧ ∀ x ∈ oneIndicesAux off d, off ≤ x := by
  induction d generalizing off with
  | nil => simp [oneIndicesAux]
  | cons b rest ih =>
    obtain ⟨hpw, hge⟩ := ih (off + 1)
    cases b with
    | false =>
      refine ⟨hpw, fun x hx => Nat.le_trans (Nat.le_succ off) (hge x hx)⟩
    | true =>
      simp only [oneIndicesAux, List.pairwise_cons]
      refine ⟨⟨fun y hy => Nat.lt_of_lt_of_le (Nat.lt_succ_self off) (hge y hy), hpw⟩, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_succ off) (hge x hx')

private theorem pairwise_lt_getElem (xs : List Nat) (hpw : xs.Pairwise (· < ·)) :
    ∀ a b, (hab : a < b) → (hb : b < xs.length) → xs[a]'(Nat.lt_trans hab hb) < xs[b]'hb := by
  induction xs with
  | nil => intro a b _ hb; simp at hb
  | cons x rest ih =>
    rw [List.pairwise_cons] at hpw
    intro a b hab hb
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        exact hpw.1 _ (List.getElem_mem (by simp at hb; omega))
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        simp only [List.getElem_cons_succ]
        exact ih hpw.2 a' b' (by omega) (by simp at hb; omega)

private theorem oneIndices_mem_lt_length (off : Nat) (d : List Bool) :
    ∀ x ∈ oneIndicesAux off d, x < off + d.length := by
  induction d generalizing off with
  | nil => simp [oneIndicesAux]
  | cons b rest ih =>
    intro x hx
    cases b with
    | false =>
      have := ih (off + 1) x hx
      simp only [List.length_cons]; omega
    | true =>
      rcases List.mem_cons.mp hx with rfl | hx'
      · simp only [List.length_cons]; omega
      · have := ih (off + 1) x hx'
        simp only [List.length_cons]; omega

private theorem swap_interior_10_step (u : List Bool) (pos : Nat)
    (hpos : pos + 1 < u.length) (h0 : u[pos] = true) (h1 : u[pos + 1] = false) :
    ∃ d1 d2 : List Bool, d1.length = pos ∧
      u = d1 ++ [true, false] ++ d2 := by
  let d1 := u.take pos
  let d2 := u.drop (pos + 2)
  have hd1_len : d1.length = pos := by simp [d1]; omega
  refine ⟨d1, d2, hd1_len, ?_⟩
  apply List.ext_getElem
  · simp [d1, d2, List.length_append]; omega
  · intro j hj1 hj2
    by_cases hjp : j < pos
    · rw [List.getElem_append_left (by simp [List.length_append, hd1_len]; omega),
          List.getElem_append_left (by omega), List.getElem_take]
    · by_cases hjeq : j = pos
      · have hj_l : j < (d1 ++ [true, false]).length := by simp [List.length_append, hd1_len]; omega
        rw [List.getElem_append_left hj_l, List.getElem_append_right (by omega)]
        simp only [hd1_len, hjeq, Nat.sub_self, List.getElem_cons_zero]
        exact h0
      · by_cases hj1eq : j = pos + 1
        · have hj_l : j < (d1 ++ [true, false]).length := by simp [List.length_append, hd1_len]; omega
          rw [List.getElem_append_left hj_l, List.getElem_append_right (by omega)]
          simp only [hd1_len, hj1eq, show pos + 1 - pos = 1 by omega,
              List.getElem_cons_succ, List.getElem_cons_zero]
          exact h1
        · rw [List.getElem_append_right (by simp [List.length_append, hd1_len]; omega), List.getElem_drop]
          congr 1
          simp [List.length_append, hd1_len]
          omega

private theorem oneIndices_append_add (off : Nat) (d1 d2 : List Bool) :
    oneIndicesAux off (d1 ++ d2) = oneIndicesAux off d1 ++ oneIndicesAux (off + d1.length) d2 := by
  induction d1 generalizing off with
  | nil => simp [oneIndicesAux]
  | cons b rest ih =>
    cases b with
    | false =>
      change oneIndicesAux (off + 1) (rest ++ d2) =
        oneIndicesAux (off + 1) rest ++ oneIndicesAux (off + (rest.length + 1)) d2
      rw [ih (off + 1), Nat.add_assoc, Nat.add_comm 1 rest.length]
    | true =>
      change off :: oneIndicesAux (off + 1) (rest ++ d2) =
        off :: oneIndicesAux (off + 1) rest ++ oneIndicesAux (off + (rest.length + 1)) d2
      rw [List.cons_append, ih (off + 1), Nat.add_assoc, Nat.add_comm 1 rest.length]

private theorem oneIndicesAux_eq_map_t2 (off : Nat) (d : List Bool) :
    oneIndicesAux off d = (oneIndices d).map (· + off) := by
  induction d generalizing off with
  | nil => simp [oneIndicesAux, oneIndices]
  | cons b rest ih =>
    cases b with
    | false =>
      change oneIndicesAux (off + 1) rest = (oneIndicesAux 1 rest).map (· + off)
      rw [ih (off + 1), ih 1, List.map_map]
      apply List.map_congr_left
      intro x _; simp; omega
    | true =>
      change off :: oneIndicesAux (off + 1) rest = (0 :: oneIndicesAux 1 rest).map (· + off)
      simp only [List.map_cons, Nat.zero_add]
      congr 1
      rw [ih (off + 1), ih 1, List.map_map]
      apply List.map_congr_left
      intro x _; simp; omega

private theorem oneIndices_swap_10 (d1 d2 : List Bool) :
    oneIndices (d1 ++ [true, false] ++ d2) =
      oneIndices d1 ++ [d1.length] ++ oneIndicesAux (d1.length + 2) d2 ∧
    oneIndices (d1 ++ [false, true] ++ d2) =
      oneIndices d1 ++ [d1.length + 1] ++ oneIndicesAux (d1.length + 2) d2 := by
  unfold oneIndices
  rw [List.append_assoc d1 [true, false] d2, oneIndices_append_add 0 d1 ([true, false] ++ d2),
      List.append_assoc d1 [false, true] d2, oneIndices_append_add 0 d1 ([false, true] ++ d2)]
  simp only [Nat.zero_add, oneIndicesAux, List.cons_append, List.nil_append, List.append_assoc]
  exact ⟨rfl, rfl⟩

private theorem l1DistNat_append (a1 a2 b1 b2 : List Nat) (hl : a1.length = b1.length) :
    l1DistNat (a1 ++ a2) (b1 ++ b2) = l1DistNat a1 b1 + l1DistNat a2 b2 := by
  induction a1 generalizing b1 with
  | nil =>
    have hb : b1 = [] := List.length_eq_zero.mp hl.symm
    subst hb; simp [l1DistNat]
  | cons x xs ih =>
    cases b1 with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.length_cons] at hl
      change (if x ≤ y then y - x else x - y) + l1DistNat (xs ++ a2) (ys ++ b2) =
        ((if x ≤ y then y - x else x - y) + l1DistNat xs ys) + l1DistNat a2 b2
      rw [ih ys (by omega), Nat.add_assoc]

private theorem l1DistNat_eq_zero_iff (xs ys : List Nat) (hl : xs.length = ys.length) :
    l1DistNat xs ys = 0 ↔ xs = ys := by
  induction xs generalizing ys with
  | nil =>
    have hb : ys = [] := List.length_eq_zero.mp hl.symm
    subst hb; simp [l1DistNat]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.length_cons] at hl
      simp only [l1DistNat]
      have hih := ih ys (by omega)
      constructor
      · intro h0
        have hxy : x = y := by split at h0 <;> omega
        have hrest : xs = ys := hih.mp (by omega)
        subst hxy; subst hrest; rfl
      · intro heq
        injection heq with h1 h2
        subst h1; subst h2
        have : l1DistNat xs xs = 0 := hih.mpr rfl
        simp [this]

private theorem getElem_oneIndices_spec (u : List Bool) (p : Nat) (hp : p < (oneIndices u).length) :
    u[(oneIndices u)[p]]'(by
      have := oneIndices_mem_lt_length 0 u (oneIndices u)[p] (List.getElem_mem hp)
      omega) = true := by
  have hgen : ∀ (off : Nat) (w : List Bool) (p : Nat) (hp : p < (oneIndicesAux off w).length),
      w[(oneIndicesAux off w)[p] - off]'(by
        have hmem := List.getElem_mem hp
        have hge := (oneIndices_strictMono_aux off w).2 _ hmem
        have hlt := oneIndices_mem_lt_length off w _ hmem
        omega) = true := by
    intro off w
    induction w generalizing off with
    | nil => intro p hp; simp [oneIndicesAux] at hp
    | cons b rest ih =>
      intro p hp
      cases b with
      | false =>
        simp only [oneIndicesAux] at hp ⊢
        have hge := (oneIndices_strictMono_aux (off + 1) rest).2 _ (List.getElem_mem hp)
        have hsub : (oneIndicesAux (off + 1) rest)[p] - off =
            ((oneIndicesAux (off + 1) rest)[p] - (off + 1)) + 1 := by omega
        have := ih (off + 1) p hp
        simp only [hsub, List.getElem_cons_succ]
        exact this
      | true =>
        cases p with
        | zero =>
          simp only [oneIndicesAux, List.getElem_cons_zero, Nat.sub_self, List.getElem_cons_zero]
        | succ p' =>
          simp only [oneIndicesAux, List.length_cons] at hp
          simp only [oneIndicesAux, List.getElem_cons_succ]
          have hge := (oneIndices_strictMono_aux (off + 1) rest).2 _ (List.getElem_mem (by omega : p' < (oneIndicesAux (off + 1) rest).length))
          have hsub : (oneIndicesAux (off + 1) rest)[p'] - off =
              ((oneIndicesAux (off + 1) rest)[p'] - (off + 1)) + 1 := by omega
          simp only [hsub, List.getElem_cons_succ]
          exact ih (off + 1) p' (by omega)
  simpa [oneIndices] using hgen 0 u p hp

private theorem oneIndices_take_count_eq (u : List Bool) (p : Nat) (hp : p < (oneIndices u).length) :
    ones (u.take (oneIndices u)[p]) = p ∧
    (u.take (oneIndices u)[p]).length = (oneIndices u)[p] := by
  have hgen : ∀ (off : Nat) (w : List Bool) (p : Nat) (hp : p < (oneIndicesAux off w).length),
      ones (w.take ((oneIndicesAux off w)[p] - off)) = p ∧
      (w.take ((oneIndicesAux off w)[p] - off)).length = (oneIndicesAux off w)[p] - off := by
    intro off w
    induction w generalizing off with
    | nil => intro p hp; simp [oneIndicesAux] at hp
    | cons b rest ih =>
      intro p hp
      cases b with
      | false =>
        simp only [oneIndicesAux] at hp ⊢
        have hge := (oneIndices_strictMono_aux (off + 1) rest).2 _ (List.getElem_mem hp)
        have hsub : (oneIndicesAux (off + 1) rest)[p] - off =
            ((oneIndicesAux (off + 1) rest)[p] - (off + 1)) + 1 := by omega
        have hih := ih (off + 1) p hp
        rw [hsub, List.take_succ_cons, ones, List.length_cons]
        exact ⟨hih.1, by omega⟩
      | true =>
        cases p with
        | zero => simp [oneIndicesAux, ones]
        | succ p' =>
          simp only [oneIndicesAux, List.length_cons] at hp
          simp only [oneIndicesAux, List.getElem_cons_succ]
          have hge := (oneIndices_strictMono_aux (off + 1) rest).2 _ (List.getElem_mem (by omega : p' < (oneIndicesAux (off + 1) rest).length))
          have hsub : (oneIndicesAux (off + 1) rest)[p'] - off =
              ((oneIndicesAux (off + 1) rest)[p'] - (off + 1)) + 1 := by omega
          have hih := ih (off + 1) p' (by omega)
          rw [hsub, List.take_succ_cons, ones, List.length_cons]
          exact ⟨by omega, by omega⟩
  simpa [oneIndices] using hgen 0 u p hp

private theorem cyclicSwapSteps_of_l1Dist_step (d : Nat) (a b : List Bool)
    (hla : a.length = b.length) (hoa : ones a = ones b)
    (hda : l1DistNat (oneIndices a) (oneIndices b) = d + 1)
    (hex : ∃ m : Nat, m < (oneIndices a).length ∧ (oneIndices a)[m]! < (oneIndices b)[m]!) :
    ∃ a' : List Bool, CyclicAdjSwap a a' ∧ a'.length = b.length ∧ ones a' = ones b ∧
      l1DistNat (oneIndices a') (oneIndices b) = d := by
  let is := oneIndices a
  let js := oneIndices b
  have hlen_i : is.length = ones a := oneIndices_length a
  have hlen_j : js.length = ones b := oneIndices_length b
  have hlen_ij : is.length = js.length := by rw [hlen_i, hlen_j, hoa]
  have hstrict_i := pairwise_lt_getElem is (oneIndices_strictMono_aux 0 a).1
  have hstrict_j := pairwise_lt_getElem js (oneIndices_strictMono_aux 0 b).1
  have hlt_a : ∀ x (hx : x < is.length), is[x] < a.length := fun x hx => by
    simpa using oneIndices_mem_lt_length 0 a is[x] (List.getElem_mem hx)
  have hlt_b : ∀ x (hx : x < js.length), js[x] < b.length := fun x hx => by
    simpa using oneIndices_mem_lt_length 0 b js[x] (List.getElem_mem hx)
  let P : Nat → Bool := fun m => decide (is[m]! < js[m]!)
  have hnot_none : maxWhere P is.length ≠ none := by
    intro hnone
    rcases hex with ⟨m0, hm0, hlt0⟩
    have hf := (maxWhere_spec P is.length).2 hnone m0 hm0
    dsimp [P] at hf
    simp [hlt0] at hf
  cases hmw : maxWhere P is.length with
  | none => exact absurd hmw hnot_none
  | some m =>
    obtain ⟨hm_lt, hm_true, hm_max_b⟩ := (maxWhere_spec P is.length).1 m hmw
    have hm_ltj : is[m] < js[m]'(by omega) := by
      dsimp [P] at hm_true
      have := of_decide_eq_true hm_true
      rwa [getElem!_pos is m hm_lt, getElem!_pos js m (by omega)] at this
    have hm_max : ∀ m', m < m' → (hm'len : m' < is.length) → js[m']'(by omega) ≤ is[m']'hm'len := by
      intro m' hmm' hm'len
      have hf := hm_max_b m' hmm' hm'len
      dsimp [P] at hf
      rw [decide_eq_false_iff_not, getElem!_pos is m' hm'len, getElem!_pos js m' (by omega)] at hf
      omega
    have hpos1 : is[m] + 1 < a.length := by
      have := hlt_b m (by omega); omega
    have ha0 : a[is[m]]'(hlt_a m hm_lt) = true := getElem_oneIndices_spec a m hm_lt
    have ha1 : a[is[m] + 1]'hpos1 = false := by
      apply Classical.byContradiction
      intro hnt
      have htrue : a[is[m] + 1]'hpos1 = true := by cases ha : a[is[m] + 1]'hpos1 <;> simp_all
      have hmem_one : ∀ (off : Nat) (w : List Bool) (k : Nat) (hk : k < w.length),
          w[k] = true → (off + k) ∈ oneIndicesAux off w := by
        intro off w
        induction w generalizing off with
        | nil => intro k hk; simp at hk
        | cons c rest ihw =>
          intro k hk hw
          cases c with
          | false =>
            cases k with
            | zero => simp at hw
            | succ k' =>
              simp only [oneIndicesAux]
              have := ihw (off + 1) k' (by simp at hk; omega) hw
              rwa [Nat.add_assoc, Nat.add_comm 1 k'] at this
          | true =>
            cases k with
            | zero => simp [oneIndicesAux]
            | succ k' =>
              simp only [oneIndicesAux, List.mem_cons]
              right
              have := ihw (off + 1) k' (by simp at hk; omega) hw
              rwa [Nat.add_assoc, Nat.add_comm 1 k'] at this
      have hmem_is : is[m] + 1 ∈ is := by
        simpa [is, oneIndices] using hmem_one 0 a (is[m] + 1) hpos1 htrue
      rcases List.mem_iff_getElem.mp hmem_is with ⟨m', hm'len, hm'eq⟩
      have hm_lt_m' : m < m' := by
        apply Classical.byContradiction
        intro hle
        rcases (by omega : m' = m ∨ m' < m) with rfl | hm'lt
        · omega
        · have := hstrict_i m' m hm'lt hm_lt; omega
      by_cases hsucc : m + 1 < is.length
      · have hge_next : is[m] + 1 < is[m + 1] := by
          have hle1 := hm_max (m + 1) (Nat.lt_succ_self m) hsucc
          have hlt1 := hstrict_j m (m + 1) (Nat.lt_succ_self m) (by omega)
          omega
        have hle_m' : is[m + 1] ≤ is[m'] := by
          rcases (by omega : m + 1 = m' ∨ m + 1 < m') with heq | hlt
          · subst heq; exact Nat.le_refl _
          · exact Nat.le_of_lt (hstrict_i (m + 1) m' hlt hm'len)
        omega
      · have : m' ≤ m := by omega
        omega
    obtain ⟨d1, d2, hd1_len, ha_eq⟩ := swap_interior_10_step a is[m] hpos1 ha0 ha1
    let a' := d1 ++ [false, true] ++ d2
    have hswap : CyclicAdjSwap a a' := by rw [ha_eq]; exact CyclicAdjSwap.interior_10 d1 d2
    have hlen' : a'.length = b.length := hswap.length_eq.symm.trans hla
    have ho' : ones a' = ones b := hswap.ones_eq.symm.trans hoa
    have hsw := oneIndices_swap_10 d1 d2
    rw [← ha_eq] at hsw
    have htake := oneIndices_take_count_eq a m hm_lt
    have hd1_ones : ones d1 = m := by
      have htake_d1 : d1 = a.take is[m] := by
        rw [ha_eq, List.append_assoc, ← hd1_len,
            List.take_append_of_le_length (Nat.le_refl d1.length), List.take_length]
      rw [htake_d1]; exact htake.1
    have hd1_len_lt : (oneIndices d1).length = m := by rw [oneIndices_length, hd1_ones]
    have hdist_eq : l1DistNat is js = l1DistNat (oneIndices a') js + 1 := by
      have hjs_take_len : (js.take m).length = m := by
        rw [List.length_take]; exact Nat.min_eq_left (by omega)
      let jm : Nat := js[m]'(by omega)
      have hjs_split : js = js.take m ++ [jm] ++ js.drop (m + 1) := by
        have h1 : js = js.take m ++ js.drop m := (List.take_append_drop m js).symm
        have h2 : js.drop m = jm :: js.drop (m + 1) := by
          have hdrop : ∀ (xs : List Nat) (i : Nat) (hi : i < xs.length),
              xs.drop i = xs[i] :: xs.drop (i + 1) := by
            intro xs
            induction xs with
            | nil => intro i hi; simp at hi
            | cons x rest ihx =>
              intro i hi
              cases i with
              | zero => simp [List.drop_zero]
              | succ i' =>
                simp only [List.length_cons] at hi
                simp only [List.drop_succ_cons]
                exact ihx i' (by omega)
          exact hdrop js m (by omega)
        exact h1.trans (by rw [h2]; simp [List.append_assoc])
      rw [oneIndicesAux_eq_map_t2 (d1.length + 2) d2] at hsw
      have his_split : is = oneIndices d1 ++ [d1.length] ++ (oneIndices d2).map (· + (d1.length + 2)) := hsw.1
      have ha'_split : oneIndices a' = oneIndices d1 ++ [d1.length + 1] ++ (oneIndices d2).map (· + (d1.length + 2)) := hsw.2
      have h_l1_mid : ∀ (a1 b1 : List Nat) (x y : Nat) (a2 b2 : List Nat),
          a1.length = b1.length →
          l1DistNat (a1 ++ [x] ++ a2) (b1 ++ [y] ++ b2) =
            l1DistNat a1 b1 + (if x ≤ y then y - x else x - y) + l1DistNat a2 b2 := by
        intro a1 b1 x y a2 b2 hl
        rw [List.append_assoc a1 [x] a2, List.append_assoc b1 [y] b2,
            l1DistNat_append a1 ([x] ++ a2) b1 ([y] ++ b2) hl,
            l1DistNat_append [x] a2 [y] b2 rfl]
        simp only [l1DistNat, Nat.add_zero, Nat.add_assoc]
      have h_l1_lhs : l1DistNat is js =
          l1DistNat (oneIndices d1) (js.take m) +
          (if d1.length ≤ jm then jm - d1.length else d1.length - jm) +
          l1DistNat ((oneIndices d2).map (· + (d1.length + 2))) (js.drop (m + 1)) := by
        conv => lhs; rw [his_split, hjs_split]
        exact h_l1_mid _ _ _ _ _ _ (by rw [hd1_len_lt, hjs_take_len])
      have h_l1_rhs : l1DistNat (oneIndices a') js =
          l1DistNat (oneIndices d1) (js.take m) +
          (if d1.length + 1 ≤ jm then jm - (d1.length + 1) else (d1.length + 1) - jm) +
          l1DistNat ((oneIndices d2).map (· + (d1.length + 2))) (js.drop (m + 1)) := by
        conv => lhs; rw [ha'_split, hjs_split]
        exact h_l1_mid _ _ _ _ _ _ (by rw [hd1_len_lt, hjs_take_len])
      have h_step_le : d1.length + 1 ≤ jm := by
        have hlt_orig : is[m] < jm := hm_ltj
        rw [← hd1_len] at hlt_orig
        omega
      have ha1 : d1.length ≤ jm := by omega
      have h_abs : (if d1.length ≤ jm then jm - d1.length else d1.length - jm) =
          (if d1.length + 1 ≤ jm then jm - (d1.length + 1) else (d1.length + 1) - jm) + 1 := by
        rw [if_pos ha1, if_pos h_step_le]; omega
      rw [h_l1_lhs, h_l1_rhs, h_abs]; omega
    have hd' : l1DistNat (oneIndices a') js = d := by
      change l1DistNat is js = d + 1 at hda
      omega
    exact ⟨a', hswap, hlen', ho', hd'⟩

private theorem cyclicSwapSteps_of_l1Dist_directed :
    ∀ (d : Nat) (u v : List Bool),
      u.length = v.length → ones u = ones v →
      l1DistNat (oneIndices u) (oneIndices v) = d →
      CyclicSwapSteps d u v := by
  intro d
  induction d with
  | zero =>
    intro u v hl ho hd0
    have hlen : (oneIndices u).length = (oneIndices v).length := by
      rw [oneIndices_length, oneIndices_length, ho]
    have hieq := (l1DistNat_eq_zero_iff (oneIndices u) (oneIndices v) hlen).mp hd0
    have huv := eq_of_oneIndices_eq u v hl hieq
    subst huv
    exact CyclicSwapSteps.refl u
  | succ d ih =>
    intro u v hl ho hd
    let is := oneIndices u
    let js := oneIndices v
    have hlen_ij : is.length = js.length := by rw [oneIndices_length, oneIndices_length, ho]
    by_cases hex : ∃ m : Nat, m < is.length ∧ is[m]! < js[m]!
    · obtain ⟨u', hswap, hlen', ho', hd'⟩ := cyclicSwapSteps_of_l1Dist_step d u v hl ho hd hex
      exact CyclicSwapSteps.step hswap (ih u' v hlen' ho' hd')
    · have hex_rev : ∃ m : Nat, m < js.length ∧ js[m]! < is[m]! := by
        apply Classical.byContradiction
        intro hnone
        have hieq : is = js := by
          apply List.ext_getElem hlen_ij
          intro m hm1 hm2
          have h1 : ¬ is[m]! < js[m]! := fun h => hex ⟨m, hm1, h⟩
          have h2 : ¬ js[m]! < is[m]! := fun h => hnone ⟨m, hm2, h⟩
          rw [getElem!_pos is m hm1, getElem!_pos js m hm2] at h1 h2
          omega
        have h0 := (l1DistNat_eq_zero_iff is js hlen_ij).mpr hieq
        change l1DistNat is js = d + 1 at hd
        omega
      obtain ⟨v', hswap, hlen', ho', hd'⟩ :=
        cyclicSwapSteps_of_l1Dist_step d v u hl.symm ho.symm (by rw [l1DistNat_symm]; exact hd) hex_rev
      exact (CyclicSwapSteps.step hswap (ih v' u hlen' ho' hd')).symm

theorem deltaCyc_le_imp_inSwapNeighborhood (k N r : Nat) (d : List Bool)
    (hN : 1 ≤ N) (_hr : 1 ≤ r) (hrN : r < N)
    (hd_len : d.length = N) (hd_ones : ones d = r)
    (hle : deltaCyc N r d ≤ k) : InSwapNeighborhood k N r d := by
  dsimp only [deltaCyc] at hle
  let ds := dStar N r
  let rotsD := (List.range N).map fun s1 => oneIndices (rotL s1 d)
  let rotsS := (List.range N).map fun s2 => oneIndices (rotL s2 ds)
  let f := fun acc is1 => rotsS.foldl (fun acc2 is2 => Nat.min acc2 (l1DistNat is1 is2)) acc
  have hmem_ex : ∃ is1 ∈ rotsD, ∃ is2 ∈ rotsS,
      l1DistNat is1 is2 ≤ rotsD.foldl f (N * r) := by
    have hmem_fold : ∀ (xs : List (List Nat)) (init : Nat),
        xs ≠ [] →
        (∃ is1 ∈ xs, ∃ is2 ∈ rotsS, l1DistNat is1 is2 ≤ xs.foldl f init) ∨
        xs.foldl f init = init := by
      intro xs init hne
      induction xs generalizing init with
      | nil => exact absurd rfl hne
      | cons a rest ih =>
        simp only [List.foldl_cons]
        have hinner : ∀ (ys : List (List Nat)) (acc0 : Nat),
            (∃ y ∈ ys, l1DistNat a y ≤ ys.foldl (fun a2 y2 => Nat.min a2 (l1DistNat a y2)) acc0) ∨
            ys.foldl (fun a2 y2 => Nat.min a2 (l1DistNat a y2)) acc0 = acc0 := by
          intro ys acc0
          induction ys generalizing acc0 with
          | nil => right; rfl
          | cons y ys ihy =>
            simp only [List.foldl_cons]
            rcases ihy (Nat.min acc0 (l1DistNat a y)) with ⟨y', hy', hle'⟩ | h0
            · left; exact ⟨y', List.mem_cons_of_mem _ hy', hle'⟩
            · by_cases hmin_c : acc0 ≤ l1DistNat a y
              · right; rw [h0]; exact if_pos hmin_c
              · left; exact ⟨y, List.mem_cons_self _ _, by
                  rw [h0, show Nat.min acc0 (l1DistNat a y) = l1DistNat a y from if_neg hmin_c]
                  exact Nat.le_refl _⟩
        cases rest with
        | nil =>
          rcases hinner rotsS init with ⟨y, hy, hle'⟩ | h0
          · left; exact ⟨a, List.mem_cons_self _ _, y, hy, hle'⟩
          · right; exact h0
        | cons b bs =>
          rcases ih (f init a) (by simp) with ⟨x1, hx1, x2, hx2, hlex⟩ | hrest0
          · left; exact ⟨x1, List.mem_cons_of_mem _ hx1, x2, hx2, hlex⟩
          · rcases hinner rotsS init with ⟨y, hy, hle'⟩ | h0
            · left; refine ⟨a, List.mem_cons_self _ _, y, hy, ?_⟩
              rw [hrest0]; exact hle'
            · right
              change f init a = init at h0
              rw [h0] at hrest0 ⊢
              exact hrest0
    have hrotsD_ne : rotsD ≠ [] := by
      intro h0
      have : rotsD.length = 0 := by rw [h0]; rfl
      simp [rotsD] at this
      omega
    rcases hmem_fold rotsD (N * r) hrotsD_ne with hok | hinit
    · exact hok
    · have h0_in_D : oneIndices (rotL 0 d) ∈ rotsD :=
        List.mem_map.mpr ⟨0, List.mem_range.mpr hN, rfl⟩
      have h0_in_S : oneIndices (rotL 0 ds) ∈ rotsS :=
        List.mem_map.mpr ⟨0, List.mem_range.mpr hN, rfl⟩
      refine ⟨oneIndices (rotL 0 d), h0_in_D, oneIndices (rotL 0 ds), h0_in_S, ?_⟩
      rw [hinit]
      have hbound : ∀ (xs ys : List Nat) (r0 : Nat), xs.length = r0 → ys.length = r0 →
          (∀ x ∈ xs, x < N) → (∀ y ∈ ys, y < N) → l1DistNat xs ys ≤ N * r0 := by
        intro xs
        induction xs with
        | nil =>
          intro ys r0 hxl _ _ _
          simp only [List.length_nil] at hxl
          subst hxl; simp [l1DistNat]
        | cons x xs' ihx =>
          intro ys r0 hxl hyl hbx hby
          cases ys with
          | nil => simp only [List.length_cons, List.length_nil] at hxl hyl; omega
          | cons y ys' =>
            cases r0 with
            | zero => simp at hxl
            | succ r'' =>
              simp only [List.length_cons] at hxl hyl
              have hxN := hbx x (List.mem_cons_self _ _)
              have hyN := hby y (List.mem_cons_self _ _)
              have hrec := ihx ys' r'' (by omega) (by omega)
                (fun z hz => hbx z (List.mem_cons_of_mem _ hz))
                (fun z hz => hby z (List.mem_cons_of_mem _ hz))
              simp only [l1DistNat]
              have hmul : N * (r'' + 1) = N + N * r'' := by
                rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
              rw [hmul]
              by_cases hxy : x ≤ y <;> simp [hxy] <;> omega
      refine hbound _ _ r (by rw [oneIndices_length, ones_rotL, hd_ones])
        (by rw [oneIndices_length, ones_rotL, dStar_ones N r hN (by omega)]) ?_ ?_
      · intro x hx
        have := oneIndices_mem_lt_length 0 (rotL 0 d) x hx
        rwa [Nat.zero_add, rotL_length, hd_len] at this
      · intro y hy
        have := oneIndices_mem_lt_length 0 (rotL 0 ds) y hy
        rwa [Nat.zero_add, rotL_length, dStar_length] at this
  obtain ⟨is1, his1, is2, his2, hdist⟩ := hmem_ex
  rcases List.mem_map.mp his1 with ⟨s1, hs1_lt, rfl⟩
  rcases List.mem_map.mp his2 with ⟨s2, hs2_lt, rfl⟩
  let k' := l1DistNat (oneIndices (rotL s2 ds)) (oneIndices (rotL s1 d))
  have hk'_le : k' ≤ k := by
    dsimp [k']; rw [l1DistNat_symm]; exact Nat.le_trans hdist hle
  have hsteps : CyclicSwapSteps k' (rotL s2 ds) (rotL s1 d) := by
    apply cyclicSwapSteps_of_l1Dist_directed k' (rotL s2 ds) (rotL s1 d)
    · rw [rotL_length, rotL_length, dStar_length, hd_len]
    · rw [ones_rotL, ones_rotL, dStar_ones N r hN (by omega), hd_ones]
    · rfl
  obtain ⟨s1_inv, _, hs1_inv⟩ := rotL_inv_t2 d s1 (by omega)
  have hsteps_rot := hsteps.rotL s1_inv
  rw [hs1_inv, rotL_add, ← rotL_mod (s2 + s1_inv) ds, dStar_length] at hsteps_rot
  exact ⟨(s2 + s1_inv) % N, Nat.mod_lt _ hN, k', hk'_le, hsteps_rot⟩

/-- **Proposition 1.2 (`prop1_2_swap_identities`, Tier 1, `(d)`)**:
    Exact `k = 1, 2` interior, wraparound, and overlapping swap identities on `wordC`. -/
theorem prop1_2_swap_identities (d1 d2 w : List Bool) (N r : Nat)
    (_hr : 1 ≤ r) (_hrN : r < N) (hw_len : w.length + 2 = N) (hw_ones : ones w + 1 = r) :
    (wordC (d1 ++ [false, true] ++ d2) =
      wordC (d1 ++ [true, false] ++ d2) + 2 ^ d1.length * 3 ^ ones d2) ∧
    (wordC ([false] ++ w ++ [true]) + 3 ^ r =
      3 * wordC ([true] ++ w ++ [false]) + 2 ^ (N - 1)) ∧
    (2 ≤ N → wordC (w ++ [true, false]) + 2 ^ (N - 2) = wordC (w ++ [false, true])) ∧
    (wordC (d1 ++ [false, false, true] ++ d2) =
      wordC (d1 ++ [true, false, false] ++ d2) + 2 ^ d1.length * 3 ^ (ones d2 + 1)) ∧
    (wordC (d1 ++ [false, true, true] ++ d2) =
      wordC (d1 ++ [true, true, false] ++ d2) + 5 * 2 ^ d1.length * 3 ^ ones d2) := by
  refine ⟨wordC_swap d1 d2, ?_, ?_, ?_, ?_⟩
  · have hwrap := wordC_wrap_swap w
    have h1 : wordC ([true] ++ w ++ [false]) = 3 ^ (ones w) + 2 * wordC w := by
      have hcons : [true] ++ w ++ [false] = true :: (w ++ [false]) := by simp
      rw [hcons, wordC_cons_true, ones_append, wordC_snoc_false]
      simp [ones]
    have hr1 : 3 ^ r = 3 * 3 ^ ones w := by
      rw [← hw_ones, Nat.pow_succ, Nat.mul_comm]
    have hN1 : N - 1 = w.length + 1 := by omega
    rw [hN1, h1, hr1]
    omega
  · intro _
    have hsw := wordC_swap w []
    simp only [List.append_nil, ones, Nat.pow_zero, Nat.mul_one] at hsw
    have hN2eq : N - 2 = w.length := by omega
    rw [hN2eq, hsw]
  · have h001 : wordC [false, false, true] = 4 := by decide
    have h100 : wordC [true, false, false] = 1 := by decide
    have h1_001 : ones [false, false, true] = 1 := by decide
    have h1_100 : ones [true, false, false] = 1 := by decide
    have hlen1 : [false, false, true].length = 3 := rfl
    have hlen2 : [true, false, false].length = 3 := rfl
    rw [List.append_assoc d1 [false, false, true] d2,
        List.append_assoc d1 [true, false, false] d2,
        wordC_append d1 ([false, false, true] ++ d2),
        wordC_append d1 ([true, false, false] ++ d2),
        wordC_append [false, false, true] d2,
        wordC_append [true, false, false] d2,
        h001, h100, hlen1, hlen2, ones_append, ones_append, h1_001, h1_100]
    have hp1 : 3 ^ (1 + ones d2) = 3 * 3 ^ ones d2 := by
      rw [Nat.pow_add, Nat.pow_one]
    have hp2 : 3 ^ (ones d2 + 1) = 3 * 3 ^ ones d2 := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hp1, hp2]
    calc 3 * 3 ^ ones d2 * wordC d1 + 2 ^ d1.length * (3 ^ ones d2 * 4 + 2 ^ 3 * wordC d2)
        = 3 * 3 ^ ones d2 * wordC d1 +
            (2 ^ d1.length * (3 ^ ones d2 * 1 + 2 ^ 3 * wordC d2) +
              2 ^ d1.length * (3 * 3 ^ ones d2)) := by
          congr 1; rw [← Nat.mul_add]; congr 1; omega
      _ = 3 * 3 ^ ones d2 * wordC d1 + 2 ^ d1.length * (3 ^ ones d2 * 1 + 2 ^ 3 * wordC d2) +
            2 ^ d1.length * (3 * 3 ^ ones d2) := (Nat.add_assoc _ _ _).symm
  · have h011 : wordC [false, true, true] = 10 := by decide
    have h110 : wordC [true, true, false] = 5 := by decide
    have h1_011 : ones [false, true, true] = 2 := by decide
    have h1_110 : ones [true, true, false] = 2 := by decide
    have hlen1 : [false, true, true].length = 3 := rfl
    have hlen2 : [true, true, false].length = 3 := rfl
    rw [List.append_assoc d1 [false, true, true] d2,
        List.append_assoc d1 [true, true, false] d2,
        wordC_append d1 ([false, true, true] ++ d2),
        wordC_append d1 ([true, true, false] ++ d2),
        wordC_append [false, true, true] d2,
        wordC_append [true, true, false] d2,
        h011, h110, hlen1, hlen2, ones_append, ones_append, h1_011, h1_110]
    have hre : 2 ^ d1.length * (3 ^ ones d2 * 10 + 2 ^ 3 * wordC d2) =
        2 ^ d1.length * (3 ^ ones d2 * 5 + 2 ^ 3 * wordC d2) +
          5 * 2 ^ d1.length * 3 ^ ones d2 := by
      have h1 : 5 * 2 ^ d1.length * 3 ^ ones d2 = 2 ^ d1.length * (3 ^ ones d2 * 5) := by ac_rfl
      rw [h1, ← Nat.mul_add]
      congr 1
      omega
    rw [hre, ← Nat.add_assoc]

/-- **Proposition 2.1 (`prop2_1_universal_ge_2r_exclusion`, Tier 1, `(d)`)**:
    Universal 3-line exclusion of ALL nontrivial positive-integer cycles (`xmin ≥ 2`)
    with `N ≥ 2 * r` across **all** parity words `d ∈ D_{N,r}` (every swap radius `k ≥ 0`). -/
theorem prop2_1_universal_ge_2r_exclusion (N r xmin : Nat) (hr : 1 ≤ r) (hrN : r < N)
    (hle2r : 2 * r ≤ N) (h3lt2 : 3 ^ r < 2 ^ N) (hxmin : 2 ≤ xmin)
    (d : List Bool) (hd_len : d.length = N) (hd_ones : ones d = r)
    (hle : (2 ^ N - 3 ^ r) * xmin ≤ wordCMin d) : False := by
  have hpow := pow2_mul_Cmin_pow_le N r hr hrN h3lt2 d hd_len hd_ones
  let C := wordCMin d
  let D := 2 ^ N - 3 ^ r
  have hD_pos : 1 ≤ D := by dsimp [D]; omega
  have h2D_le_C : 2 * D ≤ C := by
    calc 2 * D = D * 2 := Nat.mul_comm 2 D
      _ ≤ D * xmin := Nat.mul_le_mul_left D hxmin
      _ ≤ C := hle
  have hC_pos : 1 ≤ C := by omega
  have hstep1 : 2 * (3 * C + D) ≤ 7 * C := by omega
  have hpow_le : (2 * (3 * C + D)) ^ r ≤ (7 * C) ^ r := Nat.pow_le_pow_left hstep1 r
  rw [Nat.mul_pow, Nat.mul_pow] at hpow_le
  have hmul : 2 ^ r * (2 ^ N * C ^ r) ≤ 2 ^ r * (3 * C + D) ^ r := Nat.mul_le_mul_left _ hpow
  have h78 : 7 ^ r < 8 ^ r := by
    have hgen : ∀ n, 1 ≤ n → 7 ^ n < 8 ^ n := by
      intro n hn
      induction n with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => decide
        | succ m' =>
          have ihm := ih (by omega)
          rw [Nat.pow_succ 7, Nat.pow_succ 8]
          calc 7 ^ (m' + 1) * 7 < 8 ^ (m' + 1) * 7 := Nat.mul_lt_mul_of_pos_right ihm (by decide)
            _ ≤ 8 ^ (m' + 1) * 8 := Nat.mul_le_mul_left _ (by decide)
    exact hgen r hr
  have h8 : 8 ^ r = 2 ^ (3 * r) := by
    rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_mul]
  have h2Nr : 2 ^ r * 2 ^ N = 2 ^ (r + N) := (Nat.pow_add 2 r N).symm
  have hCr_pos : 0 < C ^ r := Nat.pow_pos hC_pos
  have hlt_C : 2 ^ (r + N) * C ^ r < 2 ^ (3 * r) * C ^ r := by
    calc 2 ^ (r + N) * C ^ r = 2 ^ r * (2 ^ N * C ^ r) := by rw [← h2Nr, Nat.mul_assoc]
      _ ≤ 2 ^ r * (3 * C + D) ^ r := hmul
      _ ≤ 7 ^ r * C ^ r := hpow_le
      _ < 8 ^ r * C ^ r := Nat.mul_lt_mul_of_pos_right h78 hCr_pos
      _ = 2 ^ (3 * r) * C ^ r := by rw [h8]
  have hlt_pow : 2 ^ (r + N) < 2 ^ (3 * r) := Nat.lt_of_mul_lt_mul_right hlt_C
  have h3r_le : 2 ^ (3 * r) ≤ 2 ^ (r + N) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Corollary of `Prop 2.1` directly on any cycle `iterT N x0 = x0` with `2 * r ≤ N`. -/
theorem cycle_ge_2r_exclusion (N r x0 : Nat) (hr : 1 ≤ r) (hrN : r < N) (hle2r : 2 * r ≤ N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hmin : ∀ j < N, 2 ≤ iterT j x0) : False := by
  have h3lt2 : 3 ^ r < 2 ^ N := by rw [← hodd]; exact cycle_growth_bound hcyc (by omega)
  have hlen_pos : 0 < (parityWord N x0).length := by rw [parityWord_length]; omega
  obtain ⟨j, hj_lt, hj_eq⟩ := exists_rotL_eq_wordCMin (parityWord N x0) hlen_pos
  rw [parityWord_length] at hj_lt
  have hrot := (cycle_rotL_trajectory x0 N j (by omega) hcyc).2
  rw [hodd, hj_eq] at hrot
  have hle : (2 ^ N - 3 ^ r) * 2 ≤ wordCMin (parityWord N x0) := by
    rw [← hrot]
    exact Nat.mul_le_mul_left _ (hmin j hj_lt)
  exact prop2_1_universal_ge_2r_exclusion N r 2 hr hrN hle2r h3lt2 (Nat.le_refl 2)
    (parityWord N x0) (parityWord_length N x0) (ones_parityWord N x0 ▸ hodd) hle

private theorem cyclicAdjSwap_window_diff_list (u v : List Bool) (L : Nat)
    (hswap : CyclicAdjSwap u v) (hL : 1 ≤ L) (hLN : L ≤ u.length) :
    ∃ bad : List Nat, bad.length ≤ L + 1 ∧
      ∀ s : Nat, s < u.length → s ∉ bad → cyclicWindow v L s = cyclicWindow u L s := by
  let N := u.length
  have hN : 1 ≤ N := by omega
  have hv_len : v.length = N := hswap.length_eq.symm
  have hfrom_pos : ∀ p : Nat, p < N →
      (∀ j : Nat, (hj : j < N) → j ≠ p → j ≠ (p + 1) % N →
        v[j]'(by omega) = u[j]'hj) →
      ∃ bad : List Nat, bad.length ≤ L + 1 ∧
        ∀ s : Nat, s < N → s ∉ bad → cyclicWindow v L s = cyclicWindow u L s := by
    intro p hp hagree
    let bad := (List.range (L + 1)).map (fun j => (p + 1 + N - j) % N)
    refine ⟨bad, by simp [bad], ?_⟩
    intro s hs hs_not
    apply List.ext_getElem
    · simp [cyclicWindow, List.length_take, rotL_length, hv_len]
    · intro t ht1 ht2
      have htL : t < L := by
        simp only [cyclicWindow, List.length_take, rotL_length, hv_len] at ht1
        omega
      have htN : t < N := by omega
      simp only [cyclicWindow, List.getElem_take]
      rw [rotL_getElem s v t (by rw [rotL_length, hv_len]; exact htN),
          rotL_getElem s u t (by rw [rotL_length]; exact htN)]
      simp only [hv_len]
      have hidx_lt : (s + t) % N < N := Nat.mod_lt _ hN
      refine hagree ((s + t) % N) hidx_lt ?_ ?_
      · intro hst_eq
        apply hs_not
        simp only [bad, List.mem_map, List.mem_range]
        refine ⟨t + 1, by omega, ?_⟩
        have hst_mod : (s + t) % N = p % N := by rw [hst_eq, Nat.mod_eq_of_lt hp]
        have hsum : (s + t + (N - t)) % N = s := by
          have : s + t + (N - t) = s + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hs]
        have heq1 : (p + 1 + N - (t + 1)) % N = (p + (N - t)) % N := by
          congr 1; omega
        rw [heq1, Nat.add_mod, ← hst_mod, ← Nat.add_mod, hsum]
      · intro hst_eq
        apply hs_not
        simp only [bad, List.mem_map, List.mem_range]
        refine ⟨t, by omega, ?_⟩
        have hsum : (s + t + (N - t)) % N = s := by
          have : s + t + (N - t) = s + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hs]
        have h1 : p + 1 + N - t = (p + 1) + (N - t) := by omega
        rw [h1, Nat.add_mod (p + 1) (N - t) N, ← hst_eq, ← Nat.add_mod (s + t) (N - t) N, hsum]
  cases hswap with
  | interior_10 d1 d2 =>
    refine hfrom_pos d1.length (by simp [N, List.length_append]; omega) ?_
    intro j hj hjp hjp1
    have hjp1' : j ≠ d1.length + 1 := by
      have hlt : d1.length + 1 < N := by simp [N, List.length_append]; omega
      rwa [Nat.mod_eq_of_lt hlt] at hjp1
    by_cases h1 : j < d1.length
    · have hlt_a : d1.length ≤ (d1 ++ [false, true] ++ d2).length := by simp [List.length_append]
      rw [← getElem!_pos _ j (by omega), ← getElem!_pos _ j (by omega),
          List.append_assoc d1 [false, true] d2, List.append_assoc d1 [true, false] d2,
          getElem!_pos _ j (by simp [List.length_append]; omega),
          getElem!_pos _ j (by simp [List.length_append]; omega),
          List.getElem_append_left h1, List.getElem_append_left h1]
    · have hj_ge : d1.length + 2 ≤ j := by omega
      have hlen1 : d1.length ≤ j := by omega
      have hlen2 : [false, true].length ≤ j - d1.length := by simp; omega
      have hlen3 : [true, false].length ≤ j - d1.length := by simp; omega
      simp only [List.append_assoc]
      rw [List.getElem_append_right hlen1, List.getElem_append_right hlen1,
          List.getElem_append_right hlen2, List.getElem_append_right hlen3]
      rfl
  | interior_01 d1 d2 =>
    refine hfrom_pos d1.length (by simp [N, List.length_append]; omega) ?_
    intro j hj hjp hjp1
    have hjp1' : j ≠ d1.length + 1 := by
      have hlt : d1.length + 1 < N := by simp [N, List.length_append]; omega
      rwa [Nat.mod_eq_of_lt hlt] at hjp1
    by_cases h1 : j < d1.length
    · simp only [List.append_assoc]
      rw [List.getElem_append_left h1, List.getElem_append_left h1]
    · have hj_ge : d1.length + 2 ≤ j := by omega
      have hlen1 : d1.length ≤ j := by omega
      have hlen2 : [true, false].length ≤ j - d1.length := by simp; omega
      have hlen3 : [false, true].length ≤ j - d1.length := by simp; omega
      simp only [List.append_assoc]
      rw [List.getElem_append_right hlen1, List.getElem_append_right hlen1,
          List.getElem_append_right hlen2, List.getElem_append_right hlen3]
      rfl
  | wrap_10 w =>
    have hN_eq : N = w.length + 2 := by simp [N, List.length_append]
    refine hfrom_pos (w.length + 1) (by omega) ?_
    intro j hj hjp hjp1
    have hmod0 : (w.length + 1 + 1) % N = 0 := by rw [hN_eq, Nat.mod_self]
    rw [hmod0] at hjp1
    have hj_pos : 1 ≤ j := by omega
    have hj_lt : j < w.length + 1 := by omega
    have hl1 : j < ([false] ++ w).length := by simp; omega
    have hl2 : j < ([true] ++ w).length := by simp; omega
    have hl3 : ([false] : List Bool).length ≤ j := by simp; omega
    have hl4 : ([true] : List Bool).length ≤ j := by simp; omega
    rw [List.getElem_append_left hl1, List.getElem_append_left hl2,
        List.getElem_append_right hl3, List.getElem_append_right hl4]
    rfl
  | wrap_01 w =>
    have hN_eq : N = w.length + 2 := by simp [N, List.length_append]
    refine hfrom_pos (w.length + 1) (by omega) ?_
    intro j hj hjp hjp1
    have hmod0 : (w.length + 1 + 1) % N = 0 := by rw [hN_eq, Nat.mod_self]
    rw [hmod0] at hjp1
    have hj_pos : 1 ≤ j := by omega
    have hj_lt : j < w.length + 1 := by omega
    have hl1 : j < ([true] ++ w).length := by simp; omega
    have hl2 : j < ([false] ++ w).length := by simp; omega
    have hl3 : ([true] : List Bool).length ≤ j := by simp; omega
    have hl4 : ([false] : List Bool).length ≤ j := by simp; omega
    rw [List.getElem_append_left hl1, List.getElem_append_left hl2,
        List.getElem_append_right hl3, List.getElem_append_right hl4]
    rfl

theorem cyclicSwapSteps_window_complexity {k N r L s : Nat} {d : List Bool}
    (hr : 1 ≤ r) (hrN : r < N) (hL : 1 ≤ L) (hLN : L ≤ N)
    (hs : s < N) (hsteps : CyclicSwapSteps k (rotL s (dStar N r)) d) :
    ∃ ws : List (List Bool), ws.length ≤ (k + 1) * (L + 1) ∧
      ∀ t : Nat, t < N → cyclicWindow d L t ∈ ws := by
  let _ := hs
  have hstep_gen : ∀ (k0 : Nat) (u0 : List Bool),
      (∃ ws0 : List (List Bool), ws0.length ≤ k0 * (L + 1) + (L + 1) ∧
        ∀ t : Nat, t < N → cyclicWindow u0 L t ∈ ws0) →
      u0.length = N →
      ∀ (d1 : List Bool) (k1 : Nat), CyclicSwapSteps k1 u0 d1 →
        ∃ ws : List (List Bool), ws.length ≤ (k0 + k1 + 1) * (L + 1) ∧
          ∀ t : Nat, t < N → cyclicWindow d1 L t ∈ ws := by
    intro k0 u0 hbase hu0 d1 k1 hst
    induction hst generalizing k0 with
    | refl _ =>
      refine ⟨hbase.choose, ?_, hbase.choose_spec.2⟩
      have := hbase.choose_spec.1
      have : (k0 + 0 + 1) * (L + 1) = k0 * (L + 1) + (L + 1) := by
        rw [Nat.add_zero, Nat.add_mul, Nat.one_mul]
      omega
    | @step k1' a b c hab hbc ih =>
      obtain ⟨ws_a, hws_len, hws_mem⟩ := hbase
      obtain ⟨bad, hbad_len, hbad_spec⟩ := cyclicAdjSwap_window_diff_list a b L hab hL (by omega)
      let ws_b := ws_a ++ bad.map (cyclicWindow b L)
      have hws_b_len : ws_b.length ≤ (k0 + 1) * (L + 1) + (L + 1) := by
        simp only [ws_b, List.length_append, List.length_map]
        have h1 : (k0 + 1) * (L + 1) + (L + 1) = k0 * (L + 1) + (L + 1) + (L + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      have hws_b_mem : ∀ t : Nat, t < N → cyclicWindow b L t ∈ ws_b := by
        intro t ht
        by_cases htin : t ∈ bad
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨t, htin, rfl⟩)
        · have heq := hbad_spec t (by omega) htin
          rw [heq]
          exact List.mem_append_left _ (hws_mem t ht)
      have hb_len : b.length = N := hab.length_eq.symm.trans hu0
      obtain ⟨ws_c, hwc_len, hwc_mem⟩ := ih (k0 + 1) ⟨ws_b, hws_b_len, hws_b_mem⟩ hb_len
      refine ⟨ws_c, ?_, hwc_mem⟩
      have : k0 + 1 + k1' + 1 = k0 + (k1' + 1) + 1 := by omega
      rwa [this] at hwc_len
  obtain ⟨ws0, hws0_len, hws0_cov⟩ := (christoffel_factor_complexity_le_succ N r L hr hrN hL hLN).1
  have hbase : ∃ ws0' : List (List Bool), ws0'.length ≤ 0 * (L + 1) + (L + 1) ∧
      ∀ t : Nat, t < N → cyclicWindow (rotL s (dStar N r)) L t ∈ ws0' := by
    refine ⟨ws0, by simpa using hws0_len, fun t _ => ?_⟩
    have hrot_win : cyclicWindow (rotL s (dStar N r)) L t = cyclicWindow (dStar N r) L (s + t) := by
      unfold cyclicWindow
      rw [rotL_add]
    rw [hrot_win]
    exact hws0_cov (s + t)
  obtain ⟨ws, hws_len, hws_cov⟩ := hstep_gen 0 (rotL s (dStar N r)) hbase
    (by rw [rotL_length, dStar_length]) d k hsteps
  refine ⟨ws, ?_, hws_cov⟩
  simpa using hws_len

/-- **Lemma 3.1 (`lemma3_1_generalized_complexity`, Tier 1, `(d)`)**:
    Every `d ∈ N_k(N, r)` has at most `(k + 1) * (L + 1)` distinct cyclic `L`-factors (`1 ≤ L ≤ N`),
    and for any primitive `T`-cycle of period `N ≥ 2 * k + 3` with parity word `d ∈ N_k(N, r)`,
    `2 ^ (⌈N / (k + 1)⌉ - 2) ≤ cycleMax N x0`. -/
theorem lemma3_1_generalized_complexity (k N r : Nat) (hr : 1 ≤ r) (hrN : r < N)
    (d : List Bool) (hd : InSwapNeighborhood k N r d) :
    (∀ L : Nat, 1 ≤ L → L ≤ N →
      ∃ ws : List (List Bool), ws.length ≤ (k + 1) * (L + 1) ∧
        ∀ t : Nat, t < N → cyclicWindow d L t ∈ ws) ∧
    (∀ x0 : Nat, 2 * k + 3 ≤ N →
      (∀ i j, i < j → j < N → iterT i x0 ≠ iterT j x0) →
      iterT N x0 = x0 → parityWord N x0 = d →
      2 ^ ((N + k) / (k + 1) - 2) ≤ cycleMax N x0) := by
  constructor
  · intro L hL hLN
    rcases hd with ⟨s, hs, k', hk', hsteps⟩
    obtain ⟨ws, hws_len, hws_cov⟩ := cyclicSwapSteps_window_complexity hr hrN hL hLN hs hsteps
    refine ⟨ws, Nat.le_trans hws_len (Nat.mul_le_mul_right _ (Nat.succ_le_succ hk')), hws_cov⟩
  · intro x0 hN2k hprim hcyc hpw
    let L := (N + k) / (k + 1) - 2
    have hq3 : 3 ≤ (N + k) / (k + 1) := by
      have hmul : 3 * (k + 1) ≤ N + k := by omega
      exact (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mpr hmul
    have hL1 : 1 ≤ L := by dsimp [L]; omega
    have hLN : L ≤ N := by
      have hmul_le : (k + 1) * ((N + k) / (k + 1)) ≤ N + k := by
        rw [Nat.mul_comm]; exact Nat.div_mul_le_self (N + k) (k + 1)
      have : (N + k) / (k + 1) ≤ N + 1 := by
        by_cases hk0 : k = 0
        · subst hk0; simp
        · have h2 : 2 * ((N + k) / (k + 1)) ≤ (k + 1) * ((N + k) / (k + 1)) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
      dsimp [L]; omega
    have hbound_N : (k + 1) * (L + 1) < N := by
      have hmul_le : (k + 1) * ((N + k) / (k + 1)) ≤ N + k := by
        rw [Nat.mul_comm]; exact Nat.div_mul_le_self (N + k) (k + 1)
      have hL_eq : L + 1 = (N + k) / (k + 1) - 1 := by dsimp [L]; omega
      rw [hL_eq, Nat.mul_sub_left_distrib, Nat.mul_one]
      omega
    rcases hd with ⟨s, hs, k', hk', hsteps⟩
    obtain ⟨ws, hws_len, hws_cov⟩ := cyclicSwapSteps_window_complexity hr hrN hL1 hLN hs hsteps
    have hws_ltN : ws.length < N := by
      have : ws.length ≤ (k + 1) * (L + 1) :=
        Nat.le_trans hws_len (Nat.mul_le_mul_right _ (Nat.succ_le_succ hk'))
      omega
    have hd_len : d.length = N := hpw ▸ parityWord_length N x0
    apply Classical.byContradiction
    intro hlt_max
    have hL_bound : ∀ t : Nat, t < N → iterT t x0 < 2 ^ L := fun t ht => by
      have hmax_lt : cycleMax N x0 < 2 ^ L := by
        change ¬ 2 ^ L ≤ cycleMax N x0 at hlt_max
        omega
      exact Nat.lt_of_le_of_lt (iterT_le_cycleMax_t2 N x0 t ht) hmax_lt
    let f : Nat → List Bool := fun t => cyclicWindow d L t
    let mapped := (List.range N).map f
    have hnot_nd : ¬ mapped.Nodup := by
      intro hnd
      have hle := nodup_bound_t2 mapped ws hnd fun z hz => by
        rcases List.mem_map.mp hz with ⟨t, ht, rfl⟩
        exact hws_cov t (List.mem_range.mp ht)
      have hm_len : mapped.length = N := by simp [mapped]
      omega
    obtain ⟨t1, t2, ht12, ht2N, hwin⟩ := dup_exists_of_not_nodup_t2 f N hnot_nd
    have hpar_win : ∀ j : Nat, j < L → parity (t1 + j) x0 = parity (t2 + j) x0 := by
      intro j hj
      have hbit_f : ∀ t : Nat, (f t)[j]'(by
          simp only [f, cyclicWindow, List.length_take, rotL_length, hd_len]
          omega) = d[(t + j) % N]'(by rw [hd_len]; exact Nat.mod_lt _ (by omega)) := by
        intro t
        simp only [f, cyclicWindow, List.getElem_take]
        have hrg := rotL_getElem t d j (by rw [rotL_length, hd_len]; omega)
        simpa [hd_len] using hrg
      have hfj : (f t1)[j]'(by
          simp only [f, cyclicWindow, List.length_take, rotL_length, hd_len]; omega) =
        (f t2)[j]'(by
          simp only [f, cyclicWindow, List.length_take, rotL_length, hd_len]; omega) := by
        simp [hwin]
      rw [hbit_f t1, hbit_f t2] at hfj
      have hidx_eq : ∀ u (hu : u < N), d[u]'(by rw [hd_len]; exact hu) =
          (parityWord N x0)[u]'(by rw [parityWord_length]; exact hu) := fun u hu => by
        congr 1; exact hpw.symm
      rw [hidx_eq _ (Nat.mod_lt _ (by omega)), hidx_eq _ (Nat.mod_lt _ (by omega)),
          parityWord_getElem_t2 N x0 ((t1 + j) % N) (Nat.mod_lt _ (by omega)),
          parityWord_getElem_t2 N x0 ((t2 + j) % N) (Nat.mod_lt _ (by omega))] at hfj
      unfold parity at hfj ⊢
      rw [← iterT_mod_cyc_t2 (by omega : 1 ≤ N) hcyc (t1 + j),
          ← iterT_mod_cyc_t2 (by omega : 1 ≤ N) hcyc (t2 + j)] at hfj
      have hp1 : (iterT (t1 + j) x0) % 2 = 0 ∨ (iterT (t1 + j) x0) % 2 = 1 := by omega
      have hp2 : (iterT (t2 + j) x0) % 2 = 0 ∨ (iterT (t2 + j) x0) % 2 = 1 := by omega
      rcases hp1 with h10 | h11 <;> rcases hp2 with h20 | h21
      · rw [h10, h20]
      · simp [h10, h21] at hfj
      · simp [h11, h20] at hfj
      · rw [h11, h21]
    exact absurd (iterT_eq_of_parity_window_eq_t2 (hL_bound t1 (by omega)) (hL_bound t2 ht2N) hpar_win)
      (hprim t1 t2 ht12 ht2N).symm

private theorem wordC_interior_swap_le_two (d1 d2 : List Bool) :
    wordC (d1 ++ [false, true] ++ d2) ≤ 2 * wordC (d1 ++ [true, false] ++ d2) := by
  rw [wordC_swap d1 d2]
  have hdecomp : wordC (d1 ++ [true, false] ++ d2) =
      3 ^ (ones d2 + 1) * wordC d1 + 2 ^ d1.length * (3 ^ ones d2 + 4 * wordC d2) := by
    rw [List.append_assoc d1 [true, false] d2, wordC_append d1 ([true, false] ++ d2),
        wordC_append [true, false] d2]
    have h10 : wordC [true, false] = 1 := by decide
    have ho10 : ones [true, false] = 1 := by decide
    have hl10 : [true, false].length = 2 := rfl
    rw [h10, hl10, ones_append, ho10, Nat.mul_one, Nat.add_comm 1 (ones d2)]
  have hge : 2 ^ d1.length * 3 ^ ones d2 ≤ wordC (d1 ++ [true, false] ++ d2) := by
    rw [hdecomp]
    have hmul : 2 ^ d1.length * 3 ^ ones d2 ≤ 2 ^ d1.length * (3 ^ ones d2 + 4 * wordC d2) :=
      Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    omega
  omega

private theorem pow3_pred_lt_pow2_pred {N r : Nat} (hr : 1 ≤ r) (h3lt2 : 3 ^ r < 2 ^ N) :
    3 ^ (r - 1) < 2 ^ (N - 1) := by
  have hrN : 1 ≤ N := by
    cases N with
    | zero =>
      have : 1 ≤ 3 ^ r := Nat.pow_pos (by decide)
      simp at h3lt2; omega
    | succ _ => omega
  have hr_eq : r = (r - 1) + 1 := by omega
  have hN_eq : N = (N - 1) + 1 := by omega
  apply Classical.byContradiction
  intro hle
  have h1 : 2 ^ (N - 1) ≤ 3 ^ (r - 1) := by omega
  have h2 : 2 ^ N = 2 * 2 ^ (N - 1) := by conv => lhs; rw [hN_eq, Nat.pow_succ, Nat.mul_comm]
  have h3 : 3 ^ r = 3 * 3 ^ (r - 1) := by conv => lhs; rw [hr_eq, Nat.pow_succ, Nat.mul_comm]
  have hpos : 1 ≤ 3 ^ (r - 1) := Nat.pow_pos (by decide)
  omega

private theorem wordC_wrap_01_eq (w : List Bool) :
    wordC ([false] ++ w ++ [true]) = 2 ^ (w.length + 1) + 6 * wordC w := by
  have hcons : [false] ++ w ++ [true] = false :: (w ++ [true]) := by simp
  rw [hcons, wordC_cons_false, wordC_snoc_true, Nat.mul_add, Nat.pow_succ]
  omega

private theorem wordC_wrap_10_eq (w : List Bool) :
    wordC ([true] ++ w ++ [false]) = 3 ^ ones w + 2 * wordC w := by
  have hcons : [true] ++ w ++ [false] = true :: (w ++ [false]) := by simp
  rw [hcons, wordC_cons_true, ones_append, wordC_snoc_false]
  simp [ones]

private theorem wordC_one_step_Cmax_aux {u a b : List Bool} (hr : 1 ≤ ones u)
    (h3lt2 : 3 ^ ones u < 2 ^ u.length) (hswap : CyclicAdjSwap a b)
    (hones_eq : ones a = ones u) (hlen_eq : a.length = u.length)
    (hle_u : ∀ k, wordC (rotL k a) ≤ wordCMax u) :
    wordC b ≤ 2 * wordCMax u := by
  cases hswap with
  | interior_10 d1 d2 =>
    have h1 := wordC_interior_swap_le_two d1 d2
    have h2 : wordC (d1 ++ [true, false] ++ d2) ≤ wordCMax u := by
      have := hle_u 0
      rw [rotL_zero] at this
      exact this
    omega
  | interior_01 d1 d2 =>
    have h1 : wordC (d1 ++ [true, false] ++ d2) ≤ wordC (d1 ++ [false, true] ++ d2) := by
      rw [wordC_swap d1 d2]; omega
    have h2 : wordC (d1 ++ [false, true] ++ d2) ≤ wordCMax u := by
      have := hle_u 0
      rw [rotL_zero] at this
      exact this
    omega
  | wrap_10 w =>
    have hcons : wordC ([false] ++ w ++ [true]) = 2 * wordC (w ++ [true, false]) := by
      have h0 : [false] ++ w ++ [true] = false :: (w ++ [true]) := by simp
      rw [h0, wordC_cons_false, ← wordC_snoc_false (w ++ [true])]
      simp [List.append_assoc]
    have hrot2 : rotOne ([true] ++ w ++ [false]) = w ++ [false, true] := by
      simp [rotOne, List.append_assoc]
    have hswap12 : wordC (w ++ [true, false]) ≤ wordC (w ++ [false, true]) := by
      have := wordC_swap w []; simp only [List.append_nil] at this; omega
    have hlen_u_pos : 0 < ([true] ++ w ++ [false]).length := by simp [List.length_append]
    have hmax_rot : wordC (w ++ [false, true]) ≤ wordCMax u := by
      have h3 := hle_u 1
      rw [← rotOne_eq_rotL_one _ hlen_u_pos] at h3
      rw [hrot2] at h3
      exact h3
    omega
  | wrap_01 w =>
    have hlen_rot : ([false] ++ w ++ [true]).length = u.length := hlen_eq
    have hones_rot : ones ([false] ++ w ++ [true]) = ones u := hones_eq
    have hw_ones : ones w + 1 = ones u := by
      have hf : ones [false] = 0 := rfl
      have ht : ones [true] = 1 := rfl
      rw [← hones_rot, ones_append, ones_append]; simp only [hf, ht]; omega
    have h3lt2_pred : 3 ^ ones w < 2 ^ (w.length + 1) := by
      have h := pow3_pred_lt_pow2_pred hr h3lt2
      have ho : ones w = ones u - 1 := by omega
      have hl : w.length + 1 = u.length - 1 := by
        have hl' : ([false] ++ w ++ [true]).length = w.length + 2 := by
          simp only [List.length_append, List.length_cons, List.length_nil]; omega
        rw [hlen_rot] at hl'
        omega
      rw [← ho, ← hl] at h
      exact h
    have h1 := wordC_wrap_10_eq w
    have h2 := wordC_wrap_01_eq w
    have hle_m : wordC ([false] ++ w ++ [true]) ≤ wordCMax u := by
      have := hle_u 0
      rw [rotL_zero] at this
      exact this
    omega

private theorem wordC_one_step_Cmax_le_two {u u' : List Bool} (hr : 1 ≤ ones u)
    (h3lt2 : 3 ^ ones u < 2 ^ u.length) (hswap : CyclicAdjSwap u u') :
    wordCMax u' ≤ 2 * wordCMax u := by
  have hu'_pos : 0 < u'.length := by
    have := hswap.length_eq
    have := ones_le_length u
    omega
  obtain ⟨s, _, hs_eq⟩ := exists_rotL_eq_wordCMax u' hu'_pos
  rw [← hs_eq]
  exact wordC_one_step_Cmax_aux hr h3lt2 (hswap.rotL s) (ones_rotL s u) (rotL_length s u)
    fun k => by rw [rotL_add]; exact le_wordCMax u (s + k)

private theorem wordC_one_step_Cmin_aux {u a b : List Bool} (hr : 1 ≤ ones u)
    (h3lt2 : 3 ^ ones u < 2 ^ u.length) (hswap : CyclicAdjSwap a b)
    (hones_eq : ones a = ones u) (hlen_eq : a.length = u.length)
    (hmin_u : ∀ k, wordCMin u ≤ wordC (rotL k a)) :
    wordCMin u ≤ 2 * wordC b := by
  cases hswap with
  | interior_10 d1 d2 =>
    have h1 : wordC (d1 ++ [true, false] ++ d2) ≤ wordC (d1 ++ [false, true] ++ d2) := by
      rw [wordC_swap d1 d2]; omega
    have h2 : wordCMin u ≤ wordC (d1 ++ [true, false] ++ d2) := by
      have := hmin_u 0; rw [rotL_zero] at this; exact this
    omega
  | interior_01 d1 d2 =>
    have h1 := wordC_interior_swap_le_two d1 d2
    have h2 : wordCMin u ≤ wordC (d1 ++ [false, true] ++ d2) := by
      have := hmin_u 0; rw [rotL_zero] at this; exact this
    omega
  | wrap_10 w =>
    have hlen_rot : ([true] ++ w ++ [false]).length = u.length := hlen_eq
    have hones_rot : ones ([true] ++ w ++ [false]) = ones u := hones_eq
    have hw_ones : ones w + 1 = ones u := by
      have hf : ones [false] = 0 := rfl
      have ht : ones [true] = 1 := rfl
      rw [← hones_rot, ones_append, ones_append]; simp only [hf, ht]; omega
    have h3lt2_pred : 3 ^ ones w < 2 ^ (w.length + 1) := by
      have h := pow3_pred_lt_pow2_pred hr h3lt2
      have ho : ones w = ones u - 1 := by omega
      have hl : w.length + 1 = u.length - 1 := by
        have hl' : ([true] ++ w ++ [false]).length = w.length + 2 := by
          simp only [List.length_append, List.length_cons, List.length_nil]; omega
        rw [hlen_rot] at hl'
        omega
      rw [← ho, ← hl] at h
      exact h
    have h1 := wordC_wrap_10_eq w
    have h2 := wordC_wrap_01_eq w
    have hmin_0 : wordCMin u ≤ wordC ([true] ++ w ++ [false]) := by
      have := hmin_u 0; rw [rotL_zero] at this; exact this
    omega
  | wrap_01 w =>
    have hrot_back : rotL (w.length + 1) ([false] ++ w ++ [true]) = [true, false] ++ w := by
      unfold rotL
      have hne : ([false] ++ w ++ [true]).length ≠ 0 := by simp [List.length_append]
      have hmod : (w.length + 1) % ([false] ++ w ++ [true]).length = w.length + 1 := by
        apply Nat.mod_eq_of_lt; simp [List.length_append]
      have hd : ([false] ++ w ++ [true]).drop (w.length + 1) = [true] := by
        have : [false] ++ w ++ [true] = ([false] ++ w) ++ [true] := by simp
        rw [this, List.drop_append_of_le_length (by simp)]
        simp
      have ht : ([false] ++ w ++ [true]).take (w.length + 1) = [false] ++ w := by
        have : [false] ++ w ++ [true] = ([false] ++ w) ++ [true] := by simp
        rw [this, List.take_append_of_le_length (by simp)]
        simp
      simp only [hne, ↓reduceIte, hmod, hd, ht]
      simp [List.cons_append]
    have hmin_tf : wordCMin u ≤ wordC ([true, false] ++ w) := by
      have h := hmin_u (w.length + 1)
      rwa [hrot_back] at h
    have htf_eq : wordC ([true, false] ++ w) = 3 ^ ones w + 4 * wordC w := by
      rw [wordC_append [true, false] w]
      simp [show wordC [true, false] = 1 by decide, show [true, false].length = 2 by decide,
            show (2 ^ 2 : Nat) = 4 by decide]
    have hwrap_eq := wordC_wrap_10_eq w
    have htf_le : wordC ([true, false] ++ w) ≤ 2 * wordC ([true] ++ w ++ [false]) := by
      rw [htf_eq, hwrap_eq, Nat.mul_add, ← Nat.mul_assoc, show 2 * 2 = 4 by decide]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by decide)) _
    exact Nat.le_trans hmin_tf htf_le

private theorem wordC_one_step_Cmin_le_two {u u' : List Bool} (hr : 1 ≤ ones u)
    (h3lt2 : 3 ^ ones u < 2 ^ u.length) (hswap : CyclicAdjSwap u u') :
    wordCMin u ≤ 2 * wordCMin u' := by
  have hu'_pos : 0 < u'.length := by
    have := hswap.length_eq
    have := ones_le_length u
    omega
  obtain ⟨s, _, hs_eq⟩ := exists_rotL_eq_wordCMin u' hu'_pos
  rw [← hs_eq]
  exact wordC_one_step_Cmin_aux hr h3lt2 (hswap.rotL s) (ones_rotL s u) (rotL_length s u)
    fun k => by rw [rotL_add]; exact wordCMin_le u (s + k)

private theorem sumPow2Pow3_map_add_t2 (k : Nat) (is : List Nat) :
    sumPow2Pow3 (is.map (· + k)) = 2 ^ k * sumPow2Pow3 is := by
  induction is with
  | nil => simp [sumPow2Pow3]
  | cons i rest ih =>
    simp only [List.map_cons, sumPow2Pow3, List.length_map, ih]
    rw [Nat.mul_add, Nat.pow_add 2 i k, Nat.mul_comm (2 ^ i) (2 ^ k),
        Nat.mul_assoc (2 ^ k) (2 ^ i) (3 ^ rest.length), ← Nat.mul_assoc (2 ^ k)]

private theorem sumPow2Pow3_le_t2 :
    ∀ (is1 is2 : List Nat), (hlen : is1.length = is2.length) →
      (∀ m (hm : m < is1.length), is1[m] ≤ is2[m]'(hlen ▸ hm)) →
      sumPow2Pow3 is1 ≤ sumPow2Pow3 is2 := by
  intro is1
  induction is1 with
  | nil =>
    intro is2 hlen _
    cases is2 with
    | nil => exact Nat.le_refl 0
    | cons _ _ => simp at hlen
  | cons a1 t1 ih =>
    intro is2 hlen hle
    cases is2 with
    | nil => simp at hlen
    | cons a2 t2 =>
      simp only [List.length_cons] at hlen
      have ha : a1 ≤ a2 := hle 0 (by simp)
      have ht := ih t2 (by omega) fun m hm => by simpa using hle (m + 1) (by simp; omega)
      have h2a : 2 ^ a1 ≤ 2 ^ a2 := Nat.pow_le_pow_right (by decide) ha
      simp only [sumPow2Pow3]
      have hhead : 2 ^ a1 * 3 ^ t1.length ≤ 2 ^ a2 * 3 ^ t2.length := by
        rw [show t1.length = t2.length by omega]
        exact Nat.mul_le_mul_right _ h2a
      omega

private theorem wordC_dChrLo_le_four_dStar_t2 (N r : Nat) (hr : 1 ≤ r) (hrN : r < N) (hlt2r : N < 2 * r) :
    wordC (dChrLo N r) ≤ 4 * wordC (dStar N r) := by
  have hN : 1 ≤ N := by omega
  rw [wordC_eq_sumOneIndices, wordC_eq_sumOneIndices]
  have hlen1 : (oneIndices (dChrLo N r)).length = r := by
    rw [oneIndices_length, dChrLo_ones N r hN (by omega)]
  have hlen2 : (oneIndices (dStar N r)).length = r := by
    rw [oneIndices_length, dStar_ones N r hN (by omega)]
  have hsum_map : ∀ (is : List Nat), 4 * sumPow2Pow3 is = sumPow2Pow3 (is.map (· + 2)) := by
    intro is
    rw [sumPow2Pow3_map_add_t2 2 is]
  rw [hsum_map]
  refine sumPow2Pow3_le_t2 _ _ (by rw [hlen1, List.length_map, hlen2]) fun m hm => ?_
  have hmr : m < r := by omega
  rw [List.getElem_map, dChrLo_oneIndices_eq N r m hr (by omega) hmr,
      dStar_oneIndices_eq N r m hr (by omega) hmr]
  have hdiv_lt : ((m + 1) * N + r - 1) / r ≤ m * N / r + 3 := by
    have h1 : (m + 1) * N + r - 1 < (m * N / r + 4) * r := by
      have hdiv := Nat.div_add_mod (m * N) r
      have hmod := Nat.mod_lt (m * N) hr
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm (m * N / r) r]
      omega
    have hlt := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)
    omega
  exact Nat.sub_le_sub_right hdiv_lt 1

/-- **Lemma 3.2 (`lemma3_2_swap_distortion`, Tier 1, `(d)`)**:
    Exact `k`-swap distortion bounds on `wordCMin` and `wordCMax` across `N_k(N, r)`. -/
theorem lemma3_2_swap_distortion (k N r : Nat) (hr : 1 ≤ r) (hrN : r < N) (h3lt2 : 3 ^ r < 2 ^ N) :
    (∀ u u' : List Bool, ones u = r → u.length = N → CyclicAdjSwap u u' →
      wordCMax u' ≤ 2 * wordCMax u ∧ wordCMin u ≤ 2 * wordCMin u') ∧
    (∀ d : List Bool, InSwapNeighborhood k N r d →
      wordCMin (dStar N r) ≤ 2 ^ k * wordCMin d ∧
      wordCMax d ≤ 2 ^ k * wordCMax (dStar N r)) ∧
    (N < 2 * r → ∀ d : List Bool, InSwapNeighborhood k N r d →
      wordCMax (dStar N r) ≤ 4 * wordCMin (dStar N r) ∧
      wordCMax d ≤ 2 ^ (k + 2) * wordCMin (dStar N r) ∧
      3 * wordCMax d < 2 ^ (k + 2) * r * 2 ^ N ∧
      wordCMax d ≤ 2 ^ (2 * k + 2) * wordCMin d) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u u' hu_ones hu_len hswap
    have h1 : 1 ≤ ones u := hu_ones.symm ▸ hr
    have h2 : 3 ^ ones u < 2 ^ u.length := by rwa [hu_ones, hu_len]
    exact ⟨wordC_one_step_Cmax_le_two h1 h2 hswap, wordC_one_step_Cmin_le_two h1 h2 hswap⟩
  · intro d hd
    rcases hd with ⟨s, _, k', hk', hsteps⟩
    have hchain : ∀ {a b : List Bool} {m : Nat},
        ones a = r → a.length = N → CyclicSwapSteps m a b →
        wordCMin a ≤ 2 ^ m * wordCMin b ∧ wordCMax b ≤ 2 ^ m * wordCMax a := by
      intro a b m ha_ones ha_len hst
      induction hst with
      | refl x => simp
      | @step m' x y z hxy hyz ih =>
        have hy_ones : ones y = r := hxy.ones_eq.symm.trans ha_ones
        have hy_len : y.length = N := hxy.length_eq.symm.trans ha_len
        obtain ⟨ih_min, ih_max⟩ := ih hy_ones hy_len
        have h1 : 1 ≤ ones x := ha_ones.symm ▸ hr
        have h2 : 3 ^ ones x < 2 ^ x.length := by rwa [ha_ones, ha_len]
        have hsmax := wordC_one_step_Cmax_le_two h1 h2 hxy
        have hsmin := wordC_one_step_Cmin_le_two h1 h2 hxy
        rw [Nat.pow_succ']
        constructor
        · calc wordCMin x ≤ 2 * wordCMin y := hsmin
            _ ≤ 2 * (2 ^ m' * wordCMin z) := Nat.mul_le_mul_left 2 ih_min
            _ = 2 * 2 ^ m' * wordCMin z := (Nat.mul_assoc _ _ _).symm
        · calc wordCMax z ≤ 2 ^ m' * wordCMax y := ih_max
            _ ≤ 2 ^ m' * (2 * wordCMax x) := Nat.mul_le_mul_left _ hsmax
            _ = 2 * 2 ^ m' * wordCMax x := by ac_rfl
    have hN : 1 ≤ N := by omega
    obtain ⟨hmin_r, hmax_r⟩ := hchain
      (by rw [ones_rotL, dStar_ones N r hN (by omega)])
      (by rw [rotL_length, dStar_length])
      hsteps
    rw [wordCMin_rotL] at hmin_r
    rw [wordCMax_rotL] at hmax_r
    have hpow : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk'
    exact ⟨Nat.le_trans hmin_r (Nat.mul_le_mul_right _ hpow),
           Nat.le_trans hmax_r (Nat.mul_le_mul_right _ hpow)⟩
  · intro hlt2r d hd
    have hmin_eq := wordCMin_dStar_eq N r hr (by omega)
    have hmax_eq := wordCMax_dStar_eq N r hr hrN
    have h4 := wordC_dChrLo_le_four_dStar_t2 N r hr hrN hlt2r
    have h4' : wordCMax (dStar N r) ≤ 4 * wordCMin (dStar N r) := by
      rwa [hmin_eq, hmax_eq]
    have hstep : wordCMin (dStar N r) ≤ 2 ^ k * wordCMin d ∧
        wordCMax d ≤ 2 ^ k * wordCMax (dStar N r) := by
      rcases hd with ⟨s, _, k', hk', hsteps⟩
      have hchain : ∀ {a b : List Bool} {m : Nat},
          ones a = r → a.length = N → CyclicSwapSteps m a b →
          wordCMin a ≤ 2 ^ m * wordCMin b ∧ wordCMax b ≤ 2 ^ m * wordCMax a := by
        intro a b m ha_ones ha_len hst
        induction hst with
        | refl x => simp
        | @step m' x y z hxy hyz ih =>
          have hy_ones : ones y = r := hxy.ones_eq.symm.trans ha_ones
          have hy_len : y.length = N := hxy.length_eq.symm.trans ha_len
          obtain ⟨ih_min, ih_max⟩ := ih hy_ones hy_len
          have h1 : 1 ≤ ones x := ha_ones.symm ▸ hr
          have h2 : 3 ^ ones x < 2 ^ x.length := by rwa [ha_ones, ha_len]
          have hsmax := wordC_one_step_Cmax_le_two h1 h2 hxy
          have hsmin := wordC_one_step_Cmin_le_two h1 h2 hxy
          rw [Nat.pow_succ']
          exact ⟨Nat.le_trans hsmin (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 ih_min),
                 Nat.le_trans ih_max (by
                   calc 2 ^ m' * wordCMax y ≤ 2 ^ m' * (2 * wordCMax x) := Nat.mul_le_mul_left _ hsmax
                     _ = 2 * 2 ^ m' * wordCMax x := by ac_rfl)⟩
      have hN : 1 ≤ N := by omega
      obtain ⟨hmin_r, hmax_r⟩ := hchain
        (by rw [ones_rotL, dStar_ones N r hN (by omega)])
        (by rw [rotL_length, dStar_length])
        hsteps
      rw [wordCMin_rotL] at hmin_r
      rw [wordCMax_rotL] at hmax_r
      have hpow : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk'
      exact ⟨Nat.le_trans hmin_r (Nat.mul_le_mul_right _ hpow),
             Nat.le_trans hmax_r (Nat.mul_le_mul_right _ hpow)⟩
    have hCmax_star : wordCMax d ≤ 2 ^ (k + 2) * wordCMin (dStar N r) := by
      have hmul : 2 ^ k * wordCMax (dStar N r) ≤ 2 ^ k * (4 * wordCMin (dStar N r)) :=
        Nat.mul_le_mul_left _ h4'
      have hexp : 2 ^ k * (4 * wordCMin (dStar N r)) = 2 ^ (k + 2) * wordCMin (dStar N r) := by
        rw [Nat.pow_add, show (4 : Nat) = 2 ^ 2 by decide, Nat.mul_assoc]
      omega
    have h3min := three_mul_Cmin_lt N r hr hrN h3lt2
    have h3Cmax : 3 * wordCMax d < 2 ^ (k + 2) * r * 2 ^ N := by
      calc 3 * wordCMax d ≤ 3 * (2 ^ (k + 2) * wordCMin (dStar N r)) :=
            Nat.mul_le_mul_left 3 hCmax_star
        _ = 2 ^ (k + 2) * (3 * wordC (dStar N r)) := by rw [hmin_eq]; ac_rfl
        _ < 2 ^ (k + 2) * (r * 2 ^ N) := Nat.mul_lt_mul_of_pos_left h3min (Nat.pow_pos (by decide))
        _ = 2 ^ (k + 2) * r * 2 ^ N := (Nat.mul_assoc _ _ _).symm
    have hCmax_min : wordCMax d ≤ 2 ^ (2 * k + 2) * wordCMin d := by
      calc wordCMax d ≤ 2 ^ (k + 2) * wordCMin (dStar N r) := hCmax_star
        _ ≤ 2 ^ (k + 2) * (2 ^ k * wordCMin d) := Nat.mul_le_mul_left _ hstep.1
        _ = 2 ^ (2 * k + 2) * wordCMin d := by
            rw [← Nat.mul_assoc, ← Nat.pow_add]
            congr 2; omega
    exact ⟨h4', hCmax_star, h3Cmax, hCmax_min⟩

/-! ## Section 2: `S19-T3-NeighborhoodExclusion` (`Theorem T3`, General-`k` Engine + `0 ≤ k ≤ 10` Closure) -/

/-! ### 2.1 Cycle-Flow Projection for Non-Primitive `T`-Cycles & `InSwapNeighborhood` -/

private theorem intAbs_add_le (a b : Int) : Int.natAbs (a + b) ≤ Int.natAbs a + Int.natAbs b := by
  omega

private theorem intAbs_neg (a : Int) : Int.natAbs (-a) = Int.natAbs a := by
  omega

private def phiAddAt (N pos : Nat) (delta : Int) (phi : Nat → Int) : Nat → Int :=
  fun e => if e % N = pos % N then phi e + delta else phi e

private def sumAbsNat (p : Nat) (phi : Nat → Int) : Nat :=
  match p with
  | 0 => 0
  | p' + 1 => sumAbsNat p' phi + Int.natAbs (phi p')

private theorem sumAbsNat_phiAddAt_le (N pos : Nat) (delta : Int) (phi : Nat → Int)
    (hpos : pos < N) :
    sumAbsNat N (phiAddAt N pos delta phi) ≤ sumAbsNat N phi + Int.natAbs delta := by
  have hgen : ∀ n : Nat, n ≤ N →
      sumAbsNat n (phiAddAt N pos delta phi) ≤
        sumAbsNat n phi + (if pos < n then Int.natAbs delta else 0) := by
    intro n hn
    induction n with
    | zero => simp [sumAbsNat]
    | succ m ih =>
      have ihm := ih (by omega)
      simp only [sumAbsNat]
      by_cases hm : m = pos
      · subst m
        have hfalse : ¬ pos < pos := by omega
        have htrue : pos < pos + 1 := Nat.lt_succ_self pos
        simp only [hfalse, htrue, ↓reduceIte, Nat.add_zero] at ihm ⊢
        simp only [phiAddAt, ↓reduceIte]
        have hab := intAbs_add_le (phi pos) delta
        omega
      · have hmod : m % N ≠ pos % N := by
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hpos]
          exact hm
        have hlt_eq : (pos < m + 1) ↔ (pos < m) := by omega
        simp only [phiAddAt, hmod, ↓reduceIte]
        by_cases h1 : pos < m
        · have h2 : pos < m + 1 := hlt_eq.mpr h1
          simp only [h1, h2, ↓reduceIte] at ihm ⊢; omega
        · have h2 : ¬ pos < m + 1 := fun h => h1 (hlt_eq.mp h)
          simp only [h1, h2, ↓reduceIte, Nat.add_zero] at ihm ⊢; omega
  have hN := hgen N (Nat.le_refl N)
  simpa [hpos] using hN

private def boolInt (b : Bool) : Int := if b then 1 else 0

private theorem cyclicSwapSteps_exists_flow :
    ∀ (k : Nat) (u v : List Bool),
      CyclicSwapSteps k u v →
      ∃ phi : Nat → Int,
        (∀ e, phi (e + u.length) = phi e) ∧
        (∀ e, phi ((e + 1) % u.length) - phi (e % u.length) =
          boolInt (u[(e + 1) % u.length]!) - boolInt (v[(e + 1) % u.length]!)) ∧
        sumAbsNat u.length phi ≤ k := by
  intro k u v hsteps
  induction hsteps with
  | refl u =>
    refine ⟨fun _ => 0, fun _ => rfl, fun e => by simp, ?_⟩
    have h0 : ∀ n, sumAbsNat n (fun _ => (0 : Int)) = 0 := by
      intro n; induction n with | zero => rfl | succ n ih => simp [sumAbsNat, ih]
    rw [h0]
    exact Nat.le_refl 0
  | @step k' a b c hab hbc ih =>
    obtain ⟨phi, hper, hcons, hsum⟩ := ih
    have hlen_ab : a.length = b.length := hab.length_eq
    have hb2 : 2 ≤ b.length := by
      cases hab <;> simp [List.length_append] <;> omega
    have hN_pos : 0 < b.length := by omega
    have hstep_flow : ∀ (pos : Nat) (delta : Int), pos < b.length → Int.natAbs delta = 1 →
        (∀ e,
          boolInt (a[(e + 1) % b.length]!) - boolInt (b[(e + 1) % b.length]!) =
            (if (e + 1) % b.length = pos then delta else 0) -
              (if e % b.length = pos then delta else 0)) →
        ∃ phi' : Nat → Int,
          (∀ e, phi' (e + a.length) = phi' e) ∧
          (∀ e, phi' ((e + 1) % a.length) - phi' (e % a.length) =
            boolInt (a[(e + 1) % a.length]!) - boolInt (c[(e + 1) % a.length]!)) ∧
          sumAbsNat a.length phi' ≤ k' + 1 := by
      intro pos delta hpos hdelta hdiff
      let phi' := phiAddAt b.length pos delta phi
      refine ⟨phi', ?_, ?_, ?_⟩
      · intro e
        rw [hlen_ab]
        simp only [phi', phiAddAt, Nat.add_mod_right]
        rw [hper e]
      · intro e
        rw [hlen_ab]
        have hd := hdiff e
        have hc := hcons e
        simp only [phi', phiAddAt, Nat.mod_mod, Nat.mod_eq_of_lt hpos]
        have h_not_both : ¬ ((e + 1) % b.length = pos ∧ e % b.length = pos) := by
          rintro ⟨h1, h2⟩
          have h1' : (e % b.length + 1 % b.length) % b.length = pos := by
            rw [← Nat.add_mod]; exact h1
          rw [h2, Nat.mod_eq_of_lt (by omega : 1 < b.length)] at h1'
          by_cases hp1 : pos + 1 < b.length
          · rw [Nat.mod_eq_of_lt hp1] at h1'; omega
          · have : pos + 1 = b.length := by omega
            rw [this, Nat.mod_self] at h1'; omega
        by_cases h1 : (e + 1) % b.length = pos
        · have h2 : e % b.length ≠ pos := fun h2 => h_not_both ⟨h1, h2⟩
          simp only [h1, h2, ↓reduceIte] at hd hc ⊢
          omega
        · by_cases h2 : e % b.length = pos
          · simp only [h1, h2, ↓reduceIte] at hd hc ⊢
            omega
          · simp only [h1, h2, ↓reduceIte] at hd hc ⊢
            omega
      · rw [hlen_ab]
        have hle := sumAbsNat_phiAddAt_le b.length pos delta phi hpos
        dsimp [phi']
        omega
    have hget_int : ∀ (x y : Bool) (d1 d2 : List Bool) (t : Nat),
        t < (d1 ++ [x, y] ++ d2).length →
        (t < d1.length → (d1 ++ [x, y] ++ d2)[t]! = d1[t]!) ∧
        (t = d1.length → (d1 ++ [x, y] ++ d2)[t]! = x) ∧
        (t = d1.length + 1 → (d1 ++ [x, y] ++ d2)[t]! = y) ∧
        (d1.length + 2 ≤ t → (d1 ++ [x, y] ++ d2)[t]! = d2[t - (d1.length + 2)]!) := by
      intro x y d1 d2 t ht
      have hlen_assoc : (d1 ++ ([x, y] ++ d2)).length = (d1 ++ [x, y] ++ d2).length := by
        simp [List.length_append]
      refine ⟨fun hlt => ?_, fun heq0 => ?_, fun heq1 => ?_, fun hge => ?_⟩
      · conv => lhs; rw [List.append_assoc]
        rw [getElem!_pos (d1 ++ ([x, y] ++ d2)) t (hlen_assoc ▸ ht),
            List.getElem_append_left hlt, getElem!_pos d1 t hlt]
      · subst heq0
        conv => lhs; rw [List.append_assoc]
        rw [getElem!_pos (d1 ++ ([x, y] ++ d2)) d1.length (hlen_assoc ▸ ht),
            List.getElem_append_right (Nat.le_refl _)]
        simp
      · subst heq1
        conv => lhs; rw [List.append_assoc]
        rw [getElem!_pos (d1 ++ ([x, y] ++ d2)) (d1.length + 1) (hlen_assoc ▸ ht),
            List.getElem_append_right (by omega)]
        simp [show d1.length + 1 - d1.length = 1 by omega]
      · have ht2 : t - (d1.length + 2) < d2.length := by
          simp only [List.length_append, List.length_cons, List.length_nil] at ht; omega
        conv => lhs; rw [List.append_assoc]
        rw [getElem!_pos (d1 ++ ([x, y] ++ d2)) t (hlen_assoc ▸ ht),
            List.getElem_append_right (by omega)]
        have hsub : 2 ≤ t - d1.length := by omega
        rw [List.getElem_append_right hsub, getElem!_pos d2 _ ht2]
        congr 1
    have hget_wrap : ∀ (x y : Bool) (w : List Bool) (t : Nat),
        t < ([x] ++ w ++ [y]).length →
        (t = 0 → ([x] ++ w ++ [y])[t]! = x) ∧
        (t = w.length + 1 → ([x] ++ w ++ [y])[t]! = y) ∧
        (t ≠ 0 → t ≠ w.length + 1 → ([x] ++ w ++ [y])[t]! = w[t - 1]!) := by
      intro x y w t ht
      refine ⟨fun h0 => ?_, fun hp => ?_, fun hnz hnp => ?_⟩
      · subst h0; simp
      · subst hp
        rw [getElem!_pos ([x] ++ w ++ [y]) (w.length + 1) ht]
        rw [List.getElem_append_right (by simp)]
        simp
      · have htw : t - 1 < w.length := by
          simp only [List.length_append, List.length_cons, List.length_nil] at ht; omega
        have hlen_a : ([x] ++ (w ++ [y])).length = ([x] ++ w ++ [y]).length := by simp [List.length_append]
        conv => lhs; rw [List.append_assoc]
        rw [getElem!_pos ([x] ++ (w ++ [y])) t (hlen_a ▸ ht),
            List.getElem_append_right (by simp; omega),
            List.getElem_append_left (by simp; omega), getElem!_pos w _ htw]
        congr 1
    cases hab with
    | interior_10 d1 d2 =>
      refine hstep_flow d1.length 1 (by simp [List.length_append]) rfl ?_
      intro e
      have hN_eq : (d1 ++ [false, true] ++ d2).length = d1.length + 2 + d2.length := by
        simp [List.length_append]; omega
      have hpos1 : d1.length + 1 < (d1 ++ [false, true] ++ d2).length := by omega
      have hmod_iff : ∀ t, t % (d1 ++ [false, true] ++ d2).length = d1.length →
          (t + 1) % (d1 ++ [false, true] ++ d2).length = d1.length + 1 := by
        intro t ht
        rw [Nat.add_mod, ht, Nat.mod_eq_of_lt (by omega : 1 < (d1 ++ [false, true] ++ d2).length),
            Nat.mod_eq_of_lt hpos1]
      have hmod_ne : ∀ t, (t + 1) % (d1 ++ [false, true] ++ d2).length = d1.length →
          t % (d1 ++ [false, true] ++ d2).length ≠ d1.length := by
        intro t h1 h0; have := hmod_iff t h0; omega
      by_cases h1 : (e + 1) % (d1 ++ [false, true] ++ d2).length = d1.length
      · have h0 : e % (d1 ++ [false, true] ++ d2).length ≠ d1.length := hmod_ne e h1
        simp only [h1, h0, ↓reduceIte, Nat.sub_zero]
        have ha := (hget_int true false d1 d2 d1.length (by simp [List.length_append])).2.1 rfl
        have hb := (hget_int false true d1 d2 d1.length (by simp [List.length_append])).2.1 rfl
        simp only [ha, hb, boolInt]; decide
      · by_cases h0 : e % (d1 ++ [false, true] ++ d2).length = d1.length
        · have h1_eq := hmod_iff e h0
          have hne_s : d1.length + 1 ≠ d1.length := by omega
          simp only [h1, h0, ↓reduceIte, h1_eq, hne_s]
          have ha := (hget_int true false d1 d2 (d1.length + 1) (by simp [List.length_append])).2.2.1 rfl
          have hb := (hget_int false true d1 d2 (d1.length + 1) (by simp [List.length_append])).2.2.1 rfl
          simp only [ha, hb, boolInt]; decide
        · have h1_ne : (e + 1) % (d1 ++ [false, true] ++ d2).length ≠ d1.length + 1 := by
            intro heq1; apply h0
            have hadd := Nat.add_mod e 1 (d1 ++ [false, true] ++ d2).length
            rw [heq1] at hadd
            have he_lt := Nat.mod_lt e (by omega : 0 < (d1 ++ [false, true] ++ d2).length)
            rw [Nat.mod_eq_of_lt (by omega : 1 < (d1 ++ [false, true] ++ d2).length)] at hadd
            by_cases hltN : e % (d1 ++ [false, true] ++ d2).length + 1 < (d1 ++ [false, true] ++ d2).length
            · rw [Nat.mod_eq_of_lt hltN] at hadd; omega
            · have hwrap : e % (d1 ++ [false, true] ++ d2).length + 1 = (d1 ++ [false, true] ++ d2).length := by omega
              rw [hwrap, Nat.mod_self] at hadd; omega
          simp only [h1, h0, ↓reduceIte, Nat.sub_self]
          let idx := (e + 1) % (d1 ++ [false, true] ++ d2).length
          have hidx_lt : idx < (d1 ++ [false, true] ++ d2).length := Nat.mod_lt _ (by omega)
          have hidx_lta : idx < (d1 ++ [true, false] ++ d2).length := by
            simp [List.length_append] at hidx_lt ⊢; omega
          have ga := hget_int true false d1 d2 idx hidx_lta
          have gb := hget_int false true d1 d2 idx hidx_lt
          by_cases hlt : idx < d1.length
          · rw [ga.1 hlt, gb.1 hlt]; omega
          · have hge : d1.length + 2 ≤ idx := by omega
            rw [ga.2.2.2 hge, gb.2.2.2 hge]; omega
    | interior_01 d1 d2 =>
      refine hstep_flow d1.length (-1) (by simp [List.length_append]) (by decide) ?_
      intro e
      have hN_eq : (d1 ++ [true, false] ++ d2).length = d1.length + 2 + d2.length := by
        simp [List.length_append]; omega
      have hpos1 : d1.length + 1 < (d1 ++ [true, false] ++ d2).length := by omega
      have hmod_iff : ∀ t, t % (d1 ++ [true, false] ++ d2).length = d1.length →
          (t + 1) % (d1 ++ [true, false] ++ d2).length = d1.length + 1 := by
        intro t ht
        rw [Nat.add_mod, ht, Nat.mod_eq_of_lt (by omega : 1 < (d1 ++ [true, false] ++ d2).length),
            Nat.mod_eq_of_lt hpos1]
      have hmod_ne : ∀ t, (t + 1) % (d1 ++ [true, false] ++ d2).length = d1.length →
          t % (d1 ++ [true, false] ++ d2).length ≠ d1.length := by
        intro t h1 h0; have := hmod_iff t h0; omega
      by_cases h1 : (e + 1) % (d1 ++ [true, false] ++ d2).length = d1.length
      · have h0 : e % (d1 ++ [true, false] ++ d2).length ≠ d1.length := hmod_ne e h1
        simp only [h1, h0, ↓reduceIte, Nat.sub_zero]
        have ha := (hget_int false true d1 d2 d1.length (by simp [List.length_append])).2.1 rfl
        have hb := (hget_int true false d1 d2 d1.length (by simp [List.length_append])).2.1 rfl
        simp only [ha, hb, boolInt]; decide
      · by_cases h0 : e % (d1 ++ [true, false] ++ d2).length = d1.length
        · have h1_eq := hmod_iff e h0
          have hne_s : d1.length + 1 ≠ d1.length := by omega
          simp only [h1, h0, ↓reduceIte, h1_eq, hne_s]
          have ha := (hget_int false true d1 d2 (d1.length + 1) (by simp [List.length_append])).2.2.1 rfl
          have hb := (hget_int true false d1 d2 (d1.length + 1) (by simp [List.length_append])).2.2.1 rfl
          simp only [ha, hb, boolInt]; decide
        · have h1_ne : (e + 1) % (d1 ++ [true, false] ++ d2).length ≠ d1.length + 1 := by
            intro heq1; apply h0
            have hadd := Nat.add_mod e 1 (d1 ++ [true, false] ++ d2).length
            rw [heq1] at hadd
            have he_lt := Nat.mod_lt e (by omega : 0 < (d1 ++ [true, false] ++ d2).length)
            rw [Nat.mod_eq_of_lt (by omega : 1 < (d1 ++ [true, false] ++ d2).length)] at hadd
            by_cases hltN : e % (d1 ++ [true, false] ++ d2).length + 1 < (d1 ++ [true, false] ++ d2).length
            · rw [Nat.mod_eq_of_lt hltN] at hadd; omega
            · have hwrap : e % (d1 ++ [true, false] ++ d2).length + 1 = (d1 ++ [true, false] ++ d2).length := by omega
              rw [hwrap, Nat.mod_self] at hadd; omega
          simp only [h1, h0, ↓reduceIte]
          let idx := (e + 1) % (d1 ++ [true, false] ++ d2).length
          have hidx_lt : idx < (d1 ++ [true, false] ++ d2).length := Nat.mod_lt _ (by omega)
          have hidx_lta : idx < (d1 ++ [false, true] ++ d2).length := by
            simp [List.length_append] at hidx_lt ⊢; omega
          have ga := hget_int false true d1 d2 idx hidx_lta
          have gb := hget_int true false d1 d2 idx hidx_lt
          by_cases hlt : idx < d1.length
          · rw [ga.1 hlt, gb.1 hlt]; omega
          · have hge : d1.length + 2 ≤ idx := by omega
            rw [ga.2.2.2 hge, gb.2.2.2 hge]; omega
    | wrap_10 w =>
      refine hstep_flow (w.length + 1) (-1) (by simp [List.length_append]) (by decide) ?_
      intro e
      have hN_eq : ([false] ++ w ++ [true]).length = w.length + 2 := by simp [List.length_append]
      have hmod0 : ∀ t, t % ([false] ++ w ++ [true]).length = w.length + 1 →
          (t + 1) % ([false] ++ w ++ [true]).length = 0 := by
        intro t ht
        rw [Nat.add_mod, ht, hN_eq]
        simp [Nat.mod_eq_of_lt (by omega : 1 < w.length + 2), Nat.mod_self]
      have hmod_last : ∀ t, (t + 1) % ([false] ++ w ++ [true]).length = 0 →
          t % ([false] ++ w ++ [true]).length = w.length + 1 := by
        intro t ht
        have hadd := Nat.add_mod t 1 ([false] ++ w ++ [true]).length
        rw [ht] at hadd
        have ht_lt := Nat.mod_lt t (by omega : 0 < ([false] ++ w ++ [true]).length)
        rw [Nat.mod_eq_of_lt (by omega : 1 < ([false] ++ w ++ [true]).length)] at hadd
        by_cases hltN : t % ([false] ++ w ++ [true]).length + 1 < ([false] ++ w ++ [true]).length
        · rw [Nat.mod_eq_of_lt hltN] at hadd; omega
        · omega
      by_cases h1 : (e + 1) % ([false] ++ w ++ [true]).length = w.length + 1
      · have h0 : e % ([false] ++ w ++ [true]).length ≠ w.length + 1 := by
          intro h0eq; have := hmod0 e h0eq; omega
        simp only [h1, h0, ↓reduceIte]
        have ha := (hget_wrap true false w (w.length + 1) (by simp [List.length_append])).2.1 rfl
        have hb := (hget_wrap false true w (w.length + 1) (by simp [List.length_append])).2.1 rfl
        simp only [ha, hb, boolInt]; decide
      · by_cases h0 : e % ([false] ++ w ++ [true]).length = w.length + 1
        · have hz := hmod0 e h0
          have hne0 : (0 : Nat) ≠ w.length + 1 := by omega
          simp only [h1, h0, ↓reduceIte, hz, hne0]
          have ha := (hget_wrap true false w 0 (by simp [List.length_append])).1 rfl
          have hb := (hget_wrap false true w 0 (by simp [List.length_append])).1 rfl
          simp only [ha, hb, boolInt]; decide
        · have hnz : (e + 1) % ([false] ++ w ++ [true]).length ≠ 0 :=
            fun hz => h0 (hmod_last e hz)
          simp only [h1, h0, ↓reduceIte]
          let idx := (e + 1) % ([false] ++ w ++ [true]).length
          have hidx_lt : idx < ([false] ++ w ++ [true]).length := Nat.mod_lt _ (by omega)
          have hidx_lta : idx < ([true] ++ w ++ [false]).length := by
            simp [List.length_append] at hidx_lt ⊢; omega
          have ga := (hget_wrap true false w idx hidx_lta).2.2 hnz h1
          have gb := (hget_wrap false true w idx hidx_lt).2.2 hnz h1
          rw [ga, gb]; omega
    | wrap_01 w =>
      refine hstep_flow (w.length + 1) 1 (by simp [List.length_append]) rfl ?_
      intro e
      have hN_eq : ([true] ++ w ++ [false]).length = w.length + 2 := by simp [List.length_append]
      have hmod0 : ∀ t, t % ([true] ++ w ++ [false]).length = w.length + 1 →
          (t + 1) % ([true] ++ w ++ [false]).length = 0 := by
        intro t ht
        rw [Nat.add_mod, ht, hN_eq]
        simp [Nat.mod_eq_of_lt (by omega : 1 < w.length + 2), Nat.mod_self]
      have hmod_last : ∀ t, (t + 1) % ([true] ++ w ++ [false]).length = 0 →
          t % ([true] ++ w ++ [false]).length = w.length + 1 := by
        intro t ht
        have hadd := Nat.add_mod t 1 ([true] ++ w ++ [false]).length
        rw [ht] at hadd
        have ht_lt := Nat.mod_lt t (by omega : 0 < ([true] ++ w ++ [false]).length)
        rw [Nat.mod_eq_of_lt (by omega : 1 < ([true] ++ w ++ [false]).length)] at hadd
        by_cases hltN : t % ([true] ++ w ++ [false]).length + 1 < ([true] ++ w ++ [false]).length
        · rw [Nat.mod_eq_of_lt hltN] at hadd; omega
        · omega
      by_cases h1 : (e + 1) % ([true] ++ w ++ [false]).length = w.length + 1
      · have h0 : e % ([true] ++ w ++ [false]).length ≠ w.length + 1 := by
          intro h0eq; have := hmod0 e h0eq; omega
        simp only [h1, h0, ↓reduceIte]
        have ha := (hget_wrap false true w (w.length + 1) (by simp [List.length_append])).2.1 rfl
        have hb := (hget_wrap true false w (w.length + 1) (by simp [List.length_append])).2.1 rfl
        simp only [ha, hb, boolInt]; decide
      · by_cases h0 : e % ([true] ++ w ++ [false]).length = w.length + 1
        · have hz := hmod0 e h0
          have hne0 : (0 : Nat) ≠ w.length + 1 := by omega
          simp only [h1, h0, ↓reduceIte, hz, hne0]
          have ha := (hget_wrap false true w 0 (by simp [List.length_append])).1 rfl
          have hb := (hget_wrap true false w 0 (by simp [List.length_append])).1 rfl
          simp only [ha, hb, boolInt]; decide
        · have hnz : (e + 1) % ([true] ++ w ++ [false]).length ≠ 0 :=
            fun hz => h0 (hmod_last e hz)
          simp only [h1, h0, ↓reduceIte]
          let idx := (e + 1) % ([true] ++ w ++ [false]).length
          have hidx_lt : idx < ([true] ++ w ++ [false]).length := Nat.mod_lt _ (by omega)
          have hidx_lta : idx < ([false] ++ w ++ [true]).length := by
            simp [List.length_append] at hidx_lt ⊢; omega
          have ga := (hget_wrap false true w idx hidx_lta).2.2 hnz h1
          have gb := (hget_wrap true false w idx hidx_lt).2.2 hnz h1
          rw [ga, gb]; omega

private theorem repeatWord_getElem (q : Nat) (w : List Bool) (j : Nat) (_hw : 0 < w.length)
    (hj : j < (repeatWord q w).length) :
    (repeatWord q w)[j]! = w[j % w.length]! := by
  induction q generalizing j with
  | zero => simp [repeatWord] at hj
  | succ q ih =>
    simp only [repeatWord] at hj ⊢
    by_cases hjw : j < w.length
    · have hj_mod : j % w.length = j := Nat.mod_eq_of_lt hjw
      rw [hj_mod, getElem!_pos (w ++ repeatWord q w) j hj, List.getElem_append_left hjw, getElem!_pos w j hjw]
    · have hj_ge : w.length ≤ j := by omega
      have hlen_rem : j - w.length < (repeatWord q w).length := by
        simp [List.length_append] at hj; omega
      have hsub_mod : (j - w.length) % w.length = j % w.length := by
        have : j = (j - w.length) + 1 * w.length := by omega
        conv => rhs; arg 1; rw [this]
        rw [Nat.add_mul_mod_self_right]
      rw [getElem!_pos (w ++ repeatWord q w) j hj, List.getElem_append_right hj_ge,
          ← getElem!_pos (repeatWord q w) (j - w.length) hlen_rem,
          ih (j - w.length) hlen_rem, hsub_mod]

private theorem sumAbsNat_period_le (p q : Nat) (phi : Nat → Int)
    (hper : ∀ e, phi (e + p) = phi e) :
    q * sumAbsNat p phi = sumAbsNat (q * p) phi := by
  induction q with
  | zero => simp [sumAbsNat]
  | succ q ih =>
    have hsplit : ∀ m, sumAbsNat (q * p + m) phi = sumAbsNat (q * p) phi + sumAbsNat m phi := by
      intro m
      induction m with
      | zero => simp [sumAbsNat]
      | succ m ihm =>
        have hper_m : phi (q * p + m) = phi m := by
          have : ∀ t x, phi (t * p + x) = phi x := by
            intro t
            induction t with
            | zero => intro x; simp
            | succ t iht =>
              intro x
              rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm p x, ← Nat.add_assoc, hper, iht]
          exact this q m
        change sumAbsNat (q * p + m) phi + Int.natAbs (phi (q * p + m)) =
          sumAbsNat (q * p) phi + (sumAbsNat m phi + Int.natAbs (phi m))
        rw [ihm, hper_m, Nat.add_assoc]
    rw [Nat.succ_mul q p, hsplit p, Nat.succ_mul q (sumAbsNat p phi), ih]

private def minNonnegIdx (phi : Nat → Int) : Nat → Option Nat
  | 0 => none
  | n + 1 =>
    if 0 ≤ phi n then
      match minNonnegIdx phi n with
      | none => some n
      | some m => if phi n ≤ phi m then some n else some m
    else minNonnegIdx phi n

private theorem minNonnegIdx_spec (phi : Nat → Int) :
    ∀ n : Nat,
      (∀ m : Nat, minNonnegIdx phi n = some m →
        m < n ∧ 0 ≤ phi m ∧ ∀ t < n, 0 ≤ phi t → phi m ≤ phi t) ∧
      (minNonnegIdx phi n = none → ∀ t < n, phi t < 0) := by
  intro n
  induction n with
  | zero => simp [minNonnegIdx]
  | succ n ih =>
    unfold minNonnegIdx
    by_cases hn : 0 ≤ phi n
    · simp only [hn, ↓reduceIte]
      cases hm : minNonnegIdx phi n with
      | none =>
        constructor
        · intro m hmeq
          injection hmeq with hmn
          subst hmn
          refine ⟨Nat.lt_succ_self n, hn, fun t ht htp => ?_⟩
          by_cases htn : t = n
          · subst htn; exact Int.le_refl _
          · exfalso; have := ih.2 hm t (by omega); omega
        · intro h; simp at h
      | some m0 =>
        obtain ⟨hm0_lt, hm0_nn, hm0_min⟩ := ih.1 m0 hm
        by_cases hle : phi n ≤ phi m0
        · simp only [hle, ↓reduceIte]
          constructor
          · intro m hmeq
            injection hmeq with hmn
            subst hmn
            refine ⟨Nat.lt_succ_self n, hn, fun t ht htp => ?_⟩
            by_cases htn : t = n
            · subst htn; exact Int.le_refl _
            · exact Int.le_trans hle (hm0_min t (by omega) htp)
          · intro h; simp at h
        · simp only [hle, ↓reduceIte]
          constructor
          · intro m hmeq
            injection hmeq with hmm0
            subst hmm0
            refine ⟨Nat.lt_succ_of_lt hm0_lt, hm0_nn, fun t ht htp => ?_⟩
            by_cases htn : t = n
            · subst htn; omega
            · exact hm0_min t (by omega) htp
          · intro h; simp at h
    · simp only [hn, ↓reduceIte]
      constructor
      · intro m hmeq
        obtain ⟨h1, h2, h3⟩ := ih.1 m hmeq
        refine ⟨Nat.lt_succ_of_lt h1, h2, fun t ht htp => ?_⟩
        by_cases htn : t = n
        · subst htn; omega
        · exact h3 t (by omega) htp
      · intro hnone t ht
        by_cases htn : t = n
        · subst htn; omega
        · exact ih.2 hnone t (by omega)

private def maxNonposIdx (phi : Nat → Int) : Nat → Option Nat
  | 0 => none
  | n + 1 =>
    if phi n ≤ 0 then
      match maxNonposIdx phi n with
      | none => some n
      | some m => if phi m ≤ phi n then some n else some m
    else maxNonposIdx phi n

private theorem maxNonposIdx_spec (phi : Nat → Int) :
    ∀ n : Nat,
      (∀ m : Nat, maxNonposIdx phi n = some m →
        m < n ∧ phi m ≤ 0 ∧ ∀ t < n, phi t ≤ 0 → phi t ≤ phi m) ∧
      (maxNonposIdx phi n = none → ∀ t < n, 0 < phi t) := by
  intro n
  induction n with
  | zero => simp [maxNonposIdx]
  | succ n ih =>
    unfold maxNonposIdx
    by_cases hn : phi n ≤ 0
    · simp only [hn, ↓reduceIte]
      cases hm : maxNonposIdx phi n with
      | none =>
        constructor
        · intro m hmeq
          injection hmeq with hmn
          subst hmn
          refine ⟨Nat.lt_succ_self n, hn, fun t ht htp => ?_⟩
          by_cases htn : t = n
          · subst htn; exact Int.le_refl _
          · exfalso; have := ih.2 hm t (by omega); omega
        · intro h; simp at h
      | some m0 =>
        obtain ⟨hm0_lt, hm0_np, hm0_max⟩ := ih.1 m0 hm
        by_cases hle : phi m0 ≤ phi n
        · simp only [hle, ↓reduceIte]
          constructor
          · intro m hmeq
            injection hmeq with hmn
            subst hmn
            refine ⟨Nat.lt_succ_self n, hn, fun t ht htp => ?_⟩
            by_cases htn : t = n
            · subst htn; exact Int.le_refl _
            · exact Int.le_trans (hm0_max t (by omega) htp) hle
          · intro h; simp at h
        · simp only [hle, ↓reduceIte]
          constructor
          · intro m hmeq
            injection hmeq with hmm0
            subst hmm0
            refine ⟨Nat.lt_succ_of_lt hm0_lt, hm0_np, fun t ht htp => ?_⟩
            by_cases htn : t = n
            · subst htn; omega
            · exact hm0_max t (by omega) htp
          · intro h; simp at h
    · simp only [hn, ↓reduceIte]
      constructor
      · intro m hmeq
        obtain ⟨h1, h2, h3⟩ := ih.1 m hmeq
        refine ⟨Nat.lt_succ_of_lt h1, h2, fun t ht htp => ?_⟩
        by_cases htn : t = n
        · subst htn; omega
        · exact h3 t (by omega) htp
      · intro hnone t ht
        by_cases htn : t = n
        · subst htn; omega
        · exact ih.2 hnone t (by omega)

private def countPredNat (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countPredNat P n + (if P n then 1 else 0)

private theorem countPredNat_split (P : Nat → Bool) (n : Nat) :
    countPredNat P n + countPredNat (fun t => !P t) n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [countPredNat]
    by_cases hp : P n = true <;> simp [hp] <;> omega

private theorem countPredNat_mono (P Q : Nat → Bool) (hPQ : ∀ t, P t = true → Q t = true) :
    ∀ n : Nat, countPredNat P n ≤ countPredNat Q n := by
  intro n
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [countPredNat]
    by_cases hp : P n = true
    · have hq := hPQ n hp
      simp only [hp, hq, ↓reduceIte]
      omega
    · have hp_f : P n = false := by cases h : P n <;> simp_all
      simp only [hp_f, Bool.false_eq_true, ↓reduceIte]
      by_cases hq : Q n = true <;> simp [hq] <;> omega

private theorem exists_median_shift_le (p : Nat) (hp : 1 ≤ p) (phi : Nat → Int) :
    ∃ j0 : Nat, j0 < p ∧ sumAbsNat p (fun t => phi t - phi j0) ≤ sumAbsNat p phi := by
  let cNeg := countPredNat (fun t => decide (phi t < 0)) p
  let cNonneg := countPredNat (fun t => decide (0 ≤ phi t)) p
  let cPos := countPredNat (fun t => decide (0 < phi t)) p
  let cNonpos := countPredNat (fun t => decide (phi t ≤ 0)) p
  have hsp1 : cNeg + cNonneg = p := by
    have h := countPredNat_split (fun t => decide (phi t < 0)) p
    have hinv : (fun t => !decide (phi t < 0)) = (fun t => decide (0 ≤ phi t)) := by
      funext t; by_cases ht : phi t < 0 <;> simp [ht] <;> omega
    rwa [hinv] at h
  have hsp2 : cPos + cNonpos = p := by
    have h := countPredNat_split (fun t => decide (0 < phi t)) p
    have hinv : (fun t => !decide (0 < phi t)) = (fun t => decide (phi t ≤ 0)) := by
      funext t; by_cases ht : 0 < phi t <;> simp [ht] <;> omega
    rwa [hinv] at h
  have hle_np : cNeg ≤ cNonpos := countPredNat_mono _ _ (fun t ht => by
    simp at ht ⊢; omega) p
  have hle_pn : cPos ≤ cNonneg := countPredNat_mono _ _ (fun t ht => by
    simp at ht ⊢; omega) p
  by_cases hneg_le : cNeg ≤ cNonneg
  · have hnn_pos : 0 < cNonneg := by omega
    cases hm : minNonnegIdx phi p with
    | none =>
      exfalso
      have hall := (minNonnegIdx_spec phi p).2 hm
      have hz : cNonneg = 0 := by
        have hzero : ∀ n, (∀ t < n, phi t < 0) → countPredNat (fun t => decide (0 ≤ phi t)) n = 0 := by
          intro n hn
          induction n with
          | zero => rfl
          | succ n ihn =>
            simp only [countPredNat]
            have htn := hn n (Nat.lt_succ_self n)
            have hdec : decide (0 ≤ phi n) = false := decide_eq_false (by omega)
            simp only [hdec, Bool.false_eq_true, ↓reduceIte]
            exact ihn (fun t ht => hn t (Nat.lt_succ_of_lt ht))
        exact hzero p hall
      omega
    | some j0 =>
      obtain ⟨hj0_lt, hj0_nn, hj0_min⟩ := (minNonnegIdx_spec phi p).1 j0 hm
      let M := phi j0
      have hstep : ∀ n : Nat, n ≤ p →
          sumAbsNat n (fun t => phi t - M) + Int.natAbs M * countPredNat (fun t => decide (0 ≤ phi t)) n ≤
          sumAbsNat n phi + Int.natAbs M * countPredNat (fun t => decide (phi t < 0)) n := by
        intro n hn
        induction n with
        | zero => simp [sumAbsNat, countPredNat]
        | succ m ihm =>
          have ih' := ihm (by omega)
          simp only [sumAbsNat, countPredNat]
          by_cases hm_nn : 0 ≤ phi m
          · have hM_le : M ≤ phi m := hj0_min m (by omega) hm_nn
            have h1 : decide (0 ≤ phi m) = true := decide_eq_true hm_nn
            have h2 : decide (phi m < 0) = false := decide_eq_false (by omega)
            simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
            have habs : Int.natAbs (phi m - M) + Int.natAbs M = Int.natAbs (phi m) := by omega
            rw [Nat.mul_add, Nat.mul_one]
            omega
          · have h1 : decide (0 ≤ phi m) = false := decide_eq_false hm_nn
            have h2 : decide (phi m < 0) = true := decide_eq_true (by omega)
            simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
            have habs : Int.natAbs (phi m - M) = Int.natAbs (phi m) + Int.natAbs M := by omega
            rw [Nat.mul_add, Nat.mul_one]
            omega
      have hfin := hstep p (Nat.le_refl p)
      have hmul : Int.natAbs M * cNeg ≤ Int.natAbs M * cNonneg := Nat.mul_le_mul_left _ hneg_le
      refine ⟨j0, hj0_lt, ?_⟩
      change sumAbsNat p (fun t => phi t - M) ≤ sumAbsNat p phi
      change sumAbsNat p (fun t => phi t - M) + Int.natAbs M * cNonneg ≤
        sumAbsNat p phi + Int.natAbs M * cNeg at hfin
      omega
  · have hpos_le : cPos ≤ cNonpos := by omega
    cases hm : maxNonposIdx phi p with
    | none =>
      exfalso
      have hall := (maxNonposIdx_spec phi p).2 hm
      have hnp_pos : 0 < cNonpos := by omega
      have hz : cNonpos = 0 := by
        have hzero : ∀ n, (∀ t < n, 0 < phi t) → countPredNat (fun t => decide (phi t ≤ 0)) n = 0 := by
          intro n hn
          induction n with
          | zero => rfl
          | succ n ihn =>
            simp only [countPredNat]
            have htn := hn n (Nat.lt_succ_self n)
            have hdec : decide (phi n ≤ 0) = false := decide_eq_false (by omega)
            simp only [hdec, Bool.false_eq_true, ↓reduceIte]
            exact ihn (fun t ht => hn t (Nat.lt_succ_of_lt ht))
        exact hzero p hall
      omega
    | some j0 =>
      obtain ⟨hj0_lt, hj0_np, hj0_max⟩ := (maxNonposIdx_spec phi p).1 j0 hm
      let M := phi j0
      have hstep : ∀ n : Nat, n ≤ p →
          sumAbsNat n (fun t => phi t - M) + Int.natAbs M * countPredNat (fun t => decide (phi t ≤ 0)) n ≤
          sumAbsNat n phi + Int.natAbs M * countPredNat (fun t => decide (0 < phi t)) n := by
        intro n hn
        induction n with
        | zero => simp [sumAbsNat, countPredNat]
        | succ m ihm =>
          have ih' := ihm (by omega)
          simp only [sumAbsNat, countPredNat]
          by_cases hm_np : phi m ≤ 0
          · have hle_M : phi m ≤ M := hj0_max m (by omega) hm_np
            have h1 : decide (phi m ≤ 0) = true := decide_eq_true hm_np
            have h2 : decide (0 < phi m) = false := decide_eq_false (by omega)
            simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
            have habs : Int.natAbs (phi m - M) + Int.natAbs M = Int.natAbs (phi m) := by omega
            rw [Nat.mul_add, Nat.mul_one]
            omega
          · have h1 : decide (phi m ≤ 0) = false := decide_eq_false hm_np
            have h2 : decide (0 < phi m) = true := decide_eq_true (by omega)
            simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
            have habs : Int.natAbs (phi m - M) = Int.natAbs (phi m) + Int.natAbs M := by omega
            rw [Nat.mul_add, Nat.mul_one]
            omega
      have hfin := hstep p (Nat.le_refl p)
      have hmul : Int.natAbs M * cPos ≤ Int.natAbs M * cNonpos := Nat.mul_le_mul_left _ hpos_le
      refine ⟨j0, hj0_lt, ?_⟩
      change sumAbsNat p (fun t => phi t - M) ≤ sumAbsNat p phi
      change sumAbsNat p (fun t => phi t - M) + Int.natAbs M * cNonpos ≤
        sumAbsNat p phi + Int.natAbs M * cPos at hfin
      omega

private theorem sumAbsNat_rot_eq (p off : Nat) (f : Nat → Int) (hper : ∀ e, f (e + p) = f e)
    (hp : 1 ≤ p) :
    sumAbsNat p (fun t => f (off + t)) = sumAbsNat p f := by
  have hper_mod : ∀ e, f (e % p) = f e := by
    intro e
    have heq : (e / p) * p + e % p = e := by
      have := Nat.div_add_mod e p; rw [Nat.mul_comm] at this; exact this
    have hmul : ∀ q x, f (q * p + x) = f x := by
      intro q
      induction q with
      | zero => intro x; simp
      | succ q ih =>
        intro x
        rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm p x, ← Nat.add_assoc, hper, ih]
    conv => rhs; rw [← heq, hmul]
  let o := off % p
  have ho : o < p := Nat.mod_lt off hp
  have hsplit : ∀ m, sumAbsNat (p - o + m) f = sumAbsNat (p - o) f + sumAbsNat m (fun t => f (p - o + t)) := by
    intro m
    induction m with
    | zero => simp [sumAbsNat]
    | succ m ih =>
      change sumAbsNat (p - o + m) f + Int.natAbs (f (p - o + m)) =
        sumAbsNat (p - o) f + (sumAbsNat m (fun t => f (p - o + t)) + Int.natAbs (f (p - o + m)))
      rw [ih, Nat.add_assoc]
  have hsplit2 : ∀ (g : Nat → Int) a b,
      sumAbsNat (a + b) g = sumAbsNat a g + sumAbsNat b (fun t => g (a + t)) := by
    intro g a b
    induction b with
    | zero => simp [sumAbsNat]
    | succ b ih =>
      change sumAbsNat (a + b) g + Int.natAbs (g (a + b)) =
        sumAbsNat a g + (sumAbsNat b (fun t => g (a + t)) + Int.natAbs (g (a + b)))
      rw [ih, Nat.add_assoc]
  have hp_eq1 : sumAbsNat p f = sumAbsNat o f + sumAbsNat (p - o) (fun t => f (o + t)) := by
    conv => lhs; rw [show p = o + (p - o) by omega, hsplit2 f o (p - o)]
  have hshift : sumAbsNat o f = sumAbsNat o (fun t => f (p + t)) := by
    have hcongr : ∀ m, (∀ t < m, f t = f (p + t)) → sumAbsNat m f = sumAbsNat m (fun t => f (p + t)) := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ih =>
        simp only [sumAbsNat]
        rw [ih (fun t ht => hm t (Nat.lt_succ_of_lt ht)), hm m (Nat.lt_succ_self m)]
    exact hcongr o fun t _ => by rw [Nat.add_comm p t, hper t]
  have hrhs : sumAbsNat p (fun t => f (off + t)) =
      sumAbsNat (p - o) (fun t => f (o + t)) + sumAbsNat o (fun t => f (p + t)) := by
    have hcongr : ∀ m (g1 g2 : Nat → Int), (∀ t < m, g1 t = g2 t) → sumAbsNat m g1 = sumAbsNat m g2 := by
      intro m g1 g2 hg
      induction m with
      | zero => rfl
      | succ m ih =>
        simp only [sumAbsNat]
        rw [ih (fun t ht => hg t (Nat.lt_succ_of_lt ht)), hg m (Nat.lt_succ_self m)]
    have h1 : sumAbsNat p (fun t => f (off + t)) = sumAbsNat p (fun t => f (o + t)) := by
      apply hcongr p
      intro t _
      rw [← hper_mod (off + t), ← hper_mod (o + t), Nat.add_mod off t p, Nat.add_mod o t p,
          show o % p = off % p from Nat.mod_mod off p]
    rw [h1]
    conv => lhs; rw [show p = (p - o) + o by omega, hsplit2 (fun t => f (o + t)) (p - o) o]
    congr 1
    apply hcongr o
    intro t _
    congr 1; omega
  rw [hrhs, ← hshift, hp_eq1, Nat.add_comm]

private theorem ones_take_succ_eq (w : List Bool) (n : Nat) (hn : n < w.length) :
    ones (w.take (n + 1)) = ones (w.take n) + (if w[n] then 1 else 0) := by
  induction w generalizing n with
  | nil => simp at hn
  | cons b rest ih =>
    cases n with
    | zero =>
      simp only [List.take_succ_cons, List.take_zero, ones, List.getElem_cons_zero]
      cases b <;> simp [ones]
    | succ n' =>
      simp only [List.take_succ_cons, List.getElem_cons_succ]
      have hn' : n' < rest.length := by simp at hn; omega
      cases b <;> simp only [ones] <;> rw [ih n' hn'] <;> omega

private theorem ones_take_lt_iff_index_le (u : List Bool) (t m : Nat)
    (_ht : t < u.length) (hm : m < (oneIndices u).length) :
    m < ones (u.take (t + 1)) ↔ (oneIndices u)[m] ≤ t := by
  have htake := oneIndices_take_count_eq u m hm
  have hle_len := oneIndices_mem_lt_length 0 u (oneIndices u)[m] (List.getElem_mem hm)
  rw [Nat.zero_add] at hle_len
  have hget := getElem_oneIndices_spec u m hm
  constructor
  · intro hlt
    apply Classical.byContradiction
    intro hgt
    have hsub : t + 1 ≤ (oneIndices u)[m] := by omega
    have hpref : u.take (t + 1) = (u.take (oneIndices u)[m]).take (t + 1) := by
      rw [List.take_take]; congr 1; omega
    have hmono : ∀ (a : List Bool) (k : Nat), ones (a.take k) ≤ ones a := by
      intro a k
      induction a generalizing k with
      | nil => simp [ones]
      | cons b rest ih =>
        cases k with
        | zero => simp [ones]
        | succ k' =>
          simp only [List.take_succ_cons, ones]
          have := ih k'
          cases b with | false => simp [ones]; omega | true => simp [ones]; omega
    have hle1 : ones (u.take (t + 1)) ≤ ones (u.take (oneIndices u)[m]) := by
      rw [hpref]; exact hmono _ _
    omega
  · intro hle
    have hmono_take : ∀ (a : List Bool) (k1 k2 : Nat), k1 ≤ k2 → ones (a.take k1) ≤ ones (a.take k2) := by
      intro a k1 k2 h12
      induction a generalizing k1 k2 with
      | nil => simp [ones]
      | cons b rest ih =>
        cases k1 with
        | zero => simp [ones]
        | succ k1' =>
          cases k2 with
          | zero => omega
          | succ k2' =>
            simp only [List.take_succ_cons, ones]
            have := ih k1' k2' (by omega)
            cases b with | false => simp [ones]; omega | true => simp [ones]; omega
    have hs := ones_take_succ_eq u (oneIndices u)[m] hle_len
    rw [htake.1, hget] at hs
    simp only [↓reduceIte] at hs
    have hle2 := hmono_take u ((oneIndices u)[m] + 1) (t + 1) (by omega)
    rw [hs] at hle2
    omega

private def sumMNat (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => sumMNat k f + f k

private theorem sum_take_diff_eq_l1Dist (u v : List Bool)
    (hl : u.length = v.length) (ho : ones u = ones v) :
    sumAbsNat u.length (fun t => (ones (u.take (t + 1)) : Int) - (ones (v.take (t + 1)) : Int)) =
      l1DistNat (oneIndices u) (oneIndices v) := by
  let p := u.length
  let r := ones u
  have hiu_len : (oneIndices u).length = r := oneIndices_length u
  have hiv_len : (oneIndices v).length = r := by rw [oneIndices_length, ← ho]
  let ind : Nat → Nat → Nat := fun m t =>
    if ((oneIndices u)[m]! ≤ t ↔ ¬ ((oneIndices v)[m]! ≤ t)) then 1 else 0
  have hsum_comm : ∀ a b (f : Nat → Nat → Nat),
      sumMNat a (fun t => sumMNat b (fun m => f m t)) = sumMNat b (fun m => sumMNat a (fun t => f m t)) := by
    intro a b f
    induction a with
    | zero =>
      simp only [sumMNat]
      induction b with
      | zero => rfl
      | succ b ihb => simp only [sumMNat, ← ihb, Nat.add_zero]
    | succ a iha =>
      simp only [sumMNat, iha]
      have hadd : ∀ k (g1 g2 : Nat → Nat),
          sumMNat k g1 + sumMNat k g2 = sumMNat k (fun m => g1 m + g2 m) := by
        intro k g1 g2
        induction k with
        | zero => rfl
        | succ k ihk => simp only [sumMNat, ← ihk]; omega
      exact hadd b _ _
  have hrow_t : ∀ t < p,
      Int.natAbs ((ones (u.take (t + 1)) : Int) - (ones (v.take (t + 1)) : Int)) =
        sumMNat r (fun m => ind m t) := by
    intro t ht
    have hones_le : ∀ (w : List Bool) (k : Nat), ones (w.take k) ≤ ones w := by
      intro w k
      induction w generalizing k with
      | nil => simp [ones]
      | cons b rest ih =>
        cases k with
        | zero => simp [ones]
        | succ k' =>
          simp only [List.take_succ_cons, ones]
          have := ih k'
          cases b with | false => simp [ones]; omega | true => simp [ones]; omega
    have hau : ones (u.take (t + 1)) ≤ r := hones_le u (t + 1)
    have hbv : ones (v.take (t + 1)) ≤ r := by dsimp [r]; rw [ho]; exact hones_le v (t + 1)
    have hdiff_ind : ∀ (n x y : Nat), x ≤ n → y ≤ n →
        Int.natAbs ((x : Int) - (y : Int)) =
          sumMNat n (fun m => if (m < x ↔ ¬ m < y) then 1 else 0) := by
      intro n
      induction n with
      | zero =>
        intro x y hx hy
        have hx0 : x = 0 := by omega
        have hy0 : y = 0 := by omega
        subst hx0; subst hy0; rfl
      | succ n ihn =>
        intro x y hx hy
        by_cases hxn : x = n + 1
        · subst hxn
          by_cases hyn : y = n + 1
          · subst hyn
            have h1 := ihn n n (Nat.le_refl n) (Nat.le_refl n)
            simp only [sumMNat]
            have hf : ¬ (n < n + 1 ↔ ¬ n < n + 1) := by omega
            simp only [hf, ↓reduceIte, Nat.add_zero]
            have hcongr : ∀ k, k ≤ n →
                sumMNat k (fun m => if (m < n + 1 ↔ ¬ m < n + 1) then 1 else 0) =
                  sumMNat k (fun m => if (m < n ↔ ¬ m < n) then 1 else 0) := by
              intro k hk
              induction k with
              | zero => rfl
              | succ k ihk =>
                simp only [sumMNat, ihk (by omega)]
                have hm : k < n := by omega
                have hk1 : k < n + 1 := by omega
                simp [hm, hk1]
            rw [hcongr n (Nat.le_refl n), ← h1]
            simp
          · have hy_le : y ≤ n := by omega
            have h1 := ihn n y (Nat.le_refl n) hy_le
            simp only [sumMNat]
            have ht_n : (n < n + 1 ↔ ¬ n < y) := by omega
            simp only [ht_n, ↓reduceIte]
            have hcongr : ∀ k, k ≤ n →
                sumMNat k (fun m => if (m < n + 1 ↔ ¬ m < y) then 1 else 0) =
                  sumMNat k (fun m => if (m < n ↔ ¬ m < y) then 1 else 0) := by
              intro k hk
              induction k with
              | zero => rfl
              | succ k ihk =>
                simp only [sumMNat, ihk (by omega)]
                have hm : k < n := by omega
                have hk1 : k < n + 1 := by omega
                simp [hm, hk1]
            rw [hcongr n (Nat.le_refl n), ← h1]
            omega
        · by_cases hyn : y = n + 1
          · subst hyn
            have hx_le : x ≤ n := by omega
            have h1 := ihn x n hx_le (Nat.le_refl n)
            simp only [sumMNat]
            have ht_n : (n < x ↔ ¬ n < n + 1) := by omega
            simp only [ht_n, ↓reduceIte]
            have hcongr : ∀ k, k ≤ n →
                sumMNat k (fun m => if (m < x ↔ ¬ m < n + 1) then 1 else 0) =
                  sumMNat k (fun m => if (m < x ↔ ¬ m < n) then 1 else 0) := by
              intro k hk
              induction k with
              | zero => rfl
              | succ k ihk =>
                simp only [sumMNat, ihk (by omega)]
                have hm : k < n := by omega
                have hk1 : k < n + 1 := by omega
                simp [hm, hk1]
            rw [hcongr n (Nat.le_refl n), ← h1]
            omega
          · have hx_le : x ≤ n := by omega
            have hy_le : y ≤ n := by omega
            have h1 := ihn x y hx_le hy_le
            simp only [sumMNat]
            have hf_n : ¬ (n < x ↔ ¬ n < y) := by omega
            simp only [hf_n, ↓reduceIte, Nat.add_zero]
            exact h1
    rw [hdiff_ind r _ _ hau hbv]
    have hcongr : ∀ k, k ≤ r →
        sumMNat k (fun m => if (m < ones (u.take (t + 1)) ↔ ¬ m < ones (v.take (t + 1))) then 1 else 0) =
          sumMNat k (fun m => ind m t) := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ihk =>
        simp only [sumMNat, ihk (by omega)]
        congr 1
        have hkm_u : k < (oneIndices u).length := by omega
        have hkm_v : k < (oneIndices v).length := by omega
        have htv : t < v.length := by omega
        have h1 := ones_take_lt_iff_index_le u t k ht hkm_u
        have h2 := ones_take_lt_iff_index_le v t k htv hkm_v
        simp only [ind]
        rw [getElem!_pos (oneIndices u) k hkm_u, getElem!_pos (oneIndices v) k hkm_v]
        by_cases hA : (oneIndices u)[k] ≤ t <;> by_cases hB : (oneIndices v)[k] ≤ t
        · have : k < ones (u.take (t + 1)) := h1.mpr hA
          have : k < ones (v.take (t + 1)) := h2.mpr hB
          simp [*]
        · have : k < ones (u.take (t + 1)) := h1.mpr hA
          have : ¬ k < ones (v.take (t + 1)) := fun h => hB (h2.mp h)
          simp [*]
        · have : ¬ k < ones (u.take (t + 1)) := fun h => hA (h1.mp h)
          have : k < ones (v.take (t + 1)) := h2.mpr hB
          simp [*]
        · have : ¬ k < ones (u.take (t + 1)) := fun h => hA (h1.mp h)
          have : ¬ k < ones (v.take (t + 1)) := fun h => hB (h2.mp h)
          simp [*]
    exact hcongr r (Nat.le_refl r)
  have hsum_abs_eq :
      sumAbsNat p (fun t => (ones (u.take (t + 1)) : Int) - (ones (v.take (t + 1)) : Int)) =
        sumMNat p (fun t => sumMNat r (fun m => ind m t)) := by
    have hrec : ∀ n, n ≤ p →
        sumAbsNat n (fun t => (ones (u.take (t + 1)) : Int) - (ones (v.take (t + 1)) : Int)) =
          sumMNat n (fun t => sumMNat r (fun m => ind m t)) := by
      intro n hn
      induction n with
      | zero => rfl
      | succ n ihn =>
        simp only [sumAbsNat, sumMNat]
        rw [ihn (by omega), hrow_t n (by omega)]
    exact hrec p (Nat.le_refl p)
  have hcol_m : ∀ m < r, sumMNat p (fun t => ind m t) =
      if (oneIndices u)[m]! ≤ (oneIndices v)[m]! then (oneIndices v)[m]! - (oneIndices u)[m]!
      else (oneIndices u)[m]! - (oneIndices v)[m]! := by
    intro m hm
    have hmu : m < (oneIndices u).length := by omega
    have hmv : m < (oneIndices v).length := by omega
    have ha_lt : (oneIndices u)[m]! < p := by
      rw [getElem!_pos (oneIndices u) m hmu]
      simpa using oneIndices_mem_lt_length 0 u _ (List.getElem_mem hmu)
    have hb_lt : (oneIndices v)[m]! < p := by
      rw [getElem!_pos (oneIndices v) m hmv]
      have := oneIndices_mem_lt_length 0 v _ (List.getElem_mem hmv)
      omega
    have hcount : ∀ n a b : Nat, a ≤ n → b ≤ n →
        sumMNat n (fun t => if (a ≤ t ↔ ¬ b ≤ t) then 1 else 0) =
          if a ≤ b then b - a else a - b := by
      have hgen : ∀ k a b : Nat,
          sumMNat k (fun t => if (a ≤ t ↔ ¬ b ≤ t) then 1 else 0) =
            if a ≤ b then (if k ≤ a then 0 else if k ≤ b then k - a else b - a)
            else (if k ≤ b then 0 else if k ≤ a then k - b else a - b) := by
        intro k a b
        induction k with
        | zero => simp [sumMNat]
        | succ k ihk =>
          simp only [sumMNat, ihk]
          have hstep : ∀ x y : Nat, x ≤ y →
              (if k ≤ x then 0 else if k ≤ y then k - x else y - x) + (if (x ≤ k ↔ ¬ y ≤ k) then 1 else 0) =
                (if k + 1 ≤ x then 0 else if k + 1 ≤ y then k + 1 - x else y - x) := by
            intro x y hxy
            by_cases hxk : x ≤ k <;> by_cases hyk : y ≤ k
            · have hc : ¬ (x ≤ k ↔ ¬ y ≤ k) := fun h => h.mp hxk hyk
              rw [if_neg hc, Nat.add_zero]
              by_cases hkx0 : k ≤ x <;> by_cases hky0 : k ≤ y
              · have hkx1 : ¬ k + 1 ≤ x := by omega
                have hky1 : ¬ k + 1 ≤ y := by omega
                simp [hkx0, hky0, hkx1, hky1]; omega
              · have hkx1 : ¬ k + 1 ≤ x := by omega
                have hky1 : ¬ k + 1 ≤ y := by omega
                simp [hkx0, hky0, hkx1, hky1]; omega
              · have hkx1 : ¬ k + 1 ≤ x := by omega
                have hky1 : ¬ k + 1 ≤ y := by omega
                simp [hkx0, hky0, hkx1, hky1]; omega
              · have hkx1 : ¬ k + 1 ≤ x := by omega
                have hky1 : ¬ k + 1 ≤ y := by omega
                simp [hkx0, hky0, hkx1, hky1]
            · have hc : (x ≤ k ↔ ¬ y ≤ k) := ⟨fun _ => hyk, fun _ => hxk⟩
              rw [if_pos hc]
              have hky0 : k ≤ y := by omega
              have hky1 : k + 1 ≤ y := by omega
              have hkx1 : ¬ k + 1 ≤ x := by omega
              by_cases hkx0 : k ≤ x
              · simp [hkx0, hkx1, hky0, hky1]; omega
              · simp [hkx0, hkx1, hky0, hky1]; omega
            · omega
            · have hc : ¬ (x ≤ k ↔ ¬ y ≤ k) := fun h => hxk (h.mpr hyk)
              rw [if_neg hc, Nat.add_zero]
              have hkx0 : k ≤ x := by omega
              have hkx1 : k + 1 ≤ x := by omega
              simp [hkx0, hkx1]
          by_cases hab : a ≤ b
          · have h_rhs := hstep a b hab
            have hiff : (a ≤ k ↔ ¬ b ≤ k) ↔ (a ≤ k ↔ k < b) := by
              constructor <;> intro h <;> constructor <;> intro h1
              · exact Nat.lt_of_not_le (h.mp h1)
              · exact h.mpr (Nat.not_le_of_lt h1)
              · exact Nat.not_le_of_lt (h.mp h1)
              · exact h.mpr (Nat.lt_of_not_le h1)
            simp only [hab, ↓reduceIte, hiff] at h_rhs ⊢
            exact h_rhs
          · have hba : ¬ a ≤ b := hab
            have h_rhs := hstep b a (by omega)
            have hiff : (a ≤ k ↔ ¬ b ≤ k) ↔ (b ≤ k ↔ ¬ a ≤ k) := by
              constructor
              · intro h; constructor
                · intro hb ha; exact h.mp ha hb
                · intro hna; exact Classical.byContradiction fun hb => hna (h.mpr hb)
              · intro h; constructor
                · intro ha hb; exact h.mp hb ha
                · intro hnb; exact Classical.byContradiction fun ha => hnb (h.mpr ha)
            simp only [hba, ↓reduceIte, hiff] at h_rhs ⊢
            exact h_rhs
      intro n a b ha hb
      rw [hgen n a b]
      by_cases hab : a ≤ b
      · simp [hab]
        by_cases hna : n ≤ a <;> by_cases hnb : n ≤ b <;> simp [hna, hnb] <;> omega
      · simp [hab]
        by_cases hnb : n ≤ b <;> by_cases hna : n ≤ a <;> simp [hnb, hna] <;> omega
    have hcongr : sumMNat p (fun t => ind m t) =
        sumMNat p (fun t => if ((oneIndices u)[m]! ≤ t ↔ ¬ (oneIndices v)[m]! ≤ t) then 1 else 0) :=
      rfl
    rw [hcongr]
    exact hcount p _ _ (by omega) (by omega)
  have hsum_r_l1 : sumMNat r (fun m =>
      if (oneIndices u)[m]! ≤ (oneIndices v)[m]! then (oneIndices v)[m]! - (oneIndices u)[m]!
      else (oneIndices u)[m]! - (oneIndices v)[m]!) =
      l1DistNat (oneIndices u) (oneIndices v) := by
    have hgen : ∀ (xs ys : List Nat) (k : Nat), xs.length = k → ys.length = k →
        sumMNat k (fun m => if xs[m]! ≤ ys[m]! then ys[m]! - xs[m]! else xs[m]! - ys[m]!) =
          l1DistNat xs ys := by
      intro xs ys k
      induction k generalizing xs ys with
      | zero =>
        intro hx hy
        have hx0 : xs = [] := List.length_eq_zero.mp hx
        have hy0 : ys = [] := List.length_eq_zero.mp hy
        subst hx0; subst hy0; rfl
      | succ k ihk =>
        intro hx hy
        have hdrop : ∀ (a b : List Nat), a.length = k + 1 → b.length = k + 1 →
            sumMNat (k + 1) (fun m => if a[m]! ≤ b[m]! then b[m]! - a[m]! else a[m]! - b[m]!) =
              l1DistNat a b := by
          intro a b ha hb
          cases a with
          | nil => simp at ha
          | cons x xs' =>
            cases b with
            | nil => simp at hb
            | cons y ys' =>
              simp only [List.length_cons] at ha hb
              have hrec := ihk xs' ys' (by omega) (by omega)
              have hshift : sumMNat (k + 1) (fun m =>
                  if (x :: xs')[m]! ≤ (y :: ys')[m]! then (y :: ys')[m]! - (x :: xs')[m]!
                  else (x :: xs')[m]! - (y :: ys')[m]!) =
                  (if x ≤ y then y - x else x - y) +
                    sumMNat k (fun m => if xs'[m]! ≤ ys'[m]! then ys'[m]! - xs'[m]! else xs'[m]! - ys'[m]!) := by
                have hsplit_s : ∀ n (f : Nat → Nat),
                    sumMNat (n + 1) f = f 0 + sumMNat n (fun m => f (m + 1)) := by
                  intro n f
                  induction n with
                  | zero => simp [sumMNat]
                  | succ n ihn =>
                    change sumMNat (n + 1) f + f (n + 1) = f 0 + (sumMNat n (fun m => f (m + 1)) + f (n + 1))
                    rw [ihn, Nat.add_assoc]
                rw [hsplit_s k _]
                simp [List.getElem!_cons_zero, List.getElem!_cons_succ]
              rw [hshift, hrec]
              rfl
        exact hdrop xs ys hx hy
    exact hgen (oneIndices u) (oneIndices v) r hiu_len hiv_len
  rw [hsum_abs_eq, hsum_comm p r ind]
  have hcongr_m : sumMNat r (fun m => sumMNat p (fun t => ind m t)) =
      sumMNat r (fun m =>
        if (oneIndices u)[m]! ≤ (oneIndices v)[m]! then (oneIndices v)[m]! - (oneIndices u)[m]!
        else (oneIndices u)[m]! - (oneIndices v)[m]!) := by
    have hrec : ∀ k, k ≤ r →
        sumMNat k (fun m => sumMNat p (fun t => ind m t)) =
          sumMNat k (fun m =>
            if (oneIndices u)[m]! ≤ (oneIndices v)[m]! then (oneIndices v)[m]! - (oneIndices u)[m]!
            else (oneIndices u)[m]! - (oneIndices v)[m]!) := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ihk => simp only [sumMNat, ihk (by omega), hcol_m k (by omega)]
    exact hrec r (Nat.le_refl r)
  rw [hcongr_m, hsum_r_l1]

private theorem dStar_repeatWord (q p r' : Nat) (hq : 1 ≤ q) (hr' : 1 ≤ r') (hrp : r' < p) :
    dStar (q * p) (q * r') = repeatWord q (dStar p r') := by
  have hp : 1 ≤ p := by omega
  have hqp : 1 ≤ q * p := Nat.mul_pos hq hp
  have hqr'p : q * r' ≤ q * p := Nat.mul_le_mul_left q (by omega)
  have hlen_repeat : ∀ (t : Nat) (w : List Bool), (repeatWord t w).length = t * w.length := by
    intro t w
    induction t with
    | zero => simp [repeatWord]
    | succ t iht => simp [repeatWord, List.length_append, iht, Nat.succ_mul, Nat.add_comm]
  have hones_repeat : ∀ (t : Nat) (w : List Bool), ones (repeatWord t w) = t * ones w := by
    intro t w
    induction t with
    | zero => simp [repeatWord, ones]
    | succ t iht => simp [repeatWord, ones_append, iht, Nat.succ_mul, Nat.add_comm]
  have hl_eq : (dStar (q * p) (q * r')).length = (repeatWord q (dStar p r')).length := by
    rw [dStar_length, hlen_repeat, dStar_length]
  apply eq_of_oneIndices_eq _ _ hl_eq
  have hi_len1 : (oneIndices (dStar (q * p) (q * r'))).length = q * r' := by
    rw [oneIndices_length, dStar_ones (q * p) (q * r') hqp hqr'p]
  have hi_len2 : (oneIndices (repeatWord q (dStar p r'))).length = q * r' := by
    rw [oneIndices_length, hones_repeat, dStar_ones p r' hp (by omega)]
  have hget_congr : ∀ {l1 l2 : List Nat} (h : l1 = l2) (i : Nat) (hi1 : i < l1.length),
      l1[i]'hi1 = l2[i]'(h ▸ hi1) := fun h => by subst h; intro _ _; rfl
  have hi_repeat_get : ∀ (t : Nat) (w : List Bool) (a b : Nat),
      0 < w.length → a < t → (hb : b < (oneIndices w).length) →
      ∀ hb_len : a * (oneIndices w).length + b < (oneIndices (repeatWord t w)).length,
      (oneIndices (repeatWord t w))[a * (oneIndices w).length + b]'hb_len =
        a * w.length + (oneIndices w)[b]'hb := by
    intro t
    induction t with
    | zero => intro _ _ _ _ ha; omega
    | succ t iht =>
      intro w a b hw ha hb hidx
      have hsplit : oneIndices (repeatWord (t + 1) w) =
          oneIndices w ++ (oneIndices (repeatWord t w)).map (· + w.length) := by
        simp only [repeatWord, oneIndices]
        rw [oneIndices_append_add 0 w (repeatWord t w), Nat.zero_add,
            oneIndicesAux_eq_map_t2 w.length (repeatWord t w)]
        rfl
      cases a with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add] at hidx ⊢
        rw [hget_congr hsplit b hidx, List.getElem_append_left hb]
      | succ a' =>
        have hlen_w : (oneIndices w).length ≤ (a' + 1) * (oneIndices w).length + b := by
          have : (a' + 1) * (oneIndices w).length = a' * (oneIndices w).length + (oneIndices w).length :=
            Nat.succ_mul _ _
          omega
        have hsub : (a' + 1) * (oneIndices w).length + b - (oneIndices w).length =
            a' * (oneIndices w).length + b := by
          rw [Nat.succ_mul]; omega
        have hrem_len : a' * (oneIndices w).length + b < (oneIndices (repeatWord t w)).length := by
          have h1 : (oneIndices (repeatWord (t + 1) w)).length = (t + 1) * ones w := by
            rw [oneIndices_length, hones_repeat]
          have h2 : (oneIndices (repeatWord t w)).length = t * ones w := by
            rw [oneIndices_length, hones_repeat]
          have h3 : (oneIndices w).length = ones w := oneIndices_length w
          rw [h1, h3, Nat.succ_mul a' (ones w)] at hidx
          rw [h2, h3, Nat.succ_mul t (ones w)] at *
          omega
        rw [hget_congr hsplit _ hidx]
        rw [List.getElem_append_right hlen_w]
        simp only [hsub, List.getElem_map]
        rw [iht w a' b hw (by omega) hb hrem_len]
        rw [Nat.succ_mul]; omega
  apply List.ext_getElem (by omega)
  intro m hm1 hm2
  have hm_qr : m < q * r' := by omega
  let a := m / r'
  let b := m % r'
  have ha_lt : a < q := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hm_qr)
  have hb_lt : b < r' := Nat.mod_lt m hr'
  have hm_eq : m = a * r' + b := by
    have := Nat.div_add_mod m r'; rw [Nat.mul_comm] at this; exact this.symm
  have hb_len_w : b < (oneIndices (dStar p r')).length := by
    rw [oneIndices_length, dStar_ones p r' hp (by omega)]; exact hb_lt
  have h1 : (oneIndices (dStar (q * p) (q * r')))[m]'hm1 = m * (q * p) / (q * r') :=
    dStar_oneIndices_eq (q * p) (q * r') m (Nat.mul_pos hq hr') hqr'p hm_qr
  have hidx_eq : m = a * (oneIndices (dStar p r')).length + b := by
    rw [oneIndices_length, dStar_ones p r' hp (by omega)]; exact hm_eq
  have h2_raw := hi_repeat_get q (dStar p r') a b (by rw [dStar_length]; exact hp) ha_lt hb_len_w
    (by rw [← hidx_eq]; exact hm2)
  have h2 : (oneIndices (repeatWord q (dStar p r')))[m]'hm2 = a * p + b * p / r' := by
    have hlen_ds : (dStar p r').length = p := dStar_length p r'
    have hidx_ds : (oneIndices (dStar p r'))[b]'hb_len_w = b * p / r' :=
      dStar_oneIndices_eq p r' b hr' (by omega) hb_lt
    have hcong : (oneIndices (repeatWord q (dStar p r')))[m]'hm2 =
        (oneIndices (repeatWord q (dStar p r')))[a * (oneIndices (dStar p r')).length + b]'(by
          rw [← hidx_eq]; exact hm2) := by congr 1
    rw [hcong, h2_raw, hlen_ds, hidx_ds]
  rw [h1, h2, hm_eq]
  have hnum : (a * r' + b) * (q * p) = (q * r') * (a * p) + q * (b * p) := by
    rw [Nat.add_mul]
    have h1 : a * r' * (q * p) = (q * r') * (a * p) := by ac_rfl
    have h2 : b * (q * p) = q * (b * p) := by ac_rfl
    rw [h1, h2]
  rw [hnum, Nat.mul_add_div (Nat.mul_pos hq hr')]
  have hdiv_q : q * (b * p) / (q * r') = b * p / r' := Nat.mul_div_mul_left (b * p) r' hq
  rw [hdiv_q]

private theorem rotL_repeatWord (s q : Nat) (w : List Bool) (hw : 0 < w.length) :
    rotL s (repeatWord q w) = repeatWord q (rotL (s % w.length) w) := by
  cases q with
  | zero => simp [repeatWord, rotL]
  | succ q' =>
    have hq_pos : 1 ≤ q' + 1 := by omega
    have hlen_r : ∀ (t : Nat) (u : List Bool), (repeatWord t u).length = t * u.length := by
      intro t u; induction t with | zero => simp [repeatWord] | succ t ih =>
        simp [repeatWord, List.length_append, ih, Nat.succ_mul, Nat.add_comm]
    have hlen_lhs : (rotL s (repeatWord (q' + 1) w)).length = (q' + 1) * w.length := by
      rw [rotL_length, hlen_r]
    have hlen_rhs : (repeatWord (q' + 1) (rotL (s % w.length) w)).length = (q' + 1) * w.length := by
      rw [hlen_r, rotL_length]
    have hlen_rw : 0 < (rotL (s % w.length) w).length := by rw [rotL_length]; exact hw
    have hlen_rw0 : 0 < (repeatWord (q' + 1) w).length := by rw [hlen_r]; exact Nat.mul_pos hq_pos hw
    apply List.ext_getElem (by omega)
    intro j hj1 hj2
    rw [rotL_getElem s (repeatWord (q' + 1) w) j hj1,
        ← getElem!_pos (repeatWord (q' + 1) w) ((s + j) % (repeatWord (q' + 1) w).length) (by
          rw [rotL_length] at hj1; exact Nat.mod_lt _ hlen_rw0),
        ← getElem!_pos (repeatWord (q' + 1) (rotL (s % w.length) w)) j hj2]
    rw [repeatWord_getElem (q' + 1) w ((s + j) % (repeatWord (q' + 1) w).length) hw (by
      exact Nat.mod_lt _ hlen_rw0)]
    rw [repeatWord_getElem (q' + 1) (rotL (s % w.length) w) j hlen_rw hj2]
    rw [rotL_length, hlen_r]
    rw [getElem!_pos (rotL (s % w.length) w) (j % w.length) (by rw [rotL_length]; exact Nat.mod_lt _ hw),
        rotL_getElem (s % w.length) w (j % w.length) (by rw [rotL_length]; exact Nat.mod_lt _ hw),
        ← getElem!_pos w _ (Nat.mod_lt _ hw)]
    congr 1
    have hmod_qp : ((s + j) % ((q' + 1) * w.length)) % w.length = (s + j) % w.length := by
      have hdiv := Nat.div_add_mod (s + j) ((q' + 1) * w.length)
      have heq : (s + j) % ((q' + 1) * w.length) + ((s + j) / ((q' + 1) * w.length) * (q' + 1)) * w.length = s + j := by
        rw [Nat.mul_assoc, Nat.mul_comm ((s + j) / ((q' + 1) * w.length)) ((q' + 1) * w.length)]
        omega
      conv => rhs; rw [← heq]
      rw [Nat.add_mul_mod_self_right]
    rw [hmod_qp, Nat.add_mod s j w.length, Nat.add_mod (s % w.length) (j % w.length) w.length,
        Nat.mod_mod, Nat.mod_mod]

private theorem repeatWord_inSwapNeighborhood_proj (k q p r' : Nat) (w : List Bool)
    (hq : 1 ≤ q) (hr' : 1 ≤ r') (hrp : r' < p)
    (hw_len : w.length = p) (hw_ones : ones w = r')
    (hnb : InSwapNeighborhood k (q * p) (q * r') (repeatWord q w)) :
    InSwapNeighborhood k p r' w := by
  have hp : 1 ≤ p := by omega
  rcases hnb with ⟨s, hs, k', hk', hsteps⟩
  rw [dStar_repeatWord q p r' hq hr' hrp, rotL_repeatWord s q (dStar p r') (by rw [dStar_length]; exact hp)] at hsteps
  obtain ⟨phi, hper_qp, hcons_qp, hsum_qp⟩ := cyclicSwapSteps_exists_flow k' _ _ hsteps
  let u0 := rotL (s % (dStar p r').length) (dStar p r')
  have hu0_len : u0.length = p := by rw [rotL_length, dStar_length]
  have hu0_ones : ones u0 = r' := by rw [ones_rotL, dStar_ones p r' hp (by omega)]
  have hlen_qp : (repeatWord q u0).length = q * p := by
    have h : ∀ t (x : List Bool), (repeatWord t x).length = t * x.length := by
      intro t x; induction t with | zero => simp [repeatWord] | succ t ih =>
        simp [repeatWord, List.length_append, ih, Nat.succ_mul, Nat.add_comm]
    rw [h, hu0_len]
  have hlen_wqp : (repeatWord q w).length = q * p := by
    have h : ∀ t (x : List Bool), (repeatWord t x).length = t * x.length := by
      intro t x; induction t with | zero => simp [repeatWord] | succ t ih =>
        simp [repeatWord, List.length_append, ih, Nat.succ_mul, Nat.add_comm]
    rw [h, hw_len]
  rw [hlen_qp] at hper_qp hcons_qp hsum_qp
  have hqp_pos : 0 < q * p := Nat.mul_pos hq hp
  have hstep_p : ∀ e, phi ((e + 1) % (q * p)) - phi (e % (q * p)) =
      boolInt (u0[(e + 1) % p]!) - boolInt (w[(e + 1) % p]!) := by
    intro e
    have h1 := hcons_qp e
    have he_mod1 : (e + 1) % (q * p) < (repeatWord q u0).length := by
      rw [hlen_qp]; exact Nat.mod_lt _ hqp_pos
    have he_mod2 : (e + 1) % (q * p) < (repeatWord q w).length := by
      rw [hlen_wqp]; exact Nat.mod_lt _ hqp_pos
    rw [repeatWord_getElem q u0 _ (by omega) he_mod1,
        repeatWord_getElem q w _ (by omega) he_mod2] at h1
    have hmod_p : ((e + 1) % (q * p)) % p = (e + 1) % p := by
      have hdiv := Nat.div_add_mod (e + 1) (q * p)
      have heq : (e + 1) % (q * p) + ((e + 1) / (q * p) * q) * p = e + 1 := by
        rw [Nat.mul_assoc]
        rw [Nat.mul_comm ((e + 1) / (q * p)) (q * p)]
        omega
      conv => rhs; rw [← heq]
      rw [Nat.add_mul_mod_self_right]
    rw [hu0_len, hw_len] at h1
    rwa [hmod_p] at h1
  have hphi_take : ∀ (n e : Nat), n ≤ p →
      phi ((e + n) % (q * p)) - phi (e % (q * p)) =
        (ones ((rotL (e + 1) u0).take n) : Int) - (ones ((rotL (e + 1) w).take n) : Int) := by
    intro n
    induction n with
    | zero => intro e _; simp [ones]
    | succ n ihn =>
      intro e hn
      have ihn' := ihn e (by omega)
      have hs := hstep_p (e + n)
      have he1 : (e + n + 1) % (q * p) = (e + (n + 1)) % (q * p) := by rw [Nat.add_assoc]
      have htake_u : ones ((rotL (e + 1) u0).take (n + 1)) =
          ones ((rotL (e + 1) u0).take n) + (if u0[(e + n + 1) % p]! then 1 else 0) := by
        have hl : n < (rotL (e + 1) u0).length := by rw [rotL_length, hu0_len]; omega
        rw [ones_take_succ_eq _ n hl]
        congr 1
        have hget := rotL_getElem (e + 1) u0 n hl
        have hlt_u : (e + 1 + n) % u0.length < u0.length := Nat.mod_lt _ (by omega)
        rw [hget, ← getElem!_pos u0 ((e + 1 + n) % u0.length) hlt_u, hu0_len,
            show e + 1 + n = e + n + 1 by omega]
      have htake_w : ones ((rotL (e + 1) w).take (n + 1)) =
          ones ((rotL (e + 1) w).take n) + (if w[(e + n + 1) % p]! then 1 else 0) := by
        have hl : n < (rotL (e + 1) w).length := by rw [rotL_length, hw_len]; omega
        rw [ones_take_succ_eq _ n hl]
        congr 1
        have hget := rotL_getElem (e + 1) w n hl
        have hlt_w : (e + 1 + n) % w.length < w.length := Nat.mod_lt _ (by omega)
        rw [hget, ← getElem!_pos w ((e + 1 + n) % w.length) hlt_w, hw_len,
            show e + 1 + n = e + n + 1 by omega]
      rw [he1] at hs
      rw [htake_u, htake_w]
      have hcu : (↑(if u0[(e + n + 1) % p]! then (1 : Nat) else 0) : Int) =
          boolInt u0[(e + n + 1) % p]! := by cases u0[(e + n + 1) % p]! <;> rfl
      have hcw : (↑(if w[(e + n + 1) % p]! then (1 : Nat) else 0) : Int) =
          boolInt w[(e + n + 1) % p]! := by cases w[(e + n + 1) % p]! <;> rfl
      rw [Int.natCast_add, Int.natCast_add, hcu, hcw]
      omega
  have hper_p : ∀ e, phi (e + p) = phi e := by
    intro e
    have hp_eq := hphi_take p e (Nat.le_refl p)
    have htu : (rotL (e + 1) u0).take p = rotL (e + 1) u0 := by
      apply List.take_of_length_le; rw [rotL_length, hu0_len]; exact Nat.le_refl p
    have htw : (rotL (e + 1) w).take p = rotL (e + 1) w := by
      apply List.take_of_length_le; rw [rotL_length, hw_len]; exact Nat.le_refl p
    rw [htu, htw, ones_rotL (e + 1) u0, ones_rotL (e + 1) w, hu0_ones, hw_ones] at hp_eq
    have hmod_eq : ∀ x, phi (x % (q * p)) = phi x := by
      intro x
      have heq : (x / (q * p)) * (q * p) + x % (q * p) = x := by
        have := Nat.div_add_mod x (q * p); rw [Nat.mul_comm] at this; exact this
      have hmul : ∀ t y, phi (t * (q * p) + y) = phi y := by
        intro t
        induction t with
        | zero => intro y; simp
        | succ t iht =>
          intro y
          rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm (q * p) y, ← Nat.add_assoc, hper_qp, iht]
      conv => rhs; rw [← heq, hmul]
    rw [hmod_eq (e + p), hmod_eq e] at hp_eq
    omega
  have hsum_p_le : sumAbsNat p phi ≤ k' := by
    have hmul := sumAbsNat_period_le p q phi hper_p
    have h1 : 1 * sumAbsNat p phi ≤ q * sumAbsNat p phi := Nat.mul_le_mul_right _ hq
    omega
  obtain ⟨j0, hj0_lt, hj0_le⟩ := exists_median_shift_le p hp phi
  let psi : Nat → Int := fun t => phi t - phi j0
  have hpsi_sum : sumAbsNat p psi ≤ k' := Nat.le_trans hj0_le hsum_p_le
  have hpsi_per : ∀ e, psi (e + p) = psi e := fun e => by
    dsimp [psi]; rw [hper_p]
  have hpsi_rot_sum : sumAbsNat p (fun t => psi (j0 + 1 + t)) ≤ k' := by
    rw [sumAbsNat_rot_eq p (j0 + 1) psi hpsi_per hp]
    exact hpsi_sum
  let u1 := rotL (j0 + 1) u0
  let w1 := rotL (j0 + 1) w
  have hpsi_take : ∀ t < p,
      psi (j0 + 1 + t) = (ones (u1.take (t + 1)) : Int) - (ones (w1.take (t + 1)) : Int) := by
    intro t ht
    have h := hphi_take (t + 1) j0 (by omega)
    have hmod_eq : ∀ x, phi (x % (q * p)) = phi x := by
      intro x
      have heq : (x / (q * p)) * (q * p) + x % (q * p) = x := by
        have := Nat.div_add_mod x (q * p); rw [Nat.mul_comm] at this; exact this
      have hmul : ∀ m y, phi (m * (q * p) + y) = phi y := by
        intro m
        induction m with
        | zero => intro y; simp
        | succ m ihm =>
          intro y
          rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm (q * p) y, ← Nat.add_assoc, hper_qp, ihm]
      conv => rhs; rw [← heq, hmul]
    rw [hmod_eq, hmod_eq] at h
    dsimp [psi, u1, w1]
    have hadd : j0 + (t + 1) = j0 + 1 + t := by omega
    rwa [hadd] at h
  have hsum_take_le : sumAbsNat p (fun t => (ones (u1.take (t + 1)) : Int) - (ones (w1.take (t + 1)) : Int)) ≤ k' := by
    have hcongr : sumAbsNat p (fun t => (ones (u1.take (t + 1)) : Int) - (ones (w1.take (t + 1)) : Int)) =
        sumAbsNat p (fun t => psi (j0 + 1 + t)) := by
      have hrec : ∀ m, m ≤ p →
          sumAbsNat m (fun t => (ones (u1.take (t + 1)) : Int) - (ones (w1.take (t + 1)) : Int)) =
            sumAbsNat m (fun t => psi (j0 + 1 + t)) := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ihm => simp only [sumAbsNat, ihm (by omega), hpsi_take m (by omega)]
      exact hrec p (Nat.le_refl p)
    rw [hcongr]; exact hpsi_rot_sum
  have hl_u1w1 : u1.length = w1.length := by simp [u1, w1, rotL_length, hu0_len, hw_len]
  have ho_u1w1 : ones u1 = ones w1 := by simp [u1, w1, ones_rotL, hu0_ones, hw_ones]
  have hl1_le : l1DistNat (oneIndices u1) (oneIndices w1) ≤ k' := by
    have hsum_eq := sum_take_diff_eq_l1Dist u1 w1 hl_u1w1 ho_u1w1
    rw [rotL_length, hu0_len] at hsum_eq
    omega
  let k'' := l1DistNat (oneIndices u1) (oneIndices w1)
  have hsteps_1 := cyclicSwapSteps_of_l1Dist_directed k'' u1 w1 hl_u1w1 ho_u1w1 rfl
  obtain ⟨s_inv, _, hs_inv⟩ := rotL_inv_t2 w (j0 + 1) (by rw [hw_len]; exact hp)
  have hsteps_back := hsteps_1.rotL s_inv
  rw [hs_inv] at hsteps_back
  have hu1_rot : rotL s_inv u1 = rotL ((s % (dStar p r').length + (j0 + 1) + s_inv) % p) (dStar p r') := by
    dsimp [u1, u0]
    rw [rotL_add, rotL_add, ← Nat.add_assoc, ← rotL_mod (s % (dStar p r').length + (j0 + 1) + s_inv) (dStar p r'),
        dStar_length]
  rw [hu1_rot] at hsteps_back
  exact ⟨(s % (dStar p r').length + (j0 + 1) + s_inv) % p, Nat.mod_lt _ hp, k'', Nat.le_trans hl1_le hk', hsteps_back⟩

private theorem neighborhood_cycle_minimal_period_reduction (k N r x0 : Nat)
    (hr : 1 ≤ r) (hrN : r < N) (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hnb : InSwapNeighborhood k N r (parityWord N x0)) :
    ∃ p r' q : Nat,
      1 ≤ r' ∧ r' < p ∧ 1 ≤ q ∧ N = q * p ∧ r = q * r' ∧
      3 ^ r' < 2 ^ p ∧
      iterT p x0 = x0 ∧ oddCount p x0 = r' ∧
      (∀ j < p, 2 ≤ iterT j x0) ∧
      (∀ i j, i < j → j < p → iterT i x0 ≠ iterT j x0) ∧
      InSwapNeighborhood k p r' (parityWord p x0) := by
  have hN : 1 ≤ N := by omega
  let P : Nat → Bool := fun j => decide (iterT j x0 = x0)
  have hnot_none : minWhereAux P 1 N ≠ none := by
    intro hnone
    have hN_f := (minWhereAux_spec P N 1).2 hnone N (by omega) (by omega)
    dsimp [P] at hN_f
    rw [hcyc] at hN_f
    simp at hN_f
  cases hm : minWhereAux P 1 N with
  | none => exact absurd hm hnot_none
  | some p =>
    obtain ⟨hp1, hpN1, hp_true, hp_min⟩ := (minWhereAux_spec P N 1).1 p hm
    dsimp [P] at hp_true
    have hcp : iterT p x0 = x0 := of_decide_eq_true hp_true
    have hp_leN : p ≤ N := by omega
    have hmin_p : ∀ j < p, 2 ≤ iterT j x0 := fun j hj => hmin j (by omega)
    have hprim : ∀ i j, i < j → j < p → iterT i x0 ≠ iterT j x0 := by
      intro i j hij hjp heq
      have hsub : 1 ≤ j - i := by omega
      have hlt_p : j - i < p := by omega
      have hcyc_sub : iterT (j - i) x0 = x0 := by
        calc iterT (j - i) x0 = iterT (j - i) (iterT N x0) := by rw [hcyc]
          _ = iterT (N - i + j) x0 := by rw [← iterT_add_t2]; congr 1; omega
          _ = iterT (N - i) (iterT j x0) := by rw [Nat.add_comm, iterT_add_t2]
          _ = iterT (N - i) (iterT i x0) := by rw [heq]
          _ = iterT (i + (N - i)) x0 := (iterT_add_t2 i (N - i) x0).symm
          _ = iterT N x0 := by congr 1; omega
          _ = x0 := hcyc
      have hf := hp_min (j - i) hsub hlt_p
      dsimp [P] at hf
      rw [hcyc_sub] at hf
      simp at hf
    have hp_dvd : N % p = 0 := by
      apply Classical.byContradiction
      intro hnz
      have h1 : 1 ≤ N % p := Nat.pos_of_ne_zero hnz
      have hlt : N % p < p := Nat.mod_lt N hp1
      have hcm : iterT (N % p) x0 = x0 := by
        rw [← iterT_mod_cyc_t2 hp1 hcp N]; exact hcyc
      have hf := hp_min (N % p) h1 hlt
      dsimp [P] at hf
      rw [hcm] at hf
      simp at hf
    let q := N / p
    have hNq : N = q * p := by
      have := Nat.div_add_mod N p
      rw [hp_dvd, Nat.add_zero, Nat.mul_comm] at this
      exact this.symm
    have hq_pos : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with h0 | hpq
      · rw [h0, Nat.zero_mul] at hNq; omega
      · exact hpq
    let r' := oddCount p x0
    have hcyc_mul : ∀ t : Nat, iterT (t * p) x0 = x0 := by
      intro t
      induction t with
      | zero => simp [iterT]
      | succ m ihm => rw [Nat.succ_mul, iterT_add_t2, ihm, hcp]
    have hr_mul : oddCount (q * p) x0 = q * oddCount p x0 := by
      have hgen : ∀ t : Nat, oddCount (t * p) x0 = t * oddCount p x0 := by
        intro t
        induction t with
        | zero => simp [oddCount]
        | succ t ih => rw [Nat.succ_mul t p, oddCount_add_t2 (t * p) p x0, hcyc_mul t, ih, Nat.succ_mul t]
      exact hgen q
    have hr_eq : r = q * r' := by
      rw [← hodd, hNq]; exact hr_mul
    have hr'_pos : 1 ≤ r' := by
      rcases Nat.eq_zero_or_pos r' with h0 | hpr
      · rw [h0, Nat.mul_zero] at hr_eq; omega
      · exact hpr
    have hr'p : r' < p := by
      have : q * r' < q * p := by rw [← hr_eq, ← hNq]; exact hrN
      apply Classical.byContradiction
      intro hle
      have : q * p ≤ q * r' := Nat.mul_le_mul_left q (by omega)
      omega
    have h3lt2 : 3 ^ r' < 2 ^ p := cycle_growth_bound hcp hr'_pos
    have hpw_eq : parityWord N x0 = repeatWord q (parityWord p x0) := by
      rw [hNq]
      have hpw_gen : ∀ m, parityWord (m * p) x0 = repeatWord m (parityWord p x0) := by
        intro m
        induction m with
        | zero => simp [parityWord, repeatWord]
        | succ m ihm =>
          have hadd : ∀ a b y, parityWord (a + b) y = parityWord a y ++ parityWord b (iterT a y) := by
            intro a b y
            induction b with
            | zero => simp [parityWord]
            | succ b ihb =>
              rw [← Nat.add_assoc, parityWord, parityWord, ihb, List.append_assoc]
              congr 1
              simp [parity, iterT_add_t2]
          rw [Nat.succ_mul, hadd (m * p) p x0, hcyc_mul m, ihm]
          have hcomm : ∀ t (w : List Bool), repeatWord t w ++ w = w ++ repeatWord t w := by
            intro t w
            induction t with
            | zero => simp [repeatWord]
            | succ t iht =>
              simp only [repeatWord, List.append_assoc]
              rw [iht]
          exact hcomm m (parityWord p x0)
      exact hpw_gen q
    have hnb_rep : InSwapNeighborhood k (q * p) (q * r') (repeatWord q (parityWord p x0)) := by
      rw [← hNq, ← hr_eq, ← hpw_eq]
      exact hnb
    have hnb_p := repeatWord_inSwapNeighborhood_proj k q p r' (parityWord p x0) hq_pos hr'_pos hr'p
      (parityWord_length p x0) (ones_parityWord p x0) hnb_rep
    exact ⟨p, r', q, hr'_pos, hr'p, hq_pos, hNq, hr_eq, h3lt2, hcp, rfl, hmin_p, hprim, hnb_p⟩

/-- **Tier-1 Farey Ceiling (`neighborhood_tier1_farey_ceiling`, Tier 1, zero `Log23IrrationalityMeasure`)**:
    For any primitive `T`-cycle `(p, r', x0)` in `N_k(p, r')` with `r' < 623,217,985`,
    if `p < 2 * r'` then necessarily `p ≤ (k + 1) * (2 * k + 64)`. -/
theorem neighborhood_tier1_farey_ceiling (k p r' x0 : Nat)
    (hr' : 1 ≤ r') (hr'p : r' < p) (hlt2r : p < 2 * r')
    (hcyc : iterT p x0 = x0) (hodd : oddCount p x0 = r')
    (hprim : ∀ i j, i < j → j < p → iterT i x0 ≠ iterT j x0)
    (hmin : ∀ j < p, 2 ≤ iterT j x0)
    (hnb : InSwapNeighborhood k p r' (parityWord p x0))
    (hr_lt : r' < 623217985) :
    p ≤ (k + 1) * (2 * k + 64) := by
  apply Classical.byContradiction
  intro hgt
  have hp_ge : 2 * k + 3 ≤ p := by
    have hmul : 2 * k + 2 ≤ (k + 1) * (2 * k + 64) := by
      calc 2 * k + 2 ≤ 2 * k + 64 := by omega
        _ = 1 * (2 * k + 64) := (Nat.one_mul _).symm
        _ ≤ (k + 1) * (2 * k + 64) := Nat.mul_le_mul_right _ (by omega)
    omega
  have h3lt2 : 3 ^ r' < 2 ^ p := by rw [← hodd]; exact cycle_growth_bound hcyc (by omega)
  have hlem1 := (lemma3_1_generalized_complexity k p r' hr' hr'p (parityWord p x0) hnb).2
    x0 hp_ge hprim hcyc rfl
  have hlem2 := ((lemma3_2_swap_distortion k p r' hr' hr'p h3lt2).2.2 hlt2r
    (parityWord p x0) hnb).2.2.2
  have hmin_pos : 0 < (parityWord p x0).length := by rw [parityWord_length]; omega
  obtain ⟨jmin, hjmin_lt, hjmin_eq⟩ := exists_rotL_eq_wordCMin (parityWord p x0) hmin_pos
  rw [parityWord_length] at hjmin_lt
  let xmin := iterT jmin x0
  have hrot_min := (cycle_rotL_trajectory x0 p jmin (by omega) hcyc).2
  rw [hodd, hjmin_eq] at hrot_min
  have hmax_witness : ∃ jmax < p, iterT jmax x0 = cycleMax p x0 := by
    let vals := (List.range p).map (fun j => iterT j x0)
    have hne : vals ≠ [] := by simp [vals]; omega
    have hmem : cycleMax p x0 ∈ vals := by
      have hch := foldl_max_mem_or_init_t2 vals 0
      rcases hch with h0 | ⟨x, hx, rfl⟩
      · exfalso
        have h0_le := mem_le_foldl_max_t2 vals 0 (iterT 0 x0) (List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩)
        have h2 := hmin 0 (by omega)
        change iterT 0 x0 ≤ vals.foldl Nat.max 0 at h0_le
        rw [h0] at h0_le
        omega
      · exact hx
    rcases List.mem_map.mp hmem with ⟨jmax, hjmax, hjmax_eq⟩
    exact ⟨jmax, List.mem_range.mp hjmax, hjmax_eq⟩
  obtain ⟨jmax, hjmax_lt, hjmax_eq⟩ := hmax_witness
  have hrot_max := (cycle_rotL_trajectory x0 p jmax (by omega) hcyc).2
  rw [hodd, hjmax_eq] at hrot_max
  have hle_Cmax : (2 ^ p - 3 ^ r') * cycleMax p x0 ≤ wordCMax (parityWord p x0) := by
    rw [hrot_max]
    exact le_wordCMax (parityWord p x0) jmax
  have hD_pos : 0 < 2 ^ p - 3 ^ r' := by omega
  have hmax_le_min : cycleMax p x0 ≤ 2 ^ (2 * k + 2) * xmin := by
    apply Nat.le_of_mul_le_mul_left _ hD_pos
    calc (2 ^ p - 3 ^ r') * cycleMax p x0 ≤ wordCMax (parityWord p x0) := hle_Cmax
      _ ≤ 2 ^ (2 * k + 2) * wordCMin (parityWord p x0) := hlem2
      _ = 2 ^ (2 * k + 2) * ((2 ^ p - 3 ^ r') * xmin) := by rw [← hrot_min]
      _ = (2 ^ p - 3 ^ r') * (2 ^ (2 * k + 2) * xmin) := by ac_rfl
  have hq_ge : 2 * k + 65 ≤ (p + k) / (k + 1) := by
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mpr
    have h1 : (2 * k + 65) * (k + 1) = (k + 1) * (2 * k + 64) + (k + 1) := by
      rw [Nat.mul_comm (2 * k + 65) (k + 1), Nat.mul_succ]
    rw [Nat.succ_eq_add_one]
    omega
  have hL_ge : 2 * k + 63 ≤ (p + k) / (k + 1) - 2 := by omega
  have hpow_ge : 2 ^ (2 * k + 63) ≤ xmin * 2 ^ (2 * k + 2) := by
    have h2le := Nat.pow_le_pow_right (by decide : 0 < 2) hL_ge
    have h1 : 2 ^ (2 * k + 63) ≤ cycleMax p x0 := Nat.le_trans h2le hlem1
    rw [Nat.mul_comm (2 ^ (2 * k + 2)) xmin] at hmax_le_min
    exact Nat.le_trans h1 hmax_le_min
  have hpow_eq : 2 ^ (2 * k + 63) = 2 ^ 61 * 2 ^ (2 * k + 2) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [hpow_eq, Nat.mul_comm _ (2 ^ (2 * k + 2)), Nat.mul_comm xmin (2 ^ (2 * k + 2))] at hpow_ge
  have hxmin_2p61 : 2 ^ 61 ≤ xmin := Nat.le_of_mul_le_mul_left hpow_ge (Nat.pow_pos (by decide))
  have hxmin_134 : 1340000000000000000 ≤ xmin :=
    Nat.le_trans (by decide : 1340000000000000000 ≤ 2 ^ 61) hxmin_2p61
  have hcyc_min : iterT p xmin = xmin := by
    dsimp [xmin]
    rw [← iterT_add_t2, Nat.add_comm jmin p, iterT_add_t2, hcyc]
  have hodd_min : oddCount p xmin = r' := by
    dsimp [xmin]
    rw [← hodd]
    have hsplit1 : oddCount (jmin + p) x0 = oddCount jmin x0 + oddCount p (iterT jmin x0) :=
      oddCount_add_t2 jmin p x0
    have hsplit2 : oddCount (p + jmin) x0 = oddCount p x0 + oddCount jmin (iterT p x0) :=
      oddCount_add_t2 p jmin x0
    rw [hcyc] at hsplit2
    have hadd : jmin + p = p + jmin := Nat.add_comm jmin p
    rw [hadd] at hsplit1
    rw [hsplit1] at hsplit2
    omega
  have hsim_min : ∀ i j, i < j → j < p → iterT i xmin ≠ iterT j xmin := by
    intro i j hij hjp heq
    have heq' : iterT (jmin + i) x0 = iterT (jmin + j) x0 := by
      simpa [xmin, iterT_add_t2] using heq
    have heq_mod : iterT ((jmin + i) % p) x0 = iterT ((jmin + j) % p) x0 := by
      rwa [← iterT_mod_cyc_t2 (by omega) hcyc (jmin + i),
           ← iterT_mod_cyc_t2 (by omega) hcyc (jmin + j)]
    have hmod_ne : (jmin + i) % p ≠ (jmin + j) % p := by
      intro hmeq
      have hdiv_i := Nat.div_add_mod (jmin + i) p
      have hdiv_j := Nat.div_add_mod (jmin + j) p
      have hdiff_lt : j - i < p := by omega
      have hdiff_pos : 1 ≤ j - i := by omega
      have hmul : (jmin + j) - (jmin + i) = ((jmin + j) / p - (jmin + i) / p) * p := by
        have hq_le : (jmin + i) / p ≤ (jmin + j) / p := by
          apply (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr
          have hdi := Nat.div_add_mod (jmin + i) p
          rw [Nat.mul_comm p ((jmin + i) / p)] at hdi
          omega
        rw [Nat.mul_comm p ((jmin + i) / p)] at hdiv_i
        rw [Nat.mul_comm p ((jmin + j) / p)] at hdiv_j
        rw [Nat.mul_sub_right_distrib]
        omega
      have hk_pos : 1 ≤ (jmin + j) / p - (jmin + i) / p := by
        rcases Nat.eq_zero_or_pos ((jmin + j) / p - (jmin + i) / p) with h0 | hp
        · rw [h0, Nat.zero_mul] at hmul; omega
        · exact hp
      have h1p : p ≤ ((jmin + j) / p - (jmin + i) / p) * p := by
        calc p = 1 * p := (Nat.one_mul p).symm
          _ ≤ ((jmin + j) / p - (jmin + i) / p) * p := Nat.mul_le_mul_right p hk_pos
      omega
    rcases (by omega : (jmin + i) % p < (jmin + j) % p ∨ (jmin + j) % p < (jmin + i) % p) with hlt1 | hlt2
    · exact hprim _ _ hlt1 (Nat.mod_lt _ (by omega)) heq_mod
    · exact hprim _ _ hlt2 (Nat.mod_lt _ (by omega)) heq_mod.symm
  have hmin_min : ∀ j < p, xmin ≤ iterT j xmin := by
    intro j hj
    have hmem : iterT j xmin ∈ (List.range p).map (fun t => iterT t x0) := by
      have : iterT j xmin = iterT ((jmin + j) % p) x0 := by
        rw [← iterT_mod_cyc_t2 (by omega) hcyc (jmin + j)]
        dsimp [xmin]; rw [iterT_add_t2]
      rw [this]
      exact List.mem_map.mpr ⟨(jmin + j) % p, List.mem_range.mpr (Nat.mod_lt _ (by omega)), rfl⟩
    rcases List.mem_map.mp hmem with ⟨t, ht, hteq⟩
    have ht_lt : t < p := List.mem_range.mp ht
    have hrot_t := (cycle_rotL_trajectory x0 p t (by omega) hcyc).2
    rw [hodd] at hrot_t
    have hle_t : wordCMin (parityWord p x0) ≤ wordC (rotL t (parityWord p x0)) :=
      wordCMin_le (parityWord p x0) t
    rw [← hrot_min, ← hrot_t] at hle_t
    have : xmin ≤ iterT t x0 := Nat.le_of_mul_le_mul_left hle_t hD_pos
    omega
  have hrhin := simple_cycle_zero_rhin_987M_bound hcyc_min (by rw [hodd_min]; exact hr') hsim_min hxmin_134 hmin_min
  omega

/-- Single `O(1)` verification step at `r` for the `O(r0)` incremental remnant scanner:
    computes `(N0, 2^{N0})` via `fastPowAux 12` and checks both the `N = N0` tight `2^{k+2}` filter
    and the `N > N0` tail `3 * 3^r < 2^(k+2) * r` bound against `X_max`. -/
private def findN0Aux (p3 : Nat) (N p2 : Nat) : Nat → Nat × Nat
  | 0 => (N, p2)
  | fuel + 1 => if p3 < p2 then (N, p2) else findN0Aux p3 (N + 1) (2 * p2) fuel

private theorem findN0Aux_spec (p3 : Nat) (_hp3 : 1 ≤ p3) :
    ∀ fuel N p2 : Nat, p2 = 2 ^ N → p3 < 2 ^ (N + fuel) →
      let res := findN0Aux p3 N p2 fuel
      res.2 = 2 ^ res.1 ∧ p3 < res.2 ∧ (N < res.1 → res.2 ≤ 2 * p3) := by
  intro fuel
  induction fuel with
  | zero =>
    intro N p2 hp2 hlt
    simp only [Nat.add_zero] at hlt
    simp only [findN0Aux]
    exact ⟨hp2, by omega, fun h => by omega⟩
  | succ fuel ih =>
    intro N p2 hp2 hlt
    unfold findN0Aux
    by_cases hgt : p3 < p2
    · simp only [hgt, ↓reduceIte]
      exact ⟨hp2, trivial, fun h => absurd h (Nat.lt_irrefl N)⟩
    · simp only [hgt, ↓reduceIte]
      have hp2_next : 2 * p2 = 2 ^ (N + 1) := by rw [hp2, Nat.pow_succ, Nat.mul_comm]
      have hlt_next : p3 < 2 ^ ((N + 1) + fuel) := by
        have : (N + 1) + fuel = N + (fuel + 1) := by omega
        rwa [this]
      obtain ⟨h1, h2, h3⟩ := ih (N + 1) (2 * p2) hp2_next hlt_next
      refine ⟨h1, h2, fun hN => ?_⟩
      by_cases heq : N + 1 = (findN0Aux p3 (N + 1) (2 * p2) fuel).1
      · rw [← heq] at h1
        rw [h1, ← hp2_next]
        omega
      · have hlt_N1 : N + 1 < (findN0Aux p3 (N + 1) (2 * p2) fuel).1 := by
          have hge : ∀ f M q, M ≤ (findN0Aux p3 M q f).1 := by
            intro f
            induction f with
            | zero => intro M q; exact Nat.le_refl M
            | succ f ihf =>
              intro M q; unfold findN0Aux
              by_cases hc : p3 < q
              · simp [hc]
              · simp only [hc, ↓reduceIte]
                exact Nat.le_trans (Nat.le_succ M) (ihf (M + 1) (2 * q))
          have := hge fuel (N + 1) (2 * p2)
          omega
        exact h3 hlt_N1

private def scanRemnantOne (k r X_max : Nat) : Bool :=
  let p3 := fastPowAux 12 3 r
  let nStart := (3 * r + 1) / 2
  let np := findN0Aux p3 nStart (fastPowAux 12 2 nStart) (r + 2)
  let N0 := np.1
  let p2 := np.2
  let k2pow := fastPowAux 12 2 (k + 2)
  let okN0 : Bool :=
    if N0 < 2 * r then
      let D := p2 - p3
      let squeeze : Bool :=
        if N0 ≤ 2 * k + 2 then true
        else
          let L := (N0 + k) / (k + 1) - 2
          decide (3 * D * fastPowAux 12 2 L < k2pow * r * p2)
      if squeeze then decide (r * p2 ≤ 3 * D * (X_max + 1)) else true
    else true
  let okTail : Bool :=
    if 2 * r ≤ 3 * (X_max + 1) then true
    else
      if 2 * p3 ≤ fastPowAux 12 2 (2 * k + 2) then false
      else decide ((fastPowAux 12 2 (k + 5) * r) ^ (k + 1) ≤ 2 * (fastPowAux 12 3 (k + 1) * p3))
  okN0 && okTail

/-- Structural binary-tree check of `scanRemnantOne k r X_max` over `lo ≤ r < lo + 2 ^ depth`. -/
private def scanRemnantTree (k r0 X_max : Nat) : Nat → Nat → Bool
  | 0, r => if 1 ≤ r ∧ r < r0 then scanRemnantOne k r X_max else true
  | depth + 1, lo =>
    scanRemnantTree k r0 X_max depth lo &&
    scanRemnantTree k r0 X_max depth (lo + fastPowAux 12 2 depth)

private theorem scanRemnantTree_sound (k r0 X_max : Nat) :
    ∀ depth lo : Nat, lo + 2 ^ depth < 4096 →
      scanRemnantTree k r0 X_max depth lo = true →
      ∀ r : Nat, lo ≤ r → r < lo + 2 ^ depth → 1 ≤ r → r < r0 →
        scanRemnantOne k r X_max = true := by
  intro depth
  induction depth with
  | zero =>
    intro lo _ htr r h1 h2 hr1 hr2
    have hre : r = lo := by simp at h2; omega
    subst hre
    simp only [scanRemnantTree, hr1, hr2, and_self, ↓reduceIte] at htr
    exact htr
  | succ depth ih =>
    intro lo hlt htr r h1 h2 hr1 hr2
    simp only [scanRemnantTree, Bool.and_eq_true] at htr
    have hpow_eq : fastPowAux 12 2 depth = 2 ^ depth := by
      apply fastPowAux_eq
      have hlt_pow : ∀ n : Nat, n < 2 ^ n := by
        intro n
        induction n with
        | zero => decide
        | succ d ihd =>
          rw [Nat.pow_succ, Nat.mul_comm]
          have hpos : 1 ≤ 2 ^ d := Nat.pow_pos (by decide)
          exact Nat.lt_of_le_of_lt (by omega : d + 1 ≤ 2 ^ d) (by omega : 2 ^ d < 2 * 2 ^ d)
      have : depth < 2 ^ depth := hlt_pow depth
      apply Classical.byContradiction
      intro hge
      have h12 : 12 ≤ depth := by
        apply Classical.byContradiction
        intro hlt12
        have hle11 : depth ≤ 11 := by omega
        have hle2 := Nat.pow_le_pow_right (by decide : 0 < 2) hle11
        have h211 : 2 ^ 11 = 2048 := by decide
        rw [h211] at hle2
        omega
      have hpow12 := Nat.pow_le_pow_right (by decide : 0 < 2) h12
      have h212 : 2 ^ 12 = 4096 := by decide
      rw [h212] at hpow12
      omega
    rw [hpow_eq] at htr
    have h2s : 2 ^ (depth + 1) = 2 ^ depth + 2 ^ depth := by
      rw [Nat.pow_succ, Nat.mul_two]
    rw [h2s] at hlt
    by_cases hmid : r < lo + 2 ^ depth
    · exact ih lo (by omega) htr.1 r h1 hmid hr1 hr2
    · exact ih (lo + 2 ^ depth) (by omega) htr.2 r (by omega) (by omega) hr1 hr2

private theorem size_squeeze_ineq (k p r' x0 : Nat)
    (hr' : 1 ≤ r') (hrp : r' < p) (hlt2r : p < 2 * r')
    (hcyc : iterT p x0 = x0) (hodd : oddCount p x0 = r')
    (hprim : ∀ i j, i < j → j < p → iterT i x0 ≠ iterT j x0)
    (hnb : InSwapNeighborhood k p r' (parityWord p x0))
    (hp_ge : 2 * k + 3 ≤ p) :
    3 * (2 ^ p - 3 ^ r') * 2 ^ ((p + k) / (k + 1) - 2) < 2 ^ (k + 2) * r' * 2 ^ p := by
  have h3lt2 : 3 ^ r' < 2 ^ p := by rw [← hodd]; exact cycle_growth_bound hcyc (by omega)
  have hlem1 := (lemma3_1_generalized_complexity k p r' hr' hrp (parityWord p x0) hnb).2
    x0 hp_ge hprim hcyc rfl
  have hlem2 := ((lemma3_2_swap_distortion k p r' hr' hrp h3lt2).2.2 hlt2r
    (parityWord p x0) hnb).2.2.1
  obtain ⟨jmax, hjmax_lt, hjmax_eq⟩ := exists_iterT_eq_cycleMax_t2 p x0 (by omega)
  have hrot_max := (cycle_rotL_trajectory x0 p jmax (by omega) hcyc).2
  rw [hodd, hjmax_eq] at hrot_max
  have hle_Cmax : (2 ^ p - 3 ^ r') * cycleMax p x0 ≤ wordCMax (parityWord p x0) := by
    rw [hrot_max]; exact le_wordCMax (parityWord p x0) jmax
  calc 3 * (2 ^ p - 3 ^ r') * 2 ^ ((p + k) / (k + 1) - 2)
      ≤ 3 * (2 ^ p - 3 ^ r') * cycleMax p x0 := Nat.mul_le_mul_left _ hlem1
    _ = 3 * ((2 ^ p - 3 ^ r') * cycleMax p x0) := Nat.mul_assoc _ _ _
    _ ≤ 3 * wordCMax (parityWord p x0) := Nat.mul_le_mul_left 3 hle_Cmax
    _ < 2 ^ (k + 2) * r' * 2 ^ p := hlem2

private theorem pow_lt_pow_left_t2 {a b k : Nat} (hab : a < b) (hk : 1 ≤ k) : a ^ k < b ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa using hab
    | succ k' =>
      rw [Nat.pow_succ, Nat.pow_succ]
      have hpos : 0 < a ^ (k' + 1) ∨ a = 0 := by
        cases a with | zero => right; rfl | succ _ => left; exact Nat.pow_pos (by omega)
      rcases hpos with hpa | rfl
      · have ha_pos : 0 < a := Nat.pos_of_ne_zero fun ha0 => by
          subst ha0; simp [Nat.zero_pow (Nat.succ_pos k')] at hpa
        calc a ^ (k' + 1) * a < b ^ (k' + 1) * a := Nat.mul_lt_mul_of_pos_right (ih (by omega)) ha_pos
          _ ≤ b ^ (k' + 1) * b := Nat.mul_le_mul_left _ (by omega)
      · simp [Nat.zero_pow (by omega : 0 < k' + 1)]
        exact Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)

private theorem cycle_xmin_le_of_scanRemnant (k p r' x0 X_max : Nat)
    (hk : k ≤ 20) (hr' : 1 ≤ r') (hrp : r' < p) (hlt2r : p < 2 * r') (hr4096 : r' < 2000)
    (hcyc : iterT p x0 = x0) (hodd : oddCount p x0 = r')
    (hprim : ∀ i j, i < j → j < p → iterT i x0 ≠ iterT j x0)
    (hnb : InSwapNeighborhood k p r' (parityWord p x0))
    (hscan : scanRemnantOne k r' X_max = true) :
    ∃ jmin < p, iterT jmin x0 ≤ X_max := by
  have h3lt2 : 3 ^ r' < 2 ^ p := by rw [← hodd]; exact cycle_growth_bound hcyc (by omega)
  have hmin_pos : 0 < (parityWord p x0).length := by rw [parityWord_length]; omega
  obtain ⟨jmin, hjmin_lt, hjmin_eq⟩ := exists_rotL_eq_wordCMin (parityWord p x0) hmin_pos
  rw [parityWord_length] at hjmin_lt
  let xmin := iterT jmin x0
  have hrot_min := (cycle_rotL_trajectory x0 p jmin (by omega) hcyc).2
  rw [hodd, hjmin_eq] at hrot_min
  have hcmin_le_star : wordCMin (parityWord p x0) ≤ wordC (dStar p r') :=
    (christoffel_Cmin_max_unique p r' hr' hrp (parityWord p x0)
      (parityWord_length p x0) (ones_parityWord p x0 ▸ hodd)).2.2.1
  have h3cstar := three_mul_Cmin_lt p r' hr' hrp h3lt2
  have hxmin_bound : 3 * (2 ^ p - 3 ^ r') * xmin < r' * 2 ^ p := by
    calc 3 * (2 ^ p - 3 ^ r') * xmin
        = 3 * ((2 ^ p - 3 ^ r') * xmin) := Nat.mul_assoc _ _ _
      _ = 3 * wordCMin (parityWord p x0) := by rw [hrot_min]
      _ ≤ 3 * wordC (dStar p r') := Nat.mul_le_mul_left 3 hcmin_le_star
      _ < r' * 2 ^ p := h3cstar
  dsimp only [scanRemnantOne] at hscan
  rw [Bool.and_eq_true] at hscan
  have hp3_pos : 1 ≤ 3 ^ r' := Nat.pow_pos (by decide)
  let nStart := (3 * r' + 1) / 2
  have hfast_p3 : fastPowAux 12 3 r' = 3 ^ r' := fastPowAux_eq 12 3 r' (by omega)
  have hfast_ns : fastPowAux 12 2 nStart = 2 ^ nStart := fastPowAux_eq 12 2 nStart (by dsimp [nStart]; omega)
  have hfast_k2 : fastPowAux 12 2 (k + 2) = 2 ^ (k + 2) := fastPowAux_eq 12 2 (k + 2) (by omega)
  have hpow_lt_2r : 3 ^ r' < 2 ^ (2 * r' + 3) := by
    have h34 : 3 ^ r' < 4 ^ r' := pow_lt_pow_left_t2 (by decide) hr'
    have h4eq : 4 ^ r' = 2 ^ (2 * r') := by rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul]
    have hle : 2 ^ (2 * r') ≤ 2 ^ (2 * r' + 3) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hnp_lt : 3 ^ r' < 2 ^ (nStart + (r' + 2)) := by
    have hge : 2 * r' + 3 ≤ nStart + (r' + 2) := by dsimp [nStart]; omega
    exact Nat.lt_of_lt_of_le hpow_lt_2r (Nat.pow_le_pow_right (by decide) hge)
  have hnp := findN0Aux_spec (3 ^ r') hp3_pos (r' + 2) nStart (2 ^ nStart) rfl hnp_lt
  rw [hfast_p3, hfast_ns] at hscan
  let np := findN0Aux (3 ^ r') nStart (2 ^ nStart) (r' + 2)
  let N0 := np.1
  have hN0_ge : nStart ≤ N0 := by
    have hge : ∀ f M q, M ≤ (findN0Aux (3 ^ r') M q f).1 := by
      intro f
      induction f with
      | zero => intro M q; exact Nat.le_refl M
      | succ f ihf =>
        intro M q; unfold findN0Aux
        by_cases hc : 3 ^ r' < q
        · simp [hc]
        · simp only [hc, ↓reduceIte]
          exact Nat.le_trans (Nat.le_succ M) (ihf (M + 1) (2 * q))
    exact hge (r' + 2) nStart (2 ^ nStart)
  have hnp_p2 : np.2 = 2 ^ N0 := hnp.1
  have hnp_gt : 3 ^ r' < 2 ^ N0 := by rw [← hnp_p2]; exact hnp.2.1
  have hN0_min : ∀ M, nStart ≤ M → M < N0 → 2 ^ M ≤ 3 ^ r' := by
    intro M hM1 hM2
    have hlt_pow := hnp.2.2 (Nat.lt_of_le_of_lt hM1 hM2)
    rw [hnp_p2] at hlt_pow
    have hN0_sub : 2 ^ (N0 - 1) ≤ 3 ^ r' := by
      have : 2 ^ N0 = 2 * 2 ^ (N0 - 1) := by
        have : N0 = (N0 - 1) + 1 := by omega
        conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
      omega
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hN0_sub
  by_cases hp_N0 : p = N0
  · have hN0_eq : np.1 = p := hp_N0.symm
    have hp_eq : p = N0 := hp_N0
    have hok := hscan.1
    rw [← hp_eq] at hnp_p2
    have hns_def : (3 * r' + 1) / 2 = nStart := rfl
    dsimp only [np] at hN0_eq hnp_p2
    simp only [hns_def] at hok
    simp only [hN0_eq, hlt2r, ↓reduceIte, hnp_p2, hfast_k2] at hok
    have hsq_true : (if p ≤ 2 * k + 2 then true
        else decide (3 * (2 ^ p - 3 ^ r') * fastPowAux 12 2 ((p + k) / (k + 1) - 2) <
          2 ^ (k + 2) * r' * 2 ^ p)) = true := by
      by_cases hN_le : p ≤ 2 * k + 2
      · simp [hN_le]
      · simp only [hN_le, ↓reduceIte, decide_eq_true_eq]
        have hL_lt : (p + k) / (k + 1) - 2 < 4096 := by
          have : (p + k) / (k + 1) ≤ p + k := Nat.div_le_self _ _
          omega
        rw [fastPowAux_eq 12 2 _ hL_lt]
        exact size_squeeze_ineq k p r' x0 hr' hrp hlt2r hcyc hodd hprim hnb (by omega)
    rw [hsq_true] at hok
    simp only [↓reduceIte, decide_eq_true_eq] at hok
    have hD_pos : 0 < 3 * (2 ^ p - 3 ^ r') := by omega
    have hlt_mul : 3 * (2 ^ p - 3 ^ r') * xmin < 3 * (2 ^ p - 3 ^ r') * (X_max + 1) :=
      Nat.lt_of_lt_of_le hxmin_bound hok
    have hlt_x : xmin < X_max + 1 := Nat.lt_of_mul_lt_mul_left hlt_mul
    exact ⟨jmin, hjmin_lt, by omega⟩
  · have hp_ge_ns : nStart ≤ p := by
      apply Classical.byContradiction
      intro hlt_ns
      have h2p_le : 2 * p ≤ 3 * r' := by dsimp [nStart] at hlt_ns; omega
      have hpow_le : (2 ^ p) ^ 2 ≤ (3 ^ r') ^ 2 := by
        have h1 : (2 ^ p) ^ 2 = 2 ^ (2 * p) := by rw [← Nat.pow_mul, Nat.mul_comm]
        have h2 : 2 ^ (2 * p) ≤ 2 ^ (3 * r') := Nat.pow_le_pow_right (by decide) h2p_le
        have h3 : 2 ^ (3 * r') = 8 ^ r' := by
          rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_mul, Nat.mul_comm 3 r']
        have h4 : 8 ^ r' ≤ 9 ^ r' := Nat.pow_le_pow_left (by decide) r'
        have h5 : 9 ^ r' = (3 ^ r') ^ 2 := by
          rw [show (9 : Nat) = 3 ^ 2 by decide, ← Nat.pow_mul, Nat.mul_comm 2 r', Nat.pow_mul]
        omega
      have : (3 ^ r') ^ 2 < (2 ^ p) ^ 2 := pow_lt_pow_left_t2 h3lt2 (by decide)
      omega
    have hN0_lt_p : N0 < p := by
      apply Classical.byContradiction
      intro hle
      have h1 := hN0_min p hp_ge_ns (by omega)
      omega
    have h2_3r_le_p : 2 * 3 ^ r' ≤ 2 ^ p := by
      have h1 : N0 + 1 ≤ p := by omega
      have h2 : 2 ^ (N0 + 1) ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) h1
      rw [Nat.pow_succ, Nat.mul_comm] at h2
      omega
    have h2p_le_2D : 2 ^ p ≤ 2 * (2 ^ p - 3 ^ r') := by omega
    have h3xmin_lt : 3 * xmin < 2 * r' := by
      have hD_pos : 0 < 2 ^ p - 3 ^ r' := by omega
      have hmul : (2 ^ p - 3 ^ r') * (3 * xmin) < (2 ^ p - 3 ^ r') * (2 * r') := by
        calc (2 ^ p - 3 ^ r') * (3 * xmin) = 3 * (2 ^ p - 3 ^ r') * xmin := by ac_rfl
          _ < r' * 2 ^ p := hxmin_bound
          _ ≤ r' * (2 * (2 ^ p - 3 ^ r')) := Nat.mul_le_mul_left r' h2p_le_2D
          _ = (2 ^ p - 3 ^ r') * (2 * r') := by ac_rfl
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hok := hscan.2
    by_cases h2r_le : 2 * r' ≤ 3 * (X_max + 1)
    · exact ⟨jmin, hjmin_lt, by omega⟩
    · simp only [h2r_le, ↓reduceIte, hfast_p3] at hok
      exfalso
      have hk22 : fastPowAux 12 2 (2 * k + 2) = 2 ^ (2 * k + 2) := fastPowAux_eq 12 2 _ (by omega)
      have hno22 : ¬ 2 * 3 ^ r' ≤ 2 ^ (2 * k + 2) := by
        intro hbad
        rw [hk22] at hok
        simp [hbad] at hok
      have hp_gt22 : 2 * k + 3 ≤ p := by
        apply Classical.byContradiction
        intro hle22
        have : 2 ^ p ≤ 2 ^ (2 * k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        exact hno22 (Nat.le_trans h2_3r_le_p this)
      rw [hk22] at hok
      have hif_f : (if 2 * 3 ^ r' ≤ 2 ^ (2 * k + 2) then false
          else decide ((fastPowAux 12 2 (k + 5) * r') ^ (k + 1) ≤ 2 * (fastPowAux 12 3 (k + 1) * 3 ^ r'))) = true := hok
      simp only [hno22, ↓reduceIte, decide_eq_true_eq] at hif_f
      rw [fastPowAux_eq 12 2 (k + 5) (by omega), fastPowAux_eq 12 3 (k + 1) (by omega),
          ← Nat.pow_add, show (k + 1) + r' = r' + k + 1 by omega] at hif_f
      have hsq := size_squeeze_ineq k p r' x0 hr' hrp hlt2r hcyc hodd hprim hnb hp_gt22
      let L := (p + k) / (k + 1) - 2
      have hL_le : L ≤ p := by
        have : (p + k) / (k + 1) ≤ p + k := Nat.div_le_self _ _
        cases k with
        | zero => dsimp [L]; simp
        | succ k' =>
          have hdiv_lt : (p + (k' + 1)) / (k' + 2) < p + 1 := by
            apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm p (k' + 2), Nat.add_mul (k' + 1) 1 p, Nat.one_mul]
            have hkp : 1 * p ≤ (k' + 1) * p := Nat.mul_le_mul_right p (by omega)
            rw [show k' + 1 + 1 = k' + 2 by omega] at *
            omega
          dsimp [L]; rw [show k' + 1 + 1 = k' + 2 by omega]; omega
      have h2p_eq : 2 ^ p = 2 ^ L * 2 ^ (p - L) := by
        rw [← Nat.pow_add]; congr 1; omega
      have h3L : 3 * 2 ^ L < 2 ^ (k + 3) * r' := by
        have hcancel : 3 * (2 ^ p - 3 ^ r') < 2 ^ (k + 2) * r' * 2 ^ (p - L) := by
          apply Nat.lt_of_mul_lt_mul_right _ (a := 2 ^ L)
          calc 3 * (2 ^ p - 3 ^ r') * 2 ^ L < 2 ^ (k + 2) * r' * 2 ^ p := hsq
            _ = 2 ^ (k + 2) * r' * 2 ^ (p - L) * 2 ^ L := by rw [h2p_eq]; ac_rfl
        have hmul_p : 3 * 2 ^ L * 2 ^ (p - L) < 2 ^ (k + 3) * r' * 2 ^ (p - L) := by
          calc 3 * 2 ^ L * 2 ^ (p - L) = 3 * (2 ^ L * 2 ^ (p - L)) := by ac_rfl
            _ = 3 * 2 ^ p := by rw [← h2p_eq]
            _ ≤ 3 * (2 * (2 ^ p - 3 ^ r')) := Nat.mul_le_mul_left 3 h2p_le_2D
            _ = 2 * (3 * (2 ^ p - 3 ^ r')) := by ac_rfl
            _ < 2 * (2 ^ (k + 2) * r' * 2 ^ (p - L)) := Nat.mul_lt_mul_of_pos_left hcancel (by decide)
            _ = 2 ^ (k + 3) * r' * 2 ^ (p - L) := by
              rw [Nat.pow_succ (2 : Nat) (k + 2), Nat.mul_comm (2 ^ (k + 2)) 2]; ac_rfl
        exact Nat.lt_of_mul_lt_mul_right hmul_p
      have h3L2 : 3 * 2 ^ (L + 2) < 2 ^ (k + 5) * r' := by
        calc 3 * 2 ^ (L + 2) = 4 * (3 * 2 ^ L) := by
              rw [Nat.pow_add, show (2 ^ 2 : Nat) = 4 by decide]; ac_rfl
          _ < 4 * (2 ^ (k + 3) * r') := Nat.mul_lt_mul_of_pos_left h3L (by decide)
          _ = 2 ^ (k + 5) * r' := by
              have h2e : 4 * 2 ^ (k + 3) = 2 ^ (k + 5) := by
                conv => rhs; rw [show k + 5 = (k + 3) + 2 by omega, Nat.pow_add,
                    show (2 ^ 2 : Nat) = 4 by decide, Nat.mul_comm]
              rw [← Nat.mul_assoc, h2e]
      have hp_le_L2 : p ≤ (k + 1) * (L + 2) := by
        have hdiv := Nat.div_add_mod (p + k) (k + 1)
        have hmod : (p + k) % (k + 1) < k + 1 := Nat.mod_lt (p + k) (by omega)
        have hL2 : L + 2 = (p + k) / (k + 1) := by
          have : 3 ≤ (p + k) / (k + 1) := (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mpr (by omega)
          dsimp [L]; omega
        rw [← hL2] at hdiv
        omega
      have h2p_pow : 2 ^ p ≤ (2 ^ (L + 2)) ^ (k + 1) := by
        calc 2 ^ p ≤ 2 ^ ((k + 1) * (L + 2)) := Nat.pow_le_pow_right (by decide) hp_le_L2
          _ = 2 ^ ((L + 2) * (k + 1)) := by rw [Nat.mul_comm]
          _ = (2 ^ (L + 2)) ^ (k + 1) := Nat.pow_mul 2 (L + 2) (k + 1)
      have hpow_lt : 2 * 3 ^ (r' + k + 1) < (2 ^ (k + 5) * r') ^ (k + 1) := by
        calc 2 * 3 ^ (r' + k + 1) = 3 ^ (k + 1) * (2 * 3 ^ r') := by
              rw [show r' + k + 1 = (k + 1) + r' by omega, Nat.pow_add]; ac_rfl
          _ ≤ 3 ^ (k + 1) * 2 ^ p := Nat.mul_le_mul_left _ h2_3r_le_p
          _ ≤ 3 ^ (k + 1) * (2 ^ (L + 2)) ^ (k + 1) := Nat.mul_le_mul_left _ h2p_pow
          _ = (3 * 2 ^ (L + 2)) ^ (k + 1) := (Nat.mul_pow 3 (2 ^ (L + 2)) (k + 1)).symm
          _ < (2 ^ (k + 5) * r') ^ (k + 1) := pow_lt_pow_left_t2 h3L2 (Nat.succ_pos k)
      omega

/-- General-`k` Subcase 2a/2b Rhin `(14, 458)` impossibility lemma for primitive cycles in `N_k(p, r')`. -/
theorem neighborhood_subcase_2ab_rhin_impossible (k p r' x0 : Nat)
    (hlog : Log23IrrationalityMeasure 14 458)
    (hr' : 1 ≤ r') (hrp : r' < p) (hlt2r : p < 2 * r')
    (hcyc : iterT p x0 = x0) (hodd : oddCount p x0 = r')
    (hprim : ∀ i j, i < j → j < p → iterT i x0 ≠ iterT j x0)
    (hnb : InSwapNeighborhood k p r' (parityWord p x0))
    (hp_ge : 2 * k + 3 ≤ p)
    (hrhin_r : 2 ^ k * (458 * 2 ^ (k + 18) * r' ^ 15) ^ (k + 1) ≤ 3 ^ (r' + k + 1)) :
    False := by
  have h3lt2 : 3 ^ r' < 2 ^ p := by rw [← hodd]; exact cycle_growth_bound hcyc (by omega)
  have hsq := size_squeeze_ineq k p r' x0 hr' hrp hlt2r hcyc hodd hprim hnb hp_ge
  let L := (p + k) / (k + 1) - 2
  have hq_ge3 : 3 ≤ (p + k) / (k + 1) :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mpr (by omega)
  have hL2 : L + 2 = (p + k) / (k + 1) := by dsimp [L]; omega
  have hL_le : L ≤ p := by
    have : (p + k) / (k + 1) ≤ p + k := Nat.div_le_self _ _
    cases k with
    | zero => dsimp [L]; simp
    | succ k' =>
      have hdiv_lt : (p + (k' + 1)) / (k' + 2) < p + 1 := by
        apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm p (k' + 2), Nat.add_mul (k' + 1) 1 p, Nat.one_mul]
        have hkp : 1 * p ≤ (k' + 1) * p := Nat.mul_le_mul_right p (by omega)
        rw [show k' + 1 + 1 = k' + 2 by omega] at *
        omega
      dsimp [L]; rw [show k' + 1 + 1 = k' + 2 by omega]; omega
  have hp_le_L2 : p ≤ (k + 1) * (L + 2) := by
    have hdiv := Nat.div_add_mod (p + k) (k + 1)
    have hmod : (p + k) % (k + 1) < k + 1 := Nat.mod_lt (p + k) (by omega)
    rw [← hL2] at hdiv
    omega
  have h2p_eq : 2 ^ p = 2 ^ L * 2 ^ (p - L) := by rw [← Nat.pow_add]; congr 1; omega
  have hcancel : 3 * (2 ^ p - 3 ^ r') < 2 ^ (k + 2) * r' * 2 ^ (p - L) := by
    apply Nat.lt_of_mul_lt_mul_right _ (a := 2 ^ L)
    calc 3 * (2 ^ p - 3 ^ r') * 2 ^ L < 2 ^ (k + 2) * r' * 2 ^ p := hsq
      _ = 2 ^ (k + 2) * r' * 2 ^ (p - L) * 2 ^ L := by rw [h2p_eq]; ac_rfl
  by_cases h2a : 2 * 3 ^ r' ≤ 2 ^ p
  · have h2p_le_2D : 2 ^ p ≤ 2 * (2 ^ p - 3 ^ r') := by omega
    have h3L : 3 * 2 ^ L < 2 ^ (k + 3) * r' := by
      have hmul_p : 3 * 2 ^ L * 2 ^ (p - L) < 2 ^ (k + 3) * r' * 2 ^ (p - L) := by
        calc 3 * 2 ^ L * 2 ^ (p - L) = 3 * 2 ^ p := by rw [Nat.mul_assoc, ← h2p_eq]
          _ ≤ 2 * (3 * (2 ^ p - 3 ^ r')) := by omega
          _ < 2 * (2 ^ (k + 2) * r' * 2 ^ (p - L)) := Nat.mul_lt_mul_of_pos_left hcancel (by decide)
          _ = 2 ^ (k + 3) * r' * 2 ^ (p - L) := by
              rw [Nat.pow_succ (2 : Nat) (k + 2), Nat.mul_comm (2 ^ (k + 2)) 2]; ac_rfl
      exact Nat.lt_of_mul_lt_mul_right hmul_p
    have h3L2 : 3 * 2 ^ (L + 2) < 2 ^ (k + 5) * r' := by
      calc 3 * 2 ^ (L + 2) = 4 * (3 * 2 ^ L) := by
            rw [Nat.pow_add, show (2 ^ 2 : Nat) = 4 by decide]; ac_rfl
        _ < 4 * (2 ^ (k + 3) * r') := Nat.mul_lt_mul_of_pos_left h3L (by decide)
        _ = 2 ^ (k + 5) * r' := by
            have h2e : 4 * 2 ^ (k + 3) = 2 ^ (k + 5) := by
              conv => rhs; rw [show k + 5 = (k + 3) + 2 by omega, Nat.pow_add,
                  show (2 ^ 2 : Nat) = 4 by decide, Nat.mul_comm]
            rw [← Nat.mul_assoc, h2e]
    have h2p_pow : 2 ^ p ≤ (2 ^ (L + 2)) ^ (k + 1) := by
      calc 2 ^ p ≤ 2 ^ ((k + 1) * (L + 2)) := Nat.pow_le_pow_right (by decide) hp_le_L2
        _ = 2 ^ ((L + 2) * (k + 1)) := by rw [Nat.mul_comm]
        _ = (2 ^ (L + 2)) ^ (k + 1) := Nat.pow_mul 2 (L + 2) (k + 1)
    have hpow_lt : 2 * 3 ^ (r' + k + 1) < (2 ^ (k + 5) * r') ^ (k + 1) := by
      calc 2 * 3 ^ (r' + k + 1) = 3 ^ (k + 1) * (2 * 3 ^ r') := by
            rw [show r' + k + 1 = (k + 1) + r' by omega, Nat.pow_add]; ac_rfl
        _ ≤ 3 ^ (k + 1) * 2 ^ p := Nat.mul_le_mul_left _ h2a
        _ ≤ 3 ^ (k + 1) * (2 ^ (L + 2)) ^ (k + 1) := Nat.mul_le_mul_left _ h2p_pow
        _ = (3 * 2 ^ (L + 2)) ^ (k + 1) := (Nat.mul_pow 3 (2 ^ (L + 2)) (k + 1)).symm
        _ < (2 ^ (k + 5) * r') ^ (k + 1) := pow_lt_pow_left_t2 h3L2 (Nat.succ_pos k)
    have hle_big : 2 ^ (k + 5) * r' ≤ 458 * 2 ^ (k + 18) * r' ^ 15 := by
      have h2exp : 2 ^ (k + 18) = 2 ^ 13 * 2 ^ (k + 5) := by rw [← Nat.pow_add]; congr 1; omega
      have hr_pow : 1 ≤ r' ^ 14 := Nat.pow_pos hr'
      have hr15 : r' ^ 15 = r' ^ 14 * r' := by rw [Nat.pow_succ]
      rw [h2exp, hr15]
      calc 2 ^ (k + 5) * r' = 1 * (2 ^ (k + 5) * r') := (Nat.one_mul _).symm
        _ ≤ (458 * 2 ^ 13 * r' ^ 14) * (2 ^ (k + 5) * r') := by
            apply Nat.mul_le_mul_right
            have : 1 ≤ 458 * 2 ^ 13 := by decide
            exact Nat.le_trans this (Nat.le_mul_of_pos_right _ hr_pow)
        _ = 458 * (2 ^ 13 * 2 ^ (k + 5)) * (r' ^ 14 * r') := by ac_rfl
    have hpow_big : (2 ^ (k + 5) * r') ^ (k + 1) ≤ 2 ^ k * (458 * 2 ^ (k + 18) * r' ^ 15) ^ (k + 1) := by
      have h1 : (2 ^ (k + 5) * r') ^ (k + 1) ≤ (458 * 2 ^ (k + 18) * r' ^ 15) ^ (k + 1) :=
        Nat.pow_le_pow_left hle_big (k + 1)
      have h2 : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
      calc (2 ^ (k + 5) * r') ^ (k + 1)
          = 1 * (2 ^ (k + 5) * r') ^ (k + 1) := (Nat.one_mul _).symm
        _ ≤ 2 ^ k * (458 * 2 ^ (k + 18) * r' ^ 15) ^ (k + 1) := Nat.mul_le_mul h2 h1
    have : 3 ^ (r' + k + 1) ≤ 2 * 3 ^ (r' + k + 1) := by omega
    omega
  · have h2b : 2 ^ p < 2 * 3 ^ r' := by omega
    have hp_ge2 : 2 ≤ p := by omega
    have hrhin := hlog.2 p r' hp_ge2 hr' h3lt2
    have hp14 : p ^ 14 ≤ (2 * r') ^ 14 := Nat.pow_le_pow_left (by omega) 14
    have h3r1 : 3 ^ (r' + 1) < 458 * 2 ^ (k + 16) * r' ^ 15 * 2 ^ (p - L) := by
      rw [Nat.pow_succ, Nat.mul_comm (3 ^ r') 3]
      calc 3 * 3 ^ r' ≤ 3 * (458 * p ^ 14 * (2 ^ p - 3 ^ r')) := Nat.mul_le_mul_left 3 hrhin
        _ = 458 * p ^ 14 * (3 * (2 ^ p - 3 ^ r')) := by ac_rfl
        _ ≤ 458 * (2 * r') ^ 14 * (3 * (2 ^ p - 3 ^ r')) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 458 hp14)
        _ < 458 * (2 * r') ^ 14 * (2 ^ (k + 2) * r' * 2 ^ (p - L)) :=
            Nat.mul_lt_mul_of_pos_left hcancel (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))
        _ = 458 * 2 ^ (k + 16) * r' ^ 15 * 2 ^ (p - L) := by
            rw [Nat.mul_pow, Nat.pow_succ r' 14]
            have h2exp : 2 ^ 14 * 2 ^ (k + 2) = 2 ^ (k + 16) := by
              rw [← Nat.pow_add]; congr 1; omega
            calc 458 * (2 ^ 14 * r' ^ 14) * (2 ^ (k + 2) * r' * 2 ^ (p - L))
                = 458 * (2 ^ 14 * 2 ^ (k + 2)) * (r' ^ 14 * r') * 2 ^ (p - L) := by ac_rfl
              _ = 458 * 2 ^ (k + 16) * (r' ^ 14 * r') * 2 ^ (p - L) := by rw [h2exp]
    have hmul_pL : (k + 1) * (p - L) ≤ k * p + 2 * (k + 1) := by
      have h1 : (k + 1) * p = (k + 1) * L + (k + 1) * (p - L) := by
        rw [← Nat.mul_add]; congr 1; omega
      have h2 : p ≤ (k + 1) * (L + 2) := hp_le_L2
      have h3 : (k + 1) * p = k * p + p := by rw [Nat.add_mul, Nat.one_mul]
      rw [Nat.mul_add] at h2
      omega
    have h2pL_pow : (2 ^ (p - L)) ^ (k + 1) < (2 ^ 2) ^ (k + 1) * 2 ^ k * 3 ^ (k * r') := by
      have h1 : (2 ^ (p - L)) ^ (k + 1) = 2 ^ ((k + 1) * (p - L)) := by
        rw [← Nat.pow_mul, Nat.mul_comm]
      have h2 : 2 ^ ((k + 1) * (p - L)) ≤ 2 ^ (k * p + 2 * (k + 1)) :=
        Nat.pow_le_pow_right (by decide) hmul_pL
      have h3 : 2 ^ (k * p + 2 * (k + 1)) = (2 ^ 2) ^ (k + 1) * (2 ^ p) ^ k := by
        rw [Nat.pow_add, ← Nat.pow_mul 2 2 (k + 1), ← Nat.pow_mul 2 p k, Nat.mul_comm p k, Nat.mul_comm]
      have h4 : (2 ^ p) ^ k ≤ (2 * 3 ^ r') ^ k := Nat.pow_le_pow_left (by omega) k
      have h5 : (2 ^ p) ^ k < (2 * 3 ^ r') ^ k ∨ k = 0 := by
        cases k with
        | zero => right; rfl
        | succ k' => left; exact pow_lt_pow_left_t2 h2b (Nat.succ_pos k')
      rw [h1]
      rcases h5 with hlt | hk0
      · calc 2 ^ ((k + 1) * (p - L)) ≤ (2 ^ 2) ^ (k + 1) * (2 ^ p) ^ k := h3 ▸ h2
          _ < (2 ^ 2) ^ (k + 1) * (2 * 3 ^ r') ^ k := Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos (by decide))
          _ = (2 ^ 2) ^ (k + 1) * 2 ^ k * 3 ^ (k * r') := by
              rw [Nat.mul_pow, ← Nat.pow_mul 3 r' k, Nat.mul_comm r' k, Nat.mul_assoc]
      · subst hk0
        simp only [Nat.zero_add, Nat.pow_one, Nat.zero_mul, Nat.pow_zero, Nat.mul_one] at h2 ⊢
        have hL_eq : L = p - 2 := by dsimp [L]; simp
        have hsub : p - L = 2 := by omega
        exfalso
        have hpow_le : (3 ^ (r' + 1)) ^ 1 < (458 * 2 ^ (0 + 16) * r' ^ 15 * 2 ^ (p - L)) ^ 1 := by
          simpa using h3r1
        rw [Nat.pow_one, Nat.pow_one] at hpow_le
        have hpow_eq : 2 ^ (p - L) = 2 ^ 2 := by rw [hsub]
        rw [hpow_eq] at hpow_le
        have h18 : 2 ^ (0 + 16) * 2 ^ 2 = 2 ^ (0 + 18) := by decide
        have hfin : 3 ^ (r' + 0 + 1) < 2 ^ 0 * (458 * 2 ^ (0 + 18) * r' ^ 15) ^ (0 + 1) := by
          calc 3 ^ (r' + 0 + 1) = 3 ^ (r' + 1) := by simp
            _ < 458 * 2 ^ (0 + 16) * r' ^ 15 * 2 ^ 2 := hpow_le
            _ = 458 * (2 ^ (0 + 16) * 2 ^ 2) * r' ^ 15 := by ac_rfl
            _ = 2 ^ 0 * (458 * 2 ^ (0 + 18) * r' ^ 15) ^ (0 + 1) := by rw [h18]; simp
        exact absurd hfin (Nat.not_lt.mpr hrhin_r)
    have hpow_strict := pow_lt_pow_left_t2 h3r1 (Nat.succ_pos k)
    rw [Nat.mul_pow] at hpow_strict
    have hLHS : (3 ^ (r' + 1)) ^ (k + 1) = 3 ^ (r' + k + 1) * 3 ^ (k * r') := by
      rw [← Nat.pow_mul, ← Nat.pow_add]
      congr 1; rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_comm r' k]; omega
    have hRHS_le : (458 * 2 ^ (k + 16) * r' ^ 15) ^ (k + 1) * (2 ^ (p - L)) ^ (k + 1) ≤
        2 ^ k * (458 * 2 ^ (k + 18) * r' ^ 15) ^ (k + 1) * 3 ^ (k * r') := by
      have hle' := Nat.le_of_lt h2pL_pow
      let A := 458 * 2 ^ (k + 16) * r' ^ 15
      let B := 458 * 2 ^ (k + 18) * r' ^ 15
      have hre : A * (2 ^ 2) = B := by
        have h2e : 2 ^ (k + 16) * 2 ^ 2 = 2 ^ (k + 18) := by rw [← Nat.pow_add]
        dsimp [A, B]
        rw [show (4 : Nat) = 2 ^ 2 by decide]
        rw [Nat.mul_assoc (458 * 2 ^ (k + 16)) (r' ^ 15) (2 ^ 2),
            Nat.mul_comm (r' ^ 15) (2 ^ 2),
            ← Nat.mul_assoc (458 * 2 ^ (k + 16)) (2 ^ 2) (r' ^ 15),
            Nat.mul_assoc 458 (2 ^ (k + 16)) (2 ^ 2),
            h2e]
      have hmp : A ^ (k + 1) * (2 ^ 2) ^ (k + 1) = B ^ (k + 1) := by
        rw [← Nat.mul_pow, hre]
      have hmul_c : A ^ (k + 1) * ((2 ^ 2) ^ (k + 1) * 2 ^ k * 3 ^ (k * r')) =
          2 ^ k * B ^ (k + 1) * 3 ^ (k * r') := by
        rw [← Nat.mul_assoc (A ^ (k + 1)) ((2 ^ 2) ^ (k + 1) * 2 ^ k) (3 ^ (k * r')),
            ← Nat.mul_assoc (A ^ (k + 1)) ((2 ^ 2) ^ (k + 1)) (2 ^ k),
            hmp, Nat.mul_comm (B ^ (k + 1)) (2 ^ k)]
      exact Nat.le_trans (Nat.mul_le_mul_left _ hle') (Nat.le_of_eq hmul_c)
    have hmul_lt : 3 ^ (r' + k + 1) * 3 ^ (k * r') <
        2 ^ k * (458 * 2 ^ (k + 18) * r' ^ 15) ^ (k + 1) * 3 ^ (k * r') := by
      rw [← hLHS]; exact Nat.lt_of_lt_of_le hpow_strict hRHS_le
    have hfin := Nat.lt_of_mul_lt_mul_right hmul_lt
    exact absurd hfin (Nat.not_lt.mpr hrhin_r)

private theorem rhin_ind_of_step (k r0 : Nat)
    (hbase : 2 ^ k * (458 * 2 ^ (k + 18) * r0 ^ 15) ^ (k + 1) ≤ 3 ^ (r0 + k + 1))
    (hstep : (r0 + 1) ^ (15 * (k + 1)) ≤ 3 * r0 ^ (15 * (k + 1))) :
    ∀ r : Nat, r0 ≤ r → 2 ^ k * (458 * 2 ^ (k + 18) * r ^ 15) ^ (k + 1) ≤ 3 ^ (r + k + 1) := by
  have hr0_pos : 1 ≤ r0 := by
    apply Classical.byContradiction
    intro h0
    have hz : r0 = 0 := by omega
    subst hz
    have h1 : 1 ^ (15 * (k + 1)) = 1 := Nat.one_pow _
    have h0' : 0 ^ (15 * (k + 1)) = 0 := Nat.zero_pow (by omega)
    rw [h1, h0', Nat.mul_zero] at hstep
    omega
  have hgen_step : ∀ r : Nat, r0 ≤ r → (r + 1) ^ (15 * (k + 1)) ≤ 3 * r ^ (15 * (k + 1)) := by
    intro r hr
    have hr_mul : r0 * (r + 1) ≤ (r0 + 1) * r := by
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_comm r0 r]; omega
    have hpow := Nat.pow_le_pow_left hr_mul (15 * (k + 1))
    rw [Nat.mul_pow, Nat.mul_pow] at hpow
    have hle : r0 ^ (15 * (k + 1)) * (r + 1) ^ (15 * (k + 1)) ≤
        r0 ^ (15 * (k + 1)) * (3 * r ^ (15 * (k + 1))) := by
      calc r0 ^ (15 * (k + 1)) * (r + 1) ^ (15 * (k + 1))
          ≤ (r0 + 1) ^ (15 * (k + 1)) * r ^ (15 * (k + 1)) := hpow
        _ ≤ 3 * r0 ^ (15 * (k + 1)) * r ^ (15 * (k + 1)) := Nat.mul_le_mul_right _ hstep
        _ = r0 ^ (15 * (k + 1)) * (3 * r ^ (15 * (k + 1))) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left hle (Nat.pow_pos hr0_pos)
  intro r hr
  obtain ⟨d, rfl⟩ : ∃ d, r = r0 + d := ⟨r - r0, by omega⟩
  induction d with
  | zero => simpa using hbase
  | succ d ih =>
    have hst := hgen_step (r0 + d) (by omega)
    let C := 458 * 2 ^ (k + 18)
    have h1 : (C * (r0 + (d + 1)) ^ 15) ^ (k + 1) ≤ 3 * (C * (r0 + d) ^ 15) ^ (k + 1) := by
      have hst' : (r0 + (d + 1)) ^ (15 * (k + 1)) ≤ 3 * (r0 + d) ^ (15 * (k + 1)) := by
        rw [show r0 + (d + 1) = r0 + d + 1 by omega]; exact hst
      rw [Nat.mul_pow C ((r0 + (d + 1)) ^ 15) (k + 1),
          Nat.mul_pow C ((r0 + d) ^ 15) (k + 1),
          ← Nat.pow_mul (r0 + (d + 1)) 15 (k + 1),
          ← Nat.pow_mul (r0 + d) 15 (k + 1)]
      have hmul1 : C ^ (k + 1) * (r0 + (d + 1)) ^ (15 * (k + 1)) ≤
          C ^ (k + 1) * (3 * (r0 + d) ^ (15 * (k + 1))) := Nat.mul_le_mul_left _ hst'
      rw [Nat.mul_comm 3 ((r0 + d) ^ (15 * (k + 1))), ← Nat.mul_assoc,
          Nat.mul_comm (C ^ (k + 1) * (r0 + d) ^ (15 * (k + 1))) 3] at hmul1
      exact hmul1
    have hexp : r0 + (d + 1) + k + 1 = (r0 + d + k + 1) + 1 := by omega
    rw [hexp, Nat.pow_succ 3 (r0 + d + k + 1), Nat.mul_comm (3 ^ (r0 + d + k + 1)) 3]
    have hmul2 : 2 ^ k * (C * (r0 + (d + 1)) ^ 15) ^ (k + 1) ≤
        2 ^ k * (3 * (C * (r0 + d) ^ 15) ^ (k + 1)) := Nat.mul_le_mul_left _ h1
    rw [← Nat.mul_assoc (2 ^ k) 3 _, Nat.mul_comm (2 ^ k) 3, Nat.mul_assoc 3 (2 ^ k) _] at hmul2
    exact Nat.le_trans hmul2 (Nat.mul_le_mul_left 3 (ih (Nat.le_add_right r0 d)))

private theorem neighborhood_rhin_subcase_reduction_of_scan (k r0 X_max N r x0 : Nat)
    (hlog : Log23IrrationalityMeasure 14 458)
    (hk : k ≤ 20) (hr0_lt : r0 < 2000)
    (hscan_all : ∀ r' : Nat, 1 ≤ r' → r' < r0 → scanRemnantOne k r' X_max = true)
    (hrhin : ∀ r' : Nat, r0 ≤ r' → 2 ^ k * (458 * 2 ^ (k + 18) * r' ^ 15) ^ (k + 1) ≤ 3 ^ (r' + k + 1))
    (hr : 1 ≤ r) (hrN : r < N) (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hnb : InSwapNeighborhood k N r (parityWord N x0))
    (hreach1 : ∀ y : Nat, 2 ≤ y → y ≤ X_max → ∃ m : Nat, iterT m y = 1) :
    False := by
  obtain ⟨p, r', q, hr', hr'p, _, _, _, _, hcp, hoddp, hminp, hprimp, hnbp⟩ :=
    neighborhood_cycle_minimal_period_reduction k N r x0 hr hrN hcyc hodd hmin hnb
  by_cases hge2r : 2 * r' ≤ p
  · exact cycle_ge_2r_exclusion p r' x0 hr' hr'p hge2r hcp hoddp hminp
  · have hlt2r : p < 2 * r' := by omega
    by_cases hr'_lt : r' < r0
    · have hscan_r := hscan_all r' hr' hr'_lt
      obtain ⟨jmin, hjmin_lt, hjmin_le⟩ :=
        cycle_xmin_le_of_scanRemnant k p r' x0 X_max hk hr' hr'p hlt2r (by omega)
          hcp hoddp hprimp hnbp hscan_r
      have hjmin_ge2 : 2 ≤ iterT jmin x0 := hminp jmin hjmin_lt
      obtain ⟨m, hm1⟩ := hreach1 (iterT jmin x0) hjmin_ge2 hjmin_le
      have hm_cyc : iterT m (iterT jmin x0) = iterT ((jmin + m) % p) x0 := by
        rw [← iterT_add_t2, ← iterT_mod_cyc_t2 (by omega) hcp (jmin + m)]
      have hge2 : 2 ≤ iterT ((jmin + m) % p) x0 := hminp _ (Nat.mod_lt _ (by omega))
      omega
    · have hr'_ge : r0 ≤ r' := by omega
      have hsub_ge : 2 * k + 3 ≤ p ∨ p ≤ 2 * k + 2 := by omega
      rcases hsub_ge with hp_ge | hp_le
      · exact neighborhood_subcase_2ab_rhin_impossible k p r' x0 hlog hr' hr'p hlt2r hcp hoddp hprimp hnbp
          hp_ge (hrhin r' hr'_ge)
      · have hr_lt_p : r' < 2 * k + 2 := by omega
        exfalso
        have hlt_pow : 3 ^ (r' + k + 1) < 2 ^ k * (458 * 2 ^ (k + 18) * r' ^ 15) ^ (k + 1) := by
          have h3_le : 3 ^ (r' + k + 1) ≤ 3 ^ (3 * k + 2) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          have hpow3 : 3 ^ (3 * k + 2) = 9 * 27 ^ k := by
            rw [show 3 * k + 2 = 2 + 3 * k by omega, Nat.pow_add 3 2 (3 * k),
                Nat.pow_mul 3 3 k,
                show (3 ^ 3 : Nat) = 27 by decide, show (3 ^ 2 : Nat) = 9 by decide]
          have hbig : 9 * 27 ^ k < 2 ^ k * (458 * 2 ^ (k + 18) * r' ^ 15) ^ (k + 1) := by
            have hbase_big : 27 < 458 * 2 ^ (k + 18) * r' ^ 15 := by
              have h1 : 458 * 2 ^ 18 ≤ 458 * 2 ^ (k + 18) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
              have h2 : 1 ≤ r' ^ 15 := Nat.pow_pos hr'
              have h3 : 27 < 458 * 2 ^ 18 := by decide
              calc 27 < 458 * 2 ^ 18 := h3
                _ ≤ 458 * 2 ^ (k + 18) := h1
                _ ≤ 458 * 2 ^ (k + 18) * r' ^ 15 := Nat.le_mul_of_pos_right _ h2
            have h2k : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
            have h9 : 9 < 458 * 2 ^ (k + 18) * r' ^ 15 := by omega
            rw [Nat.pow_succ _ k, Nat.mul_comm _ (458 * 2 ^ (k + 18) * r' ^ 15)]
            calc 9 * 27 ^ k ≤ 9 * (458 * 2 ^ (k + 18) * r' ^ 15) ^ k :=
                  Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left (Nat.le_of_lt hbase_big) k)
              _ < (458 * 2 ^ (k + 18) * r' ^ 15) * (458 * 2 ^ (k + 18) * r' ^ 15) ^ k :=
                  Nat.mul_lt_mul_of_pos_right h9 (Nat.pow_pos (by omega))
              _ ≤ 2 ^ k * ((458 * 2 ^ (k + 18) * r' ^ 15) * (458 * 2 ^ (k + 18) * r' ^ 15) ^ k) :=
                  Nat.le_mul_of_pos_left _ h2k
          omega
        have := hrhin r' hr'_ge
        omega

/-- General parameterized `(k, r0, X_max)` exclusion theorem reducing any nontrivial cycle
    in `N_k(N, r)` (`0 ≤ k`) under `Log23IrrationalityMeasure 14 458` + `scanRemnantTree` + Rhin threshold
    to an integer cycle value `≤ X_max` (without any Barina assumption). -/
theorem neighborhood_rhin_subcase_reduction (k r0 X_max N r x0 : Nat)
    (hlog : Log23IrrationalityMeasure 14 458)
    (hk : k ≤ 20) (hr0_lt : r0 < 2000)
    (hscan : scanRemnantTree k r0 X_max 11 1 = true)
    (hrhin : ∀ r' : Nat, r0 ≤ r' → 2 ^ k * (458 * 2 ^ (k + 18) * r' ^ 15) ^ (k + 1) ≤ 3 ^ (r' + k + 1))
    (hr : 1 ≤ r) (hrN : r < N) (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hnb : InSwapNeighborhood k N r (parityWord N x0))
    (hreach1 : ∀ y : Nat, 2 ≤ y → y ≤ X_max → ∃ m : Nat, iterT m y = 1) :
    False :=
  neighborhood_rhin_subcase_reduction_of_scan k r0 X_max N r x0 hlog hk hr0_lt
    (fun r' hr1 hrlt => scanRemnantTree_sound k r0 X_max 11 1 (by decide) hscan r' hr1 (by omega) hr1 hrlt)
    hrhin hr hrN hcyc hodd hmin hnb hreach1

/-! ### 2.2 Finite-Remnant `reach1` Verification (`2 ≤ x0 ≤ 6,749`) & `0 ≤ k ≤ 10` Cutoffs -/

private def reachDescendFuel : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, x0, cur =>
    if cur == 1 || cur < x0 then true else reachDescendFuel fuel x0 (T cur)

private theorem T_pos_t2 {n : Nat} (hn : 1 ≤ n) : 1 ≤ T n := by
  unfold T
  by_cases hev : n % 2 = 0
  · simp [hev]; omega
  · simp [hev]; omega

private theorem reachDescendFuel_sound : ∀ fuel x0 cur : Nat,
    1 ≤ cur → reachDescendFuel fuel x0 cur = true →
    ∃ m : Nat, 1 ≤ iterT m cur ∧ (iterT m cur = 1 ∨ iterT m cur < x0) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; simp [reachDescendFuel] at h
  | succ fuel ih =>
    intro x0 cur hcur h
    unfold reachDescendFuel at h
    by_cases hdone : (cur == 1 || cur < x0) = true
    · have hdisj : cur = 1 ∨ cur < x0 := by
        rcases Bool.or_eq_true_iff.mp hdone with h1 | h2
        · left; exact beq_iff_eq.mp h1
        · right; exact of_decide_eq_true h2
      exact ⟨0, hcur, hdisj⟩
    · have hf : (cur == 1 || cur < x0) = false := Bool.eq_false_iff.mpr hdone
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨m, hm1, hmd⟩ := ih x0 (T cur) (T_pos_t2 hcur) h
      exact ⟨m + 1, by rw [Nat.add_comm, iterT_add_t2]; exact hm1,
        by rw [Nat.add_comm, iterT_add_t2]; exact hmd⟩

/-- Structural binary-tree check of `reachDescendFuel 96 x x` for `max 2 lo ≤ x < lo + 2 ^ depth`. -/
private def checkReachTree (hi : Nat) : Nat → Nat → Bool
  | 0, x => if 2 ≤ x ∧ x ≤ hi then reachDescendFuel 96 x x else true
  | depth + 1, lo =>
    checkReachTree hi depth lo && checkReachTree hi depth (lo + fastPowAux 12 2 depth)

private theorem checkReachTree_sound (hi : Nat) :
    ∀ depth lo : Nat, depth ≤ 11 →
      checkReachTree hi depth lo = true →
      ∀ x : Nat, lo ≤ x → x < lo + 2 ^ depth → 2 ≤ x → x ≤ hi →
        ∃ m : Nat, 1 ≤ iterT m x ∧ (iterT m x = 1 ∨ iterT m x < x) := by
  intro depth
  induction depth with
  | zero =>
    intro lo _ htr x h1 h2 hx2 hxhi
    have hxe : x = lo := by simp at h2; omega
    subst hxe
    simp only [checkReachTree, hx2, hxhi, and_self, ↓reduceIte] at htr
    exact reachDescendFuel_sound 96 x x (by omega) htr
  | succ depth ih =>
    intro lo hle htr x h1 h2 hx2 hxhi
    simp only [checkReachTree, Bool.and_eq_true] at htr
    have hpow_eq : fastPowAux 12 2 depth = 2 ^ depth := by
      apply fastPowAux_eq
      have hlt_pow : ∀ n : Nat, n < 2 ^ n := by
        intro n
        induction n with
        | zero => decide
        | succ d ihd =>
          rw [Nat.pow_succ, Nat.mul_comm]
          have hpos : 1 ≤ 2 ^ d := Nat.pow_pos (by decide)
          exact Nat.lt_of_le_of_lt (by omega : d + 1 ≤ 2 ^ d) (by omega : 2 ^ d < 2 * 2 ^ d)
      have : depth < 2 ^ depth := hlt_pow depth
      have h10 : depth ≤ 10 := by omega
      have h2le : 2 ^ depth ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) h10
      have h210 : 2 ^ 10 < 2 ^ 12 := by decide
      omega
    rw [hpow_eq] at htr
    by_cases hmid : x < lo + 2 ^ depth
    · exact ih lo (by omega) htr.1 x h1 hmid hx2 hxhi
    · have h2s : 2 ^ (depth + 1) = 2 ^ depth + 2 ^ depth := by
        rw [Nat.pow_succ, Nat.mul_two]
      exact ih (lo + 2 ^ depth) (by omega) htr.2 x (by omega) (by omega) hx2 hxhi

private theorem reach_chunk0 : checkReachTree 6749 11 0 = true := by decide
private theorem reach_chunk1 : checkReachTree 6749 11 2048 = true := by decide
private theorem reach_chunk2 : checkReachTree 6749 11 4096 = true := by decide
private theorem reach_chunk3 : checkReachTree 6749 11 6144 = true := by decide

private theorem reach1_upto_6749 (y : Nat) (hy2 : 2 ≤ y) (hyhi : y ≤ 6749) :
    ∃ m : Nat, iterT m y = 1 := by
  refine Nat.strongRecOn (motive := fun n => 2 ≤ n → n ≤ 6749 → ∃ m : Nat, iterT m n = 1) y
    (fun z ih hz2 hzhi => ?_) hy2 hyhi
  have hstep : ∃ m1 : Nat, 1 ≤ iterT m1 z ∧ (iterT m1 z = 1 ∨ iterT m1 z < z) := by
    by_cases h1 : z < 2048
    · exact checkReachTree_sound 6749 11 0 (Nat.le_refl _) reach_chunk0 z (by omega) h1 hz2 hzhi
    · by_cases h2 : z < 4096
      · exact checkReachTree_sound 6749 11 2048 (Nat.le_refl _) reach_chunk1 z (by omega) h2 hz2 hzhi
      · by_cases h3 : z < 6144
        · exact checkReachTree_sound 6749 11 4096 (Nat.le_refl _) reach_chunk2 z (by omega) h3 hz2 hzhi
        · exact checkReachTree_sound 6749 11 6144 (Nat.le_refl _) reach_chunk3 z (by omega) (by omega) hz2 hzhi
  obtain ⟨m1, hm1_pos, hm1_disj⟩ := hstep
  rcases hm1_disj with h1 | hlt
  · exact ⟨m1, h1⟩
  · by_cases heq1 : iterT m1 z = 1
    · exact ⟨m1, heq1⟩
    · obtain ⟨m2, hm2⟩ := ih (iterT m1 z) hlt (by omega) (by omega)
      exact ⟨m1 + m2, by rw [iterT_add_t2, hm2]⟩

private theorem scanRemnantTree_chunks_sound (k r0 X_max : Nat)
    (hc0 : scanRemnantTree k r0 X_max 8 1 = true)
    (hc1 : scanRemnantTree k r0 X_max 8 257 = true)
    (hc2 : scanRemnantTree k r0 X_max 8 513 = true)
    (hc3 : scanRemnantTree k r0 X_max 8 769 = true)
    (hc4 : scanRemnantTree k r0 X_max 8 1025 = true)
    (hc5 : scanRemnantTree k r0 X_max 8 1281 = true)
    (hr0 : r0 ≤ 1537) :
    ∀ r : Nat, 1 ≤ r → r < r0 → scanRemnantOne k r X_max = true := by
  intro r hr1 hr_lt
  by_cases h1 : r < 257
  · exact scanRemnantTree_sound k r0 X_max 8 1 (by decide) hc0 r hr1 h1 hr1 hr_lt
  · by_cases h2 : r < 513
    · exact scanRemnantTree_sound k r0 X_max 8 257 (by decide) hc1 r (by omega) h2 hr1 hr_lt
    · by_cases h3 : r < 769
      · exact scanRemnantTree_sound k r0 X_max 8 513 (by decide) hc2 r (by omega) h3 hr1 hr_lt
      · by_cases h4 : r < 1025
        · exact scanRemnantTree_sound k r0 X_max 8 769 (by decide) hc3 r (by omega) h4 hr1 hr_lt
        · by_cases h5 : r < 1281
          · exact scanRemnantTree_sound k r0 X_max 8 1025 (by decide) hc4 r (by omega) h5 hr1 hr_lt
          · exact scanRemnantTree_sound k r0 X_max 8 1281 (by decide) hc5 r (by omega) (by omega) hr1 hr_lt

private theorem scan_k0 : scanRemnantTree 0 75 6749 11 1 = true := by decide
private theorem scan_k1 : scanRemnantTree 1 175 6749 11 1 = true := by decide
private theorem scan_k2 : scanRemnantTree 2 285 6749 11 1 = true := by decide
private theorem scan_k3 : scanRemnantTree 3 401 6749 11 1 = true := by decide
private theorem scan_k4 : scanRemnantTree 4 523 6749 11 1 = true := by decide
private theorem scan_k5 : scanRemnantTree 5 649 6749 11 1 = true := by decide
private theorem scan_k6 : scanRemnantTree 6 779 6749 11 1 = true := by decide
private theorem scan_k7 : scanRemnantTree 7 912 6749 11 1 = true := by decide

private theorem scan_k8_c0 : scanRemnantTree 8 1049 6749 8 1 = true := by decide
private theorem scan_k8_c1 : scanRemnantTree 8 1049 6749 8 257 = true := by decide
private theorem scan_k8_c2 : scanRemnantTree 8 1049 6749 8 513 = true := by decide
private theorem scan_k8_c3 : scanRemnantTree 8 1049 6749 8 769 = true := by decide
private theorem scan_k8_c4 : scanRemnantTree 8 1049 6749 8 1025 = true := by decide
private theorem scan_k8_c5 : scanRemnantTree 8 1049 6749 8 1281 = true := by decide

private theorem scan_k9_c0 : scanRemnantTree 9 1189 6749 8 1 = true := by decide
private theorem scan_k9_c1 : scanRemnantTree 9 1189 6749 8 257 = true := by decide
private theorem scan_k9_c2 : scanRemnantTree 9 1189 6749 8 513 = true := by decide
private theorem scan_k9_c3 : scanRemnantTree 9 1189 6749 8 769 = true := by decide
private theorem scan_k9_c4 : scanRemnantTree 9 1189 6749 8 1025 = true := by decide
private theorem scan_k9_c5 : scanRemnantTree 9 1189 6749 8 1281 = true := by decide

private theorem scan_k10_c0 : scanRemnantTree 10 1332 6749 8 1 = true := by decide
private theorem scan_k10_c1 : scanRemnantTree 10 1332 6749 8 257 = true := by decide
private theorem scan_k10_c2 : scanRemnantTree 10 1332 6749 8 513 = true := by decide
private theorem scan_k10_c3 : scanRemnantTree 10 1332 6749 8 769 = true := by decide
private theorem scan_k10_c4 : scanRemnantTree 10 1332 6749 8 1025 = true := by decide
private theorem scan_k10_c5 : scanRemnantTree 10 1332 6749 8 1281 = true := by decide

section
set_option exponentiation.threshold 2000

private theorem rhin_k0 : ∀ r : Nat, 75 ≤ r → 2 ^ 0 * (458 * 2 ^ (0 + 18) * r ^ 15) ^ (0 + 1) ≤ 3 ^ (r + 0 + 1) :=
  rhin_ind_of_step 0 75 (by decide) (by decide)

private theorem rhin_k1 : ∀ r : Nat, 175 ≤ r → 2 ^ 1 * (458 * 2 ^ (1 + 18) * r ^ 15) ^ (1 + 1) ≤ 3 ^ (r + 1 + 1) :=
  rhin_ind_of_step 1 175 (by decide) (by decide)

private theorem rhin_k2 : ∀ r : Nat, 285 ≤ r → 2 ^ 2 * (458 * 2 ^ (2 + 18) * r ^ 15) ^ (2 + 1) ≤ 3 ^ (r + 2 + 1) :=
  rhin_ind_of_step 2 285 (by decide) (by decide)

private theorem rhin_k3 : ∀ r : Nat, 401 ≤ r → 2 ^ 3 * (458 * 2 ^ (3 + 18) * r ^ 15) ^ (3 + 1) ≤ 3 ^ (r + 3 + 1) :=
  rhin_ind_of_step 3 401 (by decide) (by decide)

private theorem rhin_k4 : ∀ r : Nat, 523 ≤ r → 2 ^ 4 * (458 * 2 ^ (4 + 18) * r ^ 15) ^ (4 + 1) ≤ 3 ^ (r + 4 + 1) :=
  rhin_ind_of_step 4 523 (by decide) (by decide)

private theorem rhin_k5 : ∀ r : Nat, 649 ≤ r → 2 ^ 5 * (458 * 2 ^ (5 + 18) * r ^ 15) ^ (5 + 1) ≤ 3 ^ (r + 5 + 1) :=
  rhin_ind_of_step 5 649 (by decide) (by decide)

private theorem rhin_k6 : ∀ r : Nat, 779 ≤ r → 2 ^ 6 * (458 * 2 ^ (6 + 18) * r ^ 15) ^ (6 + 1) ≤ 3 ^ (r + 6 + 1) :=
  rhin_ind_of_step 6 779 (by decide) (by decide)

private theorem rhin_k7 : ∀ r : Nat, 912 ≤ r → 2 ^ 7 * (458 * 2 ^ (7 + 18) * r ^ 15) ^ (7 + 1) ≤ 3 ^ (r + 7 + 1) :=
  rhin_ind_of_step 7 912 (by decide) (by decide)

private theorem rhin_k8 : ∀ r : Nat, 1049 ≤ r → 2 ^ 8 * (458 * 2 ^ (8 + 18) * r ^ 15) ^ (8 + 1) ≤ 3 ^ (r + 8 + 1) :=
  rhin_ind_of_step 8 1049 (by decide) (by decide)

private theorem rhin_k9 : ∀ r : Nat, 1189 ≤ r → 2 ^ 9 * (458 * 2 ^ (9 + 18) * r ^ 15) ^ (9 + 1) ≤ 3 ^ (r + 9 + 1) :=
  rhin_ind_of_step 9 1189 (by decide) (by decide)

private theorem rhin_k10 : ∀ r : Nat, 1332 ≤ r → 2 ^ 10 * (458 * 2 ^ (10 + 18) * r ^ 15) ^ (10 + 1) ≤ 3 ^ (r + 10 + 1) :=
  rhin_ind_of_step 10 1332 (by decide) (by decide)

end

private def r0OfK (k : Nat) : Nat :=
  match k with
  | 0 => 75
  | 1 => 175
  | 2 => 285
  | 3 => 401
  | 4 => 523
  | 5 => 649
  | 6 => 779
  | 7 => 912
  | 8 => 1049
  | 9 => 1189
  | _ => 1332

private theorem scan_k_le_10_all (k : Nat) (hk : k ≤ 10) :
    ∀ r' : Nat, 1 ≤ r' → r' < r0OfK k → scanRemnantOne k r' 6749 = true := by
  rcases (by omega :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
      k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun r hr1 hlt => scanRemnantTree_sound 0 75 6749 11 1 (by decide) scan_k0 r hr1 (Nat.lt_trans hlt (by decide)) hr1 hlt
  · exact fun r hr1 hlt => scanRemnantTree_sound 1 175 6749 11 1 (by decide) scan_k1 r hr1 (Nat.lt_trans hlt (by decide)) hr1 hlt
  · exact fun r hr1 hlt => scanRemnantTree_sound 2 285 6749 11 1 (by decide) scan_k2 r hr1 (Nat.lt_trans hlt (by decide)) hr1 hlt
  · exact fun r hr1 hlt => scanRemnantTree_sound 3 401 6749 11 1 (by decide) scan_k3 r hr1 (Nat.lt_trans hlt (by decide)) hr1 hlt
  · exact fun r hr1 hlt => scanRemnantTree_sound 4 523 6749 11 1 (by decide) scan_k4 r hr1 (Nat.lt_trans hlt (by decide)) hr1 hlt
  · exact fun r hr1 hlt => scanRemnantTree_sound 5 649 6749 11 1 (by decide) scan_k5 r hr1 (Nat.lt_trans hlt (by decide)) hr1 hlt
  · exact fun r hr1 hlt => scanRemnantTree_sound 6 779 6749 11 1 (by decide) scan_k6 r hr1 (Nat.lt_trans hlt (by decide)) hr1 hlt
  · exact fun r hr1 hlt => scanRemnantTree_sound 7 912 6749 11 1 (by decide) scan_k7 r hr1 (Nat.lt_trans hlt (by decide)) hr1 hlt
  · exact scanRemnantTree_chunks_sound 8 1049 6749 scan_k8_c0 scan_k8_c1 scan_k8_c2 scan_k8_c3 scan_k8_c4 scan_k8_c5 (by decide)
  · exact scanRemnantTree_chunks_sound 9 1189 6749 scan_k9_c0 scan_k9_c1 scan_k9_c2 scan_k9_c3 scan_k9_c4 scan_k9_c5 (by decide)
  · exact scanRemnantTree_chunks_sound 10 1332 6749 scan_k10_c0 scan_k10_c1 scan_k10_c2 scan_k10_c3 scan_k10_c4 scan_k10_c5 (by decide)

/-- **Theorem T3 (`theorem_T3_neighborhood_exclusion`, Tier 2 under `Log23IrrationalityMeasure 14 458`,
    provisional `(b)`)**:
    For every `0 ≤ k ≤ 10` and **all** integers `1 ≤ r < N` (covering both `gcd(N, r) = 1` and
    `gcd(N, r) > 1`, arbitrary block count `m → ∞`, and zero Barina `< 2^68`), there exists NO
    nontrivial positive-integer `T`-cycle (`∀ j < N, 2 ≤ iterT j x0`) whose parity word lies in the
    `k`-swap Christoffel neighborhood `N_k(N, r)`. -/
theorem theorem_T3_neighborhood_exclusion
    (hlog : Log23IrrationalityMeasure 14 458)
    (k N r x0 : Nat) (hk : k ≤ 10) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hnb : InSwapNeighborhood k N r (parityWord N x0)) : False := by
  have hscan := scan_k_le_10_all k hk
  rcases (by omega :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
      k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact neighborhood_rhin_subcase_reduction_of_scan 0 75 6749 N r x0 hlog (by decide) (by decide)
      hscan rhin_k0 hr hrN hcyc hodd hmin hnb reach1_upto_6749
  · exact neighborhood_rhin_subcase_reduction_of_scan 1 175 6749 N r x0 hlog (by decide) (by decide)
      hscan rhin_k1 hr hrN hcyc hodd hmin hnb reach1_upto_6749
  · exact neighborhood_rhin_subcase_reduction_of_scan 2 285 6749 N r x0 hlog (by decide) (by decide)
      hscan rhin_k2 hr hrN hcyc hodd hmin hnb reach1_upto_6749
  · exact neighborhood_rhin_subcase_reduction_of_scan 3 401 6749 N r x0 hlog (by decide) (by decide)
      hscan rhin_k3 hr hrN hcyc hodd hmin hnb reach1_upto_6749
  · exact neighborhood_rhin_subcase_reduction_of_scan 4 523 6749 N r x0 hlog (by decide) (by decide)
      hscan rhin_k4 hr hrN hcyc hodd hmin hnb reach1_upto_6749
  · exact neighborhood_rhin_subcase_reduction_of_scan 5 649 6749 N r x0 hlog (by decide) (by decide)
      hscan rhin_k5 hr hrN hcyc hodd hmin hnb reach1_upto_6749
  · exact neighborhood_rhin_subcase_reduction_of_scan 6 779 6749 N r x0 hlog (by decide) (by decide)
      hscan rhin_k6 hr hrN hcyc hodd hmin hnb reach1_upto_6749
  · exact neighborhood_rhin_subcase_reduction_of_scan 7 912 6749 N r x0 hlog (by decide) (by decide)
      hscan rhin_k7 hr hrN hcyc hodd hmin hnb reach1_upto_6749
  · exact neighborhood_rhin_subcase_reduction_of_scan 8 1049 6749 N r x0 hlog (by decide) (by decide)
      hscan rhin_k8 hr hrN hcyc hodd hmin hnb reach1_upto_6749
  · exact neighborhood_rhin_subcase_reduction_of_scan 9 1189 6749 N r x0 hlog (by decide) (by decide)
      hscan rhin_k9 hr hrN hcyc hodd hmin hnb reach1_upto_6749
  · exact neighborhood_rhin_subcase_reduction_of_scan 10 1332 6749 N r x0 hlog (by decide) (by decide)
      hscan rhin_k10 hr hrN hcyc hodd hmin hnb reach1_upto_6749

/-- **Tier 1 Unconditional Cutoff (`theorem_T3_unconditional_below`, Tier 1, zero Rhin, zero Barina)**:
    For every `0 ≤ k ≤ 10`, unconditionally without `Log23IrrationalityMeasure`, no nontrivial
    positive-integer `T`-cycle exists in `N_k(N, r)` whenever `2 * r ≤ N` OR `r < 623,217,985`. -/
theorem theorem_T3_unconditional_below (k N r x0 : Nat) (hk : k ≤ 10) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hnb : InSwapNeighborhood k N r (parityWord N x0))
    (hbelow : 2 * r ≤ N ∨ r < 623217985) : False := by
  obtain ⟨p, r', q, hr', hr'p, hq, _, hr_eq, _, hcp, hoddp, hminp, hprimp, hnbp⟩ :=
    neighborhood_cycle_minimal_period_reduction k N r x0 hr hrN hcyc hodd hmin hnb
  by_cases hge2r : 2 * r' ≤ p
  · exact cycle_ge_2r_exclusion p r' x0 hr' hr'p hge2r hcp hoddp hminp
  · have hlt2r : p < 2 * r' := by omega
    have hr'_lt623 : r' < 623217985 := by
      rcases hbelow with h2r | hr_lt
      · exfalso
        have : q * (2 * r') ≤ q * p := by
          calc q * (2 * r') = 2 * (q * r') := by ac_rfl
            _ = 2 * r := by rw [← hr_eq]
            _ ≤ N := h2r
            _ = q * p := ‹N = q * p›
        have : 2 * r' ≤ p := Nat.le_of_mul_le_mul_left this hq
        omega
      · have hle : r' ≤ r := by
          rw [hr_eq]
          exact Nat.le_mul_of_pos_left r' hq
        omega
    have hceil := neighborhood_tier1_farey_ceiling k p r' x0 hr' hr'p hlt2r hcp hoddp hprimp hminp
      hnbp hr'_lt623
    have hr0_gt : (k + 1) * (2 * k + 64) < r0OfK k := by
      rcases (by omega :
          k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
          k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hr0_le : r0OfK k ≤ 1332 := by
      rcases (by omega :
          k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
          k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hr'_lt_r0 : r' < r0OfK k := by omega
    have hscan := scan_k_le_10_all k hk r' hr' hr'_lt_r0
    obtain ⟨jmin, hjmin_lt, hjmin_le⟩ :=
      cycle_xmin_le_of_scanRemnant k p r' x0 6749 (by omega) hr' hr'p hlt2r (by omega)
        hcp hoddp hprimp hnbp hscan
    have hjmin_ge2 : 2 ≤ iterT jmin x0 := hminp jmin hjmin_lt
    obtain ⟨m, hm1⟩ := reach1_upto_6749 (iterT jmin x0) hjmin_ge2 hjmin_le
    have hm_cyc : iterT m (iterT jmin x0) = iterT ((jmin + m) % p) x0 := by
      rw [← iterT_add_t2, ← iterT_mod_cyc_t2 (by omega) hcp (jmin + m)]
    have hge2 : 2 ≤ iterT ((jmin + m) % p) x0 := hminp _ (Nat.mod_lt _ (by omega))
    omega

/-! ## Section 3: `S19-T4-NoGo28` (`No-Go #28`: Modular / GCD / Jacobi Obstructions) -/

/-- Swap positions `p` and `(p + 1) % d.length` in a non-empty `List Bool`. -/
def swapAt (d : List Bool) (p : Nat) : List Bool :=
  let n := d.length
  if n = 0 then d
  else
    let p' := p % n
    let q' := (p + 1) % n
    (List.range n).map fun j =>
      if j = p' then d[q']!
      else if j = q' then d[p']!
      else d[j]!

private theorem swapAt_step_inSwapNeighborhood (N r p : Nat) (hr : 1 ≤ r) (hrN : r < N) (hp : p < N)
    (h10 : (dStar N r)[p]! = true ∧ (dStar N r)[(p + 1) % N]! = false ∨
           (dStar N r)[p]! = false ∧ (dStar N r)[(p + 1) % N]! = true) :
    InSwapNeighborhood 1 N r (swapAt (dStar N r) p) := by
  have hN : 1 ≤ N := by omega
  have hlen : (dStar N r).length = N := dStar_length N r
  let ds := dStar N r
  have hswap : CyclicAdjSwap ds (swapAt ds p) := by
    have hagree : ∀ (a b : List Bool), a.length = N → b.length = N →
        (∀ j, j < N → j ≠ p → j ≠ (p + 1) % N → b[j]! = a[j]!) →
        b[p]! = a[(p + 1) % N]! → b[(p + 1) % N]! = a[p]! →
        ((a[p]! = true ∧ a[(p + 1) % N]! = false) ∨
         (a[p]! = false ∧ a[(p + 1) % N]! = true)) →
        CyclicAdjSwap a b := by
      intro a b hla hlb hmid hbp hbq hab
      by_cases hwrap : p + 1 < N
      · have hmod : (p + 1) % N = p + 1 := Nat.mod_eq_of_lt hwrap
        rw [hmod] at hmid hbp hbq hab
        have htake_eq : b.take p = a.take p := by
          apply List.ext_getElem
          · simp [hla, hlb]
          · intro j hj1 hj2
            simp only [List.getElem_take]
            have hjp : j < p := by simp [List.length_take, hlb] at hj1; omega
            rw [← getElem!_pos b j (by omega), ← getElem!_pos a j (by omega)]
            exact hmid j (by omega) (by omega) (by omega)
        have hdrop_eq : b.drop (p + 2) = a.drop (p + 2) := by
          apply List.ext_getElem
          · simp [hla, hlb]
          · intro j hj1 hj2
            simp only [List.getElem_drop]
            have hj_lt : p + 2 + j < N := by simp [List.length_drop, hlb] at hj1; omega
            rw [← getElem!_pos b (p + 2 + j) (by omega), ← getElem!_pos a (p + 2 + j) (by omega)]
            exact hmid (p + 2 + j) hj_lt (by omega) (by omega)
        have hdrop_cons : ∀ (xs : List Bool) (i : Nat), i < xs.length →
            xs.drop i = xs[i]! :: xs.drop (i + 1) := by
          intro xs
          induction xs with
          | nil => intro i hi; simp at hi
          | cons x rest ihx =>
            intro i hi
            cases i with
            | zero => simp [List.drop_zero]
            | succ i' =>
              simp only [List.length_cons] at hi
              simp only [List.drop_succ_cons]
              have hg : (x :: rest)[i' + 1]! = rest[i']! := by simp
              rw [hg]
              exact ihx i' (by omega)
        have ha_decomp : a = a.take p ++ [a[p]!, a[p + 1]!] ++ a.drop (p + 2) := by
          conv => lhs; rw [← List.take_append_drop p a]
          rw [hdrop_cons a p (by omega), hdrop_cons a (p + 1) (by omega)]
          simp [List.append_assoc]
        have hb_decomp : b = b.take p ++ [b[p]!, b[p + 1]!] ++ b.drop (p + 2) := by
          conv => lhs; rw [← List.take_append_drop p b]
          rw [hdrop_cons b p (by omega), hdrop_cons b (p + 1) (by omega)]
          simp [List.append_assoc]
        rw [htake_eq, hdrop_eq, hbp, hbq] at hb_decomp
        rcases hab with ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩
        · rw [ha0, ha1] at ha_decomp hb_decomp
          rw [ha_decomp, hb_decomp]
          exact CyclicAdjSwap.interior_10 (a.take p) (a.drop (p + 2))
        · rw [ha0, ha1] at ha_decomp hb_decomp
          rw [ha_decomp, hb_decomp]
          exact CyclicAdjSwap.interior_01 (a.take p) (a.drop (p + 2))
      · have hp_last : p + 1 = N := by omega
        have hmod : (p + 1) % N = 0 := by rw [hp_last, Nat.mod_self]
        rw [hmod] at hmid hbp hbq hab
        have h2N : 2 ≤ N := by omega
        let w := (a.drop 1).take (N - 2)
        have hmid_w : ∀ j, j < N - 2 → b[j + 1]! = a[j + 1]! := fun j hj =>
          hmid (j + 1) (by omega) (by omega) (by omega)
        have ha_w : a = [a[0]!] ++ w ++ [a[p]!] := by
          apply List.ext_getElem
          · simp [w, List.length_append, List.length_take, List.length_drop, hla]; omega
          · intro j hj1 hj2
            by_cases h0 : j = 0
            · subst h0; simp [getElem!_pos a 0 (by omega)]
            · by_cases hpj : j = p
              · subst j
                rw [List.getElem_append_right (by
                  simp [w, List.length_append, List.length_take, List.length_drop, hla]; omega)]
                simp [w, List.length_append, List.length_take, List.length_drop, hla,
                      show p - (1 + (N - 2)) = 0 by omega, getElem!_pos a p (by omega)]
              · rw [List.getElem_append_left (by
                  simp [w, List.length_append, List.length_take, List.length_drop, hla]; omega),
                    List.getElem_append_right (by simp; omega)]
                simp [w, List.getElem_take, List.getElem_drop]; congr 1; omega
        have hb_w : b = [b[0]!] ++ w ++ [b[p]!] := by
          apply List.ext_getElem
          · simp [w, List.length_append, List.length_take, List.length_drop, hla, hlb]; omega
          · intro j hj1 hj2
            by_cases h0 : j = 0
            · subst h0; simp [getElem!_pos b 0 (by omega)]
            · by_cases hpj : j = p
              · subst j
                rw [List.getElem_append_right (by
                  simp [w, List.length_append, List.length_take, List.length_drop, hla]; omega)]
                simp [w, List.length_append, List.length_take, List.length_drop, hla,
                      show p - (1 + (N - 2)) = 0 by omega, getElem!_pos b p (by omega)]
              · rw [List.getElem_append_left (by
                  simp [w, List.length_append, List.length_take, List.length_drop, hla]; omega),
                    List.getElem_append_right (by simp; omega)]
                simp [w, List.getElem_take, List.getElem_drop]
                rw [← getElem!_pos b j (by omega), ← getElem!_pos a (j - 1 + 1) (by omega)]
                have heq := hmid_w (j - 1) (by omega)
                rw [show j - 1 + 1 = j by omega] at heq ⊢
                exact heq
        rw [hbp, hbq] at hb_w
        rcases hab with ⟨hap, ha0⟩ | ⟨hap, ha0⟩
        · rw [hap, ha0] at ha_w hb_w
          rw [ha_w, hb_w]; exact CyclicAdjSwap.wrap_01 w
        · rw [hap, ha0] at ha_w hb_w
          rw [ha_w, hb_w]; exact CyclicAdjSwap.wrap_10 w
    apply hagree ds (swapAt ds p) hlen
    · dsimp [swapAt]
      simp [hlen, show N ≠ 0 by omega]
    · intro j hj hjp hjp1
      dsimp [swapAt]
      simp only [hlen, show N ≠ 0 by omega, ↓reduceIte, Nat.mod_eq_of_lt hp]
      rw [getElem!_pos _ j (by simp [List.length_map, List.length_range]; exact hj),
          List.getElem_map, List.getElem_range]
      simp [hjp, hjp1]
    · dsimp [swapAt]
      simp only [hlen, show N ≠ 0 by omega, ↓reduceIte, Nat.mod_eq_of_lt hp]
      rw [getElem!_pos _ p (by simp [List.length_map, List.length_range]; exact hp),
          List.getElem_map, List.getElem_range]
      simp
    · dsimp [swapAt]
      simp only [hlen, show N ≠ 0 by omega, ↓reduceIte, Nat.mod_eq_of_lt hp]
      have hq_lt : (p + 1) % N < N := Nat.mod_lt _ hN
      have hq_ne : (p + 1) % N ≠ p := by
        intro heq
        by_cases hwrap : p + 1 < N
        · rw [Nat.mod_eq_of_lt hwrap] at heq; omega
        · have : p + 1 = N := by omega
          rw [this, Nat.mod_self] at heq; omega
      rw [getElem!_pos _ ((p + 1) % N) (by simp [List.length_map, List.length_range]; exact hq_lt),
          List.getElem_map, List.getElem_range]
      simp [hq_ne]
    · exact h10
  refine ⟨0, hN, 1, Nat.le_refl 1, ?_⟩
  rw [rotL_zero]
  exact CyclicSwapSteps.step hswap (CyclicSwapSteps.refl _)

/-- Kronecker/Jacobi symbol `(-2 / m)` determined by `m mod 8` for odd `m`. -/
def jacobiMinus2Mod8 (m : Nat) : Int :=
  if m % 8 = 1 ∨ m % 8 = 3 then 1
  else if m % 8 = 5 ∨ m % 8 = 7 then -1
  else 0

private theorem gcd_eq_of_bezout (a b g a' b' u v : Nat) (_hg : 0 < g)
    (ha : a = g * a') (hb : b = g * b') (hbez : u * a' = v * b' + 1) :
    Nat.gcd a b = g := by
  have hcop : Nat.gcd a' b' = 1 := by
    obtain ⟨d, hd_eq⟩ : ∃ d, Nat.gcd a' b' = d := ⟨Nat.gcd a' b', rfl⟩
    rcases Nat.gcd_dvd_left a' b' with ⟨x, hx⟩
    rcases Nat.gcd_dvd_right a' b' with ⟨y, hy⟩
    change a' = Nat.gcd a' b' * x at hx
    change b' = Nat.gcd a' b' * y at hy
    rw [hd_eq] at hx hy
    have hmul : d * (u * x) = d * (v * y) + 1 := by
      calc d * (u * x) = u * (d * x) := by ac_rfl
        _ = u * a' := by rw [← hx]
        _ = v * b' + 1 := hbez
        _ = v * (d * y) + 1 := by rw [hy]
        _ = d * (v * y) + 1 := by ac_rfl
    have hd1 : d = 1 := by
      cases d with
      | zero => simp [Nat.zero_mul] at hmul
      | succ d' =>
        cases d' with
        | zero => rfl
        | succ d'' =>
          change (d'' + 2) * (u * x) = (d'' + 2) * (v * y) + 1 at hmul
          have hle : (d'' + 2) * (v * y) ≤ (d'' + 2) * (u * x) := by omega
          have hvy : v * y ≤ u * x := Nat.le_of_mul_le_mul_left hle (by omega)
          have hsub : (d'' + 2) * (u * x - v * y) = 1 := by
            rw [Nat.mul_sub_left_distrib]; omega
          have hpos : 1 ≤ u * x - v * y := by
            cases hdiff : u * x - v * y with
            | zero => rw [hdiff, Nat.mul_zero] at hsub; omega
            | succ _ => omega
          have : (d'' + 2) * 1 ≤ (d'' + 2) * (u * x - v * y) := Nat.mul_le_mul_left _ hpos
          omega
    rw [hd_eq, hd1]
  rw [ha, hb, Nat.gcd_mul_left, hcop, Nat.mul_one]

/-- **No-Go #28 Part 1 (`nogo28_universal_jacobi_mod8`, Tier 1, `(c)`)**:
    For **every** `N ≥ 3` and `r : Nat` with `Δ = 2^N - 3^r > 0`, `Δ mod 8 ∈ {5, 7}`,
    so `(-2 / Δ) = -1` holds identically across all valid `(N, r)`. -/
theorem nogo28_universal_jacobi_mod8 (N r : Nat) (hN : 3 ≤ N) (h3lt2 : 3 ^ r < 2 ^ N) :
    ((2 ^ N - 3 ^ r) % 8 = 5 ∨ (2 ^ N - 3 ^ r) % 8 = 7) ∧
    jacobiMinus2Mod8 (2 ^ N - 3 ^ r) = -1 := by
  have h2N_mod : 2 ^ N % 8 = 0 := by
    have hN3 : N = (N - 3) + 3 := by omega
    rw [hN3, Nat.pow_add, show (2 ^ 3 : Nat) = 8 by decide, Nat.mul_mod_left]
  have h3r_mod : 3 ^ r % 8 = 1 ∨ 3 ^ r % 8 = 3 := by
    clear h3lt2
    induction r with
    | zero => left; decide
    | succ r ih =>
      rw [Nat.pow_succ]
      rcases ih with h1 | h3
      · right; omega
      · left; omega
  have hsub : (2 ^ N - 3 ^ r) % 8 = 5 ∨ (2 ^ N - 3 ^ r) % 8 = 7 := by
    have hdiv2 := Nat.div_add_mod (2 ^ N) 8
    have hdiv3 := Nat.div_add_mod (3 ^ r) 8
    rw [h2N_mod, Nat.add_zero] at hdiv2
    rcases h3r_mod with h1 | h3
    · right
      have hdiff : 2 ^ N - 3 ^ r = 8 * (2 ^ N / 8 - 3 ^ r / 8 - 1) + 7 := by omega
      omega
    · left
      have hdiff : 2 ^ N - 3 ^ r = 8 * (2 ^ N / 8 - 3 ^ r / 8 - 1) + 5 := by omega
      omega
  refine ⟨hsub, ?_⟩
  unfold jacobiMinus2Mod8
  rcases hsub with h5 | h7
  · simp [h5]
  · simp [h7]

/-- **No-Go #28 Part 2 (`nogo28_coprime_k1_gcd_hits`, Tier 1, `(c)`)**:
    Coprime (`gcd(N, r) = 1`) `k = 1` swap neighbors exhibit non-trivial odd-prime divisibility
    `gcd(Δ, C_min(d)) > 1` across small primes (`5, 7, 11, 23, 29`) at `(13,7), (13,8), (17,9), (17,10), (18,11)`. -/
theorem nogo28_coprime_k1_gcd_hits :
    (let d := swapAt (dStar 13 7) 7
     Nat.gcd 13 7 = 1 ∧ InSwapNeighborhood 1 13 7 d ∧
     wordCMin d = 5095 ∧ Nat.gcd (2 ^ 13 - 3 ^ 7) (wordCMin d) = 5) ∧
    (let d := swapAt (dStar 13 8) 7
     Nat.gcd 13 8 = 1 ∧ InSwapNeighborhood 1 13 8 d ∧
     wordCMin d = 13349 ∧ Nat.gcd (2 ^ 13 - 3 ^ 8) (wordCMin d) = 7) ∧
    (let d := swapAt (dStar 17 9) 7
     Nat.gcd 17 9 = 1 ∧ InSwapNeighborhood 1 17 9 d ∧
     wordCMin d = 86623 ∧ Nat.gcd (2 ^ 17 - 3 ^ 9) (wordCMin d) = 29) ∧
    (let d := swapAt (dStar 17 9) 8
     Nat.gcd 17 9 = 1 ∧ InSwapNeighborhood 1 17 9 d ∧
     wordCMin d = 117599 ∧ Nat.gcd (2 ^ 17 - 3 ^ 9) (wordCMin d) = 23) ∧
    (let d := swapAt (dStar 17 10) 4
     Nat.gcd 17 10 = 1 ∧ InSwapNeighborhood 1 17 10 d ∧
     wordCMin d = 201677 ∧ Nat.gcd (2 ^ 17 - 3 ^ 10) (wordCMin d) = 7) ∧
    (let d := swapAt (dStar 18 11) 11
     Nat.gcd 18 11 = 1 ∧ InSwapNeighborhood 1 18 11 d ∧
     wordCMin d = 425315 ∧ Nat.gcd (2 ^ 18 - 3 ^ 11) (wordCMin d) = 11) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, swapAt_step_inSwapNeighborhood 13 7 7 (by decide) (by decide) (by decide) (by decide), ?_, ?_⟩
    · exact by decide
    · have hc : wordCMin (swapAt (dStar 13 7) 7) = 5095 := by decide
      rw [hc]
      exact gcd_eq_of_bezout (2 ^ 13 - 3 ^ 7) 5095 5 1201 1019 28 33 (by decide) (by decide) (by decide) (by decide)
  · refine ⟨by decide, swapAt_step_inSwapNeighborhood 13 8 7 (by decide) (by decide) (by decide) (by decide), ?_, ?_⟩
    · exact by decide
    · have hc : wordCMin (swapAt (dStar 13 8) 7) = 13349 := by decide
      rw [hc]
      exact gcd_eq_of_bezout (2 ^ 13 - 3 ^ 8) 13349 7 233 1907 532 65 (by decide) (by decide) (by decide) (by decide)
  · refine ⟨by decide, swapAt_step_inSwapNeighborhood 17 9 7 (by decide) (by decide) (by decide) (by decide), ?_, ?_⟩
    · exact by decide
    · have hc : wordCMin (swapAt (dStar 17 9) 7) = 86623 := by decide
      rw [hc]
      exact gcd_eq_of_bezout (2 ^ 17 - 3 ^ 9) 86623 29 3841 2987 2242 2883 (by decide) (by decide) (by decide) (by decide)
  · refine ⟨by decide, swapAt_step_inSwapNeighborhood 17 9 8 (by decide) (by decide) (by decide) (by decide), ?_, ?_⟩
    · exact by decide
    · have hc : wordCMin (swapAt (dStar 17 9) 8) = 117599 := by decide
      rw [hc]
      exact gcd_eq_of_bezout (2 ^ 17 - 3 ^ 9) 117599 23 4843 5113 2405 2278 (by decide) (by decide) (by decide) (by decide)
  · refine ⟨by decide, swapAt_step_inSwapNeighborhood 17 10 4 (by decide) (by decide) (by decide) (by decide), ?_, ?_⟩
    · exact by decide
    · have hc : wordCMin (swapAt (dStar 17 10) 4) = 201677 := by decide
      rw [hc]
      exact gcd_eq_of_bezout (2 ^ 17 - 3 ^ 10) 201677 7 10289 28811 22407 8002 (by decide) (by decide) (by decide) (by decide)
  · refine ⟨by decide, swapAt_step_inSwapNeighborhood 18 11 11 (by decide) (by decide) (by decide) (by decide), ?_, ?_⟩
    · exact by decide
    · have hc : wordCMin (swapAt (dStar 18 11) 11) = 425315 := by decide
      rw [hc]
      exact gcd_eq_of_bezout (2 ^ 18 - 3 ^ 11) 425315 11 7727 38665 29643 5924 (by decide) (by decide) (by decide) (by decide)

/-- **No-Go #28 Part 3 (`nogo28_k_le_1_realizability_witnesses`, Tier 1, `(c)`)**:
    Explicit `k ≤ 1` realizability witnesses across `ℚ ∩ ℤ_{(2)}` (`101/47` at `k = 0`,
    `283/13` at `k = 1` with `x_min ≡ 3 (mod 4)`), `5n + 1` (`17`-cycle at `k = 1`),
    and `3n - 1` (`5`-cycle at `k = 0` and `17`-cycle at `k = 3`). -/
theorem nogo28_k_le_1_realizability_witnesses :
    -- 1. 101/47 in ℚ ∩ ℤ_{(2)} at k = 0, (N, r) = (7, 4), x_min = 101/47 > 2, x_min ≡ 3 (mod 4)
    (let d101 := dStar 7 4
     InSwapNeighborhood 0 7 4 d101 ∧
     2 ^ 7 - 3 ^ 4 = 47 ∧ wordCMin d101 = 101 ∧
     2 * 47 < 101 ∧ (47 * 3) % 4 = 101 % 4 ∧ jacobiMinus2Mod8 47 = -1) ∧
    -- 2. 283/13 in ℚ ∩ ℤ_{(2)} at k = 1, (N, r) = (8, 5), x_min = 283/13 > 2, x_min ≡ 3 (mod 4)
    (let d283 := swapAt (dStar 8 5) 1
     InSwapNeighborhood 1 8 5 d283 ∧
     2 ^ 8 - 3 ^ 5 = 13 ∧ wordCMin d283 = 283 ∧
     2 * 13 < 283 ∧ (13 * 3) % 4 = 283 % 4 ∧ jacobiMinus2Mod8 13 = -1) ∧
    -- 3. 5n + 1 positive-integer 17-cycle at k = 1, (N, r) = (7, 3)
    (let d517 : List Bool := [true, true, false, false, true, false, false]
     iterT5 7 17 = 17 ∧ oddCount5 7 17 = 3 ∧ parityWord5 7 17 = d517 ∧
     InSwapNeighborhood 1 7 3 d517 ∧ (5 ^ 3 < 2 ^ 7)) ∧
    -- 4. 3n - 1 positive-integer 5-cycle at k = 0 (3, 2) and 17-cycle at k = 3 (11, 7)
    (iterTMinus 3 5 = 5 ∧ InSwapNeighborhood 0 3 2 (parityWordMinus 3 5) ∧
     iterTMinus 11 17 = 17 ∧ InSwapNeighborhood 3 11 7 (parityWordMinus 11 17)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨⟨0, by decide, 0, Nat.le_refl 0, by rw [rotL_zero]; exact CyclicSwapSteps.refl _⟩,
      by decide, by decide, by decide, by decide, by decide⟩
  · refine ⟨swapAt_step_inSwapNeighborhood 8 5 1 (by decide) (by decide) (by decide) (by decide),
      by decide, by decide, by decide, by decide, by decide⟩
  · have hd517 : [true, true, false, false, true, false, false] = swapAt (dStar 7 3) 1 := by decide
    refine ⟨by decide, by decide, by decide, ?_, by decide⟩
    rw [hd517]
    exact swapAt_step_inSwapNeighborhood 7 3 1 (by decide) (by decide) (by decide) (by decide)
  · refine ⟨TMinus_cycle_5, ?_, TMinus_cycle_17, ?_⟩
    · have h5eq : parityWordMinus 3 5 = dStar 3 2 := by decide
      rw [h5eq]
      exact ⟨0, by decide, 0, Nat.le_refl 0, by rw [rotL_zero]; exact CyclicSwapSteps.refl _⟩
    · have hl_eq : (dStar 11 7).length = (rotL 10 (parityWordMinus 11 17)).length := by decide
      have ho_eq : ones (dStar 11 7) = ones (rotL 10 (parityWordMinus 11 17)) := by decide
      have hd3 : l1DistNat (oneIndices (dStar 11 7)) (oneIndices (rotL 10 (parityWordMinus 11 17))) = 3 := by decide
      have hst := cyclicSwapSteps_of_l1Dist_directed 3 (dStar 11 7) (rotL 10 (parityWordMinus 11 17))
        hl_eq ho_eq hd3
      have hst1 := hst.rotL 1
      have hback : rotL 1 (rotL 10 (parityWordMinus 11 17)) = parityWordMinus 11 17 := by decide
      rw [hback] at hst1
      exact ⟨1, by decide, 3, Nat.le_refl 3, hst1⟩

/-- **Combined No-Go #28 (`nogo28_modular_jacobi_obstruction`, Tier 1, `(c)`)**:
    Synthesizes universal Jacobi invariance (`(-2 / Δ) = -1`), coprime `k = 1` odd-prime GCD hits,
    `k ≤ 1` realizability witnesses across `ℚ ∩ ℤ_{(2)}`, `5n + 1`, and `3n - 1`, alongside
    `ResidueBlindnessBarrier.residue_blindness_meta_barrier` for general finite moduli `M`. -/
theorem nogo28_modular_jacobi_obstruction
    (Φ : (Nat → Prop) → Prop)
    (hInv : ∀ S₁ S₂ : Nat → Prop,
      (∀ k K r : Nat, HasPow2Pow3Profile S₁ k K r ↔ HasPow2Pow3Profile S₂ k K r) →
      Φ S₁ → Φ S₂)
    (hOne : Φ ComponentOfOne)
    (hEx : ∃ n : Nat, ExceptionalSet n) :
    (∀ N r : Nat, 3 ≤ N → 3 ^ r < 2 ^ N →
      ((2 ^ N - 3 ^ r) % 8 = 5 ∨ (2 ^ N - 3 ^ r) % 8 = 7) ∧
      jacobiMinus2Mod8 (2 ^ N - 3 ^ r) = -1) ∧
    (∃ d1 d2 : List Bool,
      InSwapNeighborhood 1 13 7 d1 ∧ Nat.gcd (2 ^ 13 - 3 ^ 7) (wordCMin d1) = 5 ∧
      InSwapNeighborhood 1 8 5 d2 ∧ 2 ^ 8 - 3 ^ 5 = 13 ∧ wordCMin d2 = 283) ∧
    Φ ExceptionalSet := by
  refine ⟨nogo28_universal_jacobi_mod8, ?_, residue_blindness_meta_barrier Φ hInv hOne hEx⟩
  exact ⟨swapAt (dStar 13 7) 7, swapAt (dStar 8 5) 1,
    nogo28_coprime_k1_gcd_hits.1.2.1, nogo28_coprime_k1_gcd_hits.1.2.2.2,
    nogo28_k_le_1_realizability_witnesses.2.1.1, by decide, by decide⟩

/-! ## Section 4: `S19-T5-NoGo29` (`No-Go #29`: Breakdown Boundaries of `k = 0` / Local-Window / Size-Squeeze Methods) -/

/-- Generalized window length `L(N, k) := ⌈N / (k + 1)⌉ - 2`. -/
def windowL (N k : Nat) : Nat := (N + k) / (k + 1) - 2

/-- Size-Squeeze + Rhin `(14, 458)` inequality check (`true` iff `r` meets the Rhin cutoff at swap radius `k`),
    using structural `fastPowAux 14` so large exponents (`r ≤ 16,000`) evaluate directly in `decide`. -/
def sizeSqueezeRhinHolds (k r : Nat) : Bool :=
  let lhs := fastPowAux 14 2 k * fastPowAux 14 (458 * fastPowAux 14 2 (k + 18) * fastPowAux 14 r 15) (k + 1)
  let rhs := fastPowAux 14 3 (r + k + 1)
  decide (lhs ≤ rhs)

private theorem sizeSqueezeRhinHolds_iff (k r : Nat) (hk : k < 16000) (_hr : r < 16000)
    (hsum : r + k + 1 < 16384) :
    sizeSqueezeRhinHolds k r = true ↔
      2 ^ k * (458 * 2 ^ (k + 18) * r ^ 15) ^ (k + 1) ≤ 3 ^ (r + k + 1) := by
  dsimp only [sizeSqueezeRhinHolds]
  rw [fastPowAux_eq 14 2 k (by omega),
      fastPowAux_eq 14 2 (k + 18) (by omega),
      fastPowAux_eq 14 r 15 (by decide),
      fastPowAux_eq 14 _ (k + 1) (by omega),
      fastPowAux_eq 14 3 (r + k + 1) hsum,
      decide_eq_true_eq]

/-- The benchmark 24-block `(65, 41)` word `[(2, 1)]^17 ++ [(1, 1)]^7` (`s5_b2b_65_41`). -/
def s5B2B6541Blocks : List Block :=
  List.replicate 17 { r := 2, e := 1, u := 1 } ++
  List.replicate 7 { r := 1, e := 1, u := 1 }

/-- **No-Go #29 Part 1 (`nogo29_k1_no11_and_complexity_breakdown`, Tier 1, `(c)`)**:
    At `k = 1`, both local `no-11` descent (`d*_{5,2} ↦ [1,1,0,0,0]`) and Knight's `L + 1`
    Sturmian complexity (`(23, 13)` witness having all `23` cyclic `11`-windows distinct, `12 < 23`)
    break down. -/
theorem nogo29_k1_no11_and_complexity_breakdown :
    (let d52 := swapAt (dStar 5 2) 1
     d52 = [true, true, false, false, false] ∧ InSwapNeighborhood 1 5 2 d52) ∧
    (let d23 := swapAt (dStar 23 13) 3
     InSwapNeighborhood 1 23 13 d23 ∧
     ((List.range 23).map (cyclicWindow d23 11)).Nodup) := by
  refine ⟨⟨by decide, swapAt_step_inSwapNeighborhood 5 2 1 (by decide) (by decide) (by decide) (by decide)⟩, ?_⟩
  refine ⟨swapAt_step_inSwapNeighborhood 23 13 3 (by decide) (by decide) (by decide) (by decide), ?_⟩
  exact by decide

/-- **No-Go #29 Part 2 (`nogo29_window_existence_iff`, Tier 1, `(c)`, `TU-4` fixed)**:
    Exact equivalence for positive Lemma 3.1 window length:
    `windowL N k = 0 ↔ N ≤ 2 * k + 2` (equivalently for `1 ≤ N`, `(N - 1) / 2 ≤ k`),
    together with the boundary witness `windowL 10 3 = 1 ∧ windowL 10 4 = 0`. -/
theorem nogo29_window_existence_iff (N k : Nat) :
    (windowL N k = 0 ↔ N ≤ 2 * k + 2) ∧
    (1 ≤ N → (windowL N k = 0 ↔ (N - 1) / 2 ≤ k)) ∧
    (windowL 10 3 = 1 ∧ windowL 10 4 = 0) := by
  have hiff : windowL N k = 0 ↔ N ≤ 2 * k + 2 := by
    unfold windowL
    have hdiv := Nat.div_add_mod (N + k) (k + 1)
    have hmod := Nat.mod_lt (N + k) (by omega : 0 < k + 1)
    constructor
    · intro h0
      have hle2 : (N + k) / (k + 1) ≤ 2 := by omega
      have hmul : (N + k) / (k + 1) * (k + 1) ≤ 2 * (k + 1) := Nat.mul_le_mul_right _ hle2
      rw [Nat.mul_comm] at hmul
      omega
    · intro hle
      have hdiv_lt : (N + k) / (k + 1) < 3 := (Nat.div_lt_iff_lt_mul (by omega : 0 < k + 1)).mpr (by omega)
      omega
  refine ⟨hiff, fun hN => ?_, by decide⟩
  rw [hiff]
  have hdiv := Nat.div_add_mod (N - 1) 2
  have hmod := Nat.mod_lt (N - 1) (by decide : 0 < 2)
  omega

private theorem foldl_min_ge_of_all (rs1 rs2 : List (List Nat)) (init k : Nat)
    (hinit : k ≤ init)
    (hall : (rs1.all fun is1 => rs2.all fun is2 => decide (k ≤ l1DistNat is1 is2)) = true) :
    k ≤ rs1.foldl (fun acc is1 => rs2.foldl (fun acc2 is2 => Nat.min acc2 (l1DistNat is1 is2)) acc) init := by
  induction rs1 generalizing init with
  | nil => exact hinit
  | cons is1 rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, List.foldl_cons] at hall ⊢
    have hinner : ∀ (ys : List (List Nat)) (acc : Nat), k ≤ acc →
        (ys.all fun is2 => decide (k ≤ l1DistNat is1 is2)) = true →
        k ≤ ys.foldl (fun acc2 is2 => Nat.min acc2 (l1DistNat is1 is2)) acc := by
      intro ys acc hacc hys
      induction ys generalizing acc with
      | nil => exact hacc
      | cons y ys' ihy =>
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq, List.foldl_cons] at hys ⊢
        apply ihy
        · change k ≤ min acc (l1DistNat is1 y)
          exact Nat.le_min.mpr ⟨hacc, hys.1⟩
        · exact hys.2
    exact ih _ (hinner rs2 init hinit hall.1) hall.2

private theorem foldl_min_le_mem (rs1 rs2 : List (List Nat)) (init : Nat)
    {is1 is2 : List Nat} (h1 : is1 ∈ rs1) (h2 : is2 ∈ rs2) :
    rs1.foldl (fun acc x => rs2.foldl (fun acc2 y => Nat.min acc2 (l1DistNat x y)) acc) init ≤
      l1DistNat is1 is2 := by
  let f := fun acc x => rs2.foldl (fun acc2 y => Nat.min acc2 (l1DistNat x y)) acc
  have hinner_le_init : ∀ (ys : List (List Nat)) (x : List Nat) (a : Nat),
      ys.foldl (fun acc2 y => Nat.min acc2 (l1DistNat x y)) a ≤ a := by
    intro ys x
    induction ys with
    | nil => intro a; exact Nat.le_refl _
    | cons y ys' ih =>
      intro a; simp only [List.foldl_cons]
      exact Nat.le_trans (ih _) (Nat.min_le_left _ _)
  have hdec1 : ∀ (zs : List (List Nat)) (a : Nat), zs.foldl f a ≤ a := by
    intro zs
    induction zs with
    | nil => intro a; exact Nat.le_refl _
    | cons z zs' ihz =>
      intro a; simp only [List.foldl_cons]
      exact Nat.le_trans (ihz _) (hinner_le_init rs2 z a)
  have hinner_mono : ∀ (ys : List (List Nat)) (z : List Nat) (u v : Nat),
      u ≤ v → ys.foldl (fun acc2 y => Nat.min acc2 (l1DistNat z y)) u ≤
        ys.foldl (fun acc2 y => Nat.min acc2 (l1DistNat z y)) v := by
    intro ys z
    induction ys with
    | nil => intro u v huv; exact huv
    | cons y ys' ihy =>
      intro u v huv; simp only [List.foldl_cons]; apply ihy
      change min u (l1DistNat z y) ≤ min v (l1DistNat z y)
      exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) huv, Nat.min_le_right _ _⟩
  have hmono : ∀ (zs : List (List Nat)) (a b : Nat), a ≤ b → zs.foldl f a ≤ zs.foldl f b := by
    intro zs
    induction zs with
    | nil => intro a b hab; exact hab
    | cons z zs' ihz =>
      intro a b hab
      simp only [List.foldl_cons]
      exact ihz _ _ (hinner_mono rs2 z a b hab)
  have hstep_le : ∀ (xs : List (List Nat)) (a : Nat), is1 ∈ xs → xs.foldl f a ≤ f a is1 := by
    intro xs a hx
    induction xs generalizing a with
    | nil => simp at hx
    | cons y ys ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hdec1 ys (f a is1)
      · exact Nat.le_trans (ih (f a y) hmem) (hinner_mono rs2 is1 (f a y) a (hinner_le_init rs2 y a))
  have hinner_le : f init is1 ≤ l1DistNat is1 is2 := by
    dsimp [f]
    have hgen : ∀ (ys : List (List Nat)) (a : Nat), is2 ∈ ys →
        ys.foldl (fun acc2 y => Nat.min acc2 (l1DistNat is1 y)) a ≤ l1DistNat is1 is2 := by
      intro ys a hmem0
      induction ys generalizing a with
      | nil => simp at hmem0
      | cons y ys' ihy =>
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hmem0 with rfl | hmem
        · exact Nat.le_trans (hinner_le_init ys' is1 _) (Nat.min_le_right _ _)
        · exact ihy _ hmem
    exact hgen rs2 init h2
  exact Nat.le_trans (hstep_le rs1 init h1) hinner_le

private theorem s5_all_c0 :
    let d := wordOfBlocks s5B2B6541Blocks
    let rsD := rotOneIndicesIter 65 (oneIndices d) 65
    let rsS := rotOneIndicesIter 65 (oneIndices (dStar 65 41)) 65
    ((rsD.take 8).all fun is1 => rsS.all fun is2 => decide (28 ≤ l1DistNat is1 is2)) = true := by decide

private theorem s5_all_c1 :
    let d := wordOfBlocks s5B2B6541Blocks
    let rsD := rotOneIndicesIter 65 (oneIndices d) 65
    let rsS := rotOneIndicesIter 65 (oneIndices (dStar 65 41)) 65
    (((rsD.drop 8).take 8).all fun is1 => rsS.all fun is2 => decide (28 ≤ l1DistNat is1 is2)) = true := by decide

private theorem s5_all_c2 :
    let d := wordOfBlocks s5B2B6541Blocks
    let rsD := rotOneIndicesIter 65 (oneIndices d) 65
    let rsS := rotOneIndicesIter 65 (oneIndices (dStar 65 41)) 65
    (((rsD.drop 16).take 8).all fun is1 => rsS.all fun is2 => decide (28 ≤ l1DistNat is1 is2)) = true := by decide

private theorem s5_all_c3 :
    let d := wordOfBlocks s5B2B6541Blocks
    let rsD := rotOneIndicesIter 65 (oneIndices d) 65
    let rsS := rotOneIndicesIter 65 (oneIndices (dStar 65 41)) 65
    (((rsD.drop 24).take 8).all fun is1 => rsS.all fun is2 => decide (28 ≤ l1DistNat is1 is2)) = true := by decide

private theorem s5_all_c4 :
    let d := wordOfBlocks s5B2B6541Blocks
    let rsD := rotOneIndicesIter 65 (oneIndices d) 65
    let rsS := rotOneIndicesIter 65 (oneIndices (dStar 65 41)) 65
    (((rsD.drop 32).take 8).all fun is1 => rsS.all fun is2 => decide (28 ≤ l1DistNat is1 is2)) = true := by decide

private theorem s5_all_c5 :
    let d := wordOfBlocks s5B2B6541Blocks
    let rsD := rotOneIndicesIter 65 (oneIndices d) 65
    let rsS := rotOneIndicesIter 65 (oneIndices (dStar 65 41)) 65
    (((rsD.drop 40).take 8).all fun is1 => rsS.all fun is2 => decide (28 ≤ l1DistNat is1 is2)) = true := by decide

private theorem s5_all_c6 :
    let d := wordOfBlocks s5B2B6541Blocks
    let rsD := rotOneIndicesIter 65 (oneIndices d) 65
    let rsS := rotOneIndicesIter 65 (oneIndices (dStar 65 41)) 65
    (((rsD.drop 48).take 8).all fun is1 => rsS.all fun is2 => decide (28 ≤ l1DistNat is1 is2)) = true := by decide

private theorem s5_all_c7 :
    let d := wordOfBlocks s5B2B6541Blocks
    let rsD := rotOneIndicesIter 65 (oneIndices d) 65
    let rsS := rotOneIndicesIter 65 (oneIndices (dStar 65 41)) 65
    (((rsD.drop 56).take 8).all fun is1 => rsS.all fun is2 => decide (28 ≤ l1DistNat is1 is2)) = true := by decide

private theorem s5_all_c8 :
    let d := wordOfBlocks s5B2B6541Blocks
    let rsD := rotOneIndicesIter 65 (oneIndices d) 65
    let rsS := rotOneIndicesIter 65 (oneIndices (dStar 65 41)) 65
    ((rsD.drop 64).all fun is1 => rsS.all fun is2 => decide (28 ≤ l1DistNat is1 is2)) = true := by decide

private theorem ssr_3_500 : sizeSqueezeRhinHolds 3 500 = true := by decide
private theorem ssr_4_500 : sizeSqueezeRhinHolds 4 500 = false := by decide
private theorem ssr_7_1000 : sizeSqueezeRhinHolds 7 1000 = true := by decide
private theorem ssr_8_1000 : sizeSqueezeRhinHolds 8 1000 = false := by decide
private theorem ssr_31_5000 : sizeSqueezeRhinHolds 31 5000 = true := by decide
private theorem ssr_32_5000 : sizeSqueezeRhinHolds 32 5000 = false := by decide

private theorem s5_len_65 : (wordOfBlocks s5B2B6541Blocks).length = 65 := by decide
private theorem s5_ones_41 : ones (wordOfBlocks s5B2B6541Blocks) = 41 := by decide
private theorem s5_blk_24 : s5B2B6541Blocks.length = 24 := by decide
private theorem s5_pair_28 :
    let d := wordOfBlocks s5B2B6541Blocks
    let rsD := rotOneIndicesIter 65 (oneIndices d) 65
    let rsS := rotOneIndicesIter 65 (oneIndices (dStar 65 41)) 65
    l1DistNat (rsD[2]'(by decide)) (rsS[0]'(by decide)) = 28 := by decide

/-- **No-Go #29 Part 3 (`nogo29_size_squeeze_rhin_breakdown`, Tier 1, `(c)`)**:
    Exact finite-`r` breakdown of the combined Size-Squeeze + Rhin `(14, 458)` inequality
    at `k_fail(500) = 4`, `k_fail(1000) = 8`, `k_fail(5000) = 32`, general asymptotic failure
    for ALL `3^r ≤ 2^((k + 1)^2)`, and explicit separation of `s5_b2b_65_41` (`N = 65, r = 41, m = 24, δ_cyc = 28`). -/
theorem nogo29_size_squeeze_rhin_breakdown :
    (sizeSqueezeRhinHolds 3 500 = true ∧ sizeSqueezeRhinHolds 4 500 = false) ∧
    (sizeSqueezeRhinHolds 7 1000 = true ∧ sizeSqueezeRhinHolds 8 1000 = false) ∧
    (sizeSqueezeRhinHolds 31 5000 = true ∧ sizeSqueezeRhinHolds 32 5000 = false) ∧
    (∀ k r : Nat, 1 ≤ r → 3 ^ r ≤ 2 ^ ((k + 1) ^ 2) →
      3 ^ (r + k + 1) < 2 ^ k * (458 * 2 ^ (k + 18) * r ^ 15) ^ (k + 1)) ∧
    (let d := wordOfBlocks s5B2B6541Blocks
     d.length = 65 ∧ ones d = 41 ∧ s5B2B6541Blocks.length = 24 ∧ deltaCycFast 65 41 d = 28) := by
  refine ⟨⟨ssr_3_500, ssr_4_500⟩, ⟨ssr_7_1000, ssr_8_1000⟩, ⟨ssr_31_5000, ssr_32_5000⟩, ?_, ?_⟩
  · intro k r hr h3le
    have h3k1 : 3 ^ (k + 1) < 2 ^ (17 * (k + 1)) := by
      have h34 : 3 ^ (k + 1) < 4 ^ (k + 1) := pow_lt_pow_left_t2 (by decide) (Nat.succ_pos k)
      have h4e : 4 ^ (k + 1) = 2 ^ (2 * (k + 1)) := by
        rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul]
      have h2le : 2 ^ (2 * (k + 1)) ≤ 2 ^ (17 * (k + 1)) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      rw [h4e] at h34
      exact Nat.lt_of_lt_of_le h34 h2le
    have hpow_sum : 3 ^ (r + k + 1) < 2 ^ ((k + 18) * (k + 1)) := by
      rw [Nat.add_assoc r k 1, Nat.pow_add 3 r (k + 1)]
      have hexp : (k + 18) * (k + 1) = (k + 1) ^ 2 + 17 * (k + 1) := by
        rw [Nat.pow_two, Nat.add_mul]
        calc k * (k + 1) + 18 * (k + 1) = k * (k + 1) + 1 * (k + 1) + 17 * (k + 1) := by omega
          _ = (k + 1) * (k + 1) + 17 * (k + 1) := by rw [← Nat.add_mul]
      rw [hexp, Nat.pow_add 2 ((k + 1) ^ 2) (17 * (k + 1))]
      have hm1 : 3 ^ r * 3 ^ (k + 1) ≤ 2 ^ ((k + 1) ^ 2) * 3 ^ (k + 1) :=
        Nat.mul_le_mul_right (3 ^ (k + 1)) h3le
      have hpos2 : 0 < 2 ^ ((k + 1) ^ 2) := Nat.pow_pos (by decide)
      have hm2 : 2 ^ ((k + 1) ^ 2) * 3 ^ (k + 1) < 2 ^ ((k + 1) ^ 2) * 2 ^ (17 * (k + 1)) :=
        Nat.mul_lt_mul_of_pos_left h3k1 hpos2
      exact Nat.lt_of_le_of_lt hm1 hm2
    have h2eq : 2 ^ ((k + 18) * (k + 1)) = (2 ^ (k + 18)) ^ (k + 1) := Nat.pow_mul 2 (k + 18) (k + 1)
    have hle_rhs : (2 ^ (k + 18)) ^ (k + 1) ≤ 2 ^ k * (458 * 2 ^ (k + 18) * r ^ 15) ^ (k + 1) := by
      have hb : 2 ^ (k + 18) ≤ 458 * 2 ^ (k + 18) * r ^ 15 := by
        have h1 : 1 ≤ 458 := by decide
        have h2 : 1 ≤ r ^ 15 := Nat.pow_pos hr
        calc 2 ^ (k + 18) = 1 * 2 ^ (k + 18) * 1 := by simp
          _ ≤ 458 * 2 ^ (k + 18) * r ^ 15 :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ h1) h2
      have hp := Nat.pow_le_pow_left hb (k + 1)
      have h2k : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
      calc (2 ^ (k + 18)) ^ (k + 1) = 1 * (2 ^ (k + 18)) ^ (k + 1) := (Nat.one_mul _).symm
        _ ≤ 2 ^ k * (458 * 2 ^ (k + 18) * r ^ 15) ^ (k + 1) := Nat.mul_le_mul h2k hp
    rw [h2eq] at hpow_sum
    exact Nat.lt_of_lt_of_le hpow_sum hle_rhs
  · refine ⟨s5_len_65, s5_ones_41, s5_blk_24, ?_⟩
    dsimp only [deltaCycFast]
    let d := wordOfBlocks s5B2B6541Blocks
    let rsD := rotOneIndicesIter 65 (oneIndices d) 65
    let rsS := rotOneIndicesIter 65 (oneIndices (dStar 65 41)) 65
    have hle : rsD.foldl (fun acc is1 => rsS.foldl (fun acc2 is2 => Nat.min acc2 (l1DistNat is1 is2)) acc) (65 * 41) ≤ 28 := by
      have hm1 : rsD[2]'(by decide) ∈ rsD := List.getElem_mem (by decide)
      have hm2 : rsS[0]'(by decide) ∈ rsS := List.getElem_mem (by decide)
      have heq28 : l1DistNat (rsD[2]'(by decide)) (rsS[0]'(by decide)) = 28 := s5_pair_28
      rw [← heq28]
      exact foldl_min_le_mem rsD rsS (65 * 41) hm1 hm2
    have hge : 28 ≤ rsD.foldl (fun acc is1 => rsS.foldl (fun acc2 is2 => Nat.min acc2 (l1DistNat is1 is2)) acc) (65 * 41) := by
      have hall_split : ∀ (P : List Nat → Bool) (xs : List (List Nat)),
          (xs.take 8).all P = true →
          ((xs.drop 8).take 8).all P = true →
          ((xs.drop 16).take 8).all P = true →
          ((xs.drop 24).take 8).all P = true →
          ((xs.drop 32).take 8).all P = true →
          ((xs.drop 40).take 8).all P = true →
          ((xs.drop 48).take 8).all P = true →
          ((xs.drop 56).take 8).all P = true →
          (xs.drop 64).all P = true →
          xs.all P = true := by
        intro P xs h0 h1 h2 h3 h4 h5 h6 h7 h8
        have hsp : ∀ (n : Nat) (ys : List (List Nat)),
            (ys.take n).all P = true → (ys.drop n).all P = true → ys.all P = true := by
          intro n ys ht hd
          rw [← List.take_append_drop n ys, List.all_append, Bool.and_eq_true]
          exact ⟨ht, hd⟩
        have hs64 : (xs.drop 56).all P = true := by
          have := hsp 8 (xs.drop 56) h7 (by simpa [List.drop_drop] using h8)
          exact this
        have hs56 : (xs.drop 48).all P = true := hsp 8 (xs.drop 48) h6 (by simpa [List.drop_drop] using hs64)
        have hs48 : (xs.drop 40).all P = true := hsp 8 (xs.drop 40) h5 (by simpa [List.drop_drop] using hs56)
        have hs40 : (xs.drop 32).all P = true := hsp 8 (xs.drop 32) h4 (by simpa [List.drop_drop] using hs48)
        have hs32 : (xs.drop 24).all P = true := hsp 8 (xs.drop 24) h3 (by simpa [List.drop_drop] using hs40)
        have hs24 : (xs.drop 16).all P = true := hsp 8 (xs.drop 16) h2 (by simpa [List.drop_drop] using hs32)
        have hs16 : (xs.drop 8).all P = true := hsp 8 (xs.drop 8) h1 (by simpa [List.drop_drop] using hs24)
        exact hsp 8 xs h0 hs16
      have hall := hall_split (fun is1 => rsS.all fun is2 => decide (28 ≤ l1DistNat is1 is2)) rsD
        s5_all_c0 s5_all_c1 s5_all_c2 s5_all_c3 s5_all_c4 s5_all_c5 s5_all_c6 s5_all_c7 s5_all_c8
      exact foldl_min_ge_of_all rsD rsS (65 * 41) 28 (by decide) hall
    exact Nat.le_antisymm hle hge

/-! ## Section 5: `S19-U1-Bridges-And-Tier4` (Unified Coordinates, Benchmark Bridges & Tier-4 Wrapper) -/

/-- Exact unified Half-II coordinate tuple
    `Φ([d]) = (N, r, k_blk, P_exp, δ_cyc([d], [d*_{N,r}]))`. -/
structure Half2Coord where
  N : Nat
  r : Nat
  kBlk : Nat
  pExp : Nat
  deltaCyc : Nat
  deriving DecidableEq, Repr

/-- Compute `Φ([d(bs)])` from any closed block list `bs`. -/
def phiCoord (bs : List Block) : Half2Coord :=
  let N := sumRE bs
  let r := sumR bs
  ⟨N, r, bs.length, expansiveBlockCount bs, deltaCycFast N r (wordOfBlocks bs)⟩

/-- Canonical 1-circuit Steiner word `1^r 0^(N - r)`. -/
def steinerWord (N r : Nat) : List Bool :=
  List.replicate r true ++ List.replicate (N - r) false

/-- **Steiner Bridge (`word_of_one_block_eq_steiner`, Tier 1, `(d)`)**:
    Connects single-block circuits `[b0]` (`ValidChain [b0] b0.r b0.u`, `Benchmarks/Steiner.lean`)
    to `steinerWord (sumRE [b0]) (sumR [b0])`, `wordC`, and Steiner outer-boundary extremality. -/
theorem word_of_one_block_eq_steiner (b0 : Block)
    (hu0 : 1 ≤ b0.u) (hcyc : ValidChain [b0] b0.r b0.u) :
    let N := sumRE [b0]
    let r := sumR [b0]
    let d := wordOfBlocks [b0]
    d = steinerWord N r ∧
    (steinerWord N r).length = b0.r + b0.e ∧
    ones (steinerWord N r) = b0.r ∧
    waveSum [b0] = wordC (steinerWord N r) ∧
    (2 ^ N - 3 ^ r) * blockX b0 = wordC (steinerWord N r) ∧
    (1 ≤ b0.r → 1 ≤ b0.e →
      wordCMin d = 3 ^ b0.r - 2 ^ b0.r ∧
      wordCMax d = 2 ^ b0.e * (3 ^ b0.r - 2 ^ b0.r)) := by
  have hN : sumRE [b0] = b0.r + b0.e := by simp [sumRE]
  have hr : sumR [b0] = b0.r := by simp [sumR]
  have hword : wordOfBlocks [b0] = steinerWord (sumRE [b0]) (sumR [b0]) := by
    simp [wordOfBlocks, steinerWord, hN, hr]; omega
  have hlen : (steinerWord (sumRE [b0]) (sumR [b0])).length = b0.r + b0.e := by
    simp [steinerWord, hN, hr, List.length_append]
  have hones : ones (steinerWord (sumRE [b0]) (sumR [b0])) = b0.r := by
    simp [steinerWord, hN, hr, ones_append, ones_replicate_true, ones_replicate_false]
  have hwave : waveSum [b0] = wordC (steinerWord (sumRE [b0]) (sumR [b0])) := by
    rw [← hword]; exact waveSum_eq_wordC [b0]
  have hvc := validChain_wordC_eq (b0 := b0) (bs := []) hu0 hcyc
  have hvc_eq : (2 ^ sumRE [b0] - 3 ^ sumR [b0]) * blockX b0 = wordC (wordOfBlocks [b0]) := hvc.2.2
  refine ⟨hword, hlen, hones, hwave, ?_, ?_⟩
  · rwa [← hword]
  · intro hr1 he1
    have hc := christoffel_Cmin_max_unique (b0.r + b0.e) b0.r hr1 (by omega)
      (wordOfBlocks [b0]) (by rw [hword]; exact hlen) (by rw [hword]; exact hones)
    have hrep : ∃ k < b0.r + b0.e, rotL k (wordOfBlocks [b0]) =
        List.replicate b0.r true ++ List.replicate ((b0.r + b0.e) - b0.r) false := by
      refine ⟨0, by omega, ?_⟩
      rw [rotL_zero, hword, steinerWord, hN, hr]
    exact ⟨hc.2.2.2.2.2.2.1.2.mpr hrep, by
      have hmax := hc.2.2.2.2.2.2.2.2.mpr hrep
      rwa [show (b0.r + b0.e) - b0.r = b0.e by omega] at hmax⟩

/-- **Simons 2-Cycle Bridge (`word_of_two_blocks_eq_simons`, Tier 1, `(d)`)**:
    Connects two-block chains `[b0, b1]` (`ValidChain [b0, b1] b0.r b0.u`,
    `Benchmarks/Simons2Cycle.lean`) to `wordOfBlocks [b0, b1]`, `waveSum`, and `wordC`. -/
theorem word_of_two_blocks_eq_simons (b0 b1 : Block)
    (hu0 : 1 ≤ b0.u) (hcyc : ValidChain [b0, b1] b0.r b0.u) :
    let d := wordOfBlocks [b0, b1]
    d = List.replicate b0.r true ++ List.replicate b0.e false ++
        List.replicate b1.r true ++ List.replicate b1.e false ∧
    d.length = sumRE [b0, b1] ∧
    ones d = sumR [b0, b1] ∧
    waveSum [b0, b1] = wordC d ∧
    (2 ^ sumRE [b0, b1] - 3 ^ sumR [b0, b1]) * blockX b0 = wordC d ∧
    (phiCoord [b0, b1]).kBlk = 2 := by
  have hd : wordOfBlocks [b0, b1] =
      List.replicate b0.r true ++ List.replicate b0.e false ++
      List.replicate b1.r true ++ List.replicate b1.e false := by
    simp [wordOfBlocks, List.append_assoc]
  have hvc := validChain_wordC_eq (b0 := b0) (bs := [b1]) hu0 hcyc
  exact ⟨hd, hvc.1, hvc.2.1, waveSum_eq_wordC [b0, b1], hvc.2.2, rfl⟩

/-- **Arbitrary-`ValidChain` Christoffel Extremality & Coordinate Bridge
    (`christoffel_extremizes_block_waveSum`, Tier 1, `(d)`)**:
    Connects any valid closed block chain `b0 :: bs` to `wordC`, Christoffel outer/inner extremality
    on `wordCMin` / `wordCMax`, the upper bound `3 * wordCMin d < sumR * 2 ^ sumRE`, and
    the coordinate characterization `(phiCoord (b0 :: bs)).deltaCyc = 0 ↔ IsInChristoffelOrbit ...`. -/
theorem christoffel_extremizes_block_waveSum (b0 : Block) (bs : List Block)
    (hu0 : 1 ≤ b0.u) (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hr : 1 ≤ sumR (b0 :: bs)) (hrN : sumR (b0 :: bs) < sumRE (b0 :: bs)) :
    let N := sumRE (b0 :: bs)
    let r := sumR (b0 :: bs)
    let d := wordOfBlocks (b0 :: bs)
    waveSum (b0 :: bs) = wordC d ∧
    (2 ^ N - 3 ^ r) * blockX b0 = wordC d ∧
    wordCMin d ≤ wordC (dStar N r) ∧
    wordC (dChrLo N r) ≤ wordCMax d ∧
    3 * wordCMin d < r * 2 ^ N ∧
    ((phiCoord (b0 :: bs)).deltaCyc = 0 ↔ IsInChristoffelOrbit N r d) := by
  have hvc := validChain_wordC_eq (b0 := b0) (bs := bs) hu0 hcyc
  have hmaster := m_block_cramer_master b0 bs hcyc
  have hc := christoffel_Cmin_max_unique (sumRE (b0 :: bs)) (sumR (b0 :: bs)) hr hrN
    (wordOfBlocks (b0 :: bs)) hvc.1 hvc.2.1
  have h3lt := three_mul_Cmin_lt (sumRE (b0 :: bs)) (sumR (b0 :: bs)) hr hrN hmaster.2
  have h3min : 3 * wordCMin (wordOfBlocks (b0 :: bs)) < sumR (b0 :: bs) * 2 ^ sumRE (b0 :: bs) := by
    calc 3 * wordCMin (wordOfBlocks (b0 :: bs)) ≤ 3 * wordC (dStar (sumRE (b0 :: bs)) (sumR (b0 :: bs))) :=
          Nat.mul_le_mul_left 3 hc.2.2.1
      _ < sumR (b0 :: bs) * 2 ^ sumRE (b0 :: bs) := h3lt
  have hd_eq : (phiCoord (b0 :: bs)).deltaCyc =
      deltaCyc (sumRE (b0 :: bs)) (sumR (b0 :: bs)) (wordOfBlocks (b0 :: bs)) := by
    dsimp [phiCoord]
    exact deltaCycFast_eq_deltaCyc (sumRE (b0 :: bs)) (sumR (b0 :: bs)) (wordOfBlocks (b0 :: bs))
      (by omega) hvc.1
  have hiff : deltaCyc (sumRE (b0 :: bs)) (sumR (b0 :: bs)) (wordOfBlocks (b0 :: bs)) = 0 ↔
      IsInChristoffelOrbit (sumRE (b0 :: bs)) (sumR (b0 :: bs)) (wordOfBlocks (b0 :: bs)) := by
    constructor
    · intro h0
      have hnb := deltaCyc_le_imp_inSwapNeighborhood 0 (sumRE (b0 :: bs)) (sumR (b0 :: bs))
        (wordOfBlocks (b0 :: bs)) (by omega) hr hrN hvc.1 hvc.2.1 (by omega)
      rcases hnb with ⟨s, hs, k', hk', hsteps⟩
      have hk0 : k' = 0 := by omega
      subst hk0
      have hsteps_eq : ∀ {a b : List Bool}, CyclicSwapSteps 0 a b → a = b := by
        intro a b hst; cases hst; rfl
      exact ⟨s, hs, (hsteps_eq hsteps).symm⟩
    · intro ⟨s, hs, heq⟩
      have hCeq : wordCMin (wordOfBlocks (b0 :: bs)) =
          wordC (dStar (sumRE (b0 :: bs)) (sumR (b0 :: bs))) := hc.2.2.2.1.mpr ⟨s, hs, heq⟩
      dsimp only [deltaCyc]
      let ds := dStar (sumRE (b0 :: bs)) (sumR (b0 :: bs))
      let rotsD := (List.range (sumRE (b0 :: bs))).map fun s1 =>
        oneIndices (rotL s1 (wordOfBlocks (b0 :: bs)))
      let rotsS := (List.range (sumRE (b0 :: bs))).map fun s2 => oneIndices (rotL s2 ds)
      let f := fun acc is1 => rotsS.foldl (fun acc2 is2 => Nat.min acc2 (l1DistNat is1 is2)) acc
      have hle_zero : rotsD.foldl f (sumRE (b0 :: bs) * sumR (b0 :: bs)) ≤ 0 := by
        have hmemD : oneIndices (rotL 0 (wordOfBlocks (b0 :: bs))) ∈ rotsD :=
          List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩
        have hmemS : oneIndices (rotL s ds) ∈ rotsS :=
          List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩
        have h0eq : l1DistNat (oneIndices (rotL 0 (wordOfBlocks (b0 :: bs))))
            (oneIndices (rotL s ds)) = 0 := by
          rw [rotL_zero, ← heq]
          exact (l1DistNat_eq_zero_iff _ _ rfl).mpr rfl
        have hinner_le_init2 : ∀ (ys : List (List Nat)) (z : List Nat) (a : Nat),
            ys.foldl (fun acc2 y => Nat.min acc2 (l1DistNat z y)) a ≤ a := by
          intro ys z
          induction ys with
          | nil => intro a; exact Nat.le_refl _
          | cons y ys' ihy =>
            intro a; simp only [List.foldl_cons]
            exact Nat.le_trans (ihy _) (Nat.min_le_left _ _)
        have hfold_mono : ∀ (xs : List (List Nat)) (a b : Nat),
            a ≤ b → xs.foldl f a ≤ xs.foldl f b := by
          intro xs
          induction xs with
          | nil => intro a b hab; exact hab
          | cons x rest ih =>
            intro a b hab
            simp only [List.foldl_cons]
            apply ih
            have hinner : ∀ (ys : List (List Nat)) (u v : Nat),
                u ≤ v → ys.foldl (fun acc2 y => Nat.min acc2 (l1DistNat x y)) u ≤
                  ys.foldl (fun acc2 y => Nat.min acc2 (l1DistNat x y)) v := by
              intro ys
              induction ys with
              | nil => intro u v huv; exact huv
              | cons y ys ihy =>
                intro u v huv
                simp only [List.foldl_cons]
                apply ihy
                change min u (l1DistNat x y) ≤ min v (l1DistNat x y)
                exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) huv, Nat.min_le_right _ _⟩
            exact hinner rotsS a b hab
        have hstep_le : ∀ (xs : List (List Nat)) (init : Nat) (x : List Nat), x ∈ xs →
            xs.foldl f init ≤ f init x := by
          intro xs init x hx
          induction xs generalizing init with
          | nil => simp at hx
          | cons y ys ih =>
            simp only [List.foldl_cons]
            rcases List.mem_cons.mp hx with rfl | hmem
            · have hdec : ∀ (zs : List (List Nat)) (acc : Nat), zs.foldl f acc ≤ acc := by
                intro zs
                induction zs with
                | nil => intro acc; exact Nat.le_refl _
                | cons z zs ihz =>
                  intro acc; simp only [List.foldl_cons]
                  exact Nat.le_trans (ihz (f acc z)) (hinner_le_init2 rotsS z acc)
              exact hdec ys (f init x)
            · have hle_f : f init y ≤ init := hinner_le_init2 rotsS y init
              have hinner_x : f (f init y) x ≤ f init x := by
                dsimp [f]
                have hinner : ∀ (ys : List (List Nat)) (u v : Nat),
                    u ≤ v → ys.foldl (fun acc2 z => Nat.min acc2 (l1DistNat x z)) u ≤
                      ys.foldl (fun acc2 z => Nat.min acc2 (l1DistNat x z)) v := by
                  intro ys
                  induction ys with
                  | nil => intro u v huv; exact huv
                  | cons z zs ihy =>
                    intro u v huv; simp only [List.foldl_cons]; apply ihy
                    change min u (l1DistNat x z) ≤ min v (l1DistNat x z)
                    exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) huv, Nat.min_le_right _ _⟩
                exact hinner rotsS (f init y) init hle_f
              exact Nat.le_trans (ih (f init y) hmem) hinner_x
        have hinner_le : f (sumRE (b0 :: bs) * sumR (b0 :: bs))
            (oneIndices (rotL 0 (wordOfBlocks (b0 :: bs)))) ≤
            l1DistNat (oneIndices (rotL 0 (wordOfBlocks (b0 :: bs)))) (oneIndices (rotL s ds)) := by
          dsimp [f]
          have hgen : ∀ (ys : List (List Nat)) (init : Nat) (y : List Nat), y ∈ ys →
              ys.foldl (fun acc2 y2 => Nat.min acc2 (l1DistNat (oneIndices (rotL 0 (wordOfBlocks (b0 :: bs)))) y2)) init ≤
                l1DistNat (oneIndices (rotL 0 (wordOfBlocks (b0 :: bs)))) y := by
            intro ys init y hy
            induction ys generalizing init with
            | nil => simp at hy
            | cons z zs ihz =>
              simp only [List.foldl_cons]
              rcases List.mem_cons.mp hy with rfl | hmem
              · have hdec : ∀ (ws : List (List Nat)) (a : Nat),
                    ws.foldl (fun acc2 y2 => Nat.min acc2 (l1DistNat (oneIndices (rotL 0 (wordOfBlocks (b0 :: bs)))) y2)) a ≤ a := by
                  intro ws
                  induction ws with
                  | nil => intro a; exact Nat.le_refl _
                  | cons w ws ihw =>
                    intro a; simp only [List.foldl_cons]
                    exact Nat.le_trans (ihw _) (Nat.min_le_left _ _)
                exact Nat.le_trans (hdec zs _) (Nat.min_le_right _ _)
              · exact ihz _ hmem
          exact hgen rotsS _ _ hmemS
        have hle_z := hstep_le rotsD (sumRE (b0 :: bs) * sumR (b0 :: bs)) _ hmemD
        omega
      exact Nat.eq_zero_of_le_zero hle_zero
  rw [hd_eq]
  exact ⟨waveSum_eq_wordC (b0 :: bs), hvc.2.2, hc.2.2.1, hc.2.2.2.2.1, h3min, hiff⟩

/-- **Tier 4 Explicit Computational Verification Hypothesis (`BarinaVerifiedUpTo`)**:
    Isolated computational convergence assumption (`x < B → ∃ k, iterT k x = 1`);
    NEVER invoked unconditionally or inside Track R/S/T theorems. -/
def BarinaVerifiedUpTo (B : Nat) : Prop :=
  ∀ n : Nat, 1 ≤ n → n < B → ∃ k : Nat, iterT k n = 1

/-- **Tier-4-Isolated Wrapper (`conditional_few_peaks_no_cycle_of_barina`, Tier 2 + Tier 4)**:
    Wraps `FewPeaksNonexistence.iterT_cycle_ge_216P_expansiveBlockCount_ge_6` behind explicit
    Tier-2 (`Log23IrrationalityMeasure 14 458`) and Tier-4 (`BarinaVerifiedUpTo (2 ^ 68)`)
    hypotheses: any nontrivial positive-integer `T`-cycle (`2 ≤ n`) must have `2 ^ 68 ≤ n`
    and realize a `ValidChain` with `6 ≤ expansiveBlockCount` (no unproved `m ≤ 91` claim). -/
theorem conditional_few_peaks_no_cycle_of_barina
    (hlog : Log23IrrationalityMeasure 14 458)
    (hbarina : BarinaVerifiedUpTo (2 ^ 68))
    {n k : Nat} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hcyc : iterT k n = n) (hmin : ∀ j < k, n ≤ iterT j n) :
    2 ^ 68 ≤ n ∧
    ∃ (b0 : Block) (rest : List Block),
      n = blockX b0 ∧
      (∀ b ∈ b0 :: rest, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) ∧
      sumRE (b0 :: rest) = k ∧
      ValidChain (b0 :: rest) b0.r b0.u ∧
      6 ≤ expansiveBlockCount (b0 :: rest) := by
  have h2p68 : 2 ^ 68 ≤ n := by
    apply Classical.byContradiction
    intro hlt
    obtain ⟨m, hm1⟩ := hbarina n (by omega) (by omega)
    have hmod : iterT m n = iterT (m % k) n := iterT_mod_cyc_t2 hk hcyc m
    have hle := hmin (m % k) (Nat.mod_lt m hk)
    omega
  have h216P : 216903977904651231344 ≤ n :=
    Nat.le_trans (by decide : 216903977904651231344 ≤ 2 ^ 68) h2p68
  exact ⟨h2p68, iterT_cycle_ge_216P_expansiveBlockCount_ge_6 hlog h216P hk hcyc hmin⟩

end CollatzResearch






