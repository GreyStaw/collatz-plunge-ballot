import CollatzResearch.Core
import CollatzResearch.Bernstein
import CollatzResearch.HalfDecomposition
import CollatzResearch.BlockCircuit
import CollatzResearch.BlockCircuitGeneral
import CollatzResearch.BlockCircuitExact
import CollatzResearch.Half1Reduction
import CollatzResearch.FareyTowerAndZeroRhinCycleExclusion
import CollatzResearch.EliahouTightFareyAndBillionStepExclusion
import CollatzResearch.BoundedSurplusInEKImpossibility

/-!
# Stage 19 Route 1: Pure-`Init` Christoffel Extremality & Knight High-Cycle Non-Existence (`Stage19ChristoffelExtremal.lean`, Module #104)

Pure-`Init` Lean `v4.14.0` formalization (zero Mathlib, zero `sorry`, zero `admit`, zero `axiom`,
zero `native_decide`, zero `ofReduceBool`) of `ADMITTED_FOR_LEAN.route_1_lean_christoffel_s19`
(`theory/47RT_ADMISSION_VERDICT.md §§3, 5.1`):

1. **`S19-R0-R4-Infra`** (Tier 1, `(d)`):
   - Pure-`Nat` / `List Bool` definitions (`ones`, `wordCAux`, `wordC`, `rotL`, `rotOne`,
     `dStar`, `dChrLo`, `wordCMin`, `wordCMax`, `parityWord`, `wordOfBlocks`, `repeatWord`,
     `oneIndices`, `IsInChristoffelOrbit`).
   - Note on naming convention (`RS-3d`): `dChrLo` uses floor-difference ("lower-step") indices
     and **maximizes** `wordC` over its cyclic orbit (`wordC (dChrLo N r) = wordCMax (dStar N r)`),
     whereas `dStar` uses ceiling-difference indices and **minimizes** `wordC` over its cyclic orbit
     (`wordC (dStar N r) = wordCMin (dStar N r)`).
   - `wordCAux_eq`, `wordC_append`, `wordC_cons_{false,true}`, `wordC_snoc_{false,true}`,
     subtraction-free `wordC_rotL_{false,true}` (valid for both `2^N > 3^r` and `2^N < 3^r`),
     exact adjacent swap `wordC_swap`, subtraction-free wraparound swap `wordC_wrap_swap`,
     exact bridges `wordC_eq_correctionTerm` (`Core.trajectory_identity` / `correctionTerm`) and
     `waveSum_eq_wordC` (`BlockCircuitGeneral.waveSum`), plus `dStar_periodic` and
     `dStar_rotL_eq_dChrLo` covering both `gcd(N, r) = 1` and `gcd(N, r) > 1`.
2. **`S19-R5-Extremality`** (Tier 1, `(a)`):
   - `christoffel_Cmin_max_unique`: pure-`Nat` Raney `M_d(k)` argmin/argmax proof establishing
     for ALL `1 ≤ r < N` (both `gcd(N, r) = 1` and `gcd(N, r) > 1`, both `2^N > 3^r` and
     `2^N < 3^r`) that `wordCMin d ≤ wordC (dStar N r)` and `wordCMax d ≥ wordC (dChrLo N r)`
     with equality iff `d` lies in the `dStar N r` cyclic orbit, plus Steiner 1-circuit outer
     extremes (`3^r - 2^r ≤ wordCMin d` and `wordCMax d ≤ 2^(N-r) * (3^r - 2^r)`).
3. **`S19-R6-R8-Corollaries`** (Tier 1, `(d)`):
   - `raney_swap_chain_potential` (`Phi_idx` swap-deficit bridge for Track T), pure-`Nat` `x_min`
     bounds (`christoffel_xmin_bound`, `three_mul_Cmin_lt`, `pow2_mul_Cmin_pow_le`), and
     `validChain_wordC_eq` / `cycle_rotL_trajectory` / `cycle_xmin_le_christoffel`.
4. **`S19-S1-Helpers`** (Tier 1, `(d)`):
   - `IsChristoffelHighCycle`, `knight_nonprimitive_reduction`, `knight_case1_ge_2r` (with `RS-3b`
     `N = 2` split), `christoffel_factor_complexity_le_succ` (`≤ L + 1` in pure `Nat`), and
     self-contained `private theorem iterT_eq_of_parity_window_eq` (`RS-2`).
5. **`S19-S2-KnightMain`** (Tier 1 for `N ≥ 2r` or `r < 623,217,985`; Tier 2 under `Log23IrrationalityMeasure 14 458` — `(a)`):
   - `knight_gap_squeeze` (`RS-3c`: internal `5 ≤ N`, `2^(N-2) ≤ cycleMax N x0 ∧ 3 * (2^N - 3^r) < 16 * r`),
     `knight_unconditional_below` (Tier 1 closure via Route B `farey_milestone_623217985.best` + `.hmargin`
     -> `r ≤ 25`, plus Route A `simple_cycle_zero_rhin_987M_bound` bridge, zero Barina), and
     `knight_no_nontrivial_high_cycle` (ALL `1 ≤ r < N`, incl. `gcd > 1`, under explicit
     `Log23IrrationalityMeasure 14 458`, zero Barina).
6. **`S19-Anchor-Instances`** (Tier 1, `(d)`):
   - Positive `1 → 2 → 1` at `(2, 1)`, `3n - 1` Christoffel `5`-cycle at `(3, 2)`,
     `5n + 1` Steiner `13`-cycle at `(7, 3)`, and `ℚ ∩ ℤ_{(2)}` Christoffel rational high cycle
     `101/47` at `(7, 4)` (`L = 5` window collision `t1 = 1, t2 = 3` and `D = 47 ∤ 101`).
-/

namespace CollatzResearch

/-! ## Section 1: Pure `Nat` / `List Bool` Infrastructure (`S19-R0-R4-Infra`, Tier 1, `(d)`) -/

/-- Count of `true` (`1`) bits in a binary word `d : List Bool`. -/
def ones : List Bool → Nat
  | [] => 0
  | false :: rest => ones rest
  | true :: rest => ones rest + 1

/-- Tail-recursive affine remainder accumulator `wordCAux`. -/
def wordCAux (acc pow2 : Nat) : List Bool → Nat
  | [] => acc
  | false :: rest => wordCAux acc (2 * pow2) rest
  | true :: rest => wordCAux (3 * acc + pow2) (2 * pow2) rest

/-- Remainder functional `C(d)` in left-to-right trajectory step order (`false = 0`, `true = 1`),
    matching `Core.correctionTerm` and `BlockCircuitGeneral.waveSum`. -/
def wordC (d : List Bool) : Nat :=
  wordCAux 0 1 d

/-- Left cyclic shift by `k` steps (`rotL k d`). -/
def rotL (k : Nat) (d : List Bool) : List Bool :=
  if d.length = 0 then []
  else
    let m := k % d.length
    d.drop m ++ d.take m

/-- Single left cyclic shift. -/
def rotOne : List Bool → List Bool
  | [] => []
  | b :: rest => rest ++ [b]

/-- Canonical minimum-rotation balanced Christoffel word `d*_{N,r}` using ceiling differences
    `⌈(j+1)r/N⌉ - ⌈jr/N⌉` (`(a + N - 1) / N` in pure `Nat` for `N ≥ 1`).
    Note (`RS-3d`): `dStar` **minimizes** `wordC` over its cyclic orbit
    (`wordC (dStar N r) = wordCMin (dStar N r)`), whereas `dChrLo` maximizes `wordC`. -/
def dStar (N r : Nat) : List Bool :=
  (List.range N).map fun j =>
    decide (((j * r + N - 1) / N) < (((j + 1) * r + N - 1) / N))

/-- Floor-difference ("lower-step") balanced Christoffel word `d^{chr,lo}_{N,r}` using
    `⌊(j+1)r/N⌋ - ⌊jr/N⌋`.
    Note (`RS-3d`): `dChrLo` **maximizes** `wordC` over its cyclic orbit
    (`wordC (dChrLo N r) = wordCMax (dStar N r)`), whereas `dStar` minimizes `wordC`
    (`wordC (dStar N r) = wordCMin (dStar N r)`). -/
def dChrLo (N r : Nat) : List Bool :=
  (List.range N).map fun j =>
    decide ((j * r / N) < ((j + 1) * r / N))

/-- Values of `wordC` across all `d.length` cyclic rotations of `d`. -/
def rotListC (d : List Bool) : List Nat :=
  (List.range d.length).map fun k => wordC (rotL k d)

/-- Minimum of `wordC` over the cyclic orbit of `d` (`C_min(d)`). -/
def wordCMin (d : List Bool) : Nat :=
  (rotListC d).foldl Nat.min (wordC d)

/-- Maximum of `wordC` over the cyclic orbit of `d` (`C_max(d)`). -/
def wordCMax (d : List Bool) : Nat :=
  (rotListC d).foldl Nat.max (wordC d)

/-- Trajectory parity word of length `k` starting from `n` in left-to-right order. -/
def parityWord : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, n => parityWord k n ++ [decide (parity k n = 1)]

/-- Parity word concatenated from a block chain `bs : List Block`. -/
def wordOfBlocks : List Block → List Bool
  | [] => []
  | b :: bs => List.replicate b.r true ++ List.replicate b.e false ++ wordOfBlocks bs

/-- Concatenate `g` copies of word `w`. -/
def repeatWord : Nat → List Bool → List Bool
  | 0, _ => []
  | g + 1, w => w ++ repeatWord g w

/-- Sorted 0-based indices of `true` entries shifted by `off`. -/
def oneIndicesAux (off : Nat) : List Bool → List Nat
  | [] => []
  | false :: rest => oneIndicesAux (off + 1) rest
  | true :: rest => off :: oneIndicesAux (off + 1) rest

/-- Sorted 0-based positions of `true` bits in `d`. -/
def oneIndices (d : List Bool) : List Nat :=
  oneIndicesAux 0 d

/-- Closed-form sum `∑_{m=0}^{r-1} 2^{i_m} 3^{r-1-m}` over sorted index list `is`. -/
def sumPow2Pow3 : List Nat → Nat
  | [] => 0
  | i :: is => 2 ^ i * 3 ^ is.length + sumPow2Pow3 is

/-- Membership of `d` in the cyclic orbit of `dStar N r`. -/
def IsInChristoffelOrbit (N r : Nat) (d : List Bool) : Prop :=
  ∃ k : Nat, k < N ∧ d = rotL k (dStar N r)

/-! ### 1.1 Affine Decomposition, Concatenation, Swaps & Bridges (`R1`–`R3`) -/

theorem ones_append (d1 d2 : List Bool) : ones (d1 ++ d2) = ones d1 + ones d2 := by
  induction d1 with
  | nil => simp [ones]
  | cons b rest ih =>
    cases b <;> simp [ones, ih]; omega

theorem ones_le_length (d : List Bool) : ones d ≤ d.length := by
  induction d with
  | nil => simp [ones]
  | cons b rest ih =>
    cases b <;> simp [ones] <;> omega

theorem ones_replicate_true (r : Nat) : ones (List.replicate r true) = r := by
  induction r with
  | zero => simp [ones]
  | succ r ih => simp [List.replicate_succ, ones, ih]

theorem ones_replicate_false (e : Nat) : ones (List.replicate e false) = 0 := by
  induction e with
  | zero => simp [ones]
  | succ e ih => simp [List.replicate_succ, ones, ih]

theorem wordCAux_eq (acc pow2 : Nat) (d : List Bool) :
    wordCAux acc pow2 d = 3 ^ ones d * acc + pow2 * wordC d := by
  induction d generalizing acc pow2 with
  | nil =>
    simp [wordCAux, ones, wordC]
  | cons b rest ih =>
    cases b with
    | false =>
      have h1 := ih acc (2 * pow2)
      have h2 := ih 0 2
      have hw : wordC (false :: rest) = 2 * wordC rest := by
        change wordCAux 0 2 rest = 2 * wordC rest
        simpa [Nat.mul_zero, Nat.zero_add] using h2
      simp only [wordCAux, ones]
      rw [h1, hw]
      ac_rfl
    | true =>
      have h1 := ih (3 * acc + pow2) (2 * pow2)
      have h2 := ih 1 2
      have hw : wordC (true :: rest) = 3 ^ ones rest + 2 * wordC rest := by
        change wordCAux 1 2 rest = 3 ^ ones rest + 2 * wordC rest
        simpa [Nat.mul_one] using h2
      simp only [wordCAux, ones]
      rw [h1, hw, Nat.pow_succ, Nat.mul_add (3 ^ ones rest), Nat.mul_add pow2]
      have h3 : 3 ^ ones rest * (3 * acc) = 3 ^ ones rest * 3 * acc := by ac_rfl
      have h4 : 3 ^ ones rest * pow2 = pow2 * 3 ^ ones rest := by ac_rfl
      have h5 : 2 * pow2 * wordC rest = pow2 * (2 * wordC rest) := by ac_rfl
      rw [h3, h4, h5]
      omega

theorem wordCAux_append (acc pow2 : Nat) (d1 d2 : List Bool) :
    wordCAux acc pow2 (d1 ++ d2) =
      wordCAux (wordCAux acc pow2 d1) (pow2 * 2 ^ d1.length) d2 := by
  induction d1 generalizing acc pow2 with
  | nil =>
    simp [wordCAux, Nat.pow_zero, Nat.mul_one]
  | cons b rest ih =>
    cases b <;> simp only [List.length_cons, wordCAux]
    · change wordCAux acc (2 * pow2) (rest ++ d2) =
        wordCAux (wordCAux acc (2 * pow2) rest) (pow2 * 2 ^ (rest.length + 1)) d2
      rw [ih acc (2 * pow2), Nat.pow_succ]
      congr 1
      ac_rfl
    · change wordCAux (3 * acc + pow2) (2 * pow2) (rest ++ d2) =
        wordCAux (wordCAux (3 * acc + pow2) (2 * pow2) rest) (pow2 * 2 ^ (rest.length + 1)) d2
      rw [ih (3 * acc + pow2) (2 * pow2), Nat.pow_succ]
      congr 1
      ac_rfl

theorem wordC_append (d1 d2 : List Bool) :
    wordC (d1 ++ d2) = 3 ^ ones d2 * wordC d1 + 2 ^ d1.length * wordC d2 := by
  unfold wordC
  rw [wordCAux_append, wordCAux_eq]
  simp [wordC, Nat.one_mul]

theorem wordC_cons_false (w : List Bool) :
    wordC (false :: w) = 2 * wordC w := by
  have h := wordC_append [false] w
  have h0 : wordC [false] = 0 := by decide
  have ho : ones [false] = 0 := by decide
  simpa [h0, Nat.mul_zero, Nat.zero_add] using h

theorem wordC_cons_true (w : List Bool) :
    wordC (true :: w) = 3 ^ ones w + 2 * wordC w := by
  have h := wordC_append [true] w
  have h1 : wordC [true] = 1 := by decide
  simpa [h1, Nat.mul_one] using h

theorem wordC_snoc_false (d : List Bool) :
    wordC (d ++ [false]) = wordC d := by
  rw [wordC_append]
  have h0 : wordC [false] = 0 := by decide
  have ho : ones [false] = 0 := by decide
  simp [h0, ho]

theorem wordC_snoc_true (d : List Bool) :
    wordC (d ++ [true]) = 3 * wordC d + 2 ^ d.length := by
  rw [wordC_append]
  have h1 : wordC [true] = 1 := by decide
  have ho : ones [true] = 1 := by decide
  simp [h1, ho]

theorem wordC_rotL_false (w : List Bool) :
    2 * wordC (w ++ [false]) = wordC (false :: w) := by
  rw [wordC_snoc_false, wordC_cons_false]

theorem wordC_rotL_true (w : List Bool) :
    2 * wordC (w ++ [true]) + 3 ^ (ones w + 1) =
      3 * wordC (true :: w) + 2 ^ (w.length + 1) := by
  rw [wordC_snoc_true, wordC_cons_true, Nat.pow_succ, Nat.pow_succ]
  omega

theorem wordC_swap (d1 d2 : List Bool) :
    wordC (d1 ++ [false, true] ++ d2) =
      wordC (d1 ++ [true, false] ++ d2) + 2 ^ d1.length * 3 ^ ones d2 := by
  have hft : wordC [false, true] = 2 := by decide
  have htf : wordC [true, false] = 1 := by decide
  have ho1 : ones ([false, true] ++ d2) = 1 + ones d2 := by
    rw [ones_append, show ones [false, true] = 1 by decide]
  have ho2 : ones ([true, false] ++ d2) = 1 + ones d2 := by
    rw [ones_append, show ones [true, false] = 1 by decide]
  rw [List.append_assoc, wordC_append, wordC_append [false, true] d2, hft, ho1]
  rw [List.append_assoc, wordC_append, wordC_append [true, false] d2, htf, ho2]
  simp only [List.length_cons, List.length_nil]
  rw [Nat.mul_add (2 ^ d1.length), Nat.mul_add (2 ^ d1.length), Nat.mul_one]
  have ha : 2 ^ d1.length * (3 ^ ones d2 * 2) =
      2 ^ d1.length * 3 ^ ones d2 + 2 ^ d1.length * 3 ^ ones d2 := by
    rw [Nat.mul_two, Nat.mul_add]
  omega

theorem wordC_wrap_swap (w : List Bool) :
    wordC ([false] ++ w ++ [true]) + 3 ^ ones w =
      wordC ([true] ++ w ++ [false]) + 4 * wordC w + 2 ^ (w.length + 1) := by
  have hl : wordC ([false] ++ w ++ [true]) = 6 * wordC w + 2 ^ (w.length + 1) := by
    calc wordC ([false] ++ w ++ [true])
        = wordC (false :: (w ++ [true])) := by simp
      _ = 2 * wordC (w ++ [true]) := wordC_cons_false _
      _ = 2 * (3 * wordC w + 2 ^ w.length) := by rw [wordC_snoc_true]
      _ = 6 * wordC w + 2 ^ (w.length + 1) := by rw [Nat.pow_succ]; omega
  have hr : wordC ([true] ++ w ++ [false]) = 3 ^ ones w + 2 * wordC w := by
    calc wordC ([true] ++ w ++ [false])
        = wordC ((true :: w) ++ [false]) := by simp
      _ = wordC (true :: w) := wordC_snoc_false _
      _ = 3 ^ ones w + 2 * wordC w := wordC_cons_true _
  rw [hl, hr]
  omega

theorem parityWord_length (k n : Nat) : (parityWord k n).length = k := by
  induction k with
  | zero => simp [parityWord]
  | succ k ih => simp [parityWord, ih]

theorem ones_parityWord (k n : Nat) : ones (parityWord k n) = oddCount k n := by
  induction k with
  | zero => simp [parityWord, ones, oddCount]
  | succ k ih =>
    simp only [parityWord, ones_append, ih, oddCount]
    have hp : parity k n = 0 ∨ parity k n = 1 := by unfold parity; omega
    rcases hp with h0 | h1
    · have : decide (parity k n = 1) = false := by simp [h0]
      have ho : ones [false] = 0 := by decide
      rw [this, h0, ho]
    · have : decide (parity k n = 1) = true := by simp [h1]
      rw [this, h1]
      have ho : ones [true] = 1 := by decide
      rw [ho]

theorem wordC_eq_correctionTerm (k n : Nat) :
    wordC (parityWord k n) = correctionTerm k n := by
  induction k with
  | zero => simp [parityWord, wordC, wordCAux, correctionTerm]
  | succ k ih =>
    simp only [parityWord, correctionTerm]
    have hp : parity k n = 0 ∨ parity k n = 1 := by unfold parity; omega
    rcases hp with h0 | h1
    · have hd : decide (parity k n = 1) = false := by simp [h0]
      rw [hd, wordC_snoc_false, ih]
      simp [h0]
    · have hd : decide (parity k n = 1) = true := by simp [h1]
      rw [hd, wordC_snoc_true, ih, parityWord_length]
      simp [h1]

private theorem pow2_le_pow3_s19 (r : Nat) : 2 ^ r ≤ 3 ^ r :=
  Nat.pow_le_pow_left (by decide) r

theorem wordC_replicate_true (r : Nat) :
    wordC (List.replicate r true) = 3 ^ r - 2 ^ r := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [List.replicate_succ, wordC_cons_true, ones_replicate_true, ih]
    have h23 : 2 ^ r ≤ 3 ^ r := pow2_le_pow3_s19 r
    rw [Nat.pow_succ 3 r, Nat.pow_succ 2 r]
    omega

theorem wordC_replicate_false (e : Nat) :
    wordC (List.replicate e false) = 0 := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [List.replicate_succ, wordC_cons_false, ih]

theorem wordOfBlocks_length (bs : List Block) :
    (wordOfBlocks bs).length = sumRE bs := by
  induction bs with
  | nil => simp [wordOfBlocks, sumRE]
  | cons b rest ih =>
    simp [wordOfBlocks, sumRE, ih, Nat.add_assoc]

theorem ones_wordOfBlocks (bs : List Block) :
    ones (wordOfBlocks bs) = sumR bs := by
  induction bs with
  | nil => simp [wordOfBlocks, ones, sumR]
  | cons b rest ih =>
    simp only [wordOfBlocks, ones_append, ones_replicate_true, ones_replicate_false, ih, sumR]
    omega

theorem waveSum_eq_wordC (bs : List Block) :
    waveSum bs = wordC (wordOfBlocks bs) := by
  induction bs with
  | nil => decide
  | cons b rest ih =>
    simp only [waveSum, wordOfBlocks]
    rw [List.append_assoc, wordC_append, wordC_replicate_true]
    rw [wordC_append (List.replicate b.e false) (wordOfBlocks rest)]
    rw [wordC_replicate_false, ones_append, ones_replicate_false, Nat.zero_add]
    rw [ones_wordOfBlocks, List.length_replicate, List.length_replicate, ← ih]
    rw [Nat.mul_zero, Nat.zero_add, ← Nat.mul_assoc, ← Nat.pow_add]

/-! ### 1.2 `oneIndices`, `sumPow2Pow3`, `rotL`, and Orbit Min/Max Infrastructure -/

private theorem oneIndicesAux_eq_map (off : Nat) (d : List Bool) :
    oneIndicesAux off d = (oneIndices d).map (· + off) := by
  induction d generalizing off with
  | nil => simp [oneIndicesAux, oneIndices]
  | cons b rest ih =>
    cases b with
    | false =>
      simp only [oneIndicesAux, oneIndices]
      rw [ih (off + 1), ih 1, List.map_map]
      congr 1
      funext x
      dsimp
      omega
    | true =>
      simp only [oneIndicesAux, oneIndices, List.map_cons, Nat.zero_add]
      rw [ih (off + 1), ih 1, List.map_map]
      refine congrArg (off :: ·) ?_
      congr 1
      funext x
      dsimp
      omega

theorem oneIndices_length (d : List Bool) : (oneIndices d).length = ones d := by
  induction d with
  | nil => simp [oneIndices, oneIndicesAux, ones]
  | cons b rest ih =>
    cases b with
    | false =>
      simp only [oneIndices, oneIndicesAux, ones]
      rw [oneIndicesAux_eq_map, List.length_map]
      exact ih
    | true =>
      simp only [oneIndices, oneIndicesAux, ones, List.length_cons]
      rw [oneIndicesAux_eq_map, List.length_map, ih]

private theorem sumPow2Pow3_map_add (off : Nat) (is : List Nat) :
    sumPow2Pow3 (is.map (· + off)) = 2 ^ off * sumPow2Pow3 is := by
  induction is with
  | nil => simp [sumPow2Pow3]
  | cons i rest ih =>
    simp only [List.map_cons, sumPow2Pow3, List.length_map, ih, Nat.mul_add]
    rw [Nat.add_comm i off, Nat.pow_add 2 off i, Nat.mul_assoc]

theorem wordC_eq_sumOneIndices (d : List Bool) :
    wordC d = sumPow2Pow3 (oneIndices d) := by
  induction d with
  | nil => decide
  | cons b rest ih =>
    cases b with
    | false =>
      rw [wordC_cons_false, ih]
      simp only [oneIndices, oneIndicesAux]
      rw [oneIndicesAux_eq_map 1 rest, sumPow2Pow3_map_add 1 (oneIndices rest)]
      rfl
    | true =>
      rw [wordC_cons_true, ih]
      simp only [oneIndices, oneIndicesAux]
      rw [oneIndicesAux_eq_map 1 rest]
      simp only [sumPow2Pow3, List.length_map, oneIndices_length, Nat.pow_zero, Nat.one_mul]
      rw [sumPow2Pow3_map_add 1 (oneIndices rest)]
      rfl

private theorem sumPow2Pow3_le_and_eq_iff :
    ∀ (is1 is2 : List Nat) (hlen : is1.length = is2.length),
      (∀ m (hm : m < is1.length), is1[m] ≤ is2[m]'(by omega)) →
      sumPow2Pow3 is1 ≤ sumPow2Pow3 is2 ∧
        (sumPow2Pow3 is1 = sumPow2Pow3 is2 ↔ is1 = is2) := by
  intro is1
  induction is1 with
  | nil =>
    intro is2 hlen _
    cases is2 with
    | nil => simp [sumPow2Pow3]
    | cons _ _ => simp at hlen
  | cons a1 t1 ih =>
    intro is2 hlen hle
    cases is2 with
    | nil => simp at hlen
    | cons a2 t2 =>
      simp only [List.length_cons] at hlen
      have htlen : t1.length = t2.length := by omega
      have ha : a1 ≤ a2 := hle 0 (by simp)
      have ht : ∀ m (hm : m < t1.length), t1[m] ≤ t2[m]'(by omega) := fun m hm => by
        simpa using hle (m + 1) (by simp; omega)
      obtain ⟨ht_le, ht_eq⟩ := ih t2 htlen ht
      have h2a : 2 ^ a1 ≤ 2 ^ a2 := Nat.pow_le_pow_right (by decide) ha
      have h3pos : 0 < 3 ^ t1.length := Nat.pow_pos (by decide)
      have hhead : 2 ^ a1 * 3 ^ t1.length ≤ 2 ^ a2 * 3 ^ t2.length := by
        rw [htlen]
        exact Nat.mul_le_mul_right _ h2a
      simp only [sumPow2Pow3]
      constructor
      · omega
      · constructor
        · intro hsum
          have hhead_eq : 2 ^ a1 * 3 ^ t1.length = 2 ^ a2 * 3 ^ t2.length := by omega
          have htail_eq : sumPow2Pow3 t1 = sumPow2Pow3 t2 := by omega
          rw [htlen] at hhead_eq
          have h2eq : 2 ^ a1 = 2 ^ a2 := Nat.eq_of_mul_eq_mul_right (by rw [← htlen]; exact h3pos) hhead_eq
          have ha_eq : a1 = a2 := by
            apply Classical.byContradiction
            intro hne
            rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
            · have h2lt : 2 ^ a1 < 2 ^ a2 := by
                have : 2 ^ (a1 + 1) ≤ 2 ^ a2 := Nat.pow_le_pow_right (by decide) hlt
                rw [Nat.pow_succ] at this
                have hp : 0 < 2 ^ a1 := Nat.pow_pos (by decide)
                omega
              omega
            · have h2lt : 2 ^ a2 < 2 ^ a1 := by
                have : 2 ^ (a2 + 1) ≤ 2 ^ a1 := Nat.pow_le_pow_right (by decide) hgt
                rw [Nat.pow_succ] at this
                have hp : 0 < 2 ^ a2 := Nat.pow_pos (by decide)
                omega
              omega
          have ht12 : t1 = t2 := ht_eq.mp htail_eq
          rw [ha_eq, ht12]
        · intro heq
          cases heq
          rfl

private theorem oneIndicesAux_mem_ge (off : Nat) (d : List Bool) :
    ∀ x ∈ oneIndicesAux off d, off ≤ x := by
  induction d generalizing off with
  | nil => intro x hx; simp [oneIndicesAux] at hx
  | cons b rest ih =>
    cases b with
    | false =>
      intro x hx
      have := ih (off + 1) x hx
      omega
    | true =>
      intro x hx
      simp only [oneIndicesAux, List.mem_cons] at hx
      rcases hx with rfl | hmem
      · exact Nat.le_refl _
      · have := ih (off + 1) x hmem
        omega

theorem eq_of_oneIndices_eq :
    ∀ (d1 d2 : List Bool), d1.length = d2.length → oneIndices d1 = oneIndices d2 → d1 = d2 := by
  have aux : ∀ (off : Nat) (d1 d2 : List Bool),
      d1.length = d2.length → oneIndicesAux off d1 = oneIndicesAux off d2 → d1 = d2 := by
    intro off d1
    induction d1 generalizing off with
    | nil =>
      intro d2 hlen _
      cases d2 with
      | nil => rfl
      | cons _ _ => simp at hlen
    | cons b1 r1 ih =>
      intro d2 hlen hind
      cases d2 with
      | nil => simp at hlen
      | cons b2 r2 =>
        simp only [List.length_cons] at hlen
        cases b1 <;> cases b2
        · simp only [oneIndicesAux] at hind
          exact congrArg (false :: ·) (ih (off + 1) r2 (by omega) hind)
        · exfalso
          simp only [oneIndicesAux] at hind
          have hmem : off ∈ oneIndicesAux (off + 1) r1 := by
            rw [hind]
            exact List.mem_cons_self _ _
          have hge := oneIndicesAux_mem_ge (off + 1) r1 off hmem
          omega
        · exfalso
          simp only [oneIndicesAux] at hind
          have hmem : off ∈ oneIndicesAux (off + 1) r2 := by
            rw [← hind]
            exact List.mem_cons_self _ _
          have hge := oneIndicesAux_mem_ge (off + 1) r2 off hmem
          omega
        · simp only [oneIndicesAux] at hind
          have htail : oneIndicesAux (off + 1) r1 = oneIndicesAux (off + 1) r2 := List.cons.inj hind |>.2
          exact congrArg (true :: ·) (ih (off + 1) r2 (by omega) htail)
  intro d1 d2 hlen hind
  exact aux 0 d1 d2 hlen hind

private theorem oneIndices_lt_length :
    ∀ (d : List Bool) (m : Nat) (hm : m < (oneIndices d).length),
      (oneIndices d)[m] < d.length := by
  intro d
  induction d with
  | nil => intro m hm; simp [oneIndices, oneIndicesAux] at hm
  | cons b rest ih =>
    intro m hm
    cases b with
    | false =>
      have hm' : m < (oneIndices rest).length := by
        simp only [oneIndices, oneIndicesAux] at hm
        rw [oneIndicesAux_eq_map 1 rest, List.length_map] at hm
        exact hm
      have hi_eq : (oneIndices (false :: rest))[m] = (oneIndices rest)[m] + 1 := by
        simp only [oneIndices, oneIndicesAux]
        have h1 : oneIndicesAux 1 rest = (oneIndices rest).map (· + 1) := oneIndicesAux_eq_map 1 rest
        simp [h1, oneIndices]
      rw [hi_eq]; simp only [List.length_cons]; have := ih m hm'; omega
    | true =>
      cases m with
      | zero =>
        have hi0 : (oneIndices (true :: rest))[0] = 0 := by simp [oneIndices, oneIndicesAux]
        rw [hi0]; simp
      | succ m' =>
        have hm' : m' < (oneIndices rest).length := by
          simp only [oneIndices, oneIndicesAux, List.length_cons] at hm
          rw [oneIndicesAux_eq_map 1 rest, List.length_map] at hm
          omega
        have hi_eq : (oneIndices (true :: rest))[m' + 1] = (oneIndices rest)[m'] + 1 := by
          simp only [oneIndices, oneIndicesAux]
          have h1 : oneIndicesAux 1 rest = (oneIndices rest).map (· + 1) := oneIndicesAux_eq_map 1 rest
          simp [h1, oneIndices]
        rw [hi_eq]; simp only [List.length_cons]; have := ih m' hm'; omega

theorem oneIndices_take_spec :
    ∀ (d : List Bool) (m : Nat) (hm : m < (oneIndices d).length),
      let i := (oneIndices d)[m]
      i < d.length ∧ d[i]'(oneIndices_lt_length d m hm) = true ∧
        ones (d.take i) = m ∧ ones (d.take (i + 1)) = m + 1 := by
  intro d
  induction d with
  | nil =>
    intro m hm
    simp [oneIndices, oneIndicesAux] at hm
  | cons b rest ih =>
    intro m hm
    cases b with
    | false =>
      have hm' : m < (oneIndices rest).length := by
        simp only [oneIndices, oneIndicesAux] at hm
        rw [oneIndicesAux_eq_map 1 rest, List.length_map] at hm
        exact hm
      have hi_eq : (oneIndices (false :: rest))[m] = (oneIndices rest)[m] + 1 := by
        simp only [oneIndices, oneIndicesAux]
        have h1 : oneIndicesAux 1 rest = (oneIndices rest).map (· + 1) := oneIndicesAux_eq_map 1 rest
        simp [h1, oneIndices]
      obtain ⟨hlt, hget, ht0, ht1⟩ := ih m hm'
      simp only [hi_eq]
      refine ⟨by simp; omega, ?_, ?_, ?_⟩
      · simpa using hget
      · simpa [List.take_succ_cons, ones] using ht0
      · simpa [List.take_succ_cons, ones] using ht1
    | true =>
      cases m with
      | zero =>
        have hi0 : (oneIndices (true :: rest))[0] = 0 := by
          simp [oneIndices, oneIndicesAux]
        simp only [hi0]
        simp [ones]
      | succ m' =>
        have hm' : m' < (oneIndices rest).length := by
          simp only [oneIndices, oneIndicesAux, List.length_cons] at hm
          rw [oneIndicesAux_eq_map 1 rest, List.length_map] at hm
          omega
        have hi_eq : (oneIndices (true :: rest))[m' + 1] = (oneIndices rest)[m'] + 1 := by
          simp only [oneIndices, oneIndicesAux]
          have h1 : oneIndicesAux 1 rest = (oneIndices rest).map (· + 1) := oneIndicesAux_eq_map 1 rest
          simp [h1, oneIndices]
        obtain ⟨hlt, hget, ht0, ht1⟩ := ih m' hm'
        simp only [hi_eq]
        refine ⟨by simp; omega, ?_, ?_, ?_⟩
        · simpa using hget
        · simp [List.take_succ_cons, ones, ht0]
        · simp [List.take_succ_cons, ones, ht1]

theorem rotL_length (k : Nat) (d : List Bool) : (rotL k d).length = d.length := by
  unfold rotL
  split
  · next h => exact h.symm
  · next h =>
    rw [List.length_append, List.length_drop, List.length_take]
    have hlt : k % d.length < d.length := Nat.mod_lt k (Nat.pos_of_ne_zero h)
    omega

theorem ones_rotL (k : Nat) (d : List Bool) : ones (rotL k d) = ones d := by
  unfold rotL
  split
  · next h =>
    have : d = [] := List.length_eq_zero.mp h
    subst this; rfl
  · rw [ones_append, Nat.add_comm, ← ones_append, List.take_append_drop]

theorem rotL_zero (d : List Bool) : rotL 0 d = d := by
  unfold rotL
  split
  · next h => exact (List.length_eq_zero.mp h).symm
  · next h =>
    have hpos : 0 < d.length := Nat.pos_of_ne_zero h
    simp [Nat.zero_mod]

theorem rotL_mod (k : Nat) (d : List Bool) : rotL (k % d.length) d = rotL k d := by
  unfold rotL
  split
  · rfl
  · next h =>
    have hpos : 0 < d.length := Nat.pos_of_ne_zero h
    have hlt : k % d.length < d.length := Nat.mod_lt k hpos
    simp [Nat.mod_eq_of_lt hlt]

theorem rotL_getElem (k : Nat) (d : List Bool) (j : Nat) (hj : j < (rotL k d).length) :
    (rotL k d)[j] = d[(k + j) % d.length]'(Nat.mod_lt _ (by
      have hj0 : j < d.length := by rw [rotL_length] at hj; exact hj
      omega)) := by
  have hd_pos : 0 < d.length := by
    rw [rotL_length] at hj
    omega
  have hd_ne : d.length ≠ 0 := Nat.ne_of_gt hd_pos
  have hj_d : j < d.length := by rw [rotL_length] at hj; exact hj
  let m := k % d.length
  have hm_lt : m < d.length := Nat.mod_lt k hd_pos
  have hrot : rotL k d = d.drop m ++ d.take m := by
    unfold rotL; simp [hd_ne, m]
  have hdrop_len : (d.drop m).length = d.length - m := List.length_drop _ _
  have htake_len : (d.take m).length = m := by rw [List.length_take]; omega
  by_cases hjm : j < d.length - m
  · have hmod : (k + j) % d.length = m + j := by
      have hk : k = (k / d.length) * d.length + m := by
        have := Nat.div_add_mod k d.length
        rw [Nat.mul_comm] at this
        exact this.symm
      rw [hk, show (k / d.length) * d.length + m + j = (m + j) + (k / d.length) * d.length by omega]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    simp only [hrot]
    rw [List.getElem_append_left (by omega), List.getElem_drop]
    congr 1
    omega
  · have hjm' : d.length - m ≤ j := by omega
    have hmod : (k + j) % d.length = m + j - d.length := by
      have hk : k = (k / d.length) * d.length + m := by
        have := Nat.div_add_mod k d.length
        rw [Nat.mul_comm] at this
        exact this.symm
      have heq : (k / d.length) * d.length + m + j =
          (m + j - d.length) + ((k / d.length) + 1) * d.length := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hk, heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    simp only [hrot]
    rw [List.getElem_append_right (by omega), List.getElem_take]
    congr 1
    omega

theorem rotL_add (a b : Nat) (d : List Bool) : rotL a (rotL b d) = rotL (b + a) d := by
  apply List.ext_getElem
  · rw [rotL_length, rotL_length, rotL_length]
  · intro j hj1 hj2
    have hd_pos : 0 < d.length := by rw [rotL_length, rotL_length] at hj1; omega
    rw [rotL_getElem a (rotL b d) j hj1]
    simp only [rotL_length]
    rw [rotL_getElem b d ((a + j) % d.length) (by rw [rotL_length]; exact Nat.mod_lt _ hd_pos)]
    rw [rotL_getElem (b + a) d j hj2]
    congr 1
    rw [Nat.add_mod b ((a + j) % d.length), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

private theorem foldl_min_le_init (xs : List Nat) (init : Nat) :
    xs.foldl Nat.min init ≤ init := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (ih (Nat.min init x)) (Nat.min_le_left _ _)

private theorem foldl_min_le_mem (xs : List Nat) (init : Nat) :
    ∀ x ∈ xs, xs.foldl Nat.min init ≤ x := by
  induction xs generalizing init with
  | nil => intro x hx; simp at hx
  | cons a rest ih =>
    intro x hx
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Nat.le_trans (foldl_min_le_init rest (Nat.min init x)) (Nat.min_le_right _ _)
    · exact ih (Nat.min init a) x hmem

private theorem foldl_min_mem_or_init (xs : List Nat) (init : Nat) :
    xs.foldl Nat.min init = init ∨ ∃ x ∈ xs, xs.foldl Nat.min init = x := by
  induction xs generalizing init with
  | nil => left; rfl
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rcases ih (Nat.min init a) with h | ⟨x, hmem, hx⟩
    · rw [h]
      by_cases hm : init ≤ a
      · left; exact Nat.min_eq_left hm
      · right; exact ⟨a, List.mem_cons_self _ _, Nat.min_eq_right (by omega)⟩
    · right; exact ⟨x, List.mem_cons_of_mem _ hmem, hx⟩

private theorem init_le_foldl_max (xs : List Nat) (init : Nat) :
    init ≤ xs.foldl Nat.max init := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left _ _) (ih (Nat.max init x))

private theorem mem_le_foldl_max (xs : List Nat) (init : Nat) :
    ∀ x ∈ xs, x ≤ xs.foldl Nat.max init := by
  induction xs generalizing init with
  | nil => intro x hx; simp at hx
  | cons a rest ih =>
    intro x hx
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Nat.le_trans (Nat.le_max_right _ _) (init_le_foldl_max rest (Nat.max init x))
    · exact ih (Nat.max init a) x hmem

private theorem foldl_max_mem_or_init (xs : List Nat) (init : Nat) :
    xs.foldl Nat.max init = init ∨ ∃ x ∈ xs, xs.foldl Nat.max init = x := by
  induction xs generalizing init with
  | nil => left; rfl
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rcases ih (Nat.max init a) with h | ⟨x, hmem, hx⟩
    · rw [h]
      by_cases hm : init ≤ a
      · right; exact ⟨a, List.mem_cons_self _ _, Nat.max_eq_right hm⟩
      · left; exact Nat.max_eq_left (by omega)
    · right; exact ⟨x, List.mem_cons_of_mem _ hmem, hx⟩

theorem wordCMin_le (d : List Bool) (k : Nat) : wordCMin d ≤ wordC (rotL k d) := by
  unfold wordCMin rotListC
  by_cases h0 : d.length = 0
  · have hnil : d = [] := List.length_eq_zero.mp h0
    subst hnil
    simp [rotL]
  · have hpos : 0 < d.length := Nat.pos_of_ne_zero h0
    rw [← rotL_mod k d]
    apply foldl_min_le_mem
    exact List.mem_map.mpr ⟨k % d.length, List.mem_range.mpr (Nat.mod_lt k hpos), rfl⟩

theorem exists_rotL_eq_wordCMin (d : List Bool) (hd : 0 < d.length) :
    ∃ k : Nat, k < d.length ∧ wordC (rotL k d) = wordCMin d := by
  unfold wordCMin rotListC
  rcases foldl_min_mem_or_init ((List.range d.length).map fun k => wordC (rotL k d)) (wordC d) with
    h | ⟨x, hmem, hx⟩
  · refine ⟨0, hd, ?_⟩
    rw [rotL_zero, h]
  · rcases List.mem_map.mp hmem with ⟨k, hk, hxk⟩
    exact ⟨k, List.mem_range.mp hk, hxk.trans hx.symm⟩

theorem le_wordCMax (d : List Bool) (k : Nat) : wordC (rotL k d) ≤ wordCMax d := by
  unfold wordCMax rotListC
  by_cases h0 : d.length = 0
  · have hnil : d = [] := List.length_eq_zero.mp h0
    subst hnil
    simp [rotL]
  · have hpos : 0 < d.length := Nat.pos_of_ne_zero h0
    rw [← rotL_mod k d]
    apply mem_le_foldl_max
    exact List.mem_map.mpr ⟨k % d.length, List.mem_range.mpr (Nat.mod_lt k hpos), rfl⟩

theorem exists_rotL_eq_wordCMax (d : List Bool) (hd : 0 < d.length) :
    ∃ k : Nat, k < d.length ∧ wordC (rotL k d) = wordCMax d := by
  unfold wordCMax rotListC
  rcases foldl_max_mem_or_init ((List.range d.length).map fun k => wordC (rotL k d)) (wordC d) with
    h | ⟨x, hmem, hx⟩
  · refine ⟨0, hd, ?_⟩
    rw [rotL_zero, h]
  · rcases List.mem_map.mp hmem with ⟨k, hk, hxk⟩
    exact ⟨k, List.mem_range.mp hk, hxk.trans hx.symm⟩

theorem wordCMin_rotL (k : Nat) (d : List Bool) : wordCMin (rotL k d) = wordCMin d := by
  by_cases h0 : d.length = 0
  · have hnil : d = [] := List.length_eq_zero.mp h0
    subst hnil; simp [rotL]
  · have hpos : 0 < d.length := Nat.pos_of_ne_zero h0
    have hpos' : 0 < (rotL k d).length := by rw [rotL_length]; exact hpos
    apply Nat.le_antisymm
    · obtain ⟨j, _, hj⟩ := exists_rotL_eq_wordCMin d hpos
      rw [← hj]
      have hrot : rotL j d = rotL (d.length - (k % d.length) + j) (rotL k d) := by
        rw [rotL_add, ← rotL_mod (k + (d.length - k % d.length + j)) d]
        rw [← rotL_mod j d]
        congr 1
        have hlt : k % d.length < d.length := Nat.mod_lt k hpos
        have hk : k = (k / d.length) * d.length + k % d.length := by
          have := Nat.div_add_mod k d.length; rw [Nat.mul_comm] at this; exact this.symm
        have heq : k + (d.length - k % d.length + j) =
            j + (k / d.length + 1) * d.length := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [heq, Nat.add_mul_mod_self_right]
      rw [hrot]
      exact wordCMin_le (rotL k d) _
    · obtain ⟨j, _, hj⟩ := exists_rotL_eq_wordCMin (rotL k d) hpos'
      rw [← hj, rotL_add]
      exact wordCMin_le d (k + j)

theorem wordCMax_rotL (k : Nat) (d : List Bool) : wordCMax (rotL k d) = wordCMax d := by
  by_cases h0 : d.length = 0
  · have hnil : d = [] := List.length_eq_zero.mp h0
    subst hnil; simp [rotL]
  · have hpos : 0 < d.length := Nat.pos_of_ne_zero h0
    have hpos' : 0 < (rotL k d).length := by rw [rotL_length]; exact hpos
    apply Nat.le_antisymm
    · obtain ⟨j, _, hj⟩ := exists_rotL_eq_wordCMax (rotL k d) hpos'
      rw [← hj, rotL_add]
      exact le_wordCMax d (k + j)
    · obtain ⟨j, _, hj⟩ := exists_rotL_eq_wordCMax d hpos
      rw [← hj]
      have hrot : rotL j d = rotL (d.length - (k % d.length) + j) (rotL k d) := by
        rw [rotL_add, ← rotL_mod (k + (d.length - k % d.length + j)) d]
        rw [← rotL_mod j d]
        congr 1
        have hlt : k % d.length < d.length := Nat.mod_lt k hpos
        have hk : k = (k / d.length) * d.length + k % d.length := by
          have := Nat.div_add_mod k d.length; rw [Nat.mul_comm] at this; exact this.symm
        have heq : k + (d.length - k % d.length + j) =
            j + (k / d.length + 1) * d.length := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [heq, Nat.add_mul_mod_self_right]
      rw [hrot]
      exact le_wordCMax (rotL k d) _

/-! ### 1.3 `dStar` & `dChrLo` Prefix Sums, Periodicity, and Orbit Equivalence (`R4`) -/

theorem dStar_length (N r : Nat) : (dStar N r).length = N := by
  simp [dStar]

theorem dChrLo_length (N r : Nat) : (dChrLo N r).length = N := by
  simp [dChrLo]

private theorem list_take_range_s19 (t N : Nat) (ht : t ≤ N) :
    (List.range N).take t = List.range t := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_range]; omega
  · intro j hj1 hj2
    rw [List.getElem_take, List.getElem_range, List.getElem_range]

private theorem ones_map_range_succ (n : Nat) (f : Nat → Bool) :
    ones ((List.range (n + 1)).map f) = ones ((List.range n).map f) + (if f n then 1 else 0) := by
  rw [List.range_succ, List.map_append, ones_append]
  cases hfn : f n <;> simp [ones, hfn]

private theorem nat_div_le_div_right {a b c : Nat} (h : a ≤ b) : a / c ≤ b / c := by
  by_cases hc : c = 0
  · subst hc; simp
  · exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hc)).mpr
      (Nat.le_trans (by rw [Nat.mul_comm]; exact Nat.mul_div_le a c) h)

private theorem ceil_step_le_succ (a r N : Nat) (hr : r ≤ N) (hN : 1 ≤ N) :
    (a + N - 1) / N ≤ (a + r + N - 1) / N ∧
      (a + r + N - 1) / N ≤ (a + N - 1) / N + 1 := by
  constructor
  · exact nat_div_le_div_right (by omega)
  · have hadd : a + N + N - 1 = (a + N - 1) + 1 * N := by omega
    calc (a + r + N - 1) / N ≤ (a + N + N - 1) / N := nat_div_le_div_right (by omega)
      _ = (a + N - 1) / N + 1 := by rw [hadd, Nat.add_mul_div_right _ _ hN]

private theorem floor_step_le_succ (a r N : Nat) (hr : r ≤ N) (hN : 1 ≤ N) :
    a / N ≤ (a + r) / N ∧ (a + r) / N ≤ a / N + 1 := by
  constructor
  · exact nat_div_le_div_right (by omega)
  · calc (a + r) / N ≤ (a + 1 * N) / N := nat_div_le_div_right (by omega)
      _ = a / N + 1 := Nat.add_mul_div_right _ _ hN

theorem dStar_ones_take (N r t : Nat) (hN : 1 ≤ N) (hr : r ≤ N) (ht : t ≤ N) :
    ones ((dStar N r).take t) = (t * r + N - 1) / N := by
  unfold dStar
  rw [← List.map_take, list_take_range_s19 t N ht]
  induction t with
  | zero =>
    simp only [List.range_zero, List.map_nil, ones, Nat.zero_mul, Nat.zero_add]
    exact (Nat.div_eq_of_lt (by omega : N - 1 < N)).symm
  | succ t ih =>
    rw [ones_map_range_succ, ih (by omega)]
    have hstep := ceil_step_le_succ (t * r) r N hr hN
    have hmul : (t + 1) * r = t * r + r := by rw [Nat.add_mul, Nat.one_mul]
    rw [hmul]
    by_cases hlt : (t * r + N - 1) / N < (t * r + r + N - 1) / N
    · simp [hlt]; omega
    · simp [hlt]; omega

theorem dChrLo_ones_take (N r t : Nat) (hN : 1 ≤ N) (hr : r ≤ N) (ht : t ≤ N) :
    ones ((dChrLo N r).take t) = t * r / N := by
  unfold dChrLo
  rw [← List.map_take, list_take_range_s19 t N ht]
  induction t with
  | zero => simp [ones]
  | succ t ih =>
    rw [ones_map_range_succ, ih (by omega)]
    have hstep := floor_step_le_succ (t * r) r N hr hN
    have hmul : (t + 1) * r = t * r + r := by rw [Nat.add_mul, Nat.one_mul]
    rw [hmul]
    by_cases hlt : t * r / N < (t * r + r) / N
    · simp [hlt]; omega
    · simp [hlt]; omega

private theorem take_eq_self_of_len_s19 {α : Type} {l : List α} {n : Nat} (h : l.length = n) :
    l.take n = l := by
  subst h; exact List.take_length l

theorem dStar_ones (N r : Nat) (hN : 1 ≤ N) (hr : r ≤ N) :
    ones (dStar N r) = r := by
  have h := dStar_ones_take N r N hN hr (Nat.le_refl N)
  rw [take_eq_self_of_len_s19 (dStar_length N r)] at h
  rw [h]
  have h1 : N * r + N - 1 = (N - 1) + r * N := by rw [Nat.mul_comm]; omega
  rw [h1, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt (by omega : N - 1 < N), Nat.zero_add]

theorem dChrLo_ones (N r : Nat) (hN : 1 ≤ N) (hr : r ≤ N) :
    ones (dChrLo N r) = r := by
  have h := dChrLo_ones_take N r N hN hr (Nat.le_refl N)
  rw [take_eq_self_of_len_s19 (dChrLo_length N r)] at h
  rw [h, Nat.mul_div_right r hN]

private theorem repeatWord_length (g : Nat) (w : List Bool) :
    (repeatWord g w).length = g * w.length := by
  induction g with
  | zero => simp [repeatWord]
  | succ g ih =>
    simp [repeatWord, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem repeatWord_getElem (g : Nat) (w : List Bool) (hw : 0 < w.length)
    (j : Nat) (hj : j < (repeatWord g w).length) :
    (repeatWord g w)[j] = w[j % w.length]'(Nat.mod_lt j hw) := by
  induction g generalizing j with
  | zero => simp [repeatWord] at hj
  | succ g ih =>
    simp only [repeatWord]
    by_cases hjw : j < w.length
    · rw [List.getElem_append_left hjw]
      congr 1
      exact (Nat.mod_eq_of_lt hjw).symm
    · have hjge : w.length ≤ j := by omega
      rw [List.getElem_append_right hjge]
      have hj' : j - w.length < (repeatWord g w).length := by
        simp only [repeatWord, List.length_append] at hj
        omega
      rw [ih (j - w.length) hj']
      congr 1
      have hmod : j = (j - w.length) + 1 * w.length := by omega
      conv => rhs; rw [hmod, Nat.add_mul_mod_self_right]

theorem dStar_periodic (N r : Nat) (hr : 1 ≤ r) (hrN : r < N) :
    let g := Nat.gcd N r
    let N' := N / g
    let r' := r / g
    rotL N' (dStar N r) = dStar N r ∧ dStar N r = repeatWord g (dStar N' r') := by
  intro g N' r'
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right N (by omega)
  have hNg : N = g * N' := by
    have := Nat.mul_div_cancel' (Nat.gcd_dvd_left N r)
    exact this.symm
  have hrg : r = g * r' := by
    have := Nat.mul_div_cancel' (Nat.gcd_dvd_right N r)
    exact this.symm
  have hN'_pos : 0 < N' := by
    rcases Nat.eq_zero_or_pos N' with h0 | hp
    · rw [h0, Nat.mul_zero] at hNg; omega
    · exact hp
  have hr'_pos : 0 < r' := by
    rcases Nat.eq_zero_or_pos r' with h0 | hp
    · rw [h0, Nat.mul_zero] at hrg; omega
    · exact hp
  have hbit_eq : ∀ a : Nat,
      decide (((a * r + N - 1) / N) < (((a + 1) * r + N - 1) / N)) =
        decide ((((a % N') * r' + N' - 1) / N') < (((a % N' + 1) * r' + N' - 1) / N')) := by
    intro a
    have ha : a = (a / N') * N' + a % N' := by
      have := Nat.div_add_mod a N'; rw [Nat.mul_comm] at this; exact this.symm
    have hmul1 : a * r + N - 1 = (a / N') * r' * N + g * ((a % N') * r' + N') - 1 := by
      have h1 : a * r + N = (a / N') * r' * N + g * ((a % N') * r' + N') := by
        calc a * r + N = ((a / N') * N' + a % N') * (g * r') + g * N' := by rw [← ha, ← hrg, ← hNg]
          _ = (a / N') * r' * (g * N') + g * ((a % N') * r' + N') := by
              rw [Nat.add_mul, Nat.mul_add]
              have : (a / N') * N' * (g * r') = (a / N') * r' * (g * N') := by ac_rfl
              have : a % N' * (g * r') = g * (a % N' * r') := by ac_rfl
              omega
          _ = (a / N') * r' * N + g * ((a % N') * r' + N') := by rw [← hNg]
      omega
    have hmul2 : (a + 1) * r + N - 1 = (a / N') * r' * N + g * ((a % N' + 1) * r' + N') - 1 := by
      have h1 : (a + 1) * r + N = (a / N') * r' * N + g * ((a % N' + 1) * r' + N') := by
        calc (a + 1) * r + N = ((a / N') * N' + (a % N' + 1)) * (g * r') + g * N' := by
              rw [show (a / N') * N' + (a % N' + 1) = a + 1 by omega, ← hrg, ← hNg]
          _ = (a / N') * r' * (g * N') + g * ((a % N' + 1) * r' + N') := by
              rw [Nat.add_mul, Nat.mul_add]
              have : (a / N') * N' * (g * r') = (a / N') * r' * (g * N') := by ac_rfl
              have : (a % N' + 1) * (g * r') = g * ((a % N' + 1) * r') := by ac_rfl
              omega
          _ = (a / N') * r' * N + g * ((a % N' + 1) * r' + N') := by rw [← hNg]
      omega
    have hdiv_g : ∀ x : Nat, 1 ≤ x → (g * x - 1) / (g * N') = (x - 1) / N' := by
      intro x hx
      have hgx : g ≤ g * x := Nat.le_mul_of_pos_right g hx
      have h1 : g * x - 1 = g * (x - 1) + (g - 1) := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]; omega
      have h2 : (x - 1) = ((x - 1) / N') * N' + (x - 1) % N' := by
        have := Nat.div_add_mod (x - 1) N'; rw [Nat.mul_comm] at this; exact this.symm
      have h3 : g * (x - 1) + (g - 1) = ((x - 1) / N') * (g * N') + (g * ((x - 1) % N') + (g - 1)) := by
        conv => lhs; rw [h2, Nat.mul_add]
        have : g * (((x - 1) / N') * N') = ((x - 1) / N') * (g * N') := by ac_rfl
        rw [this, Nat.add_assoc]
      have hrem_lt : g * ((x - 1) % N') + (g - 1) < g * N' := by
        have hm := Nat.mod_lt (x - 1) hN'_pos
        have hle : g * ((x - 1) % N') + g ≤ g * N' := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left g hm
        omega
      rw [h1, h3, Nat.add_comm (((x - 1) / N') * (g * N')) _, Nat.add_mul_div_right _ _ (Nat.mul_pos hg_pos hN'_pos)]
      rw [Nat.div_eq_of_lt hrem_lt, Nat.zero_add]
    have hx1 : 1 ≤ (a % N') * r' + N' := by omega
    have hx2 : 1 ≤ (a % N' + 1) * r' + N' := by omega
    have hs1 : ((a / N') * r' * N + g * ((a % N') * r' + N') - 1) / N =
        (a / N') * r' + ((a % N') * r' + N' - 1) / N' := by
      have hge : 1 ≤ g * ((a % N') * r' + N') := Nat.mul_pos hg_pos hx1
      have heq : (a / N') * r' * N + g * ((a % N') * r' + N') - 1 =
          (g * ((a % N') * r' + N') - 1) + (a / N') * r' * N := by omega
      rw [heq, Nat.add_mul_div_right _ _ (by omega : 0 < N), hNg, hdiv_g _ hx1]
      omega
    have hs2 : ((a / N') * r' * N + g * ((a % N' + 1) * r' + N') - 1) / N =
        (a / N') * r' + ((a % N' + 1) * r' + N' - 1) / N' := by
      have hge : 1 ≤ g * ((a % N' + 1) * r' + N') := Nat.mul_pos hg_pos hx2
      have heq : (a / N') * r' * N + g * ((a % N' + 1) * r' + N') - 1 =
          (g * ((a % N' + 1) * r' + N') - 1) + (a / N') * r' * N := by omega
      rw [heq, Nat.add_mul_div_right _ _ (by omega : 0 < N), hNg, hdiv_g _ hx2]
      omega
    rw [hmul1, hs1, hmul2, hs2]
    simp only [Nat.add_lt_add_iff_left]
  have hrep : dStar N r = repeatWord g (dStar N' r') := by
    apply List.ext_getElem
    · rw [dStar_length, repeatWord_length, dStar_length, ← hNg]
    · intro j hj1 hj2
      have hjN : j < N := by rw [dStar_length] at hj1; exact hj1
      have hdl' : (dStar N' r').length = N' := dStar_length N' r'
      rw [repeatWord_getElem g (dStar N' r') (by rw [hdl']; exact hN'_pos) j hj2]
      simp only [hdl']
      simp only [dStar, List.getElem_map, List.getElem_range]
      exact hbit_eq j
  refine ⟨?_, hrep⟩
  apply List.ext_getElem
  · rw [rotL_length]
  · intro j hj1 hj2
    have hjN : j < N := by rw [dStar_length] at hj2; exact hj2
    rw [rotL_getElem N' (dStar N r) j hj1]
    simp only [dStar_length]
    simp only [dStar, List.getElem_map, List.getElem_range]
    rw [hbit_eq ((N' + j) % N), hbit_eq j]
    have hmod_eq : ((N' + j) % N) % N' = j % N' := by
      rw [hNg, Nat.mod_mod_of_dvd _ ⟨g, Nat.mul_comm _ _⟩, Nat.add_mod_left]
    rw [hmod_eq]

private theorem gcd_bezout_s19 :
    ∀ b a : Nat, ∃ x y : Int, (a : Int) * x + (b : Int) * y = (Nat.gcd a b : Int)
  | 0, a => ⟨1, 0, by simp [Nat.gcd_zero_right]⟩
  | b + 1, a => by
    have hlt : a % (b + 1) < b + 1 := Nat.mod_lt a (Nat.succ_pos b)
    obtain ⟨x', y', hxy⟩ := gcd_bezout_s19 (a % (b + 1)) (b + 1)
    have hgcd : Nat.gcd a (b + 1) = Nat.gcd (b + 1) (a % (b + 1)) :=
      (Nat.gcd_comm a (b + 1)).trans ((Nat.gcd_rec (b + 1) a).trans (Nat.gcd_comm _ _))
    refine ⟨y', x' - ((a / (b + 1) : Nat) : Int) * y', ?_⟩
    have hdiv := Nat.div_add_mod a (b + 1)
    rw [hgcd, ← hxy]
    have h1 : (a : Int) * y' + ((b + 1 : Nat) : Int) * (x' - ((a / (b + 1) : Nat) : Int) * y') =
        ((b + 1 : Nat) : Int) * x' + ((a : Int) - ((b + 1 : Nat) : Int) * ((a / (b + 1) : Nat) : Int)) * y' := by
      rw [Int.mul_sub, Int.sub_mul, Int.mul_comm (a : Int) y',
          Int.mul_comm ((b + 1 : Nat) : Int) x', Int.mul_assoc]
      omega
    rw [h1]
    have hrem : (a : Int) - ((b + 1 : Nat) : Int) * ((a / (b + 1) : Nat) : Int) = ((a % (b + 1) : Nat) : Int) := by
      omega
    rw [hrem]
termination_by b _ => b

private theorem mod_mul_inv_exists (N' r' : Nat) (hN' : 2 ≤ N') (hcop : Nat.gcd N' r' = 1) :
    ∃ k : Nat, k < N' ∧ (k * r') % N' = 1 := by
  obtain ⟨x, y, hxy⟩ := gcd_bezout_s19 r' N'
  rw [hcop] at hxy
  let kInt := (y % (N' : Int) + (N' : Int)) % (N' : Int)
  have hk_ge : 0 ≤ kInt := Int.emod_nonneg _ (by omega)
  have hk_lt : kInt < (N' : Int) := Int.emod_lt_of_pos _ (by omega)
  refine ⟨kInt.natAbs, by omega, ?_⟩
  have hmod_int : ((kInt.natAbs * r' : Nat) : Int) % (N' : Int) = 1 := by
    have hk_val : (kInt.natAbs : Int) = kInt := Int.natAbs_of_nonneg hk_ge
    rw [Int.natCast_mul, hk_val]
    have hkm : kInt % (N' : Int) = y % (N' : Int) := by
      dsimp only [kInt]
      have hemm : ∀ z : Int, (z % (N' : Int)) % (N' : Int) = z % (N' : Int) :=
        fun z => Int.emod_emod_of_dvd z (Int.dvd_refl _)
      rw [hemm, Int.add_emod, Int.emod_self, Int.add_zero, hemm, hemm]
    have hmul : kInt * (r' : Int) % (N' : Int) = (y * (r' : Int)) % (N' : Int) := by
      rw [Int.mul_emod, hkm, ← Int.mul_emod]
    rw [hmul]
    have hyr : y * (r' : Int) = 1 - (N' : Int) * x := by
      rw [Int.mul_comm y (r' : Int)]; omega
    rw [hyr, Int.sub_emod, Int.mul_emod_right, Int.sub_zero,
        Int.emod_emod_of_dvd _ (Int.dvd_refl _), Int.emod_eq_of_lt (by omega) (by omega)]
  omega

private theorem gcd_div_coprime (N r : Nat) (hr : 1 ≤ r) (_hrN : r < N) :
    Nat.gcd (N / Nat.gcd N r) (r / Nat.gcd N r) = 1 := by
  let g := Nat.gcd N r
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right N (by omega)
  have hNg : N = g * (N / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left N r)).symm
  have hrg : r = g * (r / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right N r)).symm
  let h := Nat.gcd (N / g) (r / g)
  have hh_pos : 0 < h := Nat.gcd_pos_of_pos_right _ (by
    rcases Nat.eq_zero_or_pos (r / g) with h0 | hp
    · rw [h0, Nat.mul_zero] at hrg; omega
    · exact hp)
  have hdN : g * h ∣ N := by
    rcases Nat.gcd_dvd_left (N / g) (r / g) with ⟨q, hq⟩
    exact ⟨q, by rw [hNg, hq, Nat.mul_assoc]⟩
  have hdr : g * h ∣ r := by
    rcases Nat.gcd_dvd_right (N / g) (r / g) with ⟨q, hq⟩
    exact ⟨q, by rw [hrg, hq, Nat.mul_assoc]⟩
  have hdg : g * h ∣ g := Nat.dvd_gcd hdN hdr
  rcases hdg with ⟨q, hq⟩
  have hq1 : h * q = 1 := by
    have : g * 1 = g * (h * q) := by rw [Nat.mul_one, ← Nat.mul_assoc]; exact hq
    exact (Nat.eq_of_mul_eq_mul_left hg_pos this).symm
  rcases Nat.eq_zero_or_pos q with h0 | hp
  · rw [h0, Nat.mul_zero] at hq1; omega
  · have hle1 : h ≤ 1 := by
      rw [← hq1]
      exact Nat.le_mul_of_pos_right h hp
    exact Nat.le_antisymm hle1 hh_pos

theorem dStar_rotL_eq_dChrLo (N r : Nat) (hr : 1 ≤ r) (hrN : r < N) :
    ∃ k : Nat, k < N / Nat.gcd N r ∧ rotL k (dStar N r) = dChrLo N r := by
  let g := Nat.gcd N r
  let N' := N / g
  let r' := r / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right N (by omega)
  have hNg : N = g * N' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left N r)).symm
  have hrg : r = g * r' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right N r)).symm
  have hlt' : r' < N' := by
    apply Classical.byContradiction
    intro hge
    have : N' ≤ r' := by omega
    have : g * N' ≤ g * r' := Nat.mul_le_mul_left g this
    omega
  have hr'_pos : 1 ≤ r' := by
    rcases Nat.eq_zero_or_pos r' with h0 | hp
    · rw [h0, Nat.mul_zero] at hrg; omega
    · exact hp
  have hN'_ge2 : 2 ≤ N' := by omega
  have hcop : Nat.gcd N' r' = 1 := gcd_div_coprime N r hr hrN
  obtain ⟨k, hk_lt, hk_inv⟩ := mod_mul_inv_exists N' r' hN'_ge2 hcop
  refine ⟨k, hk_lt, ?_⟩
  let q := k * r' / N'
  have hkr : k * r' = q * N' + 1 := by
    have := Nat.div_add_mod (k * r') N'
    rw [hk_inv, Nat.mul_comm] at this
    exact this.symm
  have hper := (dStar_periodic N r hr hrN).1
  have hd_eq : dStar N r = repeatWord g (dStar N' r') := (dStar_periodic N r hr hrN).2
  apply List.ext_getElem
  · rw [rotL_length, dStar_length, dChrLo_length]
  · intro j hj1 hj2
    have hjN : j < N := by rw [dChrLo_length] at hj2; exact hj2
    have hrep_j : (rotL k (dStar N r))[j] =
        decide ((((k + j) * r' + N' - 1) / N') < (((k + j + 1) * r' + N' - 1) / N')) := by
      rw [rotL_getElem k (dStar N r) j hj1]
      simp only [dStar_length]
      simp only [hd_eq]
      rw [repeatWord_getElem g (dStar N' r') (by rw [dStar_length]; omega) ((k + j) % N) (by
        rw [repeatWord_length, dStar_length, ← hNg]; exact Nat.mod_lt _ (by omega))]
      simp only [dStar_length]
      simp only [dStar, List.getElem_map, List.getElem_range]
      have hmod_mod : ((k + j) % N) % N' = (k + j) % N' :=
        Nat.mod_mod_of_dvd _ (by rw [hNg]; exact ⟨g, Nat.mul_comm _ _⟩)
      rw [hmod_mod]
      -- Now use N'-periodicity of ceil difference
      have hper_bit : ∀ a : Nat,
          decide ((((a % N') * r' + N' - 1) / N') < (((a % N' + 1) * r' + N' - 1) / N')) =
            decide (((a * r' + N' - 1) / N') < (((a + 1) * r' + N' - 1) / N')) := by
        intro a
        have ha : a = (a / N') * N' + a % N' := by
          have := Nat.div_add_mod a N'; rw [Nat.mul_comm] at this; exact this.symm
        have h1 : a * r' + N' - 1 = ((a % N') * r' + N' - 1) + ((a / N') * r') * N' := by
          conv => lhs; rw [ha]
          rw [Nat.add_mul]
          have : (a / N') * N' * r' = (a / N') * r' * N' := by ac_rfl
          omega
        have h2 : (a + 1) * r' + N' - 1 = ((a % N' + 1) * r' + N' - 1) + ((a / N') * r') * N' := by
          conv => lhs; rw [ha]
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
          have hm_rhs : (a % N' + 1) * r' = a % N' * r' + r' := by rw [Nat.add_mul, Nat.one_mul]
          have : (a / N') * N' * r' = (a / N') * r' * N' := by ac_rfl
          rw [hm_rhs]
          omega
        rw [h1, h2, Nat.add_mul_div_right _ _ (by omega : 0 < N'),
            Nat.add_mul_div_right _ _ (by omega : 0 < N')]
        simp only [Nat.add_lt_add_iff_right]
      exact hper_bit (k + j)
    rw [hrep_j]
    have hid_ceil : ∀ t : Nat, ((k + t) * r' + N' - 1) / N' = q + 1 + t * r' / N' := by
      intro t
      have h1 : (k + t) * r' + N' - 1 = (q + 1) * N' + t * r' := by
        rw [Nat.add_mul, hkr, Nat.add_mul, Nat.one_mul]; omega
      rw [h1, Nat.add_comm ((q + 1) * N') (t * r'), Nat.add_mul_div_right _ _ (by omega : 0 < N')]
      omega
    have hid_chr : (dChrLo N r)[j] = decide ((j * r' / N') < ((j + 1) * r' / N')) := by
      simp only [dChrLo, List.getElem_map, List.getElem_range]
      have hdiv_g : ∀ x : Nat, (g * x) / (g * N') = x / N' := fun x =>
        Nat.mul_div_mul_left x N' hg_pos
      rw [hNg, hrg]
      have hl : j * (g * r') = g * (j * r') := by ac_rfl
      have hr1 : (j + 1) * (g * r') = g * ((j + 1) * r') := by ac_rfl
      rw [hl, hr1, hdiv_g, hdiv_g]
    rw [hid_ceil j, show k + j + 1 = k + (j + 1) by omega, hid_ceil (j + 1), hid_chr]
    simp only [Nat.add_lt_add_iff_left]

/-! ## Section 2: Unique Global Extremality of `dStar` & `dChrLo` (`S19-R5-Extremality`, Tier 1, `(a)`) -/

private theorem ceil_le_iff_nat (a m N : Nat) (hN : 1 ≤ N) :
    (a + N - 1) / N ≤ m ↔ a ≤ m * N := by
  constructor
  · intro h
    have hdiv := Nat.div_add_mod (a + N - 1) N
    have hmod := Nat.mod_lt (a + N - 1) hN
    have hmul : N * ((a + N - 1) / N) ≤ N * m := Nat.mul_le_mul_left N h
    rw [Nat.mul_comm N m] at hmul
    omega
  · intro h
    have h1 : a + N - 1 < (m + 1) * N := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hlt := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)
    omega

private theorem floor_lt_iff_nat (a m N : Nat) (hN : 1 ≤ N) :
    a / N < m ↔ a < m * N := by
  constructor
  · intro h
    have hdiv := Nat.div_add_mod a N
    have hmod := Nat.mod_lt a hN
    have h1 : (a / N) + 1 ≤ m := h
    have hmul : N * ((a / N) + 1) ≤ N * m := Nat.mul_le_mul_left N h1
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm N m] at hmul
    omega
  · intro h
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)

private theorem ceil_subadd_nat (k t r N : Nat) (hN : 1 ≤ N) :
    ((k + t) * r + N - 1) / N ≤ (k * r + N - 1) / N + (t * r + N - 1) / N := by
  apply (ceil_le_iff_nat ((k + t) * r) ((k * r + N - 1) / N + (t * r + N - 1) / N) N hN).mpr
  have hk : k * r ≤ ((k * r + N - 1) / N) * N :=
    (ceil_le_iff_nat (k * r) _ N hN).mp (Nat.le_refl _)
  have ht : t * r ≤ ((t * r + N - 1) / N) * N :=
    (ceil_le_iff_nat (t * r) _ N hN).mp (Nat.le_refl _)
  rw [Nat.add_mul, Nat.add_mul]
  omega

private theorem floor_superadd_nat (k t r N : Nat) (hN : 1 ≤ N) :
    k * r / N + t * r / N ≤ (k + t) * r / N := by
  have hk := Nat.div_add_mod (k * r) N
  have ht := Nat.div_add_mod (t * r) N
  have hle : (k * r / N + t * r / N) * N ≤ (k + t) * r := by
    rw [Nat.add_mul, Nat.mul_comm (k * r / N) N, Nat.mul_comm (t * r / N) N, Nat.add_mul k t r]
    omega
  exact (Nat.le_div_iff_mul_le hN).mpr hle

private theorem ones_rotL_take_le_ceil (N r k t : Nat) (hN : 1 ≤ N) (hr : r ≤ N) (ht : t ≤ N) :
    ones ((rotL k (dStar N r)).take t) ≤ (t * r + N - 1) / N := by
  let m := k % N
  have hm_lt : m < N := Nat.mod_lt k hN
  have hrot : rotL k (dStar N r) = (dStar N r).drop m ++ (dStar N r).take m := by
    unfold rotL; simp [dStar_length, Nat.ne_of_gt hN, m]
  have hdrop_len : ((dStar N r).drop m).length = N - m := by
    rw [List.length_drop, dStar_length]
  by_cases htm : t ≤ N - m
  · have htake_eq : (rotL k (dStar N r)).take t = ((dStar N r).drop m).take t := by
      rw [hrot, List.take_append_of_le_length (by omega)]
    have hsplit : ones ((dStar N r).take (m + t)) =
        ones ((dStar N r).take m) + ones (((dStar N r).drop m).take t) := by
      have htake_sum : (dStar N r).take (m + t) =
          (dStar N r).take m ++ ((dStar N r).drop m).take t := by
        apply List.ext_getElem
        · simp [List.length_take, List.length_drop, dStar_length]; omega
        · intro j hj1 hj2
          rw [List.getElem_take]
          by_cases hjm : j < m
          · rw [List.getElem_append_left (by simp [List.length_take, dStar_length]; omega), List.getElem_take]
          · rw [List.getElem_append_right (by simp [List.length_take, dStar_length]; omega)]
            simp only [List.length_take, dStar_length]
            rw [List.getElem_take, List.getElem_drop]
            congr 1; simp [Nat.min_eq_left (by omega : m ≤ N)]; omega
      rw [htake_sum, ones_append]
    rw [htake_eq]
    have h1 := dStar_ones_take N r (m + t) hN hr (by omega)
    have h2 := dStar_ones_take N r m hN hr (by omega)
    have h3 := ceil_subadd_nat m t r N hN
    omega
  · have hmt : N - m ≤ t := by omega
    have htake_eq : (rotL k (dStar N r)).take t =
        (dStar N r).drop m ++ ((dStar N r).take m).take (t - (N - m)) := by
      have ht_len : t = ((dStar N r).drop m).length + (t - (N - m)) := by omega
      rw [hrot]
      conv => lhs; arg 1; rw [ht_len]
      rw [List.take_append]
    rw [htake_eq, ones_append, List.take_take, Nat.min_eq_left (by omega)]
    have hfull := dStar_ones N r hN hr
    have hsp : dStar N r = (dStar N r).take m ++ (dStar N r).drop m := (List.take_append_drop m _).symm
    have ho : ones ((dStar N r).take m) + ones ((dStar N r).drop m) = r := by
      rw [← ones_append, ← hsp, hfull]
    have h1 := dStar_ones_take N r m hN hr (by omega)
    have h2 := dStar_ones_take N r (t - (N - m)) hN hr (by omega)
    have hsub := ceil_subadd_nat m t r N hN
    have hdiv_r : ((m + t) * r + N - 1) / N = ((t - (N - m)) * r + N - 1) / N + r := by
      have heq : (m + t) * r + N - 1 = ((t - (N - m)) * r + N - 1) + r * N := by
        have hmt_eq : m + t = (t - (N - m)) + N := by omega
        rw [hmt_eq, Nat.add_mul, Nat.mul_comm N r]; omega
      rw [heq, Nat.add_mul_div_right _ _ hN]
    omega

private theorem floor_le_ones_rotL_take (N r k t : Nat) (hN : 1 ≤ N) (hr : r ≤ N) (ht : t ≤ N) :
    t * r / N ≤ ones ((rotL k (dChrLo N r)).take t) := by
  let m := k % N
  have hm_lt : m < N := Nat.mod_lt k hN
  have hrot : rotL k (dChrLo N r) = (dChrLo N r).drop m ++ (dChrLo N r).take m := by
    unfold rotL; simp [dChrLo_length, Nat.ne_of_gt hN, m]
  have hdrop_len : ((dChrLo N r).drop m).length = N - m := by
    rw [List.length_drop, dChrLo_length]
  by_cases htm : t ≤ N - m
  · have htake_eq : (rotL k (dChrLo N r)).take t = ((dChrLo N r).drop m).take t := by
      rw [hrot, List.take_append_of_le_length (by omega)]
    have hsplit : ones ((dChrLo N r).take (m + t)) =
        ones ((dChrLo N r).take m) + ones (((dChrLo N r).drop m).take t) := by
      have htake_sum : (dChrLo N r).take (m + t) =
          (dChrLo N r).take m ++ ((dChrLo N r).drop m).take t := by
        apply List.ext_getElem
        · simp [List.length_take, List.length_drop, dChrLo_length]; omega
        · intro j hj1 hj2
          rw [List.getElem_take]
          by_cases hjm : j < m
          · rw [List.getElem_append_left (by simp [List.length_take, dChrLo_length]; omega), List.getElem_take]
          · rw [List.getElem_append_right (by simp [List.length_take, dChrLo_length]; omega)]
            simp only [List.length_take, dChrLo_length]
            rw [List.getElem_take, List.getElem_drop]
            congr 1; simp [Nat.min_eq_left (by omega : m ≤ N)]; omega
      rw [htake_sum, ones_append]
    rw [htake_eq]
    have h1 := dChrLo_ones_take N r (m + t) hN hr (by omega)
    have h2 := dChrLo_ones_take N r m hN hr (by omega)
    have h3 := floor_superadd_nat m t r N hN
    omega
  · have hmt : N - m ≤ t := by omega
    have htake_eq : (rotL k (dChrLo N r)).take t =
        (dChrLo N r).drop m ++ ((dChrLo N r).take m).take (t - (N - m)) := by
      have ht_len : t = ((dChrLo N r).drop m).length + (t - (N - m)) := by omega
      rw [hrot]
      conv => lhs; arg 1; rw [ht_len]
      rw [List.take_append]
    rw [htake_eq, ones_append, List.take_take, Nat.min_eq_left (by omega)]
    have hdrop_ones : ones ((dChrLo N r).drop m) = r - ones ((dChrLo N r).take m) := by
      have hfull := dChrLo_ones N r hN hr
      have hsp : dChrLo N r = (dChrLo N r).take m ++ (dChrLo N r).drop m := (List.take_append_drop m _).symm
      rw [hsp, ones_append] at hfull
      omega
    have h1 := dChrLo_ones_take N r m hN hr (by omega)
    have h2 := dChrLo_ones_take N r (t - (N - m)) hN hr (by omega)
    have hsub := floor_superadd_nat m t r N hN
    have hdiv_r : (m + t) * r / N = (t - (N - m)) * r / N + r := by
      have heq : (m + t) * r = (t - (N - m)) * r + r * N := by
        have : m + t = (t - (N - m)) + N := by omega
        rw [this, Nat.add_mul, Nat.mul_comm N r]
      rw [heq, Nat.add_mul_div_right _ _ hN]
    omega

theorem dStar_oneIndices_eq (N r m : Nat) (hr : 1 ≤ r) (hrN : r ≤ N) (hm : m < r) :
    (oneIndices (dStar N r))[m]'(by rw [oneIndices_length, dStar_ones N r (by omega) hrN]; exact hm) =
      m * N / r := by
  have hN : 1 ≤ N := by omega
  have hm_len : m < (oneIndices (dStar N r)).length := by
    rw [oneIndices_length, dStar_ones N r hN hrN]; exact hm
  obtain ⟨hlt, _, ht0, ht1⟩ := oneIndices_take_spec (dStar N r) m hm_len
  let i := (oneIndices (dStar N r))[m]
  have hiN : i < N := by rw [dStar_length] at hlt; exact hlt
  have hc0 := dStar_ones_take N r i hN hrN (by omega)
  have hc1 := dStar_ones_take N r (i + 1) hN hrN (by omega)
  change ones ((dStar N r).take i) = m at ht0
  change ones ((dStar N r).take (i + 1)) = m + 1 at ht1
  have hle1 : i * r ≤ m * N := (ceil_le_iff_nat (i * r) m N hN).mp (by omega)
  have hlt2 : m * N < (i + 1) * r := by
    apply Classical.byContradiction
    intro hge
    have hceil := (ceil_le_iff_nat ((i + 1) * r) m N hN).mpr (by omega)
    omega
  have hdiv := Nat.div_add_mod (m * N) r
  have hmod := Nat.mod_lt (m * N) hr
  have : m * N / r = i := by
    apply Classical.byContradiction
    intro hne
    rcases Nat.lt_or_gt_of_ne hne with h1 | h2
    · have hmul : (m * N / r + 1) * r ≤ i * r := Nat.mul_le_mul_right r h1
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (m * N / r) r] at hmul
      omega
    · have hmul : (i + 1) * r ≤ (m * N / r) * r := Nat.mul_le_mul_right r h2
      rw [Nat.mul_comm (m * N / r) r] at hmul
      omega
  exact this.symm

theorem dChrLo_oneIndices_eq (N r m : Nat) (hr : 1 ≤ r) (hrN : r ≤ N) (hm : m < r) :
    (oneIndices (dChrLo N r))[m]'(by rw [oneIndices_length, dChrLo_ones N r (by omega) hrN]; exact hm) =
      ((m + 1) * N + r - 1) / r - 1 := by
  have hN : 1 ≤ N := by omega
  have hm_len : m < (oneIndices (dChrLo N r)).length := by
    rw [oneIndices_length, dChrLo_ones N r hN hrN]; exact hm
  obtain ⟨hlt, _, ht0, ht1⟩ := oneIndices_take_spec (dChrLo N r) m hm_len
  let i := (oneIndices (dChrLo N r))[m]
  have hiN : i < N := by rw [dChrLo_length] at hlt; exact hlt
  have hc0 := dChrLo_ones_take N r i hN hrN (by omega)
  have hc1 := dChrLo_ones_take N r (i + 1) hN hrN (by omega)
  change ones ((dChrLo N r).take i) = m at ht0
  change ones ((dChrLo N r).take (i + 1)) = m + 1 at ht1
  have hlt1 : i * r < (m + 1) * N := (floor_lt_iff_nat (i * r) (m + 1) N hN).mp (by omega)
  have hle2 : (m + 1) * N ≤ (i + 1) * r := (Nat.le_div_iff_mul_le hN).mp (by omega)
  have hceil_le : ((m + 1) * N + r - 1) / r ≤ i + 1 :=
    (ceil_le_iff_nat ((m + 1) * N) (i + 1) r hr).mpr hle2
  have hceil_gt : i < ((m + 1) * N + r - 1) / r := by
    apply Classical.byContradiction
    intro hle
    have := (ceil_le_iff_nat ((m + 1) * N) i r hr).mp (by omega)
    omega
  omega

theorem wordC_dStar_le_rot (N r k : Nat) (hr : 1 ≤ r) (hrN : r ≤ N) :
    wordC (dStar N r) ≤ wordC (rotL k (dStar N r)) := by
  have hN : 1 ≤ N := by omega
  rw [wordC_eq_sumOneIndices, wordC_eq_sumOneIndices]
  have hlen1 : (oneIndices (dStar N r)).length = r := by
    rw [oneIndices_length, dStar_ones N r hN hrN]
  have hlen2 : (oneIndices (rotL k (dStar N r))).length = r := by
    rw [oneIndices_length, ones_rotL, dStar_ones N r hN hrN]
  refine (sumPow2Pow3_le_and_eq_iff _ _ (hlen1.trans hlen2.symm) fun m hm => ?_).1
  have hmr : m < r := by omega
  rw [dStar_oneIndices_eq N r m hr hrN hmr]
  have hm_rot : m < (oneIndices (rotL k (dStar N r))).length := by omega
  obtain ⟨hlt, _, _, ht1⟩ := oneIndices_take_spec (rotL k (dStar N r)) m hm_rot
  let i := (oneIndices (rotL k (dStar N r)))[m]'hm_rot
  have hiN : i < N := by rw [rotL_length, dStar_length] at hlt; exact hlt
  have ht1' : ones ((rotL k (dStar N r)).take (i + 1)) = m + 1 := ht1
  have hup := ones_rotL_take_le_ceil N r k (i + 1) hN hrN (by omega)
  rw [ht1'] at hup
  have hge : m * N < (i + 1) * r := by
    apply Classical.byContradiction
    intro hle
    have := (ceil_le_iff_nat ((i + 1) * r) m N hN).mpr (by omega)
    omega
  have hdiv := Nat.div_add_mod (m * N) r
  have hmod := Nat.mod_lt (m * N) hr
  apply Classical.byContradiction
  intro hbad
  have hlt' : i + 1 ≤ m * N / r := by omega
  have hmul : (i + 1) * r ≤ (m * N / r) * r := Nat.mul_le_mul_right r hlt'
  rw [Nat.mul_comm (m * N / r) r] at hmul
  omega

theorem wordC_rot_le_dChrLo (N r k : Nat) (hr : 1 ≤ r) (hrN : r ≤ N) :
    wordC (rotL k (dChrLo N r)) ≤ wordC (dChrLo N r) := by
  have hN : 1 ≤ N := by omega
  rw [wordC_eq_sumOneIndices, wordC_eq_sumOneIndices]
  have hlen1 : (oneIndices (rotL k (dChrLo N r))).length = r := by
    rw [oneIndices_length, ones_rotL, dChrLo_ones N r hN hrN]
  have hlen2 : (oneIndices (dChrLo N r)).length = r := by
    rw [oneIndices_length, dChrLo_ones N r hN hrN]
  refine (sumPow2Pow3_le_and_eq_iff _ _ (hlen1.trans hlen2.symm) fun m hm => ?_).1
  have hmr : m < r := by omega
  rw [dChrLo_oneIndices_eq N r m hr hrN hmr]
  obtain ⟨hlt, _, ht0, _⟩ := oneIndices_take_spec (rotL k (dChrLo N r)) m hm
  have hiN : (oneIndices (rotL k (dChrLo N r)))[m] < N := by
    rw [rotL_length, dChrLo_length] at hlt; exact hlt
  have hlo := floor_le_ones_rotL_take N r k (oneIndices (rotL k (dChrLo N r)))[m] hN hrN (by omega)
  have hlt' : (oneIndices (rotL k (dChrLo N r)))[m] * r < (m + 1) * N := by
    exact (floor_lt_iff_nat _ (m + 1) N hN).mp (by omega)
  have h1 : (oneIndices (rotL k (dChrLo N r)))[m] < ((m + 1) * N + r - 1) / r := by
    apply Classical.byContradiction
    intro hle
    have := (ceil_le_iff_nat ((m + 1) * N) (oneIndices (rotL k (dChrLo N r)))[m] r hr).mp (by omega)
    omega
  omega

theorem wordCMin_dStar_eq (N r : Nat) (hr : 1 ≤ r) (hrN : r ≤ N) :
    wordCMin (dStar N r) = wordC (dStar N r) := by
  have hN : 0 < (dStar N r).length := by rw [dStar_length]; omega
  obtain ⟨k, _, hk⟩ := exists_rotL_eq_wordCMin (dStar N r) hN
  apply Nat.le_antisymm
  · conv => rhs; arg 1; rw [← rotL_zero (dStar N r)]
    exact wordCMin_le (dStar N r) 0
  · rw [← hk]
    exact wordC_dStar_le_rot N r k hr hrN

theorem wordCMax_dChrLo_eq (N r : Nat) (hr : 1 ≤ r) (hrN : r ≤ N) :
    wordCMax (dChrLo N r) = wordC (dChrLo N r) := by
  have hN : 0 < (dChrLo N r).length := by rw [dChrLo_length]; omega
  obtain ⟨k, _, hk⟩ := exists_rotL_eq_wordCMax (dChrLo N r) hN
  apply Nat.le_antisymm
  · rw [← hk]
    exact wordC_rot_le_dChrLo N r k hr hrN
  · conv => lhs; arg 1; rw [← rotL_zero (dChrLo N r)]
    exact le_wordCMax (dChrLo N r) 0

theorem wordCMax_dStar_eq (N r : Nat) (hr : 1 ≤ r) (hrN : r < N) :
    wordCMax (dStar N r) = wordC (dChrLo N r) := by
  obtain ⟨k, _, hk⟩ := dStar_rotL_eq_dChrLo N r hr hrN
  rw [← wordCMax_rotL k (dStar N r), hk, wordCMax_dChrLo_eq N r hr (by omega)]

private def raneyM (N r : Nat) (d : List Bool) (k : Nat) : Nat :=
  r * N + N * ones (d.take k) - r * k

private theorem raney_argmin_exists (N r : Nat) (d : List Bool) (hN : 1 ≤ N) :
    ∃ k_star : Nat, k_star < N ∧ ∀ u : Nat, u < N → raneyM N r d k_star ≤ raneyM N r d u := by
  let vals := (List.range N).map (raneyM N r d)
  let mn := vals.foldl Nat.min (raneyM N r d 0)
  have hchoice : mn = raneyM N r d 0 ∨ ∃ x ∈ vals, mn = x :=
    foldl_min_mem_or_init vals (raneyM N r d 0)
  have hle_all : ∀ u : Nat, u < N → mn ≤ raneyM N r d u := by
    intro u hu
    apply foldl_min_le_mem
    exact List.mem_map.mpr ⟨u, List.mem_range.mpr hu, rfl⟩
  rcases hchoice with h0 | ⟨x, hmem, hx⟩
  · exact ⟨0, hN, fun u hu => by rw [← h0]; exact hle_all u hu⟩
  · rcases List.mem_map.mp hmem with ⟨k, hk, hxk⟩
    exact ⟨k, List.mem_range.mp hk, fun u hu => by
      have h := hle_all u hu; dsimp only [mn] at h hx; rw [hx, ← hxk] at h; exact h⟩

private theorem raney_argmax_exists (N r : Nat) (d : List Bool) (hN : 1 ≤ N) :
    ∃ k_max : Nat, k_max < N ∧ ∀ u : Nat, u < N → raneyM N r d u ≤ raneyM N r d k_max := by
  let vals := (List.range N).map (raneyM N r d)
  let mx := vals.foldl Nat.max (raneyM N r d 0)
  have hchoice : mx = raneyM N r d 0 ∨ ∃ x ∈ vals, mx = x :=
    foldl_max_mem_or_init vals (raneyM N r d 0)
  have hle_all : ∀ u : Nat, u < N → raneyM N r d u ≤ mx := by
    intro u hu
    apply mem_le_foldl_max
    exact List.mem_map.mpr ⟨u, List.mem_range.mpr hu, rfl⟩
  rcases hchoice with h0 | ⟨x, hmem, hx⟩
  · exact ⟨0, hN, fun u hu => by rw [← h0]; exact hle_all u hu⟩
  · rcases List.mem_map.mp hmem with ⟨k, hk, hxk⟩
    exact ⟨k, List.mem_range.mp hk, fun u hu => by
      have h := hle_all u hu; dsimp only [mx] at h hx; rw [hx, ← hxk] at h; exact h⟩

private theorem ones_rotL_take_add_of_lt (d : List Bool) (k t : Nat) (hk : k + t ≤ d.length) :
    ones ((rotL k d).take t) = ones (d.take (k + t)) - ones (d.take k) := by
  by_cases ht0 : t = 0
  · simp [ht0, ones]
  · have hd0 : d.length ≠ 0 := by omega
    have hkm : k % d.length = k := Nat.mod_eq_of_lt (by omega)
    have hrot : rotL k d = d.drop k ++ d.take k := by
      unfold rotL; simp [hd0, hkm]
    have hdrop_len : (d.drop k).length = d.length - k := List.length_drop _ _
    have htake : (rotL k d).take t = (d.drop k).take t := by
      rw [hrot, List.take_append_of_le_length (by omega)]
    have hsp : d.take (k + t) = d.take k ++ (d.drop k).take t := by
      apply List.ext_getElem
      · simp [List.length_take, List.length_drop]; omega
      · intro j hj1 hj2
        rw [List.getElem_take]
        by_cases hjk : j < k
        · rw [List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
        · rw [List.getElem_append_right (by simp [List.length_take]; omega)]
          simp only [List.length_take]
          rw [List.getElem_take, List.getElem_drop]
          congr 1; simp [Nat.min_eq_left (by omega : k ≤ d.length)]; omega
    rw [htake, hsp, ones_append]
    omega

private theorem ones_rotL_take_wrap (d : List Bool) (k t : Nat)
    (hk : k < d.length) (ht : t < d.length) (hge : d.length ≤ k + t) :
    ones ((rotL k d).take t) = (ones d - ones (d.take k)) + ones (d.take (k + t - d.length)) := by
  have hd0 : d.length ≠ 0 := by omega
  have hkm : k % d.length = k := Nat.mod_eq_of_lt hk
  have hrot : rotL k d = d.drop k ++ d.take k := by
    unfold rotL; simp [hd0, hkm]
  have hdrop_len : (d.drop k).length = d.length - k := List.length_drop _ _
  have ht_len : t = (d.drop k).length + (t - (d.length - k)) := by omega
  rw [hrot]
  conv => lhs; arg 1; rw [ht_len]
  rw [List.take_append, List.take_take, Nat.min_eq_left (by omega), ones_append]
  have hsp : d = d.take k ++ d.drop k := (List.take_append_drop k d).symm
  have ho : ones d = ones (d.take k) + ones (d.drop k) := by
    conv => lhs; rw [hsp, ones_append]
  have heq : t - (d.length - k) = k + t - d.length := by omega
  rw [heq]
  omega

private theorem d_hat_raney_prefix (N r : Nat) (d : List Bool) (hd_len : d.length = N)
    (hd_ones : ones d = r) (hN : 1 ≤ N) :
    ∃ k_star : Nat, k_star < N ∧
      ∀ t : Nat, t ≤ N → r * t ≤ N * ones ((rotL k_star d).take t) := by
  obtain ⟨k_star, hk_lt, hk_min⟩ := raney_argmin_exists N r d hN
  refine ⟨k_star, hk_lt, fun t ht => ?_⟩
  by_cases htN : t = N
  · rw [htN]
    have hlen : (rotL k_star d).length = N := by rw [rotL_length, hd_len]
    rw [take_eq_self_of_len_s19 hlen, ones_rotL, hd_ones, Nat.mul_comm]
    exact Nat.le_refl _
  · by_cases hsum : k_star + t < N
    · have hmin := hk_min (k_star + t) hsum
      unfold raneyM at hmin
      rw [ones_rotL_take_add_of_lt d k_star t (by omega)]
      have hsub1 : r * k_star ≤ r * N := Nat.mul_le_mul_left r (by omega)
      have hsub2 : r * (k_star + t) ≤ r * N := Nat.mul_le_mul_left r (by omega)
      have htake_le : ones (d.take k_star) ≤ ones (d.take (k_star + t)) := by
        have hsp : d.take (k_star + t) = d.take k_star ++ (d.drop k_star).take t := by
          apply List.ext_getElem
          · simp [List.length_take, List.length_drop, hd_len]; omega
          · intro j hj1 hj2
            rw [List.getElem_take]
            by_cases hjk : j < k_star
            · rw [List.getElem_append_left (by simp [List.length_take, hd_len]; omega), List.getElem_take]
            · rw [List.getElem_append_right (by simp [List.length_take, hd_len]; omega)]
              simp only [List.length_take, hd_len]
              rw [List.getElem_take, List.getElem_drop]
              congr 1; simp [Nat.min_eq_left (by omega : k_star ≤ N)]; omega
        rw [hsp, ones_append]; omega
      rw [Nat.mul_add] at hmin hsub2
      rw [Nat.mul_sub_left_distrib]
      omega
    · have hge : N ≤ k_star + t := by omega
      let u := k_star + t - N
      have hu_lt : u < N := by omega
      have hmin := hk_min u hu_lt
      unfold raneyM at hmin
      dsimp only [u] at hmin
      rw [ones_rotL_take_wrap d k_star t (by omega) (by omega) (by omega), hd_ones]
      have hsub1 : r * k_star ≤ r * N := Nat.mul_le_mul_left r (by omega)
      have hsub2 : r * (k_star + t - N) ≤ r * N := Nat.mul_le_mul_left r (by omega)
      have hle_k : ones (d.take k_star) ≤ r := by
        have hsp : d = d.take k_star ++ d.drop k_star := (List.take_append_drop k_star d).symm
        have ho : ones d = ones (d.take k_star) + ones (d.drop k_star) := by
          conv => lhs; rw [hsp, ones_append]
        rw [hd_ones] at ho; omega
      have hu_eq : r * k_star + r * t = N * r + r * (k_star + t - N) := by
        rw [← Nat.mul_add]
        conv => lhs; rw [show k_star + t = N + (k_star + t - N) by omega]
        rw [Nat.mul_add, Nat.mul_comm r N]
      rw [hd_len]
      rw [Nat.mul_add, Nat.mul_sub_left_distrib]
      omega

private theorem d_tilde_raney_prefix (N r : Nat) (d : List Bool) (hd_len : d.length = N)
    (hd_ones : ones d = r) (hN : 1 ≤ N) :
    ∃ k_max : Nat, k_max < N ∧
      ∀ t : Nat, t ≤ N → N * ones ((rotL k_max d).take t) ≤ r * t := by
  obtain ⟨k_max, hk_lt, hk_max⟩ := raney_argmax_exists N r d hN
  refine ⟨k_max, hk_lt, fun t ht => ?_⟩
  by_cases htN : t = N
  · rw [htN]
    have hlen : (rotL k_max d).length = N := by rw [rotL_length, hd_len]
    rw [take_eq_self_of_len_s19 hlen, ones_rotL, hd_ones, Nat.mul_comm]
    exact Nat.le_refl _
  · by_cases hsum : k_max + t < N
    · have hmax := hk_max (k_max + t) hsum
      unfold raneyM at hmax
      rw [ones_rotL_take_add_of_lt d k_max t (by omega)]
      have hsub1 : r * k_max ≤ r * N := Nat.mul_le_mul_left r (by omega)
      have hsub2 : r * (k_max + t) ≤ r * N := Nat.mul_le_mul_left r (by omega)
      have htake_le : ones (d.take k_max) ≤ ones (d.take (k_max + t)) := by
        have hsp : d.take (k_max + t) = d.take k_max ++ (d.drop k_max).take t := by
          apply List.ext_getElem
          · simp [List.length_take, List.length_drop, hd_len]; omega
          · intro j hj1 hj2
            rw [List.getElem_take]
            by_cases hjk : j < k_max
            · rw [List.getElem_append_left (by simp [List.length_take, hd_len]; omega), List.getElem_take]
            · rw [List.getElem_append_right (by simp [List.length_take, hd_len]; omega)]
              simp only [List.length_take, hd_len]
              rw [List.getElem_take, List.getElem_drop]
              congr 1; simp [Nat.min_eq_left (by omega : k_max ≤ N)]; omega
        rw [hsp, ones_append]; omega
      rw [Nat.mul_add] at hmax hsub2
      rw [Nat.mul_sub_left_distrib]
      omega
    · have hge : N ≤ k_max + t := by omega
      let u := k_max + t - N
      have hu_lt : u < N := by omega
      have hmax := hk_max u hu_lt
      unfold raneyM at hmax
      dsimp only [u] at hmax
      rw [ones_rotL_take_wrap d k_max t (by omega) (by omega) (by omega), hd_ones]
      have hsub1 : r * k_max ≤ r * N := Nat.mul_le_mul_left r (by omega)
      have hsub2 : r * (k_max + t - N) ≤ r * N := Nat.mul_le_mul_left r (by omega)
      have hle_k : ones (d.take k_max) ≤ r := by
        have hsp : d = d.take k_max ++ d.drop k_max := (List.take_append_drop k_max d).symm
        have ho : ones d = ones (d.take k_max) + ones (d.drop k_max) := by
          conv => lhs; rw [hsp, ones_append]
        rw [hd_ones] at ho; omega
      have hu_eq : r * k_max + r * t = N * r + r * (k_max + t - N) := by
        rw [← Nat.mul_add]
        conv => lhs; rw [show k_max + t = N + (k_max + t - N) by omega]
        rw [Nat.mul_add, Nat.mul_comm r N]
      have hrN_comm : r * N = N * r := Nat.mul_comm r N
      have hle_Nk : N * ones (d.take k_max) ≤ N * r := Nat.mul_le_mul_left N hle_k
      rw [hd_len]
      rw [Nat.mul_add, Nat.mul_sub_left_distrib]
      omega

private theorem oneIndices_steiner_lo (N r m : Nat) (_hrN : r ≤ N) (hm : m < r) :
    (oneIndices (List.replicate r true ++ List.replicate (N - r) false))[m]'(by
      rw [oneIndices_length, ones_append, ones_replicate_true, ones_replicate_false]; exact hm) = m := by
  have hlen : m < (oneIndices (List.replicate r true ++ List.replicate (N - r) false)).length := by
    rw [oneIndices_length, ones_append, ones_replicate_true, ones_replicate_false]; exact hm
  obtain ⟨_, hget, ht0, _⟩ := oneIndices_take_spec (List.replicate r true ++ List.replicate (N - r) false) m hlen
  let i := (oneIndices (List.replicate r true ++ List.replicate (N - r) false))[m]
  have hi_lt_r : i < r := by
    apply Classical.byContradiction
    intro hge
    have htake : (List.replicate r true ++ List.replicate (N - r) false).take i =
        List.replicate r true ++ (List.replicate (N - r) false).take (i - r) := by
      have hi_eq : i = (List.replicate r true).length + (i - r) := by rw [List.length_replicate]; omega
      conv => lhs; arg 1; rw [hi_eq]
      rw [List.take_append]
    have ho : ones ((List.replicate r true ++ List.replicate (N - r) false).take i) = r := by
      rw [htake, ones_append, ones_replicate_true]
      simp only [List.take_replicate, ones_replicate_false, Nat.add_zero]
    change ones ((List.replicate r true ++ List.replicate (N - r) false).take i) = m at ht0
    omega
  have htake : (List.replicate r true ++ List.replicate (N - r) false).take i = List.replicate i true := by
    rw [List.take_append_of_le_length (by rw [List.length_replicate]; omega), List.take_replicate,
        Nat.min_eq_left (by omega)]
  change ones ((List.replicate r true ++ List.replicate (N - r) false).take i) = m at ht0
  rw [htake, ones_replicate_true] at ht0
  exact ht0

private theorem oneIndices_steiner_hi (N r m : Nat) (hrN : r ≤ N) (hm : m < r) :
    (oneIndices (List.replicate (N - r) false ++ List.replicate r true))[m]'(by
      rw [oneIndices_length, ones_append, ones_replicate_true, ones_replicate_false, Nat.zero_add]; exact hm) =
      N - r + m := by
  have hlen : m < (oneIndices (List.replicate (N - r) false ++ List.replicate r true)).length := by
    rw [oneIndices_length, ones_append, ones_replicate_true, ones_replicate_false, Nat.zero_add]; exact hm
  obtain ⟨hlt, hget, ht0, _⟩ := oneIndices_take_spec (List.replicate (N - r) false ++ List.replicate r true) m hlen
  let i := (oneIndices (List.replicate (N - r) false ++ List.replicate r true))[m]
  have hi_ge : N - r ≤ i := by
    apply Classical.byContradiction
    intro hlt'
    have hget' : (List.replicate (N - r) false ++ List.replicate r true)[i] = false := by
      rw [List.getElem_append_left (by rw [List.length_replicate]; omega)]
      simp
    change (List.replicate (N - r) false ++ List.replicate r true)[i] = true at hget
    rw [hget] at hget'
    cases hget'
  have htake : (List.replicate (N - r) false ++ List.replicate r true).take i =
      List.replicate (N - r) false ++ List.replicate (i - (N - r)) true := by
    have hlt_len : i < N := by simpa [List.length_append, List.length_replicate, hrN] using hlt
    have hi_eq : i = (List.replicate (N - r) false).length + (i - (N - r)) := by
      rw [List.length_replicate]; omega
    conv => lhs; arg 1; rw [hi_eq]
    rw [List.take_append, List.take_replicate, Nat.min_eq_left (by omega)]
  change ones ((List.replicate (N - r) false ++ List.replicate r true).take i) = m at ht0
  rw [htake, ones_append, ones_replicate_false, ones_replicate_true, Nat.zero_add] at ht0
  omega

private theorem rotL_inv_exists (d : List Bool) (k : Nat) (hd : 0 < d.length) :
    ∃ k' : Nat, k' < d.length ∧ rotL k' (rotL k d) = d := by
  let m := k % d.length
  let k' := (d.length - m) % d.length
  have hm_lt : m < d.length := Nat.mod_lt k hd
  refine ⟨k', Nat.mod_lt _ hd, ?_⟩
  rw [rotL_add, ← rotL_mod (k + k') d]
  have hmod : (k + k') % d.length = 0 := by
    have hk : k = (k / d.length) * d.length + m := by
      have := Nat.div_add_mod k d.length; rw [Nat.mul_comm] at this; exact this.symm
    by_cases hm0 : m = 0
    · have hk' : k' = 0 := by simp [k', hm0]
      rw [hk, hm0, hk']; simp
    · have hk' : k' = d.length - m := Nat.mod_eq_of_lt (by omega)
      rw [hk, hk']
      have heq : (k / d.length) * d.length + m + (d.length - m) = (k / d.length + 1) * d.length := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [heq, Nat.mul_mod_left]
  rw [hmod, rotL_zero]

/-- **Theorem R5 (`christoffel_Cmin_max_unique`, Tier 1, Novelty `(a)`)**:
    Pure-`Nat` Raney `M_d(k)` extremality + uniqueness theorem for ALL `1 ≤ r < N`
    (covering both `gcd(N, r) = 1` and `gcd(N, r) > 1`, both `2^N > 3^r` and `2^N < 3^r`),
    together with the Steiner 1-circuit outer extremes. -/
theorem christoffel_Cmin_max_unique (N r : Nat) (hr : 1 ≤ r) (hrN : r < N)
    (d : List Bool) (hd_len : d.length = N) (hd_ones : ones d = r) :
    wordCMin (dStar N r) = wordC (dStar N r) ∧
    (wordCMax (dStar N r) = wordC (dChrLo N r) ∧ wordCMax (dChrLo N r) = wordC (dChrLo N r)) ∧
    wordCMin d ≤ wordC (dStar N r) ∧
    (wordCMin d = wordC (dStar N r) ↔ IsInChristoffelOrbit N r d) ∧
    wordC (dChrLo N r) ≤ wordCMax d ∧
    (wordCMax d = wordC (dChrLo N r) ↔ IsInChristoffelOrbit N r d) ∧
    (3 ^ r - 2 ^ r ≤ wordCMin d ∧
      (wordCMin d = 3 ^ r - 2 ^ r ↔
        ∃ k < N, rotL k d = List.replicate r true ++ List.replicate (N - r) false)) ∧
    (wordCMax d ≤ 2 ^ (N - r) * (3 ^ r - 2 ^ r) ∧
      (wordCMax d = 2 ^ (N - r) * (3 ^ r - 2 ^ r) ↔
        ∃ k < N, rotL k d = List.replicate r true ++ List.replicate (N - r) false)) := by
  have hN : 1 ≤ N := by omega
  -- 1. Raney reduction for wordCMin d ≤ wordC (dStar N r)
  obtain ⟨k_star, hk_star_lt, hraney_lo⟩ := d_hat_raney_prefix N r d hd_len hd_ones hN
  let d_hat := rotL k_star d
  have hhat_len : d_hat.length = N := by rw [rotL_length, hd_len]
  have hhat_ones : ones d_hat = r := by rw [ones_rotL, hd_ones]
  have hhat_ind_le : ∀ m (hm : m < (oneIndices d_hat).length),
      (oneIndices d_hat)[m] ≤ (oneIndices (dStar N r))[m]'(by
        rw [oneIndices_length, dStar_ones N r hN (by omega)]; rw [oneIndices_length, hhat_ones] at hm; exact hm) := by
    intro m hm
    have hmr : m < r := by rw [oneIndices_length, hhat_ones] at hm; exact hm
    rw [dStar_oneIndices_eq N r m hr (by omega) hmr]
    obtain ⟨hlt, _, ht0, _⟩ := oneIndices_take_spec d_hat m hm
    have hiN : (oneIndices d_hat)[m] < N := by rw [hhat_len] at hlt; exact hlt
    have hup := hraney_lo (oneIndices d_hat)[m] (by omega)
    change ones (d_hat.take (oneIndices d_hat)[m]) = m at ht0
    rw [ht0] at hup
    rw [Nat.mul_comm, Nat.mul_comm N m] at hup
    exact (Nat.le_div_iff_mul_le hr).mpr hup
  have hhat_len_eq : (oneIndices d_hat).length = (oneIndices (dStar N r)).length := by
    rw [oneIndices_length, hhat_ones, oneIndices_length, dStar_ones N r hN (by omega)]
  obtain ⟨hhat_C_le, hhat_C_eq_iff⟩ :=
    sumPow2Pow3_le_and_eq_iff (oneIndices d_hat) (oneIndices (dStar N r)) hhat_len_eq hhat_ind_le
  rw [← wordC_eq_sumOneIndices, ← wordC_eq_sumOneIndices] at hhat_C_le hhat_C_eq_iff
  have hcmin_le_hat : wordCMin d ≤ wordC d_hat := wordCMin_le d k_star
  have hcmin_le_star : wordCMin d ≤ wordC (dStar N r) := Nat.le_trans hcmin_le_hat hhat_C_le
  -- 2. Raney reduction for wordC (dChrLo N r) ≤ wordCMax d
  obtain ⟨k_max, hk_max_lt, hraney_hi⟩ := d_tilde_raney_prefix N r d hd_len hd_ones hN
  let d_tilde := rotL k_max d
  have htilde_len : d_tilde.length = N := by rw [rotL_length, hd_len]
  have htilde_ones : ones d_tilde = r := by rw [ones_rotL, hd_ones]
  have hchr_ind_le : ∀ m (hm : m < (oneIndices (dChrLo N r)).length),
      (oneIndices (dChrLo N r))[m] ≤ (oneIndices d_tilde)[m]'(by
        rw [oneIndices_length, htilde_ones]; rw [oneIndices_length, dChrLo_ones N r hN (by omega)] at hm; exact hm) := by
    intro m hm
    have hmr : m < r := by rw [oneIndices_length, dChrLo_ones N r hN (by omega)] at hm; exact hm
    rw [dChrLo_oneIndices_eq N r m hr (by omega) hmr]
    have hm' : m < (oneIndices d_tilde).length := by rw [oneIndices_length, htilde_ones]; exact hmr
    obtain ⟨hlt, _, _, ht1⟩ := oneIndices_take_spec d_tilde m hm'
    have hiN : (oneIndices d_tilde)[m] < N := by rw [htilde_len] at hlt; exact hlt
    have hup := hraney_hi ((oneIndices d_tilde)[m] + 1) (by omega)
    change ones (d_tilde.take ((oneIndices d_tilde)[m] + 1)) = m + 1 at ht1
    rw [ht1] at hup
    rw [Nat.mul_comm, Nat.mul_comm r ((oneIndices d_tilde)[m] + 1)] at hup
    have hceil : ((m + 1) * N + r - 1) / r ≤ (oneIndices d_tilde)[m] + 1 :=
      (ceil_le_iff_nat ((m + 1) * N) ((oneIndices d_tilde)[m] + 1) r hr).mpr hup
    omega
  have htilde_len_eq : (oneIndices (dChrLo N r)).length = (oneIndices d_tilde).length := by
    rw [oneIndices_length, dChrLo_ones N r hN (by omega), oneIndices_length, htilde_ones]
  obtain ⟨hchr_C_le, hchr_C_eq_iff⟩ :=
    sumPow2Pow3_le_and_eq_iff (oneIndices (dChrLo N r)) (oneIndices d_tilde) htilde_len_eq hchr_ind_le
  rw [← wordC_eq_sumOneIndices, ← wordC_eq_sumOneIndices] at hchr_C_le hchr_C_eq_iff
  have htilde_le_cmax : wordC d_tilde ≤ wordCMax d := le_wordCMax d k_max
  have hchr_le_cmax : wordC (dChrLo N r) ≤ wordCMax d := Nat.le_trans hchr_C_le htilde_le_cmax
  -- 3. Uniqueness iff IsInChristoffelOrbit
  have hcmin_eq_iff : wordCMin d = wordC (dStar N r) ↔ IsInChristoffelOrbit N r d := by
    constructor
    · intro hEq
      have hhat_eq : wordC d_hat = wordC (dStar N r) := by omega
      have hind_eq := hhat_C_eq_iff.mp hhat_eq
      have hd_hat_eq : d_hat = dStar N r := eq_of_oneIndices_eq d_hat (dStar N r) (by rw [hhat_len, dStar_length]) hind_eq
      obtain ⟨k', hk', hinv⟩ := rotL_inv_exists d k_star (by rw [hd_len]; exact hN)
      refine ⟨k', by rw [hd_len] at hk'; exact hk', ?_⟩
      rw [← hd_hat_eq]
      exact hinv.symm
    · rintro ⟨k, _, rfl⟩
      rw [wordCMin_rotL, wordCMin_dStar_eq N r hr (by omega)]
  have hcmax_eq_iff : wordCMax d = wordC (dChrLo N r) ↔ IsInChristoffelOrbit N r d := by
    constructor
    · intro hEq
      have htilde_eq : wordC (dChrLo N r) = wordC d_tilde := by omega
      have hind_eq := hchr_C_eq_iff.mp htilde_eq
      have hd_tilde_eq : dChrLo N r = d_tilde := eq_of_oneIndices_eq (dChrLo N r) d_tilde (by rw [dChrLo_length, htilde_len]) hind_eq
      obtain ⟨k0, _, hk0⟩ := dStar_rotL_eq_dChrLo N r hr hrN
      obtain ⟨k', hk', hinv⟩ := rotL_inv_exists d k_max (by rw [hd_len]; exact hN)
      have hdk : d = rotL (k0 + k') (dStar N r) := by
        rw [← rotL_add, hk0, hd_tilde_eq]
        exact hinv.symm
      rw [← rotL_mod (k0 + k') (dStar N r), dStar_length] at hdk
      exact ⟨(k0 + k') % N, Nat.mod_lt _ hN, hdk⟩
    · rintro ⟨k, _, rfl⟩
      rw [wordCMax_rotL, wordCMax_dStar_eq N r hr hrN]
  -- 4. Steiner 1-circuit outer extremes
  let stLo := List.replicate r true ++ List.replicate (N - r) false
  let stHi := List.replicate (N - r) false ++ List.replicate r true
  have hstLo_len : stLo.length = N := by simp [stLo, List.length_replicate]; omega
  have hstHi_len : stHi.length = N := by simp [stHi, List.length_replicate]; omega
  have hstLo_ones : ones stLo = r := by
    simp [stLo, ones_append, ones_replicate_true, ones_replicate_false]
  have hstHi_ones : ones stHi = r := by
    simp [stHi, ones_append, ones_replicate_true, ones_replicate_false]
  have hstLo_C : wordC stLo = 3 ^ r - 2 ^ r := by
    simp only [stLo]
    rw [wordC_append, wordC_replicate_true, wordC_replicate_false, ones_replicate_false,
        Nat.pow_zero, Nat.one_mul, Nat.mul_zero, Nat.add_zero]
  have hstHi_C : wordC stHi = 2 ^ (N - r) * (3 ^ r - 2 ^ r) := by
    simp only [stHi]
    rw [wordC_append, wordC_replicate_false, wordC_replicate_true, List.length_replicate,
        Nat.mul_zero, Nat.zero_add]
  have hst_bound_word : ∀ w : List Bool, w.length = N → ones w = r →
      (3 ^ r - 2 ^ r ≤ wordC w ∧ (wordC w = 3 ^ r - 2 ^ r ↔ w = stLo)) ∧
      (wordC w ≤ 2 ^ (N - r) * (3 ^ r - 2 ^ r) ∧ (wordC w = 2 ^ (N - r) * (3 ^ r - 2 ^ r) ↔ w = stHi)) := by
    intro w hw_len hw_ones
    have hlen_lo : (oneIndices stLo).length = (oneIndices w).length := by
      rw [oneIndices_length, hstLo_ones, oneIndices_length, hw_ones]
    have hlen_hi : (oneIndices w).length = (oneIndices stHi).length := by
      rw [oneIndices_length, hw_ones, oneIndices_length, hstHi_ones]
    have hlo_ind : ∀ m (hm : m < (oneIndices stLo).length),
        (oneIndices stLo)[m] ≤ (oneIndices w)[m]'(by omega) := by
      intro m hm
      have hmr : m < r := by rw [oneIndices_length, hstLo_ones] at hm; exact hm
      have hst_m := oneIndices_steiner_lo N r m (by omega) hmr
      have hm_w : m < (oneIndices w).length := by omega
      let i := (oneIndices w)[m]'hm_w
      have htake_le := ones_le_length (w.take i)
      have hlen_le : (w.take i).length ≤ i := by
        rw [List.length_take]; exact Nat.min_le_left _ _
      have ht0 : ones (w.take i) = m := (oneIndices_take_spec w m hm_w).2.2.1
      have hm_eq : m ≤ i := by omega
      dsimp only [stLo]
      rw [hst_m]
      exact hm_eq
    have hhi_ind : ∀ m (hm : m < (oneIndices w).length),
        (oneIndices w)[m] ≤ (oneIndices stHi)[m]'(by omega) := by
      intro m hm
      have hmr : m < r := by rw [oneIndices_length, hw_ones] at hm; exact hm
      have hst_m := oneIndices_steiner_hi N r m (by omega) hmr
      obtain ⟨hlt, _, _, ht1⟩ := oneIndices_take_spec w m hm
      let i := (oneIndices w)[m]
      have hsp : w = w.take (i + 1) ++ w.drop (i + 1) := (List.take_append_drop (i + 1) w).symm
      have ho : ones w = ones (w.take (i + 1)) + ones (w.drop (i + 1)) := by
        conv => lhs; rw [hsp, ones_append]
      have hle_drop := ones_le_length (w.drop (i + 1))
      rw [List.length_drop, hw_len] at hle_drop
      have ht1' : ones (w.take (i + 1)) = m + 1 := ht1
      rw [hw_ones, ht1'] at ho
      dsimp only [stHi]
      rw [hst_m]
      omega
    obtain ⟨h1_le, h1_eq⟩ := sumPow2Pow3_le_and_eq_iff (oneIndices stLo) (oneIndices w) hlen_lo hlo_ind
    obtain ⟨h2_le, h2_eq⟩ := sumPow2Pow3_le_and_eq_iff (oneIndices w) (oneIndices stHi) hlen_hi hhi_ind
    rw [← wordC_eq_sumOneIndices, ← wordC_eq_sumOneIndices, hstLo_C] at h1_le h1_eq
    rw [← wordC_eq_sumOneIndices, ← wordC_eq_sumOneIndices, hstHi_C] at h2_le h2_eq
    refine ⟨⟨h1_le, ?_⟩, ⟨h2_le, ?_⟩⟩
    · constructor
      · intro heq
        exact (eq_of_oneIndices_eq stLo w (hstLo_len.trans hw_len.symm) (h1_eq.mp heq.symm)).symm
      · intro heq; rw [heq, hstLo_C]
    · constructor
      · intro heq
        exact eq_of_oneIndices_eq w stHi (hw_len.trans hstHi_len.symm) (h2_eq.mp heq)
      · intro heq; rw [heq, hstHi_C]
  have hstLo_rot : rotL r stLo = stHi := by
    have hr_le : r ≤ N := by omega
    have hr_mod : r % N = r := Nat.mod_eq_of_lt hrN
    unfold rotL
    simp only [hstLo_len, Nat.ne_of_gt hN, ↓reduceIte, hr_mod]
    simp only [stLo, stHi]
    rw [List.drop_append_of_le_length (by rw [List.length_replicate]; exact Nat.le_refl r),
        List.drop_replicate, Nat.sub_self, List.replicate_zero, List.nil_append,
        List.take_append_of_le_length (by rw [List.length_replicate]; exact Nat.le_refl r),
        List.take_replicate, Nat.min_self]
  have hcmin_st : 3 ^ r - 2 ^ r ≤ wordCMin d ∧
      (wordCMin d = 3 ^ r - 2 ^ r ↔ ∃ k < N, rotL k d = stLo) := by
    obtain ⟨k_min, _, hk_min⟩ := exists_rotL_eq_wordCMin d (by rw [hd_len]; exact hN)
    have hbw := (hst_bound_word (rotL k_min d) (by rw [rotL_length, hd_len]) (by rw [ones_rotL, hd_ones])).1
    constructor
    · rw [← hk_min]; exact hbw.1
    · constructor
      · intro heq
        rw [← hk_min] at heq
        have heq_lo := hbw.2.mp heq
        refine ⟨k_min % N, Nat.mod_lt _ hN, ?_⟩
        rw [← hd_len, rotL_mod]; exact heq_lo
      · rintro ⟨k, _, hk_eq⟩
        apply Nat.le_antisymm
        · rw [← hstLo_C, ← hk_eq]; exact wordCMin_le d k
        · rw [← hk_min]; exact hbw.1
  have hcmax_st : wordCMax d ≤ 2 ^ (N - r) * (3 ^ r - 2 ^ r) ∧
      (wordCMax d = 2 ^ (N - r) * (3 ^ r - 2 ^ r) ↔ ∃ k < N, rotL k d = stLo) := by
    obtain ⟨k_max', _, hk_max'⟩ := exists_rotL_eq_wordCMax d (by rw [hd_len]; exact hN)
    have hbw := (hst_bound_word (rotL k_max' d) (by rw [rotL_length, hd_len]) (by rw [ones_rotL, hd_ones])).2
    constructor
    · rw [← hk_max']; exact hbw.1
    · constructor
      · intro heq
        rw [← hk_max'] at heq
        have heq_hi := hbw.2.mp heq
        have hrot_inv : rotL (N - r) stHi = stLo := by
          rw [← hstLo_rot, rotL_add, ← rotL_mod (r + (N - r)) stLo, hstLo_len,
              show r + (N - r) = N by omega, Nat.mod_self, rotL_zero]
        have htot : rotL (k_max' + (N - r)) d = stLo := by
          rw [← rotL_add, heq_hi, hrot_inv]
        refine ⟨(k_max' + (N - r)) % N, Nat.mod_lt _ hN, ?_⟩
        rw [← hd_len] at htot ⊢
        rw [rotL_mod]; exact htot
      · rintro ⟨k, _, hk_eq⟩
        apply Nat.le_antisymm
        · rw [← hk_max']; exact hbw.1
        · rw [← hstHi_C, ← hstLo_rot, ← hk_eq, rotL_add]
          exact le_wordCMax d (k + r)
  exact ⟨wordCMin_dStar_eq N r hr (by omega),
    ⟨wordCMax_dStar_eq N r hr hrN, wordCMax_dChrLo_eq N r hr (by omega)⟩,
    hcmin_le_star, hcmin_eq_iff, hchr_le_cmax, hcmax_eq_iff, hcmin_st, hcmax_st⟩

theorem wordCMin_le_dStar (N r : Nat) (hr : 1 ≤ r) (hrN : r < N)
    (d : List Bool) (hd_len : d.length = N) (hd_ones : ones d = r) :
    wordCMin d ≤ wordC (dStar N r) :=
  (christoffel_Cmin_max_unique N r hr hrN d hd_len hd_ones).2.2.1

theorem dChrLo_le_wordCMax (N r : Nat) (hr : 1 ≤ r) (hrN : r < N)
    (d : List Bool) (hd_len : d.length = N) (hd_ones : ones d = r) :
    wordC (dChrLo N r) ≤ wordCMax d :=
  (christoffel_Cmin_max_unique N r hr hrN d hd_len hd_ones).2.2.2.2.1

/-! ## Section 3: Raney Swap-Chain Potential & Pure-`Nat` Corollaries (`S19-R6-R8-Corollaries`, Tier 1, `(d)`) -/

/-- Auxiliary index-deficit potential `∑_m (i*_m - i_m)`. -/
def phiIdxAux : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | i :: is, j :: js => (j - i) + phiIdxAux is js

/-- Raney swap-deficit potential `Φ_idx(d) = ∑_{m=0}^{r-1} (⌊m N / r⌋ - i_m(d))`. -/
def phiIdx (N r : Nat) (d : List Bool) : Nat :=
  phiIdxAux (oneIndices d) (oneIndices (dStar N r))

private theorem phiIdxAux_le_sum_diff (is star : List Nat)
    (hlen : is.length = star.length) (hle : ∀ m (hm : m < is.length), is[m] ≤ star[m]) :
    sumPow2Pow3 is + phiIdxAux is star ≤ sumPow2Pow3 star := by
  induction is generalizing star with
  | nil =>
    cases star with
    | nil => simp [sumPow2Pow3, phiIdxAux]
    | cons _ _ => simp at hlen
  | cons i rest ih =>
    cases star with
    | nil => simp at hlen
    | cons j srest =>
      simp only [List.length_cons] at hlen
      have htl : rest.length = srest.length := by omega
      have hi : i ≤ j := hle 0 (by simp)
      have hrest := ih srest htl (fun m hm => by simpa using hle (m + 1) (by simp; omega))
      have h3ge1 : 1 ≤ 3 ^ rest.length := Nat.pow_pos (by decide)
      have hpow_step : ∀ a b : Nat, a ≤ b → 2 ^ a + (b - a) ≤ 2 ^ b := by
        intro a b hab
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
        induction d with
        | zero => simp
        | succ d ihd =>
          have h2ge1 : 1 ≤ 2 ^ (a + d) := Nat.pow_pos (by decide)
          rw [← Nat.add_assoc, Nat.pow_succ]
          omega
      have h1 := hpow_step i j hi
      have h2 : 2 ^ i * 3 ^ rest.length + (j - i) ≤ 2 ^ j * 3 ^ srest.length := by
        rw [← htl]
        have hmul : (2 ^ i + (j - i)) * 3 ^ rest.length ≤ 2 ^ j * 3 ^ rest.length :=
          Nat.mul_le_mul_right _ h1
        rw [Nat.add_mul] at hmul
        have hle_diff : (j - i) ≤ (j - i) * 3 ^ rest.length := Nat.le_mul_of_pos_right _ h3ge1
        omega
      simp only [sumPow2Pow3, phiIdxAux]
      omega

private theorem phiIdxAux_zero_iff (is star : List Nat)
    (hlen : is.length = star.length) (hle : ∀ m (hm : m < is.length), is[m] ≤ star[m]) :
    phiIdxAux is star = 0 ↔ is = star := by
  induction is generalizing star with
  | nil =>
    cases star with
    | nil => simp [phiIdxAux]
    | cons _ _ => simp at hlen
  | cons i rest ih =>
    cases star with
    | nil => simp at hlen
    | cons j srest =>
      simp only [List.length_cons] at hlen
      have hi : i ≤ j := hle 0 (by simp)
      have htl := ih srest (by omega) (fun m hm => by simpa using hle (m + 1) (by simp; omega))
      simp only [phiIdxAux]
      constructor
      · intro h0
        have hij : i = j := by omega
        have hrest : rest = srest := htl.mp (by omega)
        rw [hij, hrest]
      · intro heq
        cases heq
        simp [htl.mpr rfl]

private theorem oneIndices_strict_mono :
    ∀ (d : List Bool) (a b : Nat) (ha : a < b) (hb : b < (oneIndices d).length),
      (oneIndices d)[a] < (oneIndices d)[b] := by
  intro d
  induction d with
  | nil => intro a b _ hb; simp [oneIndices, oneIndicesAux] at hb
  | cons x rest ih =>
    intro a b ha hb
    cases x with
    | false =>
      have h1 : oneIndices (false :: rest) = (oneIndices rest).map (· + 1) := by
        simp only [oneIndices, oneIndicesAux]; exact oneIndicesAux_eq_map 1 rest
      have hb' : b < (oneIndices rest).length := by simp [h1] at hb; exact hb
      simp only [h1, List.getElem_map]
      have := ih a b ha hb'
      omega
    | true =>
      have h1 : oneIndices (true :: rest) = 0 :: (oneIndices rest).map (· + 1) := by
        simp only [oneIndices, oneIndicesAux, oneIndicesAux_eq_map 1 rest]
      cases a with
      | zero =>
        cases b with
        | zero => omega
        | succ b' =>
          have hb' : b' < (oneIndices rest).length := by simp [h1] at hb; omega
          simp [h1]
      | succ a' =>
        cases b with
        | zero => omega
        | succ b' =>
          have hb' : b' < (oneIndices rest).length := by simp [h1] at hb; omega
          simp only [h1, List.getElem_cons_succ, List.getElem_map]
          have := ih a' b' (by omega) hb'
          omega

private theorem swap_10_to_01_oneIndices (d1 d2 : List Bool) :
    oneIndices (d1 ++ [false, true] ++ d2) =
      (oneIndices (d1 ++ [true, false] ++ d2)).set (ones d1) (d1.length + 1) := by
  have aux : ∀ (off : Nat) (p1 p2 : List Bool),
      oneIndicesAux off (p1 ++ [false, true] ++ p2) =
        (oneIndicesAux off (p1 ++ [true, false] ++ p2)).set (ones p1) (off + p1.length + 1) := by
    intro off p1
    induction p1 generalizing off with
    | nil =>
      intro p2
      simp [oneIndicesAux, ones]
    | cons b rest ih =>
      intro p2
      cases b with
      | false =>
        simp only [oneIndicesAux, ones, List.length_cons]
        change oneIndicesAux (off + 1) (rest ++ [false, true] ++ p2) =
          (oneIndicesAux (off + 1) (rest ++ [true, false] ++ p2)).set (ones rest) (off + (rest.length + 1) + 1)
        rw [ih (off + 1) p2]
        congr 1; omega
      | true =>
        simp only [oneIndicesAux, ones, List.length_cons]
        change off :: oneIndicesAux (off + 1) (rest ++ [false, true] ++ p2) =
          (off :: oneIndicesAux (off + 1) (rest ++ [true, false] ++ p2)).set (ones rest + 1) (off + (rest.length + 1) + 1)
        rw [List.set_cons_succ, ih (off + 1) p2, show (off + 1) + rest.length + 1 = off + (rest.length + 1) + 1 by omega]
  simpa [oneIndices] using aux 0 d1 d2

/-- **Theorem R6 (`raney_swap_chain_potential`, Tier 1, Novelty `(d)` / `(a)` internal bridge)**:
    For any Raney-reduced word `d` (`r * t ≤ N * ones (d.take t)` for all `t ≤ N`):
    1. `phiIdx N r d = 0 ↔ d = dStar N r`;
    2. `wordC d + phiIdx N r d ≤ wordC (dStar N r)`;
    3. If `0 < phiIdx N r d`, there exists an interior `[1, 0] → [0, 1]` swap
       `d = d1 ++ [true, false] ++ d2 ↦ d' = d1 ++ [false, true] ++ d2` that preserves the
       Raney condition, decreases `phiIdx` by `1`, and increases `wordC` by `2^|d1| * 3^{ones d2}`. -/
theorem raney_swap_chain_potential (N r : Nat) (hr : 1 ≤ r) (hrN : r < N)
    (d : List Bool) (hd_len : d.length = N) (hd_ones : ones d = r)
    (hran : ∀ t : Nat, t ≤ N → r * t ≤ N * ones (d.take t)) :
    (phiIdx N r d = 0 ↔ d = dStar N r) ∧
    wordC d + phiIdx N r d ≤ wordC (dStar N r) ∧
    (0 < phiIdx N r d →
      ∃ d1 d2 : List Bool,
        d = d1 ++ [true, false] ++ d2 ∧
        let d' := d1 ++ [false, true] ++ d2
        d'.length = N ∧ ones d' = r ∧
        (∀ t : Nat, t ≤ N → r * t ≤ N * ones (d'.take t)) ∧
        phiIdx N r d' + 1 = phiIdx N r d ∧
        wordC d' = wordC d + 2 ^ d1.length * 3 ^ ones d2) := by
  have hN : 1 ≤ N := by omega
  have hlen_eq : (oneIndices d).length = (oneIndices (dStar N r)).length := by
    rw [oneIndices_length, hd_ones, oneIndices_length, dStar_ones N r hN (by omega)]
  have hle_ind : ∀ m (hm : m < (oneIndices d).length),
      (oneIndices d)[m] ≤ (oneIndices (dStar N r))[m]'(by omega) := by
    intro m hm
    have hmr : m < r := by rw [oneIndices_length, hd_ones] at hm; exact hm
    rw [dStar_oneIndices_eq N r m hr (by omega) hmr]
    obtain ⟨hlt, _, ht0, _⟩ := oneIndices_take_spec d m hm
    have hiN : (oneIndices d)[m] < N := by rw [hd_len] at hlt; exact hlt
    have hup := hran (oneIndices d)[m] (by omega)
    change ones (d.take (oneIndices d)[m]) = m at ht0
    rw [ht0] at hup
    rw [Nat.mul_comm, Nat.mul_comm N m] at hup
    exact (Nat.le_div_iff_mul_le hr).mpr hup
  have hzero_iff : phiIdx N r d = 0 ↔ d = dStar N r := by
    unfold phiIdx
    rw [phiIdxAux_zero_iff _ _ hlen_eq hle_ind]
    constructor
    · intro h; exact eq_of_oneIndices_eq d (dStar N r) (by rw [hd_len, dStar_length]) h
    · intro h; rw [h]
  have hpot_le : wordC d + phiIdx N r d ≤ wordC (dStar N r) := by
    unfold phiIdx
    rw [wordC_eq_sumOneIndices d, wordC_eq_sumOneIndices (dStar N r)]
    exact phiIdxAux_le_sum_diff _ _ hlen_eq hle_ind
  refine ⟨hzero_iff, hpot_le, fun hpos => ?_⟩
  -- Find rightmost m < r with (oneIndices d)[m] < m * N / r
  have hex_lt : ∃ m : Nat, ∃ hm : m < r,
      (oneIndices d)[m]'(by rw [oneIndices_length, hd_ones]; exact hm) < m * N / r := by
    apply Classical.byContradiction
    intro hnone
    have hall_eq : ∀ m (hm : m < (oneIndices d).length),
        (oneIndices d)[m] = (oneIndices (dStar N r))[m]'(by omega) := by
      intro m hm
      have hmr : m < r := by rw [oneIndices_length, hd_ones] at hm; exact hm
      have hle1 := hle_ind m hm
      rw [dStar_oneIndices_eq N r m hr (by omega) hmr] at hle1 ⊢
      have hge1 : ¬ (oneIndices d)[m] < m * N / r := fun hlt => hnone ⟨m, hmr, hlt⟩
      omega
    have hlist_eq : oneIndices d = oneIndices (dStar N r) :=
      List.ext_getElem hlen_eq fun m hm _ => hall_eq m hm
    have h0 : phiIdx N r d = 0 := by
      unfold phiIdx; rw [phiIdxAux_zero_iff _ _ hlen_eq hle_ind]; exact hlist_eq
    omega
  -- Pick largest such m by scanning backward from r - 1
  have hex_max : ∃ m : Nat, ∃ hm : m < r,
      (oneIndices d)[m]'(by rw [oneIndices_length, hd_ones]; exact hm) < m * N / r ∧
      ∀ m' : Nat, m < m' → ∀ hm' : m' < r,
        (oneIndices d)[m']'(by rw [oneIndices_length, hd_ones]; exact hm') = m' * N / r := by
    have aux : ∀ k : Nat, (∃ m : Nat, m < k ∧ ∃ hm : m < r,
        (oneIndices d)[m]'(by rw [oneIndices_length, hd_ones]; exact hm) < m * N / r) →
        ∃ m : Nat, m < k ∧ ∃ hm : m < r,
          (oneIndices d)[m]'(by rw [oneIndices_length, hd_ones]; exact hm) < m * N / r ∧
          ∀ m' : Nat, m < m' → m' < k → ∀ hm' : m' < r,
            (oneIndices d)[m']'(by rw [oneIndices_length, hd_ones]; exact hm') = m' * N / r := by
      intro k
      induction k with
      | zero => rintro ⟨m, hm, _⟩; omega
      | succ k ih =>
        intro hk
        by_cases hkr : k < r
        · by_cases hlt_k : (oneIndices d)[k]'(by rw [oneIndices_length, hd_ones]; exact hkr) < k * N / r
          · exact ⟨k, by omega, hkr, hlt_k, fun m' hm1 hm2 _ => by omega⟩
          · have hk_lt : ∃ m, m < k ∧ ∃ hm : m < r,
                (oneIndices d)[m]'(by rw [oneIndices_length, hd_ones]; exact hm) < m * N / r := by
              rcases hk with ⟨m, hmk, hmr, hm_lt⟩
              have hne : m ≠ k := fun heq => by subst heq; exact hlt_k hm_lt
              exact ⟨m, by omega, hmr, hm_lt⟩
            obtain ⟨m, hmk, hmr, hm_lt, hmax⟩ := ih hk_lt
            refine ⟨m, by omega, hmr, hm_lt, fun m' hm1 hm2 hm'r => ?_⟩
            by_cases hm'k : m' = k
            · subst hm'k
              have hle' := hle_ind m' (by rw [oneIndices_length, hd_ones]; exact hm'r)
              rw [dStar_oneIndices_eq N r m' hr (by omega) hm'r] at hle'
              omega
            · exact hmax m' hm1 (by omega) hm'r
        · have hk_lt : ∃ m, m < k ∧ ∃ hm : m < r,
              (oneIndices d)[m]'(by rw [oneIndices_length, hd_ones]; exact hm) < m * N / r := by
            rcases hk with ⟨m, hmk, hmr, hm_lt⟩
            exact ⟨m, by omega, hmr, hm_lt⟩
          obtain ⟨m, hmk, hmr, hm_lt, hmax⟩ := ih hk_lt
          exact ⟨m, by omega, hmr, hm_lt, fun m' hm1 hm2 hm'r => hmax m' hm1 (by omega) hm'r⟩
    rcases aux r (by rcases hex_lt with ⟨m, hmr, hmlt⟩; exact ⟨m, hmr, hmr, hmlt⟩) with
      ⟨m, _, hmr, hmlt, hmax⟩
    exact ⟨m, hmr, hmlt, fun m' hm1 hm2 => hmax m' hm1 hm2 hm2⟩
  obtain ⟨m, hmr, hm_lt, hm_max⟩ := hex_max
  have hm_len : m < (oneIndices d).length := by rw [oneIndices_length, hd_ones]; exact hmr
  obtain ⟨hp_lt, hp_true, hp_t0, hp_t1⟩ := oneIndices_take_spec d m hm_len
  let p := (oneIndices d)[m]
  have hp_N : p < N := by rw [hd_len] at hp_lt; exact hp_lt
  have hp1_N : p + 1 < N := by
    have h1 : p + 1 ≤ m * N / r := hm_lt
    have h2 : m * N / r < N := by
      have : m * N < r * N := Nat.mul_lt_mul_of_pos_right hmr hN
      exact Nat.div_lt_of_lt_mul this
    omega
  have hp1_false : d[p + 1]'(by rw [hd_len]; exact hp1_N) = false := by
    by_cases hm_last : m + 1 < r
    · have hm1_eq := hm_max (m + 1) (by omega) hm_last
      have hstar_step : m * N / r + 1 ≤ (m + 1) * N / r := by
        have hmul : (m * N / r + 1) * r ≤ (m + 1) * N := by
          have hdiv := Nat.div_add_mod (m * N) r
          have hmod := Nat.mod_lt (m * N) hr
          rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm (m * N / r) r]
          omega
        exact (Nat.le_div_iff_mul_le hr).mpr hmul
      have hm1_len : m + 1 < (oneIndices d).length := by rw [oneIndices_length, hd_ones]; exact hm_last
      have hp_lt_next : p + 1 < (oneIndices d)[m + 1]'hm1_len := by
        rw [hm1_eq]; omega
      obtain ⟨_, _, ht0', _⟩ := oneIndices_take_spec d (m + 1) hm1_len
      change ones (d.take p) = m at hp_t0
      change ones (d.take (p + 1)) = m + 1 at hp_t1
      let q_next := (oneIndices d)[m + 1]'hm1_len
      have hq_lt : q_next < d.length := (oneIndices_take_spec d (m + 1) hm1_len).1
      have htake_le : ones (d.take (p + 2)) ≤ ones (d.take q_next) := by
        have hsp : d.take q_next = d.take (p + 2) ++ (d.drop (p + 2)).take (q_next - (p + 2)) := by
          apply List.ext_getElem
          · simp [List.length_take, List.length_drop]; omega
          · intro j hj1 hj2
            rw [List.getElem_take]
            by_cases hj : j < p + 2
            · rw [List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
            · rw [List.getElem_append_right (by simp [List.length_take]; omega)]
              simp only [List.length_take]
              rw [List.getElem_take, List.getElem_drop]
              congr 1; simp [Nat.min_eq_left (by rw [hd_len]; omega : p + 2 ≤ d.length)]; omega
        rw [hsp, ones_append]; omega
      have ht0'' : ones (d.take q_next) = m + 1 := ht0'
      have htake2 : d.take (p + 2) = d.take (p + 1) ++ [d[p + 1]'(by rw [hd_len]; exact hp1_N)] := by
        apply List.ext_getElem
        · simp [List.length_take, hd_len]; omega
        · intro j hj1 hj2
          rw [List.getElem_take]
          by_cases hjp : j < p + 1
          · rw [List.getElem_append_left (by simp [List.length_take, hd_len]; omega), List.getElem_take]
          · have hjeq : j = p + 1 := by simp [List.length_take, hd_len] at hj1; omega
            subst hjeq
            rw [List.getElem_append_right (by simp [List.length_take, hd_len]; omega)]
            simp [List.length_take, hd_len, show min (p + 1) N = p + 1 by omega]
      rw [htake2, ones_append, hp_t1] at htake_le
      cases hbit : d[p + 1]'(by rw [hd_len]; exact hp1_N)
      · rfl
      · rw [hbit] at htake_le
        have : ones [true] = 1 := by decide
        rw [this] at htake_le
        omega
    · have hm_eq : m + 1 = r := by omega
      have htake2 : d.take (p + 2) = d.take (p + 1) ++ [d[p + 1]'(by rw [hd_len]; exact hp1_N)] := by
        apply List.ext_getElem
        · simp [List.length_take, hd_len]; omega
        · intro j hj1 hj2
          rw [List.getElem_take]
          by_cases hjp : j < p + 1
          · rw [List.getElem_append_left (by simp [List.length_take, hd_len]; omega), List.getElem_take]
          · have hjeq : j = p + 1 := by simp [List.length_take, hd_len] at hj1; omega
            subst hjeq
            rw [List.getElem_append_right (by simp [List.length_take, hd_len]; omega)]
            simp [List.length_take, hd_len, show min (p + 1) N = p + 1 by omega]
      have hsp : d = d.take (p + 2) ++ d.drop (p + 2) := (List.take_append_drop (p + 2) d).symm
      have ho : ones d = ones (d.take (p + 2)) + ones (d.drop (p + 2)) := by
        conv => lhs; rw [hsp, ones_append]
      rw [htake2, ones_append, hp_t1, hd_ones, hm_eq] at ho
      cases hbit : d[p + 1]'(by rw [hd_len]; exact hp1_N)
      · rfl
      · rw [hbit] at ho
        have : ones [true] = 1 := by decide
        rw [this] at ho
        omega
  let d1 := d.take p
  let d2 := d.drop (p + 2)
  have hd1_len : d1.length = p := by simp [d1, List.length_take, hd_len]; omega
  have hd_split : d = d1 ++ [true, false] ++ d2 := by
    apply List.ext_getElem
    · simp [d1, d2, List.length_take, List.length_drop, hd_len]; omega
    · intro j hj1 hj2
      have hlen12 : (d1 ++ [true, false]).length = p + 2 := by simp [hd1_len]
      by_cases hjp2_lt : j < p + 2
      · rw [List.getElem_append_left (by rw [hlen12]; exact hjp2_lt)]
        by_cases hjp : j < p
        · rw [List.getElem_append_left (by rw [hd1_len]; exact hjp), List.getElem_take]
        · rw [List.getElem_append_right (by rw [hd1_len]; omega)]
          simp only [hd1_len]
          by_cases hjp1 : j = p
          · subst hjp1; simp [Nat.sub_self, hp_true]
          · have hjeq : j = p + 1 := by omega
            subst hjeq
            have : p + 1 - p = 1 := by omega
            simp [this, hp1_false]
      · rw [List.getElem_append_right (by rw [hlen12]; omega)]
        simp only [hlen12]
        dsimp only [d2]
        rw [List.getElem_drop]
        congr 1; omega
  let d' := d1 ++ [false, true] ++ d2
  have hd'_len : d'.length = N := by
    have : d.length = (d1 ++ [true, false] ++ d2).length := congrArg List.length hd_split
    simp only [d', List.length_append, List.length_cons, List.length_nil] at this ⊢
    omega
  have hd'_ones : ones d' = r := by
    have : ones d = ones (d1 ++ [true, false] ++ d2) := congrArg ones hd_split
    dsimp only [d']
    simp only [ones_append] at this ⊢
    have h1 : ones [true, false] = 1 := by decide
    have h2 : ones [false, true] = 1 := by decide
    omega
  have hran' : ∀ t : Nat, t ≤ N → r * t ≤ N * ones (d'.take t) := by
    intro t ht
    by_cases ht_eq : t = p + 1
    · subst ht_eq
      have htake_d1 : d'.take (p + 1) = d1 ++ [false] := by
        have : d' = d1 ++ [false] ++ ([true] ++ d2) := by simp [d']
        rw [this, List.take_append_of_le_length (by simp [hd1_len])]
        have hlen1 : (d1 ++ [false]).length = p + 1 := by simp [hd1_len]
        rw [← hlen1, List.take_length]
      rw [htake_d1, ones_append]
      have ho0 : ones [false] = 0 := by decide
      have hd1_ones : ones d1 = m := hp_t0
      simp only [ho0, hd1_ones, Nat.add_zero]
      have hp_le : p + 1 ≤ m * N / r := hm_lt
      have hmul : r * (p + 1) ≤ r * (m * N / r) := Nat.mul_le_mul_left r hp_le
      rw [Nat.mul_comm N m]
      exact Nat.le_trans hmul (Nat.mul_div_le (m * N) r)
    · have htake_eq : ones (d'.take t) = ones (d.take t) := by
        by_cases hltp : t ≤ p
        · have h1 : d'.take t = d1.take t := by
            dsimp only [d']
            rw [List.append_assoc, List.take_append_of_le_length (by rw [hd1_len]; exact hltp)]
          have h2 : d.take t = d1.take t := by
            rw [hd_split, List.append_assoc, List.take_append_of_le_length (by rw [hd1_len]; exact hltp)]
          rw [h1, h2]
        · have hge : p + 2 ≤ t := by omega
          have h1 : d'.take t = d1 ++ [false, true] ++ d2.take (t - (p + 2)) := by
            have hlen12 : (d1 ++ [false, true]).length = p + 2 := by simp [hd1_len]
            have ht_eq : t = (d1 ++ [false, true]).length + (t - (p + 2)) := by omega
            dsimp only [d']
            conv => lhs; arg 1; rw [ht_eq]
            rw [List.take_append]
          have h2 : d.take t = d1 ++ [true, false] ++ d2.take (t - (p + 2)) := by
            have hlen12 : (d1 ++ [true, false]).length = p + 2 := by simp [hd1_len]
            have ht_eq : t = (d1 ++ [true, false]).length + (t - (p + 2)) := by omega
            conv => lhs; rw [hd_split]; arg 1; rw [ht_eq]
            rw [List.take_append]
          rw [h1, h2, ones_append, ones_append, ones_append, ones_append]
          have ho1 : ones [false, true] = 1 := by decide
          have ho2 : ones [true, false] = 1 := by decide
          omega
      rw [htake_eq]
      exact hran t ht
  have hphi_dec : phiIdx N r d' + 1 = phiIdx N r d := by
    have hset : oneIndices d' = (oneIndices d).set m (p + 1) := by
      have ho_d1 : ones d1 = m := hp_t0
      have hsw := swap_10_to_01_oneIndices d1 d2
      rw [← hd_split, ho_d1, hd1_len] at hsw
      exact hsw
    have haux_dec : ∀ (is star : List Nat) (idx : Nat)
        (hidx : idx < is.length) (hlen : is.length = star.length),
        (is[idx] < star[idx]'(by omega)) →
        phiIdxAux (is.set idx (is[idx] + 1)) star + 1 = phiIdxAux is star := by
      intro is
      induction is with
      | nil => intro _ idx hidx; simp at hidx
      | cons a rest ih =>
        intro star idx hidx hlen hlt
        cases star with
        | nil => simp at hlen
        | cons b srest =>
          cases idx with
          | zero =>
            simp only [List.set_cons_zero, phiIdxAux, List.getElem_cons_zero] at hlt ⊢
            omega
          | succ idx' =>
            simp only [List.length_cons] at hlen hidx
            simp only [List.set_cons_succ, phiIdxAux, List.getElem_cons_succ] at hlt ⊢
            have hrec := ih srest idx' (by omega) (by omega) hlt
            omega
    unfold phiIdx
    rw [hset]
    exact haux_dec (oneIndices d) (oneIndices (dStar N r)) m hm_len hlen_eq (by
      rw [dStar_oneIndices_eq N r m hr (by omega) hmr]; exact hm_lt)
  have hC_inc : wordC d' = wordC d + 2 ^ d1.length * 3 ^ ones d2 := by
    calc wordC d' = wordC (d1 ++ [false, true] ++ d2) := rfl
      _ = wordC (d1 ++ [true, false] ++ d2) + 2 ^ d1.length * 3 ^ ones d2 := wordC_swap d1 d2
      _ = wordC d + 2 ^ d1.length * 3 ^ ones d2 := by rw [← hd_split]
  exact ⟨d1, d2, hd_split, hd'_len, hd'_ones, hran', hphi_dec, hC_inc⟩

/-- **Theorem R7a (`christoffel_xmin_bound`, Tier 1, Novelty `(d)` given R5)**. -/
theorem christoffel_xmin_bound (N r xmin : Nat) (hr : 1 ≤ r) (hrN : r < N)
    (d : List Bool) (hd_len : d.length = N) (hd_ones : ones d = r)
    (hle : (2 ^ N - 3 ^ r) * xmin ≤ wordCMin d) :
    (2 ^ N - 3 ^ r) * xmin ≤ wordC (dStar N r) :=
  Nat.le_trans hle (wordCMin_le_dStar N r hr hrN d hd_len hd_ones)

private theorem pow_lt_pow_left_s19 {a b n : Nat} (hlt : a < b) (hn : 1 ≤ n) : a ^ n < b ^ n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simpa using hlt
    | succ k =>
      have hm := ih (by omega)
      rw [Nat.pow_succ a (k + 1), Nat.pow_succ b (k + 1)]
      have hpos : 0 < b ^ (k + 1) := Nat.pow_pos (by omega)
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right a (Nat.le_of_lt hm))
        (Nat.mul_lt_mul_of_pos_left hlt hpos)

private theorem lt_of_pow_lt_pow_s19 {a b n : Nat} (_hn : 1 ≤ n) (h : a ^ n < b ^ n) : a < b := by
  apply Classical.byContradiction
  intro hge
  have hle : b ≤ a := by omega
  have : b ^ n ≤ a ^ n := Nat.pow_le_pow_left hle n
  omega

/-- **Theorem R7b (`three_mul_Cmin_lt`, Tier 1, Novelty `(d)` given R5)**:
    Pure-`Nat` bound `3 * wordC (dStar N r) < r * 2 ^ N` (zero real logs). -/
theorem three_mul_Cmin_lt (N r : Nat) (hr : 1 ≤ r) (hrN : r < N) (h3lt2 : 3 ^ r < 2 ^ N) :
    3 * wordC (dStar N r) < r * 2 ^ N := by
  have hN : 1 ≤ N := by omega
  have hterm : ∀ m : Nat, m < r → 3 * (2 ^ (m * N / r) * 3 ^ (r - 1 - m)) < 2 ^ N := by
    intro m hm
    apply lt_of_pow_lt_pow_s19 hr
    have hr_sub : 1 ≤ r - m := by omega
    have hpow_lt : (3 ^ r) ^ (r - m) < (2 ^ N) ^ (r - m) := pow_lt_pow_left_s19 h3lt2 hr_sub
    have hmul_div : r * (m * N / r) ≤ m * N := Nat.mul_div_le (m * N) r
    have h2le : 2 ^ (r * (m * N / r)) ≤ 2 ^ (m * N) := Nat.pow_le_pow_right (by decide) hmul_div
    have hLHS : (3 * (2 ^ (m * N / r) * 3 ^ (r - 1 - m))) ^ r =
        2 ^ (r * (m * N / r)) * (3 ^ r) ^ (r - m) := by
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul 2, ← Nat.pow_mul 3]
      have h3 : 3 ^ r * 3 ^ ((r - 1 - m) * r) = (3 ^ r) ^ (r - m) := by
        rw [← Nat.pow_mul 3, ← Nat.pow_add]
        congr 1
        have h1 : 1 + (r - 1 - m) = r - m := by omega
        calc r + (r - 1 - m) * r = 1 * r + (r - 1 - m) * r := by rw [Nat.one_mul]
          _ = (1 + (r - 1 - m)) * r := (Nat.add_mul _ _ _).symm
          _ = r * (r - m) := by rw [h1, Nat.mul_comm]
      calc 3 ^ r * (2 ^ (m * N / r * r) * 3 ^ ((r - 1 - m) * r))
          = 2 ^ (r * (m * N / r)) * (3 ^ r * 3 ^ ((r - 1 - m) * r)) := by
              rw [Nat.mul_comm (m * N / r) r]; ac_rfl
        _ = 2 ^ (r * (m * N / r)) * (3 ^ r) ^ (r - m) := by rw [h3]
    have hRHS : (2 ^ N) ^ r = 2 ^ (m * N) * (2 ^ N) ^ (r - m) := by
      rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
      congr 1
      have : m + (r - m) = r := by omega
      rw [Nat.mul_comm m N, ← Nat.mul_add, this, Nat.mul_comm]
    rw [hLHS, hRHS]
    have h1 : 2 ^ (r * (m * N / r)) * (3 ^ r) ^ (r - m) ≤ 2 ^ (m * N) * (3 ^ r) ^ (r - m) :=
      Nat.mul_le_mul_right _ h2le
    have h2 : 2 ^ (m * N) * (3 ^ r) ^ (r - m) < 2 ^ (m * N) * (2 ^ N) ^ (r - m) :=
      Nat.mul_lt_mul_of_pos_left hpow_lt (Nat.pow_pos (by decide))
    exact Nat.lt_of_le_of_lt h1 h2
  have hsum : ∀ k : Nat, k ≤ r →
      3 * sumPow2Pow3 ((oneIndices (dStar N r)).drop (r - k)) ≤ k * 2 ^ N ∧
      (1 ≤ k → 3 * sumPow2Pow3 ((oneIndices (dStar N r)).drop (r - k)) < k * 2 ^ N) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hlen : (oneIndices (dStar N r)).length = r := by
        rw [oneIndices_length, dStar_ones N r hN (by omega)]
      have hdrop : (oneIndices (dStar N r)).drop r = [] := by
        have h := List.drop_length (oneIndices (dStar N r))
        rwa [hlen] at h
      rw [Nat.sub_zero, hdrop, sumPow2Pow3]
      simp
    | succ k ih =>
      intro hk
      have hlen : (oneIndices (dStar N r)).length = r := by
        rw [oneIndices_length, dStar_ones N r hN (by omega)]
      let m := r - (k + 1)
      have hm_lt : m < r := by omega
      have hcons : (oneIndices (dStar N r)).drop m =
          (oneIndices (dStar N r))[m]'(by rw [hlen]; exact hm_lt) ::
            (oneIndices (dStar N r)).drop (r - k) := by
        have hsucc : m + 1 = r - k := by omega
        rw [← hsucc]
        exact List.drop_eq_getElem_cons (by rw [hlen]; exact hm_lt)
      have hdrop_len : ((oneIndices (dStar N r)).drop (r - k)).length = k := by
        rw [List.length_drop, hlen]; omega
      rw [hcons, sumPow2Pow3, hdrop_len, dStar_oneIndices_eq N r m hr (by omega) hm_lt]
      have hsub := ih (by omega)
      have hrm : r - 1 - m = k := by omega
      have ht := hterm m hm_lt
      rw [hrm] at ht
      rw [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.add_comm (k * 2 ^ N) (2 ^ N)]
      constructor
      · omega
      · intro _; omega
  have hfin := (hsum r (Nat.le_refl r)).2 hr
  simp only [Nat.sub_self, List.drop_zero, ← wordC_eq_sumOneIndices] at hfin
  exact hfin

/-- **Theorem R7c (`pow2_mul_Cmin_pow_le`, Tier 1, Novelty `(d)`)**:
    Pure-`Nat` sharpened polynomial bound `2^N * C_min(d)^r ≤ (3 * C_min(d) + Δ)^r`
    proved via stepwise telescoping without real `r`-th roots. -/
theorem pow2_mul_Cmin_pow_le (N r : Nat) (hr : 1 ≤ r) (hrN : r < N) (h3lt2 : 3 ^ r < 2 ^ N)
    (d : List Bool) (hd_len : d.length = N) (hd_ones : ones d = r) :
    2 ^ N * (wordCMin d) ^ r ≤ (3 * wordCMin d + (2 ^ N - 3 ^ r)) ^ r := by
  have hN : 1 ≤ N := by omega
  let Cmin := wordCMin d
  let D := 2 ^ N - 3 ^ r
  have hstep : ∀ k : Nat,
      (d[k % N]'(by rw [hd_len]; exact Nat.mod_lt k hN) = false →
        2 * wordC (rotL (k + 1) d) = wordC (rotL k d)) ∧
      (d[k % N]'(by rw [hd_len]; exact Nat.mod_lt k hN) = true →
        2 * wordC (rotL (k + 1) d) = 3 * wordC (rotL k d) + D) := by
    intro k
    have hk_ne : (rotL k d).length ≠ 0 := by rw [rotL_length, hd_len]; omega
    have hcons_ex : ∃ hd tl, rotL k d = hd :: tl := by
      cases h : rotL k d with
      | nil => exfalso; rw [h] at hk_ne; simp at hk_ne
      | cons hd tl => exact ⟨hd, tl, rfl⟩
    obtain ⟨hd, tl, hcons⟩ := hcons_ex
    have hhead : hd = d[k % N]'(by rw [hd_len]; exact Nat.mod_lt k hN) := by
      have h0 : (rotL k d)[0]'(Nat.pos_of_ne_zero hk_ne) = hd := by simp [hcons]
      rw [← h0, rotL_getElem k d 0 (Nat.pos_of_ne_zero hk_ne)]
      simp only [hd_len, Nat.add_zero]
    have hnext : rotL (k + 1) d = tl ++ [hd] := by
      have h1 : rotL (k + 1) d = rotL 1 (rotL k d) := (rotL_add 1 k d).symm
      rw [h1, hcons]
      have hlen1 : 1 < (hd :: tl).length ∨ (hd :: tl).length = 1 := by
        have : (hd :: tl).length = N := by rw [← hcons, rotL_length, hd_len]
        omega
      rcases hlen1 with hgt1 | heq1
      · unfold rotL
        have hlen_c : (hd :: tl).length ≠ 0 := by simp
        simp only [hlen_c, ↓reduceIte, List.length_cons]
        have hm : 1 % (tl.length + 1) = 1 := Nat.mod_eq_of_lt (by simp at hgt1; omega)
        rw [hm]
        simp
      · have htl_len : (hd :: tl).length = tl.length + 1 := rfl
        have htail_nil : tl = [] := List.length_eq_zero.mp (by omega)
        rw [htail_nil]
        unfold rotL
        simp
    constructor
    · intro hf
      rw [hf] at hhead
      rw [hhead] at hcons hnext
      rw [hnext, hcons, wordC_rotL_false]
    · intro ht
      rw [ht] at hhead
      rw [hhead] at hcons hnext
      have hones_tail : ones tl + 1 = r := by
        have ho := ones_rotL k d
        rw [hcons, ones] at ho
        omega
      have hlen_tail : tl.length + 1 = N := by
        have hl := rotL_length k d
        rw [hcons, List.length_cons] at hl
        omega
      have hrot := wordC_rotL_true tl
      rw [hones_tail, hlen_tail, ← hcons, ← hnext] at hrot
      dsimp only [D]
      omega
  have htel : ∀ t : Nat, t ≤ N →
      2 ^ t * Cmin ^ ones (d.take t) * wordC (rotL t d) ≤
        (3 * Cmin + D) ^ ones (d.take t) * wordC d := by
    intro t
    induction t with
    | zero =>
      intro _
      simp [ones, rotL_zero]
    | succ t ih =>
      intro ht
      have ht_le : t ≤ N := by omega
      have hprev := ih ht_le
      have htm : t % N = t := Nat.mod_eq_of_lt (by omega)
      have htake : d.take (t + 1) = d.take t ++ [d[t]'(by rw [hd_len]; omega)] := by
        apply List.ext_getElem
        · simp [List.length_take, hd_len]; omega
        · intro j hj1 hj2
          rw [List.getElem_take]
          by_cases hjt : j < t
          · rw [List.getElem_append_left (by simp [List.length_take, hd_len]; omega), List.getElem_take]
          · have hjeq : j = t := by simp [List.length_take, hd_len] at hj1; omega
            have hidx : j - (d.take t).length = 0 := by simp [List.length_take, hd_len]; omega
            rw [List.getElem_append_right (by simp [List.length_take, hd_len]; omega)]
            simp [hidx, hjeq]
      have hst := hstep t
      simp only [htm] at hst
      cases hbit : d[t]'(by rw [hd_len]; omega)
      · have hone_eq : ones (d.take (t + 1)) = ones (d.take t) := by
          rw [htake, ones_append]; simp [hbit, ones]
        rw [hone_eq, Nat.pow_succ 2 t]
        have hre : 2 ^ t * 2 * Cmin ^ ones (d.take t) * wordC (rotL (t + 1) d) =
            2 ^ t * Cmin ^ ones (d.take t) * (2 * wordC (rotL (t + 1) d)) := by ac_rfl
        rw [hre, hst.1 hbit]
        exact hprev
      · have hone_eq : ones (d.take (t + 1)) = ones (d.take t) + 1 := by
          rw [htake, ones_append]; simp [hbit, ones]
        rw [hone_eq, Nat.pow_succ 2 t, Nat.pow_succ Cmin, Nat.pow_succ (3 * Cmin + D)]
        have hcmin_le : Cmin ≤ wordC (rotL t d) := wordCMin_le d t
        have hstep_ineq : Cmin * (2 * wordC (rotL (t + 1) d)) ≤ (3 * Cmin + D) * wordC (rotL t d) := by
          rw [hst.2 hbit, Nat.mul_add, Nat.add_mul]
          have h1 : Cmin * D ≤ D * wordC (rotL t d) := by
            rw [Nat.mul_comm Cmin D]; exact Nat.mul_le_mul_left D hcmin_le
          have h2 : Cmin * (3 * wordC (rotL t d)) = 3 * Cmin * wordC (rotL t d) := by ac_rfl
          omega
        have hre1 : 2 ^ t * 2 * (Cmin ^ ones (d.take t) * Cmin) * wordC (rotL (t + 1) d) =
            2 ^ t * Cmin ^ ones (d.take t) * (Cmin * (2 * wordC (rotL (t + 1) d))) := by ac_rfl
        have hre2 : (3 * Cmin + D) ^ ones (d.take t) * (3 * Cmin + D) * wordC d =
            (3 * Cmin + D) * ((3 * Cmin + D) ^ ones (d.take t) * wordC d) := by ac_rfl
        rw [hre1, hre2]
        have hm1 : 2 ^ t * Cmin ^ ones (d.take t) * (Cmin * (2 * wordC (rotL (t + 1) d))) ≤
            2 ^ t * Cmin ^ ones (d.take t) * ((3 * Cmin + D) * wordC (rotL t d)) :=
          Nat.mul_le_mul_left _ hstep_ineq
        have hre3 : 2 ^ t * Cmin ^ ones (d.take t) * ((3 * Cmin + D) * wordC (rotL t d)) =
            (3 * Cmin + D) * (2 ^ t * Cmin ^ ones (d.take t) * wordC (rotL t d)) := by ac_rfl
        rw [hre3] at hm1
        exact Nat.le_trans hm1 (Nat.mul_le_mul_left _ hprev)
  have hfin := htel N (Nat.le_refl N)
  rw [← hd_len, List.take_length, hd_ones] at hfin
  have hrotN : rotL N d = d := by
    rw [← hd_len, ← rotL_mod d.length d, Nat.mod_self, rotL_zero]
  rw [hd_len, hrotN] at hfin
  have hc0_pos : 0 < wordC d := by
    rw [wordC_eq_sumOneIndices]
    have hne : oneIndices d ≠ [] := by
      intro hnil
      have := oneIndices_length d
      rw [hnil, hd_ones] at this
      simp at this
      omega
    cases his : oneIndices d with
    | nil => exact absurd his hne
    | cons i rest =>
      simp only [sumPow2Pow3]
      have h2p : 0 < 2 ^ i := Nat.pow_pos (by decide)
      have h3p : 0 < 3 ^ rest.length := Nat.pow_pos (by decide)
      have hmul_p : 0 < 2 ^ i * 3 ^ rest.length := Nat.mul_pos h2p h3p
      omega
  rw [Nat.mul_comm _ (wordC d), Nat.mul_comm _ (wordC d)] at hfin
  exact Nat.le_of_mul_le_mul_left hfin hc0_pos

/-- **Theorem R8a (`validChain_wordC_eq`, Tier 1, Novelty `(d)`)**:
    Bridge between `BlockCircuit.ValidChain`, `wordOfBlocks`, and `wordC`. -/
theorem validChain_wordC_eq {b0 : Block} {bs : List Block}
    (hu0 : 1 ≤ b0.u) (hcyc : ValidChain (b0 :: bs) b0.r b0.u) :
    let d := wordOfBlocks (b0 :: bs)
    d.length = sumRE (b0 :: bs) ∧
    ones d = sumR (b0 :: bs) ∧
    (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) * (2 ^ b0.r * b0.u - 1) = wordC d := by
  have hmaster := m_block_cramer_master b0 bs hcyc
  have hweq := m_block_wave_sum_cycle_eq b0 bs hu0 hcyc
  have hwc := waveSum_eq_wordC (b0 :: bs)
  refine ⟨wordOfBlocks_length (b0 :: bs), ones_wordOfBlocks (b0 :: bs), ?_⟩
  rw [← hwc, Nat.mul_sub_right_distrib]
  have hle : 3 ^ sumR (b0 :: bs) * (2 ^ b0.r * b0.u - 1) ≤
      2 ^ sumRE (b0 :: bs) * (2 ^ b0.r * b0.u - 1) :=
    Nat.mul_le_mul_right _ (Nat.le_of_lt hmaster.2)
  omega

private theorem iterT_add_s19 (a b n : Nat) : iterT (a + b) n = iterT b (iterT a n) := by
  induction a generalizing n with
  | zero => simp [iterT]
  | succ a ih => rw [Nat.succ_add, iterT, iterT, ih]

private theorem iterT_mod_cyc {k n : Nat} (_hk : 1 ≤ k) (hcyc : iterT k n = n) :
    ∀ t : Nat, iterT t n = iterT (t % k) n := by
  intro t
  have hq : ∀ q : Nat, iterT (q * k) n = n := by
    intro q
    induction q with
    | zero => simp [iterT]
    | succ q ih => rw [Nat.succ_mul, iterT_add_s19, ih, hcyc]
  have ht : t = (t / k) * k + t % k := by
    have := Nat.div_add_mod t k; rw [Nat.mul_comm] at this; exact this.symm
  conv => lhs; rw [ht, iterT_add_s19, hq]

/-- **Theorem R8b (`cycle_rotL_trajectory`, Tier 1, Novelty `(d)`)**:
    Exact rotation-trajectory bridge for any cycle `iterT k n = n`. -/
theorem cycle_rotL_trajectory (n k j : Nat) (hk : 1 ≤ k) (hcyc : iterT k n = n) :
    parityWord k (iterT j n) = rotL j (parityWord k n) ∧
    (2 ^ k - 3 ^ oddCount k n) * iterT j n = wordC (rotL j (parityWord k n)) := by
  have hpar_eq : parityWord k (iterT j n) = rotL j (parityWord k n) := by
    have hbit : ∀ (m a t : Nat) (ht : t < m),
        (parityWord m a)[t]'(by rw [parityWord_length]; exact ht) =
          decide (parity t a = 1) := by
      intro m
      induction m with
      | zero => intro _ t ht; omega
      | succ m ih =>
        intro a t ht
        simp only [parityWord]
        by_cases htm : t < m
        · rw [List.getElem_append_left (by rw [parityWord_length]; exact htm)]
          exact ih a t htm
        · have hteq : t = m := by omega
          have hlen_m : (parityWord m a).length = m := parityWord_length m a
          rw [List.getElem_append_right (by rw [hlen_m]; omega)]
          simp [hlen_m, hteq]
    apply List.ext_getElem
    · rw [parityWord_length, rotL_length, parityWord_length]
    · intro t ht1 ht2
      have htk : t < k := by rw [parityWord_length] at ht1; exact ht1
      rw [hbit k (iterT j n) t htk, rotL_getElem j (parityWord k n) t ht2]
      simp only [parityWord_length]
      rw [hbit k n ((j + t) % k) (Nat.mod_lt _ hk)]
      congr 1
      unfold parity
      rw [← iterT_add_s19 j t n, iterT_mod_cyc hk hcyc (j + t)]
  refine ⟨hpar_eq, ?_⟩
  have hcyc_j : iterT k (iterT j n) = iterT j n := by
    rw [← iterT_add_s19, Nat.add_comm j k, iterT_add_s19, hcyc]
  have hid := trajectory_identity k (iterT j n)
  rw [hcyc_j, ← wordC_eq_correctionTerm, hpar_eq] at hid
  have hS : oddCount k (iterT j n) = oddCount k n := by
    rw [← ones_parityWord, hpar_eq, ones_rotL, ones_parityWord]
  rw [hS] at hid
  have hle : 3 ^ oddCount k n * iterT j n ≤ 2 ^ k * iterT j n := by omega
  rw [Nat.mul_sub_right_distrib]
  omega

/-- **Theorem R8c (`cycle_xmin_le_christoffel`, Tier 1, Novelty `(d)`)**:
    Upper bound on `xmin` for any cycle via Christoffel extremality. -/
theorem cycle_xmin_le_christoffel {n k xmin : Nat}
    (hk : 1 ≤ k) (hS : 1 ≤ oddCount k n) (hS_lt : oddCount k n < k)
    (hcyc : iterT k n = n) (hmin : ∀ j < k, xmin ≤ iterT j n) :
    (2 ^ k - 3 ^ oddCount k n) * xmin ≤ wordC (dStar k (oddCount k n)) := by
  have hlen_pos : 0 < (parityWord k n).length := by rw [parityWord_length]; exact hk
  obtain ⟨j, hj_lt, hj_eq⟩ := exists_rotL_eq_wordCMin (parityWord k n) hlen_pos
  rw [parityWord_length] at hj_lt
  have hrot := (cycle_rotL_trajectory n k j hk hcyc).2
  rw [hj_eq] at hrot
  have hle_j : (2 ^ k - 3 ^ oddCount k n) * xmin ≤ wordCMin (parityWord k n) := by
    rw [← hrot]
    exact Nat.mul_le_mul_left _ (hmin j hj_lt)
  exact christoffel_xmin_bound k (oddCount k n) xmin hS hS_lt (parityWord k n)
    (parityWord_length k n) (ones_parityWord k n) hle_j

/-! ## Section 4: Knight Helpers & Balanced Complexity (`S19-S1-Helpers`, Tier 1, `(d)`) -/

/-- Definition 1.1: `(x0, N, r)` forms a Christoffel high cycle (`parityWord N x0` lies in the
    cyclic orbit of `dStar N r`). -/
def IsChristoffelHighCycle (N r x0 : Nat) : Prop :=
  1 ≤ r ∧ r < N ∧ 1 ≤ x0 ∧ iterT N x0 = x0 ∧ oddCount N x0 = r ∧
    IsInChristoffelOrbit N r (parityWord N x0)

private theorem wordC_repeatWord_mul (w : List Bool) (g : Nat) :
    wordC (repeatWord g w) * 2 ^ w.length + wordC w * 3 ^ (g * ones w) =
      wordC (repeatWord g w) * 3 ^ ones w + wordC w * 2 ^ (g * w.length) := by
  induction g with
  | zero =>
    simp [repeatWord, wordC, wordCAux]
  | succ g ih =>
    simp only [repeatWord]
    rw [wordC_append]
    have hlen_rep : (repeatWord g w).length = g * w.length := repeatWord_length g w
    have hones_rep : ones (repeatWord g w) = g * ones w := by
      clear ih
      induction g with
      | zero => simp [repeatWord, ones]
      | succ g ihg =>
        simp [repeatWord, ones_append, ihg (repeatWord_length g w), Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hones_rep]
    have hmul_eq : (3 ^ (g * ones w) * wordC w + 2 ^ w.length * wordC (repeatWord g w)) * 2 ^ w.length =
        3 ^ (g * ones w) * wordC w * 2 ^ w.length + 2 ^ w.length * (wordC (repeatWord g w) * 2 ^ w.length) := by
      rw [Nat.add_mul]; ac_rfl
    have hmul_eq2 : (3 ^ (g * ones w) * wordC w + 2 ^ w.length * wordC (repeatWord g w)) * 3 ^ ones w =
        3 ^ ((g + 1) * ones w) * wordC w + 2 ^ w.length * (wordC (repeatWord g w) * 3 ^ ones w) := by
      rw [Nat.add_mul]
      have h1 : 3 ^ (g * ones w) * wordC w * 3 ^ ones w = 3 ^ ((g + 1) * ones w) * wordC w := by
        rw [Nat.add_mul, Nat.one_mul, Nat.pow_add]; ac_rfl
      rw [h1]; ac_rfl
    rw [hmul_eq, hmul_eq2]
    have hih_scaled := congrArg (2 ^ w.length * ·) ih
    dsimp only at hih_scaled
    rw [Nat.mul_add, Nat.mul_add] at hih_scaled
    have hpow2 : 2 ^ w.length * (wordC w * 2 ^ (g * w.length)) =
        wordC w * 2 ^ ((g + 1) * w.length) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.pow_add]; ac_rfl
    have hpow3 : 2 ^ w.length * (wordC w * 3 ^ (g * ones w)) =
        3 ^ (g * ones w) * wordC w * 2 ^ w.length := by ac_rfl
    rw [hpow2, hpow3] at hih_scaled
    have hcomm : wordC w * 3 ^ ((g + 1) * ones w) = 3 ^ ((g + 1) * ones w) * wordC w := by ac_rfl
    rw [hcomm]
    omega

private theorem pow_lt_pow_right_base_lt {a b g : Nat} (_hg : 1 ≤ g) (hlt : a ^ g < b ^ g) : a < b := by
  apply Classical.byContradiction
  intro hge
  have hle : b ≤ a := by omega
  have : b ^ g ≤ a ^ g := Nat.pow_le_pow_left hle g
  omega

private theorem rotL_repeatWord (k g : Nat) (w : List Bool) (hw : 0 < w.length) (hg : 1 ≤ g) :
    rotL k (repeatWord g w) = repeatWord g (rotL k w) := by
  apply List.ext_getElem
  · rw [rotL_length, repeatWord_length, repeatWord_length, rotL_length]
  · intro j hj1 hj2
    have hlen : (repeatWord g w).length = g * w.length := repeatWord_length g w
    have hlen_pos : 0 < (repeatWord g w).length := by rw [hlen]; exact Nat.mul_pos hg hw
    rw [rotL_getElem k (repeatWord g w) j hj1]
    simp only [hlen]
    rw [repeatWord_getElem g w hw ((k + j) % (g * w.length)) (by rw [hlen]; exact Nat.mod_lt _ (Nat.mul_pos hg hw))]
    rw [repeatWord_getElem g (rotL k w) (by rw [rotL_length]; exact hw) j hj2]
    simp only [rotL_length]
    rw [rotL_getElem k w (j % w.length) (by rw [rotL_length]; exact Nat.mod_lt _ hw)]
    congr 1
    rw [Nat.mod_mod_of_dvd _ ⟨g, Nat.mul_comm _ _⟩]
    rw [Nat.add_mod k j w.length, Nat.add_mod k (j % w.length) w.length, Nat.mod_mod]

private theorem dStar_gcd_prim_period (N' r' p : Nat) (_hr' : 1 ≤ r') (hrN' : r' < N')
    (hcop : Nat.gcd N' r' = 1) (hp1 : 1 ≤ p) (hpN : p < N')
    (hrot : rotL p (dStar N' r') = dStar N' r') : False := by
  let h := Nat.gcd p N'
  have hh_pos : 0 < h := Nat.gcd_pos_of_pos_right p (by omega)
  have hh_le_p : h ≤ p := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left p N')
  have hh_lt : h < N' := by omega
  let M := N' / h
  have hNh : N' = M * h := by
    have := Nat.mul_div_cancel' (Nat.gcd_dvd_right p N'); rw [Nat.mul_comm] at this; exact this.symm
  have hM2 : 2 ≤ M := by
    match hM : M with
    | 0 =>
      rw [Nat.zero_mul] at hNh; rw [hNh] at hh_lt
      exact False.elim (Nat.not_lt_zero _ hh_lt)
    | 1 =>
      rw [Nat.one_mul] at hNh; rw [hNh] at hh_lt
      exact False.elim (Nat.lt_irrefl _ hh_lt)
    | _ + 2 => omega
  -- Bezout: obtain a such that (a * p) % N' = h
  obtain ⟨x, y, hxy⟩ := gcd_bezout_s19 N' p
  have hgcd_comm : Nat.gcd p N' = h := rfl
  rw [hgcd_comm] at hxy
  let aInt := (x % (N' : Int) + (N' : Int)) % (N' : Int)
  have ha_ge : 0 ≤ aInt := Int.emod_nonneg _ (by omega)
  let a := aInt.natAbs
  have ha_mod : (a * p) % N' = h := by
    have ha_val : (a : Int) = aInt := Int.natAbs_of_nonneg ha_ge
    have hmod_int : ((a * p : Nat) : Int) % (N' : Int) = (h : Int) := by
      rw [Int.natCast_mul, ha_val]
      have ham : aInt % (N' : Int) = x % (N' : Int) := by
        dsimp only [aInt]
        have hemm : ∀ z : Int, (z % (N' : Int)) % (N' : Int) = z % (N' : Int) :=
          fun z => Int.emod_emod_of_dvd z (Int.dvd_refl _)
        rw [hemm, Int.add_emod, Int.emod_self, Int.add_zero, hemm, hemm]
      rw [Int.mul_emod, ham, ← Int.mul_emod]
      have hxp : x * (p : Int) = (h : Int) - (N' : Int) * y := by
        rw [Int.mul_comm x (p : Int)]; omega
      rw [hxp, Int.sub_emod, Int.mul_emod_right, Int.sub_zero,
          Int.emod_emod_of_dvd _ (Int.dvd_refl _), Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  have hrot_mul : ∀ m : Nat, rotL (m * p) (dStar N' r') = dStar N' r' := by
    intro m
    induction m with
    | zero => simp [rotL_zero]
    | succ m ihm =>
      rw [Nat.succ_mul, ← rotL_add, ihm, hrot]
  have hrot_h : rotL h (dStar N' r') = dStar N' r' := by
    have h1 := hrot_mul a
    have hmod_rot : ∀ x : Nat, rotL (x % N') (dStar N' r') = rotL x (dStar N' r') := fun x => by
      conv => lhs; arg 1; rw [← dStar_length N' r']
      exact rotL_mod x (dStar N' r')
    rw [← hmod_rot (a * p), ha_mod] at h1
    exact h1
  -- Hence dStar N' r' = repeatWord M ((dStar N' r').take h)
  have hrep : dStar N' r' = repeatWord M ((dStar N' r').take h) := by
    have hmod_rot : ∀ q : Nat, rotL (q * h) (dStar N' r') = dStar N' r' := by
      intro q
      induction q with
      | zero => simp [rotL_zero]
      | succ q ihq => rw [Nat.succ_mul, ← rotL_add, ihq, hrot_h]
    have htake_len : ((dStar N' r').take h).length = h := by
      rw [List.length_take, dStar_length]; exact Nat.min_eq_left (by omega)
    apply List.ext_getElem
    · rw [dStar_length, repeatWord_length, htake_len, hNh]
    · intro j hj1 hj2
      rw [repeatWord_getElem M ((dStar N' r').take h) (by rw [htake_len]; exact hh_pos) j hj2]
      simp only [htake_len]
      rw [List.getElem_take]
      have hdiv := Nat.div_add_mod j h
      have hj_eq : j = (j / h) * h + j % h := by rw [Nat.mul_comm] at hdiv; exact hdiv.symm
      have hrot_j := hmod_rot (j / h)
      have h1 : (rotL ((j / h) * h) (dStar N' r'))[j % h]'(by
          rw [rotL_length, dStar_length]; exact Nat.lt_trans (Nat.mod_lt j hh_pos) hh_lt) =
          (dStar N' r')[j % h]'(by rw [dStar_length]; exact Nat.lt_trans (Nat.mod_lt j hh_pos) hh_lt) := by
        simp [hrot_j]
      rw [rotL_getElem ((j / h) * h) (dStar N' r') (j % h) _] at h1
      simp only [dStar_length] at h1
      have hj_lt_N' : j < N' := by rw [dStar_length] at hj1; exact hj1
      have hmodN' : ((j / h) * h + j % h) % N' = j := by
        rw [← hj_eq, Nat.mod_eq_of_lt hj_lt_N']
      simp only [hmodN'] at h1
      exact h1
  have hones_rep : ones (dStar N' r') = M * ones ((dStar N' r').take h) := by
    have aux_ones : ∀ q : Nat, ones (repeatWord q ((dStar N' r').take h)) = q * ones ((dStar N' r').take h) := by
      intro q
      induction q with
      | zero => simp [repeatWord, ones]
      | succ q ihq => simp [repeatWord, ones_append, ihq, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    conv => lhs; rw [hrep, aux_ones]
  rw [dStar_ones N' r' (by omega) (by omega)] at hones_rep
  have hMdvdN : M ∣ N' := ⟨h, hNh⟩
  have hMdvdr : M ∣ r' := ⟨ones ((dStar N' r').take h), hones_rep⟩
  have hM_gcd : M ∣ Nat.gcd N' r' := Nat.dvd_gcd hMdvdN hMdvdr
  rw [hcop] at hM_gcd
  have hle1 : M ≤ 1 := Nat.le_of_dvd (by decide) hM_gcd
  omega

/-- **Theorem 1.2 (`knight_nonprimitive_reduction`, Tier 1, Novelty `(d)`)**:
    Reduces any Christoffel high cycle `(N, r)` (including `gcd(N, r) > 1`) to a primitive
    Christoffel high cycle `(N', r')` with `N' = N / gcd(N, r)`, `r' = r / gcd(N, r)`,
    `gcd(N', r') = 1`, `3^r' < 2^N'`, and distinct orbit iterates `∀ i < j < N', iterT i x0 ≠ iterT j x0`. -/
theorem knight_nonprimitive_reduction (N r x0 : Nat) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hchr : IsInChristoffelOrbit N r (parityWord N x0)) :
    let g := Nat.gcd N r
    let N' := N / g
    let r' := r / g
    1 ≤ r' ∧ r' < N' ∧ Nat.gcd N' r' = 1 ∧ 3 ^ r' < 2 ^ N' ∧
    iterT N' x0 = x0 ∧ oddCount N' x0 = r' ∧
    (∀ j < N', 2 ≤ iterT j x0) ∧
    IsInChristoffelOrbit N' r' (parityWord N' x0) ∧
    (∀ i j, i < j → j < N' → iterT i x0 ≠ iterT j x0) := by
  intro g N' r'
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right N (by omega)
  have hNg : N = g * N' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left N r)).symm
  have hrg : r = g * r' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right N r)).symm
  have hr'_pos : 1 ≤ r' := by
    rcases Nat.eq_zero_or_pos r' with h0 | hp
    · rw [h0, Nat.mul_zero] at hrg; omega
    · exact hp
  have hrN' : r' < N' := by
    apply Classical.byContradiction
    intro hge
    have : g * N' ≤ g * r' := Nat.mul_le_mul_left g (by omega)
    omega
  have hcop : Nat.gcd N' r' = 1 := gcd_div_coprime N r hr hrN
  have hx0_pos : 1 ≤ x0 := by
    have := hmin 0 (by omega)
    simpa [iterT] using (by omega : 1 ≤ iterT 0 x0)
  have h3lt2_N : 3 ^ r < 2 ^ N := by
    rw [← hodd]
    exact cycle_growth_bound hcyc (by omega)
  have h3lt2' : 3 ^ r' < 2 ^ N' := by
    apply pow_lt_pow_right_base_lt hg_pos
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm r' g, Nat.mul_comm N' g, ← hrg, ← hNg]
    exact h3lt2_N
  rcases hchr with ⟨k, hk_lt, hpw_eq⟩
  have hper := (dStar_periodic N r hr hrN).1
  have hd_rep := (dStar_periodic N r hr hrN).2
  let k' := k % N'
  have hk'_lt : k' < N' := Nat.mod_lt k (by omega)
  have hrot_rep : rotL k (dStar N r) = repeatWord g (rotL k' (dStar N' r')) := by
    rw [hd_rep, rotL_repeatWord k g (dStar N' r') (by rw [dStar_length]; omega) hg_pos]
    congr 1
    rw [← rotL_mod k (dStar N' r'), dStar_length]
  let w := rotL k' (dStar N' r')
  have hw_len : w.length = N' := by rw [rotL_length, dStar_length]
  have hw_ones : ones w = r' := by rw [ones_rotL, dStar_ones N' r' (by omega) (by omega)]
  have hpw_take : parityWord N' x0 = (parityWord N x0).take N' := by
    have hbit : ∀ (m a t : Nat) (ht : t < m),
        (parityWord m a)[t]'(by rw [parityWord_length]; exact ht) =
          decide (parity t a = 1) := by
      intro m
      induction m with
      | zero => intro _ t ht; omega
      | succ m ih =>
        intro a t ht
        simp only [parityWord]
        by_cases htm : t < m
        · rw [List.getElem_append_left (by rw [parityWord_length]; exact htm)]; exact ih a t htm
        · have hteq : t = m := by omega
          have hlen_m : (parityWord m a).length = m := parityWord_length m a
          rw [List.getElem_append_right (by rw [hlen_m]; omega)]
          simp [hlen_m, hteq]
    apply List.ext_getElem
    · rw [parityWord_length, List.length_take, parityWord_length]
      have : N' ≤ N := by rw [hNg]; exact Nat.le_mul_of_pos_left N' hg_pos
      exact (Nat.min_eq_left this).symm
    · intro j hj1 hj2
      have hle_N : N' ≤ N := by rw [hNg]; exact Nat.le_mul_of_pos_left N' hg_pos
      have hjN' : j < N' := by rw [parityWord_length] at hj1; exact hj1
      rw [List.getElem_take, hbit N' x0 j hjN', hbit N x0 j (Nat.lt_of_lt_of_le hjN' hle_N)]
  have hpw' : parityWord N' x0 = w := by
    rw [hpw_take, hpw_eq, hrot_rep]
    have htake_rep : (repeatWord g w).take N' = w := by
      have hg1 : g = (g - 1) + 1 := by omega
      conv => lhs; rw [hg1, repeatWord]
      rw [List.take_append_of_le_length (by rw [hw_len]; exact Nat.le_refl N')]
      rw [← hw_len, List.take_length]
    exact htake_rep
  have hodd' : oddCount N' x0 = r' := by
    rw [← ones_parityWord, hpw', hw_ones]
  have hcyc' : iterT N' x0 = x0 := by
    have hrep_eq : parityWord N x0 = repeatWord g w := hpw_eq.trans hrot_rep
    have hmul := wordC_repeatWord_mul w g
    rw [hw_len, hw_ones, ← hrep_eq, wordC_eq_correctionTerm, ← hNg, ← hrg] at hmul
    have hidN := trajectory_identity N x0
    rw [hcyc, hodd] at hidN
    have hC_eq : correctionTerm N x0 = (2 ^ N - 3 ^ r) * x0 := by
      rw [Nat.mul_sub_right_distrib]
      have hle : 3 ^ r * x0 ≤ 2 ^ N * x0 := Nat.mul_le_mul_right x0 (Nat.le_of_lt h3lt2_N)
      omega
    rw [hC_eq] at hmul
    have hD_pos : 0 < 2 ^ N - 3 ^ r := by omega
    have hmul' : (2 ^ N - 3 ^ r) * ((2 ^ N' - 3 ^ r') * x0) = (2 ^ N - 3 ^ r) * wordC w := by
      have h1 : 3 ^ r * (2 ^ N' * x0) ≤ 2 ^ N * (2 ^ N' * x0) := Nat.mul_le_mul_right _ (Nat.le_of_lt h3lt2_N)
      have h2 : 3 ^ r' * x0 ≤ 2 ^ N' * x0 := Nat.mul_le_mul_right _ (Nat.le_of_lt h3lt2')
      have h3 : (2 ^ N - 3 ^ r) * (2 ^ N' * x0 - 3 ^ r' * x0) =
          (2 ^ N - 3 ^ r) * (2 ^ N' * x0) - (2 ^ N - 3 ^ r) * (3 ^ r' * x0) := by
        rw [Nat.mul_sub_left_distrib]
      have h4 : (2 ^ N - 3 ^ r) * x0 * 2 ^ N' = (2 ^ N - 3 ^ r) * (2 ^ N' * x0) := by ac_rfl
      have h5 : (2 ^ N - 3 ^ r) * x0 * 3 ^ r' = (2 ^ N - 3 ^ r) * (3 ^ r' * x0) := by ac_rfl
      rw [h4, h5] at hmul
      have h6 : (2 ^ N - 3 ^ r) * (2 ^ N' * x0) = (2 ^ N - 3 ^ r) * (3 ^ r' * x0) + (2 ^ N - 3 ^ r) * wordC w := by
        have hm_sub : (2 ^ N - 3 ^ r) * wordC w = wordC w * 2 ^ N - wordC w * 3 ^ r := by
          rw [Nat.mul_sub_right_distrib, Nat.mul_comm (2 ^ N) (wordC w), Nat.mul_comm (3 ^ r) (wordC w)]
        have hle_c : wordC w * 3 ^ r ≤ wordC w * 2 ^ N := Nat.mul_le_mul_left _ (Nat.le_of_lt h3lt2_N)
        rw [hm_sub]
        omega
      rw [Nat.mul_sub_right_distrib (2 ^ N') (3 ^ r') x0, h3, h6]
      omega
    have hcw : (2 ^ N' - 3 ^ r') * x0 = wordC w := Nat.eq_of_mul_eq_mul_left hD_pos hmul'
    rw [← hpw', wordC_eq_correctionTerm] at hcw
    have hid' := trajectory_identity N' x0
    rw [hodd'] at hid'
    have h2eq : 2 ^ N' * iterT N' x0 = 2 ^ N' * x0 := by
      have hle : 3 ^ r' * x0 ≤ 2 ^ N' * x0 := Nat.mul_le_mul_right _ (Nat.le_of_lt h3lt2')
      rw [Nat.mul_sub_right_distrib] at hcw
      omega
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) h2eq
  have hmin' : ∀ j < N', 2 ≤ iterT j x0 := fun j hj => by
    apply hmin j
    have : N' ≤ N := by rw [hNg]; exact Nat.le_mul_of_pos_left N' hg_pos
    omega
  have hchr' : IsInChristoffelOrbit N' r' (parityWord N' x0) := ⟨k', hk'_lt, hpw'⟩
  have hprim' : ∀ i j, i < j → j < N' → iterT i x0 ≠ iterT j x0 := by
    intro i j hij hjN heq
    let p := j - i
    have hp1 : 1 ≤ p := by omega
    have hpN : p < N' := by omega
    have hper_tail : ∀ t : Nat, iterT (i + p + t) x0 = iterT (i + t) x0 := by
      intro t
      have hij' : i + p = j := by omega
      rw [hij', iterT_add_s19 j t x0, ← heq, ← iterT_add_s19 i t x0]
    have hpar_per : ∀ t : Nat, parity (t + p) x0 = parity t x0 := by
      intro t
      unfold parity
      have hmod1 : iterT (t + p) x0 = iterT (N' + t + p) x0 := by
        conv => rhs; rw [show N' + t + p = N' + (t + p) by omega, iterT_add_s19, hcyc']
      have hmod2 : iterT t x0 = iterT (N' + t) x0 := by
        conv => rhs; rw [iterT_add_s19, hcyc']
      rw [hmod1, hmod2]
      have hadd1 : N' + t + p = i + p + (N' - i + t) := by omega
      have hadd2 : N' + t = i + (N' - i + t) := by omega
      rw [hadd1, hadd2, hper_tail]
    have hrot_w : rotL p w = w := by
      rw [← hpw']
      apply List.ext_getElem
      · rw [rotL_length]
      · intro t ht1 ht2
        have htk : t < N' := by rw [parityWord_length] at ht2; exact ht2
        rw [rotL_getElem p (parityWord N' x0) t ht1]
        simp only [parityWord_length]
        have hbit : ∀ (m a s : Nat) (hs : s < m),
            (parityWord m a)[s]'(by rw [parityWord_length]; exact hs) = decide (parity s a = 1) := by
          intro m
          induction m with
          | zero => intro _ s hs; omega
          | succ m ih =>
            intro a s hs
            simp only [parityWord]
            by_cases hsm : s < m
            · rw [List.getElem_append_left (by rw [parityWord_length]; exact hsm)]; exact ih a s hsm
            · have hseq : s = m := by omega
              have hlen_m : (parityWord m a).length = m := parityWord_length m a
              rw [List.getElem_append_right (by rw [hlen_m]; omega)]
              simp [hlen_m, hseq]
        rw [hbit N' x0 ((p + t) % N') (Nat.mod_lt _ (by omega)), hbit N' x0 t htk]
        have hp := hpar_per t
        unfold parity at hp ⊢
        rw [← iterT_mod_cyc (by omega : 1 ≤ N') hcyc' (p + t), Nat.add_comm p t, hp]
    have hrot_star : rotL p (dStar N' r') = dStar N' r' := by
      obtain ⟨k_inv, _, hinv⟩ := rotL_inv_exists (dStar N' r') k' (by rw [dStar_length]; omega)
      have h1 : rotL k_inv (rotL p w) = rotL k_inv w := congrArg (rotL k_inv) hrot_w
      dsimp only [w] at h1
      rw [rotL_add, rotL_add, show k' + (p + k_inv) = (k' + k_inv) + p by omega, ← rotL_add p (k' + k_inv), ← rotL_add k_inv k', hinv] at h1
      exact h1
    exact dStar_gcd_prim_period N' r' p hr'_pos hrN' hcop hp1 hpN hrot_star
  exact ⟨hr'_pos, hrN', hcop, h3lt2', hcyc', hodd', hmin', hchr', hprim'⟩

private theorem no11_dStar_of_ge_2r (N r : Nat) (hr : 1 ≤ r) (hle : 2 * r ≤ N) :
    ∀ j (hj : j < N),
      (dStar N r)[j]'(by rw [dStar_length]; exact hj) = true →
      (dStar N r)[(j + 1) % N]'(by rw [dStar_length]; exact Nat.mod_lt _ (by omega)) = false := by
  have hN : 1 ≤ N := by omega
  intro j hj htrue
  simp only [dStar, List.getElem_map, List.getElem_range] at htrue ⊢
  have hlt : (j * r + N - 1) / N < ((j + 1) * r + N - 1) / N := of_decide_eq_true htrue
  have hstep := ceil_step_le_succ (j * r) r N (by omega) hN
  have hmul : (j + 1) * r = j * r + r := by rw [Nat.add_mul, Nat.one_mul]
  rw [hmul] at hlt
  let m := (j * r + N - 1) / N
  have hm_eq : (j * r + r + N - 1) / N = m + 1 := by omega
  have hjm : j * r ≤ m * N := (ceil_le_iff_nat (j * r) m N hN).mp (Nat.le_refl m)
  by_cases hj_last : j + 1 < N
  · have hmod : (j + 1) % N = j + 1 := Nat.mod_eq_of_lt hj_last
    rw [hmod]
    have hmul2 : (j + 2) * r ≤ (m + 1) * N := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega
    have hle_next : ((j + 2) * r + N - 1) / N ≤ m + 1 :=
      (ceil_le_iff_nat ((j + 2) * r) (m + 1) N hN).mpr hmul2
    have hlt_false : ¬ (((j + 1) * r + N - 1) / N < ((j + 2) * r + N - 1) / N) := by
      rw [hmul, hm_eq]; omega
    exact decide_eq_false hlt_false
  · have hj_eq : j = N - 1 := by omega
    subst hj_eq
    have hlt_bad : N * r + N - 1 < (N - 1) * r + N - 1 + N := by
      have : N * r = (N - 1) * r + r := by
        conv => lhs; rw [show N = (N - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
      omega
    exfalso
    have hle1 : ((N - 1) * r + r + N - 1) / N ≤ ((N - 1) * r + N - 1) / N := by
      have heq : (N - 1) * r + r = N * r := by
        conv => rhs; rw [show N = (N - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
      rw [heq]
      have hdiv_r : (N * r + N - 1) / N = r := by
        have h1 : N * r + N - 1 = (N - 1) + r * N := by rw [Nat.mul_comm]; omega
        rw [h1, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt (by omega : N - 1 < N), Nat.zero_add]
      have hdiv_prev : ((N - 1) * r + N - 1) / N = r := by
        have h1 : (N - 1) * r + N - 1 = (r - 1) * N + (N - r + N - 1) := by
          have hrN_le : r ≤ r * N := Nat.le_mul_of_pos_right r hN
          have hNr_le : N ≤ r * N := Nat.le_mul_of_pos_left N hr
          have : (N - 1) * r = r * N - r := by
            rw [Nat.mul_sub_right_distrib, Nat.one_mul, Nat.mul_comm]
          have : (r - 1) * N = r * N - N := by
            rw [Nat.mul_sub_right_distrib, Nat.one_mul]
          omega
        have hrem_ge : N ≤ N - r + N - 1 := by omega
        have hrem_lt : N - r + N - 1 < 2 * N := by omega
        have hdiv1 : (N - r + N - 1) / N = 1 := by
          have : N - r + N - 1 = (N - r - 1) + 1 * N := by omega
          rw [this, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt (by omega : N - r - 1 < N)]
        rw [h1, Nat.add_comm ((r - 1) * N) _, Nat.add_mul_div_right _ _ hN, hdiv1]
        omega
      omega
    omega

/-- **Theorem 2.1 (`knight_case1_ge_2r`, Tier 1, Novelty `(d)`)**:
    Unconditional exclusion of all nontrivial Christoffel high cycles with `N ≥ 2r`
    (with `RS-3b` `N = 2` boundary case split). -/
theorem knight_case1_ge_2r (N r x0 : Nat) (hr : 1 ≤ r) (hle : 2 * r ≤ N)
    (hcyc : iterT N x0 = x0) (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hchr : IsInChristoffelOrbit N r (parityWord N x0)) : False := by
  have hN : 2 ≤ N := by omega
  rcases hchr with ⟨k, hk_lt, hpw_eq⟩
  -- Pick j_min < N minimizing iterT j x0
  have hex_min : ∃ j_min : Nat, j_min < N ∧ ∀ j : Nat, j < N → iterT j_min x0 ≤ iterT j x0 := by
    let vals := (List.range N).map (fun j => iterT j x0)
    let mn := vals.foldl Nat.min (iterT 0 x0)
    have hle_all : ∀ j : Nat, j < N → mn ≤ iterT j x0 := fun j hj => by
      apply foldl_min_le_mem
      exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
    rcases foldl_min_mem_or_init vals (iterT 0 x0) with h0 | ⟨x, hmem, hx⟩
    · exact ⟨0, by omega, fun j hj => by rw [← h0]; exact hle_all j hj⟩
    · rcases List.mem_map.mp hmem with ⟨j_min, hj_min, hxj⟩
      exact ⟨j_min, List.mem_range.mp hj_min, fun j hj => by
        have h := hle_all j hj; dsimp only [mn] at h; rw [hx, ← hxj] at h; exact h⟩
  obtain ⟨j_min, hj_min_lt, hmin_prop⟩ := hex_min
  let xmin := iterT j_min x0
  have hxmin_ge2 : 2 ≤ xmin := hmin j_min hj_min_lt
  have hcyc_xmin : iterT N xmin = xmin := by
    dsimp only [xmin]
    rw [← iterT_add_s19, Nat.add_comm j_min N, iterT_add_s19, hcyc]
  have hmin_xmin : ∀ j : Nat, j < N → xmin ≤ iterT j xmin := by
    intro j hj
    dsimp only [xmin]
    rw [← iterT_add_s19, iterT_mod_cyc (by omega : 1 ≤ N) hcyc (j_min + j)]
    exact hmin_prop ((j_min + j) % N) (Nat.mod_lt _ (by omega))
  have hxmin_odd : xmin % 2 = 1 := by
    apply Classical.byContradiction
    intro heven
    have hmod0 : xmin % 2 = 0 := by omega
    have hT_lt : T xmin < xmin := by unfold T; simp [hmod0]; omega
    have hge1 : xmin ≤ iterT 1 xmin := hmin_xmin 1 (by omega)
    simp only [iterT] at hge1
    omega
  have hpw_xmin : parityWord N xmin = rotL (k + j_min) (dStar N r) := by
    have h1 := (cycle_rotL_trajectory x0 N j_min (by omega) hcyc).1
    rw [hpw_eq, rotL_add] at h1
    exact h1
  have hno11 : ∀ j (hj : j < N),
      (parityWord N xmin)[j]'(by rw [parityWord_length]; exact hj) = true →
      (parityWord N xmin)[(j + 1) % N]'(by rw [parityWord_length]; exact Nat.mod_lt _ (by omega)) = false := by
    intro j hj htrue
    have hlen_p : (parityWord N xmin).length = N := parityWord_length N xmin
    have hget1 : (parityWord N xmin)[j]'(by rw [hlen_p]; exact hj) =
        (dStar N r)[((k + j_min) + j) % N]'(by rw [dStar_length]; exact Nat.mod_lt _ (by omega)) := by
      conv => lhs; simp only [hpw_xmin]
      rw [rotL_getElem (k + j_min) (dStar N r) j (by rw [rotL_length, dStar_length]; exact hj)]
      simp only [dStar_length]
    have hget2 : (parityWord N xmin)[(j + 1) % N]'(by rw [hlen_p]; exact Nat.mod_lt _ (by omega)) =
        (dStar N r)[((k + j_min) + (j + 1) % N) % N]'(by rw [dStar_length]; exact Nat.mod_lt _ (by omega)) := by
      conv => lhs; simp only [hpw_xmin]
      rw [rotL_getElem (k + j_min) (dStar N r) ((j + 1) % N) (by rw [rotL_length, dStar_length]; exact Nat.mod_lt _ (by omega))]
      simp only [dStar_length]
    rw [hget1] at htrue
    have hno := no11_dStar_of_ge_2r N r hr hle (((k + j_min) + j) % N) (Nat.mod_lt _ (by omega)) htrue
    have hmod_eq : (((k + j_min) + j) % N + 1) % N = ((k + j_min) + (j + 1) % N) % N := by
      rw [Nat.add_mod ((k + j_min + j) % N) 1, Nat.mod_mod, ← Nat.add_mod]
      rw [Nat.add_mod (k + j_min) ((j + 1) % N), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    rw [hget2]
    simp only [← hmod_eq]
    exact hno
  have hbit : ∀ (m a t : Nat) (ht : t < m),
      (parityWord m a)[t]'(by rw [parityWord_length]; exact ht) = decide (parity t a = 1) := by
    intro m
    induction m with
    | zero => intro _ t ht; omega
    | succ m ih =>
      intro a t ht
      simp only [parityWord]
      by_cases htm : t < m
      · rw [List.getElem_append_left (by rw [parityWord_length]; exact htm)]; exact ih a t htm
      · have hteq : t = m := by omega
        have hlen_m : (parityWord m a).length = m := parityWord_length m a
        rw [List.getElem_append_right (by rw [hlen_m]; omega)]
        simp [hlen_m, hteq]
  have hp0 : (parityWord N xmin)[0]'(by rw [parityWord_length]; omega) = true := by
    rw [hbit N xmin 0 (by omega)]
    simp [parity, iterT, hxmin_odd]
  have hp1_bit := hno11 0 (by omega) hp0
  have h1_mod : (0 + 1) % N = 1 := Nat.mod_eq_of_lt (by omega)
  simp only [h1_mod] at hp1_bit
  rw [hbit N xmin 1 (by omega)] at hp1_bit
  have hp1_even : (T xmin) % 2 = 0 := by
    have hneq1 : parity 1 xmin ≠ 1 := by simpa using hp1_bit
    unfold parity iterT at hneq1
    have : iterT 0 (T xmin) = T xmin := rfl
    rw [this] at hneq1
    omega
  have hdrop : iterT 2 xmin < xmin := by
    have h3xmin : 3 ≤ xmin := by omega
    have hT1 : T xmin = (3 * xmin + 1) / 2 := by unfold T; simp [hxmin_odd]
    have hT2 : T (T xmin) = (T xmin) / 2 := by
      change (if (T xmin) % 2 = 0 then (T xmin) / 2 else (3 * (T xmin) + 1) / 2) = (T xmin) / 2
      simp [hp1_even]
    change T (T xmin) < xmin
    rw [hT2, hT1]
    omega
  -- RS-3b explicit N = 2 split
  have hge_2 : xmin ≤ iterT 2 xmin := by
    by_cases hN2 : N = 2
    · subst hN2; rw [hcyc_xmin]; exact Nat.le_refl _
    · exact hmin_xmin 2 (by omega)
  exact absurd hdrop (Nat.not_lt_of_ge hge_2)

/-- Length-`L` cyclic window of `d` starting at position `s`. -/
def cyclicWindow (d : List Bool) (L s : Nat) : List Bool :=
  (rotL s d).take L

/-- `N`-scaled phase window of `dStar N r` of length `L` at phase `a ∈ {1, ..., N}`. -/
def phaseWindow (N r L a : Nat) : List Bool :=
  (List.range L).map fun j =>
    decide (((a + j * r + N - 1) / N) < ((a + (j + 1) * r + N - 1) / N))

private theorem cyclicWindow_dStar_eq_phaseWindow (N r L s : Nat)
    (hr : 1 ≤ r) (hrN : r < N) (hLN : L ≤ N) :
    let a := if (s * r) % N = 0 then N else (s * r) % N
    cyclicWindow (dStar N r) L s = phaseWindow N r L a := by
  intro a
  have hN : 1 ≤ N := by omega
  have hlen1 : (cyclicWindow (dStar N r) L s).length = L := by
    simp [cyclicWindow, List.length_take, rotL_length, dStar_length, Nat.min_eq_left hLN]
  have hlen2 : (phaseWindow N r L a).length = L := by simp [phaseWindow]
  apply List.ext_getElem (hlen1.trans hlen2.symm)
  intro j hj1 hj2
  have hjL : j < L := by rw [hlen2] at hj2; exact hj2
  have hjN : j < N := by omega
  simp only [cyclicWindow, List.getElem_take]
  rw [rotL_getElem s (dStar N r) j (by rw [rotL_length, dStar_length]; exact hjN)]
  simp only [dStar_length]
  simp only [dStar, phaseWindow, List.getElem_map, List.getElem_range]
  have hper_s : ∀ t : Nat,
      decide ((((t % N) * r + N - 1) / N) < ((((t % N) + 1) * r + N - 1) / N)) =
        decide (((t * r + N - 1) / N) < (((t + 1) * r + N - 1) / N)) := by
    intro t
    have ht : t = (t / N) * N + t % N := by
      have := Nat.div_add_mod t N; rw [Nat.mul_comm] at this; exact this.symm
    have h1 : t * r + N - 1 = ((t % N) * r + N - 1) + ((t / N) * r) * N := by
      have hm1 : t * r + N = ((t % N) * r + N) + ((t / N) * r) * N := by
        calc t * r + N = ((t / N) * N + t % N) * r + N := by rw [← ht]
          _ = ((t % N) * r + N) + ((t / N) * r) * N := by
              rw [Nat.add_mul]
              have : (t / N) * N * r = ((t / N) * r) * N := by ac_rfl
              omega
      omega
    have h2 : (t + 1) * r + N - 1 = ((t % N + 1) * r + N - 1) + ((t / N) * r) * N := by
      have hm2 : (t + 1) * r + N = ((t % N + 1) * r + N) + ((t / N) * r) * N := by
        calc (t + 1) * r + N = ((t / N) * N + (t % N + 1)) * r + N := by
              rw [show (t / N) * N + (t % N + 1) = t + 1 by omega]
          _ = ((t % N + 1) * r + N) + ((t / N) * r) * N := by
              rw [Nat.add_mul]
              have : (t / N) * N * r = ((t / N) * r) * N := by ac_rfl
              omega
      omega
    rw [h1, h2, Nat.add_mul_div_right _ _ hN, Nat.add_mul_div_right _ _ hN]
    simp only [Nat.add_lt_add_iff_right]
  rw [hper_s (s + j)]
  have hsr : s * r = (s * r / N) * N + (s * r) % N := by
    have := Nat.div_add_mod (s * r) N; rw [Nat.mul_comm] at this; exact this.symm
  by_cases hmod0 : (s * r) % N = 0
  · have haN : a = N := by dsimp only [a]; simp [hmod0]
    rw [haN]
    have hQ : 1 ≤ s * r / N ∨ s * r / N = 0 := (Nat.eq_zero_or_pos (s * r / N)).symm
    -- Clean split on s*r/N = 0 vs ≥ 1:
    rcases hQ with hq1 | hq0
    · have hle_N : N ≤ (s * r / N) * N := Nat.le_mul_of_pos_left N hq1
      have hm_eq : (s * r / N) * N - N = (s * r / N - 1) * N := by
        rw [Nat.mul_sub_right_distrib, Nat.one_mul]
      have hq_eq : (s * r / N) * N = N + (s * r / N - 1) * N := by rw [← hm_eq]; omega
      have hsr_eq : s * r = N + (s * r / N - 1) * N := by
        conv => lhs; rw [hsr, hmod0, Nat.add_zero, hq_eq]
      have ha1 : (s + j) * r + N - 1 = (N + j * r + N - 1) + (s * r / N - 1) * N := by
        conv => lhs; rw [Nat.add_mul, hsr_eq]
        omega
      have hjj : (j + 1) * r = j * r + r := by rw [Nat.add_mul, Nat.one_mul]
      have ha2 : (s + j + 1) * r + N - 1 = (N + (j + 1) * r + N - 1) + (s * r / N - 1) * N := by
        conv => lhs; rw [Nat.add_mul (s + j) 1 r, Nat.one_mul, Nat.add_mul s j r, hsr_eq]
        rw [hjj]; omega
      rw [ha1, ha2, Nat.add_mul_div_right _ _ hN, Nat.add_mul_div_right _ _ hN]
      simp only [Nat.add_lt_add_iff_right]
    · have hs0 : s * r = 0 := by
        conv => lhs; rw [hsr, hmod0, hq0]
        simp
      have ha1 : N + j * r + N - 1 = ((s + j) * r + N - 1) + 1 * N := by
        conv => rhs; rw [Nat.add_mul, hs0, Nat.zero_add]
        omega
      have hjj : (j + 1) * r = j * r + r := by rw [Nat.add_mul, Nat.one_mul]
      have ha2 : N + (j + 1) * r + N - 1 = ((s + j + 1) * r + N - 1) + 1 * N := by
        conv => rhs; rw [Nat.add_mul (s + j) 1 r, Nat.one_mul, Nat.add_mul s j r, hs0, Nat.zero_add]
        rw [hjj]; omega
      rw [ha1, ha2, Nat.add_mul_div_right _ _ hN, Nat.add_mul_div_right _ _ hN]
      simp only [Nat.add_lt_add_iff_right]
  · have ha_eq : a = (s * r) % N := by dsimp only [a]; simp [hmod0]
    rw [ha_eq]
    have hlhs1 : (s + j) * r = (s * r / N) * N + (s * r) % N + j * r := by
      rw [Nat.add_mul]
      congr 1
    have ha1 : (s + j) * r + N - 1 = ((s * r) % N + j * r + N - 1) + (s * r / N) * N := by
      rw [hlhs1]; omega
    have hjj : (j + 1) * r = j * r + r := by rw [Nat.add_mul, Nat.one_mul]
    have hlhs2 : (s + j + 1) * r = (s * r / N) * N + (s * r) % N + j * r + r := by
      rw [Nat.add_mul (s + j) 1 r, Nat.one_mul, Nat.add_mul s j r]
      congr 2
    have ha2 : (s + j + 1) * r + N - 1 = ((s * r) % N + (j + 1) * r + N - 1) + (s * r / N) * N := by
      rw [hlhs2, hjj]; omega
    rw [ha1, ha2, Nat.add_mul_div_right _ _ hN, Nat.add_mul_div_right _ _ hN]
    simp only [Nat.add_lt_add_iff_right]

private theorem ceil_succ_nat (x N : Nat) (hN : 1 ≤ N) :
    (x + 1 + N - 1) / N = (x + N - 1) / N + (if x % N = 0 then 1 else 0) := by
  have hx := Nat.div_add_mod x N
  have hx_eq : x = (x / N) * N + x % N := by rw [Nat.mul_comm] at hx; exact hx.symm
  have hmod : x % N < N := Nat.mod_lt x hN
  by_cases h0 : x % N = 0
  · simp only [h0, ↓reduceIte]
    have h1 : x + 1 + N - 1 = N + (x / N) * N := by omega
    have h2 : x + N - 1 = (N - 1) + (x / N) * N := by omega
    rw [h1, h2, Nat.add_mul_div_right _ _ hN, Nat.add_mul_div_right _ _ hN]
    rw [Nat.div_self hN, Nat.div_eq_of_lt (by omega : N - 1 < N)]
    omega
  · simp only [h0, ↓reduceIte, Nat.add_zero]
    have h1 : x + 1 + N - 1 = (x % N) + ((x / N) + 1) * N := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : x + N - 1 = (x % N - 1) + ((x / N) + 1) * N := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [h1, h2, Nat.add_mul_div_right _ _ hN, Nat.add_mul_div_right _ _ hN]
    rw [Nat.div_eq_of_lt hmod, Nat.div_eq_of_lt (by omega : x % N - 1 < N)]

private theorem phaseWindow_step_ne_implies (N r L a : Nat) (hN : 1 ≤ N)
    (ha1 : 1 ≤ a) (haN : a < N)
    (hne : phaseWindow N r L (a + 1) ≠ phaseWindow N r L a) :
    ∃ m : Nat, m < L ∧ (a + (m + 1) * r) % N = 0 := by
  apply Classical.byContradiction
  intro hnone
  apply hne
  apply List.ext_getElem
  · simp [phaseWindow]
  · intro j hj1 hj2
    have hjL : j < L := by simp [phaseWindow] at hj1; exact hj1
    simp only [phaseWindow, List.getElem_map, List.getElem_range]
    have hnz1 : (a + j * r) % N ≠ 0 := by
      cases j with
      | zero =>
        simp only [Nat.zero_mul, Nat.add_zero]
        exact Nat.ne_of_gt (by omega : 0 < a) |>.symm |> fun _ => by
          rw [Nat.mod_eq_of_lt haN]; omega
      | succ j' =>
        intro h0
        exact hnone ⟨j', by omega, h0⟩
    have hnz2 : (a + (j + 1) * r) % N ≠ 0 := fun h0 => hnone ⟨j, hjL, h0⟩
    have hs1 := ceil_succ_nat (a + j * r) N hN
    have hs2 := ceil_succ_nat (a + (j + 1) * r) N hN
    simp only [hnz1, hnz2, ↓reduceIte, Nat.add_zero] at hs1 hs2
    have heq1 : a + 1 + j * r + N - 1 = a + j * r + 1 + N - 1 := by omega
    have heq2 : a + 1 + (j + 1) * r + N - 1 = a + (j + 1) * r + 1 + N - 1 := by omega
    rw [heq1, heq2, hs1, hs2]

/-- **Lemma 2.2 (`christoffel_factor_complexity_le_succ`, Tier 1, Novelty `(d)`)**:
    Pure-`Nat` proof that `dStar N r` has at most `L + 1` distinct cyclic windows of length `L`.
    Returns an explicit witness list `ws` of length `≤ L + 1` covering all cyclic windows, and
    when `L + 2 ≤ N`, a collision `t1 < t2 < N` with identical length-`L` cyclic windows. -/
theorem christoffel_factor_complexity_le_succ (N r L : Nat)
    (hr : 1 ≤ r) (hrN : r < N) (hL : 1 ≤ L) (hLN : L ≤ N) :
    (∃ ws : List (List Bool), ws.length ≤ L + 1 ∧
      ∀ s : Nat, cyclicWindow (dStar N r) L s ∈ ws) ∧
    (L + 2 ≤ N → ∃ t1 t2 : Nat, t1 < t2 ∧ t2 < N ∧
      cyclicWindow (dStar N r) L t1 = cyclicWindow (dStar N r) L t2) := by
  have hN : 1 ≤ N := by omega
  let targets : List Nat :=
    1 :: (List.range L).map fun m =>
      if ((m + 1) * r) % N = 0 then 1 else N - ((m + 1) * r) % N + 1
  let ws : List (List Bool) := targets.map (phaseWindow N r L)
  have hws_len : ws.length ≤ L + 1 := by
    simp [ws, targets]
  have ha_mem : ∀ a : Nat, 1 ≤ a → a ≤ N → phaseWindow N r L a ∈ ws := by
    intro a ha1 haN
    induction a with
    | zero => omega
    | succ a ih =>
      by_cases ha0 : a = 0
      · subst ha0
        exact List.mem_map.mpr ⟨1, List.mem_cons_self _ _, rfl⟩
      · have ha_ge1 : 1 ≤ a := by omega
        have ha_ltN : a < N := by omega
        by_cases heq : phaseWindow N r L (a + 1) = phaseWindow N r L a
        · rw [heq]; exact ih ha_ge1 (by omega)
        · obtain ⟨m, hmL, hm0⟩ := phaseWindow_step_ne_implies N r L a hN ha_ge1 ha_ltN heq
          have hmod_nz : ((m + 1) * r) % N ≠ 0 := by
            intro hz
            have hadd : (a + (m + 1) * r) % N = (a % N + ((m + 1) * r) % N) % N := Nat.add_mod _ _ _
            simp [hz, Nat.mod_eq_of_lt ha_ltN] at hadd
            omega
          have ha_eq : a = N - ((m + 1) * r) % N := by
            have h1 : (a + ((m + 1) * r) % N) % N = 0 := by
              have hadd := Nat.add_mod a ((m + 1) * r) N
              rw [hm0, Nat.mod_eq_of_lt ha_ltN] at hadd
              exact hadd.symm
            have hlt_m : ((m + 1) * r) % N < N := Nat.mod_lt _ hN
            have hsum_lt : a + ((m + 1) * r) % N < 2 * N := by omega
            have hsum_ge : N ≤ a + ((m + 1) * r) % N := by
              apply Classical.byContradiction
              intro hlt'
              rw [Nat.mod_eq_of_lt (by omega)] at h1
              omega
            have hmod_sub : (a + ((m + 1) * r) % N) % N = (a + ((m + 1) * r) % N - N) % N := by
              have : a + ((m + 1) * r) % N = (a + ((m + 1) * r) % N - N) + 1 * N := by omega
              conv => lhs; arg 1; rw [this]
              rw [Nat.add_mul_mod_self_right]
            rw [hmod_sub, Nat.mod_eq_of_lt (by omega)] at h1
            omega
          have hmem_t : a + 1 ∈ targets := by
            refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨m, List.mem_range.mpr hmL, ?_⟩)
            simp [hmod_nz, ha_eq]
          exact List.mem_map.mpr ⟨a + 1, hmem_t, rfl⟩
  have hcov : ∀ s : Nat, cyclicWindow (dStar N r) L s ∈ ws := by
    intro s
    have hcw := cyclicWindow_dStar_eq_phaseWindow N r L s hr hrN hLN
    dsimp only at hcw
    rw [hcw]
    by_cases h0 : (s * r) % N = 0
    · simp only [h0, ↓reduceIte]
      exact ha_mem N hN (Nat.le_refl N)
    · simp only [h0, ↓reduceIte]
      have hpos : 1 ≤ (s * r) % N := Nat.pos_of_ne_zero h0
      have hlt : (s * r) % N < N := Nat.mod_lt _ hN
      exact ha_mem ((s * r) % N) hpos (by omega)
  refine ⟨⟨ws, hws_len, hcov⟩, fun hLN2 => ?_⟩
  -- Pigeonhole: (List.range N).map (cyclicWindow (dStar N r) L) has length N > L + 1 ≥ ws.length
  have hnodup_bound : ∀ (l₁ : List (List Bool)) (l₂ : List (List Bool)),
      l₁.Nodup → (∀ z ∈ l₁, z ∈ l₂) → l₁.length ≤ l₂.length := by
    intro l₁
    induction l₁ with
    | nil => intro _ _ _; simp
    | cons x rest ih =>
      intro l₂ hnd hsub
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
  let mapped := (List.range N).map (cyclicWindow (dStar N r) L)
  have hnot_nd : ¬ mapped.Nodup := by
    intro hnd
    have hle := hnodup_bound mapped ws hnd fun z hz => by
      rcases List.mem_map.mp hz with ⟨s, _, rfl⟩
      exact hcov s
    have hm_len : mapped.length = N := by simp [mapped]
    omega
  -- Extract t1 < t2 < N from ¬ mapped.Nodup
  have hdup_exists : ∀ (f : Nat → List Bool) (n : Nat),
      ¬ ((List.range n).map f).Nodup → ∃ t1 t2 : Nat, t1 < t2 ∧ t2 < n ∧ f t1 = f t2 := by
    intro f n
    induction n with
    | zero => intro h; simp at h
    | succ n ih =>
      intro hnot
      rw [List.range_succ, List.map_append, List.map_singleton] at hnot
      by_cases hprev : ((List.range n).map f).Nodup
      · -- Then f n must appear in (List.range n).map f
        have hmem : f n ∈ (List.range n).map f := by
          apply Classical.byContradiction
          intro hnotin
          apply hnot
          have aux_nd : ∀ (l : List (List Bool)) (x : List Bool),
              l.Nodup → x ∉ l → (l ++ [x]).Nodup := by
            intro l x hnd hx
            induction l with
            | nil => simp [List.Nodup]
            | cons a rest ihl =>
              rw [List.Nodup, List.pairwise_cons] at hnd
              simp only [List.cons_append, List.Nodup, List.pairwise_cons]
              refine ⟨fun y hy => ?_, ihl hnd.2 (fun h => hx (List.mem_cons_of_mem _ h))⟩
              rcases List.mem_append.mp hy with hyr | hyx
              · exact hnd.1 y hyr
              · simp only [List.mem_singleton] at hyx
                subst hyx
                exact fun heq => hx (by rw [heq]; exact List.mem_cons_self _ _)
          exact aux_nd ((List.range n).map f) (f n) hprev hnotin
        rcases List.mem_map.mp hmem with ⟨t1, ht1_mem, ht1_eq⟩
        exact ⟨t1, n, List.mem_range.mp ht1_mem, Nat.lt_succ_self n, ht1_eq⟩
      · obtain ⟨t1, t2, h12, h2n, heq⟩ := ih hprev
        exact ⟨t1, t2, h12, Nat.lt_succ_of_lt h2n, heq⟩
  exact hdup_exists (cyclicWindow (dStar N r) L) N hnot_nd

private theorem pow3_odd_s19 (s : Nat) : 3 ^ s % 2 = 1 := by
  induction s with
  | zero => decide
  | succ s ih => rw [Nat.pow_succ]; omega

private theorem pow2_dvd_of_pow2_dvd_mul_pow3_s19 :
    ∀ (L S z : Nat), 2 ^ L ∣ 3 ^ S * z → 2 ^ L ∣ z := by
  intro L
  induction L with
  | zero => intro _ z _; exact Nat.one_dvd z
  | succ L ih =>
    intro S z hdvd
    rcases hdvd with ⟨q, hq⟩
    have h3odd := pow3_odd_s19 S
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

/-- Self-contained `RS-2` window-injectivity helper proved directly from
    `Core.trajectory_identity` and `HalfDecomposition.oddCount_and_correction_eq_of_parity_eq`. -/
private theorem iterT_eq_of_parity_window_eq {n t1 t2 L : Nat}
    (hlt1 : iterT t1 n < 2 ^ L) (hlt2 : iterT t2 n < 2 ^ L)
    (hpar : ∀ j : Nat, j < L → parity (t1 + j) n = parity (t2 + j) n) :
    iterT t2 n = iterT t1 n := by
  let x := iterT t1 n
  let y := iterT t2 n
  have hpar_xy : ∀ j : Nat, j < L → parity j x = parity j y := by
    intro j hj
    unfold parity
    rw [← iterT_add_s19 t1 j n, ← iterT_add_s19 t2 j n]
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
    have hdvd : 2 ^ L ∣ y - x := pow2_dvd_of_pow2_dvd_mul_pow3_s19 L (oddCount L y) (y - x) ⟨_, hdiff.symm⟩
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
      have hdvd : 2 ^ L ∣ x - y := pow2_dvd_of_pow2_dvd_mul_pow3_s19 L (oddCount L y) (x - y) ⟨_, hdiff.symm⟩
      rcases hdvd with ⟨q, hq⟩
      cases q with
      | zero => omega
      | succ q' =>
        have : 2 ^ L ≤ 2 ^ L * (q' + 1) := Nat.le_mul_of_pos_right _ (by omega)
        omega
    · exact hyx_eq

/-! ## Section 5: Knight High-Cycle Main Theorems (`S19-S2-KnightMain`, Tier 1 & Tier 2, `(a)`) -/

/-- Maximum iterate on the `N`-step orbit of `x0`. -/
def cycleMax (N x0 : Nat) : Nat :=
  ((List.range N).map fun t => iterT t x0).foldl Nat.max 0

private theorem iterT_le_cycleMax (N x0 t : Nat) (ht : t < N) :
    iterT t x0 ≤ cycleMax N x0 := by
  unfold cycleMax
  apply mem_le_foldl_max
  exact List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩

private theorem exists_iterT_eq_cycleMax (N x0 : Nat) (hN : 1 ≤ N) :
    ∃ t : Nat, t < N ∧ iterT t x0 = cycleMax N x0 := by
  unfold cycleMax
  rcases foldl_max_mem_or_init ((List.range N).map fun t => iterT t x0) 0 with h0 | ⟨x, hmem, hx⟩
  · have hmem0 : iterT 0 x0 ∈ (List.range N).map fun t => iterT t x0 :=
      List.mem_map.mpr ⟨0, List.mem_range.mpr hN, rfl⟩
    have hle := mem_le_foldl_max ((List.range N).map fun t => iterT t x0) 0 (iterT 0 x0) hmem0
    rw [h0] at hle
    exact ⟨0, hN, by rw [h0]; omega⟩
  · rcases List.mem_map.mp hmem with ⟨t, ht, htx⟩
    exact ⟨t, List.mem_range.mp ht, htx.trans hx.symm⟩

private theorem wordC_dChrLo_le_four_dStar (N r : Nat) (hr : 1 ≤ r) (hrN : r < N) (hlt2r : N < 2 * r) :
    wordC (dChrLo N r) ≤ 4 * wordC (dStar N r) := by
  have hN : 1 ≤ N := by omega
  rw [wordC_eq_sumOneIndices, wordC_eq_sumOneIndices]
  have hlen1 : (oneIndices (dChrLo N r)).length = r := by
    rw [oneIndices_length, dChrLo_ones N r hN (by omega)]
  have hlen2 : (oneIndices (dStar N r)).length = r := by
    rw [oneIndices_length, dStar_ones N r hN (by omega)]
  have hsum_map : ∀ (is : List Nat), 4 * sumPow2Pow3 is = sumPow2Pow3 (is.map (· + 2)) := by
    intro is
    rw [sumPow2Pow3_map_add 2 is]
  rw [hsum_map]
  refine (sumPow2Pow3_le_and_eq_iff _ _ (by rw [hlen1, List.length_map, hlen2]) fun m hm => ?_).1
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

/-- **Theorem 2.3 (`knight_gap_squeeze`, Tier 1, Novelty `(a)`)**:
    Derives `5 ≤ N` internally (`RS-3c`), `2^(N-2) ≤ cycleMax N x0` via local
    `iterT_eq_of_parity_window_eq` + `christoffel_factor_complexity_le_succ`, and the sharp
    gap squeeze `3 * (2^N - 3^r) < 16 * r`. -/
theorem knight_gap_squeeze (N r x0 : Nat) (hr : 1 ≤ r)
    (hprim : ∀ i j, i < j → j < N → iterT i x0 ≠ iterT j x0)
    (hcyc : iterT N x0 = x0) (hlt2r : N < 2 * r) (h3lt2 : 3 ^ r < 2 ^ N)
    (hchr : IsInChristoffelOrbit N r (parityWord N x0)) :
    2 ^ (N - 2) ≤ cycleMax N x0 ∧ 3 * (2 ^ N - 3 ^ r) < 16 * r := by
  have hrN : r < N := by
    apply Classical.byContradiction
    intro hle
    have : N ≤ r := by omega
    have h1 : 2 ^ N ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) this
    have h2 : 2 ^ r ≤ 3 ^ r := pow2_le_pow3_s19 r
    omega
  have hN5 : 5 ≤ N := by
    have hr3 : 3 ≤ r := by
      apply Classical.byContradiction
      intro hlt
      have : r = 1 ∨ r = 2 := by omega
      rcases this with rfl | rfl
      · omega
      · have h9 : 9 < 2 ^ N := by simpa using h3lt2
        have hN_le3 : N ≤ 3 := by omega
        have : 2 ^ N ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hN_le3
        have : (2 : Nat) ^ 3 = 8 := by decide
        omega
    have h27 : 27 ≤ 3 ^ r := by
      have : 3 ^ 3 ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) hr3
      simpa using this
    apply Classical.byContradiction
    intro hN_lt5
    have hN_le4 : N ≤ 4 := by omega
    have : 2 ^ N ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) hN_le4
    have : (2 : Nat) ^ 4 = 16 := by decide
    omega
  rcases hchr with ⟨k, hk_lt, hpw_eq⟩
  -- Step 1: 2 ^ (N - 2) ≤ cycleMax N x0
  have hxmax : 2 ^ (N - 2) ≤ cycleMax N x0 := by
    apply Classical.byContradiction
    intro hlt
    have hL : ∀ t : Nat, t < N → iterT t x0 < 2 ^ (N - 2) := fun t ht =>
      Nat.lt_of_le_of_lt (iterT_le_cycleMax N x0 t ht) (by omega)
    obtain ⟨ws, hws_len, hws_cov⟩ :=
      (christoffel_factor_complexity_le_succ N r (N - 2) hr hrN (by omega) (by omega)).1
    have hnodup_bound : ∀ (l₁ : List (List Bool)) (l₂ : List (List Bool)),
        l₁.Nodup → (∀ z ∈ l₁, z ∈ l₂) → l₁.length ≤ l₂.length := by
      intro l₁
      induction l₁ with
      | nil => intro _ _ _; simp
      | cons x rest ih =>
        intro l₂ hnd hsub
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
    let f : Nat → List Bool := fun t => cyclicWindow (dStar N r) (N - 2) (k + t)
    let mapped := (List.range N).map f
    have hnot_nd : ¬ mapped.Nodup := by
      intro hnd
      have hle := hnodup_bound mapped ws hnd fun z hz => by
        rcases List.mem_map.mp hz with ⟨t, _, rfl⟩
        exact hws_cov (k + t)
      have hm_len : mapped.length = N := by simp [mapped]
      omega
    have hdup_exists : ∀ (g : Nat → List Bool) (n : Nat),
        ¬ ((List.range n).map g).Nodup → ∃ t1 t2 : Nat, t1 < t2 ∧ t2 < n ∧ g t1 = g t2 := by
      intro g n
      induction n with
      | zero => intro h; simp at h
      | succ n ih =>
        intro hnot
        rw [List.range_succ, List.map_append, List.map_singleton] at hnot
        by_cases hprev : ((List.range n).map g).Nodup
        · have hmem : g n ∈ (List.range n).map g := by
            apply Classical.byContradiction
            intro hnotin
            apply hnot
            have aux_nd : ∀ (l : List (List Bool)) (x : List Bool),
                l.Nodup → x ∉ l → (l ++ [x]).Nodup := by
              intro l x hnd hx
              induction l with
              | nil => simp [List.Nodup]
              | cons a rest ihl =>
                rw [List.Nodup, List.pairwise_cons] at hnd
                simp only [List.cons_append, List.Nodup, List.pairwise_cons]
                refine ⟨fun y hy => ?_, ihl hnd.2 (fun h => hx (List.mem_cons_of_mem _ h))⟩
                rcases List.mem_append.mp hy with hyr | hyx
                · exact hnd.1 y hyr
                · simp only [List.mem_singleton] at hyx
                  subst hyx
                  exact fun heq => hx (by rw [heq]; exact List.mem_cons_self _ _)
            exact aux_nd ((List.range n).map g) (g n) hprev hnotin
          rcases List.mem_map.mp hmem with ⟨t1, ht1_mem, ht1_eq⟩
          exact ⟨t1, n, List.mem_range.mp ht1_mem, Nat.lt_succ_self n, ht1_eq⟩
        · obtain ⟨t1, t2, h12, h2n, heq⟩ := ih hprev
          exact ⟨t1, t2, h12, Nat.lt_succ_of_lt h2n, heq⟩
    obtain ⟨t1, t2, ht12, ht2N, hwin⟩ := hdup_exists f N hnot_nd
    have hpar_win : ∀ j : Nat, j < N - 2 → parity (t1 + j) x0 = parity (t2 + j) x0 := by
      intro j hj
      have hbit_f : ∀ (t : Nat),
          (f t)[j]'(by simp [f, cyclicWindow, List.length_take, rotL_length, dStar_length]; omega) =
            (dStar N r)[((k + t) + j) % N]'(by rw [dStar_length]; exact Nat.mod_lt _ (by omega)) := by
        intro t
        simp only [f, cyclicWindow, List.getElem_take]
        rw [rotL_getElem (k + t) (dStar N r) j (by rw [rotL_length, dStar_length]; omega)]
        simp only [dStar_length]
      have hbit_pw : ∀ (t : Nat),
          (parityWord N x0)[(t + j) % N]'(by rw [parityWord_length]; exact Nat.mod_lt _ (by omega)) =
            decide (parity (t + j) x0 = 1) := by
        intro t
        have hpw_bit : ∀ (m a s : Nat) (hs : s < m),
            (parityWord m a)[s]'(by rw [parityWord_length]; exact hs) = decide (parity s a = 1) := by
          intro m
          induction m with
          | zero => intro _ s hs; omega
          | succ m ih =>
            intro a s hs
            simp only [parityWord]
            by_cases hsm : s < m
            · rw [List.getElem_append_left (by rw [parityWord_length]; exact hsm)]; exact ih a s hsm
            · have hseq : s = m := by omega
              have hlen_m : (parityWord m a).length = m := parityWord_length m a
              rw [List.getElem_append_right (by rw [hlen_m]; omega)]
              simp [hlen_m, hseq]
        rw [hpw_bit N x0 ((t + j) % N) (Nat.mod_lt _ (by omega))]
        congr 1
        unfold parity
        rw [iterT_mod_cyc (by omega : 1 ≤ N) hcyc (t + j)]
      have hrot_pw : ∀ (t : Nat),
          (parityWord N x0)[(t + j) % N]'(by rw [parityWord_length]; exact Nat.mod_lt _ (by omega)) =
            (dStar N r)[((k + t) + j) % N]'(by rw [dStar_length]; exact Nat.mod_lt _ (by omega)) := by
        intro t
        conv => lhs; simp only [hpw_eq]
        rw [rotL_getElem k (dStar N r) ((t + j) % N) (by rw [rotL_length, dStar_length]; exact Nat.mod_lt _ (by omega))]
        simp only [dStar_length]
        congr 1
        rw [Nat.add_mod k ((t + j) % N), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have hfj : (f t1)[j]'(by simp [f, cyclicWindow, List.length_take, rotL_length, dStar_length]; omega) =
          (f t2)[j]'(by simp [f, cyclicWindow, List.length_take, rotL_length, dStar_length]; omega) := by
        simp [hwin]
      rw [hbit_f t1, hbit_f t2, ← hrot_pw t1, ← hrot_pw t2, hbit_pw t1, hbit_pw t2] at hfj
      have hp1 : parity (t1 + j) x0 = 0 ∨ parity (t1 + j) x0 = 1 := by unfold parity; omega
      have hp2 : parity (t2 + j) x0 = 0 ∨ parity (t2 + j) x0 = 1 := by unfold parity; omega
      rcases hp1 with h10 | h11 <;> rcases hp2 with h20 | h21
      · rw [h10, h20]
      · simp [h10, h21] at hfj
      · simp [h11, h20] at hfj
      · rw [h11, h21]
    exact absurd (iterT_eq_of_parity_window_eq (hL t1 (by omega)) (hL t2 ht2N) hpar_win)
      (hprim t1 t2 ht12 ht2N).symm
  -- Step 2 & 3: wordC (dChrLo N r) ≤ 4 * wordC (dStar N r) and 3 * wordC (dStar N r) < r * 2^N
  have hcmax_le : wordC (dChrLo N r) ≤ 4 * wordC (dStar N r) :=
    wordC_dChrLo_le_four_dStar N r hr hrN hlt2r
  have hcmin_lt : 3 * wordC (dStar N r) < r * 2 ^ N := three_mul_Cmin_lt N r hr hrN h3lt2
  -- Step 4: 3 * (2^N - 3^r) * 2^(N - 2) ≤ 3 * (2^N - 3^r) * cycleMax < 4 * r * 2^N
  obtain ⟨tmax, htmax_lt, htmax_eq⟩ := exists_iterT_eq_cycleMax N x0 (by omega)
  have hodd_N : oddCount N x0 = r := by
    rw [← ones_parityWord, hpw_eq, ones_rotL, dStar_ones N r (by omega) (by omega)]
  have htraj := (cycle_rotL_trajectory x0 N tmax (by omega) hcyc).2
  rw [hodd_N, htmax_eq, hpw_eq, rotL_add] at htraj
  have hle_cmax : wordC (rotL (k + tmax) (dStar N r)) ≤ wordC (dChrLo N r) := by
    rw [← wordCMax_dStar_eq N r hr hrN]
    exact le_wordCMax (dStar N r) (k + tmax)
  have hbound : 3 * ((2 ^ N - 3 ^ r) * cycleMax N x0) < 4 * r * 2 ^ N := by
    calc 3 * ((2 ^ N - 3 ^ r) * cycleMax N x0)
        = 3 * wordC (rotL (k + tmax) (dStar N r)) := by rw [htraj]
      _ ≤ 3 * wordC (dChrLo N r) := Nat.mul_le_mul_left 3 hle_cmax
      _ ≤ 3 * (4 * wordC (dStar N r)) := Nat.mul_le_mul_left 3 hcmax_le
      _ = 4 * (3 * wordC (dStar N r)) := by ac_rfl
      _ < 4 * (r * 2 ^ N) := Nat.mul_lt_mul_of_pos_left hcmin_lt (by decide)
      _ = 4 * r * 2 ^ N := by ac_rfl
  have hmul_max : 3 * (2 ^ N - 3 ^ r) * 2 ^ (N - 2) ≤ 3 * ((2 ^ N - 3 ^ r) * cycleMax N x0) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left (2 ^ N - 3 ^ r) hxmax)
  have h2N : 2 ^ N = 4 * 2 ^ (N - 2) := by
    have : N = (N - 2) + 2 := by omega
    rw [this, Nat.pow_add]; simp [Nat.mul_comm]
  have hlt_pow : 3 * (2 ^ N - 3 ^ r) * 2 ^ (N - 2) < (16 * r) * 2 ^ (N - 2) := by
    calc 3 * (2 ^ N - 3 ^ r) * 2 ^ (N - 2)
        < 4 * r * 2 ^ N := Nat.lt_of_le_of_lt hmul_max hbound
      _ = (16 * r) * 2 ^ (N - 2) := by
          rw [h2N]
          calc 4 * r * (4 * 2 ^ (N - 2)) = (4 * 4) * r * 2 ^ (N - 2) := by ac_rfl
            _ = (16 * r) * 2 ^ (N - 2) := by rfl
  exact ⟨hxmax, Nat.lt_of_mul_lt_mul_right hlt_pow⟩

private theorem pow_succ_mul_sub_le_s19 (a : Nat) :
    ∀ j : Nat, j ≤ a → (a + 1) ^ j * (a - j) ≤ a ^ (j + 1)
  | 0, _ => by simp
  | j + 1, h => by
    have ih := pow_succ_mul_sub_le_s19 a j (by omega)
    obtain ⟨d, hd⟩ : ∃ d, a = j + 1 + d := ⟨a - (j + 1), by omega⟩
    have hs1 : a - (j + 1) = d := by omega
    have hs2 : a - j = d + 1 := by omega
    rw [hs2] at ih
    rw [hs1]
    have key : (a + 1) * d ≤ a * (d + 1) := by
      rw [Nat.add_mul, Nat.mul_add]; omega
    calc (a + 1) ^ (j + 1) * d = (a + 1) ^ j * ((a + 1) * d) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ (a + 1) ^ j * (a * (d + 1)) := Nat.mul_le_mul_left _ key
      _ = a * ((a + 1) ^ j * (d + 1)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm ((a + 1) ^ j) a, Nat.mul_assoc]
      _ ≤ a * a ^ (j + 1) := Nat.mul_le_mul_left _ ih
      _ = a ^ (j + 1 + 1) := by rw [Nat.pow_succ a (j + 1), Nat.mul_comm]

private theorem knight_routeB_threshold (d : Nat) :
    16 * 9447915811 * (26 + d) < 3 ^ (26 + d + 1) := by
  induction d with
  | zero => decide
  | succ d ih =>
    have hstep : 16 * 9447915811 * (26 + (d + 1)) ≤ 3 * (16 * 9447915811 * (26 + d)) := by
      omega
    have hpow : 3 ^ (26 + (d + 1) + 1) = 3 * 3 ^ (26 + d + 1) := by
      rw [show 26 + (d + 1) + 1 = (26 + d + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    omega

private theorem knight_rhin_threshold (d : Nat) :
    458 * 2 ^ 18 * (75 + d) ^ 15 < 3 ^ (75 + d + 1) := by
  induction d with
  | zero => decide
  | succ d ih =>
    let r := 75 + d
    have hbern := pow_succ_mul_sub_le_s19 r 15 (by omega)
    have hr_le : 2 * r ≤ 3 * (r - 15) := by dsimp [r]; omega
    have hpow15 : 2 * (r + 1) ^ 15 ≤ 3 * r ^ 15 := by
      have h1 : (r + 1) ^ 15 * (2 * r) ≤ (r + 1) ^ 15 * (3 * (r - 15)) :=
        Nat.mul_le_mul_left _ hr_le
      have h2 : (r + 1) ^ 15 * (3 * (r - 15)) = 3 * ((r + 1) ^ 15 * (r - 15)) := by ac_rfl
      have h3 : 3 * ((r + 1) ^ 15 * (r - 15)) ≤ 3 * r ^ (15 + 1) := Nat.mul_le_mul_left 3 hbern
      have h4 : (2 * (r + 1) ^ 15) * r = (r + 1) ^ 15 * (2 * r) := by ac_rfl
      have h5 : (3 * r ^ 15) * r = 3 * r ^ (15 + 1) := by rw [Nat.mul_assoc, ← Nat.pow_succ]
      have h6 : (2 * (r + 1) ^ 15) * r ≤ (3 * r ^ 15) * r := by
        rw [← h4] at h1
        exact Nat.le_trans h1 (by rw [h2]; exact Nat.le_trans h3 (by rw [h5]; exact Nat.le_refl _))
      rw [Nat.mul_comm _ r, Nat.mul_comm _ r] at h6
      exact Nat.le_of_mul_le_mul_left h6 (by dsimp [r]; omega)
    have hmul : 458 * 2 ^ 18 * (75 + (d + 1)) ^ 15 ≤ 3 * (458 * 2 ^ 18 * (75 + d) ^ 15) := by
      have h1 : 2 * (458 * 2 ^ 18 * (r + 1) ^ 15) ≤ 3 * (458 * 2 ^ 18 * r ^ 15) := by
        have ha : 2 * (458 * 2 ^ 18 * (r + 1) ^ 15) = (458 * 2 ^ 18) * (2 * (r + 1) ^ 15) := by ac_rfl
        have hb : 3 * (458 * 2 ^ 18 * r ^ 15) = (458 * 2 ^ 18) * (3 * r ^ 15) := by ac_rfl
        rw [ha, hb]
        exact Nat.mul_le_mul_left _ hpow15
      have hpos_r : 458 * 2 ^ 18 * (r + 1) ^ 15 ≤ 2 * (458 * 2 ^ 18 * (r + 1) ^ 15) := by omega
      exact Nat.le_trans hpos_r h1
    have hpow3 : 3 ^ (75 + (d + 1) + 1) = 3 * 3 ^ (75 + d + 1) := by
      rw [show 75 + (d + 1) + 1 = (75 + d + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    rw [hpow3]
    omega

private def knightFiniteCheckBool (rBound : Nat) : Bool :=
  (List.range rBound).all fun r =>
    if r = 0 then true else
    (List.range (2 * r)).all fun N =>
      if N ≤ r then true else
      if !(3 ^ r < 2 ^ N) then true else
      if !(3 * (2 ^ N - 3 ^ r) < 16 * r) then true else
      (wordC (dStar N r) % (2 ^ N - 3 ^ r)) != 0

private theorem knightFiniteCheckBool_26 : knightFiniteCheckBool 26 = true := by decide
private theorem knightFiniteCheckBool_75 : knightFiniteCheckBool 75 = true := by decide

private theorem dvd_mul_left_s19 {d a b : Nat} (h : d ∣ b) : d ∣ a * b := by
  rcases h with ⟨q, hq⟩
  exact ⟨a * q, by rw [hq]; ac_rfl⟩

private theorem dvd_wordC_rotOne_iff {d : List Bool} {D : Nat}
    (hD_odd : D % 2 = 1) (hD_mod3 : D % 3 ≠ 0)
    (hD_eq : 2 ^ d.length = 3 ^ ones d + D) (hd_ne : d ≠ []) :
    D ∣ wordC (rotOne d) ↔ D ∣ wordC d := by
  have hodd_dvd : ∀ x, D ∣ 2 * x → D ∣ x := fun x hdvd => by
    rcases hdvd with ⟨q, hq⟩
    have hq_even : q % 2 = 0 := by
      have hm := Nat.mul_mod D q 2
      have h0 : (D * q) % 2 = 0 := by rw [← hq]; omega
      rw [hD_odd] at hm; omega
    refine ⟨q / 2, ?_⟩
    have hq_eq : q = 2 * (q / 2) := by omega
    rw [hq_eq] at hq
    have h2 : D * (2 * (q / 2)) = 2 * (D * (q / 2)) := by ac_rfl
    rw [h2] at hq
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hq
  have h3_dvd : ∀ x, D ∣ 3 * x → D ∣ x := fun x hdvd => by
    rcases hdvd with ⟨q, hq⟩
    have hq_mod3 : q % 3 = 0 := by
      have hm := Nat.mul_mod D q 3
      have h0 : (D * q) % 3 = 0 := by rw [← hq]; omega
      rw [Nat.mul_mod] at h0
      rcases (by omega : D % 3 = 1 ∨ D % 3 = 2) with h1 | h2
      · rw [h1] at h0; omega
      · rw [h2] at h0; omega
    refine ⟨q / 3, ?_⟩
    have hq_eq : q = 3 * (q / 3) := by omega
    rw [hq_eq] at hq
    have h3 : D * (3 * (q / 3)) = 3 * (D * (q / 3)) := by ac_rfl
    rw [h3] at hq
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hq
  cases d with
  | nil => exact absurd rfl hd_ne
  | cons b w =>
    simp only [rotOne]
    cases b
    · have hrot := wordC_rotL_false w
      constructor
      · intro h; rw [← hrot]; exact dvd_mul_left_s19 h
      · intro h; rw [← hrot] at h; exact hodd_dvd _ h
    · have hrot := wordC_rotL_true w
      simp only [List.length_cons, ones] at hD_eq
      have hrel : 2 * wordC (w ++ [true]) = 3 * wordC (true :: w) + D := by omega
      constructor
      · intro h
        have h1 : D ∣ 2 * wordC (w ++ [true]) := dvd_mul_left_s19 h
        rw [hrel] at h1
        have h2 : D ∣ 3 * wordC (true :: w) := by
          rcases h1 with ⟨q, hq⟩
          exact ⟨q - 1, by rw [Nat.mul_sub_left_distrib, Nat.mul_one]; omega⟩
        exact h3_dvd _ h2
      · intro h
        have h1 : D ∣ 3 * wordC (true :: w) + D := Nat.dvd_add (dvd_mul_left_s19 h) (Nat.dvd_refl D)
        rw [← hrel] at h1
        exact hodd_dvd _ h1

private theorem dvd_wordC_rotL_iff {d : List Bool} (k : Nat) (hr : 1 ≤ ones d)
    (h3lt2 : 3 ^ ones d < 2 ^ d.length) :
    (2 ^ d.length - 3 ^ ones d) ∣ wordC (rotL k d) ↔
      (2 ^ d.length - 3 ^ ones d) ∣ wordC d := by
  have hd_pos : 0 < d.length := by
    have := ones_le_length d; omega
  have hd_ne : d ≠ [] := List.ne_nil_of_length_pos hd_pos
  let D := 2 ^ d.length - 3 ^ ones d
  have h2even : 2 ^ d.length % 2 = 0 := by
    have : d.length = (d.length - 1) + 1 := by omega
    rw [this, Nat.pow_succ]; omega
  have h3odd := pow3_odd_s19 (ones d)
  have hD_odd : D % 2 = 1 := by dsimp only [D]; omega
  have h3_mod3 : 3 ^ ones d % 3 = 0 := by
    have : ones d = (ones d - 1) + 1 := by omega
    rw [this, Nat.pow_succ]; omega
  have h2_mod3 : 2 ^ d.length % 3 ≠ 0 := by
    clear h3lt2 hD_odd h3odd h2even h3_mod3 D
    induction d.length with
    | zero => decide
    | succ m ih => rw [Nat.pow_succ]; omega
  have hD_mod3 : D % 3 ≠ 0 := by dsimp only [D]; omega
  have hrotOne_eq : ∀ w : List Bool, w ≠ [] → rotL 1 w = rotOne w := by
    intro w hw
    cases w with
    | nil => exact absurd rfl hw
    | cons b rest =>
      unfold rotL rotOne
      have hlen_ne : (b :: rest).length ≠ 0 := by simp
      simp only [hlen_ne, ↓reduceIte, List.length_cons]
      cases rest with
      | nil => simp
      | cons c cs =>
        have hmod : 1 % (cs.length + 1 + 1) = 1 := Nat.mod_eq_of_lt (by omega)
        simp [hmod]
  induction k with
  | zero => rw [rotL_zero]
  | succ k ih =>
    have hrot_step : rotL (k + 1) d = rotOne (rotL k d) := by
      rw [← rotL_add 1 k d, hrotOne_eq (rotL k d) (List.ne_nil_of_length_pos (by rw [rotL_length]; exact hd_pos))]
    rw [hrot_step]
    have hD_eq : 2 ^ (rotL k d).length = 3 ^ ones (rotL k d) + D := by
      rw [rotL_length, ones_rotL]
      dsimp only [D]; omega
    have hiff := dvd_wordC_rotOne_iff hD_odd hD_mod3 hD_eq
      (List.ne_nil_of_length_pos (by rw [rotL_length]; exact hd_pos))
    exact hiff.trans ih

private theorem knight_finite_check_elim {rBound N r x0 : Nat}
    (hcheck : knightFiniteCheckBool rBound = true)
    (hr : 1 ≤ r) (hr_lt : r < rBound) (hrN : r < N) (hlt2r : N < 2 * r)
    (h3lt2 : 3 ^ r < 2 ^ N) (hgap : 3 * (2 ^ N - 3 ^ r) < 16 * r)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hchr : IsInChristoffelOrbit N r (parityWord N x0)) : False := by
  unfold knightFiniteCheckBool at hcheck
  rw [List.all_eq_true] at hcheck
  have hr_spec := hcheck r (List.mem_range.mpr hr_lt)
  have hr0 : r ≠ 0 := by omega
  simp only [hr0, ↓reduceIte, List.all_eq_true] at hr_spec
  have hN_spec := hr_spec N (List.mem_range.mpr hlt2r)
  have hNr : ¬ (N ≤ r) := by omega
  have hb1 : decide (3 ^ r < 2 ^ N) = true := decide_eq_true h3lt2
  have hb2 : decide (3 * (2 ^ N - 3 ^ r) < 16 * r) = true := decide_eq_true hgap
  simp only [hNr, ↓reduceIte, hb1, hb2, Bool.not_true, Bool.false_eq_true, bne_iff_ne, ne_eq] at hN_spec
  rcases hchr with ⟨k, _, hpw⟩
  have hid := trajectory_identity N x0
  rw [hcyc, hodd, ← wordC_eq_correctionTerm, hpw] at hid
  have hD_pos : 0 < 2 ^ N - 3 ^ r := by omega
  have hdvd_rot : (2 ^ N - 3 ^ r) ∣ wordC (rotL k (dStar N r)) := by
    refine ⟨x0, ?_⟩
    rw [Nat.mul_sub_right_distrib]
    have hle : 3 ^ r * x0 ≤ 2 ^ N * x0 := Nat.mul_le_mul_right x0 (Nat.le_of_lt h3lt2)
    omega
  have hiff := dvd_wordC_rotL_iff k (by rw [dStar_ones N r (by omega) (by omega)]; exact hr)
    (by rw [dStar_length, dStar_ones N r (by omega) (by omega)]; exact h3lt2)
  rw [dStar_length, dStar_ones N r (by omega) (by omega)] at hiff
  have hdvd_star := hiff.mp hdvd_rot
  have hmod0 : wordC (dStar N r) % (2 ^ N - 3 ^ r) = 0 := Nat.mod_eq_zero_of_dvd hdvd_star
  exact hN_spec hmod0

/-- **Route A Farey Cutoff Helper (`knight_routeA_farey_cutoff`, Tier 1, Novelty `(d)`)**:
    Bridges `EliahouTightFareyAndBillionStepExclusion.simple_cycle_zero_rhin_987M_bound` to
    derive `N ≤ 64` for any primitive Case-2 Christoffel high cycle with `r < 623,217,985`. -/
theorem knight_routeA_farey_cutoff (N r x0 : Nat) (hr : 1 ≤ r) (hr_lt : r < 623217985)
    (hprim : ∀ i j, i < j → j < N → iterT i x0 ≠ iterT j x0)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r) (hlt2r : N < 2 * r)
    (_hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hchr : IsInChristoffelOrbit N r (parityWord N x0)) : N ≤ 64 := by
  have hrN : r < N := by
    apply Classical.byContradiction
    intro hle
    have h3lt2_r : 3 ^ r < 2 ^ N := by rw [← hodd]; exact cycle_growth_bound hcyc (by omega)
    have h1 : 2 ^ N ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ r ≤ 3 ^ r := pow2_le_pow3_s19 r
    omega
  have h3lt2 : 3 ^ r < 2 ^ N := by rw [← hodd]; exact cycle_growth_bound hcyc (by omega)
  have hgap := (knight_gap_squeeze N r x0 hr hprim hcyc hlt2r h3lt2 hchr).1
  -- Pick minimum element xmin < 1,340,000,000,000,000,000 via contrapositive of 987M bound
  let vals := (List.range N).map fun j => iterT j x0
  have hex_min : ∃ j_min : Nat, j_min < N ∧ ∀ j : Nat, j < N → iterT j_min x0 ≤ iterT j x0 := by
    have hle_all : ∀ j : Nat, j < N → vals.foldl Nat.min (iterT 0 x0) ≤ iterT j x0 := fun j hj => by
      apply foldl_min_le_mem; exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
    rcases foldl_min_mem_or_init vals (iterT 0 x0) with h0 | ⟨x, hmem, hx⟩
    · exact ⟨0, by omega, fun j hj => by rw [← h0]; exact hle_all j hj⟩
    · rcases List.mem_map.mp hmem with ⟨j_min, hj_min, hxj⟩
      exact ⟨j_min, List.mem_range.mp hj_min, fun j hj => by
        have h := hle_all j hj; rw [hx, ← hxj] at h; exact h⟩
  obtain ⟨j_min, hj_min_lt, hmin_prop⟩ := hex_min
  let xmin := iterT j_min x0
  have hxmin_lt : xmin < 1340000000000000000 := by
    apply Classical.byContradiction
    intro hge
    have h987 := simple_cycle_zero_rhin_987M_bound hcyc (by omega) hprim (by omega)
      (fun j hj => hmin_prop j hj)
    omega
  -- xmax ≤ 4 * xmin < 4 * 1340000000000000000 < 2^63
  obtain ⟨tmax, htmax_lt, htmax_eq⟩ := exists_iterT_eq_cycleMax N x0 (by omega)
  have hrot_min := (cycle_rotL_trajectory x0 N j_min (by omega) hcyc).2
  have hrot_max := (cycle_rotL_trajectory x0 N tmax (by omega) hcyc).2
  rw [hodd, htmax_eq] at hrot_max
  rw [hodd] at hrot_min
  rcases hchr with ⟨k, _, hpw⟩
  rw [hpw, rotL_add] at hrot_min hrot_max
  have hc_min : wordC (dStar N r) ≤ wordC (rotL (k + j_min) (dStar N r)) :=
    wordC_dStar_le_rot N r (k + j_min) hr (by omega)
  have hc_max : wordC (rotL (k + tmax) (dStar N r)) ≤ wordC (dChrLo N r) := by
    rw [← wordCMax_dStar_eq N r hr hrN]; exact le_wordCMax (dStar N r) (k + tmax)
  have h4 := wordC_dChrLo_le_four_dStar N r hr hrN hlt2r
  have hD_pos : 0 < 2 ^ N - 3 ^ r := by omega
  have hxmax_le : cycleMax N x0 ≤ 4 * xmin := by
    have hmul : (2 ^ N - 3 ^ r) * cycleMax N x0 ≤ (2 ^ N - 3 ^ r) * (4 * xmin) := by
      calc (2 ^ N - 3 ^ r) * cycleMax N x0
          = wordC (rotL (k + tmax) (dStar N r)) := hrot_max
        _ ≤ wordC (dChrLo N r) := hc_max
        _ ≤ 4 * wordC (dStar N r) := h4
        _ ≤ 4 * wordC (rotL (k + j_min) (dStar N r)) := Nat.mul_le_mul_left 4 hc_min
        _ = (2 ^ N - 3 ^ r) * (4 * xmin) := by rw [← hrot_min]; ac_rfl
    exact Nat.le_of_mul_le_mul_left hmul hD_pos
  have hpow_lt : 2 ^ (N - 2) < 2 ^ 63 := by
    have h63 : 4 * 1340000000000000000 < 2 ^ 63 := by decide
    omega
  apply Classical.byContradiction
  intro hN65
  have h63_le : 2 ^ 63 ≤ 2 ^ (N - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem routeB_collapse_of_milestone {pL qL pU qU R c N r : Nat}
    (hm : FareyMilestone pL qL pU qU R c)
    (hr : 1 ≤ r) (hrR : r < R) (h3lt2 : 3 ^ r < 2 ^ N) :
    3 ^ r ≤ c * (2 ^ N - 3 ^ r) := by
  have hrat := hm.best N r hr hrR h3lt2
  have hmul1 : (c + 1) * 3 ^ qU * 3 ^ r ≤ c * 2 ^ pU * 3 ^ r :=
    Nat.mul_le_mul_right (3 ^ r) hm.hmargin
  have hmul2 : c * (2 ^ pU * 3 ^ r) ≤ c * (2 ^ N * 3 ^ qU) :=
    Nat.mul_le_mul_left c hrat
  have hL : (c + 1) * 3 ^ qU * 3 ^ r = 3 ^ qU * ((c + 1) * 3 ^ r) := by ac_rfl
  have hM : c * 2 ^ pU * 3 ^ r = c * (2 ^ pU * 3 ^ r) := by ac_rfl
  have hR : c * (2 ^ N * 3 ^ qU) = 3 ^ qU * (c * 2 ^ N) := by ac_rfl
  rw [hL, hM] at hmul1
  rw [hR] at hmul2
  have h3le : (c + 1) * 3 ^ r ≤ c * 2 ^ N :=
    Nat.le_of_mul_le_mul_left (Nat.le_trans hmul1 hmul2) (Nat.pow_pos (by decide))
  rw [Nat.mul_sub_left_distrib]
  rw [Nat.add_mul, Nat.one_mul] at h3le
  omega

/-- **Theorem 2.4 (`knight_unconditional_below`, Tier 1, Novelty `(a)`)**:
    Unconditional (zero `Log23IrrationalityMeasure`, zero Barina) non-existence of nontrivial
    positive-integer Christoffel high cycles whenever `2 * r ≤ N` OR `r < 623,217,985`,
    covering both `gcd(N, r) = 1` and `gcd(N, r) > 1`, proved via Route B
    (`farey_milestone_623217985.best` + `.hmargin` collapsing `r' ≤ 25`). -/
theorem knight_unconditional_below (N r x0 : Nat) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hchr : IsInChristoffelOrbit N r (parityWord N x0))
    (hbelow : 2 * r ≤ N ∨ r < 623217985) : False := by
  obtain ⟨hr', hrN', _, h3lt2', hcyc', hodd', hmin', hchr', hprim'⟩ :=
    knight_nonprimitive_reduction N r x0 hr hrN hcyc hodd hmin hchr
  let g := Nat.gcd N r
  let N' := N / g
  let r' := r / g
  by_cases hge : 2 * r' ≤ N'
  · exact knight_case1_ge_2r N' r' x0 hr' hge hcyc' hmin' hchr'
  · have hlt2r' : N' < 2 * r' := by omega
    have hr'_lt : r' < 623217985 := by
      rcases hbelow with h2r | hr_lt
      · exfalso
        have hNg : N = g * N' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left N r)).symm
        have hrg : r = g * r' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right N r)).symm
        have h1 : g * (2 * r') ≤ g * N' := by
          have : g * (2 * r') = 2 * (g * r') := by ac_rfl
          rw [this, ← hrg, ← hNg]; exact h2r
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right N (by omega)
        have : 2 * r' ≤ N' := Nat.le_of_mul_le_mul_left h1 hg_pos
        omega
      · have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right N (by omega)
        have hr_le : r' ≤ r := Nat.div_le_self r g
        omega
    have hgap := (knight_gap_squeeze N' r' x0 hr' hprim' hcyc' hlt2r' h3lt2' hchr').2
    -- Route B: farey_milestone_623217985.best + .hmargin gives 3^r' ≤ 9447915811 * (2^N' - 3^r')
    have hrouteB : 3 ^ r' ≤ 9447915811 * (2 ^ N' - 3 ^ r') :=
      routeB_collapse_of_milestone farey_milestone_623217985 hr' hr'_lt h3lt2'
    have hcomb : 3 ^ (r' + 1) < 16 * 9447915811 * r' := by
      rw [Nat.pow_succ, Nat.mul_comm (3 ^ r') 3]
      calc 3 * 3 ^ r' ≤ 3 * (9447915811 * (2 ^ N' - 3 ^ r')) := Nat.mul_le_mul_left 3 hrouteB
        _ = 9447915811 * (3 * (2 ^ N' - 3 ^ r')) := by ac_rfl
        _ < 9447915811 * (16 * r') := Nat.mul_lt_mul_of_pos_left hgap (by decide)
        _ = 16 * 9447915811 * r' := by ac_rfl
    have hr'_le25 : r' < 26 := by
      apply Classical.byContradiction
      intro hge26
      have ht := knight_routeB_threshold (r' - 26)
      have heq : 26 + (r' - 26) = r' := by omega
      rw [heq] at ht
      omega
    exact knight_finite_check_elim knightFiniteCheckBool_26 hr' hr'_le25 hrN' hlt2r' h3lt2' hgap
      hcyc' hodd' hchr'

/-- **Theorem 2.5 (`knight_no_nontrivial_high_cycle`, Tier 2 under `Log23IrrationalityMeasure 14 458`, Novelty `(a)`)**:
    For ALL integers `1 ≤ r < N` (covering both `gcd(N, r) = 1` and `gcd(N, r) > 1`, zero Barina),
    there exists no nontrivial positive-integer Christoffel high cycle under Rhin's
    `Log23IrrationalityMeasure 14 458`. (Case `N ≥ 2r` and `r < 623,217,985` are Tier 1.) -/
theorem knight_no_nontrivial_high_cycle (hlog : Log23IrrationalityMeasure 14 458)
    (N r x0 : Nat) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hchr : IsInChristoffelOrbit N r (parityWord N x0)) : False := by
  by_cases hbelow : 2 * r ≤ N ∨ r < 623217985
  · exact knight_unconditional_below N r x0 hr hrN hcyc hodd hmin hchr hbelow
  · obtain ⟨hr', hrN', _, h3lt2', hcyc', hodd', hmin', hchr', hprim'⟩ :=
      knight_nonprimitive_reduction N r x0 hr hrN hcyc hodd hmin hchr
    let g := Nat.gcd N r
    let N' := N / g
    let r' := r / g
    by_cases hge : 2 * r' ≤ N'
    · exact knight_case1_ge_2r N' r' x0 hr' hge hcyc' hmin' hchr'
    · have hlt2r' : N' < 2 * r' := by omega
      have hgap := (knight_gap_squeeze N' r' x0 hr' hprim' hcyc' hlt2r' h3lt2' hchr').2
      by_cases hr75 : r' < 75
      · exact knight_finite_check_elim knightFiniteCheckBool_75 hr' hr75 hrN' hlt2r' h3lt2' hgap
          hcyc' hodd' hchr'
      · have hr'_ge75 : 75 ≤ r' := by omega
        have hN'_ge2 : 2 ≤ N' := Nat.le_trans (by omega : 2 ≤ r' + 1) hrN'
        have hrhin := hlog.2 N' r' hN'_ge2 hr' h3lt2'
        have hN14 : N' ^ 14 ≤ (2 * r') ^ 14 := Nat.pow_le_pow_left (by omega) 14
        have hupper : 3 ^ (r' + 1) < 458 * 2 ^ 18 * r' ^ 15 := by
          rw [Nat.pow_succ, Nat.mul_comm (3 ^ r') 3]
          calc 3 * 3 ^ r'
              ≤ 3 * (458 * N' ^ 14 * (2 ^ N' - 3 ^ r')) := Nat.mul_le_mul_left 3 hrhin
            _ = 458 * N' ^ 14 * (3 * (2 ^ N' - 3 ^ r')) := by ac_rfl
            _ ≤ 458 * (2 * r') ^ 14 * (3 * (2 ^ N' - 3 ^ r')) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 458 hN14)
            _ < 458 * (2 * r') ^ 14 * (16 * r') :=
                Nat.mul_lt_mul_of_pos_left hgap (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))
            _ = 458 * 2 ^ 18 * r' ^ 15 := by
                rw [Nat.mul_pow, show (16 : Nat) = 2 ^ 4 by decide, Nat.pow_succ r' 14]
                have h218 : 2 ^ 14 * 2 ^ 4 = 2 ^ 18 := by decide
                calc 458 * (2 ^ 14 * r' ^ 14) * (2 ^ 4 * r')
                    = 458 * (2 ^ 14 * 2 ^ 4) * (r' ^ 14 * r') := by ac_rfl
                  _ = 458 * 2 ^ 18 * (r' ^ 14 * r') := by rw [h218]
        have ht := knight_rhin_threshold (r' - 75)
        have heq : 75 + (r' - 75) = r' := by omega
        rw [heq] at ht
        omega

/-! ## Section 6: Mandatory Non-Vacuity & Control-Group Anchor Instances (`S19-Anchor-Instances`, Tier 1, `(d)`) -/

/-- Anchor 1 (`3n+1` trivial positive cycle `1 → 2 → 1` at `(2, 1)`, `x_min = 1`):
    shows `IsChristoffelHighCycle 2 1 1`, confirming `2 ≤ xmin` is strictly required. -/
theorem anchor_positive_trivial_cycle_2_1 :
    IsChristoffelHighCycle 2 1 1 ∧
    parityWord 2 1 = dStar 2 1 ∧
    wordC (dStar 2 1) = 1 ∧
    (2 ^ 2 - 3 ^ 1) * 1 = wordC (dStar 2 1) := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, ⟨0, by decide, by decide⟩⟩,
    by decide, by decide, by decide⟩

/-- Parity word for `3n-1` map `TMinus`. -/
def parityWordMinus : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, n => parityWordMinus k n ++ [decide (iterTMinus k n % 2 = 1)]

/-- Anchor 2 (`3n-1` positive Christoffel high cycle `5 → 7 → 10 → 5` at `(3, 2)`):
    witnesses `3^2 - 2^3 = 1 > 0` (`3n-1` sign flip) with `parityWordMinus 3 5 = dStar 3 2`
    and `ValidChainMinus [{ r := 2, e := 1, u := 1 }] 2 1`. -/
theorem anchor_3n_minus_1_christoffel_5 :
    iterTMinus 3 5 = 5 ∧
    (∀ j < 3, 5 ≤ iterTMinus j 5) ∧
    parityWordMinus 3 5 = dStar 3 2 ∧
    wordC (dStar 3 2) = 5 ∧
    (3 ^ 2 - 2 ^ 3) * 5 = wordC (dStar 3 2) ∧
    ValidChainMinus [{ r := 2, e := 1, u := 1 }] 2 1 := by
  refine ⟨TMinus_cycle_5, ?_, by decide, by decide, by decide, ⟨by decide, by decide⟩⟩
  intro j hj
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> decide

/-- `5n+1` parity word of length `k` starting from `n`. -/
def parityWord5 : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, n => parityWord5 k n ++ [decide (parity5 k n = 1)]

/-- `5n+1` remainder functional `C_5(d)`. -/
def wordC5Aux (acc pow2 : Nat) : List Bool → Nat
  | [] => acc
  | false :: rest => wordC5Aux acc (2 * pow2) rest
  | true :: rest => wordC5Aux (5 * acc + pow2) (2 * pow2) rest

def wordC5 (d : List Bool) : Nat :=
  wordC5Aux 0 1 d

/-- Anchor 3 (`5n+1` Steiner 1-circuit `13`-cycle at `(7, 3)`):
    witnesses multiplier `5 ≠ 3` with `2^7 - 5^3 = 3 ∣ 39 = wordC5 (1^3 0^4)`. -/
theorem anchor_5n_plus_1_steiner_13 :
    iterT5 7 13 = 13 ∧
    oddCount5 7 13 = 3 ∧
    (∀ j < 7, 13 ≤ iterT5 j 13) ∧
    parityWord5 7 13 = List.replicate 3 true ++ List.replicate 4 false ∧
    wordC5 (parityWord5 7 13) = 39 ∧
    (2 ^ 7 - 5 ^ 3) * 13 = wordC5 (parityWord5 7 13) := by
  refine ⟨by decide, by decide, ?_, by decide, by decide, by decide⟩
  intro j hj
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Anchor 4 (`ℚ ∩ ℤ_{(2)}` Christoffel rational high cycle `101/47` at `(7, 4)`):
    exhibits `Δ = 47 ∤ 101`, `101 / 47 > 2` (`2 * 47 < 101`), `wordCMax (dStar 7 4) = 286 < 47 * 2^5`,
    and the exact `L = 5` window collision at `t1 = 1` (`175/47`) and `t2 = 3` (`143/47`),
    proving `iterT_eq_of_parity_window_eq` and `knight_no_nontrivial_high_cycle` strictly
    require `ℤ`-integrality (`No-Go #4`). -/
theorem anchor_rational_Z2_christoffel_101_47 :
    2 ^ 7 - 3 ^ 4 = 47 ∧
    wordC (dStar 7 4) = 101 ∧
    2 * 47 < 101 ∧
    101 % 47 ≠ 0 ∧
    wordC (rotL 1 (dStar 7 4)) = 175 ∧
    wordC (rotL 3 (dStar 7 4)) = 143 ∧
    175 < 47 * 2 ^ 5 ∧
    143 < 47 * 2 ^ 5 ∧
    cyclicWindow (dStar 7 4) 5 1 = cyclicWindow (dStar 7 4) 5 3 ∧
    175 ≠ 143 ∧
    wordCMax (dStar 7 4) = 286 ∧
    286 < 47 * 2 ^ (7 - 2) := by
  decide

end CollatzResearch
