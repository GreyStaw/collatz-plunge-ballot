import CollatzResearch

/-!
# `MainResults`: 91 Headline Theorems Facade (`E:\CollatzResearch\lean\MainResults.lean`)

Standalone facade module re-exporting 91 Tier 1 (unconditional) and Tier 2
(conditional on explicit `Log23IrrationalityMeasure 14 458`, Rhin 1987) headline
theorems across Stages 1–26 of `CollatzResearch` in pure-`Init` Lean 4
(`leanprover/lean4:v4.14.0`, zero Mathlib, zero custom postulates, zero placeholders).

Note:
- Tier 5 conjecture-conditional reductions (`PolyMinEKGrowth`, `EffectiveABC`)
  are intentionally omitted from this facade.
- Standalone benchmark formalizations `Benchmarks/Steiner.lean` (`CollatzBenchmarks`,
  Steiner 1977 1-block cycles), `Benchmarks/Simons2Cycle.lean` (`CollatzBenchmarks`,
  Simons 2005 2-block cycles), and `Benchmarks/CoupledDescent/{CoupledDescentCert,CoupledDescentThreshold}.lean`
  remain standalone and are not imported here.
-/

open CollatzResearch

namespace MainResults

/-- **1. Exact Trajectory Identity** *(Stage 1, Tier 1 — Unconditional)*.

For all `k, n : Nat`, `2 ^ k * iterT k n = 3 ^ (oddCount k n) * n + correctionTerm k n`.

- **Literature comparison**: Pure-`Init` formalization of the foundational algebraic
  trajectory / wave identity for the compressed Collatz map `T` (Terras 1976;
  Lagarias 1985; Eliahou 1993; Bernstein 1994).
- **Caveats**: Foundational elementary identity only; makes no claim toward orbit
  convergence or cycle non-existence. -/
theorem main_trajectory_identity (k n : Nat) :
    2 ^ k * iterT k n = 3 ^ (oddCount k n) * n + correctionTerm k n :=
  trajectory_identity k n

/-- **2. Modular Symmetry Obstruction (`No-Go #1`)** *(Stage 1, Tier 1 — Unconditional)*.

For every modulus `M`, step count `k`, and `z : Int`,
`iterTZ k (-z) + iterTZMinus k z ≡ 0 (mod M)`.

- **Literature comparison**: Contrasts `3n + 1` (`iterTZ`) with `3n - 1` (`iterTZMinus`,
  which possesses nontrivial positive cycles `{1, 5, 17}` as negative `3n + 1` cycles),
  explaining why profinite `ℤ̂ = ∏_p ℤ_p` / finite-modulus congruence methods
  (cf. Lagarias 1985; Wirsching 1998) cannot distinguish `3n + 1` from `3n - 1`.
- **Caveats**: Blocks purely finite-modulus or `ℤ̂`-local arguments invariant under
  `z ↦ -z` symmetry; does not obstruct Archimedean or order-sensitive arguments. -/
theorem main_modular_symmetry_no_go (M k : Nat) (z : Int) :
    (iterTZ k (-z) + iterTZMinus k z) % (M : Int) = 0 :=
  modular_symmetry_no_go M k z

/-- **3. `𝔽₃[[z]]` Differential-Mahler Equivalence** *(Stage 1, Tier 1 — Unconditional)*.

`CollatzConjecture` holds if and only if every formal power series `g : FPS3` with
`g 0 = 0` solving `FPS3.CollatzDiffEq g` satisfies `g n = g 1` for all `n ≥ 1`.

- **Literature comparison**: Pure-`Init` algebraic-series equivalence for the
  second-order `𝔽₃[[z]]` differential-Mahler equation `(G(z) - G(z²))³ + z³ G''(z²) = 0`,
  complementing the `𝔽₂[[z]]` Artin–Schreier equivalence and the finite-Hankel-rank
  collapse theorem (`fps2_finite_hankel_rank_collapse`).
- **Caveats**: Equivalent reformulation of `CollatzConjecture` only; does not solve
  the differential-Mahler equation or rule out infinite-Hankel-rank solutions. -/
theorem main_collatz_iff_f3_diff_mahler :
    CollatzConjecture ↔
      ∀ g : FPS3, g 0 = 0 → FPS3.CollatzDiffEq g → ∀ n : Nat, 1 ≤ n → g n = g 1 :=
  FPS3.collatz_iff_f3_diff_mahler

/-- **4. Nonconstant `𝔽₃[[z]]` Solution for `3n - 1`** *(Stage 1, Tier 1 — Unconditional)*.

There exists `g : FPS3` with `g 0 = 0`, `FPS3.TMinusDiffEq g`, and `g 5 ≠ g 1`.

- **Literature comparison**: Separates the twin differential-Mahler equation for `3n - 1`
  (`TMinus`) from `3n + 1` uniqueness via the nontrivial `3n - 1` cycle containing `5`
  (cf. `main_modular_symmetry_no_go` and `main_collatz_iff_f3_diff_mahler`).
- **Caveats**: Negative separation witness for `3n - 1` only; does not establish
  solution uniqueness for `FPS3.CollatzDiffEq`. -/
theorem main_tminus_has_nonconstant_f3_solution :
    ∃ g : FPS3, g 0 = 0 ∧ FPS3.TMinusDiffEq g ∧ g 5 ≠ g 1 :=
  FPS3.tminus_has_nonconstant_f3_solution

/-- **5. Orthogonal Halves Decomposition** *(Stage 2, Tier 1 — Unconditional)*.

`CollatzConjecture` holds if and only if every `n ≥ 1` has eventually periodic parity
(`EventuallyPeriodicParity n`, Half I) and there are no nontrivial positive cycles
(`NoNonTrivialPositiveCycles`, Half II).

- **Literature comparison**: Pure-`Init` formalization of the classical divergence vs.
  cycle dichotomy via `2`-adic parity-sequence injectivity (Terras 1976; Lagarias 1985).
- **Caveats**: Structural equivalence only; resolving either half alone does not
  prove `CollatzConjecture`. -/
theorem main_collatz_iff_orthogonal_halves :
    CollatzConjecture ↔
      (∀ n : Nat, 1 ≤ n → EventuallyPeriodicParity n) ∧
      NoNonTrivialPositiveCycles :=
  collatz_iff_orthogonal_halves

/-- **6. Exact Wave-Sum Divisibility Equivalence for Half II** *(Stage 2, Tier 1 — Unconditional)*.

`NoNonTrivialPositiveCycles` holds if and only if no nonempty positive-exponent block
list `b0 :: rest` satisfies `3^S < 2^k`, `(2^k - 3^S) ∣ waveSum (b0 :: rest)`, and
`2^k - 3^S < waveSum (b0 :: rest)`.

- **Literature comparison**: Pure-`Init` scalar Diophantine reformulation of cycle
  existence (`D ∣ W` with `D = 2^k - 3^S > 0`), underlying Steiner (1977, standalone
  `Benchmarks/Steiner.lean`), Eliahou (1993), Simons (2005, standalone
  `Benchmarks/Simons2Cycle.lean`), Simons–de Weger (2005), and Hercher (2023).
- **Caveats**: Equivalent reformulation of Half II only; the core divisibility
  condition `D ∣ W` remains open for arbitrary block counts (see `No-Go #4`,
  `main_uniform_rational_glued_barrier_nogo4`). -/
theorem main_half2_iff_no_nontrivial_waveSum_dvd :
    NoNonTrivialPositiveCycles ↔
      ¬ ∃ (b0 : Block) (rest : List Block),
          (∀ b ∈ b0 :: rest, 1 ≤ b.r ∧ 1 ≤ b.e) ∧
          3 ^ sumR (b0 :: rest) < 2 ^ sumRE (b0 :: rest) ∧
          (2 ^ sumRE (b0 :: rest) - 3 ^ sumR (b0 :: rest)) ∣ waveSum (b0 :: rest) ∧
          (2 ^ sumRE (b0 :: rest) - 3 ^ sumR (b0 :: rest)) < waveSum (b0 :: rest) :=
  half2_iff_no_nontrivial_waveSum_dvd

/-- **7. Unconditional `m^(1/22)` Surplus Shannon Exclusion (Half I)** *(Stage 4, Tier 1 — Unconditional)*.

Any `n ≥ 1` whose forward iterates satisfy `2^m ≤ M₂ · 3^{S_m(T^t n)}` and
`3^{S_m(T^t n)} ≤ f(m) · 2^m` with monotone `f(m)^22 ≤ M₁^22 · (m + 1)` has
eventually periodic parity.

- **Literature comparison**: Unconditional bit-pack / Shannon-entropy exclusion of
  sublinear `m^(1/22)` surplus divergence (since `1/22 < (1 - H₂(5/8)) / H₂(5/8)`),
  extending `bounded_surplus_InEK_impossible` and distinct from Tao's (2019/2022)
  logarithmic-density result and Tier 5 `PolyMinEKGrowth` reductions.
- **Caveats**: Excludes only two-sided sublinear `O(m^(1/22))` multiplicative surplus;
  leaves `O(log n)` (`InEK`) and general divergent trajectories open. -/
theorem main_sublinear_pow22_surplus_shannon_exclusion
    {n M₁ M₂ : Nat} (hn : 1 ≤ n) (hM1 : 1 ≤ M₁) (hM2 : 1 ≤ M₂)
    (f : Nat → Nat) (hf_mono : ∀ a b : Nat, a ≤ b → f a ≤ f b)
    (hsub : ∀ m : Nat, (f m) ^ 22 ≤ M₁ ^ 22 * (m + 1))
    (hlo : ∀ t m : Nat, 2 ^ m ≤ M₂ * 3 ^ oddCount m (iterT t n))
    (hhi : ∀ t m : Nat, 3 ^ oddCount m (iterT t n) ≤ f m * 2 ^ m) :
    EventuallyPeriodicParity n :=
  sublinear_pow22_surplus_shannon_exclusion hn hM1 hM2 f hf_mono hsub hlo hhi

/-- **8. Effective Brox Few-Peaks Non-Existence** *(Stage 7, Tier 2 — Conditional on `Log23IrrationalityMeasure 14 458`)*.

Under `Log23IrrationalityMeasure 14 458` (Rhin 1987), for every `p ≥ 0` and `q ≥ 1`
there is an explicit `X ≥ 1` above which no minimal closed `ValidChain` of arbitrary
block count `m` satisfies `2^(q · P_exp) ≤ (len2 x_min)^p`.

- **Literature comparison**: Effective non-existence counterpart of Brox (2000,
  *Acta Arith.* 92), who proved ineffective finiteness for `δ(Γ) < 2 log |Γ|` descents;
  generalizes standalone `Benchmarks/Steiner.lean` (`m = 1`, `P_exp = 1`) and
  `Benchmarks/Simons2Cycle.lean` (`m = 2`, `P_exp ≤ 2`) to arbitrary `m` and every
  logarithmic peak budget `(p/q) log₂ L₂`.
- **Caveats**: Conditional on Rhin's (1987) `Log23IrrationalityMeasure 14 458`; `X`
  depends effectively on `(p, q)`; does not exclude `P_exp` growing faster than
  `(p/q) log₂ L₂` (see `main_no_cycle_sublinear_peaks_ge_2pow931706_of_log23`). -/
theorem main_no_cycle_few_peaks_of_log23
    (hlog : Log23IrrationalityMeasure 14 458) (p q : Nat) (hq : 1 ≤ q) :
    ∃ X : Nat, 1 ≤ X ∧ ∀ (b0 : Block) (bs : List Block),
      (∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
      ValidChain (b0 :: bs) b0.r b0.u →
      (∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b) →
      X ≤ blockX b0 →
      2 ^ (q * expansiveBlockCount (b0 :: bs)) ≤ (len2 (blockX b0)) ^ p →
      False :=
  no_cycle_few_peaks_of_log23 hlog p q hq

/-- **9. Arbitrary-`m` Exclusion of `P_exp ≤ 5` Above `2.169 × 10²⁰ < 2⁶⁸`** *(Stage 7, Tier 2 — Conditional on `Log23IrrationalityMeasure 14 458`)*.

Under `Log23IrrationalityMeasure 14 458`, every minimal nontrivial `iterT` cycle with
`216903977904651231344 ≤ n` has `6 ≤ expansiveBlockCount (b0 :: rest)` (excluding
`P_exp ≤ 5` for arbitrary block count `m`).

- **Literature comparison**: Extends fixed-`m` cycle exclusions of Steiner (1977,
  standalone `Benchmarks/Steiner.lean`, `m = 1`), Simons (2005, standalone
  `Benchmarks/Simons2Cycle.lean`, `m = 2`), Simons–de Weger (2005, `m ≤ 68`),
  Eliahou (1993), and Hercher (2023, `m ≤ 91`) to arbitrary `m` for `P_exp ≤ 5`
  above `2.169 × 10²⁰ < 2⁶⁸`.
- **Caveats**: Conditional on Rhin `Log23IrrationalityMeasure 14 458`. The Lean proof
  covers `n ≥ 216,903,977,904,651,231,344 ≈ 2.169 × 10²⁰ < 2⁶⁸`; excluding `P_exp ≤ 5`
  for all `n ≥ 2` requires pairing with Barina's external computational verification
  (2020/2025, Tier 4) on `[2, 2.169 × 10²⁰) ⊂ [2, 2⁶⁸)`. Does not cover `P_exp ≥ 6`. -/
theorem main_iterT_cycle_ge_216P_expansiveBlockCount_ge_6
    (hlog : Log23IrrationalityMeasure 14 458)
    {n k : Nat} (hn : 216903977904651231344 ≤ n) (hk : 1 ≤ k) (hcyc : iterT k n = n)
    (hmin : ∀ j : Nat, j < k → n ≤ iterT j n) :
    ∃ (b0 : Block) (rest : List Block),
      n = blockX b0 ∧
      (∀ b ∈ b0 :: rest, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) ∧
      sumRE (b0 :: rest) = k ∧
      ValidChain (b0 :: rest) b0.r b0.u ∧
      6 ≤ expansiveBlockCount (b0 :: rest) :=
  iterT_cycle_ge_216P_expansiveBlockCount_ge_6 hlog hn hk hcyc hmin

/-- **10. Explicit Linear Peak Frontier Above `2^931706`** *(Stage 7, Tier 2 — Conditional on `Log23IrrationalityMeasure 14 458`)*.

Under `Log23IrrationalityMeasure 14 458`, no minimal closed `ValidChain` of arbitrary
block count `m` satisfies `2^931706 ≤ blockX b0` and
`4088 * expansiveBlockCount (b0 :: bs) < 25 * len2 (blockX b0)`.

- **Literature comparison**: Pushes the effective peak-count boundary from the
  logarithmic regime of Brox (2000) (and fixed-`m` results of Simons–de Weger 2005,
  Hercher 2023, and standalone `Benchmarks/Steiner.lean` / `Benchmarks/Simons2Cycle.lean`)
  to an explicit linear fraction `P_exp < (25 / 4088) · L₂` above `2^931706`.
- **Caveats**: Conditional on Rhin `Log23IrrationalityMeasure 14 458`; leaves cycles
  with `4088 * P_exp ≥ 25 * len2 (blockX b0)` or with `blockX b0 < 2^931706` (when
  `P_exp ≥ 6`) open. -/
theorem main_no_cycle_sublinear_peaks_ge_2pow931706_of_log23
    (hlog : Log23IrrationalityMeasure 14 458)
    (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b)
    (hxm : 2 ^ 931706 ≤ blockX b0)
    (hP : 4088 * expansiveBlockCount (b0 :: bs) < 25 * len2 (blockX b0)) : False :=
  no_cycle_sublinear_peaks_ge_2pow931706_of_log23 hlog b0 bs hpos hcyc hmin hxm hP

/-- **11. Global Mechanism 1 (`[(2,1)]^a ++ [(1,1)]^b`) Cycle Non-Existence** *(Stage 7, Tier 2 — Conditional on `Log23IrrationalityMeasure 14 458`)*.

Under `Log23IrrationalityMeasure 14 458`, no `ValidChain` (`1 ≤ b0.u`) has `(r, e)`
signature equal to a cyclic rotation of `[(2, 1)]^a ++ [(1, 1)]^b` for any `a, b ≥ 1`.

- **Literature comparison**: Excludes the entire infinite 2-run family `[(2,1)]^a ++ [(1,1)]^b`
  (arbitrary `m = a + b` and `P_exp = a`) without using Barina `< 2^68`, Simons–de Weger
  (2005), or Hercher (2023), complementing standalone `Benchmarks/Steiner.lean` (`m = 1`)
  and `Benchmarks/Simons2Cycle.lean` (`m = 2`).
- **Caveats**: Conditional on Rhin `Log23IrrationalityMeasure 14 458` (note that the
  finite sub-regime `2a + b < 971` is unconditional in `Mechanism1Nonexistence.lean`);
  covers only cyclic rotations of the 2-run signature `[(2,1)]^a ++ [(1,1)]^b`. -/
theorem main_no_mechanism1_validChain_of_log23
    (hlog : Log23IrrationalityMeasure 14 458)
    {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (b0 : Block) (bs : List Block)
    (hu0 : 1 ≤ b0.u)
    (hvc : ValidChain (b0 :: bs) b0.r b0.u)
    (hrot : ∃ j : Nat, blockRE (rotateBlocks j (b0 :: bs)) = mechanism1RE a b) : False :=
  no_mechanism1_validChain_of_log23 hlog ha hb b0 bs hu0 hvc hrot

/-- **12. Uniform Glued `ℚ_{>0} ∩ ℤ_{(2)}^×` Rational Barrier (`No-Go #4`)** *(Stage 8, Tier 1 — Unconditional)*.

For any irrationality measure `Log23IrrationalityMeasure A C₁` and any `M : Nat`,
constructs glued `(r, e) ∈ {(2, 1), (1, 1)}` chains of length `m ≥ M` and
`P_exp = 2S - k ≥ M` satisfying `S ≥ 1636`, `x_j^{100} < D^{137}`, `3 x_j + D < D²`,
`2^k X_0^m < 3^S (X_0 + D)^m`, and `2^{9k}(2 X_0 - 5D) < 3^{9S}(2 X_0 + (6S - 5)D)`,
while `¬ (D ∣ waveSum (b0 :: bs))`.

- **Literature comparison**: Explains why the low-`m` Archimedean + `2`-adic methods
  that close standalone `Benchmarks/Steiner.lean` (`m = 1`), standalone
  `Benchmarks/Simons2Cycle.lean` (`m = 2`), and Simons–de Weger (2005) / Hercher (2023)
  cannot close Half II at large `m` without enforcing odd-prime integrality (`D ∣ W`):
  glued rational `ℚ_{>0} ∩ ℤ_{(2)}^×` cycles satisfy every inequality up to `x_j^{100} < D^{137}`.
- **Caveats**: Unconditional theorem (universally quantified over `{A C₁}` and
  `Log23IrrationalityMeasure A C₁` purely to set the Farey scale); blocks only Half-II
  proof attempts that do not use odd-prime integrality (`D ∣ W` / `v_p ≥ 0`). -/
theorem main_uniform_rational_glued_barrier_nogo4
    {A C₁ : Nat} (hlog : Log23IrrationalityMeasure A C₁) (M : Nat) :
    ∃ (k S m D : Nat) (b0 : Block) (bs : List Block),
      M ≤ m ∧ 1636 ≤ S ∧ m < S ∧ 2 ≤ k ∧ Nat.gcd k S = 1 ∧ 3 ^ S < 2 ^ k ∧ 2 ^ k < 2 * 3 ^ S ∧
      D = 2 ^ k - 3 ^ S ∧ 5 ≤ D ∧ D % 2 = 1 ∧ D % 3 ≠ 0 ∧ S * D < 3 ^ S ∧ 3 ^ S ≤ C₁ * k ^ A * D ∧
      sumR (b0 :: bs) = S ∧ sumRE (b0 :: bs) = k ∧ (b0 :: bs).length = m ∧
      (∀ b ∈ b0 :: bs, (b.r = 2 ∨ b.r = 1) ∧ b.e = 1) ∧
      expansiveBlockCount (b0 :: bs) = 2 * S - k ∧ M ≤ expansiveBlockCount (b0 :: bs) ∧
      D < waveSum (b0 :: bs) ∧
      (∀ j, 1 ≤ rotU j (b0 :: bs) ∧ rotU j (b0 :: bs) % 2 = 1 ∧ rotU j (b0 :: bs) % 3 ≠ 0 ∧
        5 * D ≤ 2 * rotX j (b0 :: bs) ∧ (rotX j (b0 :: bs)) ^ 100 < D ^ 137 ∧
        3 * rotX j (b0 :: bs) + D < D ^ 2) ∧
      2 ^ k * (rotX 0 (b0 :: bs)) ^ m < 3 ^ S * (rotX 0 (b0 :: bs) + D) ^ m ∧
      2 ^ (9 * k) * (2 * rotX 0 (b0 :: bs) - 5 * D) <
        3 ^ (9 * S) * (2 * rotX 0 (b0 :: bs) + (6 * S - 5) * D) ∧
      ¬ (D ∣ waveSum (b0 :: bs)) :=
  uniform_rational_glued_barrier_nogo4 hlog M

/-- **13. Residue-Blindness Meta-Barrier (Stage 9 Track C)** *(Stage 9, Tier 1 — Unconditional)*.

Any set predicate `Φ : (Nat → Prop) → Prop` invariant under `(2^k, 3^K)` joint
congruence profiles (`HasPow2Pow3Profile`) and holding on `ComponentOfOne` also holds
on any nonempty `ExceptionalSet`.

- **Literature comparison**: Formalizes the residue-blindness obstruction behind
  predecessor-tree congruence density results (cf. Lagarias 1985; Wirsching 1998):
  any nonempty `ExceptionalSet` hits every `2^k · 3^K` residue class (even non-units
  mod `3^K`), matching `ComponentOfOne` profile-for-profile.
- **Caveats**: This is the **Stage 9 Track C residue-blindness meta-barrier**, which is
  distinct from **Track B `No-Go #5` (Counting Indistinguishability)** — an unformalized
  constraint-level + `3n - 1` numeric counting barrier in `[x^{0.84}, x]` (Krasikov–Lagarias
  2003). Does not obstruct arguments sensitive to non-congruence / Archimedean / `T`-specific
  growth properties. -/
theorem main_residue_blindness_meta_barrier
    (Φ : (Nat → Prop) → Prop)
    (hInv : ∀ S₁ S₂ : Nat → Prop,
      (∀ k K r : Nat, HasPow2Pow3Profile S₁ k K r ↔ HasPow2Pow3Profile S₂ k K r) →
      Φ S₁ → Φ S₂)
    (hOne : Φ ComponentOfOne) :
    (∃ n : Nat, ExceptionalSet n) → Φ ExceptionalSet :=
  residue_blindness_meta_barrier Φ hInv hOne

/-- **14. Minimal Exceptional Seed Localization (`A3–A5`)** *(Stage 10 Track A, Tier 1 — Unconditional)*.

Any nonempty `ExceptionalSet` has a minimum element `c` satisfying `NeverBelow c`,
`c % 2 = 1`, `c % 4 = 3`, `c % 3 ≠ 2`, predecessor lower bound `3c + 1 ≤ 2y`,
residue containment `c % 2^k ∈ survivingResidues k` for `1 ≤ k ≤ c`, and explicit
Markov and geometric decay bounds on `(survivingResidues k).length`.

- **Literature comparison**: Pure-`Init` formalization combining classical minimal-seed
  congruences (`c ≡ 3 mod 4`, `c ≢ 2 mod 3`) and Garner/Terras/Everett stopping-time
  residue filtering with an explicit geometric bound `(21600000 / 16777216)^{\lfloor k/8 \rfloor}`
  (`≈ 0.7767^{\lfloor k/8 \rfloor}`), related to Lagarias (1985, Thm D) exponent `H₂(log 2 / log 3)`.
- **Caveats**: Conditional on `∃ n, ExceptionalSet n`; provides finite-modulus residue
  localization and residue-count decay only and does **not** prove `ExceptionalSet`
  is empty or exclude integer seeds in `K_∞` (see `main_transfer_barrier_minus_nogo6`). -/
theorem main_exceptional_min_localized (hE : ∃ n : Nat, ExceptionalSet n) :
    ∃ c : Nat,
      IsMinExceptional c ∧
      NeverBelow c ∧
      c % 2 = 1 ∧
      c % 4 = 3 ∧
      c % 3 ≠ 2 ∧
      (∀ y : Nat, ExceptionalSet y → y % 3 = 2 → 3 * c + 1 ≤ 2 * y) ∧
      (∀ k : Nat, 1 ≤ k → k ≤ c → c % 2 ^ k ∈ survivingResidues k) ∧
      (∀ k : Nat, (survivingResidues k).length * 5 ^ (ceil5Div8 k) * 3 ^ (k - ceil5Div8 k) ≤ 8 ^ k) ∧
      (∀ k : Nat, (survivingResidues k).length * 21600000 ^ (k / 8) ≤ 2 * 2 ^ k * 16777216 ^ (k / 8)) :=
  exceptional_min_localized hE

/-- **15. Schema-Level Component Transfer Barrier (`No-Go #6`)** *(Stage 10 Track C, Tier 1 — Unconditional)*.

It is not the case that every model of the 9-parameter `ComponentBarrierSchemas`
package satisfies `S 1`, because `(TMinus, Comp5Minus, Comp1Minus)` models all
schemas with `(goodMod4 = 1, badMod3 = 1)` while `¬ Comp5Minus 1`.

- **Literature comparison**: Separates map-agnostic Stage 9–10 component closure,
  congruence density, residue-blindness, and `A3–A5` seed-localization schemas from
  `1 ∈ S`, contrasting with `T`-specific cycle/predecessor bounds (Krasikov–Lagarias
  2003; Barina 2020/2025; standalone `Benchmarks/Steiner.lean` and
  `Benchmarks/Simons2Cycle.lean`).
- **Caveats (`S10-D1` schema-level boundary)**: Proves ONLY that a proof whose sole
  inputs are instances of the map-agnostic 9-parameter `ComponentBarrierSchemas`
  signature (which abstracts `(goodMod4, badMod3)` = `(3, 2)` for `T` vs `(1, 1)` for
  `TMinus`) cannot derive `S 1`; it says nothing about arguments using `T`-specific
  arithmetic (`goodMod4 = 3`, `badMod3 = 2`, `(3n + 1)/2` carry/branching) outside
  that schema. -/
theorem main_transfer_barrier_minus_nogo6 :
    ¬ (∀ step iter oddPred predCond oddCnt goodMod4 badMod3 S S_one,
      ComponentBarrierSchemas step iter oddPred predCond oddCnt goodMod4 badMod3 S S_one →
      S 1) :=
  transfer_barrier_minus_nogo6

/-! ## Stage 12–18 Headline Facade (SRS, `No-Go #9`–`#27`, KL Bootstrap, & `Meta-No-Go`) -/

/-- **16. SRS Termination Equivalence (`sn_T_iff_collatz`)** *(Stage 12, Tier 1 — Unconditional)*. -/
theorem main_sn_T_iff_collatz : SN T_rules ↔ CollatzConjecture :=
  sn_T_iff_collatz

/-- **17. `No-Go #9` (`O1.3` Integrality Separation)** *(Stage 14, Tier 1 — Unconditional)*. -/
theorem main_nogo9_o1_3_integrality_separation :
    (checkNo3Mod4Rank 8 X_stage13_M8 rank_stage13_M8 = true ∧
      HasCycleAvoid 8 X_stage13_M8 ∧
      ¬ VT_Q2 8 X_stage13_M8 ∧
      (∀ rank : Nat → Nat, ¬ ValidStrictModRank 8 X_stage13_M8 rank)) ∧
    (HasCycleAvoid 8 X_todd8_no1_7 ∧
      ¬ VT_Q2 8 X_todd8_no1_7 ∧
      (∀ rank : Nat → Nat, ¬ ValidStrictModRank 8 X_todd8_no1_7 rank) ∧
      (∀ cert : SemanticModDAGCert 8 X_todd8_no1_7, ∀ q ∈ cert.states, cert.proj q = 13 → False)) ∧
    ((4 ∈ tModSuccs 3 2 ∧ 2 ∈ tModSuccs 3 4 ∧ 2 < 6 ∧ 4 < 6) ∧
      (16 ∈ tModSuccs 12 8 ∧ 8 ∈ tModSuccs 12 16 ∧ 8 < 24 ∧ 16 < 24) ∧
      (∀ x : OddDenRat, Nat.gcd x.q 3 = 1 → ∀ k : Nat, 0 < k →
        iterTQ2 k x = x → (∀ i, i < k → q2Even (iterTQ2 i x) = true) →
        ¬ q2ModEq 6 x 2 ∧ ¬ q2ModEq 24 x 8)) ∧
    ((HasCycleAvoid 4 avoid1Mod8 ∧ ¬ VT_Int 4 avoid1Mod8 ∧ ¬ VT_Q2 4 avoid1Mod8 ∧
        ∀ rank, checkNo3Mod4Rank 4 avoid1Mod8 rank = false) ∧
     (HasCycleAvoid 4 avoid57Mod8 ∧ ¬ VT_Int 4 avoid57Mod8 ∧ ¬ VT_Q2 4 avoid57Mod8 ∧
        ∀ rank, checkNo3Mod4Rank 4 avoid57Mod8 rank = false) ∧
     (HasCycleAvoid 4 avoid0Mod8 ∧ ¬ VT_Int 4 avoid0Mod8 ∧ ¬ VT_Q2 4 avoid0Mod8 ∧
        ∀ rank, checkNo3Mod4Rank 4 avoid0Mod8 rank = false)) :=
  nogo9_o1_3_integrality_separation

/-- **18. `No-Go #10` (Open-Targets Left-Infinite / `B_rules`-Weak Obstruction)** *(Stage 14, Tier 1 — Unconditional)*. -/
theorem main_nogo10_open_targets_synthesis :
    ((LeftInfInfinitelyManyDTAt (srsDiff T_rules B_rules) negOnePeriodic.toConfig ∧
      LeftInfInfinitelyManyDTAt (srsDiff T_rules B_rules) oneFifthPeriodic.toConfig ∧
      ¬ LeftInfSN T_rules) ∧
     (∀ cert : NatRuleCert Sym, ∀ R1 R2 : SRS Sym,
        BWeakShiftInvariantCert cert R1 R2 oneFifthPeriodic.block →
        (∀ r ∈ dtPart (srsDiff T_rules B_rules), r ∈ R1) →
        (∀ r ∈ srsDiff T_rules B_rules, r ∈ R1 ∨ r ∈ R2) → False) ∧
     (∀ cert : NatRuleCert Sym, ∀ R1 R2 a b,
        checkNatRel cert allSyms R1 R2 = true →
        checkNatRuleWeak cert { lhs := [.lmark, .f], rhs := [.lmark] } = true →
        RelPath R1 R2 [.lmark, .t, .t, .t, .rmark] a →
        Step R1 a b →
        RelPath R1 R2 b [.lmark, .f, .t, .t, .t, .rmark] → False) ∧
     StepsPlus T_rules [.lmark, .t, .t, .t, .rmark] [.lmark, .f, .t, .t, .t, .rmark]) ∧
    ((LeftInfInfinitelyManyDTAt (srsDiff TOdd8_no1_rules B_rules) negOnePeriodic.toConfig ∧
      ¬ LeftInfSN TOdd8_no1_rules) ∧
     (∀ cert : NatRuleCert Sym, ∀ R1 R2 : SRS Sym,
        BWeakShiftInvariantCert cert R1 R2 negOnePeriodic.block →
        (∀ r ∈ dtPart (srsDiff TOdd8_no1_rules B_rules), r ∈ R1) →
        (∀ r ∈ srsDiff TOdd8_no1_rules B_rules, r ∈ R1 ∨ r ∈ R2) → False) ∧
     StepsPlus TOdd8_no1_rules [.lmark, .t, .t, .t, .rmark] [.lmark, .f, .t, .t, .t, .rmark] ∧
     ¬ StreamSN (labelledComplement (labelledT 4 (by decide)) (dtRulesForResidues 4 (by decide) avoid1Mod8))) ∧
    ((LeftInfInfinitelyManyDTAt (srsDiff TOdd8_no1_7_rules B_rules) oneFifthPeriodic.toConfig ∧
      ¬ LeftInfSN TOdd8_no1_7_rules) ∧
     (∀ cert : NatRuleCert Sym, ∀ R1 R2 : SRS Sym,
        BWeakShiftInvariantCert cert R1 R2 oneFifthPeriodic.block →
        (∀ r ∈ dtPart (srsDiff TOdd8_no1_7_rules B_rules), r ∈ R1) →
        (∀ r ∈ srsDiff TOdd8_no1_7_rules B_rules, r ∈ R1 ∨ r ∈ R2) → False) ∧
     (∀ cert : NatRuleCert Sym, cert.dim = 1 →
        (∀ σ : Sym, (cert.interp σ).1 = [[1]]) →
        (∀ σ : Sym, (cert.interp σ).2.length = 1) →
        checkNatRuleWeak cert { lhs := [.lmark, .d0], rhs := [.lmark, .t] } = true →
        checkNatRuleWeak cert { lhs := [.f, .d2], rhs := [.d1, .f] } = true →
        checkNatRuleWeak cert { lhs := [.f, .d1], rhs := [.d0, .t] } = true →
        checkNatRuleStrict cert { lhs := [.t, .f, .t, .rmark], rhs := [.d2, .f, .f, .rmark] } = true → False)) ∧
    (StepsPlus TOdd8_no5_rules [.lmark, .t, .t, .t, .rmark] [.lmark, .f, .t, .t, .t, .rmark] ∧
     StepsPlus S_without_0_rules [.lmark, .t, .t, .t, .rmark] [.lmark, .f, .t, .t, .t, .rmark] ∧
     StepsPlus S_without_1_rules [.lmark, .t, .t, .t, .rmark] [.lmark, .f, .t, .t, .t, .rmark] ∧
     StepsPlus CEven8_no0_rules [.lmark, .t, .t, .t, .rmark] [.lmark, .f, .t, .t, .t, .rmark] ∧
     ¬ StreamSN (labelledComplement (labelledT 4 (by decide)) (dtRulesForResidues 4 (by decide) avoid57Mod8)) ∧
     ¬ SN (labelledComplement (labelSRS (collatzModAct 4 (by decide)) (finList 4) TMinus_SRS)
       (X_minus 4 (by decide) avoid1Mod8))) :=
  nogo10_open_targets_synthesis

/-- **19. `No-Go #11a` (Extended Arctic Interpretation Impossibility)** *(Stage 15, Tier 1 — Unconditional)*. -/
theorem main_nogo11a_no_arctic_full (cert : ArcticRuleCert Sym) :
    checkArcticFull cert allSyms T_rules = false ∧
    checkArcticFull cert allSyms TOdd8_no1_rules = false ∧
    checkArcticFull cert allSyms S_without_0_rules = false ∧
    checkArcticFull cert allSyms CEven8_no0_rules = false :=
  nogo11a_no_arctic_full cert

/-- **20. `No-Go #11b` (1D Extended Natural Interpretation Impossibility)** *(Stage 15, Tier 1 — Unconditional)*. -/
theorem main_nogo11b_no_1d_nat_full_T (cert : NatRuleCert Sym) (hdim : cert.dim = 1) :
    checkNatFull cert allSyms T_rules = false ∧
    checkNatFull cert allSyms S_without_0_rules = false :=
  nogo11b_no_1d_nat_full_T cert hdim

/-- **21. `No-Go #11c` (Position-Periodic Automaton & `B_rules`-Weak Obstruction)** *(Stage 15, Tier 1 — Unconditional)*. -/
theorem main_nogo11c_no_position_periodic_b_weak (p : Nat) (hp : 0 < p) :
    (2 ≤ p →
      checkSemanticModel (posPeriodicAct p hp) (finList p) T_rules = false ∧
      checkSemanticModel (posPeriodicAct p hp) (finList p) TOdd8_no1_rules = false ∧
      checkSemanticModel (posPeriodicAct p hp) (finList p) TOdd8_no1_7_rules = false) ∧
    (∀ (cert : NatRuleCert (Sym × Fin p)) (R1 R2 : SRS (Sym × Fin p)),
      checkNatRel cert (periodicSyms p) R1 R2 = true →
      (∀ r ∈ labelSRS (posPeriodicAct p hp) (finList p) (dtPart (srsDiff T_rules B_rules)), r ∈ R1) →
      (∀ r ∈ labelSRS (posPeriodicAct p hp) (finList p) (srsDiff T_rules B_rules), r ∈ R1 ∨ r ∈ R2) →
      ShiftInvariantBlockGen (.lmark, ⟨0, hp⟩) cert
        (labelStr (posPeriodicAct p hp) ⟨1 % p, Nat.mod_lt 1 hp⟩
          (repeatBlock negOnePeriodic.block (Nat.lcm p negOnePeriodic.block.length / negOnePeriodic.block.length))) →
      False) ∧
    (∀ (cert : NatRuleCert (Sym × Fin p)) (R1 R2 : SRS (Sym × Fin p)),
      checkNatRel cert (periodicSyms p) R1 R2 = true →
      (∀ r ∈ labelSRS (posPeriodicAct p hp) (finList p) (dtPart (srsDiff T_rules B_rules)), r ∈ R1) →
      (∀ r ∈ labelSRS (posPeriodicAct p hp) (finList p) (srsDiff T_rules B_rules), r ∈ R1 ∨ r ∈ R2) →
      ShiftInvariantBlockGen (.lmark, ⟨0, hp⟩) cert
        (labelStr (posPeriodicAct p hp) ⟨1 % p, Nat.mod_lt 1 hp⟩
          (repeatBlock oneFifthPeriodic.block (Nat.lcm p oneFifthPeriodic.block.length / oneFifthPeriodic.block.length))) →
      False) ∧
    (∀ (cert : NatRuleCert (Sym × Fin p)) (R1 R2 : SRS (Sym × Fin p)),
      checkNatRel cert (periodicSyms p) R1 R2 = true →
      (∀ r ∈ labelSRS (posPeriodicAct p hp) (finList p) (dtPart (srsDiff TOdd8_no1_rules B_rules)), r ∈ R1) →
      (∀ r ∈ labelSRS (posPeriodicAct p hp) (finList p) (srsDiff TOdd8_no1_rules B_rules), r ∈ R1 ∨ r ∈ R2) →
      ShiftInvariantBlockGen (.lmark, ⟨0, hp⟩) cert
        (labelStr (posPeriodicAct p hp) ⟨1 % p, Nat.mod_lt 1 hp⟩
          (repeatBlock negOnePeriodic.block (Nat.lcm p negOnePeriodic.block.length / negOnePeriodic.block.length))) →
      False) ∧
    (∀ (cert : NatRuleCert (Sym × Fin p)) (R1 R2 : SRS (Sym × Fin p)),
      checkNatRel cert (periodicSyms p) R1 R2 = true →
      (∀ r ∈ labelSRS (posPeriodicAct p hp) (finList p) (dtPart (srsDiff TOdd8_no1_7_rules B_rules)), r ∈ R1) →
      (∀ r ∈ labelSRS (posPeriodicAct p hp) (finList p) (srsDiff TOdd8_no1_7_rules B_rules), r ∈ R1 ∨ r ∈ R2) →
      ShiftInvariantBlockGen (.lmark, ⟨0, hp⟩) cert
        (labelStr (posPeriodicAct p hp) ⟨1 % p, Nat.mod_lt 1 hp⟩
          (repeatBlock oneFifthPeriodic.block (Nat.lcm p oneFifthPeriodic.block.length / oneFifthPeriodic.block.length))) →
      False) :=
  nogo11c_no_position_periodic_b_weak p hp

/-- **22. Half I CW `K = 5` `E_div = ∅` Reduction (`29/50 = 0.58`)** *(Stage 17, Tier 1 — Unconditional)*. -/
theorem main_eDiv_empty_of_sparse_A_Y_B1_K5 (f : Nat → Nat)
    (hf_inf : ∀ M : Nat, ∃ X0 : Nat, ∀ x : Nat, X0 ≤ x → M ≤ f x)
    (hf_ceil : ∃ X1 : Nat, ∀ x : Nat, X1 ≤ x → 3 * f x ≤ 2 * x)
    (hf_sparse : ∀ c_num c_den : Nat, 1 ≤ c_num → 1 ≤ c_den →
      ∃ X2 : Nat, ∀ x : Nat, X2 ≤ x →
        ∀ xs : List Nat, xs.Nodup → (∀ n ∈ xs, NeverBelowY (f x) n ∧ 1 ≤ n ∧ n ≤ x) →
          c_den * xs.length ^ 50 * (f x) ^ 29 < c_num * x ^ 29) :
    EDivEmpty :=
  eDiv_empty_of_sparse_A_Y_B1_K5 f hf_inf hf_ceil hf_sparse

/-- **23. Stage 18 `K = 6, d_max = 5` CW Certificate Validity (`β_up = 16/25 = 0.64`)** *(Stage 18 Phase 0, Tier 1 — Unconditional)*. -/
theorem main_certK6_16_25_valid : isValidCW certK6_16_25 = true :=
  certK6_16_25_valid

/-- **24. Stage 18 `K = 6` Upward Macro-Tree Lower Bound (`β_up = 16/25 = 0.64`)** *(Stage 18 Phase 0, Tier 1 — Unconditional)*. -/
theorem main_upward_macro_tree_B1_K6_16_25_lower_bound {n_div : Nat} (hdiv : InEDiv n_div) :
    ∃ m0 c_num c_den : Nat, 3 ≤ m0 ∧ 1 ≤ c_num ∧ 1 ≤ c_den ∧
      ∀ Y x : Nat, m0 ≤ Y → 3 * Y ≤ 2 * x →
        ∃ xs : List Nat, xs.Nodup ∧ (∀ n ∈ xs, NeverBelowY Y n ∧ 1 ≤ n ∧ n ≤ x) ∧
          c_num * x ^ 16 ≤ c_den * xs.length ^ 25 * Y ^ 16 :=
  upward_macro_tree_B1_K6_16_25_lower_bound hdiv

/-- **25. Stage 18 `K = 6` `E_div = ∅` Reduction (`16/25 = 0.64`)** *(Stage 18 Phase 0, Tier 1 — Unconditional)*. -/
theorem main_eDiv_empty_of_sparse_A_Y_B1_K6_16_25 (f : Nat → Nat)
    (hf_inf : ∀ M : Nat, ∃ X0 : Nat, ∀ x : Nat, X0 ≤ x → M ≤ f x)
    (hf_ceil : ∃ X1 : Nat, ∀ x : Nat, X1 ≤ x → 3 * f x ≤ 2 * x)
    (hf_sparse : ∀ c_num c_den : Nat, 1 ≤ c_num → 1 ≤ c_den →
      ∃ X2 : Nat, ∀ x : Nat, X2 ≤ x →
        ∀ xs : List Nat, xs.Nodup → (∀ n ∈ xs, NeverBelowY (f x) n ∧ 1 ≤ n ∧ n ≤ x) →
          c_den * xs.length ^ 25 * (f x) ^ 16 < c_num * x ^ 16) :
    EDivEmpty :=
  eDiv_empty_of_sparse_A_Y_B1_K6_16_25 f hf_inf hf_ceil hf_sparse

/-- **26. All-`K` Non-Negative KL Potential Impossibility** *(Stage 18 Phase 0, Tier 1 — Unconditional)*. -/
theorem main_kl_nonneg_lambda_impossible_all_k (K prec a2Lo a2Hi a32Lo : Nat)
    (hK : 1 ≤ K) (ha2_le : a2Lo ≤ prec) (ha2_hi : a2Hi < prec)
    (ha32 : 3 * (prec - a2Lo) < a32Lo)
    (lam nu : Nat → Nat) (hlam3 : ∀ r : Nat, r % 3 = 0 → lam r = 0) :
    ¬ (∀ j ∈ coprime3List_s18 (3 ^ (K + 1)),
      (0 : Int) < ((lam (j % 3 ^ K) : Int) - (nu j : Int)) * (prec : Int)
        - (a2Lo : Int) * (lam ((2 * j) % 3 ^ K) : Int)
        + (a2Hi : Int) * (nu ((2 * j) % 3 ^ (K + 1)) : Int)
        - (if j % 3 = 2 then (a32Lo : Int) * (lam (((2 * j - 1) / 3) % 3 ^ K) : Int) else 0)) :=
  kl_nonneg_lambda_impossible_all_k K prec a2Lo a2Hi a32Lo hK ha2_le ha2_hi ha32 lam nu hlam3

/-- **27. CW Integral Convergence Blocks KL Bootstrap (`Note 0A-1` Repair)** *(Stage 18 Phase 0, Tier 1 — Unconditional)*. -/
theorem main_cw_integral_convergence_blocks_kl_bootstrap :
    RatPowBracket_s18 2 1 1 25 1000000000 1028113826 1028113827 ∧
    RatPowBracket_s18 2 1 17 25 1000000000 1602139755 1602139756 ∧
    25 * 1000000000 ≤ 25 * 1028113826 ∧
    25 * (1602139756 - 1000000000) < 16 * 1000000000 ∧
    25 * 1000000 < 288206593 ∧
    (∀ (mu nu : Nat → Nat), (∀ r : Nat, r % 3 = 0 → mu r = 0) →
      (∀ j ∈ coprime3List_s18 (3 ^ 4),
        1000000000000 * (mu (j % 3 ^ 3) + nu j) + 1000000000000 ≤
          624165274450 * (mu ((2 * j) % 3 ^ 3) + nu ((2 * j) % 3 ^ 4)) +
          (if j % 3 = 2 then 1317474008722 * mu (((2 * j - 1) / 3) % 3 ^ 3) else 0)) →
      ∀ muMax : Nat, (∀ r ∈ coprime3List_s18 (3 ^ 3), mu r ≤ muMax) →
        25 * (17 * 1000000000000) < 25 * ((1317474008722 - 1000000000000) * muMax + (1000000000000 - 624165274451))) :=
  cw_integral_convergence_blocks_kl_bootstrap

/-- **28. `No-Go #12a` (General CRT 3-Scale Decoupling)** *(Stage 16, Tier 1 — Unconditional)*. -/
theorem main_nogo12a_crt_3scale_decoupling (u0 m K r3 r2 : Nat) (hu : 1 ≤ u0) :
    ∃ s n : Nat, 1 ≤ s ∧ 3 ^ m ≤ n ∧
      iterBase32Step s n = u0 ∧
      n % 3 ^ m = r3 % 3 ^ m ∧
      n % 2 ^ K = r2 % 2 ^ K ∧
      (∀ j, j < K → parity j n = parity j r2) :=
  nogo12a_crt_3scale_decoupling u0 m K r3 r2 hu

/-- **29. `No-Go #13` (Strict `c ≤ 1` vs `β < 1` Barrier)** *(Stage 16, Tier 1 — Unconditional)*. -/
theorem main_nogo13_cannot_beat_beta {x f a b p q C : Nat}
    (hf : 1 ≤ f) (hfx : f < x) (hab : a ≤ b) (hb : 1 ≤ b) (hpq : p < q) (hC : 1 ≤ C) :
    ¬ (C ^ (b * q) * x ^ (b * q) * f ^ (b * p) ≤ x ^ (b * p) * f ^ (a * q)) ∧
    x ^ (b * p) * f ^ (a * q) < C ^ (b * q) * x ^ (b * q) * f ^ (b * p) :=
  nogo13_cannot_beat_beta hf hfx hab hb hpq hC

/-- **30. `No-Go #14a` (Linear Prime-Support Lower Bound `9L ≤ 20r + 3`)** *(Stage 16, Tier 1 — Unconditional)*. -/
theorem main_nogo14a_linear_rank_lower_bound {L : Nat} (hLeven : L % 2 = 0) (hL : 2 ≤ L)
    (S : List Nat) (hS_nd : S.Nodup) (hS_prime : ∀ p ∈ S, IsPrimeNat p)
    (hS_cover : ∀ j : Nat, j < L → ∀ q : Nat, IsPrimeNat q → q ∣ towerM L j → q ∈ S) :
    9 * L ≤ 20 * S.length + 3 :=
  nogo14a_linear_rank_lower_bound hLeven hL S hS_nd hS_prime hS_cover

/-- **31. `No-Go #15` (`[1, 2^{k+1})` Box Lift & `D0` Chernoff Bracket)** *(Stage 16, Tier 1 — Unconditional)*. -/
theorem main_nogo15_box_lift_and_d0_chernoff :
    (∀ {k r2 : Nat}, 1 ≤ k → r2 < 2 ^ k → InEK k r2 →
      ∀ t : Nat, 1 ≤ t → t ≤ k → 2 ^ k < iterT t (r2 + 2 ^ k)) ∧
    271014 ^ 100000 < 2 ^ 94998 * 100000 ^ 36908 * 171014 ^ 63092 :=
  ⟨fun hk hr2 hIn => nogo15_box_lift_gt hk hr2 hIn, nogo15_d0_chernoff_bracket⟩

/-- **32. `No-Go #16a` (Unconditional Affine-Closure Realizability & `O(x/Y)` Ceiling)** *(Stage 16, Tier 1 — Unconditional)*. -/
theorem main_nogo16a_affine_closure_ceiling {Y x : Nat} (hY : 120 ≤ Y) (hx : 3 * Y ≤ x) :
    ∃ bStar ∈ exitAntichain Y, ∃ SStar : List Nat,
      SStar.Nodup ∧ SStar ≠ [] ∧ bStar ∈ SStar ∧
      (∀ n ∈ SStar, Y ≤ n ∧ n ≤ x) ∧
      (∀ n ∈ SStar, 2 * n ≤ x → 2 * n ∈ SStar) ∧
      (∀ n ∈ SStar, n % 3 = 2 → (3 * Y + 2) / 2 ≤ n → (2 * n - 1) / 3 ∈ SStar) ∧
      (∀ n ∈ SStar, n ≠ bStar → T n ∈ SStar) ∧
      ((2 * x - 1) / (3 * bStar) + 1) ^ 11 ≤ 43 ^ 11 * SStar.length ^ 49 ∧
      SStar.length * Y ≤ 24 * x := by
  rcases nogo16a_affine_closure_ceiling hY hx with
    ⟨bStar, hb_mem, SStar, hnd, hne, hb_in, hbounds, h2n, h3n, hT, _, hmink, hceil⟩
  exact ⟨bStar, hb_mem, SStar, hnd, hne, hb_in, hbounds, h2n, h3n, hT, hmink, hceil⟩

/-- **33. `No-Go #17b` (`T_pert` Divergent Orbit & Repaired `K_0`-Horizon Congruence)** *(Stage 16, Tier 1 — Unconditional)*. -/
theorem main_nogo17b_divergent_and_repair_ii :
    (∀ {P : Nat}, 2 ∣ P → 4 ≤ P → ¬ ∃ B : Nat, ∀ k : Nat, iterTPert P k (P - 1) ≤ B) ∧
    (∀ {a b K₀ : Nat}, 1 ≤ a → 1 ≤ b → 1 ≤ K₀ →
      ∀ n k : Nat, 1 ≤ n → 1 ≤ k → k ≤ K₀ →
        iterTPert (2 ^ (a + K₀) * 3 ^ b) k n % (2 ^ a * 3 ^ b) =
          iterT k n % (2 ^ a * 3 ^ b)) :=
  ⟨fun hP2 hP => nogo17b_unbounded_from_P_sub_1 hP2 hP,
   fun ha hb hK0 => nogo17b_repair_ii_horizon ha hb hK0⟩

/-- **34. `No-Go #18` (Composite-`u_i` Modular Escape)** *(Stage 17, Tier 1 — Unconditional)*. -/
theorem main_nogo18_composite_u_modular_escape (r a : Nat) (hr : 1 ≤ r) (ha : 1 ≤ a) :
    ∃ u_i u_next : Nat, u_i % 2 = 1 ∧ 1 ≤ u_i ∧ u_i < 2 ^ a ∧ 1 ≤ u_next ∧
      3 ^ r * u_i - 1 = 2 * (2 ^ (a - 1) * u_next - 1) :=
  nogo18_composite_u_modular_escape r a hr ha

/-- **35. `No-Go #19` (Berg–Meinardus `ℓ^2` Eigenfunction Triviality Across `3n+1`, `3n-1`, `5n+1`)** *(Stage 17, Tier 1 — Unconditional)*. -/
theorem main_nogo19_berg_meinardus_triple_maps
    {hSq : Nat → QRatPlus} {lamSq : QRatPlus} (hlam_pos : 0 < lamSq.num)
    (hl2 : ∃ B : QRatPlus, ∀ xs : List Nat, xs.Nodup → (∀ x ∈ xs, 1 ≤ x) →
      qLe (qSum (xs.map hSq)) B) :
    ((∀ n, 1 ≤ n → qEq (hSq (T n)) (qMul lamSq (hSq n))) → ∀ n₀, 1 ≤ n₀ → (hSq n₀).num = 0) ∧
    ((∀ n, 1 ≤ n → qEq (hSq (TMinus n)) (qMul lamSq (hSq n))) → ∀ n₀, 1 ≤ n₀ → (hSq n₀).num = 0) ∧
    ((∀ n, 1 ≤ n → qEq (hSq (T5 n)) (qMul lamSq (hSq n))) → ∀ n₀, 1 ≤ n₀ → (hSq n₀).num = 0) :=
  nogo19_berg_meinardus_triple_maps hlam_pos hl2

/-- **36. `No-Go #20` (16-State Schikhof Non-Differentiability Certificate)** *(Stage 17, Tier 1 — Unconditional)*. -/
theorem main_nogo20_schikhof_non_diff_16state :
    (∀ (k m : Nat) (x u : Int),
      (phiPlusPrefix (x + u * (2 : Int) ^ k) (k + m) : Int) - (phiPlusPrefix x (k + m) : Int) =
        (2 : Int) ^ k * ((phiPlusPrefix (iterTZ k x + u * (3 : Int) ^ oddCountTZ k x) m : Int) -
          (phiPlusPrefix (iterTZ k x) m : Int))) ∧
    (∀ z : Fin 8, ∀ S : Fin 2, schikhofDiffCheck16 z.val S.val = true) ∧
    (∀ y0 : Fin 16, ∀ k : Fin 8, schikhofDiffCheck128 y0.val k.val = true) ∧
    (∀ (m r : Nat), 1 ≤ m → r < 2 ^ (m - 1) →
      popcountNat (r + 2 ^ (m - 1)) = popcountNat r + 1 ∧
      (psiPlusNum (r + 2 ^ (m - 1) + 2 ^ m) - 3 * psiPlusNum (r + 2 ^ (m - 1))) -
        3 * (psiPlusNum (r + 2 ^ m) - 3 * psiPlusNum r) = 2 * (2 : Int) ^ m) :=
  nogo20_schikhof_non_diff_16state

/-- **37. `No-Go #21` (Minimax Scale-Transfer Domination `δ_opt ≤ 129111/10^6`)** *(Stage 17, Tier 1 — Unconditional)*. -/
theorem main_nogo21_minimax_scale_transfer :
    (∀ p_th q_th p_b q_b p_d q_d : Nat,
      0 < q_th → p_th ≤ q_th →
      0 < q_b → 25 * p_b ≤ 21 * q_b →
      0 < q_d → 1000000 * p_d ≤ 129111 * q_d →
      (q_th * q_d - p_th * p_d) * q_b > (q_th - p_th) * p_b * q_d) ∧
    (∀ p_th q_th p_d q_d : Nat,
      0 < q_th → 3 * p_th ≤ q_th →
      0 < q_d → 1000000 * p_d ≤ 129111 * q_d →
      20 * (q_th * q_d - p_th * p_d) ≥ 19 * q_th * q_d) ∧
    (1000000 * 10 - 1 * 129111 > 987088 * 10 ∧
      1000000 * 4 - 1 * 129111 > 967722 * 4 ∧
      1000000 * 3 - 1 * 129111 = 956963 * 3 ∧
      129111 > 129110) :=
  nogo21_minimax_scale_transfer

/-- **38. `No-Go #22` (Minimal Zero-Leakage Witness `S^*_lf` & `o(X)` Ceiling)** *(Stage 17, Tier 1 — Unconditional)*. -/
theorem main_nogo22_sublinear_leakfree_witness {K M : Nat} (hK : 7 ≤ K) (hM : 120 ≤ M) :
    let Y := M * 2 ^ K - 1
    let X := M * 3 ^ K - 2
    ∃ mStar ∈ topChannelAntichain M K, ∃ SStar : List Nat,
      SStar = sLeakFree mStar M K ∧
      SStar.Nodup ∧ SStar ≠ [] ∧
      exitStartMK mStar K ∈ SStar ∧ exitRootMK mStar M K ∈ SStar ∧
      (∀ n ∈ SStar, Y ≤ n ∧ n ≤ X) ∧
      (∀ n ∈ SStar, T n ≤ X → T n ∈ SStar) ∧
      (∀ n ∈ SStar, inWTop X n ↔ n = exitRootMK mStar M K) ∧
      (∀ n ∈ SStar, 2 * n ≤ X → 2 * n ∈ SStar) ∧
      (∀ n ∈ SStar, n % 3 = 2 → (3 * Y + 2) / 2 ≤ n → (2 * n - 1) / 3 ∈ SStar) ∧
      (∀ z ∈ upBranchBudget (exitStartMK mStar K) ((2 * X - 1) / (3 * exitStartMK mStar K)), z ∈ SStar) ∧
      ((2 * X - 1) / (3 * exitStartMK mStar K) + 1) ^ 11 ≤ 43 ^ 11 * SStar.length ^ 49 ∧
      SStar.length * M ≤ 24 * X ∧
      (M = 3 ^ K → SStar.length ^ 2 < 576 * (X + 2)) :=
  nogo22_sublinear_leakfree_witness hK hM

/-- **39. `No-Go #23` (SMB vs `bitPack` Scale Separation `P^4 < 2^{P/20}`)** *(Stage 17, Tier 1 — Unconditional)*. -/
theorem main_nogo23_smb_bitpack_separation :
    (∀ P : Nat, 1024 ≤ P → P ^ 4 < 2 ^ (P / 20)) ∧
    (∀ P log2P L_smb L_coll : Nat,
      1024 ≤ P → 80 * log2P < P → L_smb ≤ 4 * log2P → P ≤ 20 * L_coll → L_smb < L_coll) :=
  nogo23_smb_bitpack_separation

/-- **40. `No-Go #24a` (Wide-Ratio Zero-Leakage Embeddings `S^*_{wr-emb}`)** *(Stage 18 Track M, Tier 1 — Unconditional)*. -/
theorem main_nogo24_wide_ratio_embeddings {K M Y : Nat} (hK : 7 ≤ K) (hM : 120 ≤ M)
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
      (M = 3 ^ K → S_wr.length ^ 2 < 576 * (X + 2)) :=
  nogo24_wide_ratio_embeddings hK hM hY2 hYZ

/-- **41. `No-Go #24b` (`O2.5` Collapse `W_f → EDivEmpty` & Zero `⌊log₂ X⌋` Collision)** *(Stage 18 Track M, Tier 1 — Unconditional)*. -/
theorem main_nogo24_wf_collapse_and_floor_log2 :
    (∀ f : Nat → Nat,
      (∀ M : Nat, ∃ X₀ : Nat, ∀ X : Nat, X₀ ≤ X → M ≤ f X) →
      (∃ X₁ : Nat, ∀ X : Nat, X₁ ≤ X → 3 * f X ≤ 2 * X) →
      WideFlowNoAnchor f → EDivEmpty) ∧
    (∀ {p q c_den X : Nat},
      1 ≤ p → p < q → 1 ≤ c_den →
      2 ≤ natFloorLog2 X → 2 * natFloorLog2 X ≤ X →
      2 ^ q * c_den ^ q < X ^ (q - p) * (natFloorLog2 X) ^ p →
      c_den ^ q * X ^ p < (X - natFloorLog2 X + 1) ^ q * (natFloorLog2 X) ^ p) :=
  ⟨nogo24_wf_collapse_eDivEmpty, fun hp hpq hc hY2 h2Y hX => nogo24_zero_collision_floor_log2 hp hpq hc hY2 h2Y hX⟩

/-- **42. `No-Go #25` (Large-Sieve Square-Root Cancellation Ceilings & Minimax Domination)** *(Stage 18 Track N, Tier 1 — Unconditional)*. -/
theorem main_nogo25_large_sieve_and_minimax_domination :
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
      (q_th * q_d - p_th * p_d) * q_b > (q_th - p_th) * p_b * q_d) :=
  nogo25_large_sieve_and_minimax_domination

/-- **43. `No-Go #26a` (Multi-Block Elimination & `3`-Adic Valuation Lock)** *(Stage 18 Track O, Tier 1 — Unconditional)*. -/
theorem main_nogo26_multiblock_elimination_and_3adic_lock :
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
      (e % 2 = 1 → ¬ 3 ∣ uNext) ∧ (e % 2 = 0 → 3 ∣ uNext) ∧ uNext < 2 * 3 ^ r) :=
  nogo26_multiblock_elimination_and_3adic_lock

/-- **44. `No-Go #26b` (Constructive `2`-Adic Modular Lift & `p`-Adic LFL Defeat)** *(Stage 18 Track O, Tier 1 — Unconditional)*. -/
theorem main_nogo26_constructive_lift_and_padic_lfl_defeat :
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
         PadicLFLObstruction C A_exp))) :=
  nogo26_constructive_lift_and_padic_lfl_defeat

/-- **45. `No-Go #27a` (Free Monoid `M_+ ≅ F_2^+` & `BS(2,3)` Collapse)** *(Stage 18 Track P, Tier 1 — Unconditional)*. -/
theorem main_nogo27_monoid_freeness_bs23_and_controls :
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
       s18AffEq (s18AffComp (s18AffInv scM) (s18AffComp g1M scM)) g1p)) :=
  nogo27_monoid_freeness_bs23_and_controls

/-- **46. `No-Go #27b` (Carry-Nuclei, `Φ_±` Bijections & `ℕ^+` Cuntz Partition)** *(Stage 18 Track P, Tier 1 — Unconditional)*. -/
theorem main_nogo27_carry_nuclei_phi_bijection_and_cuntz_partition :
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
      (m % 2 = 1 → ∃ n : Nat, (M + 3) / 2 ≤ n ∧ (2 * n - M) % 3 = 0 ∧ (2 * n - M) / 3 = m)) :=
  nogo27_carry_nuclei_phi_bijection_and_cuntz_partition

/-- **47. `Meta-No-Go` 6-Axis Separation Lattice (`M_{23×6}`, `I_6`, `No-Go #24`–`#27`)** *(Stage 18 Track Q, Tier 1 — Unconditional)*. -/
theorem main_nogo_meta_separation_lattice :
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
      (∀ k : Nat, 0 < k → k < 7 → 13 < IterFn T5 k 13)) :=
  nogo_meta_separation_lattice

/-- **48. Unified Half-I Meta-Obstruction Across `W1`–`W6`** *(Stage 18 Track Q, Tier 1 — Unconditional)*. -/
theorem main_unified_half1_meta_obstruction_W1_W6 :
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
        AxisBlind S .W6_PosEntropyPrefix → S.prefixPred 12 4091)) :=
  unified_half1_meta_obstruction_W1_W6

/-! ## Half II Stage 19: Christoffel Extremality, Knight High-Cycle & `0 ≤ k ≤ 10` Neighborhood Exclusion, `No-Go #28`–`#29` -/

/-- **49. Pure-`Nat` Christoffel Extremality & Uniqueness (`Theorem R5`)** *(Stage 19 Route 1, Tier 1 — Unconditional, Novelty `(a)`)*.

For ALL `1 ≤ r < N` (covering both `gcd(N, r) = 1` and `gcd(N, r) > 1`, and both `2^N > 3^r` and
`2^N < 3^r`) and every binary parity word `d : List Bool` of length `N` with `r` ones,
`wordCMin d ≤ wordC (dStar N r)` and `wordC (dChrLo N r) ≤ wordCMax d`, with equality in either
bound if and only if `d` lies in the cyclic Christoffel orbit `IsInChristoffelOrbit N r d`,
together with the sharp Steiner 1-circuit outer extremes `3^r - 2^r` and `2^(N-r) (3^r - 2^r)`.

- **Literature comparison**: Pure-`Nat` Raney `M_d(k)` argmin/argmax proof eliminating the
  real-number/coprime assumptions of classical Christoffel/balanced-word extremality
  (cf. Knight 2025/2026; Halbeisen–Hungerbühler 1997) and bridging directly to `Core.correctionTerm`
  and `BlockCircuitGeneral.waveSum`.
- **Caveats**: Extremality theorem for `wordCMin` / `wordCMax` across `D_{N,r}`; cycle
  non-existence requires combining with the gap squeeze / Farey / Rhin arguments
  (see `main_knight_unconditional_below` and `main_knight_no_nontrivial_high_cycle`). -/
theorem main_christoffel_Cmin_max_unique (N r : Nat) (hr : 1 ≤ r) (hrN : r < N)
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
        ∃ k < N, rotL k d = List.replicate r true ++ List.replicate (N - r) false)) :=
  christoffel_Cmin_max_unique N r hr hrN d hd_len hd_ones

/-- **50. Unconditional Christoffel High-Cycle Non-Existence Below `r < 623,217,985` or `N ≥ 2r`** *(Stage 19 Route 1, Tier 1 — Unconditional, Novelty `(a)`)*.

Unconditionally (zero `Log23IrrationalityMeasure`, zero Barina `< 2^68`), no nontrivial
positive-integer Christoffel high cycle (`IsInChristoffelOrbit N r (parityWord N x0)`) exists
whenever `2 * r ≤ N` or `r < 623,217,985`, covering both `gcd(N, r) = 1` and `gcd(N, r) > 1`.

- **Literature comparison**: Uses non-primitive period reduction, Proposition 2.1 (`N ≥ 2r`),
  and Route B (`farey_milestone_623217985.best` + `.hmargin`) collapsing `r' ≤ 25` to eliminate all
  low-odd-count Christoffel high cycles without Baker/Rhin or Barina `< 2^68` verification.
- **Caveats**: Restricted to parity words in the Christoffel orbit (`k = 0`) and `2 * r ≤ N ∨ r < 623217985`;
  for `r ≥ 623,217,985` with `N < 2r`, see `main_knight_no_nontrivial_high_cycle`. -/
theorem main_knight_unconditional_below (N r x0 : Nat) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hchr : IsInChristoffelOrbit N r (parityWord N x0))
    (hbelow : 2 * r ≤ N ∨ r < 623217985) : False :=
  knight_unconditional_below N r x0 hr hrN hcyc hodd hmin hchr hbelow

/-- **51. Global Christoffel High-Cycle Non-Existence (`Theorem 2.5`)** *(Stage 19 Route 1, Tier 2 — Conditional on `Log23IrrationalityMeasure 14 458`, Novelty `(a)`)*.

Under `Log23IrrationalityMeasure 14 458` (Rhin 1987), for ALL integers `1 ≤ r < N`
(covering both `gcd(N, r) = 1` and `gcd(N, r) > 1`, arbitrary block count `m`, zero Barina `< 2^68`),
there exists no nontrivial positive-integer Christoffel high cycle.

- **Literature comparison**: Closes the full Knight Christoffel high-cycle problem across all
  `(N, r)` (`1 ≤ r < N`) without coprimality restrictions or Barina computational verification,
  extending `Benchmarks/Steiner.lean` (`m = 1`) and `Benchmarks/Simons2Cycle.lean` (`m = 2`)
  to arbitrary `m` along the `k = 0` Christoffel locus.
- **Caveats**: Conditional on Rhin's (1987) `Log23IrrationalityMeasure 14 458` for `r' ≥ 623,217,985`
  with `N' < 2r'` (the sub-regime `2r ≤ N ∨ r < 623,217,985` is unconditional Tier 1 in
  `main_knight_unconditional_below`); restricted to `IsInChristoffelOrbit` (`k = 0`). -/
theorem main_knight_no_nontrivial_high_cycle (hlog : Log23IrrationalityMeasure 14 458)
    (N r x0 : Nat) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hchr : IsInChristoffelOrbit N r (parityWord N x0)) : False :=
  knight_no_nontrivial_high_cycle hlog N r x0 hr hrN hcyc hodd hmin hchr

/-- **52. Universal `N ≥ 2r` Cycle Exclusion Across All `D_{N,r}` (`Proposition 2.1`)** *(Stage 19 Route 2, Tier 1 — Unconditional, `(d)`)*.

Universal 3-line pure-`Nat` exclusion showing that no binary parity word `d` of length `N` with
`ones d = r` (`1 ≤ r < N`, `2 * r ≤ N`, `3^r < 2^N`) can satisfy `(2^N - 3^r) * xmin ≤ wordCMin d`
with `2 ≤ xmin` (every swap radius `k ≥ 0` and arbitrary block count `m`).

- **Literature comparison**: Elementary `7^r < 8^r` contradiction via `pow2_mul_Cmin_pow_le`
  and `3 * Cmin + (2^N - 3^r)` eliminating the entire `N ≥ 2r` half-plane for all `d ∈ D_{N,r}`.
- **Caveats**: Applies only to cycles with `2 * r ≤ N`; the high-density regime `N < 2 * r`
  requires swap-radius bounds and Rhin / Farey separation. -/
theorem main_prop2_1_universal_ge_2r_exclusion (N r xmin : Nat) (hr : 1 ≤ r) (hrN : r < N)
    (hle2r : 2 * r ≤ N) (h3lt2 : 3 ^ r < 2 ^ N) (hxmin : 2 ≤ xmin)
    (d : List Bool) (hd_len : d.length = N) (hd_ones : ones d = r)
    (hle : (2 ^ N - 3 ^ r) * xmin ≤ wordCMin d) : False :=
  prop2_1_universal_ge_2r_exclusion N r xmin hr hrN hle2r h3lt2 hxmin d hd_len hd_ones hle

/-- **53. Unconditional `0 ≤ k ≤ 10` Christoffel Neighborhood Exclusion Below `r < 623,217,985` or `N ≥ 2r`** *(Stage 19 Route 2, Tier 1 — Unconditional, `(b)` provisional)*.

For every `0 ≤ k ≤ 10` and `1 ≤ r < N`, unconditionally (zero `Log23IrrationalityMeasure`, zero Barina),
no nontrivial positive-integer `T`-cycle (`∀ j < N, 2 ≤ iterT j x0`) has `parityWord N x0` in the
`k`-swap Christoffel neighborhood `InSwapNeighborhood k N r` whenever `2 * r ≤ N` or `r < 623,217,985`.

- **Literature comparison**: Combines minimal-period reduction, `prop2_1_universal_ge_2r_exclusion`,
  Tier-1 Farey ceiling `N ≤ (k + 1) * (2k + 64)`, `O(r_0)` remnant tree scan (`r ≤ 1332`), and
  certified `reach1` fuel verification for `2 ≤ x_0 ≤ 6,749` (no Barina `< 2^68`).
- **Caveats**: Provisional scope `0 ≤ k ≤ 10` and `2 * r ≤ N ∨ r < 623,217,985`; for `r ≥ 623,217,985`
  with `N < 2r`, see `main_theorem_T3_neighborhood_exclusion`. -/
theorem main_theorem_T3_unconditional_below (k N r x0 : Nat) (hk : k ≤ 10) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hnb : InSwapNeighborhood k N r (parityWord N x0))
    (hbelow : 2 * r ≤ N ∨ r < 623217985) : False :=
  theorem_T3_unconditional_below k N r x0 hk hr hrN hcyc hodd hmin hnb hbelow

/-- **54. Global `0 ≤ k ≤ 10` Christoffel Neighborhood Cycle Exclusion (`Theorem T3`)** *(Stage 19 Route 2, Tier 2 — Conditional on `Log23IrrationalityMeasure 14 458`, `(b)` provisional)*.

Under `Log23IrrationalityMeasure 14 458` (Rhin 1987), for every `0 ≤ k ≤ 10` and ALL integers
`1 ≤ r < N` (covering both `gcd(N, r) = 1` and `gcd(N, r) > 1`, arbitrary block count `m → ∞`,
and zero Barina `< 2^68`), there exists no nontrivial positive-integer `T`-cycle whose parity word
lies in `InSwapNeighborhood k N r`.

- **Literature comparison**: Extends Stage 19 Route 1 (`k = 0`) across the entire bounded cyclic
  swap neighborhood `0 ≤ k ≤ 10` using generalized factor complexity `≤ (k + 1)(L + 1)`, swap
  distortion `wordCMax d ≤ 2^(2k+2) wordCMin d`, Rhin Subcase 2a/2b reduction, and certified
  `reach1` verification up to `6,749`.
- **Caveats**: Conditional on Rhin `Log23IrrationalityMeasure 14 458` for `r' ≥ 623,217,985` with
  `N' < 2r'` (the sub-regime `2 * r ≤ N ∨ r < 623,217,985` is unconditional Tier 1 in
  `main_theorem_T3_unconditional_below`); finite swap radius `k ≤ 10` is bounded by the Size-Squeeze
  + Rhin breakdown threshold (`main_nogo29_size_squeeze_rhin_breakdown`). -/
theorem main_theorem_T3_neighborhood_exclusion
    (hlog : Log23IrrationalityMeasure 14 458)
    (k N r x0 : Nat) (hk : k ≤ 10) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hnb : InSwapNeighborhood k N r (parityWord N x0)) : False :=
  theorem_T3_neighborhood_exclusion hlog k N r x0 hk hr hrN hcyc hodd hmin hnb

/-- **55. Modular & Jacobi Obstruction at `k ≥ 1` (`No-Go #28`)** *(Stage 19 Route 2, Tier 1 — Unconditional, `(c)`)*.

Establishes universal Jacobi invariance `(-2 / (2^N - 3^r)) = -1` (`2^N - 3^r ≡ 5, 7 (mod 8)` for
`N ≥ 3, 3^r < 2^N`), explicit `k = 1` odd-prime GCD hits (`gcd(2^13 - 3^7, Cmin) = 5` and
`2^8 - 3^5 = 13, Cmin = 283`), and links to `ResidueBlindnessBarrier.residue_blindness_meta_barrier`.

- **Literature comparison**: Demonstrates why finite-modulus residue / Jacobi arguments cannot
  separately obstruct `k ≥ 1` perturbations in `N_k(N, r)` without Archimedean order bounds,
  complementing `No-Go #1` (`main_modular_symmetry_no_go`) and `No-Go #5` (`main_residue_blindness_meta_barrier`).
- **Caveats**: Meta-obstruction against purely modular/Jacobi `k ≥ 1` cycle proofs; does not
  block Archimedean + Rhin arguments such as `main_theorem_T3_neighborhood_exclusion`. -/
theorem main_nogo28_modular_jacobi_obstruction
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
    Φ ExceptionalSet :=
  nogo28_modular_jacobi_obstruction Φ hInv hOne hEx

/-- **56. Size-Squeeze + Rhin Breakdown Boundary (`No-Go #29`)** *(Stage 19 Route 2, Tier 1 — Unconditional, `(c)`)*.

Proves exact finite-`r` breakdown thresholds of the Size-Squeeze + Rhin `(14, 458)` inequality at
`k_fail(500) = 4`, `k_fail(1000) = 8`, `k_fail(5000) = 32`, general asymptotic failure for all
`3^r ≤ 2^((k + 1)^2)`, and explicit separation of `s5_b2b_65_41` (`N = 65, r = 41, m = 24, δ_cyc = 28`).

- **Literature comparison**: Pinpoints the quantitative barrier (`k ≈ O(√r)`) beyond which
  `windowL N k = ⌈N/(k+1)⌉ - 2` + swap distortion `2^(2k+2)` + Rhin `(14, 458)` alone cannot
  exclude cycles without new multi-window or global structure.
- **Caveats**: Obstruction against scaling the local-window + Size-Squeeze + Rhin `(14, 458)` method
  to `k ≥ Ω(√r)` or arbitrary `d ∈ D_{N,r}`; does not refute `CollatzConjecture`. -/
theorem main_nogo29_size_squeeze_rhin_breakdown :
    (sizeSqueezeRhinHolds 3 500 = true ∧ sizeSqueezeRhinHolds 4 500 = false) ∧
    (sizeSqueezeRhinHolds 7 1000 = true ∧ sizeSqueezeRhinHolds 8 1000 = false) ∧
    (sizeSqueezeRhinHolds 31 5000 = true ∧ sizeSqueezeRhinHolds 32 5000 = false) ∧
    (∀ k r : Nat, 1 ≤ r → 3 ^ r ≤ 2 ^ ((k + 1) ^ 2) →
      3 ^ (r + k + 1) < 2 ^ k * (458 * 2 ^ (k + 18) * r ^ 15) ^ (k + 1)) ∧
    (let d := wordOfBlocks s5B2B6541Blocks
     d.length = 65 ∧ ones d = 41 ∧ s5B2B6541Blocks.length = 24 ∧ deltaCycFast 65 41 d = 28) :=
  nogo29_size_squeeze_rhin_breakdown

/-! ## Half II Stage 20: Unconditional Knight Reversal, `No-Go #30`–`#31`, & Growing Neighborhood `T4` -/

/-- **57. General Single-Swap Rotation Obstruction** *(Stage 20 Track V, Tier 1 — Unconditional, Novelty `(a)`)*.

No nontrivial positive-integer `T`-cycle (`∀ j < N, 2 ≤ iterT j x0`) can have a parity word
admitting two cyclic rotations differing by a single adjacent `10 ↔ 01` swap
(`d1 ++ [true, false] ++ d2` and `d1 ++ [false, true] ++ d2`).

- **Literature comparison**: Generalizes Knight (2023/2026) Theorem 5.4 and Example 5.5 via
  `cycle_rotL_trajectory` and `wordC_swap`, without requiring `Log23IrrationalityMeasure` or
  Barina verification.
- **Caveats**: Covers parity words admitting a single-swap cyclic rotation pair (characterized
  precisely in `main_pirillo_single_swap_iff_primitive_christoffel`, `No-Go #30`). -/
theorem main_single_swap_rotation_obstruction
    (N x0 s s' : Nat) (d1 d2 : List Bool)
    (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hs : rotL s (parityWord N x0) = d1 ++ [true, false] ++ d2)
    (hs' : rotL s' (parityWord N x0) = d1 ++ [false, true] ++ d2) : False :=
  single_swap_rotation_obstruction N x0 s s' d1 d2 hN hcyc hmin hs hs'

/-- **58. Unconditional Global Knight Christoffel High-Cycle Non-Existence** *(Stage 20 Track V, Tier 1 — Unconditional, Novelty `(a)`)*.

Unconditionally (zero `Log23IrrationalityMeasure`, zero Barina `< 2^68`), for ALL `1 ≤ r < N`
(both `gcd(N, r) = 1` and `gcd(N, r) > 1`), there exists no nontrivial positive-integer
Christoffel high cycle (`IsInChristoffelOrbit N r (parityWord N x0)`).

- **Literature comparison**: Pure-`Init` unconditional reproduction of Knight (2023/2026)
  Theorem 5.4 across all `(N, r)`, superseding Stage 19's Rhin-conditional route
  (`main_knight_no_nontrivial_high_cycle`).
- **Caveats**: Restricted to parity words in `IsInChristoffelOrbit N r` (`k = 0`); does not
  cover `k ≥ 1` swap neighborhoods (`main_theorem_T4_growing_neighborhood_exclusion`). -/
theorem main_knight_no_nontrivial_high_cycle_unconditional
    (N r x0 : Nat) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hchr : IsInChristoffelOrbit N r (parityWord N x0)) : False :=
  knight_no_nontrivial_high_cycle_unconditional N r x0 hr hrN hcyc hodd hmin hchr

/-- **59. Pirillo Single-Swap Conjugacy Boundary (`No-Go #30`)** *(Stage 20 Track V, Tier 1 — Unconditional, Novelty `(c)`)*.

A binary word `W` of length `N ≥ 2` with `1 ≤ ones W < N` admits two cyclic rotations
differing by a single adjacent `10 ↔ 01` swap if and only if `Nat.gcd W.length (ones W) = 1`
and `IsInChristoffelOrbit W.length (ones W) W`.

- **Literature comparison**: Self-contained pure-`Init` characterization (historical
  attribution to Pirillo 1999 tagged `UNVERIFIED_SOURCE`) showing why single-swap rotation
  obstructions cover precisely the `k = 0` primitive Christoffel locus.
- **Caveats**: Boundary/obstruction theorem (`No-Go #30`); excludes no cycles on its own and
  does not shrink `R`. -/
theorem main_pirillo_single_swap_iff_primitive_christoffel
    (W : List Bool) (hN : 2 ≤ W.length) (hr1 : 1 ≤ ones W) (hrN : ones W < W.length) :
    (∃ (s s' : Nat) (d1 d2 : List Bool),
      rotL s W = d1 ++ [true, false] ++ d2 ∧
      rotL s' W = d1 ++ [false, true] ++ d2) ↔
    (Nat.gcd W.length (ones W) = 1 ∧ IsInChristoffelOrbit W.length (ones W) W) :=
  pirillo_single_swap_iff_primitive_christoffel W hN hr1 hrN

/-- **60. Track W `k ≥ 1` Swap-Difference & Divisibility Obstruction (`No-Go #31`)** *(Stage 20 Track W, Tier 1 — Unconditional, Novelty `(c)`)*.

Proves that `Theorem T3` (`k ≥ 1`, even at `k = 1`) cannot drop `Log23IrrationalityMeasure 14 458`
via local swap-difference terms/signs (`Σ_c`), divisibility profiles (`D ∣ Σ_c`), all-rotation
`q ∣ D` congruences (`(13, 8)` `q = 7` palindrome, `(23, 14)` `q = 79`, infinite `(6m + 1, 2)`
family `q = 7`), or reversal closure, while separating `(5, 3)` touched wrap cuts `c ∈ [4, 2, 0]`
from untouched cuts `c = 1, 3`.

- **Literature comparison**: Closes the Track W investigation into whether `Theorem T3` could be
  made unconditional across all `(N, r)` via local `1`-swap differences or modular congruences.
- **Caveats**: Obstruction theorem (`No-Go #31`); excludes no cycles on its own and does not
  shrink `R`. -/
theorem main_nogo31_k1_sigma_nonvanishing_and_divisibility_obstruction :
    (let W53 := swapAt (rotL 1 (dStar 5 3)) 1
     let W53B := rotL 2 W53
     W53 = [true, true, false, false, true] ∧
     Nat.gcd 5 3 = 1 ∧ InSwapNeighborhood 1 5 3 W53 ∧ ¬ IsInChristoffelOrbit 5 3 W53 ∧
     2 ^ 5 - 3 ^ 3 = 5 ∧ wordCMin W53 = 19 ∧ 2 * 5 ≤ 19 ∧
     (0 ∈ ([4, 2, 0] : List Nat) ∧ 4 ∈ ([4, 2, 0] : List Nat)) ∧
     (1 ∉ ([4, 2, 0] : List Nat) ∧ 3 ∉ ([4, 2, 0] : List Nat)) ∧
     ((wordC (rotL 0 W53) : Int) - (wordC (rotL 0 W53B) : Int) = -45 ∧ (5 : Int) ∣ (-45)) ∧
     ((wordC (rotL 4 W53) : Int) - (wordC (rotL 4 W53B) : Int) = -30 ∧ (5 : Int) ∣ (-30)) ∧
     (wordC ([false] ++ [false, true, true] ++ [true]) + 3 ^ 2 =
       wordC ([true] ++ [false, true, true] ++ [false]) + 4 * wordC [false, true, true] + 2 ^ 4) ∧
     ((wordC (rotL 1 W53) : Int) - (wordC (rotL 1 W53B) : Int) = 11 ∧ ¬ ((5 : Int) ∣ 11)) ∧
     ((wordC (rotL 3 W53) : Int) - (wordC (rotL 3 W53B) : Int) = 7 ∧ ¬ ((5 : Int) ∣ 7))) ∧
    (((2 ^ 5 - 3 ^ 3 : Nat) : Int) ∣
        ((2 ^ 0 * 3 ^ 0 : Nat) : Int) + ((2 ^ 1 * 3 ^ 1 : Nat) : Int) - ((2 ^ 2 * 3 ^ 1 : Nat) : Int) ∧
     ((2 ^ 7 - 3 ^ 4 : Nat) : Int) ∣
        ((2 ^ 0 * 3 ^ 0 : Nat) : Int) + ((2 ^ 1 * 3 ^ 3 : Nat) : Int) - ((2 ^ 3 * 3 ^ 0 : Nat) : Int) ∧
     ((2 ^ 8 - 3 ^ 5 : Nat) : Int) ∣
        ((2 ^ 0 * 3 ^ 0 : Nat) : Int) + ((2 ^ 1 * 3 ^ 1 : Nat) : Int) - ((2 ^ 3 * 3 ^ 2 : Nat) : Int)) ∧
    (let W13 := swapAt (rotL 1 (dStar 13 8)) 6
     Nat.gcd 13 8 = 1 ∧ InSwapNeighborhood 1 13 8 W13 ∧ ¬ IsInChristoffelOrbit 13 8 W13 ∧
     2 ^ 13 - 3 ^ 8 = 7 * 233 ∧ 7 ∣ (2 ^ 13 - 3 ^ 8) ∧
     (∀ s < 13, 7 ∣ wordC (rotL s W13)) ∧
     (∃ s < 13, W13.reverse = rotL s W13) ∧
     wordCMin W13 = 7 * 1907 ∧ 2 * 233 ≤ 1907) ∧
    (let W23 := swapAt (rotL 1 (dStar 23 14)) 20
     Nat.gcd 23 14 = 1 ∧ InSwapNeighborhood 1 23 14 W23 ∧ ¬ IsInChristoffelOrbit 23 14 W23 ∧
     2 ^ 23 - 3 ^ 14 = 79 * 45641 ∧ 79 ∣ (2 ^ 23 - 3 ^ 14) ∧
     (∀ s < 23, 79 ∣ wordC (rotL s W23)) ∧
     wordCMin W23 = 79 * 185503 ∧ 2 * 45641 ≤ 185503) ∧
    (∀ m : Nat, 1 ≤ m →
      let Wm := swapAt (dStar (6 * m + 1) 2) 0
      Nat.gcd (6 * m + 1) 2 = 1 ∧ InSwapNeighborhood 1 (6 * m + 1) 2 Wm ∧
      ¬ IsInChristoffelOrbit (6 * m + 1) 2 Wm ∧
      7 ∣ (2 ^ (6 * m + 1) - 3 ^ 2) ∧
      ∀ s : Nat, 7 ∣ wordC (rotL s Wm)) :=
  nogo31_k1_sigma_nonvanishing_and_divisibility_obstruction

/-- **61. Unconditional Growing-Neighborhood Cycle Exclusion Below `r < 623,217,985` or `N ≥ 2r`** *(Stage 20 Track X, Tier 1 — Unconditional, Novelty `(b)`)*.

Unconditionally (zero `Log23IrrationalityMeasure`, zero Barina `< 2^68`), no nontrivial
positive-integer `T`-cycle (`∀ j < N, 2 ≤ iterT j x0`) has `parityWord N x0` in
`InSwapNeighborhood k N r` whenever `2 * r ≤ N`, or `r < 623,217,985` with
`k ≤ 10 ∨ 12 * (k + 1) * (2 * k + 64) ≤ 19 * r`.

- **Literature comparison**: Extends Stage 19 `main_theorem_T3_unconditional_below` (`k ≤ 10`)
  to the growing Tier-1 Farey-ceiling regime `12 * (k + 1) * (2 * k + 64) ≤ 19 * r` across all
  `1 ≤ r < N` (both `gcd(N, r) = 1` and `gcd(N, r) > 1`).
- **Caveats**: Unconditional sub-regime (`2 * r ≤ N` or `r < 623,217,985`); for the full
  unbounded regime `κ(r) → ∞` across all `1 ≤ r < N`, see
  `main_theorem_T4_growing_neighborhood_exclusion`. -/
theorem main_theorem_T4_unconditional_below
    (k N r x0 : Nat) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hnb : InSwapNeighborhood k N r (parityWord N x0))
    (hbelow : 2 * r ≤ N ∨ (r < 623217985 ∧ (k ≤ 10 ∨ 12 * (k + 1) * (2 * k + 64) ≤ 19 * r))) : False :=
  theorem_T4_unconditional_below k N r x0 hr hrN hcyc hodd hmin hnb hbelow

/-- **62. Global Growing-Neighborhood Cycle Exclusion (`Theorem T4`, `缩小 R`)** *(Stage 20 Track X, Tier 2 — Conditional on `Log23IrrationalityMeasure 14 458`, Novelty `(b)`)*.

Under `Log23IrrationalityMeasure 14 458` (Rhin 1987), for ALL integers `1 ≤ r < N`
(covering both `gcd(N, r) = 1` and `gcd(N, r) > 1`, arbitrary block count `m → ∞`,
`P_exp → ∞`, zero Barina `< 2^68`) and all `k ≤ K_trackX r`, there exists no nontrivial
positive-integer `T`-cycle whose parity word lies in `InSwapNeighborhood k N r`.

- **Literature comparison**: Extends Stage 19 `Theorem T3` (`0 ≤ k ≤ 10`) to the growing
  cyclic-swap radius `κ(r) = K_trackX r + 1 ≥ max(11, ⌈(3/7) √r⌉) → ∞` (asymptotic
  `√(1054/665) · √r`), shrinking the remaining cycle search space `R`.
- **Caveats**: Conditional on Rhin `Log23IrrationalityMeasure 14 458` (Tier 1 sub-regime in
  `main_theorem_T4_unconditional_below`); words with `δ_cyc ≥ κ(r)` (e.g. `s5_b2b_65_41` at
  `δ_cyc = 28 ≥ κ(41) = 11`) remain open. -/
theorem main_theorem_T4_growing_neighborhood_exclusion
    (hlog : Log23IrrationalityMeasure 14 458)
    (k N r x0 : Nat) (hk : k ≤ K_trackX r) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hnb : InSwapNeighborhood k N r (parityWord N x0)) : False :=
  theorem_T4_growing_neighborhood_exclusion hlog k N r x0 hk hr hrN hcyc hodd hmin hnb

/-! ## Half II Stage 21: Complexity–Deficit Exclusion (`CDE`), Structured High-Entropy Families (`F_A`, `F_B`), & `No-Go #32` -/

/-- **63. Unconditional Complexity–Deficit Exclusion Below `r < 623,217,985` or `2·3^r ≤ 2^N`** *(Stage 21 CDE Core, Tier 1 — Unconditional, Novelty `(b)`)*.

Unconditionally (zero `Log23IrrationalityMeasure`, zero Barina `< 2^68`), for every primitive
positive-integer `T`-cycle `(N, r, x0)` (`N ≥ 2`, `1 ≤ r < N`) satisfying
`2 * 3 ^ r ≤ 2 ^ N ∨ r < 623217985`, the inequality
`4723957906 * r * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ L` forces
`cycComplexity (parityWord N x0) L = N` (excluding any primitive cycle with `p_W(L) < N`).

- **Literature comparison**: Pure-`Init` Complexity–Deficit Exclusion (`Theorem CDE`) combining
  the classical Terras/Eliahou parity-prefix pigeonhole mod `2^L` (`lemma_P_pigeonhole`) with
  the one-sided integer deficit bound (`lemma_C_deficit_bound`) and Stage 18/19 Farey/Rhin
  denominator floors; strictly stronger than swap-radius alone on structured low-complexity
  families `F_A`, `F_B` (no counterpart in Knight 2023/2026 or Fernández–Ibáñez 2026).
- **Caveats**: Unconditional sub-regime (`2 * 3^r ≤ 2^N` or `r < 623,217,985`); does not exclude
  general high-complexity words with `p_W(L) = N` (`No-Go #32`, `#72`). -/
theorem main_theorem_CDE_unconditional_below
    (N r x0 L : Nat) (hN : 2 ≤ N) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hprim : ∀ i j, i < j → j < N → iterT i x0 ≠ iterT j x0)
    (hbelow : 2 * 3 ^ r ≤ 2 ^ N ∨ r < 623217985)
    (hL : 4723957906 * r * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ L) :
    cycComplexity (parityWord N x0) L = N :=
  theorem_CDE_unconditional_below N r x0 L hN hr hrN hcyc hodd hprim hbelow hL

/-- **64. Global Complexity–Deficit Exclusion (`Theorem CDE`, `缩小 R`)** *(Stage 21 CDE Core, Tier 2 — Conditional on `Log23IrrationalityMeasure 14 458`, Novelty `(b)`)*.

Under `Log23IrrationalityMeasure 14 458` (Rhin 1987), for ALL primitive positive-integer
`T`-cycles `(N, r, x0)` (`N ≥ 2`, `1 ≤ r < N`, zero Barina `< 2^68`), whenever
`458 * r * N ^ 14 * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ L`, the cyclic factor
complexity is maximal (`cycComplexity (parityWord N x0) L = N`), excluding all primitive cycles
with `cycComplexity (parityWord N x0) L < N` in this `(L, Δ^-)` hyperbola and shrinking `R`.

- **Literature comparison**: Global Tier-2 Complexity–Deficit Exclusion theorem (`Theorem CDE`),
  independent of Knight (2023/2026) and Fernández–Ibáñez (2026); strictly extends swap-radius
  exclusions onto infinite families with `k = Θ(r)` and `k = Θ(r^{3/2})`.
- **Caveats**: Conditional on Rhin `Log23IrrationalityMeasure 14 458` (Tier 1 sub-regime in
  `#63`); excludes only cycles satisfying `p_W(L) < N` in the CDE hyperbola (`#72`). -/
theorem main_theorem_CDE_exclusion
    (hlog : Log23IrrationalityMeasure 14 458)
    (N r x0 L : Nat) (hN : 2 ≤ N) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hprim : ∀ i j, i < j → j < N → iterT i x0 ≠ iterT j x0)
    (hL : 458 * r * N ^ 14 * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ L) :
    cycComplexity (parityWord N x0) L = N :=
  theorem_CDE_exclusion hlog N r x0 L hN hr hrN hcyc hodd hprim hL

/-- **65. Non-Primitive Complexity–Deficit Exclusion (`缩小 R`)** *(Stage 21 CDE Core, Tier 2 — Conditional on `Log23IrrationalityMeasure 14 458`, Novelty `(b)`)*.

Reduces any positive-integer `T`-cycle `(N, r, x0)` (without primitivity assumptions) to its
minimal period `p ∣ N` (`N = q * p`, `r = q * r'`), preserving `cycComplexity` and
`deficitMinus` and yielding both Tier-2 global exclusion (`458 * r' * p ^ 14 * 3 ^ Δ < 2 ^ L → p_W(L) = p`)
and Tier-1 `2 ^ q * 3 ^ r ≤ 2 ^ N` (`F = 1`) and `r' < 623,217,985` exclusions, shrinking `R`.

- **Literature comparison**: Full non-primitive (`gcd(N, r) ≥ 1`, arbitrary repetition `q ≥ 1`)
  extension of `Theorem CDE` via the `truncP`/`padQ` complexity bijection (`E-3`) and
  `2 ^ q * 3 ^ r ≤ 2 ^ N` (`E-5(c)`).
- **Caveats**: Conditional on `Log23IrrationalityMeasure 14 458` for the global `r' ≥ 623,217,985`
  branch; Tier-1 sub-branches hold unconditionally inside the conjunction. -/
theorem main_theorem_CDE_nonprimitive
    (hlog : Log23IrrationalityMeasure 14 458)
    (N r x0 L : Nat) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r) :
    ∃ (p r' q : Nat),
      1 ≤ r' ∧ r' < p ∧ 1 ≤ q ∧ N = q * p ∧ r = q * r' ∧
      cycComplexity (parityWord N x0) L = cycComplexity (parityWord p x0) L ∧
      deficitMinus (parityWord N x0) = deficitMinus (parityWord p x0) ∧
      (458 * r' * p ^ 14 * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ L →
        cycComplexity (parityWord N x0) L = p ∧ q * cycComplexity (parityWord N x0) L = N) ∧
      ((2 ^ q * 3 ^ r ≤ 2 ^ N ∧ r' * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ L) →
        cycComplexity (parityWord N x0) L = p) ∧
      ((r' < 623217985 ∧ 4723957906 * r' * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ L) →
        cycComplexity (parityWord N x0) L = p ∧ q * cycComplexity (parityWord N x0) L = N) :=
  theorem_CDE_nonprimitive hlog N r x0 L hr hrN hcyc hodd

/-- **66. Unconditional Structured Family `F_A(P_7)` Exclusion (`k = Θ(r)`)** *(Stage 21 Track A, Tier 1 — Unconditional, Novelty `(b)`)*.

Unconditionally (zero `Log23IrrationalityMeasure`, zero Barina), excludes structured family
`F_A(P_7)` (`parityWord N x0 = phiFamilyA N r e` with `cycComplexity e ℓ ≤ 7 + ℓ`) from
primitive integer `T`-cycles whenever `(243 ≤ r ∧ r < 623217985)` (piecewise Tier 1),
`(758 ≤ r ∧ (2 * 3 ^ r ≤ 2 ^ N ∨ r < 623217985))` (uniform Tier 1), or
`(243 ≤ r ∧ 2 * 3 ^ r ≤ 2 ^ N)` (`F = 1`).

- **Literature comparison**: First pure-`Init` unconditional exclusion of a linear swap-distance
  (`k = Θ(r)`) parity-word family beyond the `O(√r)` `Theorem T4` neighborhood barrier.
- **Caveats**: Strictly excludes structured family `F_A(P_7)`; NEVER implies exclusion of
  general `k = Θ(r)` cycles or positive-proportion subsets (`#72`). -/
theorem main_theorem_familyA_P7_unconditional_below
    (N r x0 : Nat) (e : List Bool)
    (hN : 2 ≤ N) (hr1 : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hprim : ∀ i j, i < j → j < N → iterT i x0 ≠ iterT j x0)
    (he : e.length = Nat.min r (N - r))
    (hW : parityWord N x0 = phiFamilyA N r e)
    (hcomp_e : ∀ ℓ, 1 ≤ ℓ → cycComplexity e ℓ ≤ 7 + ℓ)
    (hreg : (243 ≤ r ∧ r < 623217985) ∨
            (758 ≤ r ∧ (2 * 3 ^ r ≤ 2 ^ N ∨ r < 623217985)) ∨
            (243 ≤ r ∧ 2 * 3 ^ r ≤ 2 ^ N)) :
    False :=
  theorem_familyA_P7_unconditional_below N r x0 e hN hr1 hrN hcyc hodd hprim he hW hcomp_e hreg

/-- **67. Global Structured Family `F_A(P_7)` Exclusion (`k = Θ(r)`, `缩小 R`)** *(Stage 21 Track A, Tier 2 — Conditional on `Log23IrrationalityMeasure 14 458`, Novelty `(b)`)*.

Under `Log23IrrationalityMeasure 14 458`, excludes structured family `F_A(P_7)` from primitive
integer `T`-cycles for ALL `r ≥ 243` (pure Tier-2 cutoff `r ≥ 13,555` per `E-FAM-4`, seamlessly
stitched with Tier 1 `r < 623,217,985`), shrinking `R`.

- **Literature comparison**: Global `F_A(P_7)` exclusion (`k = Θ(r)`), strictly outside Knight
  (2023/2026) and Stage 19/20 `T3`/`T4`.
- **Caveats**: Conditional on `Log23IrrationalityMeasure 14 458`; strictly excludes structured
  family `F_A(P_7)`, never general `k = Θ(r)` cycles (`#72`). -/
theorem main_theorem_familyA_P7_exclusion
    (hlog : Log23IrrationalityMeasure 14 458)
    (N r x0 : Nat) (e : List Bool)
    (hN : 2 ≤ N) (hr1 : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hprim : ∀ i j, i < j → j < N → iterT i x0 ≠ iterT j x0)
    (he : e.length = Nat.min r (N - r))
    (hW : parityWord N x0 = phiFamilyA N r e)
    (hcomp_e : ∀ ℓ, 1 ≤ ℓ → cycComplexity e ℓ ≤ 7 + ℓ)
    (hr243 : 243 ≤ r) :
    False :=
  theorem_familyA_P7_exclusion hlog N r x0 e hN hr1 hrN hcyc hodd hprim he hW hcomp_e hr243

/-- **68. Unconditional Positive-Entropy Structured Family `F_A(Y_{16})` Exclusion** *(Stage 21 Track A, Tier 1 — Unconditional, Novelty `(b)`)*.

Unconditionally (zero `Log23IrrationalityMeasure`, zero Barina), excludes structured positive-entropy
family `F_A(Y_{16})` (`h = 1/16`, `k ≥ r/32`, size `≥ 2^{r/32}` for `r ≥ 163`) from primitive
integer `T`-cycles whenever `(1214 ≤ r ∧ r < 623217985)`, `(4731 ≤ r ∧ (2 * 3 ^ r ≤ 2 ^ N ∨ r < 623217985))`,
or `(1214 ≤ r ∧ 2 * 3 ^ r ≤ 2 ^ N)`, while also proving `r / 32 ≤ deltaCyc N r (parityWord N x0)`
when `Nat.gcd N r = 1`.

- **Literature comparison**: First pure-`Init` unconditional exclusion of an exponentially large
  (`2^{r/32}`) positive-entropy structured parity-word family at linear swap distance `k ≥ r/32`.
- **Caveats**: Strictly excludes structured family `F_A(Y_{16})`; NEVER implies exclusion of
  general `k = Θ(r)` or positive-proportion cycles (`#72`). -/
theorem main_theorem_familyA_Y16_unconditional_below
    (N r x0 : Nat) (bits : List Bool)
    (hN : 2 ≤ N) (hr1 : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hprim : ∀ i j, i < j → j < N → iterT i x0 ≠ iterT j x0)
    (hb : bits.length = (Nat.min r (N - r)) / 16)
    (hW : parityWord N x0 = phiFamilyA N r (buildY16Word (Nat.min r (N - r)) bits))
    (hreg : (1214 ≤ r ∧ r < 623217985) ∨
            (4731 ≤ r ∧ (2 * 3 ^ r ≤ 2 ^ N ∨ r < 623217985)) ∨
            (1214 ≤ r ∧ 2 * 3 ^ r ≤ 2 ^ N)) :
    (r / 32 ≤ (Nat.min r (N - r)) / 16 ∧
      (Nat.gcd N r = 1 → r / 32 ≤ deltaCyc N r (parityWord N x0))) ∧ False :=
  theorem_familyA_Y16_unconditional_below N r x0 bits hN hr1 hrN hcyc hodd hprim hb hW hreg

/-- **69. Global Positive-Entropy Structured Family `F_A(Y_{16})` Exclusion (`缩小 R`)** *(Stage 21 Track A, Tier 2 — Conditional on `Log23IrrationalityMeasure 14 458`, Novelty `(b)`)*.

Under `Log23IrrationalityMeasure 14 458`, excludes structured positive-entropy family `F_A(Y_{16})`
(`h = 1/16`, `k ≥ r/32`, size `≥ 2^{r/32}`) from primitive integer `T`-cycles for ALL `r ≥ 1,214`
(pure Tier-2 cutoff `r ≥ 1,762,929 << 623,217,985`, seamlessly stitched with Tier 1), shrinking `R`.

- **Literature comparison**: Global exponential-size (`2^{r/32}`), positive-entropy structured
  family exclusion at `k = Θ(r)`, far beyond `Theorem T4`'s `O(√r)` radius.
- **Caveats**: Conditional on `Log23IrrationalityMeasure 14 458`; strictly excludes structured
  family `F_A(Y_{16})`, never general `k = Θ(r)` or positive-proportion cycles (`#72`). -/
theorem main_theorem_familyA_Y16_exclusion
    (hlog : Log23IrrationalityMeasure 14 458)
    (N r x0 : Nat) (bits : List Bool)
    (hN : 2 ≤ N) (hr1 : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hprim : ∀ i j, i < j → j < N → iterT i x0 ≠ iterT j x0)
    (hb : bits.length = (Nat.min r (N - r)) / 16)
    (hW : parityWord N x0 = phiFamilyA N r (buildY16Word (Nat.min r (N - r)) bits))
    (hr1214 : 1214 ≤ r) :
    False :=
  theorem_familyA_Y16_exclusion hlog N r x0 bits hN hr1 hrN hcyc hodd hprim hb hW hr1214

/-- **70. Unconditional Structured Family `F_B(M, Φ)` Exclusion** *(Stage 21 Track B, Tier 1 — Unconditional, Novelty `(b)`)*.

Unconditionally (zero `Log23IrrationalityMeasure`, zero Barina), excludes structured piecewise-Christoffel
family `F_B(M, Φ; DeltaB)` from primitive integer `T`-cycles across all three Tier-1 CDE
regimes (`2 * 3^r ≤ 2^N ∨ r < 623,217,985`, piecewise `F_tier1_pw`, and `F = 1`) whenever
`2 * M * L < N` and the corresponding Tier-1 `3^(DeltaB + 1)` threshold holds (see also `#71` for
the `F_B^{tri}` `r ≥ 6,168` Tier-1 instantiation).

- **Literature comparison**: First pure-`Init` unconditional exclusion of piecewise-Christoffel
  `F_B(M, Φ)` words reaching super-quadratic swap distance `k = Θ(r^{3/2})`.
- **Caveats**: Strictly excludes structured family `F_B(M, Φ)`; NEVER implies exclusion of
  general `k = Θ(r^{3/2})` cycles or typical words (`#72`). -/
theorem main_theorem_familyB_cde_unconditional_below
    (N r M DeltaB L x0 : Nat)
    (hN : 2 ≤ N) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hprim : ∀ i j, i < j → j < N → iterT i x0 ≠ iterT j x0)
    (hFamB : InFamilyB N r M DeltaB (parityWord N x0)) :
    ((2 * 3 ^ r ≤ 2 ^ N ∨ r < 623217985) →
      2 * M * L < N → 4723957906 * r * 3 ^ (DeltaB + 1) < 2 ^ L → False) ∧
    (r < 623217985 →
      2 * M * L < N → (F_tier1_pw r + 1) * r * 3 ^ (DeltaB + 1) < 2 ^ (L + 1) → False) ∧
    (2 * 3 ^ r ≤ 2 ^ N →
      2 * M * L < N → r * 3 ^ (DeltaB + 1) < 2 ^ L → False) :=
  theorem_familyB_cde_unconditional_below N r M DeltaB L x0 hN hr hrN hcyc hodd hprim hFamB

/-- **71. Global Structured Family `F_B(M, Φ)` & `F_B^{tri}` Exclusion (`k = Θ(r^{3/2})`, `缩小 R`)** *(Stage 21 Track B, Tier 2 — Conditional on `Log23IrrationalityMeasure 14 458`, Novelty `(b)`)*.

Under `Log23IrrationalityMeasure 14 458`, excludes BOTH:
1. general structured family `F_B(M, Φ; DeltaB)` whenever `2 * M * L < N` and
   `458 * r * N ^ 14 * 3 ^ (DeltaB + 1) < 2 ^ L` (`theorem_familyB_cde_exclusion`), AND
2. the concrete super-polynomial triangle-wave family `F_B^{tri}` (`Q = ⌊√r / 6⌋`, `M = 4Q`,
   `Dmax = ⌊Q/4⌋`, `k ≥ (1/50) r^{3/2}`, cardinality `≥ exp((1/12) √r log r)` for `r ≥ 360,000`)
   both unconditionally at Tier 1 (`r ≥ 6,168`, `2 * 3^r ≤ 2^N ∨ r < 623,217,985`) and globally
   at Tier 2 (`r ≥ 236,311 << 623,217,985`) (`theorem_familyB_tri_exclusion`), shrinking `R`.

- **Literature comparison**: Breaks the `O(√r)` `Theorem T4` neighborhood barrier up to
  `k = Θ(r^{3/2})` (`F_B^{tri}`) with super-polynomial family size `exp(Θ(√r log r))`.
- **Caveats**: Conditional on `Log23IrrationalityMeasure 14 458`; strictly excludes structured
  families `F_B(M, Φ)` and `F_B^{tri}`, NEVER general `k = Θ(r^{3/2})` or typical cycles (`#72`). -/
theorem main_theorem_familyB_cde_exclusion
    (hlog : Log23IrrationalityMeasure 14 458) :
    (∀ (N r M DeltaB L x0 : Nat), 2 ≤ N → 1 ≤ r → r < N →
      iterT N x0 = x0 → oddCount N x0 = r →
      (∀ i j, i < j → j < N → iterT i x0 ≠ iterT j x0) →
      InFamilyB N r M DeltaB (parityWord N x0) →
      2 * M * L < N → 458 * r * N ^ 14 * 3 ^ (DeltaB + 1) < 2 ^ L → False) ∧
    (∀ (N r : Nat), 6168 ≤ r → 3 ^ r < 2 ^ N →
      let Q := natSqrt r / 6
      let Dmax := Q / 4
      let Delta_tri := 2 * Q + Dmax + 1
      ((∀ delta : List Nat, (∀ i < 2 * Q, delta[i]?.getD 0 ≤ Dmax) →
          let W := triDeltaWord N r Q 1 delta
          InFamilyB N r (4 * Q) Delta_tri W ∧ W.length = N ∧ ones W = r ∧
            r ^ 3 ≤ 2500 * (deltaCyc N r W) ^ 2) ∧
        (360000 ≤ r →
          ∃ Ws : List (List Bool), Ws.Nodup ∧ Ws.length = (Dmax + 1) ^ (2 * Q) ∧
            r ^ (natSqrt r + 1) ≤ Ws.length ^ 12 ∧
            ∀ w ∈ Ws, InFamilyB N r (4 * Q) Delta_tri w ∧ w.length = N ∧ ones w = r)) ∧
      ((2 * 3 ^ r ≤ 2 ^ N ∨ r < 623217985) →
        ∀ x0 : Nat, iterT N x0 = x0 → oddCount N x0 = r →
          (∀ i j, i < j → j < N → iterT i x0 ≠ iterT j x0) →
          InFamilyB N r (4 * Q) Delta_tri (parityWord N x0) → False) ∧
      (236311 ≤ r →
        ∀ x0 : Nat, iterT N x0 = x0 → oddCount N x0 = r →
          (∀ i j, i < j → j < N → iterT i x0 ≠ iterT j x0) →
          InFamilyB N r (4 * Q) Delta_tri (parityWord N x0) → False)) :=
  ⟨fun N r M DeltaB L x0 hN hr hrN hcyc hodd hprim hFamB hML hL =>
      theorem_familyB_cde_exclusion hlog N r M DeltaB L x0 hN hr hrN hcyc hodd hprim hFamB hML hL,
   fun N r hr h3lt2 =>
      let h := theorem_familyB_tri_exclusion N r hr h3lt2
      ⟨h.1, h.2.1, fun hr236 => h.2.2 hlog hr236⟩⟩

/-- **72. Complexity–Deficit Capability Ceiling & Typical-Word Obstruction (`No-Go #32`)** *(Stage 21 Track Ω, Tier 1 — Unconditional, Novelty `(c)`)*.

Proves the fundamental limits of Complexity–Deficit Exclusion (`Theorem CDE`):
1. **Algebraic capability ceiling (instantiated at `B = N`, pure-`Nat`, zero Tier-5 axiom)**:
   even under an upper-limit denominator hypothesis `2^N ≤ N * (2^N - 3^r)`, CDE requires
   `N * r * 3^(deficitMinus W) < 2^(L + 1)` to force `cycComplexity W L = N`;
2. **Component-graph counting sparsity**: exact pure-`Nat` bounds on the number of words with
   `cycComplexity W L < N` (`≤ (N*(N-1)/2) * 2^(N-L)` overall, and fixed-`r` multinomial bound);
3. **Typical-word invisibility (`E-FAM-9`)**: at `L_typ = 2 * ceilLog2 N + 2` (`N ≥ 26`) and
   `L_typ** = 7 * ceilLog2 N` (`N ≥ 98`, balanced `r`), almost all words satisfy `p_W(L) = N`
   (non-maximal fraction `< 1 / (2N)`), blocking CDE on typical `k = Θ(r^{3/2})` cycles;
4. **`ℚ ∩ ℤ_{(2)}` rational witnesses (`Q1` `(36,22)`, `Q2` `(300,189)`, `Q3` `(1000,629)`)**:
   proving `ℤ`-integrality cannot be dropped from `Theorem CDE`.

- **Literature comparison**: Official Stage 21 boundary theorem (`No-Go #32`), rigorously
  separating CDE's sparse structured exclusions (`F_A`, `F_B`) from typical parity words.
- **Caveats**: Obstruction theorem (`No-Go #32`, Tier 1); excludes no cycles on its own and
  does not shrink `R`. -/
theorem main_nogo32_cde_capability_ceiling_and_typical_obstruction :
    (∀ (N r L x0 : Nat), 2 ≤ N → 1 ≤ r → r < N →
      iterT N x0 = x0 → oddCount N x0 = r →
      (∀ i j, i < j → j < N → iterT i x0 ≠ iterT j x0) →
      2 ^ N ≤ N * (2 ^ N - 3 ^ r) →
      N * r * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ (L + 1) →
      cycComplexity (parityWord N x0) L = N) ∧
    (∀ (N L : Nat), 1 ≤ L → 2 * L ≤ N →
      ((allBoolLists N).filter fun W => decide (cycComplexity W L < N)).length ≤
        (N * (N - 1) / 2) * 2 ^ (N - L)) ∧
    (∀ (N r L : Nat), 1 ≤ L → 2 * L ≤ N → 1 ≤ r → r < N →
      ((allBoolLists N).filter fun W => decide (ones W = r ∧ cycComplexity W L < N)).length * N ^ L ≤
        (N * (N - 1) / 2) * (N + 1) * binCoeff N r * (Nat.max r (N - r)) ^ L) ∧
    ((∀ N : Nat, 26 ≤ N →
        let L_typ := 2 * ceilLog2 N + 2
        let badAll := (allBoolLists N).filter fun W => decide (cycComplexity W L_typ < N)
        2 * L_typ ≤ N ∧ badAll.length * 8 < 2 ^ N) ∧
      (∀ N : Nat, 98 ≤ N →
        let L_typ_star := 7 * ceilLog2 N
        2 * L_typ_star ≤ N ∧
          (∀ r : Nat, 1 ≤ r → r < N → 3 * Nat.max r (N - r) ≤ 2 * N →
            let badR := (allBoolLists N).filter fun W => decide (ones W = r ∧ cycComplexity W L_typ_star < N)
            badR.length * (2 * N) ≤ binCoeff N r))) ∧
    ((let W1 := dStar 15 9 ++ [true, true, true, false, false, true] ++ dStar 15 9;
        11 ∣ (2 ^ 36 - 3 ^ 22) ∧ (∀ s < 36, 11 ∣ wordC (rotL s W1)) ∧
        deficitMinus W1 ≤ 2 ∧ cycComplexity W1 8 < 36 ∧ cycComplexity W1 27 < 36) ∧
      (let W2 := (dStar 300 188).set 152 true;
        W2.length = 300 ∧ ones W2 = 189 ∧ deficitMinus W2 ≤ 2 ∧
        cycComplexity W2 224 < 300 ∧ 458 * 189 * 300 ^ 14 * 3 ^ 2 < 2 ^ 224) ∧
      (let W3 := phiFamilyA 1000 629 (eP7 371);
        W3.length = 1000 ∧ ones W3 = 629 ∧ deficitMinus W3 ≤ 2 ∧
        cycComplexity W3 22 < 1000 ∧ cycComplexity W3 199 < 1000 ∧
        458 * 629 * 1000 ^ 14 * 3 ^ 2 < 2 ^ 199)) :=
  nogo32_cde_capability_ceiling_and_typical_obstruction

/-- **73. Conditional & Unconditional (`17 ≤ N ≤ 681`) `G1 v2` Full-Entropy Counting Density** *(Stage 23 Track A, Tier 1 — Unconditional, Novelty `(b)`)*.

Proves both:
1. the general conditional bilinear-split / Cauchy–Schwarz counting bound: for all `2 ≤ N`,
   `1 ≤ r < N`, `3^r < 2^N`, and `3^((N+1)/2) ≤ D := 2^N - 3^r`, the `r`-weight hit count
   `hits.length` satisfies `hits.length ≤ splitFiberBound N r` and
   `hits.length ^ 2 ≤ (r + 1) * binCoeff N r`;
2. the unconditional finite-range instantiation for all `17 ≤ N ≤ 681` and all `1 ≤ r < N`
   with `3^r < 2^N` (combining the `N ≥ 8` off-band lemma with the `665`-step critical-band
   verifier).

- **Literature comparison**: Pure-`Init` bilinear split + Cauchy–Schwarz counting density
  `1 - o(1)` at fixed `(N, r)`, yielding exact survivor fraction `≥ 1 - sqrt((r + 1) / C(N, r))`
  (asymptotically `1 - D^{-0.4749 + o(1)}`).
- **Caveats (`E-G1-1`, `G4-E1`)**: Fixed-`(N, r)` counting density `1 - o(1)` ONLY; NEVER claim
  `≥ 1 - D^{-0.474}` at finite `N ≥ 17`, NOT pointwise `= 0`, does NOT shrink pointwise `R`, and
  holds identically for `3n - 1` (`G1_v2_tminus_control_density`). -/
theorem main_G1_v2_conditional_and_bounded_density :
    (∀ N r : Nat, 2 ≤ N → 1 ≤ r → r < N → 3 ^ r < 2 ^ N →
      3 ^ ((N + 1) / 2) ≤ 2 ^ N - 3 ^ r →
      let D := 2 ^ N - 3 ^ r
      let hits := (allBoolLists N).filter (fun d => decide (ones d = r ∧ D ∣ wordC d))
      hits.length ≤ splitFiberBound N r ∧ hits.length ^ 2 ≤ (r + 1) * binCoeff N r) ∧
    (∀ N r : Nat, 17 ≤ N → N ≤ 681 → 1 ≤ r → r < N → 3 ^ r < 2 ^ N →
      let D := 2 ^ N - 3 ^ r
      let hits := (allBoolLists N).filter (fun d => decide (ones d = r ∧ D ∣ wordC d))
      hits.length ≤ splitFiberBound N r ∧ hits.length ^ 2 ≤ (r + 1) * binCoeff N r) :=
  ⟨fun N r hN hr hrN h3lt2 hD => G1_v2_conditional_density N r hN hr hrN h3lt2 hD,
   fun N r hN17 hN681 hr hrN h3lt2 => G1_v2_unconditional_17_to_681 N r hN17 hN681 hr hrN h3lt2⟩

/-- **74. Global Rhin `N ≥ 17` `G1 v2` Full-Entropy Counting Density** *(Stage 23 Track A, Tier 2 — Conditional on `Log23IrrationalityMeasure 14 458`, Novelty `(c)`)*.

Assuming Rhin's irrationality measure `Log23IrrationalityMeasure 14 458`, proves for ALL `N ≥ 17`
and ALL `1 ≤ r < N` with `3^r < 2^N` (stitching `17 ≤ N ≤ 681` unconditionally with `N ≥ 682`
via `3 * 65^14 ≤ 4 * 64^14`) that the `r`-weight hit count satisfies
`hits.length ≤ splitFiberBound N r` and `hits.length ^ 2 ≤ (r + 1) * binCoeff N r`.

- **Literature comparison**: Extends the `G1 v2` bilinear-split counting density `1 - o(1)`
  globally to all `N ≥ 17`, with exact survivor fraction `≥ 1 - sqrt((r + 1) / C(N, r))`
  (asymptotically `1 - D^{-0.4749 + o(1)}`).
- **Caveats (`E-G1-1`, `G4-E1`, `G4-E4`)**: Conditional on `Log23IrrationalityMeasure 14 458`;
  fixed-`(N, r)` counting density `1 - o(1)` ONLY (NEVER `≥ 1 - D^{-0.474}` at finite `N ≥ 17`,
  NOT pointwise `= 0`), does NOT shrink pointwise `R`, and holds identically for `3n - 1`. -/
theorem main_G1_v2_rhin_all_N_ge_17
    (hlog : Log23IrrationalityMeasure 14 458)
    (N r : Nat) (hN : 17 ≤ N) (hr : 1 ≤ r) (hrN : r < N) (h3lt2 : 3 ^ r < 2 ^ N) :
    let D := 2 ^ N - 3 ^ r
    let hits := (allBoolLists N).filter (fun d => decide (ones d = r ∧ D ∣ wordC d))
    hits.length ≤ splitFiberBound N r ∧ hits.length ^ 2 ≤ (r + 1) * binCoeff N r :=
  G1_v2_rhin_all_N_ge_17 hlog N r hN hr hrN h3lt2

/-- **75. Multi-Rotation Nonlinear & Cyclotomic Obstruction (`No-Go #34`)** *(Stage 23 Track B, Tier 1 — Unconditional, Novelty `(c)`)*.

Formalizes the pure-`Init` algebraic obstruction against multi-rotation nonlinear and cyclotomic
elimination strategies (`No-Go #34`):
1. **Parametric Rank-1 & Homogeneous Collapse**: `2^(s % N) * C_s ≡ 3^(r_{s % N}) * C_0 (mod D)`,
   explicit multiplier `v : Fin N → Int`, `D ∣ F C - C_0^k * F v`, `q ∣ gcd(D, C_0) → q^k ∣ F C`
   for any `k`-homogeneous congruence-preserving `F`, and `q^N ∣ circDetInt N C`;
2. **All-Rotation Rational Witnesses**: `Q1 (36, 22)` (`q = 11`), `1907/233` (`(13, 8)`, `q = 7`),
   and `185503/45641` (`(23, 14)`, `q = 79`);
3. **`g > 1` Cyclotomic Decoupling & Conjugate False Positives**: `(14, 6)` `W14` (`5 ∣ D`, `¬ 5 ∣ D0`,
   `5 ∣ W14`, `¬ 5 ∣ Res_r`), `(13, 8) W = 7553` (`1631 ∣ Res_r`, `¬ 1631 ∣ 7553`), and
   `(8, 5) W = 227` (`13 ∣ circDetInt 8 C`, `Nat.gcd 13 227 = 1`);
4. **`E-G2-1` Both-Directions Counterexamples**: `(6, 3)` `dStar 6 3` (`deficitMinus = 1` yet
   `Res_r = 2^12 * 3^3 = 110592 ≠ ± 2^k`) and `(8, 4)` `[true, true, true, false, true, false, false, false]`
   (`deficitMinus = 2 ≠ 1` yet `|Res_r| = 2^28`), refuting `|Res_r| = 2^k ↔ Δ⁻ = 1`.

- **Literature comparison**: Official Stage 23 obstruction (`No-Go #34`), showing rank-1 collapse
  and cyclotomic/resultant decoupling block multi-rotation nonlinear cycle elimination.
- **Caveats**: Negative obstruction theorem (`No-Go #34`, Tier 1); excludes no cycles on its own
  and does not shrink `R` (`不缩小 R`). -/
theorem main_nogo34_multirot_and_cyclotomic_obstruction :
    ((∀ (W : List Bool) (N r : Nat), W.length = N → ones W = r → 2 ≤ N → 1 ≤ r → 3 ^ r < 2 ^ N →
        let D : Nat := 2 ^ N - 3 ^ r
        let v := rank1ScaleVec W N r
        (∀ s : Nat, (2 ^ (s % N) * wordC (rotL s W)) % D =
          (3 ^ ones (W.take (s % N)) * wordC W) % D) ∧
        (∀ s : Fin N, (((2 ^ s.val : Nat) : Int) * v s) % (D : Int) =
          ((3 ^ ones (W.take s.val) : Nat) : Int) % (D : Int)) ∧
        (∀ s : Fin N, (D : Int) ∣ (wordC (rotL s.val W) : Int) - (wordC W : Int) * v s) ∧
        (∀ (k : Nat) (F : (Fin N → Int) → Int),
          (∀ (c : Int) (u : Fin N → Int), F (fun i => c * u i) = c ^ k * F u) →
          (∀ (m : Int) (u w : Fin N → Int), (∀ i, m ∣ u i - w i) → m ∣ F u - F w) →
          let C : Fin N → Int := fun s => (wordC (rotL s.val W) : Int)
          (D : Int) ∣ F C - (wordC W : Int) ^ k * F v ∧
          (∀ q : Nat, q ∣ D → q ∣ wordC W →
            Nat.gcd q 6 = 1 ∧ (∀ s : Nat, q ∣ wordC (rotL s W)) ∧ (q : Int) ^ k ∣ F C)) ∧
        ((D : Int) ∣ circDetInt N (fun s => (wordC (rotL s.val W) : Int)) -
            (wordC W : Int) ^ N * circDetInt N v ∧
          (∀ q : Nat, q ∣ D → q ∣ wordC W →
            (q : Int) ^ N ∣ circDetInt N (fun s => (wordC (rotL s.val W) : Int)))))) ∧
    ((let W1 := dStar 15 9 ++ [true, true, true, false, false, true] ++ dStar 15 9
      2 ^ 36 - 3 ^ 22 = 37338417127 ∧ 11 ∣ (2 ^ 36 - 3 ^ 22) ∧
      (∀ s : Nat, 11 ∣ wordC (rotL s W1))) ∧
     (let W13 := swapAt (rotL 1 (dStar 13 8)) 6
      2 ^ 13 - 3 ^ 8 = 7 * 233 ∧ 7 ∣ (2 ^ 13 - 3 ^ 8) ∧
      (∀ s : Nat, 7 ∣ wordC (rotL s W13)) ∧ wordCMin W13 = 7 * 1907) ∧
     (let W23 := swapAt (rotL 1 (dStar 23 14)) 20
      2 ^ 23 - 3 ^ 14 = 79 * 45641 ∧ 79 ∣ (2 ^ 23 - 3 ^ 14) ∧
      (∀ s : Nat, 79 ∣ wordC (rotL s W23)) ∧ wordCMin W23 = 79 * 185503)) ∧
    ((let W14 := [true, true, true, true, false, true, true, false, false, false, false, false, false, false]
      2 ^ 14 - 3 ^ 6 = 15655 ∧ 2 ^ 7 - 3 ^ 3 = 101 ∧
      5 ∣ (2 ^ 14 - 3 ^ 6) ∧ ¬ (5 ∣ (2 ^ 7 - 3 ^ 3)) ∧
      wordC W14 = 745 ∧ 5 ∣ wordC W14 ∧ (∀ s : Nat, 5 ∣ wordC (rotL s W14)) ∧
      sylvesterResultant (uPowSubTwo 6) (qBitModUrSubTwo W14) % 5 = 1 ∧
      ¬ ((5 : Int) ∣ sylvesterResultant (uPowSubTwo 6) (qBitModUrSubTwo W14))) ∧
     (let W7553 := [true, true, true, true, true, false, true, false, true, true, false, false, false]
      2 ^ 13 - 3 ^ 8 = 1631 ∧ wordC W7553 = 7553 ∧
      Nat.gcd 1631 7553 = 7 ∧ ¬ (1631 ∣ 7553) ∧
      (1631 : Int) ∣ sylvesterResultant (uPowSubTwo 8) (qBitModUrSubTwo W7553)) ∧
     (let W227 := [true, true, true, true, false, true, false, false]
      2 ^ 8 - 3 ^ 5 = 13 ∧ wordC W227 = 227 ∧
      Nat.gcd 13 227 = 1 ∧ ¬ (13 ∣ 227) ∧
      (13 : Int) ∣ circDetInt 8 (fun s => (wordC (rotL s.val W227) : Int)))) ∧
    ((let W63 := dStar 6 3
      deficitMinus W63 = 1 ∧
      sylvesterResultant (uPowSubTwo 3) (qBitModUrSubTwo W63) = (2 ^ 12 * 3 ^ 3 : Int) ∧
      (∀ k : Nat, (sylvesterResultant (uPowSubTwo 3) (qBitModUrSubTwo W63)).natAbs ≠ 2 ^ k)) ∧
     (let W84 := [true, true, true, false, true, false, false, false]
      W84.length = 8 ∧ ones W84 = 4 ∧
      deficitMinus W84 = 2 ∧ deficitMinus W84 ≠ 1 ∧
      (sylvesterResultant (uPowSubTwo 4) (qBitModUrSubTwo W84)).natAbs = 2 ^ 28)) :=
  nogo34_multirot_nonlinear_and_cyclotomic_obstruction

/-- **76. Low-Valley Closure of `No-Go #32` (`No-Go #36`)** *(Stage 23 Track B, Tier 1 — Unconditional, Novelty `(c)`)*.

Formalizes the low-valley closure of `No-Go #32` (`No-Go #36`):
1. **Parametric Low-Valley Collision Ceiling & `cycComplexity = N` Closure**: any colliding pair
   in `V` of length `L ≥ 1` forces `2^L ≤ B_min`, yet `cycComplexity W L0 = N` forbids collisions
   in any `V` for all `L ≥ L0`;
2. **Seamless `No-Go #32` Closure (`N ≥ 98`, balanced `r`)**: at `L_typ_star = 7 * ceilLog2 N`, at
   least `1 - 1/(2N)` of balanced words have `cycComplexity W L_typ_star = N`, yielding zero
   low-valley collisions for any `V` and all `L ≥ L_typ_star`;
3. **Zero-`D | W` False-Positive Witnesses (`Q1 (36, 22)`, `Q2 (300, 189)`, `Q3 (1000, 629)`)**:
   explicit `¬ ((2^N - 3^r) ∣ wordC W)` alongside `Vlow 16` / `Vwalk 2` membership and collisions.

- **Literature comparison**: Official Stage 23 closure (`No-Go #36`), closing the low-valley
  escape route from `No-Go #32`.
- **Caveats (`G3-N1`)**: Note `G3-N1`: the empirical `Tier-5` (`D ≥ 2^N / N`) `0/9` hit count
  applies strictly to `N ≥ 200` (whereas `generic_43_27_s1` hits at `M = 16`). Obstruction
  theorem (`No-Go #36`, Tier 1); excludes no cycles on its own and does not shrink `R` (`不缩小 R`). -/
theorem main_nogo36_low_valley_closure_of_nogo32 :
    ((∀ (N x0 : Nat), 1 ≤ N → iterT N x0 = x0 →
        (∀ i j, i < j → j < N → iterT i x0 ≠ iterT j x0) →
        ∀ (V : List Nat), (∀ t ∈ V, t < N) → ∀ (B_min : Nat), (∀ t ∈ V, iterT t x0 ≤ B_min) →
        ∀ (L : Nat), 1 ≤ L →
        (∃ t1 ∈ V, ∃ t2 ∈ V, t1 ≠ t2 ∧
          cyclicWindow (parityWord N x0) L t1 = cyclicWindow (parityWord N x0) L t2) →
        2 ^ L ≤ B_min) ∧
      (∀ (W : List Bool) (N L0 : Nat), W.length = N → cycComplexity W L0 = N →
        ∀ L : Nat, L0 ≤ L → ∀ (V : List Nat), (∀ t ∈ V, t < N) →
          ∀ t1 ∈ V, ∀ t2 ∈ V, t1 ≠ t2 → cyclicWindow W L t1 ≠ cyclicWindow W L t2)) ∧
    (∀ N : Nat, 98 ≤ N →
      let L_typ_star := 7 * ceilLog2 N
      1 ≤ L_typ_star ∧ 2 * L_typ_star ≤ N ∧
      ∀ r : Nat, 1 ≤ r → r < N → 3 * Nat.max r (N - r) ≤ 2 * N →
        let badR := (allBoolLists N).filter fun W => decide (ones W = r ∧ cycComplexity W L_typ_star < N)
        badR.length * (2 * N) ≤ binCoeff N r ∧
        ∀ W ∈ allBoolLists N, ones W = r → W ∉ badR →
          ∀ L : Nat, L_typ_star ≤ L → ∀ (V : List Nat), (∀ t ∈ V, t < N) →
            ∀ t1 ∈ V, ∀ t2 ∈ V, t1 ≠ t2 → cyclicWindow W L t1 ≠ cyclicWindow W L t2) ∧
    ((let W1 := dStar 15 9 ++ [true, true, true, false, false, true] ++ dStar 15 9
      ¬ ((2 ^ 36 - 3 ^ 22) ∣ wordC W1) ∧ 11 ∣ (2 ^ 36 - 3 ^ 22) ∧ (∀ s : Nat, 11 ∣ wordC (rotL s W1)) ∧
      (0 ∈ Vlow W1 16 ∧ 5 ∈ Vlow W1 16 ∧ 0 ∈ Vwalk W1 2 ∧ 5 ∈ Vwalk W1 2 ∧
        cyclicWindow W1 8 0 = cyclicWindow W1 8 5 ∧ cycComplexity W1 8 < 36) ∧
      (21 ∈ Vlow W1 16 ∧ 26 ∈ Vlow W1 16 ∧ 21 ∈ Vwalk W1 2 ∧ 26 ∈ Vwalk W1 2 ∧
        cyclicWindow W1 27 21 = cyclicWindow W1 27 26 ∧ cycComplexity W1 27 < 36)) ∧
     (let W2 := (dStar 300 188).set 152 true
      ¬ ((2 ^ 300 - 3 ^ 189) ∣ wordC W2) ∧
      153 ∈ Vlow W2 16 ∧ 228 ∈ Vlow W2 16 ∧ 153 ∈ Vwalk W2 2 ∧ 228 ∈ Vwalk W2 2 ∧
      cyclicWindow W2 224 153 = cyclicWindow W2 224 228 ∧ cycComplexity W2 224 < 300) ∧
     (let W3 := phiFamilyA 1000 629 (eP7 371)
      ¬ ((2 ^ 1000 - 3 ^ 629) ∣ wordC W3) ∧
      187 ∈ Vlow W3 16 ∧ 470 ∈ Vlow W3 16 ∧ 187 ∈ Vwalk W3 2 ∧ 470 ∈ Vwalk W3 2 ∧
      cyclicWindow W3 22 187 = cyclicWindow W3 22 470 ∧
      cyclicWindow W3 199 187 = cyclicWindow W3 199 470 ∧
      cycComplexity W3 22 < 1000 ∧ cycComplexity W3 199 < 1000)) :=
  nogo36_low_valley_closure_of_nogo32

/-! ## Half II Stage 24: Unstructured Metric Balls (`Theorem T5` $r^{2/3}$, `Theorem T6` $\sqrt{r}$) & `No-Go #38` -/

/-- **77. Unconditional `r^{2/3}` Cyclic-Swap-Ball Exclusion Below `r < 623,217,985` or `N ≥ 2r` (`Theorem T5` Tier 1, `缩小 R`)** *(Stage 24 Track 24-A, Tier 1 — Unconditional, Novelty `(b)`)*

Unconditionally (zero `Log23IrrationalityMeasure`, zero Barina `< 2^68`), whenever
`2 * r ≤ N ∨ r < 623,217,985`, there exists no nontrivial positive-integer `T`-cycle
(`∀ j < N, 2 ≤ iterT j x0`) whose parity word lies in `InSwapNeighborhood k N r`
for any `k ≤ K_T5_T1 r` (`κ_{T5,T1}(623,217,984) = 563,922`).

- **Literature comparison**: Extends Stage 20 `main_theorem_T4_unconditional_below` (`O(√r)`
  Farey radius) to cubic `O(r^{2/3})` swap radius via `Theorem S4 + Lemma C + CDE`.
  Bypasses `No-Go #29`'s Size-Squeeze (`2^{k+2}`) via `Theorem S4 + Lemma C` without
  contradicting `No-Go #29`.
- **Caveats**: Tier 1 sub-regime (`2 * r ≤ N` or `r < 623,217,985`); belongs strictly to the
  non-generic metric-ball `缩小 R` line inside `No-Go #32`'s typical-word boundary
  (`δ_cyc = Θ(r^{3/2})`) and does NOT lift the Half-II generic pointwise freeze
  (`51D_HALF2_GENERIC_FREEZE.md`). -/
theorem main_theorem_T5_unconditional_below
    (k N r x0 : Nat) (hk : k ≤ K_T5_T1 r) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hnb : InSwapNeighborhood k N r (parityWord N x0))
    (hbelow : 2 * r ≤ N ∨ r < 623217985) : False :=
  theorem_T5_unconditional_below k N r x0 hk hr hrN hcyc hodd hmin hnb hbelow

/-- **78. Global `r^{2/3}` Cyclic-Swap-Ball Exclusion (`Theorem T5`, `缩小 R`)** *(Stage 24 Track 24-A, Tier 2 — Conditional on `Log23IrrationalityMeasure 14 458`, Novelty `(b)`)*

Under `Log23IrrationalityMeasure 14 458` (Rhin 1987), globally across all integers `1 ≤ r < N`
(covering both `gcd(N, r) = 1` and `gcd(N, r) > 1`, zero Barina `< 2^68`), there exists no
nontrivial positive-integer `T`-cycle (`∀ j < N, 2 ≤ iterT j x0`) whose parity word lies in
`InSwapNeighborhood k N r` for any `k ≤ K_T5 r` (`κ_{T5}(r) ≥ κ_{T4}(r)` and
`κ_{T5}(r) / r^{2/3} → 2^{-1/3}`).

- **Literature comparison**: Upgrades Stage 20 `main_theorem_T4_growing_neighborhood_exclusion`
  (`Θ(√r)`) to `Θ(r^{2/3})` swap-ball radius, shrinking `R` (`缩小 R`). Bypasses `No-Go #29`'s
  Size-Squeeze via `Theorem S4 + Lemma C` without contradicting `No-Go #29`.
- **Caveats**: Conditional on Rhin `Log23IrrationalityMeasure 14 458`; belongs strictly to the
  non-generic metric-ball `缩小 R` line inside `No-Go #32`'s typical-word boundary
  (`δ_cyc = Θ(r^{3/2})`) and does NOT lift the Half-II generic pointwise freeze
  (`51D_HALF2_GENERIC_FREEZE.md`). -/
theorem main_theorem_T5_r23_swap_exclusion
    (hlog : Log23IrrationalityMeasure 14 458)
    (k N r x0 : Nat) (hk : k ≤ K_T5 r) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hnb : InSwapNeighborhood k N r (parityWord N x0)) : False :=
  theorem_T5_r23_swap_exclusion hlog k N r x0 hk hr hrN hcyc hodd hmin hnb

/-- **79. Unconditional `√r` Hamming-Ball Exclusion Below `r < 623,217,985` or `N ≥ 2r` (`Theorem T6` Tier 1, `缩小 R`)** *(Stage 24 Track 24-B, Tier 1 — Unconditional, Novelty `(b)`)*

Unconditionally (zero `Log23IrrationalityMeasure`, zero Barina), whenever
`2 * r ≤ N ∨ r < 623,217,985`, no nontrivial positive-integer `T`-cycle (`1 ≤ r < N`,
`∀ j < N, 2 ≤ iterT j x0`) has `parityWord N x0` in `InHammingBall h N r` for any
`h ≤ H_T6_T1 r`.

- **Literature comparison**: Pure-`Init` `L^0` Hamming-ball analogue of Stage 24 `T5`, achieving
  growing Hamming radius `H_{T6,T1}(r) = Θ(√r)` around any cyclic shift of `dStar N r`
  (incomparable to `InSwapNeighborhood` by `Two-Ball Incomparability`).
- **Caveats**: Tier 1 sub-regime (`2 * r ≤ N` or `r < 623,217,985`); belongs strictly to the
  non-generic metric-ball `缩小 R` line inside `No-Go #32`'s typical-word boundary
  (`d_H = Θ(r)`) and does NOT lift the Half-II generic pointwise freeze
  (`51D_HALF2_GENERIC_FREEZE.md`). -/
theorem main_theorem_T6_hamming_unconditional_below
    (h N r x0 : Nat) (hh : h ≤ H_T6_T1 r) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hnb : InHammingBall h N r (parityWord N x0))
    (hbelow : 2 * r ≤ N ∨ r < 623217985) : False :=
  theorem_T6_hamming_unconditional_below h N r x0 hh hr hrN hcyc hodd hmin hnb hbelow

/-- **80. Global `√r` Hamming-Ball Exclusion (`Theorem T6`, `缩小 R`)** *(Stage 24 Track 24-B, Tier 2 — Conditional on `Log23IrrationalityMeasure 14 458`, Novelty `(b)`)*

Under `Log23IrrationalityMeasure 14 458` (Rhin 1987), globally across all integers `1 ≤ r < N`
(including `gcd(N, r) > 1`, zero `BarinaVerifiedUpTo`), no nontrivial positive-integer `T`-cycle
lies in `InHammingBall h N r (parityWord N x0)` for any `h ≤ H_T6 r` (`Θ(√r)` Hamming radius).

- **Literature comparison**: Complements `main_theorem_T5_r23_swap_exclusion` with an incomparable
  `L^0` Hamming-ball exclusion shrinking `R` (`缩小 R`) across arbitrary `N, r`.
- **Caveats**: Conditional on Rhin `Log23IrrationalityMeasure 14 458`; belongs strictly to the
  non-generic metric-ball `缩小 R` line inside `No-Go #32`'s typical-word boundary
  (`d_H = Θ(r)`) and does NOT lift the Half-II generic pointwise freeze
  (`51D_HALF2_GENERIC_FREEZE.md`). -/
theorem main_theorem_T6_hamming_ball_exclusion
    (hlog : Log23IrrationalityMeasure 14 458)
    (h N r x0 : Nat) (hh : h ≤ H_T6 r) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hnb : InHammingBall h N r (parityWord N x0)) : False :=
  theorem_T6_hamming_ball_exclusion hlog h N r x0 hh hr hrN hcyc hodd hmin hnb

/-- **81. `No-Go #38`: Metric-Ball Exponent Sharpness (`不缩小 R`)** *(Stage 24 Track 24-B, Tier 1 — Unconditional, Novelty `(c)`)*

Formalizes the sharp capability ceiling of CDE on unstructured metric balls (`No-Go #38`):
even an ideal Tier-5 CDE engine (`F = 1`, `B = N`) cannot improve the `O(r^{2/3})` cyclic-swap
exponent or `O(√r)` Hamming-ball exponent. For every `M ≥ 20`, `W_ext_swap M` lies in
`InSwapNeighborhood k N r` with `k^3 ≤ 10^12 * r^2`, and `W_ext_ham M` lies in
`InHammingBall h N r` with `h^2 ≤ 85^2 * r`, while both achieve full cyclic complexity `N` at
`L_cut` with `2^L_cut < r * 3^(deficitMinus W) ≤ N * r * 3^(deficitMinus W)`.

- **Literature comparison**: Sharpness counterpart to `main_theorem_T5_r23_swap_exclusion` (`T5`)
  and `main_theorem_T6_hamming_ball_exclusion` (`T6`), proving the `r^{2/3}` and `√r` exponents
  are optimal for CDE-based metric-ball arguments.
- **Caveats**: Negative obstruction theorem (`No-Go #38`, Tier 1); excludes no cycles on its own
  and does not shrink `R` (`不缩小 R`), consistent with `No-Go #32` and `51D_HALF2_GENERIC_FREEZE.md`. -/
theorem main_nogo38_cde_metric_ball_exponent_sharpness (M : Nat) (hM : 20 ≤ M) :
    (let w := Nat.max 2 (ceilLog2 (24 * M))
     let L_cut := Nat.max (20 * (w + 1)) (45 * 1 * M + 20)
     let W := W_ext_swap M
     ∃ t N r k : Nat, N = 5 * t ∧ r = 3 * t ∧ 3 ^ r < 2 ^ N ∧ N < 2 * r ∧
       k ^ 3 ≤ 10 ^ 12 * r ^ 2 ∧ InSwapNeighborhood k N r W ∧ cycComplexity W L_cut = N ∧
       ∀ L, cycComplexity W L < N →
         2 ^ (L + 1) ≤ 2 ^ L_cut ∧ 2 ^ L_cut < r * 3 ^ deficitMinus W ∧
         r * 3 ^ deficitMinus W ≤ N * r * 3 ^ deficitMinus W) ∧
    (let w := Nat.max 2 (ceilLog2 (16 * M ^ 2))
     let L_cut := Nat.max (20 * (w + 1)) (45 * M * M + 20)
     let W := W_ext_ham M
     ∃ t N r h : Nat, N = 5 * t ∧ r = 3 * t ∧ 3 ^ r < 2 ^ N ∧ N < 2 * r ∧
       h ^ 2 ≤ 85 ^ 2 * r ∧ InHammingBall h N r W ∧ cycComplexity W L_cut = N ∧
       ∀ L, cycComplexity W L < N →
         2 ^ (L + 1) ≤ 2 ^ L_cut ∧ 2 ^ L_cut < r * 3 ^ deficitMinus W ∧
         r * 3 ^ deficitMinus W ≤ N * r * 3 ^ deficitMinus W) :=
  nogo38_cde_metric_ball_exponent_sharpness M hM

/-! ## Stage 25: Unconditional Morphic / Cyclotomic / Prefix Obstructions (`#114`, `#115`) & Coprime `0.27 N` Peeling / Family `F_D` / `No-Go #39` (`#116`) -/

/-- **82. Unconditional `-2` Quadratic Reciprocity & Morphic-Christoffel Exclusions (`#114` Part A/B/E1, `缩小 R`)** *(Stage 25 Module `#114`, Tier 1 — Purely Constructive `[propext, Quot.sound]`, Novelty `(b)`)*

Unconditionally (zero Rhin, zero Barina, zero `Classical.choice`):
1. For every morphism `u, v` whose commutator norm `|Γ(u, v)| = 2^i * 3^j * (a^2 + 2b^2)` with
   `Nat.gcd a b = 1`, no nontrivial positive `T`-cycle has parity word equal to any cyclic shift
   of `(applyMorph u v (dStar n m))^q` (all coprime `1 ≤ m < n`, `q ≥ 1`).
2. Instantiates three infinite non-Sturmian morphism families (`fam1`, `fam2`, `fam3` for all `k ≥ 0`)
   plus non-smooth block-exchange morphisms `111/0` (`Γ = -19`) and `11111/0` (`Γ = -211`).
3. Constructs coprime critical-side words `fam1CoprimeWord k` (`N = 63k + 3`, `r = 39k + 2`,
   `gcd(N, r) = 1`, `3^r < 2^N ∧ N < 2r`) at linear Hamming distance `≥ 3k = Ω(N)` from every
   Christoffel rotation, all unconditionally excluded.

- **Caveats**: Non-generic structured morphic slice `缩小 R` (zero density in critical band); does
  not lift the Half-II generic pointwise freeze (`51D_HALF2_GENERIC_FREEZE.md`). -/
theorem main_uncond_qr2_morphic_christoffel_exclusions :
    (∀ (N x0 n m q s i j a b : Nat) (u v : List Bool),
      1 ≤ N → iterT N x0 = x0 → (∀ k < N, 2 ≤ iterT k x0) →
      1 ≤ m → m < n → Nat.gcd n m = 1 → 1 ≤ q → Nat.gcd a b = 1 →
      (UnconditionalCycleObstructions.commutatorGamma u v).natAbs = 2 ^ i * 3 ^ j * (a ^ 2 + 2 * b ^ 2) →
      UnconditionalCycleObstructions.parityWord N x0 ≠
        UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.repeatWord q
          (UnconditionalCycleObstructions.applyMorph u v (UnconditionalCycleObstructions.dStar n m)))) ∧
    (∀ (N x0 k n m q s : Nat),
      1 ≤ N → iterT N x0 = x0 → (∀ j < N, 2 ≤ iterT j x0) →
      1 ≤ m → m < n → Nat.gcd n m = 1 → 1 ≤ q →
      UnconditionalCycleObstructions.parityWord N x0 ≠
        UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.repeatWord q
          (UnconditionalCycleObstructions.applyMorph (UnconditionalCycleObstructions.fam1U k) (UnconditionalCycleObstructions.fam1V k) (UnconditionalCycleObstructions.dStar n m))) ∧
      UnconditionalCycleObstructions.parityWord N x0 ≠
        UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.repeatWord q
          (UnconditionalCycleObstructions.applyMorph (UnconditionalCycleObstructions.fam2U k) (UnconditionalCycleObstructions.fam2V k) (UnconditionalCycleObstructions.dStar n m))) ∧
      UnconditionalCycleObstructions.parityWord N x0 ≠
        UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.repeatWord q
          (UnconditionalCycleObstructions.applyMorph (UnconditionalCycleObstructions.fam3U k) (UnconditionalCycleObstructions.fam3V k) (UnconditionalCycleObstructions.dStar n m)))) ∧
    (∀ (N x0 n m q s : Nat),
      1 ≤ N → iterT N x0 = x0 → (∀ j < N, 2 ≤ iterT j x0) →
      1 ≤ m → m < n → Nat.gcd n m = 1 → 1 ≤ q →
      UnconditionalCycleObstructions.parityWord N x0 ≠
        UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.repeatWord q
          (UnconditionalCycleObstructions.applyMorph [true, true, true] [false] (UnconditionalCycleObstructions.dStar n m))) ∧
      UnconditionalCycleObstructions.parityWord N x0 ≠
        UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.repeatWord q
          (UnconditionalCycleObstructions.applyMorph [true, true, true, true, true] [false] (UnconditionalCycleObstructions.dStar n m)))) ∧
    (∀ k : Nat, 1 ≤ k →
      let W := UnconditionalCycleObstructions.fam1CoprimeWord k
      W.length = 63 * k + 3 ∧ UnconditionalCycleObstructions.ones W = 39 * k + 2 ∧
      Nat.gcd W.length (UnconditionalCycleObstructions.ones W) = 1 ∧
      3 ^ UnconditionalCycleObstructions.ones W < 2 ^ W.length ∧
      W.length < 2 * UnconditionalCycleObstructions.ones W ∧
      (∀ s : Nat, 3 * k ≤ UnconditionalCycleObstructions.hammingDist (UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.dStar W.length (UnconditionalCycleObstructions.ones W))) W) ∧
      (∀ (N x0 q s : Nat), 1 ≤ N → iterT N x0 = x0 → (∀ j < N, 2 ≤ iterT j x0) → 1 ≤ q →
        UnconditionalCycleObstructions.parityWord N x0 ≠ UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.repeatWord q W))) :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ hN hcyc hmin hm hmn hcop hq hcopab hgam =>
      UnconditionalCycleObstructions.morphic_christoffel_no_cycle_of_prim_a2_plus_2b2 hN hcyc hmin hm hmn hcop hq hcopab hgam,
   fun _ _ _ _ _ _ _ hN hcyc hmin hm hmn hcop hq =>
      ⟨UnconditionalCycleObstructions.no_cycle_morphic_fam1 hN hcyc hmin hm hmn hcop hq,
       UnconditionalCycleObstructions.no_cycle_morphic_fam2 hN hcyc hmin hm hmn hcop hq,
       UnconditionalCycleObstructions.no_cycle_morphic_fam3 hN hcyc hmin hm hmn hcop hq⟩,
   fun _ _ _ _ _ _ hN hcyc hmin hm hmn hcop hq =>
      ⟨UnconditionalCycleObstructions.no_cycle_morphic_111_0 hN hcyc hmin hm hmn hcop hq,
       UnconditionalCycleObstructions.no_cycle_morphic_11111_0 hN hcyc hmin hm hmn hcop hq⟩,
   fun _ hk => UnconditionalCycleObstructions.fam1_coprime_critical_linear_separation hk⟩

/-- **83. Unconditional `D ≥ 101` & Universal `core23 |Γ| ≤ 100` Morphic Exclusions (`#114` Part C, `缩小 R`)** *(Stage 25 Module `#114`, Tier 1 — Purely Constructive `[propext, Quot.sound]`, Novelty `(b)`)*

Combines classical Herschfeld–Pillai (`2^N - 3^r ≤ 100 → N ≤ 8`, tagged `(a)`) with finite-period
elimination `N ≤ 8` to prove `9 ≤ N ∧ 101 ≤ 2^N - 3^r` for every nontrivial positive `T`-cycle,
and deduces universal unconditional exclusion for every morphism `u, v` satisfying
`1 ≤ core23(|Γ(u, v)|) ≤ 100` (including `11/0`, `11/01`, `1/000`, `1111/0`).

- **Caveats**: Non-generic structured morphic slice `缩小 R`; zero Barina/Rhin/Baker hypotheses. -/
theorem main_uncond_denom_ge_101_and_core23_morphic_exclusions :
    (∀ (N x0 : Nat), 1 ≤ N → iterT N x0 = x0 → (∀ j < N, 2 ≤ iterT j x0) →
      9 ≤ N ∧ 101 ≤ 2 ^ N - 3 ^ oddCount N x0) ∧
    (∀ (N x0 n m q s : Nat) (u v : List Bool),
      1 ≤ N → iterT N x0 = x0 → (∀ j < N, 2 ≤ iterT j x0) →
      1 ≤ m → m < n → Nat.gcd n m = 1 → 1 ≤ q →
      1 ≤ UnconditionalCycleObstructions.core23 (UnconditionalCycleObstructions.commutatorGamma u v).natAbs →
      UnconditionalCycleObstructions.core23 (UnconditionalCycleObstructions.commutatorGamma u v).natAbs ≤ 100 →
      UnconditionalCycleObstructions.parityWord N x0 ≠
        UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.repeatWord q
          (UnconditionalCycleObstructions.applyMorph u v (UnconditionalCycleObstructions.dStar n m)))) ∧
    (∀ (N x0 n m q s i j K : Nat) (u v : List Bool),
      1 ≤ N → iterT N x0 = x0 → (∀ k < N, 2 ≤ iterT k x0) →
      1 ≤ m → m < n → Nat.gcd n m = 1 → 1 ≤ q →
      1 ≤ K → K ≤ 100 →
      (UnconditionalCycleObstructions.commutatorGamma u v).natAbs = 2 ^ i * 3 ^ j * K →
      UnconditionalCycleObstructions.parityWord N x0 ≠
        UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.repeatWord q
          (UnconditionalCycleObstructions.applyMorph u v (UnconditionalCycleObstructions.dStar n m)))) ∧
    (∀ (N x0 n m q s : Nat),
      1 ≤ N → iterT N x0 = x0 → (∀ j < N, 2 ≤ iterT j x0) →
      1 ≤ m → m < n → Nat.gcd n m = 1 → 1 ≤ q →
      UnconditionalCycleObstructions.parityWord N x0 ≠
        UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.repeatWord q
          (UnconditionalCycleObstructions.applyMorph [true, true] [false] (UnconditionalCycleObstructions.dStar n m))) ∧
      UnconditionalCycleObstructions.parityWord N x0 ≠
        UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.repeatWord q
          (UnconditionalCycleObstructions.applyMorph [true, true, true, true] [false] (UnconditionalCycleObstructions.dStar n m)))) :=
  ⟨fun _ _ hN hcyc hmin => UnconditionalCycleObstructions.nontrivial_cycle_denom_ge_101 hN hcyc hmin,
   fun _ _ _ _ _ _ _ _ hN hcyc hmin hm hmn hcop hq hpos hle =>
      UnconditionalCycleObstructions.morphic_christoffel_no_cycle_of_core23_le_100 hN hcyc hmin hm hmn hcop hq hpos hle,
   fun _ _ _ _ _ _ _ _ _ _ _ hN hcyc hmin hm hmn hcop hq hK1 hK100 hgam =>
      UnconditionalCycleObstructions.morphic_christoffel_no_cycle_of_23part_le_100 hN hcyc hmin hm hmn hcop hq hK1 hK100 hgam,
   fun _ _ _ _ _ _ hN hcyc hmin hm hmn hcop hq =>
      ⟨UnconditionalCycleObstructions.no_cycle_morphic_11_0 hN hcyc hmin hm hmn hcop hq,
       UnconditionalCycleObstructions.no_cycle_morphic_1111_0 hN hcyc hmin hm hmn hcop hq⟩⟩

/-- **84. Unconditional Positive-Entropy Cyclotomic Block-Perturbation Exclusions (`#114` Part D/E2, `缩小 R`)** *(Stage 25 Module `#114`, Tier 1 — Purely Constructive `[propext, Quot.sound]`, Novelty `(b)`)*

Unconditionally excludes:
1. All almost-periodic block perturbations `A^{g-1} B` (`g ≥ 3`, `|A| = |B|`, `ones A = ones B`, `A ≠ B`).
2. All half-period window perturbations `(X u Y)(X v Y)` (`g = 2`, `|u| = |v|`, `ones u = ones v`,
   `u ≠ v`, `2^(|u| - ones u) * 3^(ones u) ≤ 2^|A| + 3^(ones A)`).
3. The explicit duplicate-free exponential critical-band family `partDExpFamily t`
   (`N = 15t`, `r = 9t`, `2^(2t - 1) ≤ length`, zero Rhin/Baker/Barina).

- **Caveats**: Requires common factor `g ≥ 2` dividing `gcd(N, r)` (coprime `gcd(N, r) = 1`
  high-entropy positive-deficit exclusion is established separately in `#87`); zero density in
  critical band, respecting `51D_HALF2_GENERIC_FREEZE.md`. -/
theorem main_uncond_partD_positive_entropy_block_exclusions :
    (∀ (N x0 g s : Nat) (A B : List Bool),
      1 ≤ N → iterT N x0 = x0 → (∀ j < N, 2 ≤ iterT j x0) →
      3 ≤ g → A.length = B.length → UnconditionalCycleObstructions.ones A = UnconditionalCycleObstructions.ones B → A ≠ B →
      UnconditionalCycleObstructions.parityWord N x0 ≠
        UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.repeatWord (g - 1) A ++ B)) ∧
    (∀ (N x0 s : Nat) (X u v Y : List Bool),
      1 ≤ N → iterT N x0 = x0 → (∀ j < N, 2 ≤ iterT j x0) →
      u.length = v.length → UnconditionalCycleObstructions.ones u = UnconditionalCycleObstructions.ones v → u ≠ v →
      2 ^ (u.length - UnconditionalCycleObstructions.ones u) * 3 ^ UnconditionalCycleObstructions.ones u ≤
        2 ^ (X ++ u ++ Y).length + 3 ^ UnconditionalCycleObstructions.ones (X ++ u ++ Y) →
      UnconditionalCycleObstructions.parityWord N x0 ≠ UnconditionalCycleObstructions.rotL s ((X ++ u ++ Y) ++ (X ++ v ++ Y))) ∧
    (∀ t : Nat, 1 ≤ t →
      (UnconditionalCycleObstructions.partDExpFamily t).length = 2 ^ t * (2 ^ t - 1) ∧
      2 ^ (2 * t - 1) ≤ (UnconditionalCycleObstructions.partDExpFamily t).length ∧
      UnconditionalCycleObstructions.ListNodup (UnconditionalCycleObstructions.partDExpFamily t) ∧
      (∀ W ∈ UnconditionalCycleObstructions.partDExpFamily t,
        W.length = 15 * t ∧ UnconditionalCycleObstructions.ones W = 9 * t ∧
        3 ^ UnconditionalCycleObstructions.ones W < 2 ^ W.length ∧
        W.length < 2 * UnconditionalCycleObstructions.ones W ∧
        ∀ (N x0 s : Nat), 1 ≤ N → iterT N x0 = x0 → (∀ j < N, 2 ≤ iterT j x0) →
          UnconditionalCycleObstructions.parityWord N x0 ≠ UnconditionalCycleObstructions.rotL s W)) :=
  ⟨fun _ _ _ _ _ _ hN hcyc hmin hg hlen hones hne =>
      UnconditionalCycleObstructions.no_cycle_almost_periodic_g_ge_3 hN hcyc hmin hg hlen hones hne,
   fun _ _ _ _ _ _ _ hN hcyc hmin hlen hones hne hwin =>
      UnconditionalCycleObstructions.no_cycle_half_period_window_perturbation hN hcyc hmin hlen hones hne hwin,
   fun _ ht => UnconditionalCycleObstructions.partD_g3_exponential_excluded_family ht⟩

/-- **85. Unconditional Sharp Common-Prefix Peeling, `N ≥ 10`, & Gap `p ≤ N - 7` (`#115` G1.3/G1.4, `缩小 R`)** *(Stage 25 Module `#115`, Tier 1 — Purely Constructive `[propext, Quot.sound]`, Novelty `(b)`)*

Unconditionally (zero Rhin, zero Barina, zero `Classical.choice`):
1. Sharp peeling inequality: on any nontrivial positive `T`-cycle with `iterT s x0 ≠ iterT t x0`
   sharing a length-`p` prefix, letting `U = (rotL s W).drop p`, `1 ≤ ones U < N - p` and
   `D ≤ (2^(N - p - ones U) - 1) * (3^(ones U) - 2^(ones U)) < 3^(N - p)`.
2. Exact primitivity equivalence (`g13_without_primitivity_iff_no_nontrivial_cycle`): dropping
   primitivity/`iterT s x0 ≠ iterT t x0` is equivalent to the full no-nontrivial-cycle conjecture (`O1`).
3. Purely algebraic `10 ≤ N ∧ 101 ≤ D` for every nontrivial positive `T`-cycle.
4. Unconditional gap `p + 7 ≤ N` for every pair of distinct rotations of any primitive cycle.

- **Caveats**: Exact ceiling of common-prefix peeling is formalized in `No-Go #39` (`#89`); does not
  lift `51D_HALF2_GENERIC_FREEZE.md`. -/
theorem main_uncond_sharp_common_prefix_and_N10_gap7 :
    (∀ (N x0 s t p : Nat),
      1 ≤ N → iterT N x0 = x0 → (∀ j < N, 2 ≤ iterT j x0) →
      iterT s x0 ≠ iterT t x0 → p ≤ N →
      (∀ i < p, (UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.parityWord N x0)).getD i false =
                (UnconditionalCycleObstructions.rotL t (UnconditionalCycleObstructions.parityWord N x0)).getD i false) →
      let U := (UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.parityWord N x0)).drop p
      1 ≤ UnconditionalCycleObstructions.ones U ∧ UnconditionalCycleObstructions.ones U < N - p ∧
      2 ^ N - 3 ^ oddCount N x0 ≤ (2 ^ (N - p - UnconditionalCycleObstructions.ones U) - 1) * (3 ^ UnconditionalCycleObstructions.ones U - 2 ^ UnconditionalCycleObstructions.ones U) ∧
      2 ^ N - 3 ^ oddCount N x0 < 3 ^ (N - p) ∧
      2 ^ N - 3 ^ oddCount N x0 ≤ 6 ^ (N - p)) ∧
    ((∀ (N x0 s t p : Nat), 1 ≤ N → iterT N x0 = x0 → (∀ j < N, 2 ≤ iterT j x0) →
        s < N → t < N → s ≠ t → p ≤ N →
        (∀ i < p, (UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.parityWord N x0)).getD i false =
                  (UnconditionalCycleObstructions.rotL t (UnconditionalCycleObstructions.parityWord N x0)).getD i false) →
        2 ^ N - 3 ^ oddCount N x0 ≤ 6 ^ (N - p)) ↔
      (∀ (N x0 : Nat), ¬ (1 ≤ N ∧ iterT N x0 = x0 ∧ ∀ j < N, 2 ≤ iterT j x0))) ∧
    (∀ (N x0 : Nat), 1 ≤ N → iterT N x0 = x0 → (∀ j < N, 2 ≤ iterT j x0) →
      10 ≤ N ∧ 101 ≤ 2 ^ N - 3 ^ oddCount N x0) ∧
    (∀ (N x0 s t p : Nat),
      CyclePrefixObstructions.IsPrimitiveCycle N x0 →
      s < N → t < N → s ≠ t → p ≤ N →
      (∀ i < p, (UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.parityWord N x0)).getD i false =
                (UnconditionalCycleObstructions.rotL t (UnconditionalCycleObstructions.parityWord N x0)).getD i false) →
      p + 7 ≤ N) :=
  ⟨fun _ _ _ _ _ hN hcyc hmin hne hp hag =>
      CyclePrefixObstructions.cycle_no_long_common_prefix_of_ne hN hcyc hmin hne hp hag,
   CyclePrefixObstructions.g13_without_primitivity_iff_no_nontrivial_cycle,
   fun _ _ hN hcyc hmin => CyclePrefixObstructions.nontrivial_cycle_N_ge_10 hN hcyc hmin,
   fun _ _ _ _ _ hprim hs ht hst hp hag =>
      CyclePrefixObstructions.primitive_cycle_common_prefix_le_sub_7 hprim hs ht hst hp hag⟩

/-- **86. Sharp Linear Repeated-Factor Exclusions (`0.27 N` Balanced & `0.24 N` All-`1`, `#116` Part II, `缩小 R`)** *(Stage 25 Module `#116`, Tier 1 + Tier 2 `Log23IrrationalityMeasure 14 458`, Novelty `(b)`)*

Consumes `#115`'s sharp bound `D ≤ (2^(N - p - w) - 1)(3^w - 2^w)` with zero `x_min`, zero `hsim`,
zero `FullOrbitPeak`, and zero `deficitMinus` requirements:
- **Tier 1 (zero Rhin, zero Barina)**: excludes `2p ≥ N` on `17 ≤ N ≤ 681`; excludes balanced
  repeated factors (`27 * N ≤ 100 * p`, `w * N ≤ (N - p) * r`) for `N ≥ 62,500`, `r < 623,217,985`;
  and excludes all-`1` repeated factors (`24 * N ≤ 100 * p`) for `N ≥ 3,350`, `r < 623,217,985`.
- **Tier 2 (`Log23IrrationalityMeasure 14 458`)**: extends all three regimes globally to all `N`
  (`N ≥ 17`, `N ≥ 62,500`, `N ≥ 3,350`), strictly sharpening Module 68's `0.37 N` threshold.

- **Caveats**: Structured repeated-factor slice (`缩小 R`) bounded by `No-Go #39`'s `0.26 N` sharp
  overflow horizon (`#89`); does not lift `51D_HALF2_GENERIC_FREEZE.md`. -/
theorem main_sharp_linear_repeated_factor_exclusion :
    (∀ (N x0 s t p : Nat),
      iterT N x0 = x0 → (∀ j < N, 2 ≤ iterT j x0) → iterT s x0 ≠ iterT t x0 → p ≤ N →
      (∀ i < p, (UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.parityWord N x0)).getD i false =
                (UnconditionalCycleObstructions.rotL t (UnconditionalCycleObstructions.parityWord N x0)).getD i false) →
      ((17 ≤ N ∧ N ≤ 681 ∧ N ≤ 2 * p) ∨
       (oddCount N x0 < 623217985 ∧ 62500 ≤ N ∧ 27 * N ≤ 100 * p ∧
         UnconditionalCycleObstructions.ones ((UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.parityWord N x0)).drop p) * N ≤ (N - p) * oddCount N x0) ∨
       (oddCount N x0 < 623217985 ∧ 3350 ≤ N ∧ 24 * N ≤ 100 * p ∧
         UnconditionalCycleObstructions.ones ((UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.parityWord N x0)).take p) = p)) →
      False) ∧
    (Log23IrrationalityMeasure 14 458 →
      ∀ (N x0 s t p : Nat),
      iterT N x0 = x0 → (∀ j < N, 2 ≤ iterT j x0) → iterT s x0 ≠ iterT t x0 → p ≤ N →
      (∀ i < p, (UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.parityWord N x0)).getD i false =
                (UnconditionalCycleObstructions.rotL t (UnconditionalCycleObstructions.parityWord N x0)).getD i false) →
      ((17 ≤ N ∧ N ≤ 2 * p) ∨
       (62500 ≤ N ∧ 27 * N ≤ 100 * p ∧
         UnconditionalCycleObstructions.ones ((UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.parityWord N x0)).drop p) * N ≤ (N - p) * oddCount N x0) ∨
       (3350 ≤ N ∧ 24 * N ≤ 100 * p ∧
         UnconditionalCycleObstructions.ones ((UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.parityWord N x0)).take p) = p)) →
      False) :=
  ⟨fun _ _ _ _ _ hcyc hmin hne hp hag hcase => sharp_linear_repeated_factor_tier1 hcyc hmin hne hp hag hcase,
   fun hlog _ _ _ _ _ hcyc hmin hne hp hag hcase => sharp_linear_repeated_factor_exclusion hlog hcyc hmin hne hp hag hcase⟩

/-- **87. Coprime (`gcd = 1`) Linear-Deficit High-Entropy Family `F_D` Exclusion (`#116` Part III, `缩小 R`)** *(Stage 25 Module `#116`, Tier 1 + Tier 2 `Log23IrrationalityMeasure 14 458`, Novelty `(b)`)*

Constructs the explicit duplicate-free critical-band family `familyD t` (`N = 121t + 71`,
`r = 75t + 44`, `gcd(N, r) = 1`, `3^r < 2^N ∧ N < 2r`) of size `2^(18t)` (`≥ 2^(N/7)` for `t ≥ 15`,
exceeding `F_A(Y_16)`'s `1/16` rate) whose every word has linear deficit `deficitMinus W ≥ 22t` and
full cyclic complexity `cycComplexity W (31t + 40) = N`, forcing even ideal `F = 1` `Theorem CDE`
(`2^L > r * 3^(Δ^-)`) to fail for every `L` with `cycComplexity W L < N` (`t ≥ 15`), while every
word is excluded pointwise (`= 0`) for `t ≥ 28` in Tier 1 (`r < 623,217,985`, zero Rhin) and
globally in Tier 2 (`Log23IrrationalityMeasure 14 458`).

- **Caveats**: Non-generic structured positive-entropy slice (`缩小 R`, zero density in the critical
  band, subject to `No-Go #39`); does not lift `51D_HALF2_GENERIC_FREEZE.md`. -/
theorem main_coprime_linear_deficit_familyD_exclusion (t : Nat) (ht : 1 ≤ t) :
    let N := 121 * t + 71
    let r := 75 * t + 44
    UnconditionalCycleObstructions.ListNodup (familyD t) ∧
    (familyD t).length = 2 ^ (18 * t) ∧
    (15 ≤ t → 2 ^ (N / 7) ≤ (familyD t).length) ∧
    Nat.gcd N r = 1 ∧ 3 ^ r < 2 ^ N ∧ N < 2 * r ∧
    ∀ W ∈ familyD t,
      W.length = N ∧ ones W = r ∧ 22 * t ≤ deficitMinus W ∧ cycComplexity W (31 * t + 40) = N ∧
      (15 ≤ t → ∀ L, cycComplexity W L < N → 2 ^ L < r * 3 ^ deficitMinus W) ∧
      (28 ≤ t → ∀ (x0 s : Nat), iterT N x0 = x0 → (∀ j < N, 2 ≤ iterT j x0) →
        r < 623217985 → parityWord N x0 ≠ rotL s W) ∧
      (28 ≤ t → Log23IrrationalityMeasure 14 458 → ∀ (x0 s : Nat),
        iterT N x0 = x0 → (∀ j < N, 2 ≤ iterT j x0) → parityWord N x0 ≠ rotL s W) :=
  theorem_coprime_linear_deficit_familyD_exclusion t ht

/-- **88. Large-Block Morphisms & Iterated Morphism Chains (`#116` Part IV, `缩小 R`)** *(Stage 25 Module `#116`, Tier 1 + Tier 2 `Log23IrrationalityMeasure 14 458`, Novelty `(b)`)*

Extends `#114` Part B/C beyond `core23 ≤ 100` and `a^2 + 2b^2` norms:
1. Excludes every non-commuting morphism `u, v` (`u ++ v ≠ v ++ u`) with `2(|u| + |v|) ≤ |V| + 1`
   on `17 ≤ |V| ≤ 681` (Tier 1, zero Rhin) and globally for `17 ≤ |V|` under Rhin (Tier 2).
2. Proves arbitrary-depth iterated morphism chains `applyMorphChain chain` preserve rotation-pair
   commutator divisibility via `composeMorphChain`.
3. Instantiates two explicit 2-layer non-Sturmian chains: `chain2LayerTier1` (`|Γ| = 5832 = 2^3 * 3^6`,
   Tier 1 all coprime `(n, m)`) and `chain2LayerLargeBlock` (`|Γ| = 3^5 * 13621`, `13621 = 53 * 257 > 100`,
   escaping `#114` Part B & C, excluded for `4 ≤ n ≤ 61` in Tier 1 and all `n ≥ 4` in Tier 2).

- **Caveats**: Non-generic structured morphic slice `缩小 R`; does not lift `51D_HALF2_GENERIC_FREEZE.md`. -/
theorem main_large_block_and_iterated_morphism_exclusion :
    (∀ (N x0 n m q s : Nat) (u v : List Bool),
      1 ≤ N → iterT N x0 = x0 → (∀ j < N, 2 ≤ iterT j x0) →
      1 ≤ m → m < n → Nat.gcd n m = 1 → 1 ≤ q → u ++ v ≠ v ++ u →
      let V := UnconditionalCycleObstructions.applyMorph u v (UnconditionalCycleObstructions.dStar n m)
      17 ≤ V.length → V.length ≤ 681 → 2 * (u.length + v.length) ≤ V.length + 1 →
      UnconditionalCycleObstructions.parityWord N x0 ≠ UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.repeatWord q V)) ∧
    (Log23IrrationalityMeasure 14 458 →
      ∀ (N x0 n m q s : Nat) (u v : List Bool),
      1 ≤ N → iterT N x0 = x0 → (∀ j < N, 2 ≤ iterT j x0) →
      1 ≤ m → m < n → Nat.gcd n m = 1 → 1 ≤ q → u ++ v ≠ v ++ u →
      let V := UnconditionalCycleObstructions.applyMorph u v (UnconditionalCycleObstructions.dStar n m)
      17 ≤ V.length → 2 * (u.length + v.length) ≤ V.length + 1 →
      UnconditionalCycleObstructions.parityWord N x0 ≠ UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.repeatWord q V)) ∧
    (∀ (chain : List (List Bool × List Bool)) (N x0 n m : Nat),
      1 ≤ N → iterT N x0 = x0 → (∀ j < N, 2 ≤ iterT j x0) →
      1 ≤ m → m < n → Nat.gcd n m = 1 →
      UnconditionalCycleObstructions.parityWord N x0 = applyMorphChain chain (UnconditionalCycleObstructions.dStar n m) →
      ((2 ^ N - 3 ^ oddCount N x0 : Nat) : Int) ∣
        UnconditionalCycleObstructions.commutatorGamma (composeMorphChain chain).1 (composeMorphChain chain).2) ∧
    (∀ (N x0 n m q s : Nat),
      1 ≤ N → iterT N x0 = x0 → (∀ j < N, 2 ≤ iterT j x0) →
      1 ≤ m → m < n → Nat.gcd n m = 1 → 1 ≤ q →
      UnconditionalCycleObstructions.parityWord N x0 ≠
        UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.repeatWord q
          (applyMorphChain chain2LayerTier1 (UnconditionalCycleObstructions.dStar n m)))) ∧
    ((UnconditionalCycleObstructions.commutatorGamma
        (composeMorphChain chain2LayerLargeBlock).1 (composeMorphChain chain2LayerLargeBlock).2).natAbs = 3 ^ 5 * 13621 ∧
      13621 = 53 * 257 ∧ Nat.gcd 13621 6 = 1 ∧
      ∀ (N x0 n m q s : Nat),
        1 ≤ N → iterT N x0 = x0 → (∀ j < N, 2 ≤ iterT j x0) →
        1 ≤ m → m < n → Nat.gcd n m = 1 → 4 ≤ n → 1 ≤ q →
        (n ≤ 61 ∨ Log23IrrationalityMeasure 14 458) →
        UnconditionalCycleObstructions.parityWord N x0 ≠
          UnconditionalCycleObstructions.rotL s (UnconditionalCycleObstructions.repeatWord q
            (applyMorphChain chain2LayerLargeBlock (UnconditionalCycleObstructions.dStar n m)))) :=
  theorem_large_block_and_iterated_morphism_exclusion

/-- **89. `No-Go #39`: Common-Prefix Peeling Horizon (`不缩小 R`)** *(Stage 25 Modules `#115` + `#116` Part V, Tier 1 — Unconditional, Novelty `(c)`)*

Formalizes the sharp capability horizon of common-prefix / rotation-difference peeling (`No-Go #39`):
1. Exponential thinness of `criticalCommonPrefixWords` inside `CritBand(10t)` (`#115`).
2. Constructive Method Ceiling B (`t ≥ 21`): explicit words in `CritBand(10t)` outside `C(10t, 3t)`
   where `D < 3^(10t - p)` holds for every distinct-rotation prefix `p` (`#115`).
3. Sharp `0.26 N` overflow (`#116`): for all `N ≥ 263`, `100p ≤ 26N`, `62(N - p) ≤ 100w`, `w < N - p`
   (and exact `(50t, 13t, 23t)` for all `t ≥ 1`), even ideal `D = 2^N` is strictly exceeded by
   `(2^(N - p - w) - 1)(3^w - 2^w)`, capping `#115`'s sharp bound and `#86`'s `0.27 N` threshold.
4. `3n + d` and signed `3n + 1` (`x0 = -17`, `|D| = 139`, outside `C(11, 5)`) counterexample models (`#115`).
5. Linkage to `No-Go #32`: typical balanced words have zero collisions at scale `7 * ceilLog2 N`.

- **Caveats**: Negative obstruction theorem (`No-Go #39`, Tier 1); excludes no positive `3n + 1`
  cycles on its own (`不缩小 R`), reinforcing `No-Go #32` and `51D_HALF2_GENERIC_FREEZE.md`. -/
theorem main_nogo39_common_prefix_peeling_horizon :
    (∀ t : Nat, 1 ≤ t →
      (CyclePrefixObstructions.criticalCommonPrefixWords (10 * t) (3 * t)).length * 105 ^ t ≤
        50 * t ^ 2 * 64 ^ t * (CyclePrefixObstructions.criticalBandWords (10 * t)).length ∧
      (CyclePrefixObstructions.criticalCommonPrefixWords (10 * t) (6 * t)).length * 105 ^ t ≤
        50 * t ^ 2 * 8 ^ t * (CyclePrefixObstructions.criticalBandWords (10 * t)).length) ∧
    (∀ t : Nat, 21 ≤ t →
      ∃ W : List Bool, W ∈ CyclePrefixObstructions.criticalBandWords (10 * t) ∧
        W ∉ CyclePrefixObstructions.criticalCommonPrefixWords (10 * t) (3 * t) ∧
        ∀ s s' p : Nat, s < s' → s' < 10 * t →
          UnconditionalCycleObstructions.rotL s W ≠ UnconditionalCycleObstructions.rotL s' W → p ≤ 10 * t →
          (∀ i < p, (UnconditionalCycleObstructions.rotL s W).getD i false =
                    (UnconditionalCycleObstructions.rotL s' W).getD i false) →
          p < 3 * t ∧ 2 ^ (10 * t) - 3 ^ UnconditionalCycleObstructions.ones W < 3 ^ (10 * t - p)) ∧
    (∀ N p w : Nat, 263 ≤ N → 100 * p ≤ 26 * N → 62 * (N - p) ≤ 100 * w → w < N - p →
      2 ^ N < (2 ^ (N - p - w) - 1) * (3 ^ w - 2 ^ w)) ∧
    (∀ t : Nat, 1 ≤ t →
      2 ^ (50 * t) < (2 ^ (50 * t - 13 * t - 23 * t) - 1) * (3 ^ (23 * t) - 2 ^ (23 * t))) ∧
    (∀ W : List Bool, 1 ≤ UnconditionalCycleObstructions.ones W →
      3 ^ UnconditionalCycleObstructions.ones W < 2 ^ W.length →
      let D := 2 ^ W.length - 3 ^ UnconditionalCycleObstructions.ones W
      let g := Nat.gcd D (UnconditionalCycleObstructions.wordC W)
      let d := D / g
      let x0 := UnconditionalCycleObstructions.wordC W / g
      1 ≤ d ∧ d % 2 = 1 ∧ 1 ≤ x0 ∧ CyclePrefixObstructions.iterTd d W.length x0 = x0) ∧
    (CyclePrefixObstructions.iterTInt 11 (-17) = -17 ∧
      3 ^ UnconditionalCycleObstructions.ones CyclePrefixObstructions.W17 - 2 ^ CyclePrefixObstructions.W17.length = 139 ∧
      CyclePrefixObstructions.W17 ∉ CyclePrefixObstructions.commonPrefixWords 11 5) ∧
    (∀ N : Nat, 98 ≤ N →
      let L_typ_star := 7 * ceilLog2 N
      ∀ r : Nat, 1 ≤ r → r < N → 3 * Nat.max r (N - r) ≤ 2 * N →
        let badR := (allBoolLists N).filter fun W => decide (ones W = r ∧ cycComplexity W L_typ_star < N)
        badR.length * (2 * N) ≤ binCoeff N r ∧
        ∀ W ∈ allBoolLists N, ones W = r → W ∉ badR →
          ∀ L : Nat, L_typ_star ≤ L → ∀ t1 < N, ∀ t2 < N, t1 ≠ t2 →
            cyclicWindow W L t1 ≠ cyclicWindow W L t2) :=
  nogo39_common_prefix_peeling_horizon

/-- **90. Theorem `F_C` Unconditional Tier-1 Full-Critical-Entropy Family Exclusion (`#117`, `缩小 R`)** *(Stage 26 Module `#117`, Tier 1 — Unconditional, Novelty `(b)`)*

Unconditionally (zero `Log23IrrationalityMeasure`, zero Barina `< 2^68`), for all
`1 ≤ r < N` (`gcd(N, r) ≥ 1`), there exists NO nontrivial positive-integer `T`-cycle
(`∀ j < N, 2 ≤ iterT j x0`) whenever `2 * r ≤ N`, OR `r < 623,217,985`, `27,000 ≤ N`,
and `InFamilyC N r (parityWord N x0)`.

- **Mechanism**: Pure-`Nat`/`Int` sampling-without-replacement discrete martingale and
  Kolmogorov `L²` maximal inequality yield the corridor stay theorem (`≥ C(M, s) / 2`
  balanced block words inside deviation corridor `M * (natSqrt M + 2)`), concatenated
  across `K = natCbrt N` blocks with a shared prefix of length `L = 9 * K` between
  blocks `0` and `1` (`deficitMinus ≤ 4K + 10`, `cycComplexity < N`) and discharged
  via `Stage21ComplexityDeficit.theorem_CDE_unconditional_below`.
- **Caveats**: Strictly non-generic structured `缩小 R` slice inside `No-Go #32`;
  proportion inside `D_{N,r}` is `o(1)` (zero density) and does NOT lift
  `theory/51D_HALF2_GENERIC_FREEZE.md`. -/
theorem main_theorem_familyC_unconditional_below
    (N r x0 : Nat) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hprem : 2 * r ≤ N ∨ (r < 623217985 ∧ 27000 ≤ N ∧ InFamilyC N r (parityWord N x0))) :
    False :=
  theorem_familyC_unconditional_below N r x0 hr hrN hcyc hodd hmin hprem

/-- **91. Theorem `F_C` Global Full-Critical-Entropy Pointwise Exclusion & Stretched-Exponential Cardinality (`#117`, `缩小 R`)** *(Stage 26 Module `#117`, Tier 2 — `Log23IrrationalityMeasure 14 458`, Novelty `(b)`)*

Globally across all `N ≥ 27,000` and all `r` on the critical strip `3^r < 2^N ∧ N < 2 * r`
(which strictly contains the tight critical line `3^r < 2^N < 2 * 3^r`, zero Barina `< 2^68`),
under `Log23IrrationalityMeasure 14 458`:
1. There exists NO nontrivial positive-integer `T`-cycle (`gcd(N, r) ≥ 1`) with parity word in
   `InFamilyC N r`; AND
2. `InFamilyC N r` satisfies the exact pure-`Nat` stretched-exponential cardinality lower bound
   `binCoeff N r ≤ ((allBoolLists N).filter (inFamilyCBool N r)).length * 2 ^ ((natCbrt N + 1) * bitLen N + 11 * natCbrt N)`,
   reaching full critical topological entropy rate `H_2(log_3 2) ≈ 0.949956` and matching
   `No-Go #32` / `Theorem Ω.2c`'s `2^(-Theta(N^(1/3)))` `CDE` ceiling up to the `O(log N)`
   sub-exponential factor.

- **Caveats**: Conditional on Rhin (1987) `Log23IrrationalityMeasure 14 458` for
  `r ≥ 623,217,985` (Tier 1 unconditional below `623,217,985`). Proportion inside
  `D_{N,r}` remains `o(1)` (zero density), covering no typical balanced words and
  strictly honoring `theory/51D_HALF2_GENERIC_FREEZE.md`. Half I, Half II, and the
  Collatz conjecture remain unproven. -/
theorem main_theorem_familyC_full_critical_entropy_exclusion
    (hlog : Log23IrrationalityMeasure 14 458)
    (N r : Nat) (hN : 27000 ≤ N) (h3lt2 : 3 ^ r < 2 ^ N) (h2r : N < 2 * r) :
    (∀ x0 : Nat, iterT N x0 = x0 → oddCount N x0 = r → (∀ j < N, 2 ≤ iterT j x0) →
      ¬ InFamilyC N r (parityWord N x0)) ∧
    binCoeff N r ≤
      ((allBoolLists N).filter (inFamilyCBool N r)).length *
        2 ^ ((natCbrt N + 1) * bitLen N + 11 * natCbrt N) :=
  theorem_familyC_full_critical_entropy_exclusion hlog N r hN h3lt2 h2r

end MainResults

#print axioms MainResults.main_trajectory_identity
#print axioms MainResults.main_modular_symmetry_no_go
#print axioms MainResults.main_collatz_iff_f3_diff_mahler
#print axioms MainResults.main_tminus_has_nonconstant_f3_solution
#print axioms MainResults.main_collatz_iff_orthogonal_halves
#print axioms MainResults.main_half2_iff_no_nontrivial_waveSum_dvd
#print axioms MainResults.main_sublinear_pow22_surplus_shannon_exclusion
#print axioms MainResults.main_no_cycle_few_peaks_of_log23
#print axioms MainResults.main_iterT_cycle_ge_216P_expansiveBlockCount_ge_6
#print axioms MainResults.main_no_cycle_sublinear_peaks_ge_2pow931706_of_log23
#print axioms MainResults.main_no_mechanism1_validChain_of_log23
#print axioms MainResults.main_uniform_rational_glued_barrier_nogo4
#print axioms MainResults.main_residue_blindness_meta_barrier
#print axioms MainResults.main_exceptional_min_localized
#print axioms MainResults.main_transfer_barrier_minus_nogo6
#print axioms MainResults.main_sn_T_iff_collatz
#print axioms MainResults.main_nogo9_o1_3_integrality_separation
#print axioms MainResults.main_nogo10_open_targets_synthesis
#print axioms MainResults.main_nogo11a_no_arctic_full
#print axioms MainResults.main_nogo11b_no_1d_nat_full_T
#print axioms MainResults.main_nogo11c_no_position_periodic_b_weak
#print axioms MainResults.main_eDiv_empty_of_sparse_A_Y_B1_K5
#print axioms MainResults.main_certK6_16_25_valid
#print axioms MainResults.main_upward_macro_tree_B1_K6_16_25_lower_bound
#print axioms MainResults.main_eDiv_empty_of_sparse_A_Y_B1_K6_16_25
#print axioms MainResults.main_kl_nonneg_lambda_impossible_all_k
#print axioms MainResults.main_cw_integral_convergence_blocks_kl_bootstrap
#print axioms MainResults.main_nogo12a_crt_3scale_decoupling
#print axioms MainResults.main_nogo13_cannot_beat_beta
#print axioms MainResults.main_nogo14a_linear_rank_lower_bound
#print axioms MainResults.main_nogo15_box_lift_and_d0_chernoff
#print axioms MainResults.main_nogo16a_affine_closure_ceiling
#print axioms MainResults.main_nogo17b_divergent_and_repair_ii
#print axioms MainResults.main_nogo18_composite_u_modular_escape
#print axioms MainResults.main_nogo19_berg_meinardus_triple_maps
#print axioms MainResults.main_nogo20_schikhof_non_diff_16state
#print axioms MainResults.main_nogo21_minimax_scale_transfer
#print axioms MainResults.main_nogo22_sublinear_leakfree_witness
#print axioms MainResults.main_nogo23_smb_bitpack_separation
#print axioms MainResults.main_nogo24_wide_ratio_embeddings
#print axioms MainResults.main_nogo24_wf_collapse_and_floor_log2
#print axioms MainResults.main_nogo25_large_sieve_and_minimax_domination
#print axioms MainResults.main_nogo26_multiblock_elimination_and_3adic_lock
#print axioms MainResults.main_nogo26_constructive_lift_and_padic_lfl_defeat
#print axioms MainResults.main_nogo27_monoid_freeness_bs23_and_controls
#print axioms MainResults.main_nogo27_carry_nuclei_phi_bijection_and_cuntz_partition
#print axioms MainResults.main_nogo_meta_separation_lattice
#print axioms MainResults.main_unified_half1_meta_obstruction_W1_W6
#print axioms MainResults.main_christoffel_Cmin_max_unique
#print axioms MainResults.main_knight_unconditional_below
#print axioms MainResults.main_knight_no_nontrivial_high_cycle
#print axioms MainResults.main_prop2_1_universal_ge_2r_exclusion
#print axioms MainResults.main_theorem_T3_unconditional_below
#print axioms MainResults.main_theorem_T3_neighborhood_exclusion
#print axioms MainResults.main_nogo28_modular_jacobi_obstruction
#print axioms MainResults.main_nogo29_size_squeeze_rhin_breakdown
#print axioms MainResults.main_single_swap_rotation_obstruction
#print axioms MainResults.main_knight_no_nontrivial_high_cycle_unconditional
#print axioms MainResults.main_pirillo_single_swap_iff_primitive_christoffel
#print axioms MainResults.main_nogo31_k1_sigma_nonvanishing_and_divisibility_obstruction
#print axioms MainResults.main_theorem_T4_unconditional_below
#print axioms MainResults.main_theorem_T4_growing_neighborhood_exclusion
#print axioms MainResults.main_theorem_CDE_unconditional_below
#print axioms MainResults.main_theorem_CDE_exclusion
#print axioms MainResults.main_theorem_CDE_nonprimitive
#print axioms MainResults.main_theorem_familyA_P7_unconditional_below
#print axioms MainResults.main_theorem_familyA_P7_exclusion
#print axioms MainResults.main_theorem_familyA_Y16_unconditional_below
#print axioms MainResults.main_theorem_familyA_Y16_exclusion
#print axioms MainResults.main_theorem_familyB_cde_unconditional_below
#print axioms MainResults.main_theorem_familyB_cde_exclusion
#print axioms MainResults.main_nogo32_cde_capability_ceiling_and_typical_obstruction
#print axioms MainResults.main_G1_v2_conditional_and_bounded_density
#print axioms MainResults.main_G1_v2_rhin_all_N_ge_17
#print axioms MainResults.main_nogo34_multirot_and_cyclotomic_obstruction
#print axioms MainResults.main_nogo36_low_valley_closure_of_nogo32
#print axioms MainResults.main_theorem_T5_unconditional_below
#print axioms MainResults.main_theorem_T5_r23_swap_exclusion
#print axioms MainResults.main_theorem_T6_hamming_unconditional_below
#print axioms MainResults.main_theorem_T6_hamming_ball_exclusion
#print axioms MainResults.main_nogo38_cde_metric_ball_exponent_sharpness
#print axioms MainResults.main_uncond_qr2_morphic_christoffel_exclusions
#print axioms MainResults.main_uncond_denom_ge_101_and_core23_morphic_exclusions
#print axioms MainResults.main_uncond_partD_positive_entropy_block_exclusions
#print axioms MainResults.main_uncond_sharp_common_prefix_and_N10_gap7
#print axioms MainResults.main_sharp_linear_repeated_factor_exclusion
#print axioms MainResults.main_coprime_linear_deficit_familyD_exclusion
#print axioms MainResults.main_large_block_and_iterated_morphism_exclusion
#print axioms MainResults.main_nogo39_common_prefix_peeling_horizon
#print axioms MainResults.main_theorem_familyC_unconditional_below
#print axioms MainResults.main_theorem_familyC_full_critical_entropy_exclusion
