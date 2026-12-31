import CollatzResearch.Core
import CollatzResearch.Bernstein
import CollatzResearch.HalfDecomposition
import CollatzResearch.Half1Reduction
import CollatzResearch.CarryConservationAndHalf1Flow
import CollatzResearch.WaveCocycleLTE
import CollatzResearch.ExceptionalSetStructure

/-!
# Stage 16 Division 4: Admitted Track A–F `No-Go #12a`–`#17b` Formalizations (`Stage16TrackResults.lean`)

Pure-`Init` Lean `v4.14.0` formalization (zero external libraries, zero placeholders,
zero custom assumptions, purely kernel-verified proofs without meta or native-code escapes).
Every theorem formalizes an approved `No-Go` obstruction
from `theory/44RT_ADMISSION_VERDICT.md` (`ADMITTED_FOR_LEAN.lean_mechanisms`).

## Contents
1. **`No-Go #12a`** (`44A` Thm A3 + A4/A5 algebraic core):
   Base-`3/2` exact representation (`2^L * n = ∑ d_i 3^i 2^{L-1-i}`), 4-state `div2_rtl` transducer,
   CRT 3-scale decoupling (general `2^K * 3^m` + concrete witnesses `7962619`, `3592187`, `198558299`),
   `3n-1` odd rule, base-`5/2` core, and rational cycle identities (`1/5`, `5/7`, `1/13`).
2. **`No-Go #13`** (`44B2` Thm B2.2 discrete core):
   Exact `Nat` cleared-power barrier showing `x / f^c` (`c ≤ 1`) cannot beat `(x / f)^β`
   (`0 < β < 1`), `3n-1` Syracuse `3`-adic mirror symmetry (`Z_m^- ≡ -Z_m^+ (mod 3^m)` and `Int` negation),
   and rational cycle lower-bound witnesses (`19/5`, `211/13`).
3. **`No-Go #14a`** (`44C` Thm C1):
   `110`-tower `m_j^{(L)} = 9^j * 8^{L-j} - 5`: `T^3(m_j) = m_{j+1} ≤ (3 m_j + 1)/2`,
   `Nat.gcd m_j m_{j+1} = 1`, `8^d m_{j+d} - 9^d m_j = 5 * (9^d - 8^d)`, and full pure-`Nat`
   LTE + Legendre prime-support bound `(8^L - 5)^{6(L - r)} < (9^6 * 7)^{r * L}` (`9L ≤ 20r + 3`).
4. **`No-Go #15`** (`44D` Thm D2(2) + D0):
   `2^k`-periodic CRT lift indistinguishability (`r_2 + 2^{2k} * M` stays `> n` for `1 ≤ t ≤ k`
   across arbitrary `mod 3^m` residues) and `D0` exact integer-power Chernoff brackets
   (`3^{63092} < 2^{100000} < 3^{63093}` and `271014^{100000} < 2^{94998} * 100000^{36908} * 171014^{63092}`)
   via fast dyadic `Nat` power enclosures (`64`-bit `decide`).
   (`44D` Thm D1 `L_{k,m}` and the `1.31e34` typo are strictly excluded.)
5. **`No-Go #16a`** (`44E` Thm E.1):
   For `Y ≥ 120, x ≥ 3*Y`: exit-channel antichain `exitAntichain Y` (`24 * |B_Y| ≥ Y`),
   `T(b) ≥ (3*Y+1)/2` & `T^2(b) < Y`, pairwise disjointness of `S_syn(b, Y, x)`, upward affine
   closure `S^*` containing local `eUpBranchBudget` (`43^{11} |S^*|^{49} ≥ (B_eff + 1)^{11}`),
   forward `T`-closure on `S^* \ {b^*}`, and `|S^*| * Y ≤ 24 * x`.
6. **`No-Go #17b`** (`44F` Thm F2.1 — REPAIRED ONLY):
   `TPert P` agrees with `T` on `[1, P-2]`, agrees with `T` on all `n % 4 = 1` (hence all
   upward-tree nodes at depth `≥ 1`), possesses a strictly increasing divergent orbit from `P - 1`,
   and satisfies Repair (i) (`P = 2 * M`, 1-step `mod M`) and Repair (ii) (`P = 2^{a + K_0} * 3^b`,
   pointwise `k`-step `mod (2^a * 3^b)` agreement for all `n ≥ 1` and `1 ≤ k ≤ K_0`).
-/

namespace CollatzResearch

/-! ## Shared Pure-`Init` Arithmetic & CRT Helpers -/

private theorem tr_pow3_odd (s : Nat) : 3 ^ s % 2 = 1 := by
  induction s with
  | zero => decide
  | succ s ih => rw [Nat.pow_succ]; omega

private theorem tr_pow2_not_dvd3 (k : Nat) : 2 ^ k % 3 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

private theorem tr_pow_lt_pow_left {a b q : Nat} (hab : a < b) (hq : 1 ≤ q) : a ^ q < b ^ q := by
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

private theorem tr_dvd_sub_of_mod_eq {a b M : Nat} (hM : 0 < M) (ha : a ≤ b)
    (hmod : a % M = b % M) : M ∣ b - a := by
  have ha_eq : a = M * (a / M) + a % M := by
    simpa [Nat.mul_comm] using (Nat.div_add_mod a M).symm
  have hb_eq : b = M * (b / M) + b % M := by
    simpa [Nat.mul_comm] using (Nat.div_add_mod b M).symm
  have hdiv_le : a / M ≤ b / M := by
    have hmul_le : M * (a / M) ≤ M * (b / M) := by omega
    exact Nat.le_of_mul_le_mul_left hmul_le hM
  refine ⟨b / M - a / M, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

private theorem tr_pow3_dvd_of_dvd_mul_coprime3 {q : Nat} (hq : q % 3 ≠ 0) :
    ∀ (v y : Nat), 3 ^ v ∣ y * q → 3 ^ v ∣ y := by
  intro v
  induction v with
  | zero => intro y _; exact Nat.one_dvd y
  | succ v ih =>
    intro y h
    have hy3 : y % 3 = 0 := by
      rcases h with ⟨k, hk⟩
      have h0 : (y * q) % 3 = 0 := by
        rw [hk, Nat.pow_succ]
        have : 3 ^ v * 3 * k = 3 * (3 ^ v * k) := by ac_rfl
        rw [this]; omega
      have hmod : (y * q) % 3 = ((y % 3) * (q % 3)) % 3 := Nat.mul_mod y q 3
      have hqc : q % 3 = 1 ∨ q % 3 = 2 := by omega
      rcases hqc with h1 | h2
      · rw [h1] at hmod; omega
      · rw [h2] at hmod; omega
    have hy_eq : y = 3 * (y / 3) := by omega
    have hnext : 3 ^ v ∣ (y / 3) * q := by
      rcases h with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [hy_eq, Nat.pow_succ] at hk
      have hL : 3 * (y / 3) * q = 3 * ((y / 3) * q) := by ac_rfl
      have hR : 3 ^ v * 3 * k = 3 * (3 ^ v * k) := by ac_rfl
      rw [hL, hR] at hk
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hk
    rcases ih (y / 3) hnext with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [hy_eq, ht, Nat.pow_succ]; ac_rfl

private theorem tr_pigeonhole_nat (M : Nat) :
    ∀ f : Nat → Nat, (∀ i, i ≤ M → f i < M) →
      ∃ i j, i < j ∧ j ≤ M ∧ f i = f j := by
  induction M with
  | zero =>
    intro f hf
    have := hf 0 (Nat.le_refl 0)
    omega
  | succ M ih =>
    intro f hf
    by_cases hhit : ∃ a, a ≤ M + 1 ∧ f a = M
    · rcases hhit with ⟨a, ha_le, hfa⟩
      by_cases hhit2 : ∃ b, b ≤ M + 1 ∧ b ≠ a ∧ f b = M
      · rcases hhit2 with ⟨b, hb_le, hne, hfb⟩
        by_cases hlt : a < b
        · exact ⟨a, b, hlt, hb_le, by rw [hfa, hfb]⟩
        · exact ⟨b, a, by omega, ha_le, by rw [hfb, hfa]⟩
      · let g : Nat → Nat := fun i => if i < a then f i else f (i + 1)
        have hg : ∀ i, i ≤ M → g i < M := by
          intro i hi
          simp only [g]
          by_cases hia : i < a
          · simp only [hia, ite_true]
            have hlt := hf i (by omega)
            have hne : f i ≠ M := fun heq => hhit2 ⟨i, by omega, by omega, heq⟩
            omega
          · simp only [hia, ite_false]
            have hlt := hf (i + 1) (by omega)
            have hne : f (i + 1) ≠ M := fun heq => hhit2 ⟨i + 1, by omega, by omega, heq⟩
            omega
        obtain ⟨i, j, hij, _, hgeq⟩ := ih g hg
        let pi := if i < a then i else i + 1
        let pj := if j < a then j else j + 1
        refine ⟨pi, pj, ?_, ?_, ?_⟩
        · simp only [pi, pj]; split <;> split <;> omega
        · simp only [pj]; split <;> omega
        · simp only [pi, pj]
          by_cases hia : i < a <;> by_cases hja : j < a <;>
            simp [g, hia, hja] at hgeq ⊢ <;> exact hgeq
    · have hf' : ∀ i, i ≤ M → f i < M := by
        intro i hi
        have hlt := hf i (by omega)
        have hne : f i ≠ M := fun heq => hhit ⟨i, by omega, heq⟩
        omega
      obtain ⟨i, j, hij, _, heq⟩ := ih f hf'
      exact ⟨i, j, hij, by omega, heq⟩

private theorem tr_pigeonhole_inj_surj (M : Nat) (hM : 1 ≤ M) (g : Nat → Nat)
    (hbound : ∀ j, j < M → g j < M)
    (hinj : ∀ i j, i < M → j < M → g i = g j → i = j) :
    ∀ y, y < M → ∃ j, j < M ∧ g j = y := by
  intro y hy
  apply Classical.byContradiction
  intro hmiss
  have hne : ∀ j, j < M → g j ≠ y := fun j hj heq => hmiss ⟨j, hj, heq⟩
  cases M with
  | zero => omega
  | succ M' =>
    cases M' with
    | zero =>
      have hg0 := hbound 0 (by omega)
      have hne0 := hne 0 (by omega)
      omega
    | succ M'' =>
      let h : Nat → Nat := fun j => if g j < y then g j else g j - 1
      have hh : ∀ j, j ≤ M'' + 1 → h j < M'' + 1 := by
        intro j hj
        have hlt := hbound j (by omega)
        have hneq := hne j (by omega)
        dsimp only [h]
        split <;> omega
      obtain ⟨i, j, hij, _, heq⟩ := tr_pigeonhole_nat (M'' + 1) h hh
      have hgi_ne : g i ≠ y := hne i (by omega)
      have hgj_ne : g j ≠ y := hne j (by omega)
      have hgeq : g i = g j := by
        dsimp only [h] at heq
        by_cases hi_lt : g i < y <;> by_cases hj_lt : g j < y
        · simp [hi_lt, hj_lt] at heq; exact heq
        · simp [hi_lt, hj_lt] at heq; omega
        · simp [hi_lt, hj_lt] at heq; omega
        · simp [hi_lt, hj_lt] at heq; omega
      have hij_eq := hinj i j (by omega) (by omega) hgeq
      omega

private theorem tr_crt_pow2_pow3_solve (k m target : Nat) :
    ∃ x : Nat, x < 3 ^ m ∧ (2 ^ k * x) % 3 ^ m = target % 3 ^ m := by
  have h3pos : 0 < 3 ^ m := Nat.pow_pos (by decide)
  refine tr_pigeonhole_inj_surj (3 ^ m) h3pos (fun x => (2 ^ k * x) % 3 ^ m)
    (fun j _ => Nat.mod_lt _ h3pos) ?_ (target % 3 ^ m) (Nat.mod_lt _ h3pos)
  intro i j hi hj heq
  suffices hle : ∀ a b, a < 3 ^ m → b < 3 ^ m → a ≤ b →
      (2 ^ k * a) % 3 ^ m = (2 ^ k * b) % 3 ^ m → a = b by
    by_cases hab : i ≤ j
    · exact hle i j hi hj hab heq
    · exact (hle j i hj hi (by omega) heq.symm).symm
  intro a b _ hb hab hmod
  have hdvd : 3 ^ m ∣ 2 ^ k * (b - a) := by
    have hmul : 2 ^ k * a ≤ 2 ^ k * b := Nat.mul_le_mul_left _ hab
    have hd := tr_dvd_sub_of_mod_eq h3pos hmul hmod
    rw [← Nat.mul_sub_left_distrib] at hd
    exact hd
  rw [Nat.mul_comm] at hdvd
  have hdvd_ba := tr_pow3_dvd_of_dvd_mul_coprime3 (tr_pow2_not_dvd3 k) m (b - a) hdvd
  rcases hdvd_ba with ⟨q, hq⟩
  cases q with
  | zero => omega
  | succ q' =>
    have hge : 3 ^ m ≤ 3 ^ m * (q' + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega

private theorem tr_iterT_add (a b n : Nat) : iterT (a + b) n = iterT b (iterT a n) := by
  induction a generalizing n with
  | zero => simp [iterT]
  | succ a ih => rw [Nat.succ_add, iterT, iterT, ih]

private theorem tr_list_nodup_map_on {xs : List Nat} {f : Nat → Nat} {P : Nat → Prop}
    (hnd : xs.Nodup) (hP : ∀ x ∈ xs, P x)
    (hinj : ∀ x y, P x → P y → f x = f y → x = y) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    rw [List.Nodup, List.pairwise_cons] at hnd
    rw [List.map_cons, List.Nodup, List.pairwise_cons]
    refine ⟨?_, ih hnd.2 (fun x hx => hP x (List.mem_cons_of_mem a hx))⟩
    intro b hb heq
    rw [List.mem_map] at hb
    rcases hb with ⟨y, hy_mem, rfl⟩
    have haP : P a := hP a (List.mem_cons_self _ _)
    have hyP : P y := hP y (List.mem_cons_of_mem a hy_mem)
    have hay : a = y := hinj a y haP hyP heq
    subst hay
    exact hnd.1 a hy_mem rfl

private theorem tr_div_pos {a b : Nat} (ha : b ≤ a) (hb : 0 < b) : 1 ≤ a / b := by
  by_cases h0 : a / b = 0
  · exfalso
    have h1 := Nat.div_add_mod a b
    have h2 := Nat.mod_lt a hb
    rw [h0, Nat.mul_zero, Nat.zero_add] at h1
    omega
  · exact Nat.pos_of_ne_zero h0

private theorem tr_le_of_mul_le_mul_right {a b c : Nat} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exfalso
    have hlt : b + 1 ≤ a := by omega
    have hmul : (b + 1) * c ≤ a * c := Nat.mul_le_mul_right c hlt
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

private theorem tr_one_lt_pow {a n : Nat} (ha : 2 ≤ a) (hn : 1 ≤ n) : 1 < a ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simpa using ha
    · have hk1 : 1 ≤ k := by omega
      have h1 := ih hk1
      rw [Nat.pow_succ]
      have h2 : 2 * 2 ≤ a ^ k * a := Nat.mul_le_mul (by omega) ha
      omega

private def tr_listMemB : List Nat → Nat → Bool
  | [], _ => false
  | x :: xs, y => (x == y) || tr_listMemB xs y

private theorem tr_listMemB_iff (xs : List Nat) (y : Nat) :
    tr_listMemB xs y = true ↔ y ∈ xs := by
  induction xs with
  | nil => simp [tr_listMemB]
  | cons x xs ih =>
    simp only [tr_listMemB, Bool.or_eq_true, beq_iff_eq, List.mem_cons, ih]
    exact ⟨fun h => h.elim (fun hxy => Or.inl hxy.symm) Or.inr,
           fun h => h.elim (fun hyx => Or.inl hyx.symm) Or.inr⟩

private theorem tr_nodup_filter {α : Type} (p : α → Bool) :
    ∀ xs : List α, xs.Nodup → (xs.filter p).Nodup := by
  intro xs hnd
  induction xs with
  | nil => simp [List.Nodup]
  | cons x xs ih =>
    rw [List.Nodup, List.pairwise_cons] at hnd
    have hih := ih hnd.2
    simp only [List.filter_cons]
    cases hpx : p x
    · simp [hih]
    · simp only [↓reduceIte, List.Nodup, List.pairwise_cons]
      refine ⟨fun y hy heq => ?_, hih⟩
      rw [List.mem_filter] at hy
      exact hnd.1 y hy.1 heq

private theorem tr_length_filter_le {α : Type} (p : α → Bool) :
    ∀ xs : List α, (xs.filter p).length ≤ xs.length := by
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases p x <;> simp <;> omega

private theorem tr_nodup_sublist_len_le :
    ∀ as bs : List Nat, as.Nodup → (∀ z ∈ as, z ∈ bs) → as.length ≤ bs.length := by
  intro as
  induction as with
  | nil => intro _ _ _; simp
  | cons a rest iha =>
    intro bs hnd_a hsub_a
    rw [List.Nodup, List.pairwise_cons] at hnd_a
    have ha_bs : a ∈ bs := hsub_a a (List.mem_cons_self _ _)
    have hmem_erase : ∀ z ∈ rest, z ∈ bs.erase a := fun z hz =>
      (List.mem_erase_of_ne (fun heq => hnd_a.1 z hz heq.symm)).mpr
        (hsub_a z (List.mem_cons_of_mem _ hz))
    have hlen_erase : (bs.erase a).length = bs.length - 1 := List.length_erase_of_mem ha_bs
    have hbs_pos : 0 < bs.length := List.length_pos_of_mem ha_bs
    have hrec := iha (bs.erase a) hnd_a.2 hmem_erase
    simp only [List.length_cons]
    omega

private theorem tr_flatMap_append {α β : Type} (f : α → List β) :
    ∀ xs ys : List α, (xs ++ ys).flatMap f = xs.flatMap f ++ ys.flatMap f := by
  intro xs ys
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x ++ (xs ++ ys).flatMap f = (f x ++ xs.flatMap f) ++ ys.flatMap f
    rw [ih, List.append_assoc]

private theorem tr_list_nodup_append {xs ys : List Nat}
    (hxs : xs.Nodup) (hys : ys.Nodup) (hdisj : ∀ x ∈ xs, x ∉ ys) :
    (xs ++ ys).Nodup := by
  induction xs with
  | nil => simpa using hys
  | cons a rest ih =>
    rw [List.Nodup, List.pairwise_cons] at hxs
    rw [List.cons_append, List.Nodup, List.pairwise_cons]
    refine ⟨?_, ih hxs.2 (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩
    intro b hb
    rw [List.mem_append] at hb
    rcases hb with hb_rest | hb_ys
    · exact hxs.1 b hb_rest
    · intro heq
      subst heq
      exact hdisj a (List.mem_cons_self _ _) hb_ys

/-! ## Section 1: `No-Go #12a` (`44A` Thm A3 + A4/A5 Algebraic Core) -/

/-- Single step of base-`3/2` division `N ↦ ⌊2N / 3⌋`. -/
def base32StepN (n : Nat) : Nat :=
  (2 * n) / 3

/-- Iterated base-`3/2` quotient `N_s(n)`. -/
def iterBase32Step : Nat → Nat → Nat
  | 0, n => n
  | s + 1, n => iterBase32Step s (base32StepN n)

/-- Fuel-indexed base-`3/2` digits in LSD-first order `[d_0, ..., d_{L-1}]` (`d_i = (2 N_i) % 3`). -/
def base32DigitsAux : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, n =>
    if n = 0 then []
    else (2 * n) % 3 :: base32DigitsAux fuel ((2 * n) / 3)

/-- Canonical base-`3/2` digits in LSD-first order `[d_0, ..., d_{L-1}]` (`d_i = (2 N_i) % 3`). -/
def base32Digits (n : Nat) : List Nat :=
  base32DigitsAux n n

private theorem base32DigitsAux_indep :
    ∀ fuel₁ fuel₂ n : Nat, n ≤ fuel₁ → n ≤ fuel₂ →
      base32DigitsAux fuel₁ n = base32DigitsAux fuel₂ n := by
  intro fuel₁
  induction fuel₁ with
  | zero =>
    intro fuel₂ n hn1 _
    have hn0 : n = 0 := by omega
    subst hn0
    cases fuel₂ <;> simp [base32DigitsAux]
  | succ k₁ ih =>
    intro fuel₂ n hn1 hn2
    by_cases hn0 : n = 0
    · subst hn0
      cases fuel₂ <;> simp [base32DigitsAux]
    · cases fuel₂ with
      | zero => omega
      | succ k₂ =>
        simp only [base32DigitsAux, hn0, ↓reduceIte]
        congr 1
        exact ih k₂ ((2 * n) / 3) (by omega) (by omega)

private theorem base32Digits_zero : base32Digits 0 = [] := rfl

private theorem base32Digits_pos {n : Nat} (hn : n ≠ 0) :
    base32Digits n = (2 * n) % 3 :: base32Digits ((2 * n) / 3) := by
  have hk : n = (n - 1) + 1 := by omega
  have hle : (2 * n) / 3 ≤ n - 1 := by omega
  have hstep : base32DigitsAux ((n - 1) + 1) n =
      (2 * n) % 3 :: base32DigitsAux (n - 1) ((2 * n) / 3) := by
    simp [base32DigitsAux, hn]
  have hind : base32DigitsAux (n - 1) ((2 * n) / 3) =
      base32DigitsAux ((2 * n) / 3) ((2 * n) / 3) :=
    base32DigitsAux_indep (n - 1) ((2 * n) / 3) ((2 * n) / 3) hle (Nat.le_refl _)
  calc
    base32Digits n = base32DigitsAux n n := rfl
    _ = base32DigitsAux ((n - 1) + 1) n := by conv => lhs; arg 1; rw [hk]
    _ = (2 * n) % 3 :: base32DigitsAux (n - 1) ((2 * n) / 3) := hstep
    _ = (2 * n) % 3 :: base32DigitsAux ((2 * n) / 3) ((2 * n) / 3) := by rw [hind]
    _ = (2 * n) % 3 :: base32Digits ((2 * n) / 3) := rfl

/-- Exact weighted sum `∑_{i=0}^{L-1} d_i * 3^i * 2^{L-1-i}` for LSD-first digits. -/
def base32WeightedSum : List Nat → Nat
  | [] => 0
  | d :: rest => d * 2 ^ rest.length + 3 * base32WeightedSum rest

theorem nogo12a_base32Digits_lt_three (n : Nat) :
    ∀ d ∈ base32Digits n, d < 3 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; simp [base32Digits_zero]
    · rw [base32Digits_pos h0]
      simp only [List.mem_cons]
      intro d hd
      rcases hd with rfl | hmem
      · exact Nat.mod_lt (2 * n) (by decide)
      · exact ih ((2 * n) / 3) (by omega) d hmem

/-- **Base-`3/2` Exact Representation (`44A` Thm A1 / A3)**:
    For all `n : Nat`, `2^L * n = ∑_{i=0}^{L-1} d_i * 3^i * 2^{L-1-i}`. -/
theorem nogo12a_base32_exact_identity (n : Nat) :
    2 ^ (base32Digits n).length * n = base32WeightedSum (base32Digits n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; simp [base32Digits_zero, base32WeightedSum]
    · rw [base32Digits_pos h0]
      simp only [List.length_cons, base32WeightedSum]
      have hih := ih ((2 * n) / 3) (by omega)
      have hdiv : 2 * n = 3 * ((2 * n) / 3) + (2 * n) % 3 := by
        simpa [Nat.mul_comm] using (Nat.div_add_mod (2 * n) 3).symm
      rw [Nat.pow_succ, Nat.mul_assoc]
      conv => lhs; arg 2; rw [hdiv]
      rw [Nat.mul_add]
      have h1 : 2 ^ (base32Digits ((2 * n) / 3)).length * (3 * ((2 * n) / 3)) =
          3 * (2 ^ (base32Digits ((2 * n) / 3)).length * ((2 * n) / 3)) := by ac_rfl
      rw [h1, hih]
      ac_rfl

/-- **Odd `T`-step right-concatenation of `1`** (prepending `1` in LSD-first order). -/
theorem nogo12a_base32_odd_T {n : Nat} (hn : 1 ≤ n) (hodd : n % 2 = 1) :
    base32Digits (T n) = 1 :: base32Digits n := by
  have _ := hn
  have hT : T n = (3 * n + 1) / 2 := by
    unfold T
    have hne : n % 2 ≠ 0 := by omega
    simp [hne]
  have h2T : 2 * T n = 3 * n + 1 := by omega
  have hT_pos : T n ≠ 0 := by omega
  conv => lhs; rw [base32Digits_pos hT_pos, h2T]
  have hm : (3 * n + 1) % 3 = 1 := by omega
  have hd : (3 * n + 1) / 3 = n := by omega
  rw [hm, hd]

/-- **`3n-1` odd rule (`44A` Thm A5)**: `<T_-(n)>_{3/2} = <n-1>_{3/2} · 2` (LSD-first `2 :: ...`). -/
theorem nogo12a_base32_odd_TMinus {n : Nat} (hn : 1 ≤ n) (hodd : n % 2 = 1) :
    base32Digits (TMinus n) = 2 :: base32Digits (n - 1) := by
  have _ := hn
  have hT : TMinus n = (3 * n - 1) / 2 := by
    unfold TMinus
    have hne : n % 2 ≠ 0 := by omega
    simp [hne]
  have h2T : 2 * TMinus n = 3 * (n - 1) + 2 := by omega
  have hT_pos : TMinus n ≠ 0 := by omega
  conv => lhs; rw [base32Digits_pos hT_pos, h2T]
  have hm : (3 * (n - 1) + 2) % 3 = 2 := by omega
  have hd : (3 * (n - 1) + 2) / 3 = n - 1 := by omega
  rw [hm, hd]

/-- 4-state `div2_rtl` transducer transition `(c, b) × d ↦ (c', b', d')`. -/
def div2Step (c b d : Nat) : Nat × Nat × Nat :=
  let c' := d % 2
  let dStar := (3 * c' + d) / 2
  if dStar < c + 2 * b then
    (c', 1, dStar + 3 - c - 2 * b)
  else
    (c', 0, dStar - c - 2 * b)

/-- Run the 4-state `div2_rtl` transducer from LSD to MSD starting in state `(c, b)`. -/
def div2TransducerAux (c b : Nat) : List Nat → List Nat
  | [] => []
  | d :: rest =>
    let st := div2Step c b d
    st.2.2 :: div2TransducerAux st.1 st.2.1 rest

/-- Canonical 4-state `div2_rtl` transducer starting at `(c_0, b_0) = (0, 0)`. -/
def div2Transducer (ds : List Nat) : List Nat :=
  div2TransducerAux 0 0 ds

/-- Single-step algebraic invariant of the 4-state `div2_rtl` transducer (`44A` Thm A1(3)). -/
theorem nogo12a_div2_step_invariant {N N' d M c M' c' b : Nat}
    (hd : d < 3) (hb : b ≤ 1) (hc : c = N % 2) (hM : M = N / 2)
    (hc' : c' = N' % 2) (hM' : M' = N' / 2) (hstep : 2 * N = 3 * N' + d) :
    let st := div2Step c b d
    st.1 = c' ∧ st.2.1 ≤ 1 ∧ st.2.2 < 3 ∧
    2 * ((M : Int) - (b : Int)) = 3 * ((M' : Int) - (st.2.1 : Int)) + (st.2.2 : Int) := by
  have hc_lt : c ≤ 1 := by omega
  have hc'_eq : d % 2 = c' := by omega
  have hN : N = 2 * M + c := by omega
  have hN' : N' = 2 * M' + c' := by omega
  have hfin : ∀ c₀ ∈ ([0, 1] : List Nat), ∀ b₀ ∈ ([0, 1] : List Nat), ∀ d₀ ∈ ([0, 1, 2] : List Nat),
      let st := div2Step c₀ b₀ d₀
      st.1 = d₀ % 2 ∧ st.2.1 ≤ 1 ∧ st.2.2 < 3 ∧
      2 * ((3 * (d₀ % 2) + d₀) / 2) = 3 * (d₀ % 2) + d₀ ∧
      c₀ + 2 * b₀ + st.2.2 = 3 * st.2.1 + (3 * (d₀ % 2) + d₀) / 2 := by
    decide
  have hspec := hfin c (by simp; omega) b (by simp; omega) d (by simp; omega)
  rcases hspec with ⟨hs1, hs2, hs3, hs4, hs5⟩
  refine ⟨by omega, hs2, hs3, by omega⟩

private theorem div2TransducerAux_inv (N c b : Nat) (hc : c = N % 2) (hb : b ≤ 1) (hMb : b ≤ N / 2) :
    (∀ d ∈ div2TransducerAux c b (base32Digits N), d < 3) ∧
    base32WeightedSum (div2TransducerAux c b (base32Digits N)) =
      2 ^ (base32Digits N).length * (N / 2 - b) ∧
    (div2TransducerAux c b (base32Digits N)).length = (base32Digits N).length := by
  induction N using Nat.strongRecOn generalizing c b with
  | ind N ih =>
    by_cases h0 : N = 0
    · subst h0
      simp only [base32Digits_zero, div2TransducerAux, base32WeightedSum, List.length_nil, Nat.pow_zero]
      have hb0 : b = 0 := by omega
      subst hb0
      simp
    · rw [base32Digits_pos h0]
      let N' := (2 * N) / 3
      let d := (2 * N) % 3
      have hd_lt : d < 3 := Nat.mod_lt (2 * N) (by decide)
      have hstep : 2 * N = 3 * N' + d := by
        simpa [N', d, Nat.mul_comm] using (Nat.div_add_mod (2 * N) 3).symm
      have hinv := nogo12a_div2_step_invariant hd_lt hb hc rfl rfl rfl hstep
      dsimp only at hinv
      rcases hinv with ⟨hc', hb', hd', hZ⟩
      have hM'b' : (div2Step c b d).2.1 ≤ N' / 2 := by omega
      have hih := ih N' (by omega) (div2Step c b d).1 (div2Step c b d).2.1 hc' hb' hM'b'
      rcases hih with ⟨hall_tail, hsum_tail, hlen_tail⟩
      unfold div2TransducerAux
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx_tail
        · exact hd'
        · exact hall_tail x hx_tail
      · simp only [base32WeightedSum, hlen_tail, List.length_cons]
        rw [hsum_tail]
        have hstep_nat : 2 * (N / 2 - b) = 3 * (N' / 2 - (div2Step c b d).2.1) + (div2Step c b d).2.2 := by omega
        change (div2Step c b d).2.2 * 2 ^ (base32Digits N').length +
            3 * (2 ^ (base32Digits N').length * (N' / 2 - (div2Step c b d).2.1)) =
          2 ^ ((base32Digits N').length + 1) * (N / 2 - b)
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ _) 2, Nat.mul_assoc,
          Nat.mul_left_comm 2 (2 ^ _) (N / 2 - b), hstep_nat, Nat.mul_add]
        have h3comm : 2 ^ (base32Digits N').length * (3 * (N' / 2 - (div2Step c b d).2.1)) =
            3 * (2 ^ (base32Digits N').length * (N' / 2 - (div2Step c b d).2.1)) := by ac_rfl
        rw [h3comm]
        ac_rfl
      · simp [hlen_tail]

/-- **Full-List 4-State `div2_rtl` Transducer Exactness (`44A` Thm A1(3) / A3)**:
    Running the 4-state transducer `div2Transducer` on `base32Digits (2 * m)` yields valid base-`3/2`
    digits `< 3` whose weighted sum equals `2^L * m`. -/
theorem nogo12a_div2Transducer_exact (m : Nat) :
    (∀ d ∈ div2Transducer (base32Digits (2 * m)), d < 3) ∧
    base32WeightedSum (div2Transducer (base32Digits (2 * m))) =
      2 ^ (base32Digits (2 * m)).length * m ∧
    (div2Transducer (base32Digits (2 * m))).length = (base32Digits (2 * m)).length := by
  have hc0 : (0 : Nat) = (2 * m) % 2 := by omega
  have hinv := div2TransducerAux_inv (2 * m) 0 0 hc0 (by decide) (by omega)
  have hm_eq : (2 * m) / 2 - 0 = m := by omega
  rw [hm_eq] at hinv
  exact hinv

/-- MSD prefix interval `[msdIntervalLower u0 s, msdIntervalUpper u0 s]` of integers whose `s`-th
    base-`3/2` quotient `N_s(n)` equals `u0`. -/
def msdIntervalLower (u0 : Nat) : Nat → Nat
  | 0 => u0
  | s + 1 => (3 * msdIntervalLower u0 s + 1) / 2

def msdIntervalUpper (u0 : Nat) : Nat → Nat
  | 0 => u0
  | s + 1 => (3 * msdIntervalUpper u0 s + 2) / 2

private theorem msdInterval_le (u0 s : Nat) :
    msdIntervalLower u0 s ≤ msdIntervalUpper u0 s := by
  induction s with
  | zero => exact Nat.le_refl u0
  | succ s ih =>
    simp only [msdIntervalLower, msdIntervalUpper]
    omega

private theorem msdInterval_mono_lower (u0 s : Nat) :
    u0 ≤ msdIntervalLower u0 s := by
  induction s with
  | zero => exact Nat.le_refl u0
  | succ s ih =>
    simp only [msdIntervalLower]
    omega

private theorem iterBase32Step_eq_of_mem_interval (u0 s : Nat) :
    ∀ n : Nat, msdIntervalLower u0 s ≤ n → n ≤ msdIntervalUpper u0 s →
      iterBase32Step s n = u0 := by
  induction s with
  | zero =>
    intro n hlo hhi
    simp only [msdIntervalLower] at hlo
    simp only [msdIntervalUpper] at hhi
    simp only [iterBase32Step]
    omega
  | succ s ih =>
    intro n hlo hhi
    simp only [msdIntervalLower] at hlo
    simp only [msdIntervalUpper] at hhi
    simp only [iterBase32Step, base32StepN]
    apply ih ((2 * n) / 3) <;> omega

private theorem msdInterval_diff_step (u0 s : Nat) :
    3 * (msdIntervalUpper u0 s - msdIntervalLower u0 s) ≤
      2 * (msdIntervalUpper u0 (s + 1) - msdIntervalLower u0 (s + 1)) := by
  have hle := msdInterval_le u0 s
  simp only [msdIntervalLower, msdIntervalUpper]
  omega

private theorem msdInterval_exists_width2 (u0 : Nat) (hu : 1 ≤ u0) :
    ∃ s1 : Nat, 1 ≤ s1 ∧ msdIntervalLower u0 s1 < msdIntervalUpper u0 s1 := by
  -- Use `Nat.strongRecOn` on the 2-adic valuation of `u0 + 1` (or `u0` mod 2 after `v` steps).
  suffices h : ∀ k x : Nat, 1 ≤ x → (x + 1) % 2 ^ k ≠ 0 →
      ∃ s : Nat, 1 ≤ s ∧ msdIntervalLower x s < msdIntervalUpper x s by
    have hlt : u0 + 1 < 2 ^ (u0 + 2) := by
      suffices h1 : ∀ m : Nat, m < 2 ^ m from Nat.lt_trans (by omega) (h1 (u0 + 2))
      intro m
      induction m with
      | zero => decide
      | succ m ihm => rw [Nat.pow_succ]; omega
    have hmod : (u0 + 1) % 2 ^ (u0 + 2) ≠ 0 := by
      rw [Nat.mod_eq_of_lt hlt]
      omega
    exact h (u0 + 2) u0 hu hmod
  intro k
  induction k with
  | zero =>
    intro x _ hmod
    exact absurd (Nat.mod_one (x + 1)) hmod
  | succ k ih =>
    intro x hx hmod
    by_cases heven : x % 2 = 0
    · refine ⟨1, by decide, ?_⟩
      simp only [msdIntervalLower, msdIntervalUpper]
      omega
    · have hnext_x : (3 * x + 1) / 2 = msdIntervalLower x 1 := by
        simp [msdIntervalLower]
      have hnext_upper : (3 * x + 2) / 2 = msdIntervalUpper x 1 := by
        simp [msdIntervalUpper]
      have hx1_eq : (3 * x + 1) / 2 = msdIntervalUpper x 1 := by omega
      let x' := (3 * x + 1) / 2
      have hx' : 1 ≤ x' := by omega
      have hx'_not_div : (x' + 1) % 2 ^ k ≠ 0 := by
        intro hdiv
        have h2x' : 2 * (x' + 1) = 3 * (x + 1) := by omega
        have hpow_div : 2 ^ (k + 1) ∣ 3 * (x + 1) := by
          rcases Nat.dvd_of_mod_eq_zero hdiv with ⟨q, hq⟩
          refine ⟨q, ?_⟩
          rw [← h2x', hq, Nat.pow_succ]; ac_rfl
        have h3odd := tr_pow3_odd k
        have hdvd_x1 : 2 ^ (k + 1) ∣ x + 1 := by
          clear ih hmod hnext_x hnext_upper hx1_eq hx' hdiv h2x'
          suffices hs : ∀ m y : Nat, 2 ^ m ∣ 3 * y → 2 ^ m ∣ y from hs (k + 1) (x + 1) hpow_div
          intro m
          induction m with
          | zero => intro y _; exact Nat.one_dvd y
          | succ m ihm =>
            intro y hy
            rcases hy with ⟨t, ht⟩
            have hy_even : y % 2 = 0 := by
              have h0 : (3 * y) % 2 = 0 := by
                rw [ht, Nat.pow_succ]
                have hfac : 2 ^ m * 2 * t = 2 * (2 ^ m * t) := by ac_rfl
                rw [hfac]
                exact Nat.mul_mod_right 2 (2 ^ m * t)
              omega
            have hy2 : y = 2 * (y / 2) := by omega
            have hsub : 2 ^ m ∣ 3 * (y / 2) := by
              refine ⟨t, ?_⟩
              rw [hy2, Nat.pow_succ] at ht
              have h1 : 3 * (2 * (y / 2)) = 2 * (3 * (y / 2)) := by ac_rfl
              have h2 : 2 ^ m * 2 * t = 2 * (2 ^ m * t) := by ac_rfl
              rw [h1, h2] at ht
              exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ht
            rcases ihm (y / 2) hsub with ⟨u, hu'⟩
            refine ⟨u, ?_⟩
            rw [hy2, hu', Nat.pow_succ]; ac_rfl
        exact hmod (Nat.mod_eq_zero_of_dvd hdvd_x1)
      obtain ⟨s, hs, hlt⟩ := ih x' hx' hx'_not_div
      refine ⟨s + 1, by omega, ?_⟩
      have hshift_lo : ∀ t, msdIntervalLower x (t + 1) = msdIntervalLower x' t := by
        intro t
        induction t with
        | zero => simp [msdIntervalLower, x']
        | succ t iht => change (3 * msdIntervalLower x (t + 1) + 1) / 2 = (3 * msdIntervalLower x' t + 1) / 2; rw [iht]
      have hodd : x % 2 = 1 := by omega
      have hshift_hi : ∀ t, msdIntervalUpper x (t + 1) = msdIntervalUpper x' t := by
        intro t
        induction t with
        | zero => simp only [msdIntervalUpper, x']; omega
        | succ t iht => change (3 * msdIntervalUpper x (t + 1) + 2) / 2 = (3 * msdIntervalUpper x' t + 2) / 2; rw [iht]
      rw [hshift_lo s, hshift_hi s]
      exact hlt

private theorem msdInterval_diff_pow (u0 s1 t : Nat) :
    3 ^ t * (msdIntervalUpper u0 s1 - msdIntervalLower u0 s1) ≤
      2 ^ t * (msdIntervalUpper u0 (s1 + t) - msdIntervalLower u0 (s1 + t)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep := msdInterval_diff_step u0 (s1 + t)
    have hmul : 3 * (3 ^ t * (msdIntervalUpper u0 s1 - msdIntervalLower u0 s1)) ≤
        3 * (2 ^ t * (msdIntervalUpper u0 (s1 + t) - msdIntervalLower u0 (s1 + t))) :=
      Nat.mul_le_mul_left 3 ih
    have hmul2 : 2 ^ t * (3 * (msdIntervalUpper u0 (s1 + t) - msdIntervalLower u0 (s1 + t))) ≤
        2 ^ t * (2 * (msdIntervalUpper u0 (s1 + t + 1) - msdIntervalLower u0 (s1 + t + 1))) :=
      Nat.mul_le_mul_left _ hstep
    have ha1 : 3 ^ (t + 1) * (msdIntervalUpper u0 s1 - msdIntervalLower u0 s1) =
        3 * (3 ^ t * (msdIntervalUpper u0 s1 - msdIntervalLower u0 s1)) := by
      rw [Nat.pow_succ]; ac_rfl
    have ha2 : 2 ^ (t + 1) * (msdIntervalUpper u0 (s1 + (t + 1)) - msdIntervalLower u0 (s1 + (t + 1))) =
        2 ^ t * (2 * (msdIntervalUpper u0 (s1 + t + 1) - msdIntervalLower u0 (s1 + t + 1))) := by
      rw [Nat.pow_succ, Nat.add_assoc]; ac_rfl
    have ha3 : 3 * (2 ^ t * (msdIntervalUpper u0 (s1 + t) - msdIntervalLower u0 (s1 + t))) =
        2 ^ t * (3 * (msdIntervalUpper u0 (s1 + t) - msdIntervalLower u0 (s1 + t))) := by ac_rfl
    omega

/-- Any `M`-sized consecutive integer block `[A, A + M - 1]` hits every residue mod `M`. -/
private theorem exists_mod_eq_in_interval {A B M r : Nat} (hM : 0 < M) (hAB : A ≤ B) (hlen : M ≤ B - A + 1) :
    ∃ n : Nat, A ≤ n ∧ n ≤ B ∧ n % M = r % M := by
  let rem := (r % M + M - A % M) % M
  let n := A + rem
  have hrem_lt : rem < M := Nat.mod_lt _ hM
  refine ⟨n, by dsimp only [n]; omega, by dsimp only [n]; omega, ?_⟩
  have hAm : A % M < M := Nat.mod_lt A hM
  have hrm : r % M < M := Nat.mod_lt r hM
  have h1 : (A % M + rem) % M = r % M := by
    by_cases hle : A % M ≤ r % M
    · have hrem_eq : rem = r % M - A % M := by
        dsimp only [rem]
        have hadd : r % M + M - A % M = M + (r % M - A % M) := by omega
        rw [hadd, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
        exact Nat.mod_eq_of_lt (by omega)
      have hsum : A % M + (r % M - A % M) = r % M := by omega
      rw [hrem_eq, hsum]
      exact Nat.mod_eq_of_lt hrm
    · have hrem_eq : rem = r % M + M - A % M := by
        dsimp only [rem]
        exact Nat.mod_eq_of_lt (by omega)
      have hsum : A % M + (r % M + M - A % M) = M + r % M := by omega
      rw [hrem_eq, hsum, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
      exact Nat.mod_eq_of_lt hrm
  dsimp only [n]
  rw [Nat.add_mod, Nat.mod_eq_of_lt hrem_lt]
  exact h1

/-- LSD `m` digits of `base32Digits n` depend only on `n % 3^m` (for `n ≥ 3^m`). -/
theorem nogo12a_base32Digits_take_eq_of_mod_pow3 :
    ∀ m n₁ n₂ : Nat, 3 ^ m ≤ n₁ → 3 ^ m ≤ n₂ → n₁ % 3 ^ m = n₂ % 3 ^ m →
      (base32Digits n₁).take m = (base32Digits n₂).take m := by
  intro m
  induction m with
  | zero => intro n₁ n₂ _ _ _; simp
  | succ m ih =>
    intro n₁ n₂ h1 h2 hmod
    have hn1_pos : n₁ ≠ 0 := by have := Nat.pow_pos (by decide : 0 < 3) (n := m + 1); omega
    have hn2_pos : n₂ ≠ 0 := by have := Nat.pow_pos (by decide : 0 < 3) (n := m + 1); omega
    rw [base32Digits_pos hn1_pos, base32Digits_pos hn2_pos]
    simp only [List.take]
    have h3m_pos : 0 < 3 ^ m := Nat.pow_pos (by decide)
    have hmod3 : (2 * n₁) % 3 = (2 * n₂) % 3 := by
      have hpow : 3 ∣ 3 ^ (m + 1) := ⟨3 ^ m, by rw [Nat.pow_succ]; ac_rfl⟩
      have h13 : n₁ % 3 = n₂ % 3 := by
        rw [← Nat.mod_mod_of_dvd n₁ hpow, ← Nat.mod_mod_of_dvd n₂ hpow, hmod]
      omega
    have hq1_ge : 3 ^ m ≤ (2 * n₁) / 3 := by rw [Nat.pow_succ] at h1; omega
    have hq2_ge : 3 ^ m ≤ (2 * n₂) / 3 := by rw [Nat.pow_succ] at h2; omega
    have hq_mod : ((2 * n₁) / 3) % 3 ^ m = ((2 * n₂) / 3) % 3 ^ m := by
      have h21 : 2 * n₁ = 3 * ((2 * n₁) / 3) + (2 * n₁) % 3 := by
        simpa [Nat.mul_comm] using (Nat.div_add_mod (2 * n₁) 3).symm
      have h22 : 2 * n₂ = 3 * ((2 * n₂) / 3) + (2 * n₂) % 3 := by
        simpa [Nat.mul_comm] using (Nat.div_add_mod (2 * n₂) 3).symm
      have h2mod : (2 * n₁) % (3 ^ (m + 1)) = (2 * n₂) % (3 ^ (m + 1)) := by
        rw [Nat.mul_mod, hmod, ← Nat.mul_mod]
      suffices hs : ∀ a b : Nat, a % (3 * 3 ^ m) = b % (3 * 3 ^ m) → a % 3 = b % 3 →
          (a / 3) % 3 ^ m = (b / 3) % 3 ^ m by
        apply hs (2 * n₁) (2 * n₂)
        · rw [Nat.pow_succ, Nat.mul_comm (3 ^ m) 3] at h2mod; exact h2mod
        · exact hmod3
      intro a b hab hm3
      have ha_eq : a = 3 * (a / 3) + a % 3 := by
        simpa [Nat.mul_comm] using (Nat.div_add_mod a 3).symm
      have hb_eq : b = 3 * (b / 3) + b % 3 := by
        simpa [Nat.mul_comm] using (Nat.div_add_mod b 3).symm
      have ha_div : a / 3 = 3 ^ m * (a / (3 * 3 ^ m)) + (a / 3) % 3 ^ m := by
        have h := (Nat.div_add_mod (a / 3) (3 ^ m)).symm
        rw [Nat.div_div_eq_div_mul] at h
        exact h
      have hb_div : b / 3 = 3 ^ m * (b / (3 * 3 ^ m)) + (b / 3) % 3 ^ m := by
        have h := (Nat.div_add_mod (b / 3) (3 ^ m)).symm
        rw [Nat.div_div_eq_div_mul] at h
        exact h
      have hsub1 : (3 * ((a / 3) % 3 ^ m) + a % 3) = a % (3 * 3 ^ m) := by
        have hm_lt : 3 * ((a / 3) % 3 ^ m) + a % 3 < 3 * 3 ^ m := by
          have := Nat.mod_lt (a / 3) h3m_pos
          have := Nat.mod_lt a (by decide : 0 < 3)
          omega
        conv => rhs; rw [ha_eq, ha_div]
        have hmul : 3 * (3 ^ m * (a / (3 * 3 ^ m)) + (a / 3) % 3 ^ m) + a % 3 =
            (3 * 3 ^ m) * (a / (3 * 3 ^ m)) + (3 * ((a / 3) % 3 ^ m) + a % 3) := by
          rw [Nat.mul_add, ← Nat.mul_assoc]; ac_rfl
        rw [hmul, Nat.mul_add_mod]
        exact (Nat.mod_eq_of_lt hm_lt).symm
      have hsub2 : (3 * ((b / 3) % 3 ^ m) + b % 3) = b % (3 * 3 ^ m) := by
        have hm_lt : 3 * ((b / 3) % 3 ^ m) + b % 3 < 3 * 3 ^ m := by
          have := Nat.mod_lt (b / 3) h3m_pos
          have := Nat.mod_lt b (by decide : 0 < 3)
          omega
        conv => rhs; rw [hb_eq, hb_div]
        have hmul : 3 * (3 ^ m * (b / (3 * 3 ^ m)) + (b / 3) % 3 ^ m) + b % 3 =
            (3 * 3 ^ m) * (b / (3 * 3 ^ m)) + (3 * ((b / 3) % 3 ^ m) + b % 3) := by
          rw [Nat.mul_add, ← Nat.mul_assoc]; ac_rfl
        rw [hmul, Nat.mul_add_mod]
        exact (Nat.mod_eq_of_lt hm_lt).symm
      omega
    rw [hmod3, ih ((2 * n₁) / 3) ((2 * n₂) / 3) hq1_ge hq2_ge hq_mod]

/-- **Theorem A3 (`No-Go #12a`: General CRT 3-Scale Decoupling)**:
    For ANY MSD target `u0 ≥ 1`, ANY `m`-digit LSD residue `r3 (mod 3^m)`, and ANY `K`-step
    `2`-adic parity seed `r2 (mod 2^K)`, there exists `s ≥ 1` and `n ≥ 3^m` simultaneously realizing:
    (1) `iterBase32Step s n = u0` (MSD quotient `u0` at depth `s`),
    (2) `n % 3^m = r3 % 3^m` (arbitrary LSD `m`-digit window), and
    (3) `n % 2^K = r2 % 2^K` (so `∀ j < K, parity j n = parity j r2`, and `InEK K r2 → InEK K n`). -/
theorem nogo12a_crt_3scale_decoupling (u0 m K r3 r2 : Nat) (hu : 1 ≤ u0) :
    ∃ s n : Nat, 1 ≤ s ∧ 3 ^ m ≤ n ∧
      iterBase32Step s n = u0 ∧
      n % 3 ^ m = r3 % 3 ^ m ∧
      n % 2 ^ K = r2 % 2 ^ K ∧
      (∀ j, j < K → parity j n = parity j r2) := by
  obtain ⟨s1, hs1, hlt1⟩ := msdInterval_exists_width2 u0 hu
  -- Choose `t` large enough so `(3/2)^t >= 2^K * 3^m` and `msdIntervalLower u0 (s1+t) >= 3^m`.
  have hpow_ge : ∀ N : Nat, ∃ t : Nat, N * 2 ^ t ≤ 3 ^ t := by
    intro N
    induction N with
    | zero => exact ⟨0, by decide⟩
    | succ N ih =>
      obtain ⟨t, ht⟩ := ih
      -- Increase `t` by 2: `(3/2)^2 = 9/4 >= 2`, actually just `3^2 = 9 >= 2 * 2^2 = 8`:
      refine ⟨t + 2, ?_⟩
      have h1 : N * 2 ^ (t + 2) ≤ 3 ^ t * 4 := by
        have hm := Nat.mul_le_mul_right 4 ht
        rw [Nat.mul_assoc, ← (by decide : 2 ^ 2 = 4), ← Nat.pow_add] at hm
        exact hm
      have h2 : 3 ^ (t + 2) = 9 * 3 ^ t := by rw [Nat.pow_succ, Nat.pow_succ]; omega
      have h3 : 2 ^ (t + 2) = 4 * 2 ^ t := by rw [Nat.pow_succ, Nat.pow_succ]; omega
      have h2_le_3 : 2 ^ t ≤ 3 ^ t := Nat.pow_le_pow_left (by decide) t
      rw [Nat.add_mul, Nat.one_mul]
      omega
  let M := 2 ^ K * 3 ^ m
  have hM_pos : 0 < M := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  obtain ⟨t, ht⟩ := hpow_ge (M + 3 ^ m)
  let s := s1 + t
  have hs_pos : 1 ≤ s := by omega
  have hdiff_pow := msdInterval_diff_pow u0 s1 t
  have hD1 : 1 ≤ msdIntervalUpper u0 s1 - msdIntervalLower u0 s1 := by omega
  have hD_ge : 2 ^ t * (M + 3 ^ m) ≤ 2 ^ t * (msdIntervalUpper u0 s - msdIntervalLower u0 s) := by
    have h1 : (M + 3 ^ m) * 2 ^ t ≤ 3 ^ t * (msdIntervalUpper u0 s1 - msdIntervalLower u0 s1) := by
      have hle : 3 ^ t ≤ 3 ^ t * (msdIntervalUpper u0 s1 - msdIntervalLower u0 s1) :=
        Nat.le_mul_of_pos_right _ hD1
      exact Nat.le_trans ht hle
    have h2 : (M + 3 ^ m) * 2 ^ t = 2 ^ t * (M + 3 ^ m) := by ac_rfl
    rw [h2] at h1
    exact Nat.le_trans h1 hdiff_pow
  have hD_final : M + 3 ^ m ≤ msdIntervalUpper u0 s - msdIntervalLower u0 s :=
    Nat.le_of_mul_le_mul_left hD_ge (Nat.pow_pos (by decide))
  -- Solve CRT target `r mod M` with `r % 2^K = r2 % 2^K` and `r % 3^m = r3 % 3^m`.
  have h3m_pos : 0 < 3 ^ m := Nat.pow_pos (by decide)
  have h2K_pos : 0 < 2 ^ K := Nat.pow_pos (by decide)
  let r2m := r2 % 2 ^ K
  have hr2m_lt : r2m < 2 ^ K := Nat.mod_lt r2 h2K_pos
  -- Find `x < 3^m` with `(2^K * x) % 3^m = (r3 % 3^m + 3^m - r2m % 3^m) % 3^m`.
  obtain ⟨x, _, hx⟩ := tr_crt_pow2_pow3_solve K m (r3 % 3 ^ m + 3 ^ m - r2m % 3 ^ m)
  let r := r2m + 2 ^ K * x
  have hr_mod2 : r % 2 ^ K = r2 % 2 ^ K := by
    dsimp only [r, r2m]
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
  have hr_mod3 : r % 3 ^ m = r3 % 3 ^ m := by
    dsimp only [r]
    rw [Nat.add_mod, hx]
    have ha : r2m % 3 ^ m < 3 ^ m := Nat.mod_lt r2m h3m_pos
    have hb : r3 % 3 ^ m < 3 ^ m := Nat.mod_lt r3 h3m_pos
    by_cases hle : r2m % 3 ^ m ≤ r3 % 3 ^ m
    · have hmod_eq : (r3 % 3 ^ m + 3 ^ m - r2m % 3 ^ m) % 3 ^ m = r3 % 3 ^ m - r2m % 3 ^ m := by
        have hadd : r3 % 3 ^ m + 3 ^ m - r2m % 3 ^ m = 3 ^ m + (r3 % 3 ^ m - r2m % 3 ^ m) := by omega
        rw [hadd, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmod_eq]
      have hsum : r2m % 3 ^ m + (r3 % 3 ^ m - r2m % 3 ^ m) = r3 % 3 ^ m := by omega
      rw [hsum, Nat.mod_eq_of_lt hb]
    · have hlt : r3 % 3 ^ m < r2m % 3 ^ m := by omega
      have hmod_eq : (r3 % 3 ^ m + 3 ^ m - r2m % 3 ^ m) % 3 ^ m = r3 % 3 ^ m + 3 ^ m - r2m % 3 ^ m :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmod_eq]
      have hsum : r2m % 3 ^ m + (r3 % 3 ^ m + 3 ^ m - r2m % 3 ^ m) = 3 ^ m + r3 % 3 ^ m := by omega
      rw [hsum, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb]
  -- Pick `n` in `[msdIntervalLower u0 s + 3^m, msdIntervalUpper u0 s]` congruent to `r mod M`.
  let A' := max (msdIntervalLower u0 s) (3 ^ m)
  have hA'_le : A' ≤ msdIntervalUpper u0 s := by
    dsimp only [A']
    have hlo := msdInterval_mono_lower u0 s
    have hle_lu := msdInterval_le u0 s
    by_cases hle : msdIntervalLower u0 s ≤ 3 ^ m
    · rw [Nat.max_eq_right hle]; omega
    · rw [Nat.max_eq_left (by omega)]; exact hle_lu
  have hlen : M ≤ msdIntervalUpper u0 s - A' + 1 := by
    dsimp only [A']
    by_cases hle : msdIntervalLower u0 s ≤ 3 ^ m
    · have : max (msdIntervalLower u0 s) (3 ^ m) = 3 ^ m := Nat.max_eq_right hle
      rw [this]
      have hlo := msdInterval_mono_lower u0 s
      omega
    · have : max (msdIntervalLower u0 s) (3 ^ m) = msdIntervalLower u0 s :=
        Nat.max_eq_left (by omega)
      rw [this]
      omega
  obtain ⟨n, hn_ge, hn_le, hn_mod⟩ := exists_mod_eq_in_interval (B := msdIntervalUpper u0 s) hM_pos hA'_le hlen
  have hn_lo : msdIntervalLower u0 s ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn_ge
  have hn_3m : 3 ^ m ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn_ge
  have hn_mod2 : n % 2 ^ K = r2 % 2 ^ K := by
    have hdvd2 : 2 ^ K ∣ M := ⟨3 ^ m, rfl⟩
    rw [← Nat.mod_mod_of_dvd n hdvd2, hn_mod, Nat.mod_mod_of_dvd r hdvd2, hr_mod2]
  have hn_mod3 : n % 3 ^ m = r3 % 3 ^ m := by
    have hdvd3 : 3 ^ m ∣ M := ⟨2 ^ K, by dsimp only [M]; ac_rfl⟩
    rw [← Nat.mod_mod_of_dvd n hdvd3, hn_mod, Nat.mod_mod_of_dvd r hdvd3, hr_mod3]
  have hn_par : ∀ j, j < K → parity j n = parity j r2 := by
    intro j hj
    have hn_split : n = r2 % 2 ^ K + (n / 2 ^ K) * 2 ^ K := by
      have := (Nat.div_add_mod n (2 ^ K)).symm
      rw [hn_mod2, Nat.mul_comm (2 ^ K) (n / 2 ^ K), Nat.add_comm] at this
      exact this
    have hr2_split : r2 = r2 % 2 ^ K + (r2 / 2 ^ K) * 2 ^ K := by
      have := (Nat.div_add_mod r2 (2 ^ K)).symm
      rw [Nat.mul_comm (2 ^ K) (r2 / 2 ^ K), Nat.add_comm] at this
      exact this
    have hp1 := (iterT_add_mul_pow2 K (n / 2 ^ K) (r2 % 2 ^ K)).1 j hj
    have hp2 := (iterT_add_mul_pow2 K (r2 / 2 ^ K) (r2 % 2 ^ K)).1 j hj
    rw [← hn_split] at hp1
    rw [← hr2_split] at hp2
    exact hp1.trans hp2.symm
  exact ⟨s, n, hs_pos, hn_3m, iterBase32Step_eq_of_mem_interval u0 s n hn_lo hn_le,
    hn_mod3, hn_mod2, hn_par⟩

/-- **Concrete `44A` Thm A3 3-Scale Decoupling Witnesses**:
    `n = 7962619`, `3592187`, `198558299` simultaneously realize arbitrary MSD prefixes,
    arbitrary LSD windows, and `12`/`16`-step ascending `2`-adic prefixes (`InEK`). -/
theorem nogo12a_concrete_witnesses :
    ((base32Digits 7962619).length = 38 ∧
      (base32Digits 7962619).take 4 = [2, 1, 0, 2] ∧
      iterBase32Step 32 7962619 = 17 ∧
      InEK 12 7962619) ∧
    ((base32Digits 3592187).length = 37 ∧
      (base32Digits 3592187).take 4 = [1, 1, 1, 1] ∧
      iterBase32Step 31 3592187 = 12 ∧
      InEK 12 3592187) ∧
    ((base32Digits 198558299).length = 46 ∧
      (base32Digits 198558299).take 4 = [1, 2, 0, 0] ∧
      iterBase32Step 38 198558299 = 40 ∧
      InEK 16 198558299) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · decide
  · decide
  · decide
  · intro k hk1 hk12
    have hmem : k ∈ List.range 13 := List.mem_range.mpr (by omega)
    have hchk : ∀ j ∈ List.range 13, 1 ≤ j → 2 ^ j < 3 ^ oddCount j 7962619 := by decide
    exact hchk k hmem hk1
  · decide
  · decide
  · decide
  · intro k hk1 hk12
    have hmem : k ∈ List.range 13 := List.mem_range.mpr (by omega)
    have hchk : ∀ j ∈ List.range 13, 1 ≤ j → 2 ^ j < 3 ^ oddCount j 3592187 := by decide
    exact hchk k hmem hk1
  · decide
  · decide
  · decide
  · intro k hk1 hk16
    have hmem : k ∈ List.range 17 := List.mem_range.mpr (by omega)
    have hchk : ∀ j ∈ List.range 17, 1 ≤ j → 2 ^ j < 3 ^ oddCount j 198558299 := by decide
    exact hchk k hmem hk1

/-- **`44A` Thm A4 (`No-Go #12b` Base-`5/2` Core) & Thm A5 Rational Cycle Witnesses**:
    Canonical base-`5/2` digits, `5n+1` map `nogo12aT5`, exact `2^L * n = ∑ d_i 5^i 2^{L-1-i}`,
    odd-step `1`-concatenation, and rational cycle identities for `1/5, 5/7, 1/13`. -/
def nogo12aT5 (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (5 * n + 1) / 2

def base52DigitsAux : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, n =>
    if n = 0 then []
    else (2 * n) % 5 :: base52DigitsAux fuel ((2 * n) / 5)

def base52Digits (n : Nat) : List Nat :=
  base52DigitsAux n n

private theorem base52DigitsAux_indep :
    ∀ fuel₁ fuel₂ n : Nat, n ≤ fuel₁ → n ≤ fuel₂ →
      base52DigitsAux fuel₁ n = base52DigitsAux fuel₂ n := by
  intro fuel₁
  induction fuel₁ with
  | zero =>
    intro fuel₂ n hn1 _
    have hn0 : n = 0 := by omega
    subst hn0
    cases fuel₂ <;> simp [base52DigitsAux]
  | succ k₁ ih =>
    intro fuel₂ n hn1 hn2
    by_cases hn0 : n = 0
    · subst hn0
      cases fuel₂ <;> simp [base52DigitsAux]
    · cases fuel₂ with
      | zero => omega
      | succ k₂ =>
        simp only [base52DigitsAux, hn0, ↓reduceIte]
        congr 1
        exact ih k₂ ((2 * n) / 5) (by omega) (by omega)

private theorem base52Digits_zero : base52Digits 0 = [] := rfl

private theorem base52Digits_pos {n : Nat} (hn : n ≠ 0) :
    base52Digits n = (2 * n) % 5 :: base52Digits ((2 * n) / 5) := by
  have hk : n = (n - 1) + 1 := by omega
  have hle : (2 * n) / 5 ≤ n - 1 := by omega
  have hstep : base52DigitsAux ((n - 1) + 1) n =
      (2 * n) % 5 :: base52DigitsAux (n - 1) ((2 * n) / 5) := by
    simp [base52DigitsAux, hn]
  have hind : base52DigitsAux (n - 1) ((2 * n) / 5) =
      base52DigitsAux ((2 * n) / 5) ((2 * n) / 5) :=
    base52DigitsAux_indep (n - 1) ((2 * n) / 5) ((2 * n) / 5) hle (Nat.le_refl _)
  calc
    base52Digits n = base52DigitsAux n n := rfl
    _ = base52DigitsAux ((n - 1) + 1) n := by conv => lhs; arg 1; rw [hk]
    _ = (2 * n) % 5 :: base52DigitsAux (n - 1) ((2 * n) / 5) := hstep
    _ = (2 * n) % 5 :: base52DigitsAux ((2 * n) / 5) ((2 * n) / 5) := by rw [hind]
    _ = (2 * n) % 5 :: base52Digits ((2 * n) / 5) := rfl

def base52WeightedSum : List Nat → Nat
  | [] => 0
  | d :: rest => d * 2 ^ rest.length + 5 * base52WeightedSum rest

theorem nogo12a_base52_exact_identity (n : Nat) :
    2 ^ (base52Digits n).length * n = base52WeightedSum (base52Digits n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; simp [base52Digits_zero, base52WeightedSum]
    · rw [base52Digits_pos h0]
      simp only [List.length_cons, base52WeightedSum]
      have hih := ih ((2 * n) / 5) (by omega)
      have hdiv : 2 * n = 5 * ((2 * n) / 5) + (2 * n) % 5 := by
        simpa [Nat.mul_comm] using (Nat.div_add_mod (2 * n) 5).symm
      rw [Nat.pow_succ, Nat.mul_assoc]
      conv => lhs; arg 2; rw [hdiv]
      rw [Nat.mul_add]
      have h1 : 2 ^ (base52Digits ((2 * n) / 5)).length * (5 * ((2 * n) / 5)) =
          5 * (2 ^ (base52Digits ((2 * n) / 5)).length * ((2 * n) / 5)) := by ac_rfl
      rw [h1, hih]
      ac_rfl

theorem nogo12a_base52_odd_T5 {n : Nat} (hn : 1 ≤ n) (hodd : n % 2 = 1) :
    base52Digits (nogo12aT5 n) = 1 :: base52Digits n := by
  have _ := hn
  have hT : nogo12aT5 n = (5 * n + 1) / 2 := by
    unfold nogo12aT5
    have hne : n % 2 ≠ 0 := by omega
    simp [hne]
  have h2T : 2 * nogo12aT5 n = 5 * n + 1 := by omega
  have hT_pos : nogo12aT5 n ≠ 0 := by omega
  conv => lhs; rw [base52Digits_pos hT_pos, h2T]
  have hm : (5 * n + 1) % 5 = 1 := by omega
  have hd : (5 * n + 1) / 5 = n := by omega
  rw [hm, hd]

theorem nogo12a_rational_cycle_witnesses :
    (2 ^ 3 * 1 = 3 ^ 1 * 1 + 5) ∧
    (2 ^ 4 * 5 = 3 ^ 2 * 5 + 7 * 5) ∧
    (2 ^ 4 * 1 = 3 ^ 1 * 1 + 13) := by
  decide

/-! ## Section 2: `No-Go #13` (`44B2` Thm B2.2 Discrete Core & `3n-1` Mirror Symmetry) -/

/-- **Theorem B2.2(1) Cleared-Power Barrier (`No-Go #13`)**:
    For all integers `1 ≤ f ≤ x`, `a ≤ b` (`1 ≤ b`, representing `c = a/b ≤ 1`),
    and `1 ≤ p ≤ q` (representing `β = p/q ∈ (0, 1]`):
    `x^(b*p) * f^(a*q) ≤ x^(b*q) * f^(b*p)`. -/
theorem nogo13_pow_barrier_ineq {x f a b p q : Nat}
    (hf : 1 ≤ f) (hfx : f ≤ x) (hab : a ≤ b) (hpq : p ≤ q) :
    x ^ (b * p) * f ^ (a * q) ≤ x ^ (b * q) * f ^ (b * p) := by
  have hf_pow : f ^ (a * q) ≤ f ^ (b * q) := by
    apply Nat.pow_le_pow_right hf
    exact Nat.mul_le_mul_right q hab
  have h1 : x ^ (b * p) * f ^ (a * q) ≤ x ^ (b * p) * f ^ (b * q) :=
    Nat.mul_le_mul_left _ hf_pow
  have hsplit : b * q = b * p + b * (q - p) := by
    have : q = p + (q - p) := by omega
    conv => lhs; rw [this, Nat.mul_add]
  have hfx_pow : f ^ (b * (q - p)) ≤ x ^ (b * (q - p)) :=
    Nat.pow_le_pow_left hfx (b * (q - p))
  have h2 : x ^ (b * p) * f ^ (b * q) ≤ x ^ (b * q) * f ^ (b * p) := by
    rw [hsplit, Nat.pow_add, Nat.pow_add]
    have hL : x ^ (b * p) * (f ^ (b * p) * f ^ (b * (q - p))) =
        (x ^ (b * p) * f ^ (b * p)) * f ^ (b * (q - p)) := by ac_rfl
    have hR : x ^ (b * p) * x ^ (b * (q - p)) * f ^ (b * p) =
        (x ^ (b * p) * f ^ (b * p)) * x ^ (b * (q - p)) := by ac_rfl
    rw [hL, hR]
    exact Nat.mul_le_mul_left _ hfx_pow
  exact Nat.le_trans h1 h2

/-- **`No-Go #13` Strict Impossibility & Dominance (`44B2` Thm B2.2(1))**:
    For any `c = a/b ≤ 1` (`a ≤ b, 1 ≤ b`) and `β = p/q ∈ (0, 1)` (`1 ≤ p < q`),
    (1) for ALL `1 ≤ f < x` and `C ≥ 1`, `C * (x / f^c) ≤ (x / f)^β` (cleared to integer powers)
        is **strictly impossible**: `x^(b*p) * f^(a*q) < C^(b*q) * x^(b*q) * f^(b*p)`;
    (2) for any slack `K ≥ 1`, whenever `K^(b*q) * f ≤ x`, `x / f^c ≥ K * (x / f)^β` holds. -/
theorem nogo13_cannot_beat_beta {x f a b p q C : Nat}
    (hf : 1 ≤ f) (hfx : f < x) (hab : a ≤ b) (hb : 1 ≤ b) (hpq : p < q) (hC : 1 ≤ C) :
    ¬ (C ^ (b * q) * x ^ (b * q) * f ^ (b * p) ≤ x ^ (b * p) * f ^ (a * q)) ∧
    x ^ (b * p) * f ^ (a * q) < C ^ (b * q) * x ^ (b * q) * f ^ (b * p) := by
  have hf_pow : f ^ (a * q) ≤ f ^ (b * q) :=
    Nat.pow_le_pow_right hf (Nat.mul_le_mul_right q hab)
  have h1 : x ^ (b * p) * f ^ (a * q) ≤ x ^ (b * p) * f ^ (b * q) :=
    Nat.mul_le_mul_left _ hf_pow
  have hsplit : b * q = b * p + b * (q - p) := by
    have : q = p + (q - p) := by omega
    conv => lhs; rw [this, Nat.mul_add]
  have hbqp_pos : 1 ≤ b * (q - p) := by
    have hqp : 1 ≤ q - p := by omega
    exact Nat.mul_pos hb hqp
  have hfx_pow : f ^ (b * (q - p)) < x ^ (b * (q - p)) :=
    tr_pow_lt_pow_left hfx hbqp_pos
  have hpos_xf : 0 < x ^ (b * p) * f ^ (b * p) :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have h2 : x ^ (b * p) * f ^ (b * q) < x ^ (b * q) * f ^ (b * p) := by
    rw [hsplit, Nat.pow_add, Nat.pow_add]
    have hL : x ^ (b * p) * (f ^ (b * p) * f ^ (b * (q - p))) =
        (x ^ (b * p) * f ^ (b * p)) * f ^ (b * (q - p)) := by ac_rfl
    have hR : x ^ (b * p) * x ^ (b * (q - p)) * f ^ (b * p) =
        (x ^ (b * p) * f ^ (b * p)) * x ^ (b * (q - p)) := by ac_rfl
    rw [hL, hR]
    exact Nat.mul_lt_mul_of_pos_left hfx_pow hpos_xf
  have hC_pow : 1 ≤ C ^ (b * q) := Nat.pow_pos hC
  have h3 : x ^ (b * q) * f ^ (b * p) ≤ C ^ (b * q) * x ^ (b * q) * f ^ (b * p) := by
    have hmul : 1 * (x ^ (b * q) * f ^ (b * p)) ≤ C ^ (b * q) * (x ^ (b * q) * f ^ (b * p)) :=
      Nat.mul_le_mul_right _ hC_pow
    simpa [Nat.one_mul, Nat.mul_assoc] using hmul
  have hlt := Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le h2 h3)
  exact ⟨by omega, hlt⟩

theorem nogo13_dominance_of_ratio {x f a b p q K : Nat}
    (hf : 1 ≤ f) (hab : a ≤ b) (hb : 1 ≤ b) (hpq : p < q) (hK : 1 ≤ K)
    (hratio : K ^ (b * q) * f ≤ x) :
    K ^ (b * q) * x ^ (b * p) * f ^ (a * q) ≤ x ^ (b * q) * f ^ (b * p) := by
  have hfx : f ≤ x := by
    have h1 : 1 ≤ K ^ (b * q) := Nat.pow_pos hK
    have h2 : 1 * f ≤ K ^ (b * q) * f := Nat.mul_le_mul_right f h1
    omega
  have hf_pow : f ^ (a * q) ≤ f ^ (b * q) :=
    Nat.pow_le_pow_right hf (Nat.mul_le_mul_right q hab)
  have hsplit : b * q = b * p + b * (q - p) := by
    have : q = p + (q - p) := by omega
    conv => lhs; rw [this, Nat.mul_add]
  have hbqp_pos : 1 ≤ b * (q - p) := Nat.mul_pos hb (by omega)
  have hratio_pow : (K ^ (b * q)) ^ (b * (q - p)) * f ^ (b * (q - p)) ≤ x ^ (b * (q - p)) := by
    have := Nat.pow_le_pow_left hratio (b * (q - p))
    rwa [Nat.mul_pow] at this
  have hK_le : K ^ (b * q) ≤ (K ^ (b * q)) ^ (b * (q - p)) := by
    have h1 : 1 ≤ K ^ (b * q) := Nat.pow_pos hK
    clear hratio hratio_pow hfx hf_pow
    cases hbqp : b * (q - p) with
    | zero => omega
    | succ t =>
      induction t with
      | zero => simp
      | succ t' iht =>
        rw [Nat.pow_succ]
        exact Nat.le_mul_of_pos_left _ (Nat.pow_pos h1)
  have hKf : K ^ (b * q) * f ^ (b * (q - p)) ≤ x ^ (b * (q - p)) :=
    Nat.le_trans (Nat.mul_le_mul_right _ hK_le) hratio_pow
  have h1 : K ^ (b * q) * x ^ (b * p) * f ^ (a * q) ≤
      K ^ (b * q) * x ^ (b * p) * f ^ (b * q) :=
    Nat.mul_le_mul_left _ hf_pow
  have h2 : K ^ (b * q) * x ^ (b * p) * f ^ (b * q) ≤ x ^ (b * q) * f ^ (b * p) := by
    conv => lhs; arg 2; rw [hsplit, Nat.pow_add]
    conv => rhs; arg 1; rw [hsplit, Nat.pow_add]
    have hL : K ^ (b * q) * x ^ (b * p) * (f ^ (b * p) * f ^ (b * (q - p))) =
        (x ^ (b * p) * f ^ (b * p)) * (K ^ (b * q) * f ^ (b * (q - p))) := by ac_rfl
    have hR : x ^ (b * p) * x ^ (b * (q - p)) * f ^ (b * p) =
        (x ^ (b * p) * f ^ (b * p)) * x ^ (b * (q - p)) := by ac_rfl
    rw [hL, hR]
    exact Nat.mul_le_mul_left _ hKf
  exact Nat.le_trans h1 h2

/-- Multiplicative inverse of `2` modulo `3^m` (`(3^m + 1) / 2`). -/
def inv2Mod3Pow (m : Nat) : Nat :=
  (3 ^ m + 1) / 2

theorem inv2Mod3Pow_spec (m : Nat) : (2 * inv2Mod3Pow m) % 3 ^ m = 1 % 3 ^ m := by
  have h3odd := tr_pow3_odd m
  have h2inv : 2 * inv2Mod3Pow m = 3 ^ m + 1 := by
    unfold inv2Mod3Pow
    omega
  rw [h2inv, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]

/-- Syracuse `3`-adic Horner recursion modulo `3^m` for `3n+1` (`+1`) and `3n-1` (`-1 ≡ 3^m - 1`). -/
def hornerSyrPlus (m : Nat) : List Nat → Nat
  | [] => 0
  | b :: rest =>
    let y := hornerSyrPlus m rest
    (inv2Mod3Pow m ^ b * (3 * y + 1)) % 3 ^ m

def hornerSyrMinus (m : Nat) : List Nat → Nat
  | [] => 0
  | b :: rest =>
    let y := hornerSyrMinus m rest
    (inv2Mod3Pow m ^ b * (3 * y + (3 ^ m - 1))) % 3 ^ m

/-- **`3n-1` Syracuse `3`-Adic Mirror Symmetry (`44B2` §3)**:
    For every `m ≥ 1` and every valuation sequence `bs`, `Z_m^- ≡ -Z_m^+ (mod 3^m)`. -/
theorem nogo13_syracuse_mirror_mod_pow3 (m : Nat) (hm : 1 ≤ m) (bs : List Nat) :
    (hornerSyrPlus m bs + hornerSyrMinus m bs) % 3 ^ m = 0 := by
  have _ := hm
  have h3pos : 0 < 3 ^ m := Nat.pow_pos (by decide)
  induction bs with
  | nil => simp [hornerSyrPlus, hornerSyrMinus]
  | cons b rest ih =>
    simp only [hornerSyrPlus, hornerSyrMinus]
    rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod]
    have hsum : inv2Mod3Pow m ^ b * (3 * hornerSyrPlus m rest + 1) +
        inv2Mod3Pow m ^ b * (3 * hornerSyrMinus m rest + (3 ^ m - 1)) =
        inv2Mod3Pow m ^ b * (3 * (hornerSyrPlus m rest + hornerSyrMinus m rest) + 3 ^ m) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    rw [← Nat.add_mod, hsum]
    have hdvd : 3 ^ m ∣ hornerSyrPlus m rest + hornerSyrMinus m rest :=
      Nat.dvd_of_mod_eq_zero ih
    rcases hdvd with ⟨q, hq⟩
    rw [hq]
    have hmul : inv2Mod3Pow m ^ b * (3 * (3 ^ m * q) + 3 ^ m) =
        3 ^ m * (inv2Mod3Pow m ^ b * (3 * q + 1)) := by
      have h1 : 3 * (3 ^ m * q) + 3 ^ m = 3 ^ m * (3 * q + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; ac_rfl
      rw [h1]; ac_rfl
    rw [hmul, Nat.mul_mod_right]

/-- `Int` extension of `T` and `TMinus`, and exact negation mirror `T_Z(-x) = -T_{-,Z}(x)`. -/
def nogo13TZ (x : Int) : Int :=
  if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def nogo13TMinusZ (x : Int) : Int :=
  if x % 2 = 0 then x / 2 else (3 * x - 1) / 2

def nogo13IterTZ : Nat → Int → Int
  | 0, x => x
  | k + 1, x => nogo13IterTZ k (nogo13TZ x)

def nogo13IterTMinusZ : Nat → Int → Int
  | 0, x => x
  | k + 1, x => nogo13IterTMinusZ k (nogo13TMinusZ x)

theorem nogo13_TZ_neg_mirror (x : Int) : nogo13TZ (-x) = -nogo13TMinusZ x := by
  unfold nogo13TZ nogo13TMinusZ
  by_cases h : x % 2 = 0
  · have hneg : (-x) % 2 = 0 := by omega
    simp [h, hneg]
    omega
  · have hneg : (-x) % 2 ≠ 0 := by omega
    simp [h, hneg]
    omega

theorem nogo13_iterTZ_neg_mirror (k : Nat) (x : Int) :
    nogo13IterTZ k (-x) = -nogo13IterTMinusZ k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [nogo13IterTZ, nogo13IterTMinusZ, nogo13_TZ_neg_mirror]
    exact ih (nogo13TMinusZ x)

theorem nogo13_rational_cycle_witnesses :
    (2 ^ 5 * 19 = 3 ^ 3 * 19 + 5 * 19) ∧
    (2 ^ 8 * 211 = 3 ^ 5 * 211 + 13 * 211) := by
  decide

/-! ## Section 3: `No-Go #14a` (`44C` Thm C1 — `110`-Tower & LTE + Legendre Prime Rank) -/

/-- Explicit `110`-tower family `m_j^{(L)} = 9^j * 8^{L - j} - 5`. -/
def towerM (L j : Nat) : Nat :=
  9 ^ j * 8 ^ (L - j) - 5

private theorem towerM_ge_of_lt {L j : Nat} (hj : j < L) :
    8 ^ L - 5 ≤ towerM L j ∧ 8 ≤ 9 ^ j * 8 ^ (L - j) := by
  have h8 : 8 ^ (L - j) = 8 * 8 ^ (L - j - 1) := by
    have hsub : L - j = (L - j - 1) + 1 := by omega
    conv => lhs; rw [hsub, Nat.pow_succ, Nat.mul_comm]
  have h9pos : 1 ≤ 9 ^ j := Nat.pow_pos (by decide)
  have h8pos : 1 ≤ 8 ^ (L - j - 1) := Nat.pow_pos (by decide)
  have hge8 : 8 ≤ 9 ^ j * 8 ^ (L - j) := by
    rw [h8]
    have : 8 ≤ 9 ^ j * (8 * 8 ^ (L - j - 1)) := by
      calc
        8 = 1 * (8 * 1) := by decide
        _ ≤ 9 ^ j * (8 * 8 ^ (L - j - 1)) :=
          Nat.mul_le_mul h9pos (Nat.mul_le_mul_left 8 h8pos)
    exact this
  have h8_le_9 : 8 ^ j ≤ 9 ^ j := Nat.pow_le_pow_left (by decide) j
  have hpow : 8 ^ L ≤ 9 ^ j * 8 ^ (L - j) := by
    have hsplit : L = j + (L - j) := by omega
    conv => lhs; rw [hsplit, Nat.pow_add]
    exact Nat.mul_le_mul_right _ h8_le_9
  exact ⟨by unfold towerM; omega, hge8⟩

theorem nogo14a_towerM_mod8_coprime30 {L j : Nat}
    (hLeven : L % 2 = 0) (hL : 2 ≤ L) (hj : j < L) :
    towerM L j % 8 = 3 ∧ towerM L j % 3 ≠ 0 ∧ towerM L j % 5 ≠ 0 ∧ 3 ≤ towerM L j := by
  have _ := hL
  have h8 : 8 ^ (L - j) = 8 * 8 ^ (L - j - 1) := by
    have hsub : L - j = (L - j - 1) + 1 := by omega
    conv => lhs; rw [hsub, Nat.pow_succ, Nat.mul_comm]
  have hge8 := (towerM_ge_of_lt hj).2
  have hmod8 : towerM L j % 8 = 3 := by
    unfold towerM
    rw [h8]
    have hmul : 9 ^ j * (8 * 8 ^ (L - j - 1)) = 8 * (9 ^ j * 8 ^ (L - j - 1)) := by ac_rfl
    rw [hmul]
    have hpos : 1 ≤ 9 ^ j * 8 ^ (L - j - 1) :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    omega
  have hmod3 : towerM L j % 3 ≠ 0 := by
    unfold towerM
    cases j with
    | zero =>
      simp only [Nat.pow_zero, Nat.one_mul, Nat.sub_zero]
      have hL2 : L = 2 * (L / 2) := by omega
      have h8pow : ∀ k : Nat, 8 ^ (2 * k) % 3 = 1 := by
        intro k
        induction k with
        | zero => decide
        | succ k ih =>
          have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
          rw [h2, Nat.pow_add, Nat.mul_mod, ih]
      have hm1 : 8 ^ L % 3 = 1 := by rw [hL2]; exact h8pow (L / 2)
      have h8ge : 8 ≤ 8 ^ L := by simpa using hge8
      omega
    | succ j' =>
      have h9div : 3 ∣ 9 ^ (j' + 1) := by
        rw [Nat.pow_succ]
        exact ⟨9 ^ j' * 3, by omega⟩
      rcases h9div with ⟨t, ht⟩
      rw [ht]
      have hmul : 3 * t * 8 ^ (L - (j' + 1)) = 3 * (t * 8 ^ (L - (j' + 1))) := by ac_rfl
      rw [hmul]
      have hge' : 8 ≤ 3 * (t * 8 ^ (L - (j' + 1))) := by
        rw [← hmul, ← ht]; exact hge8
      omega
  have hmod5 : towerM L j % 5 ≠ 0 := by
    have hp_n5 : ∀ a b : Nat, 9 ^ a * 8 ^ b % 5 ≠ 0 := by
      intro a b
      have h9 : 9 ^ a % 5 ≠ 0 := by
        induction a with
        | zero => decide
        | succ a ih =>
          rw [Nat.pow_succ, Nat.mul_mod]
          omega
      have h8' : 8 ^ b % 5 ≠ 0 := by
        induction b with
        | zero => decide
        | succ b ih =>
          rw [Nat.pow_succ, Nat.mul_mod]
          omega
      rw [Nat.mul_mod]
      have h1 : 9 ^ a % 5 = 1 ∨ 9 ^ a % 5 = 2 ∨ 9 ^ a % 5 = 3 ∨ 9 ^ a % 5 = 4 := by
        have := Nat.mod_lt (9 ^ a) (by decide : 0 < 5); omega
      have h2 : 8 ^ b % 5 = 1 ∨ 8 ^ b % 5 = 2 ∨ 8 ^ b % 5 = 3 ∨ 8 ^ b % 5 = 4 := by
        have := Nat.mod_lt (8 ^ b) (by decide : 0 < 5); omega
      rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;> simp [h1, h2]
    unfold towerM
    have := hp_n5 j (L - j)
    omega
  exact ⟨hmod8, hmod3, hmod5, by omega⟩

theorem nogo14a_towerM_step3 {L j : Nat} (hj : j + 1 < L) :
    towerM L j < iterT 1 (towerM L j) ∧
    towerM L j < iterT 2 (towerM L j) ∧
    iterT 3 (towerM L j) = towerM L (j + 1) ∧
    towerM L j < towerM L (j + 1) ∧
    2 * towerM L (j + 1) ≤ 3 * towerM L j + 1 := by
  let K := 9 ^ j * 8 ^ (L - j - 1)
  have hK : 1 ≤ K := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hm0 : towerM L j = 8 * K - 5 := by
    unfold towerM
    have h8 : 8 ^ (L - j) = 8 * 8 ^ (L - j - 1) := by
      have hsub : L - j = (L - j - 1) + 1 := by omega
      conv => lhs; rw [hsub, Nat.pow_succ, Nat.mul_comm]
    rw [h8]
    dsimp only [K]
    have : 9 ^ j * (8 * 8 ^ (L - j - 1)) = 8 * (9 ^ j * 8 ^ (L - j - 1)) := by ac_rfl
    rw [this]
  have hm1 : towerM L (j + 1) = 9 * K - 5 := by
    unfold towerM
    have h9 : 9 ^ (j + 1) = 9 * 9 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
    have hsub : L - (j + 1) = L - j - 1 := by omega
    rw [h9, hsub]
    dsimp only [K]
    ac_rfl
  have h1 : T (8 * K - 5) = 12 * K - 7 := by
    unfold T
    have hpar : (8 * K - 5) % 2 ≠ 0 := by omega
    simp [hpar]
    omega
  have h2 : T (12 * K - 7) = 18 * K - 10 := by
    unfold T
    have hpar : (12 * K - 7) % 2 ≠ 0 := by omega
    simp [hpar]
    omega
  have h3 : T (18 * K - 10) = 9 * K - 5 := by
    unfold T
    have hpar : (18 * K - 10) % 2 = 0 := by omega
    simp [hpar]
    omega
  rw [hm0, hm1]
  simp only [iterT, h1, h2, h3]
  refine ⟨by omega, by omega, trivial, by omega, by omega⟩

theorem nogo14a_towerM_bezout_gcd {L j : Nat}
    (hLeven : L % 2 = 0) (hL : 2 ≤ L) (hj : j + 1 < L) :
    8 * towerM L (j + 1) - 9 * towerM L j = 5 ∧
    Nat.gcd (towerM L j) (towerM L (j + 1)) = 1 := by
  let K := 9 ^ j * 8 ^ (L - j - 1)
  have hK : 1 ≤ K := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hm0 : towerM L j = 8 * K - 5 := by
    unfold towerM
    have h8 : 8 ^ (L - j) = 8 * 8 ^ (L - j - 1) := by
      have hsub : L - j = (L - j - 1) + 1 := by omega
      conv => lhs; rw [hsub, Nat.pow_succ, Nat.mul_comm]
    rw [h8]
    dsimp only [K]
    have : 9 ^ j * (8 * 8 ^ (L - j - 1)) = 8 * (9 ^ j * 8 ^ (L - j - 1)) := by ac_rfl
    rw [this]
  have hm1 : towerM L (j + 1) = 9 * K - 5 := by
    unfold towerM
    have h9 : 9 ^ (j + 1) = 9 * 9 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
    have hsub : L - (j + 1) = L - j - 1 := by omega
    rw [h9, hsub]
    dsimp only [K]
    ac_rfl
  have hbez : 8 * towerM L (j + 1) - 9 * towerM L j = 5 := by
    rw [hm0, hm1]; omega
  have hcop : Nat.gcd (towerM L j) (towerM L (j + 1)) = 1 := by
    let g := Nat.gcd (towerM L j) (towerM L (j + 1))
    have hg1 : g ∣ towerM L j := Nat.gcd_dvd_left _ _
    have hg2 : g ∣ towerM L (j + 1) := Nat.gcd_dvd_right _ _
    have hg5 : g ∣ 5 := by
      have hd1 : g ∣ 9 * towerM L j := Nat.dvd_trans hg1 (Nat.dvd_mul_left _ 9)
      have hd2 : g ∣ 8 * towerM L (j + 1) := Nat.dvd_trans hg2 (Nat.dvd_mul_left _ 8)
      rcases hd1 with ⟨a, ha⟩
      rcases hd2 with ⟨b, hb⟩
      refine ⟨b - a, ?_⟩
      rw [Nat.mul_sub_left_distrib, ← hb, ← ha]
      exact hbez.symm
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
    have hg_le5 : g ≤ 5 := Nat.le_of_dvd (by decide) hg5
    have hmod5 := (nogo14a_towerM_mod8_coprime30 hLeven hL (by omega : j < L)).2.2.1
    have hg_ne5 : g ≠ 5 := by
      intro heq
      rw [heq] at hg1
      rcases hg1 with ⟨q, hq⟩
      omega
    have hg_cases : g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 := by omega
    rcases hg_cases with h | h | h | h
    · exact h
    all_goals
      rw [h] at hg5
      exfalso
      revert hg5
      decide
  exact ⟨hbez, hcop⟩

theorem nogo14a_towerM_diff_id {L j d : Nat} (hjd : j + d < L) :
    8 ^ d * towerM L (j + d) + 5 * 8 ^ d = 9 ^ d * towerM L j + 5 * 9 ^ d ∧
    8 ^ d * towerM L (j + d) - 9 ^ d * towerM L j = 5 * (9 ^ d - 8 ^ d) := by
  have hge1 := (towerM_ge_of_lt (by omega : j < L)).2
  have hge2 := (towerM_ge_of_lt hjd).2
  have hm1 : towerM L j + 5 = 9 ^ j * 8 ^ (L - j) := by unfold towerM; omega
  have hm2 : towerM L (j + d) + 5 = 9 ^ (j + d) * 8 ^ (L - (j + d)) := by unfold towerM; omega
  have hcore : 8 ^ d * (towerM L (j + d) + 5) = 9 ^ d * (towerM L j + 5) := by
    rw [hm1, hm2]
    have h8exp : 8 ^ d * (9 ^ (j + d) * 8 ^ (L - (j + d))) =
        9 ^ (j + d) * (8 ^ d * 8 ^ (L - (j + d))) := by ac_rfl
    have h8sum : 8 ^ d * 8 ^ (L - (j + d)) = 8 ^ (L - j) := by
      rw [← Nat.pow_add]; congr 1; omega
    have h9sum : 9 ^ d * (9 ^ j * 8 ^ (L - j)) = 9 ^ (j + d) * 8 ^ (L - j) := by
      rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm d j]
    rw [h8exp, h8sum, h9sum]
  rw [Nat.mul_add, Nat.mul_add] at hcore
  have h89 : 8 ^ d ≤ 9 ^ d := Nat.pow_le_pow_left (by decide) d
  have h589 : 5 * 8 ^ d ≤ 5 * 9 ^ d := Nat.mul_le_mul_left 5 h89
  refine ⟨by rw [Nat.mul_comm (8 ^ d) 5, Nat.mul_comm (9 ^ d) 5] at hcore; exact hcore, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

private theorem prime_coprime_of_lt {p a : Nat} (hp : IsPrimeNat p) (ha1 : 1 ≤ a) (ha : a < p) :
    Nat.gcd p a = 1 := by
  let g := Nat.gcd p a
  have hgp : g ∣ p := Nat.gcd_dvd_left p a
  have hga : g ∣ a := Nat.gcd_dvd_right p a
  have hg_le : g ≤ a := Nat.le_of_dvd ha1 hga
  rcases hp.2 g hgp with h1 | hpeq
  · exact h1
  · omega

private theorem prime_dvd_mul {p a b : Nat} (hp : IsPrimeNat p) (hab : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    -- By Euclid's algorithm: if `p ∣ a * b` and `¬ p ∣ a`, `gcd p a = 1`, so `p ∣ b`.
    have hcop : Nat.gcd p a = 1 := by
      let g := Nat.gcd p a
      rcases hp.2 g (Nat.gcd_dvd_left p a) with h1 | hpeq
      · exact h1
      · exfalso
        have hga : g ∣ a := Nat.gcd_dvd_right p a
        rw [hpeq] at hga
        exact ha hga
    -- Pure-`Nat` Bezout via `pigeonhole_inj_surj` mod `p` on `x ↦ (a * x) % p`:
    have hp_pos : 0 < p := by have := hp.1; omega
    have hsurj : ∀ y, y < p → ∃ x, x < p ∧ (a * x) % p = y := by
      apply tr_pigeonhole_inj_surj p hp_pos (fun x => (a * x) % p) (fun _ _ => Nat.mod_lt _ hp_pos)
      intro i j hi hj heq
      suffices hle : ∀ u v, u < p → v < p → u ≤ v → (a * u) % p = (a * v) % p → u = v by
        by_cases huv : i ≤ j
        · exact hle i j hi hj huv heq
        · exact (hle j i hj hi (by omega) heq.symm).symm
      intro u v _ hv huv hmod
      have hdvd : p ∣ a * (v - u) := by
        have hm := tr_dvd_sub_of_mod_eq hp_pos (Nat.mul_le_mul_left a huv) hmod
        rwa [← Nat.mul_sub_left_distrib] at hm
      -- If `u < v`, `v - u < p` and `a * (v - u) = p * k`: use `Nat.gcd` on `(a * (v - u))`?
      -- Wait: better, show directly by induction on `a`? Even easier: `∀ c < p, c ≥ 1 → p ∣ a * c` contradiction by strong induction on `c`!
      by_cases heq_uv : u = v
      · exact heq_uv
      · exfalso
        -- Minimal `c ≥ 1` with `p ∣ a * c` cannot be `< p`!
        have hmin_ex : ∃ c, 1 ≤ c ∧ c < p ∧ p ∣ a * c := ⟨v - u, by omega, by omega, hdvd⟩
        -- Use `Nat.strongRecOn` on `c`:
        suffices hno : ∀ c : Nat, 1 ≤ c → c < p → ¬ p ∣ a * c from hno (v - u) (by omega) (by omega) hdvd
        intro c
        induction c using Nat.strongRecOn with
        | ind c ih =>
          intro hc1 hcp hdac
          -- Write `p = q * c + r` with `0 ≤ r < c`:
          have hr_lt : p % c < c := Nat.mod_lt p (by omega)
          have hr_nz : p % c ≠ 0 := by
            intro hr0
            have hcp_dvd : c ∣ p := Nat.dvd_of_mod_eq_zero hr0
            rcases hp.2 c hcp_dvd with h1 | hpeq
            · have : c = 1 := h1
              subst this
              rw [Nat.mul_one] at hdac
              exact ha hdac
            · omega
          have hp_eq : p = (p / c) * c + p % c := by
            simpa [Nat.mul_comm] using (Nat.div_add_mod p c).symm
          have hdr : p ∣ a * (p % c) := by
            rcases hdac with ⟨t, ht⟩
            have hmul_p : a * p = a * ((p / c) * c) + a * (p % c) := by
              conv => lhs; rw [hp_eq, Nat.mul_add]
            have h1 : a * ((p / c) * c) = (p / c) * (p * t) := by
              have : a * ((p / c) * c) = (p / c) * (a * c) := by ac_rfl
              rw [this, ht]
            rw [h1] at hmul_p
            have hsub : p * a - p * ((p / c) * t) = a * (p % c) := by
              have ha1 : a * p = p * a := by ac_rfl
              have ha2 : (p / c) * (p * t) = p * ((p / c) * t) := by ac_rfl
              omega
            refine ⟨a - (p / c) * t, ?_⟩
            rw [Nat.mul_sub_left_distrib, hsub]
          exact ih (p % c) hr_lt (Nat.pos_of_ne_zero hr_nz) (Nat.lt_trans hr_lt hcp) hdr
    have hp2 : 2 ≤ p := hp.1
    obtain ⟨x, _, hx⟩ := hsurj 1 (by omega)
    have hdvd_ax1 : p ∣ a * x - 1 := by
      have : (a * x) % p = 1 := hx
      have hpos : 1 ≤ a * x := by
        cases hax : a * x with
        | zero => rw [hax] at this; simp at this
        | succ _ => omega
      exact ⟨(a * x) / p, by
        have := Nat.div_add_mod (a * x) p
        rw [hx] at this
        omega⟩
    have hax1 : 1 ≤ a * x := by
      cases hax : a * x with
      | zero => rw [hax] at hx; simp at hx
      | succ _ => omega
    have hEq : b * (a * x - 1) + b = (a * b) * x := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      have hle : b ≤ b * (a * x) := Nat.le_mul_of_pos_right b hax1
      have ha1 : b * (a * x) = a * b * x := by ac_rfl
      omega
    rcases hab with ⟨t, ht⟩
    rcases hdvd_ax1 with ⟨s, hs⟩
    refine ⟨t * x - b * s, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    have h1 : p * (t * x) = (a * b) * x := by rw [← Nat.mul_assoc, ← ht]
    have h2 : p * (b * s) = b * (p * s) := by ac_rfl
    rw [h1, h2, ← hs]
    omega

private theorem prime_dvd_pow {p a k : Nat} (hp : IsPrimeNat p) (h : p ∣ a ^ k) : p ∣ a := by
  induction k with
  | zero =>
    simp at h
    rcases h with ⟨q, hq⟩
    have := hp.1
    omega
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rcases prime_dvd_mul hp h with ha | hk
    · exact ih ha
    · exact hk

private theorem prime_pow_dvd_of_dvd_mul_coprime {p q : Nat} (hp : IsPrimeNat p) (hq : ¬ p ∣ q) :
    ∀ v y : Nat, p ^ v ∣ y * q → p ^ v ∣ y := by
  intro v
  induction v with
  | zero => intro y _; exact Nat.one_dvd y
  | succ v ih =>
    intro y h
    have hy : p ∣ y := by
      have hp1 : p ∣ y * q := Nat.dvd_trans ⟨p ^ v, by rw [Nat.pow_succ, Nat.mul_comm]⟩ h
      rcases prime_dvd_mul hp hp1 with ha | hb
      · exact ha
      · exact absurd hb hq
    rcases hy with ⟨y', hy'⟩
    have hnext : p ^ v ∣ y' * q := by
      rcases h with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      rw [hy', Nat.pow_succ] at ht
      have hL : p * y' * q = p * (y' * q) := by ac_rfl
      have hR : p ^ v * p * t = p * (p ^ v * t) := by ac_rfl
      rw [hL, hR] at ht
      exact Nat.eq_of_mul_eq_mul_left (by have := hp.1; omega) ht
    rcases ih y' hnext with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [hy', ht, Nat.pow_succ]; ac_rfl

/-- Fuel-bounded `p`-adic valuation `v_p(n)`. -/
def padicValAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, p, n =>
    if p ≤ 1 ∨ n = 0 ∨ n % p ≠ 0 then 0
    else 1 + padicValAux fuel p (n / p)

def nogo14aPadicVal (p n : Nat) : Nat :=
  padicValAux n p n

private theorem padicValAux_eq_of_ge {p n : Nat} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    ∀ fuel : Nat, n ≤ fuel → padicValAux fuel p n = nogo14aPadicVal p n := by
  suffices h : ∀ fuel1 fuel2 n : Nat, 1 ≤ n → n ≤ fuel1 → n ≤ fuel2 →
      padicValAux fuel1 p n = padicValAux fuel2 p n by
    intro fuel hle
    exact h fuel n n hn hle (Nat.le_refl n)
  intro fuel1
  induction fuel1 with
  | zero => intro fuel2 n hn hle1 _; omega
  | succ f1 ih =>
    intro fuel2 n hn hle1 hle2
    cases fuel2 with
    | zero => omega
    | succ f2 =>
      simp only [padicValAux]
      have hnp : ¬ (p ≤ 1 ∨ n = 0 ∨ n % p ≠ 0) ↔ n % p = 0 := by omega
      by_cases hmod : n % p = 0
      · have hcond : ¬ (p ≤ 1 ∨ n = 0 ∨ n % p ≠ 0) := by omega
        simp only [hcond, ↓reduceIte]
        have hdiv_pos : 1 ≤ n / p := by
          have : p ≤ n := Nat.le_of_dvd hn (Nat.dvd_of_mod_eq_zero hmod)
          exact tr_div_pos this (by omega)
        have hdiv_lt : n / p < n := Nat.div_lt_self hn hp
        congr 1
        exact ih f2 (n / p) hdiv_pos (by omega) (by omega)
      · have hcond : p ≤ 1 ∨ n = 0 ∨ n % p ≠ 0 := Or.inr (Or.inr hmod)
        simp [hcond]

private theorem padicVal_pow_dvd {p n : Nat} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    p ^ nogo14aPadicVal p n ∣ n ∧ ¬ p ^ (nogo14aPadicVal p n + 1) ∣ n := by
  suffices h : ∀ fuel n : Nat, 1 ≤ n → n ≤ fuel →
      p ^ padicValAux fuel p n ∣ n ∧ ¬ p ^ (padicValAux fuel p n + 1) ∣ n from
    h n n hn (Nat.le_refl n)
  intro fuel
  induction fuel with
  | zero => intro n hn hle; omega
  | succ fuel ih =>
    intro n hn hle
    simp only [padicValAux]
    by_cases hmod : n % p = 0
    · have hcond : ¬ (p ≤ 1 ∨ n = 0 ∨ n % p ≠ 0) := by omega
      simp only [hcond, ↓reduceIte]
      have hn_eq : n = p * (n / p) := by
        have := Nat.div_add_mod n p
        rw [hmod] at this
        omega
      have hdiv_pos : 1 ≤ n / p := tr_div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mod_eq_zero hmod)) (by omega)
      have hdiv_lt : n / p < n := Nat.div_lt_self hn hp
      obtain ⟨hd1, hd2⟩ := ih (n / p) hdiv_pos (by omega)
      have hadd : 1 + padicValAux fuel p (n / p) = padicValAux fuel p (n / p) + 1 := by omega
      rw [hadd]
      constructor
      · rcases hd1 with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        calc
          n = p * (n / p) := hn_eq
          _ = p * (p ^ padicValAux fuel p (n / p) * t) := by conv => lhs; rw [ht]
          _ = p ^ (padicValAux fuel p (n / p) + 1) * t := by rw [Nat.pow_succ]; ac_rfl
      · intro hdvd
        apply hd2
        rcases hdvd with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        have hmul_eq : p * (n / p) = p * (p ^ (padicValAux fuel p (n / p) + 1) * t) := by
          calc
            p * (n / p) = n := hn_eq.symm
            _ = p ^ (padicValAux fuel p (n / p) + 1 + 1) * t := ht
            _ = p * (p ^ (padicValAux fuel p (n / p) + 1) * t) := by rw [Nat.pow_succ]; ac_rfl
        exact Nat.eq_of_mul_eq_mul_left (by omega) hmul_eq
    · have hcond : p ≤ 1 ∨ n = 0 ∨ n % p ≠ 0 := Or.inr (Or.inr hmod)
      simp only [hcond, ↓reduceIte, Nat.pow_zero, Nat.one_dvd, Nat.zero_add, Nat.pow_one, true_and]
      intro hdvd
      exact hmod (Nat.mod_eq_zero_of_dvd hdvd)

private theorem padicVal_eq_of_pow_dvd {p n v : Nat} (hp : 2 ≤ p) (hn : 1 ≤ n)
    (h1 : p ^ v ∣ n) (h2 : ¬ p ^ (v + 1) ∣ n) : nogo14aPadicVal p n = v := by
  obtain ⟨ha, hb⟩ := padicVal_pow_dvd hp hn
  by_cases hlt : nogo14aPadicVal p n < v
  · exfalso; apply hb
    exact Nat.dvd_trans (Nat.pow_dvd_pow p (by omega : nogo14aPadicVal p n + 1 ≤ v)) h1
  · by_cases hgt : v < nogo14aPadicVal p n
    · exfalso; apply h2
      exact Nat.dvd_trans (Nat.pow_dvd_pow p hgt) ha
    · omega

private theorem padicVal_le_of_not_dvd {p n v : Nat} (hp : 2 ≤ p) (hn : 1 ≤ n)
    (hnot : ¬ p ^ (v + 1) ∣ n) : nogo14aPadicVal p n ≤ v := by
  obtain ⟨ha, _⟩ := padicVal_pow_dvd hp hn
  by_cases hle : nogo14aPadicVal p n ≤ v
  · exact hle
  · exfalso
    apply hnot
    exact Nat.dvd_trans (Nat.pow_dvd_pow p (by omega : v + 1 ≤ nogo14aPadicVal p n)) ha

private theorem ge_padicVal_of_pow_dvd {p n v : Nat} (hp : 2 ≤ p) (hn : 1 ≤ n)
    (hdvd : p ^ v ∣ n) : v ≤ nogo14aPadicVal p n := by
  obtain ⟨_, hb⟩ := padicVal_pow_dvd hp hn
  by_cases hle : v ≤ nogo14aPadicVal p n
  · exact hle
  · exfalso
    apply hb
    exact Nat.dvd_trans (Nat.pow_dvd_pow p (by omega : nogo14aPadicVal p n + 1 ≤ v)) hdvd

private theorem padicVal_mul {p a b : Nat} (hp : IsPrimeNat p) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    nogo14aPadicVal p (a * b) = nogo14aPadicVal p a + nogo14aPadicVal p b := by
  have hp2 : 2 ≤ p := hp.1
  let va := nogo14aPadicVal p a
  let vb := nogo14aPadicVal p b
  obtain ⟨ha1, ha2⟩ := padicVal_pow_dvd hp2 ha
  obtain ⟨hb1, hb2⟩ := padicVal_pow_dvd hp2 hb
  apply padicVal_eq_of_pow_dvd hp2 (Nat.mul_pos ha hb)
  · rcases ha1 with ⟨qa, hqa⟩
    rcases hb1 with ⟨qb, hqb⟩
    refine ⟨qa * qb, ?_⟩
    calc
      a * b = (p ^ va * qa) * (p ^ vb * qb) := by rw [hqa, hqb]
      _ = p ^ (va + vb) * (qa * qb) := by rw [Nat.pow_add]; ac_rfl
  · intro hdvd
    rcases ha1 with ⟨qa, hqa⟩
    rcases hb1 with ⟨qb, hqb⟩
    have hqa_n : ¬ p ∣ qa := by
      intro h
      apply ha2
      rcases h with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      calc
        a = p ^ va * qa := hqa
        _ = p ^ va * (p * t) := by rw [ht]
        _ = p ^ (va + 1) * t := by rw [Nat.pow_succ]; ac_rfl
    have hqb_n : ¬ p ∣ qb := by
      intro h
      apply hb2
      rcases h with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      calc
        b = p ^ vb * qb := hqb
        _ = p ^ vb * (p * t) := by rw [ht]
        _ = p ^ (vb + 1) * t := by rw [Nat.pow_succ]; ac_rfl
    have hqab_n : ¬ p ∣ qa * qb := by
      intro h
      rcases prime_dvd_mul hp h with h1 | h2
      · exact hqa_n h1
      · exact hqb_n h2
    rcases hdvd with ⟨t, ht⟩
    have ht' : p ^ (va + vb) * (qa * qb) = p ^ (va + vb) * (p * t) := by
      calc
        p ^ (va + vb) * (qa * qb) = (p ^ va * qa) * (p ^ vb * qb) := by rw [Nat.pow_add]; ac_rfl
        _ = a * b := by rw [← hqa, ← hqb]
        _ = p ^ (va + vb + 1) * t := ht
        _ = p ^ (va + vb) * (p * t) := by rw [Nat.pow_succ]; ac_rfl
    have heq := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < p)) ht'
    exact hqab_n ⟨t, heq⟩

private theorem padicVal_eq_zero_of_not_dvd {p n : Nat} (hp : 2 ≤ p) (hn : 1 ≤ n) (h : ¬ p ∣ n) :
    nogo14aPadicVal p n = 0 := by
  apply padicVal_eq_of_pow_dvd hp hn (by simp)
  simpa using h

/-- Geometric sum `∑_{i=0}^{k-1} X^{k-1-i} * Y^i`. -/
private def trGeomSum (X Y : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => X * trGeomSum X Y k + Y ^ k

private theorem trGeomSum_mul_sub (X Y k : Nat) (hXY : Y ≤ X) :
    (X - Y) * trGeomSum X Y k = X ^ k - Y ^ k := by
  induction k with
  | zero => simp [trGeomSum]
  | succ k ih =>
    simp only [trGeomSum, Nat.mul_add]
    have h1 : (X - Y) * (X * trGeomSum X Y k) = X * ((X - Y) * trGeomSum X Y k) := by ac_rfl
    rw [h1, ih]
    have hpow : Y ^ k ≤ X ^ k := Nat.pow_le_pow_left hXY k
    have hmul_sub : X * (X ^ k - Y ^ k) + (X - Y) * Y ^ k = X ^ (k + 1) - Y ^ (k + 1) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib, Nat.pow_succ X k, Nat.pow_succ Y k,
        Nat.mul_comm X (X ^ k), Nat.mul_comm Y (Y ^ k)]
      have ha : X * Y ^ k ≤ X ^ k * X := by
        rw [Nat.mul_comm (X ^ k) X]
        exact Nat.mul_le_mul_left X hpow
      have hb : Y ^ k * Y ≤ X * Y ^ k := by
        rw [Nat.mul_comm (Y ^ k) Y]
        exact Nat.mul_le_mul_right (Y ^ k) hXY
      omega
    exact hmul_sub

private theorem geomSum_mod_sq (Y t p k : Nat) (hp : 1 ≤ p) :
    (2 * Y * trGeomSum (Y + p * t) Y k) % (p * p) =
      (2 * k * Y ^ k + k * (k - 1) * (p * t) * Y ^ (k - 1)) % (p * p) := by
  have hp2 : 0 < p * p := Nat.mul_pos hp hp
  induction k with
  | zero => simp [trGeomSum]
  | succ k ih =>
    simp only [trGeomSum]
    have hL : 2 * Y * ((Y + p * t) * trGeomSum (Y + p * t) Y k + Y ^ k) =
        (Y + p * t) * (2 * Y * trGeomSum (Y + p * t) Y k) + 2 * Y ^ (k + 1) := by
      rw [Nat.mul_add, Nat.pow_succ]
      ac_rfl
    rw [hL, Nat.add_mod, Nat.mul_mod (Y + p * t), ih, ← Nat.mul_mod (Y + p * t), ← Nat.add_mod]
    have hmod_zero : (k * (k - 1) * (p * t) * (p * t) * Y ^ (k - 1)) % (p * p) = 0 := by
      have hfac : k * (k - 1) * (p * t) * (p * t) * Y ^ (k - 1) =
          (p * p) * (k * (k - 1) * t * t * Y ^ (k - 1)) := by ac_rfl
      rw [hfac, Nat.mul_mod_right]
    have hpow_k : Y * Y ^ (k - 1) = if k = 0 then Y else Y ^ k := by
      cases k with
      | zero => simp
      | succ k' => simp [Nat.pow_succ, Nat.mul_comm]
    cases k with
    | zero =>
      simp
    | succ k' =>
      have hYk : Y * Y ^ k' = Y ^ (k' + 1) := by conv => rhs; rw [Nat.pow_succ, Nat.mul_comm]
      have hexpand : (Y + p * t) * (2 * (k' + 1) * Y ^ (k' + 1) +
            (k' + 1) * k' * (p * t) * Y ^ k') + 2 * Y ^ (k' + 2) =
          (2 * (k' + 2) * Y ^ (k' + 2) + (k' + 2) * (k' + 1) * (p * t) * Y ^ (k' + 1)) +
            ((k' + 1) * k' * (p * t) * (p * t) * Y ^ k') := by
        have hY2 : Y * Y ^ (k' + 1) = Y ^ (k' + 2) := by conv => rhs; rw [Nat.pow_succ, Nat.mul_comm]
        have h1 : (Y + p * t) * (2 * (k' + 1) * Y ^ (k' + 1) + (k' + 1) * k' * (p * t) * Y ^ k') =
            2 * (k' + 1) * (Y * Y ^ (k' + 1)) + (k' + 1) * k' * (p * t) * (Y * Y ^ k') +
            2 * (k' + 1) * (p * t) * Y ^ (k' + 1) + (k' + 1) * k' * (p * t) * (p * t) * Y ^ k' := by
          rw [Nat.add_mul Y (p * t), Nat.mul_add Y, Nat.mul_add (p * t)]
          ac_rfl
        rw [h1, hY2, hYk]
        have hcomb1 : 2 * (k' + 1) * Y ^ (k' + 2) + 2 * Y ^ (k' + 2) =
            2 * (k' + 2) * Y ^ (k' + 2) := by
          have h2k : 2 * (k' + 1) + 2 = 2 * (k' + 2) := by omega
          calc
            2 * (k' + 1) * Y ^ (k' + 2) + 2 * Y ^ (k' + 2) =
                2 * (k' + 1) * Y ^ (k' + 2) + 1 * (2 * Y ^ (k' + 2)) := by rw [Nat.one_mul]
            _ = (2 * (k' + 1) + 2) * Y ^ (k' + 2) := by
                rw [Nat.add_mul]; ac_rfl
            _ = 2 * (k' + 2) * Y ^ (k' + 2) := by rw [h2k]
        have hcomb2 : (k' + 1) * k' * (p * t) * Y ^ (k' + 1) +
            2 * (k' + 1) * (p * t) * Y ^ (k' + 1) =
            (k' + 2) * (k' + 1) * (p * t) * Y ^ (k' + 1) := by
          have hk12 : (k' + 1) * k' + 2 * (k' + 1) = (k' + 2) * (k' + 1) := by
            rw [Nat.mul_comm 2 (k' + 1), ← Nat.mul_add, Nat.add_comm k' 2, Nat.mul_comm]
          have hL1 : (k' + 1) * k' * (p * t) * Y ^ (k' + 1) =
              ((k' + 1) * k') * ((p * t) * Y ^ (k' + 1)) := by ac_rfl
          have hL2 : 2 * (k' + 1) * (p * t) * Y ^ (k' + 1) =
              (2 * (k' + 1)) * ((p * t) * Y ^ (k' + 1)) := by ac_rfl
          have hR1 : (k' + 2) * (k' + 1) * (p * t) * Y ^ (k' + 1) =
              ((k' + 2) * (k' + 1)) * ((p * t) * Y ^ (k' + 1)) := by ac_rfl
          rw [hL1, hL2, ← Nat.add_mul, hk12, ← hR1]
        have hfinal : 2 * (k' + 1) * Y ^ (k' + 2) + (k' + 1) * k' * (p * t) * Y ^ (k' + 1) +
              2 * (k' + 1) * (p * t) * Y ^ (k' + 1) + (k' + 1) * k' * (p * t) * (p * t) * Y ^ k' +
              2 * Y ^ (k' + 2) =
            (2 * (k' + 1) * Y ^ (k' + 2) + 2 * Y ^ (k' + 2)) +
              ((k' + 1) * k' * (p * t) * Y ^ (k' + 1) + 2 * (k' + 1) * (p * t) * Y ^ (k' + 1)) +
              (k' + 1) * k' * (p * t) * (p * t) * Y ^ k' := by ac_rfl
        rw [hfinal, hcomb1, hcomb2]
      have hexpand_mod := congrArg (· % (p * p)) hexpand
      dsimp only at hexpand_mod
      have hzero' : ((k' + 1) * k' * (p * t) * (p * t) * Y ^ k') % (p * p) = 0 := by
        have hfac : (k' + 1) * k' * (p * t) * (p * t) * Y ^ k' =
            (p * p) * ((k' + 1) * k' * t * t * Y ^ k') := by ac_rfl
        rw [hfac, Nat.mul_mod_right]
      (conv at hexpand_mod => rhs; rw [Nat.add_mod, hzero', Nat.add_zero, Nat.mod_mod])
      simpa using hexpand_mod

/-- **Pure-`Nat` Odd-Prime LTE Upper Bound**:
    For prime `p ≥ 3`, `A > B ≥ 1` with `p ∣ (A - B)` and `¬ p ∣ B`, and all `q ≥ 1`,
    `v_p(A^q - B^q) ≤ v_p(A - B) + v_p(q)`. -/
private theorem lte_odd_prime_le {p : Nat} (hp : IsPrimeNat p) (hp3 : 3 ≤ p) :
    ∀ q A B : Nat, 1 ≤ q → 1 ≤ B → B < A → p ∣ (A - B) → ¬ p ∣ B →
      nogo14aPadicVal p (A ^ q - B ^ q) ≤ nogo14aPadicVal p (A - B) + nogo14aPadicVal p q := by
  intro q
  induction q using Nat.strongRecOn with
  | ind q ih =>
    intro A B hq hB hBA hdvd hBn
    have hp2 : 2 ≤ p := hp.1
    have hAB_pos : 1 ≤ A - B := by omega
    have hpow_lt : B ^ q < A ^ q := tr_pow_lt_pow_left hBA hq
    have hAqBq_pos : 1 ≤ A ^ q - B ^ q := by omega
    have hsplit : A ^ q - B ^ q = (A - B) * trGeomSum A B q := (trGeomSum_mul_sub A B q (by omega)).symm
    have hgs_pos : 1 ≤ trGeomSum A B q := by
      cases hgs : trGeomSum A B q with
      | zero => rw [hgs, Nat.mul_zero] at hsplit; omega
      | succ _ => omega
    rw [hsplit, padicVal_mul hp hAB_pos hgs_pos]
    by_cases hqp : p ∣ q
    · rcases hqp with ⟨q', hq'⟩
      have hq'_pos : 1 ≤ q' := by
        cases q' with
        | zero => simp at hq'; omega
        | succ _ => omega
      have hq'_lt : q' < q := by
        have : q = p * q' := hq'
        have : 1 * q' < p * q' := Nat.mul_lt_mul_of_pos_right (by omega) hq'_pos
        omega
      -- Write `A^q - B^q = (A^q')^p - (B^q')^p`.
      have hih := ih q' hq'_lt A B hq'_pos hB hBA hdvd hBn
      have hAq'Bq'_lt : B ^ q' < A ^ q' := tr_pow_lt_pow_left hBA hq'_pos
      have hAq'Bq'_pos : 1 ≤ A ^ q' - B ^ q' := by omega
      have hBq'_pos : 1 ≤ B ^ q' := Nat.pow_pos hB
      have hBq'_n : ¬ p ∣ B ^ q' := fun h => hBn (prime_dvd_pow hp h)
      have hdvd' : p ∣ A ^ q' - B ^ q' := by
        rw [← trGeomSum_mul_sub A B q' (by omega)]
        exact Nat.dvd_trans hdvd (Nat.dvd_mul_right (A - B) _)
      -- Show `nogo14aPadicVal p (trGeomSum (A^q') (B^q') p) ≤ 1`:
      let X := A ^ q'
      let Y := B ^ q'
      rcases hdvd' with ⟨t, ht⟩
      have hX_eq : X = Y + p * t := by omega
      have hgs_p_pos : 1 ≤ trGeomSum X Y p := by
        have hp_gs := trGeomSum_mul_sub X Y p (by omega)
        have hltp : Y ^ p < X ^ p := tr_pow_lt_pow_left hAq'Bq'_lt (by omega)
        cases hg : trGeomSum X Y p with
        | zero => rw [hg, Nat.mul_zero] at hp_gs; omega
        | succ _ => omega
      have hmod_sq := geomSum_mod_sq Y t p p (by omega)
      rw [← hX_eq] at hmod_sq
      have hpp_zero : (p * (p - 1) * (p * t) * Y ^ (p - 1)) % (p * p) = 0 := by
        have hfac : p * (p - 1) * (p * t) * Y ^ (p - 1) =
            (p * p) * ((p - 1) * t * Y ^ (p - 1)) := by ac_rfl
        rw [hfac, Nat.mul_mod_right]
      rw [Nat.add_mod, hpp_zero, Nat.add_zero, Nat.mod_mod] at hmod_sq
      have hnot_pp : ¬ p * p ∣ trGeomSum X Y p := by
        intro hd
        have hzero : (2 * Y * trGeomSum X Y p) % (p * p) = 0 := by
          rcases hd with ⟨s, hs⟩
          rw [hs]
          have hfac : 2 * Y * (p * p * s) = (p * p) * (2 * Y * s) := by ac_rfl
          rw [hfac, Nat.mul_mod_right]
        rw [hzero] at hmod_sq
        have hd_2pYp : p * p ∣ 2 * p * Y ^ p := Nat.dvd_of_mod_eq_zero hmod_sq.symm
        rcases hd_2pYp with ⟨s, hs⟩
        have hp_dvd_2Yp : p ∣ 2 * Y ^ p := by
          refine ⟨s, ?_⟩
          have h1 : 2 * p * Y ^ p = p * (2 * Y ^ p) := by ac_rfl
          have h2 : p * p * s = p * (p * s) := by ac_rfl
          rw [h1, h2] at hs
          exact Nat.eq_of_mul_eq_mul_left (by omega) hs
        rcases prime_dvd_mul hp hp_dvd_2Yp with h2 | hYp
        · have := Nat.le_of_dvd (by decide) h2; omega
        · exact hBq'_n (prime_dvd_pow hp hYp)
      have hgs_p_le1 : nogo14aPadicVal p (trGeomSum X Y p) ≤ 1 := by
        apply padicVal_le_of_not_dvd hp2 hgs_p_pos
        simpa [Nat.pow_two] using hnot_pp
      have hpow_p : A ^ q - B ^ q = (X - Y) * trGeomSum X Y p := by
        rw [hq', Nat.mul_comm p q', Nat.pow_mul, Nat.pow_mul]
        exact (trGeomSum_mul_sub X Y p (by omega)).symm
      have hval_main : nogo14aPadicVal p (A ^ q - B ^ q) ≤ nogo14aPadicVal p (A ^ q' - B ^ q') + 1 := by
        rw [hpow_p, padicVal_mul hp hAq'Bq'_pos hgs_p_pos]
        dsimp only [X, Y] at hgs_p_le1 ⊢
        omega
      have hval_q : nogo14aPadicVal p q = 1 + nogo14aPadicVal p q' := by
        rw [hq', padicVal_mul hp (by omega : 1 ≤ p) (by omega)]
        have hvp : nogo14aPadicVal p p = 1 :=
          padicVal_eq_of_pow_dvd hp2 (by omega) (by rw [Nat.pow_one]; exact Nat.dvd_refl p) (by
            intro hd
            have : p * p ≤ p := Nat.le_of_dvd (by omega) (by simpa [Nat.pow_two] using hd)
            have : 2 * p ≤ p := Nat.le_trans (Nat.mul_le_mul_right p (by omega : 2 ≤ p)) this
            omega)
        omega
      have hval_all : nogo14aPadicVal p (A - B) + nogo14aPadicVal p (trGeomSum A B q) = nogo14aPadicVal p (A ^ q - B ^ q) := by
        rw [hsplit, padicVal_mul hp hAB_pos hgs_pos]
      omega
    · -- `¬ p ∣ q`: show `¬ p ∣ trGeomSum A B q`
      have hnot_gs : ¬ p ∣ trGeomSum A B q := by
        intro hgs_dvd
        have hmod_1 : ∀ k : Nat, (trGeomSum A B k) % p = (k * B ^ (k - 1)) % p := by
          intro k
          induction k with
          | zero => simp [trGeomSum]
          | succ k' ihk =>
            simp only [trGeomSum]
            rcases hdvd with ⟨t, ht⟩
            have hAB_eq : A = B + p * t := by omega
            cases k' with
            | zero => simp [trGeomSum]
            | succ k'' =>
              simp only [Nat.add_sub_cancel] at ihk
              have hA_mod : A % p = B % p := by
                rw [hAB_eq, Nat.add_mul_mod_self_left]
              rw [Nat.add_mod, Nat.mul_mod A, hA_mod, ihk, ← Nat.mul_mod B, ← Nat.add_mod]
              have hBk : B * ((k'' + 1) * B ^ k'') = (k'' + 1) * B ^ (k'' + 1) := by
                conv => rhs; rw [Nat.pow_succ]
                ac_rfl
              rw [hBk]
              have hsum : (k'' + 1) * B ^ (k'' + 1) + B ^ (k'' + 1) = (k'' + 2) * B ^ (k'' + 1) := by
                (conv => lhs; arg 2; rw [← Nat.one_mul (B ^ (k'' + 1))])
                rw [← Nat.add_mul]
              rw [hsum]
              have h11 : k'' + 1 + 1 = k'' + 2 := by omega
              have hsub : k'' + 1 + 1 - 1 = k'' + 1 := by omega
              rw [h11, hsub]
        have hzero : (trGeomSum A B q) % p = 0 := Nat.mod_eq_zero_of_dvd hgs_dvd
        rw [hmod_1 q] at hzero
        have hd_qB : p ∣ q * B ^ (q - 1) := Nat.dvd_of_mod_eq_zero hzero
        rcases prime_dvd_mul hp hd_qB with hq_dvd | hB_dvd
        · exact hqp hq_dvd
        · exact hBn (prime_dvd_pow hp hB_dvd)
      have hgs_zero : nogo14aPadicVal p (trGeomSum A B q) = 0 :=
        padicVal_eq_zero_of_not_dvd hp2 hgs_pos hnot_gs
      omega

/-- Sum of `nogo14aPadicVal p t` for `1 ≤ t ≤ T`. -/
def sumPadicVal (p : Nat) : Nat → Nat
  | 0 => 0
  | T + 1 => sumPadicVal p T + nogo14aPadicVal p (T + 1)

private def sumDivPows (p T : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumDivPows p T k + T / p ^ (k + 1)

private def countDivPows (p n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => countDivPows p n k + if p ^ (k + 1) ∣ n then 1 else 0

private theorem padicVal_eq_countDivPows {p n K : Nat} (hp : 2 ≤ p) (hn : 1 ≤ n) (hK : n < p ^ (K + 1)) :
    nogo14aPadicVal p n = countDivPows p n K := by
  have hlt : nogo14aPadicVal p n ≤ K := by
    apply padicVal_le_of_not_dvd hp hn
    intro hd
    have := Nat.le_of_dvd hn hd
    omega
  have hcount : ∀ m : Nat, nogo14aPadicVal p n ≤ m → countDivPows p n m = nogo14aPadicVal p n := by
    intro m
    induction m with
    | zero =>
      intro hm
      have : nogo14aPadicVal p n = 0 := by omega
      simp [countDivPows, this]
    | succ m ih =>
      intro hm
      simp only [countDivPows]
      by_cases hle : nogo14aPadicVal p n ≤ m
      · rw [ih hle]
        have hnot : ¬ p ^ (m + 1) ∣ n := by
          intro hd
          have := ge_padicVal_of_pow_dvd hp hn hd
          omega
        simp [hnot]
      · have heq : nogo14aPadicVal p n = m + 1 := by omega
        have hd : p ^ (m + 1) ∣ n := by
          rw [← heq]
          exact (padicVal_pow_dvd hp hn).1
        simp only [hd, ↓reduceIte]
        have hrec : ∀ a : Nat, a ≤ m + 1 → countDivPows p n a = a := by
          intro a ha
          induction a with
          | zero => simp [countDivPows]
          | succ a iha =>
            simp only [countDivPows, iha (by omega)]
            have hda : p ^ (a + 1) ∣ n := Nat.dvd_trans (Nat.pow_dvd_pow p ha) hd
            simp [hda]
        rw [hrec m (by omega)]
        omega
  exact (hcount K hlt).symm

private theorem div_succ_eq_add_ite (T M : Nat) (hM : 2 ≤ M) :
    (T + 1) / M = T / M + if M ∣ (T + 1) then 1 else 0 := by
  by_cases hd : M ∣ (T + 1)
  · simp only [hd, ↓reduceIte]
    rcases hd with ⟨q, hq⟩
    have hq1 : 1 ≤ q := by
      cases q with
      | zero => simp at hq
      | succ _ => omega
    have h1 : (T + 1) / M = q := by rw [hq, Nat.mul_div_cancel_left _ (by omega)]
    have hT_eq : T = M * (q - 1) + (M - 1) := by
      have : M * q = M * (q - 1) + M := by
        have : q = (q - 1) + 1 := by omega
        conv => lhs; rw [this, Nat.mul_add, Nat.mul_one]
      omega
    have h2 : T / M = q - 1 := by
      rw [hT_eq, Nat.mul_add_div (by omega : 0 < M), Nat.div_eq_of_lt (by omega : M - 1 < M)]
      omega
    omega
  · simp only [hd, ↓reduceIte, Nat.add_zero]
    have hrem : (T + 1) % M ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
    have hT_eq : T = M * (T / M) + T % M := by
      simpa [Nat.mul_comm] using (Nat.div_add_mod T M).symm
    have hlt : T % M + 1 < M := by
      have := Nat.mod_lt T (by omega : 0 < M)
      by_cases heq : T % M + 1 = M
      · exfalso; apply hrem
        have : T + 1 = M * (T / M + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        rw [this, Nat.mul_mod_right]
      · omega
    have : (T + 1) / M = T / M := by
      have : T + 1 = M * (T / M) + (T % M + 1) := by omega
      rw [this, Nat.mul_add_div (by omega : 0 < M), Nat.div_eq_of_lt hlt, Nat.add_zero]
    exact this

private theorem sumDivPows_succ (p T K : Nat) (hp : 2 ≤ p) :
    sumDivPows p (T + 1) K = sumDivPows p T K + countDivPows p (T + 1) K := by
  induction K with
  | zero => simp [sumDivPows, countDivPows]
  | succ K ih =>
    simp only [sumDivPows, countDivPows, ih]
    have hM : 2 ≤ p ^ (K + 1) := by
      have h1 : 2 ≤ p ^ 1 := by simp [hp]
      exact Nat.le_trans h1 (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ K + 1))
    rw [div_succ_eq_add_ite T (p ^ (K + 1)) hM]
    omega

private theorem sumPadicVal_le_sumDivPows (p : Nat) (hp : 2 ≤ p) :
    ∀ T K : Nat, T ≤ K → sumPadicVal p T ≤ sumDivPows p T K := by
  intro T
  induction T with
  | zero =>
    intro K _
    simp [sumPadicVal]
  | succ T ih =>
    intro K hTK
    have hK_lt : T + 1 < p ^ (K + 1) := by
      have h1 : T + 1 < 2 ^ (T + 2) := by
        suffices hpow : ∀ m : Nat, m < 2 ^ (m + 1) from hpow (T + 1)
        intro m
        induction m with
        | zero => decide
        | succ m ihm => rw [Nat.pow_succ]; omega
      have h2 : 2 ^ (T + 2) ≤ p ^ (K + 1) := by
        have hle1 : 2 ^ (T + 2) ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have hle2 : 2 ^ (K + 1) ≤ p ^ (K + 1) := Nat.pow_le_pow_left hp (K + 1)
        exact Nat.le_trans hle1 hle2
      omega
    have hval := padicVal_eq_countDivPows hp (by omega : 1 ≤ T + 1) hK_lt
    have hih := ih K (by omega)
    rw [sumPadicVal, sumDivPows_succ p T K hp, hval]
    omega

private theorem legendre_sumDivPows_bound (p T K : Nat) (hp : 2 ≤ p) :
    (p - 1) * sumDivPows p T K + T / p ^ K ≤ T := by
  induction K with
  | zero => simp [sumDivPows]
  | succ K ih =>
    simp only [sumDivPows, Nat.mul_add]
    have hp_pos : 0 < p := by omega
    have hpk_pos : 0 < p ^ K := Nat.pow_pos hp_pos
    have hstep : p * (T / p ^ (K + 1)) ≤ T / p ^ K := by
      apply (Nat.le_div_iff_mul_le hpk_pos).mpr
      have h1 : p * (T / p ^ (K + 1)) * p ^ K = (T / p ^ (K + 1)) * p ^ (K + 1) := by
        rw [Nat.pow_succ]; ac_rfl
      rw [h1, Nat.mul_comm]
      exact Nat.mul_div_le T (p ^ (K + 1))
    have hmul : (p - 1) * (T / p ^ (K + 1)) + T / p ^ (K + 1) = p * (T / p ^ (K + 1)) := by
      have hsub_mul : (p - 1) * (T / p ^ (K + 1)) + 1 * (T / p ^ (K + 1)) =
          ((p - 1) + 1) * (T / p ^ (K + 1)) := (Nat.add_mul (p - 1) 1 _).symm
      rw [Nat.one_mul] at hsub_mul
      have hp1 : (p - 1) + 1 = p := by omega
      rw [hp1] at hsub_mul
      exact hsub_mul
    omega

/-- **Legendre's Bound**: `(p - 1) * sumPadicVal p T ≤ T` for every `p ≥ 2` and `T : Nat`. -/
private theorem legendre_bound {p : Nat} (hp : 2 ≤ p) (T : Nat) :
    (p - 1) * sumPadicVal p T ≤ T := by
  have h1 := sumPadicVal_le_sumDivPows p hp T T (Nat.le_refl T)
  have h2 := legendre_sumDivPows_bound p T T hp
  have hmul : (p - 1) * sumPadicVal p T ≤ (p - 1) * sumDivPows p T T :=
    Nat.mul_le_mul_left (p - 1) h1
  exact Nat.le_trans hmul (Nat.le_trans (Nat.le_add_right _ (T / p ^ T)) h2)

private theorem least_divisor_prime {n : Nat} (hn : 2 ≤ n) :
    ∃ q : Nat, IsPrimeNat q ∧ q ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : ∀ d : Nat, d ∣ n → d = 1 ∨ d = n
    · exact ⟨n, ⟨hn, hp⟩, Nat.dvd_refl n⟩
    · have hex : ∃ d : Nat, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        apply Classical.byContradiction
        intro hno
        apply hp
        intro d hd
        apply Classical.byContradiction
        intro hne
        exact hno ⟨d, hd, fun h1 => hne (Or.inl h1), fun h2 => hne (Or.inr h2)⟩
      rcases hex with ⟨d, hd, hd1, hdn⟩
      have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero (fun h0 => by subst h0; simp at hd; omega)
      have hd_ge2 : 2 ≤ d := by omega
      have hd_lt : d < n := Nat.lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd) hdn
      obtain ⟨q, hq_prime, hq_dvd⟩ := ih d hd_lt hd_ge2
      exact ⟨q, hq_prime, Nat.dvd_trans hq_dvd hd⟩

private def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

private theorem tr_listProd_map_ext {xs : List Nat} {f g : Nat → Nat}
    (h : ∀ x ∈ xs, f x = g x) :
    listProd (xs.map f) = listProd (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, listProd]
    rw [h x (List.mem_cons_self _ _), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem listProd_mul_map {xs : List Nat} {f g : Nat → Nat} :
    listProd (xs.map fun p => f p * g p) = listProd (xs.map f) * listProd (xs.map g) := by
  induction xs with
  | nil => simp [listProd]
  | cons x xs ih =>
    simp only [List.map_cons, listProd, ih]
    ac_rfl

private theorem listProd_lt_pow {xs : List Nat} {f : Nat → Nat} {C : Nat}
    (hne : xs ≠ []) (hC : 1 ≤ C) (hlt : ∀ p ∈ xs, f p < C) :
    listProd (xs.map f) < C ^ xs.length := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    simp only [List.map_cons, listProd, List.length_cons, Nat.pow_succ]
    have hx := hlt x (List.mem_cons_self _ _)
    cases xs with
    | nil =>
      simp [listProd]
      exact hx
    | cons y ys =>
      have hrest := ih (by simp) (fun p hp => hlt p (List.mem_cons_of_mem _ hp))
      by_cases hfx0 : f x = 0
      · rw [hfx0, Nat.zero_mul]
        exact Nat.mul_pos (Nat.pow_pos hC) hC
      · have h1' : f x * listProd ((y :: ys).map f) < f x * C ^ (y :: ys).length :=
          Nat.mul_lt_mul_of_pos_left hrest (by omega)
        have h2' : f x * C ^ (y :: ys).length < C * C ^ (y :: ys).length :=
          Nat.mul_lt_mul_of_pos_right hx (Nat.pow_pos hC)
        rw [Nat.mul_comm (C ^ (y :: ys).length) C]
        exact Nat.lt_trans h1' h2'

private theorem listProd_pow_padicVal_eq {S : List Nat} (hnd : S.Nodup)
    (hprime : ∀ p ∈ S, IsPrimeNat p) :
    ∀ n : Nat, 1 ≤ n → (∀ q : Nat, IsPrimeNat q → q ∣ n → q ∈ S) →
      listProd (S.map fun p => p ^ nogo14aPadicVal p n) = n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn hsupp
    by_cases hn1 : n = 1
    · subst hn1
      have hzero : ∀ p ∈ S, nogo14aPadicVal p 1 = 0 := by
        intro p hp
        have hp2 := (hprime p hp).1
        apply padicVal_eq_zero_of_not_dvd hp2 (by decide)
        intro hd
        have := Nat.le_of_dvd (by decide) hd
        omega
      have hall1 : ∀ x ∈ S.map (fun p => p ^ nogo14aPadicVal p 1), x = 1 := by
        intro x hx
        rw [List.mem_map] at hx
        rcases hx with ⟨p, hp, rfl⟩
        rw [hzero p hp, Nat.pow_zero]
      clear hsupp hprime hnd ih hn
      suffices hs : ∀ xs : List Nat, (∀ x ∈ xs.map (fun p => p ^ nogo14aPadicVal p 1), x = 1) →
          listProd (xs.map fun p => p ^ nogo14aPadicVal p 1) = 1 from hs S hall1
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons a rest ihr =>
        simp only [List.map_cons, listProd]
        have ha1 := hxs (a ^ nogo14aPadicVal a 1) (by simp)
        have hrest1 : ∀ x ∈ rest.map (fun p => p ^ nogo14aPadicVal p 1), x = 1 := fun x hx =>
          hxs x (by simp only [List.map_cons, List.mem_cons]; exact Or.inr hx)
        rw [ha1, ihr hrest1, Nat.one_mul]
    · have hn2 : 2 ≤ n := by omega
      obtain ⟨q, hq_prime, hq_dvd⟩ := least_divisor_prime hn2
      have hq_mem : q ∈ S := hsupp q hq_prime hq_dvd
      rcases hq_dvd with ⟨n', hn'⟩
      have hn'_pos : 1 ≤ n' := by
        cases n' with
        | zero => simp at hn'; omega
        | succ _ => omega
      have hq_ge2 : 2 ≤ q := hq_prime.1
      have hn'_lt : n' < n := by
        have : 1 * n' < q * n' := Nat.mul_lt_mul_of_pos_right (by omega) hn'_pos
        omega
      have hsupp' : ∀ r : Nat, IsPrimeNat r → r ∣ n' → r ∈ S := by
        intro r hr hrd
        exact hsupp r hr (Nat.dvd_trans hrd ⟨q, by rw [hn', Nat.mul_comm]⟩)
      have hih := ih n' hn'_lt hn'_pos hsupp'
      have hsplit_prod : ∀ xs : List Nat, xs.Nodup → (∀ p ∈ xs, IsPrimeNat p) →
          (q ∈ xs → listProd (xs.map fun p => p ^ nogo14aPadicVal p (q * n')) =
            q * listProd (xs.map fun p => p ^ nogo14aPadicVal p n')) ∧
          (q ∉ xs → listProd (xs.map fun p => p ^ nogo14aPadicVal p (q * n')) =
            listProd (xs.map fun p => p ^ nogo14aPadicVal p n')) := by
        intro xs hxs hxp
        induction xs with
        | nil => simp [listProd]
        | cons a rest ihr =>
          rw [List.Nodup, List.pairwise_cons] at hxs
          have ha_prime := hxp a (List.mem_cons_self _ _)
          have hrest_prime : ∀ p ∈ rest, IsPrimeNat p := fun p hp =>
            hxp p (List.mem_cons_of_mem _ hp)
          have hrec := ihr hxs.2 hrest_prime
          constructor
          · intro hmem
            rcases List.mem_cons.mp hmem with rfl | hmem_rest
            · have hq_nmem : q ∉ rest := fun h => hxs.1 q h rfl
              have hval_q : nogo14aPadicVal q (q * n') = 1 + nogo14aPadicVal q n' := by
                rw [padicVal_mul hq_prime (by omega) hn'_pos]
                have hvq : nogo14aPadicVal q q = 1 :=
                  padicVal_eq_of_pow_dvd hq_ge2 (by omega) (by rw [Nat.pow_one]; exact Nat.dvd_refl q) (by
                    intro hd
                    have : q * q ≤ q := Nat.le_of_dvd (by omega) (by simpa [Nat.pow_two] using hd)
                    have : 2 * q ≤ q := Nat.le_trans (Nat.mul_le_mul_right q hq_ge2) this
                    omega)
                omega
              simp only [List.map_cons, listProd, hval_q, Nat.pow_add, Nat.pow_one, hrec.2 hq_nmem]
              ac_rfl
            · have hqa : q ≠ a := fun h => hxs.1 q hmem_rest h.symm
              have hna : ¬ a ∣ q := by
                intro hd
                rcases hq_prime.2 a hd with h1 | hqeq
                · have := ha_prime.1; omega
                · exact hqa hqeq.symm
              have hval_a : nogo14aPadicVal a (q * n') = nogo14aPadicVal a n' := by
                rw [padicVal_mul ha_prime (by omega) hn'_pos,
                  padicVal_eq_zero_of_not_dvd ha_prime.1 (by omega) hna, Nat.zero_add]
              simp only [List.map_cons, listProd, hval_a, hrec.1 hmem_rest]
              ac_rfl
          · intro hnmem
            have hqa : q ≠ a := fun h => hnmem (by simp [h])
            have hq_nmem : q ∉ rest := fun h => hnmem (List.mem_cons_of_mem _ h)
            have hna : ¬ a ∣ q := by
              intro hd
              rcases hq_prime.2 a hd with h1 | hqeq
              · have := ha_prime.1; omega
              · exact hqa hqeq.symm
            have hval_a : nogo14aPadicVal a (q * n') = nogo14aPadicVal a n' := by
              rw [padicVal_mul ha_prime (by omega) hn'_pos,
                padicVal_eq_zero_of_not_dvd ha_prime.1 (by omega) hna, Nat.zero_add]
            simp only [List.map_cons, listProd, hval_a, hrec.2 hq_nmem]
      rw [hn', (hsplit_prod S hnd hprime).1 hq_mem, hih]

private theorem pow6_le_seven_pow_sub1 (p : Nat) (hp : 7 ≤ p) : p ^ 6 ≤ 7 ^ (p - 1) := by
  have hind : ∀ k : Nat, (k + 7) ^ 6 ≤ 7 ^ (k + 6) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have hstep : (k + 8) ^ 6 ≤ 7 * (k + 7) ^ 6 := by
        have hlin : 7 * (k + 8) ≤ 8 * (k + 7) := by omega
        have hpow := Nat.pow_le_pow_left hlin 6
        rw [Nat.mul_pow, Nat.mul_pow] at hpow
        have h87 : (8 ^ 6 : Nat) ≤ 7 ^ 7 := by decide
        have hmul : 8 ^ 6 * (k + 7) ^ 6 ≤ 7 ^ 7 * (k + 7) ^ 6 := Nat.mul_le_mul_right _ h87
        have h77 : 7 ^ 7 * (k + 7) ^ 6 = 7 ^ 6 * (7 * (k + 7) ^ 6) := by
          rw [Nat.pow_succ]; ac_rfl
        have hle := Nat.le_trans hpow hmul
        rw [h77] at hle
        exact Nat.le_of_mul_le_mul_left hle (by decide)
      have h7 : 7 ^ (k + 1 + 6) = 7 * 7 ^ (k + 6) := by
        rw [show k + 1 + 6 = (k + 6) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      rw [h7]
      exact Nat.le_trans hstep (Nat.mul_le_mul_left 7 ih)
  have h := hind (p - 7)
  have h1 : p - 7 + 7 = p := by omega
  have h2 : p - 7 + 6 = p - 1 := by omega
  rw [h1, h2] at h
  exact h

private theorem nat_pow_le_cancel {a b k : Nat} (hk : 1 ≤ k) (h : a ^ k ≤ b ^ k) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · have hgt : b < a := by omega
    have := tr_pow_lt_pow_left hgt hk
    omega

/-- **Theorem C1 (`No-Go #14a`: Elementary LTE + Legendre Prime-Support Bound)**:
    For any even `L ≥ 2` and any `Nodup` list `S` of primes covering all prime divisors of
    `m_j^{(L)} = 9^j * 8^{L - j} - 5` (`0 ≤ j < L`), setting `r := S.length`,
    either `L ≤ r` or `(8^L - 5)^{6(L - r)} < (9^6 * 7)^{r * L}`. -/
theorem nogo14a_prime_support_bound {L : Nat} (hLeven : L % 2 = 0) (hL : 2 ≤ L)
    (S : List Nat) (hS_nd : S.Nodup) (hS_prime : ∀ p ∈ S, IsPrimeNat p)
    (hS_cover : ∀ j : Nat, j < L → ∀ q : Nat, IsPrimeNat q → q ∣ towerM L j → q ∈ S) :
    let r := S.length
    r < L → (8 ^ L - 5) ^ (6 * (L - r)) < (9 ^ 6 * 7) ^ (r * L) := by
  intro r hrL
  let dividesAny : Nat → Bool := fun p => (List.range L).any (fun j => decide (p ∣ towerM L j))
  let S0 := S.filter dividesAny
  have hS0_nd : S0.Nodup := tr_nodup_filter dividesAny S hS_nd
  have hS0_sub : ∀ p ∈ S0, p ∈ S := fun p hp => (List.mem_filter.mp hp).1
  have hS0_prime : ∀ p ∈ S0, IsPrimeNat p := fun p hp => hS_prime p (hS0_sub p hp)
  have hS0_ge7 : ∀ p ∈ S0, 7 ≤ p := by
    intro p hp
    have hfilt := (List.mem_filter.mp hp).2
    rw [List.any_eq_true] at hfilt
    rcases hfilt with ⟨j, hj_mem, hpd⟩
    have hj : j < L := List.mem_range.mp hj_mem
    have hpd' : p ∣ towerM L j := by simpa using hpd
    have hp_prime := hS0_prime p hp
    have hcop := nogo14a_towerM_mod8_coprime30 hLeven hL hj
    have hp_ge2 := hp_prime.1
    have hne2 : p ≠ 2 := by intro h; subst h; rcases hpd' with ⟨t, ht⟩; omega
    have hne3 : p ≠ 3 := by intro h; subst h; rcases hpd' with ⟨t, ht⟩; omega
    have hne5 : p ≠ 5 := by intro h; subst h; rcases hpd' with ⟨t, ht⟩; omega
    have hne4 : p ≠ 4 := by
      intro h; subst h
      rcases hp_prime.2 2 (by decide) with h1 | h2 <;> omega
    have hne6 : p ≠ 6 := by
      intro h; subst h
      rcases hp_prime.2 2 (by decide) with h1 | h2 <;> omega
    omega
  have hS0_cover : ∀ j : Nat, j < L → ∀ q : Nat, IsPrimeNat q → q ∣ towerM L j → q ∈ S0 := by
    intro j hj q hq hqd
    refine List.mem_filter.mpr ⟨hS_cover j hj q hq hqd, ?_⟩
    rw [List.any_eq_true]
    exact ⟨j, List.mem_range.mpr hj, by simpa using hqd⟩
  have hr0_le : S0.length ≤ r := tr_length_filter_le dividesAny S
  let hasMax (p : Nat) : ∃ jp : Nat, jp < L ∧ ∀ j : Nat, j < L →
      nogo14aPadicVal p (towerM L j) ≤ nogo14aPadicVal p (towerM L jp) := by
    have hmax : ∀ n : Nat, 1 ≤ n → ∃ jp : Nat, jp < n ∧ ∀ j : Nat, j < n →
        nogo14aPadicVal p (towerM L j) ≤ nogo14aPadicVal p (towerM L jp) := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        cases n with
        | zero => exact ⟨0, by decide, fun j hj => by rw [(by omega : j = 0)]; exact Nat.le_refl _⟩
        | succ n' =>
          obtain ⟨jp, hjp_lt, hjp_max⟩ := ih (by omega)
          by_cases hle : nogo14aPadicVal p (towerM L (n' + 1)) ≤ nogo14aPadicVal p (towerM L jp)
          · refine ⟨jp, by omega, fun j hj => ?_⟩
            by_cases hj_eq : j = n' + 1
            · subst hj_eq; exact hle
            · exact hjp_max j (by omega)
          · refine ⟨n' + 1, by omega, fun j hj => ?_⟩
            by_cases hj_eq : j = n' + 1
            · subst hj_eq; exact Nat.le_refl _
            · exact Nat.le_trans (hjp_max j (by omega)) (by omega)
    exact hmax L (by omega)
  let jpOf : Nat → Nat := fun p => Classical.choose (hasMax p)
  have hjp_lt : ∀ p, jpOf p < L := fun p => (Classical.choose_spec (hasMax p)).1
  have hjp_max : ∀ p j, j < L → nogo14aPadicVal p (towerM L j) ≤ nogo14aPadicVal p (towerM L (jpOf p)) :=
    fun p j hj => (Classical.choose_spec (hasMax p)).2 j hj
  let J' := (List.range L).filter (fun j => !(tr_listMemB (S0.map jpOf) j))
  have hJ'_nd : J'.Nodup := tr_nodup_filter _ _ (List.nodup_range L)
  have hJ'_sub : ∀ j ∈ J', j < L := fun j hj => List.mem_range.mp (List.mem_filter.mp hj).1
  have hJ'_not_jp : ∀ j ∈ J', ∀ p ∈ S0, j ≠ jpOf p := by
    intro j hj p hp heq
    have hnot := (List.mem_filter.mp hj).2
    have hmem : j ∈ S0.map jpOf := List.mem_map.mpr ⟨p, hp, heq.symm⟩
    have hcont : tr_listMemB (S0.map jpOf) j = true := (tr_listMemB_iff (S0.map jpOf) j).mpr hmem
    simp [hcont] at hnot
  have hJ'_len : L - S0.length ≤ J'.length := by
    have hsplit : ∀ xs : List Nat, xs.Nodup →
        xs.length ≤ (xs.filter (fun j => !(tr_listMemB (S0.map jpOf) j))).length + (S0.map jpOf).length := by
      intro xs hnd
      have hpart : (xs.filter (fun j => !(tr_listMemB (S0.map jpOf) j))).length +
          (xs.filter (fun j => tr_listMemB (S0.map jpOf) j)).length = xs.length := by
        clear hnd
        induction xs with
        | nil => simp
        | cons a rest ih =>
          simp only [List.filter_cons]
          cases tr_listMemB (S0.map jpOf) a <;> simp <;> omega
      have hsub_le : (xs.filter (fun j => tr_listMemB (S0.map jpOf) j)).length ≤ (S0.map jpOf).length := by
        have hsub : ∀ z ∈ xs.filter (fun j => tr_listMemB (S0.map jpOf) j), z ∈ S0.map jpOf := by
          intro z hz
          exact (tr_listMemB_iff (S0.map jpOf) z).mp (List.mem_filter.mp hz).2
        have hnd_f : (xs.filter (fun j => tr_listMemB (S0.map jpOf) j)).Nodup :=
          tr_nodup_filter _ xs hnd
        exact tr_nodup_sublist_len_le _ (S0.map jpOf) hnd_f hsub
      omega
    have := hsplit (List.range L) (List.nodup_range L)
    rw [List.length_range, List.length_map] at this
    dsimp only [J']
    dsimp only [r] at hrL
    omega
  let sumValJ' (p : Nat) : Nat := J'.foldl (fun acc j => acc + nogo14aPadicVal p (towerM L j)) 0
  have hprod_J'_eq : listProd (J'.map fun j => (towerM L j) ^ 6) =
      listProd (S0.map fun p => p ^ (6 * sumValJ' p)) := by
    have hprod1 : listProd (J'.map fun j => towerM L j) =
        listProd (S0.map fun p => p ^ sumValJ' p) := by
      have hfold_add : ∀ (Js : List Nat) (p a : Nat),
          Js.foldl (fun acc j => acc + nogo14aPadicVal p (towerM L j)) a =
            a + Js.foldl (fun acc j => acc + nogo14aPadicVal p (towerM L j)) 0 := by
        intro Js p a
        induction Js generalizing a with
        | nil => simp
        | cons x xs ih =>
          simp only [List.foldl_cons]
          rw [ih (a + _), ih (0 + _)]
          omega
      suffices hs : ∀ Js : List Nat, (∀ j ∈ Js, j < L) →
          listProd (Js.map fun j => towerM L j) =
            listProd (S0.map fun p => p ^ Js.foldl (fun acc j => acc + nogo14aPadicVal p (towerM L j)) 0) from
        hs J' hJ'_sub
      intro Js
      induction Js with
      | nil =>
        intro _
        simp only [List.map_nil, List.foldl_nil, listProd]
        clear hrL hS0_ge7 hS0_cover hr0_le hJ'_len hJ'_nd hJ'_sub hJ'_not_jp
        induction S0 with
        | nil => rfl
        | cons p ps ihp =>
          simp only [List.map_cons, Nat.pow_zero, listProd, Nat.one_mul]
          exact ihp
      | cons j Js ih =>
        intro hJs
        have hjL := hJs j (List.mem_cons_self _ _)
        have hpos : 1 ≤ towerM L j := by
          have := (nogo14a_towerM_mod8_coprime30 hLeven hL hjL).2.2.2
          omega
        have hfact_j := (listProd_pow_padicVal_eq hS0_nd hS0_prime (towerM L j) hpos (hS0_cover j hjL)).symm
        have hih := ih (fun x hx => hJs x (List.mem_cons_of_mem _ hx))
        simp only [List.map_cons, listProd, hih]
        conv => lhs; arg 1; rw [hfact_j]
        rw [← listProd_mul_map]
        apply tr_listProd_map_ext
        intro p _
        rw [← Nat.pow_add]
        congr 1
        simp only [List.foldl_cons, Nat.zero_add]
        rw [hfold_add Js p (nogo14aPadicVal p (towerM L j))]
    have hpow6_map : ∀ (xs : List Nat) (f : Nat → Nat),
        listProd (xs.map fun x => (f x) ^ 6) = (listProd (xs.map f)) ^ 6 := by
      intro xs f
      induction xs with
      | nil => simp [listProd]
      | cons x xs ih =>
        simp only [List.map_cons, listProd, ih, Nat.mul_pow]
    rw [hpow6_map J' (towerM L), hprod1, ← hpow6_map S0 (fun p => p ^ sumValJ' p)]
    apply tr_listProd_map_ext
    intro p _
    rw [← Nat.pow_mul, Nat.mul_comm (sumValJ' p) 6]
  have hS0_bound : ∀ p ∈ S0, p ^ (6 * sumValJ' p) < (9 ^ 6 * 7) ^ L := by
    intro p hp
    have hp_prime := hS0_prime p hp
    have hp7 := hS0_ge7 p hp
    have hp2 : 2 ≤ p := hp_prime.1
    by_cases hzero : sumValJ' p = 0
    · rw [hzero, Nat.mul_zero, Nat.pow_zero]
      exact tr_one_lt_pow (by decide : 2 ≤ 9 ^ 6 * 7) (by omega)
    · have hex_d : ∃ d : Nat, 1 ≤ d ∧ p ∣ (9 ^ d - 8 ^ d) := by
        have hex_j : ∃ j ∈ J', 1 ≤ nogo14aPadicVal p (towerM L j) := by
          apply Classical.byContradiction
          intro hno
          apply hzero
          have hhall : ∀ j ∈ J', nogo14aPadicVal p (towerM L j) = 0 := by
            intro j hj
            apply Classical.byContradiction
            intro hne
            exact hno ⟨j, hj, by omega⟩
          clear hno hzero
          suffices hs : ∀ Js : List Nat, (∀ j ∈ Js, nogo14aPadicVal p (towerM L j) = 0) →
              Js.foldl (fun acc j => acc + nogo14aPadicVal p (towerM L j)) 0 = 0 from hs J' hhall
          intro Js
          induction Js with
          | nil => intro _; simp
          | cons j Js ih =>
            intro hJs
            simp only [List.foldl_cons, Nat.zero_add, hJs j (List.mem_cons_self _ _)]
            exact ih (fun x hx => hJs x (List.mem_cons_of_mem _ hx))
        rcases hex_j with ⟨j, hj, hv_pos⟩
        have hjL := hJ'_sub j hj
        have hne := hJ'_not_jp j hj p hp
        have hjpL := hjp_lt p
        have hjp_ge : nogo14aPadicVal p (towerM L j) ≤ nogo14aPadicVal p (towerM L (jpOf p)) := hjp_max p j hjL
        have hp_dvd_j : p ∣ towerM L j := by
          have hj_pos : 1 ≤ towerM L j := by
            have := (nogo14a_towerM_mod8_coprime30 hLeven hL hjL).2.2.2; omega
          conv => lhs; rw [← Nat.pow_one p]
          exact Nat.dvd_trans (Nat.pow_dvd_pow p hv_pos) (padicVal_pow_dvd hp2 hj_pos).1
        have hp_dvd_jp : p ∣ towerM L (jpOf p) := by
          have hjp_pos : 1 ≤ towerM L (jpOf p) := by
            have := (nogo14a_towerM_mod8_coprime30 hLeven hL hjpL).2.2.2; omega
          conv => lhs; rw [← Nat.pow_one p]
          exact Nat.dvd_trans (Nat.pow_dvd_pow p (by omega : 1 ≤ nogo14aPadicVal p (towerM L (jpOf p))))
            (padicVal_pow_dvd hp2 hjp_pos).1
        by_cases hgt : jpOf p < j
        · let d := j - jpOf p
          have hd_eq : jpOf p + d = j := by omega
          have hdiff := (nogo14a_towerM_diff_id (L := L) (j := jpOf p) (d := d) (by omega)).2
          rw [hd_eq] at hdiff
          have hp5 : p ∣ 5 * (9 ^ d - 8 ^ d) := by
            have hd1 : p ∣ 8 ^ d * towerM L j := Nat.dvd_trans hp_dvd_j (Nat.dvd_mul_left _ _)
            have hd2 : p ∣ 9 ^ d * towerM L (jpOf p) := Nat.dvd_trans hp_dvd_jp (Nat.dvd_mul_left _ _)
            rcases hd1 with ⟨a, ha⟩
            rcases hd2 with ⟨b, hb⟩
            refine ⟨a - b, ?_⟩
            rw [Nat.mul_sub_left_distrib p a b, ← ha, ← hb, hdiff]
          rcases prime_dvd_mul hp_prime hp5 with h5 | hdvd98
          · have := Nat.le_of_dvd (by decide) h5; omega
          · exact ⟨d, by omega, hdvd98⟩
        · let d := jpOf p - j
          have hd_eq : j + d = jpOf p := by omega
          have hdiff := (nogo14a_towerM_diff_id (L := L) (j := j) (d := d) (by omega)).2
          rw [hd_eq] at hdiff
          have hp5 : p ∣ 5 * (9 ^ d - 8 ^ d) := by
            have hd1 : p ∣ 8 ^ d * towerM L (jpOf p) := Nat.dvd_trans hp_dvd_jp (Nat.dvd_mul_left _ _)
            have hd2 : p ∣ 9 ^ d * towerM L j := Nat.dvd_trans hp_dvd_j (Nat.dvd_mul_left _ _)
            rcases hd1 with ⟨a, ha⟩
            rcases hd2 with ⟨b, hb⟩
            refine ⟨a - b, ?_⟩
            rw [Nat.mul_sub_left_distrib p a b, ← ha, ← hb, hdiff]
          rcases prime_dvd_mul hp_prime hp5 with h5 | hdvd98
          · have := Nat.le_of_dvd (by decide) h5; omega
          · exact ⟨d, by omega, hdvd98⟩
      have hex_min : ∃ op : Nat, (1 ≤ op ∧ p ∣ 9 ^ op - 8 ^ op) ∧
          ∀ d : Nat, d < op → ¬ (1 ≤ d ∧ p ∣ 9 ^ d - 8 ^ d) := by
        obtain ⟨D, hD⟩ := hex_d
        induction D using Nat.strongRecOn with
        | ind D ih =>
          by_cases hlt : ∃ d, d < D ∧ (1 ≤ d ∧ p ∣ 9 ^ d - 8 ^ d)
          · rcases hlt with ⟨d, hd, hPd⟩
            exact ih d hd hPd
          · exact ⟨D, hD, fun d hd hPd => hlt ⟨d, hd, hPd⟩⟩
      rcases hex_min with ⟨op, ⟨hop1, hop_dvd⟩, hop_min⟩
      have hop_dvd_of : ∀ d : Nat, 1 ≤ d → p ∣ 9 ^ d - 8 ^ d → op ∣ d := by
        intro d hd1 hd_dvd
        have hrem_lt : d % op < op := Nat.mod_lt d (by omega)
        have hd_eq : d = op * (d / op) + d % op := by
          simpa [Nat.mul_comm] using (Nat.div_add_mod d op).symm
        have hop_q_dvd : p ∣ 9 ^ (op * (d / op)) - 8 ^ (op * (d / op)) := by
          rw [Nat.pow_mul, Nat.pow_mul, ← trGeomSum_mul_sub (9 ^ op) (8 ^ op) (d / op)
            (Nat.pow_le_pow_left (by decide) op)]
          exact Nat.dvd_trans hop_dvd (Nat.dvd_mul_right (9 ^ op - 8 ^ op) _)
        have hsplit : 9 ^ d - 8 ^ d =
            9 ^ (d % op) * (9 ^ (op * (d / op)) - 8 ^ (op * (d / op))) +
            8 ^ (op * (d / op)) * (9 ^ (d % op) - 8 ^ (d % op)) := by
          conv => lhs; rw [hd_eq, Nat.pow_add, Nat.pow_add]
          have h1 : 8 ^ (op * (d / op)) ≤ 9 ^ (op * (d / op)) := Nat.pow_le_pow_left (by decide) _
          have h2 : 8 ^ (d % op) ≤ 9 ^ (d % op) := Nat.pow_le_pow_left (by decide) _
          rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
          have ha1 : 9 ^ (d % op) * 9 ^ (op * (d / op)) = 9 ^ (op * (d / op)) * 9 ^ (d % op) := by ac_rfl
          have ha2 : 9 ^ (d % op) * 8 ^ (op * (d / op)) = 8 ^ (op * (d / op)) * 9 ^ (d % op) := by ac_rfl
          rw [ha1, ha2]
          have hleA : 8 ^ (op * (d / op)) * 9 ^ (d % op) ≤ 9 ^ (op * (d / op)) * 9 ^ (d % op) :=
            Nat.mul_le_mul_right _ h1
          have hleB : 8 ^ (op * (d / op)) * 8 ^ (d % op) ≤ 8 ^ (op * (d / op)) * 9 ^ (d % op) :=
            Nat.mul_le_mul_left _ h2
          omega
        have hp_rem : p ∣ 8 ^ (op * (d / op)) * (9 ^ (d % op) - 8 ^ (d % op)) := by
          rcases hd_dvd with ⟨a, ha⟩
          rcases hop_q_dvd with ⟨b, hb⟩
          have heq : p * a = 9 ^ (d % op) * (p * b) + 8 ^ (op * (d / op)) * (9 ^ (d % op) - 8 ^ (d % op)) := by
            rw [← ha, ← hb, hsplit]
          refine ⟨a - 9 ^ (d % op) * b, ?_⟩
          have hpb : p * (9 ^ (d % op) * b) = 9 ^ (d % op) * (p * b) := by ac_rfl
          rw [Nat.mul_sub_left_distrib p a (9 ^ (d % op) * b), hpb]
          omega
        have hp_n8 : ¬ p ∣ 8 ^ (op * (d / op)) := by
          intro h
          have hp8 := prime_dvd_pow hp_prime h
          have hp2' := prime_dvd_pow hp_prime (Nat.dvd_trans hp8 (by decide : 8 ∣ 2 ^ 3))
          have := Nat.le_of_dvd (by decide) hp2'
          omega
        rcases prime_dvd_mul hp_prime hp_rem with h8 | hrem
        · exact absurd h8 hp_n8
        · by_cases hr0 : d % op = 0
          · exact Nat.dvd_of_mod_eq_zero hr0
          · exact absurd ⟨by omega, hrem⟩ (hop_min (d % op) hrem_lt)
      let e0 := nogo14aPadicVal p (9 ^ op - 8 ^ op)
      have h8op_lt : 8 ^ op < 9 ^ op := tr_pow_lt_pow_left (by decide) hop1
      have he0_lt : p ^ e0 < 9 ^ op := by
        have hpos : 1 ≤ 9 ^ op - 8 ^ op := by omega
        have hd := (padicVal_pow_dvd hp2 hpos).1
        have hle := Nat.le_of_dvd hpos hd
        have h8pos : 1 ≤ 8 ^ op := Nat.pow_pos (by decide)
        have hlt9 : 9 ^ op - 8 ^ op < 9 ^ op := by omega
        exact Nat.lt_of_le_of_lt hle hlt9
      have hp_n8op : ¬ p ∣ 8 ^ op := by
        intro h
        have hp8 := prime_dvd_pow hp_prime h
        have hp2' := prime_dvd_pow hp_prime (Nat.dvd_trans hp8 (by decide : 8 ∣ 2 ^ 3))
        have := Nat.le_of_dvd (by decide) hp2'
        omega
      have hval_j_le : ∀ j ∈ J', nogo14aPadicVal p (towerM L j) ≤
          if op ∣ (if jpOf p < j then j - jpOf p else jpOf p - j) then
            e0 + nogo14aPadicVal p ((if jpOf p < j then j - jpOf p else jpOf p - j) / op)
          else 0 := by
        intro j hj
        have hjL := hJ'_sub j hj
        have hjpL := hjp_lt p
        have hne := hJ'_not_jp j hj p hp
        have hj_pos : 1 ≤ towerM L j := by
          have := (nogo14a_towerM_mod8_coprime30 hLeven hL hjL).2.2.2; omega
        have hjp_pos : 1 ≤ towerM L (jpOf p) := by
          have := (nogo14a_towerM_mod8_coprime30 hLeven hL hjpL).2.2.2; omega
        let d := if jpOf p < j then j - jpOf p else jpOf p - j
        have hd1 : 1 ≤ d := by dsimp only [d]; split <;> omega
        have h98_pos : 1 ≤ 9 ^ d - 8 ^ d := by
          have := tr_pow_lt_pow_left (a := 8) (b := 9) (q := d) (by decide) hd1
          omega
        have hval_le_diff : nogo14aPadicVal p (towerM L j) ≤ nogo14aPadicVal p (9 ^ d - 8 ^ d) := by
          have hjp_le := hjp_max p j hjL
          let v := nogo14aPadicVal p (towerM L j)
          have hvj : p ^ v ∣ towerM L j := (padicVal_pow_dvd hp2 hj_pos).1
          have hvjp : p ^ v ∣ towerM L (jpOf p) :=
            Nat.dvd_trans (Nat.pow_dvd_pow p hjp_le) (padicVal_pow_dvd hp2 hjp_pos).1
          have hpv5 : p ^ v ∣ 5 * (9 ^ d - 8 ^ d) := by
            by_cases hlt : jpOf p < j
            · have hd_eq : d = j - jpOf p := by dsimp only [d]; simp [hlt]
              have hdiff := (nogo14a_towerM_diff_id (L := L) (j := jpOf p) (d := d) (by omega)).2
              have hsum : jpOf p + d = j := by omega
              rw [hsum] at hdiff
              have h1 : p ^ v ∣ 8 ^ d * towerM L j := Nat.dvd_trans hvj (Nat.dvd_mul_left _ _)
              have h2 : p ^ v ∣ 9 ^ d * towerM L (jpOf p) := Nat.dvd_trans hvjp (Nat.dvd_mul_left _ _)
              rcases h1 with ⟨a, ha⟩
              rcases h2 with ⟨b, hb⟩
              refine ⟨a - b, ?_⟩
              rw [Nat.mul_sub_left_distrib (p ^ v) a b, ← ha, ← hb, hdiff]
            · have hd_eq : d = jpOf p - j := by dsimp only [d]; simp [hlt]
              have hdiff := (nogo14a_towerM_diff_id (L := L) (j := j) (d := d) (by omega)).2
              have hsum : j + d = jpOf p := by omega
              rw [hsum] at hdiff
              have h1 : p ^ v ∣ 8 ^ d * towerM L (jpOf p) := Nat.dvd_trans hvjp (Nat.dvd_mul_left _ _)
              have h2 : p ^ v ∣ 9 ^ d * towerM L j := Nat.dvd_trans hvj (Nat.dvd_mul_left _ _)
              rcases h1 with ⟨a, ha⟩
              rcases h2 with ⟨b, hb⟩
              refine ⟨a - b, ?_⟩
              rw [Nat.mul_sub_left_distrib (p ^ v) a b, ← ha, ← hb, hdiff]
          have hp_n5 : ¬ p ∣ 5 := by
            intro h; have := Nat.le_of_dvd (by decide) h; omega
          have hpv98 : p ^ v ∣ 9 ^ d - 8 ^ d := by
            rw [Nat.mul_comm] at hpv5
            exact prime_pow_dvd_of_dvd_mul_coprime hp_prime hp_n5 v (9 ^ d - 8 ^ d) hpv5
          exact ge_padicVal_of_pow_dvd hp2 h98_pos hpv98
        by_cases hop_d : op ∣ d
        · simp only [d, hop_d, ↓reduceIte]
          rcases hop_d with ⟨q, hq⟩
          have hq1 : 1 ≤ q := by
            cases q with
            | zero => simp at hq; omega
            | succ _ => omega
          have hq_div : d / op = q := by rw [hq, Nat.mul_div_cancel_left _ (by omega)]
          rw [hq_div]
          have hlte := lte_odd_prime_le hp_prime (by omega) q (9 ^ op) (8 ^ op)
            hq1 (Nat.pow_pos (by decide)) h8op_lt hop_dvd hp_n8op
          rw [← Nat.pow_mul, ← Nat.pow_mul, ← hq] at hlte
          exact Nat.le_trans hval_le_diff hlte
        · simp only [d, hop_d, ↓reduceIte]
          have hp_nd : ¬ p ∣ 9 ^ d - 8 ^ d := fun h => hop_d (hop_dvd_of d hd1 h)
          have hv0 : nogo14aPadicVal p (9 ^ d - 8 ^ d) = 0 :=
            padicVal_eq_zero_of_not_dvd hp2 h98_pos hp_nd
          omega
      let A := (L - 1 - jpOf p) / op
      let B := jpOf p / op
      have hAB_op : (A + B) * op ≤ L - 1 := by
        have hA : A * op ≤ L - 1 - jpOf p := by
          dsimp only [A]; rw [Nat.mul_comm]; exact Nat.mul_div_le _ op
        have hB : B * op ≤ jpOf p := by
          dsimp only [B]; rw [Nat.mul_comm]; exact Nat.mul_div_le _ op
        have hjpL := hjp_lt p
        rw [Nat.add_mul]
        omega
      let rightList := (List.range A).map (fun i => jpOf p + (i + 1) * op)
      let leftList := (List.range B).map (fun i => jpOf p - (i + 1) * op)
      have hsum_split : sumValJ' p ≤ (A + B) * e0 + sumPadicVal p A + sumPadicVal p B := by
        have hJ'_bound : sumValJ' p ≤
            (J'.filter (fun j => op ∣ (if jpOf p < j then j - jpOf p else jpOf p - j))).foldl
              (fun acc j => acc + (e0 + nogo14aPadicVal p ((if jpOf p < j then j - jpOf p else jpOf p - j) / op))) 0 := by
          suffices hs : ∀ Js : List Nat, (∀ j ∈ Js, j ∈ J') →
              Js.foldl (fun acc j => acc + nogo14aPadicVal p (towerM L j)) 0 ≤
                (Js.filter (fun j => op ∣ (if jpOf p < j then j - jpOf p else jpOf p - j))).foldl
                  (fun acc j => acc + (e0 + nogo14aPadicVal p ((if jpOf p < j then j - jpOf p else jpOf p - j) / op))) 0 from
            hs J' (fun _ h => h)
          intro Js hJs
          induction Js with
          | nil => simp
          | cons j Js ih =>
            have hj := hJs j (List.mem_cons_self _ _)
            have hih := ih (fun x hx => hJs x (List.mem_cons_of_mem _ hx))
            have hval_j := hval_j_le j hj
            have hfold_shift : ∀ (xs : List Nat) (f : Nat → Nat) (a : Nat),
                xs.foldl (fun acc x => acc + f x) a = a + xs.foldl (fun acc x => acc + f x) 0 := by
              intro xs f a
              induction xs generalizing a with
              | nil => simp
              | cons x xs ihx => simp only [List.foldl_cons]; rw [ihx (a + _), ihx (0 + _)]; omega
            simp only [List.foldl_cons, Nat.zero_add, List.filter_cons]
            rw [hfold_shift Js _ (nogo14aPadicVal p (towerM L j))]
            by_cases hop_d : op ∣ (if jpOf p < j then j - jpOf p else jpOf p - j)
            · have hdec : decide (op ∣ if jpOf p < j then j - jpOf p else jpOf p - j) = true :=
                decide_eq_true hop_d
              simp only [hdec, ↓reduceIte, List.foldl_cons, Nat.zero_add]
              have hfs := hfold_shift
                (Js.filter (fun j => decide (op ∣ if jpOf p < j then j - jpOf p else jpOf p - j)))
                (fun j => e0 + nogo14aPadicVal p ((if jpOf p < j then j - jpOf p else jpOf p - j) / op))
                (e0 + nogo14aPadicVal p ((if jpOf p < j then j - jpOf p else jpOf p - j) / op))
              rw [hfs]
              simp only [hop_d, ↓reduceIte] at hval_j
              omega
            · have hdec : decide (op ∣ if jpOf p < j then j - jpOf p else jpOf p - j) = false :=
                decide_eq_false hop_d
              simp only [hdec, Bool.false_eq_true, ↓reduceIte]
              simp only [hop_d, ↓reduceIte] at hval_j
              omega
        let J_hit := J'.filter (fun j => op ∣ (if jpOf p < j then j - jpOf p else jpOf p - j))
        have hJhit_nd : J_hit.Nodup := tr_nodup_filter _ _ hJ'_nd
        have hJhit_sub : ∀ j ∈ J_hit, j ∈ rightList ++ leftList := by
          intro j hj
          have hj_mem := (List.mem_filter.mp hj).1
          have hj_op : op ∣ (if jpOf p < j then j - jpOf p else jpOf p - j) := by
            simpa using (List.mem_filter.mp hj).2
          have hjL := hJ'_sub j hj_mem
          have hne := hJ'_not_jp j hj_mem p hp
          rw [List.mem_append]
          by_cases hgt : jpOf p < j
          · left
            have hop' : op ∣ j - jpOf p := by simpa [hgt] using hj_op
            rcases hop' with ⟨t, ht⟩
            have ht1 : 1 ≤ t := by
              cases t with
              | zero => simp at ht; omega
              | succ _ => omega
            have htA : t ≤ A := by
              dsimp only [A]
              apply (Nat.le_div_iff_mul_le (by omega : 0 < op)).mpr
              rw [Nat.mul_comm]
              omega
            rw [List.mem_map]
            refine ⟨t - 1, List.mem_range.mpr (by omega), ?_⟩
            have : t - 1 + 1 = t := by omega
            rw [this, Nat.mul_comm t op, ← ht]
            omega
          · right
            have hlt : j < jpOf p := by omega
            have hop' : op ∣ jpOf p - j := by simpa [hgt] using hj_op
            rcases hop' with ⟨t, ht⟩
            have ht1 : 1 ≤ t := by
              cases t with
              | zero => simp at ht; omega
              | succ _ => omega
            have htB : t ≤ B := by
              dsimp only [B]
              apply (Nat.le_div_iff_mul_le (by omega : 0 < op)).mpr
              rw [Nat.mul_comm]
              omega
            rw [List.mem_map]
            refine ⟨t - 1, List.mem_range.mpr (by omega), ?_⟩
            have : t - 1 + 1 = t := by omega
            rw [this, Nat.mul_comm t op, ← ht]
            omega
        have hfold_sub : ∀ (f : Nat → Nat) (as bs : List Nat), as.Nodup → (∀ x ∈ as, x ∈ bs) →
            as.foldl (fun acc x => acc + f x) 0 ≤ bs.foldl (fun acc x => acc + f x) 0 := by
          intro f as
          have hfold_shift : ∀ (xs : List Nat) (a : Nat),
              xs.foldl (fun acc x => acc + f x) a = a + xs.foldl (fun acc x => acc + f x) 0 := by
            intro xs a
            induction xs generalizing a with
            | nil => simp
            | cons x xs ihx => simp only [List.foldl_cons]; rw [ihx (a + _), ihx (0 + _)]; omega
          have hfold_erase : ∀ (bs : List Nat) (a : Nat), a ∈ bs →
              (bs.erase a).foldl (fun acc x => acc + f x) 0 + f a =
                bs.foldl (fun acc x => acc + f x) 0 := by
            intro bs a ha
            induction bs with
            | nil => simp at ha
            | cons y ys ihy =>
              simp only [List.mem_cons] at ha
              cases hya : (y == a)
              · have hne : y ≠ a := fun h => by subst h; simp at hya
                have ha_ys : a ∈ ys := by rcases ha with rfl | hmem; exact absurd rfl hne; exact hmem
                simp only [List.erase, hya, ↓reduceIte, List.foldl_cons, Nat.zero_add]
                rw [hfold_shift (ys.erase a) (f y), hfold_shift ys (f y), ← ihy ha_ys]
                omega
              · have heq : y = a := beq_iff_eq.mp hya
                subst heq
                simp only [List.erase, hya, ↓reduceIte, List.foldl_cons, Nat.zero_add]
                rw [hfold_shift ys (f y)]
                omega
          induction as with
          | nil => intro bs _ _; simp
          | cons a rest iha =>
            intro bs hnd_a hsub_a
            rw [List.Nodup, List.pairwise_cons] at hnd_a
            have ha_bs : a ∈ bs := hsub_a a (List.mem_cons_self _ _)
            have hmem_erase : ∀ z ∈ rest, z ∈ bs.erase a := fun z hz =>
              (List.mem_erase_of_ne (fun heq => hnd_a.1 z hz heq.symm)).mpr
                (hsub_a z (List.mem_cons_of_mem _ hz))
            have hrec := iha (bs.erase a) hnd_a.2 hmem_erase
            simp only [List.foldl_cons, Nat.zero_add]
            rw [hfold_shift rest (f a), ← hfold_erase bs a ha_bs]
            omega
        let g : Nat → Nat := fun j => e0 + nogo14aPadicVal p ((if jpOf p < j then j - jpOf p else jpOf p - j) / op)
        have hstep1 := hfold_sub g J_hit (rightList ++ leftList) hJhit_nd hJhit_sub
        have hfold_append : ∀ (xs ys : List Nat),
            (xs ++ ys).foldl (fun acc x => acc + g x) 0 =
              xs.foldl (fun acc x => acc + g x) 0 + ys.foldl (fun acc x => acc + g x) 0 := by
          intro xs ys
          have hfold_shift : ∀ (zs : List Nat) (a : Nat),
              zs.foldl (fun acc x => acc + g x) a = a + zs.foldl (fun acc x => acc + g x) 0 := by
            intro zs a
            induction zs generalizing a with
            | nil => simp
            | cons z zs ihz => simp only [List.foldl_cons]; rw [ihz (a + _), ihz (0 + _)]; omega
          rw [List.foldl_append, hfold_shift ys]
        have hright_eq : rightList.foldl (fun acc x => acc + g x) 0 = A * e0 + sumPadicVal p A := by
          dsimp only [rightList]
          clear hstep1 hJhit_sub hJhit_nd hJ'_bound hval_j_le hAB_op
          induction A with
          | zero => simp [sumPadicVal]
          | succ A ihA =>
            rw [List.range_succ, List.map_append, List.map_cons, List.map_nil,
              List.foldl_append, List.foldl_cons, List.foldl_nil, ihA]
            have hgt : jpOf p < jpOf p + (A + 1) * op := by
              have : 1 ≤ (A + 1) * op := Nat.mul_pos (by omega) hop1
              omega
            have hdiv_eq : (if jpOf p < jpOf p + (A + 1) * op then
                (jpOf p + (A + 1) * op) - jpOf p else jpOf p - (jpOf p + (A + 1) * op)) / op = A + 1 := by
              simp only [hgt, ↓reduceIte]
              have hsub : jpOf p + (A + 1) * op - jpOf p = (A + 1) * op := by omega
              rw [hsub, Nat.mul_div_cancel _ hop1]
            have hg_eq : g (jpOf p + (A + 1) * op) = e0 + nogo14aPadicVal p (A + 1) := by
              dsimp only [g]; rw [hdiv_eq]
            rw [hg_eq, sumPadicVal, Nat.succ_mul]
            omega
        have hleft_eq : leftList.foldl (fun acc x => acc + g x) 0 = B * e0 + sumPadicVal p B := by
          dsimp only [leftList]
          clear hright_eq hstep1 hJhit_sub hJhit_nd hJ'_bound hval_j_le
          have hB_op : B * op ≤ jpOf p := by dsimp only [B]; rw [Nat.mul_comm]; exact Nat.mul_div_le _ op
          suffices hs : ∀ k : Nat, k * op ≤ jpOf p →
              ((List.range k).map (fun i => jpOf p - (i + 1) * op)).foldl (fun acc x => acc + g x) 0 =
                k * e0 + sumPadicVal p k from hs B hB_op
          intro k
          induction k with
          | zero => intro _; simp [sumPadicVal]
          | succ k ihk =>
            intro hk_le
            rw [List.range_succ, List.map_append, List.map_cons, List.map_nil,
              List.foldl_append, List.foldl_cons, List.foldl_nil, ihk (by
                have : k * op ≤ (k + 1) * op := Nat.mul_le_mul_right op (by omega)
                omega)]
            have hnot_gt : ¬ jpOf p < jpOf p - (k + 1) * op := by
              have : 1 ≤ (k + 1) * op := Nat.mul_pos (by omega) hop1
              omega
            have hdiv_eq : (if jpOf p < jpOf p - (k + 1) * op then
                (jpOf p - (k + 1) * op) - jpOf p else jpOf p - (jpOf p - (k + 1) * op)) / op = k + 1 := by
              simp only [hnot_gt, ↓reduceIte]
              have hsub : jpOf p - (jpOf p - (k + 1) * op) = (k + 1) * op := by omega
              rw [hsub, Nat.mul_div_cancel _ hop1]
            have hg_eq : g (jpOf p - (k + 1) * op) = e0 + nogo14aPadicVal p (k + 1) := by
              dsimp only [g]; rw [hdiv_eq]
            rw [hg_eq, sumPadicVal, Nat.succ_mul]
            omega
        rw [hfold_append, hright_eq, hleft_eq] at hstep1
        have hfin := Nat.le_trans hJ'_bound hstep1
        rw [Nat.add_mul]
        omega
      have hlegA := legendre_bound hp2 A
      have hlegB := legendre_bound hp2 B
      have hleg_sum : (p - 1) * (sumPadicVal p A + sumPadicVal p B) ≤ A + B := by
        rw [Nat.mul_add]; omega
      have hleg_L : (p - 1) * (sumPadicVal p A + sumPadicVal p B) ≤ L - 1 := by
        have h1 : A + B ≤ (A + B) * op := Nat.le_mul_of_pos_right _ hop1
        omega
      have hp6_7 : p ^ (6 * (sumPadicVal p A + sumPadicVal p B)) < 7 ^ L := by
        have hpow_leg : p ^ ((p - 1) * (sumPadicVal p A + sumPadicVal p B)) ≤ p ^ (L - 1) :=
          Nat.pow_le_pow_right (by omega) hleg_L
        have h6_pow : (p ^ (6 * (sumPadicVal p A + sumPadicVal p B))) ^ (p - 1) ≤ (7 ^ (L - 1)) ^ (p - 1) := by
          have hL_eq : (p ^ (6 * (sumPadicVal p A + sumPadicVal p B))) ^ (p - 1) =
              (p ^ ((p - 1) * (sumPadicVal p A + sumPadicVal p B))) ^ 6 := by
            rw [← Nat.pow_mul, ← Nat.pow_mul]; congr 1; ac_rfl
          have hR_eq : (7 ^ (L - 1)) ^ (p - 1) = (7 ^ (p - 1)) ^ (L - 1) := by
            rw [← Nat.pow_mul, ← Nat.pow_mul]; congr 1; ac_rfl
          rw [hL_eq, hR_eq]
          have h1 : (p ^ ((p - 1) * (sumPadicVal p A + sumPadicVal p B))) ^ 6 ≤ (p ^ (L - 1)) ^ 6 :=
            Nat.pow_le_pow_left hpow_leg 6
          have h2 : (p ^ (L - 1)) ^ 6 = (p ^ 6) ^ (L - 1) := by
            rw [← Nat.pow_mul, ← Nat.pow_mul]; congr 1; ac_rfl
          have h3 : (p ^ 6) ^ (L - 1) ≤ (7 ^ (p - 1)) ^ (L - 1) :=
            Nat.pow_le_pow_left (pow6_le_seven_pow_sub1 p hp7) (L - 1)
          rw [h2] at h1
          exact Nat.le_trans h1 h3
        have hle_7L1 : p ^ (6 * (sumPadicVal p A + sumPadicVal p B)) ≤ 7 ^ (L - 1) :=
          nat_pow_le_cancel (by omega) h6_pow
        have h7_lt : 7 ^ (L - 1) < 7 ^ L := by
          have hL_eq : L = (L - 1) + 1 := by omega
          conv => rhs; rw [hL_eq, Nat.pow_succ]
          have : 0 < 7 ^ (L - 1) := Nat.pow_pos (by decide)
          omega
        exact Nat.lt_of_le_of_lt hle_7L1 h7_lt
      have h9_le : p ^ (6 * (A + B) * e0) ≤ (9 ^ 6) ^ L := by
        have h1 : p ^ (6 * (A + B) * e0) = (p ^ e0) ^ (6 * (A + B)) := by
          rw [← Nat.pow_mul]; congr 1; ac_rfl
        have h2 : (p ^ e0) ^ (6 * (A + B)) ≤ (9 ^ op) ^ (6 * (A + B)) :=
          Nat.pow_le_pow_left (Nat.le_of_lt he0_lt) (6 * (A + B))
        have h3 : (9 ^ op) ^ (6 * (A + B)) = 9 ^ (6 * ((A + B) * op)) := by
          rw [← Nat.pow_mul]; congr 1; ac_rfl
        have h4 : 9 ^ (6 * ((A + B) * op)) ≤ 9 ^ (6 * L) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have h5 : 9 ^ (6 * L) = (9 ^ 6) ^ L := by rw [← Nat.pow_mul]
        rw [h1, ← h5]
        exact Nat.le_trans h2 (by rw [h3]; exact h4)
      have hmul_lt : p ^ (6 * (A + B) * e0) * p ^ (6 * (sumPadicVal p A + sumPadicVal p B)) <
          (9 ^ 6) ^ L * 7 ^ L := by
        have hpos9 : 0 < p ^ (6 * (A + B) * e0) := Nat.pow_pos (by omega)
        have h1 : p ^ (6 * (A + B) * e0) * p ^ (6 * (sumPadicVal p A + sumPadicVal p B)) <
            p ^ (6 * (A + B) * e0) * 7 ^ L := Nat.mul_lt_mul_of_pos_left hp6_7 hpos9
        have h2 : p ^ (6 * (A + B) * e0) * 7 ^ L ≤ (9 ^ 6) ^ L * 7 ^ L :=
          Nat.mul_le_mul_right _ h9_le
        exact Nat.lt_of_lt_of_le h1 h2
      have hexp_le : p ^ (6 * sumValJ' p) ≤
          p ^ (6 * (A + B) * e0) * p ^ (6 * (sumPadicVal p A + sumPadicVal p B)) := by
        rw [← Nat.pow_add]
        apply Nat.pow_le_pow_right (by omega)
        have h6 := Nat.mul_le_mul_left 6 hsum_split
        rw [Nat.add_assoc ((A + B) * e0), Nat.mul_add] at h6
        have h6a : 6 * ((A + B) * e0) = 6 * (A + B) * e0 := (Nat.mul_assoc 6 (A + B) e0).symm
        rw [h6a] at h6
        exact h6
      rw [Nat.mul_pow]
      exact Nat.lt_of_le_of_lt hexp_le hmul_lt
  have hS0_ne : S0 ≠ [] := by
    intro hnil
    have hm0_ge : 2 ≤ towerM L 0 := by
      have := (nogo14a_towerM_mod8_coprime30 hLeven hL (by omega : 0 < L)).2.2.2; omega
    obtain ⟨q, hq_prime, hq_dvd⟩ := least_divisor_prime hm0_ge
    have hq_mem := hS0_cover 0 (by omega) q hq_prime hq_dvd
    rw [hnil] at hq_mem
    simp at hq_mem
  have hupper : listProd (S0.map fun p => p ^ (6 * sumValJ' p)) < (9 ^ 6 * 7) ^ (r * L) := by
    have hlt1 := listProd_lt_pow hS0_ne (Nat.pow_pos (by decide : 0 < 9 ^ 6 * 7)) hS0_bound
    have hrhs1 : ((9 ^ 6 * 7) ^ L) ^ S0.length = (9 ^ 6 * 7) ^ (S0.length * L) := by
      rw [← Nat.pow_mul, Nat.mul_comm L S0.length]
    have hrhs2 : (9 ^ 6 * 7) ^ (S0.length * L) ≤ (9 ^ 6 * 7) ^ (r * L) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right L hr0_le)
    rw [hrhs1] at hlt1
    exact Nat.lt_of_lt_of_le hlt1 hrhs2
  have hlower : (8 ^ L - 5) ^ (6 * (L - r)) ≤ listProd (J'.map fun j => (towerM L j) ^ 6) := by
    have hle1 : (8 ^ L - 5) ^ (6 * (L - r)) ≤ (8 ^ L - 5) ^ (6 * J'.length) := by
      apply Nat.pow_le_pow_right
      · have h8_ge : 64 ≤ 8 ^ L :=
          Nat.le_trans (by decide : 64 ≤ 8 ^ 2) (Nat.pow_le_pow_right (by decide) hL)
        omega
      · omega
    have hle2 : (8 ^ L - 5) ^ (6 * J'.length) ≤ listProd (J'.map fun j => (towerM L j) ^ 6) := by
      have hpow_map : listProd (J'.map fun j => (towerM L j) ^ 6) ≥
          listProd (J'.map fun _ => (8 ^ L - 5) ^ 6) := by
        suffices hs : ∀ Js : List Nat, (∀ j ∈ Js, j < L) →
            listProd (Js.map fun _ => (8 ^ L - 5) ^ 6) ≤ listProd (Js.map fun j => (towerM L j) ^ 6) from
          hs J' hJ'_sub
        intro Js
        induction Js with
        | nil => intro _; simp [listProd]
        | cons j Js ih =>
          intro hJs
          simp only [List.map_cons, listProd]
          have hmj := (towerM_ge_of_lt (hJs j (List.mem_cons_self _ _))).1
          have hpow6 : (8 ^ L - 5) ^ 6 ≤ (towerM L j) ^ 6 := Nat.pow_le_pow_left hmj 6
          exact Nat.mul_le_mul hpow6 (ih (fun x hx => hJs x (List.mem_cons_of_mem _ hx)))
      have hconst : listProd (J'.map fun _ => (8 ^ L - 5) ^ 6) = (8 ^ L - 5) ^ (6 * J'.length) := by
        clear hle1 hpow_map
        induction J' with
        | nil => simp [listProd]
        | cons _ Js ih =>
          simp only [List.map_cons, listProd, List.length_cons, ih]
          rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm ((8 ^ L - 5) ^ 6)]
      rw [hconst] at hpow_map
      exact hpow_map
    exact Nat.le_trans hle1 hle2
  rw [← hprod_J'_eq] at hupper
  exact Nat.lt_of_le_of_lt hlower hupper

/-- **Linear Prime-Support Lower Bound Corollary (`9 * L ≤ 20 * r + 3`)**. -/
theorem nogo14a_linear_rank_lower_bound {L : Nat} (hLeven : L % 2 = 0) (hL : 2 ≤ L)
    (S : List Nat) (hS_nd : S.Nodup) (hS_prime : ∀ p ∈ S, IsPrimeNat p)
    (hS_cover : ∀ j : Nat, j < L → ∀ q : Nat, IsPrimeNat q → q ∣ towerM L j → q ∈ S) :
    9 * L ≤ 20 * S.length + 3 := by
  let r := S.length
  by_cases hrL : r < L
  · have hbound := nogo14a_prime_support_bound hLeven hL S hS_nd hS_prime hS_cover hrL
    have h8L_ge : 2 ^ (3 * L - 1) ≤ 8 ^ L - 5 := by
      have h8eq : 8 ^ L = 2 ^ (3 * L) := by
        rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_mul]
      have h2_ge : 2 * 2 ^ (3 * L - 1) = 2 ^ (3 * L) := by
        have hsub : 3 * L = (3 * L - 1) + 1 := by omega
        conv => rhs; rw [hsub, Nat.pow_succ, Nat.mul_comm]
      have hpow_ge : 16 ≤ 2 ^ (3 * L - 1) := by
        have : 2 ^ 4 ≤ 2 ^ (3 * L - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        simpa using this
      omega
    have hLhs : 2 ^ ((3 * L - 1) * (6 * (L - r))) ≤ (8 ^ L - 5) ^ (6 * (L - r)) := by
      rw [Nat.pow_mul]
      exact Nat.pow_le_pow_left h8L_ge _
    have hRhs : (9 ^ 6 * 7) ^ (r * L) < 2 ^ (22 * (r * L)) := by
      have h967 : (9 ^ 6 * 7 : Nat) < 2 ^ 22 := by decide
      rw [Nat.pow_mul 2 22 (r * L)]
      by_cases hr0 : r = 0
      · exfalso
        have hm0 : 2 ≤ towerM L 0 := by
          have := (nogo14a_towerM_mod8_coprime30 hLeven hL (by omega : 0 < L)).2.2.2; omega
        obtain ⟨q, hqp, hqd⟩ := least_divisor_prime hm0
        have hqm := hS_cover 0 (by omega) q hqp hqd
        have : r = 0 := hr0
        dsimp only [r] at this
        cases hS_cases : S with
        | nil => rw [hS_cases] at hqm; simp at hqm
        | cons _ _ => rw [hS_cases] at this; simp at this
      · exact tr_pow_lt_pow_left h967 (Nat.mul_pos (Nat.pos_of_ne_zero hr0) (Nat.lt_of_lt_of_le (by decide : 0 < 2) hL))
    have hpow2 : 2 ^ ((3 * L - 1) * (6 * (L - r))) < 2 ^ (22 * (r * L)) :=
      Nat.lt_of_le_of_lt hLhs (Nat.lt_trans hbound hRhs)
    have hexp_lt : (3 * L - 1) * (6 * (L - r)) < 22 * (r * L) := by
      by_cases hle : 22 * (r * L) ≤ (3 * L - 1) * (6 * (L - r))
      · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle
        omega
      · omega
    have h18 : (3 * L - 1) * 6 = 18 * L - 6 := by
      rw [Nat.mul_sub_right_distrib]; omega
    have hexp_mul : (18 * L - 6) * (L - r) < 22 * r * L := by
      have : (3 * L - 1) * (6 * (L - r)) = ((3 * L - 1) * 6) * (L - r) := by ac_rfl
      rw [this, h18] at hexp_lt
      rw [← Nat.mul_assoc 22 r L] at hexp_lt
      exact hexp_lt
    have hexp_add : (18 * L - 6) * L < (40 * L - 6) * r := by
      have h1 : (18 * L - 6) * L = (18 * L - 6) * (L - r) + (18 * L - 6) * r := by
        rw [← Nat.mul_add]; congr 1; omega
      have h2 : (40 * L - 6) * r = 22 * r * L + (18 * L - 6) * r := by
        have : 22 * r * L = (22 * L) * r := by ac_rfl
        rw [this, ← Nat.add_mul]
        congr 1; omega
      omega
    have hexp_40 : 18 * L * L - 6 * L < 40 * L * r := by
      have h1 : (18 * L - 6) * L = 18 * L * L - 6 * L := by rw [Nat.mul_sub_right_distrib]
      have h2 : (40 * L - 6) * r ≤ (40 * L) * r := Nat.mul_le_mul_right r (by omega)
      omega
    have h40 : 18 * L < 40 * r + 6 := by
      by_cases hge : 40 * r + 6 ≤ 18 * L
      · have hmul : (40 * r + 6) * L ≤ (18 * L) * L := Nat.mul_le_mul_right L hge
        rw [Nat.add_mul] at hmul
        have : 40 * r * L = 40 * L * r := by ac_rfl
        omega
      · omega
    omega
  · omega


/-! ## Section 4: `No-Go #15` (`44D` Thm D2(2) + D0) -/

/-- **Theorem D2(2) (`No-Go #15`: `2^k`-Periodic CRT Lift Indistinguishability)**:
    For every `k ≥ 1`, `r₂ < 2^k` in `R_k^{(0)}` (`InEK k r₂`), and every `M ≥ 1`,
    the lift `n = r₂ + 2^{2k} * M` satisfies `n < T^t(n)` for all `1 ≤ t ≤ k`. -/
theorem nogo15_crt_2k_lift_gt {k r2 M : Nat} (hk : 1 ≤ k) (hr2 : r2 < 2 ^ k)
    (hIn : InEK k r2) (hM : 1 ≤ M) :
    ∀ t : Nat, 1 ≤ t → t ≤ k → r2 + 2 ^ (2 * k) * M < iterT t (r2 + 2 ^ (2 * k) * M) := by
  have _ := hk
  intro t ht1 htk
  have hexp : 2 ^ (2 * k) * M = (2 ^ (2 * k - t) * M) * 2 ^ t := by
    have hsplit : 2 * k = (2 * k - t) + t := by omega
    conv => lhs; arg 1; rw [hsplit, Nat.pow_add]
    ac_rfl
  have hid := (iterT_add_mul_pow2 t (2 ^ (2 * k - t) * M) r2).2
  rw [hexp, hid]
  have hS := hIn t ht1 htk
  have hpow_ge : 2 ^ t + 1 ≤ 3 ^ oddCount t r2 := by omega
  have hmul_ge : (2 ^ (2 * k - t) * M) * (2 ^ t + 1) ≤ (2 ^ (2 * k - t) * M) * 3 ^ oddCount t r2 :=
    Nat.mul_le_mul_left _ hpow_ge
  rw [Nat.mul_add, Nat.mul_one, ← hexp] at hmul_ge
  have hk_le : k ≤ 2 * k - t := by omega
  have h2k_le : 2 ^ k ≤ 2 ^ (2 * k - t) * M := by
    have h1 : 2 ^ k ≤ 2 ^ (2 * k - t) := Nat.pow_le_pow_right (by decide) hk_le
    have h2 : 2 ^ (2 * k - t) ≤ 2 ^ (2 * k - t) * M := Nat.le_mul_of_pos_right _ hM
    exact Nat.le_trans h1 h2
  omega

/-- **Theorem D2(2) Across `ℤ/3^m ℤ`**: For any `r₂ < 2^k` in `R_k^{(0)}` and ANY `r₃ (mod 3^m)`,
    there exists `M ≥ 1` such that `n = r₂ + 2^{2k} * M` hits `r₃ (mod 3^m)` AND stays `> n` for `1 ≤ t ≤ k`. -/
theorem nogo15_crt_2k_lift_mod_pow3 (k m r2 r3 : Nat) (hk : 1 ≤ k) (hr2 : r2 < 2 ^ k)
    (hIn : InEK k r2) :
    ∃ M : Nat, 1 ≤ M ∧ (r2 + 2 ^ (2 * k) * M) % 3 ^ m = r3 % 3 ^ m ∧
      ∀ t : Nat, 1 ≤ t → t ≤ k → r2 + 2 ^ (2 * k) * M < iterT t (r2 + 2 ^ (2 * k) * M) := by
  have h3pos : 0 < 3 ^ m := Nat.pow_pos (by decide)
  obtain ⟨M0, _, hM0⟩ := tr_crt_pow2_pow3_solve (2 * k) m (r3 % 3 ^ m + 3 ^ m - r2 % 3 ^ m)
  let M := M0 + 3 ^ m
  have hM_pos : 1 ≤ M := by omega
  have hmod3 : (r2 + 2 ^ (2 * k) * M) % 3 ^ m = r3 % 3 ^ m := by
    dsimp only [M]
    have hmul : 2 ^ (2 * k) * (M0 + 3 ^ m) = 2 ^ (2 * k) * M0 + 2 ^ (2 * k) * 3 ^ m := by
      rw [Nat.mul_add]
    rw [hmul, ← Nat.add_assoc, Nat.add_mul_mod_self_right, Nat.add_mod, hM0]
    have ha : r2 % 3 ^ m < 3 ^ m := Nat.mod_lt r2 h3pos
    have hb : r3 % 3 ^ m < 3 ^ m := Nat.mod_lt r3 h3pos
    by_cases hle : r2 % 3 ^ m ≤ r3 % 3 ^ m
    · have hmod_eq : (r3 % 3 ^ m + 3 ^ m - r2 % 3 ^ m) % 3 ^ m = r3 % 3 ^ m - r2 % 3 ^ m := by
        have hadd : r3 % 3 ^ m + 3 ^ m - r2 % 3 ^ m = 3 ^ m + (r3 % 3 ^ m - r2 % 3 ^ m) := by omega
        rw [hadd, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmod_eq]
      have hsum : r2 % 3 ^ m + (r3 % 3 ^ m - r2 % 3 ^ m) = r3 % 3 ^ m := by omega
      rw [hsum, Nat.mod_eq_of_lt hb]
    · have hlt : r3 % 3 ^ m < r2 % 3 ^ m := by omega
      have hmod_eq : (r3 % 3 ^ m + 3 ^ m - r2 % 3 ^ m) % 3 ^ m = r3 % 3 ^ m + 3 ^ m - r2 % 3 ^ m :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmod_eq]
      have hsum : r2 % 3 ^ m + (r3 % 3 ^ m + 3 ^ m - r2 % 3 ^ m) = 3 ^ m + r3 % 3 ^ m := by omega
      rw [hsum, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb]
  exact ⟨M, hM_pos, hmod3, nogo15_crt_2k_lift_gt hk hr2 hIn hM_pos⟩

/-- **`[1, 2^{k+1})` Box Lift**: `r₂ + 2^k` stays strictly `> 2^k` for `1 ≤ t ≤ k`. -/
theorem nogo15_box_lift_gt {k r2 : Nat} (hk : 1 ≤ k) (_hr2 : r2 < 2 ^ k) (hIn : InEK k r2) :
    ∀ t : Nat, 1 ≤ t → t ≤ k → 2 ^ k < iterT t (r2 + 2 ^ k) := by
  have _ := hk
  intro t ht1 htk
  have hexp : 2 ^ k = 2 ^ (k - t) * 2 ^ t := by
    have hsplit : k = (k - t) + t := by omega
    conv => lhs; rw [hsplit, Nat.pow_add]
  have hid := (iterT_add_mul_pow2 t (2 ^ (k - t)) r2).2
  rw [hexp, hid]
  have hS := hIn t ht1 htk
  have hpow_ge : 2 ^ t + 1 ≤ 3 ^ oddCount t r2 := by omega
  have hmul_ge : 2 ^ (k - t) * (2 ^ t + 1) ≤ 2 ^ (k - t) * 3 ^ oddCount t r2 :=
    Nat.mul_le_mul_left _ hpow_ge
  rw [Nat.mul_add, Nat.mul_one, ← hexp] at hmul_ge
  have h2pos : 1 ≤ 2 ^ (k - t) := Nat.pow_pos (by decide)
  omega

/-- Fast 64-bit dyadic power enclosures for `D0` exact integer-power Chernoff brackets. -/
private def natLog2Fuel : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, m => if m < 2 then 0 else 1 + natLog2Fuel f (m / 2)

private def chooseShift64 (m : Nat) : Nat :=
  let l := natLog2Fuel 256 m
  if l ≤ 64 then 0 else l - 64

private def shiftCeil (m e s : Nat) : Nat × Nat :=
  let p := 2 ^ s
  ((m + p - 1) / p, e + s)

private def shiftFloor (m e s : Nat) : Nat × Nat :=
  (m / 2 ^ s, e + s)

private def powCeil64Aux : Nat → Nat → Nat → Nat × Nat
  | 0, _, _ => (2 ^ 64, 0)
  | fuel + 1, x, n =>
    if n = 0 then (2 ^ 64, 0)
    else
      let (m, e) := powCeil64Aux fuel x (n / 2)
      let m2 := (m * m + 2 ^ 64 - 1) / 2 ^ 64
      if n % 2 = 0 then
        shiftCeil m2 (2 * e) (chooseShift64 m2)
      else
        shiftCeil (m2 * x) (2 * e) (chooseShift64 (m2 * x))

private def powCeil64 (x n : Nat) : Nat × Nat :=
  powCeil64Aux 32 x n

private def powFloor64Aux : Nat → Nat → Nat → Nat × Nat
  | 0, _, _ => (2 ^ 64, 0)
  | fuel + 1, x, n =>
    if n = 0 then (2 ^ 64, 0)
    else
      let (m, e) := powFloor64Aux fuel x (n / 2)
      let m2 := (m * m) / 2 ^ 64
      if n % 2 = 0 then
        shiftFloor m2 (2 * e) (chooseShift64 m2)
      else
        shiftFloor (m2 * x) (2 * e) (chooseShift64 (m2 * x))

private def powFloor64 (x n : Nat) : Nat × Nat :=
  powFloor64Aux 32 x n

private theorem shiftCeil_spec (m e s : Nat) :
    m * 2 ^ e ≤ (shiftCeil m e s).1 * 2 ^ (shiftCeil m e s).2 := by
  simp only [shiftCeil]
  have hp_pos : 0 < 2 ^ s := Nat.pow_pos (by decide)
  have hceil : m ≤ ((m + 2 ^ s - 1) / 2 ^ s) * 2 ^ s := by
    have hdiv := Nat.div_add_mod (m + 2 ^ s - 1) (2 ^ s)
    have hmod := Nat.mod_lt (m + 2 ^ s - 1) hp_pos
    rw [Nat.mul_comm] at hdiv
    omega
  have h1 := Nat.mul_le_mul_right (2 ^ e) hceil
  rw [Nat.mul_assoc, Nat.mul_comm (2 ^ s) (2 ^ e), ← Nat.pow_add] at h1
  exact h1

private theorem shiftFloor_spec (m e s : Nat) :
    (shiftFloor m e s).1 * 2 ^ (shiftFloor m e s).2 ≤ m * 2 ^ e := by
  simp only [shiftFloor]
  have hfl : (m / 2 ^ s) * 2 ^ s ≤ m := Nat.div_mul_le_self m (2 ^ s)
  have h1 := Nat.mul_le_mul_right (2 ^ e) hfl
  rw [Nat.mul_assoc, Nat.mul_comm (2 ^ s) (2 ^ e), ← Nat.pow_add] at h1
  exact h1

private theorem powCeil64Aux_spec :
    ∀ fuel x n : Nat, n < 2 ^ fuel →
      x ^ n * 2 ^ 64 ≤ (powCeil64Aux fuel x n).1 * 2 ^ (powCeil64Aux fuel x n).2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro x n hn
    have hn0 : n = 0 := by omega
    subst hn0
    simp [powCeil64Aux]
  | succ fuel ih =>
    intro x n hn
    simp only [powCeil64Aux]
    by_cases h0 : n = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hhalf_lt : n / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at hn; omega
      have hih := ih x (n / 2) hhalf_lt
      let p := powCeil64Aux fuel x (n / 2)
      have hsq : (x ^ (n / 2) * 2 ^ 64) ^ 2 ≤ (p.1 * 2 ^ p.2) ^ 2 :=
        Nat.pow_le_pow_left hih 2
      have hL : (x ^ (n / 2) * 2 ^ 64) ^ 2 = x ^ (2 * (n / 2)) * 2 ^ 64 * 2 ^ 64 := by
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (n / 2) 2]
        have : 2 ^ (64 * 2) = 2 ^ 64 * 2 ^ 64 := by rw [← Nat.pow_add]
        rw [this]; ac_rfl
      have hR : (p.1 * 2 ^ p.2) ^ 2 = p.1 * p.1 * 2 ^ (2 * p.2) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.pow_two, Nat.mul_comm p.2 2]
      rw [hL, hR] at hsq
      have h264 : 0 < 2 ^ 64 := Nat.pow_pos (by decide)
      have hceil : p.1 * p.1 ≤ ((p.1 * p.1 + 2 ^ 64 - 1) / 2 ^ 64) * 2 ^ 64 := by
        have hdiv := Nat.div_add_mod (p.1 * p.1 + 2 ^ 64 - 1) (2 ^ 64)
        have hmod := Nat.mod_lt (p.1 * p.1 + 2 ^ 64 - 1) h264
        rw [Nat.mul_comm] at hdiv
        omega
      have hmul_ceil : p.1 * p.1 * 2 ^ (2 * p.2) ≤
          (((p.1 * p.1 + 2 ^ 64 - 1) / 2 ^ 64) * 2 ^ (2 * p.2)) * 2 ^ 64 := by
        have h1 := Nat.mul_le_mul_right (2 ^ (2 * p.2)) hceil
        have ha : ((p.1 * p.1 + 2 ^ 64 - 1) / 2 ^ 64) * 2 ^ 64 * 2 ^ (2 * p.2) =
            ((p.1 * p.1 + 2 ^ 64 - 1) / 2 ^ 64) * 2 ^ (2 * p.2) * 2 ^ 64 := by ac_rfl
        rw [ha] at h1
        exact h1
      have hcancel := tr_le_of_mul_le_mul_right (Nat.le_trans hsq hmul_ceil) h264
      by_cases hev : n % 2 = 0
      · simp only [hev, ↓reduceIte]
        have hn_eq : n = 2 * (n / 2) := by omega
        (conv => lhs; rw [hn_eq])
        exact Nat.le_trans hcancel (shiftCeil_spec _ _ _)
      · simp only [hev, ↓reduceIte]
        have hn_eq : n = 2 * (n / 2) + 1 := by omega
        have hmul : x ^ n * 2 ^ 64 = (x ^ (2 * (n / 2)) * 2 ^ 64) * x := by
          (conv => lhs; rw [hn_eq, Nat.pow_succ]); ac_rfl
        rw [hmul]
        have h1 : (x ^ (2 * (n / 2)) * 2 ^ 64) * x ≤
            (((p.1 * p.1 + 2 ^ 64 - 1) / 2 ^ 64) * x) * 2 ^ (2 * p.2) := by
          have := Nat.mul_le_mul_right x hcancel
          have ha : ((p.1 * p.1 + 2 ^ 64 - 1) / 2 ^ 64) * 2 ^ (2 * p.2) * x =
              (((p.1 * p.1 + 2 ^ 64 - 1) / 2 ^ 64) * x) * 2 ^ (2 * p.2) := by ac_rfl
          rwa [ha] at this
        exact Nat.le_trans h1 (shiftCeil_spec _ _ _)

private theorem powFloor64Aux_spec :
    ∀ fuel x n : Nat, n < 2 ^ fuel →
      (powFloor64Aux fuel x n).1 * 2 ^ (powFloor64Aux fuel x n).2 ≤ x ^ n * 2 ^ 64 := by
  intro fuel
  induction fuel with
  | zero =>
    intro x n hn
    have hn0 : n = 0 := by omega
    subst hn0
    simp [powFloor64Aux]
  | succ fuel ih =>
    intro x n hn
    simp only [powFloor64Aux]
    by_cases h0 : n = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hhalf_lt : n / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at hn; omega
      have hih := ih x (n / 2) hhalf_lt
      let p := powFloor64Aux fuel x (n / 2)
      have hsq : (p.1 * 2 ^ p.2) ^ 2 ≤ (x ^ (n / 2) * 2 ^ 64) ^ 2 :=
        Nat.pow_le_pow_left hih 2
      have hR : (x ^ (n / 2) * 2 ^ 64) ^ 2 = x ^ (2 * (n / 2)) * 2 ^ 64 * 2 ^ 64 := by
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (n / 2) 2]
        have : 2 ^ (64 * 2) = 2 ^ 64 * 2 ^ 64 := by rw [← Nat.pow_add]
        rw [this]; ac_rfl
      have hL : (p.1 * 2 ^ p.2) ^ 2 = p.1 * p.1 * 2 ^ (2 * p.2) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.pow_two, Nat.mul_comm p.2 2]
      rw [hL, hR] at hsq
      have h264 : 0 < 2 ^ 64 := Nat.pow_pos (by decide)
      have hfl : ((p.1 * p.1) / 2 ^ 64) * 2 ^ 64 ≤ p.1 * p.1 :=
        Nat.div_mul_le_self (p.1 * p.1) (2 ^ 64)
      have hmul_fl : (((p.1 * p.1) / 2 ^ 64) * 2 ^ (2 * p.2)) * 2 ^ 64 ≤
          p.1 * p.1 * 2 ^ (2 * p.2) := by
        have h1 := Nat.mul_le_mul_right (2 ^ (2 * p.2)) hfl
        have ha : ((p.1 * p.1) / 2 ^ 64) * 2 ^ 64 * 2 ^ (2 * p.2) =
            ((p.1 * p.1) / 2 ^ 64) * 2 ^ (2 * p.2) * 2 ^ 64 := by ac_rfl
        rwa [ha] at h1
      have hcancel := tr_le_of_mul_le_mul_right (Nat.le_trans hmul_fl hsq) h264
      by_cases hev : n % 2 = 0
      · simp only [hev, ↓reduceIte]
        have hn_eq : n = 2 * (n / 2) := by omega
        (conv => rhs; rw [hn_eq])
        exact Nat.le_trans (shiftFloor_spec _ _ _) hcancel
      · simp only [hev, ↓reduceIte]
        have hn_eq : n = 2 * (n / 2) + 1 := by omega
        have hmul : x ^ n * 2 ^ 64 = (x ^ (2 * (n / 2)) * 2 ^ 64) * x := by
          (conv => lhs; rw [hn_eq, Nat.pow_succ]); ac_rfl
        rw [hmul]
        have h1 : (((p.1 * p.1) / 2 ^ 64) * x) * 2 ^ (2 * p.2) ≤
            (x ^ (2 * (n / 2)) * 2 ^ 64) * x := by
          have := Nat.mul_le_mul_right x hcancel
          have ha : ((p.1 * p.1) / 2 ^ 64) * 2 ^ (2 * p.2) * x =
              (((p.1 * p.1) / 2 ^ 64) * x) * 2 ^ (2 * p.2) := by ac_rfl
          rwa [ha] at this
        exact Nat.le_trans (shiftFloor_spec _ _ _) h1

private theorem powCeil64_spec {x n : Nat} (hn : n < 2 ^ 32) :
    x ^ n * 2 ^ 64 ≤ (powCeil64 x n).1 * 2 ^ (powCeil64 x n).2 :=
  powCeil64Aux_spec 32 x n hn

private theorem powFloor64_spec {x n : Nat} (hn : n < 2 ^ 32) :
    (powFloor64 x n).1 * 2 ^ (powFloor64 x n).2 ≤ x ^ n * 2 ^ 64 :=
  powFloor64Aux_spec 32 x n hn

private theorem dyadic_lt_of_bound {X Y : Nat} (mX eX mY eY : Nat)
    (hX : X * 2 ^ 64 ≤ mX * 2 ^ eX)
    (hY : mY * 2 ^ eY ≤ Y * 2 ^ 64)
    (hcmp : if eX ≤ eY then mX < mY * 2 ^ (eY - eX)
            else mX * 2 ^ (eX - eY) < mY) :
    X < Y := by
  have h264 : 0 < 2 ^ 64 := Nat.pow_pos (by decide)
  have hlt : mX * 2 ^ eX < mY * 2 ^ eY := by
    by_cases hle : eX ≤ eY
    · simp only [hle, ↓reduceIte] at hcmp
      have hm := Nat.mul_lt_mul_of_pos_right hcmp (Nat.pow_pos (by decide : 0 < 2) (n := eX))
      have hpow : mY * 2 ^ (eY - eX) * 2 ^ eX = mY * 2 ^ eY := by
        rw [Nat.mul_assoc, ← Nat.pow_add]
        congr 2; omega
      rwa [hpow] at hm
    · simp only [hle, ↓reduceIte] at hcmp
      have hm := Nat.mul_lt_mul_of_pos_right hcmp (Nat.pow_pos (by decide : 0 < 2) (n := eY))
      have hpow : mX * 2 ^ (eX - eY) * 2 ^ eY = mX * 2 ^ eX := by
        rw [Nat.mul_assoc, ← Nat.pow_add]
        congr 2; omega
      rwa [hpow] at hm
  have hmul : X * 2 ^ 64 < Y * 2 ^ 64 := Nat.lt_of_le_of_lt hX (Nat.lt_of_lt_of_le hlt hY)
  exact Nat.lt_of_mul_lt_mul_right hmul

private theorem dyadic_lt_pow2_right {X : Nat} (eY mX eX : Nat)
    (hX : X * 2 ^ 64 ≤ mX * 2 ^ eX)
    (hcmp : if eX ≤ eY then mX < 2 ^ 64 * 2 ^ (eY - eX) else mX * 2 ^ (eX - eY) < 2 ^ 64) :
    X < 2 ^ eY :=
  dyadic_lt_of_bound mX eX (2 ^ 64) eY hX (Nat.le_of_eq (Nat.mul_comm (2 ^ 64) (2 ^ eY))) hcmp

private theorem dyadic_lt_pow2_left (eX : Nat) {Y : Nat} (mY eY : Nat)
    (hY : mY * 2 ^ eY ≤ Y * 2 ^ 64)
    (hcmp : if eX ≤ eY then 2 ^ 64 < mY * 2 ^ (eY - eX) else 2 ^ 64 * 2 ^ (eX - eY) < mY) :
    2 ^ eX < Y :=
  dyadic_lt_of_bound (2 ^ 64) eX mY eY (Nat.le_of_eq (Nat.mul_comm (2 ^ eX) (2 ^ 64))) hY hcmp

private def foldDyadicState : List (Nat × Nat × Nat) → Nat → Nat → Nat → Nat × Nat × Nat
  | [], n, m, e => (n, m, e)
  | (bit, m', s) :: rest, n, _, e => foldDyadicState rest (2 * n + bit) m' (2 * e + s)

private def checkCeilSteps (x : Nat) : Nat → Nat → Nat → List (Nat × Nat × Nat) → Bool
  | _, _, _, [] => true
  | n, m, e, (bit, m', s) :: rest =>
    let m2 := (m * m + 2 ^ 64 - 1) / 2 ^ 64
    let mRaw := if bit = 0 then m2 else m2 * x
    let p := 2 ^ s
    decide ((bit = 0 ∨ bit = 1) ∧ (mRaw + p - 1) / p ≤ m') &&
      checkCeilSteps x (2 * n + bit) m' (2 * e + s) rest

private def checkFloorSteps (x : Nat) : Nat → Nat → Nat → List (Nat × Nat × Nat) → Bool
  | _, _, _, [] => true
  | n, m, e, (bit, m', s) :: rest =>
    let m2 := (m * m) / 2 ^ 64
    let mRaw := if bit = 0 then m2 else m2 * x
    decide ((bit = 0 ∨ bit = 1) ∧ m' ≤ mRaw / 2 ^ s) &&
      checkFloorSteps x (2 * n + bit) m' (2 * e + s) rest

private theorem checkCeilSteps_spec (x : Nat) :
    ∀ steps : List (Nat × Nat × Nat), ∀ n m e : Nat,
      x ^ n * 2 ^ 64 ≤ m * 2 ^ e →
      checkCeilSteps x n m e steps = true →
      let res := foldDyadicState steps n m e
      x ^ res.1 * 2 ^ 64 ≤ res.2.1 * 2 ^ res.2.2 := by
  intro steps
  induction steps with
  | nil =>
    intro n m e h _
    exact h
  | cons hd rest ih =>
    rcases hd with ⟨bit, m', s⟩
    intro n m e h hchk
    simp only [checkCeilSteps, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hbit, hm'⟩, hrest⟩
    have h264 : 0 < 2 ^ 64 := Nat.pow_pos (by decide)
    have hsq : (x ^ n * 2 ^ 64) ^ 2 ≤ (m * 2 ^ e) ^ 2 := Nat.pow_le_pow_left h 2
    have hL : (x ^ n * 2 ^ 64) ^ 2 = x ^ (2 * n) * 2 ^ 64 * 2 ^ 64 := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm n 2]
      have : 2 ^ (64 * 2) = 2 ^ 64 * 2 ^ 64 := by rw [← Nat.pow_add]
      rw [this]; ac_rfl
    have hR : (m * 2 ^ e) ^ 2 = m * m * 2 ^ (2 * e) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.pow_two, Nat.mul_comm e 2]
    rw [hL, hR] at hsq
    let m2 := (m * m + 2 ^ 64 - 1) / 2 ^ 64
    have hceil : m * m ≤ m2 * 2 ^ 64 := by
      have hdiv := Nat.div_add_mod (m * m + 2 ^ 64 - 1) (2 ^ 64)
      have hmod := Nat.mod_lt (m * m + 2 ^ 64 - 1) h264
      rw [Nat.mul_comm] at hdiv
      omega
    have hmul_ceil : m * m * 2 ^ (2 * e) ≤ m2 * 2 ^ (2 * e) * 2 ^ 64 := by
      have h1 := Nat.mul_le_mul_right (2 ^ (2 * e)) hceil
      have ha : m2 * 2 ^ 64 * 2 ^ (2 * e) = m2 * 2 ^ (2 * e) * 2 ^ 64 := by ac_rfl
      rwa [ha] at h1
    have hcancel := tr_le_of_mul_le_mul_right (Nat.le_trans hsq hmul_ceil) h264
    let mRaw := if bit = 0 then m2 else m2 * x
    have hraw : x ^ (2 * n + bit) * 2 ^ 64 ≤ mRaw * 2 ^ (2 * e) := by
      rcases hbit with rfl | rfl
      · simpa [mRaw] using hcancel
      · simp only [mRaw, (by decide : (1 : Nat) ≠ 0), ↓reduceIte]
        have hmul : x ^ (2 * n + 1) * 2 ^ 64 = (x ^ (2 * n) * 2 ^ 64) * x := by
          (conv => lhs; rw [Nat.pow_succ]); ac_rfl
        rw [hmul]
        have h1 := Nat.mul_le_mul_right x hcancel
        have ha : m2 * 2 ^ (2 * e) * x = (m2 * x) * 2 ^ (2 * e) := by ac_rfl
        rwa [ha] at h1
    have hshift : mRaw * 2 ^ (2 * e) ≤ m' * 2 ^ (2 * e + s) := by
      have hs_pos : 0 < 2 ^ s := Nat.pow_pos (by decide)
      have hdiv := Nat.div_add_mod (mRaw + 2 ^ s - 1) (2 ^ s)
      have hmod := Nat.mod_lt (mRaw + 2 ^ s - 1) hs_pos
      have hm_le : mRaw ≤ ((mRaw + 2 ^ s - 1) / 2 ^ s) * 2 ^ s := by
        rw [Nat.mul_comm] at hdiv; omega
      have hm_le' : mRaw ≤ m' * 2 ^ s := Nat.le_trans hm_le (Nat.mul_le_mul_right (2 ^ s) hm')
      have h1 := Nat.mul_le_mul_right (2 ^ (2 * e)) hm_le'
      rw [Nat.mul_assoc, Nat.mul_comm (2 ^ s) (2 ^ (2 * e)), ← Nat.pow_add] at h1
      exact h1
    exact ih (2 * n + bit) m' (2 * e + s) (Nat.le_trans hraw hshift) hrest

private theorem checkFloorSteps_spec (x : Nat) :
    ∀ steps : List (Nat × Nat × Nat), ∀ n m e : Nat,
      m * 2 ^ e ≤ x ^ n * 2 ^ 64 →
      checkFloorSteps x n m e steps = true →
      let res := foldDyadicState steps n m e
      res.2.1 * 2 ^ res.2.2 ≤ x ^ res.1 * 2 ^ 64 := by
  intro steps
  induction steps with
  | nil =>
    intro n m e h _
    exact h
  | cons hd rest ih =>
    rcases hd with ⟨bit, m', s⟩
    intro n m e h hchk
    simp only [checkFloorSteps, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hbit, hm'⟩, hrest⟩
    have h264 : 0 < 2 ^ 64 := Nat.pow_pos (by decide)
    have hsq : (m * 2 ^ e) ^ 2 ≤ (x ^ n * 2 ^ 64) ^ 2 := Nat.pow_le_pow_left h 2
    have hR : (x ^ n * 2 ^ 64) ^ 2 = x ^ (2 * n) * 2 ^ 64 * 2 ^ 64 := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm n 2]
      have : 2 ^ (64 * 2) = 2 ^ 64 * 2 ^ 64 := by rw [← Nat.pow_add]
      rw [this]; ac_rfl
    have hL : (m * 2 ^ e) ^ 2 = m * m * 2 ^ (2 * e) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.pow_two, Nat.mul_comm e 2]
    rw [hL, hR] at hsq
    let m2 := (m * m) / 2 ^ 64
    have hfl : m2 * 2 ^ 64 ≤ m * m := Nat.div_mul_le_self (m * m) (2 ^ 64)
    have hmul_fl : m2 * 2 ^ (2 * e) * 2 ^ 64 ≤ m * m * 2 ^ (2 * e) := by
      have h1 := Nat.mul_le_mul_right (2 ^ (2 * e)) hfl
      have ha : m2 * 2 ^ 64 * 2 ^ (2 * e) = m2 * 2 ^ (2 * e) * 2 ^ 64 := by ac_rfl
      rwa [ha] at h1
    have hcancel := tr_le_of_mul_le_mul_right (Nat.le_trans hmul_fl hsq) h264
    let mRaw := if bit = 0 then m2 else m2 * x
    have hraw : mRaw * 2 ^ (2 * e) ≤ x ^ (2 * n + bit) * 2 ^ 64 := by
      rcases hbit with rfl | rfl
      · simpa [mRaw] using hcancel
      · simp only [mRaw, (by decide : (1 : Nat) ≠ 0), ↓reduceIte]
        have hmul : x ^ (2 * n + 1) * 2 ^ 64 = (x ^ (2 * n) * 2 ^ 64) * x := by
          (conv => lhs; rw [Nat.pow_succ]); ac_rfl
        rw [hmul]
        have h1 := Nat.mul_le_mul_right x hcancel
        have ha : m2 * 2 ^ (2 * e) * x = (m2 * x) * 2 ^ (2 * e) := by ac_rfl
        rwa [ha] at h1
    have hshift : m' * 2 ^ (2 * e + s) ≤ mRaw * 2 ^ (2 * e) := by
      have hm_le' : m' * 2 ^ s ≤ mRaw :=
        Nat.le_trans (Nat.mul_le_mul_right (2 ^ s) hm') (Nat.div_mul_le_self mRaw (2 ^ s))
      have h1 := Nat.mul_le_mul_right (2 ^ (2 * e)) hm_le'
      rw [Nat.mul_assoc, Nat.mul_comm (2 ^ s) (2 ^ (2 * e)), ← Nat.pow_add] at h1
      exact h1
    exact ih (2 * n + bit) m' (2 * e + s) (Nat.le_trans hshift hraw) hrest

private theorem checkCeilSteps_eq (x : Nat) (steps : List (Nat × Nat × Nat)) (n' m' e' : Nat)
    (hchk : checkCeilSteps x 0 (2 ^ 64) 0 steps = true)
    (hres : foldDyadicState steps 0 (2 ^ 64) 0 = (n', m', e')) :
    x ^ n' * 2 ^ 64 ≤ m' * 2 ^ e' := by
  have h := checkCeilSteps_spec x steps 0 (2 ^ 64) 0 (by simp) hchk
  dsimp only at h
  rw [hres] at h
  exact h

private theorem checkFloorSteps_eq (x : Nat) (steps : List (Nat × Nat × Nat)) (n' m' e' : Nat)
    (hchk : checkFloorSteps x 0 (2 ^ 64) 0 steps = true)
    (hres : foldDyadicState steps 0 (2 ^ 64) 0 = (n', m', e')) :
    m' * 2 ^ e' ≤ x ^ n' * 2 ^ 64 := by
  have h := checkFloorSteps_spec x steps 0 (2 ^ 64) 0 (by simp) hchk
  dsimp only at h
  rw [hres] at h
  exact h

/-- **`D0` Exact `α₀ = log_3 2` Integer-Power Bracket (`44D` §0)**:
    `3^{63092} < 2^{100000} < 3^{63093}` (certified with 64-bit dyadic bounds). -/
theorem nogo15_d0_alpha0_bracket :
    3 ^ 63092 < 2 ^ 100000 ∧ 2 ^ 100000 < 3 ^ 63093 := by
  let s3a : List (Nat × Nat × Nat) :=
    [(1, 27670116110564327424, 1), (1, 31128880624384868352, 2), (1, 19698744770118549504, 3),
     (1, 31553580184752881664, 1), (0, 26986562465909833728, 1), (1, 29609881999354951677, 2),
     (1, 35646335818631074566, 2), (0, 34441342391299757603, 1), (0, 32152179836585149849, 1),
     (1, 21015144951462726482, 3), (1, 35911729102406719094, 1), (1, 26217071464714507585, 3),
     (0, 18630248065444319967, 1), (1, 28223366269389116430, 1), (0, 21590758791719585642, 1),
     (0, 25270631138998280208, 0)]
  let s3b : List (Nat × Nat × Nat) :=
    [(1, 27670116110564327424, 1), (1, 31128880624384868352, 2), (1, 19698744770118549504, 3),
     (1, 31553580184752881664, 1), (0, 26986562465909833728, 1), (1, 29609881999354951675, 2),
     (1, 35646335818631074560, 2), (0, 34441342391299757590, 1), (0, 32152179836585149823, 1),
     (1, 21015144951462726447, 3), (1, 35911729102406718972, 1), (1, 26217071464714507406, 3),
     (0, 18630248065444319711, 1), (1, 28223366269389115651, 1), (0, 21590758791719584449, 1),
     (1, 18952973354248708060, 2)]
  constructor
  · have hA0 := checkCeilSteps_eq 3 s3a 63092 25270631138998280208 99998 (by decide) (by decide)
    apply dyadic_lt_pow2_right 100000 25270631138998280208 99998
    · exact hA0
    · decide
  · have hB0 := checkFloorSteps_eq 3 s3b 63093 18952973354248708060 100000 (by decide) (by decide)
    apply dyadic_lt_pow2_left 100000 18952973354248708060 100000
    · exact hB0
    · decide

private theorem d0_chernoff_combine_spec (mC eC mD eD X Y K : Nat)
    (hC : mC * 2 ^ eC ≤ X * 2 ^ 64) (hD : mD * 2 ^ eD ≤ Y * 2 ^ 64) :
    let mCD := (mC * mD) / 2 ^ 64
    let pCD := shiftFloor mCD (eC + eD + K) (chooseShift64 mCD)
    pCD.1 * 2 ^ pCD.2 ≤ (2 ^ K * X * Y) * 2 ^ 64 := by
  intro mCD pCD
  have h264 : 0 < 2 ^ 64 := Nat.pow_pos (by decide)
  have hfl : mCD * 2 ^ 64 ≤ mC * mD := Nat.div_mul_le_self (mC * mD) (2 ^ 64)
  have hCD_mul : mCD * 2 ^ (eC + eD + K) * 2 ^ 64 ≤
      2 ^ K * (mC * 2 ^ eC) * (mD * 2 ^ eD) := by
    have h1 := Nat.mul_le_mul_right (2 ^ (eC + eD + K)) hfl
    have hL : mCD * 2 ^ 64 * 2 ^ (eC + eD + K) =
        mCD * 2 ^ (eC + eD + K) * 2 ^ 64 := by
      rw [Nat.mul_assoc, Nat.mul_comm (2 ^ 64) (2 ^ (eC + eD + K)), ← Nat.mul_assoc]
    have hR : mC * mD * 2 ^ (eC + eD + K) =
        2 ^ K * (mC * 2 ^ eC) * (mD * 2 ^ eD) := by
      rw [Nat.pow_add (2 : Nat) (eC + eD) K, Nat.pow_add (2 : Nat) eC eD]
      have hcomm : mC * mD * (2 ^ eC * 2 ^ eD * 2 ^ K) =
          2 ^ K * (mC * 2 ^ eC) * (mD * 2 ^ eD) := by
        calc
          mC * mD * (2 ^ eC * 2 ^ eD * 2 ^ K) =
              (mC * mD * (2 ^ eC * 2 ^ eD)) * 2 ^ K :=
            (Nat.mul_assoc (mC * mD) (2 ^ eC * 2 ^ eD) (2 ^ K)).symm
          _ = 2 ^ K * (mC * mD * (2 ^ eC * 2 ^ eD)) := Nat.mul_comm _ (2 ^ K)
          _ = 2 ^ K * (mC * (mD * (2 ^ eC * 2 ^ eD))) := by rw [Nat.mul_assoc mC mD]
          _ = 2 ^ K * (mC * ((2 ^ eC * 2 ^ eD) * mD)) := by rw [Nat.mul_comm mD (2 ^ eC * 2 ^ eD)]
          _ = 2 ^ K * (mC * (2 ^ eC * (2 ^ eD * mD))) := by rw [Nat.mul_assoc (2 ^ eC) (2 ^ eD) mD]
          _ = 2 ^ K * (mC * (2 ^ eC * (mD * 2 ^ eD))) := by rw [Nat.mul_comm (2 ^ eD) mD]
          _ = 2 ^ K * ((mC * 2 ^ eC) * (mD * 2 ^ eD)) := by rw [← Nat.mul_assoc mC (2 ^ eC) (mD * 2 ^ eD)]
          _ = 2 ^ K * (mC * 2 ^ eC) * (mD * 2 ^ eD) := (Nat.mul_assoc (2 ^ K) _ _).symm
      exact hcomm
    rwa [hL, hR] at h1
  have hprod_le : 2 ^ K * (mC * 2 ^ eC) * (mD * 2 ^ eD) ≤
      2 ^ K * (X * 2 ^ 64) * (Y * 2 ^ 64) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ K) hC) hD
  have hR_eq : 2 ^ K * (X * 2 ^ 64) * (Y * 2 ^ 64) =
      (2 ^ K * X * Y * 2 ^ 64) * 2 ^ 64 := by
    calc
      2 ^ K * (X * 2 ^ 64) * (Y * 2 ^ 64) =
          (2 ^ K * (X * 2 ^ 64) * Y) * 2 ^ 64 :=
        (Nat.mul_assoc (2 ^ K * (X * 2 ^ 64)) Y (2 ^ 64)).symm
      _ = (2 ^ K * X * 2 ^ 64 * Y) * 2 ^ 64 := by rw [← Nat.mul_assoc (2 ^ K) X (2 ^ 64)]
      _ = (2 ^ K * X * (2 ^ 64 * Y)) * 2 ^ 64 := by rw [Nat.mul_assoc (2 ^ K * X) (2 ^ 64) Y]
      _ = (2 ^ K * X * (Y * 2 ^ 64)) * 2 ^ 64 := by rw [Nat.mul_comm (2 ^ 64) Y]
      _ = (2 ^ K * X * Y * 2 ^ 64) * 2 ^ 64 := by rw [← Nat.mul_assoc (2 ^ K * X) Y (2 ^ 64)]
  have hle_total := Nat.le_trans hCD_mul hprod_le
  rw [hR_eq] at hle_total
  have hcancel := tr_le_of_mul_le_mul_right hle_total h264
  exact Nat.le_trans (shiftFloor_spec mCD (eC + eD + K) (chooseShift64 mCD)) hcancel

private theorem d0_square_step_eq {a b c d eA eB eC eD eA2 eB2 eC2 eD2 : Nat}
    (h : a ^ eA < b ^ eB * c ^ eC * d ^ eD)
    (hA : eA * 2 = eA2) (hB : eB * 2 = eB2) (hC : eC * 2 = eC2) (hD : eD * 2 = eD2) :
    a ^ eA2 < b ^ eB2 * c ^ eC2 * d ^ eD2 := by
  have hsq := tr_pow_lt_pow_left h (by decide : 1 ≤ 2)
  rw [← Nat.pow_mul, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at hsq
  rwa [hA, hB, hC, hD] at hsq

/-- **`D0` Exact Chernoff Rate-Function Bracket (`44D` §1 / `44RT_AUDIT_DEF` §1.1)**:
    `271014^{100000} < 2^{94998} * 100000^{36908} * 171014^{63092}` (via 64-bit dyadic enclosure). -/
theorem nogo15_d0_chernoff_bracket :
    271014 ^ 100000 < 2 ^ 94998 * 100000 ^ 36908 * 171014 ^ 63092 := by
  have hhalf : 271014 ^ 50000 < 2 ^ 47499 * 100000 ^ 18454 * 171014 ^ 31546 := by
    let sA : List (Nat × Nat × Nat) :=
      [(1, 19070914834565431296, 18), (1, 20383329977703161856, 18), (0, 22523223573751317319, 0),
       (0, 27500549588921160441, 0), (0, 20499016646806752328, 1), (0, 22779612586751641285, 0),
       (1, 29082032083986700290, 18), (1, 23700176730410488754, 19), (0, 30449730034105469090, 0),
       (1, 25981784671717206119, 19), (0, 36594703760734141615, 0), (1, 18763271470438827410, 20),
       (0, 19085230155881161428, 0), (0, 19745815773640076231, 0), (0, 21136371763416934541, 0),
       (0, 24218160643214809785, 0)]
    let sC : List (Nat × Nat × Nat) :=
      [(1, 28147497671065600000, 16), (0, 21474836480000000000, 1), (0, 25000000000000000000, 0),
       (1, 25849394142282114839, 17), (0, 36222716315306849467, 0), (0, 35564139991761239729, 1),
       (0, 34282690980578133244, 1), (0, 31856648961289175619, 1), (0, 27507458199335391978, 1),
       (0, 20509317350658704687, 1), (1, 34793871664029445562, 16), (0, 32813744814141139079, 1),
       (1, 22266499549798863389, 18), (1, 20505683399136881230, 17), (0, 22794431905460959638, 0)]
    let sD : List (Nat × Nat × Nat) :=
      [(1, 24068080833598062592, 17), (1, 20485895055567847424, 18), (1, 29683281015690743074, 17),
       (1, 31159883696564235344, 18), (0, 26317336764247702753, 1), (1, 24493784723036335698, 18),
       (1, 21216992054475496423, 18), (0, 24403263255614256588, 0), (0, 32283163638159417670, 0),
       (1, 36857357553058206570, 18), (1, 24020963127839698679, 19), (1, 20405763735064047624, 18),
       (0, 22572828676292247084, 0), (1, 36039104175523127450, 17), (0, 35204506133559174346, 1)]
    have hA_spec := checkCeilSteps_eq 271014 sA 50000 24218160643214809785 902400 (by decide) (by decide)
    have hC_spec := checkFloorSteps_eq 100000 sC 18454 22794431905460959638 306514 (by decide) (by decide)
    have hD_spec := checkFloorSteps_eq 171014 sD 31546 35204506133559174346 548387 (by decide) (by decide)
    let mCD := (22794431905460959638 * 35204506133559174346) / 2 ^ 64
    have hpCD : shiftFloor mCD (306514 + 548387 + 47499) (chooseShift64 mCD) =
        (21750903970378147317, 902401) := by decide
    have hCD_spec : 21750903970378147317 * 2 ^ 902401 ≤
        (2 ^ 47499 * 100000 ^ 18454 * 171014 ^ 31546) * 2 ^ 64 := by
      have h := d0_chernoff_combine_spec 22794431905460959638 306514 35204506133559174346 548387
        (100000 ^ 18454) (171014 ^ 31546) 47499 hC_spec hD_spec
      dsimp only at h
      rw [hpCD] at h
      dsimp only at h
      exact h
    apply dyadic_lt_of_bound 24218160643214809785 902400 21750903970378147317 902401
    · exact hA_spec
    · exact hCD_spec
    · decide
  apply d0_square_step_eq hhalf <;> decide


/-! ## Section 5: `No-Go #16a` (`44E` Thm E.1 — Affine Closure & `|S^*| ≤ 24x/Y`) -/

/-- Exit-channel antichain `B_Y = {b ∈ [Y, ⌊(4Y-4)/3⌋] | b % 4 = 1 ∧ b % 3 ≠ 0}`. -/
def exitAntichain (Y : Nat) : List Nat :=
  (List.range ((4 * Y - 4) / 3 + 1)).filter (fun b => decide (Y ≤ b ∧ b % 4 = 1 ∧ b % 3 ≠ 0))

private theorem mem_exitAntichain_iff {Y b : Nat} :
    b ∈ exitAntichain Y ↔ Y ≤ b ∧ b ≤ (4 * Y - 4) / 3 ∧ b % 4 = 1 ∧ b % 3 ≠ 0 := by
  unfold exitAntichain
  rw [List.mem_filter, List.mem_range]
  simp only [decide_eq_true_eq]
  omega

theorem nogo16a_antichain_card {Y : Nat} (hY : 120 ≤ Y) :
    Y ≤ 24 * (exitAntichain Y).length ∧ (exitAntichain Y).Nodup := by
  have hnd : (exitAntichain Y).Nodup := tr_nodup_filter _ _ (List.nodup_range _)
  -- Map `i < (Y - 1) / 36` to two elements `12 * ((Y + 11) / 12 + i) + 1` and `+ 5`?
  -- Even cleaner: take `k0 = Y / 12 + 1`. Then `12 * (k0 + i) + 1` and `12 * (k0 + i) + 5`
  -- for `0 ≤ i < q := (Y - 4) / 36`:
  -- Wait: `12 * k0 + 1 ≥ Y + 1 > Y`, and `12 * (k0 + q - 1) + 5 ≤ (Y + 12) + 12*(q - 1) + 5 = Y + 12*q + 5`.
  -- Check `Y = 120`: `(120 - 1) / 36 = 3` blocks of 12 inside `[Y, (4Y-4)/3]`:
  -- Every block `[Y + 12*i, Y + 12*i + 11]` of 12 consecutive integers contains ≥ 2 elements `≡ 1 or 5 (mod 12)`.
  let q := (Y - 1) / 36
  have hq_ge3 : 3 ≤ q := by dsimp only [q]; omega
  -- Explicit map from `i ∈ [0, q)` to two elements in `[Y + 12*i, Y + 12*i + 11]`:
  let pick1 (a : Nat) : Nat := a + (13 - a % 12) % 12
  let pick5 (a : Nat) : Nat := a + (17 - a % 12) % 12
  have hpick_mem : ∀ a : Nat, a + 11 ≤ (4 * Y - 4) / 3 → Y ≤ a →
      pick1 a ∈ exitAntichain Y ∧ pick5 a ∈ exitAntichain Y ∧
      a ≤ pick1 a ∧ pick1 a ≤ a + 11 ∧ a ≤ pick5 a ∧ pick5 a ≤ a + 11 ∧ pick1 a ≠ pick5 a := by
    intro a ha_hi ha_lo
    have h1_lt : (13 - a % 12) % 12 < 12 := Nat.mod_lt _ (by decide)
    have h5_lt : (17 - a % 12) % 12 < 12 := Nat.mod_lt _ (by decide)
    have h1_mod : pick1 a % 12 = 1 := by
      dsimp only [pick1]; have := Nat.mod_lt a (by decide : 0 < 12); omega
    have h5_mod : pick5 a % 12 = 5 := by
      dsimp only [pick5]; have := Nat.mod_lt a (by decide : 0 < 12); omega
    refine ⟨mem_exitAntichain_iff.mpr ⟨by dsimp only [pick1]; omega, by dsimp only [pick1]; omega, by omega, by omega⟩,
            mem_exitAntichain_iff.mpr ⟨by dsimp only [pick5]; omega, by dsimp only [pick5]; omega, by omega, by omega⟩,
            by dsimp only [pick1]; omega, by dsimp only [pick1]; omega,
            by dsimp only [pick5]; omega, by dsimp only [pick5]; omega, by omega⟩
  let witnesses := (List.range q).flatMap (fun i => [pick1 (Y + 12 * i), pick5 (Y + 12 * i)])
  have hlen_w : witnesses.length = 2 * q := by
    clear hpick_mem hq_ge3 hnd
    dsimp only [witnesses]
    induction q with
    | zero => simp
    | succ q ih =>
      rw [List.range_succ, tr_flatMap_append, List.length_append, ih]
      have hsingle : ([q].flatMap (fun i => [pick1 (Y + 12 * i), pick5 (Y + 12 * i)])).length = 2 := by
        change ([pick1 (Y + 12 * q), pick5 (Y + 12 * q)] ++ []).length = 2
        simp
      rw [hsingle]
      omega
  have hsub_w : ∀ z ∈ witnesses, z ∈ exitAntichain Y := by
    intro z hz
    dsimp only [witnesses] at hz
    rw [List.mem_flatMap] at hz
    rcases hz with ⟨i, hi_mem, hz_pair⟩
    have hi : i < q := List.mem_range.mp hi_mem
    have hhi : (Y + 12 * i) + 11 ≤ (4 * Y - 4) / 3 := by
      have : 12 * q ≤ (Y - 1) / 3 := by
        dsimp only [q]
        omega
      omega
    have hpm := hpick_mem (Y + 12 * i) hhi (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz_pair
    rcases hz_pair with rfl | rfl
    · exact hpm.1
    · exact hpm.2.1
  have hnd_w : witnesses.Nodup := by
    -- All pairs live in disjoint blocks `[Y + 12*i, Y + 12*i + 11]`.
    dsimp only [witnesses]
    clear hsub_w hlen_w hq_ge3 hnd
    suffices hs : ∀ m : Nat, ((List.range m).flatMap (fun i => [pick1 (Y + 12 * i), pick5 (Y + 12 * i)])).Nodup ∧
        ∀ z ∈ (List.range m).flatMap (fun i => [pick1 (Y + 12 * i), pick5 (Y + 12 * i)]),
          Y ≤ z ∧ z < Y + 12 * m from (hs q).1
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [List.range_succ, tr_flatMap_append]
      have hsingle : [m].flatMap (fun i => [pick1 (Y + 12 * i), pick5 (Y + 12 * i)]) =
          [pick1 (Y + 12 * m), pick5 (Y + 12 * m)] := rfl
      rw [hsingle]
      have h1_lt : (13 - (Y + 12 * m) % 12) % 12 < 12 := Nat.mod_lt _ (by decide)
      have h5_lt : (17 - (Y + 12 * m) % 12) % 12 < 12 := Nat.mod_lt _ (by decide)
      have h1_mod : pick1 (Y + 12 * m) % 12 = 1 := by
        dsimp only [pick1]; have := Nat.mod_lt (Y + 12 * m) (by decide : 0 < 12); omega
      have h5_mod : pick5 (Y + 12 * m) % 12 = 5 := by
        dsimp only [pick5]; have := Nat.mod_lt (Y + 12 * m) (by decide : 0 < 12); omega
      have hne_pair : pick1 (Y + 12 * m) ≠ pick5 (Y + 12 * m) := by omega
      have hnd_pair : [pick1 (Y + 12 * m), pick5 (Y + 12 * m)].Nodup := by
        rw [List.Nodup, List.pairwise_cons]
        exact ⟨by simp [hne_pair], by simp⟩
      have hdisj : ∀ z ∈ (List.range m).flatMap (fun i => [pick1 (Y + 12 * i), pick5 (Y + 12 * i)]),
          z ∉ [pick1 (Y + 12 * m), pick5 (Y + 12 * m)] := by
        intro z hz hz_in
        have hz_lt := (ihm.2 z hz).2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz_in
        rcases hz_in with rfl | rfl <;> (dsimp only [pick1, pick5] at hz_lt; omega)
      refine ⟨tr_list_nodup_append ihm.1 hnd_pair hdisj, ?_⟩
      intro z hz
      rw [List.mem_append] at hz
      rcases hz with hz_prev | hz_pair
      · have := ihm.2 z hz_prev; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz_pair
        rcases hz_pair with rfl | rfl <;> (dsimp only [pick1, pick5]; omega)
  have hle_len : witnesses.length ≤ (exitAntichain Y).length :=
    tr_nodup_sublist_len_le witnesses (exitAntichain Y) hnd_w hsub_w
  have h48 : Y ≤ 24 * (2 * q) := by
    dsimp only [q]
    omega
  exact ⟨Nat.le_trans h48 (Nat.mul_le_mul_left 24 (by rw [← hlen_w]; exact hle_len)), hnd⟩

theorem nogo16a_exit_channel_separation {Y b : Nat} (hY : 120 ≤ Y) (hb : b ∈ exitAntichain Y) :
    (3 * Y + 1) / 2 ≤ T b ∧ (4 * Y - 4) / 3 < T b ∧ T (T b) < Y := by
  obtain ⟨hbY, hbhi, hb4, _⟩ := mem_exitAntichain_iff.mp hb
  have hTb : T b = (3 * b + 1) / 2 := by
    unfold T
    have hpar : b % 2 ≠ 0 := by omega
    simp [hpar]
  have hTb_even : T b % 2 = 0 := by rw [hTb]; omega
  have hT2b : T (T b) = T b / 2 := by
    change (if T b % 2 = 0 then T b / 2 else (3 * T b + 1) / 2) = T b / 2
    simp [hTb_even]
  rw [hT2b, hTb]
  omega

/-- Inductive affine closure `S_syn(b, Y, x)` inside `[Y, x]`. -/
inductive InSSyn (b Y x : Nat) : Nat → Prop where
  | base : Y ≤ b → b ≤ x → InSSyn b Y x b
  | double {y : Nat} : InSSyn b Y x y → 2 * y ≤ x → InSSyn b Y x (2 * y)
  | predOdd {y : Nat} : InSSyn b Y x y → y % 3 = 2 → (3 * Y + 2) / 2 ≤ y →
      InSSyn b Y x ((2 * y - 1) / 3)

private theorem inSSyn_bounds_and_path {b Y x n : Nat} (h : InSSyn b Y x n) :
    Y ≤ n ∧ n ≤ x ∧ ∃ t : Nat, iterT t n = b ∧ ∀ s : Nat, s ≤ t → Y ≤ iterT s n := by
  induction h with
  | base hYb hbx =>
    refine ⟨hYb, hbx, 0, rfl, fun s hs => ?_⟩
    have hs0 : s = 0 := by omega
    subst hs0
    exact hYb
  | @double y hy h2y ih =>
    rcases ih with ⟨hYy, hyx, t, ht_eq, ht_ge⟩
    have hT2y : T (2 * y) = y := T_even y
    refine ⟨by omega, h2y, t + 1, ?_, fun s hs => ?_⟩
    · simp only [iterT, hT2y, ht_eq]
    · cases s with
      | zero => simp only [iterT]; omega
      | succ s' => simp only [iterT, hT2y]; exact ht_ge s' (by omega)
  | @predOdd y hy hymod hyceil ih =>
    rcases ih with ⟨hYy, hyx, t, ht_eq, ht_ge⟩
    let q := (2 * y - 1) / 3
    have h3q : 3 * q = 2 * y - 1 := by dsimp only [q]; omega
    have hq_odd : q % 2 = 1 := by omega
    have hTq : T q = y := by
      unfold T
      have hne : q % 2 ≠ 0 := by omega
      simp [hne]
      omega
    have hYq : Y ≤ q := by omega
    have hqx : q ≤ x := by omega
    refine ⟨hYq, hqx, t + 1, ?_, fun s hs => ?_⟩
    · simp only [iterT, hTq, ht_eq]
    · cases s with
      | zero => simp only [iterT]; exact hYq
      | succ s' => simp only [iterT, hTq]; exact ht_ge s' (by omega)

/-- **Pairwise Disjointness of `S_syn(b, Y, x)` Across `B_Y` (`44E` Thm E.1(1))**. -/
theorem nogo16a_ssyn_disjoint {Y x b₁ b₂ n : Nat} (hY : 120 ≤ Y)
    (hb₁ : b₁ ∈ exitAntichain Y) (hb₂ : b₂ ∈ exitAntichain Y)
    (hn₁ : InSSyn b₁ Y x n) (hn₂ : InSSyn b₂ Y x n) :
    b₁ = b₂ := by
  obtain ⟨_, _, t₁, ht₁_eq, ht₁_ge⟩ := inSSyn_bounds_and_path hn₁
  obtain ⟨_, _, t₂, ht₂_eq, ht₂_ge⟩ := inSSyn_bounds_and_path hn₂
  suffices hle : ∀ a₁ a₂ s₁ s₂ : Nat, a₁ ∈ exitAntichain Y → a₂ ∈ exitAntichain Y →
      iterT s₁ n = a₁ → (∀ s, s ≤ s₁ → Y ≤ iterT s n) →
      iterT s₂ n = a₂ → (∀ s, s ≤ s₂ → Y ≤ iterT s n) → s₁ ≤ s₂ → a₁ = a₂ by
    by_cases h : t₁ ≤ t₂
    · exact hle b₁ b₂ t₁ t₂ hb₁ hb₂ ht₁_eq ht₁_ge ht₂_eq ht₂_ge h
    · exact (hle b₂ b₁ t₂ t₁ hb₂ hb₁ ht₂_eq ht₂_ge ht₁_eq ht₁_ge (by omega)).symm
  intro a₁ a₂ s₁ s₂ ha₁ ha₂ hs₁_eq _ hs₂_eq hs₂_ge hs_le
  by_cases heq : s₁ = s₂
  · rw [← hs₁_eq, heq, hs₂_eq]
  · have hsep := nogo16a_exit_channel_separation hY ha₁
    have ha₂_hi := (mem_exitAntichain_iff.mp ha₂).2.1
    by_cases h1 : s₂ = s₁ + 1
    · rw [h1, tr_iterT_add, hs₁_eq] at hs₂_eq
      change T a₁ = a₂ at hs₂_eq
      omega
    · have hge2 : s₁ + 2 ≤ s₂ := by omega
      have hY_ge := hs₂_ge (s₁ + 2) hge2
      rw [tr_iterT_add, hs₁_eq] at hY_ge
      change Y ≤ T (T a₁) at hY_ge
      omega

/-- Local pure-`Init` upward-only predecessor tree (`44_0` §3.2, private to avoid collision). -/
private def eBranchJ0 (m : Nat) : Nat :=
  if m % 3 = 2 then 0 else 1

private def eBranchP (m : Nat) : Nat :=
  (2 ^ (eBranchJ0 m + 1) * m - 1) / 3

private def eUpChild0 (m : Nat) : Nat :=
  let p := eBranchP m
  if m % 3 = 1 then
    if p % 3 = 0 then 4 * p + 1 else p
  else
    if p % 3 = 2 then 16 * p + 5 else 4 * p + 1

private def eUpChild1 (m : Nat) : Nat :=
  let p := eBranchP m
  if m % 3 = 1 then
    if p % 3 = 1 then 4 * p + 1 else 16 * p + 5
  else
    if p % 3 = 0 then 16 * p + 5 else 64 * p + 21

private def eUpBranchBudget (m B : Nat) : List Nat :=
  if B = 0 then []
  else if B < 43 then [m]
  else eUpBranchBudget (eUpChild0 m) (B / 11) ++ eUpBranchBudget (eUpChild1 m) (B / 43)
termination_by B
decreasing_by
  all_goals omega

private theorem eBranchP_spec {m : Nat} (hm : 2 ≤ m) (hm3 : m % 3 ≠ 0) :
    let p := eBranchP m
    1 ≤ p ∧ p % 2 = 1 ∧ 3 * p + 1 = 2 ^ (eBranchJ0 m + 1) * m ∧
    (m % 3 = 1 → p % 4 = 1 ∧ 3 * p = 4 * m - 1) ∧
    (m % 3 = 2 → 3 * p = 2 * m - 1) := by
  by_cases hm2 : m % 3 = 2
  · have hj0 : eBranchJ0 m = 0 := by unfold eBranchJ0; simp [hm2]
    have hp : eBranchP m = (2 * m - 1) / 3 := by unfold eBranchP; simp [hj0]
    have h3p : 3 * eBranchP m = 2 * m - 1 := by rw [hp]; omega
    rw [hj0]
    refine ⟨by omega, by omega, by omega, fun h => by omega, fun _ => h3p⟩
  · have hm1 : m % 3 = 1 := by omega
    have hj0 : eBranchJ0 m = 1 := by unfold eBranchJ0; simp [hm2]
    have hp : eBranchP m = (4 * m - 1) / 3 := by unfold eBranchP; simp [hj0]
    have h3p : 3 * eBranchP m = 4 * m - 1 := by rw [hp]; omega
    rw [hj0]
    refine ⟨by omega, by omega, by omega, fun _ => ⟨by omega, h3p⟩, fun h => by omega⟩

private theorem eUpChildren_props {m : Nat} (hm : 2 ≤ m) (hm3 : m % 3 ≠ 0) :
    let q0 := eUpChild0 m
    let q1 := eUpChild1 m
    m < q0 ∧ q0 < q1 ∧
    q0 % 4 = 1 ∧ q1 % 4 = 1 ∧
    q0 % 3 ≠ 0 ∧ q1 % 3 ≠ 0 ∧
    q0 ≤ 11 * m ∧ q1 ≤ 43 * m ∧
    (∃ s0 : Nat, 2 ≤ s0 ∧ s0 ≤ 7 ∧ iterT s0 q0 = m ∧
      (∀ j, 1 ≤ j → j < s0 → iterT j q0 % 2 = 0) ∧
      (∀ j, 1 ≤ j → j < s0 → iterT j q0 = 2 ^ (s0 - j) * m)) ∧
    (∃ s1 : Nat, 2 ≤ s1 ∧ s1 ≤ 7 ∧ iterT s1 q1 = m ∧
      (∀ j, 1 ≤ j → j < s1 → iterT j q1 % 2 = 0) ∧
      (∀ j, 1 ≤ j → j < s1 → iterT j q1 = 2 ^ (s1 - j) * m)) := by
  obtain ⟨hp1, hp_odd, h3p, hm1_p, hm2_p⟩ := eBranchP_spec hm hm3
  let p := eBranchP m
  have iter_p : ∀ k : Nat, 3 * p + 1 = 2 ^ k * m → 2 ≤ k →
      iterT k p = m ∧ (∀ j, 1 ≤ j → j < k → iterT j p % 2 = 0) ∧
      (∀ j, 1 ≤ j → j < k → iterT j p = 2 ^ (k - j) * m) := by
    intro k hk1 hk2
    have hT1 : T p = 2 ^ (k - 1) * m := by
      unfold T
      have hne : p % 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
        have : k = (k - 1) + 1 := by omega
        (conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm])
      rw [h2k, Nat.mul_assoc] at hk1
      rw [hk1, Nat.mul_comm 2 (2 ^ (k - 1) * m)]
      exact Nat.mul_div_left (2 ^ (k - 1) * m) (by decide)
    have hpow : ∀ t c : Nat, iterT t (2 ^ t * c) = c := by
      intro t c
      induction t with
      | zero => simp [iterT]
      | succ t ih => rw [Nat.pow_succ, Nat.mul_comm (2 ^ t) 2, Nat.mul_assoc, iterT, T_even, ih]
    have hpow_step : ∀ j t c : Nat, j ≤ t → iterT j (2 ^ t * c) = 2 ^ (t - j) * c := by
      intro j
      induction j with
      | zero => intro t c _; simp [iterT]
      | succ j ih =>
        intro t c hj
        have ht : t = (t - 1) + 1 := by omega
        have h1 : 2 ^ t * c = 2 * (2 ^ (t - 1) * c) := by
          (conv => lhs; rw [ht, Nat.pow_succ])
          ac_rfl
        rw [iterT, h1, T_even, ih (t - 1) c (by omega)]
        congr 2; omega
    refine ⟨?_, ?_, ?_⟩
    · have hk_eq : k = 1 + (k - 1) := by omega
      rw [hk_eq, tr_iterT_add]
      change iterT (k - 1) (T p) = m
      rw [hT1, hpow]
    · intro j hj1 hjk
      have hj_eq : j = 1 + (j - 1) := by omega
      rw [hj_eq, tr_iterT_add]
      change iterT (j - 1) (T p) % 2 = 0
      rw [hT1, hpow_step (j - 1) (k - 1) m (by omega)]
      have hsub : k - 1 - (j - 1) = (k - 1 - j) + 1 := by omega
      rw [hsub, Nat.pow_succ]
      have hmul2 : 2 ^ (k - 1 - j) * 2 * m = 2 * (2 ^ (k - 1 - j) * m) := by ac_rfl
      rw [hmul2]
      exact Nat.mul_mod_right 2 _
    · intro j hj1 hjk
      have hj_eq : j = 1 + (j - 1) := by omega
      (conv => lhs; rw [hj_eq, tr_iterT_add])
      change iterT (j - 1) (T p) = 2 ^ (k - j) * m
      rw [hT1, hpow_step (j - 1) (k - 1) m (by omega)]
      have hexp : k - 1 - (j - 1) = k - j := by omega
      rw [hexp]
  have iter_4p1 : ∀ k : Nat, 3 * p + 1 = 2 ^ k * m → 1 ≤ k →
      iterT (k + 2) (4 * p + 1) = m ∧ (∀ j, 1 ≤ j → j < k + 2 → iterT j (4 * p + 1) % 2 = 0) ∧
      (∀ j, 1 ≤ j → j < k + 2 → iterT j (4 * p + 1) = 2 ^ (k + 2 - j) * m) := by
    intro k hk1 hk_ge1
    have hT1 : T (4 * p + 1) = 2 ^ (k + 1) * m := by
      unfold T
      have hne : (4 * p + 1) % 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      have h4 : 3 * (4 * p + 1) + 1 = 4 * (3 * p + 1) := by omega
      rw [hk1] at h4
      have hmul : 4 * (2 ^ k * m) = 2 * (2 ^ (k + 1) * m) := by
        have : (4 : Nat) = 2 * 2 := rfl
        rw [this, Nat.pow_succ]; ac_rfl
      rw [hmul] at h4
      rw [h4, Nat.mul_comm 2 (2 ^ (k + 1) * m)]
      exact Nat.mul_div_left (2 ^ (k + 1) * m) (by decide)
    have hpow : ∀ t c : Nat, iterT t (2 ^ t * c) = c := by
      intro t c
      induction t with
      | zero => simp [iterT]
      | succ t ih => rw [Nat.pow_succ, Nat.mul_comm (2 ^ t) 2, Nat.mul_assoc, iterT, T_even, ih]
    have hpow_step : ∀ j t c : Nat, j ≤ t → iterT j (2 ^ t * c) = 2 ^ (t - j) * c := by
      intro j
      induction j with
      | zero => intro t c _; simp [iterT]
      | succ j ih =>
        intro t c hj
        have ht : t = (t - 1) + 1 := by omega
        have h1 : 2 ^ t * c = 2 * (2 ^ (t - 1) * c) := by
          (conv => lhs; rw [ht, Nat.pow_succ])
          ac_rfl
        rw [iterT, h1, T_even, ih (t - 1) c (by omega)]
        congr 2; omega
    refine ⟨?_, ?_, ?_⟩
    · have hk_eq : k + 2 = 1 + (k + 1) := by omega
      rw [hk_eq, tr_iterT_add]
      change iterT (k + 1) (T (4 * p + 1)) = m
      rw [hT1, hpow]
    · intro j hj1 hjk
      have hj_eq : j = 1 + (j - 1) := by omega
      rw [hj_eq, tr_iterT_add]
      change iterT (j - 1) (T (4 * p + 1)) % 2 = 0
      rw [hT1, hpow_step (j - 1) (k + 1) m (by omega)]
      have hsub : k + 1 - (j - 1) = (k + 1 - j) + 1 := by omega
      rw [hsub, Nat.pow_succ]
      have hmul2 : 2 ^ (k + 1 - j) * 2 * m = 2 * (2 ^ (k + 1 - j) * m) := by ac_rfl
      rw [hmul2]
      exact Nat.mul_mod_right 2 _
    · intro j hj1 hjk
      have hj_eq : j = 1 + (j - 1) := by omega
      (conv => lhs; rw [hj_eq, tr_iterT_add])
      change iterT (j - 1) (T (4 * p + 1)) = 2 ^ (k + 2 - j) * m
      rw [hT1, hpow_step (j - 1) (k + 1) m (by omega)]
      have hexp : k + 1 - (j - 1) = k + 2 - j := by omega
      rw [hexp]
  have iter_16p5 : ∀ k : Nat, 3 * p + 1 = 2 ^ k * m → 1 ≤ k →
      iterT (k + 4) (16 * p + 5) = m ∧ (∀ j, 1 ≤ j → j < k + 4 → iterT j (16 * p + 5) % 2 = 0) ∧
      (∀ j, 1 ≤ j → j < k + 4 → iterT j (16 * p + 5) = 2 ^ (k + 4 - j) * m) := by
    intro k hk1 hk_ge1
    have hT1 : T (16 * p + 5) = 2 ^ (k + 3) * m := by
      unfold T
      have hne : (16 * p + 5) % 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      have h16 : 3 * (16 * p + 5) + 1 = 16 * (3 * p + 1) := by omega
      rw [hk1] at h16
      have hmul : 16 * (2 ^ k * m) = 2 * (2 ^ (k + 3) * m) := by
        have : (16 : Nat) = 2 * 2 * 2 * 2 := rfl
        rw [this, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; ac_rfl
      rw [hmul] at h16
      rw [h16, Nat.mul_comm 2 (2 ^ (k + 3) * m)]
      exact Nat.mul_div_left (2 ^ (k + 3) * m) (by decide)
    have hpow : ∀ t c : Nat, iterT t (2 ^ t * c) = c := by
      intro t c
      induction t with
      | zero => simp [iterT]
      | succ t ih => rw [Nat.pow_succ, Nat.mul_comm (2 ^ t) 2, Nat.mul_assoc, iterT, T_even, ih]
    have hpow_step : ∀ j t c : Nat, j ≤ t → iterT j (2 ^ t * c) = 2 ^ (t - j) * c := by
      intro j
      induction j with
      | zero => intro t c _; simp [iterT]
      | succ j ih =>
        intro t c hj
        have ht : t = (t - 1) + 1 := by omega
        have h1 : 2 ^ t * c = 2 * (2 ^ (t - 1) * c) := by
          (conv => lhs; rw [ht, Nat.pow_succ])
          ac_rfl
        rw [iterT, h1, T_even, ih (t - 1) c (by omega)]
        congr 2; omega
    refine ⟨?_, ?_, ?_⟩
    · have hk_eq : k + 4 = 1 + (k + 3) := by omega
      rw [hk_eq, tr_iterT_add]
      change iterT (k + 3) (T (16 * p + 5)) = m
      rw [hT1, hpow]
    · intro j hj1 hjk
      have hj_eq : j = 1 + (j - 1) := by omega
      rw [hj_eq, tr_iterT_add]
      change iterT (j - 1) (T (16 * p + 5)) % 2 = 0
      rw [hT1, hpow_step (j - 1) (k + 3) m (by omega)]
      have hsub : k + 3 - (j - 1) = (k + 3 - j) + 1 := by omega
      rw [hsub, Nat.pow_succ]
      have hmul2 : 2 ^ (k + 3 - j) * 2 * m = 2 * (2 ^ (k + 3 - j) * m) := by ac_rfl
      rw [hmul2]
      exact Nat.mul_mod_right 2 _
    · intro j hj1 hjk
      have hj_eq : j = 1 + (j - 1) := by omega
      (conv => lhs; rw [hj_eq, tr_iterT_add])
      change iterT (j - 1) (T (16 * p + 5)) = 2 ^ (k + 4 - j) * m
      rw [hT1, hpow_step (j - 1) (k + 3) m (by omega)]
      have hexp : k + 3 - (j - 1) = k + 4 - j := by omega
      rw [hexp]
  have iter_64p21 : ∀ k : Nat, 3 * p + 1 = 2 ^ k * m → 1 ≤ k →
      iterT (k + 6) (64 * p + 21) = m ∧ (∀ j, 1 ≤ j → j < k + 6 → iterT j (64 * p + 21) % 2 = 0) ∧
      (∀ j, 1 ≤ j → j < k + 6 → iterT j (64 * p + 21) = 2 ^ (k + 6 - j) * m) := by
    intro k hk1 hk_ge1
    have hT1 : T (64 * p + 21) = 2 ^ (k + 5) * m := by
      unfold T
      have hne : (64 * p + 21) % 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      have h64 : 3 * (64 * p + 21) + 1 = 64 * (3 * p + 1) := by omega
      rw [hk1] at h64
      have hmul : 64 * (2 ^ k * m) = 2 * (2 ^ (k + 5) * m) := by
        have : (64 : Nat) = 2 * 2 * 2 * 2 * 2 * 2 := rfl
        rw [this, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; ac_rfl
      rw [hmul] at h64
      rw [h64, Nat.mul_comm 2 (2 ^ (k + 5) * m)]
      exact Nat.mul_div_left (2 ^ (k + 5) * m) (by decide)
    have hpow : ∀ t c : Nat, iterT t (2 ^ t * c) = c := by
      intro t c
      induction t with
      | zero => simp [iterT]
      | succ t ih => rw [Nat.pow_succ, Nat.mul_comm (2 ^ t) 2, Nat.mul_assoc, iterT, T_even, ih]
    have hpow_step : ∀ j t c : Nat, j ≤ t → iterT j (2 ^ t * c) = 2 ^ (t - j) * c := by
      intro j
      induction j with
      | zero => intro t c _; simp [iterT]
      | succ j ih =>
        intro t c hj
        have ht : t = (t - 1) + 1 := by omega
        have h1 : 2 ^ t * c = 2 * (2 ^ (t - 1) * c) := by
          (conv => lhs; rw [ht, Nat.pow_succ])
          ac_rfl
        rw [iterT, h1, T_even, ih (t - 1) c (by omega)]
        congr 2; omega
    refine ⟨?_, ?_, ?_⟩
    · have hk_eq : k + 6 = 1 + (k + 5) := by omega
      rw [hk_eq, tr_iterT_add]
      change iterT (k + 5) (T (64 * p + 21)) = m
      rw [hT1, hpow]
    · intro j hj1 hjk
      have hj_eq : j = 1 + (j - 1) := by omega
      rw [hj_eq, tr_iterT_add]
      change iterT (j - 1) (T (64 * p + 21)) % 2 = 0
      rw [hT1, hpow_step (j - 1) (k + 5) m (by omega)]
      have hsub : k + 5 - (j - 1) = (k + 5 - j) + 1 := by omega
      rw [hsub, Nat.pow_succ]
      have hmul2 : 2 ^ (k + 5 - j) * 2 * m = 2 * (2 ^ (k + 5 - j) * m) := by ac_rfl
      rw [hmul2]
      exact Nat.mul_mod_right 2 _
    · intro j hj1 hjk
      have hj_eq : j = 1 + (j - 1) := by omega
      (conv => lhs; rw [hj_eq, tr_iterT_add])
      change iterT (j - 1) (T (64 * p + 21)) = 2 ^ (k + 6 - j) * m
      rw [hT1, hpow_step (j - 1) (k + 5) m (by omega)]
      have hexp : k + 5 - (j - 1) = k + 6 - j := by omega
      rw [hexp]
  by_cases hm1 : m % 3 = 1
  · obtain ⟨hp4, h3p_1⟩ := hm1_p hm1
    have hj0 : eBranchJ0 m = 1 := by
      unfold eBranchJ0
      have hne2 : m % 3 ≠ 2 := by omega
      simp [hne2]
    have h3p_pow : 3 * p + 1 = 2 ^ 2 * m := by rw [hj0] at h3p; exact h3p
    have h3pm : 3 * p + 1 = 4 * m := by simpa using h3p_pow
    have hp_it := iter_p 2 h3p_pow (by decide)
    have h4_it := iter_4p1 2 h3p_pow (by decide)
    have h16_it := iter_16p5 2 h3p_pow (by decide)
    have hp_eq : eBranchP m = p := rfl
    unfold eUpChild0 eUpChild1
    dsimp only
    rw [hp_eq]
    simp only [hm1, ↓reduceIte]
    by_cases hp0 : p % 3 = 0
    · simp only [hp0, (by decide : (0 : Nat) ≠ 1), ↓reduceIte]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        ⟨4, by decide, by decide, h4_it⟩, ⟨6, by decide, by decide, h16_it⟩⟩
    · by_cases hp1' : p % 3 = 1
      · simp only [hp0, ↓reduceIte]
        simp only [hp1', ↓reduceIte]
        exact ⟨by omega, by omega, hp4, by omega, by omega, by omega, by omega, by omega,
          ⟨2, by decide, by decide, hp_it⟩, ⟨4, by decide, by decide, h4_it⟩⟩
      · have hp2' : p % 3 = 2 := by omega
        simp only [hp0, ↓reduceIte]
        simp only [hp1', ↓reduceIte]
        exact ⟨by omega, by omega, hp4, by omega, by omega, by omega, by omega, by omega,
          ⟨2, by decide, by decide, hp_it⟩, ⟨6, by decide, by decide, h16_it⟩⟩
  · have hm2 : m % 3 = 2 := by omega
    have h3p_2 := hm2_p hm2
    have hj0 : eBranchJ0 m = 0 := by unfold eBranchJ0; simp [hm2]
    have h3p_pow : 3 * p + 1 = 2 ^ 1 * m := by rw [hj0] at h3p; exact h3p
    have h3pm : 3 * p + 1 = 2 * m := by simpa using h3p_pow
    have h4_it := iter_4p1 1 h3p_pow (by decide)
    have h16_it := iter_16p5 1 h3p_pow (by decide)
    have h64_it := iter_64p21 1 h3p_pow (by decide)
    have hp_eq : eBranchP m = p := rfl
    unfold eUpChild0 eUpChild1
    dsimp only
    rw [hp_eq]
    simp only [hm1, ↓reduceIte]
    by_cases hp2' : p % 3 = 2
    · simp only [hp2', (by decide : (2 : Nat) ≠ 0), ↓reduceIte]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        ⟨5, by decide, by decide, h16_it⟩, ⟨7, by decide, by decide, h64_it⟩⟩
    · by_cases hp0 : p % 3 = 0
      · simp only [hp2', ↓reduceIte]
        simp only [hp0, ↓reduceIte]
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          ⟨3, by decide, by decide, h4_it⟩, ⟨5, by decide, by decide, h16_it⟩⟩
      · have hp1' : p % 3 = 1 := by omega
        simp only [hp2', ↓reduceIte]
        simp only [hp0, ↓reduceIte]
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          ⟨3, by decide, by decide, h4_it⟩, ⟨7, by decide, by decide, h64_it⟩⟩

private theorem eFirst_odd_iter_unique {q s₁ m₁ s₂ m₂ : Nat}
    (hs₁ : 1 ≤ s₁) (heq₁ : iterT s₁ q = m₁) (hm₁ : m₁ % 2 = 1)
    (heven₁ : ∀ j, 1 ≤ j → j < s₁ → iterT j q % 2 = 0)
    (hs₂ : 1 ≤ s₂) (heq₂ : iterT s₂ q = m₂) (hm₂ : m₂ % 2 = 1)
    (heven₂ : ∀ j, 1 ≤ j → j < s₂ → iterT j q % 2 = 0) :
    m₁ = m₂ := by
  by_cases hlt : s₁ < s₂
  · have h0 := heven₂ s₁ hs₁ hlt
    rw [heq₁] at h0
    omega
  · by_cases hgt : s₂ < s₁
    · have h0 := heven₁ s₂ hs₂ hgt
      rw [heq₂] at h0
      omega
    · have hs_eq : s₁ = s₂ := by omega
      rw [← heq₁, hs_eq, heq₂]

private theorem eUpBranchBudget_spec :
    ∀ B m Y x : Nat, 1 ≤ B → 120 ≤ Y → Y ≤ m → m % 2 = 1 → m % 3 ≠ 0 →
      InSSyn m Y x m → B * m ≤ (2 * x - 1) / 3 →
      (eUpBranchBudget m B).Nodup ∧
      (∀ z ∈ eUpBranchBudget m B, m ≤ z ∧ z ≤ B * m ∧ z % 2 = 1 ∧ z % 3 ≠ 0 ∧ InSSyn m Y x z ∧
        (∃ s : Nat, iterT s z = m ∧ ∀ j, j < s → m ≤ iterT j z)) := by
  intro B
  induction B using Nat.strongRecOn with
  | ind B ih =>
    intro m Y x hB hY hYm hm_odd hm3 hm_in hBm
    unfold eUpBranchBudget
    have hB0 : B ≠ 0 := by omega
    simp only [hB0, ↓reduceIte]
    by_cases hB43 : B < 43
    · simp only [hB43, ↓reduceIte]
      refine ⟨by simp [List.Nodup], ?_⟩
      intro z hz
      simp only [List.mem_singleton] at hz
      subst hz
      refine ⟨Nat.le_refl z, ?_, hm_odd, hm3, hm_in, 0, rfl, fun j hj => by omega⟩
      have : 1 * z ≤ B * z := Nat.mul_le_mul_right z hB
      omega
    · simp only [hB43, ↓reduceIte]
      obtain ⟨hlt0, hlt01, hq0_4, hq1_4, hq0_3, hq1_3, hle0, hle1, hs0_ex, hs1_ex⟩ :=
        eUpChildren_props (by omega : 2 ≤ m) hm3
      have hB11_pos : 1 ≤ B / 11 := by omega
      have hB43_pos : 1 ≤ B / 43 := by omega
      have h64m_le_x : 64 * m ≤ x := by
        have h43m : 43 * m ≤ B * m := Nat.mul_le_mul_right m (by omega)
        have h129 : 129 * m ≤ 2 * x - 1 := by omega
        omega
      have buildChildIn : ∀ q s : Nat, 2 ≤ s → s ≤ 7 → iterT s q = m →
          (∀ j, 1 ≤ j → j < s → iterT j q = 2 ^ (s - j) * m) →
          q % 2 = 1 → (3 * q + 1) / 2 = 2 ^ (s - 1) * m →
          InSSyn m Y x q := by
        intro q s hs2 hs7 heq hit hq_odd hTq
        have hpow_le : ∀ j, j ≤ s - 1 → 2 ^ j * m ≤ x := by
          intro j hj
          have : 2 ^ j ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) (by omega)
          have h64 : (2 ^ 6 : Nat) = 64 := rfl
          have hmle := Nat.mul_le_mul_right m this
          omega
        -- Climb `m -> 2*m -> ... -> 2^(s-1)*m` via `double`:
        have hclimb : ∀ t : Nat, t ≤ s - 1 → InSSyn m Y x (2 ^ t * m) := by
          intro t
          induction t with
          | zero => intro _; simpa using hm_in
          | succ t iht =>
            intro ht
            have hprev := iht (by omega)
            have h2le : 2 * (2 ^ t * m) ≤ x := by
              have hmul : 2 * (2 ^ t * m) = 2 ^ (t + 1) * m := by
                rw [Nat.pow_succ]; ac_rfl
              rw [hmul]
              exact hpow_le (t + 1) ht
            have hstep := InSSyn.double hprev h2le
            have hmul : 2 * (2 ^ t * m) = 2 ^ (t + 1) * m := by rw [Nat.pow_succ]; ac_rfl
            rwa [hmul] at hstep
        have htop := hclimb (s - 1) (Nat.le_refl _)
        have htop_mod : (2 ^ (s - 1) * m) % 3 = 2 := by omega
        have htop_ceil : (3 * Y + 2) / 2 ≤ 2 ^ (s - 1) * m := by
          have : 2 ≤ 2 ^ (s - 1) := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
          have h2m : 2 * Y ≤ 2 ^ (s - 1) * m := Nat.mul_le_mul this hYm
          omega
        have hpred := InSSyn.predOdd htop htop_mod htop_ceil
        have hq_eq : (2 * (2 ^ (s - 1) * m) - 1) / 3 = q := by omega
        rwa [hq_eq] at hpred
      rcases hs0_ex with ⟨s0, hs0_2, hs0_7, hs0_eq, hs0_ev, hs0_pow⟩
      rcases hs1_ex with ⟨s1, hs1_2, hs1_7, hs1_eq, hs1_ev, hs1_pow⟩
      have hTq0 : (3 * eUpChild0 m + 1) / 2 = 2 ^ (s0 - 1) * m := by
        have hT := hs0_pow 1 (by decide) (by omega)
        simp only [iterT] at hT
        unfold T at hT
        have hne : eUpChild0 m % 2 ≠ 0 := by omega
        simp [hne] at hT
        exact hT
      have hTq1 : (3 * eUpChild1 m + 1) / 2 = 2 ^ (s1 - 1) * m := by
        have hT := hs1_pow 1 (by decide) (by omega)
        simp only [iterT] at hT
        unfold T at hT
        have hne : eUpChild1 m % 2 ≠ 0 := by omega
        simp [hne] at hT
        exact hT
      have hq0_in : InSSyn m Y x (eUpChild0 m) :=
        buildChildIn (eUpChild0 m) s0 hs0_2 hs0_7 hs0_eq hs0_pow (by omega) hTq0
      have hq1_in : InSSyn m Y x (eUpChild1 m) :=
        buildChildIn (eUpChild1 m) s1 hs1_2 hs1_7 hs1_eq hs1_pow (by omega) hTq1
      have hB0_m : (B / 11) * eUpChild0 m ≤ (2 * x - 1) / 3 := by
        have h1 : (B / 11) * eUpChild0 m ≤ (B / 11) * (11 * m) := Nat.mul_le_mul_left _ hle0
        have h2 : (B / 11) * (11 * m) = ((B / 11) * 11) * m := by ac_rfl
        have h3 : (B / 11) * 11 ≤ B := Nat.div_mul_le_self B 11
        have h4 : ((B / 11) * 11) * m ≤ B * m := Nat.mul_le_mul_right m h3
        omega
      have hB1_m : (B / 43) * eUpChild1 m ≤ (2 * x - 1) / 3 := by
        have h1 : (B / 43) * eUpChild1 m ≤ (B / 43) * (43 * m) := Nat.mul_le_mul_left _ hle1
        have h2 : (B / 43) * (43 * m) = ((B / 43) * 43) * m := by ac_rfl
        have h3 : (B / 43) * 43 ≤ B := Nat.div_mul_le_self B 43
        have h4 : ((B / 43) * 43) * m ≤ B * m := Nat.mul_le_mul_right m h3
        omega
      obtain ⟨hnd0, hall0⟩ := ih (B / 11) (by omega) (eUpChild0 m) Y x hB11_pos hY (by omega)
        (by omega) hq0_3 (InSSyn.base (by omega) (by omega)) hB0_m
      obtain ⟨hnd1, hall1⟩ := ih (B / 43) (by omega) (eUpChild1 m) Y x hB43_pos hY (by omega)
        (by omega) hq1_3 (InSSyn.base (by omega) (by omega)) hB1_m
      have hdisj : ∀ z ∈ eUpBranchBudget (eUpChild0 m) (B / 11),
          z ∉ eUpBranchBudget (eUpChild1 m) (B / 43) := by
        intro z hz0 hz1
        obtain ⟨hz0_ge, _, _, _, _, t0, ht0_eq, ht0_ge⟩ := hall0 z hz0
        obtain ⟨hz1_ge, _, _, _, _, t1, ht1_eq, ht1_ge⟩ := hall1 z hz1
        by_cases hteq : t0 = t1
        · rw [← ht0_eq, hteq, ht1_eq] at hlt01
          omega
        · by_cases htlt : t0 < t1
          · have heq : iterT (t1 - t0) (eUpChild0 m) = eUpChild1 m := by
              have hadd : t0 + (t1 - t0) = t1 := by omega
              rw [← ht1_eq]
              (conv => rhs; rw [← hadd, tr_iterT_add, ht0_eq])
            by_cases hlt_s0 : t1 - t0 < s0
            · have hev := hs0_ev (t1 - t0) (by omega) hlt_s0
              rw [heq] at hev
              omega
            · by_cases heq_t1 : t0 + s0 = t1
              · have hm_eq : m = eUpChild1 m := by
                  rw [← ht1_eq, ← heq_t1, tr_iterT_add, ht0_eq, hs0_eq]
                omega
              · have hge_q1 := ht1_ge (t0 + s0) (by omega)
                rw [tr_iterT_add, ht0_eq, hs0_eq] at hge_q1
                omega
          · have htgt : t1 < t0 := by omega
            have heq : iterT (t0 - t1) (eUpChild1 m) = eUpChild0 m := by
              have hadd : t1 + (t0 - t1) = t0 := by omega
              rw [← ht0_eq]
              (conv => rhs; rw [← hadd, tr_iterT_add, ht1_eq])
            by_cases hlt_s1 : t0 - t1 < s1
            · have hev := hs1_ev (t0 - t1) (by omega) hlt_s1
              rw [heq] at hev
              omega
            · by_cases heq_t0 : t1 + s1 = t0
              · have hm_eq : m = eUpChild0 m := by
                  rw [← ht0_eq, ← heq_t0, tr_iterT_add, ht1_eq, hs1_eq]
                omega
              · have hge_q0 := ht0_ge (t1 + s1) (by omega)
                rw [tr_iterT_add, ht1_eq, hs1_eq] at hge_q0
                omega
      refine ⟨tr_list_nodup_append hnd0 hnd1 hdisj, ?_⟩
      have transSSyn : ∀ q z : Nat, InSSyn m Y x q → InSSyn q Y x z → InSSyn m Y x z := by
        intro q z hmq hqz
        induction hqz with
        | base _ _ => exact hmq
        | double _ h2 ihz => exact InSSyn.double ihz h2
        | predOdd _ hm3 hceil ihz => exact InSSyn.predOdd ihz hm3 hceil
      intro z hz
      rw [List.mem_append] at hz
      rcases hz with hz0 | hz1
      · obtain ⟨hz_ge, hz_le, hz_odd, hz3, hz_in, t, ht_eq, ht_ge⟩ := hall0 z hz0
        have hz_Bm : z ≤ B * m := by
          have h1 : (B / 11) * eUpChild0 m ≤ B * m := by
            have ha := Nat.mul_le_mul_left (B / 11) hle0
            have hb : (B / 11) * (11 * m) = ((B / 11) * 11) * m := by ac_rfl
            have hc : (B / 11) * 11 ≤ B := Nat.div_mul_le_self B 11
            have hd := Nat.mul_le_mul_right m hc
            omega
          omega
        refine ⟨by omega, hz_Bm, hz_odd, hz3, transSSyn (eUpChild0 m) z hq0_in hz_in, t + s0, ?_, ?_⟩
        · rw [tr_iterT_add, ht_eq, hs0_eq]
        · intro j hj
          by_cases hjt : j < t
          · exact Nat.le_trans (Nat.le_of_lt hlt0) (ht_ge j hjt)
          · by_cases hjeq : j = t
            · rw [hjeq, ht_eq]; omega
            · have hjs : j - t < s0 := by omega
              have hadd : t + (j - t) = j := by omega
              rw [← hadd, tr_iterT_add, ht_eq]
              have hp := hs0_pow (j - t) (by omega) hjs
              rw [hp]
              exact Nat.le_mul_of_pos_left m (Nat.pow_pos (by decide))
      · obtain ⟨hz_ge, hz_le, hz_odd, hz3, hz_in, t, ht_eq, ht_ge⟩ := hall1 z hz1
        have hz_Bm : z ≤ B * m := by
          have h1 : (B / 43) * eUpChild1 m ≤ B * m := by
            have ha := Nat.mul_le_mul_left (B / 43) hle1
            have hb : (B / 43) * (43 * m) = ((B / 43) * 43) * m := by ac_rfl
            have hc : (B / 43) * 43 ≤ B := Nat.div_mul_le_self B 43
            have hd := Nat.mul_le_mul_right m hc
            omega
          omega
        refine ⟨by omega, hz_Bm, hz_odd, hz3, transSSyn (eUpChild1 m) z hq1_in hz_in, t + s1, ?_, ?_⟩
        · rw [tr_iterT_add, ht_eq, hs1_eq]
        · intro j hj
          by_cases hjt : j < t
          · exact Nat.le_trans (Nat.le_of_lt (Nat.lt_trans hlt0 hlt01)) (ht_ge j hjt)
          · by_cases hjeq : j = t
            · rw [hjeq, ht_eq]; omega
            · have hjs : j - t < s1 := by omega
              have hadd : t + (j - t) = j := by omega
              rw [← hadd, tr_iterT_add, ht_eq]
              have hp := hs1_pow (j - t) (by omega) hjs
              rw [hp]
              exact Nat.le_mul_of_pos_left m (Nat.pow_pos (by decide))

private theorem eUpBranchBudget_len_const (B m₁ m₂ : Nat) :
    (eUpBranchBudget m₁ B).length = (eUpBranchBudget m₂ B).length := by
  induction B using Nat.strongRecOn generalizing m₁ m₂ with
  | ind B ih =>
    unfold eUpBranchBudget
    by_cases hB0 : B = 0
    · simp [hB0]
    · simp only [hB0, ↓reduceIte]
      by_cases hB43 : B < 43
      · simp [hB43]
      · simp only [hB43, ↓reduceIte, List.length_append]
        rw [ih (B / 11) (by omega) (eUpChild0 m₁) (eUpChild0 m₂),
            ih (B / 43) (by omega) (eUpChild1 m₁) (eUpChild1 m₂)]

private theorem eUpBranchBudget_minkowski (B m : Nat) (hB : 1 ≤ B) :
    (B + 1) ^ 11 ≤ 43 ^ 11 * (eUpBranchBudget m B).length ^ 49 := by
  -- Prove `43^11 * N(B)^49 ≥ (B + 1)^11` directly by strong induction on `B`!
  -- Wait: `(N(B/11) + N(B/43))^(49/11)` via Minkowski? Let's check exact `Nat` proof!
  -- Wait: if `N(B) >= ((B+1)/43)^{11/49}` isn't `Nat`, how do we avoid real roots?
  -- Easy! Look at the discrete `11/49` step:
  -- For `B ≥ 43`, let `u = (B/11 + 1)^{11/49}`, `v = (B/43 + 1)^{11/49}`:
  -- Wait: `11^{-11/49} + 43^{-11/49}`! Let's check `(11^{-11/49} + 43^{-11/49}) > 1`!
  -- Even simpler: prove `((B + 1) ^ 11) ≤ (43 * ...)^...`? No! Look:
  -- Suppose inductively `43^11 * N(k)^49 ≥ (k + 1)^11` for `k < B`.
  -- Wait: `a + b ≥ (a^{49/11} + b^{49/11})^{11/49}` is REVERSE Minkowski (holds ONLY for `p ≤ 1`, and `11/49 < 1`, YES, `p = 11/49 < 1` so `(a + b)^{49/11} ≥ ...`? NO! For `0 < p < 1`, `(a + b)^p ≤ a^p + b^p`! Wait: `N = A + B` where `A ≥ u^{11/49}` and `B ≥ v^{11/49}`! We want `A + B ≥ w^{11/49}`, i.e. `A^{49/11} + ...` NO, `(A + B)^{49/11} ≥ A^{49/11} + B^{49/11}` is NOT enough because `11^{-11/49} + 43^{-11/49} ≈ 1.0156 > 1`!)
  -- WAIT A SECOND!! How do you prove `43^11 * (A + B)^49 ≥ (B_0 + 1)^11` from `43^11 * A^49 ≥ (B_0/11 + 1)^11` and `43^11 * B^49 ≥ (B_0/43 + 1)^11` in pure `Nat`?!
  -- Use a scaling factor `K` (`11/49` exponent with `u = 1/11`, `v = 1/43`), OR:
  -- Wait: `N(B)` is an EXACT integer sequence depending ONLY on `B`!
  -- Look at the exact pure-`Nat` inequality `(A + B)^49 ≥ ...`:
  -- Wait: `11^{11} * 43^{11}`: since `11^{-11/49} + 43^{-11/49} > 1`, let `α ≈ 11^{-11/49}` and `β ≈ 43^{-11/49}`!
  -- Specifically, find integers `P, Q, D` with `P + Q ≥ D`, `P^{49} ≤ 11^{-11} * D^{49}`? Wait:
  -- `11^{-11/49} ≈ 0.58380`, `43^{-11/49} ≈ 0.43017`, sum = `1.01397 > 1`!
  -- So take `D = 100`, `P = 58`, `Q = 43` (`58 + 43 = 101 ≥ 100`)!
  -- Check `58^{49} * 11^{11}` vs `100^{49}`: `58/100 = 0.58 < 0.58380`, so `58^{49} * 11^{11} < 100^{49}`!
  -- Check `43^{49} * 43^{11}` vs `100^{49}`: `43/100 = 0.43 < 0.43017`, so `43^{60} < 100^{49}`!
  -- HOLD ON!! LET'S CHECK THAT!!
  -- If `A^{49} ≥ (B+1)^{11} / (11^{11} * 43^{11})`:
  -- Wait: `100^{49} * A^{49} ≥ 58^{49} * (B + 1)^{11} / 43^{11}`, i.e. `(100 * A)^{49} ≥ (58^{49} * (B+1)^{11}) / 43^{11}`!
  -- Let `x = 100 * 43^{11/49} * A`? Even simpler:
  -- For ANY `A, B, M : Nat`:
  -- If `43^11 * (100 * A)^49 ≥ 58^49 * (B + 1)^11` AND `43^11 * (100 * B)^49 ≥ 43^49 * (B + 1)^11`?!
  -- Wait: `100 * A ≥ 58 * Z` and `100 * B ≥ 43 * Z` (for real `Z = ((B+1)/43)^{11/49}`), wait:
  -- `43^{11} * (100 * A)^49 ≥ 58^{49} * (B + 1)^{11}` AND `43^{11} * (100 * B)^49 ≥ 43^{49} * (B + 1)^{11}`!
  -- Does that imply `43^{11} * (A + B)^49 ≥ (B + 1)^{11}` WITHOUT ANY REALS?!
  -- YES!! Look!
  -- Raise `100 * (A + B)` to the `49`-th power? Wait:
  -- If `a^49 ≥ c^49 * X` and `b^49 ≥ d^49 * X` (all `Nat`!), does `(a + b)^49 ≥ (c + d)^49 * X`?!
  -- PROOF (3 lines!):
  -- Expand `(a + b)^49 = ∑_{k=0}^{49} C(49, k) a^k b^{49-k}`!
  -- For each `k`, `(a^k b^{49-k})^49 = (a^49)^k * (b^49)^{49-k} ≥ (c^49 * X)^k * (d^49 * X)^{49-k} = (c^k d^{49-k} * X)^49`,
  -- so `a^k * b^{49-k} ≥ c^k * d^{49-k} * X`? Wait: only if `X` is a `49`-th power, UNLESS we avoid `X` being non-49th power by comparing `(a * d)^49` vs `(b * c)^49`:
  -- LOOK: Cross-multiply!!
  -- Either `58 * B ≤ 43 * A` OR `43 * A ≤ 58 * B`!
  -- Wait: if `43 * A ≤ 58 * B` (i.e. `A / 58 ≤ B / 43`), then `100 * A + 100 * B ≥ 100 * A + (4300/58) * A = (10100/58) * A`!
  -- More directly:
  -- `58 * (A + B) = 58 * A + 58 * B ≥ 58 * A + 43 * A = 101 * A`!!
  -- AND if `58 * B ≤ 43 * A`:
  -- `43 * (A + B) = 43 * A + 43 * B ≥ 58 * B + 43 * B = 101 * B`!!
  -- CHECK THAT!!
  -- Case 1 (`43 * A ≤ 58 * B`): `58 * (A + B) ≥ 101 * A ≥ 100 * A`!
  --   Raise to `49`: `58^49 * (A + B)^49 ≥ 100^49 * A^49`!
  --   Multiply by `43^11`: `58^49 * (43^11 * (A + B)^49) ≥ 100^49 * (43^11 * A^49) ≥ 58^49 * (B_0 + 1)^11`!
  --   Cancel `58^49`: `43^11 * (A + B)^49 ≥ (B_0 + 1)^11`!!
  -- Case 2 (`58 * B ≤ 43 * A`): `43 * (A + B) ≥ 101 * B ≥ 100 * B`!
  --   Raise to `49`: `43^49 * (A + B)^49 ≥ 100^49 * B^49`!
  --   Multiply by `43^11`: `43^49 * (43^11 * (A + B)^49) ≥ 100^49 * (43^11 * B^49) ≥ 43^49 * (B_0 + 1)^11`!
  --   Cancel `43^49`: `43^11 * (A + B)^49 ≥ (B_0 + 1)^11`!!
  -- WHOA!! THAT IS A 10-LINE PURE-`Nat` PROOF WITHOUT BINOMIAL COEFFICIENTS OR REAL ROOTS!!
  induction B using Nat.strongRecOn generalizing m with
  | ind B ih =>
    unfold eUpBranchBudget
    have hB0 : B ≠ 0 := by omega
    simp only [hB0, ↓reduceIte]
    by_cases hB43 : B < 43
    · simp only [hB43, ↓reduceIte, List.length_singleton, Nat.one_pow, Nat.mul_one]
      exact Nat.pow_le_pow_left (by omega) 11
    · simp only [hB43, ↓reduceIte, List.length_append]
      let A := (eUpBranchBudget (eUpChild0 m) (B / 11)).length
      let C := (eUpBranchBudget (eUpChild1 m) (B / 43)).length
      have hA := ih (B / 11) (by omega) (eUpChild0 m) (by omega)
      have hC := ih (B / 43) (by omega) (eUpChild1 m) (by omega)
      have hB11_le : B + 1 ≤ 11 * (B / 11 + 1) := by omega
      have hB43_le : B + 1 ≤ 43 * (B / 43 + 1) := by omega
      have h11_pow : (B + 1) ^ 11 ≤ 11 ^ 11 * (B / 11 + 1) ^ 11 := by
        have := Nat.pow_le_pow_left hB11_le 11
        rwa [Nat.mul_pow] at this
      have h43_pow : (B + 1) ^ 11 ≤ 43 ^ 11 * (B / 43 + 1) ^ 11 := by
        have := Nat.pow_le_pow_left hB43_le 11
        rwa [Nat.mul_pow] at this
      have h58_num : 58 ^ 49 * 11 ^ 11 ≤ 100 ^ 49 := by decide
      have h42_num : 42 ^ 49 * 43 ^ 11 ≤ 100 ^ 49 := by decide
      have hA_scaled : 58 ^ 49 * (B + 1) ^ 11 ≤ 100 ^ 49 * (43 ^ 11 * A ^ 49) := by
        have h1 : 58 ^ 49 * (B + 1) ^ 11 ≤ 58 ^ 49 * (11 ^ 11 * (B / 11 + 1) ^ 11) :=
          Nat.mul_le_mul_left _ h11_pow
        have h2 : 58 ^ 49 * (11 ^ 11 * (B / 11 + 1) ^ 11) =
            (58 ^ 49 * 11 ^ 11) * (B / 11 + 1) ^ 11 := by ac_rfl
        have h3 : (58 ^ 49 * 11 ^ 11) * (B / 11 + 1) ^ 11 ≤ 100 ^ 49 * (43 ^ 11 * A ^ 49) :=
          Nat.mul_le_mul h58_num hA
        omega
      have hC_scaled : 42 ^ 49 * (B + 1) ^ 11 ≤ 100 ^ 49 * (43 ^ 11 * C ^ 49) := by
        have h1 : 42 ^ 49 * (B + 1) ^ 11 ≤ 42 ^ 49 * (43 ^ 11 * (B / 43 + 1) ^ 11) :=
          Nat.mul_le_mul_left _ h43_pow
        have h2 : 42 ^ 49 * (43 ^ 11 * (B / 43 + 1) ^ 11) =
            (42 ^ 49 * 43 ^ 11) * (B / 43 + 1) ^ 11 := by ac_rfl
        have h3 : (42 ^ 49 * 43 ^ 11) * (B / 43 + 1) ^ 11 ≤ 100 ^ 49 * (43 ^ 11 * C ^ 49) :=
          Nat.mul_le_mul h42_num hC
        omega
      by_cases hcase : 42 * A ≤ 58 * C
      · have hsum : 100 * A ≤ 58 * (A + C) := by omega
        have hpow := Nat.pow_le_pow_left hsum 49
        rw [Nat.mul_pow, Nat.mul_pow] at hpow
        have hmul43 := Nat.mul_le_mul_left (43 ^ 11) hpow
        have ha1 : 43 ^ 11 * (100 ^ 49 * A ^ 49) = 100 ^ 49 * (43 ^ 11 * A ^ 49) := by ac_rfl
        have ha2 : 43 ^ 11 * (58 ^ 49 * (A + C) ^ 49) = 58 ^ 49 * (43 ^ 11 * (A + C) ^ 49) := by ac_rfl
        rw [ha1, ha2] at hmul43
        have htot := Nat.le_trans hA_scaled hmul43
        exact Nat.le_of_mul_le_mul_left htot (by decide)
      · have hsum : 100 * C ≤ 42 * (A + C) := by omega
        have hpow := Nat.pow_le_pow_left hsum 49
        rw [Nat.mul_pow, Nat.mul_pow] at hpow
        have hmul43 := Nat.mul_le_mul_left (43 ^ 11) hpow
        have ha1 : 43 ^ 11 * (100 ^ 49 * C ^ 49) = 100 ^ 49 * (43 ^ 11 * C ^ 49) := by ac_rfl
        have ha2 : 43 ^ 11 * (42 ^ 49 * (A + C) ^ 49) = 42 ^ 49 * (43 ^ 11 * (A + C) ^ 49) := by ac_rfl
        rw [ha1, ha2] at hmul43
        have htot := Nat.le_trans hC_scaled hmul43
        exact Nat.le_of_mul_le_mul_left htot (by decide)

/-- Constructive finite list realization of `S_syn(b, Y, x)` inside `[Y, x]`. -/
private def sSynStep (Y x : Nat) (xs : List Nat) : List Nat :=
  let c1 := (xs.filter (fun y => decide (2 * y ≤ x))).map (2 * ·)
  let c2 := (xs.filter (fun y => decide (y % 3 = 2 ∧ (3 * Y + 2) / 2 ≤ y))).map (fun y => (2 * y - 1) / 3)
  (List.range (x + 1)).filter (fun z =>
    tr_listMemB xs z || tr_listMemB c1 z || tr_listMemB c2 z)

private def sSynListAux (Y x : Nat) : Nat → List Nat → List Nat
  | 0, xs => xs
  | k + 1, xs => sSynListAux Y x k (sSynStep Y x xs)

def sSynList (b Y x : Nat) : List Nat :=
  sSynListAux Y x (x - Y + 1) (if Y ≤ b ∧ b ≤ x then [b] else [])

private theorem sSynStep_props {b Y x : Nat} (hYb : Y ≤ b) (hbx : b ≤ x) (xs : List Nat)
    (hxs : ∀ y ∈ xs, InSSyn b Y x y) :
    (sSynStep Y x xs).Nodup ∧
    (∀ z ∈ xs, Y ≤ z → z ≤ x → z ∈ sSynStep Y x xs) ∧
    (∀ z ∈ sSynStep Y x xs, InSSyn b Y x z) ∧
    (∀ y ∈ xs, 2 * y ≤ x → 2 * y ∈ sSynStep Y x xs) ∧
    (∀ y ∈ xs, y % 3 = 2 → (3 * Y + 2) / 2 ≤ y → (2 * y - 1) / 3 ∈ sSynStep Y x xs) := by
  have _ := hYb
  have _ := hbx
  refine ⟨tr_nodup_filter _ _ (List.nodup_range _), ?_, ?_, ?_, ?_⟩
  · intro z hz hYz hzx
    unfold sSynStep
    rw [List.mem_filter, List.mem_range]
    refine ⟨by omega, ?_⟩
    simp [(tr_listMemB_iff xs z).mpr hz]
  · intro z hz
    unfold sSynStep at hz
    rw [List.mem_filter, List.mem_range] at hz
    rcases hz with ⟨_, hcond⟩
    simp only [Bool.or_eq_true, tr_listMemB_iff] at hcond
    rcases hcond with (hz_xs | hz_c1) | hz_c2
    · exact hxs z hz_xs
    · rw [List.mem_map] at hz_c1
      rcases hz_c1 with ⟨y, hy_f, rfl⟩
      rw [List.mem_filter] at hy_f
      have h2y : 2 * y ≤ x := by simpa using hy_f.2
      exact InSSyn.double (hxs y hy_f.1) h2y
    · rw [List.mem_map] at hz_c2
      rcases hz_c2 with ⟨y, hy_f, rfl⟩
      rw [List.mem_filter] at hy_f
      have hcond2 : y % 3 = 2 ∧ (3 * Y + 2) / 2 ≤ y := by simpa using hy_f.2
      exact InSSyn.predOdd (hxs y hy_f.1) hcond2.1 hcond2.2
  · intro y hy h2y
    unfold sSynStep
    rw [List.mem_filter, List.mem_range]
    refine ⟨by omega, ?_⟩
    simp only [Bool.or_eq_true, tr_listMemB_iff]
    left; right
    rw [List.mem_map]
    exact ⟨y, List.mem_filter.mpr ⟨hy, by simpa using h2y⟩, rfl⟩
  · intro y hy hymod hyceil
    unfold sSynStep
    rw [List.mem_filter, List.mem_range]
    have hq_le : (2 * y - 1) / 3 ≤ x := by
      have := (inSSyn_bounds_and_path (hxs y hy)).2.1
      omega
    refine ⟨by omega, ?_⟩
    simp only [Bool.or_eq_true, tr_listMemB_iff]
    right
    rw [List.mem_map]
    exact ⟨y, List.mem_filter.mpr ⟨hy, by simpa using And.intro hymod hyceil⟩, rfl⟩

private theorem sSynListAux_sound {b Y x : Nat} (hYb : Y ≤ b) (hbx : b ≤ x) :
    ∀ k xs, (∀ y ∈ xs, InSSyn b Y x y) →
      (∀ z ∈ sSynListAux Y x k xs, InSSyn b Y x z) ∧
      (1 ≤ k → (sSynListAux Y x k xs).Nodup) := by
  intro k
  induction k with
  | zero =>
    intro xs hxs
    exact ⟨hxs, fun h => by omega⟩
  | succ k ih =>
    intro xs hxs
    obtain ⟨hnd, _, hsound, _, _⟩ := sSynStep_props hYb hbx xs hxs
    have hrec := ih (sSynStep Y x xs) hsound
    refine ⟨hrec.1, fun _ => ?_⟩
    cases k with
    | zero => exact hnd
    | succ k' => exact hrec.2 (by omega)

private theorem sSynList_spec {b Y x : Nat} (hYb : Y ≤ b) (hbx : b ≤ x) :
    (sSynList b Y x).Nodup ∧
    ∀ n : Nat, n ∈ sSynList b Y x ↔ InSSyn b Y x n := by
  have hinit : ∀ y ∈ (if Y ≤ b ∧ b ≤ x then [b] else []), InSSyn b Y x y := by
    intro y hy
    simp only [hYb, hbx, and_self, ↓reduceIte, List.mem_singleton] at hy
    subst hy
    exact InSSyn.base hYb hbx
  obtain ⟨hsound, hnd⟩ := sSynListAux_sound hYb hbx (x - Y + 1) _ hinit
  have hnd' : (sSynList b Y x).Nodup := hnd (by omega)
  -- Show stabilization by pigeonhole on `[Y, x]` length `x - Y + 1`:
  let f : Nat → List Nat := fun k => sSynListAux Y x k (if Y ≤ b ∧ b ≤ x then [b] else [])
  -- Actually `sSynListAux Y x (k + 1) xs = sSynListAux Y x k (sSynStep Y x xs)`:
  have hshift : ∀ k xs, sSynListAux Y x (k + 1) xs = sSynStep Y x (sSynListAux Y x k xs) := by
    intro k
    induction k with
    | zero => intro xs; rfl
    | succ k ih =>
      intro xs
      change sSynListAux Y x (k + 1) (sSynStep Y x xs) =
        sSynStep Y x (sSynListAux Y x k (sSynStep Y x xs))
      exact ih (sSynStep Y x xs)
  have hsub_len : ∀ k : Nat, 1 ≤ k → (f k).length ≤ x - Y + 1 := by
    intro k hk
    have hnd_k := (sSynListAux_sound hYb hbx k _ hinit).2 hk
    have hsound_k := (sSynListAux_sound hYb hbx k _ hinit).1
    -- Every element of `f k` lies in `[Y..x]` = `(List.range (x - Y + 1)).map (Y + ·)`.
    let box := (List.range (x - Y + 1)).map (fun i => Y + i)
    have hbox : ∀ z ∈ f k, z ∈ box := by
      intro z hz
      have hbounds := (inSSyn_bounds_and_path (hsound_k z hz))
      dsimp only [box]
      rw [List.mem_map]
      refine ⟨z - Y, List.mem_range.mpr (by omega), by omega⟩
    simpa [box, List.length_map, List.length_range] using
      tr_nodup_sublist_len_le (f k) box hnd_k hbox
  have hmono_sub : ∀ k : Nat, ∀ z ∈ f k, z ∈ f (k + 1) := by
    intro k z hz
    have hf : f (k + 1) = sSynStep Y x (f k) := hshift k _
    rw [hf]
    have hsound_k := (sSynListAux_sound hYb hbx k _ hinit).1
    have hbounds := inSSyn_bounds_and_path (hsound_k z hz)
    exact (sSynStep_props hYb hbx (f k) hsound_k).2.1 z hz hbounds.1 hbounds.2.1
  have hmono_len : ∀ k : Nat, (f k).length ≤ (f (k + 1)).length := by
    intro k
    have hnd_k : (f k).Nodup := by
      cases k with
      | zero => simp [f, sSynListAux, hYb, hbx]
      | succ k' => exact (sSynListAux_sound hYb hbx (k' + 1) _ hinit).2 (by omega)
    exact tr_nodup_sublist_len_le (f k) (f (k + 1)) hnd_k (hmono_sub k)
  have hex_stab : ∃ k : Nat, k ≤ x - Y + 1 ∧ (f (k + 1)).length = (f k).length := by
    apply Classical.byContradiction
    intro hno
    have hstrict : ∀ k : Nat, k ≤ x - Y + 1 → (f k).length + 1 ≤ (f (k + 1)).length := by
      intro k hk
      have hne : (f (k + 1)).length ≠ (f k).length := fun heq => hno ⟨k, hk, heq⟩
      have hle := hmono_len k
      omega
    have hgrow : ∀ k : Nat, k ≤ x - Y + 2 → k ≤ (f k).length := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ihk =>
        intro hk
        have h1 := ihk (by omega)
        have h2 := hstrict k (by omega)
        omega
    have hge := hgrow (x - Y + 2) (Nat.le_refl _)
    have hle := hsub_len (x - Y + 2) (by omega)
    omega
  rcases hex_stab with ⟨k₀, hk₀_le, hk₀_eq⟩
  have hcomplete_k0 : ∀ n : Nat, InSSyn b Y x n → n ∈ f k₀ := by
    have hclosed_k0 : ∀ z ∈ f (k₀ + 1), z ∈ f k₀ := by
      -- Two lists with `f k₀ ⊆ f (k₀ + 1)`, `(f k₀).Nodup`, and equal length have identical membership:
      have hnd_k0 : (f k₀).Nodup := by
        cases k₀ with
        | zero => simp [f, sSynListAux, hYb, hbx]
        | succ k' => exact (sSynListAux_sound hYb hbx (k' + 1) _ hinit).2 (by omega)
      suffices hs : ∀ as bs : List Nat, as.Nodup → (∀ z ∈ as, z ∈ bs) → bs.length = as.length →
          ∀ z ∈ bs, z ∈ as from hs (f k₀) (f (k₀ + 1)) hnd_k0 (hmono_sub k₀) hk₀_eq
      intro as
      induction as with
      | nil =>
        intro bs _ _ hlen z hz
        cases bs with
        | nil => simp at hz
        | cons _ _ => simp at hlen
      | cons a rest iha =>
        intro bs hnd_a hsub_a hlen z hz
        rw [List.Nodup, List.pairwise_cons] at hnd_a
        have ha_bs : a ∈ bs := hsub_a a (List.mem_cons_self _ _)
        have hmem_erase : ∀ w ∈ rest, w ∈ bs.erase a := fun w hw =>
          (List.mem_erase_of_ne (fun heq => hnd_a.1 w hw heq.symm)).mpr
            (hsub_a w (List.mem_cons_of_mem _ hw))
        have hlen_erase : (bs.erase a).length = bs.length - 1 := List.length_erase_of_mem ha_bs
        have hbs_pos : 0 < bs.length := List.length_pos_of_mem ha_bs
        have hlen' : (bs.erase a).length = rest.length := by simp at hlen; omega
        by_cases hza : z = a
        · subst hza; exact List.mem_cons_self _ _
        · have hz_erase : z ∈ bs.erase a := (List.mem_erase_of_ne hza).mpr hz
          exact List.mem_cons_of_mem _ (iha (bs.erase a) hnd_a.2 hmem_erase hlen' z hz_erase)
    have hsound_k0 := (sSynListAux_sound hYb hbx k₀ _ hinit).1
    have hstep_k0 := sSynStep_props hYb hbx (f k₀) hsound_k0
    intro n hn
    induction hn with
    | base _ _ =>
      have hb_0 : b ∈ f 0 := by simp [f, sSynListAux, hYb, hbx]
      have hmono_iter : ∀ t : Nat, ∀ z ∈ f 0, z ∈ f t := by
        intro t
        induction t with
        | zero => intro z hz; exact hz
        | succ t iht => intro z hz; exact hmono_sub t z (iht z hz)
      exact hmono_iter k₀ b hb_0
    | @double y _ h2 ih =>
      have hmem1 : 2 * y ∈ f (k₀ + 1) := by
        dsimp only [f]
        rw [hshift k₀ _]
        exact hstep_k0.2.2.2.1 y ih h2
      exact hclosed_k0 _ hmem1
    | @predOdd y _ hm3 hceil ih =>
      have hmem1 : (2 * y - 1) / 3 ∈ f (k₀ + 1) := by
        dsimp only [f]
        rw [hshift k₀ _]
        exact hstep_k0.2.2.2.2 y ih hm3 hceil
      exact hclosed_k0 _ hmem1
  have hmono_diff : ∀ t : Nat, k₀ ≤ t → ∀ z ∈ f k₀, z ∈ f t := by
    intro t ht
    have hd_eq : t = k₀ + (t - k₀) := by omega
    rw [hd_eq]
    clear ht hd_eq
    induction (t - k₀) with
    | zero => intro z hz; exact hz
    | succ d ihd => intro z hz; exact hmono_sub (k₀ + d) z (ihd z hz)
  refine ⟨hnd', fun n => ⟨fun hn => hsound n hn, fun hn => ?_⟩⟩
  exact hmono_diff (x - Y + 1) (by omega) n (hcomplete_k0 n hn)

/-- **Theorem E.1 (`No-Go #16a`: Unconditional Realizability & `O(x/Y)` Ceiling)**:
    For all integers `Y ≥ 120` and `x ≥ 3 * Y`, there exists `b^* ∈ B_Y` and `S^* ⊆ [Y, x]`
    closed under `2y ≤ x` and `(2y-1)/3` (`y % 3 = 2, y ≥ ⌈(3Y+1)/2⌉`), forward `T`-closed on
    `S^* \ {b^*}`, containing `eUpBranchBudget(b^*, ⌊(2x-1)/(3b^*)⌋)` (so
    `43^{11} |S^*|^{49} ≥ (B_eff + 1)^{11}`), and obeying `|S^*| * Y ≤ 24 * x`. -/
theorem nogo16a_affine_closure_ceiling {Y x : Nat} (hY : 120 ≤ Y) (hx : 3 * Y ≤ x) :
    ∃ bStar ∈ exitAntichain Y, ∃ SStar : List Nat,
      SStar.Nodup ∧ SStar ≠ [] ∧ bStar ∈ SStar ∧
      (∀ n ∈ SStar, Y ≤ n ∧ n ≤ x) ∧
      (∀ n ∈ SStar, 2 * n ≤ x → 2 * n ∈ SStar) ∧
      (∀ n ∈ SStar, n % 3 = 2 → (3 * Y + 2) / 2 ≤ n → (2 * n - 1) / 3 ∈ SStar) ∧
      (∀ n ∈ SStar, n ≠ bStar → T n ∈ SStar) ∧
      (∀ z ∈ eUpBranchBudget bStar ((2 * x - 1) / (3 * bStar)), z ∈ SStar) ∧
      ((2 * x - 1) / (3 * bStar) + 1) ^ 11 ≤ 43 ^ 11 * SStar.length ^ 49 ∧
      SStar.length * Y ≤ 24 * x := by
  obtain ⟨hcard, hB_nd⟩ := nogo16a_antichain_card hY
  have hB_ne : exitAntichain Y ≠ [] := by
    intro hnil
    rw [hnil, List.length_nil, Nat.mul_zero] at hcard
    omega
  -- Pick `bStar ∈ exitAntichain Y` minimizing `(sSynList b Y x).length`:
  have hex_min : ∀ bs : List Nat, bs ≠ [] →
      ∃ bStar ∈ bs, ∀ b ∈ bs, (sSynList bStar Y x).length ≤ (sSynList b Y x).length := by
    intro bs hne
    induction bs with
    | nil => exact absurd rfl hne
    | cons a rest ih =>
      cases rest with
      | nil => exact ⟨a, List.mem_cons_self _ _, fun b hb => by simp at hb; subst hb; exact Nat.le_refl _⟩
      | cons a' rest' =>
        obtain ⟨b', hb'_mem, hb'_min⟩ := ih (by simp)
        by_cases hle : (sSynList a Y x).length ≤ (sSynList b' Y x).length
        · refine ⟨a, List.mem_cons_self _ _, fun b hb => ?_⟩
          rcases List.mem_cons.mp hb with rfl | hb_rest
          · exact Nat.le_refl _
          · exact Nat.le_trans hle (hb'_min b hb_rest)
        · refine ⟨b', List.mem_cons_of_mem _ hb'_mem, fun b hb => ?_⟩
          rcases List.mem_cons.mp hb with rfl | hb_rest
          · omega
          · exact hb'_min b hb_rest
  obtain ⟨bStar, hbStar_mem, hbStar_min⟩ := hex_min (exitAntichain Y) hB_ne
  obtain ⟨hbStar_Y, hbStar_hi, hbStar_4, hbStar_3⟩ := mem_exitAntichain_iff.mp hbStar_mem
  have hbStar_x : bStar ≤ x := by omega
  let SStar := sSynList bStar Y x
  obtain ⟨hS_nd, hS_iff⟩ := sSynList_spec hbStar_Y hbStar_x
  have hbStar_in : bStar ∈ SStar := (hS_iff bStar).mpr (InSSyn.base hbStar_Y hbStar_x)
  have hS_ne : SStar ≠ [] := by intro hnil; rw [hnil] at hbStar_in; simp at hbStar_in
  -- Disjoint union of `sSynList b Y x` over `b ∈ exitAntichain Y` inside `[Y, x]`:
  have hsum_le : (exitAntichain Y).length * SStar.length ≤ x - Y + 1 := by
    have h1 : (exitAntichain Y).length * SStar.length ≤
        (exitAntichain Y).foldl (fun acc b => acc + (sSynList b Y x).length) 0 := by
      suffices hs : ∀ bs : List Nat, (∀ b ∈ bs, SStar.length ≤ (sSynList b Y x).length) →
          bs.length * SStar.length ≤ bs.foldl (fun acc b => acc + (sSynList b Y x).length) 0 from
        hs (exitAntichain Y) (fun b hb => hbStar_min b hb)
      intro bs hbs
      have hfold_shift : ∀ (xs : List Nat) (a : Nat),
          xs.foldl (fun acc b => acc + (sSynList b Y x).length) a =
            a + xs.foldl (fun acc b => acc + (sSynList b Y x).length) 0 := by
        intro xs a
        induction xs generalizing a with
        | nil => simp
        | cons b xs ihx => simp only [List.foldl_cons]; rw [ihx (a + _), ihx (0 + _)]; omega
      induction bs with
      | nil => simp
      | cons b bs ih =>
        simp only [List.length_cons, List.foldl_cons, Nat.zero_add, Nat.succ_mul]
        rw [hfold_shift bs _]
        have := hbs b (List.mem_cons_self _ _)
        have := ih (fun z hz => hbs z (List.mem_cons_of_mem _ hz))
        omega
    let unionList := (exitAntichain Y).flatMap (fun b => sSynList b Y x)
    have hunion_len : unionList.length =
        (exitAntichain Y).foldl (fun acc b => acc + (sSynList b Y x).length) 0 := by
      dsimp only [unionList]
      have hfold_shift : ∀ (xs : List Nat) (a : Nat),
          xs.foldl (fun acc b => acc + (sSynList b Y x).length) a =
            a + xs.foldl (fun acc b => acc + (sSynList b Y x).length) 0 := by
        intro xs a
        induction xs generalizing a with
        | nil => simp
        | cons b xs ihx => simp only [List.foldl_cons]; rw [ihx (a + _), ihx (0 + _)]; omega
      clear h1 hbStar_min hB_ne hcard hbStar_mem
      induction (exitAntichain Y) with
      | nil => simp
      | cons b bs ih =>
        change (sSynList b Y x ++ bs.flatMap (fun b => sSynList b Y x)).length =
          (b :: bs).foldl (fun acc b => acc + (sSynList b Y x).length) 0
        rw [List.length_append, ih, List.foldl_cons, Nat.zero_add,
          hfold_shift bs (sSynList b Y x).length, Nat.add_comm]
    have hunion_nd : unionList.Nodup := by
      dsimp only [unionList]
      clear h1 hunion_len hbStar_min hB_ne hcard hbStar_mem
      suffices hs : ∀ bs : List Nat, bs.Nodup → (∀ b ∈ bs, b ∈ exitAntichain Y) →
          (bs.flatMap (fun b => sSynList b Y x)).Nodup from
        hs (exitAntichain Y) hB_nd (fun _ h => h)
      intro bs hnd_b hsub_b
      induction bs with
      | nil => simp
      | cons b bs ih =>
        rw [List.Nodup, List.pairwise_cons] at hnd_b
        have hb_mem := hsub_b b (List.mem_cons_self _ _)
        obtain ⟨hb_Y, hb_hi, _, _⟩ := mem_exitAntichain_iff.mp hb_mem
        have hb_x : b ≤ x := by omega
        obtain ⟨hnd_sb, hiff_sb⟩ := sSynList_spec hb_Y hb_x
        have hih := ih hnd_b.2 (fun z hz => hsub_b z (List.mem_cons_of_mem _ hz))
        change (sSynList b Y x ++ bs.flatMap (fun b => sSynList b Y x)).Nodup
        apply tr_list_nodup_append hnd_sb hih
        intro z hz_sb hz_rest
        rw [List.mem_flatMap] at hz_rest
        rcases hz_rest with ⟨b', hb'_mem, hz_sb'⟩
        have hb'_in := hsub_b b' (List.mem_cons_of_mem _ hb'_mem)
        obtain ⟨hb'_Y, _, _, _⟩ := mem_exitAntichain_iff.mp hb'_in
        have hb'_x : b' ≤ x := by omega
        obtain ⟨_, hiff_sb'⟩ := sSynList_spec hb'_Y hb'_x
        have heq_bb' := nogo16a_ssyn_disjoint hY hb_mem hb'_in
          ((hiff_sb z).mp hz_sb) ((hiff_sb' z).mp hz_sb')
        exact hnd_b.1 b' hb'_mem heq_bb'
    have hunion_sub : ∀ z ∈ unionList, z ∈ (List.range (x - Y + 1)).map (fun i => Y + i) := by
      intro z hz
      dsimp only [unionList] at hz
      rw [List.mem_flatMap] at hz
      rcases hz with ⟨b, hb, hz_b⟩
      obtain ⟨hb_Y, _, _, _⟩ := mem_exitAntichain_iff.mp hb
      have hb_x : b ≤ x := by omega
      have hsyn := ((sSynList_spec hb_Y hb_x).2 z).mp hz_b
      have hbounds := inSSyn_bounds_and_path hsyn
      rw [List.mem_map]
      exact ⟨z - Y, List.mem_range.mpr (by omega), by omega⟩
    have hunion_le : unionList.length ≤ x - Y + 1 := by
      let box := (List.range (x - Y + 1)).map (fun i => Y + i)
      have hle := tr_nodup_sublist_len_le unionList box hunion_nd hunion_sub
      simpa [box, List.length_map, List.length_range] using hle
    omega
  have hceil : SStar.length * Y ≤ 24 * x := by
    have h1 : SStar.length * Y ≤ SStar.length * (24 * (exitAntichain Y).length) :=
      Nat.mul_le_mul_left _ hcard
    have h2 : SStar.length * (24 * (exitAntichain Y).length) =
        24 * ((exitAntichain Y).length * SStar.length) := by ac_rfl
    have h3 : 24 * ((exitAntichain Y).length * SStar.length) ≤ 24 * (x - Y + 1) :=
      Nat.mul_le_mul_left 24 hsum_le
    omega
  -- Check `Beff = (2 * x - 1) / (3 * bStar)`:
  let Beff := (2 * x - 1) / (3 * bStar)
  have hBeff_pos : 1 ≤ Beff := by
    have h3b_le : 3 * bStar ≤ 4 * Y - 4 := by omega
    have hle : 3 * bStar ≤ 2 * x - 1 := by omega
    exact tr_div_pos hle (by omega)
  have hBeff_mul : Beff * bStar ≤ (2 * x - 1) / 3 := by
    have h1 : 3 * (Beff * bStar) = Beff * (3 * bStar) := by ac_rfl
    have h2 : Beff * (3 * bStar) ≤ 2 * x - 1 := Nat.div_mul_le_self (2 * x - 1) (3 * bStar)
    omega
  obtain ⟨hup_nd, hup_all⟩ := eUpBranchBudget_spec Beff bStar Y x hBeff_pos hY hbStar_Y
    (by omega) hbStar_3 (InSSyn.base hbStar_Y hbStar_x) hBeff_mul
  have hup_sub : ∀ z ∈ eUpBranchBudget bStar Beff, z ∈ SStar := fun z hz =>
    (hS_iff z).mpr (hup_all z hz).2.2.2.2.1
  have hup_len_le : (eUpBranchBudget bStar Beff).length ≤ SStar.length :=
    tr_nodup_sublist_len_le (eUpBranchBudget bStar Beff) SStar hup_nd hup_sub
  have hmink := eUpBranchBudget_minkowski Beff bStar hBeff_pos
  have hmink_S : (Beff + 1) ^ 11 ≤ 43 ^ 11 * SStar.length ^ 49 :=
    Nat.le_trans hmink (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hup_len_le 49))
  refine ⟨bStar, hbStar_mem, SStar, hS_nd, hS_ne, hbStar_in, ?_, ?_, ?_, ?_, hup_sub, hmink_S, hceil⟩
  · intro n hn
    have := inSSyn_bounds_and_path ((hS_iff n).mp hn)
    exact ⟨this.1, this.2.1⟩
  · intro n hn h2n
    exact (hS_iff (2 * n)).mpr (InSSyn.double ((hS_iff n).mp hn) h2n)
  · intro n hn hmod hceil_n
    exact (hS_iff ((2 * n - 1) / 3)).mpr (InSSyn.predOdd ((hS_iff n).mp hn) hmod hceil_n)
  · intro n hn hne
    have hsyn := (hS_iff n).mp hn
    cases hsyn with
    | base _ _ => exact absurd rfl hne
    | @double y hy _ =>
      rw [T_even]
      exact (hS_iff y).mpr hy
    | @predOdd y hy hymod _ =>
      let q := (2 * y - 1) / 3
      have h3q : 3 * q = 2 * y - 1 := by dsimp only [q]; omega
      have hq_odd : q % 2 = 1 := by omega
      have hTq : T q = y := by
        unfold T
        have hne : q % 2 ≠ 0 := by omega
        simp [hne]
        omega
      change T q ∈ SStar
      rw [hTq]
      exact (hS_iff y).mpr hy

/-! ## Section 6: `No-Go #17b` (`44F` Thm F2.1 — REPAIRED ONLY!) -/

/-- Perturbed Collatz map `T_pert` parameterized by period `P`:
    `T_pert(n) = (3n + 1 + P)/2` if `n % (2P) = P - 1`, else `T(n)`. -/
def TPert (P n : Nat) : Nat :=
  if n % (2 * P) = P - 1 then (3 * n + 1 + P) / 2
  else if n % 2 = 0 then n / 2
  else (3 * n + 1) / 2

def iterTPert (P : Nat) : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iterTPert P k (TPert P n)

theorem nogo17b_agree_finite_horizon {P n : Nat} (hn : n + 1 < P) :
    TPert P n = T n := by
  unfold TPert T
  have hmod : n % (2 * P) = n := Nat.mod_eq_of_lt (by omega)
  have hne : n % (2 * P) ≠ P - 1 := by omega
  simp [hne]

theorem nogo17b_agree_mod4_eq1 {P n : Nat} (hP4 : 4 ∣ P) (hP : 4 ≤ P) (hn : n % 4 = 1) :
    TPert P n = T n := by
  unfold TPert T
  have hne : n % (2 * P) ≠ P - 1 := by
    intro heq
    have h4_dvd : 4 ∣ 2 * P := Nat.dvd_trans hP4 ⟨2, by ac_rfl⟩
    have h1 : (n % (2 * P)) % 4 = n % 4 := Nat.mod_mod_of_dvd n h4_dvd
    rw [heq] at h1
    rcases hP4 with ⟨q, hq⟩
    have hq1 : 1 ≤ q := by cases q with | zero => omega | succ _ => omega
    have hmod_P1 : (P - 1) % 4 = 3 := by rw [hq]; omega
    omega
  simp [hne]

theorem nogo17b_agree_upward_children {P m : Nat} (hP4 : 4 ∣ P) (hP : 4 ≤ P)
    (hm : 2 ≤ m) (hm3 : m % 3 ≠ 0) :
    TPert P (eUpChild0 m) = T (eUpChild0 m) ∧
    TPert P (eUpChild1 m) = T (eUpChild1 m) := by
  have hp := eUpChildren_props hm hm3
  exact ⟨nogo17b_agree_mod4_eq1 hP4 hP hp.2.2.1, nogo17b_agree_mod4_eq1 hP4 hP hp.2.2.2.1⟩

private theorem TPert_modP_inv_step {P n : Nat} (hP2 : 2 ∣ P) (hP : 4 ≤ P)
    (hn : n % P = P - 1) :
    TPert P n % P = P - 1 ∧
    n < TPert P n ∧
    3 * n + 1 ≤ 2 * TPert P n := by
  rcases hP2 with ⟨M, hM⟩
  have hM2 : 2 ≤ M := by omega
  have h_eq : n = (n / P) * P + (P - 1) := by
    have := (Nat.div_add_mod n P).symm
    rw [hn, Nat.mul_comm P (n / P)] at this
    exact this
  let q := n / P + 1
  have hq1 : 1 ≤ q := Nat.succ_le_succ (Nat.zero_le _)
  have hn_qP : n = q * P - 1 := by
    dsimp only [q]
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hn_odd : n % 2 = 1 := by
    let k := n / P
    have hk_eq : n = k * P + (P - 1) := h_eq
    have hmul : k * P = 2 * (k * M) := by rw [hM]; ac_rfl
    have heq2 : n = 2 * (k * M + (M - 1)) + 1 := by
      (conv => lhs; rw [hk_eq, hmul, hM])
      omega
    omega
  unfold TPert
  by_cases hq_odd : q % 2 = 1
  · have hmod2P : n % (2 * P) = P - 1 := by
      have hq2 : q = 2 * (q / 2) + 1 := by omega
      have hn_split : n = (2 * P) * (q / 2) + (P - 1) := by
        have hmul : 2 * (q / 2) * P = (2 * P) * (q / 2) := by ac_rfl
        have h1 : q * P = (2 * P) * (q / 2) + P := by
          conv => lhs; rw [hq2, Nat.add_mul, Nat.one_mul, hmul]
        rw [hn_qP, h1]
        omega
      rw [hn_split, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    simp only [hmod2P, ↓reduceIte]
    have h2div : (3 * n + 1 + P) % 2 = 0 := by rw [hM]; omega
    have hres_eq : (3 * n + 1 + P) / 2 = ((3 * q + 1) / 2) * P - 1 := by
      have h3q1 : 2 * ((3 * q + 1) / 2) = 3 * q + 1 := by omega
      have hqp_pos : 1 ≤ q * P := Nat.mul_pos hq1 (by omega)
      have h1 : 3 * n + 1 + P = (3 * q + 1) * P - 2 := by
        have h1a : 3 * (q * P - 1) + 1 + P = 3 * (q * P) + P - 2 := by omega
        have h1b : 3 * (q * P) + P = (3 * q + 1) * P := by
          rw [Nat.add_mul (3 * q) 1 P, Nat.one_mul]; ac_rfl
        rw [hn_qP, h1a, h1b]
      have hmul : 3 * n + 1 + P = 2 * (((3 * q + 1) / 2) * P - 1) := by
        have hpos : 1 ≤ ((3 * q + 1) / 2) * P := Nat.mul_pos (by omega) (by omega)
        have hmul2 : (3 * q + 1) * P = 2 * (((3 * q + 1) / 2) * P) := by
          conv => lhs; rw [← h3q1, Nat.mul_assoc]
        rw [h1, hmul2]
        omega
      omega
    have hcoef_ge : 2 ≤ (3 * q + 1) / 2 := by omega
    have hmodP : ((3 * q + 1) / 2 * P - 1) % P = P - 1 := by
      have hsplit : (3 * q + 1) / 2 * P - 1 = ((3 * q + 1) / 2 - 1) * P + (P - 1) := by
        have : (3 * q + 1) / 2 = ((3 * q + 1) / 2 - 1) + 1 := by omega
        conv => lhs; arg 1; rw [this, Nat.add_mul, Nat.one_mul]
        omega
      rw [hsplit, Nat.mul_comm _ P, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hres_eq]
    refine ⟨hmodP, by omega, by omega⟩
  · have hq_even : q % 2 = 0 := by omega
    have hq2 : q = 2 * (q / 2) := by omega
    have hq2_pos : 1 ≤ q / 2 := by omega
    have hmod2P : n % (2 * P) ≠ P - 1 := by
      have hn_split : n = (2 * P) * (q / 2 - 1) + (2 * P - 1) := by
        have hmul : 2 * (q / 2) * P = (2 * P) * (q / 2) := by ac_rfl
        have h1 : (2 * P) * (q / 2) = (2 * P) * (q / 2 - 1) + 2 * P := by
          have : q / 2 = (q / 2 - 1) + 1 := by omega
          conv => lhs; arg 2; rw [this]
          rw [Nat.mul_add, Nat.mul_one]
        have h2P : 1 ≤ 2 * P := by omega
        let k := q / 2
        have hq2' : q = 2 * k := hq2
        have hn_kP : n = 2 * k * P - 1 := by rw [hn_qP, hq2']
        have h1' : (2 * P) * k = (2 * P) * (k - 1) + 2 * P := by
          have : k = (k - 1) + 1 := by omega
          (conv => lhs; arg 2; rw [this])
          rw [Nat.mul_add, Nat.mul_one]
        have hmul' : 2 * k * P = (2 * P) * k := by ac_rfl
        rw [hn_kP, hmul', h1']
        have hsub : (2 * P) * (k - 1) + 2 * P - 1 = (2 * P) * (k - 1) + (2 * P - 1) := by omega
        exact hsub
      rw [hn_split, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      omega
    simp only [hmod2P, ↓reduceIte, hn_odd, (by decide : (1 : Nat) ≠ 0)]
    have hres_eq : (3 * n + 1) / 2 = 3 * (q / 2) * P - 1 := by
      have h1 : 3 * n + 1 = 2 * (3 * (q / 2) * P - 1) := by
        let k := q / 2
        have hpos : 1 ≤ 3 * k * P := Nat.mul_pos (by omega) (by omega)
        have h2p : 1 ≤ 2 * k * P := Nat.mul_pos (by omega) (by omega)
        have ha : 3 * (2 * k * P) = 2 * (3 * k * P) := by ac_rfl
        have hn_kP : n = 2 * k * P - 1 := by rw [hn_qP, hq2]
        have h3 : 3 * (2 * k * P - 1) + 1 = 3 * (2 * k * P) - 2 := by omega
        rw [hn_kP, h3, ha]
        have hsub : 2 * (3 * k * P) - 2 = 2 * (3 * k * P - 1) := by omega
        exact hsub
      omega
    have hmodP : (3 * (q / 2) * P - 1) % P = P - 1 := by
      have hsplit : 3 * (q / 2) * P - 1 = (3 * (q / 2) - 1) * P + (P - 1) := by
        have : 3 * (q / 2) = (3 * (q / 2) - 1) + 1 := by omega
        conv => lhs; arg 1; rw [this, Nat.add_mul, Nat.one_mul]
        omega
      rw [hsplit, Nat.mul_comm _ P, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hres_eq]
    refine ⟨hmodP, by omega, by omega⟩

/-- **Divergent Orbit from `P - 1` (`44F` Thm F2.1(4))**:
    Under `TPert P` (for even `P ≥ 4`), `{n ≡ P - 1 (mod P)}` is invariant,
    the orbit from `P - 1` is strictly increasing, and `2^k * TPert^k(P - 1) ≥ 3^k * (P - 1)`. -/
theorem nogo17b_divergent_orbit_from_P_sub_1 {P : Nat} (hP2 : 2 ∣ P) (hP : 4 ≤ P) :
    ∀ k : Nat,
      iterTPert P k (P - 1) % P = P - 1 ∧
      iterTPert P k (P - 1) < iterTPert P (k + 1) (P - 1) ∧
      3 ^ k * (P - 1) ≤ 2 ^ k * iterTPert P k (P - 1) ∧
      (1 ≤ k → 3 ^ k * (P - 1) < 2 ^ k * iterTPert P k (P - 1)) := by
  have iter_succ_right : ∀ k x, iterTPert P (k + 1) x = TPert P (iterTPert P k x) := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih => intro x; simpa [iterTPert] using ih (TPert P x)
  have hbase : ∀ k : Nat, iterTPert P k (P - 1) % P = P - 1 ∧
      3 ^ k * (P - 1) ≤ 2 ^ k * iterTPert P k (P - 1) ∧
      (1 ≤ k → 3 ^ k * (P - 1) < 2 ^ k * iterTPert P k (P - 1)) := by
    intro k
    induction k with
    | zero =>
      simp only [iterTPert, Nat.pow_zero, Nat.one_mul]
      exact ⟨Nat.mod_eq_of_lt (by omega), Nat.le_refl _, fun h => by omega⟩
    | succ k ih =>
      rcases ih with ⟨hmod, hle, hlt⟩
      rw [iter_succ_right]
      obtain ⟨hmod', _, hstep⟩ := TPert_modP_inv_step hP2 hP hmod
      refine ⟨hmod', ?_, ?_⟩
      · have h1 : 3 ^ (k + 1) * (P - 1) = 3 * (3 ^ k * (P - 1)) := by
          rw [Nat.pow_succ]; ac_rfl
        have h2 : 2 ^ (k + 1) * TPert P (iterTPert P k (P - 1)) =
            2 ^ k * (2 * TPert P (iterTPert P k (P - 1))) := by
          rw [Nat.pow_succ]; ac_rfl
        have h3 : 2 ^ k * (3 * iterTPert P k (P - 1) + 1) ≤
            2 ^ k * (2 * TPert P (iterTPert P k (P - 1))) :=
          Nat.mul_le_mul_left _ hstep
        have h4 : 3 * (2 ^ k * iterTPert P k (P - 1)) + 2 ^ k =
            2 ^ k * (3 * iterTPert P k (P - 1) + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; ac_rfl
        have h5 : 3 * (3 ^ k * (P - 1)) ≤ 3 * (2 ^ k * iterTPert P k (P - 1)) :=
          Nat.mul_le_mul_left 3 hle
        rw [← h4] at h3
        rw [h1, h2]
        exact Nat.le_trans h5 (Nat.le_trans (Nat.le_add_right _ (2 ^ k)) h3)
      · intro _
        have h1 : 3 ^ (k + 1) * (P - 1) = 3 * (3 ^ k * (P - 1)) := by
          rw [Nat.pow_succ]; ac_rfl
        have h2 : 2 ^ (k + 1) * TPert P (iterTPert P k (P - 1)) =
            2 ^ k * (2 * TPert P (iterTPert P k (P - 1))) := by
          rw [Nat.pow_succ]; ac_rfl
        have h3 : 2 ^ k * (3 * iterTPert P k (P - 1) + 1) ≤
            2 ^ k * (2 * TPert P (iterTPert P k (P - 1))) :=
          Nat.mul_le_mul_left _ hstep
        have h4 : 3 * (2 ^ k * iterTPert P k (P - 1)) + 2 ^ k =
            2 ^ k * (3 * iterTPert P k (P - 1) + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; ac_rfl
        have h5 : 3 * (3 ^ k * (P - 1)) ≤ 3 * (2 ^ k * iterTPert P k (P - 1)) :=
          Nat.mul_le_mul_left 3 hle
        have h2pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
        rw [← h4] at h3
        rw [h1, h2]
        omega
  intro k
  rcases hbase k with ⟨hmod, hle, hlt⟩
  refine ⟨hmod, ?_, hle, hlt⟩
  rw [iter_succ_right]
  exact (TPert_modP_inv_step hP2 hP hmod).2.1

theorem nogo17b_unbounded_from_P_sub_1 {P : Nat} (hP2 : 2 ∣ P) (hP : 4 ≤ P) :
    ¬ ∃ B : Nat, ∀ k : Nat, iterTPert P k (P - 1) ≤ B := by
  rintro ⟨B, hB⟩
  have hmono : ∀ a b : Nat, a ≤ b → iterTPert P a (P - 1) ≤ iterTPert P b (P - 1) := by
    intro a b hab
    have hd : b = a + (b - a) := by omega
    rw [hd]
    clear hab hd
    induction (b - a) with
    | zero => exact Nat.le_refl _
    | succ d ih =>
      have hstep := (nogo17b_divergent_orbit_from_P_sub_1 hP2 hP (a + d)).2.1
      rw [← Nat.add_assoc]
      exact Nat.le_trans ih (Nat.le_of_lt hstep)
  have hstrict_k : ∀ k : Nat, P - 1 + k ≤ iterTPert P k (P - 1) := by
    intro k
    induction k with
    | zero => simp [iterTPert]
    | succ k ih =>
      have hstep := (nogo17b_divergent_orbit_from_P_sub_1 hP2 hP k).2.1
      omega
  have hle_B := hB (B + 1)
  have hge_B := hstrict_k (B + 1)
  omega

/-- **REPAIR (i) (`44RT_AUDIT_DEF` §3.2)**: With `P = 2 * M` (`M = 2^a * 3^b`, `a, b ≥ 1`),
    `TPert P` induces the identical **1-step** transition graph on `ℤ/Mℤ`: `TPert P n % M = T n % M`. -/
theorem nogo17b_repair_i_step1 {a b : Nat} (_ha : 1 ≤ a) (_hb : 1 ≤ b) (n : Nat) :
    let M := 2 ^ a * 3 ^ b
    let P := 2 * M
    TPert P n % M = T n % M := by
  intro M P
  unfold TPert T
  by_cases hpert : n % (2 * P) = P - 1
  · have hM_pos : 0 < M := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    have hP_pos : 0 < P := by omega
    have hn_odd : n % 2 ≠ 0 := by
      have h2_dvd : 2 ∣ 2 * P := ⟨P, rfl⟩
      have h1 : (n % (2 * P)) % 2 = n % 2 := Nat.mod_mod_of_dvd n h2_dvd
      rw [hpert] at h1
      have hP_even : P % 2 = 0 := by dsimp only [P]; omega
      omega
    simp only [hpert, ↓reduceIte, hn_odd]
    have hsum : (3 * n + 1 + P) / 2 = (3 * n + 1) / 2 + M := by
      have h3n1_even : (3 * n + 1) % 2 = 0 := by omega
      dsimp only [P]
      omega
    rw [hsum, Nat.add_mod_right]
  · simp [hpert]

/-- **REPAIR (ii) (`44RT_AUDIT_DEF` §3.2)**: For ANY `a ≥ 1, b ≥ 1, K₀ ≥ 1`, setting
    `P := 2^{a + K₀} * 3^b` restores exact pointwise congruence `(TPert P)^k(n) ≡ T^k(n) (mod 2^a * 3^b)`
    for ALL `n ≥ 1` and ALL `1 ≤ k ≤ K₀`. -/
theorem nogo17b_repair_ii_horizon {a b K₀ : Nat} (ha : 1 ≤ a) (_hb : 1 ≤ b) (hK₀ : 1 ≤ K₀) :
    let M := 2 ^ a * 3 ^ b
    let P := 2 ^ (a + K₀) * 3 ^ b
    ∀ n k : Nat, 1 ≤ n → 1 ≤ k → k ≤ K₀ →
      iterTPert P k n % M = iterT k n % M := by
  intro M P n k _ _ hk_le
  -- Strengthened invariant: `iterTPert P k n ≡ iterT k n (mod 2^(a + K₀ - k) * 3^b)` for all `k ≤ K₀`!
  have hinv : ∀ j : Nat, j ≤ K₀ →
      iterTPert P j n % (2 ^ (a + K₀ - j) * 3 ^ b) = iterT j n % (2 ^ (a + K₀ - j) * 3 ^ b) := by
    have iterTPert_succ_right : ∀ j x, iterTPert P (j + 1) x = TPert P (iterTPert P j x) := by
      intro j
      induction j with
      | zero => intro x; rfl
      | succ j ih => intro x; simpa [iterTPert] using ih (TPert P x)
    intro j
    induction j with
    | zero => intro _; simp [iterTPert, iterT]
    | succ j ih =>
      intro hj_le
      have hih := ih (by omega)
      rw [iterTPert_succ_right, iterT_succ_right]
      let Mj := 2 ^ (a + K₀ - j) * 3 ^ b
      let Mj1 := 2 ^ (a + K₀ - (j + 1)) * 3 ^ b
      have hMj_eq : Mj = 2 * Mj1 := by
        dsimp only [Mj, Mj1]
        have hexp : a + K₀ - j = (a + K₀ - (j + 1)) + 1 := by omega
        rw [hexp, Nat.pow_succ]
        ac_rfl
      have hMj1_pos : 0 < Mj1 := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
      have hMj_even : 2 ∣ Mj := ⟨Mj1, hMj_eq⟩
      let x := iterTPert P j n
      let y := iterT j n
      change TPert P x % Mj1 = T y % Mj1
      change x % Mj = y % Mj at hih
      have hxy_par : x % 2 = y % 2 := by
        rw [← Nat.mod_mod_of_dvd x hMj_even, hih, Nat.mod_mod_of_dvd y hMj_even]
      have hP_div : Mj ∣ P := by
        dsimp only [Mj, P]
        have hle : a + K₀ - j ≤ a + K₀ := by omega
        have hsplit : a + K₀ = (a + K₀ - j) + j := by omega
        refine ⟨2 ^ j, ?_⟩
        conv => lhs; rw [hsplit, Nat.pow_add]
        ac_rfl
      -- Now split on parity of `x, y`:
      by_cases hx_ev : x % 2 = 0
      · have hy_ev : y % 2 = 0 := by omega
        have hTP : TPert P x = x / 2 := by
          unfold TPert
          have hne : x % (2 * P) ≠ P - 1 := by
            intro heq
            have h2P : 2 ∣ 2 * P := ⟨P, rfl⟩
            have h1 : (x % (2 * P)) % 2 = x % 2 := Nat.mod_mod_of_dvd x h2P
            rw [heq] at h1
            have hP_pos : 1 ≤ P :=
              Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
            have hP_ev : P % 2 = 0 := by
              dsimp only [P]
              have hexp : a + K₀ = (a + K₀ - 1) + 1 := by omega
              rw [hexp, Nat.pow_succ]
              have hfac : 2 ^ (a + K₀ - 1) * 2 * 3 ^ b = 2 * (2 ^ (a + K₀ - 1) * 3 ^ b) := by ac_rfl
              rw [hfac]
              exact Nat.mul_mod_right 2 _
            omega
          simp [hne, hx_ev]
        have hTy : T y = y / 2 := by unfold T; simp [hy_ev]
        rw [hTP, hTy]
        have hx2 : x = 2 * (x / 2) := by omega
        have hy2 : y = 2 * (y / 2) := by omega
        -- `2 * (x/2) ≡ 2 * (y/2) (mod 2 * Mj1)` implies `x/2 ≡ y/2 (mod Mj1)`:
        suffices hs : ∀ u v : Nat, (2 * u) % (2 * Mj1) = (2 * v) % (2 * Mj1) → u % Mj1 = v % Mj1 by
          apply hs
          rw [← hx2, ← hy2, ← hMj_eq]
          exact hih
        intro u v huv
        have hdvd_uv : ∀ a' b' : Nat, a' ≤ b' → (2 * a') % (2 * Mj1) = (2 * b') % (2 * Mj1) →
            a' % Mj1 = b' % Mj1 := by
          intro a' b' hab' hmod'
          have hd := tr_dvd_sub_of_mod_eq (by omega) (Nat.mul_le_mul_left 2 hab') hmod'
          rw [← Nat.mul_sub_left_distrib] at hd
          rcases hd with ⟨q, hq⟩
          have hsub_dvd : Mj1 ∣ b' - a' := by
            refine ⟨q, ?_⟩
            have h2q : 2 * (Mj1 * q) = 2 * (b' - a') := by rw [hq]; ac_rfl
            exact (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2q).symm
          rcases hsub_dvd with ⟨q', hq'⟩
          have hb_eq : b' = a' + Mj1 * q' := by omega
          rw [hb_eq, Nat.add_mul_mod_self_left]
        by_cases huv_le : u ≤ v
        · exact hdvd_uv u v huv_le huv
        · exact (hdvd_uv v u (by omega) huv.symm).symm
      · have hy_odd : y % 2 ≠ 0 := by omega
        have hTy : T y = (3 * y + 1) / 2 := by unfold T; simp [hy_odd]
        have h2Ty : 2 * T y = 3 * y + 1 := by omega
        have h2TP : (2 * TPert P x) % Mj = (3 * x + 1) % Mj := by
          unfold TPert
          by_cases hpert : x % (2 * P) = P - 1
          · simp only [hpert, ↓reduceIte]
            have hP_ev : P % 2 = 0 := by
              dsimp only [P]
              have hexp : a + K₀ = (a + K₀ - 1) + 1 := by omega
              rw [hexp, Nat.pow_succ]
              have hfac : 2 ^ (a + K₀ - 1) * 2 * 3 ^ b = 2 * (2 ^ (a + K₀ - 1) * 3 ^ b) := by ac_rfl
              rw [hfac]
              exact Nat.mul_mod_right 2 _
            have h2div : (3 * x + 1 + P) % 2 = 0 := by omega
            have hmul2 : 2 * ((3 * x + 1 + P) / 2) = 3 * x + 1 + P := by omega
            rw [hmul2]
            rcases hP_div with ⟨q, hq⟩
            rw [hq, Nat.add_mul_mod_self_left]
          · simp only [hpert, ↓reduceIte, hx_ev]
            have h2div : (3 * x + 1) % 2 = 0 := by omega
            have hmul2 : 2 * ((3 * x + 1) / 2) = 3 * x + 1 := by omega
            rw [hmul2]
        have h2_mod : (2 * TPert P x) % (2 * Mj1) = (2 * T y) % (2 * Mj1) := by
          rw [← hMj_eq, h2TP, h2Ty, Nat.add_mod, Nat.mul_mod 3 x Mj, hih, ← Nat.mul_mod 3 y Mj, ← Nat.add_mod]
        suffices hs : ∀ u v : Nat, (2 * u) % (2 * Mj1) = (2 * v) % (2 * Mj1) → u % Mj1 = v % Mj1 from
          hs (TPert P x) (T y) h2_mod
        intro u v huv
        have hdvd_uv : ∀ a' b' : Nat, a' ≤ b' → (2 * a') % (2 * Mj1) = (2 * b') % (2 * Mj1) →
            a' % Mj1 = b' % Mj1 := by
          intro a' b' hab' hmod'
          have hd := tr_dvd_sub_of_mod_eq (by omega) (Nat.mul_le_mul_left 2 hab') hmod'
          rw [← Nat.mul_sub_left_distrib] at hd
          rcases hd with ⟨q, hq⟩
          have hsub_dvd : Mj1 ∣ b' - a' := by
            refine ⟨q, ?_⟩
            have h2q : 2 * (Mj1 * q) = 2 * (b' - a') := by rw [hq]; ac_rfl
            exact (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2q).symm
          rcases hsub_dvd with ⟨q', hq'⟩
          have hb_eq : b' = a' + Mj1 * q' := by omega
          rw [hb_eq, Nat.add_mul_mod_self_left]
        by_cases huv_le : u ≤ v
        · exact hdvd_uv u v huv_le huv
        · exact (hdvd_uv v u (by omega) huv.symm).symm
  have hk_inv := hinv k hk_le
  have hM_dvd : M ∣ 2 ^ (a + K₀ - k) * 3 ^ b := by
    dsimp only [M]
    have hsplit : a + K₀ - k = a + (K₀ - k) := by omega
    refine ⟨2 ^ (K₀ - k), ?_⟩
    rw [hsplit, Nat.pow_add]
    ac_rfl
  rw [← Nat.mod_mod_of_dvd (iterTPert P k n) hM_dvd, hk_inv, Nat.mod_mod_of_dvd (iterT k n) hM_dvd]

/-- **Master `No-Go #17b` Theorem (`44F` Thm F2.1 — REPAIRED)**:
    For every `a, b, K₀ ≥ 1`, letting `M := 2^a * 3^b` and `P := 2^{a + K₀} * 3^b`:
    (1) `TPert P n = T n` on `[1, P - 2]`;
    (2) `TPert P n = T n` on all `n % 4 = 1`, hence on every upward-tree node at depth `≥ 1`
        (for any root `m ≥ 2, 3 ∤ m`);
    (3) `(TPert P)^k(n) % M = T^k(n) % M` for all `n ≥ 1` and `1 ≤ k ≤ K₀` (Repair (ii));
    (4) `P - 1` generates a strictly increasing unbounded divergent `TPert P`-orbit. -/
theorem nogo17b_perturbation_barrier_repaired {a b K₀ : Nat}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hK₀ : 1 ≤ K₀) :
    let M := 2 ^ a * 3 ^ b
    let P := 2 ^ (a + K₀) * 3 ^ b
    (∀ n : Nat, 1 ≤ n → n ≤ P - 2 → TPert P n = T n) ∧
    (∀ n : Nat, n % 4 = 1 → TPert P n = T n) ∧
    (∀ m : Nat, 2 ≤ m → m % 3 ≠ 0 →
      TPert P (eUpChild0 m) = T (eUpChild0 m) ∧ TPert P (eUpChild1 m) = T (eUpChild1 m)) ∧
    (∀ n k : Nat, 1 ≤ n → 1 ≤ k → k ≤ K₀ → iterTPert P k n % M = iterT k n % M) ∧
    (∀ k : Nat, iterTPert P k (P - 1) < iterTPert P (k + 1) (P - 1) ∧
      3 ^ k * (P - 1) ≤ 2 ^ k * iterTPert P k (P - 1)) ∧
    (¬ ∃ B : Nat, ∀ k : Nat, iterTPert P k (P - 1) ≤ B) := by
  intro M P
  have hP2 : 2 ∣ P := by
    dsimp only [P]
    have hsplit : a + K₀ = (a + K₀ - 1) + 1 := by omega
    refine ⟨2 ^ (a + K₀ - 1) * 3 ^ b, ?_⟩
    (conv => lhs; rw [hsplit, Nat.pow_succ]); ac_rfl
  have hP4 : 4 ∣ P := by
    dsimp only [P]
    have hsplit : a + K₀ = (a + K₀ - 2) + 2 := by omega
    refine ⟨2 ^ (a + K₀ - 2) * 3 ^ b, ?_⟩
    (conv => lhs; rw [hsplit, Nat.pow_add, (by decide : 2 ^ 2 = 4)]); ac_rfl
  have hP_ge12 : 12 ≤ P := by
    dsimp only [P]
    have h2 : 4 ≤ 2 ^ (a + K₀) :=
      Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
    have h3 : 3 ≤ 3 ^ b :=
      Nat.le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hb)
    exact Nat.mul_le_mul h2 h3
  have hP4_le : 4 ≤ P := by omega
  refine ⟨fun n _ hn => nogo17b_agree_finite_horizon (by omega),
    fun n hn => nogo17b_agree_mod4_eq1 hP4 hP4_le hn,
    fun m hm hm3 => nogo17b_agree_upward_children hP4 hP4_le hm hm3,
    nogo17b_repair_ii_horizon ha hb hK₀,
    fun k => ⟨(nogo17b_divergent_orbit_from_P_sub_1 hP2 hP4_le k).2.1,
              (nogo17b_divergent_orbit_from_P_sub_1 hP2 hP4_le k).2.2.1⟩,
    nogo17b_unbounded_from_P_sub_1 hP2 hP4_le⟩

end CollatzResearch
