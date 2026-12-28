import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Log
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Qify

/-!
# Basic Definitions for the Plunge-Injection and Ballot-Closure Framework

Formalizes Section 1 and Section 2 (Definition 2.1, parity words, affine carry sum,
dyadic shells, normalized densities, mod-3 fiber cap `M_crt`, and exact slope-cone
word sets `V_odd`) for all odd integers `d` with `3 ∤ d` (including `d = 1` and `d = -1`).
-/

namespace Paper2Formalization

open scoped Classical

/-- Accelerated `3x + d` map on `ℤ` for odd `d` with `3 ∤ d`. -/
def T_d (d x : ℤ) : ℤ :=
  if x % 2 = 0 then x / 2 else (3 * x + d) / 2

/-- The accelerated Collatz (`3x + 1`) map `T_+`. -/
abbrev T_plus (x : ℤ) : ℤ := T_d 1 x

/-- The accelerated `3x - 1` map `T_-`. -/
abbrev T_minus (x : ℤ) : ℤ := T_d (-1) x

/-- `t`-fold iteration of `T_d`. -/
abbrev T_d_iter (d : ℤ) (t : ℕ) (x : ℤ) : ℤ := (T_d d)^[t] x

theorem two_mul_T_d_even (d x : ℤ) (hx : x % 2 = 0) :
    2 * T_d d x = x := by
  simp only [T_d, hx, ↓reduceIte]
  omega

theorem two_mul_T_d_odd (d x : ℤ) (hd : d % 2 = 1) (hx : x % 2 = 1) :
    2 * T_d d x = 3 * x + d := by
  have hne : x % 2 ≠ 0 := by omega
  simp only [T_d, hne, ↓reduceIte]
  omega

theorem T_d_iter_zero (d x : ℤ) : T_d_iter d 0 x = x := rfl

theorem T_d_iter_succ (d : ℤ) (t : ℕ) (x : ℤ) :
    T_d_iter d (t + 1) x = T_d d (T_d_iter d t x) :=
  Function.iterate_succ_apply' (T_d d) t x

theorem T_d_iter_succ_left (d : ℤ) (t : ℕ) (x : ℤ) :
    T_d_iter d (t + 1) x = T_d_iter d t (T_d d x) :=
  Function.iterate_succ_apply (T_d d) t x

theorem T_d_iter_add (d : ℤ) (m n : ℕ) (x : ℤ) :
    T_d_iter d (m + n) x = T_d_iter d m (T_d_iter d n x) :=
  Function.iterate_add_apply (T_d d) m n x

/-- Length-`L` binary parity word `w_L(x)` of `x` under `T_d`. -/
def parityWord (d : ℤ) : ℕ → ℤ → List Bool
  | 0, _ => []
  | L + 1, x => decide (x % 2 = 1) :: parityWord d L (T_d d x)

@[simp]
theorem parityWord_zero (d : ℤ) (x : ℤ) : parityWord d 0 x = [] := rfl

theorem parityWord_length (d : ℤ) (L : ℕ) (x : ℤ) :
    (parityWord d L x).length = L := by
  induction L generalizing x with
  | zero => rfl
  | succ L ih => simp [parityWord, ih]

theorem parityWord_take (d : ℤ) (L t : ℕ) (x : ℤ) (ht : t ≤ L) :
    (parityWord d L x).take t = parityWord d t x := by
  induction L generalizing t x with
  | zero =>
    have : t = 0 := by omega
    subst this; rfl
  | succ L ih =>
    cases t with
    | zero => rfl
    | succ t =>
      simp only [parityWord, List.take_succ_cons]
      rw [ih t (T_d d x) (by omega)]

theorem parityWord_snoc (d : ℤ) (t : ℕ) (x : ℤ) :
    parityWord d (t + 1) x = parityWord d t x ++ [decide (T_d_iter d t x % 2 = 1)] := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [parityWord, ih (T_d d x), ← T_d_iter_succ_left]
    rfl

/-- Number of `1`-bits (odd steps) `S_L(w)` in a binary word `w`. -/
def oddCount : List Bool → ℕ
  | [] => 0
  | false :: ws => oddCount ws
  | true :: ws => oddCount ws + 1

@[simp] theorem oddCount_nil : oddCount [] = 0 := rfl
@[simp] theorem oddCount_cons_false (ws : List Bool) : oddCount (false :: ws) = oddCount ws := rfl
@[simp] theorem oddCount_cons_true (ws : List Bool) : oddCount (true :: ws) = oddCount ws + 1 := rfl

theorem oddCount_append (u v : List Bool) :
    oddCount (u ++ v) = oddCount u + oddCount v := by
  induction u with
  | nil => simp
  | cons b u ih =>
    cases b
    · simp [oddCount, ih]
    · simp [oddCount, ih]; omega

theorem oddCount_le_length (w : List Bool) : oddCount w ≤ w.length := by
  induction w with
  | nil => simp
  | cons b ws ih =>
    cases b
    · simp [oddCount]; omega
    · simp [oddCount]; omega

/-- Affine carry sum `C(w) = ∑_{j < L, w_j = 1} 3^{S_L(w) - S_j(w) - 1} 2^j`. -/
def carrySum : List Bool → ℕ
  | [] => 0
  | false :: ws => 2 * carrySum ws
  | true :: ws => 3 ^ oddCount ws + 2 * carrySum ws

@[simp] theorem carrySum_nil : carrySum [] = 0 := rfl
@[simp] theorem carrySum_cons_false (ws : List Bool) :
    carrySum (false :: ws) = 2 * carrySum ws := rfl
@[simp] theorem carrySum_cons_true (ws : List Bool) :
    carrySum (true :: ws) = 3 ^ oddCount ws + 2 * carrySum ws := rfl

theorem carrySum_append (u v : List Bool) :
    carrySum (u ++ v) = 3 ^ oddCount v * carrySum u + 2 ^ u.length * carrySum v := by
  induction u with
  | nil => simp
  | cons b u ih =>
    cases b
    · simp only [List.cons_append, carrySum_cons_false, List.length_cons, ih]
      ring
    · simp only [List.cons_append, carrySum_cons_true, oddCount_append, List.length_cons, ih]
      rw [pow_add]
      ring

theorem carrySum_snoc_false (w : List Bool) :
    carrySum (w ++ [false]) = carrySum w := by
  simp [carrySum_append]

theorem carrySum_snoc_true (w : List Bool) :
    carrySum (w ++ [true]) = 3 * carrySum w + 2 ^ w.length := by
  simp [carrySum_append]

/-- Definition 2.1: A `T_d`-admissible invariant subset `S ⊆ ℤ_{≥ A_1}`. -/
structure AdmissibleSet (d : ℤ) (A₁ : ℕ) (S : Set ℤ) : Prop where
  A₁_pos : 1 ≤ A₁
  lower_bound : ∀ x ∈ S, (A₁ : ℤ) ≤ x
  mapsTo : Set.MapsTo (T_d d) S S
  injOn : Set.InjOn (T_d d) S
  not_div_three : ∀ x ∈ S, ¬ ((3 : ℤ) ∣ x)

/-- Lower endpoint `A_k = 2^{k-1} A_1` of the `k`-th dyadic shell (for `k ≥ 1`). -/
def shellLo (A₁ k : ℕ) : ℕ := 2 ^ (k - 1) * A₁

theorem shellLo_one (A₁ : ℕ) : shellLo A₁ 1 = A₁ := by
  simp [shellLo]

theorem shellLo_succ (A₁ k : ℕ) (hk : 1 ≤ k) :
    shellLo A₁ (k + 1) = 2 * shellLo A₁ k := by
  simp only [shellLo, Nat.add_sub_cancel]
  have h1 : k = (k - 1) + 1 := by omega
  conv_lhs => rw [h1, pow_succ']
  ring

theorem shellLo_pos (A₁ k : ℕ) (hA : 1 ≤ A₁) : 1 ≤ shellLo A₁ k := by
  unfold shellLo
  exact Nat.mul_pos (Nat.two_pow_pos _) hA

theorem shellLo_sub_shift (A₁ k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k - 1) :
    shellLo A₁ k = 2 ^ s * shellLo A₁ (k - s) := by
  simp only [shellLo]
  have h1 : k - 1 = s + (k - s - 1) := by omega
  rw [h1, pow_add, mul_assoc]

/-- The `k`-th dyadic shell `I_k = [A_k, 2 A_k - 1] ∩ ℤ` (with `I_0 = ∅`). -/
def shellI (A₁ : ℕ) : ℕ → Finset ℤ
  | 0 => ∅
  | k + 1 => Finset.Icc (shellLo A₁ (k + 1) : ℤ) (2 * (shellLo A₁ (k + 1) : ℤ) - 1)

@[simp] theorem shellI_zero (A₁ : ℕ) : shellI A₁ 0 = ∅ := rfl

theorem mem_shellI_succ {A₁ k : ℕ} {x : ℤ} :
    x ∈ shellI A₁ (k + 1) ↔
      (shellLo A₁ (k + 1) : ℤ) ≤ x ∧ x ≤ 2 * (shellLo A₁ (k + 1) : ℤ) - 1 := by
  simp [shellI]

theorem mem_shellI_iff {A₁ k : ℕ} (hk : 1 ≤ k) {x : ℤ} :
    x ∈ shellI A₁ k ↔ (shellLo A₁ k : ℤ) ≤ x ∧ x ≤ 2 * (shellLo A₁ k : ℤ) - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact mem_shellI_succ

/-- Shell bit-length `m_k = ⌊log_2 A_k⌋`. -/
def shellBit (A₁ k : ℕ) : ℕ := Nat.log 2 (shellLo A₁ k)

theorem pow_two_shellBit_le (A₁ k : ℕ) (hA : 1 ≤ A₁) :
    2 ^ shellBit A₁ k ≤ shellLo A₁ k :=
  Nat.pow_log_le_self 2 (by have := shellLo_pos A₁ k hA; omega)

theorem shellLo_lt_pow_two_shellBit_succ (A₁ k : ℕ) :
    shellLo A₁ k < 2 ^ (shellBit A₁ k + 1) :=
  Nat.lt_pow_succ_log_self (by decide : 1 < 2) _

theorem shellBit_eq_add (A₁ k : ℕ) (hA : 1 ≤ A₁) (_hk : 1 ≤ k) :
    shellBit A₁ k = shellBit A₁ 1 + (k - 1) := by
  unfold shellBit shellLo
  simp only [Nat.sub_self, pow_zero, one_mul]
  rw [mul_comm]
  induction (k - 1) with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, Nat.log_mul_base (by decide : 1 < 2) (by positivity)]
    omega

/-- Elements of `S` in shell `I_k`, together with even/odd subsets and cardinalities. -/
noncomputable def shellElems (A₁ k : ℕ) (S : Set ℤ) : Finset ℤ :=
  (shellI A₁ k).filter (· ∈ S)

noncomputable def shellEven (A₁ k : ℕ) (S : Set ℤ) : Finset ℤ :=
  (shellElems A₁ k S).filter (fun x => x % 2 = 0)

noncomputable def shellOdd (A₁ k : ℕ) (S : Set ℤ) : Finset ℤ :=
  (shellElems A₁ k S).filter (fun x => x % 2 = 1)

noncomputable def e_tot (A₁ k : ℕ) (S : Set ℤ) : ℕ := (shellElems A₁ k S).card
noncomputable def e_even (A₁ k : ℕ) (S : Set ℤ) : ℕ := (shellEven A₁ k S).card
noncomputable def e_odd (A₁ k : ℕ) (S : Set ℤ) : ℕ := (shellOdd A₁ k S).card

@[simp] theorem e_tot_zero (A₁ : ℕ) (S : Set ℤ) : e_tot A₁ 0 S = 0 := by
  simp [e_tot, shellElems]

@[simp] theorem e_even_zero (A₁ : ℕ) (S : Set ℤ) : e_even A₁ 0 S = 0 := by
  simp [e_even, shellEven, shellElems]

@[simp] theorem e_odd_zero (A₁ : ℕ) (S : Set ℤ) : e_odd A₁ 0 S = 0 := by
  simp [e_odd, shellOdd, shellElems]

theorem e_tot_eq_even_add_odd (A₁ k : ℕ) (S : Set ℤ) :
    e_tot A₁ k S = e_even A₁ k S + e_odd A₁ k S := by
  unfold e_tot e_even e_odd shellEven shellOdd
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      have hmod : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · left; exact ⟨hx, h0⟩
      · right; exact ⟨hx, h1⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  · rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega

/-- Normalized shell densities `q_k, q_k^odd, q_k^even` (with `q_0 = 0`). -/
noncomputable def q_tot (A₁ k : ℕ) (S : Set ℤ) : ℝ :=
  if k = 0 then 0 else (e_tot A₁ k S : ℝ) / (2 * (shellLo A₁ k : ℝ))

noncomputable def q_even (A₁ k : ℕ) (S : Set ℤ) : ℝ :=
  if k = 0 then 0 else (e_even A₁ k S : ℝ) / (2 * (shellLo A₁ k : ℝ))

noncomputable def q_odd (A₁ k : ℕ) (S : Set ℤ) : ℝ :=
  if k = 0 then 0 else (e_odd A₁ k S : ℝ) / (2 * (shellLo A₁ k : ℝ))

@[simp] theorem q_tot_zero (A₁ : ℕ) (S : Set ℤ) : q_tot A₁ 0 S = 0 := by simp [q_tot]
@[simp] theorem q_even_zero (A₁ : ℕ) (S : Set ℤ) : q_even A₁ 0 S = 0 := by simp [q_even]
@[simp] theorem q_odd_zero (A₁ : ℕ) (S : Set ℤ) : q_odd A₁ 0 S = 0 := by simp [q_odd]

theorem q_tot_eq_even_add_odd (A₁ k : ℕ) (S : Set ℤ) :
    q_tot A₁ k S = q_even A₁ k S + q_odd A₁ k S := by
  unfold q_tot q_even q_odd
  split_ifs
  · simp
  · rw [e_tot_eq_even_add_odd, Nat.cast_add, add_div]

theorem q_tot_nonneg (A₁ k : ℕ) (S : Set ℤ) : 0 ≤ q_tot A₁ k S := by
  unfold q_tot
  split_ifs
  · exact le_rfl
  · positivity

theorem q_odd_nonneg (A₁ k : ℕ) (S : Set ℤ) : 0 ≤ q_odd A₁ k S := by
  unfold q_odd
  split_ifs
  · exact le_rfl
  · positivity

/-- Mod-3 CRT fiber cap `M_crt(A_k, L) = m - ⌊m/3⌋` where `m = ⌈A_k / 2^L⌉`. -/
def M_crt (A_k L : ℕ) : ℕ :=
  let m := (A_k + 2 ^ L - 1) / 2 ^ L
  m - m / 3

/-- Exact set of all binary words of length `L`. -/
def allWords : ℕ → Finset (List Bool)
  | 0 => {[]}
  | L + 1 => (allWords L).image (false :: ·) ∪ (allWords L).image (true :: ·)

theorem mem_allWords_iff (L : ℕ) (w : List Bool) :
    w ∈ allWords L ↔ w.length = L := by
  induction L generalizing w with
  | zero =>
    simp [allWords]
  | succ L ih =>
    simp only [allWords, Finset.mem_union, Finset.mem_image, ih]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> simp [hu]
    · intro hlen
      cases w with
      | nil => simp at hlen
      | cons b ws =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        cases b
        · left; exact ⟨ws, hlen, rfl⟩
        · right; exact ⟨ws, hlen, rfl⟩

theorem card_allWords (L : ℕ) : (allWords L).card = 2 ^ L := by
  induction L with
  | zero => simp [allWords]
  | succ L ih =>
    unfold allWords
    rw [Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ (fun _ _ h => List.cons.inj h |>.2),
          Finset.card_image_of_injective _ (fun _ _ h => List.cons.inj h |>.2),
          ih, pow_succ']
      ring
    · rw [Finset.disjoint_left]
      intro w h1 h2
      simp only [Finset.mem_image] at h1 h2
      rcases h1 with ⟨u, _, rfl⟩
      rcases h2 with ⟨v, _, hEq⟩
      cases hEq

/-- Slope-cone condition for `V_odd(L, A_low, B, d)` (eqs. (2.5)–(2.7)). -/
def inSlopeCone (L A_low B : ℕ) (d : ℤ) (w : List Bool) : Prop :=
  w.length = L ∧ w.head? = some true ∧
    ∀ t, 1 ≤ t → t ≤ L →
      if 1 ≤ d then
        (3 * (B : ℤ)) * (3 : ℤ) ^ oddCount (w.take t) ≥
          (3 * (A_low : ℤ) - d * (L : ℤ)) * (2 : ℤ) ^ t
      else
        (B : ℤ) * (3 : ℤ) ^ oddCount (w.take t) ≥
          (A_low : ℤ) * (2 : ℤ) ^ t

/-- Finite set `V_odd(L, A_low, B, d)` of admissible odd-start slope-cone words. -/
noncomputable def V_odd (L A_low B : ℕ) (d : ℤ) : Finset (List Bool) :=
  (allWords L).filter (inSlopeCone L A_low B d)

theorem mem_V_odd_iff {L A_low B : ℕ} {d : ℤ} {w : List Bool} :
    w ∈ V_odd L A_low B d ↔ inSlopeCone L A_low B d w := by
  simp only [V_odd, Finset.mem_filter, mem_allWords_iff]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- Every `d = -1` slope-cone word also lies in the `d = 1` slope-cone set. -/
theorem V_odd_neg_one_subset_pos_one (L A_low B : ℕ) :
    V_odd L A_low B (-1) ⊆ V_odd L A_low B 1 := by
  intro w hw
  rw [mem_V_odd_iff] at hw ⊢
  rcases hw with ⟨hlen, hhead, hcone⟩
  refine ⟨hlen, hhead, fun t ht1 htL => ?_⟩
  have hneg := hcone t ht1 htL
  simp only [show ¬ ((1 : ℤ) ≤ -1) by omega, ↓reduceIte] at hneg
  simp only [le_refl, ↓reduceIte, one_mul]
  have h2pos : (0 : ℤ) ≤ (2 : ℤ) ^ t := by positivity
  nlinarith

end Paper2Formalization
