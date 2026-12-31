import CollatzResearch.Stage19ChristoffelExtremal
import CollatzResearch.Stage20KnightReversal
import CollatzResearch.Stage21HighEntropyFamilies
import CollatzResearch.Half1Reduction

/-!
# Stage 23: `G1 v2` Full-Entropy Counting Density (`Stage23GenericDensity.lean`, Module #110)

Pure-`Init` Lean `v4.14.0` formalization (strictly standard Lean kernel foundations:
`propext`, `Classical.choice`, `Quot.sound` only).

**Epistemic Lock (`E-G1-1`, `G4-E1`)**:
- The Collatz conjecture and Half II (no nontrivial positive-integer cycles) remain unproven.
- `G1 v2` is a **fixed-`(N, r)` counting density `1 - o(1)` theorem**:
  `(#hits)^2 ≤ (r + 1) * binCoeff N r`, i.e., exact survivor fraction `≥ 1 - sqrt((r + 1) / C(N, r))`
  (asymptotically `1 - D^{-0.4749 + o(1)}`).
- **NEVER** interpret this as pointwise `= 0` or shrinking pointwise `R`.
- Moreover, `G1_v2_tminus_control_density` proves the exact same bound holds for `3n - 1`
  (`Dm = 3^r - 2^N`), confirming `G1 v2` does not distinguish `3n + 1` from `3n - 1`.

Contents:
1. Core `(d)` helpers & anchors:
   - `wordC_inj_fixed_weight`, `wordC_non_fixed_weight_L5_collision`,
     `wordC_add_pow2_le_pow3`, `D_coprime_two_and_three`, `D_minus_coprime_two_and_three`.
2. Bilinear split & pure-`Nat` Cauchy–Schwarz (`(d)` internal lemmas):
   - `splitFiberBound`, `split_fiber_card_le_min`, `vandermonde_binCoeff`, `sum_min_choose_sq_le`.
3. Headline Theorem 1 (`(b)` → `MainResults #73`):
   - `G1_v2_conditional_density`, `G1_v2_half_bound_17_to_681`, `G1_v2_unconditional_17_to_681`.
4. Headline Theorem 2 (`(c)` → `MainResults #74`):
   - `G1_v2_rhin_all_N_ge_17` under `Log23IrrationalityMeasure 14 458`.
5. Honest `3n - 1` control anchor (`(d)`):
   - `G1_v2_tminus_control_density`.
-/

namespace CollatzResearch

/-! ## Section 0: Local Pure-`Init` Infrastructure (`(d)`) -/

private theorem allBoolLists_length_s23 (k : Nat) : (allBoolLists k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [allBoolLists, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

private theorem allBoolLists_mem_iff_s23 (k : Nat) (l : List Bool) :
    l ∈ allBoolLists k ↔ l.length = k := by
  induction k generalizing l with
  | zero => simp [allBoolLists]
  | succ k ih =>
    simp only [allBoolLists, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨xs, hxs, rfl⟩ | ⟨xs, hxs, rfl⟩) <;>
        (simp only [List.length_cons]; rw [(ih xs).mp hxs])
    · intro hl
      cases l with
      | nil => simp at hl
      | cons b bs =>
        have hbs : bs ∈ allBoolLists k := (ih bs).mpr (by simp at hl; exact hl)
        cases b
        · exact Or.inl ⟨bs, hbs, rfl⟩
        · exact Or.inr ⟨bs, hbs, rfl⟩

private theorem allBoolLists_nodup_s23 (k : Nat) : (allBoolLists k).Nodup := by
  induction k with
  | zero => simp [allBoolLists, List.Nodup]
  | succ k ih =>
    simp only [allBoolLists]
    have hmap_nd : ∀ (b : Bool) (xs : List (List Bool)), xs.Nodup → (xs.map (b :: ·)).Nodup := by
      intro b xs hnd
      induction xs with
      | nil => simp
      | cons x xs ihx =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ihx hnd.2⟩
        rcases List.mem_map.mp hm with ⟨y, hy, heq⟩
        injection heq with _ hyx
        exact hnd.1 (hyx ▸ hy)
    have hdisj : ∀ a ∈ (allBoolLists k).map (false :: ·), a ∉ (allBoolLists k).map (true :: ·) := by
      intro a h1 h2
      rcases List.mem_map.mp h1 with ⟨x, _, rfl⟩
      rcases List.mem_map.mp h2 with ⟨y, _, heq⟩
      simp at heq
    have aux_app : ∀ (l1 l2 : List (List Bool)),
        l1.Nodup → l2.Nodup → (∀ a ∈ l1, a ∉ l2) → (l1 ++ l2).Nodup := by
      intro l1 l2 h1 h2 hd
      induction l1 with
      | nil => simpa using h2
      | cons x xs ihx =>
        rw [List.nodup_cons] at h1
        simp only [List.cons_append, List.nodup_cons, List.mem_append]
        refine ⟨fun hm => ?_, ihx h1.2 (fun a ha => hd a (List.mem_cons_of_mem _ ha))⟩
        rcases hm with hxs | hl2
        · exact h1.1 hxs
        · exact hd x (List.mem_cons_self _ _) hl2
    exact aux_app _ _ (hmap_nd false _ ih) (hmap_nd true _ ih) hdisj

private theorem binCoeff_zero_s23 (n : Nat) : binCoeff n 0 = 1 := by
  cases n <;> rfl

private theorem binCoeff_of_lt_s23 (n k : Nat) (h : n < k) : binCoeff n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ _ => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' => simp only [binCoeff, ih k' (by omega), ih (k' + 1) (by omega)]

private theorem list_filter_map_len_s23 {α β : Type _} (xs : List α) (g : α → β) (p : β → Bool) :
    ((xs.map g).filter p).length = (xs.filter (fun x => p (g x))).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.filter_cons]
    cases p (g x) <;> simp [ih]

private theorem ones_filter_allBoolLists_length_s23 (N r : Nat) :
    ((allBoolLists N).filter (fun d => decide (ones d = r))).length = binCoeff N r := by
  induction N generalizing r with
  | zero =>
    cases r with
    | zero => rfl
    | succ r' =>
      simp [allBoolLists, ones, binCoeff]
  | succ N ih =>
    cases r with
    | zero =>
      simp only [allBoolLists, List.filter_append, List.length_append,
        list_filter_map_len_s23, binCoeff_zero_s23]
      have hF : ((allBoolLists N).filter fun d => decide (ones (false :: d) = 0)).length =
          ((allBoolLists N).filter fun d => decide (ones d = 0)).length := rfl
      have hT : ((allBoolLists N).filter fun d => decide (ones (true :: d) = 0)).length = 0 := by
        rw [List.length_eq_zero]
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro d hd
        simp only [List.mem_filter, ones, decide_eq_true_eq] at hd
        omega
      rw [hF, hT, ih 0, binCoeff_zero_s23]
    | succ r' =>
      simp only [allBoolLists, List.filter_append, List.length_append,
        list_filter_map_len_s23, binCoeff]
      have hF : ((allBoolLists N).filter fun d => decide (ones (false :: d) = r' + 1)).length =
          ((allBoolLists N).filter fun d => decide (ones d = r' + 1)).length := rfl
      have hT : ((allBoolLists N).filter fun d => decide (ones (true :: d) = r' + 1)).length =
          ((allBoolLists N).filter fun d => decide (ones d = r')).length := by
        congr 1; apply List.filter_congr; intro d _
        simp only [ones, decide_eq_decide]; omega
      rw [hF, hT, ih (r' + 1), ih r', Nat.add_comm]

private theorem nodup_map_of_inj_on_s23 {α β : Type _} (f : α → β) (l : List α)
    (hnd : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hnd.2 (fun x hx y hy =>
      hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    rcases List.mem_map.mp hm with ⟨y, hy, heq⟩
    have hay : y = a := hinj y (List.mem_cons_of_mem _ hy) a (List.mem_cons_self _ _) heq
    exact hnd.1 (hay ▸ hy)

private theorem list_sum_append_s23 (l1 l2 : List Nat) : (l1 ++ l2).sum = l1.sum + l2.sum := by
  induction l1 with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

private theorem list_sum_singleton_s23 (x : Nat) : [x].sum = x := by simp

private theorem list_sum_range_succ_zero_s23 (m : Nat) (f : Nat → Nat) :
    ((List.range (m + 1)).map f).sum = f 0 + ((List.range m).map fun k => f (k + 1)).sum := by
  induction m with
  | zero => rw [show List.range 1 = [0] from rfl]; simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, list_sum_append_s23,
      list_sum_singleton_s23, ih]
    conv => rhs; rw [List.range_succ, List.map_append, List.map_singleton, list_sum_append_s23,
      list_sum_singleton_s23]
    omega

private theorem list_sum_add_s23 (m : Nat) (f g : Nat → Nat) :
    ((List.range m).map fun k => f k + g k).sum =
      ((List.range m).map f).sum + ((List.range m).map g).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.range_succ, List.map_append, List.map_singleton, list_sum_append_s23,
      list_sum_singleton_s23, ih]
    omega

private theorem list_sum_le_sum_s23 (m : Nat) (f g : Nat → Nat)
    (hfg : ∀ k < m, f k ≤ g k) :
    ((List.range m).map f).sum ≤ ((List.range m).map g).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.range_succ, List.map_append, List.map_singleton, list_sum_append_s23,
      list_sum_singleton_s23]
    have h1 := ih (fun k hk => hfg k (Nat.lt_succ_of_lt hk))
    have h2 := hfg m (Nat.lt_succ_self m)
    omega

private theorem flatMap_length_eq_sum_s23 {α β : Type _} (xs : List α) (f : α → List β) :
    (xs.flatMap f).length = (xs.map fun x => (f x).length).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]

private theorem pow3_odd_s23 (r : Nat) : 3 ^ r % 2 = 1 := by
  induction r with
  | zero => decide
  | succ r ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

private theorem pow2_mod3_ne_zero_s23 (N : Nat) : 2 ^ N % 3 ≠ 0 := by
  have h : 2 ^ N % 3 = 1 ∨ 2 ^ N % 3 = 2 := by
    induction N with
    | zero => left; decide
    | succ N ih =>
      rw [Nat.pow_succ, Nat.mul_mod]
      rcases ih with h1 | h2
      · right; simp [h1]
      · left; simp [h2]
  rcases h with h1 | h2 <;> omega

private theorem gcd_bezout_s23 :
    ∀ b a : Nat, ∃ x y : Int, (a : Int) * x + (b : Int) * y = (Nat.gcd a b : Int)
  | 0, a => ⟨1, 0, by simp [Nat.gcd_zero_right]⟩
  | b + 1, a => by
    have hlt : a % (b + 1) < b + 1 := Nat.mod_lt a (Nat.succ_pos b)
    obtain ⟨x', y', hxy⟩ := gcd_bezout_s23 (a % (b + 1)) (b + 1)
    have hgcd : Nat.gcd a (b + 1) = Nat.gcd (b + 1) (a % (b + 1)) :=
      (Nat.gcd_comm a (b + 1)).trans ((Nat.gcd_rec (b + 1) a).trans (Nat.gcd_comm _ _))
    refine ⟨y', x' - ((a / (b + 1) : Nat) : Int) * y', ?_⟩
    have hdiv := Nat.div_add_mod a (b + 1)
    rw [hgcd, ← hxy]
    have h1 : (a : Int) * y' + ((b + 1 : Nat) : Int) * (x' - ((a / (b + 1) : Nat) : Int) * y') =
        ((b + 1 : Nat) : Int) * x' +
          ((a : Int) - ((b + 1 : Nat) : Int) * ((a / (b + 1) : Nat) : Int)) * y' := by
      rw [Int.mul_sub, Int.sub_mul, Int.mul_comm (a : Int) y',
          Int.mul_comm ((b + 1 : Nat) : Int) x', Int.mul_assoc]
      omega
    rw [h1]
    have hrem : (a : Int) - ((b + 1 : Nat) : Int) * ((a / (b + 1) : Nat) : Int) =
        ((a % (b + 1) : Nat) : Int) := by omega
    rw [hrem]
termination_by b _ => b

private theorem nat_dvd_of_int_dvd_s23 {a c : Nat} (h : (a : Int) ∣ (c : Int)) : a ∣ c := by
  rcases h with ⟨k, hk⟩
  by_cases ha : a = 0
  · subst ha
    simp only [Int.natCast_zero, Int.zero_mul] at hk
    have hc : c = 0 := by omega
    subst hc; exact ⟨0, rfl⟩
  · have hk_nonneg : 0 ≤ k := by
      by_cases hk0 : 0 ≤ k
      · exact hk0
      · have hk_neg : k < 0 := by omega
        have ha_pos : (0 : Int) < (a : Int) := by omega
        have hmul_neg : (a : Int) * k < 0 := Int.mul_neg_of_pos_of_neg ha_pos hk_neg
        omega
    refine ⟨k.natAbs, ?_⟩
    have h1 : ((a * k.natAbs : Nat) : Int) = (c : Int) := by
      rw [Int.natCast_mul, Int.natAbs_of_nonneg hk_nonneg, ← hk]
    omega

private theorem dvd_of_gcd_one_dvd_mul_left_s23 {a b c : Nat}
    (hcop : Nat.gcd a b = 1) (hdvd : a ∣ b * c) : a ∣ c := by
  obtain ⟨x, y, hxy⟩ := gcd_bezout_s23 b a
  rw [hcop] at hxy
  have hxy1 : (a : Int) * x + (b : Int) * y = 1 := by simpa using hxy
  rcases hdvd with ⟨k, hk⟩
  have hid : (c : Int) = (a : Int) * (x * (c : Int) + (k : Int) * y) := by
    have hbc : (b : Int) * (c : Int) = (a : Int) * (k : Int) := by
      have := congrArg (fun n : Nat => (n : Int)) hk
      simpa [Int.natCast_mul] using this
    calc (c : Int)
        = (1 : Int) * (c : Int) := (Int.one_mul _).symm
      _ = ((a : Int) * x + (b : Int) * y) * (c : Int) := by rw [← hxy1]
      _ = (a : Int) * (x * (c : Int)) + ((b : Int) * (c : Int)) * y := by
          rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc (b : Int) y (c : Int),
              Int.mul_comm y (c : Int), ← Int.mul_assoc (b : Int)]
      _ = (a : Int) * (x * (c : Int)) + (a : Int) * ((k : Int) * y) := by
          rw [hbc, Int.mul_assoc]
      _ = (a : Int) * (x * (c : Int) + (k : Int) * y) := by rw [Int.mul_add]
  exact nat_dvd_of_int_dvd_s23 ⟨x * (c : Int) + (k : Int) * y, hid⟩

private theorem gcd_mul_right_s23 {a b c : Nat}
    (hb : Nat.gcd a b = 1) (hc : Nat.gcd a c = 1) : Nat.gcd a (b * c) = 1 := by
  let d := Nat.gcd a (b * c)
  have hda : d ∣ a := Nat.gcd_dvd_left a (b * c)
  have hdbc : d ∣ b * c := Nat.gcd_dvd_right a (b * c)
  obtain ⟨x, y, hxy⟩ := gcd_bezout_s23 b a
  rw [hb] at hxy
  have hxy1 : (a : Int) * x + (b : Int) * y = 1 := by simpa using hxy
  rcases hda with ⟨ka, hka⟩
  rcases hdbc with ⟨kbc, hkbc⟩
  have hc_int : (c : Int) = (d : Int) * ((ka : Int) * x * (c : Int) + (kbc : Int) * y) := by
    have ha_int : (a : Int) = (d : Int) * (ka : Int) := by
      have := congrArg (fun n : Nat => (n : Int)) hka
      simpa [Int.natCast_mul] using this
    have hbc_int : (b : Int) * (c : Int) = (d : Int) * (kbc : Int) := by
      have := congrArg (fun n : Nat => (n : Int)) hkbc
      simpa [Int.natCast_mul] using this
    calc (c : Int)
        = (1 : Int) * (c : Int) := (Int.one_mul _).symm
      _ = ((a : Int) * x + (b : Int) * y) * (c : Int) := by rw [← hxy1]
      _ = (a : Int) * x * (c : Int) + ((b : Int) * (c : Int)) * y := by
          rw [Int.add_mul, Int.mul_assoc (b : Int) y (c : Int), Int.mul_comm y (c : Int),
              ← Int.mul_assoc (b : Int)]
      _ = (d : Int) * ((ka : Int) * x * (c : Int)) + (d : Int) * ((kbc : Int) * y) := by
          rw [ha_int, hbc_int, Int.mul_assoc (d : Int) (ka : Int) x,
              Int.mul_assoc (d : Int) ((ka : Int) * x) (c : Int),
              Int.mul_assoc (d : Int) (kbc : Int) y]
      _ = (d : Int) * ((ka : Int) * x * (c : Int) + (kbc : Int) * y) := by rw [Int.mul_add]
  have hdc : d ∣ c := nat_dvd_of_int_dvd_s23 ⟨(ka : Int) * x * (c : Int) + (kbc : Int) * y, hc_int⟩
  have hdg : d ∣ Nat.gcd a c := Nat.dvd_gcd ⟨ka, hka⟩ hdc
  rw [hc] at hdg
  have hpos : 0 < d := by
    by_cases hd0 : d = 0
    · rw [hd0] at hdg; rcases hdg with ⟨k, hk⟩; simp at hk
    · omega
  exact Nat.le_antisymm (Nat.le_of_dvd (by decide) hdg) hpos

private theorem gcd_pow_right_s23 {a b : Nat} (hb : Nat.gcd a b = 1) (n : Nat) :
    Nat.gcd a (b ^ n) = 1 := by
  induction n with
  | zero => simp [Nat.gcd_one_right]
  | succ n ih => rw [Nat.pow_succ]; exact gcd_mul_right_s23 ih hb

private theorem nat_div_le_div_right_s23 {a b c : Nat} (h : a ≤ b) : a / c ≤ b / c := by
  by_cases hc : c = 0
  · subst hc; simp
  · exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hc)).mpr
      (Nat.le_trans (by rw [Nat.mul_comm]; exact Nat.mul_div_le a c) h)

private theorem eq_of_mul_mod_eq_s23 {a D x y : Nat}
    (hcop : Nat.gcd D a = 1) (hx : x < D) (hy : y < D)
    (hmod : (a * x) % D = (a * y) % D) : x = y := by
  have aux : ∀ p q : Nat, p < D → q < D → q ≤ p → (a * p) % D = (a * q) % D → p = q := by
    intro p q hp hq hqp hmpq
    have hmul_le : a * q ≤ a * p := Nat.mul_le_mul_left a hqp
    have hdvd_mul : D ∣ a * p - a * q := by
      have hsub_mod : (a * p - a * q) % D = 0 := by
        have h1 := Nat.div_add_mod (a * p) D
        have h2 := Nat.div_add_mod (a * q) D
        have hq_div : a * q / D ≤ a * p / D := nat_div_le_div_right_s23 hmul_le
        have hdiff : a * p - a * q = D * (a * p / D - a * q / D) := by
          rw [Nat.mul_sub_left_distrib]; omega
        rw [hdiff, Nat.mul_mod_right]
      exact Nat.dvd_of_mod_eq_zero hsub_mod
    rw [← Nat.mul_sub_left_distrib] at hdvd_mul
    have hdvd : D ∣ p - q := dvd_of_gcd_one_dvd_mul_left_s23 hcop hdvd_mul
    rcases hdvd with ⟨k, hk⟩
    have h0 : p - q = 0 := by
      cases k with
      | zero => simpa using hk
      | succ k' =>
        have hle : D ≤ D * (k' + 1) := Nat.le_mul_of_pos_right D (Nat.succ_pos k')
        omega
    omega
  by_cases hxy : y ≤ x
  · exact aux x y hx hy hxy hmod
  · exact (aux y x hy hx (by omega) hmod.symm).symm

private def fastPowFuel_s23 : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | f + 1, a, n =>
    if n = 0 then 1
    else
      let half := fastPowFuel_s23 f a (n / 2)
      if n % 2 = 0 then half * half else a * half * half

private def fastPow_s23 (a n : Nat) : Nat := fastPowFuel_s23 12 a n

private theorem fastPowFuel_eq_s23 (fuel a n : Nat) (h : n < 2 ^ fuel) :
    fastPowFuel_s23 fuel a n = a ^ n := by
  induction fuel generalizing n with
  | zero =>
    have hn : n = 0 := by simp at h; omega
    subst hn; rfl
  | succ f ih =>
    simp only [fastPowFuel_s23]
    split
    · next h0 => subst h0; rfl
    · next h0 =>
      have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [Nat.pow_succ, Nat.mul_comm]
      have hn2 : n / 2 < 2 ^ f := by rw [hpow] at h; omega
      rw [ih (n / 2) hn2]
      split
      · have hn : n = n / 2 + n / 2 := by omega
        conv => rhs; rw [hn, Nat.pow_add]
      · have hn : n = n / 2 + n / 2 + 1 := by omega
        conv => rhs; rw [hn, Nat.pow_add, Nat.pow_add, Nat.pow_one]
        ac_rfl

private theorem fastPow_eq_s23 (a n : Nat) (hn : n < 4096) : fastPow_s23 a n = a ^ n :=
  fastPowFuel_eq_s23 12 a n (by simpa [show (2 ^ 12 : Nat) = 4096 by decide] using hn)

/-! ## Section 1: Core `(d)` Helpers & Anchors (`(d)`) -/

/-- **Core Lemma (`wordC_inj_fixed_weight`, Tier 1, `(d)`, `E-G1-4`)**:
    On fixed length `L` and fixed odd-step count `ones = s`, `wordC` is injective
    (proved by 2-adic parity peeling via `wordC_cons_false` / `wordC_cons_true`). -/
theorem wordC_inj_fixed_weight (L s : Nat) (u v : List Bool)
    (hu : u.length = L) (hv : v.length = L)
    (hou : ones u = s) (hov : ones v = s)
    (hW : wordC u = wordC v) : u = v := by
  induction L generalizing s u v with
  | zero =>
    cases u <;> cases v <;> simp at hu hv ⊢
  | succ L ih =>
    cases u with
    | nil => simp at hu
    | cons a u' =>
      cases v with
      | nil => simp at hv
      | cons b v' =>
        simp only [List.length_cons] at hu hv
        cases a <;> cases b
        · rw [wordC_cons_false, wordC_cons_false] at hW
          simp only [ones] at hou hov
          have hW' : wordC u' = wordC v' := by omega
          exact congrArg (false :: ·) (ih s u' v' (by omega) (by omega) hou hov hW')
        · rw [wordC_cons_false, wordC_cons_true] at hW
          have hodd := pow3_odd_s23 (ones v')
          omega
        · rw [wordC_cons_true, wordC_cons_false] at hW
          have hodd := pow3_odd_s23 (ones u')
          omega
        · rw [wordC_cons_true, wordC_cons_true] at hW
          simp only [ones] at hou hov
          have hou' : ones u' = s - 1 := by omega
          have hov' : ones v' = s - 1 := by omega
          rw [hou', hov'] at hW
          have hW' : wordC u' = wordC v' := by omega
          exact congrArg (true :: ·) (ih (s - 1) u' v' (by omega) (by omega) hou' hov' hW')

/-- **Anchor (`wordC_non_fixed_weight_L5_collision`, Tier 1, `(d)`)**:
    Without fixing `ones`, `wordC` is NOT injective at fixed length: at `L = 5`,
    `[true, false, false, false, true]` (`ones = 2`) and `[true, true, true, false, false]`
    (`ones = 3`) both satisfy `wordC = 19`. -/
theorem wordC_non_fixed_weight_L5_collision :
    [true, false, false, false, true].length = 5 ∧
    [true, true, true, false, false].length = 5 ∧
    ones [true, false, false, false, true] = 2 ∧
    ones [true, true, true, false, false] = 3 ∧
    wordC [true, false, false, false, true] = 19 ∧
    wordC [true, true, true, false, false] = 19 := by
  decide

/-- **Core Lemma (`wordC_add_pow2_le_pow3`, Tier 1, `(d)`, `E-G1-4`)**:
    Every binary word `w` satisfies `wordC w + 2 ^ w.length ≤ 3 ^ w.length`. -/
theorem wordC_add_pow2_le_pow3 (w : List Bool) :
    wordC w + 2 ^ w.length ≤ 3 ^ w.length := by
  induction w with
  | nil => decide
  | cons b rest ih =>
    cases b
    · rw [wordC_cons_false, List.length_cons, Nat.pow_succ, Nat.pow_succ, Nat.mul_comm _ 2,
        Nat.mul_comm _ 3]
      omega
    · rw [wordC_cons_true, List.length_cons, Nat.pow_succ, Nat.pow_succ, Nat.mul_comm _ 2,
        Nat.mul_comm _ 3]
      have h3 : 3 ^ ones rest ≤ 3 ^ rest.length :=
        Nat.pow_le_pow_right (by decide : 0 < 3) (ones_le_length rest)
      omega

/-- **Core Lemma (`D_coprime_two_and_three`, Tier 1, `(d)`, `E-G1-4`)**:
    Wrapper of `coprime_pow2_sub_pow3_six`: `2^N - 3^r` is coprime to `2` and `3`. -/
theorem D_coprime_two_and_three (N r : Nat) (hr : 1 ≤ r) (hN : 2 ≤ N)
    (h3lt2 : 3 ^ r < 2 ^ N) :
    Nat.gcd (2 ^ N - 3 ^ r) 2 = 1 ∧ Nat.gcd (2 ^ N - 3 ^ r) 3 = 1 :=
  coprime_pow2_sub_pow3_six N r hr hN h3lt2

/-- **Core Lemma (`D_minus_coprime_two_and_three`, Tier 1, `(d)`)**:
    Mirror of `coprime_pow2_sub_pow3_six` for `3n - 1`: `3^r - 2^N` is coprime to `2` and `3`. -/
theorem D_minus_coprime_two_and_three (N r : Nat) (hr : 1 ≤ r) (hN : 2 ≤ N)
    (h2lt3 : 2 ^ N < 3 ^ r) :
    Nat.gcd (3 ^ r - 2 ^ N) 2 = 1 ∧ Nat.gcd (3 ^ r - 2 ^ N) 3 = 1 := by
  have h2even : 2 ^ N % 2 = 0 := by
    have hdecomp : N = (N - 1) + 1 := by omega
    rw [hdecomp, Nat.pow_add]; omega
  have h3odd := pow3_odd_s23 r
  have hDm_odd : (3 ^ r - 2 ^ N) % 2 = 1 := by omega
  have hg2 : Nat.gcd (3 ^ r - 2 ^ N) 2 = 1 := by
    have hd1 : Nat.gcd (3 ^ r - 2 ^ N) 2 ∣ 3 ^ r - 2 ^ N := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd (3 ^ r - 2 ^ N) 2 ∣ 2 := Nat.gcd_dvd_right _ _
    have hle : Nat.gcd (3 ^ r - 2 ^ N) 2 ≤ 2 := Nat.le_of_dvd (by decide) hd2
    have hpos : 0 < Nat.gcd (3 ^ r - 2 ^ N) 2 := Nat.gcd_pos_of_pos_right _ (by decide)
    rcases (by omega : Nat.gcd (3 ^ r - 2 ^ N) 2 = 1 ∨
        Nat.gcd (3 ^ r - 2 ^ N) 2 = 2) with h1 | h2
    · exact h1
    · rw [h2] at hd1; have : (3 ^ r - 2 ^ N) % 2 = 0 := Nat.mod_eq_zero_of_dvd hd1; omega
  have h3dvd : 3 ^ r % 3 = 0 := by
    have hdecomp : r = (r - 1) + 1 := by omega
    rw [hdecomp, Nat.pow_add]; omega
  have h2mod3 := pow2_mod3_ne_zero_s23 N
  have hDm_mod3 : (3 ^ r - 2 ^ N) % 3 ≠ 0 := by
    have hadd : (3 ^ r - 2 ^ N) + 2 ^ N = 3 ^ r := by omega
    intro h0
    have hmod : 3 ^ r % 3 = ((3 ^ r - 2 ^ N) % 3 + 2 ^ N % 3) % 3 := by
      conv => lhs; rw [← hadd, Nat.add_mod]
    rw [h0] at hmod
    omega
  have hg3 : Nat.gcd (3 ^ r - 2 ^ N) 3 = 1 := by
    have hd1 : Nat.gcd (3 ^ r - 2 ^ N) 3 ∣ 3 ^ r - 2 ^ N := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd (3 ^ r - 2 ^ N) 3 ∣ 3 := Nat.gcd_dvd_right _ _
    have hle : Nat.gcd (3 ^ r - 2 ^ N) 3 ≤ 3 := Nat.le_of_dvd (by decide) hd2
    have hpos : 0 < Nat.gcd (3 ^ r - 2 ^ N) 3 := Nat.gcd_pos_of_pos_right _ (by decide)
    rcases (by omega : Nat.gcd (3 ^ r - 2 ^ N) 3 = 1 ∨
        Nat.gcd (3 ^ r - 2 ^ N) 3 = 2 ∨ Nat.gcd (3 ^ r - 2 ^ N) 3 = 3) with h1 | h2 | h3
    · exact h1
    · have hndvd : ¬ 2 ∣ 3 := by decide
      rw [← h2] at hndvd; exact False.elim (hndvd hd2)
    · rw [h3] at hd1; exact False.elim (hDm_mod3 (Nat.mod_eq_zero_of_dvd hd1))
  exact ⟨hg2, hg3⟩

/-! ## Section 2: Bilinear Split & Pure-`Nat` Cauchy–Schwarz (`(d)`) -/

/-- Exact bilinear split bound `∑_{r1=0}^r min(C(N/2, r1), C(N - N/2, r - r1))`. -/
def splitFiberBound (N r : Nat) : Nat :=
  let M := N / 2
  let R := N - M
  ((List.range (r + 1)).map fun r1 => Nat.min (binCoeff M r1) (binCoeff R (r - r1))).sum

private theorem left_hash_inj_s23 (M r1 r2 D : Nat)
    (hcop3 : Nat.gcd D 3 = 1) (h3M : 3 ^ M ≤ D)
    (u1 u2 : List Bool) (hu1 : u1.length = M) (hu2 : u2.length = M)
    (ho1 : ones u1 = r1) (ho2 : ones u2 = r1)
    (heq : (3 ^ r2 * wordC u1) % D = (3 ^ r2 * wordC u2) % D) : u1 = u2 := by
  have h1 : wordC u1 < D := by
    have hle := wordC_add_pow2_le_pow3 u1
    have hpos : 1 ≤ 2 ^ M := Nat.pow_pos (by decide)
    rw [hu1] at hle; omega
  have h2 : wordC u2 < D := by
    have hle := wordC_add_pow2_le_pow3 u2
    have hpos : 1 ≤ 2 ^ M := Nat.pow_pos (by decide)
    rw [hu2] at hle; omega
  have hW := eq_of_mul_mod_eq_s23 (gcd_pow_right_s23 hcop3 r2) h1 h2 heq
  exact wordC_inj_fixed_weight M r1 u1 u2 hu1 hu2 ho1 ho2 hW

private theorem right_hash_inj_s23 (M R r2 D : Nat)
    (hcop2 : Nat.gcd D 2 = 1) (h3R : 3 ^ R ≤ D)
    (v1 v2 : List Bool) (hv1 : v1.length = R) (hv2 : v2.length = R)
    (ho1 : ones v1 = r2) (ho2 : ones v2 = r2)
    (heq : (D - (2 ^ M * wordC v1) % D) % D = (D - (2 ^ M * wordC v2) % D) % D) :
    v1 = v2 := by
  have hDpos : 0 < D := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) h3R
  have hmod1 : (2 ^ M * wordC v1) % D < D := Nat.mod_lt _ hDpos
  have hmod2 : (2 ^ M * wordC v2) % D < D := Nat.mod_lt _ hDpos
  have hmod_eq : (2 ^ M * wordC v1) % D = (2 ^ M * wordC v2) % D := by
    by_cases ha : (2 ^ M * wordC v1) % D = 0 <;> by_cases hb : (2 ^ M * wordC v2) % D = 0
    · omega
    · rw [ha, Nat.sub_zero, Nat.mod_self] at heq
      have hpos_b : 0 < D - (2 ^ M * wordC v2) % D := by omega
      have hlt_b : D - (2 ^ M * wordC v2) % D < D := by omega
      rw [Nat.mod_eq_of_lt hlt_b] at heq
      omega
    · rw [hb, Nat.sub_zero, Nat.mod_self] at heq
      have hlt_a : D - (2 ^ M * wordC v1) % D < D := by omega
      rw [Nat.mod_eq_of_lt hlt_a] at heq
      omega
    · have hlt_a : D - (2 ^ M * wordC v1) % D < D := by omega
      have hlt_b : D - (2 ^ M * wordC v2) % D < D := by omega
      rw [Nat.mod_eq_of_lt hlt_a, Nat.mod_eq_of_lt hlt_b] at heq
      omega
  have h1 : wordC v1 < D := by
    have hle := wordC_add_pow2_le_pow3 v1
    have hpos : 1 ≤ 2 ^ R := Nat.pow_pos (by decide)
    rw [hv1] at hle; omega
  have h2 : wordC v2 < D := by
    have hle := wordC_add_pow2_le_pow3 v2
    have hpos : 1 ≤ 2 ^ R := Nat.pow_pos (by decide)
    rw [hv2] at hle; omega
  have hW := eq_of_mul_mod_eq_s23 (gcd_pow_right_s23 hcop2 M) h1 h2 hmod_eq
  exact wordC_inj_fixed_weight R r2 v1 v2 hv1 hv2 ho1 ho2 hW

/-- **Bilinear Split Fiber Bound (`split_fiber_card_le_min`, Tier 1, `(d)`)**:
    Splitting `d = u ++ v` at `M = N / 2`, `R = N - M`, whenever `3^R ≤ D` and
    `gcd(D, 2) = gcd(D, 3) = 1`, both `u ↦ (3^(r-r1) * wordC u) % D` and
    `v ↦ (D - (2^M * wordC v) % D) % D` are injective on fixed-weight fibers,
    bounding the fiber cardinality by `min(binCoeff M r1, binCoeff R (r - r1))`. -/
theorem split_fiber_card_le_min (N r r1 D : Nat)
    (_hN : 2 ≤ N) (hr1 : r1 ≤ r)
    (hD_pos : 0 < D) (hcop2 : Nat.gcd D 2 = 1) (hcop3 : Nat.gcd D 3 = 1)
    (h3R : 3 ^ (N - N / 2) ≤ D) :
    let M := N / 2
    let R := N - M
    let fiber := (allBoolLists N).filter (fun d =>
      decide (ones d = r ∧ D ∣ wordC d ∧ ones (d.take M) = r1))
    fiber.length ≤ Nat.min (binCoeff M r1) (binCoeff R (r - r1)) := by
  intro M R fiber
  have hMR : M + R = N := by dsimp [M, R]; omega
  have hM_le_R : M ≤ R := by dsimp [M, R]; omega
  have h3M : 3 ^ M ≤ D := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 3) hM_le_R) h3R
  have hnd_fiber : fiber.Nodup := (allBoolLists_nodup_s23 N).filter _
  have hdecomp : ∀ d ∈ fiber,
      (d.take M).length = M ∧ (d.drop M).length = R ∧
      ones (d.take M) = r1 ∧ ones (d.drop M) = r - r1 ∧
      (3 ^ (r - r1) * wordC (d.take M)) % D = (D - (2 ^ M * wordC (d.drop M)) % D) % D := by
    intro d hd
    simp only [fiber, List.mem_filter, allBoolLists_mem_iff_s23, decide_eq_true_eq] at hd
    rcases hd with ⟨hd_len, hd_ones, hd_dvd, hd_take_ones⟩
    have htake_len : (d.take M).length = M := by rw [List.length_take, hd_len]; omega
    have hdrop_len : (d.drop M).length = R := by rw [List.length_drop, hd_len]
    have hones_split : ones (d.take M) + ones (d.drop M) = ones d := by
      rw [← ones_append, List.take_append_drop]
    have hdrop_ones : ones (d.drop M) = r - r1 := by omega
    have hwc : wordC d = 3 ^ (r - r1) * wordC (d.take M) + 2 ^ M * wordC (d.drop M) := by
      conv => lhs; rw [← List.take_append_drop M d]
      rw [wordC_append, hdrop_ones, htake_len]
    rcases hd_dvd with ⟨k, hk⟩
    have hzero : (3 ^ (r - r1) * wordC (d.take M) + 2 ^ M * wordC (d.drop M)) % D = 0 := by
      rw [← hwc, hk, Nat.mul_mod_right]
    let a := (3 ^ (r - r1) * wordC (d.take M)) % D
    let b := (2 ^ M * wordC (d.drop M)) % D
    have ha : a < D := Nat.mod_lt _ hD_pos
    have hb : b < D := Nat.mod_lt _ hD_pos
    have hab : (a + b) % D = 0 := by
      dsimp [a, b]; rwa [← Nat.add_mod]
    have hmatch : a = (D - b) % D := by
      by_cases hb0 : b = 0
      · rw [hb0, Nat.add_zero, Nat.mod_eq_of_lt ha] at hab
        rw [hb0, Nat.sub_zero, Nat.mod_self, hab]
      · have hsum_eq : a + b = D := by
          have hlt2 : a + b < 2 * D := by omega
          have hpos_sum : 0 < a + b := by omega
          have hdvd_ab : D ∣ a + b := Nat.dvd_of_mod_eq_zero hab
          rcases hdvd_ab with ⟨m, hm⟩
          have hm1 : 1 ≤ m := by
            cases m with
            | zero => simp at hm; omega
            | succ m' => omega
          have hm2 : m < 2 := by
            by_cases hmge : 2 ≤ m
            · have h2D : 2 * D ≤ D * m := by rw [Nat.mul_comm D m]; exact Nat.mul_le_mul_right D hmge
              omega
            · omega
          have hm_eq : m = 1 := by omega
          rw [hm_eq, Nat.mul_one] at hm
          exact hm
        have hDb : D - b < D := by omega
        rw [Nat.mod_eq_of_lt hDb]
        omega
    exact ⟨htake_len, hdrop_len, hd_take_ones, hdrop_ones, hmatch⟩
  -- 1. Bound by binCoeff M r1 via d ↦ d.take M
  have hle_left : fiber.length ≤ binCoeff M r1 := by
    let poolU := (allBoolLists M).filter (fun u => decide (ones u = r1))
    have hinj_take : ∀ d1 ∈ fiber, ∀ d2 ∈ fiber, d1.take M = d2.take M → d1 = d2 := by
      intro d1 hd1 d2 hd2 htake
      obtain ⟨_, hv1_len, _, hv1_ones, hmatch1⟩ := hdecomp d1 hd1
      obtain ⟨_, hv2_len, _, hv2_ones, hmatch2⟩ := hdecomp d2 hd2
      have hdrop_hash : (D - (2 ^ M * wordC (d1.drop M)) % D) % D =
          (D - (2 ^ M * wordC (d2.drop M)) % D) % D := by
        rw [← hmatch1, ← hmatch2, htake]
      have hdrop := right_hash_inj_s23 M R (r - r1) D hcop2 h3R (d1.drop M) (d2.drop M)
        hv1_len hv2_len hv1_ones hv2_ones hdrop_hash
      rw [← List.take_append_drop M d1, ← List.take_append_drop M d2, htake, hdrop]
    have hnd_map : (fiber.map (·.take M)).Nodup :=
      nodup_map_of_inj_on_s23 (·.take M) fiber hnd_fiber hinj_take
    have hsub : ∀ u ∈ fiber.map (·.take M), u ∈ poolU := by
      intro u hu
      rcases List.mem_map.mp hu with ⟨d, hd, rfl⟩
      obtain ⟨hu_len, _, hu_ones, _, _⟩ := hdecomp d hd
      simp only [poolU, List.mem_filter, allBoolLists_mem_iff_s23, decide_eq_true_eq]
      exact ⟨hu_len, hu_ones⟩
    have hlen := nodup_length_le_of_subset (fiber.map (·.take M)) poolU hnd_map hsub
    rw [List.length_map] at hlen
    rwa [ones_filter_allBoolLists_length_s23] at hlen
  -- 2. Bound by binCoeff R (r - r1) via d ↦ d.drop M
  have hle_right : fiber.length ≤ binCoeff R (r - r1) := by
    let poolV := (allBoolLists R).filter (fun v => decide (ones v = r - r1))
    have hinj_drop : ∀ d1 ∈ fiber, ∀ d2 ∈ fiber, d1.drop M = d2.drop M → d1 = d2 := by
      intro d1 hd1 d2 hd2 hdrop
      obtain ⟨hu1_len, _, hu1_ones, _, hmatch1⟩ := hdecomp d1 hd1
      obtain ⟨hu2_len, _, hu2_ones, _, hmatch2⟩ := hdecomp d2 hd2
      have htake_hash : (3 ^ (r - r1) * wordC (d1.take M)) % D =
          (3 ^ (r - r1) * wordC (d2.take M)) % D := by
        rw [hmatch1, hmatch2, hdrop]
      have htake := left_hash_inj_s23 M r1 (r - r1) D hcop3 h3M (d1.take M) (d2.take M)
        hu1_len hu2_len hu1_ones hu2_ones htake_hash
      rw [← List.take_append_drop M d1, ← List.take_append_drop M d2, htake, hdrop]
    have hnd_map : (fiber.map (·.drop M)).Nodup :=
      nodup_map_of_inj_on_s23 (·.drop M) fiber hnd_fiber hinj_drop
    have hsub : ∀ v ∈ fiber.map (·.drop M), v ∈ poolV := by
      intro v hv
      rcases List.mem_map.mp hv with ⟨d, hd, rfl⟩
      obtain ⟨_, hv_len, _, hv_ones, _⟩ := hdecomp d hd
      simp only [poolV, List.mem_filter, allBoolLists_mem_iff_s23, decide_eq_true_eq]
      exact ⟨hv_len, hv_ones⟩
    have hlen := nodup_length_le_of_subset (fiber.map (·.drop M)) poolV hnd_map hsub
    rw [List.length_map] at hlen
    rwa [ones_filter_allBoolLists_length_s23] at hlen
  exact Nat.le_min.mpr ⟨hle_left, hle_right⟩

/-- **Vandermonde Identity (`vandermonde_binCoeff`, Tier 1, `(d)`)**:
    Pure-`Nat` Vandermonde convolution `∑_{r1=0}^r C(M, r1) * C(R, r - r1) = C(M + R, r)`. -/
theorem vandermonde_binCoeff (M R r : Nat) :
    ((List.range (r + 1)).map fun r1 => binCoeff M r1 * binCoeff R (r - r1)).sum =
      binCoeff (M + R) r := by
  induction M generalizing R r with
  | zero =>
    rw [list_sum_range_succ_zero_s23]
    simp only [binCoeff_zero_s23, Nat.one_mul, Nat.sub_zero, Nat.zero_add]
    have hzero : ((List.range r).map fun k => binCoeff 0 (k + 1) * binCoeff R (r - (k + 1))).sum = 0 := by
      have hle : ((List.range r).map fun k => binCoeff 0 (k + 1) * binCoeff R (r - (k + 1))).sum ≤
          ((List.range r).map fun _ => 0).sum :=
        list_sum_le_sum_s23 r _ _ (fun k _ => by simp [binCoeff])
      have hs0 : ∀ m : Nat, ((List.range m).map fun _ => (0 : Nat)).sum = 0 := by
        intro m
        induction m with
        | zero => simp
        | succ m' ihm =>
          rw [List.range_succ, List.map_append, List.map_singleton, list_sum_append_s23,
            list_sum_singleton_s23, ihm]
      rw [hs0 r] at hle
      exact Nat.eq_zero_of_le_zero hle
    omega
  | succ M ih =>
    cases r with
    | zero =>
      rw [show List.range 1 = [0] from rfl]
      simp [binCoeff_zero_s23]
    | succ r' =>
      rw [list_sum_range_succ_zero_s23 (r' + 1)]
      have h0 : binCoeff (M + 1) 0 * binCoeff R (r' + 1 - 0) =
          binCoeff M 0 * binCoeff R (r' + 1 - 0) := by
        simp [binCoeff_zero_s23]
      have hsplit : ((List.range (r' + 1)).map fun k =>
          binCoeff (M + 1) (k + 1) * binCoeff R (r' + 1 - (k + 1))).sum =
          ((List.range (r' + 1)).map fun k =>
            binCoeff M k * binCoeff R (r' - k)).sum +
          ((List.range (r' + 1)).map fun k =>
            binCoeff M (k + 1) * binCoeff R (r' + 1 - (k + 1))).sum := by
        rw [← list_sum_add_s23]
        congr 1
        apply List.map_congr_left
        intro k _
        simp only [binCoeff, Nat.add_mul, show r' + 1 - (k + 1) = r' - k from by omega]
      rw [h0, hsplit]
      have ih1 := ih R r'
      have ih2 := ih R (r' + 1)
      rw [list_sum_range_succ_zero_s23 (r' + 1)] at ih2
      have heq_assoc : M + 1 + R = (M + R) + 1 := by omega
      rw [heq_assoc, binCoeff]
      omega

private theorem cauchy_schwarz_range_s23 (n : Nat) (f : Nat → Nat) :
    ((List.range n).map f).sum ^ 2 ≤ n * ((List.range n).map fun i => f i * f i).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.map_singleton, list_sum_append_s23,
      list_sum_singleton_s23]
    let S := ((List.range n).map f).sum
    let Q := ((List.range n).map fun i => f i * f i).sum
    let x := f n
    change (S + x) ^ 2 ≤ (n + 1) * (Q + x * x)
    have h2 : 2 * S * x ≤ Q + n * (x * x) := by
      have hsum_x : ∀ m : Nat, ((List.range m).map fun _ => x * x).sum = m * (x * x) := by
        intro m
        induction m with
        | zero => simp
        | succ m' ihm =>
          rw [List.range_succ, List.map_append, List.map_singleton, list_sum_append_s23,
            list_sum_singleton_s23, ihm, Nat.add_mul, Nat.one_mul]
      have hmul_S : ∀ m : Nat, 2 * ((List.range m).map f).sum * x =
          ((List.range m).map fun i => 2 * (f i * x)).sum := by
        intro m
        induction m with
        | zero => simp
        | succ m' ihm =>
          rw [List.range_succ, List.map_append, List.map_singleton, list_sum_append_s23,
            list_sum_singleton_s23, Nat.mul_add, Nat.add_mul]
          conv => rhs; rw [List.map_append, List.map_singleton,
            list_sum_append_s23, list_sum_singleton_s23]
          rw [← ihm, Nat.mul_assoc, Nat.mul_assoc]
      rw [hmul_S n, ← hsum_x n, ← list_sum_add_s23]
      apply list_sum_le_sum_s23 n
      intro i _
      by_cases hix : f i ≤ x
      · let d := x - f i
        have hx_eq : x = f i + d := by omega
        rw [hx_eq]
        have he1 : 2 * (f i * (f i + d)) = 2 * (f i * f i) + 2 * (f i * d) := by
          rw [Nat.mul_add, Nat.mul_add]
        have he2 : f i * f i + (f i + d) * (f i + d) =
            2 * (f i * f i) + 2 * (f i * d) + d * d := by
          rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_comm d (f i)]
          omega
        omega
      · let d := f i - x
        have hfi_eq : f i = x + d := by omega
        rw [hfi_eq]
        have he1 : 2 * ((x + d) * x) = 2 * (x * x) + 2 * (x * d) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm d x]
        have he2 : (x + d) * (x + d) + x * x =
            2 * (x * x) + 2 * (x * d) + d * d := by
          rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_comm d x]
          omega
        omega
    have hsq : (S + x) ^ 2 = S * S + 2 * S * x + x * x := by
      rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm x S, Nat.mul_assoc]
      omega
    have hih : S * S ≤ n * Q := by rwa [← Nat.pow_two]
    have hrhs : (n + 1) * (Q + x * x) = n * Q + Q + n * (x * x) + x * x := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]; omega
    omega

/-- **Cauchy–Schwarz on Bilinear Split (`sum_min_choose_sq_le`, Tier 1, `(d)`)**:
    `(splitFiberBound N r) ^ 2 ≤ (r + 1) * binCoeff N r` in pure `Nat`. -/
theorem sum_min_choose_sq_le (N r : Nat) :
    (splitFiberBound N r) ^ 2 ≤ (r + 1) * binCoeff N r := by
  let M := N / 2
  let R := N - M
  have hcs := cauchy_schwarz_range_s23 (r + 1) (fun r1 => Nat.min (binCoeff M r1) (binCoeff R (r - r1)))
  have hprod : ((List.range (r + 1)).map fun r1 =>
      Nat.min (binCoeff M r1) (binCoeff R (r - r1)) *
      Nat.min (binCoeff M r1) (binCoeff R (r - r1))).sum ≤
      ((List.range (r + 1)).map fun r1 => binCoeff M r1 * binCoeff R (r - r1)).sum := by
    apply list_sum_le_sum_s23 (r + 1)
    intro r1 _
    exact Nat.mul_le_mul (Nat.min_le_left _ _) (Nat.min_le_right _ _)
  have hvand := vandermonde_binCoeff M R r
  have hMR : M + R = N := by dsimp [M, R]; omega
  rw [hMR] at hvand
  have h1 : (splitFiberBound N r) ^ 2 ≤
      (r + 1) * ((List.range (r + 1)).map fun r1 => binCoeff M r1 * binCoeff R (r - r1)).sum :=
    Nat.le_trans hcs (Nat.mul_le_mul_left (r + 1) hprod)
  rwa [hvand] at h1

/-! ## Section 3: General Parametric Density Core & Headline Theorem 1 (`(b)`) -/

private theorem G1_v2_density_core (N r D : Nat)
    (hN : 2 ≤ N) (hcop2 : Nat.gcd D 2 = 1) (hcop3 : Nat.gcd D 3 = 1)
    (hD : 3 ^ ((N + 1) / 2) ≤ D) :
    let hits := (allBoolLists N).filter (fun d => decide (ones d = r ∧ D ∣ wordC d))
    hits.length ≤ splitFiberBound N r ∧ hits.length ^ 2 ≤ (r + 1) * binCoeff N r := by
  intro hits
  let M := N / 2
  let R := N - M
  have hR_eq : R = (N + 1) / 2 := by dsimp [M, R]; omega
  have h3R : 3 ^ R ≤ D := by rw [hR_eq]; exact hD
  have hD_pos : 0 < D := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hD
  have hnd : hits.Nodup := (allBoolLists_nodup_s23 N).filter _
  let fiberFn : Nat → List (List Bool) := fun r1 =>
    (allBoolLists N).filter (fun d => decide (ones d = r ∧ D ∣ wordC d ∧ ones (d.take M) = r1))
  let unionList := (List.range (r + 1)).flatMap fiberFn
  have hsub : ∀ d ∈ hits, d ∈ unionList := by
    intro d hd
    simp only [hits, List.mem_filter, allBoolLists_mem_iff_s23, decide_eq_true_eq] at hd
    rcases hd with ⟨hd_len, hd_ones, hd_dvd⟩
    have hones_split : ones (d.take M) + ones (d.drop M) = r := by
      rw [← ones_append, List.take_append_drop, hd_ones]
    have hr1_lt : ones (d.take M) < r + 1 := by omega
    apply List.mem_flatMap.mpr
    refine ⟨ones (d.take M), List.mem_range.mpr hr1_lt, ?_⟩
    simpa [fiberFn, allBoolLists_mem_iff_s23] using ⟨hd_len, hd_ones, hd_dvd⟩
  have hle_union := nodup_length_le_of_subset hits unionList hnd hsub
  rw [flatMap_length_eq_sum_s23] at hle_union
  have hsum_le : ((List.range (r + 1)).map fun r1 => (fiberFn r1).length).sum ≤
      splitFiberBound N r := by
    apply list_sum_le_sum_s23 (r + 1)
    intro r1 hr1_lt
    exact split_fiber_card_le_min N r r1 D hN (Nat.lt_succ_iff.mp hr1_lt) hD_pos hcop2 hcop3 h3R
  have hhits_le : hits.length ≤ splitFiberBound N r := Nat.le_trans hle_union hsum_le
  have hsq_le : hits.length ^ 2 ≤ (r + 1) * binCoeff N r := by
    have h1 : hits.length * hits.length ≤ splitFiberBound N r * splitFiberBound N r :=
      Nat.mul_le_mul hhits_le hhits_le
    rw [← Nat.pow_two, ← Nat.pow_two] at h1
    exact Nat.le_trans h1 (sum_min_choose_sq_le N r)
  exact ⟨hhits_le, hsq_le⟩

/-- **Headline Theorem 1 (`G1_v2_conditional_density`, Tier 1, Novelty `(b)` → `MainResults #73`)**:
    For all `2 ≤ N`, `1 ≤ r < N` with `3^r < 2^N` and `3^((N+1)/2) ≤ 2^N - 3^r`,
    the number of binary words `d ∈ {0,1}^N` of weight `r` with `(2^N - 3^r) ∣ wordC d`
    satisfies `hits.length ≤ splitFiberBound N r` and `hits.length ^ 2 ≤ (r + 1) * binCoeff N r`.
    (Counting density `1 - o(1)` at fixed `(N, r)`; does NOT imply pointwise `= 0` or shrink `R`.) -/
theorem G1_v2_conditional_density (N r : Nat)
    (hN : 2 ≤ N) (hr : 1 ≤ r) (_hrN : r < N)
    (h3lt2 : 3 ^ r < 2 ^ N)
    (hD : 3 ^ ((N + 1) / 2) ≤ 2 ^ N - 3 ^ r) :
    let D := 2 ^ N - 3 ^ r
    let hits := (allBoolLists N).filter (fun d => decide (ones d = r ∧ D ∣ wordC d))
    hits.length ≤ splitFiberBound N r ∧ hits.length ^ 2 ≤ (r + 1) * binCoeff N r := by
  obtain ⟨hcop2, hcop3⟩ := D_coprime_two_and_three N r hr hN h3lt2
  exact G1_v2_density_core N r (2 ^ N - 3 ^ r) hN hcop2 hcop3 hD

/-! ## Section 4: Unconditional `17 ≤ N ≤ 681` Coverage (`(b)`) -/

private theorem offband_half_bound_ge8_s23 (N : Nat) (hN : 8 ≤ N) :
    3 ^ ((N + 1) / 2) ≤ 2 ^ (N - 1) := by
  let k := N - 8
  have hk_eq : N = 8 + k := by omega
  rw [hk_eq]
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => decide
    | 1 => decide
    | m + 2 =>
      have ihm := ih m (by omega)
      have hexp1 : (8 + (m + 2) + 1) / 2 = (8 + m + 1) / 2 + 1 := by omega
      have hexp2 : 8 + (m + 2) - 1 = (8 + m - 1) + 2 := by omega
      rw [hexp1, hexp2, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
      omega

private def stepOnce_s23 (st : Bool × Nat × Nat × Nat × Nat) : Bool × Nat × Nat × Nat × Nat :=
  let (ok, N, p2, p3r, p3h) := st
  if !ok then st
  else
    let ok' := p3r < p2 && p2 < 3 * p3r && p3h ≤ p2 - p3r
    let p2' := 2 * p2
    let p3r' := if 3 * p3r < p2' then 3 * p3r else p3r
    let p3h' := if N % 2 = 0 then 3 * p3h else p3h
    (ok', N + 1, p2', p3r', p3h')

private def runSteps_s23 : Nat → Bool × Nat × Nat × Nat × Nat → Bool × Nat × Nat × Nat × Nat
  | 0, st => st
  | k + 1, st => runSteps_s23 k (stepOnce_s23 st)

private theorem runSteps_add_s23 (a b : Nat) (st : Bool × Nat × Nat × Nat × Nat) :
    runSteps_s23 (a + b) st = runSteps_s23 b (runSteps_s23 a st) := by
  induction a generalizing st with
  | zero => simp [runSteps_s23]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (stepOnce_s23 st)

private def cpTail_s23 : List (Nat × Nat × Nat × Nat) :=
  [ (67, 147573952589676412928, 109418989131512359209, 16677181699666569),
    (117, 166153499473114484112975882535043072, 67585198634817523235520443624317923, 14130386091738734504764811067),
    (167, 187072209578355573530071658587684226515959365500928, 125236737537878753441860054533045969266612127846243, 11972515182562019788602740026717047105681),
    (217, 210624583337114373395836055367340864637790190801098222508621955072, 77355401014542844188348446843727534965514746256921793516785161121, 10144175740568179028790664417176723510595582355545683),
    (267, 237142198758023568227473377297792835283496928595231875152809132048206089502588928, 143341119796678074027577337316118932770382415738332565090012937927177499182473761, 8595044557171427132038716315969726107279416250769088168531684569),
    (317, 266998379490113760299377713271194014325338065294581596243380200977777465722580068752870260867072, 265613988875874769338781322035779626829233452653394495974574961739092490901302182994384699044001, 7282483350946404208076885500996745047522350034970917293604274649554310785067),
    (367, 300613450595050653169853516389035139504087366260264943450533244356122755214669880763353471793250393988087676928, 164062694609488086547539746812648575659318856476507740436897453222447961474036515706307096943652603236842951947, 6170365191715177779482467945369860501784408913594010934644126825341528124785676079587681),
    (417, 338460656020607282663380637712778772392143197677711984273740183180495765112991409062496875745134225841966700556811959451779072, 304011485348815530556923313708989269910796626718253224787639751028488890841299195402970869140037716024202112537180443065484427, 5228080143043843084895232761630250394879802048576763864267558971910557498410330867878474031283071683),
    (467, 381072821083495145432323880589986121307201921712032611188861933548019011086397170424842053596617672260721060927906081896416989218663120764928, 187779806664730282566976717945251462231088745713768774309300672261137170339504906164334987867886065004458826393138537781637191677319198593369, 4429692754456178336783573163941511542801609124865708991796231237006094959798985924070291617478620287394759702569),
    (517, 429049853758163107186368799942587076079339706258956588087153966199096448962353503257659977541340909686081019461967553627320124249982290238285876768194691072, 347959772808440699460642829110668852641927917865604876596712408338267778435896753366732576885861235737510448820736146323731977032145663709093223382346042329, 3753228214182907784653374243320855184083908971830286725773330259610973961003693770407047767160959457088914969594820284759067),
    (567, 483067190377157293086918986366498418037365916213304374832154406431439892786195053067024220822740322245307952003937772147170634832630373456967863584183385093587122601852928, 214925494640780157910108935889585639440250277716374742215837183588643273674302036840941719617144628871754283812547170131034012187424136952216232140366179912260190965192563, 3180067514517270107317257158381199719404033018573875498472466464480976313561701403314789206724687378354566993397661904208999164716069681),
    (617, 543885304644369509058138323509727874385503352552480689356230797517213245297512696564902402319594788524942673393916417039714897241756372213155348458256985448390483221335442656288489603072, 398261280668333788957556557976905034894793305067471172319436531294699235954224085965775872746629263595516448682875554832240623849525109466681033742905808492539869629876657878442442058483, 2694434982310195004637270196961644323167904920993516762068144581312536971444714324595769457762425433344934285244290316744698371119027189930782597683),
    (667, 612360413832167804618481300175204950565278972827733245154176943827040045789568780701801476101110276210469073715640490142747228062965884323130340172286597179476547016660734615078156785793174374530940928, 245995397838803976948892633400797134440833737402360802732640796057844198621986855674970789631998506536808954741967580052770741590244995771757729218506901127909617543714396694702285751406521313448072401, 2282964069396179429161277601795098342183689069116233595351030111107374894317918598839132436948135567673806054712849856030005501307907699595360638611572383720569) ]

private def checkChain50_s23 : Nat × Nat × Nat × Nat → List (Nat × Nat × Nat × Nat) → Bool
  | cur, [] => (runSteps_s23 15 (true, cur)).1
  | cur, nxt :: rest =>
    (runSteps_s23 50 (true, cur) == (true, nxt)) && checkChain50_s23 nxt rest

private theorem checkChain50_ok_s23 :
    checkChain50_s23 (17, 131072, 59049, 19683) cpTail_s23 = true := by
  decide

private theorem checkChain50_sound_s23 (rest : List (Nat × Nat × Nat × Nat))
    (cur : Nat × Nat × Nat × Nat)
    (hok : checkChain50_s23 cur rest = true) :
    (runSteps_s23 (50 * rest.length + 15) (true, cur)).1 = true := by
  induction rest generalizing cur with
  | nil =>
    simpa [checkChain50_s23] using hok
  | cons nxt tl ih =>
    simp only [checkChain50_s23, Bool.and_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨hstep, hrest⟩
    have hlen : 50 * (tl.length + 1) + 15 = 50 + (50 * tl.length + 15) := by omega
    rw [List.length_cons, hlen, runSteps_add_s23, hstep]
    exact ih nxt hrest

private theorem checkStep17To681_ok_s23 :
    (runSteps_s23 665 (true, 17, 131072, 59049, 19683)).1 = true := by
  have h := checkChain50_sound_s23 cpTail_s23 (17, 131072, 59049, 19683) checkChain50_ok_s23
  simpa [cpTail_s23] using h

private theorem runSteps_sound_s23 :
    ∀ k N p2 p3r p3h r0 : Nat,
      (runSteps_s23 k (true, N, p2, p3r, p3h)).1 = true →
      p2 = 2 ^ N →
      p3r = 3 ^ r0 →
      p3h = 3 ^ ((N + 1) / 2) →
      ∀ n : Nat, N ≤ n → n < N + k →
        ∃ r : Nat, 3 ^ r < 2 ^ n ∧ 2 ^ n < 3 ^ (r + 1) ∧ 3 ^ ((n + 1) / 2) ≤ 2 ^ n - 3 ^ r := by
  intro k
  induction k with
  | zero =>
    intro N p2 p3r p3h r0 _ _ _ _ n hn1 hn2
    omega
  | succ k' ih =>
    intro N p2 p3r p3h r0 hok hp2 hp3r hp3h n hn1 hn2
    change (runSteps_s23 k' (stepOnce_s23 (true, N, p2, p3r, p3h))).1 = true at hok
    have hstep_ok : (stepOnce_s23 (true, N, p2, p3r, p3h)).1 = true := by
      by_cases hfalse : (stepOnce_s23 (true, N, p2, p3r, p3h)).1 = false
      · have hconst : ∀ m st, st.1 = false → (runSteps_s23 m st).1 = false := by
          intro m
          induction m with
          | zero => intro st hst; exact hst
          | succ m ihm =>
            intro st hst
            have hst' : (stepOnce_s23 st).1 = false := by
              rcases st with ⟨ok, a, b, c, d⟩
              simp at hst; subst hst; rfl
            exact ihm (stepOnce_s23 st) hst'
        rw [hconst k' _ hfalse] at hok
        contradiction
      · cases h : (stepOnce_s23 (true, N, p2, p3r, p3h)).1
        · exact absurd h hfalse
        · rfl
    simp only [stepOnce_s23, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq] at hstep_ok hok
    rcases hstep_ok with ⟨⟨h1, h2⟩, h3⟩
    by_cases hcur : n = N
    · subst hcur
      refine ⟨r0, ?_, ?_, ?_⟩
      · rw [← hp3r, ← hp2]; exact h1
      · rw [← hp2, Nat.pow_succ, Nat.mul_comm, ← hp3r]; exact h2
      · rw [← hp3h, ← hp2, ← hp3r]; exact h3
    · have hok' : (runSteps_s23 k' (true, N + 1, 2 * p2,
          if 3 * p3r < 2 * p2 then 3 * p3r else p3r,
          if N % 2 = 0 then 3 * p3h else p3h)).1 = true := by
        simpa [Bool.and_eq_true, decide_eq_true_eq, h1, h2, h3] using hok
      have hp2' : 2 * p2 = 2 ^ (N + 1) := by
        rw [hp2, Nat.pow_succ, Nat.mul_comm]
      have h3r0 : 3 * p3r = 3 ^ (r0 + 1) := by
        rw [hp3r, Nat.pow_succ, Nat.mul_comm]
      let r1 := if 3 * p3r < 2 * p2 then r0 + 1 else r0
      have hp3r' : (if 3 * p3r < 2 * p2 then 3 * p3r else p3r) = 3 ^ r1 := by
        dsimp [r1]
        by_cases hlt : 3 * p3r < 2 * p2
        · rw [if_pos hlt, if_pos hlt, h3r0]
        · rw [if_neg hlt, if_neg hlt, hp3r]
      have hp3h' : (if N % 2 = 0 then 3 * p3h else p3h) = 3 ^ ((N + 1 + 1) / 2) := by
        by_cases hev : N % 2 = 0
        · simp only [hev, ↓reduceIte]
          have hexp : (N + 1 + 1) / 2 = (N + 1) / 2 + 1 := by omega
          rw [hexp, Nat.pow_succ, Nat.mul_comm, hp3h]
        · simp only [hev, ↓reduceIte]
          have hexp : (N + 1 + 1) / 2 = (N + 1) / 2 := by omega
          rw [hexp, hp3h]
      exact ih (N + 1) (2 * p2) (if 3 * p3r < 2 * p2 then 3 * p3r else p3r)
        (if N % 2 = 0 then 3 * p3h else p3h) r1 hok' hp2' hp3r' hp3h' n (by omega) (by omega)

/-- **Half-Exponent Bound (`G1_v2_half_bound_17_to_681`, Tier 1, Novelty `(b)`)**:
    Unconditional `3 ^ ((N + 1) / 2) ≤ 2 ^ N - 3 ^ r` for all `17 ≤ N ≤ 681` and all
    `1 ≤ r < N` with `3^r < 2^N`, combining the off-band `N ≥ 8` lemma with the `665`-step
    critical-band verifier `checkStep17To681_ok_s23`. -/
theorem G1_v2_half_bound_17_to_681 (N r : Nat)
    (hN17 : 17 ≤ N) (hN681 : N ≤ 681) (_hr : 1 ≤ r) (_hrN : r < N) (h3lt2 : 3 ^ r < 2 ^ N) :
    3 ^ ((N + 1) / 2) ≤ 2 ^ N - 3 ^ r := by
  by_cases hoff : 2 * 3 ^ r ≤ 2 ^ N
  · have hhalf : 3 ^ ((N + 1) / 2) ≤ 2 ^ (N - 1) := offband_half_bound_ge8_s23 N (by omega)
    have hpow : 2 ^ N = 2 * 2 ^ (N - 1) := by
      have : N = (N - 1) + 1 := by omega
      conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
    omega
  · have hcrit : 2 ^ N < 2 * 3 ^ r := by omega
    obtain ⟨r0, h30, h03, hD0⟩ := runSteps_sound_s23 665 17 131072 59049 19683 10
      checkStep17To681_ok_s23 (by decide) (by decide) (by decide) N hN17 (by omega)
    have hr_eq : r = r0 := by
      by_cases hlt1 : r < r0
      · have hle : r + 1 ≤ r0 := hlt1
        have hpow : 3 ^ (r + 1) ≤ 3 ^ r0 := Nat.pow_le_pow_right (by decide : 0 < 3) hle
        have h23 : 2 * 3 ^ r < 3 ^ (r + 1) := by rw [Nat.pow_succ, Nat.mul_comm]; omega
        omega
      · by_cases hlt2 : r0 < r
        · have hle : r0 + 1 ≤ r := hlt2
          have hpow : 3 ^ (r0 + 1) ≤ 3 ^ r := Nat.pow_le_pow_right (by decide : 0 < 3) hle
          omega
        · omega
    subst hr_eq
    exact hD0

/-- **Unconditional Finite-Range Theorem (`G1_v2_unconditional_17_to_681`, Tier 1, Novelty `(b)`)**:
    For all `17 ≤ N ≤ 681` and all `1 ≤ r < N` with `3^r < 2^N`,
    `hits.length ≤ splitFiberBound N r` and `hits.length ^ 2 ≤ (r + 1) * binCoeff N r`. -/
theorem G1_v2_unconditional_17_to_681 (N r : Nat)
    (hN17 : 17 ≤ N) (hN681 : N ≤ 681) (hr : 1 ≤ r) (hrN : r < N) (h3lt2 : 3 ^ r < 2 ^ N) :
    let D := 2 ^ N - 3 ^ r
    let hits := (allBoolLists N).filter (fun d => decide (ones d = r ∧ D ∣ wordC d))
    hits.length ≤ splitFiberBound N r ∧ hits.length ^ 2 ≤ (r + 1) * binCoeff N r :=
  G1_v2_conditional_density N r (by omega) hr hrN h3lt2
    (G1_v2_half_bound_17_to_681 N r hN17 hN681 hr hrN h3lt2)

/-! ## Section 5: Headline Theorem 2 — Rhin `N ≥ 17` Coverage (`(c)` → `MainResults #74`) -/

private theorem rhin_base_682_s23 :
    (458 * 682 ^ 14 + 1) * 3 ^ ((682 + 1) / 2) < 2 ^ 682 := by
  have h1 : fastPow_s23 682 14 = 682 ^ 14 := fastPow_eq_s23 682 14 (by decide)
  have h2 : fastPow_s23 3 341 = 3 ^ 341 := fastPow_eq_s23 3 341 (by decide)
  have h3 : fastPow_s23 2 682 = 2 ^ 682 := fastPow_eq_s23 2 682 (by decide)
  have hchk : (458 * fastPow_s23 682 14 + 1) * fastPow_s23 3 341 < fastPow_s23 2 682 := by
    decide
  rw [show (682 + 1) / 2 = 341 from rfl, ← h1, ← h2, ← h3]
  exact hchk

private theorem rhin_base_683_s23 :
    (458 * 683 ^ 14 + 1) * 3 ^ ((683 + 1) / 2) < 2 ^ 683 := by
  have h1 : fastPow_s23 683 14 = 683 ^ 14 := fastPow_eq_s23 683 14 (by decide)
  have h2 : fastPow_s23 3 342 = 3 ^ 342 := fastPow_eq_s23 3 342 (by decide)
  have h3 : fastPow_s23 2 683 = 2 ^ 683 := fastPow_eq_s23 2 683 (by decide)
  have hchk : (458 * fastPow_s23 683 14 + 1) * fastPow_s23 3 342 < fastPow_s23 2 683 := by
    decide
  rw [show (683 + 1) / 2 = 342 from rfl, ← h1, ← h2, ← h3]
  exact hchk

private theorem pow_le_pow_left_s23 {a b : Nat} (hab : a ≤ b) (n : Nat) : a ^ n ≤ b ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul ih hab

private theorem rhin_step2_poly_s23 (N : Nat) (hN : 128 ≤ N) :
    3 * (458 * (N + 2) ^ 14 + 1) ≤ 4 * (458 * N ^ 14 + 1) := by
  have hlin : 64 * (N + 2) ≤ 65 * N := by omega
  have hpow : (64 * (N + 2)) ^ 14 ≤ (65 * N) ^ 14 := pow_le_pow_left_s23 hlin 14
  rw [Nat.mul_pow, Nat.mul_pow] at hpow
  have hconst : 3 * 65 ^ 14 ≤ 4 * 64 ^ 14 := by decide
  have h64_pos : 0 < 64 ^ 14 := Nat.pow_pos (by decide)
  have hb : 3 * (64 ^ 14 * (N + 2) ^ 14) ≤ 3 * (65 ^ 14 * N ^ 14) := Nat.mul_le_mul_left 3 hpow
  have hd : (3 * 65 ^ 14) * N ^ 14 ≤ (4 * 64 ^ 14) * N ^ 14 := Nat.mul_le_mul_right _ hconst
  rw [Nat.mul_left_comm 3 (64 ^ 14) ((N + 2) ^ 14)] at hb
  rw [← Nat.mul_assoc 3 (65 ^ 14) (N ^ 14)] at hb
  have hle : 64 ^ 14 * (3 * (N + 2) ^ 14) ≤ (4 * 64 ^ 14) * N ^ 14 := Nat.le_trans hb hd
  rw [Nat.mul_assoc 4 (64 ^ 14) (N ^ 14), Nat.mul_left_comm 4 (64 ^ 14) (N ^ 14)] at hle
  have h34 : 3 * (N + 2) ^ 14 ≤ 4 * N ^ 14 := Nat.le_of_mul_le_mul_left hle h64_pos
  omega

private theorem rhin_half_bound_ge_682_s23 (N : Nat) (hN : 682 ≤ N) :
    (458 * N ^ 14 + 1) * 3 ^ ((N + 1) / 2) < 2 ^ N := by
  let k := N - 682
  have hk_eq : N = 682 + k := by omega
  rw [hk_eq]
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 =>
      rw [show 682 + 0 = 682 from rfl]
      exact rhin_base_682_s23
    | 1 =>
      rw [show 682 + 1 = 683 from rfl]
      exact rhin_base_683_s23
    | m + 2 =>
      have ihm := ih m (by omega)
      have hpoly := rhin_step2_poly_s23 (682 + m) (by omega)
      have hexp1 : (682 + (m + 2) + 1) / 2 = (682 + m + 1) / 2 + 1 := by omega
      have hexp2 : 682 + (m + 2) = (682 + m) + 2 := by omega
      rw [hexp1, hexp2, Nat.pow_succ _ ((682 + m + 1) / 2), Nat.pow_succ _ (682 + m + 1),
        Nat.pow_succ _ (682 + m)]
      have hl : (458 * (682 + m + 2) ^ 14 + 1) * (3 ^ ((682 + m + 1) / 2) * 3) =
          (3 * (458 * (682 + m + 2) ^ 14 + 1)) * 3 ^ ((682 + m + 1) / 2) := by
        rw [Nat.mul_comm (3 ^ ((682 + m + 1) / 2)) 3, Nat.mul_left_comm, ← Nat.mul_assoc]
      have hmid : (3 * (458 * (682 + m + 2) ^ 14 + 1)) * 3 ^ ((682 + m + 1) / 2) ≤
          (4 * (458 * (682 + m) ^ 14 + 1)) * 3 ^ ((682 + m + 1) / 2) :=
        Nat.mul_le_mul_right _ hpoly
      have hr : (4 * (458 * (682 + m) ^ 14 + 1)) * 3 ^ ((682 + m + 1) / 2) =
          4 * ((458 * (682 + m) ^ 14 + 1) * 3 ^ ((682 + m + 1) / 2)) :=
        Nat.mul_assoc 4 _ _
      have hlt : 4 * ((458 * (682 + m) ^ 14 + 1) * 3 ^ ((682 + m + 1) / 2)) <
          4 * 2 ^ (682 + m) := Nat.mul_lt_mul_of_pos_left ihm (by decide)
      have h2eq : 4 * 2 ^ (682 + m) = 2 ^ (682 + m) * 2 * 2 := by
        rw [Nat.mul_assoc, show (2 : Nat) * 2 = 4 from rfl, Nat.mul_comm]
      rw [hl]
      rw [hr] at hmid
      have hle' : (3 * (458 * (682 + m + 2) ^ 14 + 1)) * 3 ^ ((682 + m + 1) / 2) <
          4 * 2 ^ (682 + m) := Nat.lt_of_le_of_lt hmid hlt
      rw [← h2eq]
      exact hle'

/-- **Headline Theorem 2 (`G1_v2_rhin_all_N_ge_17`, Tier 2 under `Log23IrrationalityMeasure 14 458`,
    Novelty `(c)` → `MainResults #74`)**:
    Assuming Rhin's irrationality measure `Log23IrrationalityMeasure 14 458`, for ALL `N ≥ 17` and
    ALL `1 ≤ r < N` with `3^r < 2^N`,
    `hits.length ≤ splitFiberBound N r` and `hits.length ^ 2 ≤ (r + 1) * binCoeff N r`.
    (Counting density `1 - o(1)` at fixed `(N, r)` = `1 - D^{-0.4749 + o(1)}` asymptotically.) -/
theorem G1_v2_rhin_all_N_ge_17 (hlog : Log23IrrationalityMeasure 14 458)
    (N r : Nat) (hN : 17 ≤ N) (hr : 1 ≤ r) (hrN : r < N) (h3lt2 : 3 ^ r < 2 ^ N) :
    let D := 2 ^ N - 3 ^ r
    let hits := (allBoolLists N).filter (fun d => decide (ones d = r ∧ D ∣ wordC d))
    hits.length ≤ splitFiberBound N r ∧ hits.length ^ 2 ≤ (r + 1) * binCoeff N r := by
  by_cases h681 : N ≤ 681
  · exact G1_v2_unconditional_17_to_681 N r hN h681 hr hrN h3lt2
  · have h682 : 682 ≤ N := by omega
    have hrhin := hlog.2 N r (by omega) hr h3lt2
    have h2N : 2 ^ N ≤ (458 * N ^ 14 + 1) * (2 ^ N - 3 ^ r) := by
      have hadd : (2 ^ N - 3 ^ r) + 3 ^ r = 2 ^ N := Nat.sub_add_cancel (Nat.le_of_lt h3lt2)
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hstrict : (458 * N ^ 14 + 1) * 3 ^ ((N + 1) / 2) <
        (458 * N ^ 14 + 1) * (2 ^ N - 3 ^ r) :=
      Nat.lt_of_lt_of_le (rhin_half_bound_ge_682_s23 N h682) h2N
    have hD : 3 ^ ((N + 1) / 2) ≤ 2 ^ N - 3 ^ r :=
      Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left hstrict)
    exact G1_v2_conditional_density N r (by omega) hr hrN h3lt2 hD

/-! ## Section 6: Honest `3n - 1` Control Anchor (`(d)`) -/

/-- **Honest `3n - 1` Control (`G1_v2_tminus_control_density`, Tier 1, `(d)`)**:
    `G1 v2` is a fixed-`(N, r)` counting density `1 - o(1)` theorem, NOT pointwise `= 0`, does NOT
    shrink pointwise `R`, and holds identically for `3n - 1` (`Dm = 3^r - 2^N`) whenever
    `3^((N+1)/2) ≤ 3^r - 2^N`. -/
theorem G1_v2_tminus_control_density (N r : Nat)
    (hN : 2 ≤ N) (hr : 1 ≤ r) (_hrN : r < N)
    (h2lt3 : 2 ^ N < 3 ^ r)
    (hDm : 3 ^ ((N + 1) / 2) ≤ 3 ^ r - 2 ^ N) :
    let Dm := 3 ^ r - 2 ^ N
    let hits := (allBoolLists N).filter (fun d => decide (ones d = r ∧ Dm ∣ wordC d))
    hits.length ≤ splitFiberBound N r ∧ hits.length ^ 2 ≤ (r + 1) * binCoeff N r := by
  obtain ⟨hcop2, hcop3⟩ := D_minus_coprime_two_and_three N r hr hN h2lt3
  exact G1_v2_density_core N r (3 ^ r - 2 ^ N) hN hcop2 hcop3 hDm

end CollatzResearch
