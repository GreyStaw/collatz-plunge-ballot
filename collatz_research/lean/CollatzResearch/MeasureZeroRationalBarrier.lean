import CollatzResearch.Core
import CollatzResearch.Bernstein
import CollatzResearch.SymmetryObstruction
import CollatzResearch.BlockCircuit
import CollatzResearch.BlockCircuitAdvanced
import CollatzResearch.BlockCircuitGeneral
import CollatzResearch.BlockCircuitExact
import CollatzResearch.WaveCocycleLTE
import CollatzResearch.HalfDecomposition
import CollatzResearch.Half1Reduction
import CollatzResearch.Half1Asymmetry
import CollatzResearch.AntipodalAndCyclotomicObstruction
import CollatzResearch.MixedCircuitAndAdelicBounds
import CollatzResearch.CycleValleyStratificationAndSharpZeroRhinForcing
import CollatzResearch.BoundedSurplusInEKImpossibility
import CollatzResearch.BitPackBijectionAndCrossScaleNoGo
import CollatzResearch.Mechanism1Nonexistence

namespace CollatzResearch

/-! # Stage 8 Barrier-Bridge Module (Module 79): Measure-Zero / Rational-Point Barrier
Pure `Init` formalization of `D`-scaled glued `ℚ_{>0} ∩ ℤ_{(2)}^×` chains, `No-Go #4`
uniform rational barrier (`S ≥ 1636`), `3n-1`/`5n+1`/`3n+13`/`ℰ_K` bifurcation, and `D1`/`S5-C2b.3`. -/

def rotU (j : Nat) (bs : List Block) : Nat := chainDelta (rotateBlocks j bs)
def rotX (j : Nat) (bs : List Block) : Nat := waveSum (rotateBlocks j bs)
def listProdNat : List Nat → Nat | [] => 1 | x :: xs => x * listProdNat xs
def blockA : Block := { r := 2, e := 1, u := 1 }
def blockB : Block := { r := 1, e := 1, u := 1 }
def selectNonDvd (D : Nat) (bs₀ bs₁ : List Block) : List Block := if waveSum bs₀ % D = 0 then bs₁ else bs₀

private theorem pow3_odd_m79 (s : Nat) : 3 ^ s % 2 = 1 := by induction s with | zero => decide | succ s ih => rw [Nat.pow_succ]; omega
private theorem pow2_not_dvd3_m79 (k : Nat) : 2 ^ k % 3 ≠ 0 := by induction k with | zero => decide | succ k ih => rw [Nat.pow_succ]; omega
private theorem sumR_le_sumRE_m79 : ∀ xs : List Block, sumR xs ≤ sumRE xs
  | [] => Nat.le_refl 0 | x :: xs => by simp only [sumR, sumRE]; have := sumR_le_sumRE_m79 xs; omega
private theorem pow2_lt_of_pow_lt_m79 {a b : Nat} (h : 2 ^ a < 2 ^ b) : a < b := Nat.lt_of_not_ge fun hge => Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 2) hge) h
private theorem pow_lt_pow_left_m79 {a b : Nat} (hlt : a < b) : ∀ {n : Nat}, 1 ≤ n → a ^ n < b ^ n := by
  intro n; induction n with | zero => intro h; omega | succ m ih => intro _; cases m with | zero => simpa using hlt | succ k =>
    rw [Nat.pow_succ a (k + 1), Nat.pow_succ b (k + 1)]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right a (Nat.le_of_lt (ih (by omega)))) (Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos (by omega)))
private theorem bernoulli_mul_ge_m79 (X D t : Nat) (ht : 1 ≤ t) : X ^ t + t * D * X ^ (t - 1) ≤ (X + D) ^ t := by
  cases t with | zero => omega | succ t => simp only [Nat.add_sub_cancel]; induction t with | zero => simp | succ t iht =>
    rw [Nat.pow_succ (X + D) (t + 1)]; have hm := Nat.mul_le_mul_right (X + D) (iht (by omega))
    have h1 : X ^ (t + 1) * X = X ^ (t + 2) := (Nat.pow_succ X (t + 1)).symm; have h2 : (t + 1) * D * X ^ t * X = (t + 1) * D * X ^ (t + 1) := (by rw [Nat.mul_assoc ((t + 1) * D), ← Nat.pow_succ]); have h3 : X ^ (t + 1) * D + (t + 1) * D * X ^ (t + 1) = (t + 2) * D * X ^ (t + 1) := (by rw [Nat.mul_comm (X ^ (t + 1)) D, ← Nat.one_mul (D * X ^ (t + 1)), Nat.mul_assoc (t + 1) D _, ← Nat.add_mul, show 1 + (t + 1) = t + 2 by omega, ← Nat.mul_assoc]); have h4 : (X ^ (t + 1) + (t + 1) * D * X ^ t) * (X + D) = (X ^ (t + 2) + (t + 1) * D * X ^ (t + 1)) + (X ^ (t + 1) * D + (t + 1) * D * X ^ t * D) := (by rw [Nat.mul_add (X ^ (t + 1) + (t + 1) * D * X ^ t) X D, Nat.add_mul (X ^ (t + 1)) ((t + 1) * D * X ^ t) X, Nat.add_mul (X ^ (t + 1)) ((t + 1) * D * X ^ t) D, h1, h2]); have h5 : X ^ (t + 2) + (t + 2) * D * X ^ (t + 1) = (X ^ (t + 2) + (t + 1) * D * X ^ (t + 1)) + X ^ (t + 1) * D := (by rw [← h3]; ac_rfl); exact Nat.le_trans (Nat.le_of_eq h5) (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) (Nat.le_trans (Nat.le_of_eq h4.symm) hm))
private theorem listProdNat_append (xs ys : List Nat) : listProdNat (xs ++ ys) = listProdNat xs * listProdNat ys := by induction xs with | nil => simp [listProdNat] | cons x xs ih => change x * listProdNat (xs ++ ys) = x * listProdNat xs * listProdNat ys; rw [ih, Nat.mul_assoc]
private theorem rotateBlocks_len_m79 : ∀ j bs, (rotateBlocks j bs).length = bs.length := by intro j; induction j with | zero => intro _; rfl | succ j ih => intro bs; simp only [rotateBlocks, ih]; cases bs <;> simp [rotateOne]
private theorem mem_rotateBlocks_m79 : ∀ j {x : Block} {bs : List Block}, x ∈ rotateBlocks j bs ↔ x ∈ bs := by
  intro j; induction j with | zero => intro _ _; rfl | succ j ih => intro x bs; simp only [rotateBlocks, ih]; cases bs with | nil => simp [rotateOne] | cons b rest => simp only [rotateOne, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; exact Or.comm
private theorem rotateBlocks_succ_m79 : ∀ j bs, rotateBlocks (j + 1) bs = rotateOne (rotateBlocks j bs) := by intro j; induction j with | zero => intro _; rfl | succ j ih => intro bs; exact ih (rotateOne bs)
private theorem rotateBlocks_nonempty (j : Nat) (b0 : Block) (bs : List Block) : ∃ c0 crest, rotateBlocks j (b0 :: bs) = c0 :: crest := by
  cases h : rotateBlocks j (b0 :: bs) with | nil => have := rotateBlocks_len_m79 j (b0 :: bs); rw [h] at this; simp at this | cons c0 crest => exact ⟨c0, crest, rfl⟩
private theorem dvd_of_dvd_pow2_mul_m79 {D : Nat} (hodd : D % 2 = 1) : ∀ a x, D ∣ 2 ^ a * x → D ∣ x := by
  intro a; induction a with | zero => intro x h; simpa using h | succ a ih => intro x ⟨q, hq⟩; rw [Nat.pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc] at hq; have hqe : q % 2 = 0 := (by have h := Nat.mul_mod D q 2; rw [← hq, hodd, Nat.one_mul, Nat.mod_mod] at h; omega); have h2 : D * q = 2 * (D * (q / 2)) := (by rw [Nat.mul_comm 2 (D * (q / 2)), Nat.mul_assoc, Nat.mul_comm (q / 2) 2, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hqe)]); exact ih x ⟨q / 2, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by rw [hq, h2])⟩
private theorem dvd_of_dvd_pow3_mul_m79 {D : Nat} (h3 : D % 3 ≠ 0) : ∀ b x, D ∣ 3 ^ b * x → D ∣ x := by
  intro b; induction b with | zero => intro x h; simpa using h | succ b ih => intro x ⟨q, hq⟩; rw [Nat.pow_succ, Nat.mul_comm (3 ^ b) 3, Nat.mul_assoc] at hq; have hqd : q % 3 = 0 := (by have h := Nat.mul_mod D q 3; rw [← hq] at h; have := Nat.mod_lt q (by decide : 0 < 3); rcases (by have := Nat.mod_lt D (by decide : 0 < 3); omega : D % 3 = 1 ∨ D % 3 = 2) with h1 | h2; { rw [h1, Nat.one_mul, Nat.mod_mod] at h; omega }; rw [h2] at h; omega); have h3m : D * q = 3 * (D * (q / 3)) := (by rw [Nat.mul_comm 3 (D * (q / 3)), Nat.mul_assoc, Nat.mul_comm (q / 3) 3, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hqd)]); exact ih x ⟨q / 3, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) (by rw [hq, h3m])⟩
private theorem pow3_dvd_of_dvd_mul_coprime3_m79 {q : Nat} (hq : q % 3 ≠ 0) : ∀ v y, 3 ^ v ∣ y * q → 3 ^ v ∣ y := by
  intro v; induction v with | zero => intro _ _; exact Nat.one_dvd _ | succ v ih => intro y ⟨k, hk⟩; have hy3 : y % 3 = 0 := (by have h0 : (y * q) % 3 = 0 := (by rw [hk, Nat.pow_succ, show 3 ^ v * 3 * k = 3 * (3 ^ v * k) by ac_rfl]; omega); have hm := Nat.mul_mod y q 3; have := Nat.mod_lt y (by decide : 0 < 3); rcases (by have := Nat.mod_lt q (by decide : 0 < 3); omega : q % 3 = 1 ∨ q % 3 = 2) with h1 | h2; { rw [h1, Nat.mul_one, Nat.mod_mod] at hm; omega }; rw [h2] at hm; omega); have hy_eq : y = 3 * (y / 3) := (by omega); have hnext : 3 ^ v ∣ (y / 3) * q := ⟨k, by rw [hy_eq, Nat.pow_succ] at hk; exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) (by rw [show 3 * (y / 3) * q = 3 * ((y / 3) * q) by ac_rfl, show 3 ^ v * 3 * k = 3 * (3 ^ v * k) by ac_rfl] at hk; exact hk)⟩; rcases ih (y / 3) hnext with ⟨t, ht⟩; exact ⟨t, by rw [hy_eq, ht, Nat.pow_succ]; ac_rfl⟩
private theorem pow3_dvd_pow2_sub_one_iff_m79 {w e : Nat} (hw : 1 ≤ w) (he : 1 ≤ e) : 3 ^ w ∣ 2 ^ e - 1 ↔ 2 * 3 ^ (w - 1) ∣ e := by
  by_cases hev : e % 2 = 0
  · obtain ⟨a, ha⟩ : ∃ a, e = 2 * a := ⟨e / 2, by omega⟩; subst ha; have hlt := lte_3_pow2_even_iff (w - 1) a (by omega); rw [show (w - 1) + 1 = w by omega] at hlt
    exact hlt.trans ⟨fun ⟨q, hq⟩ => ⟨q, by rw [hq]; ac_rfl⟩, fun ⟨q, hq⟩ => ⟨q, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by rw [hq]; ac_rfl)⟩⟩
  · have h2mod : 2 ^ e % 3 = 2 := (by have hstep : ∀ m, 2 ^ (2 * m + 1) % 3 = 2 := (fun m => by induction m with | zero => decide | succ m ih => rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, Nat.pow_add]; omega); rw [show e = 2 * (e / 2) + 1 by omega]; exact hstep (e / 2))
    have h2pos : 1 ≤ 2 ^ e := Nat.pow_pos (by decide); constructor
    · intro hd; have h3w : 3 ∣ 3 ^ w := ⟨3 ^ (w - 1), by rw [show 3 ^ w = 3 ^ ((w - 1) + 1) by congr 1; omega, Nat.pow_succ, Nat.mul_comm]⟩; have h3 := Nat.dvd_trans h3w hd; omega
    · rintro ⟨q, hq⟩; have : e % 2 = 0 := (by rw [hq, Nat.mul_assoc]; omega); omega
private def headRE_m79 : List Block → Nat | [] => 0 | b :: _ => b.r + b.e
private def sumREPref_m79 : Nat → List Block → Nat | 0, _ => 0 | n + 1, bs => sumREPref_m79 n bs + headRE_m79 (rotateBlocks n bs)
private theorem sumRE_append_m79 (xs ys : List Block) : sumRE (xs ++ ys) = sumRE xs + sumRE ys := by induction xs with | nil => simp [sumRE] | cons b r ih => change (b.r + b.e) + sumRE (r ++ ys) = _; rw [ih]; simp [sumRE]; omega
private theorem sumR_append_m79 (xs ys : List Block) : sumR (xs ++ ys) = sumR xs + sumR ys := by induction xs with | nil => simp [sumR] | cons b r ih => change b.r + sumR (r ++ ys) = _; rw [ih]; simp [sumR]; omega
private theorem sumREPref_shift_m79 (n : Nat) : ∀ bs, sumREPref_m79 (n + 1) bs = headRE_m79 bs + sumREPref_m79 n (rotateOne bs) := by
  induction n with | zero => intro _; simp [sumREPref_m79, rotateBlocks] | succ n ih => intro bs; change sumREPref_m79 (n + 1) bs + headRE_m79 (rotateBlocks (n + 1) bs) = _; rw [ih bs]; have : rotateBlocks (n + 1) bs = rotateBlocks n (rotateOne bs) := rfl; rw [this, Nat.add_assoc]; rfl
private theorem sumREPref_eq_aux_m79 (xs : List Block) : ∀ ys, sumREPref_m79 xs.length (xs ++ ys) = sumRE xs := by
  induction xs with | nil => intro _; simp [sumREPref_m79, sumRE] | cons b r ih => intro ys; change sumREPref_m79 (r.length + 1) (b :: (r ++ ys)) = (b.r + b.e) + sumRE r; rw [sumREPref_shift_m79]; simp only [headRE_m79, rotateOne]; rw [List.append_assoc r ys [b], ih (ys ++ [b])]
private theorem sumR_sumRE_waveSum_eq_of_blockRE_eq_m79 : ∀ (bs₁ bs₂ : List Block), blockRE bs₁ = blockRE bs₂ → sumR bs₁ = sumR bs₂ ∧ sumRE bs₁ = sumRE bs₂ ∧ waveSum bs₁ = waveSum bs₂
  | [], [] => fun _ => ⟨rfl, rfl, rfl⟩ | [], _ :: _ => fun h => by simp [blockRE] at h | _ :: _, [] => fun h => by simp [blockRE] at h
  | x₁ :: r₁, x₂ :: r₂ => fun h => by simp only [blockRE, List.map_cons, List.cons.injEq, Prod.mk.injEq] at h; rcases h with ⟨⟨hr, he⟩, ht⟩; rcases sumR_sumRE_waveSum_eq_of_blockRE_eq_m79 r₁ r₂ ht with ⟨h1, h2, h3⟩; exact ⟨by simp [sumR, hr, h1], by simp [sumRE, hr, he, h2], by simp [waveSum, hr, he, h1, h3]⟩
private theorem rot_nil_id_m79 (r e : Nat) (hlt : 3 ^ r < 2 ^ (r + e)) : 2 ^ (e + r) * (2 ^ e - 1) + (2 ^ (r + e) - 3 ^ r) = 3 ^ r * (2 ^ e - 1) + 2 ^ e * (2 ^ (r + e) - 3 ^ r) := by
  have h2e : 1 ≤ 2 ^ e := Nat.pow_pos (by decide); have hA := Nat.le_mul_of_pos_right (2 ^ (r + e)) h2e; have hC := Nat.le_mul_of_pos_right (3 ^ r) h2e; have hBC := Nat.mul_le_mul_left (2 ^ e) (Nat.le_of_lt hlt)
  have hL : (2 ^ (e + r) * (2 ^ e - 1) + (2 ^ (r + e) - 3 ^ r)) + 3 ^ r = 2 ^ (r + e) * 2 ^ e := (by rw [show e + r = r + e by omega, Nat.mul_sub_left_distrib, Nat.mul_one, Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt hlt), Nat.sub_add_cancel hA])
  have hR : (3 ^ r * (2 ^ e - 1) + 2 ^ e * (2 ^ (r + e) - 3 ^ r)) + 3 ^ r = 2 ^ (r + e) * 2 ^ e := (by rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.mul_one, Nat.add_comm (3 ^ r * 2 ^ e - 3 ^ r), Nat.add_assoc, Nat.sub_add_cancel hC, Nat.mul_comm (2 ^ e) (3 ^ r), Nat.sub_add_cancel (by rw [Nat.mul_comm (3 ^ r) (2 ^ e)]; exact hBC), Nat.mul_comm])
  exact Nat.add_right_cancel (hL.trans hR.symm)

/-- Universal properties of `D`-scaled glued `ℚ_{>0} ∩ ℤ_{(2)}^×` chains and exact `D ∣ W` separation. -/
theorem glued_rational_chain_universal_properties (b0 : Block) (bs : List Block)
    (hall : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e) (hlt : 3 ^ sumR (b0 :: bs) < 2 ^ sumRE (b0 :: bs)) :
    let chain := b0 :: bs; let S := sumR chain; let k := sumRE chain; let D := 2 ^ k - 3 ^ S; let m := chain.length
    (1 ≤ D ∧ D % 2 = 1 ∧ D % 3 ≠ 0) ∧ (∀ j, 1 ≤ rotU j chain ∧ rotU j chain % 2 = 1) ∧ (∀ j, let cur := (rotateBlocks j chain).headD b0; 2 ^ cur.r * rotU j chain = D + rotX j chain) ∧
    (∀ j, let cur := (rotateBlocks j chain).headD b0; let nxt := (rotateBlocks (j + 1) chain).headD b0; 2 ^ (cur.e + nxt.r) * rotU (j + 1) chain + D = 3 ^ cur.r * rotU j chain + 2 ^ cur.e * D) ∧
    (∀ j w, let cur := (rotateBlocks j chain).headD b0; 1 ≤ w → w ≤ cur.r → (3 ^ w ∣ rotU (j + 1) chain ↔ 2 * 3 ^ (w - 1) ∣ cur.e)) ∧
    (2 ^ k * listProdNat ((List.range m).map (fun j => rotU j chain)) = listProdNat ((List.range m).map (fun j => let cur := (rotateBlocks j chain).headD b0; 3 ^ cur.r * rotU j chain + (2 ^ cur.e - 1) * D))) ∧
    ((∀ j, D ∣ rotU j chain) ↔ D ∣ waveSum chain) ∧ ((¬ D ∣ waveSum chain) → ∀ c0 crest, blockRE (c0 :: crest) = blockRE chain → (∀ c ∈ c0 :: crest, 1 ≤ c.u) → ¬ ValidChain (c0 :: crest) c0.r c0.u) ∧
    (D < waveSum chain → D ∣ waveSum chain → ∃ x₀, 2 ≤ x₀ ∧ x₀ % 2 = 1 ∧ iterT k x₀ = x₀) := by
  intro chain S k D m; have hS_pos : 1 ≤ S := (by have := (hall b0 (List.mem_cons_self _ _)).1; dsimp only [S, chain]; change 1 ≤ b0.r + sumR bs; omega)
  have hk_pos : 1 ≤ k := Nat.le_trans hS_pos (sumR_le_sumRE_m79 chain)
  have hD_props : 1 ≤ D ∧ D % 2 = 1 ∧ D % 3 ≠ 0 := (by
    have h2e : 2 ^ k % 2 = 0 := (by rw [show k = (k - 1) + 1 by omega, Nat.pow_succ]; omega); have h3m : 3 ^ S % 3 = 0 := (by rw [show S = (S - 1) + 1 by omega, Nat.pow_succ]; omega)
    have hsum : D + 3 ^ S = 2 ^ k := Nat.sub_add_cancel (Nat.le_of_lt hlt); have hmod2 : (D + 3 ^ S) % 2 = 0 := (by rw [hsum]; exact h2e)
    rw [Nat.add_mod, pow3_odd_m79 S] at hmod2; have hmod3 : (D + 3 ^ S) % 3 = 2 ^ k % 3 := (by rw [hsum])
    rw [Nat.add_mod, h3m, Nat.add_zero, Nat.mod_mod] at hmod3; have h2n3 := pow2_not_dvd3_m79 k; have := Nat.mod_lt D (by decide : 0 < 2); refine ⟨by dsimp only [D]; omega, by omega, by omega⟩)
  have hU_props : ∀ j, 1 ≤ rotU j chain ∧ rotU j chain % 2 = 1 := fun j => by obtain ⟨c0, crest, hrot⟩ := rotateBlocks_nonempty j b0 bs; simpa [rotU, hrot] using chainDelta_pos_and_odd crest c0 (fun b hb => by rw [← hrot, mem_rotateBlocks_m79] at hb; exact hall b hb)
  have hWave_id : ∀ j, let cur := (rotateBlocks j chain).headD b0; 2 ^ cur.r * rotU j chain = D + rotX j chain := fun j => by
    obtain ⟨c0, crest, hrot⟩ := rotateBlocks_nonempty j b0 bs; have hm := m_block_wave_sum_identity crest c0
    rw [show sumR (c0 :: crest) = S by rw [← hrot]; exact sumR_rotateBlocks j chain, show sumRE (c0 :: crest) = k by rw [← hrot]; exact sumRE_rotateBlocks j chain] at hm; simp only [rotU, rotX, hrot, List.headD_cons]; dsimp only [D]; omega
  have hRot_id : ∀ j, let cur := (rotateBlocks j chain).headD b0; let nxt := (rotateBlocks (j + 1) chain).headD b0; 2 ^ (cur.e + nxt.r) * rotU (j + 1) chain + D = 3 ^ cur.r * rotU j chain + 2 ^ cur.e * D := fun j => by
    obtain ⟨c0, crest, hrot⟩ := rotateBlocks_nonempty j b0 bs; have hrot1 : rotateBlocks (j + 1) chain = rotateOne (c0 :: crest) := (by rw [rotateBlocks_succ_m79, hrot])
    have hSR : sumR (c0 :: crest) = S := (by rw [← hrot]; exact sumR_rotateBlocks j chain); have hSRE : sumRE (c0 :: crest) = k := (by rw [← hrot]; exact sumRE_rotateBlocks j chain)
    cases crest with
    | nil => have hk_eq : k = c0.r + c0.e := (by simpa [sumRE] using hSRE.symm); have hS_eq : S = c0.r := (by simpa [sumR] using hSR.symm)
             simp only [rotU, hrot, hrot1, rotateOne, List.nil_append, List.headD_cons]; change 2 ^ (c0.e + c0.r) * (2 ^ c0.e - 1) + D = 3 ^ c0.r * (2 ^ c0.e - 1) + 2 ^ c0.e * D; dsimp only [D]; rw [hk_eq, hS_eq]; exact rot_nil_id_m79 c0.r c0.e (by rw [← hk_eq, ← hS_eq]; exact hlt)
    | cons c1 tl =>
      have hmi := m_block_rotation_identity c0 c1 tl; rw [hSR, hSRE] at hmi; simp only [rotU, hrot, hrot1, rotateOne, List.cons_append, List.headD_cons]
      have h2e : 1 ≤ 2 ^ c0.e := Nat.pow_pos (by decide); have hsum : D + 3 ^ S = 2 ^ k := Nat.sub_add_cancel (Nat.le_of_lt hlt)
      have hD_sub : D * (2 ^ c0.e - 1) + D = 2 ^ c0.e * D := (by rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_comm D (2 ^ c0.e)]; exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left D h2e))
      have h2k_d : 2 ^ k * (2 ^ c0.e - 1) + D = 2 ^ c0.e * D + 3 ^ S * (2 ^ c0.e - 1) := (by rw [← hsum, Nat.add_mul, Nat.add_assoc, Nat.add_comm (3 ^ S * _), ← Nat.add_assoc, hD_sub])
      have heq1 : (2 ^ (c0.e + c1.r) * chainDelta (c1 :: tl ++ [c0]) + D) + 3 ^ S * (2 ^ c0.e - 1) = (3 ^ c0.r * chainDelta (c0 :: c1 :: tl) + 2 ^ k * (2 ^ c0.e - 1)) + D := (by rw [← hmi]; ac_rfl)
      have heq2 : (3 ^ c0.r * chainDelta (c0 :: c1 :: tl) + 2 ^ k * (2 ^ c0.e - 1)) + D = (3 ^ c0.r * chainDelta (c0 :: c1 :: tl) + 2 ^ c0.e * D) + 3 ^ S * (2 ^ c0.e - 1) := (by rw [Nat.add_assoc, h2k_d]; ac_rfl)
      exact Nat.add_right_cancel (heq1.trans heq2)
  have hVLTE : ∀ j w, let cur := (rotateBlocks j chain).headD b0; 1 ≤ w → w ≤ cur.r → (3 ^ w ∣ rotU (j + 1) chain ↔ 2 * 3 ^ (w - 1) ∣ cur.e) := (by
    intro j w cur hw1 hwr; obtain ⟨c0, crest, hrot⟩ := rotateBlocks_nonempty j b0 bs; have he_pos : 1 ≤ cur.e := (by dsimp only [cur]; rw [hrot]; exact (hall c0 (by rw [← mem_rotateBlocks_m79 j, hrot]; exact List.mem_cons_self _ _)).2)
    have hrot_j := hRot_id j; dsimp only at hrot_j; have hD_sub : (2 ^ cur.e - 1) * D + D = 2 ^ cur.e * D := (by rw [Nat.mul_sub_right_distrib, Nat.one_mul]; exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left D (Nat.pow_pos (by decide))))
    have hrel : 2 ^ (cur.e + ((rotateBlocks (j + 1) chain).headD b0).r) * rotU (j + 1) chain = 3 ^ cur.r * rotU j chain + (2 ^ cur.e - 1) * D := Nat.add_right_cancel (by rw [hrot_j, Nat.add_assoc, hD_sub])
    have h3r_dvd : 3 ^ w ∣ 3 ^ cur.r * rotU j chain := (by rw [show cur.r = w + (cur.r - w) by omega, Nat.pow_add]; exact ⟨3 ^ (cur.r - w) * rotU j chain, by ac_rfl⟩)
    have hiff1 : 3 ^ w ∣ rotU (j + 1) chain ↔ 3 ^ w ∣ (2 ^ cur.e - 1) * D := Iff.intro
      (fun hd => by have hm1 := Nat.dvd_trans hd (Nat.dvd_mul_left (rotU (j + 1) chain) (2 ^ (cur.e + ((rotateBlocks (j + 1) chain).headD b0).r))); rw [hrel] at hm1; rcases hm1 with ⟨x, hx⟩; rcases h3r_dvd with ⟨y, hy⟩; have hsub : (2 ^ cur.e - 1) * D = 3 ^ w * x - 3 ^ w * y := (by rw [← hx, ← hy, Nat.add_sub_cancel_left]); exact ⟨x - y, by rw [Nat.mul_sub_left_distrib (3 ^ w) x y, hsub]⟩)
      (fun hd => by have hm1 : 3 ^ w ∣ 2 ^ (cur.e + ((rotateBlocks (j + 1) chain).headD b0).r) * rotU (j + 1) chain := (by rw [hrel]; exact Nat.dvd_add h3r_dvd hd); rw [Nat.mul_comm] at hm1; exact pow3_dvd_of_dvd_mul_coprime3_m79 (pow2_not_dvd3_m79 _) w _ hm1)
    exact hiff1.trans ((Iff.intro (pow3_dvd_of_dvd_mul_coprime3_m79 hD_props.2.2 w _) (fun hd => Nat.dvd_trans hd ⟨D, rfl⟩)).trans (pow3_dvd_pow2_sub_one_iff_m79 hw1 he_pos)))
  have hProd : 2 ^ k * listProdNat ((List.range m).map (fun j => rotU j chain)) = listProdNat ((List.range m).map (fun j => let cur := (rotateBlocks j chain).headD b0; 3 ^ cur.r * rotU j chain + (2 ^ cur.e - 1) * D)) := (by
    have hpref : ∀ n, 2 ^ (sumREPref_m79 n chain + ((rotateBlocks n chain).headD b0).r) * (listProdNat ((List.range n).map (fun j => rotU j chain)) * rotU n chain) = 2 ^ b0.r * rotU 0 chain * listProdNat ((List.range n).map (fun j => let cur := (rotateBlocks j chain).headD b0; 3 ^ cur.r * rotU j chain + (2 ^ cur.e - 1) * D)) := fun n => by
      induction n with | zero => simp [sumREPref_m79, rotateBlocks, listProdNat, chain, List.headD_cons, Nat.mul_comm] | succ n ih =>
        obtain ⟨c0, crest, hrot⟩ := rotateBlocks_nonempty n b0 bs; have hrot_n := hRot_id n; dsimp only at hrot_n
        have hD_sub : (2 ^ ((rotateBlocks n chain).headD b0).e - 1) * D + D = 2 ^ ((rotateBlocks n chain).headD b0).e * D := (by rw [Nat.mul_sub_right_distrib, Nat.one_mul]; exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left D (Nat.pow_pos (by decide))))
        have hstep_n : 2 ^ (((rotateBlocks n chain).headD b0).e + ((rotateBlocks (n + 1) chain).headD b0).r) * rotU (n + 1) chain = 3 ^ ((rotateBlocks n chain).headD b0).r * rotU n chain + (2 ^ ((rotateBlocks n chain).headD b0).e - 1) * D := Nat.add_right_cancel (by rw [hrot_n, Nat.add_assoc, hD_sub])
        have hpref_succ : sumREPref_m79 (n + 1) chain = sumREPref_m79 n chain + (((rotateBlocks n chain).headD b0).r + ((rotateBlocks n chain).headD b0).e) := (by simp only [sumREPref_m79, hrot, List.headD_cons, headRE_m79])
        rw [List.range_succ, List.map_append, List.map_append, listProdNat_append, listProdNat_append]; simp only [List.map_cons, List.map_nil, listProdNat, Nat.mul_one, hpref_succ]
        have hexp : sumREPref_m79 n chain + (((rotateBlocks n chain).headD b0).r + ((rotateBlocks n chain).headD b0).e) + ((rotateBlocks (n + 1) chain).headD b0).r = (sumREPref_m79 n chain + ((rotateBlocks n chain).headD b0).r) + (((rotateBlocks n chain).headD b0).e + ((rotateBlocks (n + 1) chain).headD b0).r) := (by omega)
        have heq1 : 2 ^ (sumREPref_m79 n chain + (((rotateBlocks n chain).headD b0).r + ((rotateBlocks n chain).headD b0).e) + ((rotateBlocks (n + 1) chain).headD b0).r) * (listProdNat ((List.range n).map (fun j => rotU j chain)) * rotU n chain * rotU (n + 1) chain) = (2 ^ (sumREPref_m79 n chain + ((rotateBlocks n chain).headD b0).r) * (listProdNat ((List.range n).map (fun j => rotU j chain)) * rotU n chain)) * (2 ^ (((rotateBlocks n chain).headD b0).e + ((rotateBlocks (n + 1) chain).headD b0).r) * rotU (n + 1) chain) := (by rw [hexp, Nat.pow_add]; ac_rfl)
        rw [heq1, ih, hstep_n]; ac_rfl
    have hm_eq := hpref m; have hsum_k : sumREPref_m79 m chain = k := (by have h := sumREPref_eq_aux_m79 chain []; simpa [m] using h)
    have hrot_m : rotU m chain = rotU 0 chain := (by dsimp only [rotU]; rw [rotateBlocks_self_length chain]; rfl)
    rw [hsum_k, rotateBlocks_self_length chain, List.headD_cons, hrot_m] at hm_eq
    have hre : 2 ^ (k + b0.r) * (listProdNat ((List.range m).map (fun j => rotU j chain)) * rotU 0 chain) = (2 ^ b0.r * rotU 0 chain) * (2 ^ k * listProdNat ((List.range m).map (fun j => rotU j chain))) := (by rw [Nat.pow_add]; ac_rfl)
    rw [hre] at hm_eq; exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.pow_pos (by decide)) (hU_props 0).1) hm_eq)
  refine ⟨hD_props, hU_props, hWave_id, hRot_id, hVLTE, hProd, ⟨fun hj => (waveSum_dvd_iff_chainDelta_dvd b0 bs hS_pos hlt).mpr (hj 0), fun hW j => (m_block_divisibility_rotate_iff j b0 bs hS_pos hlt).mp ((waveSum_dvd_iff_chainDelta_dvd b0 bs hS_pos hlt).mp hW)⟩,
    fun hndvd c0 crest hre hcu hval => by have heq := sumR_sumRE_waveSum_eq_of_blockRE_eq_m79 (c0 :: crest) chain hre; have hcyc := m_block_wave_sum_cycle_eq c0 crest (hcu c0 (List.mem_cons_self _ _)) hval; rw [heq.1, heq.2.1, heq.2.2] at hcyc; dsimp only [S, k, D] at *; have hle : 3 ^ sumR chain * (2 ^ c0.r * c0.u - 1) ≤ 2 ^ sumRE chain * (2 ^ c0.r * c0.u - 1) := Nat.mul_le_mul_right _ (Nat.le_of_lt hlt); exact hndvd ⟨2 ^ c0.r * c0.u - 1, by rw [Nat.mul_sub_right_distrib]; omega⟩,
    fun hgt hdvd => by have hrec := waveSum_dvd_reconstructs_cycle b0 bs hall hlt hdvd; have hmul : D * (waveSum chain / D) = waveSum chain := Nat.mul_div_cancel' hdvd; refine ⟨waveSum chain / D, ?_, hrec.2.1, hrec.2.2⟩; by_cases h1 : waveSum chain / D ≤ 1; { have : D * (waveSum chain / D) ≤ D * 1 := Nat.mul_le_mul_left D h1; omega }; omega⟩

theorem waveSum_swap_BA_AB (pref suff : List Block) :
    sumR (pref ++ [blockB, blockA] ++ suff) = sumR (pref ++ [blockA, blockB] ++ suff) ∧ sumRE (pref ++ [blockB, blockA] ++ suff) = sumRE (pref ++ [blockA, blockB] ++ suff) ∧
    waveSum (pref ++ [blockB, blockA] ++ suff) = waveSum (pref ++ [blockA, blockB] ++ suff) + 6 * 2 ^ sumRE pref * 3 ^ sumR suff := by
  have hBA : sumR [blockB, blockA] = 3 ∧ sumRE [blockB, blockA] = 5 ∧ waveSum [blockB, blockA] = 29 := ⟨by decide, by decide, by decide⟩; have hAB : sumR [blockA, blockB] = 3 ∧ sumRE [blockA, blockB] = 5 ∧ waveSum [blockA, blockB] = 23 := ⟨by decide, by decide, by decide⟩
  refine ⟨by simp only [sumR_append_m79, hBA.1, hAB.1], by simp only [sumRE_append_m79, hBA.2.1, hAB.2.1], ?_⟩; simp only [List.append_assoc, waveSum_append, sumR_append_m79, hBA.1, hBA.2.1, hBA.2.2, hAB.1, hAB.2.1, hAB.2.2]; rw [Nat.mul_add, Nat.mul_add, show (29 : Nat) = 23 + 6 by decide, Nat.mul_add, Nat.mul_add]; ac_rfl

theorem waveSum_swap_8frame (pref suff : List Block) (hpref : sumRE pref = 16) :
    waveSum (pref ++ [blockB, blockA] ++ suff) = waveSum (pref ++ [blockA, blockB] ++ suff) + 2 ^ 17 * 3 ^ (sumR suff + 1) := by
  have hs := (waveSum_swap_BA_AB pref suff).2.2; rw [hpref] at hs; have hmul : 6 * 2 ^ 16 * 3 ^ sumR suff = 2 ^ 17 * 3 ^ (sumR suff + 1) := (by rw [Nat.pow_succ 3, show (6 : Nat) = 2 * 3 by decide, show (2 : Nat) ^ 17 = 2 * 2 ^ 16 by rw [Nat.pow_succ, Nat.mul_comm]]; ac_rfl); rw [hmul] at hs; exact hs

theorem paired_swap_non_dvd_of_D (pref suff : List Block) {k S : Nat} (hS : 2 ≤ S) (hlt : 3 ^ S < 2 ^ k)
    (hR : sumR (pref ++ [blockB, blockA] ++ suff) = S) (hRE : sumRE (pref ++ [blockB, blockA] ++ suff) = k) :
    let D := 2 ^ k - 3 ^ S; let bs := selectNonDvd D (pref ++ [blockB, blockA] ++ suff) (pref ++ [blockA, blockB] ++ suff); 5 ≤ D ∧ D % 2 = 1 ∧ D % 3 ≠ 0 ∧ ¬ (D ∣ waveSum bs) := by
  intro D bs; have hk3 : 3 ≤ k := (by rcases Nat.lt_or_ge k 3 with hk | hk; { have h2k4 : 2 ^ k ≤ 4 := (by match k with | 0 => decide | 1 => decide | 2 => decide | _ + 3 => omega); have : 3 ^ 2 ≤ 3 ^ S := Nat.pow_le_pow_right (by decide) hS; omega }; exact hk)
  have hsum : D + 3 ^ S = 2 ^ k := Nat.sub_add_cancel (Nat.le_of_lt hlt); have h2k8 : 2 ^ k % 8 = 0 := (by rw [show k = (k - 3) + 3 by omega, Nat.pow_add]; omega)
  have h3S8 : 3 ^ S % 8 = 1 ∨ 3 ^ S % 8 = 3 := (by clear hlt hR hRE hS hk3 h2k8 hsum D bs; induction S with | zero => left; decide | succ s ih => rcases ih with h | h <;> rw [Nat.pow_succ, Nat.mul_mod, h] <;> omega)
  have hD_ge5 : 5 ≤ D := (by have hm8 : (D + 3 ^ S) % 8 = 0 := (by rw [hsum]; exact h2k8); rw [Nat.add_mod] at hm8; have := Nat.mod_lt D (by decide : 0 < 8); rcases h3S8 with h | h <;> rw [h] at hm8 <;> omega)
  have hD_odd : D % 2 = 1 := (by have h2e : 2 ^ k % 2 = 0 := (by rw [show k = (k - 1) + 1 by omega, Nat.pow_succ]; omega); have hm2 : (D + 3 ^ S) % 2 = 0 := (by rw [hsum]; exact h2e); rw [Nat.add_mod, pow3_odd_m79 S] at hm2; have := Nat.mod_lt D (by decide : 0 < 2); omega)
  have hD_n3 : D % 3 ≠ 0 := (by have h3m : 3 ^ S % 3 = 0 := (by rw [show S = (S - 1) + 1 by omega, Nat.pow_succ]; omega); have hm3 : (D + 3 ^ S) % 3 = 2 ^ k % 3 := (by rw [hsum]); rw [Nat.add_mod, h3m, Nat.add_zero, Nat.mod_mod] at hm3; have := pow2_not_dvd3_m79 k; omega)
  refine ⟨hD_ge5, hD_odd, hD_n3, ?_⟩; dsimp only [bs, selectNonDvd]; by_cases h0 : waveSum (pref ++ [blockB, blockA] ++ suff) % D = 0
  · rw [if_pos h0]; intro hd1; have hd0 := Nat.dvd_of_mod_eq_zero h0; rw [(waveSum_swap_BA_AB pref suff).2.2] at hd0; rcases hd0 with ⟨x, hx⟩; rcases hd1 with ⟨y, hy⟩
    have hmul6 : 2 ^ (sumRE pref + 1) * (3 ^ (sumR suff + 1) * 1) = 6 * 2 ^ sumRE pref * 3 ^ sumR suff := (by rw [Nat.pow_succ 2, Nat.pow_succ 3, show (6 : Nat) = 2 * 3 by decide]; ac_rfl)
    have hdiv : D ∣ 2 ^ (sumRE pref + 1) * (3 ^ (sumR suff + 1) * 1) := ⟨x - y, by rw [Nat.mul_sub_left_distrib, hmul6]; omega⟩
    have := Nat.le_of_dvd (by decide) (dvd_of_dvd_pow3_mul_m79 hD_n3 (sumR suff + 1) 1 (dvd_of_dvd_pow2_mul_m79 hD_odd (sumRE pref + 1) _ hdiv)); omega
  · rw [if_neg h0]; intro hd0; exact h0 (Nat.mod_eq_zero_of_dvd hd0)

private theorem least_witness_m79 (P : Nat → Prop) : (∃ t, 1 ≤ t ∧ P t) → ∃ t₀, 1 ≤ t₀ ∧ P t₀ ∧ (∀ s, 1 ≤ s → s < t₀ → ¬ P s) := by
  rintro ⟨t, ht1, hPt⟩; induction t using Nat.strongRecOn with | _ t ih => by_cases hprev : ∃ s, 1 ≤ s ∧ s < t ∧ P s; { rcases hprev with ⟨s, hs1, hst, hPs⟩; exact ih s hst hs1 hPs }; exact ⟨t, ht1, hPt, fun s hs1 hst hPs => hprev ⟨s, hs1, hst, hPs⟩⟩

private theorem farey_flip_step_m79 {A₁ B₁ A₂ B₂ : Nat} (h1 : A₁ < B₁) (h2 : B₂ < A₂) (h1pos : 1 ≤ A₁) (h2pos : 1 ≤ B₂) (hne : ∀ s, A₂ * A₁ ^ s ≠ B₂ * B₁ ^ s) :
    ∃ t₀, 1 ≤ t₀ ∧ B₂ * B₁ ^ (t₀ - 1) < A₂ * A₁ ^ (t₀ - 1) ∧ A₂ * A₁ ^ t₀ < B₂ * B₁ ^ t₀ := by
  let t := A₂ * A₁; have ht1 : 1 ≤ t := Nat.mul_pos (by omega) h1pos
  have hend : A₂ * A₁ ^ t < B₂ * B₁ ^ t := (by
    have hb := Nat.le_trans (bernoulli_mul_ge_m79 A₁ 1 t ht1) (Nat.pow_le_pow_left h1 t)
    have hpow : A₁ ^ t = A₁ ^ (t - 1) * A₁ := (by rw [← Nat.pow_succ]; congr 1; omega)
    have ht_mul : t * 1 * A₁ ^ (t - 1) = A₂ * A₁ ^ t := (by rw [Nat.mul_one, hpow]; dsimp only [t]; ac_rfl)
    have hB : B₁ ^ t ≤ B₂ * B₁ ^ t := Nat.le_mul_of_pos_left _ h2pos; have hpos : 1 ≤ A₁ ^ t := Nat.pow_pos h1pos; omega)
  obtain ⟨t₀, ht₀1, ht₀_lt, ht₀_min⟩ := least_witness_m79 (fun s => A₂ * A₁ ^ s < B₂ * B₁ ^ s) ⟨t, ht1, hend⟩
  have hprev : B₂ * B₁ ^ (t₀ - 1) < A₂ * A₁ ^ (t₀ - 1) := (by cases t₀ with | zero => omega | succ s => cases s with | zero => simpa using h2 | succ s' => have hnot := ht₀_min (s' + 1) (by omega) (by omega); have hne' := hne (s' + 1); rw [show (s' + 1 + 1) - 1 = s' + 1 by rfl]; omega)
  exact ⟨t₀, ht₀1, hprev, ht₀_lt⟩

private theorem farey_reach_S_ge_and_S_lt_qL (M : Nat) : ∃ pL qL pU qU, FareyBracket pL qL pU qU ∧ 1636 ≤ qU ∧ M ≤ qU ∧ qU < qL := by
  let M_tgt := max M 1636; have hm := farey_milestone_1636
  have hneq : ∀ pL qL pU qU, FareyBracket pL qL pU qU → 2 ≤ qU → qL ≠ qU := fun pL qL pU qU hfb hq2 heq => by
    have hdet := hfb.hdet; rw [heq] at hdet; have hle : pL ≤ pU := (by rcases Nat.lt_or_ge pU pL with hbad | hok; { have := Nat.mul_le_mul_right qU (by omega : pU + 1 ≤ pL); rw [Nat.add_mul, Nat.one_mul] at this; omega }; exact hok)
    have h1 : (pU - pL) * qU = 1 := (by rw [Nat.mul_sub_right_distrib]; omega); cases hd : pU - pL with | zero => rw [hd, Nat.zero_mul] at h1; omega | succ d => rw [hd] at h1; have := Nat.le_mul_of_pos_left qU (by omega : 0 < d + 1); omega
  have hne23 : ∀ a b : Nat, 1 ≤ b → 2 ^ a ≠ 3 ^ b := fun a b hb h => by have h3d : 3 ∣ 3 ^ b := (by rw [show b = (b - 1) + 1 by omega, Nat.pow_succ]; exact Nat.dvd_mul_left 3 _); rw [← h] at h3d; exact pow2_not_dvd3_m79 a (Nat.dvd_iff_mod_eq_zero.mp h3d)
  have hstep : ∀ pL qL pU qU, FareyBracket pL qL pU qU → 665 ≤ qL → 971 ≤ qU → ∃ pL' qL' pU' qU', FareyBracket pL' qL' pU' qU' ∧ 665 ≤ qL' ∧ 971 ≤ qU' ∧ min qL qU < min qL' qU' ∧ (qL < qU → qU ≤ qU' ∧ qU' < qL') := fun pL qL pU qU hfb hqL hqU => by
    have hne := hneq pL qL pU qU hfb (by omega); by_cases hq_lt : qL < qU
    · obtain ⟨t₀, ht₀, hprev, hlt⟩ := farey_flip_step_m79 hfb.hL hfb.hU (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)) (fun s => by rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_mul, ← Nat.pow_add]; exact hne23 _ _ (by omega))
      let pU' := pU + (t₀ - 1) * pL; let qU' := qU + (t₀ - 1) * qL; let pL' := pL + pU'; let qL' := qL + qU'
      have hU' : 3 ^ qU' < 2 ^ pU' := (by rw [Nat.pow_add, Nat.mul_comm (t₀ - 1), Nat.pow_mul, Nat.pow_add, Nat.mul_comm (t₀ - 1), Nat.pow_mul]; exact hprev)
      have hL' : 2 ^ pL' < 3 ^ qL' := (by have ht0 : (t₀ - 1) + 1 = t₀ := (by omega); have hp : pL' = pU + t₀ * pL := (by dsimp only [pL', pU']; rw [← show (t₀ - 1) * pL + 1 * pL = t₀ * pL by rw [← Nat.add_mul, ht0]]; ac_rfl); have hq : qL' = qU + t₀ * qL := (by dsimp only [qL', qU']; rw [← show (t₀ - 1) * qL + 1 * qL = t₀ * qL by rw [← Nat.add_mul, ht0]]; ac_rfl); rw [hp, hq, Nat.pow_add, Nat.mul_comm t₀, Nat.pow_mul, Nat.pow_add, Nat.mul_comm t₀, Nat.pow_mul]; exact hlt)
      have hdet' : pU' * qL' = pL' * qU' + 1 := (by have hdet0 : pU' * qL = pL * qU' + 1 := (by dsimp only [pU', qU']; rw [Nat.add_mul, Nat.mul_add, hfb.hdet, show (t₀ - 1) * pL * qL = pL * ((t₀ - 1) * qL) by ac_rfl]; omega); rw [Nat.mul_add pU' qL qU', hdet0, Nat.add_mul pL pU' qU']; omega)
      exact ⟨pL', qL', pU', qU', ⟨by omega, by omega, hL', hU', hdet'⟩, by omega, by omega, Nat.lt_min.mpr ⟨by dsimp only [qL']; omega, by dsimp only [qU']; omega⟩, fun _ => ⟨by dsimp only [qU']; omega, by dsimp only [qL']; omega⟩⟩
    · obtain ⟨t₀, ht₀, hprev, hlt⟩ := farey_flip_step_m79 hfb.hU hfb.hL (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)) (fun s => by rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_mul, ← Nat.pow_add]; exact (hne23 _ _ (by omega)).symm)
      let pL' := pL + (t₀ - 1) * pU; let qL' := qL + (t₀ - 1) * qU; let pU' := pL' + pU; let qU' := qL' + qU
      have hL' : 2 ^ pL' < 3 ^ qL' := (by rw [Nat.pow_add, Nat.mul_comm (t₀ - 1), Nat.pow_mul, Nat.pow_add, Nat.mul_comm (t₀ - 1), Nat.pow_mul]; exact hprev)
      have hU' : 3 ^ qU' < 2 ^ pU' := (by have ht0 : (t₀ - 1) + 1 = t₀ := (by omega); have hp : pU' = pL + t₀ * pU := (by dsimp only [pU', pL']; rw [← show (t₀ - 1) * pU + 1 * pU = t₀ * pU by rw [← Nat.add_mul, ht0]]; ac_rfl); have hq : qU' = qL + t₀ * qU := (by dsimp only [qU', qL']; rw [← show (t₀ - 1) * qU + 1 * qU = t₀ * qU by rw [← Nat.add_mul, ht0]]; ac_rfl); rw [hp, hq, Nat.pow_add, Nat.mul_comm t₀, Nat.pow_mul, Nat.pow_add, Nat.mul_comm t₀, Nat.pow_mul]; exact hlt)
      have hdet' : pU' * qL' = pL' * qU' + 1 := (by have hdet0 : pU * qL' = pL' * qU + 1 := (by dsimp only [pL', qL']; rw [Nat.mul_add, Nat.add_mul, hfb.hdet, show pU * ((t₀ - 1) * qU) = (t₀ - 1) * pU * qU by ac_rfl]; omega); rw [Nat.add_mul pL' pU qL', hdet0, Nat.mul_add pL' qL' qU]; omega)
      exact ⟨pL', qL', pU', qU', ⟨by omega, by omega, hL', hU', hdet'⟩, by omega, by omega, Nat.lt_min.mpr ⟨by dsimp only [qL']; omega, by dsimp only [qU', qL']; omega⟩, fun h => absurd h (by omega)⟩
  have hreach : ∀ d pL qL pU qU, FareyBracket pL qL pU qU → 665 ≤ qL → 971 ≤ qU → M_tgt - min qL qU ≤ d → ∃ pL' qL' pU' qU', FareyBracket pL' qL' pU' qU' ∧ 665 ≤ qL' ∧ 971 ≤ qU' ∧ M_tgt ≤ min qL' qU' := by
    intro d; induction d with | zero => intro pL qL pU qU hfb h1 h2 hd; exact ⟨pL, qL, pU, qU, hfb, h1, h2, by omega⟩ | succ d ih =>
      intro pL qL pU qU hfb h1 h2 hd; by_cases hdone : M_tgt ≤ min qL qU; { exact ⟨pL, qL, pU, qU, hfb, h1, h2, hdone⟩ }; obtain ⟨pL', qL', pU', qU', hfb', h1', h2', _, _⟩ := hstep pL qL pU qU hfb h1 h2; exact ih pL' qL' pU' qU' hfb' h1' h2' (by omega)
  obtain ⟨pL, qL, pU, qU, hfb, h1, h2, hge⟩ := hreach (M_tgt - min 665 971) 1054 665 1539 971 hm.bracket (by decide) (by decide) (Nat.le_refl _)
  by_cases hltq : qU < qL; { exact ⟨pL, qL, pU, qU, hfb, by omega, by omega, hltq⟩ }
  have hqL_lt : qL < qU := (by have := hneq pL qL pU qU hfb (by omega); omega); obtain ⟨pL', qL', pU', qU', hfb', _, _, _, himp⟩ := hstep pL qL pU qU hfb h1 h2; rcases himp hqL_lt with ⟨hqU_le, hltq'⟩; exact ⟨pL', qL', pU', qU', hfb', by omega, by omega, hltq'⟩

private theorem poly_lt_pow_base_m79 {B_base : Nat} (hB : 3 ≤ B_base) (K_const P_exp : Nat) : ∃ S₀ : Nat, 10 ≤ S₀ ∧ ∀ S : Nat, S₀ ≤ S → K_const * S ^ P_exp < B_base ^ S := by
  let P1 := max P_exp 1; let B := max K_const 1 * (4 * P1) ^ P1; let S₀ := max (8 * B + 1) 10; refine ⟨S₀, by dsimp only [S₀]; omega, fun S hS => ?_⟩
  have hS_pos : 1 ≤ S := (by dsimp only [S₀] at hS; omega); have hpow2_gt : ∀ a : Nat, a < 2 ^ a := fun a => by induction a with | zero => decide | succ a ih => have := Nat.pow_pos (by decide : 0 < 2) (n := a); rw [Nat.pow_succ]; omega
  have hpow_le : S ^ P_exp ≤ (4 * P1) ^ P1 * 2 ^ (S / 4) := (by
    let u := S / (4 * P1); have hP1_pos : 1 ≤ P1 := Nat.le_max_right P_exp 1; have hS_lt_mul : S ≤ 4 * P1 * (u + 1) := (by have := Nat.div_add_mod S (4 * P1); have := Nat.mod_lt S (by omega : 0 < 4 * P1); rw [Nat.mul_add, Nat.mul_one]; dsimp only [u]; omega)
    have hp := Nat.pow_le_pow_left (Nat.le_trans hS_lt_mul (Nat.mul_le_mul_left _ (hpow2_gt u))) P1; rw [Nat.mul_pow (4 * P1) (2 ^ u) P1, ← Nat.pow_mul 2 u P1] at hp
    have huP1 : u * P1 ≤ S / 4 := (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr (by rw [Nat.mul_comm (u * P1) 4, Nat.mul_comm u P1, ← Nat.mul_assoc]; exact Nat.mul_div_le S (4 * P1))
    exact Nat.le_trans (Nat.pow_le_pow_right hS_pos (Nat.le_max_left P_exp 1)) (Nat.le_trans hp (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) huP1))))
  have h2div4 : 2 ^ S * 2 ^ (S / 4) ≤ 8 * 3 ^ S := (by
    let q := S / 4; let r := S % 4; have hmod : r ≤ 3 := Nat.lt_succ_iff.mp (Nat.mod_lt S (by decide))
    have hcomb := Nat.mul_le_mul (by rw [Nat.pow_mul 2 5 q, Nat.pow_mul 3 4 q]; exact Nat.pow_le_pow_left (by decide) q : 2 ^ (5 * q) ≤ 3 ^ (4 * q)) (Nat.le_trans (Nat.pow_le_pow_right (by decide) hmod) (by decide) : 2 ^ r ≤ 8)
    have hL : 2 ^ (5 * q) * 2 ^ r = 2 ^ S * 2 ^ q := (by rw [← Nat.pow_add 2 (5 * q) r, ← Nat.pow_add 2 S q]; congr 1; dsimp only [q, r]; have := (Nat.div_add_mod S 4).symm; omega)
    have hR : 3 ^ (4 * q) * 8 ≤ 8 * 3 ^ S := (by rw [Nat.mul_comm _ 8]; exact Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by decide) (by dsimp only [q]; omega)))
    rw [hL] at hcomb; exact Nat.le_trans hcomb hR)
  have h1 : K_const * S ^ P_exp ≤ B * 2 ^ (S / 4) := Nat.le_trans (Nat.mul_le_mul (Nat.le_max_left K_const 1) hpow_le) (Nat.le_of_eq (by dsimp only [B]; rw [Nat.mul_assoc]))
  have h2 : 8 * (B * 2 ^ (S / 4)) < 2 ^ S * 2 ^ (S / 4) := (by rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right (Nat.lt_trans (by dsimp only [S₀] at hS; omega) (hpow2_gt S)) (Nat.pow_pos (by decide)))
  exact Nat.lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 h1) (Nat.lt_of_lt_of_le h2 h2div4))) (Nat.pow_le_pow_left hB S)

private def countBlockA : List Block → Nat | [] => 0 | b :: bs => (if b.r = 2 then 1 else 0) + countBlockA bs
private def countBlockB : List Block → Nat | [] => 0 | b :: bs => (if b.r = 1 then 1 else 0) + countBlockB bs
private theorem countBlockAB_rotateBlocks (j : Nat) : ∀ bs, countBlockA (rotateBlocks j bs) = countBlockA bs ∧ countBlockB (rotateBlocks j bs) = countBlockB bs := by
  have happ : ∀ xs ys : List Block, countBlockA (xs ++ ys) = countBlockA xs + countBlockA ys ∧ countBlockB (xs ++ ys) = countBlockB xs + countBlockB ys := fun xs => by
    induction xs with | nil => intro _; simp [countBlockA, countBlockB] | cons b r ih => intro ys; have h1 := (ih ys).1; have h2 := (ih ys).2; change (if b.r = 2 then 1 else 0) + countBlockA (r ++ ys) = (if b.r = 2 then 1 else 0) + countBlockA r + countBlockA ys ∧ (if b.r = 1 then 1 else 0) + countBlockB (r ++ ys) = (if b.r = 1 then 1 else 0) + countBlockB r + countBlockB ys; rw [h1, h2]; exact ⟨by omega, by omega⟩
  intro bs; induction j generalizing bs with | zero => exact ⟨rfl, rfl⟩ | succ j ih => simp only [rotateBlocks, (ih (rotateOne bs)).1, (ih (rotateOne bs)).2]; cases bs with | nil => exact ⟨rfl, rfl⟩ | cons b rest => simp only [rotateOne, (happ rest [b]).1, (happ rest [b]).2, countBlockA, countBlockB]; omega
private theorem ab_chain_waveSum_bounds : ∀ xs : List Block, (∀ b ∈ xs, (b.r = 2 ∨ b.r = 1) ∧ b.e = 1) → sumR xs = 2 * countBlockA xs + countBlockB xs ∧ waveSum xs ≤ 5 * xs.length * 9 ^ countBlockA xs * 4 ^ countBlockB xs := by
  intro xs; induction xs with | nil => intro _; simp [sumR, waveSum, countBlockA, countBlockB] | cons b rest ih =>
    intro hall; rcases ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) with ⟨hR, hW⟩; rcases hall b (List.mem_cons_self _ _) with ⟨hr, he⟩
    have h3R : 3 ^ sumR rest ≤ 9 ^ countBlockA rest * 4 ^ countBlockB rest := (by rw [hR, Nat.pow_add, Nat.pow_mul 3 2]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
    rcases hr with hr2 | hr1
    · have hca : countBlockA (b :: rest) = countBlockA rest + 1 := (by simp [countBlockA, hr2, Nat.add_comm]); have hcb : countBlockB (b :: rest) = countBlockB rest := (by simp [countBlockB, hr2])
      refine ⟨by simp only [sumR, hr2, hR, hca, hcb]; omega, ?_⟩; change 3 ^ sumR rest * (3 ^ b.r - 2 ^ b.r) + 2 ^ (b.r + b.e) * waveSum rest ≤ _
      rw [hr2, he, show 3 ^ 2 - 2 ^ 2 = 5 by decide, show 2 ^ (2 + 1) = 8 by decide, hca, hcb, Nat.pow_succ 9 (countBlockA rest)]
      have h1 : 3 ^ sumR rest * 5 ≤ 5 * (9 ^ countBlockA rest * 9) * 4 ^ countBlockB rest := Nat.le_trans (Nat.mul_le_mul_right 5 (Nat.le_trans h3R (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by decide : 0 < 9))))) (Nat.le_of_eq (by ac_rfl))
      have h2 : 8 * waveSum rest ≤ 5 * rest.length * (9 ^ countBlockA rest * 9) * 4 ^ countBlockB rest := Nat.le_trans (Nat.mul_le_mul_left 8 hW) (Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 8 ≤ 9)) (Nat.le_of_eq (by ac_rfl)))
      have hsp : 5 * (b :: rest).length * (9 ^ countBlockA rest * 9) * 4 ^ countBlockB rest = 5 * rest.length * (9 ^ countBlockA rest * 9) * 4 ^ countBlockB rest + 5 * (9 ^ countBlockA rest * 9) * 4 ^ countBlockB rest := (by simp only [List.length_cons]; rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_mul]); omega
    · have hca : countBlockA (b :: rest) = countBlockA rest := (by simp [countBlockA, hr1]); have hcb : countBlockB (b :: rest) = countBlockB rest + 1 := (by simp [countBlockB, hr1, Nat.add_comm])
      refine ⟨by simp only [sumR, hr1, hR, hca, hcb]; omega, ?_⟩; change 3 ^ sumR rest * (3 ^ b.r - 2 ^ b.r) + 2 ^ (b.r + b.e) * waveSum rest ≤ _
      rw [hr1, he, show 3 ^ 1 - 2 ^ 1 = 1 by decide, show 2 ^ (1 + 1) = 4 by decide, hca, hcb, Nat.pow_succ 4 (countBlockB rest)]
      have h1 : 3 ^ sumR rest * 1 ≤ 5 * 9 ^ countBlockA rest * (4 ^ countBlockB rest * 4) := (by rw [Nat.mul_one]; exact Nat.le_trans (Nat.le_trans h3R (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by decide : 0 < 4)))) (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 5)) (Nat.le_of_eq (by ac_rfl))))
      have h2 : 4 * waveSum rest ≤ 5 * rest.length * 9 ^ countBlockA rest * (4 ^ countBlockB rest * 4) := Nat.le_trans (Nat.mul_le_mul_left 4 hW) (Nat.le_of_eq (by ac_rfl))
      have hsp : 5 * (b :: rest).length * 9 ^ countBlockA rest * (4 ^ countBlockB rest * 4) = 5 * rest.length * 9 ^ countBlockA rest * (4 ^ countBlockB rest * 4) + 5 * 9 ^ countBlockA rest * (4 ^ countBlockB rest * 4) := (by simp only [List.length_cons]; rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_mul]); omega
private theorem ab_chain_waveSum_lower (c0 : Block) (crest : List Block) (hc0 : c0.r = 2 ∨ c0.r = 1) : 3 ^ sumR (c0 :: crest) ≤ 3 * waveSum (c0 :: crest) := by
  change 3 ^ (c0.r + sumR crest) ≤ 3 * (3 ^ sumR crest * (3 ^ c0.r - 2 ^ c0.r) + 2 ^ (c0.r + c0.e) * waveSum crest)
  rcases hc0 with h2 | h1; { rw [h2, Nat.pow_add, show 3 ^ 2 = 9 by decide, show 3 ^ 2 - 2 ^ 2 = 5 by decide]; omega }; rw [h1, Nat.pow_add, show 3 ^ 1 = 3 by decide, show 3 ^ 1 - 2 ^ 1 = 1 by decide]; omega
private theorem expBlockCount_ab_chain : ∀ xs : List Block, (∀ b ∈ xs, (b.r = 2 ∨ b.r = 1) ∧ b.e = 1) → expansiveBlockCount xs = countBlockA xs := by
  intro xs; induction xs with | nil => intro _; simp [expansiveBlockCount, countBlockA] | cons b r ih => intro h; rcases (h b (List.mem_cons_self _ _)).1 with h2 | h1; { simp [expansiveBlockCount, countBlockA, h2, (h b (List.mem_cons_self _ _)).2, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))] }; simp [expansiveBlockCount, countBlockA, h1, (h b (List.mem_cons_self _ _)).2, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
private theorem nogo4_eliahou_pow9_m79 {S D X₀ : Nat} (h1636 : 1636 ≤ S) (hD_pos : 1 ≤ D) (hSD : S * D < 3 ^ S) (h5D : 5 * D ≤ 2 * X₀) (hX8 : X₀ < 8 * 3 ^ S) :
    (3 ^ S + D) ^ 9 * (2 * X₀ - 5 * D) < 3 ^ (9 * S) * (2 * X₀ + (6 * S - 5) * D) := by
  have h1000D : 1000 * D ≤ 3 ^ S := Nat.le_trans (Nat.mul_le_mul_right D (by omega)) (Nat.le_of_lt hSD)
  have hst : ∀ t c : Nat, 1 ≤ t → c ≤ 1000 → 100 * (3 ^ S + D) ^ t ≤ 100 * (3 ^ S) ^ t + c * D * (3 ^ S) ^ (t - 1) → 100 * (3 ^ S + D) ^ (t + 1) ≤ 100 * (3 ^ S) ^ (t + 1) + (c + 101) * D * (3 ^ S) ^ t := fun t c ht hc hle => by
    rw [Nat.pow_succ (3 ^ S + D) t, ← Nat.mul_assoc]; have hm := Nat.mul_le_mul_right (3 ^ S + D) hle; rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add] at hm
    have hpow : (3 ^ S) ^ t = (3 ^ S) ^ (t - 1) * 3 ^ S := (by rw [← Nat.pow_succ]; congr 1; omega); have hx1 : 100 * (3 ^ S) ^ t * 3 ^ S = 100 * (3 ^ S) ^ (t + 1) := (by rw [Nat.pow_succ]; ac_rfl)
    have hx2 : 100 * (3 ^ S) ^ t * D = 100 * D * (3 ^ S) ^ t := (by ac_rfl); have hx3 : c * D * (3 ^ S) ^ (t - 1) * 3 ^ S = c * D * (3 ^ S) ^ t := (by rw [hpow]; ac_rfl)
    have hx4 : c * D * (3 ^ S) ^ (t - 1) * D ≤ 1 * D * (3 ^ S) ^ t := (by have hle_t : c * D * D ≤ 3 ^ S * D := Nat.mul_le_mul_right D (Nat.le_trans (Nat.mul_le_mul_right D hc) h1000D); exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans (Nat.mul_le_mul_right ((3 ^ S) ^ (t - 1)) hle_t) (Nat.le_of_eq (by rw [hpow]; ac_rfl))))
    have hsum_c : 100 * D * (3 ^ S) ^ t + (c * D * (3 ^ S) ^ t + 1 * D * (3 ^ S) ^ t) = (c + 101) * D * (3 ^ S) ^ t := (by rw [← Nat.add_assoc, ← Nat.add_mul (100 * D) (c * D) ((3 ^ S) ^ t), ← Nat.add_mul (100 * D + c * D) (1 * D) ((3 ^ S) ^ t), ← Nat.add_mul 100 c D, ← Nat.add_mul (100 + c) 1 D, show 100 + c + 1 = c + 101 by omega])
    rw [hx1, hx2, hx3] at hm; rw [Nat.mul_add (100 * (3 ^ S + D) ^ t) (3 ^ S) D]; exact Nat.le_trans hm (Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left hx4 _) _) (Nat.le_of_eq (by rw [Nat.add_assoc, hsum_c])))
  have h1 : 100 * (3 ^ S + D) ^ 1 ≤ 100 * (3 ^ S) ^ 1 + 100 * D * (3 ^ S) ^ 0 := (by simp; omega)
  have h9 := hst 8 807 (by decide) (by decide) (hst 7 706 (by decide) (by decide) (hst 6 605 (by decide) (by decide) (hst 5 504 (by decide) (by decide) (hst 4 403 (by decide) (by decide) (hst 3 302 (by decide) (by decide) (hst 2 201 (by decide) (by decide) (hst 1 100 (by decide) (by decide) h1)))))))
  rw [show 8 + 1 = 9 by decide, ← Nat.pow_mul 3 S 9, Nat.mul_comm S 9, ← Nat.pow_mul 3 S 8, Nat.mul_comm S 8] at h9
  have h908 : (807 + 101) * D * 3 ^ (8 * S) ≤ 100 * (10 * D * 3 ^ (8 * S)) := (by rw [show 100 * (10 * D * 3 ^ (8 * S)) = 1000 * D * 3 ^ (8 * S) by rw [← Nat.mul_assoc, ← Nat.mul_assoc, show 100 * 10 = 1000 by decide]]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  have hadd9 : (3 ^ S + D) ^ 9 ≤ 3 ^ (9 * S) + 10 * D * 3 ^ (8 * S) := Nat.le_of_mul_le_mul_left (Nat.le_trans h9 (Nat.le_trans (Nat.add_le_add_left h908 _) (Nat.le_of_eq (Nat.mul_add 100 (3 ^ (9 * S)) (10 * D * 3 ^ (8 * S))).symm))) (by decide : 0 < 100)
  have h160 : 10 * (2 * X₀ - 5 * D) < 6 * S * 3 ^ S := (by have : 160 * 3 ^ S ≤ 6 * S * 3 ^ S := Nat.mul_le_mul_right _ (by omega); omega)
  have hmulD := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h160 hD_pos) (Nat.pow_pos (by decide : 0 < 3) (n := 8 * S))
  have h3_9S : 3 ^ (9 * S) = 3 ^ S * 3 ^ (8 * S) := (by rw [← Nat.pow_add]; congr 1; omega); have h5le : 5 * D ≤ 6 * S * D := Nat.mul_le_mul_right D (by omega)
  have hRHS : 3 ^ (9 * S) * (2 * X₀ + (6 * S - 5) * D) = 3 ^ (9 * S) * (2 * X₀ - 5 * D) + 3 ^ (9 * S) * (6 * S * D) := (by rw [Nat.mul_sub_right_distrib, ← Nat.mul_add, show (2 * X₀ - 5 * D) + 6 * S * D = 2 * X₀ + (6 * S * D - 5 * D) by omega])
  have hL2 : 10 * D * 3 ^ (8 * S) * (2 * X₀ - 5 * D) < 3 ^ (9 * S) * (6 * S * D) := (by rw [h3_9S]; exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl)) (Nat.lt_of_lt_of_le hmulD (Nat.le_of_eq (by ac_rfl))))
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hadd9) (by rw [Nat.add_mul, hRHS]; omega)

/-- **`No-Go #4` Uniform Pure-`Init` `ℚ_{>0} ∩ ℤ_{(2)}^×` Glued Rational Barrier (`theory/30 §6.2`)**. -/
theorem uniform_rational_glued_barrier_nogo4 {A C₁ : Nat} (hlog : Log23IrrationalityMeasure A C₁) (M : Nat) :
    ∃ (k S m D : Nat) (b0 : Block) (bs : List Block),
      M ≤ m ∧ 1636 ≤ S ∧ m < S ∧ 2 ≤ k ∧ Nat.gcd k S = 1 ∧ 3 ^ S < 2 ^ k ∧ 2 ^ k < 2 * 3 ^ S ∧ D = 2 ^ k - 3 ^ S ∧ 5 ≤ D ∧ D % 2 = 1 ∧ D % 3 ≠ 0 ∧ S * D < 3 ^ S ∧ 3 ^ S ≤ C₁ * k ^ A * D ∧
      sumR (b0 :: bs) = S ∧ sumRE (b0 :: bs) = k ∧ (b0 :: bs).length = m ∧ (∀ b ∈ b0 :: bs, (b.r = 2 ∨ b.r = 1) ∧ b.e = 1) ∧ expansiveBlockCount (b0 :: bs) = 2 * S - k ∧ M ≤ expansiveBlockCount (b0 :: bs) ∧ D < waveSum (b0 :: bs) ∧
      (∀ j, 1 ≤ rotU j (b0 :: bs) ∧ rotU j (b0 :: bs) % 2 = 1 ∧ rotU j (b0 :: bs) % 3 ≠ 0 ∧ 5 * D ≤ 2 * rotX j (b0 :: bs) ∧ (rotX j (b0 :: bs)) ^ 100 < D ^ 137 ∧ 3 * rotX j (b0 :: bs) + D < D ^ 2) ∧
      2 ^ k * (rotX 0 (b0 :: bs)) ^ m < 3 ^ S * (rotX 0 (b0 :: bs) + D) ^ m ∧ 2 ^ (9 * k) * (2 * rotX 0 (b0 :: bs) - 5 * D) < 3 ^ (9 * S) * (2 * rotX 0 (b0 :: bs) + (6 * S - 5) * D) ∧ ¬ (D ∣ waveSum (b0 :: bs)) := by
  let K_c := (160) ^ 100 * (C₁ * 2 ^ A) ^ 137 + 1; obtain ⟨S_th, _, hpoly⟩ := poly_lt_pow_base_m79 (by decide : 3 ≤ 3 ^ 7) K_c (100 + 137 * A); obtain ⟨S_16, _, h16_poly⟩ := poly_lt_pow_base_m79 (by decide : 3 ≤ 3) (16 * C₁ * 2 ^ A) A
  obtain ⟨pL, qL, pU, qU, hfb, h1636, hM_le, hq_lt⟩ := farey_reach_S_ge_and_S_lt_qL (max (max (8 * (M + 2)) S_th) S_16); let k := pU; let S := qU; let D := 2 ^ k - 3 ^ S
  have hS_th : S_th ≤ S := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hM_le; have hS_16 : S_16 ≤ S := Nat.le_trans (Nat.le_max_right _ _) hM_le
  have hk2 : 2 ≤ k := (by rcases Nat.lt_or_ge k 2 with hk | hk; { have h2k : 2 ^ k ≤ 2 := (by match k with | 0 => decide | 1 => decide | _ + 2 => omega); have h3S : 3 ≤ 3 ^ S := (by have := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 1 ≤ S); rwa [Nat.pow_one] at this); have hU := hfb.hU; dsimp only [k, S] at h2k h3S; omega }; exact hk)
  have hcop : Nat.gcd k S = 1 := (by apply Nat.dvd_antisymm _ (Nat.one_dvd _); obtain ⟨x, hx⟩ := Nat.dvd_trans (Nat.gcd_dvd_left k S) (Nat.dvd_mul_right k qL); obtain ⟨y, hy⟩ := Nat.dvd_trans (Nat.gcd_dvd_right k S) (Nat.dvd_mul_left S pL); have hdet := hfb.hdet; change k * qL = pL * S + 1 at hdet; exact ⟨x - y, by rw [Nat.mul_sub_left_distrib, ← hx, ← hy, hdet, Nat.add_sub_cancel_left]⟩)
  have h2pow_qL : 2 ^ (k * qL) < 2 * 3 ^ (S * qL) := (by have h1 : 2 ^ (k * qL) = 2 * (2 ^ pL) ^ S := (by dsimp only [k, S]; rw [hfb.hdet, Nat.pow_succ, Nat.pow_mul, Nat.mul_comm _ 2]); have h2 : (2 ^ pL) ^ S < 3 ^ (S * qL) := (by have := pow_lt_pow_left_m79 hfb.hL (n := S) (by dsimp only [S]; omega); rw [← Nat.pow_mul 3 qL S, Nat.mul_comm qL S] at this; exact this); rw [h1]; exact Nat.mul_lt_mul_of_pos_left h2 (by decide))
  have hk_lt_23S : 2 ^ k < 2 * 3 ^ S := (by rcases Nat.lt_or_ge (2 ^ k) (2 * 3 ^ S) with hok | hbad; { exact hok }; exfalso; have hp := Nat.pow_le_pow_left hbad qL; rw [← Nat.pow_mul 2 k qL, Nat.mul_pow 2 (3 ^ S) qL, ← Nat.pow_mul 3 S qL] at hp; have := Nat.mul_le_mul_right (3 ^ (S * qL)) (Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hfb.hqL)); omega)
  have hk_lt_2S : k < 2 * S := (by rcases Nat.lt_or_ge k (2 * S) with hok | hbad; { exact hok }; exfalso; have hstep : ∀ d, 2 * 3 ^ (3 + d) < 4 ^ (3 + d) := (fun d => by induction d with | zero => decide | succ d ih => rw [show 3 + (d + 1) = (3 + d) + 1 by omega, Nat.pow_succ 3, Nat.pow_succ 4]; omega); have h1 := hstep (S - 3); have hS3 : 3 + (S - 3) = S := (by dsimp only [S]; omega); rw [hS3, show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul 2 2 S] at h1; have hle := Nat.pow_le_pow_right (by decide : 0 < 2) hbad; omega)
  have h10k : 10 * k < 16 * S + 10 := (by have hp1 := pow_lt_pow_left_m79 hk_lt_23S (n := 10) (by decide); have hp2 := pow_lt_pow_left_m79 (by decide : 3 ^ 10 < 2 ^ 16) (n := S) (by dsimp only [S]; omega); rw [← Nat.pow_mul, Nat.mul_pow, Nat.mul_comm k 10, ← Nat.pow_mul 3 S 10, Nat.mul_comm S 10, Nat.pow_mul 3 10 S] at hp1; rw [← Nat.pow_mul 2 16 S] at hp2; exact pow2_lt_of_pow_lt_m79 (by rw [Nat.pow_add, Nat.mul_comm (2 ^ (16 * S))]; exact Nat.lt_trans hp1 (Nat.mul_lt_mul_of_pos_left hp2 (by decide))))
  have h11S : 11 * S < 7 * k := (by have hp1 := pow_lt_pow_left_m79 (by decide : 2 ^ 11 < 3 ^ 7) (n := S) (by dsimp only [S]; omega); have hp2 := pow_lt_pow_left_m79 hfb.hU (n := 7) (by decide); rw [← Nat.pow_mul, ← Nat.pow_mul 3 7 S, Nat.mul_comm 7 S, Nat.pow_mul 3 S 7] at hp1; rw [← Nat.pow_mul 2 k 7, Nat.mul_comm k 7] at hp2; exact pow2_lt_of_pow_lt_m79 (Nat.lt_trans hp1 hp2))
  have hSD_lt : S * D < 3 ^ S := (by
    have hU : 3 ^ S ≤ 2 ^ k := Nat.le_of_lt hfb.hU; have h2k_eq : 2 ^ k = 3 ^ S + D := (by dsimp only [D]; omega); have hqL_b := bernoulli_mul_ge_m79 (3 ^ S) D qL hfb.hqL; rw [← h2k_eq, ← Nat.pow_mul 2 k qL] at hqL_b
    have hqL_eq : qL - 1 + 1 = qL := (by have := hfb.hqL; omega); have h3eq : 3 ^ S * (3 ^ S) ^ (qL - 1) = (3 ^ S) ^ qL := (by rw [Nat.mul_comm (3 ^ S), ← Nat.pow_succ, Nat.succ_eq_add_one, hqL_eq]); have h2pow' : 2 ^ (k * qL) < 2 * (3 ^ S) ^ qL := (by rw [Nat.pow_mul 3 S qL] at h2pow_qL; exact h2pow_qL)
    have hlt_pow : qL * D * (3 ^ S) ^ (qL - 1) < 3 ^ S * (3 ^ S) ^ (qL - 1) := (by rw [h3eq]; omega); have hq_lt' : S < qL := hq_lt; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right D (Nat.le_of_lt hq_lt')) (Nat.lt_of_mul_lt_mul_right hlt_pow))
  have hRhin : 3 ^ S ≤ C₁ * k ^ A * D := hlog.2 k S hk2 (by dsimp only [S]; omega) hfb.hU; have h3S_D : 3 ^ S ≤ C₁ * (2 * S) ^ A * D := Nat.le_trans hRhin (Nat.mul_le_mul_right D (Nat.mul_le_mul_left C₁ (Nat.pow_le_pow_left (Nat.le_of_lt hk_lt_2S) A)))
  have hD_ge16 : 16 ≤ D := (by have hle16 : 16 * C₁ * 2 ^ A * S ^ A < C₁ * 2 ^ A * S ^ A * D := Nat.lt_of_lt_of_le (h16_poly S hS_16) (Nat.le_trans h3S_D (Nat.le_of_eq (by rw [Nat.mul_pow]; ac_rfl))); rcases Nat.lt_or_ge D 16 with hbad | hok; { exfalso; have h1 := Nat.mul_le_mul_left (C₁ * 2 ^ A * S ^ A) (Nat.le_of_lt hbad); have h2 : C₁ * 2 ^ A * S ^ A * 16 = 16 * C₁ * 2 ^ A * S ^ A := (by ac_rfl); omega }; exact hok)
  let a := 2 * S - k; let b := 2 * k - 3 * S; let m := k - S; have ha1 : 1 ≤ a := (by dsimp only [a, k, S]; omega); have hb1 : 1 ≤ b := (by dsimp only [b, k, S]; omega); have hm_ge8 : 8 ≤ m := (by dsimp only [m, k, S]; omega)
  have h8M : 8 * (M + 2) ≤ S := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) hM_le); have hMm : M ≤ m := (by dsimp only [m, k, S] at *; omega); have hmS : m < S := (by dsimp only [m, k, S] at *; omega); have hMa : M ≤ a := (by dsimp only [a, k, S] at *; omega)
  let pref := List.replicate (a - 1) blockA; let suff := List.replicate (b - 1) blockB; let bs₀ := pref ++ [blockB, blockA] ++ suff; let bs₁ := pref ++ [blockA, blockB] ++ suff
  have hsig1 : blockRE bs₁ = mechanism1RE a b := (by
    have hra : ∀ x : (Nat × Nat), ∀ n, List.replicate n x ++ [x] = List.replicate (n + 1) x := fun x n => by induction n with | zero => rfl | succ n ih => simp [List.replicate_succ, ih]
    have ha_eq : (a - 1) + 1 = a := (by omega); have hb_eq : (b - 1) + 1 = b := (by omega); simp only [bs₁, pref, suff, blockRE, mechanism1RE, blockA, blockB, List.map_append, List.map_cons, List.map_nil, List.map_replicate]
    rw [List.append_assoc (List.replicate (a - 1) (2, 1)), show [(2, 1), (1, 1)] ++ List.replicate (b - 1) (1, 1) = [(2, 1)] ++ ((1, 1) :: List.replicate (b - 1) (1, 1)) from rfl, ← List.append_assoc, hra (2, 1) (a - 1), ha_eq, ← List.replicate_succ, hb_eq])
  have hR_bs0 : sumR bs₀ = S := (by rw [(waveSum_swap_BA_AB pref suff).1, mechanism1_sumR_eq hsig1]; dsimp only [a, b, k, S]; omega); have hRE_bs0 : sumRE bs₀ = k := (by rw [(waveSum_swap_BA_AB pref suff).2.1, mechanism1_sumRE_eq hsig1]; dsimp only [a, b, k, S]; omega)
  have hswap := paired_swap_non_dvd_of_D pref suff (Nat.le_trans (by decide : 2 ≤ 1636) h1636) hfb.hU hR_bs0 hRE_bs0
  let chosen := selectNonDvd D bs₀ bs₁; have hchosen_ne : chosen ≠ [] := (by dsimp only [chosen, selectNonDvd]; split <;> simp [bs₀, bs₁])
  cases hch : chosen with | nil => exact absurd hch hchosen_ne | cons b0 bs =>
    have hR_ch : sumR (b0 :: bs) = S := (by rw [← hch]; dsimp only [chosen, selectNonDvd]; split; { rw [← (waveSum_swap_BA_AB pref suff).1]; exact hR_bs0 }; exact hR_bs0)
    have hRE_ch : sumRE (b0 :: bs) = k := (by rw [← hch]; dsimp only [chosen, selectNonDvd]; split; { rw [← (waveSum_swap_BA_AB pref suff).2.1]; exact hRE_bs0 }; exact hRE_bs0)
    have hall_ab : ∀ x ∈ b0 :: bs, (x.r = 2 ∨ x.r = 1) ∧ x.e = 1 := fun x hx => by rw [← hch] at hx; dsimp only [chosen, selectNonDvd] at hx; split at hx <;> (simp only [bs₀, bs₁, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_replicate, pref, suff] at hx; rcases hx with (⟨_, rfl⟩ | rfl | rfl) | ⟨_, rfl⟩ <;> simp [blockA, blockB])
    have hlen_ch : (b0 :: bs).length = m := (by have hsum : ∀ xs : List Block, (∀ x ∈ xs, (x.r = 2 ∨ x.r = 1) ∧ x.e = 1) → sumRE xs = sumR xs + xs.length := (fun xs => by induction xs with | nil => intro _; simp [sumRE, sumR] | cons x xs ih => intro h; have he := (h x (List.mem_cons_self _ _)).2; have := ih (fun z hz => h z (List.mem_cons_of_mem _ hz)); simp only [sumRE, sumR, List.length_cons, he]; omega); have := hsum (b0 :: bs) hall_ab; dsimp only [m]; omega)
    have hsum_ab : countBlockA (b0 :: bs) + countBlockB (b0 :: bs) = m := (by have hsum : ∀ xs : List Block, (∀ x ∈ xs, (x.r = 2 ∨ x.r = 1) ∧ x.e = 1) → countBlockA xs + countBlockB xs = xs.length := (fun xs => by induction xs with | nil => intro _; simp [countBlockA, countBlockB] | cons x xs ih => intro h; have := ih (fun z hz => h z (List.mem_cons_of_mem _ hz)); rcases (h x (List.mem_cons_self _ _)).1 with h2 | h1; { simp [countBlockA, countBlockB, h2]; omega }; simp [countBlockA, countBlockB, h1]; omega); have := hsum (b0 :: bs) hall_ab; omega)
    have hca_ch : countBlockA (b0 :: bs) = a := (by have := (ab_chain_waveSum_bounds (b0 :: bs) hall_ab).1; dsimp only [a, m] at *; omega)
    have hcb_ch : countBlockB (b0 :: bs) = b := (by dsimp only [a, b, m] at *; omega)
    have hPexp_ch : expansiveBlockCount (b0 :: bs) = a := (by rw [expBlockCount_ab_chain (b0 :: bs) hall_ab, hca_ch])
    have hMP_ch : M ≤ expansiveBlockCount (b0 :: bs) := (by rw [hPexp_ch]; exact hMa)
    have huniv := glued_rational_chain_universal_properties b0 bs (fun x hx => by have := hall_ab x hx; omega) (by rw [hR_ch, hRE_ch]; exact hfb.hU); dsimp only at huniv; rw [hR_ch, hRE_ch] at huniv
    have hX_lo : ∀ j, 3 ^ S ≤ 3 * rotX j (b0 :: bs) := fun j => by obtain ⟨c0, crest, hrot⟩ := rotateBlocks_nonempty j b0 bs; have hc0 := (hall_ab c0 (by rw [← mem_rotateBlocks_m79 j, hrot]; exact List.mem_cons_self _ _)).1; have hSR : sumR (c0 :: crest) = S := (by rw [← hrot]; exact (sumR_rotateBlocks j (b0 :: bs)).trans hR_ch); have hlo := ab_chain_waveSum_lower c0 crest hc0; rw [hSR] at hlo; dsimp only [rotX]; rw [hrot]; exact hlo
    have h5D_le : ∀ j, 5 * D ≤ 2 * rotX j (b0 :: bs) := fun j => by have := hX_lo j; have : 15 * D ≤ S * D := Nat.mul_le_mul_right D (by dsimp only [S]; omega); omega
    have hX_hi : ∀ j, (rotX j (b0 :: bs)) ^ 100 < D ^ 137 ∧ 3 * rotX j (b0 :: bs) + D < D ^ 2 := fun j => by
      have hW_bd := (ab_chain_waveSum_bounds (rotateBlocks j (b0 :: bs)) (fun x hx => hall_ab x ((mem_rotateBlocks_m79 j).mp hx))).2; rw [rotateBlocks_len_m79, hlen_ch, (countBlockAB_rotateBlocks j (b0 :: bs)).1, (countBlockAB_rotateBlocks j (b0 :: bs)).2, hca_ch, hcb_ch] at hW_bd
      have hpow_core : 8 ^ a * (9 ^ a * 4 ^ b) < 2 * 3 ^ (2 * S) := (by
        have h2k_eq : 2 ^ k = 8 ^ a * 4 ^ b := (by rw [show k = 3 * a + 2 * b by dsimp only [a, b, k, S]; omega, Nat.pow_add, Nat.pow_mul 2 3 a, Nat.pow_mul 2 2 b])
        have h9le : 9 ^ a ≤ 3 ^ S := (by rw [show (9 : Nat) = 3 ^ 2 by decide, ← Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) (by dsimp only [a, k, S]; omega))
        have h1 : 8 ^ a * (9 ^ a * 4 ^ b) = 2 ^ k * 9 ^ a := (by rw [h2k_eq]; ac_rfl)
        rw [h1]; exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hk_lt_23S (Nat.pow_pos (by decide))) (by rw [show 2 * 3 ^ S * 9 ^ a = 2 * (3 ^ S * 9 ^ a) by ac_rfl, show 2 * S = S + S by omega, Nat.pow_add]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h9le)))
      have h120 : 2 ^ (120 * S) ≤ 8 ^ 100 * (8 ^ a) ^ 100 := (by
        have hexp4 : 4 * S ≤ 10 * (a + 1) := (by dsimp only [a, k, S] at *; omega); have hexp : 120 * S ≤ 3 * (a + 1) * 100 := Nat.le_trans (Nat.le_of_eq (by omega : 120 * S = 30 * (4 * S))) (Nat.le_trans (Nat.mul_le_mul_left 30 hexp4) (Nat.le_of_eq (by omega)))
        exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hexp) (Nat.le_of_eq (by rw [Nat.pow_mul 2 (3 * (a + 1)) 100, Nat.pow_mul 2 3 (a + 1), show 2 ^ 3 = 8 by decide, Nat.pow_succ 8 a, Nat.mul_pow, Nat.mul_comm ((8 ^ a) ^ 100)])))
      have h70 : 3 ^ (70 * S) < 2 ^ (120 * S) := (by rw [show 70 * S = 7 * (10 * S) by omega, show 120 * S = 12 * (10 * S) by omega, Nat.pow_mul 3 7 (10 * S), Nat.pow_mul 2 12 (10 * S)]; exact pow_lt_pow_left_m79 (by decide : 3 ^ 7 < 2 ^ 12) (Nat.le_trans (by decide) (Nat.mul_le_mul_left 10 (Nat.le_trans (by decide : 1 ≤ 1636) h1636))))
      have h94_pos : 0 < (9 ^ a * 4 ^ b) ^ 100 := Nat.pow_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
      have h94_100 : (9 ^ a * 4 ^ b) ^ 100 * 3 ^ (70 * S) < 16 ^ 100 * 3 ^ (200 * S) := (by
        have h1 := Nat.mul_lt_mul_of_pos_left h70 h94_pos; have h2 : (9 ^ a * 4 ^ b) ^ 100 * 2 ^ (120 * S) ≤ 8 ^ 100 * (8 ^ a * (9 ^ a * 4 ^ b)) ^ 100 := (by rw [Nat.mul_pow (8 ^ a)]; exact Nat.le_trans (Nat.mul_le_mul_left _ h120) (Nat.le_of_eq (by ac_rfl)))
        have h3 := Nat.mul_lt_mul_of_pos_left (pow_lt_pow_left_m79 hpow_core (by decide : 1 ≤ 100)) (Nat.pow_pos (by decide : 0 < 8) (n := 100)); rw [Nat.mul_pow 2 (3 ^ (2 * S)) 100, ← Nat.pow_mul 3 (2 * S) 100] at h3
        have h4 : 8 ^ 100 * (2 ^ 100 * 3 ^ (2 * S * 100)) = 16 ^ 100 * 3 ^ (200 * S) := (by rw [← Nat.mul_assoc, ← Nat.mul_pow 8 2 100, show 2 * S * 100 = 200 * S by omega])
        exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h1 h2) (Nat.le_trans (Nat.le_of_lt h3) (Nat.le_of_eq h4)))
      have h94_lt : (9 ^ a * 4 ^ b) ^ 100 < 16 ^ 100 * 3 ^ (130 * S) := (by rw [show 200 * S = 130 * S + 70 * S by omega, Nat.pow_add, ← Nat.mul_assoc] at h94_100; exact Nat.lt_of_mul_lt_mul_right h94_100)
      have h3_137 : 3 ^ (137 * S) ≤ (C₁ * (2 * S) ^ A) ^ 137 * D ^ 137 := (by rw [Nat.mul_comm 137 S, Nat.pow_mul, ← Nat.mul_pow]; exact Nat.pow_le_pow_left h3S_D 137)
      have hX100_le : (rotX j (b0 :: bs)) ^ 100 ≤ (10 * S) ^ 100 * (9 ^ a * 4 ^ b) ^ 100 := (by rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (Nat.le_trans hW_bd (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by dsimp only [m, k, S] at *; omega))) 100)
      have hX100_lt : (rotX j (b0 :: bs)) ^ 100 * 3 ^ (7 * S) < D ^ 137 * 3 ^ (7 * S) := (by
        have h1 : (10 * S) ^ 100 * (16 ^ 100 * 3 ^ (130 * S)) * 3 ^ (7 * S) = 160 ^ 100 * S ^ 100 * 3 ^ (137 * S) := (by rw [Nat.mul_pow 10 S 100, Nat.mul_pow 10 16 100]; have hexp3 : 3 ^ (130 * S) * 3 ^ (7 * S) = 3 ^ (137 * S) := (by rw [← Nat.pow_add, show 130 * S + 7 * S = 137 * S by omega]); rw [show (10 ^ 100 * S ^ 100) * (16 ^ 100 * 3 ^ (130 * S)) * 3 ^ (7 * S) = (10 ^ 100 * 16 ^ 100) * S ^ 100 * (3 ^ (130 * S) * 3 ^ (7 * S)) by ac_rfl, hexp3])
        have h2 : 160 ^ 100 * S ^ 100 * 3 ^ (137 * S) ≤ K_c * S ^ (100 + 137 * A) * D ^ 137 := (by have ha1 : 160 ^ 100 * (C₁ * 2 ^ A) ^ 137 ≤ K_c := (by dsimp only [K_c]; omega); have hpowC : (C₁ * (2 * S) ^ A) ^ 137 = (C₁ * 2 ^ A) ^ 137 * S ^ (137 * A) := (by rw [Nat.mul_pow 2 S A, ← Nat.mul_assoc C₁, Nat.mul_pow (C₁ * 2 ^ A) (S ^ A) 137, ← Nat.pow_mul S A 137, Nat.mul_comm A 137]); have h3_137' : 3 ^ (137 * S) ≤ (C₁ * 2 ^ A) ^ 137 * S ^ (137 * A) * D ^ 137 := (by rw [← hpowC]; exact h3_137); have hs1 := Nat.mul_le_mul_left (160 ^ 100 * S ^ 100) h3_137'; have hs2 : 160 ^ 100 * S ^ 100 * ((C₁ * 2 ^ A) ^ 137 * S ^ (137 * A) * D ^ 137) = (160 ^ 100 * (C₁ * 2 ^ A) ^ 137) * (S ^ 100 * S ^ (137 * A)) * D ^ 137 := (by ac_rfl); rw [hs2, ← Nat.pow_add S 100 (137 * A)] at hs1; exact Nat.le_trans hs1 (Nat.mul_le_mul_right (D ^ 137) (Nat.mul_le_mul_right _ ha1)))
        have h3 : K_c * S ^ (100 + 137 * A) < 3 ^ (7 * S) := (by rw [Nat.pow_mul 3 7 S]; exact hpoly S hS_th)
        have h4 := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h94_lt (Nat.pow_pos (by dsimp only [S]; omega))) (Nat.pow_pos (by decide))) (Nat.le_trans (Nat.le_of_eq h1) h2)
        have h5 : K_c * S ^ (100 + 137 * A) * D ^ 137 < D ^ 137 * 3 ^ (7 * S) := (by rw [Nat.mul_comm (D ^ 137)]; exact Nat.mul_lt_mul_of_pos_right h3 (Nat.pow_pos (by omega)))
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hX100_le) (Nat.lt_trans h4 h5))
      have hX100_D137 : (rotX j (b0 :: bs)) ^ 100 < D ^ 137 := Nat.lt_of_mul_lt_mul_right hX100_lt
      have h3XD : 3 * rotX j (b0 :: bs) + D < D ^ 2 := (by
        have hD3 : (3 * rotX j (b0 :: bs) + D) ^ 100 < (D ^ 2) ^ 100 := (by
          have h2_52 : 1 < 2 ^ 52 := Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by decide : 1 ≤ 52))
          have h2_252 : 2 ^ 200 < (2 ^ 4) ^ 63 := (by rw [← Nat.pow_mul, show 4 * 63 = 200 + 52 by decide, Nat.pow_add]; exact Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_lt_mul_of_pos_left h2_52 (Nat.pow_pos (by decide))))
          have hD63 : 2 ^ 200 < D ^ 63 := Nat.lt_of_lt_of_le h2_252 (Nat.pow_le_pow_left hD_ge16 63)
          rcases Nat.lt_or_ge D (rotX j (b0 :: bs)) with hgt | hle
          · have h1 := Nat.pow_le_pow_left (by omega : 3 * rotX j (b0 :: bs) + D ≤ 4 * rotX j (b0 :: bs)) 100; rw [Nat.mul_pow, show (4 : Nat) ^ 100 = 2 ^ 200 by rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul]] at h1; have h2 := Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hD63 (Nat.pow_pos (by have := h5D_le j; omega : 0 < rotX j (b0 :: bs)))) (Nat.mul_lt_mul_of_pos_left hX100_D137 (Nat.pow_pos (by omega : 0 < D) (n := 63))); rw [← Nat.pow_add, show 63 + 137 = 2 * 100 by decide, Nat.pow_mul] at h2; exact Nat.lt_of_le_of_lt h1 h2
          · have h4D : 4 * D < D * D := Nat.mul_lt_mul_of_pos_right (by omega) (by omega); rw [← Nat.pow_two D] at h4D; exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) 100) (pow_lt_pow_left_m79 h4D (by decide)))
        rcases Nat.lt_or_ge (3 * rotX j (b0 :: bs) + D) (D ^ 2) with hok | hbad; { exact hok }; exfalso; have := Nat.pow_le_pow_left hbad 100; omega)
      exact ⟨hX100_D137, h3XD⟩
    have hX0_hi : rotX 0 (b0 :: bs) < 8 * 3 ^ S := (by
      have h2ab : 2 * a + b = S := (by dsimp only [a, b, k, S]; omega); have h3ab : 3 * a + 2 * b = k := (by dsimp only [a, b, k, S]; omega)
      have hW_bs1 : waveSum bs₁ < 7 * 3 ^ S := (by have hw1 := mechanism1_waveSum_add_eq hsig1; have h93S : 3 ^ b * 9 ^ a = 3 ^ S := (by rw [show (9 : Nat) = 3 ^ 2 by decide, ← Nat.pow_mul, ← Nat.pow_add, show b + 2 * a = S by omega]); rw [h2ab, h3ab] at hw1; have hsub : 6 * 3 ^ b * (9 ^ a - 8 ^ a) ≤ 6 * 3 ^ S := (by rw [← h93S]; exact Nat.le_trans (Nat.mul_le_mul_left (6 * 3 ^ b) (Nat.sub_le (9 ^ a) (8 ^ a))) (Nat.le_of_eq (by ac_rfl))); omega)
      have hdiff_le' : 2 * 3 ^ (2 * (a - 1) + (b - 1) + 1) ≤ 3 ^ S := (by have hexp : 2 * (a - 1) + (b - 1) + 1 + 1 ≤ S := (by omega); have : 3 * 3 ^ (2 * (a - 1) + (b - 1) + 1) ≤ 3 ^ S := (by rw [Nat.mul_comm 3, ← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) hexp); omega)
      have hdiff_real : 6 * 2 ^ sumRE pref * 3 ^ sumR suff ≤ 3 ^ S := (by
        have hrepA : ∀ n, sumRE (List.replicate n blockA) = 3 * n := fun n => by induction n with | zero => simp [sumRE] | succ n ih => change (2 + 1) + sumRE (List.replicate n blockA) = 3 * (n + 1); omega
        have hrepB : ∀ n, sumR (List.replicate n blockB) = n := fun n => by induction n with | zero => simp [sumR] | succ n ih => change 1 + sumR (List.replicate n blockB) = n + 1; omega
        rw [show sumRE pref = 3 * (a - 1) from hrepA (a - 1), show sumR suff = b - 1 from hrepB (b - 1)]
        have h2a : 2 ^ (3 * (a - 1)) ≤ 3 ^ (2 * (a - 1)) := (by rw [Nat.pow_mul 2 3, Nat.pow_mul 3 2]; exact Nat.pow_le_pow_left (by decide) _)
        have hm1 := Nat.mul_le_mul_right (3 ^ (b - 1)) (Nat.mul_le_mul_left 6 h2a)
        have heq6 : 6 * 3 ^ (2 * (a - 1)) * 3 ^ (b - 1) = 2 * 3 ^ (2 * (a - 1) + (b - 1) + 1) := (by rw [show (6 : Nat) = 2 * 3 by decide, Nat.mul_assoc 2 3, Nat.mul_assoc 2, Nat.mul_assoc 3, ← Nat.pow_add 3 (2 * (a - 1)) (b - 1), Nat.mul_comm 3, ← Nat.pow_succ])
        exact Nat.le_trans hm1 (Nat.le_trans (Nat.le_of_eq heq6) hdiff_le'))
      have h3pos : 1 ≤ 3 ^ S := Nat.pow_pos (by decide)
      dsimp only [rotX]; rw [rotateBlocks, ← hch]; dsimp only [chosen, selectNonDvd]; split
      · exact Nat.lt_trans hW_bs1 (Nat.mul_lt_mul_of_pos_right (by decide : 7 < 8) h3pos)
      · dsimp only [bs₁] at hW_bs1; rw [(waveSum_swap_BA_AB pref suff).2.2]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hW_bs1 hdiff_real) (Nat.le_of_eq (by rw [show (8 : Nat) = 7 + 1 by decide, Nat.add_mul, Nat.one_mul])) )
    have hSdW : 2 ^ k * (rotX 0 (b0 :: bs)) ^ m < 3 ^ S * (rotX 0 (b0 :: bs) + D) ^ m := (by
      have hX_pos : 1 ≤ rotX 0 (b0 :: bs) := (by have h3 := Nat.le_trans (Nat.pow_pos (by decide : 0 < 3) (n := S)) (hX_lo 0); cases hx : rotX 0 (b0 :: bs) with | zero => simp [hx] at h3 | succ _ => exact Nat.succ_pos _)
      have hm1 : 1 ≤ m := Nat.le_trans (by decide) hm_ge8; have hD_pos : 0 < D := Nat.le_trans (by decide : 1 ≤ 5) hswap.1
      have hb := Nat.mul_le_mul_left (3 ^ S) (bernoulli_mul_ge_m79 (rotX 0 (b0 :: bs)) D m hm1); rw [Nat.mul_add] at hb
      have hXm : (rotX 0 (b0 :: bs)) ^ m = rotX 0 (b0 :: bs) * (rotX 0 (b0 :: bs)) ^ (m - 1) := (by rw [Nat.mul_comm (rotX 0 (b0 :: bs))]; exact (congrArg ((rotX 0 (b0 :: bs)) ^ ·) (Nat.sub_add_cancel hm1).symm).trans (Nat.pow_succ _ _))
      have hDX := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le hX0_hi (Nat.mul_le_mul_right _ hm_ge8)) hD_pos
      have hD_lt : D * (rotX 0 (b0 :: bs)) ^ m < 3 ^ S * (m * D * (rotX 0 (b0 :: bs)) ^ (m - 1)) := (by rw [hXm, ← Nat.mul_assoc]; exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hDX (Nat.pow_pos hX_pos)) (Nat.le_of_eq (by ac_rfl)))
      have h2k_eq : 2 ^ k = 3 ^ S + D := (by dsimp only [D]; rw [Nat.add_comm]; exact (Nat.sub_add_cancel (Nat.le_of_lt hfb.hU)).symm); rw [h2k_eq, Nat.add_mul]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hD_lt _) hb)
    have hEliahou : 2 ^ (9 * k) * (2 * rotX 0 (b0 :: bs) - 5 * D) < 3 ^ (9 * S) * (2 * rotX 0 (b0 :: bs) + (6 * S - 5) * D) := (by have h2_9k : 2 ^ (9 * k) = (3 ^ S + D) ^ 9 := (by rw [Nat.mul_comm 9 k, Nat.pow_mul, (Nat.sub_add_cancel (Nat.le_of_lt hfb.hU)).symm, Nat.add_comm (3 ^ S)]); rw [h2_9k]; exact nogo4_eliahou_pow9_m79 h1636 (Nat.le_trans (by decide : 1 ≤ 5) hswap.1) hSD_lt (h5D_le 0) hX0_hi)
    have hD_gt_W : D < waveSum (b0 :: bs) := (by have h5 := h5D_le 0; dsimp only [rotX] at h5; rw [rotateBlocks] at h5; exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by decide : 2 < 5) (Nat.le_trans (by decide : 1 ≤ 5) hswap.1)) h5))
    have hndvd_ch : ¬ (D ∣ waveSum (b0 :: bs)) := (by rw [← hch]; exact hswap.2.2.2)
    have hrot_mod : ∀ t, rotU (t + m) (b0 :: bs) = rotU t (b0 :: bs) := fun t => by dsimp only [rotU]; have hadd : rotateBlocks (t + m) (b0 :: bs) = rotateBlocks t (rotateBlocks m (b0 :: bs)) := (by clear huniv hX_lo h5D_le hX_hi hX0_hi hSdW hEliahou hD_gt_W hndvd_ch; induction t with | zero => simp [rotateBlocks] | succ t ih => rw [Nat.succ_add, rotateBlocks_succ_m79, rotateBlocks_succ_m79, ih]); rw [hadd, ← hlen_ch, rotateBlocks_self_length]
    have hstep_mod : ∀ t, rotU (t + 1) (b0 :: bs) % 3 ≠ 0 := fun t => by obtain ⟨c0, crest, hrot⟩ := rotateBlocks_nonempty t b0 bs; have hc0 := hall_ab c0 (by rw [← mem_rotateBlocks_m79 t, hrot]; exact List.mem_cons_self _ _); have h1r : 1 ≤ ((rotateBlocks t (b0 :: bs)).headD b0).r := (by rw [hrot, List.headD_cons]; rcases hc0.1 with h2 | h1; { rw [h2]; decide }; rw [h1]; decide); have hvl := huniv.2.2.2.2.1 t 1 (by decide) h1r; rw [hrot, List.headD_cons, hc0.2] at hvl; intro h3; exact (by decide : ¬ (2 * 3 ^ (1 - 1) ∣ 1)) (hvl.mp (Nat.dvd_of_mod_eq_zero (by simpa using h3)))
    refine ⟨k, S, m, D, b0, bs, hMm, h1636, hmS, hk2, hcop, hfb.hU, hk_lt_23S, rfl, hswap.1, hswap.2.1, hswap.2.2.1, hSD_lt, hRhin, hR_ch, hRE_ch, hlen_ch, hall_ab, hPexp_ch, hMP_ch, hD_gt_W, fun j => ⟨(huniv.2.1 j).1, (huniv.2.1 j).2, ?_, h5D_le j, (hX_hi j).1, (hX_hi j).2⟩, hSdW, hEliahou, hndvd_ch⟩
    cases j with | zero => have := hstep_mod (m - 1); rw [Nat.sub_add_cancel (Nat.le_trans (by decide) hm_ge8)] at this; have h0m := hrot_mod 0; rw [Nat.zero_add] at h0m; rwa [← h0m] | succ j' => exact hstep_mod j'

theorem tminus_tplusd_bifurcation_bridge :
    (∀ (b0 : Block) (bs : List Block), 1 ≤ b0.u → ValidChain (b0 :: bs) b0.r b0.u → 3 ^ sumR (b0 :: bs) < 2 ^ sumRE (b0 :: bs) ∧ (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) * blockX b0 = waveSum (b0 :: bs)) ∧
    (∀ (b0 : Block) (bs : List Block), ValidChainMinus (b0 :: bs) b0.r b0.u → 2 ^ sumRE (b0 :: bs) < 3 ^ sumR (b0 :: bs) ∧ (3 ^ sumR (b0 :: bs) - 2 ^ sumRE (b0 :: bs)) * (2 ^ b0.r * b0.u + 1) = waveSum (b0 :: bs)) ∧
    (ValidChainMinus [{ r := 2, e := 1, u := 1 }] 2 1 ∧ iterTMinus 3 5 = 5 ∧ iterTMinus 11 17 = 17 ∧ iterTZ 1 (-1) = -1 ∧ iterTZ 3 (-5) = -5 ∧ iterTZ 11 (-17) = -17 ∧ (∀ M k : Nat, ∀ z : Int, (iterTZ k (-z) + iterTZMinus k z) % (M : Int) = 0)) ∧
    (let D₀ := 2 ^ 8 - 3 ^ 5; let Φ := geomSum (2 ^ 8) (3 ^ 5) 3; let C := correctionTermD D₀ 24 131; D₀ = 13 ∧ iterTPlusD D₀ 24 131 = 131 ∧ oddCountD D₀ 24 131 = 15 ∧ Φ * 131 = C ∧ Φ ∣ C ∧ ¬ ((D₀ * Φ) ∣ C)) ∧
    (oddCount5 50 7 = 29 ∧ 100000 * 2 ^ 50 < 5 ^ 29) ∧ (∀ B : Nat → Nat → Nat, (∀ K M, countEKPos K M ≤ B K M ∧ countEKNeg K M ≤ B K M) → ∀ K M, 3 ≤ K → 5 ≤ M → 2 ≤ B K M) ∧ (∀ fs : List Nat, listSqSum fs ≤ listMax fs * listSum fs) := by
  refine ⟨?_, ?_, ?_, ?_, five_n_plus_1_seven_growth_witness, symmetric_window_bound_nogo, list_sq_sum_le_max_mul_sum⟩
  · intro b0 bs hu0 hcyc; refine ⟨(m_block_cramer_master b0 bs hcyc).2, ?_⟩; have hw := m_block_wave_sum_cycle_eq b0 bs hu0 hcyc; have : (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) * blockX b0 = 2 ^ sumRE (b0 :: bs) * blockX b0 - 3 ^ sumR (b0 :: bs) * blockX b0 := Nat.mul_sub_right_distrib _ _ _; dsimp only [blockX] at *; omega
  · intro b0 bs hcyc; refine ⟨(tminus_m_block_cramer_master b0 bs hcyc).2, ?_⟩; have hw := tminus_m_block_wave_sum_cycle_eq b0 bs hcyc; rw [Nat.mul_sub_right_distrib]; omega
  · exact ⟨by simp [ValidChainMinus], TMinus_cycle_5, TMinus_cycle_17, TZ_neg_cycle_1, TZ_neg_cycle_5, TZ_neg_cycle_17, modular_symmetry_no_go⟩
  · have hcyc : iterTPlusD (2 ^ 8 - 3 ^ 5) (3 * 8) 131 = 131 := (by decide); have hS : oddCountD (2 ^ 8 - 3 ^ 5) (3 * 8) 131 = 3 * 5 := (by decide); have hdual := TPlusD_cycle_cyclotomic_duality (k₀ := 8) (S₀ := 5) (g := 3) (p := 131) (by decide) (by decide) (by decide) hcyc hS; have hndvd : ¬ ((2 ^ 8 - 3 ^ 5) ∣ 131) := (by decide); exact ⟨by decide, hcyc, hS, hdual.1, hdual.2.1, fun h => hndvd (hdual.2.2.mp h)⟩

private def minIdxIterT (n : Nat) : Nat → Nat | 0 => 0 | m + 1 => let j := minIdxIterT n m; if iterT (m + 1) n < iterT j n then m + 1 else j
private theorem minIdxIterT_spec (n : Nat) : ∀ m : Nat, minIdxIterT n m ≤ m ∧ ∀ j : Nat, j ≤ m → iterT (minIdxIterT n m) n ≤ iterT j n := by
  intro m; induction m with | zero => exact ⟨Nat.le_refl 0, fun j hj => by simp [minIdxIterT, Nat.le_zero.mp hj]⟩ | succ m ih =>
    simp only [minIdxIterT]; by_cases hlt : iterT (m + 1) n < iterT (minIdxIterT n m) n
    · rw [if_pos hlt]; refine ⟨Nat.le_refl _, fun j hj => ?_⟩; rcases Nat.eq_or_lt_of_le hj with rfl | hjlt; { exact Nat.le_refl _ }; exact Nat.le_trans (Nat.le_of_lt hlt) (ih.2 j (Nat.lt_succ_iff.mp hjlt))
    · rw [if_neg hlt]; refine ⟨Nat.le_succ_of_le ih.1, fun j hj => ?_⟩; rcases Nat.eq_or_lt_of_le hj with rfl | hjlt; { omega }; exact ih.2 j (Nat.lt_succ_iff.mp hjlt)
private theorem iterT_cycle_mul_m79 {n p : Nat} (hcyc : iterT p n = n) : ∀ q, iterT (q * p) n = n := fun q => by induction q with | zero => simp [iterT] | succ q ih => rw [Nat.succ_mul, iterT_add, ih, hcyc]
private theorem orb_of_one_or_two_m79 {n : Nat} (h : n = 1 ∨ n = 2) : ∀ t, iterT t n = 1 ∨ iterT t n = 2 := fun t => by induction t generalizing n with | zero => exact h | succ t ih => simp only [iterT]; rcases h with rfl | rfl; { exact ih (by right; decide) }; exact ih (by left; decide)
/-- Formalizes `AUDIT_20261203 §3 D1`: `PolyMinEKGrowth` + `Log23IrrationalityMeasure` + finite cycle check below `M₀` implies `CollatzConjecture`. -/
theorem d1_polyMinEK_collapses_both_halves {A C₁ : Nat} (hlog : Log23IrrationalityMeasure A C₁) (hPoly : PolyMinEKGrowth A) (hfin : ∀ n p : Nat, 1 ≤ n → n ≤ (max (max (Classical.choose hPoly) C₁) 2) ^ (A + 2) → 1 ≤ p → iterT p n = n → n = 1 ∨ n = 2) : CollatzConjecture := by
  rw [collatz_iff_orthogonal_halves]; refine ⟨half1_of_log23_and_poly_min_EK hlog hPoly, ?_⟩; intro n p hn hp hcyc; let j₀ := minIdxIterT n (p - 1); let n₀ := iterT j₀ n
  have hj₀_lt : j₀ < p := Nat.lt_of_le_of_lt (minIdxIterT_spec n (p - 1)).1 (by omega); have hn₀_pos : 1 ≤ n₀ := iterT_pos j₀ hn; have hcyc₀ : iterT p n₀ = n₀ := (by dsimp only [n₀]; rw [← iterT_add, Nat.add_comm j₀ p, iterT_add, hcyc])
  have hmin₀ : ∀ k : Nat, n₀ ≤ iterT k n₀ := fun k => by dsimp only [n₀]; rw [← iterT_add]; have hdiv : j₀ + k = ((j₀ + k) / p) * p + (j₀ + k) % p := (by rw [Nat.mul_comm]; exact (Nat.div_add_mod (j₀ + k) p).symm); rw [hdiv, iterT_add, iterT_cycle_mul_m79 hcyc _]; exact (minIdxIterT_spec n (p - 1)).2 _ (Nat.le_pred_of_lt (Nat.mod_lt _ hp))
  have hn₀_12 := hfin n₀ p hn₀_pos (cycle_min_le_of_log23_and_poly_min_EK hlog (Classical.choose_spec hPoly) hn₀_pos hmin₀) hp hcyc₀; rw [show n = iterT (p - j₀) n₀ by dsimp only [n₀]; rw [← iterT_add, show j₀ + (p - j₀) = p by omega, hcyc]]; exact orb_of_one_or_two_m79 hn₀_12 (p - j₀)
theorem s5c2b3_half1_barrier_summary :
    (∃ (x b : Nat → Nat), (∀ t, b t = 0 ∨ b t = 1) ∧ x 0 = 1 ∧ (∀ t, (t + 1) ^ 2 ≤ x t) ∧ (∀ k, 1 ≤ k → 2 ^ k < 3 ^ seqSum b k 0) ∧ (∃ M₁ M₂, 1 ≤ M₁ ∧ 1 ≤ M₂ ∧ ∀ t m, 2 ^ m ≤ M₂ * 3 ^ seqSum b m t ∧ 3 ^ seqSum b m t ≤ M₁ * 2 ^ m) ∧ (∃ M₁', 1 ≤ M₁' ∧ ∀ t, 2 * x t ≤ M₁' * (t + 1) ^ 1 * (2 * x 0 + t)) ∧ (∀ L t₁ t₂, 4000 ≤ L → t₁ < t₂ → x t₁ < 2 ^ L → x t₂ < 2 ^ L → bitPackSeq L t₁ b ≠ bitPackSeq L t₂ b) ∧ (∀ K, 1 ≤ K → x 0 < 2 ^ K) ∧ ¬ EventuallyPeriodicSeq b) ∧
    (∀ {A C₁ : Nat}, Log23IrrationalityMeasure A C₁ → ∀ (hPoly : PolyMinEKGrowth A), (∀ n p, 1 ≤ n → n ≤ (max (max (Classical.choose hPoly) C₁) 2) ^ (A + 2) → 1 ≤ p → iterT p n = n → n = 1 ∨ n = 2) → CollatzConjecture) :=
  ⟨abstract_cross_scale_B_ge_1_unclosability_nogo, fun hlog hPoly hfin => d1_polyMinEK_collapses_both_halves hlog hPoly hfin⟩
/-- Master Stage 8 barrier-bridge theorem assembling `O0`, `O1` iff, `No-Go #4`, `3n-1`/`5n+1`/`3n+13`, and `S5-C2b.3`/`D1`. -/
theorem stage8_measure_zero_rational_barrier_master {A C₁ : Nat} (hlog : Log23IrrationalityMeasure A C₁) (M : Nat) :
    (CollatzConjecture ↔ (∀ n, 1 ≤ n → EventuallyPeriodicParity n) ∧ NoNonTrivialPositiveCycles) ∧
    (NoNonTrivialPositiveCycles ↔ ¬ ∃ (b0 : Block) (rest : List Block), (∀ b ∈ b0 :: rest, 1 ≤ b.r ∧ 1 ≤ b.e) ∧ 3 ^ sumR (b0 :: rest) < 2 ^ sumRE (b0 :: rest) ∧ (2 ^ sumRE (b0 :: rest) - 3 ^ sumR (b0 :: rest)) ∣ waveSum (b0 :: rest) ∧ (2 ^ sumRE (b0 :: rest) - 3 ^ sumR (b0 :: rest)) < waveSum (b0 :: rest)) ∧
    (∃ (k S m D : Nat) (b0 : Block) (bs : List Block), M ≤ m ∧ 1636 ≤ S ∧ m < S ∧ 2 ≤ k ∧ Nat.gcd k S = 1 ∧ 3 ^ S < 2 ^ k ∧ 2 ^ k < 2 * 3 ^ S ∧ D = 2 ^ k - 3 ^ S ∧ 5 ≤ D ∧ S * D < 3 ^ S ∧ 3 ^ S ≤ C₁ * k ^ A * D ∧ sumR (b0 :: bs) = S ∧ sumRE (b0 :: bs) = k ∧ (b0 :: bs).length = m ∧ expansiveBlockCount (b0 :: bs) = 2 * S - k ∧ M ≤ expansiveBlockCount (b0 :: bs) ∧ (∀ j, 1 ≤ rotU j (b0 :: bs) ∧ rotU j (b0 :: bs) % 2 = 1 ∧ rotU j (b0 :: bs) % 3 ≠ 0 ∧ 5 * D ≤ 2 * rotX j (b0 :: bs) ∧ (rotX j (b0 :: bs)) ^ 100 < D ^ 137 ∧ 3 * rotX j (b0 :: bs) + D < D ^ 2) ∧ ¬ (D ∣ waveSum (b0 :: bs))) ∧
    (oddCount5 50 7 = 29 ∧ 100000 * 2 ^ 50 < 5 ^ 29) ∧ (iterTMinus 3 5 = 5 ∧ iterTMinus 11 17 = 17 ∧ iterTZ 1 (-1) = -1 ∧ iterTZ 3 (-5) = -5 ∧ iterTZ 11 (-17) = -17) ∧ (∀ B : Nat → Nat → Nat, (∀ K M, countEKPos K M ≤ B K M ∧ countEKNeg K M ≤ B K M) → ∀ K M, 3 ≤ K → 5 ≤ M → 2 ≤ B K M) := by
  obtain ⟨k, S, m, D, b0, bs, hM, h1636, hmS, hk2, hcop, h32, h23, hD, h5, _, _, hSD, hRh, hR, hRE, hlen, _, hP, hMP, _, hJ, _, _, hnd⟩ := uniform_rational_glued_barrier_nogo4 hlog M
  exact ⟨collatz_iff_orthogonal_halves, half2_iff_no_nontrivial_waveSum_dvd, ⟨k, S, m, D, b0, bs, hM, h1636, hmS, hk2, hcop, h32, h23, hD, h5, hSD, hRh, hR, hRE, hlen, hP, hMP, fun j => let hj := hJ j; ⟨hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2⟩, hnd⟩, five_n_plus_1_seven_growth_witness, ⟨TMinus_cycle_5, TMinus_cycle_17, TZ_neg_cycle_1, TZ_neg_cycle_5, TZ_neg_cycle_17⟩, symmetric_window_bound_nogo⟩
end CollatzResearch
