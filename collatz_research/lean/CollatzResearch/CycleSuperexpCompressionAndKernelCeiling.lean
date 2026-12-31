import CollatzResearch.BlockCircuitExact
import CollatzResearch.AntipodalAndCyclotomicObstruction
import CollatzResearch.EliahouDistinctProductAndBoundedRCollapse
import CollatzResearch.EliahouTightFareyAndBillionStepExclusion
import CollatzResearch.ConstantRPullbackTowerAndDivergentTail
import CollatzResearch.Half1Reduction

/-!
# Round 2 Draft 4 (Route B3): Super-Exponential Quotient Compression & Primitive-Kernel GCD Ceiling

Pure `Init` Lean 4 formalization (zero Mathlib, zero `sorryAx`, zero custom axioms,
zero `native_decide`, zero enumeration) of Draft 4 Theorem 4.1:
1. `cycle_primitive_kernel_gcd_ceiling`: Under `Log23IrrationalityMeasure A C₁` and `2 ≤ n`
   with `hsim`, `9 * g < C₁ * (k / g) ^ A * (len2 S + 1)` where `g = Nat.gcd k S`.
2. `cycle_parametric_quotient_compression`: Parametric `(A, C₁, E)` quotient compression
   `(C₁ * (2 * S) ^ (A + 1)) ^ (E + 1) ≤ 3 ^ S → n ^ E < D`.
3. `cycle_superexp_quotient_compression_rhin14`: Concrete Rhin `(14, 458)` compression on
   `1340000000000000000 ≤ n` yielding `n ^ 1000 < D`, `n < D`, `¬ (D ∣ n)`,
   `correctionTerm k n < D ^ 2`, `9 * g < 458 * k₀ ^ 14 * (len2 S + 1)`, `3 ≤ k₀`, and `5 ≤ D₀`.
4. `cycle_coprime_quotient_nondivisibility_lock`: Any factorization `D = prodList ms` with
   `ms.length ≤ 1000` has a factor `M ∈ ms` with `n < M`, `¬ (M ∣ n)`, `Nat.gcd M n < M`,
   and globally `D_free = D / Nat.gcd D n` satisfies `D ^ 999 < D_free ^ 1000`,
   `D_free ∣ correctionTerm k n`, and `¬ (D_free ∣ n)`.
-/

namespace CollatzResearch

private theorem pow_le_pow_left_r2d {a b : Nat} (hle : a ≤ b) : ∀ n : Nat, a ^ n ≤ b ^ n :=
  fun n => Nat.pow_le_pow_left hle n

private theorem pow_lt_pow_left_r2d {a b : Nat} (hlt : a < b) :
    ∀ n : Nat, 1 ≤ n → a ^ n < b ^ n := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _
    cases n with
    | zero => simpa using hlt
    | succ n' =>
      have hn := ih (by omega)
      rw [Nat.pow_succ a (n' + 1), Nat.pow_succ b (n' + 1)]
      have hpos : 0 < b ^ (n' + 1) := Nat.pow_pos (by omega)
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right a (Nat.le_of_lt hn))
        (Nat.mul_lt_mul_of_pos_left hlt hpos)

private theorem bernoulli_pow_succ_ge (d : Nat) (hd : 1 ≤ d) :
    2 * d ^ d ≤ (d + 1) ^ d := by
  have h : ∀ t : Nat, d ^ t + t * d ^ (t - 1) ≤ (d + 1) ^ t := by
    intro t
    cases t with
    | zero => simp
    | succ t =>
      simp only [Nat.add_sub_cancel]
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Nat.pow_succ (d + 1) (t + 1)]
        have hmul := Nat.mul_le_mul_right (d + 1) ih
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add] at hmul
        have hx1 : d ^ (t + 1) * d = d ^ (t + 1 + 1) := (Nat.pow_succ d (t + 1)).symm
        have hx2 : (t + 1) * d ^ t * d = (t + 1) * d ^ (t + 1) := by
          rw [Nat.mul_assoc (t + 1) (d ^ t) d, ← Nat.pow_succ]
        have hx3 : d ^ (t + 1) * 1 = d ^ (t + 1) := Nat.mul_one _
        have hx4 : (t + 1) * d ^ t * 1 = (t + 1) * d ^ t := Nat.mul_one _
        rw [hx1, hx2, hx3, hx4] at hmul
        have hadd : (t + 1 + 1) * d ^ (t + 1) = d ^ (t + 1) + (t + 1) * d ^ (t + 1) := by
          rw [Nat.add_mul (t + 1) 1, Nat.one_mul, Nat.add_comm]
        omega
  have h1 := h d
  have hd1 : d = (d - 1) + 1 := by omega
  have hterm : d ^ d = d * d ^ (d - 1) := by
    conv => lhs; rhs; rw [hd1]
    rw [Nat.pow_succ, Nat.mul_comm (d ^ (d - 1)) d]
  omega

private theorem cycle_min_ge_27_of_iterT {n k : Nat}
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hcyc : iterT k n = n)
    (hmin : ∀ j : Nat, j < k → n ≤ iterT j n) :
    27 ≤ n ∧ 1 ≤ oddCount k n ∧ 3 ^ oddCount k n < 2 ^ k := by
  obtain ⟨b0, rest, hn_eq, hall, _, hsumRE, hcyc_chain, _⟩ :=
    iterT_min_cycle_to_validChain hn hk hcyc hmin
  have hmin_b : ∀ b ∈ b0 :: rest, blockX b0 ≤ blockX b := by
    intro b hb
    have htraj := validChain_trajectory_eq_waveSum b0 rest b0.r b0.u hcyc_chain hall
      (hall b0 (List.mem_cons_self _ _)).1 (hall b0 (List.mem_cons_self _ _)).2.2
    -- Wait: check if every blockX b is an iterT j n for j < k
    have hmem_iter : ∀ (l : List Block) (r_end u_end t0 : Nat),
        ValidChain l r_end u_end →
        (∀ x ∈ l, 1 ≤ x.r ∧ 1 ≤ x.e ∧ 1 ≤ x.u) →
        match l with
        | [] => True
        | hd :: _ => ∀ x ∈ l, ∃ j : Nat, j < sumRE l ∧ iterT j (blockX hd) = blockX x := by
      intro l
      induction l with
      | nil => intro _ _ _ _ _; trivial
      | cons hd tl ih =>
        intro r_end u_end t0 hval hall_l x hx
        rcases List.mem_cons.mp hx with rfl | hx_tl
        · refine ⟨0, ?_, rfl⟩
          have hhd := hall_l x (List.mem_cons_self _ _)
          simp only [sumRE]; omega
        · cases tl with
          | nil => simp at hx_tl
          | cons nxt tl2 =>
            rcases hval with ⟨he_hd, htr_hd, hrest⟩
            have hhd := hall_l hd (List.mem_cons_self _ _)
            have hnxt := hall_l nxt (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
            have hstep := validChain_trajectory_eq_waveSum hd [] nxt.r nxt.u
              ⟨he_hd, htr_hd⟩ (fun z hz => by simp at hz; subst hz; exact hhd) hnxt.1 hnxt.2.2
            dsimp only at hstep
            have hstep_eq : iterT (hd.r + hd.e) (blockX hd) = blockX nxt := by
              simpa [sumRE, blockX] using hstep.1
            obtain ⟨j, hj_lt, hj_eq⟩ := ih r_end u_end 0 hrest
              (fun z hz => hall_l z (List.mem_cons_of_mem _ hz)) x hx_tl
            refine ⟨(hd.r + hd.e) + j, ?_, ?_⟩
            · change hd.r + hd.e + j < hd.r + hd.e + sumRE (nxt :: tl2)
              omega
            · rw [iterT_add, hstep_eq, hj_eq]
    obtain ⟨j, hj_lt, hj_eq⟩ := hmem_iter (b0 :: rest) b0.r b0.u 0 hcyc_chain hall b hb
    rw [hsumRE] at hj_lt
    have hxb0 : blockX b0 = n := by unfold blockX; exact hn_eq.symm
    rw [hxb0] at hj_eq
    rw [hxb0, ← hj_eq]
    exact hmin j hj_lt
  have hnt : 1 < blockX b0 := by unfold blockX; omega
  have h27 := (nontrivial_cycle_min_ge_27 b0 rest hall hcyc_chain hnt hmin_b).2.2.2
  have hn27 : 27 ≤ n := by unfold blockX at h27; omega
  have hS_pos : 1 ≤ oddCount k n := by
    by_cases h0 : oddCount k n = 0
    · exfalso
      have hC0 : ∀ t x : Nat, oddCount t x = 0 → correctionTerm t x = 0 := by
        intro t
        induction t with
        | zero => intro x _; rfl
        | succ t ih =>
          intro x hS
          simp only [oddCount] at hS
          have hSt : oddCount t x = 0 := by omega
          have hp : parity t x = 0 := by omega
          simp only [correctionTerm, hp, ite_true]
          exact ih x hSt
      have hid := trajectory_identity k n
      rw [hcyc, h0, hC0 k n h0] at hid
      simp only [Nat.pow_zero, Nat.one_mul, Nat.add_zero] at hid
      have h2ge2 : 2 ≤ 2 ^ k := by
        have hk' : k = (k - 1) + 1 := by omega
        rw [hk', Nat.pow_succ]
        have hpos : 0 < 2 ^ (k - 1) := Nat.pow_pos (by decide)
        omega
      have hmul : 2 * n ≤ 2 ^ k * n := Nat.mul_le_mul_right n h2ge2
      omega
    · omega
  have h3lt2 : 3 ^ oddCount k n < 2 ^ k := by
    have hC_pos : 1 ≤ correctionTerm k n := by
      have hlo := correctionTerm_lower_bound k n
      have h3ge3 : 3 ≤ 3 ^ oddCount k n := by
        have : 3 ^ 1 ≤ 3 ^ oddCount k n := Nat.pow_le_pow_right (by decide : 0 < 3) hS_pos
        simpa using this
      have h2lt3 : 2 ^ oddCount k n < 3 ^ oddCount k n := by
        have hgen : ∀ s : Nat, 1 ≤ s → 2 ^ s < 3 ^ s := by
          intro s
          induction s with
          | zero => intro h; omega
          | succ s ih =>
            intro _
            cases s with
            | zero => decide
            | succ s' =>
              have := ih (by omega)
              rw [Nat.pow_succ 2, Nat.pow_succ 3]; omega
        exact hgen (oddCount k n) hS_pos
      omega
    have hid := trajectory_identity k n
    rw [hcyc] at hid
    rcases Nat.lt_or_ge (3 ^ oddCount k n) (2 ^ k) with hok | hbad
    · exact hok
    · exfalso
      have hmul := Nat.mul_le_mul_right n hbad
      omega
  exact ⟨hn27, hS_pos, h3lt2⟩

/-- Theorem 4.1(2): Primitive-kernel cyclotomic GCD ceiling (`9 * g < C₁ * k₀ ^ A * (len2 S + 1)`). -/
theorem cycle_primitive_kernel_gcd_ceiling {A C₁ n k : Nat}
    (hlog : Log23IrrationalityMeasure A C₁)
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hcyc : iterT k n = n)
    (hsim : ∀ i j, i < j → j < k → iterT i n ≠ iterT j n)
    (hmin : ∀ j : Nat, j < k → n ≤ iterT j n) :
    let S := oddCount k n
    let g := Nat.gcd k S
    9 * g < C₁ * (k / g) ^ A * (len2 S + 1) := by
  intro S g
  obtain ⟨hn27, hS_pos, h3lt2⟩ := cycle_min_ge_27_of_iterT hn hk hcyc hmin
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left S (by omega)
  let k₀ := k / g
  let S₀ := S / g
  have hk_eq : k = g * k₀ := by
    have hd := Nat.mul_div_cancel' (Nat.gcd_dvd_left k S)
    exact hd.symm
  have hS_eq : S = g * S₀ := by
    have hd := Nat.mul_div_cancel' (Nat.gcd_dvd_right k S)
    exact hd.symm
  have hS₀_pos : 1 ≤ S₀ := by
    rcases Nat.eq_zero_or_pos S₀ with h0 | hp
    · exfalso; rw [h0, Nat.mul_zero] at hS_eq; omega
    · exact hp
  have h3lt2_0 : 3 ^ S₀ < 2 ^ k₀ := by
    rcases Nat.lt_or_ge (3 ^ S₀) (2 ^ k₀) with hok | hbad
    · exact hok
    · exfalso
      have hp := Nat.pow_le_pow_left hbad g
      rw [← Nat.pow_mul 2 k₀ g, ← Nat.pow_mul 3 S₀ g, Nat.mul_comm k₀ g, Nat.mul_comm S₀ g,
          ← hk_eq, ← hS_eq] at hp
      dsimp only [S] at hp
      omega
  have hk₀_ge2 : 2 ≤ k₀ := by
    rcases Nat.lt_or_ge k₀ 2 with hlt | hge
    · exfalso
      have hk0_le1 : k₀ ≤ 1 := by omega
      have h2_le : 2 ^ k₀ ≤ 2 := by
        have : 2 ^ k₀ ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide : 0 < 2) hk0_le1
        simpa using this
      have h3_ge : 3 ≤ 3 ^ S₀ := by
        have : 3 ^ 1 ≤ 3 ^ S₀ := Nat.pow_le_pow_right (by decide : 0 < 3) hS₀_pos
        simpa using this
      omega
    · exact hge
  have hrhin0 := hlog.2 k₀ S₀ hk₀_ge2 hS₀_pos h3lt2_0
  let d := C₁ * k₀ ^ A
  have hd_pos : 1 ≤ d := Nat.mul_pos hlog.1 (Nat.pow_pos (by omega))
  have hpow_ratio : (d + 1) * 3 ^ S₀ ≤ d * 2 ^ k₀ := by
    rw [Nat.add_mul, Nat.one_mul]
    have : d * (2 ^ k₀ - 3 ^ S₀) = d * 2 ^ k₀ - d * 3 ^ S₀ := Nat.mul_sub_left_distrib d _ _
    have hle : d * 3 ^ S₀ ≤ d * 2 ^ k₀ := Nat.mul_le_mul_left d (Nat.le_of_lt h3lt2_0)
    have hrhin0' : 3 ^ S₀ ≤ d * (2 ^ k₀ - 3 ^ S₀) := hrhin0
    omega
  have hel := (simple_cycle_eliahou_pow9_bound hcyc hS_pos hsim (by omega : 3 ≤ n) hmin).1
  have hpow9_S : 2 ^ (9 * k) < 2 * S * 3 ^ (9 * S) := by
    have h49_lhs : 49 ≤ 2 * n - 5 := by omega
    have h_rhs : 2 * n + 6 * S - 5 < 2 * S * (2 * n - 5) := by
      have h1 : 6 * S < (2 * S - 1) * 49 := by omega
      have h2 : (2 * S - 1) * 49 ≤ (2 * S - 1) * (2 * n - 5) := Nat.mul_le_mul_left _ h49_lhs
      simp only [Nat.mul_sub_right_distrib, Nat.one_mul] at h1 h2
      have h3 : 2 * n - 5 ≤ 2 * S * (2 * n - 5) := Nat.le_mul_of_pos_left (2 * n - 5) (by omega)
      omega
    have h1 : 2 ^ (9 * k) * (2 * n - 5) < (2 * S * 3 ^ (9 * S)) * (2 * n - 5) := by
      have hR : (2 * S * 3 ^ (9 * S)) * (2 * n - 5) = 3 ^ (9 * S) * (2 * S * (2 * n - 5)) := by ac_rfl
      rw [hR]
      have hlt_mul : 3 ^ (9 * S) * (2 * n + 6 * S - 5) < 3 ^ (9 * S) * (2 * S * (2 * n - 5)) :=
        Nat.mul_lt_mul_of_pos_left h_rhs (Nat.pow_pos (by decide))
      exact Nat.lt_trans hel hlt_mul
    exact Nat.lt_of_mul_lt_mul_right h1
  have hd_9g_lt : (d + 1) ^ (9 * g) < 2 * S * d ^ (9 * g) := by
    have h1 := pow_le_pow_left_r2d hpow_ratio (9 * g)
    rw [Nat.mul_pow (d + 1) (3 ^ S₀) (9 * g), Nat.mul_pow d (2 ^ k₀) (9 * g),
        ← Nat.pow_mul 3 S₀ (9 * g), ← Nat.pow_mul 2 k₀ (9 * g)] at h1
    have hS9 : S₀ * (9 * g) = 9 * S := by rw [hS_eq]; ac_rfl
    have hk9 : k₀ * (9 * g) = 9 * k := by rw [hk_eq]; ac_rfl
    rw [hS9, hk9] at h1
    have h2 : d ^ (9 * g) * 2 ^ (9 * k) < d ^ (9 * g) * (2 * S * 3 ^ (9 * S)) :=
      Nat.mul_lt_mul_of_pos_left hpow9_S (Nat.pow_pos hd_pos)
    have h3 : (d + 1) ^ (9 * g) * 3 ^ (9 * S) < (2 * S * d ^ (9 * g)) * 3 ^ (9 * S) := by
      have hL : d ^ (9 * g) * 2 ^ (9 * k) = 2 ^ (9 * k) * d ^ (9 * g) := by ac_rfl
      have hR : d ^ (9 * g) * (2 * S * 3 ^ (9 * S)) = (2 * S * d ^ (9 * g)) * 3 ^ (9 * S) := by ac_rfl
      omega
    exact Nat.lt_of_mul_lt_mul_right h3
  let t := len2 S + 1
  have h2S_le : 2 * S ≤ 2 ^ t := by
    have hb := (pow2_len2_bounds hS_pos).2.2
    dsimp only [t]
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ len2 S) 2]
    have hmul2 : 2 * S < 2 * 2 ^ len2 S := Nat.mul_lt_mul_of_pos_left hb (by decide)
    omega
  rcases Nat.lt_or_ge (9 * g) (d * t) with hok | hbad
  · exact hok
  · exfalso
    have hbern_d := bernoulli_pow_succ_ge d hd_pos
    have hbern_dt : 2 ^ t * d ^ (d * t) ≤ (d + 1) ^ (d * t) := by
      have h1 := pow_le_pow_left_r2d hbern_d t
      rw [Nat.mul_pow 2 (d ^ d) t, ← Nat.pow_mul d d t, ← Nat.pow_mul (d + 1) d t] at h1
      exact h1
    have hrem : d ^ (9 * g - d * t) ≤ (d + 1) ^ (9 * g - d * t) :=
      pow_le_pow_left_r2d (by omega : d ≤ d + 1) (9 * g - d * t)
    have hcomb := Nat.mul_le_mul hbern_dt hrem
    have hexp1 : d ^ (d * t) * d ^ (9 * g - d * t) = d ^ (9 * g) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hexp2 : (d + 1) ^ (d * t) * (d + 1) ^ (9 * g - d * t) = (d + 1) ^ (9 * g) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hL : 2 ^ t * d ^ (d * t) * d ^ (9 * g - d * t) = 2 ^ t * d ^ (9 * g) := by
      rw [Nat.mul_assoc, hexp1]
    rw [hL, hexp2] at hcomb
    have h2S_mul : 2 * S * d ^ (9 * g) ≤ 2 ^ t * d ^ (9 * g) :=
      Nat.mul_le_mul_right _ h2S_le
    omega

/-- Parametric general `(A, C₁, E)` quotient compression theorem. -/
theorem cycle_parametric_quotient_compression {A C₁ E n k : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) (_hE : 1 ≤ E)
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hcyc : iterT k n = n)
    (hsim : ∀ i j, i < j → j < k → iterT i n ≠ iterT j n)
    (hmin : ∀ j : Nat, j < k → n ≤ iterT j n)
    (hpow : (C₁ * (2 * oddCount k n) ^ (A + 1)) ^ (E + 1) ≤ 3 ^ oddCount k n) :
    n ^ E < 2 ^ k - 3 ^ oddCount k n := by
  let S := oddCount k n
  let D := 2 ^ k - 3 ^ S
  obtain ⟨hn27, hS_pos, h3lt2⟩ := cycle_min_ge_27_of_iterT hn hk hcyc hmin
  have hpl := simple_cycle_oddCount_power_law_of_log23 hlog hcyc hS_pos hsim (by omega : 3 ≤ n) hmin
  have hn_lt : n < C₁ * (2 * S) ^ (A + 1) := by
    dsimp only [S]
    have : n ≤ 3 * (2 * n - 5) := by omega
    omega
  have hk_le : k ≤ 2 * S := cycle_k_le_two_mul_oddCount (by omega : 1 ≤ n) hcyc
  have hk2 : 2 ≤ k := by
    rcases Nat.lt_or_ge k 2 with hlt | hge
    · exfalso
      have hk1 : k = 1 := by omega
      have h3ge : 3 ≤ 3 ^ S := by
        have : 3 ^ 1 ≤ 3 ^ S := Nat.pow_le_pow_right (by decide : 0 < 3) hS_pos
        simpa using this
      have h2pow : 2 ^ k = 2 := by rw [hk1]
      dsimp only [S] at h3ge
      omega
    · exact hge
  have hrhin := hlog.2 k S hk2 hS_pos h3lt2
  have hrhin2 : 3 ^ S ≤ C₁ * (2 * S) ^ A * D := by
    have hp : k ^ A ≤ (2 * S) ^ A := pow_le_pow_left_r2d hk_le A
    exact Nat.le_trans hrhin (Nat.mul_le_mul_right D (Nat.mul_le_mul_left C₁ hp))
  have hrhin3 : 3 ^ S ≤ C₁ * (2 * S) ^ (A + 1) * D := by
    have h2S_pos : 1 ≤ 2 * S := by omega
    have hp : (2 * S) ^ A ≤ (2 * S) ^ (A + 1) :=
      Nat.pow_le_pow_right (by omega : 0 < 2 * S) (by omega)
    exact Nat.le_trans hrhin2 (Nat.mul_le_mul_right D (Nat.mul_le_mul_left C₁ hp))
  let B := C₁ * (2 * S) ^ (A + 1)
  have hB_pos : 1 ≤ B := by
    dsimp only [B]
    exact Nat.mul_pos hlog.1 (Nat.pow_pos (by omega))
  have hnE : n ^ E < B ^ E := pow_lt_pow_left_r2d hn_lt E _hE
  have hmul : n ^ E * B < B ^ (E + 1) := by
    rw [Nat.pow_succ]
    exact Nat.mul_lt_mul_of_pos_right hnE hB_pos
  have hcomb : n ^ E * B < B * D := Nat.lt_of_lt_of_le hmul (Nat.le_trans hpow hrhin3)
  rw [Nat.mul_comm (n ^ E) B] at hcomb
  exact Nat.lt_of_mul_lt_mul_left hcomb

private theorem exp_30028_lt_pow3 : ∀ T : Nat, 20 ≤ T → 30028 * (T + 1) < 3 ^ (T - 1) := by
  intro T hT
  have hbase : 30028 * (20 + 1) < 3 ^ (20 - 1) := by decide
  have hT_eq : T = 20 + (T - 20) := by omega
  rw [hT_eq]
  generalize T - 20 = d
  induction d with
  | zero => exact hbase
  | succ d ih =>
    have h1 : 30028 * (20 + (d + 1) + 1) ≤ 3 * (30028 * (20 + d + 1)) := by omega
    have h2 : 20 + (d + 1) - 1 = (20 + d - 1) + 1 := by omega
    rw [h2, Nat.pow_succ 3, Nat.mul_comm (3 ^ (20 + d - 1)) 3]
    omega

private theorem exp_9_pow2_gt_7503872 : ∀ u : Nat, 30 ≤ u → 7503872 * (u + 1) < 9 * 2 ^ (u - 1) := by
  intro u hu
  have hbase : 7503872 * (30 + 1) < 9 * 2 ^ (30 - 1) := by decide
  have hu_eq : u = 30 + (u - 30) := by omega
  rw [hu_eq]
  generalize u - 30 = d
  induction d with
  | zero => exact hbase
  | succ d ih =>
    have h1 : 7503872 * (30 + (d + 1) + 1) ≤ 2 * (7503872 * (30 + d + 1)) := by omega
    have h2 : 30 + (d + 1) - 1 = (30 + d - 1) + 1 := by omega
    rw [h2, Nat.pow_succ 2]
    have h3 : 9 * (2 ^ (30 + d - 1) * 2) = 2 * (9 * 2 ^ (30 + d - 1)) := by
      rw [Nat.mul_comm (2 ^ (30 + d - 1)) 2, Nat.mul_left_comm]
    have h4 : 2 * (7503872 * (30 + d + 1)) < 2 * (9 * 2 ^ (30 + d - 1)) :=
      Nat.mul_lt_mul_of_pos_left ih (by decide)
    omega

set_option exponentiation.threshold 20000 in
/-- Theorem 4.1(1+2): Concrete Rhin `(14, 458)` super-exponential quotient compression and
    primitive-kernel ceiling (`n ^ 1000 < D`, `n < D`, `¬ (D ∣ n)`, `C_k < D^2`, `3 ≤ k₀`, `5 ≤ D₀`). -/
theorem cycle_superexp_quotient_compression_rhin14
    (hlog : Log23IrrationalityMeasure 14 458)
    {n k : Nat} (hn : 1340000000000000000 ≤ n) (hk : 1 ≤ k) (hcyc : iterT k n = n)
    (hsim : ∀ i j, i < j → j < k → iterT i n ≠ iterT j n)
    (hmin : ∀ j : Nat, j < k → n ≤ iterT j n) :
    let S := oddCount k n
    let D := 2 ^ k - 3 ^ S
    let g := Nat.gcd k S
    let k₀ := k / g
    let S₀ := S / g
    n ^ 1000 < D ∧ n < D ∧ ¬ (D ∣ n) ∧
    correctionTerm k n < D ^ 2 ∧
    9 * g < 458 * k₀ ^ 14 * (len2 S + 1) ∧
    3 ≤ k₀ ∧ 5 ≤ 2 ^ k₀ - 3 ^ S₀ := by
  intro S D g k₀ S₀
  obtain ⟨hn27, hS_pos, h3lt2⟩ := cycle_min_ge_27_of_iterT (by omega) hk hcyc hmin
  have h987 := simple_cycle_zero_rhin_987M_bound hcyc hS_pos hsim hn hmin
  have hS_ge : 623217985 ≤ S := h987.1
  let T := S / 15014
  have hT_ge : 41509 ≤ T := by dsimp only [T]; omega
  have h2S_lt_pow3 : 2 * S < 3 ^ (T - 1) := by
    have hle : 2 * S ≤ 30028 * (T + 1) := by dsimp only [T]; omega
    have hexp := exp_30028_lt_pow3 T (by omega)
    omega
  have hpow_15014 : (2 * S) ^ 15014 < 3 ^ (S - 15014) := by
    have h1 := pow_lt_pow_left_r2d h2S_lt_pow3 15014 (by omega)
    rw [← Nat.pow_mul 3 (T - 1) 15014] at h1
    have hexp_le : (T - 1) * 15014 ≤ S - 15014 := by dsimp only [T]; omega
    have h2 : 3 ^ ((T - 1) * 15014) ≤ 3 ^ (S - 15014) :=
      Nat.pow_le_pow_right (by decide : 0 < 3) hexp_le
    exact Nat.lt_of_lt_of_le h1 h2
  have h458_lt : 458 ^ 1001 < 3 ^ 6006 := by
    have h1 : 458 < 3 ^ 6 := by decide
    have h2 := pow_lt_pow_left_r2d h1 1001 (by omega)
    rw [← Nat.pow_mul 3 6 1001] at h2
    exact h2
  have hpow_prod : 458 ^ 1001 * (2 * S) ^ 15014 < 3 ^ S := by
    have h1 : 458 ^ 1001 * (2 * S) ^ 15014 < 3 ^ 6006 * 3 ^ (S - 15014) :=
      Nat.lt_of_le_of_lt
        (Nat.mul_le_mul_right ((2 * S) ^ 15014) (Nat.le_of_lt h458_lt))
        (Nat.mul_lt_mul_of_pos_left hpow_15014 (Nat.pow_pos (by decide : 0 < 3)))
    rw [← Nat.pow_add 3] at h1
    have h2 : 3 ^ (6006 + (S - 15014)) ≤ 3 ^ S :=
      Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
    exact Nat.lt_of_lt_of_le h1 h2
  have hpl := simple_cycle_oddCount_power_law_of_log23 hlog hcyc hS_pos hsim (by omega : 3 ≤ n) hmin
  have hn_lt : n < 458 * (2 * S) ^ 15 := by
    have h15 : (14 + 1 : Nat) = 15 := rfl
    rw [h15] at hpl
    dsimp only [S] at hpl ⊢
    have : n ≤ 3 * (2 * n - 5) := by omega
    omega
  have hk_le : k ≤ 2 * S := cycle_k_le_two_mul_oddCount (by omega : 1 ≤ n) hcyc
  have hk_ge2 : 2 ≤ k := by
    rcases Nat.lt_or_ge k 2 with hlt | hge
    · exfalso
      have hk1 : k = 1 := by omega
      have h3ge : 3 ≤ 3 ^ S := by
        have : 3 ^ 1 ≤ 3 ^ S := Nat.pow_le_pow_right (by decide : 0 < 3) hS_pos
        simpa using this
      have h2pow : 2 ^ k = 2 := by rw [hk1]
      dsimp only [S] at h3ge
      omega
    · exact hge
  have hrhin := hlog.2 k S hk_ge2 hS_pos h3lt2
  have hrhin2 : 3 ^ S ≤ 458 * (2 * S) ^ 14 * D := by
    have hp : k ^ 14 ≤ (2 * S) ^ 14 := pow_le_pow_left_r2d hk_le 14
    exact Nat.le_trans hrhin (Nat.mul_le_mul_right D (Nat.mul_le_mul_left 458 hp))
  let B := 458 * (2 * S) ^ 14
  have hB_pos : 1 ≤ B := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  have hn1000_lt : n ^ 1000 * B < B * D := by
    have h1 := pow_lt_pow_left_r2d hn_lt 1000 (by omega)
    rw [Nat.mul_pow 458 ((2 * S) ^ 15) 1000, ← Nat.pow_mul (2 * S) 15 1000] at h1
    have h2 : 458 ^ 1000 * (2 * S) ^ (15 * 1000) * B = 458 ^ 1001 * (2 * S) ^ 15014 := by
      dsimp only [B]
      have h15k : 15 * 1000 = 15000 := rfl
      rw [h15k]
      have ha : 458 ^ 1000 * 458 = 458 ^ 1001 := (Nat.pow_succ 458 1000).symm
      have hb : (2 * S) ^ 15000 * (2 * S) ^ 14 = (2 * S) ^ 15014 := by
        rw [← Nat.pow_add (2 * S) 15000 14]
      calc (458 ^ 1000 * (2 * S) ^ 15000) * (458 * (2 * S) ^ 14)
          = (458 ^ 1000 * 458) * ((2 * S) ^ 15000 * (2 * S) ^ 14) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm ((2 * S) ^ 15000) 458 ((2 * S) ^ 14), ← Nat.mul_assoc]
        _ = 458 ^ 1001 * (2 * S) ^ 15014 := by rw [ha, hb]
    have h3 : n ^ 1000 * B < 458 ^ 1000 * (2 * S) ^ (15 * 1000) * B :=
      Nat.mul_lt_mul_of_pos_right h1 hB_pos
    rw [h2] at h3
    exact Nat.lt_of_lt_of_le (Nat.lt_trans h3 hpow_prod) hrhin2
  have hn1000_D : n ^ 1000 < D := by
    rw [Nat.mul_comm (n ^ 1000) B] at hn1000_lt
    exact Nat.lt_of_mul_lt_mul_left hn1000_lt
  have hn_lt_D : n < D := by
    have hle : n ≤ n ^ 1000 := by
      have : n ^ 1 ≤ n ^ 1000 := Nat.pow_le_pow_right (by omega : 0 < n) (by decide)
      simpa using this
    omega
  have hnot_dvd : ¬ (D ∣ n) := by
    intro hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hC_lt_D2 : correctionTerm k n < D ^ 2 := by
    have hid := trajectory_identity k n
    rw [hcyc] at hid
    have hC_eq : correctionTerm k n = D * n := by
      dsimp only [D, S] at h3lt2 ⊢
      rw [Nat.mul_sub_right_distrib]
      have hle : 3 ^ oddCount k n * n ≤ 2 ^ k * n := Nat.mul_le_mul_right n (Nat.le_of_lt h3lt2)
      omega
    rw [hC_eq, Nat.pow_two]
    exact Nat.mul_lt_mul_of_pos_left hn_lt_D (by omega)
  have hgcd := cycle_primitive_kernel_gcd_ceiling hlog (by omega) hk hcyc hsim hmin
  have hk₀_ge3 : 3 ≤ k₀ := by
    have hk_eq : k = g * k₀ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left k S)).symm
    have hS_eq : S = g * S₀ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right k S)).symm
    have hS₀_pos : 1 ≤ S₀ := by
      rcases Nat.eq_zero_or_pos S₀ with h0 | hp
      · exfalso; rw [h0, Nat.mul_zero] at hS_eq; omega
      · exact hp
    have h3lt2_0 : 3 ^ S₀ < 2 ^ k₀ := by
      rcases Nat.lt_or_ge (3 ^ S₀) (2 ^ k₀) with hok | hbad
      · exact hok
      · exfalso
        have hp := Nat.pow_le_pow_left hbad g
        rw [← Nat.pow_mul 2 k₀ g, ← Nat.pow_mul 3 S₀ g, Nat.mul_comm k₀ g, Nat.mul_comm S₀ g,
            ← hk_eq, ← hS_eq] at hp
        dsimp only [S] at hp
        omega
    have hk₀_ge2 : 2 ≤ k₀ := by
      rcases Nat.lt_or_ge k₀ 2 with hlt | hge
      · exfalso
        have hk0_le1 : k₀ ≤ 1 := by omega
        have h2_le : 2 ^ k₀ ≤ 2 := by
          have : 2 ^ k₀ ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide : 0 < 2) hk0_le1
          simpa using this
        have h3_ge : 3 ≤ 3 ^ S₀ := by
          have : 3 ^ 1 ≤ 3 ^ S₀ := Nat.pow_le_pow_right (by decide : 0 < 3) hS₀_pos
          simpa using this
        omega
      · exact hge
    by_cases hk2 : k₀ = 2
    · exfalso
      have h2_eq : 2 ^ k₀ = 4 := by simp [hk2]
      have hS₀_1 : S₀ = 1 := by
        rcases Nat.lt_or_ge S₀ 2 with h1 | h2
        · omega
        · exfalso
          have h3_ge : 3 ^ 2 ≤ 3 ^ S₀ := Nat.pow_le_pow_right (by decide : 0 < 3) h2
          omega
      have hg_eq : g = S := by rw [hS_eq, hS₀_1, Nat.mul_one]
      have hgcd' : 9 * g < 458 * k₀ ^ 14 * (len2 S + 1) := hgcd
      rw [hg_eq, hk2] at hgcd'
      have hcoeff : 458 * 2 ^ 14 = 7503872 := by decide
      rw [hcoeff] at hgcd'
      have hlen_S : 30 ≤ len2 S := by
        rcases Nat.lt_or_ge (len2 S) 30 with hlt | hok
        · exfalso
          have hS_lt := (pow2_len2_bounds hS_pos).2.2
          have h2_le : 2 ^ len2 S ≤ 2 ^ 29 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          have h29 : 2 ^ 29 = 536870912 := by decide
          omega
        · exact hok
      have hexp := exp_9_pow2_gt_7503872 (len2 S) hlen_S
      have h2lo := (pow2_len2_bounds hS_pos).2.1
      dsimp only [S] at hgcd' hexp hlen_S
      omega
    · omega
  have hD₀_ge5 : 5 ≤ 2 ^ k₀ - 3 ^ S₀ := by
    have hk_eq : k = g * k₀ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left k S)).symm
    have hS_eq : S = g * S₀ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right k S)).symm
    have hS₀_pos : 1 ≤ S₀ := by
      rcases Nat.eq_zero_or_pos S₀ with h0 | hp
      · exfalso; rw [h0, Nat.mul_zero] at hS_eq; omega
      · exact hp
    have h3lt2_0 : 3 ^ S₀ < 2 ^ k₀ := by
      rcases Nat.lt_or_ge (3 ^ S₀) (2 ^ k₀) with hok | hbad
      · exact hok
      · exfalso
        have hp := Nat.pow_le_pow_left hbad g
        rw [← Nat.pow_mul 2 k₀ g, ← Nat.pow_mul 3 S₀ g, Nat.mul_comm k₀ g, Nat.mul_comm S₀ g,
            ← hk_eq, ← hS_eq] at hp
        omega
    exact (denom_mod8_and_ge_five hS₀_pos h3lt2_0 (by omega)).2.1
  exact ⟨hn1000_D, hn_lt_D, hnot_dvd, hC_lt_D2, hgcd, hk₀_ge3, hD₀_ge5⟩

private def prodListNat : List Nat → Nat
  | [] => 1
  | m :: ms => m * prodListNat ms

private theorem prodListNat_le_pow (n : Nat) :
    ∀ ms : List Nat, (∀ m ∈ ms, m ≤ n) → prodListNat ms ≤ n ^ ms.length := by
  intro ms
  induction ms with
  | nil => intro _; simp [prodListNat]
  | cons m ms ih =>
    intro hall
    simp only [prodListNat, List.length_cons, Nat.pow_succ]
    have hm := hall m (List.mem_cons_self _ _)
    have htail := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    rw [Nat.mul_comm (n ^ ms.length) n]
    exact Nat.mul_le_mul hm htail

private theorem mem_dvd_prodListNat :
    ∀ (ms : List Nat) (m : Nat), m ∈ ms → m ∣ prodListNat ms := by
  intro ms
  induction ms with
  | nil => intro m hm; simp at hm
  | cons x xs ih =>
    intro m hm
    rcases List.mem_cons.mp hm with rfl | htl
    · exact Nat.dvd_mul_right m (prodListNat xs)
    · exact Nat.dvd_trans (ih m htl) (Nat.dvd_mul_left (prodListNat xs) x)

set_option exponentiation.threshold 20000 in
/-- Theorem 4.1(3): Multi-prime / coprime quotient non-divisibility lock (`D_free > D^(999/1000)`). -/
theorem cycle_coprime_quotient_nondivisibility_lock
    (hlog : Log23IrrationalityMeasure 14 458)
    {n k : Nat} (hn : 1340000000000000000 ≤ n) (hk : 1 ≤ k) (hcyc : iterT k n = n)
    (hsim : ∀ i j, i < j → j < k → iterT i n ≠ iterT j n)
    (hmin : ∀ j : Nat, j < k → n ≤ iterT j n) :
    let S := oddCount k n
    let D := 2 ^ k - 3 ^ S
    let gDn := Nat.gcd D n
    let Dfree := D / gDn
    (∀ ms : List Nat, ms.length ≤ 1000 → prodListNat ms = D →
      (∀ m ∈ ms, m ∣ correctionTerm k n) ∧
      ∃ m ∈ ms, n < m ∧ ¬ (m ∣ n) ∧ Nat.gcd m n < m) ∧
    gDn ≤ n ∧ gDn ^ 1000 < D ∧
    Dfree * gDn = D ∧ Dfree ∣ correctionTerm k n ∧ ¬ (Dfree ∣ n) ∧
    D ^ 999 < Dfree ^ 1000 := by
  intro S D gDn Dfree
  have hcomp := cycle_superexp_quotient_compression_rhin14 hlog hn hk hcyc hsim hmin
  dsimp only at hcomp
  rcases hcomp with ⟨hn1000_D, hn_lt_D, _, _, _, _, _⟩
  obtain ⟨_, hS_pos, h3lt2⟩ := cycle_min_ge_27_of_iterT (by omega) hk hcyc hmin
  have hD_pos : 1 ≤ D := by dsimp only [D, S] at h3lt2 ⊢; omega
  have hid := trajectory_identity k n
  rw [hcyc] at hid
  have hC_eq : correctionTerm k n = D * n := by
    dsimp only [D, S] at h3lt2 ⊢
    rw [Nat.mul_sub_right_distrib]
    have hle : 3 ^ oddCount k n * n ≤ 2 ^ k * n := Nat.mul_le_mul_right n (Nat.le_of_lt h3lt2)
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ms hlen hprod
    refine ⟨fun m hm => ?_, ?_⟩
    · have hmD : m ∣ D := by rw [← hprod]; exact mem_dvd_prodListNat ms m hm
      rw [hC_eq]
      exact Nat.dvd_trans hmD (Nat.dvd_mul_right D n)
    · by_cases hex : ∃ m ∈ ms, n < m
      · rcases hex with ⟨m, hm_mem, hm_gt⟩
        have hnot : ¬ (m ∣ n) := fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
        have hgcd_lt : Nat.gcd m n < m := by
          have := Nat.le_of_dvd (by omega : 0 < n) (Nat.gcd_dvd_right m n)
          omega
        exact ⟨m, hm_mem, hm_gt, hnot, hgcd_lt⟩
      · exfalso
        have hall_le : ∀ m ∈ ms, m ≤ n := by
          intro m hm
          rcases Nat.lt_or_ge n m with hgt | hle
          · exfalso; exact hex ⟨m, hm, hgt⟩
          · exact hle
        have hle_pow := prodListNat_le_pow n ms hall_le
        have hpow_le : n ^ ms.length ≤ n ^ 1000 :=
          Nat.pow_le_pow_right (by omega : 0 < n) hlen
        have hD_le : D ≤ n ^ 1000 := by rw [← hprod]; exact Nat.le_trans hle_pow hpow_le
        exact absurd hD_le (Nat.not_le_of_gt hn1000_D)
  · exact Nat.le_of_dvd (by omega : 0 < n) (Nat.gcd_dvd_right D n)
  · have hle : gDn ≤ n := Nat.le_of_dvd (by omega : 0 < n) (Nat.gcd_dvd_right D n)
    have hp := pow_le_pow_left_r2d hle 1000
    exact Nat.lt_of_le_of_lt hp hn1000_D
  · have hd := Nat.div_mul_cancel (Nat.gcd_dvd_left D n)
    exact hd
  · have hd : Dfree * gDn = D := Nat.div_mul_cancel (Nat.gcd_dvd_left D n)
    rw [hC_eq, ← hd, Nat.mul_assoc]
    exact Nat.dvd_mul_right Dfree (gDn * n)
  · intro hdvd
    have hle : Dfree ≤ n := Nat.le_of_dvd (by omega) hdvd
    have hg_le : gDn ≤ n := Nat.le_of_dvd (by omega : 0 < n) (Nat.gcd_dvd_right D n)
    have hD_eq : Dfree * gDn = D := Nat.div_mul_cancel (Nat.gcd_dvd_left D n)
    have hmul : D ≤ n * n := by rw [← hD_eq]; exact Nat.mul_le_mul hle hg_le
    have hpow2 : n * n ≤ n ^ 1000 := by
      have h1 : n ^ 2 ≤ n ^ 1000 := Nat.pow_le_pow_right (by omega : 0 < n) (by decide)
      rw [Nat.pow_two] at h1
      exact h1
    exact absurd (Nat.le_trans hmul hpow2) (Nat.not_le_of_gt hn1000_D)
  · have hle : gDn ≤ n := Nat.le_of_dvd (by omega : 0 < n) (Nat.gcd_dvd_right D n)
    have hg1000 : gDn ^ 1000 < D := by
      have hp := pow_le_pow_left_r2d hle 1000
      exact Nat.lt_of_le_of_lt hp hn1000_D
    have hg_pos : 0 < gDn := Nat.gcd_pos_of_pos_right D (by omega)
    have hg1000_pos : 0 < gDn ^ 1000 := Nat.pow_pos hg_pos
    have hD_eq : Dfree * gDn = D := Nat.div_mul_cancel (Nat.gcd_dvd_left D n)
    have h1 : D ^ 999 * gDn ^ 1000 < D ^ 1000 := by
      have hD1000 : D ^ 1000 = D ^ 999 * D := by rw [Nat.pow_succ]
      rw [hD1000]
      exact Nat.mul_lt_mul_of_pos_left hg1000 (Nat.pow_pos (by omega))
    have hD_pow : D ^ 1000 = Dfree ^ 1000 * gDn ^ 1000 := by
      rw [← hD_eq, Nat.mul_pow]
    rw [hD_pow] at h1
    exact Nat.lt_of_mul_lt_mul_right h1

end CollatzResearch
