module

public import Mathlib
public import Solution.ProbBounds
public import Solution.Counter
public import Solution.LogicTower
public import Solution.H1
public import Solution.H1Assemble
public import Solution.H2Balanced
public import Solution.H2Upper
public import Solution.H2Size
public import Solution.H2UnivSpec
public import Solution.H2UnivGlobal
public import Solution.H2UnivPriv
public import Solution.H2Univ

/-!
# Assembly of `Counter.H2` (Shelah–Spencer Section 4, `α = p/q`, `2 ≤ p < q`, `Nat.Coprime p q`)

Combines `LogicTower.logic_tower_main`, `H2Upper.prob_upper_fail_h2_le`,
`H2Size.prob_size_fail_h2_le`, and `H2Univ.prob_univ_fail_h2_le` along the parameter sequence
`B = tower T`, `K_max = B ^ 2`, `M = (T + 1) * B ^ 2`, `L = C_L p q * M`, `n = ⌈exp L⌉`
for `T = 100 * m + 25` and `T = 100 * m + 75` to prove `theorem H2_holds : Counter.H2`.
-/

@[expose] public section

open FirstOrder Filter MeasureTheory Finset unitInterval
open scoped Classical

namespace ShelahSpencerZeroOneLaw.H2Assemble

open ShelahSpencerZeroOneLaw.H1
open ShelahSpencerZeroOneLaw.LogicTower
open ShelahSpencerZeroOneLaw.H1Assemble
open ShelahSpencerZeroOneLaw.H2Balanced
open ShelahSpencerZeroOneLaw.H2Upper
open ShelahSpencerZeroOneLaw.H2Size
open ShelahSpencerZeroOneLaw.H2UnivSpec
open ShelahSpencerZeroOneLaw.H2UnivGlobal
open ShelahSpencerZeroOneLaw.H2UnivPriv
open ShelahSpencerZeroOneLaw.H2Univ

/-! ### Elementary Helpers -/

/-- Simple lower bound on factorials: `a ^ b ≤ (a + b)!`. -/
lemma pow_le_factorial_add (a : ℕ) : ∀ b : ℕ, a ^ b ≤ Nat.factorial (a + b)
  | 0 => by simpa [Nat.add_zero, pow_zero] using Nat.succ_le_of_lt (Nat.factorial_pos a)
  | b + 1 => by
    rw [show a + (b + 1) = (a + b) + 1 by omega, Nat.factorial_succ, pow_succ]
    calc a ^ b * a ≤ Nat.factorial (a + b) * a := Nat.mul_le_mul_right a (pow_le_factorial_add a b)
      _ ≤ Nat.factorial (a + b) * (a + b + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = (a + b + 1) * Nat.factorial (a + b) := by ring

/-- `Cused p q M` grows at most linearly in `M`: `Cused p q M ≤ M * Cused p q 1` for `1 ≤ M`. -/
lemma Cused_le_mul_one {p q M : ℕ} (hM : 1 ≤ M) :
    Cused p q M ≤ (M : ℝ) * Cused p q 1 := by
  unfold Cused
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hkr : (krH2 p q : ℝ) ≤ (M : ℝ) * (krH2 p q : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) (krH2 p q)]
  simp only [Nat.cast_one, mul_one, one_mul]
  linarith

/-- Constant governing the exponential decay of `qHitH2 p q M`: `exp (-A_pq * M) ≤ qHitH2 p q M`. -/
noncomputable def A_pq (p q : ℕ) : ℕ :=
  Nat.ceil (2 * CT p q (st p q) + 4 / cT p q (st p q)) + 100

lemma exp_neg_A_pq_le_qHitH2 (p q M : ℕ) :
    Real.exp (-((A_pq p q : ℝ) * (M : ℝ))) ≤ qHitH2 p q M := by
  unfold qHitH2
  have hcT_pos := cT_pos p q (st p q)
  have hinv_le : Real.exp (-(4 / cT p q (st p q))) ≤ (1 : ℝ) / 4 * cT p q (st p q) := by
    have h1 : 4 / cT p q (st p q) ≤ Real.exp (4 / cT p q (st p q)) := by
      linarith [Real.add_one_le_exp (4 / cT p q (st p q))]
    rw [Real.exp_neg]
    have h2 : (Real.exp (4 / cT p q (st p q)))⁻¹ ≤ (4 / cT p q (st p q))⁻¹ :=
      inv_anti₀ (by positivity) h1
    have h3 : (4 / cT p q (st p q))⁻¹ = (1 : ℝ) / 4 * cT p q (st p q) := by field_simp
    rwa [h3] at h2
  have hpow_ge : Real.exp (-((4 / cT p q (st p q)) * (M : ℝ))) ≤ ((1 : ℝ) / 4 * cT p q (st p q)) ^ M := by
    calc Real.exp (-((4 / cT p q (st p q)) * (M : ℝ)))
      _ = (Real.exp (-(4 / cT p q (st p q)))) ^ M := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ ((1 : ℝ) / 4 * cT p q (st p q)) ^ M :=
          pow_le_pow_left₀ (Real.exp_nonneg _) hinv_le M
  have hceil : 2 * CT p q (st p q) + 4 / cT p q (st p q) ≤ (A_pq p q : ℝ) := by
    unfold A_pq
    have h := Nat.le_ceil (2 * CT p q (st p q) + 4 / cT p q (st p q))
    push_cast; linarith
  calc Real.exp (-((A_pq p q : ℝ) * (M : ℝ)))
    _ ≤ Real.exp (-((2 * CT p q (st p q) + 4 / cT p q (st p q)) * (M : ℝ))) :=
        Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) M])
    _ = Real.exp (-((4 / cT p q (st p q)) * (M : ℝ))) * Real.exp (-2 * (M : ℝ) * CT p q (st p q)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ ((1 : ℝ) / 4 * cT p q (st p q)) ^ M * Real.exp (-2 * (M : ℝ) * CT p q (st p q)) :=
        mul_le_mul_of_nonneg_right hpow_ge (Real.exp_nonneg _)

/-- Scale multiplier for `L = C_L p q * M`. -/
noncomputable def C_L (p q : ℕ) : ℕ := 100 * q * (A_pq p q + 100)

/-! ### Core Asymptotic Step for `H2` -/

set_option maxHeartbeats 2000000 in
lemma h2_good_prob_ge_three_fourths (p q : ℕ) (hp : 2 ≤ p) (hpq : p < q)
    (hcop : Nat.Coprime p q) (hα : (0 : ℝ) < (p : ℝ) / (q : ℝ)) :
    ∃ T0 : ℕ, ∀ T : ℕ, T0 ≤ T →
      let B : ℕ := tower T
      let K_max : ℕ := B ^ 2
      let M : ℕ := max ((T + 1) * K_max) (max (2 * B ^ 2) ((T + 1) ^ 2))
      let L : ℕ := C_L p q * M
      let n : ℕ := Nat.ceil (Real.exp (L : ℝ))
      let S0 : ℕ := (T + 1) + (∑ i ∈ Finset.range (T + 1), tower i) + krH2 p q
      (K_max < tower (T + 1)) ∧
      (K_max + krH2 p q + 1 ≤ n ∧ 2 * (T + 1) + krH2 p q ≤ n) ∧
      (T ≤ n) ∧
      (3 : ENNReal) / 4 ≤ ShelahSpencerZeroOneLaw.sparseRandomGraph n ((p : ℝ) / (q : ℝ)) hα
        {G : SimpleGraph (Fin n) |
          (∀ X : Fin (3 * (q - p)) → Fin n,
            (Finset.univ.filter (fun z => evalNbhd (nbhdPredH2 p q hp) G X z)).card ≤ K_max) ∧
          (∃ X : Fin (3 * (q - p)) → Fin n,
            S0 ≤ (Finset.univ.filter (fun z => evalNbhd (nbhdPredH2 p q hp) G X z)).card) ∧
          UnivPairs (evalRel (relPredH2 p q) G) M} := by
  set CL := C_L p q
  set Apq := A_pq p q
  set Cused1 := Nat.ceil (Cused p q 1) + 1
  set CinvT := Nat.ceil (64 / cT p q (st p q)) + 1
  obtain ⟨T_up, hT_up⟩ := tower_pred_beats_linear (1000 * p * q * CL + 1000)
  obtain ⟨T_sz, hT_sz⟩ := tower_pred_beats_linear (1000 * (3 * p + 2) * (CL + q) + 1000)
  set T_const : ℕ := 100 * (p + q + krH2 p q + CL + Cused1 + CinvT +
    Nat.factorial (3 * p) + tx p q + st p q + 100)
  refine ⟨max 20 (max T_up (max T_sz T_const)), fun T hT => ?_⟩
  have hT20 : 20 ≤ T := le_trans (le_max_left _ _) hT
  have hTup : T_up ≤ T := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hT)
  have hTsz : T_sz ≤ T := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hT))
  have hTc : T_const ≤ T := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hT))
  intro B K_max M L n S0
  have hB_ge : 16 ≤ B := tower_ge_16 (by omega)
  have hB_ge_T : T + 1 ≤ B := by
    have h1 := two_pow_le_tower T
    have h2 : T + 1 ≤ 2 ^ T := by have := pow_two_ge_sq T (by omega); nlinarith
    exact h2.trans h1
  have hB_ge_pred : tower (T - 1) ≤ B := tower_strictMono.monotone (by omega)
  have hpred_up : (1000 * p * q * CL + 1000) * (T + 1) ≤ tower (T - 1) := hT_up T hTup
  have hpred_sz : (1000 * (3 * p + 2) * (CL + q) + 1000) * (T + 1) ≤ tower (T - 1) := hT_sz T hTsz
  have hT1 : T = (T - 1) + 1 := by omega
  have hB_eq_pow : B = 2 ^ (tower (T - 1)) := by dsimp only [B]; conv_lhs => rw [hT1]; simp [tower]
  have hpred_ge_4 : 4 ≤ tower (T - 1) := by have := tower_ge_16 (T := T - 1) (by omega); omega
  have hpred_sq_le_B : (tower (T - 1)) ^ 2 ≤ B := by
    rw [hB_eq_pow]; exact pow_two_ge_sq (tower (T - 1)) hpred_ge_4
  have hM_eq : M = (T + 1) * B ^ 2 := by
    dsimp only [M, K_max]
    have h1 : 2 * B ^ 2 ≤ (T + 1) * B ^ 2 := Nat.mul_le_mul_right _ (by omega)
    have h2 : (T + 1) ^ 2 ≤ (T + 1) * B ^ 2 := by nlinarith
    omega
  have hCL_ge : 10000 * q ≤ CL := by
    dsimp only [CL, C_L, Apq, A_pq]; nlinarith
  have hM_ge_T : T_const ≤ M := by
    have h1 : T ≤ M := by
      have hB1 : 1 ≤ B ^ 2 := Nat.one_le_pow 2 B (by omega)
      rw [hM_eq]
      calc T ≤ T + 1 := Nat.le_succ T
        _ = (T + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (T + 1) * B ^ 2 := Nat.mul_le_mul_left _ hB1
    exact hTc.trans h1
  have hM_pos : 1 ≤ M := Nat.le_trans (by omega : 1 ≤ T) (by
    have hB1 : 1 ≤ B ^ 2 := Nat.one_le_pow 2 B (by omega)
    rw [hM_eq]
    calc T ≤ T + 1 := Nat.le_succ T
      _ = (T + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (T + 1) * B ^ 2 := Nat.mul_le_mul_left _ hB1)
  have hpred_ge_pq : 1000 * (p + q + 1) ≤ tower (T - 1) := by
    have h1 : 1000 * (p + q + 1) ≤ (1000 * p * q * CL + 1000) * (T + 1) := by
      have hpq1 : p + q ≤ p * q * CL := by
        calc p + q ≤ 2 * q := by omega
          _ ≤ p * q := Nat.mul_le_mul_right q hp
          _ ≤ p * q * CL := Nat.le_mul_of_pos_right _ (by omega)
      calc 1000 * (p + q + 1) = 1000 * (p + q) + 1000 := by ring
        _ ≤ 1000 * (p * q * CL) + 1000 := Nat.add_le_add_right (Nat.mul_le_mul_left 1000 hpq1) 1000
        _ = (1000 * p * q * CL + 1000) * 1 := by ring
        _ ≤ (1000 * p * q * CL + 1000) * (T + 1) := Nat.mul_le_mul_left _ (by omega)
    exact h1.trans hpred_up
  have hL_ge : 100000 ≤ L := by dsimp only [L]; nlinarith
  have hS0_le : S0 ≤ 4 * (T + 1) * B := by
    dsimp only [S0]
    have hsum : ∑ i ∈ Finset.range (T + 1), tower i ≤ 2 * tower T + tower T := by
      rw [Finset.sum_range_succ]
      exact Nat.add_le_add_right (sum_tower_le T) _
    have hkr_B : krH2 p q ≤ B := by omega
    nlinarith
  have hS0_pos : 1 ≤ S0 := by dsimp only [S0]; omega
  -- Bounds on `n = ⌈exp L⌉`
  have hexp_le_n : Real.exp (L : ℝ) ≤ (n : ℝ) := Nat.le_ceil _
  have hn_le_exp1 : (n : ℝ) ≤ Real.exp ((L : ℝ) + 1) := by
    have h1 : (n : ℝ) < Real.exp (L : ℝ) + 1 := Nat.ceil_lt_add_one (Real.exp_nonneg _)
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h3 : (1 : ℝ) ≤ Real.exp (L : ℝ) := Real.one_le_exp (Nat.cast_nonneg _)
    rw [Real.exp_add]; nlinarith
  have hn_ge_L : L ≤ n := by
    have h1 : (L : ℝ) ≤ Real.exp (L : ℝ) := by linarith [Real.add_one_le_exp (L : ℝ)]
    exact_mod_cast h1.trans hexp_le_n
  have hn_pos : 1 ≤ n := by omega
  have hKmax_lt : K_max < tower (T + 1) := tower_sq_lt_succ (by omega)
  have hN_big : K_max + krH2 p q + 1 ≤ n ∧ 2 * (T + 1) + krH2 p q ≤ n := by
    have hK_le_M : K_max ≤ M := by
      dsimp only [K_max]; rw [hM_eq]; exact Nat.le_mul_of_pos_left _ (by omega)
    have hkr_le_M : krH2 p q ≤ M := Nat.le_trans (by dsimp only [T_const]; omega) hM_ge_T
    have hT_le_M : 2 * (T + 1) ≤ M := by
      rw [hM_eq]
      calc 2 * (T + 1) = (T + 1) * 2 := by ring
        _ ≤ (T + 1) * B ^ 2 := Nat.mul_le_mul_left _ (by nlinarith only [hB_ge])
    have h3M_le_L : 3 * M ≤ L := Nat.mul_le_mul_right M (by omega)
    omega
  have hT_le_n : T ≤ n := by
    have hT_le_M : T ≤ M := by
      rw [hM_eq]
      calc T ≤ T + 1 := Nat.le_succ T
        _ ≤ (T + 1) * B ^ 2 := Nat.le_mul_of_pos_right _ (Nat.one_le_pow 2 B (by omega))
    have hM_le_L : M ≤ L := Nat.le_mul_of_pos_left M (by omega)
    omega
  refine ⟨hKmax_lt, hN_big, hT_le_n, ?_⟩
  -- Unpack `sparseRandomGraph` into `binomialRandom (Fin n) pr`
  set pr := ShelahSpencerZeroOneLaw.sparseProbability n ((p : ℝ) / (q : ℝ)) hα
  have hpr : (pr : ℝ) = (n : ℝ) ^ (-((p : ℝ) / (q : ℝ))) := rfl
  let FailUpper : Set (SimpleGraph (Fin n)) :=
    {G | ∃ X : Fin (3 * (q - p)) → Fin n, K_max < (nbhdSetH2 hp G X).card}
  let FailSize : Set (SimpleGraph (Fin n)) :=
    {G | ¬ ∃ X : Fin (3 * (q - p)) → Fin n, S0 ≤ (nbhdSetH2 (q := q) hp G X).card}
  let FailUniv : Set (SimpleGraph (Fin n)) :=
    {G | ¬ UnivPairs (evalRel (relPredH2 p q) G) M}
  refine three_fourths_le_of_fail_real_lt (Fail := FailUpper ∪ FailSize ∪ FailUniv) ?_ ?_
  · intro G hG
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and] at hG
    by_cases h1 : ∀ X : Fin (3 * (q - p)) → Fin n,
        (Finset.univ.filter (fun z => evalNbhd (nbhdPredH2 p q hp) G X z)).card ≤ K_max
    · by_cases h2 : ∃ X : Fin (3 * (q - p)) → Fin n,
          S0 ≤ (Finset.univ.filter (fun z => evalNbhd (nbhdPredH2 p q hp) G X z)).card
      · exact Or.inr (hG h1 h2)
      · exact Or.inl (Or.inr h2)
    · push Not at h1
      exact Or.inl (Or.inl h1)
  have hu1 := measureReal_union_le (μ := SimpleGraph.binomialRandom (Fin n) pr) (FailUpper ∪ FailSize) FailUniv
  have hu2 := measureReal_union_le (μ := SimpleGraph.binomialRandom (Fin n) pr) FailUpper FailSize
  -- Helper: `n^{α} ≥ exp (α * L)` for `α ≥ 0`
  have hnpow_ge : ∀ α : ℝ, 0 ≤ α → Real.exp (α * (L : ℝ)) ≤ (n : ℝ) ^ α := fun α hα0 => by
    calc Real.exp (α * (L : ℝ)) = (Real.exp (L : ℝ)) ^ α := by
          rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
      _ ≤ (n : ℝ) ^ α := Real.rpow_le_rpow (Real.exp_nonneg _) hexp_le_n hα0
  have hnpow_neg_le : ∀ α : ℝ, 0 ≤ α → (n : ℝ) ^ (-α) ≤ Real.exp (-(α * (L : ℝ))) := fun α hα0 => by
    rw [Real.rpow_neg (Nat.cast_nonneg _), Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) (hnpow_ge α hα0)
  have hq_pos_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hp_pos_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hCL_r : (CL : ℝ) = 100 * (q : ℝ) * ((Apq : ℝ) + 100) := by
    dsimp only [CL, C_L, Apq]; push_cast; ring
  have hL_r : (L : ℝ) = (CL : ℝ) * (M : ℝ) := by dsimp only [L]; push_cast; ring
  have hM_r : (M : ℝ) = ((T : ℝ) + 1) * (B : ℝ) ^ 2 := by rw [hM_eq]; push_cast; ring
  -- =========================================================================
  -- Bound 1: `FailUpper ≤ 1 / 12`
  -- =========================================================================
  have hFailUpper : (SimpleGraph.binomialRandom (Fin n) pr).real FailUpper ≤ 1 / 12 := by
    set b := B ^ 2 / (24 * p)
    set r0 := B + b
    have hb_ge : B ^ 2 / (24 * p) = b := rfl
    have h48p_le_B : 48 * p ≤ B := by omega
    have hb_pos : B ≤ b := by
      have h1 : 24 * p * B ≤ B ^ 2 := by nlinarith
      exact (Nat.le_div_iff_mul_le (by omega : 0 < 24 * p)).mpr (by nlinarith)
    have hr0_pos : 1 ≤ r0 := by omega
    have hK_ok : 3 * p * (r0 + b) ≤ K_max := by
      have h1 : 24 * p * b ≤ B ^ 2 := Nat.mul_div_le (B ^ 2) (24 * p)
      have h2 : 3 * p * B ≤ B ^ 2 / 4 := by
        exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 4)).mpr (by nlinarith only [hB_ge_pred, hpred_ge_pq, hB_ge])
      have hdist : 3 * p * (B + b + b) = 3 * p * B + 6 * p * b := by ring
      have h6pb : 6 * p * b * 4 = 24 * p * b := by ring
      dsimp only [K_max, r0]; omega
    have hpr_neg : (pr : ℝ) = (n : ℝ) ^ (-(p : ℝ) / (q : ℝ)) := by
      rw [hpr]; congr 1; ring
    have hup := prob_upper_fail_h2_le (p := p) (q := q) (n := n) (K_max := K_max) (r0 := r0) (t := b)
      hp hpq hn_pos hr0_pos hK_ok pr hpr_neg
    refine hup.trans ?_
    -- Term 1: `n^{3(q-p)} / r0! ≤ 1 / 100`
    have ht1 : (n : ℝ) ^ (3 * (q - p)) / (Nat.factorial r0 : ℝ) ≤ 1 / 100 := by
      have hfac_ge : Real.exp ((1 : ℝ) / 2 * (b : ℝ) * (tower (T - 1) : ℝ)) ≤ (Nat.factorial r0 : ℝ) := by
        have h1 : (B ^ b : ℕ) ≤ Nat.factorial r0 := pow_le_factorial_add B b
        have h2 : ((2 : ℝ) ^ (tower (T - 1))) ^ b ≤ (Nat.factorial r0 : ℝ) := by
          have : ((B ^ b : ℕ) : ℝ) ≤ (Nat.factorial r0 : ℝ) := by exact_mod_cast h1
          rwa [hB_eq_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at this
        have h3 : Real.exp ((1 : ℝ) / 2 * (b : ℝ) * (tower (T - 1) : ℝ)) ≤ ((2 : ℝ) ^ (tower (T - 1))) ^ b := by
          rw [← pow_mul, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          apply Real.exp_le_exp.mpr
          push_cast
          have hlog := half_le_log_two
          have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
          have ht_nn : (0 : ℝ) ≤ (tower (T - 1) : ℝ) := Nat.cast_nonneg (tower (T - 1))
          have hmul_nn : (0 : ℝ) ≤ (b : ℝ) * (tower (T - 1) : ℝ) := mul_nonneg hb_nn ht_nn
          calc (1 : ℝ) / 2 * (b : ℝ) * (tower (T - 1) : ℝ)
            _ = (1 : ℝ) / 2 * ((b : ℝ) * (tower (T - 1) : ℝ)) := by ring
            _ ≤ Real.log 2 * ((b : ℝ) * (tower (T - 1) : ℝ)) := mul_le_mul_of_nonneg_right hlog hmul_nn
            _ = Real.log 2 * ((tower (T - 1) : ℝ) * (b : ℝ)) := by ring
        exact h3.trans h2
      have hnum_le : (n : ℝ) ^ (3 * (q - p)) ≤ Real.exp (3 * (q : ℝ) * ((L : ℝ) + 1)) := by
        have h3qp : ((3 * (q - p) : ℕ) : ℝ) ≤ 3 * (q : ℝ) := by
          exact_mod_cast (show 3 * (q - p) ≤ 3 * q by omega)
        calc (n : ℝ) ^ (3 * (q - p))
          _ ≤ (Real.exp ((L : ℝ) + 1)) ^ (3 * (q - p)) := pow_le_pow_left₀ (Nat.cast_nonneg _) hn_le_exp1 _
          _ = Real.exp (((3 * (q - p) : ℕ) : ℝ) * ((L : ℝ) + 1)) := by rw [← Real.exp_nat_mul]
          _ ≤ Real.exp (3 * (q : ℝ) * ((L : ℝ) + 1)) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h3qp (by positivity))
      have hexp_diff : 10 ≤ (1 : ℝ) / 2 * (b : ℝ) * (tower (T - 1) : ℝ) - 3 * (q : ℝ) * ((L : ℝ) + 1) := by
        have hb_r : (B : ℝ) ^ 2 / (48 * (p : ℝ)) ≤ (b : ℝ) := by
          have h1 : B ^ 2 ≤ 48 * p * b := by
            have hdiv : 24 * p * b + B ^ 2 % (24 * p) = B ^ 2 := Nat.div_add_mod (B ^ 2) (24 * p)
            have hmod := Nat.mod_lt (B ^ 2) (by omega : 0 < 24 * p)
            have : 24 * p ≤ 24 * p * b := Nat.le_mul_of_pos_right _ (by omega)
            have h48 : 48 * p * b = 24 * p * b + 24 * p * b := by ring
            omega
          have h1r : (B : ℝ) ^ 2 ≤ 48 * (p : ℝ) * (b : ℝ) := by exact_mod_cast h1
          rw [div_le_iff₀ (by positivity)]; linarith only [h1r]
        have hpred_r : (1000 * (p : ℝ) * (q : ℝ) * (CL : ℝ) + 1000) * ((T : ℝ) + 1) ≤ (tower (T - 1) : ℝ) := by
          exact_mod_cast hpred_up
        have hB2_ge : (1 : ℝ) ≤ (B : ℝ) ^ 2 := by
          have : 1 ≤ B ^ 2 := Nat.one_le_pow 2 B (by omega)
          exact_mod_cast this
        have hmul : (B : ℝ) ^ 2 / (48 * (p : ℝ)) * ((1000 * (p : ℝ) * (q : ℝ) * (CL : ℝ) + 1000) * ((T : ℝ) + 1)) ≤
            (b : ℝ) * (tower (T - 1) : ℝ) :=
          mul_le_mul hb_r hpred_r (by positivity) (by positivity)
        have hsimp : (B : ℝ) ^ 2 / (48 * (p : ℝ)) * ((1000 * (p : ℝ) * (q : ℝ) * (CL : ℝ) + 1000) * ((T : ℝ) + 1)) =
            (1000 / 48) * (q : ℝ) * (CL : ℝ) * (((T : ℝ) + 1) * (B : ℝ) ^ 2) +
            (1000 / 48) * (((T : ℝ) + 1) * (B : ℝ) ^ 2) / (p : ℝ) := by
          field_simp
        rw [hsimp, ← hM_r] at hmul
        have hnn : 0 ≤ (1000 / 48 : ℝ) * (M : ℝ) / (p : ℝ) := by positivity
        have hqM_ge : (100 : ℝ) ≤ (q : ℝ) * (L : ℝ) := by
          have : 100 ≤ q * L := by nlinarith only [hL_ge, hpq]
          exact_mod_cast this
        have hq_le_qL : (q : ℝ) ≤ (q : ℝ) * (L : ℝ) := by
          have : q ≤ q * L := Nat.le_mul_of_pos_right q (by omega)
          exact_mod_cast this
        rw [hL_r] at hqM_ge hq_le_qL ⊢
        linarith only [hmul, hnn, hqM_ge, hq_le_qL]
      calc (n : ℝ) ^ (3 * (q - p)) / (Nat.factorial r0 : ℝ)
        _ ≤ Real.exp (3 * (q : ℝ) * ((L : ℝ) + 1)) / Real.exp ((1 : ℝ) / 2 * (b : ℝ) * (tower (T - 1) : ℝ)) :=
            div_le_div₀ (Real.exp_nonneg _) hnum_le (Real.exp_pos _) hfac_ge
        _ = Real.exp (-((1 : ℝ) / 2 * (b : ℝ) * (tower (T - 1) : ℝ) - 3 * (q : ℝ) * ((L : ℝ) + 1))) := by
            rw [← Real.exp_sub]; congr 1; ring
        _ ≤ 1 / 100 := exp_neg_le_one_div_hundred hexp_diff
    -- Term 2: `n^{3(q-p)} * r0 * ((2 * (3p*(r0+b)))^{3p} * n^{-1/(3q)})^b ≤ 1 / 100`
    have ht2 : (n : ℝ) ^ (3 * (q - p)) * (r0 : ℝ) *
        ((2 * (3 * p * (r0 + b) : ℝ)) ^ (3 * p) * (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ))) ^ b ≤ 1 / 100 := by
      have hbase_le : (2 * (3 * p * (r0 + b) : ℝ)) ^ (3 * p) * (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ)) ≤
          Real.exp (-((L : ℝ) / (6 * (q : ℝ)))) := by
        have h1 : 2 * (3 * (p : ℝ) * ((r0 : ℝ) + (b : ℝ))) ≤ 2 * (B : ℝ) ^ 2 := by
          have : 3 * p * (r0 + b) ≤ B ^ 2 := hK_ok
          have hr' : 3 * (p : ℝ) * ((r0 : ℝ) + (b : ℝ)) ≤ (B : ℝ) ^ 2 := by exact_mod_cast this
          linarith only [hr']
        have h2B2 : 2 * (B : ℝ) ^ 2 ≤ Real.exp (3 * (tower (T - 1) : ℝ)) := by
          have h2le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have hB_le : (B : ℝ) ≤ Real.exp (tower (T - 1) : ℝ) := by
            rw [hB_eq_pow]; push_cast
            calc (2 : ℝ) ^ tower (T - 1) ≤ (Real.exp 1) ^ tower (T - 1) := pow_le_pow_left₀ (by norm_num) h2le _
              _ = Real.exp (tower (T - 1) : ℝ) := by rw [← Real.exp_nat_mul]; simp
          calc 2 * (B : ℝ) ^ 2 ≤ Real.exp 1 * (Real.exp (tower (T - 1) : ℝ)) ^ 2 :=
                mul_le_mul h2le (pow_le_pow_left₀ (Nat.cast_nonneg _) hB_le 2) (by positivity) (Real.exp_nonneg _)
            _ = Real.exp (1 + 2 * (tower (T - 1) : ℝ)) := by rw [← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_ofNat]
            _ ≤ Real.exp (3 * (tower (T - 1) : ℝ)) := Real.exp_le_exp.mpr (by
                have h1t : (1 : ℝ) ≤ (tower (T - 1) : ℝ) := by exact_mod_cast (show 1 ≤ tower (T - 1) by omega)
                linarith only [h1t])
        have hpow_le : (2 * (3 * p * (r0 + b) : ℝ)) ^ (3 * p) ≤
            Real.exp (9 * (p : ℝ) * (tower (T - 1) : ℝ)) := by
          calc (2 * (3 * p * (r0 + b) : ℝ)) ^ (3 * p)
            _ ≤ (Real.exp (3 * (tower (T - 1) : ℝ))) ^ (3 * p) :=
                pow_le_pow_left₀ (by positivity) (h1.trans h2B2) _
            _ = Real.exp (9 * (p : ℝ) * (tower (T - 1) : ℝ)) := by
                rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        have hn_neg : (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ)) ≤ Real.exp (-((L : ℝ) / (3 * (q : ℝ)))) := by
          have := hnpow_neg_le ((1 : ℝ) / (3 * (q : ℝ))) (by positivity)
          simpa [neg_div, one_div, div_eq_mul_inv, mul_comm] using this
        have h9p_le : 9 * (p : ℝ) * (tower (T - 1) : ℝ) ≤ (L : ℝ) / (6 * (q : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          have h1 : 54 * p * q * tower (T - 1) ≤ L := by
            have h54p : 54 * p ≤ B := by omega
            have hqCL : q ≤ CL := by omega
            calc 54 * p * q * tower (T - 1)
              _ = q * 1 * (54 * p) * tower (T - 1) := by ring
              _ ≤ CL * (T + 1) * B * B :=
                  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hqCL (by omega)) h54p) hB_ge_pred
              _ = CL * ((T + 1) * B ^ 2) := by ring
              _ = L := by dsimp only [L]; rw [hM_eq]
          have h1r : 54 * (p : ℝ) * (q : ℝ) * (tower (T - 1) : ℝ) ≤ (L : ℝ) := by exact_mod_cast h1
          linarith only [h1r]
        calc (2 * (3 * p * (r0 + b) : ℝ)) ^ (3 * p) * (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ))
          _ ≤ Real.exp (9 * (p : ℝ) * (tower (T - 1) : ℝ)) * Real.exp (-((L : ℝ) / (3 * (q : ℝ)))) :=
              mul_le_mul hpow_le hn_neg (by positivity) (Real.exp_nonneg _)
          _ = Real.exp (9 * (p : ℝ) * (tower (T - 1) : ℝ) - (L : ℝ) / (3 * (q : ℝ))) := by
              rw [← Real.exp_add, ← sub_eq_add_neg]
          _ ≤ Real.exp (-((L : ℝ) / (6 * (q : ℝ)))) := Real.exp_le_exp.mpr (by
              have hhalf : (L : ℝ) / (3 * (q : ℝ)) = 2 * ((L : ℝ) / (6 * (q : ℝ))) := by ring
              linarith only [h9p_le, hhalf])
      have hpre_le : (n : ℝ) ^ (3 * (q - p)) * (r0 : ℝ) ≤ Real.exp (4 * (q : ℝ) * ((L : ℝ) + 1)) := by
        have h1 : (n : ℝ) ^ (3 * (q - p)) ≤ Real.exp (3 * (q : ℝ) * ((L : ℝ) + 1)) := by
          have h3qp : ((3 * (q - p) : ℕ) : ℝ) ≤ 3 * (q : ℝ) := by
            exact_mod_cast (show 3 * (q - p) ≤ 3 * q by omega)
          calc (n : ℝ) ^ (3 * (q - p))
            _ ≤ (Real.exp ((L : ℝ) + 1)) ^ (3 * (q - p)) := pow_le_pow_left₀ (Nat.cast_nonneg _) hn_le_exp1 _
            _ = Real.exp (((3 * (q - p) : ℕ) : ℝ) * ((L : ℝ) + 1)) := by rw [← Real.exp_nat_mul]
            _ ≤ Real.exp (3 * (q : ℝ) * ((L : ℝ) + 1)) :=
                Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h3qp (by positivity))
        have h2 : (r0 : ℝ) ≤ Real.exp ((q : ℝ) * ((L : ℝ) + 1)) := by
          have hr0_le : r0 ≤ L := by
            have hB_le_B2 : B ≤ B ^ 2 := Nat.le_self_pow (by norm_num) B
            have hb_le_B2 : b ≤ B ^ 2 := Nat.div_le_self (B ^ 2) (24 * p)
            have h2B2_le_M : 2 * B ^ 2 ≤ M := by
              rw [hM_eq]; exact Nat.mul_le_mul_right (B ^ 2) (by omega)
            have hM_le_L : M ≤ L := Nat.le_mul_of_pos_left M (by omega)
            dsimp only [r0]; omega
          have hr0_r : (r0 : ℝ) ≤ (q : ℝ) * ((L : ℝ) + 1) := by
            have : r0 ≤ q * (L + 1) := hr0_le.trans (Nat.le_trans (Nat.le_succ L) (Nat.le_mul_of_pos_left _ (by omega)))
            exact_mod_cast this
          linarith only [hr0_r, Real.add_one_le_exp ((q : ℝ) * ((L : ℝ) + 1))]
        calc (n : ℝ) ^ (3 * (q - p)) * (r0 : ℝ)
          _ ≤ Real.exp (3 * (q : ℝ) * ((L : ℝ) + 1)) * Real.exp ((q : ℝ) * ((L : ℝ) + 1)) :=
              mul_le_mul h1 h2 (Nat.cast_nonneg _) (Real.exp_nonneg _)
          _ = Real.exp (4 * (q : ℝ) * ((L : ℝ) + 1)) := by rw [← Real.exp_add]; congr 1; ring
      have hb_big : 4 * (q : ℝ) * ((L : ℝ) + 1) + 10 ≤ (b : ℝ) * ((L : ℝ) / (6 * (q : ℝ))) := by
        have h1 : 30 * q ^ 2 ≤ b := by
          have : 30 * q ^ 2 ≤ B := by
            have : 30 * q ≤ tower (T - 1) := by omega
            calc 30 * q ^ 2 = (30 * q) * q := by ring
              _ ≤ tower (T - 1) * tower (T - 1) := Nat.mul_le_mul this (by omega)
              _ = (tower (T - 1)) ^ 2 := by ring
              _ ≤ B := hpred_sq_le_B
          omega
        have h1r : 30 * (q : ℝ) ^ 2 ≤ (b : ℝ) := by exact_mod_cast h1
        have hmul : 5 * (q : ℝ) * (L : ℝ) ≤ (b : ℝ) * ((L : ℝ) / (6 * (q : ℝ))) := by
          rw [mul_div_assoc', le_div_iff₀ (by positivity)]
          have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
          have h := mul_le_mul_of_nonneg_right h1r hL_nn
          linarith only [h]
        have hL_ge_r : (100000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
        have hq_ge_r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 3 ≤ q by omega)
        nlinarith only [hmul, hL_ge_r, hq_ge_r]
      calc (n : ℝ) ^ (3 * (q - p)) * (r0 : ℝ) *
            ((2 * (3 * p * (r0 + b) : ℝ)) ^ (3 * p) * (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ))) ^ b
        _ ≤ Real.exp (4 * (q : ℝ) * ((L : ℝ) + 1)) * (Real.exp (-((L : ℝ) / (6 * (q : ℝ))))) ^ b :=
            mul_le_mul hpre_le (pow_le_pow_left₀ (by positivity) hbase_le b) (by positivity) (Real.exp_nonneg _)
        _ = Real.exp (-((b : ℝ) * ((L : ℝ) / (6 * (q : ℝ))) - 4 * (q : ℝ) * ((L : ℝ) + 1))) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
        _ ≤ 1 / 100 := exp_neg_le_one_div_hundred (by linarith only [hb_big])
    linarith only [ht1, ht2]
  -- =========================================================================
  -- Bound 2: `FailSize ≤ 1 / 12`
  -- =========================================================================
  have hFailSize : (SimpleGraph.binomialRandom (Fin n) pr).real FailSize ≤ 1 / 12 := by
    have hn_sz : 8 * S0 * (3 * p) ≤ n := by
      have h1 : 8 * S0 * (3 * p) ≤ L := by
        have hB_big : 24 * p ≤ B := by omega
        calc 8 * S0 * (3 * p)
          _ = (24 * p) * S0 := by ring
          _ ≤ B * (4 * (T + 1) * B) := Nat.mul_le_mul hB_big hS0_le
          _ = 4 * ((T + 1) * B ^ 2) := by ring
          _ ≤ CL * ((T + 1) * B ^ 2) := Nat.mul_le_mul_right _ (by omega)
          _ = L := by dsimp only [L]; rw [hM_eq]
      exact h1.trans hn_ge_L
    have hpr_neg : (pr : ℝ) = (n : ℝ) ^ (-(p : ℝ) / (q : ℝ)) := by
      rw [hpr]; congr 1; ring
    have hsz := prob_size_fail_h2_le hp hpq hS0_pos hn_sz pr hpr_neg
    refine hsz.trans ?_
    have hS0_le_B2 : S0 ≤ B ^ 2 := by
      have h4T : 4 * (T + 1) ≤ B := by
        have : 4 * (T + 1) ≤ tower (T - 1) := by
          calc 4 * (T + 1) ≤ (1000 * (3 * p + 2) * (CL + q) + 1000) * (T + 1) := Nat.mul_le_mul_right _ (by omega)
            _ ≤ tower (T - 1) := hpred_sz
        exact this.trans hB_ge_pred
      calc S0 ≤ 4 * (T + 1) * B := hS0_le
        _ ≤ B * B := Nat.mul_le_mul_right B h4T
        _ = B ^ 2 := by ring
    have hn_neg3q : (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ)) ≤ Real.exp (-((L : ℝ) / (3 * (q : ℝ)))) := by
      have := hnpow_neg_le ((1 : ℝ) / (3 * (q : ℝ))) (by positivity)
      simpa [neg_div, one_div, div_eq_mul_inv, mul_comm] using this
    have hB_le_exp : (B : ℝ) ≤ Real.exp (tower (T - 1) : ℝ) := by
      have h2le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [hB_eq_pow]; push_cast
      calc (2 : ℝ) ^ tower (T - 1) ≤ (Real.exp 1) ^ tower (T - 1) := pow_le_pow_left₀ (by norm_num) h2le _
        _ = Real.exp (tower (T - 1) : ℝ) := by rw [← Real.exp_nat_mul]; simp
    have hfac_le_B : (Nat.factorial (3 * p) : ℝ) + (2 * (3 * p : ℝ)) ^ (3 * p) ≤ (B : ℝ) ^ (3 * p + 1) := by
      have h1 : (Nat.factorial (3 * p) : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show Nat.factorial (3 * p) ≤ B by omega)
      have h2 : 2 * (3 * (p : ℝ)) ≤ (B : ℝ) := by exact_mod_cast (show 2 * (3 * p) ≤ B by omega)
      have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
      have hB2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show 2 ≤ B by omega)
      have h3 : (2 * (3 * (p : ℝ))) ^ (3 * p) ≤ (B : ℝ) ^ (3 * p) := pow_le_pow_left₀ (by positivity) h2 _
      have h4 : (B : ℝ) ≤ (B : ℝ) ^ (3 * p) := by
        calc (B : ℝ) = (B : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (B : ℝ) ^ (3 * p) := pow_le_pow_right₀ hB1 (by omega)
      have h5 : (B : ℝ) ^ (3 * p) + (B : ℝ) ^ (3 * p) ≤ (B : ℝ) ^ (3 * p) * (B : ℝ) := by nlinarith [pow_pos (by linarith : (0 : ℝ) < B) (3 * p)]
      rw [pow_succ]; linarith
    have hpoly_le : ∀ C_fac : ℝ, 0 ≤ C_fac → C_fac ≤ (B : ℝ) ^ (10 * p + 4) →
        C_fac * (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ)) ≤ 1 / 100 := by
      intro C_fac hC0 hCB
      have h1 : C_fac ≤ Real.exp (((10 * p + 4 : ℕ) : ℝ) * (tower (T - 1) : ℝ)) := by
        calc C_fac ≤ (B : ℝ) ^ (10 * p + 4) := hCB
          _ ≤ (Real.exp (tower (T - 1) : ℝ)) ^ (10 * p + 4) := pow_le_pow_left₀ (Nat.cast_nonneg _) hB_le_exp _
          _ = Real.exp (((10 * p + 4 : ℕ) : ℝ) * (tower (T - 1) : ℝ)) := by rw [← Real.exp_nat_mul]
      have hdiff : 10 ≤ (L : ℝ) / (3 * (q : ℝ)) - ((10 * p + 4 : ℕ) : ℝ) * (tower (T - 1) : ℝ) := by
        rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
        have hnat : (10 + (10 * p + 4) * tower (T - 1)) * (3 * q) ≤ L := by
          have h10p : 10 * p + 14 ≤ B := by omega
          have h3q : 3 * q ≤ CL := by omega
          have h10_le : 10 + (10 * p + 4) * tower (T - 1) ≤ (10 * p + 14) * tower (T - 1) := by
            have : 1 ≤ tower (T - 1) := by omega
            nlinarith only [this]
          calc (10 + (10 * p + 4) * tower (T - 1)) * (3 * q)
            _ ≤ ((10 * p + 14) * tower (T - 1)) * (3 * q) := Nat.mul_le_mul_right _ h10_le
            _ = (3 * q) * 1 * (10 * p + 14) * tower (T - 1) := by ring
            _ ≤ CL * (T + 1) * B * B :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h3q (by omega)) h10p) hB_ge_pred
            _ = CL * ((T + 1) * B ^ 2) := by ring
            _ = L := by dsimp only [L]; rw [hM_eq]
        have hr' : ((10 + (10 * p + 4) * tower (T - 1)) * (3 * q) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hnat
        push_cast at hr' ⊢; linarith only [hr']
      calc C_fac * (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ))
        _ ≤ Real.exp (((10 * p + 4 : ℕ) : ℝ) * (tower (T - 1) : ℝ)) * Real.exp (-((L : ℝ) / (3 * (q : ℝ)))) :=
            mul_le_mul h1 hn_neg3q (by positivity) (Real.exp_nonneg _)
        _ = Real.exp (-((L : ℝ) / (3 * (q : ℝ)) - ((10 * p + 4 : ℕ) : ℝ) * (tower (T - 1) : ℝ))) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ 1 / 100 := exp_neg_le_one_div_hundred hdiff
    have h8S0_B2 : 8 * (S0 : ℝ) ≤ (B : ℝ) ^ 2 := by
      have : 8 * S0 ≤ B ^ 2 := by
        have h32T : 32 * (T + 1) ≤ B := by
          have : 32 * (T + 1) ≤ tower (T - 1) := by
            calc 32 * (T + 1) ≤ (1000 * (3 * p + 2) * (CL + q) + 1000) * (T + 1) := Nat.mul_le_mul_right _ (by omega)
              _ ≤ tower (T - 1) := hpred_sz
          exact this.trans hB_ge_pred
        calc 8 * S0 ≤ 8 * (4 * (T + 1) * B) := Nat.mul_le_mul_left 8 hS0_le
          _ = (32 * (T + 1)) * B := by ring
          _ ≤ B * B := Nat.mul_le_mul_right B h32T
          _ = B ^ 2 := by ring
      exact_mod_cast this
    -- Term 1 of `SIZE`
    have hs1 : (S0 : ℝ) * (4 * ((Nat.factorial (3 * p) : ℝ) + (2 * (3 * p : ℝ)) ^ (3 * p)) *
        (8 * (S0 : ℝ)) ^ (3 * p) * (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ))) ≤ 1 / 100 := by
      have hre : (S0 : ℝ) * (4 * ((Nat.factorial (3 * p) : ℝ) + (2 * (3 * p : ℝ)) ^ (3 * p)) *
          (8 * (S0 : ℝ)) ^ (3 * p) * (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ))) =
          ((S0 : ℝ) * (4 * ((Nat.factorial (3 * p) : ℝ) + (2 * (3 * p : ℝ)) ^ (3 * p)) * (8 * (S0 : ℝ)) ^ (3 * p))) *
          (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ)) := by ring
      rw [hre]
      refine hpoly_le _ (by positivity) ?_
      have hS0_r : (S0 : ℝ) ≤ (B : ℝ) ^ 2 := by exact_mod_cast hS0_le_B2
      have h4_B : (4 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show 4 ≤ B by omega)
      have hpow : (8 * (S0 : ℝ)) ^ (3 * p) ≤ (B : ℝ) ^ (6 * p) := by
        calc (8 * (S0 : ℝ)) ^ (3 * p) ≤ ((B : ℝ) ^ 2) ^ (3 * p) := pow_le_pow_left₀ (by positivity) h8S0_B2 _
          _ = (B : ℝ) ^ (6 * p) := by rw [← pow_mul]; congr 1; ring
      have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
      have hmul : (S0 : ℝ) * (4 * ((Nat.factorial (3 * p) : ℝ) + (2 * (3 * p : ℝ)) ^ (3 * p)) *
          (8 * (S0 : ℝ)) ^ (3 * p)) ≤ (B : ℝ) ^ 2 * ((B : ℝ) * (B : ℝ) ^ (3 * p + 1) * (B : ℝ) ^ (6 * p)) :=
        mul_le_mul hS0_r
          (mul_le_mul (mul_le_mul h4_B hfac_le_B (by positivity) (by positivity)) hpow (by positivity) (by positivity))
          (by positivity) (by positivity)
      have hpow_eq : (B : ℝ) ^ 2 * ((B : ℝ) * (B : ℝ) ^ (3 * p + 1) * (B : ℝ) ^ (6 * p)) = (B : ℝ) ^ (9 * p + 4) := by
        rw [← pow_succ', ← pow_add, ← pow_add]; congr 1; omega
      rw [hpow_eq] at hmul
      exact hmul.trans (pow_le_pow_right₀ hB1 (by omega))
    -- Term 2 of `SIZE`
    have hs2 : (S0 : ℝ) * (2 * (16 * (3 * p : ℝ) * (S0 : ℝ)) ^ (3 * p) *
        (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ))) ≤ 1 / 100 := by
      have hre : (S0 : ℝ) * (2 * (16 * (3 * p : ℝ) * (S0 : ℝ)) ^ (3 * p) *
          (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ))) =
          ((S0 : ℝ) * (2 * (16 * (3 * p : ℝ) * (S0 : ℝ)) ^ (3 * p))) *
          (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ)) := by ring
      rw [hre]
      refine hpoly_le _ (by positivity) ?_
      have hS0_r : (S0 : ℝ) ≤ (B : ℝ) ^ 2 := by exact_mod_cast hS0_le_B2
      have h2_B : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show 2 ≤ B by omega)
      have h16 : 16 * (3 * (p : ℝ)) * (S0 : ℝ) ≤ (B : ℝ) ^ 3 := by
        have : 16 * (3 * p) * S0 ≤ B ^ 3 := by
          have : 48 * p ≤ B := by omega
          calc 16 * (3 * p) * S0 = (48 * p) * S0 := by ring
            _ ≤ B * B ^ 2 := Nat.mul_le_mul this hS0_le_B2
            _ = B ^ 3 := by ring
        exact_mod_cast this
      have hpow : (16 * (3 * (p : ℝ)) * (S0 : ℝ)) ^ (3 * p) ≤ (B : ℝ) ^ (9 * p) := by
        calc (16 * (3 * (p : ℝ)) * (S0 : ℝ)) ^ (3 * p) ≤ ((B : ℝ) ^ 3) ^ (3 * p) := pow_le_pow_left₀ (by positivity) h16 _
          _ = (B : ℝ) ^ (9 * p) := by rw [← pow_mul]; congr 1; ring
      have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
      have hmul : (S0 : ℝ) * (2 * (16 * (3 * p : ℝ) * (S0 : ℝ)) ^ (3 * p)) ≤
          (B : ℝ) ^ 2 * ((B : ℝ) * (B : ℝ) ^ (9 * p)) :=
        mul_le_mul hS0_r (mul_le_mul h2_B hpow (by positivity) (by positivity)) (by positivity) (by positivity)
      have hpow_eq : (B : ℝ) ^ 2 * ((B : ℝ) * (B : ℝ) ^ (9 * p)) = (B : ℝ) ^ (9 * p + 3) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      rw [hpow_eq] at hmul
      exact hmul.trans (pow_le_pow_right₀ hB1 (by omega))
    -- Term 3 of `SIZE`: `exp (-m * p_hit ^ S0) ≤ 1 / 100`
    have hs3 : Real.exp (-(((n - S0 * ((n / 2) / S0)) / (3 * (q - p)) : ℕ) : ℝ) *
        ((1 / 2 : ℝ) * (1 / (8 * (S0 : ℝ))) ^ (3 * p) / ((Nat.factorial (3 * p) : ℝ) + 2)) ^ S0) ≤ 1 / 100 := by
      have hm_ge : Real.exp ((L : ℝ) - (tower (T - 1) : ℝ)) ≤
          (((n - S0 * ((n / 2) / S0)) / (3 * (q - p)) : ℕ) : ℝ) := by
        have hhalf : n / 2 ≤ n - S0 * ((n / 2) / S0) := by
          have : S0 * ((n / 2) / S0) ≤ n / 2 := Nat.mul_div_le (n / 2) S0
          omega
        have hdiv : n / (6 * q) ≤ (n - S0 * ((n / 2) / S0)) / (3 * (q - p)) := by
          have h1 : n / (6 * q) ≤ (n / 2) / (3 * (q - p)) := by
            rw [Nat.div_div_eq_div_mul]
            exact Nat.div_le_div_left (by omega) (by omega)
          exact h1.trans (Nat.div_le_div_right hhalf)
        have hdiv_r : (n : ℝ) / (6 * (q : ℝ)) - 1 ≤ (((n - S0 * ((n / 2) / S0)) / (3 * (q - p)) : ℕ) : ℝ) := by
          have h1 : (n / (6 * q) : ℕ) ≤ (n - S0 * ((n / 2) / S0)) / (3 * (q - p)) := hdiv
          have h2 : n < (n / (6 * q) + 1) * (6 * q) := by
            have hdm := Nat.div_add_mod n (6 * q)
            have hml := Nat.mod_lt n (by omega : 0 < 6 * q)
            nlinarith only [hdm, hml]
          have h2r : (n : ℝ) ≤ (((n / (6 * q) : ℕ) : ℝ) + 1) * (6 * (q : ℝ)) := by exact_mod_cast h2.le
          have h1r : ((n / (6 * q) : ℕ) : ℝ) ≤ (((n - S0 * ((n / 2) / S0)) / (3 * (q - p)) : ℕ) : ℝ) := by
            exact_mod_cast h1
          have h3 : (n : ℝ) / (6 * (q : ℝ)) ≤ ((n / (6 * q) : ℕ) : ℝ) + 1 := by
            rw [div_le_iff₀ (by positivity)]; exact h2r
          linarith
        have h12q_le : 12 * (q : ℝ) ≤ Real.exp (tower (T - 1) : ℝ) := by
          have : 12 * (q : ℝ) ≤ (tower (T - 1) : ℝ) := by exact_mod_cast (show 12 * q ≤ tower (T - 1) by omega)
          linarith [Real.add_one_le_exp (tower (T - 1) : ℝ)]
        have hexp_ge : 2 * Real.exp ((L : ℝ) - (tower (T - 1) : ℝ)) ≤ (n : ℝ) / (6 * (q : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          calc 2 * Real.exp ((L : ℝ) - (tower (T - 1) : ℝ)) * (6 * (q : ℝ))
            _ = (12 * (q : ℝ)) * Real.exp ((L : ℝ) - (tower (T - 1) : ℝ)) := by ring
            _ ≤ Real.exp (tower (T - 1) : ℝ) * Real.exp ((L : ℝ) - (tower (T - 1) : ℝ)) :=
                mul_le_mul_of_nonneg_right h12q_le (Real.exp_nonneg _)
            _ = Real.exp (L : ℝ) := by rw [← Real.exp_add]; congr 1; ring
            _ ≤ (n : ℝ) := hexp_le_n
        have hge1 : (1 : ℝ) ≤ Real.exp ((L : ℝ) - (tower (T - 1) : ℝ)) := by
          rw [Real.one_le_exp_iff]
          have htwL : tower (T - 1) ≤ L := by
            have hB_le_B2 : B ≤ B ^ 2 := Nat.le_self_pow (by norm_num) B
            have hB2_le_M : B ^ 2 ≤ M := by rw [hM_eq]; exact Nat.le_mul_of_pos_left _ (by omega)
            have hM_le_L : M ≤ L := Nat.le_mul_of_pos_left _ (by omega)
            exact hB_ge_pred.trans (hB_le_B2.trans (hB2_le_M.trans hM_le_L))
          have hr' : (tower (T - 1) : ℝ) ≤ (L : ℝ) := by exact_mod_cast htwL
          linarith only [hr']
        linarith only [hdiv_r, hexp_ge, hge1]
      have hphit_ge : Real.exp (-((6 * (p : ℝ) + 2) * (tower (T - 1) : ℝ))) ≤
          (1 / 2 : ℝ) * (1 / (8 * (S0 : ℝ))) ^ (3 * p) / ((Nat.factorial (3 * p) : ℝ) + 2) := by
        have hden_le : 2 * ((Nat.factorial (3 * p) : ℝ) + 2) * (8 * (S0 : ℝ)) ^ (3 * p) ≤
            (B : ℝ) ^ (6 * p + 2) := by
          have h1 : 2 * ((Nat.factorial (3 * p) : ℝ) + 2) ≤ (B : ℝ) ^ 2 := by
            have : 2 * (Nat.factorial (3 * p) + 2) ≤ B := by omega
            have h1' : 2 * ((Nat.factorial (3 * p) : ℝ) + 2) ≤ (B : ℝ) := by exact_mod_cast this
            have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
            nlinarith
          have h2 : (8 * (S0 : ℝ)) ^ (3 * p) ≤ (B : ℝ) ^ (6 * p) := by
            calc (8 * (S0 : ℝ)) ^ (3 * p) ≤ ((B : ℝ) ^ 2) ^ (3 * p) := pow_le_pow_left₀ (by positivity) h8S0_B2 _
              _ = (B : ℝ) ^ (6 * p) := by rw [← pow_mul]; congr 1; ring
          have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
          have hpeq : (B : ℝ) ^ 2 * (B : ℝ) ^ (6 * p) = (B : ℝ) ^ (6 * p + 2) := by
            rw [← pow_add]; congr 1; omega
          rwa [hpeq] at hmul
        have hden_exp : 2 * ((Nat.factorial (3 * p) : ℝ) + 2) * (8 * (S0 : ℝ)) ^ (3 * p) ≤
            Real.exp ((6 * (p : ℝ) + 2) * (tower (T - 1) : ℝ)) := by
          calc 2 * ((Nat.factorial (3 * p) : ℝ) + 2) * (8 * (S0 : ℝ)) ^ (3 * p)
            _ ≤ (B : ℝ) ^ (6 * p + 2) := hden_le
            _ ≤ (Real.exp (tower (T - 1) : ℝ)) ^ (6 * p + 2) := pow_le_pow_left₀ (Nat.cast_nonneg _) hB_le_exp _
            _ = Real.exp ((6 * (p : ℝ) + 2) * (tower (T - 1) : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        have heq_inv : (1 / 2 : ℝ) * (1 / (8 * (S0 : ℝ))) ^ (3 * p) / ((Nat.factorial (3 * p) : ℝ) + 2) =
            (2 * ((Nat.factorial (3 * p) : ℝ) + 2) * (8 * (S0 : ℝ)) ^ (3 * p))⁻¹ := by
          have hS0_ne : (S0 : ℝ) ≠ 0 := by exact_mod_cast (show S0 ≠ 0 by omega)
          have hfac_ne : (Nat.factorial (3 * p) : ℝ) + 2 ≠ 0 := by positivity
          rw [div_pow, one_pow]
          field_simp
        rw [heq_inv, Real.exp_neg]
        exact inv_anti₀ (by positivity) hden_exp
      have hpow_ge : Real.exp (-((S0 : ℝ) * ((6 * (p : ℝ) + 2) * (tower (T - 1) : ℝ)))) ≤
          ((1 / 2 : ℝ) * (1 / (8 * (S0 : ℝ))) ^ (3 * p) / ((Nat.factorial (3 * p) : ℝ) + 2)) ^ S0 := by
        calc Real.exp (-((S0 : ℝ) * ((6 * (p : ℝ) + 2) * (tower (T - 1) : ℝ))))
          _ = (Real.exp (-((6 * (p : ℝ) + 2) * (tower (T - 1) : ℝ)))) ^ S0 := by
              rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg _) hphit_ge S0
      have hprod_ge : (10 : ℝ) ≤ (((n - S0 * ((n / 2) / S0)) / (3 * (q - p)) : ℕ) : ℝ) *
          ((1 / 2 : ℝ) * (1 / (8 * (S0 : ℝ))) ^ (3 * p) / ((Nat.factorial (3 * p) : ℝ) + 2)) ^ S0 := by
        have h1 : Real.exp ((L : ℝ) - (tower (T - 1) : ℝ) - (S0 : ℝ) * ((6 * (p : ℝ) + 2) * (tower (T - 1) : ℝ))) ≤
            (((n - S0 * ((n / 2) / S0)) / (3 * (q - p)) : ℕ) : ℝ) *
            ((1 / 2 : ℝ) * (1 / (8 * (S0 : ℝ))) ^ (3 * p) / ((Nat.factorial (3 * p) : ℝ) + 2)) ^ S0 := by
          have := mul_le_mul hm_ge hpow_ge (Real.exp_nonneg _) (by positivity)
          rwa [← Real.exp_add, show ((L : ℝ) - (tower (T - 1) : ℝ)) +
            -((S0 : ℝ) * ((6 * (p : ℝ) + 2) * (tower (T - 1) : ℝ))) =
            (L : ℝ) - (tower (T - 1) : ℝ) - (S0 : ℝ) * ((6 * (p : ℝ) + 2) * (tower (T - 1) : ℝ)) by ring] at this
        have hexp_big : (10 : ℝ) ≤ (L : ℝ) - (tower (T - 1) : ℝ) - (S0 : ℝ) * ((6 * (p : ℝ) + 2) * (tower (T - 1) : ℝ)) := by
          have hnat : 10 + tower (T - 1) + S0 * ((6 * p + 2) * tower (T - 1)) ≤ L := by
            have h6p : 4 * (6 * p + 2) * tower (T - 1) ≤ B := by
              have h1 : 4 * (6 * p + 2) ≤ tower (T - 1) := by omega
              calc 4 * (6 * p + 2) * tower (T - 1) ≤ tower (T - 1) * tower (T - 1) := Nat.mul_le_mul_right _ h1
                _ = (tower (T - 1)) ^ 2 := by ring
                _ ≤ B := hpred_sq_le_B
            have hS0_term : S0 * ((6 * p + 2) * tower (T - 1)) ≤ (T + 1) * B ^ 2 := by
              calc S0 * ((6 * p + 2) * tower (T - 1))
                _ ≤ (4 * (T + 1) * B) * ((6 * p + 2) * tower (T - 1)) := Nat.mul_le_mul_right _ hS0_le
                _ = (T + 1) * B * (4 * (6 * p + 2) * tower (T - 1)) := by ring
                _ ≤ (T + 1) * B * B := Nat.mul_le_mul_left _ h6p
                _ = (T + 1) * B ^ 2 := by ring
            have htw_le : tower (T - 1) ≤ (T + 1) * B ^ 2 := by
              have hB_le_B2 : B ≤ B ^ 2 := Nat.le_self_pow (by norm_num) B
              exact hB_ge_pred.trans (hB_le_B2.trans (Nat.le_mul_of_pos_left _ (by omega)))
            calc 10 + tower (T - 1) + S0 * ((6 * p + 2) * tower (T - 1))
              _ ≤ (T + 1) * B ^ 2 + (T + 1) * B ^ 2 + (T + 1) * B ^ 2 :=
                  Nat.add_le_add (Nat.add_le_add (by omega) htw_le) hS0_term
              _ = 3 * ((T + 1) * B ^ 2) := by ring
              _ ≤ CL * ((T + 1) * B ^ 2) := Nat.mul_le_mul_right _ (by omega)
              _ = L := by dsimp only [L]; rw [hM_eq]
          have hr' : (10 + (tower (T - 1) : ℝ) + (S0 : ℝ) * ((6 * (p : ℝ) + 2) * (tower (T - 1) : ℝ))) ≤ (L : ℝ) := by
            exact_mod_cast hnat
          linarith only [hr']
        have h10 : (10 : ℝ) ≤ Real.exp ((L : ℝ) - (tower (T - 1) : ℝ) - (S0 : ℝ) * ((6 * (p : ℝ) + 2) * (tower (T - 1) : ℝ))) := by
          linarith [Real.add_one_le_exp ((L : ℝ) - (tower (T - 1) : ℝ) - (S0 : ℝ) * ((6 * (p : ℝ) + 2) * (tower (T - 1) : ℝ)))]
        exact h10.trans h1
      have hneg_eq : -(((n - S0 * ((n / 2) / S0)) / (3 * (q - p)) : ℕ) : ℝ) *
          ((1 / 2 : ℝ) * (1 / (8 * (S0 : ℝ))) ^ (3 * p) / ((Nat.factorial (3 * p) : ℝ) + 2)) ^ S0 =
          -((((n - S0 * ((n / 2) / S0)) / (3 * (q - p)) : ℕ) : ℝ) *
          ((1 / 2 : ℝ) * (1 / (8 * (S0 : ℝ))) ^ (3 * p) / ((Nat.factorial (3 * p) : ℝ) + 2)) ^ S0) := by ring
      rw [hneg_eq]
      exact exp_neg_le_one_div_hundred hprod_ge
    linarith
  -- =========================================================================
  -- Bound 3: `FailUniv ≤ 1 / 12`
  -- =========================================================================
  have hFailUniv : (SimpleGraph.binomialRandom (Fin n) pr).real FailUniv ≤ 1 / 12 := by
    have hM_ge_100 : (100 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 100 ≤ M by omega)
    have hq_ge_3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 3 ≤ q by omega)
    have hCL_le_M : (CL : ℝ) ≤ (M : ℝ) / 100 := by
      have : 100 * CL ≤ M := by omega
      have hr' : 100 * (CL : ℝ) ≤ (M : ℝ) := by exact_mod_cast this
      linarith
    -- `n^{1/(2q)} ≥ exp (50 * (Apq + 100) * M) ≥ exp (5000 * M)`
    have h12q_ge : Real.exp (50 * ((Apq : ℝ) + 100) * (M : ℝ)) ≤ (n : ℝ) ^ ((1 : ℝ) / (2 * (q : ℝ))) := by
      have h := hnpow_ge ((1 : ℝ) / (2 * (q : ℝ))) (by positivity)
      refine (Real.exp_le_exp.mpr ?_).trans h
      rw [hL_r, hCL_r]; field_simp; ring_nf; exact le_rfl
    have h1q_ge : Real.exp (100 * ((Apq : ℝ) + 100) * (M : ℝ)) ≤ (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) := by
      have h := hnpow_ge ((1 : ℝ) / (q : ℝ)) (by positivity)
      refine (Real.exp_le_exp.mpr ?_).trans h
      rw [hL_r, hCL_r]; field_simp; ring_nf; exact le_rfl
    have hpq_ge : Real.exp (200 * ((Apq : ℝ) + 100) * (M : ℝ)) ≤ (n : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by
      have h := hnpow_ge ((p : ℝ) / (q : ℝ)) (by positivity)
      refine (Real.exp_le_exp.mpr ?_).trans h
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      rw [hL_r, hCL_r]
      have heq : (p : ℝ) / (q : ℝ) * (100 * (q : ℝ) * ((Apq : ℝ) + 100) * (M : ℝ)) =
          100 * (p : ℝ) * ((Apq : ℝ) + 100) * (M : ℝ) := by field_simp
      rw [heq]
      nlinarith only [hp2, show (0 : ℝ) ≤ ((Apq : ℝ) + 100) * (M : ℝ) by positivity]
    have h50M_ge : Real.exp (5000 * (M : ℝ)) ≤ (n : ℝ) ^ ((1 : ℝ) / (2 * (q : ℝ))) :=
      (Real.exp_le_exp.mpr (by nlinarith only [Nat.cast_nonneg (α := ℝ) Apq, Nat.cast_nonneg (α := ℝ) M])).trans h12q_ge
    have h100M_ge : Real.exp (10000 * (M : ℝ)) ≤ (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) :=
      (Real.exp_le_exp.mpr (by nlinarith only [Nat.cast_nonneg (α := ℝ) Apq, Nat.cast_nonneg (α := ℝ) M])).trans h1q_ge
    have hcube50 : (5000 * (M : ℝ)) ^ 3 / 6 ≤ (n : ℝ) ^ ((1 : ℝ) / (2 * (q : ℝ))) :=
      (cube_div_six_le_exp (x := 5000 * (M : ℝ)) (by positivity)).trans h50M_ge
    have hcube100 : (10000 * (M : ℝ)) ^ 3 / 6 ≤ (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) :=
      (cube_div_six_le_exp (x := 10000 * (M : ℝ)) (by positivity)).trans h100M_ge
    -- Check the 3 side conditions of `prob_univ_fail_h2_le`
    have hnpq32 : (32 : ℝ) ≤ (n : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by
      have h100 : (100 : ℝ) ≤ 200 * ((Apq : ℝ) + 100) * (M : ℝ) := by
        nlinarith only [hM_ge_100, Nat.cast_nonneg (α := ℝ) Apq]
      have h1 : (32 : ℝ) ≤ Real.exp (200 * ((Apq : ℝ) + 100) * (M : ℝ)) := by
        linarith only [h100, Real.add_one_le_exp (200 * ((Apq : ℝ) + 100) * (M : ℝ))]
      exact h1.trans hpq_ge
    have hbigV : 80 * Cused p q M ≤ (n : ℝ) ^ ((1 : ℝ) / (2 * (q : ℝ))) := by
      have h1 : Cused p q M ≤ (M : ℝ) * (Cused1 : ℝ) := by
        have hle := Cused_le_mul_one (p := p) (q := q) hM_pos
        have hc1 : Cused p q 1 ≤ (Cused1 : ℝ) := by
          dsimp only [Cused1]; push_cast; linarith [Nat.le_ceil (Cused p q 1)]
        exact hle.trans (mul_le_mul_of_nonneg_left hc1 (Nat.cast_nonneg M))
      have hC1_le : (Cused1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show Cused1 ≤ M by dsimp only [T_const] at hM_ge_T; omega)
      have hM2 : (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 3 := by nlinarith only [hM_ge_100]
      have h80 : 80 * ((M : ℝ) * (Cused1 : ℝ)) ≤ 80 * (M : ℝ) ^ 2 := by nlinarith only [hC1_le, hM_ge_100]
      have hcube_simp : (5000 * (M : ℝ)) ^ 3 / 6 = (125000000000 / 6) * (M : ℝ) ^ 3 := by ring
      rw [hcube_simp] at hcube50
      have hM3_nn : (0 : ℝ) ≤ (M : ℝ) ^ 3 := by positivity
      linarith only [h1, h80, hM2, hcube50, hM3_nn]
    have hcT_big : 2 ≤ cT p q (st p q) * (n : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by
      have hinv : 64 / cT p q (st p q) ≤ (CinvT : ℝ) := by
        dsimp only [CinvT]; push_cast; linarith only [Nat.le_ceil (64 / cT p q (st p q))]
      have hCinv_le : (CinvT : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show CinvT ≤ M by dsimp only [T_const] at hM_ge_T; omega)
      have hnpq_ge_M : (M : ℝ) ≤ (n : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by
        have hMle : (M : ℝ) ≤ 200 * ((Apq : ℝ) + 100) * (M : ℝ) := by
          nlinarith only [hM_ge_100, Nat.cast_nonneg (α := ℝ) Apq]
        have h1 : (M : ℝ) ≤ Real.exp (200 * ((Apq : ℝ) + 100) * (M : ℝ)) := by
          linarith only [hMle, Real.add_one_le_exp (200 * ((Apq : ℝ) + 100) * (M : ℝ))]
        exact h1.trans hpq_ge
      have hcT_pos := cT_pos p q (st p q)
      have h64 : 64 ≤ cT p q (st p q) * (M : ℝ) := by
        have htmp := (div_le_iff₀ hcT_pos).mp (hinv.trans hCinv_le)
        linarith only [htmp]
      have hmul := mul_le_mul_of_nonneg_left hnpq_ge_M hcT_pos.le
      linarith only [h64, hmul]
    have huniv := prob_univ_fail_h2_le hp hpq hcop hn_pos hM_pos pr hpr hnpq32 hbigV hcT_big
    refine huniv.trans ?_
    have hL_le_M2 : (L : ℝ) ≤ (M : ℝ) ^ 2 / 100 := by
      rw [hL_r]; nlinarith only [hCL_le_M, hM_ge_100]
    have hM2_le_M3 : (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 3 := by nlinarith only [hM_ge_100]
    have hM2_ge : (10000 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith only [hM_ge_100]
    have hM3_ge : (1000000 : ℝ) ≤ (M : ℝ) ^ 3 := by
      calc (1000000 : ℝ) = 100 * 10000 := by norm_num
        _ ≤ (M : ℝ) * (M : ℝ) ^ 2 := mul_le_mul hM_ge_100 hM2_ge (by positivity) (by positivity)
        _ = (M : ℝ) ^ 3 := by ring
    have hM_le_M3 : 100 * (M : ℝ) ≤ (M : ℝ) ^ 3 := by
      calc 100 * (M : ℝ) ≤ (M : ℝ) * (M : ℝ) ^ 2 := by nlinarith only [hM_ge_100, hM2_ge]
        _ = (M : ℝ) ^ 3 := by ring
    -- Term 1: `n * exp (-n^{(q-p)/q}) ≤ 1 / 100`
    have hu_t1 : (n : ℝ) * Real.exp (-((n : ℝ) ^ (((q : ℝ) - (p : ℝ)) / (q : ℝ)))) ≤ 1 / 100 := by
      have hqp_ge : (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) ≤ (n : ℝ) ^ (((q : ℝ) - (p : ℝ)) / (q : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn_pos) ?_
        have hqp1 : (1 : ℝ) ≤ (q : ℝ) - (p : ℝ) := by
          have : p + 1 ≤ q := by omega
          have hr' : (p : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast this
          linarith only [hr']
        exact div_le_div_of_nonneg_right hqp1 hq_pos_r.le
      calc (n : ℝ) * Real.exp (-((n : ℝ) ^ (((q : ℝ) - (p : ℝ)) / (q : ℝ))))
        _ ≤ Real.exp ((L : ℝ) + 1) * Real.exp (-((n : ℝ) ^ ((1 : ℝ) / (q : ℝ)))) :=
            mul_le_mul hn_le_exp1 (Real.exp_le_exp.mpr (neg_le_neg hqp_ge)) (Real.exp_nonneg _) (Real.exp_nonneg _)
        _ = Real.exp (-((n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) - ((L : ℝ) + 1))) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ 1 / 100 := exp_neg_le_one_div_hundred (by
            have hsimp : (10000 * (M : ℝ)) ^ 3 / 6 = (1000000000000 / 6) * (M : ℝ) ^ 3 := by ring
            rw [hsimp] at hcube100
            linarith only [hcube100, hL_le_M2, hM2_le_M3, hM3_ge])
    -- Term 2: `exp (-(1/128) * n^{p/q}) ≤ 1 / 100`
    have hu_t2 : Real.exp (-(1 : ℝ) / 128 * (n : ℝ) ^ ((p : ℝ) / (q : ℝ))) ≤ 1 / 100 := by
      have heq : -(1 : ℝ) / 128 * (n : ℝ) ^ ((p : ℝ) / (q : ℝ)) = -((1 : ℝ) / 128 * (n : ℝ) ^ ((p : ℝ) / (q : ℝ))) := by ring
      rw [heq]
      refine exp_neg_le_one_div_hundred ?_
      have h1 : (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) ≤ (n : ℝ) ^ ((p : ℝ) / (q : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn_pos)
          (div_le_div_of_nonneg_right (by exact_mod_cast (show 1 ≤ p by omega)) hq_pos_r.le)
      have hsimp : (10000 * (M : ℝ)) ^ 3 / 6 = (1000000000000 / 6) * (M : ℝ) ^ 3 := by ring
      rw [hsimp] at hcube100
      linarith only [h1, hcube100, hM3_ge]
    -- Term 3: `n * exp (-(1/4) * n^{1/(2q)}) ≤ 1 / 100`
    have hu_t3 : (n : ℝ) * Real.exp (-(1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / (2 * (q : ℝ)))) ≤ 1 / 100 := by
      calc (n : ℝ) * Real.exp (-(1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / (2 * (q : ℝ))))
        _ ≤ Real.exp ((L : ℝ) + 1) * Real.exp (-(1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / (2 * (q : ℝ)))) :=
            mul_le_mul_of_nonneg_right hn_le_exp1 (Real.exp_nonneg _)
        _ = Real.exp (-((1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / (2 * (q : ℝ))) - ((L : ℝ) + 1))) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ 1 / 100 := exp_neg_le_one_div_hundred (by
            have hsimp : (5000 * (M : ℝ)) ^ 3 / 6 = (125000000000 / 6) * (M : ℝ) ^ 3 := by ring
            rw [hsimp] at hcube50
            linarith only [hcube50, hL_le_M2, hM2_le_M3, hM3_ge])
    -- Term 4: `n^{kr+2} * (tx + st + 2) * exp (-n^{1/q}) ≤ 1 / 100`
    have hu_t4 : (n : ℝ) ^ (krH2 p q + 2) * ((tx p q + st p q + 2 : ℕ) : ℝ) *
        Real.exp (-((n : ℝ) ^ ((1 : ℝ) / (q : ℝ)))) ≤ 1 / 100 := by
      have hkr_le : ((krH2 p q + 2 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show krH2 p q + 2 ≤ M by omega)
      have hts_le : ((tx p q + st p q + 2 : ℕ) : ℝ) ≤ Real.exp (M : ℝ) := by
        have h1 : ((tx p q + st p q + 2 : ℕ) : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast (show tx p q + st p q + 2 ≤ M by omega)
        linarith [Real.add_one_le_exp (M : ℝ)]
      have hpre : (n : ℝ) ^ (krH2 p q + 2) * ((tx p q + st p q + 2 : ℕ) : ℝ) ≤
          Real.exp ((M : ℝ) * ((L : ℝ) + 1) + (M : ℝ)) := by
        have hnkr : (n : ℝ) ^ (krH2 p q + 2) ≤ Real.exp ((M : ℝ) * ((L : ℝ) + 1)) := by
          calc (n : ℝ) ^ (krH2 p q + 2) ≤ (Real.exp ((L : ℝ) + 1)) ^ (krH2 p q + 2) :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hn_le_exp1 _
            _ = Real.exp (((krH2 p q + 2 : ℕ) : ℝ) * ((L : ℝ) + 1)) := by rw [← Real.exp_nat_mul]
            _ ≤ Real.exp ((M : ℝ) * ((L : ℝ) + 1)) :=
                Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hkr_le (by positivity))
        calc (n : ℝ) ^ (krH2 p q + 2) * ((tx p q + st p q + 2 : ℕ) : ℝ)
          _ ≤ Real.exp ((M : ℝ) * ((L : ℝ) + 1)) * Real.exp (M : ℝ) :=
              mul_le_mul hnkr hts_le (by positivity) (Real.exp_nonneg _)
          _ = Real.exp ((M : ℝ) * ((L : ℝ) + 1) + (M : ℝ)) := (Real.exp_add _ _).symm
      calc (n : ℝ) ^ (krH2 p q + 2) * ((tx p q + st p q + 2 : ℕ) : ℝ) *
            Real.exp (-((n : ℝ) ^ ((1 : ℝ) / (q : ℝ))))
        _ ≤ Real.exp ((M : ℝ) * ((L : ℝ) + 1) + (M : ℝ)) * Real.exp (-((n : ℝ) ^ ((1 : ℝ) / (q : ℝ)))) :=
            mul_le_mul_of_nonneg_right hpre (Real.exp_nonneg _)
        _ = Real.exp (-((n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) - ((M : ℝ) * ((L : ℝ) + 1) + (M : ℝ)))) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ 1 / 100 := exp_neg_le_one_div_hundred (by
            have hsimp : (10000 * (M : ℝ)) ^ 3 / 6 = (1000000000000 / 6) * (M : ℝ) ^ 3 := by ring
            rw [hsimp] at hcube100
            have hML : (M : ℝ) * (L : ℝ) ≤ (M : ℝ) ^ 3 / 100 := by nlinarith only [hL_le_M2, hM_ge_100]
            have hdist : (M : ℝ) * ((L : ℝ) + 1) + (M : ℝ) = (M : ℝ) * (L : ℝ) + 2 * (M : ℝ) := by ring
            linarith only [hcube100, hML, hM3_ge, hM_le_M3, hdist])
    -- Term 5: `n^{kr} * (n^2 + 1)^M * 2^M * (...) ≤ 1 / 100`
    have hu_t5 : (n : ℝ) ^ (krH2 p q) * ((n * n + 1 : ℕ) : ℝ) ^ M * (2 : ℝ) ^ M *
        ((M : ℝ) * ((2 * tx p q + st p q + 3 : ℕ) : ℝ) *
          Real.exp (-(cT p q (st p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) +
         Real.exp (-(1 : ℝ) / 40 * qHitH2 p q M * (n : ℝ) ^ ((p : ℝ) / (q : ℝ)))) ≤ 1 / 100 := by
      have hpre : (n : ℝ) ^ (krH2 p q) * ((n * n + 1 : ℕ) : ℝ) ^ M * (2 : ℝ) ^ M ≤
          Real.exp (4 * (M : ℝ) * ((L : ℝ) + 2)) := by
        have hkr_le : (krH2 p q : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show krH2 p q ≤ M by omega)
        have hnkr : (n : ℝ) ^ (krH2 p q) ≤ Real.exp ((M : ℝ) * ((L : ℝ) + 1)) := by
          calc (n : ℝ) ^ (krH2 p q) ≤ (Real.exp ((L : ℝ) + 1)) ^ (krH2 p q) :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hn_le_exp1 _
            _ = Real.exp ((krH2 p q : ℝ) * ((L : ℝ) + 1)) := by rw [← Real.exp_nat_mul]
            _ ≤ Real.exp ((M : ℝ) * ((L : ℝ) + 1)) :=
                Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hkr_le (by positivity))
        have hnn1 : ((n * n + 1 : ℕ) : ℝ) * 2 ≤ Real.exp (2 * (L : ℝ) + 4) := by
          have h1 : ((n * n + 1 : ℕ) : ℝ) * 2 ≤ 4 * (n : ℝ) ^ 2 := by
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
            push_cast; nlinarith only [hn1]
          have hn2 : (n : ℝ) ^ 2 ≤ Real.exp (2 * ((L : ℝ) + 1)) := by
            calc (n : ℝ) ^ 2 ≤ (Real.exp ((L : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hn_le_exp1 2
              _ = Real.exp (2 * ((L : ℝ) + 1)) := by rw [← Real.exp_nat_mul]; norm_num
          calc ((n * n + 1 : ℕ) : ℝ) * 2 ≤ 4 * (n : ℝ) ^ 2 := h1
            _ ≤ Real.exp 2 * Real.exp (2 * ((L : ℝ) + 1)) :=
                mul_le_mul four_le_exp_two hn2 (by positivity) (Real.exp_nonneg _)
            _ = Real.exp (2 * (L : ℝ) + 4) := by rw [← Real.exp_add]; congr 1; ring
        have hpow : ((n * n + 1 : ℕ) : ℝ) ^ M * (2 : ℝ) ^ M ≤ Real.exp ((M : ℝ) * (2 * (L : ℝ) + 4)) := by
          calc ((n * n + 1 : ℕ) : ℝ) ^ M * (2 : ℝ) ^ M
            _ = (((n * n + 1 : ℕ) : ℝ) * 2) ^ M := (mul_pow _ _ _).symm
            _ ≤ (Real.exp (2 * (L : ℝ) + 4)) ^ M := pow_le_pow_left₀ (by positivity) hnn1 M
            _ = Real.exp ((M : ℝ) * (2 * (L : ℝ) + 4)) := by rw [← Real.exp_nat_mul]
        calc (n : ℝ) ^ (krH2 p q) * ((n * n + 1 : ℕ) : ℝ) ^ M * (2 : ℝ) ^ M
          _ = (n : ℝ) ^ (krH2 p q) * (((n * n + 1 : ℕ) : ℝ) ^ M * (2 : ℝ) ^ M) := by ring
          _ ≤ Real.exp ((M : ℝ) * ((L : ℝ) + 1)) * Real.exp ((M : ℝ) * (2 * (L : ℝ) + 4)) :=
              mul_le_mul hnkr hpow (by positivity) (Real.exp_nonneg _)
          _ = Real.exp ((M : ℝ) * ((L : ℝ) + 1) + (M : ℝ) * (2 * (L : ℝ) + 4)) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (4 * (M : ℝ) * ((L : ℝ) + 2)) := Real.exp_le_exp.mpr (by
              nlinarith only [hM_ge_100, Nat.cast_nonneg (α := ℝ) L])
      have hML_bound : 4 * (M : ℝ) * ((L : ℝ) + 2) + 20 ≤ (M : ℝ) ^ 3 := by
        have hML : (M : ℝ) * (L : ℝ) ≤ (M : ℝ) ^ 3 / 100 := by nlinarith only [hL_le_M2, hM_ge_100]
        have h4ML : 4 * (M : ℝ) * ((L : ℝ) + 2) = 4 * ((M : ℝ) * (L : ℝ)) + 8 * (M : ℝ) := by ring
        linarith only [h4ML, hML, hM3_ge, hM_le_M3]
      -- Inner term 5a: `M * (2*tx + st + 3) * exp (-(cT/64) * n^{1/q}) ≤ exp (-(4 * M * (L + 2) + 20))`
      have hi1 : (M : ℝ) * ((2 * tx p q + st p q + 3 : ℕ) : ℝ) *
          Real.exp (-(cT p q (st p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) ≤
          Real.exp (-(4 * (M : ℝ) * ((L : ℝ) + 2) + 20)) := by
        have hcoeff_le : (M : ℝ) * ((2 * tx p q + st p q + 3 : ℕ) : ℝ) ≤ Real.exp (2 * (M : ℝ)) := by
          have h1 : ((2 * tx p q + st p q + 3 : ℕ) : ℝ) ≤ (M : ℝ) := by
            exact_mod_cast (show 2 * tx p q + st p q + 3 ≤ M by omega)
          have h2 : (M : ℝ) ≤ Real.exp (M : ℝ) := by linarith [Real.add_one_le_exp (M : ℝ)]
          calc (M : ℝ) * ((2 * tx p q + st p q + 3 : ℕ) : ℝ)
            _ ≤ Real.exp (M : ℝ) * Real.exp (M : ℝ) := mul_le_mul h2 (h1.trans h2) (by positivity) (Real.exp_nonneg _)
            _ = Real.exp (2 * (M : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
        have hinv : 64 / cT p q (st p q) ≤ (M : ℝ) := by
          have h1 : 64 / cT p q (st p q) ≤ (CinvT : ℝ) := by
            dsimp only [CinvT]; push_cast; linarith only [Nat.le_ceil (64 / cT p q (st p q))]
          have h2 : (CinvT : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show CinvT ≤ M by dsimp only [T_const] at hM_ge_T; omega)
          linarith only [h1, h2]
        have hq4 : (10000 * (M : ℝ)) ^ 4 / 24 ≤ (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) := by
          have h := Real.pow_div_factorial_le_exp (10000 * (M : ℝ)) (by positivity) 4
          norm_num [Nat.factorial] at h
          exact h.trans h100M_ge
        have hcT_mul : 2 * (M : ℝ) ^ 3 ≤ (cT p q (st p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) := by
          have hcT_pos := cT_pos p q (st p q)
          have h1 : 1 / (M : ℝ) ≤ cT p q (st p q) / 64 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have htmp := (div_le_iff₀ hcT_pos).mp hinv
            linarith only [htmp]
          have h2 := mul_le_mul h1 hq4 (by positivity) (by positivity)
          have h3 : 1 / (M : ℝ) * ((10000 * (M : ℝ)) ^ 4 / 24) = (10000000000000000 / 24) * (M : ℝ) ^ 3 := by
            have hM0 : (M : ℝ) ≠ 0 := by positivity
            field_simp; ring
          rw [h3] at h2
          linarith only [h2, show (0 : ℝ) ≤ (M : ℝ) ^ 3 by positivity]
        calc (M : ℝ) * ((2 * tx p q + st p q + 3 : ℕ) : ℝ) *
              Real.exp (-(cT p q (st p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)))
          _ ≤ Real.exp (2 * (M : ℝ)) * Real.exp (-(cT p q (st p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) :=
              mul_le_mul_of_nonneg_right hcoeff_le (Real.exp_nonneg _)
          _ = Real.exp (2 * (M : ℝ) - (cT p q (st p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-(4 * (M : ℝ) * ((L : ℝ) + 2) + 20)) := Real.exp_le_exp.mpr (by
              linarith only [hML_bound, hcT_mul, hM_le_M3])
      -- Inner term 5b: `exp (-(1/40) * qHitH2 * n^{p/q}) ≤ exp (-(4 * M * (L + 2) + 20))`
      have hi2 : Real.exp (-(1 : ℝ) / 40 * qHitH2 p q M * (n : ℝ) ^ ((p : ℝ) / (q : ℝ))) ≤
          Real.exp (-(4 * (M : ℝ) * ((L : ℝ) + 2) + 20)) := by
        apply Real.exp_le_exp.mpr
        have hprod_ge : Real.exp (20000 * (M : ℝ)) ≤ qHitH2 p q M * (n : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by
          have h1 := exp_neg_A_pq_le_qHitH2 p q M
          have h2 := mul_le_mul h1 hpq_ge (Real.exp_nonneg _) (qHitH2_pos p q M).le
          rw [← Real.exp_add] at h2
          refine (Real.exp_le_exp.mpr ?_).trans h2
          nlinarith only [Nat.cast_nonneg (α := ℝ) Apq, hM_ge_100]
        have hc := cube_div_six_le_exp (x := 20000 * (M : ℝ)) (by positivity)
        have hsimp : (20000 * (M : ℝ)) ^ 3 / 6 = (8000000000000 / 6) * (M : ℝ) ^ 3 := by ring
        rw [hsimp] at hc
        have htot := hc.trans hprod_ge
        have hM3_nn : (0 : ℝ) ≤ (M : ℝ) ^ 3 := by positivity
        linarith only [hML_bound, htot, hM3_nn]
      have h2sum : 2 * Real.exp (-(4 * (M : ℝ) * ((L : ℝ) + 2) + 20)) ≤
          Real.exp (-(4 * (M : ℝ) * ((L : ℝ) + 2) + 10)) := by
        have h2_le : (2 : ℝ) ≤ Real.exp 10 := by linarith [sq_div_two_le_exp (x := 10) (by norm_num)]
        calc 2 * Real.exp (-(4 * (M : ℝ) * ((L : ℝ) + 2) + 20))
          _ ≤ Real.exp 10 * Real.exp (-(4 * (M : ℝ) * ((L : ℝ) + 2) + 20)) :=
              mul_le_mul_of_nonneg_right h2_le (Real.exp_nonneg _)
          _ = Real.exp (-(4 * (M : ℝ) * ((L : ℝ) + 2) + 10)) := by rw [← Real.exp_add]; congr 1; ring
      have hinner : (M : ℝ) * ((2 * tx p q + st p q + 3 : ℕ) : ℝ) *
            Real.exp (-(cT p q (st p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) +
          Real.exp (-(1 : ℝ) / 40 * qHitH2 p q M * (n : ℝ) ^ ((p : ℝ) / (q : ℝ))) ≤
          Real.exp (-(4 * (M : ℝ) * ((L : ℝ) + 2) + 10)) := by linarith only [hi1, hi2, h2sum]
      calc _ ≤ Real.exp (4 * (M : ℝ) * ((L : ℝ) + 2)) * Real.exp (-(4 * (M : ℝ) * ((L : ℝ) + 2) + 10)) :=
            mul_le_mul hpre hinner (by positivity) (Real.exp_nonneg _)
        _ = Real.exp (-10 : ℝ) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ 1 / 100 := exp_neg_le_one_div_hundred (by norm_num)
    linarith only [hu_t1, hu_t2, hu_t3, hu_t4, hu_t5]
  linarith only [hu1, hu2, hFailUpper, hFailSize, hFailUniv]

/-! ### Main Theorem: `H2_holds : Counter.H2` -/

theorem H2_holds : Counter.H2 := by
  intro p q hp hpq hcop hα
  let valid_φ := (validPred (k_r := krH2 p q) (k_x := 3 * (q - p)) (nbhdPredH2 p q hp) (relPredH2 p q)).toFormula
  let dom_φ := (domPred (k_r := krH2 p q) (k_x := 3 * (q - p)) (nbhdPredH2 p q hp) (relPredH2 p q)).toFormula
  let lt_φ := (ltPred (k_r := krH2 p q) (k_x := 3 * (q - p)) (nbhdPredH2 p q hp) (relPredH2 p q)).toFormula
  let mem_φ := (memPred (k_r := krH2 p q) (k_x := 3 * (q - p)) (relPredH2 p q)).toFormula
  refine ⟨kParam (krH2 p q) (3 * (q - p)), valid_φ, dom_φ, lt_φ, mem_φ, ?_, ?_⟩
  · -- Frequently in `[10, 40] mod 100`: take `T = 100 * m + 25`
    rw [Filter.frequently_atTop]
    obtain ⟨T0, hT0⟩ := h2_good_prob_ge_three_fourths p q hp hpq hcop hα
    intro N
    set T := 100 * (max N T0) + 25
    have hT_ge : T0 ≤ T := by omega
    obtain ⟨hKmax_lt, hN_big, hT_le_n, hprob⟩ := hT0 T hT_ge
    set B := tower T
    set K_max := B ^ 2
    set M := max ((T + 1) * K_max) (max (2 * B ^ 2) ((T + 1) ^ 2))
    set L := C_L p q * M
    set n := Nat.ceil (Real.exp (L : ℝ))
    refine ⟨n, by omega, hprob.trans (measure_mono ?_)⟩
    intro G ⟨hUpper, hSize, hUniv⟩
    obtain ⟨⟨a, D, hok, hmem, hcard⟩, _⟩ :=
      logic_tower_main (nbhdPredH2 p q hp) (relPredH2 p q) G hUpper hKmax_lt hSize hN_big hUniv
    exact ⟨a, D, hok, hmem, by omega, by omega⟩
  · -- Frequently outside `[10, 40] mod 100`: take `T = 100 * m + 75`
    rw [Filter.frequently_atTop]
    obtain ⟨T0, hT0⟩ := h2_good_prob_ge_three_fourths p q hp hpq hcop hα
    intro N
    set T := 100 * (max N T0) + 75
    have hT_ge : T0 ≤ T := by omega
    obtain ⟨hKmax_lt, hN_big, hT_le_n, hprob⟩ := hT0 T hT_ge
    set B := tower T
    set K_max := B ^ 2
    set M := max ((T + 1) * K_max) (max (2 * B ^ 2) ((T + 1) ^ 2))
    set L := C_L p q * M
    set n := Nat.ceil (Real.exp (L : ℝ))
    refine ⟨n, by omega, hprob.trans (measure_mono ?_)⟩
    intro G ⟨hUpper, hSize, hUniv⟩
    obtain ⟨_, hall⟩ :=
      logic_tower_main (nbhdPredH2 p q hp) (relPredH2 p q) G hUpper hKmax_lt hSize hN_big hUniv
    intro a D hok
    have hcard := hall a D hok
    omega

end ShelahSpencerZeroOneLaw.H2Assemble
