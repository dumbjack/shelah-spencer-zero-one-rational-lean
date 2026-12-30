module

public import Mathlib
public import Solution.ProbBounds
public import Solution.Counter
public import Solution.LogicTower
public import Solution.H1
public import Solution.H1Main
public import Solution.H1UnivGe3
public import Solution.H1UnivTwo

/-!
# Assembly of `Counter.H1` (Shelah–Spencer Section 3, `α = 1/q`, `q ≥ 2`)

Combines `LogicTower.logic_tower_main`, `H1Main.prob_upper_fail_le`, `H1Main.prob_size_fail_le`,
`H1UnivGe3.prob_univ_fail_ge3_le` (`q ≥ 3`), and `H1UnivTwo.prob_univ_fail_two_le` (`q = 2`)
along the parameter sequence
`B = tower T`, `K_max = B ^ 2`, `L = 2000 * q * (T + 1) * B ^ 2`, `n = ⌈exp L⌉`
for `T = 100 * m + 25` and `T = 100 * m + 75` to prove `theorem H1_holds : Counter.H1`.
-/

@[expose] public section

open FirstOrder Filter MeasureTheory Finset unitInterval
open scoped Classical

namespace ShelahSpencerZeroOneLaw.H1Assemble

open ShelahSpencerZeroOneLaw.H1
open ShelahSpencerZeroOneLaw.LogicTower
open ShelahSpencerZeroOneLaw.H1Main
open ShelahSpencerZeroOneLaw.H1UnivGe3
open ShelahSpencerZeroOneLaw.H1UnivTwo

/-! ### Elementary growth helpers for `tower` and `Real.exp` -/

lemma pow_two_ge_sq : ∀ k : ℕ, 4 ≤ k → k ^ 2 ≤ 2 ^ k
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by norm_num
  | k + 1, hk => by
    by_cases h4 : 4 ≤ k
    · have ih := pow_two_ge_sq k h4
      have hsq : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
      calc (k + 1) ^ 2 ≤ 2 * k ^ 2 := hsq
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) := by ring
    · have hk4 : k = 3 := by omega
      subst hk4; norm_num

lemma sq_lt_two_pow : ∀ k : ℕ, 5 ≤ k → k ^ 2 < 2 ^ k
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, _ => by norm_num
  | k + 1, hk => by
    by_cases h5 : 5 ≤ k
    · have ih := sq_lt_two_pow k h5
      have hsq : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
      calc (k + 1) ^ 2 ≤ 2 * k ^ 2 := hsq
        _ < 2 * 2 ^ k := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
        _ = 2 ^ (k + 1) := by ring
    · have hk5 : k = 4 := by omega
      subst hk5; norm_num

lemma two_pow_le_tower : ∀ k : ℕ, 2 ^ k ≤ tower k
  | 0 => by simp [tower]
  | k + 1 => by
    simp only [tower]
    have h1 : k + 1 ≤ tower k :=
      le_trans Nat.lt_two_pow_self (two_pow_le_tower k)
    exact Nat.pow_le_pow_right (by norm_num) h1

lemma tower_three_eq : tower 3 = 16 := by
  simp [tower]

lemma tower_ge_16 {T : ℕ} (hT : 3 ≤ T) : 16 ≤ tower T := by
  rw [← tower_three_eq]
  exact tower_strictMono.monotone hT

lemma tower_sq_lt_succ {T : ℕ} (hT : 3 ≤ T) : (tower T) ^ 2 < tower (T + 1) := by
  simp only [tower]
  exact sq_lt_two_pow (tower T) (by have := tower_ge_16 hT; omega)

lemma tower_pred_beats_linear (C : ℕ) : ∃ T0 : ℕ, ∀ T : ℕ, T0 ≤ T → C * (T + 1) ≤ tower (T - 1) := by
  refine ⟨max 6 (4 * C + 4), fun T hT => ?_⟩
  have hT6 : 6 ≤ T := le_trans (le_max_left _ _) hT
  have hTC : 4 * C + 4 ≤ T := le_trans (le_max_right _ _) hT
  have h4 : 4 ≤ T - 1 := by omega
  have h1 : (T - 1) ^ 2 ≤ 2 ^ (T - 1) := pow_two_ge_sq (T - 1) h4
  have h2 : 2 ^ (T - 1) ≤ tower (T - 1) := two_pow_le_tower (T - 1)
  have h3 : C * (T + 1) ≤ (T - 1) ^ 2 := by
    have hsub : T + 1 ≤ 2 * (T - 1) := by omega
    have hC : 2 * C ≤ T - 1 := by omega
    calc C * (T + 1) ≤ C * (2 * (T - 1)) := Nat.mul_le_mul_left C hsub
      _ = (2 * C) * (T - 1) := by ring
      _ ≤ (T - 1) * (T - 1) := Nat.mul_le_mul_right (T - 1) hC
      _ = (T - 1) ^ 2 := by ring
  exact h3.trans (h1.trans h2)

lemma cube_div_six_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 3 / 6 ≤ Real.exp x := by
  have h := Real.pow_div_factorial_le_exp x hx 3
  norm_num [Nat.factorial] at h
  exact h

lemma sq_div_two_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 2 / 2 ≤ Real.exp x := by
  have h := Real.pow_div_factorial_le_exp x hx 2
  norm_num [Nat.factorial] at h
  exact h

lemma half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h1 : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
    have hsq : Real.exp ((1 : ℝ) / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have he : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos ((1 : ℝ) / 2)]
  have h2 := Real.log_le_log (Real.exp_pos ((1 : ℝ) / 2)) h1
  rwa [Real.log_exp] at h2

/-- Convert a real failure bound `< 1/4` into an `ENNReal` success bound `≥ 3/4`. -/
lemma three_fourths_le_of_fail_real_lt {n : ℕ} {p : I}
    {Good Fail : Set (SimpleGraph (Fin n))}
    (hsub : Goodᶜ ⊆ Fail)
    (hfail : (SimpleGraph.binomialRandom (Fin n) p).real Fail ≤ 1 / 4) :
    (3 : ENNReal) / 4 ≤ SimpleGraph.binomialRandom (Fin n) p Good := by
  have hcompl : (SimpleGraph.binomialRandom (Fin n) p).real Goodᶜ ≤ 1 / 4 := by
    have hm := ENNReal.toReal_mono (measure_ne_top (SimpleGraph.binomialRandom (Fin n) p) _) (measure_mono hsub)
    rw [← measureReal_def, ← measureReal_def] at hm
    exact hm.trans hfail
  have hge_real : (3 : ℝ) / 4 ≤ (SimpleGraph.binomialRandom (Fin n) p).real Good := by
    have hc := measureReal_compl_eq p Good
    linarith
  have hne : SimpleGraph.binomialRandom (Fin n) p Good ≠ ⊤ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hne]
  have h34 : (3 : ENNReal) / 4 = ENNReal.ofReal ((3 : ℝ) / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [h34]
  exact ENNReal.ofReal_le_ofReal hge_real

/-! ### Core asymptotic step: for any `q ≥ 2`, `∃ T0, ∀ T ≥ T0`, at `n = ⌈exp L⌉`
all three events (`UPPER`, `SIZE`, `UNIV`) hold simultaneously with probability `≥ 3/4`. -/

lemma four_le_exp_two : (4 : ℝ) ≤ Real.exp 2 := by
  have h1 := Real.exp_one_gt_d9
  have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [hsq]; nlinarith only [h1]

lemma exp_neg_le_one_div_hundred {x : ℝ} (hx : 10 ≤ x) : Real.exp (-x) ≤ 1 / 100 := by
  have h2 := cube_div_six_le_exp (x := x) (by linarith only [hx])
  have hx2 : 100 ≤ x ^ 2 := by nlinarith only [hx]
  have hx3 : 1000 ≤ x ^ 3 := by nlinarith only [hx, hx2]
  have h1 : (100 : ℝ) ≤ Real.exp x := by linarith only [h2, hx3]
  rw [Real.exp_neg]
  exact (inv_anti₀ (by norm_num) h1).trans (by norm_num)

set_option maxHeartbeats 1200000 in
lemma h1_good_prob_ge_three_fourths (q : ℕ) (hq : 2 ≤ q) (hα : (0 : ℝ) < (1 : ℝ) / (q : ℝ)) :
    let k_r : ℕ := if q = 2 then 0 else q - 3
    let rel_p : DefPred (k_r + 3) :=
      if h : q = 2 then
        by subst h; exact relPredH1Two
      else
        by
          have hk : k_r = q - 3 := by simp [k_r, h]
          rw [hk]; exact relPredH1Ge3 q
    ∃ T0 : ℕ, ∀ T : ℕ, T0 ≤ T →
      let B : ℕ := tower T
      let K_max : ℕ := B ^ 2
      let L : ℕ := 2000 * q * (T + 1) * B ^ 2
      let n : ℕ := Nat.ceil (Real.exp (L : ℝ))
      let M : ℕ := max ((T + 1) * K_max) (max (2 * B ^ 2) ((T + 1) ^ 2))
      let S0 : ℕ := (T + 1) + (∑ i ∈ Finset.range (T + 1), tower i) + k_r
      (K_max < tower (T + 1)) ∧
      (K_max + k_r + 1 ≤ n ∧ 2 * (T + 1) + k_r ≤ n) ∧
      (T ≤ n) ∧
      (3 : ENNReal) / 4 ≤ ShelahSpencerZeroOneLaw.sparseRandomGraph n ((1 : ℝ) / (q : ℝ)) hα
        {G : SimpleGraph (Fin n) |
          (∀ X : Fin q → Fin n, (Finset.univ.filter (fun z => evalNbhd (nbhdPredH1 q) G X z)).card ≤ K_max) ∧
          (∃ X : Fin q → Fin n, S0 ≤ (Finset.univ.filter (fun z => evalNbhd (nbhdPredH1 q) G X z)).card) ∧
          UnivPairs (evalRel rel_p G) M} := by
  intro k_r rel_p
  obtain ⟨T_up, hT_up⟩ := tower_pred_beats_linear (2005 * q ^ 2 + 100)
  obtain ⟨T_sz, hT_sz⟩ := tower_pred_beats_linear (100 * q + 100)
  refine ⟨max 20 (max T_up (max T_sz (10 * q + 10))), fun T hT => ?_⟩
  have hT20 : 20 ≤ T := le_trans (le_max_left _ _) hT
  have hTup : T_up ≤ T := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hT)
  have hTsz : T_sz ≤ T := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hT))
  have hTq : 10 * q + 10 ≤ T := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hT))
  intro B K_max L n M S0
  have hB_ge : 16 ≤ B := tower_ge_16 (by omega)
  have hB_ge_T : T + 1 ≤ B := by
    have h1 := two_pow_le_tower T
    have h2 : T + 1 ≤ 2 ^ T := by
      have := pow_two_ge_sq T (by omega)
      nlinarith
    exact h2.trans h1
  have hB_ge_pred : tower (T - 1) ≤ B := tower_strictMono.monotone (by omega)
  have hpred_up : (2005 * q ^ 2 + 100) * (T + 1) ≤ tower (T - 1) := hT_up T hTup
  have hpred_sz : (100 * q + 100) * (T + 1) ≤ tower (T - 1) := hT_sz T hTsz
  have hM_eq : M = (T + 1) * B ^ 2 := by
    dsimp only [M, K_max]
    have h1 : 2 * B ^ 2 ≤ (T + 1) * B ^ 2 := Nat.mul_le_mul_right _ (by omega)
    have h2 : (T + 1) ^ 2 ≤ (T + 1) * B ^ 2 := by nlinarith
    omega
  have hL_eq : L = 2000 * q * M := by
    dsimp only [L]; rw [hM_eq]; ring
  have hM_ge : 100 * q ≤ M := by
    rw [hM_eq]; nlinarith
  have hM_ge_100 : 100 ≤ M := by omega
  have hL_ge : 100000 ≤ L := by rw [hL_eq]; nlinarith
  have hkr_le : k_r ≤ q := by dsimp only [k_r]; split_ifs <;> omega
  have hS0_le : S0 ≤ 4 * (T + 1) * B := by
    dsimp only [S0]
    have hsum : ∑ i ∈ Finset.range (T + 1), tower i ≤ 2 * tower T + tower T := by
      rw [Finset.sum_range_succ]
      exact Nat.add_le_add_right (sum_tower_le T) _
    have hkr_B : k_r ≤ B := by omega
    nlinarith
  have hS0_pos : 1 ≤ S0 := by dsimp only [S0]; omega
  -- Bounds on n = ⌈exp L⌉
  have hexp_le_n : Real.exp (L : ℝ) ≤ (n : ℝ) := Nat.le_ceil _
  have hn_le_exp1 : (n : ℝ) ≤ Real.exp ((L : ℝ) + 1) := by
    have h1 : (n : ℝ) < Real.exp (L : ℝ) + 1 := Nat.ceil_lt_add_one (Real.exp_nonneg _)
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h3 : (1 : ℝ) ≤ Real.exp (L : ℝ) := Real.one_le_exp (Nat.cast_nonneg _)
    rw [Real.exp_add]
    nlinarith
  have hlog_n_le : Real.log (n : ℝ) ≤ (L : ℝ) + 1 := by
    have hpos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hexp_le_n
    calc Real.log (n : ℝ) ≤ Real.log (Real.exp ((L : ℝ) + 1)) := Real.log_le_log hpos hn_le_exp1
      _ = (L : ℝ) + 1 := Real.log_exp _
  have hn_ge_L : L ≤ n := by
    have h1 : (L : ℝ) ≤ Real.exp (L : ℝ) := by linarith [Real.add_one_le_exp (L : ℝ)]
    exact_mod_cast h1.trans hexp_le_n
  have hn_ge_16384 : 16384 ≤ n := by omega
  have hKmax_lt : K_max < tower (T + 1) := tower_sq_lt_succ (by omega)
  have hN_big : K_max + k_r + 1 ≤ n ∧ 2 * (T + 1) + k_r ≤ n := by
    constructor <;> dsimp only [K_max, L] at * <;> nlinarith
  have hT_le_n : T ≤ n := by dsimp only [L] at *; nlinarith
  refine ⟨hKmax_lt, hN_big, hT_le_n, ?_⟩
  -- Apply three_fourths_le_of_fail_real_lt with Fail = FailUpper ∪ FailSize ∪ FailUniv
  set p := ShelahSpencerZeroOneLaw.sparseProbability n ((1 : ℝ) / (q : ℝ)) hα
  let FailUpper : Set (SimpleGraph (Fin n)) :=
    {G | ¬ ∀ X : Fin q → Fin n, (Finset.univ.filter (fun z => evalNbhd (nbhdPredH1 q) G X z)).card ≤ K_max}
  let FailSize : Set (SimpleGraph (Fin n)) :=
    {G | ¬ ∃ X : Fin q → Fin n, S0 ≤ (Finset.univ.filter (fun z => evalNbhd (nbhdPredH1 q) G X z)).card}
  let FailUniv : Set (SimpleGraph (Fin n)) :=
    {G | ¬ UnivPairs (evalRel rel_p G) M}
  refine three_fourths_le_of_fail_real_lt (Fail := FailUpper ∪ FailSize ∪ FailUniv) ?_ ?_
  · intro G hG
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and] at hG
    by_cases h1 : ∀ X : Fin q → Fin n, (Finset.univ.filter (fun z => evalNbhd (nbhdPredH1 q) G X z)).card ≤ K_max
    · by_cases h2 : ∃ X : Fin q → Fin n, S0 ≤ (Finset.univ.filter (fun z => evalNbhd (nbhdPredH1 q) G X z)).card
      · exact Or.inr (hG h1 h2)
      · exact Or.inl (Or.inr h2)
    · exact Or.inl (Or.inl h1)
  have hu1 := measureReal_union_le p (FailUpper ∪ FailSize) FailUniv
  have hu2 := measureReal_union_le p FailUpper FailSize
  -- Bound 1: FailUpper ≤ 1/12
  have hFailUpper : (SimpleGraph.binomialRandom (Fin n) p).real FailUpper ≤ 1 / 12 := by
    have h1 := prob_upper_fail_le (q := q) (n := n) (K := K_max) (by omega) (by omega) (by dsimp only [K_max]; nlinarith) hα
    change (SimpleGraph.binomialRandom (Fin n) p).real FailUpper ≤ _ at h1
    refine h1.trans ?_
    have hnq : (n : ℝ) ^ q ≤ Real.exp ((q : ℝ) * ((L : ℝ) + 1)) := by
      calc (n : ℝ) ^ q ≤ (Real.exp ((L : ℝ) + 1)) ^ q := pow_le_pow_left₀ (Nat.cast_nonneg _) hn_le_exp1 q
        _ = Real.exp ((q : ℝ) * ((L : ℝ) + 1)) := by rw [← Real.exp_nat_mul]
    have hlogK : (tower (T - 1) : ℝ) ≤ Real.log (K_max : ℝ) := by
      have hT1 : T = (T - 1) + 1 := by omega
      have hB_eq : B = 2 ^ (tower (T - 1)) := by dsimp only [B]; conv_lhs => rw [hT1]; simp [tower]
      have hK_eq : (K_max : ℝ) = ((2 : ℝ) ^ (tower (T - 1))) ^ 2 := by
        dsimp only [K_max]; rw [hB_eq]; push_cast; rfl
      rw [hK_eq, Real.log_pow, Real.log_pow]
      have h2 := half_le_log_two
      have ht_nn : (0 : ℝ) ≤ (tower (T - 1) : ℝ) := Nat.cast_nonneg _
      push_cast
      nlinarith only [h2, ht_nn]
    have hprod_le : (n : ℝ) ^ q * Real.exp (-(K_max : ℝ) * Real.log (K_max : ℝ) + (K_max : ℝ)) ≤
        Real.exp (-10 : ℝ) := by
      calc (n : ℝ) ^ q * Real.exp (-(K_max : ℝ) * Real.log (K_max : ℝ) + (K_max : ℝ))
        _ ≤ Real.exp ((q : ℝ) * ((L : ℝ) + 1)) * Real.exp (-(K_max : ℝ) * Real.log (K_max : ℝ) + (K_max : ℝ)) :=
            mul_le_mul_of_nonneg_right hnq (Real.exp_nonneg _)
        _ = Real.exp ((q : ℝ) * ((L : ℝ) + 1) - (K_max : ℝ) * Real.log (K_max : ℝ) + (K_max : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-10 : ℝ) := by
            apply Real.exp_le_exp.mpr
            have hK_ge : (1 : ℝ) ≤ (K_max : ℝ) := by exact_mod_cast (show 1 ≤ K_max by dsimp only [K_max]; nlinarith)
            have hKL : (K_max : ℝ) * (tower (T - 1) : ℝ) ≤ (K_max : ℝ) * Real.log (K_max : ℝ) :=
              mul_le_mul_of_nonneg_left hlogK (by positivity)
            have hpred_r : ((2005 * q ^ 2 + 100) * (T + 1) : ℝ) ≤ (tower (T - 1) : ℝ) := by exact_mod_cast hpred_up
            have hL_r : (L : ℝ) = 2000 * (q : ℝ) * ((T : ℝ) + 1) * (K_max : ℝ) := by
              dsimp only [L, K_max]; push_cast; ring
            have hq_r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
            have hT_r : (20 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT20
            rw [hL_r]
            nlinarith only [hK_ge, hKL, hpred_r, hq_r, hT_r]
    refine hprod_le.trans ?_
    have hexp10 : (12 : ℝ) ≤ Real.exp 10 := by linarith [sq_div_two_le_exp (x := 10) (by norm_num)]
    rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num) hexp10).trans (by norm_num)
  -- Bound 2: FailSize ≤ 1/12
  have hFailSize : (SimpleGraph.binomialRandom (Fin n) p).real FailSize ≤ 1 / 12 := by
    have h4qS0 : 4 * q * S0 ≤ n := by
      have h1 : 4 * q * S0 ≤ L := by dsimp only [L]; nlinarith
      exact h1.trans hn_ge_L
    have h1 := prob_size_fail_le (q := q) (n := n) (S0 := S0) (by omega) hS0_pos h4qS0 hα
    change (SimpleGraph.binomialRandom (Fin n) p).real FailSize ≤ _ at h1
    refine h1.trans ?_
    have hexp10 : Real.exp (-((n / (2 * q) : ℕ) : ℝ) * ((1 : ℝ) / (8 * (S0 : ℝ))) ^ S0) ≤ Real.exp (-10 : ℝ) := by
      apply Real.exp_le_exp.mpr
      -- Show (n / (2 * q)) * (1 / (8 * S0))^S0 ≥ 10
      have hS0_r : (1 : ℝ) ≤ (S0 : ℝ) := by exact_mod_cast hS0_pos
      have h8S0_le : 8 * (S0 : ℝ) ≤ (B : ℝ) ^ 2 := by
        have hnat : 8 * S0 ≤ B ^ 2 := by
          have : 32 * (T + 1) ≤ B := by nlinarith [hpred_sz, hB_ge_pred]
          nlinarith
        exact_mod_cast hnat
      have hlog8 : Real.log (8 * (S0 : ℝ)) ≤ 2 * (B : ℝ) := by
        calc Real.log (8 * (S0 : ℝ)) ≤ Real.log ((B : ℝ) ^ 2) := Real.log_le_log (by positivity) h8S0_le
          _ = 2 * Real.log (B : ℝ) := by rw [Real.log_pow]; norm_num
          _ ≤ 2 * (B : ℝ) := by linarith [Real.log_le_self (Nat.cast_nonneg B)]
      have hpow_ge : Real.exp (-(8 * ((T : ℝ) + 1) * (B : ℝ) ^ 2)) ≤ ((1 : ℝ) / (8 * (S0 : ℝ))) ^ S0 := by
        have hpos8 : (0 : ℝ) < 8 * (S0 : ℝ) := by positivity
        rw [one_div, inv_pow, ← Real.rpow_natCast (8 * (S0 : ℝ)) S0, ← Real.rpow_neg (by positivity),
          Real.rpow_def_of_pos hpos8]
        apply Real.exp_le_exp.mpr
        have hS0_le_r : (S0 : ℝ) ≤ 4 * ((T : ℝ) + 1) * (B : ℝ) := by exact_mod_cast hS0_le
        have hlog_nn : 0 ≤ Real.log (8 * (S0 : ℝ)) := Real.log_nonneg (by linarith only [hS0_r])
        nlinarith only [hS0_le_r, hlog8, hlog_nn]
      have hdiv_ge : Real.exp ((L : ℝ) - (q : ℝ) - 2) ≤ ((n / (2 * q) : ℕ) : ℝ) := by
        have hnat : n ≤ 2 * q * (n / (2 * q)) + 2 * q := by
          have := Nat.div_add_mod n (2 * q)
          have := Nat.mod_lt n (show 0 < 2 * q by omega)
          omega
        have hr : (n : ℝ) ≤ 2 * (q : ℝ) * ((n / (2 * q) : ℕ) : ℝ) + 2 * (q : ℝ) := by
          exact_mod_cast hnat
        have h4q_le_n : 4 * (q : ℝ) ≤ (n : ℝ) := by
          have : 4 * q ≤ n := by nlinarith
          exact_mod_cast this
        have hn_le_4q : (n : ℝ) ≤ 4 * (q : ℝ) * ((n / (2 * q) : ℕ) : ℝ) := by linarith
        have h4q_alt : 4 * (q : ℝ) ≤ Real.exp ((q : ℝ) + 2) := by
          have h2 : (0 : ℝ) ≤ (q : ℝ) + 2 := by positivity
          have hsq := sq_div_two_le_exp h2
          have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
          nlinarith only [hsq, hq2]
        have hprod : Real.exp (L : ℝ) ≤ Real.exp ((q : ℝ) + 2) * ((n / (2 * q) : ℕ) : ℝ) := by
          calc Real.exp (L : ℝ) ≤ (n : ℝ) := hexp_le_n
            _ ≤ 4 * (q : ℝ) * ((n / (2 * q) : ℕ) : ℝ) := hn_le_4q
            _ ≤ Real.exp ((q : ℝ) + 2) * ((n / (2 * q) : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right h4q_alt (Nat.cast_nonneg _)
        rw [show (L : ℝ) - (q : ℝ) - 2 = (L : ℝ) - ((q : ℝ) + 2) by ring, Real.exp_sub,
          div_le_iff₀ (Real.exp_pos _)]
        linarith
      have hprod_ge : Real.exp 10 ≤ ((n / (2 * q) : ℕ) : ℝ) * ((1 : ℝ) / (8 * (S0 : ℝ))) ^ S0 := by
        have hexp_ge10 : (10 : ℝ) ≤ (L : ℝ) - (q : ℝ) - 2 - 8 * ((T : ℝ) + 1) * (B : ℝ) ^ 2 := by
          have hL_r : (L : ℝ) = 2000 * (q : ℝ) * ((T : ℝ) + 1) * (B : ℝ) ^ 2 := by
            dsimp only [L]; push_cast; ring
          have hq_r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
          have hT_r : (20 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT20
          have hB_r : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
          have hTB : (20 : ℝ) ≤ ((T : ℝ) + 1) * (B : ℝ) ^ 2 := by nlinarith only [hT_r, hB_r]
          rw [hL_r]; nlinarith only [hq_r, hTB]
        calc Real.exp 10
          _ ≤ Real.exp (((L : ℝ) - (q : ℝ) - 2) + -(8 * ((T : ℝ) + 1) * (B : ℝ) ^ 2)) :=
            Real.exp_le_exp.mpr (by linarith)
          _ = Real.exp ((L : ℝ) - (q : ℝ) - 2) * Real.exp (-(8 * ((T : ℝ) + 1) * (B : ℝ) ^ 2)) :=
            Real.exp_add _ _
          _ ≤ ((n / (2 * q) : ℕ) : ℝ) * ((1 : ℝ) / (8 * (S0 : ℝ))) ^ S0 :=
            mul_le_mul hdiv_ge hpow_ge (Real.exp_nonneg _) (Nat.cast_nonneg _)
      have h10_le : (10 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
      linarith
    refine hexp10.trans ?_
    have hexp10' : (12 : ℝ) ≤ Real.exp 10 := by linarith [sq_div_two_le_exp (x := 10) (by norm_num)]
    rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num) hexp10').trans (by norm_num)
  -- Bound 3: FailUniv ≤ 1/12
  have hFailUniv : (SimpleGraph.binomialRandom (Fin n) p).real FailUniv ≤ 1 / 12 := by
    by_cases hq2 : q = 2
    · subst hq2
      have hrel_eq : rel_p = relPredH1Two := by dsimp only [rel_p]; simp
      have hFU_eq : FailUniv = {G : SimpleGraph (Fin n) | ¬ UnivPairs (evalRel relPredH1Two G) M} := by
        dsimp only [FailUniv]; rw [hrel_eq]
      rw [hFU_eq]
      -- n^{1/2} ≥ exp(L / 2) = exp(2000 * M)
      have hsq_ge_exp : Real.exp (2000 * (M : ℝ)) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
        have hL2 : (L : ℝ) * ((1 : ℝ) / 2) = 2000 * (M : ℝ) := by rw [hL_eq]; push_cast; ring
        calc Real.exp (2000 * (M : ℝ))
          _ = Real.exp ((L : ℝ) * ((1 : ℝ) / 2)) := by rw [hL2]
          _ = (Real.exp (L : ℝ)) ^ ((1 : ℝ) / 2) := Real.exp_mul _ _
          _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (Real.exp_nonneg _) hexp_le_n (by norm_num)
      have hM_r : (100 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge_100
      have hM2_r : (10000 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith only [hM_r]
      have hM3_r : 100 * (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 3 := by nlinarith only [hM_r, hM2_r]
      have hsq_ge_cube : (2000 * (M : ℝ)) ^ 3 / 6 ≤ (n : ℝ) ^ ((1 : ℝ) / 2) :=
        (cube_div_six_le_exp (by positivity)).trans hsq_ge_exp
      have hsq_ge_M2 : 1000000000 * (M : ℝ) ^ 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
        have h1 : (2000 * (M : ℝ)) ^ 3 / 6 = (4000000000 / 3) * (M : ℝ) ^ 3 := by ring
        rw [h1] at hsq_ge_cube
        nlinarith only [hsq_ge_cube, hM3_r, hM2_r]
      have hsq_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _
      have hinv_le : (n : ℝ) ^ (-((1 : ℝ) / 2)) ≤ 6 / (2000 * (M : ℝ)) ^ 3 := by
        rw [Real.rpow_neg (Nat.cast_nonneg _), inv_le_comm₀ hsq_pos (by positivity)]
        simpa [one_div] using hsq_ge_cube
      have hVF_small : (2 * (M : ℝ)) * (n : ℝ) ^ (-((1 : ℝ) / 2)) ≤ 1 / 4 := by
        calc (2 * (M : ℝ)) * (n : ℝ) ^ (-((1 : ℝ) / 2))
          _ ≤ (2 * (M : ℝ)) * (6 / (2000 * (M : ℝ)) ^ 3) := mul_le_mul_of_nonneg_left hinv_le (by positivity)
          _ ≤ 1 / 4 := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith only [hM_r, hM2_r, hM3_r]
      have hmV_le : (mV2 n : ℝ) ≤ (1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / 2) :=
        Nat.floor_le (by positivity)
      have hmV_ge : (1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / 2) - 1 ≤ (mV2 n : ℝ) := by
        dsimp only [mV2]
        have := Nat.lt_floor_add_one ((1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / 2)); linarith only [this]
      have hsq_le_n : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) / 128 := by
        have h128 : (128 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by nlinarith only [hsq_ge_M2, hM2_r]
        have hprod : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) := by
          rw [← Real.rpow_add (by exact_mod_cast (by omega : 0 < n))]; norm_num
        nlinarith only [h128, hprod, hsq_pos]
      have hW1_big : (1 : ℝ) / 3 * (n : ℝ) ≤ ((W1set2 n).card : ℝ) - 2 * (M : ℝ) := by
        rw [card_W1set2_eq (by omega)]
        have hdiv : ((n - mV2 n : ℕ) : ℝ) - 1 ≤ 2 * (((n - mV2 n) / 2 : ℕ) : ℝ) := by
          have := Nat.div_add_mod (n - mV2 n) 2
          have := Nat.mod_lt (n - mV2 n) (by norm_num : 0 < 2)
          have hnat : n - mV2 n ≤ 2 * ((n - mV2 n) / 2) + 1 := by omega
          have hr : ((n - mV2 n : ℕ) : ℝ) ≤ 2 * (((n - mV2 n) / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
          linarith
        have hsub_r : ((n - mV2 n : ℕ) : ℝ) = (n : ℝ) - (mV2 n : ℝ) := by
          have hmle : mV2 n ≤ n := by exact_mod_cast (show (mV2 n : ℝ) ≤ (n : ℝ) by linarith)
          exact Nat.cast_sub hmle
        have h2M_le : 2 * (M : ℝ) ≤ (n : ℝ) / 100 := by
          have h1 : 2 * M ≤ L := by rw [hL_eq]; omega
          have h2 : (L : ℝ) ≤ (n : ℝ) / 100 := by
            have hsqL := sq_div_two_le_exp (x := (L : ℝ)) (Nat.cast_nonneg _)
            have hLr : (100000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
            nlinarith only [hsqL, hLr, hexp_le_n]
          have h1r : 2 * (M : ℝ) ≤ (L : ℝ) := by exact_mod_cast h1
          linarith
        rw [hsub_r] at hdiv; linarith
      have hW2_big : (1 : ℝ) / 4 * (n : ℝ) ≤ ((W2set2 n).card : ℝ) - (2 * (M : ℝ)) * (1 + 2 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by
        rw [card_W2set2_eq (by omega)]
        have hsub_eq : (n - mV2 n) - (n - mV2 n) / 2 ≥ (n - mV2 n) / 2 := by omega
        have hge1 : (((n - mV2 n) / 2 : ℕ) : ℝ) ≤ (((n - mV2 n) - (n - mV2 n) / 2 : ℕ) : ℝ) := by exact_mod_cast hsub_eq
        have hW1_r : (1 : ℝ) / 3 * (n : ℝ) + 2 * (M : ℝ) ≤ (((n - mV2 n) / 2 : ℕ) : ℝ) := by
          rw [← card_W1set2_eq (by omega)]; linarith
        have h4Msq : 4 * (M : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (1 : ℝ) / 12 * (n : ℝ) := by
          have hprod : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) := by
            rw [← Real.rpow_add (by exact_mod_cast (by omega : 0 < n))]; norm_num
          have h4M : 4 * (M : ℝ) ≤ (1 : ℝ) / 12 * (n : ℝ) ^ ((1 : ℝ) / 2) := by nlinarith only [hsq_ge_M2, hM_r, hM2_r]
          nlinarith only [h4M, hprod, hsq_pos]
        linarith
      have h_err_small :
          (2 * (20 * Real.log (n : ℝ) + 4) + (1 : ℝ) / 64 +
            (M : ℝ) * (4 * (20 * Real.log (n : ℝ) + 4) + 72)) *
            (n : ℝ) ^ (-((1 : ℝ) / 2)) ≤ 1 / 2 := by
        have hL_r : (L : ℝ) = 4000 * (M : ℝ) := by rw [hL_eq]; push_cast; ring
        have hlog_b : Real.log (n : ℝ) ≤ 4000 * (M : ℝ) + 1 := by linarith
        have hnum_le : 2 * (20 * Real.log (n : ℝ) + 4) + (1 : ℝ) / 64 +
            (M : ℝ) * (4 * (20 * Real.log (n : ℝ) + 4) + 72) ≤ 400000 * (M : ℝ) ^ 2 := by nlinarith only [hlog_b, hM_r]
        calc _ ≤ (400000 * (M : ℝ) ^ 2) * (6 / (2000 * (M : ℝ)) ^ 3) :=
              mul_le_mul hnum_le hinv_le (by positivity) (by positivity)
          _ ≤ 1 / 2 := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith only [hM_r, hM2_r, hM3_r]
      have hIso_big : (1 : ℝ) / 16 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤
          (mV2 n : ℝ) / 2 - (2 * (M : ℝ)) * (4 * Real.log (n : ℝ) + 5) := by
        have hL_r : (L : ℝ) = 4000 * (M : ℝ) := by rw [hL_eq]; push_cast; ring
        have hlog_b : Real.log (n : ℝ) ≤ 4000 * (M : ℝ) + 1 := by linarith only [hlog_n_le, hL_r]
        nlinarith only [hmV_ge, hsq_ge_M2, hM_r, hM2_r, hlog_b]
      have hprob := prob_univ_fail_two_le hn_ge_16384 hα hVF_small hW1_big hW2_big h_err_small hIso_big
      change (SimpleGraph.binomialRandom (Fin n) p).real _ ≤ _ at hprob
      refine hprob.trans ?_
      have ht1 : Real.exp (-(1 : ℝ) / 32 * (mV2 n : ℝ)) ≤ 1 / 100 := by
        rw [show -(1 : ℝ) / 32 * (mV2 n : ℝ) = -((1 : ℝ) / 32 * (mV2 n : ℝ)) by ring]
        exact exp_neg_le_one_div_hundred (by nlinarith only [hmV_ge, hsq_ge_M2, hM2_r])
      have ht2 : (n : ℝ) * Real.exp (-(1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / 2)) ≤ 1 / 100 := by
        have hn_le_e : (n : ℝ) ≤ Real.exp ((L : ℝ) + 1) := hn_le_exp1
        have hL_r : (L : ℝ) = 4000 * (M : ℝ) := by rw [hL_eq]; push_cast; ring
        calc (n : ℝ) * Real.exp (-(1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / 2))
          _ ≤ Real.exp ((L : ℝ) + 1) * Real.exp (-(1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_right hn_le_e (Real.exp_nonneg _)
          _ = Real.exp (-((1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / 2) - ((L : ℝ) + 1))) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ 1 / 100 := exp_neg_le_one_div_hundred (by nlinarith only [hsq_ge_M2, hL_r, hM_r, hM2_r])
      have ht3 : (n : ℝ) ^ (-3 : ℝ) ≤ 1 / 100 := by
        rw [Real.rpow_neg (Nat.cast_nonneg _), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hn100 : (100 : ℝ) ≤ (n : ℝ) ^ 3 := by
          have : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 100 ≤ n)
          nlinarith
        exact (inv_anti₀ (by norm_num) hn100).trans (by norm_num)
      have ht4 : (n : ℝ) ^ (-18 : ℝ) ≤ 1 / 100 := by
        rw [Real.rpow_neg (Nat.cast_nonneg _), show (18 : ℝ) = ((18 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hn1 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 100 ≤ n)
        have hn18 : (100 : ℝ) ≤ (n : ℝ) ^ 18 :=
          calc (100 : ℝ) ≤ (100 : ℝ) ^ 18 := by norm_num
            _ ≤ (n : ℝ) ^ 18 := pow_le_pow_left₀ (by norm_num) hn1 18
        exact (inv_anti₀ (by norm_num) hn18).trans (by norm_num)
      have ht5 : (n : ℝ) ^ 2 * Real.exp (-8 * (n : ℝ) ^ ((1 : ℝ) / 2)) ≤ 1 / 100 := by
        have hL_r : (L : ℝ) = 4000 * (M : ℝ) := by rw [hL_eq]; push_cast; ring
        have hn2 : (n : ℝ) ^ 2 ≤ Real.exp (2 * ((L : ℝ) + 1)) := by
          calc (n : ℝ) ^ 2 ≤ (Real.exp ((L : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hn_le_exp1 2
            _ = Real.exp (2 * ((L : ℝ) + 1)) := by rw [← Real.exp_nat_mul]; norm_num
        calc (n : ℝ) ^ 2 * Real.exp (-8 * (n : ℝ) ^ ((1 : ℝ) / 2))
          _ ≤ Real.exp (2 * ((L : ℝ) + 1)) * Real.exp (-8 * (n : ℝ) ^ ((1 : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_right hn2 (Real.exp_nonneg _)
          _ = Real.exp (-(8 * (n : ℝ) ^ ((1 : ℝ) / 2) - 2 * ((L : ℝ) + 1))) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ 1 / 100 := exp_neg_le_one_div_hundred (by nlinarith only [hsq_ge_M2, hL_r, hM_r, hM2_r])
      -- Term 7: union bound over (g, b)
      have hpre : ((n * n + 1 : ℕ) : ℝ) ^ M * (2 : ℝ) ^ M ≤ Real.exp (9000 * (M : ℝ) ^ 2) := by
        have hL_r : (L : ℝ) = 4000 * (M : ℝ) := by rw [hL_eq]; push_cast; ring
        have hnn1 : ((n * n + 1 : ℕ) : ℝ) * 2 ≤ Real.exp (9000 * (M : ℝ)) := by
          have h1 : ((n * n + 1 : ℕ) : ℝ) * 2 ≤ 4 * (n : ℝ) ^ 2 := by
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
            push_cast; nlinarith only [hn1]
          have h4 : (4 : ℝ) ≤ Real.exp 2 := four_le_exp_two
          have hn2 : (n : ℝ) ^ 2 ≤ Real.exp (2 * ((L : ℝ) + 1)) := by
            calc (n : ℝ) ^ 2 ≤ (Real.exp ((L : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hn_le_exp1 2
              _ = Real.exp (2 * ((L : ℝ) + 1)) := by rw [← Real.exp_nat_mul]; norm_num
          calc ((n * n + 1 : ℕ) : ℝ) * 2 ≤ 4 * (n : ℝ) ^ 2 := h1
            _ ≤ Real.exp 2 * Real.exp (2 * ((L : ℝ) + 1)) := mul_le_mul h4 hn2 (by positivity) (Real.exp_nonneg _)
            _ = Real.exp (2 + 2 * ((L : ℝ) + 1)) := (Real.exp_add _ _).symm
            _ ≤ Real.exp (9000 * (M : ℝ)) := Real.exp_le_exp.mpr (by linarith)
        calc ((n * n + 1 : ℕ) : ℝ) ^ M * (2 : ℝ) ^ M
          _ = (((n * n + 1 : ℕ) : ℝ) * 2) ^ M := (mul_pow _ _ _).symm
          _ ≤ (Real.exp (9000 * (M : ℝ))) ^ M := pow_le_pow_left₀ (by positivity) hnn1 M
          _ = Real.exp (9000 * (M : ℝ) ^ 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have hinner : (2 * (M : ℝ)) * Real.exp (-(1 : ℝ) / 100 * (n : ℝ) ^ ((1 : ℝ) / 2)) +
            (M : ℝ) * Real.exp (-(1 : ℝ) / 1000 * (n : ℝ) ^ ((1 : ℝ) / 2)) +
            (M : ℝ) * Real.exp (-(1 : ℝ) / 20000 * (n : ℝ) ^ ((1 : ℝ) / 2)) +
            Real.exp (-(1 : ℝ) / 16 * (n : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (-281 * (M : ℝ))) ≤
          Real.exp (-(9000 * (M : ℝ) ^ 2 + 10)) := by
        -- Each of the 4 sub-terms is ≤ (1/4) * exp(-(9000 M^2 + 10))
        have hbig1 : 9000 * (M : ℝ) ^ 2 + 20 + (M : ℝ) ≤ (1 : ℝ) / 20000 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
          nlinarith only [hsq_ge_M2, hM_r, hM2_r]
        have hbig2 : 9000 * (M : ℝ) ^ 2 + 20 ≤ (1 : ℝ) / 16 * (n : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (-281 * (M : ℝ)) := by
          have hmul : Real.exp (1719 * (M : ℝ)) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (-281 * (M : ℝ)) := by
            calc Real.exp (1719 * (M : ℝ))
              _ = Real.exp (2000 * (M : ℝ)) * Real.exp (-281 * (M : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
              _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (-281 * (M : ℝ)) :=
                  mul_le_mul_of_nonneg_right hsq_ge_exp (Real.exp_nonneg _)
          have hc := sq_div_two_le_exp (x := 1719 * (M : ℝ)) (by positivity)
          nlinarith only [hmul, hc, hM_r, hM2_r]
        have h4_le : (4 : ℝ) ≤ Real.exp 10 := by linarith only [sq_div_two_le_exp (x := 10) (by norm_num)]
        have h2M_le : 2 * (M : ℝ) ≤ Real.exp (M : ℝ) := by
          have hsq := sq_div_two_le_exp (x := (M : ℝ)) (by positivity)
          nlinarith only [hsq, hM_r]
        have hs1 : (2 * (M : ℝ)) * Real.exp (-(1 : ℝ) / 100 * (n : ℝ) ^ ((1 : ℝ) / 2)) ≤
            Real.exp (-(9000 * (M : ℝ) ^ 2 + 20)) := by
          calc (2 * (M : ℝ)) * Real.exp (-(1 : ℝ) / 100 * (n : ℝ) ^ ((1 : ℝ) / 2))
            _ ≤ Real.exp (M : ℝ) * Real.exp (-(1 : ℝ) / 100 * (n : ℝ) ^ ((1 : ℝ) / 2)) :=
                mul_le_mul_of_nonneg_right h2M_le (Real.exp_nonneg _)
            _ = Real.exp ((M : ℝ) - (1 : ℝ) / 100 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (-(9000 * (M : ℝ) ^ 2 + 20)) := Real.exp_le_exp.mpr (by linarith)
        have hs2 : (M : ℝ) * Real.exp (-(1 : ℝ) / 1000 * (n : ℝ) ^ ((1 : ℝ) / 2)) ≤
            Real.exp (-(9000 * (M : ℝ) ^ 2 + 20)) := by
          calc (M : ℝ) * Real.exp (-(1 : ℝ) / 1000 * (n : ℝ) ^ ((1 : ℝ) / 2))
            _ ≤ Real.exp (M : ℝ) * Real.exp (-(1 : ℝ) / 1000 * (n : ℝ) ^ ((1 : ℝ) / 2)) :=
                mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
            _ = Real.exp ((M : ℝ) - (1 : ℝ) / 1000 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (-(9000 * (M : ℝ) ^ 2 + 20)) := Real.exp_le_exp.mpr (by linarith)
        have hs3 : (M : ℝ) * Real.exp (-(1 : ℝ) / 20000 * (n : ℝ) ^ ((1 : ℝ) / 2)) ≤
            Real.exp (-(9000 * (M : ℝ) ^ 2 + 20)) := by
          calc (M : ℝ) * Real.exp (-(1 : ℝ) / 20000 * (n : ℝ) ^ ((1 : ℝ) / 2))
            _ ≤ Real.exp (M : ℝ) * Real.exp (-(1 : ℝ) / 20000 * (n : ℝ) ^ ((1 : ℝ) / 2)) :=
                mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
            _ = Real.exp ((M : ℝ) - (1 : ℝ) / 20000 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (-(9000 * (M : ℝ) ^ 2 + 20)) := Real.exp_le_exp.mpr (by linarith)
        have hs4 : Real.exp (-(1 : ℝ) / 16 * (n : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (-281 * (M : ℝ))) ≤
            Real.exp (-(9000 * (M : ℝ) ^ 2 + 20)) := Real.exp_le_exp.mpr (by linarith)
        have h4sum : 4 * Real.exp (-(9000 * (M : ℝ) ^ 2 + 20)) ≤ Real.exp (-(9000 * (M : ℝ) ^ 2 + 10)) := by
          calc 4 * Real.exp (-(9000 * (M : ℝ) ^ 2 + 20))
            _ ≤ Real.exp 10 * Real.exp (-(9000 * (M : ℝ) ^ 2 + 20)) :=
                mul_le_mul_of_nonneg_right h4_le (Real.exp_nonneg _)
            _ = Real.exp (-(9000 * (M : ℝ) ^ 2 + 10)) := by rw [← Real.exp_add]; congr 1; ring
        linarith
      have ht7 : ((n * n + 1 : ℕ) : ℝ) ^ M * (2 : ℝ) ^ M *
            ((2 * (M : ℝ)) * Real.exp (-(1 : ℝ) / 100 * (n : ℝ) ^ ((1 : ℝ) / 2)) +
             (M : ℝ) * Real.exp (-(1 : ℝ) / 1000 * (n : ℝ) ^ ((1 : ℝ) / 2)) +
             (M : ℝ) * Real.exp (-(1 : ℝ) / 20000 * (n : ℝ) ^ ((1 : ℝ) / 2)) +
             Real.exp (-(1 : ℝ) / 16 * (n : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (-281 * (M : ℝ)))) ≤ 1 / 100 := by
        calc _ ≤ Real.exp (9000 * (M : ℝ) ^ 2) * Real.exp (-(9000 * (M : ℝ) ^ 2 + 10)) :=
              mul_le_mul hpre hinner (by positivity) (Real.exp_nonneg _)
          _ = Real.exp (-10 : ℝ) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ 1 / 100 := exp_neg_le_one_div_hundred (by norm_num)
      linarith
    · -- Case q ≥ 3
      have hq3 : 3 ≤ q := by omega
      have hkr_eq : k_r = q - 3 := by simp [k_r, hq2]
      have hFU_eq : FailUniv = {G : SimpleGraph (Fin n) | ¬ UnivPairs (evalRel (relPredH1Ge3 q) G) M} := by
        have hcast : ∀ (k : ℕ) (h : k = q - 3) (G : SimpleGraph (Fin n)),
            UnivPairs (evalRel ((congrArg (fun m => DefPred (m + 3)) h).mpr (relPredH1Ge3 q)) G) M ↔
            UnivPairs (evalRel (relPredH1Ge3 q) G) M := by
          rintro k rfl G; rfl
        dsimp only [FailUniv, rel_p]
        simp only [hq2, ↓reduceDIte]
        ext G
        exact not_congr (hcast k_r hkr_eq G)
      rw [hFU_eq]
      have hq_r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
      have hM_r : (100 * (q : ℝ)) ≤ (M : ℝ) := by exact_mod_cast hM_ge
      have hL_r : (L : ℝ) = 2000 * (q : ℝ) * (M : ℝ) := by rw [hL_eq]; push_cast; ring
      -- n^{1/q} ≥ exp(L / q) = exp(2000 * M)
      have hnq_ge_exp : Real.exp (2000 * (M : ℝ)) ≤ (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) := by
        have hLq : (L : ℝ) * ((1 : ℝ) / (q : ℝ)) = 2000 * (M : ℝ) := by
          rw [hL_r]; field_simp
        calc Real.exp (2000 * (M : ℝ))
          _ = Real.exp ((L : ℝ) * ((1 : ℝ) / (q : ℝ))) := by rw [hLq]
          _ = (Real.exp (L : ℝ)) ^ ((1 : ℝ) / (q : ℝ)) := Real.exp_mul _ _
          _ ≤ (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) := Real.rpow_le_rpow (Real.exp_nonneg _) hexp_le_n (by positivity)
      have hM_ge100_r : (100 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge_100
      have hM2_r : (10000 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith only [hM_ge100_r]
      have hM3_r : 100 * (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 3 := by nlinarith only [hM_ge100_r, hM2_r]
      have hnq_ge_cube : (2000 * (M : ℝ)) ^ 3 / 6 ≤ (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) :=
        (cube_div_six_le_exp (by positivity)).trans hnq_ge_exp
      have hnq_ge_M2 : 100000000 * (M : ℝ) ^ 2 ≤ (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) := by
        have h1 : (2000 * (M : ℝ)) ^ 3 / 6 = (4000000000 / 3) * (M : ℝ) ^ 3 := by ring
        rw [h1] at hnq_ge_cube
        nlinarith only [hnq_ge_cube, hM3_r, hM2_r]
      have hnq_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) :=
        Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _
      have hinvq_le : (n : ℝ) ^ (-((1 : ℝ) / (q : ℝ))) ≤ 6 / (2000 * (M : ℝ)) ^ 3 := by
        rw [Real.rpow_neg (Nat.cast_nonneg _), inv_le_comm₀ hnq_pos (by positivity)]
        simpa [one_div] using hnq_ge_cube
      have hsq_ge_exp : Real.exp (1000 * (q : ℝ) * (M : ℝ)) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
        have hL2 : (L : ℝ) * ((1 : ℝ) / 2) = 1000 * (q : ℝ) * (M : ℝ) := by rw [hL_r]; ring
        calc Real.exp (1000 * (q : ℝ) * (M : ℝ))
          _ = Real.exp ((L : ℝ) * ((1 : ℝ) / 2)) := by rw [hL2]
          _ = (Real.exp (L : ℝ)) ^ ((1 : ℝ) / 2) := Real.exp_mul _ _
          _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (Real.exp_nonneg _) hexp_le_n (by norm_num)
      have hp_half : (n : ℝ) ^ (-((1 : ℝ) / (q : ℝ))) ≤ 1 / 2 := by
        refine hinvq_le.trans ?_
        rw [div_le_iff₀ (by positivity)]; nlinarith only [hM_ge100_r, hM2_r, hM3_r]
      have hVF_small : ((q - 3 + 2 * M : ℕ) : ℝ) * (n : ℝ) ^ (-((1 : ℝ) / (q : ℝ))) ≤ 1 / 4 := by
        have h1 : ((q - 3 + 2 * M : ℕ) : ℝ) ≤ 3 * (M : ℝ) := by
          have : q - 3 + 2 * M ≤ 3 * M := by omega
          exact_mod_cast this
        calc ((q - 3 + 2 * M : ℕ) : ℝ) * (n : ℝ) ^ (-((1 : ℝ) / (q : ℝ)))
          _ ≤ (3 * (M : ℝ)) * (6 / (2000 * (M : ℝ)) ^ 3) := mul_le_mul h1 hinvq_le (by positivity) (by positivity)
          _ ≤ 1 / 4 := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith only [hM_ge100_r, hM2_r, hM3_r]
      have hW_big : (3 : ℝ) / 4 * (n : ℝ) ≤ (n : ℝ) - (n : ℝ) ^ ((1 : ℝ) / 2) - ((q - 3 + 2 * M : ℕ) : ℝ) := by
        have hsq_le : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) / 100 := by
          have h100 : (100 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
            have hc := sq_div_two_le_exp (x := 1000 * (q : ℝ) * (M : ℝ)) (by positivity)
            have hqM : (1000 : ℝ) ≤ 1000 * (q : ℝ) * (M : ℝ) := by nlinarith only [hq_r, hM_ge100_r]
            nlinarith only [hc, hsq_ge_exp, hqM]
          have hprod : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) := by
            rw [← Real.rpow_add (by exact_mod_cast (by omega : 0 < n))]; norm_num
          nlinarith only [h100, hprod]
        have h3M_le : ((q - 3 + 2 * M : ℕ) : ℝ) ≤ (n : ℝ) / 100 := by
          have h1 : q - 3 + 2 * M ≤ L := by rw [hL_eq]; nlinarith
          have h2 : (L : ℝ) ≤ (n : ℝ) / 100 := by
            have hsqL := sq_div_two_le_exp (x := (L : ℝ)) (Nat.cast_nonneg _)
            have hLr : (100000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
            nlinarith only [hsqL, hLr, hexp_le_n]
          have h1r : ((q - 3 + 2 * M : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast h1
          linarith only [h1r, h2]
        linarith only [hsq_le, h3M_le]
      have hVclean_big : (1 : ℝ) / 2 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤
          (n : ℝ) ^ ((1 : ℝ) / 2) - 1 - ((q - 3 + 2 * M : ℕ) : ℝ) -
          (M : ℝ) * (2 * (q : ℝ) * Real.log (n : ℝ) + ((q - 3 + 2 * M : ℕ) : ℝ)) *
            (4 * (n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / (q : ℝ)) + 4 * Real.log (n : ℝ)) := by
        have hsub_pow : (n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / (q : ℝ)) =
            (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (-((1 : ℝ) / (q : ℝ))) := by
          rw [sub_eq_add_neg, Real.rpow_add (by exact_mod_cast (by omega : 0 < n))]
        have hfac1 : (M : ℝ) * (2 * (q : ℝ) * Real.log (n : ℝ) + ((q - 3 + 2 * M : ℕ) : ℝ)) ≤
            4100 * (q : ℝ) ^ 2 * (M : ℝ) ^ 2 := by
          have h1 : ((q - 3 + 2 * M : ℕ) : ℝ) ≤ 3 * (M : ℝ) := by exact_mod_cast (show q - 3 + 2 * M ≤ 3 * M by omega)
          have hlog : Real.log (n : ℝ) ≤ 2000 * (q : ℝ) * (M : ℝ) + 1 := by linarith only [hlog_n_le, hL_r]
          have h2qlog : 2 * (q : ℝ) * Real.log (n : ℝ) ≤ 4010 * (q : ℝ) ^ 2 * (M : ℝ) := by
            nlinarith only [hlog, hq_r, hM_ge100_r]
          have hq2_ge : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq_r]
          have h3M_le : 3 * (M : ℝ) ≤ 90 * (q : ℝ) ^ 2 * (M : ℝ) := by nlinarith only [hq2_ge, hM_ge100_r]
          nlinarith only [h1, h2qlog, h3M_le, hM_ge100_r]
        have hprod1 : (M : ℝ) * (2 * (q : ℝ) * Real.log (n : ℝ) + ((q - 3 + 2 * M : ℕ) : ℝ)) *
            (4 * (n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / (q : ℝ))) ≤ (1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [hsub_pow]
          have hcoeff : (M : ℝ) * (2 * (q : ℝ) * Real.log (n : ℝ) + ((q - 3 + 2 * M : ℕ) : ℝ)) * 4 *
              (n : ℝ) ^ (-((1 : ℝ) / (q : ℝ))) ≤ 1 / 4 := by
            calc _ ≤ (4100 * (q : ℝ) ^ 2 * (M : ℝ) ^ 2 * 4) * (6 / (2000 * (M : ℝ)) ^ 3) :=
                  mul_le_mul (by linarith only [hfac1]) hinvq_le (by positivity) (by positivity)
              _ ≤ 1 / 4 := by
                rw [mul_div_assoc', div_le_iff₀ (by positivity)]
                have hq2_nat : 100 * q ^ 2 ≤ M := by
                  have h1 : (2005 * q ^ 2 + 100) * (T + 1) ≤ B := hpred_up.trans hB_ge_pred
                  rw [hM_eq]; nlinarith
                have hq2 : 100 * (q : ℝ) ^ 2 ≤ (M : ℝ) := by exact_mod_cast hq2_nat
                have hq2M2 : (q : ℝ) ^ 2 * (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 3 / 100 := by
                  nlinarith only [hq2, hM2_r]
                nlinarith only [hq2M2, hM3_r]
          have hsq_nn : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by positivity
          calc _ = ((M : ℝ) * (2 * (q : ℝ) * Real.log (n : ℝ) + ((q - 3 + 2 * M : ℕ) : ℝ)) * 4 *
                (n : ℝ) ^ (-((1 : ℝ) / (q : ℝ)))) * (n : ℝ) ^ ((1 : ℝ) / 2) := by ring
            _ ≤ (1 / 4) * (n : ℝ) ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_right hcoeff hsq_nn
        have hprod2 : 1 + ((q - 3 + 2 * M : ℕ) : ℝ) +
            (M : ℝ) * (2 * (q : ℝ) * Real.log (n : ℝ) + ((q - 3 + 2 * M : ℕ) : ℝ)) * (4 * Real.log (n : ℝ)) ≤
            (1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
          have h1 : ((q - 3 + 2 * M : ℕ) : ℝ) ≤ 3 * (M : ℝ) := by exact_mod_cast (show q - 3 + 2 * M ≤ 3 * M by omega)
          have hsq_c := cube_div_six_le_exp (x := 1000 * (q : ℝ) * (M : ℝ)) (by positivity)
          have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
          have h4log : 4 * Real.log (n : ℝ) ≤ 8100 * (q : ℝ) * (M : ℝ) := by nlinarith only [hlog_n_le, hL_r, hq_r, hM_ge100_r]
          have hmul2 : (M : ℝ) * (2 * (q : ℝ) * Real.log (n : ℝ) + ((q - 3 + 2 * M : ℕ) : ℝ)) * (4 * Real.log (n : ℝ)) ≤
              (4100 * (q : ℝ) ^ 2 * (M : ℝ) ^ 2) * (8100 * (q : ℝ) * (M : ℝ)) :=
            mul_le_mul hfac1 h4log (by positivity) (by positivity)
          have hqM_r : (300 : ℝ) ≤ (q : ℝ) * (M : ℝ) := by nlinarith only [hq_r, hM_ge100_r]
          have h3M_le_qM : 3 * (M : ℝ) ≤ (q : ℝ) * (M : ℝ) := by nlinarith only [hq_r, hM_ge100_r]
          have hqM3 : (1000 * (q : ℝ) * (M : ℝ)) ^ 3 / 6 = (500000000 / 3) * ((q : ℝ) * (M : ℝ)) ^ 3 := by ring
          have hmul3 : (4100 * (q : ℝ) ^ 2 * (M : ℝ) ^ 2) * (8100 * (q : ℝ) * (M : ℝ)) = 33210000 * ((q : ℝ) * (M : ℝ)) ^ 3 := by ring
          rw [hqM3] at hsq_c; rw [hmul3] at hmul2
          have hqM_le3 : (q : ℝ) * (M : ℝ) ≤ ((q : ℝ) * (M : ℝ)) ^ 3 := by
            have h2 : (1 : ℝ) ≤ ((q : ℝ) * (M : ℝ)) ^ 2 := by nlinarith only [hqM_r]
            nlinarith only [h2, hqM_r]
          linarith only [h1, h3M_le_qM, hsq_c, hsq_ge_exp, hmul2, hqM_r, hqM_le3]
        linarith only [hprod1, hprod2]
      have hprob := prob_univ_fail_ge3_le hq3 (by omega) hα hp_half hVF_small hW_big hVclean_big
      change (SimpleGraph.binomialRandom (Fin n) p).real _ ≤ _ at hprob
      refine hprob.trans ?_
      have ht1 : (n : ℝ)⁻¹ ≤ 1 / 100 := by
        have hn100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 100 ≤ n)
        exact (inv_anti₀ (by norm_num) hn100).trans (by norm_num)
      have ht2 : Real.exp 2 * (n : ℝ) ^ (-((q + 1 : ℕ) : ℝ)) ≤ 1 / 100 := by
        have he2 : Real.exp 2 ≤ 10 := by
          have h1 := Real.exp_one_lt_d9
          have h0 := Real.exp_pos 1
          have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          rw [hsq]; nlinarith only [h1, h0]
        have hpow : (n : ℝ) ^ (-((q + 1 : ℕ) : ℝ)) ≤ 1 / 1000 := by
          rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast]
          have hn1000 : (1000 : ℝ) ≤ (n : ℝ) ^ (q + 1) := by
            have hn1000' : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1000 ≤ n)
            calc (1000 : ℝ) ≤ (n : ℝ) ^ 1 := by simpa using hn1000'
              _ ≤ (n : ℝ) ^ (q + 1) := pow_le_pow_right₀ (by linarith only [hn1000']) (by omega)
          exact (inv_anti₀ (by norm_num) hn1000).trans (by norm_num)
        nlinarith only [he2, hpow, Real.rpow_nonneg (Nat.cast_nonneg n) (-((q + 1 : ℕ) : ℝ))]
      have ht3 : (n : ℝ) ^ (q - 1) * Real.exp (-(1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) ≤ 1 / 100 := by
        have hnq1 : (n : ℝ) ^ (q - 1) ≤ Real.exp (((q - 1 : ℕ) : ℝ) * ((L : ℝ) + 1)) := by
          calc (n : ℝ) ^ (q - 1) ≤ (Real.exp ((L : ℝ) + 1)) ^ (q - 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hn_le_exp1 _
            _ = Real.exp (((q - 1 : ℕ) : ℝ) * ((L : ℝ) + 1)) := by rw [← Real.exp_nat_mul]
        calc (n : ℝ) ^ (q - 1) * Real.exp (-(1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)))
          _ ≤ Real.exp (((q - 1 : ℕ) : ℝ) * ((L : ℝ) + 1)) * Real.exp (-(1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) :=
              mul_le_mul_of_nonneg_right hnq1 (Real.exp_nonneg _)
          _ = Real.exp (-((1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) - ((q - 1 : ℕ) : ℝ) * ((L : ℝ) + 1))) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ 1 / 100 := by
              apply exp_neg_le_one_div_hundred
              have hq1_le : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 1
              have hq2_le_M : (q : ℝ) ^ 2 ≤ (M : ℝ) := by
                have hnat : q ^ 2 ≤ M := by
                  have h1 : (2005 * q ^ 2 + 100) * (T + 1) ≤ B := hpred_up.trans hB_ge_pred
                  rw [hM_eq]; nlinarith
                exact_mod_cast hnat
              have hq2M : (q : ℝ) ^ 2 * (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith only [hq2_le_M, hM_ge100_r]
              nlinarith only [hnq_ge_M2, hq1_le, hL_r, hq_r, hM_r, hM2_r, hq2M]
      have ht4 : (n : ℝ) ^ (q - 3) * ((n * n + 1 : ℕ) : ℝ) ^ M * (2 : ℝ) ^ M *
            ((M : ℝ) * Real.exp (-(1 : ℝ) / 20 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) +
             Real.exp (-(1 : ℝ) / 2 * (n : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (-7 * (M : ℝ)))) ≤ 1 / 100 := by
        have hpre : (n : ℝ) ^ (q - 3) * ((n * n + 1 : ℕ) : ℝ) ^ M * (2 : ℝ) ^ M ≤
            Real.exp (5000 * (q : ℝ) * (M : ℝ) ^ 2) := by
          have hnq3 : (n : ℝ) ^ (q - 3) ≤ Real.exp ((q : ℝ) * ((L : ℝ) + 1)) := by
            have hq3_le : ((q - 3 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 3
            calc (n : ℝ) ^ (q - 3) ≤ (Real.exp ((L : ℝ) + 1)) ^ (q - 3) := pow_le_pow_left₀ (Nat.cast_nonneg _) hn_le_exp1 _
              _ = Real.exp (((q - 3 : ℕ) : ℝ) * ((L : ℝ) + 1)) := by rw [← Real.exp_nat_mul]
              _ ≤ Real.exp ((q : ℝ) * ((L : ℝ) + 1)) := Real.exp_le_exp.mpr (by nlinarith only [hq3_le, hL_r, hq_r, hM_r])
          have hnn1 : ((n * n + 1 : ℕ) : ℝ) * 2 ≤ Real.exp (2 * (L : ℝ) + 4) := by
            have h1 : ((n * n + 1 : ℕ) : ℝ) * 2 ≤ 4 * (n : ℝ) ^ 2 := by
              have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
              push_cast; nlinarith only [hn1]
            have h4 : (4 : ℝ) ≤ Real.exp 2 := four_le_exp_two
            have hn2 : (n : ℝ) ^ 2 ≤ Real.exp (2 * ((L : ℝ) + 1)) := by
              calc (n : ℝ) ^ 2 ≤ (Real.exp ((L : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hn_le_exp1 2
                _ = Real.exp (2 * ((L : ℝ) + 1)) := by rw [← Real.exp_nat_mul]; norm_num
            calc ((n * n + 1 : ℕ) : ℝ) * 2 ≤ 4 * (n : ℝ) ^ 2 := h1
              _ ≤ Real.exp 2 * Real.exp (2 * ((L : ℝ) + 1)) := mul_le_mul h4 hn2 (by positivity) (Real.exp_nonneg _)
              _ = Real.exp (2 * (L : ℝ) + 4) := by rw [← Real.exp_add]; congr 1; ring
          have hpow : ((n * n + 1 : ℕ) : ℝ) ^ M * (2 : ℝ) ^ M ≤ Real.exp ((M : ℝ) * (2 * (L : ℝ) + 4)) := by
            calc ((n * n + 1 : ℕ) : ℝ) ^ M * (2 : ℝ) ^ M
              _ = (((n * n + 1 : ℕ) : ℝ) * 2) ^ M := (mul_pow _ _ _).symm
              _ ≤ (Real.exp (2 * (L : ℝ) + 4)) ^ M := pow_le_pow_left₀ (by positivity) hnn1 M
              _ = Real.exp ((M : ℝ) * (2 * (L : ℝ) + 4)) := by rw [← Real.exp_nat_mul]
          calc (n : ℝ) ^ (q - 3) * ((n * n + 1 : ℕ) : ℝ) ^ M * (2 : ℝ) ^ M
            _ = (n : ℝ) ^ (q - 3) * (((n * n + 1 : ℕ) : ℝ) ^ M * (2 : ℝ) ^ M) := by ring
            _ ≤ Real.exp ((q : ℝ) * ((L : ℝ) + 1)) * Real.exp ((M : ℝ) * (2 * (L : ℝ) + 4)) :=
                mul_le_mul hnq3 hpow (by positivity) (Real.exp_nonneg _)
            _ = Real.exp ((q : ℝ) * ((L : ℝ) + 1) + (M : ℝ) * (2 * (L : ℝ) + 4)) := (Real.exp_add _ _).symm
            _ ≤ Real.exp (5000 * (q : ℝ) * (M : ℝ) ^ 2) := Real.exp_le_exp.mpr (by nlinarith only [hL_r, hq_r, hM_r])
        have hinner : (M : ℝ) * Real.exp (-(1 : ℝ) / 20 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) +
            Real.exp (-(1 : ℝ) / 2 * (n : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (-7 * (M : ℝ))) ≤
            Real.exp (-(5000 * (q : ℝ) * (M : ℝ) ^ 2 + 10)) := by
          have hM_le : (M : ℝ) ≤ Real.exp (M : ℝ) := by linarith only [Real.add_one_le_exp (M : ℝ)]
          have hs1 : (M : ℝ) * Real.exp (-(1 : ℝ) / 20 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) ≤
              Real.exp (-(5000 * (q : ℝ) * (M : ℝ) ^ 2 + 20)) := by
            calc (M : ℝ) * Real.exp (-(1 : ℝ) / 20 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)))
              _ ≤ Real.exp (M : ℝ) * Real.exp (-(1 : ℝ) / 20 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) :=
                  mul_le_mul_of_nonneg_right hM_le (Real.exp_nonneg _)
              _ = Real.exp ((M : ℝ) - (1 : ℝ) / 20 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) := by rw [← Real.exp_add]; congr 1; ring
              _ ≤ Real.exp (-(5000 * (q : ℝ) * (M : ℝ) ^ 2 + 20)) := Real.exp_le_exp.mpr (by
                have hqM2 : (q : ℝ) * (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 3 / 100 := by nlinarith only [hM_r, hM2_r]
                have h1 : (2000 * (M : ℝ)) ^ 3 / 6 = (4000000000 / 3) * (M : ℝ) ^ 3 := by ring
                rw [h1] at hnq_ge_cube
                nlinarith only [hnq_ge_cube, hqM2, hM_ge100_r, hM2_r, hM3_r])
          have hs2 : Real.exp (-(1 : ℝ) / 2 * (n : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (-7 * (M : ℝ))) ≤
              Real.exp (-(5000 * (q : ℝ) * (M : ℝ) ^ 2 + 20)) := by
            apply Real.exp_le_exp.mpr
            have hmul : Real.exp (2000 * (M : ℝ)) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (-7 * (M : ℝ)) := by
              calc Real.exp (2000 * (M : ℝ))
                _ ≤ Real.exp ((1000 * (q : ℝ) - 7) * (M : ℝ)) := Real.exp_le_exp.mpr (by nlinarith only [hq_r, hM_ge100_r])
                _ = Real.exp (1000 * (q : ℝ) * (M : ℝ)) * Real.exp (-7 * (M : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
                _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (-7 * (M : ℝ)) :=
                    mul_le_mul_of_nonneg_right hsq_ge_exp (Real.exp_nonneg _)
            have hc := cube_div_six_le_exp (x := 2000 * (M : ℝ)) (by positivity)
            have hqM2 : (q : ℝ) * (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 3 / 100 := by nlinarith only [hM_r, hM2_r]
            have h1 : (2000 * (M : ℝ)) ^ 3 / 6 = (4000000000 / 3) * (M : ℝ) ^ 3 := by ring
            rw [h1] at hc
            nlinarith only [hmul, hc, hqM2, hM_ge100_r, hM2_r, hM3_r]
          have h2_le : (2 : ℝ) ≤ Real.exp 10 := by linarith only [sq_div_two_le_exp (x := 10) (by norm_num)]
          have h2sum : 2 * Real.exp (-(5000 * (q : ℝ) * (M : ℝ) ^ 2 + 20)) ≤
              Real.exp (-(5000 * (q : ℝ) * (M : ℝ) ^ 2 + 10)) := by
            calc 2 * Real.exp (-(5000 * (q : ℝ) * (M : ℝ) ^ 2 + 20))
              _ ≤ Real.exp 10 * Real.exp (-(5000 * (q : ℝ) * (M : ℝ) ^ 2 + 20)) :=
                  mul_le_mul_of_nonneg_right h2_le (Real.exp_nonneg _)
              _ = Real.exp (-(5000 * (q : ℝ) * (M : ℝ) ^ 2 + 10)) := by rw [← Real.exp_add]; congr 1; ring
          linarith only [hs1, hs2, h2sum]
        calc _ ≤ Real.exp (5000 * (q : ℝ) * (M : ℝ) ^ 2) * Real.exp (-(5000 * (q : ℝ) * (M : ℝ) ^ 2 + 10)) :=
              mul_le_mul hpre hinner (by positivity) (Real.exp_nonneg _)
          _ = Real.exp (-10 : ℝ) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ 1 / 100 := exp_neg_le_one_div_hundred (by norm_num)
      linarith only [ht1, ht2, ht3, ht4]
  linarith only [hu1, hu2, hFailUpper, hFailSize, hFailUniv]

/-! ### Main Theorem: `H1_holds : Counter.H1` -/

theorem H1_holds : Counter.H1 := by
  intro q hq hα
  let k_r : ℕ := if q = 2 then 0 else q - 3
  let rel_p : DefPred (k_r + 3) :=
    if h : q = 2 then
      by subst h; exact relPredH1Two
    else
      by
        have hk : k_r = q - 3 := by simp [k_r, h]
        rw [hk]; exact relPredH1Ge3 q
  let valid_φ := (validPred (k_r := k_r) (k_x := q) (nbhdPredH1 q) rel_p).toFormula
  let dom_φ := (domPred (k_r := k_r) (k_x := q) (nbhdPredH1 q) rel_p).toFormula
  let lt_φ := (ltPred (k_r := k_r) (k_x := q) (nbhdPredH1 q) rel_p).toFormula
  let mem_φ := (memPred (k_r := k_r) (k_x := q) rel_p).toFormula
  refine ⟨kParam k_r q, valid_φ, dom_φ, lt_φ, mem_φ, ?_, ?_⟩
  · -- Frequently in [10, 40] mod 100: take T = 100 * m + 25
    rw [Filter.frequently_atTop]
    obtain ⟨T0, hT0⟩ := h1_good_prob_ge_three_fourths q hq hα
    intro N
    set T := 100 * (max N T0) + 25
    have hT_ge : T0 ≤ T := by omega
    obtain ⟨hKmax_lt, hN_big, hT_le_n, hprob⟩ := hT0 T hT_ge
    set B := tower T
    set L := 2000 * q * (T + 1) * B ^ 2
    set n := Nat.ceil (Real.exp (L : ℝ))
    refine ⟨n, by omega, hprob.trans (measure_mono ?_)⟩
    intro G ⟨hUpper, hSize, hUniv⟩
    obtain ⟨⟨a, D, hok, hmem, hcard⟩, _⟩ :=
      logic_tower_main (nbhdPredH1 q) rel_p G hUpper hKmax_lt hSize hN_big hUniv
    exact ⟨a, D, hok, hmem, by omega, by omega⟩
  · -- Frequently outside [10, 40] mod 100: take T = 100 * m + 75
    rw [Filter.frequently_atTop]
    obtain ⟨T0, hT0⟩ := h1_good_prob_ge_three_fourths q hq hα
    intro N
    set T := 100 * (max N T0) + 75
    have hT_ge : T0 ≤ T := by omega
    obtain ⟨hKmax_lt, hN_big, hT_le_n, hprob⟩ := hT0 T hT_ge
    set B := tower T
    set L := 2000 * q * (T + 1) * B ^ 2
    set n := Nat.ceil (Real.exp (L : ℝ))
    refine ⟨n, by omega, hprob.trans (measure_mono ?_)⟩
    intro G ⟨hUpper, hSize, hUniv⟩
    obtain ⟨_, hall⟩ :=
      logic_tower_main (nbhdPredH1 q) rel_p G hUpper hKmax_lt hSize hN_big hUniv
    intro a D hok
    have hcard := hall a D hok
    omega

end ShelahSpencerZeroOneLaw.H1Assemble
