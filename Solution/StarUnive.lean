module

public import Mathlib

/-!
# Disjoint-Neighborhood Star Realization Bounds for `SimpleGraph.binomialRandom`

Helper lemmas giving exact lower bounds on the probability that a random vertex `v`
realizes a prescribed subset pattern `S ⊆ A` via pairwise-disjoint private neighborhoods
`N'(x) ⊆ W`, conditioned on the edges inside `A ∪ W`.
-/

@[expose] public section

open MeasureTheory Finset unitInterval

namespace ShelahSpencerZeroOneLaw.StarUnive

/-- Elementary exponential upper bound: for `0 ≤ x`, `(1 - x) ≤ exp (-x)`. -/
lemma one_sub_le_exp_neg (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  linarith [Real.add_one_le_exp (-x)]

/-- For `0 ≤ x ≤ 1` and `m : ℕ`, `(1 - x) ^ m ≤ Real.exp (-(m : ℝ) * x)`. -/
lemma one_sub_pow_le_exp_neg_mul {x : ℝ} (hx1 : x ≤ 1) (m : ℕ) :
    (1 - x) ^ m ≤ Real.exp (-(m : ℝ) * x) := by
  have h0 : 0 ≤ 1 - x := by linarith
  calc (1 - x) ^ m
    _ ≤ (Real.exp (-x)) ^ m := pow_le_pow_left₀ h0 (one_sub_le_exp_neg x) m
    _ = Real.exp ((m : ℝ) * (-x)) := by rw [← Real.exp_nat_mul]
    _ = Real.exp (-(m : ℝ) * x) := by ring_nf

/-- For `n ≥ 1`, `s ≥ 1`, and `c > 0`, if `m : ℕ` satisfies `c * n ≤ m`, then
`(1 - x)^m ≤ exp (-c * n * x)`. -/
lemma one_sub_pow_le_exp_of_ge {x c : ℝ} {n m : ℕ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hm : c * (n : ℝ) ≤ (m : ℝ)) :
    (1 - x) ^ m ≤ Real.exp (-(c * (n : ℝ) * x)) := by
  have h1 := one_sub_pow_le_exp_neg_mul hx1 m
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  have := mul_le_mul_of_nonneg_right hm hx0
  linarith

/-- Union-bound helper for `ENNReal`: if every bad event `B i` (`i ∈ s`) has measure `≤ ε`,
then `μ (⋃ i ∈ s, B i) ≤ s.card * ε`. -/
lemma measure_biUnion_finset_le_card_mul {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (B : ι → Set α) (ε : ENNReal)
    (hB : ∀ i ∈ s, μ (B i) ≤ ε) :
    μ (⋃ i ∈ s, B i) ≤ (s.card : ENNReal) * ε := by
  calc μ (⋃ i ∈ s, B i)
    _ ≤ ∑ i ∈ s, μ (B i) := measure_biUnion_finset_le s B
    _ ≤ ∑ _i ∈ s, ε := Finset.sum_le_sum hB
    _ = (s.card : ENNReal) * ε := by simp

end ShelahSpencerZeroOneLaw.StarUnive
