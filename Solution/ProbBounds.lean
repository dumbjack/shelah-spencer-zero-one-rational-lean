module

public import Mathlib

/-!
# Basic Probabilistic Helpers for `SimpleGraph.binomialRandom`

Reusable exact and asymptotic bounds for the Erdős–Rényi / binomial random graph
`SimpleGraph.binomialRandom (Fin n) p` (finite discrete measure space).
-/

@[expose] public section

open MeasureTheory Filter Topology Finset unitInterval

namespace ShelahSpencerZeroOneLaw.Prob

/-- Every subset of `SimpleGraph (Fin n)` is measurable. -/
lemma measurableSet_of_fin (n : ℕ) (S : Set (SimpleGraph (Fin n))) : MeasurableSet S := by
  have hsingle : ∀ G : SimpleGraph (Fin n), MeasurableSet ({G} : Set (SimpleGraph (Fin n))) := by
    intro G
    have heq : ({G} : Set (SimpleGraph (Fin n))) =
        ⋂ u : Fin n, ⋂ v : Fin n, {H : SimpleGraph (Fin n) | H.Adj u v ↔ G.Adj u v} := by
      ext H
      simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · rintro rfl u v; rfl
      · intro h; ext u v; exact h u v
    rw [heq]
    refine MeasurableSet.iInter fun u => MeasurableSet.iInter fun v => ?_
    have hm : Measurable (fun H : SimpleGraph (Fin n) => H.Adj u v) :=
      (measurable_pi_apply v).comp ((measurable_pi_apply u).comp SimpleGraph.measurable_adj)
    exact hm (MeasurableSet.of_discrete (s := {P : Prop | P ↔ G.Adj u v}))
  have : MeasurableSingletonClass (SimpleGraph (Fin n)) := ⟨hsingle⟩
  exact Set.toFinite S |>.measurableSet

/-- Non-convergence criterion: if two disjoint events each have probability at least `3/4`
along infinite subsequences of `n`, then the probability of the first event does not converge
in `ENNReal`. -/
lemma not_tendsto_of_frequently_ge_three_fourths
    {P : ℕ → ENNReal}
    (hHigh : Filter.Frequently (fun n => (3 : ENNReal) / 4 ≤ P n) atTop)
    (hLow : Filter.Frequently (fun n => P n ≤ (1 : ENNReal) / 4) atTop) :
    ∀ b : ENNReal, ¬ Tendsto P atTop (𝓝 b) := by
  intro b hb
  have hlt : (1 : ENNReal) / 4 < (3 : ENNReal) / 4 := by
    rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]
    rw [div_eq_mul_inv, mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
    norm_num
  have hge : (3 : ENNReal) / 4 ≤ b := by
    by_contra h
    push Not at h
    have hev : ∀ᶠ n in atTop, P n < (3 : ENNReal) / 4 :=
      hb.eventually (Iio_mem_nhds h)
    exact (hHigh.and_eventually hev).exists.elim fun n ⟨h1, h2⟩ => not_lt_of_ge h1 h2
  have hle : b ≤ (1 : ENNReal) / 4 := by
    by_contra h
    push Not at h
    have hev : ∀ᶠ n in atTop, (1 : ENNReal) / 4 < P n :=
      hb.eventually (Ioi_mem_nhds h)
    exact (hLow.and_eventually hev).exists.elim fun n ⟨h1, h2⟩ => not_lt_of_ge h1 h2
  exact not_lt_of_ge (hge.trans hle) hlt

/-- Complement bound on a probability measure on `SimpleGraph (Fin n)`. -/
lemma measure_le_one_fourth_of_disjoint_ge_three_fourths
    (n : ℕ) (p : unitInterval) {A B : Set (SimpleGraph (Fin n))}
    (hdisj : Disjoint A B)
    (hB : (3 : ENNReal) / 4 ≤ SimpleGraph.binomialRandom (Fin n) p B) :
    SimpleGraph.binomialRandom (Fin n) p A ≤ (1 : ENNReal) / 4 := by
  have hprob := (inferInstance : IsProbabilityMeasure (SimpleGraph.binomialRandom (Fin n) p))
  have hadd :
      SimpleGraph.binomialRandom (Fin n) p (A ∪ B) =
        SimpleGraph.binomialRandom (Fin n) p A + SimpleGraph.binomialRandom (Fin n) p B :=
    measure_union hdisj (measurableSet_of_fin n B)
  have hle1 : SimpleGraph.binomialRandom (Fin n) p (A ∪ B) ≤ 1 := by
    calc SimpleGraph.binomialRandom (Fin n) p (A ∪ B)
      _ ≤ SimpleGraph.binomialRandom (Fin n) p Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  rw [hadd] at hle1
  have hsum : SimpleGraph.binomialRandom (Fin n) p A + (3 : ENNReal) / 4 ≤ 1 := by
    calc SimpleGraph.binomialRandom (Fin n) p A + (3 : ENNReal) / 4
      _ ≤ SimpleGraph.binomialRandom (Fin n) p A + SimpleGraph.binomialRandom (Fin n) p B :=
          add_le_add_right hB _
      _ ≤ 1 := hle1
  have h1 : (1 : ENNReal) = (1 : ENNReal) / 4 + (3 : ENNReal) / 4 := by
    rw [← ENNReal.add_div]
    norm_num
    exact (ENNReal.div_self (by norm_num) (by norm_num)).symm
  rw [h1] at hsum
  exact (ENNReal.add_le_add_iff_right (ENNReal.div_ne_top (by norm_num) (by norm_num))).mp hsum

/-- Every rational real number `α` with `0 < α < 1` has a coprime representation `p / q`
with `1 ≤ p < q` and `Nat.Coprime p q`. -/
lemma rat_coprime_repr {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (hrat : ¬ Irrational α) :
    ∃ p q : ℕ, 1 ≤ p ∧ p < q ∧ Nat.Coprime p q ∧ α = (p : ℝ) / (q : ℝ) := by
  rw [Irrational, not_not] at hrat
  rcases hrat with ⟨r, rfl⟩
  have hr0 : (0 : ℚ) < r := by exact_mod_cast h0
  have hr1 : r < (1 : ℚ) := by exact_mod_cast h1
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr0
  have hden_pos : 0 < r.den := r.den_pos
  have hnum_lt : r.num < (r.den : ℤ) := by
    have := (div_lt_one (by exact_mod_cast hden_pos : (0 : ℚ) < r.den)).mp (by
      rwa [Rat.num_div_den])
    exact_mod_cast this
  refine ⟨r.num.toNat, r.den, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · have hnat : r.num.toNat = r.num.natAbs := by omega
    rw [hnat]
    exact r.reduced
  · have hnum_cast : (r.num.toNat : ℝ) = (r.num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (le_of_lt hnum_pos)
    rw [hnum_cast, Rat.cast_def]

end ShelahSpencerZeroOneLaw.Prob
