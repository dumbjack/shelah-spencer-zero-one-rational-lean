module

public import Mathlib

/-!
Upstream: https://github.com/google-deepmind/formal-conjectures/blob/384a0d0e79b08027ae992a3feda8fa75c794806a/FormalConjectures/Paper/ShelahSpencerZeroOneLaw.lean
-/

@[expose] public section

open FirstOrder Filter MeasureTheory Topology

namespace ShelahSpencerZeroOneLaw

/-- The edge probability $n^{-\alpha}$ as an element of the unit interval.

At $n = 0$, this uses Mathlib's convention $0^{-\alpha} = 0$. This choice does not affect an
asymptotic statement as $n \to \infty$. -/
noncomputable def sparseProbability (n : ℕ) (α : ℝ) (hα : 0 < α) : unitInterval :=
  ⟨(n : ℝ) ^ (-α), Real.rpow_nonneg (Nat.cast_nonneg n) (-α), by
    cases n with
    | zero => simpa using Real.zero_rpow_le_one (-α)
    | succ n =>
        exact Real.rpow_le_one_of_one_le_of_nonpos
          (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)) (by simp [hα.le])⟩

/-- The probability law $G(n, n^{-\alpha})$ on simple graphs with vertex set `Fin n`. -/
noncomputable def sparseRandomGraph (n : ℕ) (α : ℝ) (hα : 0 < α) :
    Measure (SimpleGraph (Fin n)) :=
  SimpleGraph.binomialRandom (Fin n) (sparseProbability n α hα)

/-- If $0 < \alpha < 1$ is rational, then there is a first-order sentence $\varphi$ in the
language of graphs whose probability in $G(n, n^{-\alpha})$ does not converge as
$n \to \infty$. -/
theorem zeroOne_rational
    (α : ℝ) (hα : 0 < α ∧ α < 1) (hrat : ¬Irrational α) :
    ∃ φ : Language.graph.Sentence,
    ∀ b : ENNReal,
    ¬ Tendsto (fun n =>
      sparseRandomGraph n α hα.1
        {G | @Language.Sentence.Realize Language.graph (Fin n) G.structure φ}) atTop (𝓝 b) := by
  sorry

end ShelahSpencerZeroOneLaw
