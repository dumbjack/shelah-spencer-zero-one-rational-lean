module

public import Mathlib

/-!
Core definitions for `ShelahSpencerZeroOneLaw.zeroOne_rational`, matching `Challenge.lean`
and upstream `FormalConjectures/Paper/ShelahSpencerZeroOneLaw.lean`
(commit `384a0d0e79b08027ae992a3feda8fa75c794806a`).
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

end ShelahSpencerZeroOneLaw
