module

public import Mathlib
public import Solution.Defs
public import Solution.Counter
public import Solution.H1Assemble
public import Solution.H2Assemble

/-!
# Shelah–Spencer Zero-One Law Failure for Rational Exponents

Complete Lean 4 formalization of `ShelahSpencerZeroOneLaw.zeroOne_rational`:
for every rational $\alpha \in (0, 1)$, there exists a first-order sentence $\varphi$ in the
language of graphs whose probability in $G(n, n^{-\alpha})$ does not converge as $n \to \infty$
(Shelah and Spencer, *Zero-one laws for sparse random graphs*, J. Amer. Math. Soc. 1 (1988),
97–115, Theorem 2).

Upstream: https://github.com/google-deepmind/formal-conjectures/blob/384a0d0e79b08027ae992a3feda8fa75c794806a/FormalConjectures/Paper/ShelahSpencerZeroOneLaw.lean
-/

@[expose] public section

open FirstOrder Filter MeasureTheory Topology

namespace ShelahSpencerZeroOneLaw

/-- If $0 < \alpha < 1$ is rational, then there is a first-order sentence $\varphi$ in the
language of graphs whose probability in $G(n, n^{-\alpha})$ does not converge as
$n \to \infty$. -/
theorem zeroOne_rational
    (α : ℝ) (hα : 0 < α ∧ α < 1) (hrat : ¬Irrational α) :
    ∃ φ : Language.graph.Sentence,
    ∀ b : ENNReal,
    ¬ Tendsto (fun n =>
      sparseRandomGraph n α hα.1
        {G | @Language.Sentence.Realize Language.graph (Fin n) G.structure φ}) atTop (𝓝 b) :=
  Counter.zeroOne_rational_of_H1_H2 H1Assemble.H1_holds H2Assemble.H2_holds α hα hrat

end ShelahSpencerZeroOneLaw
