# Shelah–Spencer Non-Convergence Law for Rational Exponents

## 1. Overview & Original Problem
For sparse Erdős–Rényi random graphs $G(n, n^{-\alpha})$ with $0 < \alpha < 1$, Saharon Shelah and Joel Spencer (1988) proved a sharp dichotomy for first-order graph properties: when $\alpha \in (0, 1)$ is irrational, $G(n, n^{-\alpha})$ satisfies a first-order zero–one law, whereas when $\alpha \in (0, 1)$ is rational, the first-order zero–one law fails in a strong way—there exists a first-order sentence $\varphi$ in the language of graphs whose probability $\mathbb{P}[G(n, n^{-\alpha}) \models \varphi]$ does not converge as $n \to \infty$.

This repository provides a complete, unconditional Lean 4 formalization of the rational non-convergence theorem (`ShelahSpencerZeroOneLaw.zeroOne_rational`), covering both unit-fraction exponents $\alpha = 1/q$ ($q \ge 2$) and general coprime rational exponents $\alpha = p/q$ ($2 \le p < q$).

## 2. Formalized Statement(s)
Target declaration adapted verbatim from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/384a0d0e79b08027ae992a3feda8fa75c794806a/FormalConjectures/Paper/ShelahSpencerZeroOneLaw.lean) (commit `384a0d0e79b08027ae992a3feda8fa75c794806a`):

| Declaration | Upstream Alignment Status | Scope | Conditionality |
| :--- | :--- | :--- | :--- |
| `ShelahSpencerZeroOneLaw.zeroOne_rational` | `EXACT` (0-diff `pp.all` match) | Full proof (`0` `sorry` in `Solution`) | Unconditional |

```lean
theorem zeroOne_rational
    (α : ℝ) (hα : 0 < α ∧ α < 1) (hrat : ¬Irrational α) :
    ∃ φ : Language.graph.Sentence,
    ∀ b : ENNReal,
    ¬ Tendsto (fun n =>
      sparseRandomGraph n α hα.1
        {G | @Language.Sentence.Realize Language.graph (Fin n) G.structure φ}) atTop (𝓝 b)
```

- **Note on `Challenge.lean`**: `Challenge.lean` intentionally retains the `sorry` placeholder for comparator statement verification. `Solution.lean` and all modules under `Solution/` contain zero `sorry`, zero `admit`, zero `native_decide`, and depend only on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## 3. Mathematical Sources & Existing Formalizations
- **Original Proof**: Saharon Shelah and Joel Spencer, *Zero-one laws for sparse random graphs*, Journal of the American Mathematical Society, Vol. 1, No. 1 (1988), pp. 97–115, Theorem 2. DOI: `10.1090/S0894-0347-1988-0924703-8`.
- **Upstream Statement**: `google-deepmind/formal-conjectures`, `FormalConjectures/Paper/ShelahSpencerZeroOneLaw.lean` (commit `384a0d0e79b08027ae992a3feda8fa75c794806a`).
- **Adapted Partial Reduction (Apache-2.0)**: `Solution/Counter.lean` ports and attributes the first-order mod-100 counter reduction (`H1 ∧ H2 → zeroOne_rational`) from [`lefttosolve2/open-math-agents`](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/ShelahSpencerZeroOneLaw.zeroOne_rational.R1.lean) (`reductions/ShelahSpencerZeroOneLaw.zeroOne_rational.R1.lean`, Apache-2.0 License).
- **Existing Complete Formalizations**: No complete Lean formalization of `ShelahSpencerZeroOneLaw.zeroOne_rational` was found at commit `384a0d0e79b08027ae992a3feda8fa75c794806a` across `google-deepmind/formal-conjectures`, `lefttosolve2/open-math-agents/proofs`, or public GitHub repositories.

## 4. Proof Strategy & Architecture
The proof follows Shelah and Spencer's arithmetization-via-tower-oscillation method, organized into four layers across 23,273 lines of Lean 4 (`Solution.lean` + 18 submodules in `Solution/`):

1. **Mod-100 Counter Reduction (`Solution/Counter.lean`, `Solution/ProbBounds.lean`, `Solution/LogicTower.lean`)**:
   Reduces `zeroOne_rational` to two sparse random graph definability hypotheses: `H1` (unit fractions $1/q$, $q \ge 2$) and `H2` (coprime rationals $p/q$, $2 \le p < q$). Using a definable power-set tower (`LogicTower.lean`), any graph satisfying three high-probability properties—an upper bound on definable neighborhood sizes (`UPPER`), existence of a sufficiently large definable neighborhood (`SIZE`), and first-order universality for definable membership (`UNIV`)—admits a definable linearly ordered domain $D_a$ whose cardinality is pinned to the tower height $T$ (oscillating between $[10, 40] \bmod 100$ and $[60, 90] \bmod 100$ along two subsequences $n_T \approx e^{C L_T}$).
2. **Cylinder & Concentration Toolkit (`Solution/StarUnive.lean`, `Solution/H1.lean`)**:
   Establishes exact edge-cylinder product formulas for `SimpleGraph.binomialRandom (Fin n) pr`, pairwise disjoint edge-family independence, exponential tail bounds, and union bounds over `Finset`.
3. **Unit-Fraction Case `H1` ($\alpha = 1/q$, $q \ge 2$)**:
   - `Solution/H1Main.lean`: Upper and lower size bounds for $q$-star neighborhoods.
   - `Solution/H1UnivGe3.lean`: First-order universality (`UNIV`) for $q \ge 3$ using the relation $R_q(r; x, y) \equiv \exists w, w \sim x \land w \sim y \land \bigwedge_{i=1}^{q-2} w \sim r_i$.
   - `Solution/H1UnivTwo.lean`: Dedicated $q = 2$ universality analysis via balanced 2-step extensions.
   - `Solution/H1Assemble.lean`: Combines `UPPER`, `SIZE`, and `UNIV` along $T = 100m + 25$ and $T = 100m + 75$ to prove `H1_holds : Counter.H1`.
4. **General Coprime Rational Case `H2` ($\alpha = p/q$, $2 \le p < q$)**:
   - `Solution/H2Balanced.lean`: Balanced multi-root extension neighborhood predicate `nbhdPredH2` with $3(q-p)$ roots.
   - `Solution/H2Upper.lean` & `Solution/H2Size.lean`: Upper-tail (`prob_upper_fail_h2_le`) and lower-size (`prob_size_fail_h2_le`) concentration bounds.
   - `Solution/H2UnivSpec.lean`, `Solution/H2UnivGlobal.lean`, `Solution/H2UnivPriv.lean`, `Solution/H2Univ.lean`: Balanced double-root relation `relPredH2`, global degree/layer concentration (`GoodMaxDeg`, `GoodIsoV`, `GoodDegV`, `GoodAllLayers`), private-neighborhood concentration (`GoodPrivT`), and conditional universality (`prob_univ_fail_h2_le`).
   - `Solution/H2Assemble.lean`: Assembles `UPPER`, `SIZE`, and `UNIV` with tower-calibrated parameters to prove `H2_holds : Counter.H2`.
5. **Final Assembly (`Solution.lean`)**:
   Wires `Counter.zeroOne_rational_of_H1_H2 H1Assemble.H1_holds H2Assemble.H2_holds`.

## 5. Repository Structure
| File | Lines | Role |
| :--- | ---: | :--- |
| `Challenge.lean` | 44 | Upstream target statement (`sorry` placeholder for comparator) |
| `Solution.lean` | 39 | Top-level proof of `ShelahSpencerZeroOneLaw.zeroOne_rational` |
| `Solution/Defs.lean` | 34 | Shared definitions `sparseProbability` and `sparseRandomGraph` |
| `Solution/ProbBounds.lean` | 116 | Discrete measurability, `ENNReal` non-convergence, coprime decomposition |
| `Solution/Counter.lean` | 1,658 | First-order mod-100 counter reduction `H1 ∧ H2 → zeroOne_rational` (Apache-2.0 adapted from `R1.lean`) |
| `Solution/StarUnive.lean` | 53 | Exponential tail and `Finset` union bounds |
| `Solution/H1.lean` | 752 | Exact binomial random graph cylinder & independent edge-family formulas |
| `Solution/LogicTower.lean` | 2,217 | Definable power-set tower & `logic_tower_main` |
| `Solution/H1Main.lean` | 651 | `H1` (`1/q`) neighborhood `UPPER` and `SIZE` bounds |
| `Solution/H1UnivGe3.lean` | 1,668 | `H1` universality (`UNIV`) for `q ≥ 3` |
| `Solution/H1UnivTwo.lean` | 3,648 | `H1` universality (`UNIV`) for `q = 2` |
| `Solution/H1Assemble.lean` | 879 | Full proof of `H1_holds : Counter.H1` |
| `Solution/H2Balanced.lean` | 737 | `H2` (`p/q`) balanced extension neighborhood predicate `nbhdPredH2` |
| `Solution/H2Upper.lean` | 1,104 | `H2` neighborhood `UPPER` failure bound |
| `Solution/H2Size.lean` | 2,026 | `H2` neighborhood `SIZE` failure bound |
| `Solution/H2UnivSpec.lean` | 2,075 | `H2` definable relation `relPredH2` and cut/layer specifications |
| `Solution/H2UnivGlobal.lean` | 1,540 | `H2` global degree, isolation, and layer concentration bounds |
| `Solution/H2UnivPriv.lean` | 2,184 | `H2` private-neighborhood concentration (`GoodPrivT`) |
| `Solution/H2Univ.lean` | 859 | `H2` conditional universality and `prob_univ_fail_h2_le` |
| `Solution/H2Assemble.lean` | 1,033 | Full proof of `H2_holds : Counter.H2` |
| `comparator.json` | 14 | Comparator configuration (`permitted_axioms`: standard 3 axioms) |
| `formalization.yaml` | — | Palomar v0.4 metadata |

## 6. Verification & Axiom Audit
- **Build**: `lake build Challenge Solution` completes with 0 errors and 0 warnings in `Solution` (only the intentional `sorry` warning in `Challenge.lean`).
- **Standalone compilation**: Both `Challenge.lean` and `Solution.lean` compile cleanly via standalone `lake env lean -o`.
- **Axioms**: `#print axioms ShelahSpencerZeroOneLaw.zeroOne_rational` reports only `[propext, Classical.choice, Quot.sound]`.
- **Statement alignment**: Two-way `pp.all` comparison confirms 0-diff identity between upstream `FormalConjectures/Paper/ShelahSpencerZeroOneLaw.lean` (commit `384a0d0e79b08027ae992a3feda8fa75c794806a`), `Challenge.lean`, and `Solution.lean`.

## 7. Reproduction
- **Lean toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib revision**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

```bash
lake build Challenge Solution
```

## 8. Limitations & Notes
- This repository formalizes the rational non-convergence half (`ShelahSpencerZeroOneLaw.zeroOne_rational`) of Shelah–Spencer (1988). The complementary irrational zero–one law (`ShelahSpencerZeroOneLaw.zeroOne_irrational`) is a separate declaration not included here.
- No independent human peer review of the formal proof is claimed beyond mechanical verification in Lean 4.36.0.

## 9. Attribution & AI Disclosure
- **Author & Maintainer**: 洪浩淼 (Hong Haomiao) (`dumbjack`)
- **AI Disclosure**: Hong Haomiao directed the project, established the research selection criteria, coordinated the AI-assisted workflow, and maintains the repository. Gemini Neon generated and refined the Lean formalization and assisted with verification under human direction.
- **Third-Party Attribution**: `Solution/Counter.lean` adapts the Apache-2.0 licensed partial reduction `reductions/ShelahSpencerZeroOneLaw.zeroOne_rational.R1.lean` from `lefttosolve2/open-math-agents`.

## 10. Citation
If you reference this formalization, please cite both the original theorem of Shelah and Spencer (1988) and this repository:
- S. Shelah and J. Spencer, *Zero-one laws for sparse random graphs*, J. Amer. Math. Soc. 1 (1988), no. 1, 97–115.
- H. Hong, *Shelah–Spencer Non-Convergence Law for Rational Exponents (Lean 4)*, `https://github.com/dumbjack/shelah-spencer-zero-one-rational-lean`.

## 11. License
Apache-2.0 (see `LICENSE`).
