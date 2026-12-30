module

public import Mathlib
public import Solution.ProbBounds
public import Solution.Counter
public import Solution.LogicTower
public import Solution.H1

/-!
# Proof of `Counter.H1` (Unit-Fraction Rational Exponents `α = 1 / q`, `q ≥ 2`)

Combines the exact edge-cylinder probability / Chernoff / conditioning engine in
`Solution.H1` with the first-order power-set tower engine in `Solution.LogicTower`
to prove `Counter.H1`.
-/

@[expose] public section

open FirstOrder Filter MeasureTheory Finset unitInterval
open scoped Classical

namespace ShelahSpencerZeroOneLaw.H1Main

open ShelahSpencerZeroOneLaw.H1
open ShelahSpencerZeroOneLaw.LogicTower

/-! ## Part 1: Common-Neighborhood Formula `nbhdPredH1` and `UPPER` / `SIZE` Bounds -/

/-- First-order definable common neighborhood of an injective `q`-tuple `X : Fin q → Fin n`:
`evalNbhd (nbhdPredH1 q) G X z ↔ (∀ i j, i ≠ j → X i ≠ X j) ∧ (∀ i, G.Adj (X i) z)`. -/
def nbhdPredH1 (q : ℕ) : DefPred (q + 1) :=
  let injPart : DefPred (q + 1) :=
    DefPred.finAnd (m := q) fun i =>
      DefPred.finAnd (m := q) fun j =>
        if i = j then DefPred.top
        else (DefPred.eq i.castSucc j.castSucc).not
  let adjPart : DefPred (q + 1) :=
    DefPred.finAnd (m := q) fun i =>
      DefPred.adj i.castSucc (Fin.last q)
  (injPart.and adjPart).ofEquiv
    (fun _ G xs =>
      (∀ i j : Fin q, i ≠ j → xs i.castSucc ≠ xs j.castSucc) ∧
      (∀ i : Fin q, G.Adj (xs i.castSucc) (xs (Fin.last q))))
    (by
      intro n G xs
      dsimp only [injPart, adjPart, DefPred.and, DefPred.finAnd, DefPred.top, DefPred.not,
        DefPred.eq, DefPred.adj]
      refine and_congr ?_ Iff.rfl
      constructor
      · intro h i j hij
        have := h i j
        simpa [hij] using this
      · intro h i j
        by_cases hij : i = j
        · simp [hij]
        · simpa [hij] using h i j hij)

lemma evalNbhd_nbhdPredH1 {q n : ℕ} (G : SimpleGraph (Fin n)) (X : Fin q → Fin n) (z : Fin n) :
    evalNbhd (nbhdPredH1 q) G X z ↔
      Function.Injective X ∧ ∀ i : Fin q, G.Adj (X i) z := by
  simp only [evalNbhd, nbhdPredH1, DefPred.ofEquiv_pred, Fin.snoc_castSucc, Fin.snoc_last]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h i j hij
    by_contra hne
    exact h i j hne hij
  · intro h i j hne heq
    exact hne (h heq)

/-- The star edge set connecting a `q`-tuple `X` to a vertex `z`. -/
def starEdges {q n : ℕ} (X : Fin q → Fin n) (z : Fin n) : Finset (Sym2 (Fin n)) :=
  Finset.univ.image (fun i : Fin q => s(X i, z))

lemma starEdges_subset_allEdges {q n : ℕ} (X : Fin q → Fin n) (z : Fin n)
    (hz : ∀ i : Fin q, X i ≠ z) :
    starEdges X z ⊆ allEdges n := by
  intro e he
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
  rw [mem_allEdges, Sym2.mk_isDiag_iff]
  exact hz i

lemma card_starEdges {q n : ℕ} (X : Fin q → Fin n) (hX : Function.Injective X) (z : Fin n)
    (hz : ∀ i : Fin q, X i ≠ z) :
    (starEdges X z).card = q := by
  rw [starEdges, Finset.card_image_of_injective]
  · simp
  · intro i j heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hX h1
    · exact absurd h1 (hz i)

lemma pairwiseDisjoint_starEdges {q n : ℕ} (X : Fin q → Fin n) :
    ({z : Fin n | ∀ i : Fin q, X i ≠ z} : Set (Fin n)).PairwiseDisjoint (starEdges X) := by
  intro z1 hz1 z2 hz2 hne
  change Disjoint (starEdges X z1) (starEdges X z2)
  rw [Finset.disjoint_left]
  intro e he1 he2
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he1
  obtain ⟨j, _, heq⟩ := Finset.mem_image.mp he2
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact hne h2.symm
  · exact hz1 j h1

lemma starEdges_subset_edgeFinset_iff {q n : ℕ} (G : SimpleGraph (Fin n))
    (X : Fin q → Fin n) (z : Fin n) :
    starEdges X z ⊆ edgeFinset n G ∩ starEdges X z ↔ ∀ i : Fin q, G.Adj (X i) z := by
  constructor
  · intro h i
    have hmem : s(X i, z) ∈ edgeFinset n G :=
      (Finset.mem_inter.mp (h (Finset.mem_image_of_mem _ (Finset.mem_univ i)))).1
    exact mem_edgeFinset.mp hmem
  · intro h e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_inter.mpr ⟨mem_edgeFinset.mpr (h i),
      Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩

lemma sparseProbability_pow_q {q n : ℕ} (hq : 1 ≤ q)
    (hα : (0 : ℝ) < (1 : ℝ) / (q : ℝ)) :
    ((ShelahSpencerZeroOneLaw.sparseProbability n ((1 : ℝ) / (q : ℝ)) hα : ℝ)) ^ q =
      (n : ℝ)⁻¹ := by
  change ((n : ℝ) ^ (-((1 : ℝ) / (q : ℝ)))) ^ q = (n : ℝ)⁻¹
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]
  have hexp : -((1 : ℝ) / (q : ℝ)) * (q : ℝ) = -1 := by field_simp [hq0]
  rw [hexp, Real.rpow_neg_one]

/-- Probability that a fixed injective `q`-tuple `X` has more than `K` common neighbors
under `G(n, n^{-1/q})`: at most `exp (-K * log K + K)`. -/
lemma prob_nbhd_gt_le {q n K : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) (hK : 2 ≤ K)
    (hα : (0 : ℝ) < (1 : ℝ) / (q : ℝ)) (X : Fin q → Fin n) (hX : Function.Injective X) :
    (ShelahSpencerZeroOneLaw.sparseRandomGraph n ((1 : ℝ) / (q : ℝ)) hα).real
      {G : SimpleGraph (Fin n) |
        K < (Finset.univ.filter (fun z => evalNbhd (nbhdPredH1 q) G X z)).card} ≤
      Real.exp (-(K : ℝ) * Real.log (K : ℝ) + (K : ℝ)) := by
  classical
  set p := ShelahSpencerZeroOneLaw.sparseProbability n ((1 : ℝ) / (q : ℝ)) hα
  set S : Finset (Fin n) := Finset.univ.filter (fun z => ∀ i : Fin q, X i ≠ z)
  have hsub : {G : SimpleGraph (Fin n) |
      K < (Finset.univ.filter (fun z => evalNbhd (nbhdPredH1 q) G X z)).card} ⊆
      {G : SimpleGraph (Fin n) |
        (K : ℝ) ≤ ((S.filter (fun z => starEdges X z ⊆ edgeFinset n G ∩ starEdges X z)).card : ℝ)} := by
    intro G hG
    have hfilt : Finset.univ.filter (fun z => evalNbhd (nbhdPredH1 q) G X z) =
        S.filter (fun z => starEdges X z ⊆ edgeFinset n G ∩ starEdges X z) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, evalNbhd_nbhdPredH1, S]
      constructor
      · rintro ⟨_, hadj⟩
        have hz : ∀ i, X i ≠ z := fun i heq => G.loopless.irrefl z (heq ▸ hadj i)
        exact ⟨hz, (starEdges_subset_edgeFinset_iff G X z).mpr hadj⟩
      · rintro ⟨_, hsub⟩
        exact ⟨hX, (starEdges_subset_edgeFinset_iff G X z).mp hsub⟩
    change (K : ℝ) ≤ ((S.filter (fun z => starEdges X z ⊆ edgeFinset n G ∩ starEdges X z)).card : ℝ)
    rw [← hfilt]
    exact_mod_cast le_of_lt hG
  have hU : ∀ z ∈ S, starEdges X z ⊆ allEdges n := fun z hz =>
    starEdges_subset_allEdges X z (Finset.mem_filter.mp hz).2
  have hdisj : (S : Set (Fin n)).PairwiseDisjoint (starEdges X) := by
    intro z1 hz1 z2 hz2 hne
    exact pairwiseDisjoint_starEdges X (Finset.mem_filter.mp hz1).2 (Finset.mem_filter.mp hz2).2 hne
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have ht : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K))
  have hchern := binomialRandom_real_chernoff_upper n p S (starEdges X) hU hdisj
    (fun z W => starEdges X z ⊆ W) (Real.log (K : ℝ)) (K : ℝ) ht
  have hμ : ∑ z ∈ S, (SimpleGraph.binomialRandom (Fin n) p).real
      {G : SimpleGraph (Fin n) | starEdges X z ⊆ edgeFinset n G ∩ starEdges X z} ≤ 1 := by
    have hterm : ∀ z ∈ S, (SimpleGraph.binomialRandom (Fin n) p).real
        {G : SimpleGraph (Fin n) | starEdges X z ⊆ edgeFinset n G ∩ starEdges X z} = (n : ℝ)⁻¹ := by
      intro z hz
      have hsub_eq : {G : SimpleGraph (Fin n) | starEdges X z ⊆ edgeFinset n G ∩ starEdges X z} =
          {G : SimpleGraph (Fin n) | starEdges X z ⊆ edgeFinset n G} := by
        ext G; simp [Finset.subset_inter_iff]
      rw [hsub_eq, binomialRandom_real_all_edges n p (starEdges X z) (hU z hz),
        card_starEdges X hX z (Finset.mem_filter.mp hz).2, sparseProbability_pow_q hq hα]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hScard : (S.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_univ S).trans (by simp)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    calc (S.card : ℝ) * (n : ℝ)⁻¹ ≤ (n : ℝ) * (n : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hScard (inv_nonneg.mpr hn_pos.le)
      _ = 1 := mul_inv_cancel₀ hn_pos.ne'
  have hmono : (SimpleGraph.binomialRandom (Fin n) p).real
      {G : SimpleGraph (Fin n) |
        K < (Finset.univ.filter (fun z => evalNbhd (nbhdPredH1 q) G X z)).card} ≤
      (SimpleGraph.binomialRandom (Fin n) p).real
      {G : SimpleGraph (Fin n) |
        (K : ℝ) ≤ ((S.filter (fun z => starEdges X z ⊆ edgeFinset n G ∩ starEdges X z)).card : ℝ)} := by
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  refine hmono.trans (hchern.trans ?_)
  refine Real.exp_le_exp.mpr ?_
  rw [Real.exp_log hKpos]
  have hK1 : (0 : ℝ) ≤ (K : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
    linarith
  nlinarith

/-- Union bound for `UPPER`: probability that some `X : Fin q → Fin n` has `|N_X| > K`. -/
lemma prob_upper_fail_le {q n K : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) (hK : 2 ≤ K)
    (hα : (0 : ℝ) < (1 : ℝ) / (q : ℝ)) :
    (ShelahSpencerZeroOneLaw.sparseRandomGraph n ((1 : ℝ) / (q : ℝ)) hα).real
      {G : SimpleGraph (Fin n) |
        ¬ ∀ X : Fin q → Fin n,
          (Finset.univ.filter (fun z => evalNbhd (nbhdPredH1 q) G X z)).card ≤ K} ≤
      (n : ℝ) ^ q * Real.exp (-(K : ℝ) * Real.log (K : ℝ) + (K : ℝ)) := by
  classical
  set p := ShelahSpencerZeroOneLaw.sparseProbability n ((1 : ℝ) / (q : ℝ)) hα
  change (SimpleGraph.binomialRandom (Fin n) p).real _ ≤ _
  have hset : {G : SimpleGraph (Fin n) |
      ¬ ∀ X : Fin q → Fin n,
        (Finset.univ.filter (fun z => evalNbhd (nbhdPredH1 q) G X z)).card ≤ K} ⊆
      ⋃ X ∈ (Finset.univ : Finset (Fin q → Fin n)),
        {G : SimpleGraph (Fin n) |
          K < (Finset.univ.filter (fun z => evalNbhd (nbhdPredH1 q) G X z)).card} := by
    intro G hG
    simp only [Set.mem_ofPred_eq, not_forall, not_le] at hG
    obtain ⟨X, hX⟩ := hG
    exact Set.mem_biUnion (Finset.mem_univ X) hX
  have hle : (SimpleGraph.binomialRandom (Fin n) p).real {G : SimpleGraph (Fin n) |
      ¬ ∀ X : Fin q → Fin n,
        (Finset.univ.filter (fun z => evalNbhd (nbhdPredH1 q) G X z)).card ≤ K} ≤
      ∑ X ∈ (Finset.univ : Finset (Fin q → Fin n)),
        (SimpleGraph.binomialRandom (Fin n) p).real {G : SimpleGraph (Fin n) |
          K < (Finset.univ.filter (fun z => evalNbhd (nbhdPredH1 q) G X z)).card} := by
    rw [measureReal_def]
    calc ((SimpleGraph.binomialRandom (Fin n) p) _).toReal
      _ ≤ ((SimpleGraph.binomialRandom (Fin n) p) (⋃ X ∈ (Finset.univ : Finset (Fin q → Fin n)),
            {G : SimpleGraph (Fin n) |
              K < (Finset.univ.filter (fun z => evalNbhd (nbhdPredH1 q) G X z)).card})).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hset)
      _ ≤ (∑ X ∈ (Finset.univ : Finset (Fin q → Fin n)),
            (SimpleGraph.binomialRandom (Fin n) p) {G : SimpleGraph (Fin n) |
              K < (Finset.univ.filter (fun z => evalNbhd (nbhdPredH1 q) G X z)).card}).toReal :=
          ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _)
            (measure_biUnion_finset_le _ _)
      _ = ∑ X ∈ (Finset.univ : Finset (Fin q → Fin n)),
            (SimpleGraph.binomialRandom (Fin n) p).real {G : SimpleGraph (Fin n) |
              K < (Finset.univ.filter (fun z => evalNbhd (nbhdPredH1 q) G X z)).card} := by
          rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
          rfl
  refine hle.trans ?_
  have hterm : ∀ X ∈ (Finset.univ : Finset (Fin q → Fin n)),
      (SimpleGraph.binomialRandom (Fin n) p).real {G : SimpleGraph (Fin n) |
        K < (Finset.univ.filter (fun z => evalNbhd (nbhdPredH1 q) G X z)).card} ≤
        Real.exp (-(K : ℝ) * Real.log (K : ℝ) + (K : ℝ)) := by
    intro X _
    by_cases hX : Function.Injective X
    · exact prob_nbhd_gt_le hq hn hK hα X hX
    · have hempty : {G : SimpleGraph (Fin n) |
          K < (Finset.univ.filter (fun z => evalNbhd (nbhdPredH1 q) G X z)).card} = ∅ := by
        ext G
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        have h0 : Finset.univ.filter (fun z => evalNbhd (nbhdPredH1 q) G X z) = ∅ := by
          ext z; simp [evalNbhd_nbhdPredH1, hX]
        rw [h0]; simp
      rw [hempty, measureReal_empty]
      exact (Real.exp_pos _).le
  calc ∑ X ∈ (Finset.univ : Finset (Fin q → Fin n)), _
    _ ≤ ∑ _X ∈ (Finset.univ : Finset (Fin q → Fin n)),
          Real.exp (-(K : ℝ) * Real.log (K : ℝ) + (K : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (n : ℝ) ^ q * Real.exp (-(K : ℝ) * Real.log (K : ℝ) + (K : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]

/-- Elementary inequality: `1 - exp (-x) ≥ x / 2` for `0 ≤ x ≤ 1`. -/
lemma one_sub_exp_neg_ge_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ 1 - Real.exp (-x) := by
  have h1 := Real.add_one_le_exp x
  -- Since `1 + x ≤ exp x`, `exp (-x) = (exp x)⁻¹ ≤ (1 + x)⁻¹`, so `1 - exp (-x) ≥ x / (1 + x) ≥ x / 2`.
  have hpos : 0 < 1 + x := by linarith
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hinv : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]
    exact (inv_le_inv₀ hexp_pos hpos).mpr (by linarith)
  have h2 : x / (1 + x) ≤ 1 - Real.exp (-x) := by
    have : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [hpos.ne']; ring
    linarith
  have h3 : x / 2 ≤ x / (1 + x) := by
    rw [div_le_div_iff₀ (by positivity) hpos]
    nlinarith
  linarith

/-- Lower tail for `SIZE`: probability that NO `q`-tuple `X` has `|N_X| ≥ S0`,
using `m = n / (2 * q)` pairwise disjoint `q`-tuples in the first half of `Fin n`
and `S0` disjoint blocks of size `L = (n - q * m) / S0` in the second half. -/
lemma prob_size_fail_le {q n S0 : ℕ} (hq : 1 ≤ q) (hS0 : 1 ≤ S0) (hn : 4 * q * S0 ≤ n)
    (hα : (0 : ℝ) < (1 : ℝ) / (q : ℝ)) :
    (ShelahSpencerZeroOneLaw.sparseRandomGraph n ((1 : ℝ) / (q : ℝ)) hα).real
      {G : SimpleGraph (Fin n) |
        ¬ ∃ X : Fin q → Fin n,
          S0 ≤ (Finset.univ.filter (fun z => evalNbhd (nbhdPredH1 q) G X z)).card} ≤
      Real.exp (-((n / (2 * q) : ℕ) : ℝ) * ((1 : ℝ) / (8 * (S0 : ℝ))) ^ S0) := by
  classical
  set p := ShelahSpencerZeroOneLaw.sparseProbability n ((1 : ℝ) / (q : ℝ)) hα
  change (SimpleGraph.binomialRandom (Fin n) p).real _ ≤ _
  set m := n / (2 * q)
  have hm_bound : q * m ≤ n / 2 := by
    have h1 : 2 * (q * m) ≤ n := by
      calc 2 * (q * m) = 2 * q * m := by ring
        _ ≤ n := Nat.mul_div_le n (2 * q)
    omega
  set rem := n - q * m
  set L := rem / S0
  have hn_pos : 1 ≤ n := by nlinarith
  have hrem_ge : n / 2 ≤ rem := by omega
  have hL_ge : n ≤ 4 * S0 * L := by
    have h1 : rem < S0 * L + S0 := by
      have hdm := Nat.div_add_mod rem S0
      have hml := Nat.mod_lt rem (by omega : 0 < S0)
      change S0 * L + rem % S0 = rem at hdm
      omega
    have h2 : 4 * S0 ≤ n := by nlinarith
    have h3 : 4 * (S0 * L) = 4 * S0 * L := by ring
    omega
  have hL_le : S0 * L ≤ rem := Nat.mul_div_le rem S0
  -- Disjoint `q`-tuples `X_i` in `[0, q*m)`
  let Xof (i : Fin m) : Fin q → Fin n := fun a =>
    ⟨i.val * q + a.val, by
      have h1 : i.val * q + a.val < m * q := by
        calc i.val * q + a.val < i.val * q + q := Nat.add_lt_add_left a.isLt _
          _ = (i.val + 1) * q := by ring
          _ ≤ m * q := Nat.mul_le_mul_right q i.isLt
      have : m * q ≤ n / 2 := by rw [mul_comm]; exact hm_bound
      omega⟩
  have hXof_inj : ∀ i : Fin m, Function.Injective (Xof i) := by
    intro i a b hab
    have hval := congrArg Fin.val hab
    simp only [Xof] at hval
    exact Fin.ext (by omega)
  have hXof_lt : ∀ (i : Fin m) (a : Fin q), (Xof i a).val < q * m := by
    intro i a
    simp only [Xof]
    have h1 : i.val * q + a.val < (i.val + 1) * q := by
      have := a.isLt; nlinarith
    have h2 : (i.val + 1) * q ≤ m * q := Nat.mul_le_mul_right q i.isLt
    have h3 : m * q = q * m := mul_comm m q
    omega
  -- Disjoint blocks `B_j` in `[q*m, q*m + S0*L)`
  let zof (j : Fin S0) (t : Fin L) : Fin n :=
    ⟨q * m + j.val * L + t.val, by
      have h1 : j.val * L + t.val < S0 * L := by
        calc j.val * L + t.val < j.val * L + L := Nat.add_lt_add_left t.isLt _
          _ = (j.val + 1) * L := by ring
          _ ≤ S0 * L := Nat.mul_le_mul_right L j.isLt
      omega⟩
  let B (j : Fin S0) : Finset (Fin n) := Finset.univ.image (zof j)
  have hB_ge : ∀ j : Fin S0, ∀ z ∈ B j, q * m ≤ z.val := by
    intro j z hz
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hz
    dsimp only [zof]
    omega
  have hB_card : ∀ j : Fin S0, (B j).card = L := by
    intro j
    dsimp only [B]
    rw [Finset.card_image_of_injective]
    · simp
    · intro t1 t2 ht
      have := congrArg Fin.val ht
      simp only [zof] at this
      exact Fin.ext (by omega)
  have hB_disj : ((Finset.univ : Finset (Fin S0)) : Set (Fin S0)).PairwiseDisjoint B := by
    intro j1 _ j2 _ hne
    change Disjoint (B j1) (B j2)
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨t1, _, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨t2, _, heq⟩ := Finset.mem_image.mp hz2
    have hval := congrArg Fin.val heq
    simp only [zof] at hval
    have hLpos : 0 < L := by
      by_contra h0
      have : L = 0 := by omega
      rw [this] at hL_ge; omega
    have hj : j1.val = j2.val := by
      by_contra hjne
      rcases lt_or_gt_of_ne hjne with hlt | hgt
      · have : j1.val * L + t1.val < j2.val * L := by
          calc j1.val * L + t1.val < (j1.val + 1) * L := by have := t1.isLt; nlinarith
            _ ≤ j2.val * L := Nat.mul_le_mul_right L hlt
        omega
      · have : j2.val * L + t2.val < j1.val * L := by
          calc j2.val * L + t2.val < (j2.val + 1) * L := by have := t2.isLt; nlinarith
            _ ≤ j1.val * L := Nat.mul_le_mul_right L hgt
        omega
    exact hne (Fin.ext hj)
  -- Support edge set for tuple `i` and block `j`, and total support for tuple `i`
  let Uij (i : Fin m) (j : Fin S0) : Finset (Sym2 (Fin n)) := (B j).biUnion (starEdges (Xof i))
  let Ui (i : Fin m) : Finset (Sym2 (Fin n)) := Finset.univ.biUnion (Uij i)
  have hUij_sub : ∀ i j, Uij i j ⊆ allEdges n := by
    intro i j
    refine Finset.biUnion_subset.mpr fun z hz => starEdges_subset_allEdges (Xof i) z fun a heq => ?_
    have h1 := hXof_lt i a
    have h2 := hB_ge j z hz
    omega
  have hUi_sub : ∀ i, Ui i ⊆ allEdges n := fun i =>
    Finset.biUnion_subset.mpr fun j _ => hUij_sub i j
  have hUi_disj : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint Ui := by
    intro i1 _ i2 _ hne
    change Disjoint (Ui i1) (Ui i2)
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨j1, _, he1'⟩ := Finset.mem_biUnion.mp he1
    obtain ⟨z1, hz1, he1''⟩ := Finset.mem_biUnion.mp he1'
    obtain ⟨a1, _, rfl⟩ := Finset.mem_image.mp he1''
    obtain ⟨j2, _, he2'⟩ := Finset.mem_biUnion.mp he2
    obtain ⟨z2, hz2, he2''⟩ := Finset.mem_biUnion.mp he2'
    obtain ⟨a2, _, heq⟩ := Finset.mem_image.mp he2''
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · have hval := congrArg Fin.val h1
      simp only [Xof] at hval
      have hi : i1.val = i2.val := by
        by_contra hine
        rcases lt_or_gt_of_ne hine with hlt | hgt
        · have : i1.val * q + a1.val < i2.val * q := by
            calc i1.val * q + a1.val < (i1.val + 1) * q := by have := a1.isLt; nlinarith
              _ ≤ i2.val * q := Nat.mul_le_mul_right q hlt
          omega
        · have : i2.val * q + a2.val < i1.val * q := by
            calc i2.val * q + a2.val < (i2.val + 1) * q := by have := a2.isLt; nlinarith
              _ ≤ i1.val * q := Nat.mul_le_mul_right q hgt
          omega
      exact hne (Fin.ext hi)
    · have := hXof_lt i2 a2
      have := hB_ge j1 z1 hz1
      omega
  -- Event `hit i W`: every block `B j` contains a common neighbor of `Xof i` inside `W`
  let hit (i : Fin m) (W : Finset (Sym2 (Fin n))) : Prop :=
    ∀ j : Fin S0, ∃ z ∈ B j, starEdges (Xof i) z ⊆ W
  -- Step A: `¬ ∃ X, S0 ≤ |N_X|` implies `∀ i, ¬ hit i (edgeFinset n G ∩ Ui i)`
  have hsub_fail : {G : SimpleGraph (Fin n) |
      ¬ ∃ X : Fin q → Fin n,
        S0 ≤ (Finset.univ.filter (fun z => evalNbhd (nbhdPredH1 q) G X z)).card} ⊆
      {G : SimpleGraph (Fin n) | ∀ i ∈ (Finset.univ : Finset (Fin m)),
        ¬ hit i (edgeFinset n G ∩ Ui i)} := by
    intro G hG i _ hhit
    apply hG
    refine ⟨Xof i, ?_⟩
    choose f hfB hfsub using hhit
    have hfinj : Function.Injective f := by
      intro j1 j2 heq
      by_contra hne
      exact Finset.disjoint_left.mp (hB_disj (Finset.mem_univ j1) (Finset.mem_univ j2) hne)
        (hfB j1) (heq ▸ hfB j2)
    have himg : Finset.univ.image f ⊆
        Finset.univ.filter (fun z => evalNbhd (nbhdPredH1 q) G (Xof i) z) := by
      intro z hz
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (evalNbhd_nbhdPredH1 G (Xof i) (f j)).mpr ?_⟩
      refine ⟨hXof_inj i, fun a => ?_⟩
      have hmem : s(Xof i a, f j) ∈ edgeFinset n G :=
        (Finset.mem_inter.mp (hfsub j (Finset.mem_image_of_mem _ (Finset.mem_univ a)))).1
      exact mem_edgeFinset.mp hmem
    calc S0 = (Finset.univ.image f).card := by
          rw [Finset.card_image_of_injective _ hfinj]; simp
      _ ≤ (Finset.univ.filter (fun z => evalNbhd (nbhdPredH1 q) G (Xof i) z)).card :=
          Finset.card_le_card himg
  -- Step B: Lower bound `P(hit i) ≥ (1 / (8 * S0)) ^ S0` for each `i : Fin m`
  have hhit_ge : ∀ i : Fin m,
      ((1 : ℝ) / (8 * (S0 : ℝ))) ^ S0 ≤
        (SimpleGraph.binomialRandom (Fin n) p).real {G : SimpleGraph (Fin n) | hit i (edgeFinset n G ∩ Ui i)} := by
    intro i
    have hUij_disj : ((Finset.univ : Finset (Fin S0)) : Set (Fin S0)).PairwiseDisjoint (Uij i) := by
      intro j1 _ j2 _ hne
      change Disjoint (Uij i j1) (Uij i j2)
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨z1, hz1, he1'⟩ := Finset.mem_biUnion.mp he1
      obtain ⟨z2, hz2, he2'⟩ := Finset.mem_biUnion.mp he2
      have hzne : z1 ≠ z2 := fun h =>
        Finset.disjoint_left.mp (hB_disj (Finset.mem_univ j1) (Finset.mem_univ j2) hne) hz1 (h ▸ hz2)
      have hz1_ok : ∀ a, Xof i a ≠ z1 := fun a h => by
        have := hXof_lt i a; have := hB_ge j1 z1 hz1; omega
      have hz2_ok : ∀ a, Xof i a ≠ z2 := fun a h => by
        have := hXof_lt i a; have := hB_ge j2 z2 hz2; omega
      exact Finset.disjoint_left.mp (pairwiseDisjoint_starEdges (Xof i) hz1_ok hz2_ok hzne) he1' he2'
    have hhit_eq : {G : SimpleGraph (Fin n) | hit i (edgeFinset n G ∩ Ui i)} =
        {G : SimpleGraph (Fin n) | ∀ j ∈ (Finset.univ : Finset (Fin S0)),
          ∃ z ∈ B j, starEdges (Xof i) z ⊆ edgeFinset n G ∩ Uij i j} := by
      ext G
      simp only [Set.mem_ofPred_eq, Finset.mem_univ, forall_true_left, hit]
      refine forall_congr' fun j => exists_congr fun z => and_congr_right fun hz => ?_
      have h1 : starEdges (Xof i) z ⊆ Uij i j := Finset.subset_biUnion_of_mem _ hz
      have h2 : starEdges (Xof i) z ⊆ Ui i := h1.trans (Finset.subset_biUnion_of_mem _ (Finset.mem_univ j))
      simp [Finset.subset_inter_iff, h1, h2]
    rw [hhit_eq, binomialRandom_real_indep_finset n p Finset.univ (Uij i)
      (fun j _ => hUij_sub i j) hUij_disj (fun j W => ∃ z ∈ B j, starEdges (Xof i) z ⊆ W)]
    have hblock : ∀ j ∈ (Finset.univ : Finset (Fin S0)),
        (1 : ℝ) / (8 * (S0 : ℝ)) ≤
          (SimpleGraph.binomialRandom (Fin n) p).real
            {G : SimpleGraph (Fin n) | ∃ z ∈ B j, starEdges (Xof i) z ⊆ edgeFinset n G ∩ Uij i j} := by
      intro j _
      -- Complement: `∀ z ∈ B j, ¬ starEdges (Xof i) z ⊆ edgeFinset n G ∩ starEdges (Xof i) z`
      have hcompl : (SimpleGraph.binomialRandom (Fin n) p).real {G : SimpleGraph (Fin n) |
          ∃ z ∈ B j, starEdges (Xof i) z ⊆ edgeFinset n G ∩ Uij i j} =
          1 - (SimpleGraph.binomialRandom (Fin n) p).real {G : SimpleGraph (Fin n) |
            ∀ z ∈ B j, ¬ starEdges (Xof i) z ⊆ edgeFinset n G ∩ starEdges (Xof i) z} := by
        have hcomp_set : {G : SimpleGraph (Fin n) |
            ∃ z ∈ B j, starEdges (Xof i) z ⊆ edgeFinset n G ∩ Uij i j}ᶜ =
            {G : SimpleGraph (Fin n) |
              ∀ z ∈ B j, ¬ starEdges (Xof i) z ⊆ edgeFinset n G ∩ starEdges (Xof i) z} := by
          ext G
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and]
          refine forall₂_congr fun z hz => not_congr ?_
          have h1 : starEdges (Xof i) z ⊆ Uij i j := Finset.subset_biUnion_of_mem _ hz
          simp [Finset.subset_inter_iff, h1]
        rw [← hcomp_set]
        have hm1 : (SimpleGraph.binomialRandom (Fin n) p) {G : SimpleGraph (Fin n) |
            ∃ z ∈ B j, starEdges (Xof i) z ⊆ edgeFinset n G ∩ Uij i j} +
            (SimpleGraph.binomialRandom (Fin n) p) {G : SimpleGraph (Fin n) |
              ∃ z ∈ B j, starEdges (Xof i) z ⊆ edgeFinset n G ∩ Uij i j}ᶜ = 1 := by
          rw [measure_add_measure_compl (Prob.measurableSet_of_fin n _)]
          simp
        have hreal := congrArg ENNReal.toReal hm1
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hreal
        rw [measureReal_def, measureReal_def]
        linarith
      rw [hcompl]
      have hdisj_z : (B j : Set (Fin n)).PairwiseDisjoint (starEdges (Xof i)) := by
        intro z1 hz1 z2 hz2 hne
        exact pairwiseDisjoint_starEdges (Xof i)
          (fun a h => by have := hXof_lt i a; have := hB_ge j z1 hz1; omega)
          (fun a h => by have := hXof_lt i a; have := hB_ge j z2 hz2; omega) hne
      rw [binomialRandom_real_indep_finset n p (B j) (starEdges (Xof i))
        (fun z hz => starEdges_subset_allEdges (Xof i) z
          (fun a h => by have := hXof_lt i a; have := hB_ge j z hz; omega))
        hdisj_z (fun z W => ¬ starEdges (Xof i) z ⊆ W)]
      have hmiss : ∀ z ∈ B j,
          (SimpleGraph.binomialRandom (Fin n) p).real
            {G : SimpleGraph (Fin n) | ¬ starEdges (Xof i) z ⊆ edgeFinset n G ∩ starEdges (Xof i) z} =
            1 - (n : ℝ)⁻¹ := by
        intro z hz
        have hcomp_z : {G : SimpleGraph (Fin n) |
            starEdges (Xof i) z ⊆ edgeFinset n G}ᶜ =
            {G : SimpleGraph (Fin n) |
              ¬ starEdges (Xof i) z ⊆ edgeFinset n G ∩ starEdges (Xof i) z} := by
          ext G; simp [Finset.subset_inter_iff]
        rw [← hcomp_z]
        have hm1 : (SimpleGraph.binomialRandom (Fin n) p) {G : SimpleGraph (Fin n) | starEdges (Xof i) z ⊆ edgeFinset n G} +
            (SimpleGraph.binomialRandom (Fin n) p) {G : SimpleGraph (Fin n) | starEdges (Xof i) z ⊆ edgeFinset n G}ᶜ = 1 := by
          rw [measure_add_measure_compl (Prob.measurableSet_of_fin n _)]
          simp
        have hreal := congrArg ENNReal.toReal hm1
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hreal
        have hall := binomialRandom_real_all_edges n p (starEdges (Xof i) z)
          (starEdges_subset_allEdges (Xof i) z
            (fun a h => by have := hXof_lt i a; have := hB_ge j z hz; omega))
        rw [card_starEdges (Xof i) (hXof_inj i) z
          (fun a h => by have := hXof_lt i a; have := hB_ge j z hz; omega),
          sparseProbability_pow_q hq hα] at hall
        rw [measureReal_def] at hall ⊢
        linarith
      rw [Finset.prod_congr rfl hmiss, Finset.prod_const, hB_card j]
      -- `(1 - 1/n)^L ≤ exp (-L/n)` and `1 - exp (-L/n) ≥ L / (2n) ≥ 1 / (8 * S0)`
      have hpow_le : (1 - (n : ℝ)⁻¹) ^ L ≤ Real.exp (-(L : ℝ) / (n : ℝ)) := by
        have h0 : 0 ≤ 1 - (n : ℝ)⁻¹ := by
          have : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn_pos)
          linarith
        have h1 : 1 - (n : ℝ)⁻¹ ≤ Real.exp (-(n : ℝ)⁻¹) := by
          have := Real.add_one_le_exp (-(n : ℝ)⁻¹)
          linarith
        calc (1 - (n : ℝ)⁻¹) ^ L ≤ (Real.exp (-(n : ℝ)⁻¹)) ^ L := pow_le_pow_left₀ h0 h1 L
          _ = Real.exp (-(L : ℝ) / (n : ℝ)) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
      have hLn_le1 : (L : ℝ) / (n : ℝ) ≤ 1 := by
        have hLn : L ≤ n := by
          have : L ≤ S0 * L := Nat.le_mul_of_pos_left L (by omega)
          omega
        exact (div_le_one (by positivity : (0 : ℝ) < n)).mpr (by exact_mod_cast hLn)
      have hhalf := one_sub_exp_neg_ge_half (by positivity : (0 : ℝ) ≤ (L : ℝ) / (n : ℝ)) hLn_le1
      rw [← neg_div] at hhalf
      have hge : (1 : ℝ) / (8 * (S0 : ℝ)) ≤ (L : ℝ) / (n : ℝ) / 2 := by
        have hS0pos : (0 : ℝ) < (S0 : ℝ) := by positivity
        have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hcast : (n : ℝ) ≤ 4 * (S0 : ℝ) * (L : ℝ) := by exact_mod_cast hL_ge
        linarith
      linarith
    calc ((1 : ℝ) / (8 * (S0 : ℝ))) ^ S0
      _ = ∏ _j ∈ (Finset.univ : Finset (Fin S0)), ((1 : ℝ) / (8 * (S0 : ℝ))) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ j ∈ (Finset.univ : Finset (Fin S0)),
            (SimpleGraph.binomialRandom (Fin n) p).real
              {G : SimpleGraph (Fin n) | ∃ z ∈ B j, starEdges (Xof i) z ⊆ edgeFinset n G ∩ Uij i j} := by
          have hple : ∀ s : Finset (Fin S0),
              ∏ _j ∈ s, ((1 : ℝ) / (8 * (S0 : ℝ))) ≤
              ∏ j ∈ s, (SimpleGraph.binomialRandom (Fin n) p).real
                {G : SimpleGraph (Fin n) | ∃ z ∈ B j, starEdges (Xof i) z ⊆ edgeFinset n G ∩ Uij i j} := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a t ha ih =>
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              exact mul_le_mul (hblock a (Finset.mem_univ a)) ih
                (Finset.prod_nonneg fun _ _ => by positivity) measureReal_nonneg
          exact hple Finset.univ
  -- Step C: Combine across `m` independent tuples `Xof i`
  have hmono : (SimpleGraph.binomialRandom (Fin n) p).real {G : SimpleGraph (Fin n) |
      ¬ ∃ X : Fin q → Fin n,
        S0 ≤ (Finset.univ.filter (fun z => evalNbhd (nbhdPredH1 q) G X z)).card} ≤
      (SimpleGraph.binomialRandom (Fin n) p).real {G : SimpleGraph (Fin n) | ∀ i ∈ (Finset.univ : Finset (Fin m)),
        ¬ hit i (edgeFinset n G ∩ Ui i)} := by
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_fail)
  refine hmono.trans ?_
  rw [binomialRandom_real_indep_finset n p Finset.univ Ui (fun i _ => hUi_sub i) hUi_disj
    (fun i W => ¬ hit i W)]
  have hcompl_i : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      (SimpleGraph.binomialRandom (Fin n) p).real {G : SimpleGraph (Fin n) | ¬ hit i (edgeFinset n G ∩ Ui i)} ≤
        Real.exp (-((1 : ℝ) / (8 * (S0 : ℝ))) ^ S0) := by
    intro i _
    have hm1 : (SimpleGraph.binomialRandom (Fin n) p) {G : SimpleGraph (Fin n) | hit i (edgeFinset n G ∩ Ui i)} +
        (SimpleGraph.binomialRandom (Fin n) p) {G : SimpleGraph (Fin n) | hit i (edgeFinset n G ∩ Ui i)}ᶜ = 1 := by
      rw [measure_add_measure_compl (Prob.measurableSet_of_fin n _)]
      simp
    have hreal := congrArg ENNReal.toReal hm1
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hreal
    have hcomp_eq : {G : SimpleGraph (Fin n) | ¬ hit i (edgeFinset n G ∩ Ui i)} =
        {G : SimpleGraph (Fin n) | hit i (edgeFinset n G ∩ Ui i)}ᶜ := rfl
    rw [hcomp_eq]
    have hle1 : 1 - ((1 : ℝ) / (8 * (S0 : ℝ))) ^ S0 ≤ Real.exp (-((1 : ℝ) / (8 * (S0 : ℝ))) ^ S0) := by
      have := Real.add_one_le_exp (-((1 : ℝ) / (8 * (S0 : ℝ))) ^ S0)
      linarith
    have hi := hhit_ge i
    rw [measureReal_def] at hi ⊢
    linarith
  calc ∏ i ∈ (Finset.univ : Finset (Fin m)),
        (SimpleGraph.binomialRandom (Fin n) p).real {G : SimpleGraph (Fin n) | ¬ hit i (edgeFinset n G ∩ Ui i)}
    _ ≤ ∏ _i ∈ (Finset.univ : Finset (Fin m)), Real.exp (-((1 : ℝ) / (8 * (S0 : ℝ))) ^ S0) := by
        have hple : ∀ s : Finset (Fin m),
            ∏ i ∈ s, (SimpleGraph.binomialRandom (Fin n) p).real
              {G : SimpleGraph (Fin n) | ¬ hit i (edgeFinset n G ∩ Ui i)} ≤
            ∏ _i ∈ s, Real.exp (-((1 : ℝ) / (8 * (S0 : ℝ))) ^ S0) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a t ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            exact mul_le_mul (hcompl_i a (Finset.mem_univ a)) ih
              (Finset.prod_nonneg fun _ _ => measureReal_nonneg) (Real.exp_nonneg _)
        exact hple Finset.univ
    _ = (Real.exp (-((1 : ℝ) / (8 * (S0 : ℝ))) ^ S0)) ^ m := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = Real.exp (-(m : ℝ) * ((1 : ℝ) / (8 * (S0 : ℝ))) ^ S0) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

end ShelahSpencerZeroOneLaw.H1Main
