module

public import Mathlib
public import Solution.ProbBounds
public import Solution.StarUnive

/-!
# Exact Edge-Cylinder Probabilities for `SimpleGraph.binomialRandom`

Provides the exact finite-graph sum and edge-cylinder formulas for
`SimpleGraph.binomialRandom (Fin n) p`, supporting the private-neighborhood `UNIV`
argument for `H1` (unit-fraction rational exponents `α = 1 / q`, `q ≥ 2`).
-/

@[expose] public section

open MeasureTheory Finset unitInterval
open scoped Classical

namespace ShelahSpencerZeroOneLaw.H1

/-- Non-diagonal pairs in `Fin n`, viewed as a `Finset (Sym2 (Fin n))`. -/
def allEdges (n : ℕ) : Finset (Sym2 (Fin n)) :=
  Finset.univ.filter (fun e => ¬ e.IsDiag)

@[simp] lemma mem_allEdges {n : ℕ} {e : Sym2 (Fin n)} :
    e ∈ allEdges n ↔ ¬ e.IsDiag := by
  simp [allEdges]

lemma coe_allEdges (n : ℕ) : (allEdges n : Set (Sym2 (Fin n))) = Sym2.diagSetᶜ := by
  ext e
  simp [allEdges]

lemma card_allEdges (n : ℕ) : (allEdges n).card = n.choose 2 := by
  have h := Sym2.card_diagSet_compl (α := Fin n)
  rw [Fintype.card_fin] at h
  simpa [allEdges, Set.toFinset_compl] using h

/-- For a finite subset `A` of `allEdges n`, `SimpleGraph.fromEdgeSet A` has
`edgeSet = (A : Set _)`. -/
lemma edgeSet_fromEdgeSet_of_subset {n : ℕ} {A : Finset (Sym2 (Fin n))} (hA : A ⊆ allEdges n) :
    (SimpleGraph.fromEdgeSet (A : Set (Sym2 (Fin n)))).edgeSet = (A : Set (Sym2 (Fin n))) := by
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  exact sdiff_eq_left.mpr (Set.disjoint_left.mpr fun e he hdiag =>
    (mem_allEdges.mp (hA he)) hdiag)

/-- Exact real probability of a singleton graph in `SimpleGraph.binomialRandom (Fin n) p`. -/
lemma binomialRandom_real_singleton (n : ℕ) (p : unitInterval) (G : SimpleGraph (Fin n)) :
    (SimpleGraph.binomialRandom (Fin n) p).real {G} =
      (p : ℝ) ^ G.edgeSet.ncard * (1 - (p : ℝ)) ^ ((allEdges n).card - G.edgeSet.ncard) := by
  rw [measureReal_def, SimpleGraph.binomialRandom_singleton, card_allEdges]
  simp [Nat.card_eq_fintype_card, ENNReal.toReal_mul, ENNReal.toReal_pow]

/-- Exact finite sum over subsets of `allEdges n` for `SimpleGraph.binomialRandom (Fin n) p`. -/
lemma binomialRandom_real_eq_sum_powerset (n : ℕ) (p : unitInterval)
    (P : Finset (Sym2 (Fin n)) → Prop) [DecidablePred P] :
    (SimpleGraph.binomialRandom (Fin n) p).real
      {G : SimpleGraph (Fin n) | P (allEdges n |>.filter (· ∈ G.edgeSet))} =
      ∑ A ∈ (allEdges n).powerset,
        if P A then (p : ℝ) ^ A.card * (1 - (p : ℝ)) ^ ((allEdges n).card - A.card) else 0 := by
  classical
  let E := allEdges n
  let S : Finset (SimpleGraph (Fin n)) :=
    Finset.univ.filter (fun G => P (E.filter (· ∈ G.edgeSet)))
  have hS : ({G : SimpleGraph (Fin n) | P (E.filter (· ∈ G.edgeSet))} : Set _) = (S : Set _) := by
    ext G; simp [S]
  rw [hS, measureReal_def]
  have hsingle : ∀ G : SimpleGraph (Fin n), MeasurableSet ({G} : Set (SimpleGraph (Fin n))) :=
    fun G => Prob.measurableSet_of_fin n {G}
  have hS_eq : (S : Set (SimpleGraph (Fin n))) = ⋃ G ∈ S, ({G} : Set (SimpleGraph (Fin n))) := by
    ext G; simp
  rw [hS_eq, measure_biUnion_finset (by simp) (fun G _ => hsingle G)]
  rw [ENNReal.toReal_sum (fun G _ => measure_ne_top _ _)]
  change ∑ G ∈ S, (SimpleGraph.binomialRandom (Fin n) p).real {G} = _
  rw [show ∑ G ∈ S, (SimpleGraph.binomialRandom (Fin n) p).real {G} =
      ∑ G : SimpleGraph (Fin n), if P (E.filter (· ∈ G.edgeSet))
        then (SimpleGraph.binomialRandom (Fin n) p).real {G} else 0 by
    simp [S, Finset.sum_filter]]
  refine Finset.sum_bij (fun G _ => E.filter (· ∈ G.edgeSet)) ?_ ?_ ?_ ?_
  · intro G _; exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  · intro G₁ _ G₂ _ h
    ext u v
    by_cases huv : u = v
    · subst huv; simp
    · have hm : s(u, v) ∈ E := mem_allEdges.mpr (by simpa [Sym2.mk_isDiag_iff] using huv)
      have := Finset.ext_iff.mp h s(u, v)
      simpa [hm, SimpleGraph.mem_edgeSet] using this
  · intro A hA
    have hAE : A ⊆ E := Finset.mem_powerset.mp hA
    refine ⟨SimpleGraph.fromEdgeSet (A : Set _), Finset.mem_univ _, ?_⟩
    ext e
    simp only [Finset.mem_filter, edgeSet_fromEdgeSet_of_subset hAE, Finset.mem_coe]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hAE h, h⟩⟩
  · intro G _
    split_ifs with h
    · rw [binomialRandom_real_singleton]
      have hcard : (E.filter (· ∈ G.edgeSet)).card = G.edgeSet.ncard := by
        rw [← Set.ncard_coe_finset]
        congr 1
        ext e
        simp only [Finset.mem_coe, Finset.mem_filter, mem_allEdges, E]
        exact ⟨fun ⟨_, he⟩ => he, fun he => ⟨G.not_isDiag_of_mem_edgeSet he, he⟩⟩
      rw [hcard]
    · rfl

/-- Sum of `p^|A| (1 - p)^(|U| - |A|)` over all subsets `A ⊆ U` equals `1`. -/
lemma sum_powerset_bernoulli {ι : Type*} [DecidableEq ι] (U : Finset ι) (q : ℝ) :
    ∑ A ∈ U.powerset, q ^ A.card * (1 - q) ^ (U.card - A.card) = 1 := by
  have h := add_pow q (1 - q) U.card
  rw [add_sub_cancel, one_pow] at h
  calc ∑ A ∈ U.powerset, q ^ A.card * (1 - q) ^ (U.card - A.card)
    _ = ∑ k ∈ Finset.range (U.card + 1),
          ∑ A ∈ U.powersetCard k, q ^ k * (1 - q) ^ (U.card - k) := by
      rw [Finset.sum_powerset]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun A hA => ?_
      rw [(Finset.mem_powersetCard.mp hA).2]
    _ = ∑ k ∈ Finset.range (U.card + 1),
          q ^ k * (1 - q) ^ (U.card - k) * (U.card.choose k : ℝ) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]
    _ = 1 := h.symm

/-- Exact cylinder probability in `SimpleGraph.binomialRandom (Fin n) p`:
for any subset `U ⊆ allEdges n` and any fixed edge pattern `T ⊆ U`,
the probability that `G.edgeSet ∩ U = T` equals
`p ^ T.card * (1 - p) ^ (U.card - T.card)`. -/
lemma binomialRandom_real_edge_cylinder (n : ℕ) (p : unitInterval)
    (U T : Finset (Sym2 (Fin n))) (hU : U ⊆ allEdges n) (hTU : T ⊆ U) :
    (SimpleGraph.binomialRandom (Fin n) p).real
      {G : SimpleGraph (Fin n) | (allEdges n |>.filter (· ∈ G.edgeSet)) ∩ U = T} =
      (p : ℝ) ^ T.card * (1 - (p : ℝ)) ^ (U.card - T.card) := by
  classical
  rw [binomialRandom_real_eq_sum_powerset n p (fun A => A ∩ U = T)]
  let V := allEdges n \ U
  have hdisj : Disjoint U V := disjoint_sdiff_self_right
  have hunion : U ∪ V = allEdges n := Finset.union_sdiff_of_subset hU
  have hcardE : (allEdges n).card = U.card + V.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  rw [← Finset.sum_filter]
  have hbij :
      ∑ A ∈ (allEdges n).powerset.filter (fun A => A ∩ U = T),
        (p : ℝ) ^ A.card * (1 - (p : ℝ)) ^ ((allEdges n).card - A.card) =
      ∑ B ∈ V.powerset,
        ((p : ℝ) ^ T.card * (1 - (p : ℝ)) ^ (U.card - T.card)) *
          ((p : ℝ) ^ B.card * (1 - (p : ℝ)) ^ (V.card - B.card)) := by
    refine Finset.sum_bij (fun A _ => A ∩ V) ?_ ?_ ?_ ?_
    · intro A _; exact Finset.mem_powerset.mpr Finset.inter_subset_right
    · intro A₁ hA₁ A₂ hA₂ h
      have h1U : A₁ ∩ U = T := (Finset.mem_filter.mp hA₁).2
      have h2U : A₂ ∩ U = T := (Finset.mem_filter.mp hA₂).2
      have h1E : A₁ ⊆ allEdges n := Finset.mem_powerset.mp (Finset.mem_filter.mp hA₁).1
      have h2E : A₂ ⊆ allEdges n := Finset.mem_powerset.mp (Finset.mem_filter.mp hA₂).1
      have eq1 : A₁ = (A₁ ∩ U) ∪ (A₁ ∩ V) := by
        rw [← Finset.inter_union_distrib_left, hunion, Finset.inter_eq_left.mpr h1E]
      have eq2 : A₂ = (A₂ ∩ U) ∪ (A₂ ∩ V) := by
        rw [← Finset.inter_union_distrib_left, hunion, Finset.inter_eq_left.mpr h2E]
      rw [eq1, eq2, h1U, h2U, h]
    · intro B hB
      have hBV : B ⊆ V := Finset.mem_powerset.mp hB
      refine ⟨T ∪ B, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
        · exact Finset.union_subset (hTU.trans hU) (hBV.trans Finset.sdiff_subset)
        · rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hTU,
              (Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left hBV)), Finset.union_empty]
      · rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hBV,
            (Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hTU)), Finset.empty_union]
    · intro A hA
      have hAU : A ∩ U = T := (Finset.mem_filter.mp hA).2
      have hAE : A ⊆ allEdges n := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
      have hBV : A ∩ V ⊆ V := Finset.inter_subset_right
      have hcardA : A.card = T.card + (A ∩ V).card := by
        have eq : A = T ∪ (A ∩ V) := by
          rw [← hAU, ← Finset.inter_union_distrib_left, hunion, Finset.inter_eq_left.mpr hAE]
        calc A.card = (T ∪ (A ∩ V)).card := congrArg Finset.card eq
          _ = T.card + (A ∩ V).card := Finset.card_union_of_disjoint (hdisj.mono hTU hBV)
      have hsub : (allEdges n).card - A.card = (U.card - T.card) + (V.card - (A ∩ V).card) := by
        have h1 : T.card ≤ U.card := Finset.card_le_card hTU
        have h2 : (A ∩ V).card ≤ V.card := Finset.card_le_card hBV
        omega
      rw [hsub, hcardA, pow_add, pow_add]
      ring
  rw [hbij, ← Finset.mul_sum, sum_powerset_bernoulli, mul_one]

/-- The edge set of `G : SimpleGraph (Fin n)` as a `Finset (Sym2 (Fin n))`. -/
noncomputable def edgeFinset (n : ℕ) (G : SimpleGraph (Fin n)) : Finset (Sym2 (Fin n)) :=
  (allEdges n).filter (· ∈ G.edgeSet)

lemma edgeFinset_subset_allEdges (n : ℕ) (G : SimpleGraph (Fin n)) :
    edgeFinset n G ⊆ allEdges n :=
  Finset.filter_subset _ _

@[simp] lemma mem_edgeFinset {n : ℕ} {G : SimpleGraph (Fin n)} {e : Sym2 (Fin n)} :
    e ∈ edgeFinset n G ↔ e ∈ G.edgeSet := by
  simp only [edgeFinset, Finset.mem_filter, mem_allEdges]
  exact ⟨fun h => h.2, fun h => ⟨G.not_isDiag_of_mem_edgeSet h, h⟩⟩

/-- Exact real probability of any event depending only on `edgeFinset n G ∩ U`. -/
lemma binomialRandom_real_restrict (n : ℕ) (p : unitInterval)
    (U : Finset (Sym2 (Fin n))) (hU : U ⊆ allEdges n)
    (P : Finset (Sym2 (Fin n)) → Prop) [DecidablePred P] :
    (SimpleGraph.binomialRandom (Fin n) p).real
      {G : SimpleGraph (Fin n) | P (edgeFinset n G ∩ U)} =
      ∑ T ∈ U.powerset,
        if P T then (p : ℝ) ^ T.card * (1 - (p : ℝ)) ^ (U.card - T.card) else 0 := by
  classical
  let S := U.powerset.filter P
  have hdecomp : {G : SimpleGraph (Fin n) | P (edgeFinset n G ∩ U)} =
      ⋃ T ∈ S, {G : SimpleGraph (Fin n) | edgeFinset n G ∩ U = T} := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, S, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · intro hP
      exact ⟨edgeFinset n G ∩ U, ⟨Finset.inter_subset_right, hP⟩, rfl⟩
    · rintro ⟨T, ⟨_, hP⟩, hT⟩
      rwa [hT]
  have hdisj : (S : Set (Finset (Sym2 (Fin n)))).PairwiseDisjoint
      (fun T => {G : SimpleGraph (Fin n) | edgeFinset n G ∩ U = T}) := by
    intro T₁ _ T₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro G h1 h2
    exact hne (h1.symm.trans h2)
  rw [measureReal_def, hdecomp, measure_biUnion_finset hdisj (fun T _ => Prob.measurableSet_of_fin n _),
      ENNReal.toReal_sum (fun T _ => measure_ne_top _ _)]
  have hterm : ∀ T ∈ S,
      ((SimpleGraph.binomialRandom (Fin n) p) {G | edgeFinset n G ∩ U = T}).toReal =
        (p : ℝ) ^ T.card * (1 - (p : ℝ)) ^ (U.card - T.card) := by
    intro T hT
    have hTU : T ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    simpa [measureReal_def, edgeFinset] using binomialRandom_real_edge_cylinder n p U T hU hTU
  rw [Finset.sum_congr rfl hterm, Finset.sum_filter]

/-- Independence of two events supported on disjoint subsets `U, V ⊆ allEdges n`. -/
lemma binomialRandom_real_indep_two (n : ℕ) (p : unitInterval)
    (U V : Finset (Sym2 (Fin n))) (hU : U ⊆ allEdges n) (hV : V ⊆ allEdges n)
    (hdisj : Disjoint U V)
    (P Q : Finset (Sym2 (Fin n)) → Prop) [DecidablePred P] [DecidablePred Q] :
    (SimpleGraph.binomialRandom (Fin n) p).real
      {G : SimpleGraph (Fin n) | P (edgeFinset n G ∩ U) ∧ Q (edgeFinset n G ∩ V)} =
      (SimpleGraph.binomialRandom (Fin n) p).real
        {G : SimpleGraph (Fin n) | P (edgeFinset n G ∩ U)} *
      (SimpleGraph.binomialRandom (Fin n) p).real
        {G : SimpleGraph (Fin n) | Q (edgeFinset n G ∩ V)} := by
  classical
  have hUV : U ∪ V ⊆ allEdges n := Finset.union_subset hU hV
  have hset : {G : SimpleGraph (Fin n) | P (edgeFinset n G ∩ U) ∧ Q (edgeFinset n G ∩ V)} =
      {G : SimpleGraph (Fin n) |
        P ((edgeFinset n G ∩ (U ∪ V)) ∩ U) ∧ Q ((edgeFinset n G ∩ (U ∪ V)) ∩ V)} := by
    ext G
    simp only [Set.mem_ofPred_eq]
    rw [Finset.inter_assoc, Finset.inter_eq_right.mpr Finset.subset_union_left,
        Finset.inter_assoc, Finset.inter_eq_right.mpr Finset.subset_union_right]
  rw [hset, binomialRandom_real_restrict n p (U ∪ V) hUV (fun W => P (W ∩ U) ∧ Q (W ∩ V)),
      binomialRandom_real_restrict n p U hU P, binomialRandom_real_restrict n p V hV Q,
      Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij (fun W _ => (W ∩ U, W ∩ V)) ?_ ?_ ?_ ?_
  · intro W _
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩
  · intro W₁ hW₁ W₂ hW₂ h
    have h1 : W₁ ⊆ U ∪ V := Finset.mem_powerset.mp hW₁
    have h2 : W₂ ⊆ U ∪ V := Finset.mem_powerset.mp hW₂
    have hUeq : W₁ ∩ U = W₂ ∩ U := congrArg Prod.fst h
    have hVeq : W₁ ∩ V = W₂ ∩ V := congrArg Prod.snd h
    calc W₁ = W₁ ∩ (U ∪ V) := (Finset.inter_eq_left.mpr h1).symm
      _ = (W₁ ∩ U) ∪ (W₁ ∩ V) := Finset.inter_union_distrib_left _ _ _
      _ = (W₂ ∩ U) ∪ (W₂ ∩ V) := by rw [hUeq, hVeq]
      _ = W₂ ∩ (U ∪ V) := (Finset.inter_union_distrib_left _ _ _).symm
      _ = W₂ := Finset.inter_eq_left.mpr h2
  · rintro ⟨T₁, T₂⟩ hT
    rcases Finset.mem_product.mp hT with ⟨hT₁, hT₂⟩
    have h1 : T₁ ⊆ U := Finset.mem_powerset.mp hT₁
    have h2 : T₂ ⊆ V := Finset.mem_powerset.mp hT₂
    refine ⟨T₁ ∪ T₂, Finset.mem_powerset.mpr (Finset.union_subset_union h1 h2), ?_⟩
    ext1
    · dsimp only
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h1,
          Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left h2), Finset.union_empty]
    · dsimp only
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h2,
          Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left h1), Finset.empty_union]
  · intro W hW
    have hWsub : W ⊆ U ∪ V := Finset.mem_powerset.mp hW
    have hcardUV : (U ∪ V).card = U.card + V.card := Finset.card_union_of_disjoint hdisj
    have hWdecomp : W = (W ∩ U) ∪ (W ∩ V) := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hWsub]
    have hcardW : W.card = (W ∩ U).card + (W ∩ V).card := by
      calc W.card = ((W ∩ U) ∪ (W ∩ V)).card := congrArg Finset.card hWdecomp
        _ = (W ∩ U).card + (W ∩ V).card :=
            Finset.card_union_of_disjoint (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right)
    have h1 : (W ∩ U).card ≤ U.card := Finset.card_le_card Finset.inter_subset_right
    have h2 : (W ∩ V).card ≤ V.card := Finset.card_le_card Finset.inter_subset_right
    have hsub : (U ∪ V).card - W.card = (U.card - (W ∩ U).card) + (V.card - (W ∩ V).card) := by omega
    dsimp only
    by_cases hP : P (W ∩ U) <;> by_cases hQ : Q (W ∩ V) <;> simp only [hP, hQ, and_self, and_false, false_and, ↓reduceIte]
    · rw [hsub, hcardW, pow_add, pow_add]; ring
    · ring
    · ring
    · ring

/-- Mutual independence of a finite family of events supported on pairwise disjoint
edge subsets `U i ⊆ allEdges n`. -/
lemma binomialRandom_real_indep_finset {ι : Type*} [DecidableEq ι]
    (n : ℕ) (p : unitInterval) (s : Finset ι)
    (U : ι → Finset (Sym2 (Fin n)))
    (hU : ∀ i ∈ s, U i ⊆ allEdges n)
    (hdisj : (s : Set ι).PairwiseDisjoint U)
    (P : ι → Finset (Sym2 (Fin n)) → Prop) [∀ i, DecidablePred (P i)] :
    (SimpleGraph.binomialRandom (Fin n) p).real
      {G : SimpleGraph (Fin n) | ∀ i ∈ s, P i (edgeFinset n G ∩ U i)} =
      ∏ i ∈ s, (SimpleGraph.binomialRandom (Fin n) p).real
        {G : SimpleGraph (Fin n) | P i (edgeFinset n G ∩ U i)} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [measureReal_def]
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have hUa : U a ⊆ allEdges n := hU a (Finset.mem_insert_self a t)
    have hUt : ∀ i ∈ t, U i ⊆ allEdges n := fun i hi => hU i (Finset.mem_insert_of_mem hi)
    have hVt : t.biUnion U ⊆ allEdges n := Finset.biUnion_subset.mpr hUt
    have hdisj_a : Disjoint (U a) (t.biUnion U) := by
      rw [Finset.disjoint_biUnion_right]
      intro i hi
      exact hdisj (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hi)
        (fun h => ha (h ▸ hi))
    have hset : {G : SimpleGraph (Fin n) | ∀ i ∈ insert a t, P i (edgeFinset n G ∩ U i)} =
        {G : SimpleGraph (Fin n) | P a (edgeFinset n G ∩ U a) ∧
          ∀ i ∈ t, P i ((edgeFinset n G ∩ t.biUnion U) ∩ U i)} := by
      ext G
      simp only [Set.mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp]
      refine and_congr_right fun _ => forall₂_congr fun i hi => ?_
      rw [Finset.inter_assoc, Finset.inter_eq_right.mpr (Finset.subset_biUnion_of_mem U hi)]
    rw [hset, binomialRandom_real_indep_two n p (U a) (t.biUnion U) hUa hVt hdisj_a
        (P a) (fun W => ∀ i ∈ t, P i (W ∩ U i))]
    congr 1
    have hset2 : {G : SimpleGraph (Fin n) | ∀ i ∈ t, P i ((edgeFinset n G ∩ t.biUnion U) ∩ U i)} =
        {G : SimpleGraph (Fin n) | ∀ i ∈ t, P i (edgeFinset n G ∩ U i)} := by
      ext G
      simp only [Set.mem_ofPred_eq]
      refine forall₂_congr fun i hi => ?_
      rw [Finset.inter_assoc, Finset.inter_eq_right.mpr (Finset.subset_biUnion_of_mem U hi)]
    rw [hset2]
    exact ih hUt (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a t)))

/-- Exact probability that all edges in `U ⊆ allEdges n` are present. -/
lemma binomialRandom_real_all_edges (n : ℕ) (p : unitInterval)
    (U : Finset (Sym2 (Fin n))) (hU : U ⊆ allEdges n) :
    (SimpleGraph.binomialRandom (Fin n) p).real
      {G : SimpleGraph (Fin n) | U ⊆ edgeFinset n G} = (p : ℝ) ^ U.card := by
  have hset : {G : SimpleGraph (Fin n) | U ⊆ edgeFinset n G} =
      {G : SimpleGraph (Fin n) | edgeFinset n G ∩ U = U} := by
    ext G
    simp
  rw [hset]
  simpa [edgeFinset] using binomialRandom_real_edge_cylinder n p U U hU Finset.Subset.rfl

/-- Exact probability that no edge in `U ⊆ allEdges n` is present. -/
lemma binomialRandom_real_no_edges (n : ℕ) (p : unitInterval)
    (U : Finset (Sym2 (Fin n))) (hU : U ⊆ allEdges n) :
    (SimpleGraph.binomialRandom (Fin n) p).real
      {G : SimpleGraph (Fin n) | Disjoint (edgeFinset n G) U} = (1 - (p : ℝ)) ^ U.card := by
  have hset : {G : SimpleGraph (Fin n) | Disjoint (edgeFinset n G) U} =
      {G : SimpleGraph (Fin n) | edgeFinset n G ∩ U = ∅} := by
    ext G
    simp [Finset.disjoint_iff_inter_eq_empty]
  rw [hset]
  simpa [edgeFinset] using binomialRandom_real_edge_cylinder n p U ∅ hU (Finset.empty_subset U)

/-- Upper-tail binomial bound via union bound over `k`-subsets:
for pairwise disjoint edge supports `U i ⊆ allEdges n` and events `P i` each of probability `≤ r`,
the probability that at least `k` of the events hold is at most `(s.card.choose k) * r ^ k`. -/
lemma binomialRandom_real_card_ge_le_choose {ι : Type*} [DecidableEq ι]
    (n : ℕ) (p : unitInterval) (s : Finset ι)
    (U : ι → Finset (Sym2 (Fin n)))
    (hU : ∀ i ∈ s, U i ⊆ allEdges n)
    (hdisj : (s : Set ι).PairwiseDisjoint U)
    (P : ι → Finset (Sym2 (Fin n)) → Prop) [∀ i, DecidablePred (P i)]
    (r : ℝ)
    (hP : ∀ i ∈ s, (SimpleGraph.binomialRandom (Fin n) p).real
      {G : SimpleGraph (Fin n) | P i (edgeFinset n G ∩ U i)} ≤ r)
    (k : ℕ) :
    (SimpleGraph.binomialRandom (Fin n) p).real
      {G : SimpleGraph (Fin n) | k ≤ (s.filter (fun i => P i (edgeFinset n G ∩ U i))).card} ≤
      (s.card.choose k : ℝ) * r ^ k := by
  classical
  have hsub : {G : SimpleGraph (Fin n) | k ≤ (s.filter (fun i => P i (edgeFinset n G ∩ U i))).card} ⊆
      ⋃ A ∈ s.powersetCard k, {G : SimpleGraph (Fin n) | ∀ i ∈ A, P i (edgeFinset n G ∩ U i)} := by
    intro G hG
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hG
    refine Set.mem_iUnion₂.mpr ⟨A, Finset.mem_powersetCard.mpr ⟨hAsub.trans (Finset.filter_subset _ _), hAcard⟩, ?_⟩
    intro i hi
    exact (Finset.mem_filter.mp (hAsub hi)).2
  calc
    (SimpleGraph.binomialRandom (Fin n) p).real
        {G : SimpleGraph (Fin n) | k ≤ (s.filter (fun i => P i (edgeFinset n G ∩ U i))).card}
      ≤ (SimpleGraph.binomialRandom (Fin n) p).real
          (⋃ A ∈ s.powersetCard k, {G : SimpleGraph (Fin n) | ∀ i ∈ A, P i (edgeFinset n G ∩ U i)}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ A ∈ s.powersetCard k, (SimpleGraph.binomialRandom (Fin n) p).real
        {G : SimpleGraph (Fin n) | ∀ i ∈ A, P i (edgeFinset n G ∩ U i)} := by
      rw [measureReal_def]
      refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun A _ => measure_ne_top _ _)
        (measure_biUnion_finset_le _ _)).trans ?_
      rw [ENNReal.toReal_sum (fun A _ => measure_ne_top _ _)]
      rfl
    _ ≤ ∑ _A ∈ s.powersetCard k, r ^ k := by
      refine Finset.sum_le_sum fun A hA => ?_
      rcases Finset.mem_powersetCard.mp hA with ⟨hAs, hAcard⟩
      rw [binomialRandom_real_indep_finset n p A U (fun i hi => hU i (hAs hi))
          (hdisj.subset (Finset.coe_subset.mpr hAs)) P]
      rw [← hAcard]
      have hprod : ∀ B : Finset ι, (∀ i ∈ B, (SimpleGraph.binomialRandom (Fin n) p).real
          {G : SimpleGraph (Fin n) | P i (edgeFinset n G ∩ U i)} ≤ r) →
          ∏ i ∈ B, (SimpleGraph.binomialRandom (Fin n) p).real
            {G : SimpleGraph (Fin n) | P i (edgeFinset n G ∩ U i)} ≤ r ^ B.card := by
        intro B
        induction B using Finset.induction_on with
        | empty => intro _; simp
        | @insert a t ha ih =>
          intro hB
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
          have ha_le : (SimpleGraph.binomialRandom (Fin n) p).real
              {G : SimpleGraph (Fin n) | P a (edgeFinset n G ∩ U a)} ≤ r :=
            hB a (Finset.mem_insert_self a t)
          have hr0 : 0 ≤ r := measureReal_nonneg.trans ha_le
          exact mul_le_mul ha_le (ih fun i hi => hB i (Finset.mem_insert_of_mem hi))
            (Finset.prod_nonneg fun i _ => measureReal_nonneg) hr0
      exact hprod A (fun i hi => hP i (hAs hi))
    _ = (s.card.choose k : ℝ) * r ^ k := by
      simp [Finset.card_powersetCard]

/-- Conditioning lemma for disjoint edge supports `U, V ⊆ allEdges n`:
if for every pattern `T ⊆ U` satisfying `Good T`, the event `Bad T (edgeFinset n G ∩ V)`
has probability at most `ε`, then `{G | Good (E ∩ U) ∧ Bad (E ∩ U) (E ∩ V)}` has probability `≤ ε`. -/
lemma binomialRandom_real_cond_le (n : ℕ) (p : unitInterval)
    (U V : Finset (Sym2 (Fin n))) (hU : U ⊆ allEdges n) (hV : V ⊆ allEdges n)
    (hdisj : Disjoint U V)
    (Good : Finset (Sym2 (Fin n)) → Prop) [DecidablePred Good]
    (Bad : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop) [∀ T, DecidablePred (Bad T)]
    (ε : ℝ) (hε : 0 ≤ ε)
    (hcond : ∀ T ⊆ U, Good T →
      (SimpleGraph.binomialRandom (Fin n) p).real
        {G : SimpleGraph (Fin n) | Bad T (edgeFinset n G ∩ V)} ≤ ε) :
    (SimpleGraph.binomialRandom (Fin n) p).real
      {G : SimpleGraph (Fin n) |
        Good (edgeFinset n G ∩ U) ∧ Bad (edgeFinset n G ∩ U) (edgeFinset n G ∩ V)} ≤ ε := by
  classical
  let S := U.powerset.filter Good
  have hdecomp : {G : SimpleGraph (Fin n) |
      Good (edgeFinset n G ∩ U) ∧ Bad (edgeFinset n G ∩ U) (edgeFinset n G ∩ V)} =
      ⋃ T ∈ S, {G : SimpleGraph (Fin n) |
        edgeFinset n G ∩ U = T ∧ Bad T (edgeFinset n G ∩ V)} := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, S, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hG, hB⟩
      exact ⟨edgeFinset n G ∩ U, ⟨Finset.inter_subset_right, hG⟩, rfl, hB⟩
    · rintro ⟨T, ⟨_, hG⟩, hT, hB⟩
      rw [hT]
      exact ⟨hG, hB⟩
  have hdisjS : (S : Set (Finset (Sym2 (Fin n)))).PairwiseDisjoint
      (fun T => {G : SimpleGraph (Fin n) |
        edgeFinset n G ∩ U = T ∧ Bad T (edgeFinset n G ∩ V)}) := by
    intro T₁ _ T₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro G h1 h2
    exact hne (h1.1.symm.trans h2.1)
  rw [hdecomp, measureReal_def,
      measure_biUnion_finset hdisjS (fun T _ => Prob.measurableSet_of_fin n _),
      ENNReal.toReal_sum (fun T _ => measure_ne_top _ _)]
  calc
    ∑ T ∈ S, ((SimpleGraph.binomialRandom (Fin n) p)
        {G : SimpleGraph (Fin n) | edgeFinset n G ∩ U = T ∧ Bad T (edgeFinset n G ∩ V)}).toReal
      = ∑ T ∈ S, (SimpleGraph.binomialRandom (Fin n) p).real
          {G : SimpleGraph (Fin n) | edgeFinset n G ∩ U = T} *
        (SimpleGraph.binomialRandom (Fin n) p).real
          {G : SimpleGraph (Fin n) | Bad T (edgeFinset n G ∩ V)} := by
        refine Finset.sum_congr rfl fun T _ => ?_
        simpa [measureReal_def] using
          binomialRandom_real_indep_two n p U V hU hV hdisj (fun W => W = T) (Bad T)
    _ ≤ ∑ T ∈ S, (SimpleGraph.binomialRandom (Fin n) p).real
          {G : SimpleGraph (Fin n) | edgeFinset n G ∩ U = T} * ε := by
        refine Finset.sum_le_sum fun T hT => ?_
        rcases Finset.mem_filter.mp hT with ⟨hTU, hGoodT⟩
        exact mul_le_mul_of_nonneg_left
          (hcond T (Finset.mem_powerset.mp hTU) hGoodT) measureReal_nonneg
    _ = (∑ T ∈ S, (SimpleGraph.binomialRandom (Fin n) p).real
          {G : SimpleGraph (Fin n) | edgeFinset n G ∩ U = T}) * ε := by
        rw [Finset.sum_mul]
    _ ≤ (∑ T ∈ U.powerset, (SimpleGraph.binomialRandom (Fin n) p).real
          {G : SimpleGraph (Fin n) | edgeFinset n G ∩ U = T}) * ε := by
        refine mul_le_mul_of_nonneg_right ?_ hε
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => measureReal_nonneg)
    _ = 1 * ε := by
        congr 1
        have hsum : ∑ T ∈ U.powerset, (SimpleGraph.binomialRandom (Fin n) p).real
            {G : SimpleGraph (Fin n) | edgeFinset n G ∩ U = T} =
            ∑ T ∈ U.powerset, (p : ℝ) ^ T.card * (1 - (p : ℝ)) ^ (U.card - T.card) := by
          refine Finset.sum_congr rfl fun T hT => ?_
          simpa [edgeFinset] using
            binomialRandom_real_edge_cylinder n p U T hU (Finset.mem_powerset.mp hT)
        rw [hsum, sum_powerset_bernoulli]
    _ = ε := one_mul ε

/-- Exact moment generating function (MGF) for a sum of independent Bernoulli indicators
supported on pairwise disjoint edge subsets `U i ⊆ allEdges n`. -/
lemma binomialRandom_real_mgf {ι : Type*} [DecidableEq ι]
    (n : ℕ) (p : unitInterval) (s : Finset ι)
    (U : ι → Finset (Sym2 (Fin n)))
    (hU : ∀ i ∈ s, U i ⊆ allEdges n)
    (hdisj : (s : Set ι).PairwiseDisjoint U)
    (P : ι → Finset (Sym2 (Fin n)) → Prop) [∀ i, DecidablePred (P i)]
    (t : ℝ) :
    ∑ G : SimpleGraph (Fin n),
      (SimpleGraph.binomialRandom (Fin n) p).real {G} *
        Real.exp (t * ((s.filter (fun i => P i (edgeFinset n G ∩ U i))).card : ℝ)) =
    ∏ i ∈ s, (1 + (SimpleGraph.binomialRandom (Fin n) p).real
      {G : SimpleGraph (Fin n) | P i (edgeFinset n G ∩ U i)} * (Real.exp t - 1)) := by
  classical
  have hsum_single : ∀ (E : Set (SimpleGraph (Fin n))) [DecidablePred (· ∈ E)],
      ∑ G : SimpleGraph (Fin n),
        (if G ∈ E then (SimpleGraph.binomialRandom (Fin n) p).real {G} else 0) =
      (SimpleGraph.binomialRandom (Fin n) p).real E := by
    intro E _
    let S : Finset (SimpleGraph (Fin n)) := Finset.univ.filter (· ∈ E)
    have hE : E = ⋃ G ∈ S, ({G} : Set (SimpleGraph (Fin n))) := by
      ext G; simp [S]
    conv_rhs => rw [hE]
    rw [measureReal_def,
        measure_biUnion_finset (by simp) (fun G _ => Prob.measurableSet_of_fin n _),
        ENNReal.toReal_sum (fun G _ => measure_ne_top _ _)]
    change ∑ G : SimpleGraph (Fin n), _ = ∑ G ∈ S, (SimpleGraph.binomialRandom (Fin n) p).real {G}
    simp [S, Finset.sum_filter]
  have hfactor : ∀ G : SimpleGraph (Fin n),
      Real.exp (t * ((s.filter (fun i => P i (edgeFinset n G ∩ U i))).card : ℝ)) =
        ∏ i ∈ s, (1 + (if P i (edgeFinset n G ∩ U i) then (Real.exp t - 1) else 0)) := by
    intro G
    calc
      Real.exp (t * ((s.filter (fun i => P i (edgeFinset n G ∩ U i))).card : ℝ))
        = Real.exp (∑ i ∈ s, if P i (edgeFinset n G ∩ U i) then t else 0) := by
          congr 1
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_comm]
      _ = ∏ i ∈ s, Real.exp (if P i (edgeFinset n G ∩ U i) then t else 0) := Real.exp_sum _ _
      _ = ∏ i ∈ s, (1 + (if P i (edgeFinset n G ∩ U i) then (Real.exp t - 1) else 0)) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          split_ifs <;> simp
  calc
    ∑ G : SimpleGraph (Fin n),
      (SimpleGraph.binomialRandom (Fin n) p).real {G} *
        Real.exp (t * ((s.filter (fun i => P i (edgeFinset n G ∩ U i))).card : ℝ))
      = ∑ G : SimpleGraph (Fin n),
          (SimpleGraph.binomialRandom (Fin n) p).real {G} *
            ∑ A ∈ s.powerset, ∏ i ∈ A, (if P i (edgeFinset n G ∩ U i) then Real.exp t - 1 else 0) := by
        refine Finset.sum_congr rfl fun G _ => ?_
        rw [hfactor G, Finset.prod_one_add]
    _ = ∑ A ∈ s.powerset, ∑ G : SimpleGraph (Fin n),
          (SimpleGraph.binomialRandom (Fin n) p).real {G} *
            ∏ i ∈ A, (if P i (edgeFinset n G ∩ U i) then Real.exp t - 1 else 0) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
    _ = ∑ A ∈ s.powerset,
          ∏ i ∈ A, ((SimpleGraph.binomialRandom (Fin n) p).real
            {G : SimpleGraph (Fin n) | P i (edgeFinset n G ∩ U i)} * (Real.exp t - 1)) := by
        refine Finset.sum_congr rfl fun A hA => ?_
        have hAs : A ⊆ s := Finset.mem_powerset.mp hA
        have hprod_ind : ∀ G : SimpleGraph (Fin n),
            ∏ i ∈ A, (if P i (edgeFinset n G ∩ U i) then Real.exp t - 1 else 0) =
              if ∀ i ∈ A, P i (edgeFinset n G ∩ U i) then (Real.exp t - 1) ^ A.card else 0 := by
          intro G
          split_ifs with h
          · calc ∏ i ∈ A, (if P i (edgeFinset n G ∩ U i) then Real.exp t - 1 else 0)
              _ = ∏ _i ∈ A, (Real.exp t - 1) := Finset.prod_congr rfl fun i hi => by simp [h i hi]
              _ = (Real.exp t - 1) ^ A.card := by simp
          · push Not at h
            rcases h with ⟨i, hi, hni⟩
            exact Finset.prod_eq_zero hi (by simp [hni])
        simp_rw [hprod_ind]
        have hrewrite :
            ∑ G : SimpleGraph (Fin n),
              (SimpleGraph.binomialRandom (Fin n) p).real {G} *
                (if ∀ i ∈ A, P i (edgeFinset n G ∩ U i) then (Real.exp t - 1) ^ A.card else 0) =
            (∑ G : SimpleGraph (Fin n),
              if G ∈ {G : SimpleGraph (Fin n) | ∀ i ∈ A, P i (edgeFinset n G ∩ U i)}
                then (SimpleGraph.binomialRandom (Fin n) p).real {G} else 0) *
              (Real.exp t - 1) ^ A.card := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun G _ => ?_
          simp only [Set.mem_ofPred_eq]
          split_ifs <;> ring
        rw [hrewrite, hsum_single,
            binomialRandom_real_indep_finset n p A U (fun i hi => hU i (hAs hi))
              (hdisj.subset (Finset.coe_subset.mpr hAs)) P,
            Finset.prod_mul_distrib, Finset.prod_const]
    _ = ∏ i ∈ s, (1 + (SimpleGraph.binomialRandom (Fin n) p).real
          {G : SimpleGraph (Fin n) | P i (edgeFinset n G ∩ U i)} * (Real.exp t - 1)) := by
        exact (Finset.prod_one_add _).symm

/-- Chernoff upper tail for a sum of independent Bernoulli indicators supported on
pairwise disjoint edge sets: for any `t ≥ 0` and `a : ℝ`,
`P(X ≥ a) ≤ exp (-t * a + (exp t - 1) * μ)`. -/
lemma binomialRandom_real_chernoff_upper {ι : Type*} [DecidableEq ι]
    (n : ℕ) (p : unitInterval) (s : Finset ι)
    (U : ι → Finset (Sym2 (Fin n)))
    (hU : ∀ i ∈ s, U i ⊆ allEdges n)
    (hdisj : (s : Set ι).PairwiseDisjoint U)
    (P : ι → Finset (Sym2 (Fin n)) → Prop) [∀ i, DecidablePred (P i)]
    (t a : ℝ) (ht : 0 ≤ t) :
    (SimpleGraph.binomialRandom (Fin n) p).real
      {G : SimpleGraph (Fin n) | a ≤ ((s.filter (fun i => P i (edgeFinset n G ∩ U i))).card : ℝ)} ≤
      Real.exp (-t * a + (Real.exp t - 1) *
        ∑ i ∈ s, (SimpleGraph.binomialRandom (Fin n) p).real
          {G : SimpleGraph (Fin n) | P i (edgeFinset n G ∩ U i)}) := by
  classical
  let X : SimpleGraph (Fin n) → ℝ := fun G =>
    ((s.filter (fun i => P i (edgeFinset n G ∩ U i))).card : ℝ)
  let q : ι → ℝ := fun i =>
    (SimpleGraph.binomialRandom (Fin n) p).real
      {G : SimpleGraph (Fin n) | P i (edgeFinset n G ∩ U i)}
  have hmarkov : Real.exp (t * a) *
      (SimpleGraph.binomialRandom (Fin n) p).real {G : SimpleGraph (Fin n) | a ≤ X G} ≤
      ∑ G : SimpleGraph (Fin n),
        (SimpleGraph.binomialRandom (Fin n) p).real {G} * Real.exp (t * X G) := by
    let S : Finset (SimpleGraph (Fin n)) := Finset.univ.filter (fun G => a ≤ X G)
    have hE : {G : SimpleGraph (Fin n) | a ≤ X G} =
        ⋃ G ∈ S, ({G} : Set (SimpleGraph (Fin n))) := by
      ext G; simp [S]
    rw [hE, measureReal_def,
        measure_biUnion_finset (by simp) (fun G _ => Prob.measurableSet_of_fin n _),
        ENNReal.toReal_sum (fun G _ => measure_ne_top _ _)]
    change Real.exp (t * a) * ∑ G ∈ S, (SimpleGraph.binomialRandom (Fin n) p).real {G} ≤ _
    rw [Finset.mul_sum]
    calc
      ∑ G ∈ S, Real.exp (t * a) * (SimpleGraph.binomialRandom (Fin n) p).real {G}
        ≤ ∑ G ∈ S, (SimpleGraph.binomialRandom (Fin n) p).real {G} * Real.exp (t * X G) := by
          refine Finset.sum_le_sum fun G hG => ?_
          rw [mul_comm (Real.exp (t * a))]
          refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hG).2 ht)
      _ ≤ ∑ G ∈ Finset.univ, (SimpleGraph.binomialRandom (Fin n) p).real {G} * Real.exp (t * X G) := by
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            (fun G _ _ => mul_nonneg measureReal_nonneg (Real.exp_nonneg _))
  have hmgf : ∑ G : SimpleGraph (Fin n),
      (SimpleGraph.binomialRandom (Fin n) p).real {G} * Real.exp (t * X G) ≤
      Real.exp ((Real.exp t - 1) * ∑ i ∈ s, q i) := by
    rw [binomialRandom_real_mgf n p s U hU hdisj P t, Finset.mul_sum, Real.exp_sum]
    have hprod : ∀ B : Finset ι,
        ∏ i ∈ B, (1 + q i * (Real.exp t - 1)) ≤ ∏ i ∈ B, Real.exp ((Real.exp t - 1) * q i) := by
      intro B
      induction B using Finset.induction_on with
      | empty => simp
      | @insert i B hi ih =>
        rw [Finset.prod_insert hi, Finset.prod_insert hi]
        have h1 : 0 ≤ 1 + q i * (Real.exp t - 1) := by
          have : 0 ≤ Real.exp t - 1 := sub_nonneg.mpr (Real.one_le_exp ht)
          exact add_nonneg zero_le_one (mul_nonneg measureReal_nonneg this)
        have hle : 1 + q i * (Real.exp t - 1) ≤ Real.exp ((Real.exp t - 1) * q i) := by
          have := Real.add_one_le_exp ((Real.exp t - 1) * q i)
          linarith
        exact mul_le_mul hle ih
          (Finset.prod_nonneg fun j _ =>
            add_nonneg zero_le_one (mul_nonneg measureReal_nonneg (sub_nonneg.mpr (Real.one_le_exp ht))))
          (Real.exp_nonneg _)
    exact hprod s
  have hcomb := hmarkov.trans hmgf
  rw [Real.exp_add]
  have hpos : 0 < Real.exp (t * a) := Real.exp_pos _
  rw [show Real.exp (-t * a) = (Real.exp (t * a))⁻¹ by rw [← Real.exp_neg]; congr 1; ring]
  exact (le_inv_mul_iff₀ hpos).mpr hcomb

/-- Chernoff lower tail for a sum of independent Bernoulli indicators supported on
pairwise disjoint edge sets: for any `t ≥ 0` and `a : ℝ`,
`P(X ≤ a) ≤ exp (t * a + (exp (-t) - 1) * μ)`. -/
lemma binomialRandom_real_chernoff_lower {ι : Type*} [DecidableEq ι]
    (n : ℕ) (p : unitInterval) (s : Finset ι)
    (U : ι → Finset (Sym2 (Fin n)))
    (hU : ∀ i ∈ s, U i ⊆ allEdges n)
    (hdisj : (s : Set ι).PairwiseDisjoint U)
    (P : ι → Finset (Sym2 (Fin n)) → Prop) [∀ i, DecidablePred (P i)]
    (t a : ℝ) (ht : 0 ≤ t) :
    (SimpleGraph.binomialRandom (Fin n) p).real
      {G : SimpleGraph (Fin n) | ((s.filter (fun i => P i (edgeFinset n G ∩ U i))).card : ℝ) ≤ a} ≤
      Real.exp (t * a + (Real.exp (-t) - 1) *
        ∑ i ∈ s, (SimpleGraph.binomialRandom (Fin n) p).real
          {G : SimpleGraph (Fin n) | P i (edgeFinset n G ∩ U i)}) := by
  classical
  let X : SimpleGraph (Fin n) → ℝ := fun G =>
    ((s.filter (fun i => P i (edgeFinset n G ∩ U i))).card : ℝ)
  let q : ι → ℝ := fun i =>
    (SimpleGraph.binomialRandom (Fin n) p).real
      {G : SimpleGraph (Fin n) | P i (edgeFinset n G ∩ U i)}
  have hmarkov : Real.exp (-t * a) *
      (SimpleGraph.binomialRandom (Fin n) p).real {G : SimpleGraph (Fin n) | X G ≤ a} ≤
      ∑ G : SimpleGraph (Fin n),
        (SimpleGraph.binomialRandom (Fin n) p).real {G} * Real.exp ((-t) * X G) := by
    let S : Finset (SimpleGraph (Fin n)) := Finset.univ.filter (fun G => X G ≤ a)
    have hE : {G : SimpleGraph (Fin n) | X G ≤ a} =
        ⋃ G ∈ S, ({G} : Set (SimpleGraph (Fin n))) := by
      ext G; simp [S]
    rw [hE, measureReal_def,
        measure_biUnion_finset (by simp) (fun G _ => Prob.measurableSet_of_fin n _),
        ENNReal.toReal_sum (fun G _ => measure_ne_top _ _)]
    change Real.exp (-t * a) * ∑ G ∈ S, (SimpleGraph.binomialRandom (Fin n) p).real {G} ≤ _
    rw [Finset.mul_sum]
    calc
      ∑ G ∈ S, Real.exp (-t * a) * (SimpleGraph.binomialRandom (Fin n) p).real {G}
        ≤ ∑ G ∈ S, (SimpleGraph.binomialRandom (Fin n) p).real {G} * Real.exp ((-t) * X G) := by
          refine Finset.sum_le_sum fun G hG => ?_
          rw [mul_comm (Real.exp (-t * a))]
          refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
          refine Real.exp_le_exp.mpr ?_
          have hle := (Finset.mem_filter.mp hG).2
          have := mul_le_mul_of_nonneg_left hle ht
          linarith
      _ ≤ ∑ G ∈ Finset.univ, (SimpleGraph.binomialRandom (Fin n) p).real {G} * Real.exp ((-t) * X G) := by
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            (fun G _ _ => mul_nonneg measureReal_nonneg (Real.exp_nonneg _))
  have hmgf : ∑ G : SimpleGraph (Fin n),
      (SimpleGraph.binomialRandom (Fin n) p).real {G} * Real.exp ((-t) * X G) ≤
      Real.exp ((Real.exp (-t) - 1) * ∑ i ∈ s, q i) := by
    rw [binomialRandom_real_mgf n p s U hU hdisj P (-t), Finset.mul_sum, Real.exp_sum]
    have hq1 : ∀ i, q i ≤ 1 := fun i => by
      dsimp only [q]
      rw [measureReal_def]
      calc ((SimpleGraph.binomialRandom (Fin n) p) _).toReal
        _ ≤ ((SimpleGraph.binomialRandom (Fin n) p) Set.univ).toReal :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
        _ = 1 := by simp
    have hnonneg : ∀ i, 0 ≤ 1 + q i * (Real.exp (-t) - 1) := fun i => by
      have h0 : 0 ≤ Real.exp (-t) := Real.exp_nonneg _
      have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith [hq1 i, measureReal_nonneg (μ := SimpleGraph.binomialRandom (Fin n) p)
        (s := {G : SimpleGraph (Fin n) | P i (edgeFinset n G ∩ U i)})]
    have hprod : ∀ B : Finset ι,
        ∏ i ∈ B, (1 + q i * (Real.exp (-t) - 1)) ≤ ∏ i ∈ B, Real.exp ((Real.exp (-t) - 1) * q i) := by
      intro B
      induction B using Finset.induction_on with
      | empty => simp
      | @insert i B hi ih =>
        rw [Finset.prod_insert hi, Finset.prod_insert hi]
        have hle : 1 + q i * (Real.exp (-t) - 1) ≤ Real.exp ((Real.exp (-t) - 1) * q i) := by
          have := Real.add_one_le_exp ((Real.exp (-t) - 1) * q i)
          linarith
        exact mul_le_mul hle ih (Finset.prod_nonneg fun j _ => hnonneg j) (Real.exp_nonneg _)
    exact hprod s
  have hcomb := hmarkov.trans hmgf
  rw [Real.exp_add]
  have hpos : 0 < Real.exp (-t * a) := Real.exp_pos _
  rw [show Real.exp (t * a) = (Real.exp (-t * a))⁻¹ by rw [← Real.exp_neg]; congr 1; ring]
  exact (le_inv_mul_iff₀ hpos).mpr hcomb

end ShelahSpencerZeroOneLaw.H1
